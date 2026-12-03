import Incomplete.Int.FriedmanTyOK
import Incomplete.Int.FriedmanSound

/-!
# Internalized Friedman `elimDNE` Compiler and Constructive–Classical Bimodal Separation

Formalizes **Theorem B (`friedman_main_obj`)** inside any `ObjEnv env` (in particular
`bounded natEnv`), lifting every bounded `clT`-derivation into a constructive `natT`-proof of
its Friedman $A$-translation `El A (er A [] T)`.

Purely syntactic headline theorems (`ZFSet`-free, constructive object-level output; ambient Lean
proofs inherit `Classical.choice` only transitively through core `String`/`Char`/encoding lemmas):
- `bprov_cl_imp_nat_false`: `BProvable natEnv (BProv ⊥ →ₒ BProvN ⊥)`
- `bprov_cl_imp_nat_provC`: `BProvable natEnv (BProv (ProvC T P) →ₒ BProvN (ProvC T P))`
- `bcon_nat_iff_cl`: `BProvable natEnv (BProv ⊥ ↔ₒ BProvN ⊥)`
- `bcon_iterated_lock`: `∀ n, BProvable natEnv (iterBProv n ⊥ ↔ₒ iterBProvN n ⊥)`
- `bmarkov_formalized`: `∀ P, BProvable natEnv (BProvN (¬ₒ ¬ₒ BProvN P) →ₒ BProvN (BProvN P))`

Combined with the Artin gluing model (`Gluing.lean`) and finite Heyting modal countermodels
(`Modal/Int.lean`), `ElimDNE.lean` establishes:
- **Fixed-checker hierarchy `iGL ⊊ PL_nat ⊊ PL_cl_natBox`** (`strict_fixed_checker_hierarchy`)
- **Own-checker comparison `PL_nat` vs `PL_cl = GL`** (`PL_cl_iff_GL`, `own_checker_separation`)
- **Arithmetical realization of ruler-locked bimodal ignition and three-zone stratification**
  inside `(natEnv, clEnv)` (`bimodal_ignition_realization`).
-/

namespace Incomplete.ElimDNE
open Lean4Lean
open Obj hiding tlL
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct
open FriedmanObj FriedmanEr FriedmanCtx FriedmanTyOK FriedmanSound

/-! ### Section 1: Concrete Prefix Lifting (`consExprs`, `BDeriv.of_closed_prefix`, `TyOKT_of_closed`) -/

/-- A concrete context `Δ` whose entries are closed in their respective tails. -/
def ClosedPrefix : List VExpr → Prop
  | [] => True
  | T :: Δ => T.ClosedN Δ.length ∧ ClosedPrefix Δ

/-- Prepend a concrete list of expression codes onto an object context `g`.
Taking `List Nat` (rather than `List VExpr`) ensures `orw_` never lifts the concrete list. -/
def consNums : List Nat → VExpr → VExpr
  | [], g => g
  | n :: ns, g => S (pair (numT n) (consNums ns g))

@[obj_simp] theorem consNums_liftN (ns : List Nat) (g : VExpr) (n k : Nat) :
    (consNums ns g).liftN n k = consNums ns (g.liftN n k) := by
  induction ns with
  | nil => rfl
  | cons m ns ih => simp only [consNums, S_liftN_nr, pair_liftN_nr, numT_liftN, ih]

@[obj_simp] theorem consNums_inst (ns : List Nat) (g x : VExpr) (k : Nat) :
    (consNums ns g).inst x k = consNums ns (g.inst x k) := by
  induction ns with
  | nil => rfl
  | cons m ns ih => simp only [consNums, S_inst_nr, pair_inst_nr, numT_inst, ih]

section PrefixLiftTy
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem consNumsTy {g : VExpr} (hg : Tm env Γ g) : ∀ ns, Tm env Γ (consNums ns g)
  | [] => hg
  | _ :: ns => STy (app2Ty (fnTy _) (consNumsTy hg ns) (by otype))

theorem tagTTy {k t : Nat} {p : VExpr} (hp : Tm env Γ p) : Tm env Γ (tagT k t p) :=
  addTy (mulTy (litTy k) hp) (litTy t)

theorem pairTTy {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) : Tm env Γ (pair a b) := by
  otype

theorem numTTy (n : Nat) : Tm env Γ (numT n) := by
  otype

end PrefixLiftTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine consNumsTy ?_ _) <;> otype))

open Lean Meta Elab Tactic in
/-- $O(1)$ head-dispatch for `Incomplete.Int.*` terms and `tagT`/`pair`/`numT` without
ever instantiating metavariables. -/
elab "otype_int_head" : tactic => withMainContext do
  let g ← getMainGoal
  let rest := (← getGoals).tail
  let raw ← instantiateMVars (← g.getType)
  let fastHead : Option Name :=
    let eOpt :=
      if raw.isAppOfArity `Incomplete.Obj.Tm 3 then some raw.appArg!
      else if raw.isAppOfArity ``Typing.HasType 4 then some raw.appFn!.appArg!
      else none
    match eOpt with
    | some e =>
      match e.getAppFn with
      | .const `Incomplete.Obj.tagT _ => some ``tagTTy
      | .const `Incomplete.Obj.pair _ => some ``pairTTy
      | .const `Incomplete.Obj.numT _ => some ``numTTy
      | _ => none
    | none => none
  let n ← match fastHead with
    | some n => pure n
    | none =>
      let tgt ← whnfR raw
      let_expr Typing.HasType _ _ e _ := tgt | throwError "otype_int_head: not HasType"
      let .const c _ := e.getAppFn | throwError "otype_int_head: no head"
      match c with
      | `Incomplete.CertRules.BDeriv => pure `Incomplete.CertRules.BDerivTy
      | `Incomplete.FriedmanObj.sortsOKT => pure `Incomplete.FriedmanObj.sortsOKTTy
      | `Incomplete.FriedmanTyOK.TyOKT => pure `Incomplete.FriedmanTyOK.TyOKTTy
      | `Incomplete.FriedmanTyOK.FCtxWFT => pure `Incomplete.FriedmanTyOK.FCtxWFTTy
      | `Incomplete.FriedmanObj.ifzT => pure `Incomplete.FriedmanObj.ifzTTy
      | `Incomplete.FriedmanObj.ElT => pure `Incomplete.FriedmanObj.ElTTy
      | `Incomplete.FriedmanObj.nthLvlT => pure `Incomplete.FriedmanObj.nthLvlTTy
      | `Incomplete.FriedmanObj.dropLvlT => pure `Incomplete.FriedmanObj.dropLvlTTy
      | `Incomplete.FriedmanObj.lenListT => pure `Incomplete.FriedmanObj.lenListTTy
      | `Incomplete.FriedmanObj.flevelT => pure `Incomplete.FriedmanObj.flevelTTy
      | `Incomplete.FriedmanEr.erT => pure `Incomplete.FriedmanEr.erTTy
      | `Incomplete.FriedmanCtx.fCtxT => pure `Incomplete.FriedmanCtx.fCtxTTy
      | `Incomplete.FriedmanCtx.FLevelOKT => pure `Incomplete.FriedmanCtx.FLevelOKTTy
      | `Incomplete.FriedmanSound.CtxSortsOKT => pure `Incomplete.FriedmanSound.CtxSortsOKTTy
      | `Incomplete.FriedmanSound.consLits => pure `Incomplete.FriedmanSound.consLitsTy
      | `Incomplete.FriedmanSound.motiveTyT => pure `Incomplete.FriedmanSound.motiveTyT_ty
      | `Incomplete.FriedmanSound.recConstT => pure `Incomplete.FriedmanSound.recConstT_ty
      | `Incomplete.FriedmanSound.recTyT => pure `Incomplete.FriedmanSound.recTyT_ty
      | `Incomplete.FriedmanSound.iotaZeroLhsT => pure `Incomplete.FriedmanSound.iotaZeroLhsT_ty
      | `Incomplete.FriedmanSound.iotaZeroRhsT => pure `Incomplete.FriedmanSound.iotaZeroRhsT_ty
      | `Incomplete.FriedmanSound.iotaZeroTyT => pure `Incomplete.FriedmanSound.iotaZeroTyT_ty
      | `Incomplete.FriedmanSound.iotaSuccLhsT => pure `Incomplete.FriedmanSound.iotaSuccLhsT_ty
      | `Incomplete.FriedmanSound.iotaSuccRhsT => pure `Incomplete.FriedmanSound.iotaSuccRhsT_ty
      | `Incomplete.FriedmanSound.iotaSuccTyT => pure `Incomplete.FriedmanSound.iotaSuccTyT_ty
      | `Incomplete.FriedmanSound.BInhabT => pure `Incomplete.FriedmanSound.BInhabTTy
      | `Incomplete.ElimDNE.consNums => pure `Incomplete.ElimDNE.consNumsTy
      | _ => throwError "otype_int_head: unknown {c}"
  let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels n))
  for g in gs do
    unless ← g.isAssigned do
      setGoals [g]
      evalTactic (← `(tactic| otype))
  setGoals rest

macro_rules | `(tactic| otype_rules) => `(tactic| otype_int_head)

section PrefixLift
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 250000

theorem oconjE1 {A B : VExpr} (h : Thm env Γ (A ∧ₒ B))
    (hA : env.HasType Γ A (.sort .zero) := by otype)
    (hB : env.HasType Γ B (.sort .zero) := by otype) : Thm env Γ A :=
  Thm.conjE1 hA hB h

theorem oconjE2 {A B : VExpr} (h : Thm env Γ (A ∧ₒ B))
    (hA : env.HasType Γ A (.sort .zero) := by otype)
    (hB : env.HasType Γ B (.sort .zero) := by otype) : Thm env Γ B :=
  Thm.conjE2 hA hB h

theorem oiffE1 {A B : VExpr} (h : Thm env Γ (A ↔ₒ B))
    (hA : env.HasType Γ A (.sort .zero) := by otype)
    (hB : env.HasType Γ B (.sort .zero) := by otype) : Thm env Γ (A →ₒ B) :=
  Thm.iffE1 hA hB h

theorem oiffE2 {A B : VExpr} (h : Thm env Γ (A ↔ₒ B))
    (hA : env.HasType Γ A (.sort .zero) := by otype)
    (hB : env.HasType Γ B (.sort .zero) := by otype) : Thm env Γ (B →ₒ A) :=
  Thm.iffE2 hA hB h

theorem TyOKT_forallE_elim {encA : Nat} {D B g γ : VExpr}
    (h : Thm env Γ (TyOKT encA (tagT 7 5 (pair D B)) g γ))
    (hD : Tm env Γ D := by otype) (hB : Tm env Γ B := by otype)
    (hg : Tm env Γ g := by otype) (hγ : Tm env Γ γ := by otype) :
    Thm env Γ (TyOKT encA D g γ) ∧
    Thm env Γ (TyOKT encA B (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))) ∧
    Thm env Γ (flevelT B (S (pair (sub (flevelT D γ) (lit 1)) γ)) =ₒ lit 1 →ₒ
      BDeriv natT (fCtxT encA (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ)))
        (erT encA B (S (pair (sub (flevelT D γ) (lit 1)) γ)))
        (erT encA B (S (pair (sub (flevelT D γ) (lit 1)) γ))) (lit 1)) := by
  have hsp := (oiffE1 (TyOKT_forallE_iff hD hB hg hγ)).mp h
  exact ⟨oconjE1 hsp, oconjE1 (oconjE2 hsp), oconjE2 (oconjE2 hsp)⟩

theorem TyOKT_lam_elim {encA : Nat} {D b g γ : VExpr}
    (h : Thm env Γ (TyOKT encA (tagT 7 4 (pair D b)) g γ))
    (hD : Tm env Γ D := by otype) (hb : Tm env Γ b := by otype)
    (hg : Tm env Γ g := by otype) (hγ : Tm env Γ γ := by otype) :
    Thm env Γ (TyOKT encA D g γ) ∧
    Thm env Γ (TyOKT encA b (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))) := by
  have hsp := (oiffE1 (TyOKT_lam_iff hD hb hg hγ)).mp h
  exact ⟨oconjE1 hsp, oconjE2 hsp⟩

theorem oconjI {A B : VExpr} (h1 : Thm env Γ A) (h2 : Thm env Γ B)
    (hA : env.HasType Γ A (.sort .zero) := by otype)
    (hB : env.HasType Γ B (.sort .zero) := by otype) : Thm env Γ (A ∧ₒ B) :=
  Thm.conjI hA hB h1 h2

theorem TyOKT_forallE_intro {encA : Nat} {D B g γ : VExpr}
    (hD_ok : Thm env Γ (TyOKT encA D g γ))
    (hB_ok : Thm env Γ (TyOKT encA B (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))))
    (hB_ty : Thm env Γ (flevelT B (S (pair (sub (flevelT D γ) (lit 1)) γ)) =ₒ lit 1 →ₒ
      BDeriv natT (fCtxT encA (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ)))
        (erT encA B (S (pair (sub (flevelT D γ) (lit 1)) γ)))
        (erT encA B (S (pair (sub (flevelT D γ) (lit 1)) γ))) (lit 1)))
    (hD : Tm env Γ D := by otype) (hB : Tm env Γ B := by otype)
    (hg : Tm env Γ g := by otype) (hγ : Tm env Γ γ := by otype) :
    Thm env Γ (TyOKT encA (tagT 7 5 (pair D B)) g γ) :=
  (oiffE2 (TyOKT_forallE_iff hD hB hg hγ)).mp (oconjI hD_ok (oconjI hB_ok hB_ty))

theorem ble1_imax {u v : VExpr}
    (hu1 : Thm env Γ (le1T u =ₒ zero)) (hv1 : Thm env Γ (le1T v =ₒ zero))
    (hu : Tm env Γ u := by otype) (hv : Tm env Γ v := by otype) :
    Thm env Γ (le1T (tagT 4 3 (pair u v)) =ₒ zero) :=
  le1T_imax_of_le1 hu hv hu1 hv1

theorem bEl_ty {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {g B : VExpr}
    (hB : Thm env Γ (BDeriv natT g B B (lit 1)))
    (hg : Tm env Γ g := by otype) (hBT : Tm env Γ B := by otype) :
    Thm env Γ (BDeriv natT g (ElT (encExpr A) B) (ElT (encExpr A) B) (lit 1)) :=
  BDeriv_ElT_ty hA hg hBT hB

theorem bEl_defeq {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {g B1 B2 : VExpr}
    (hB : Thm env Γ (BDeriv natT g B1 B2 (lit 1)))
    (hg : Tm env Γ g := by otype) (hB1 : Tm env Γ B1 := by otype) (hB2 : Tm env Γ B2 := by otype) :
    Thm env Γ (BDeriv natT g (ElT (encExpr A) B1) (ElT (encExpr A) B2) (lit 1)) :=
  BDeriv_ElT_defeq hA hg hB1 hB2 hB

theorem binhab_intro {g e T : VExpr}
    (hd : Thm env Γ (BDeriv natT g e e T))
    (hg : Tm env Γ g := by otype) (he : Tm env Γ e := by otype) (hT : Tm env Γ T := by otype) :
    Thm env Γ (BInhabT g T) :=
  BInhabT_intro hg he hT hd

theorem binhab_defeq {g u A B : VExpr}
    (hAB : Thm env Γ (BDeriv natT g A B (tagT 7 1 u)))
    (hinh : Thm env Γ (BInhabT g A))
    (hg : Tm env Γ g := by otype) (hu : Tm env Γ u := by otype)
    (hA : Tm env Γ A := by otype) (hB : Tm env Γ B := by otype) :
    Thm env Γ (BInhabT g B) :=
  BInhabT_defeq hg hu hA hB hAB hinh

private theorem bcongr {T : Tables} {g g' e1 e1' e2 e2' A A' : VExpr}
    (eg : Thm env Γ (g =ₒ g')) (ee1 : Thm env Γ (e1 =ₒ e1'))
    (ee2 : Thm env Γ (e2 =ₒ e2')) (eA : Thm env Γ (A =ₒ A'))
    (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (hg' : Tm env Γ g' := by otype)
    (he1 : Tm env Γ e1 := by otype) (he1' : Tm env Γ e1' := by otype)
    (he2 : Tm env Γ e2 := by otype) (he2' : Tm env Γ e2' := by otype)
    (hA : Tm env Γ A := by otype) (hA' : Tm env Γ A' := by otype) :
    Thm env Γ (BDeriv T g' e1' e2' A') :=
  BDeriv.congr hg hg' he1 he1' he2 he2' hA hA' eg ee1 ee2 eA h

private theorem bcongr_ctx {T : Tables} {g g' e1 e2 A : VExpr}
    (eg : Thm env Γ (g =ₒ g')) (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (hg' : Tm env Γ g' := by otype)
    (he1 : Tm env Γ e1 := by otype) (he2 : Tm env Γ e2 := by otype)
    (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv T g' e1 e2 A) :=
  BDeriv.congr hg hg' he1 he1 he2 he2 hA hA eg (Thm.refl he1) (Thm.refl he2) (Thm.refl hA) h

theorem bctx_conv0 {g D1 D2 u e1 e2 B : VExpr}
    (hD : Thm env Γ (BDeriv natT g D1 D2 (tagT 7 1 u)))
    (hd : Thm env Γ (BDeriv natT (insCtxT D1 g zero) e1 e2 B))
    (hg : Tm env Γ g := by otype) (hD1 : Tm env Γ D1 := by otype) (hD2 : Tm env Γ D2 := by otype)
    (hu : Tm env Γ u := by otype) (he1 : Tm env Γ e1 := by otype) (he2 : Tm env Γ e2 := by otype)
    (hB : Tm env Γ B := by otype) :
    Thm env Γ (BDeriv natT (insCtxT D2 g zero) e1 e2 B) :=
  BDeriv.ctx_conv hg hD1 hD2 hu Obj.zeroTy he1 he2 hB (zero_le (by otype))
    (bcongr_ctx (osymm (dropLvlT_zero hg)) hD) hd

theorem bcongr_ty {T : Tables} {g e1 e2 A A' : VExpr}
    (eA : Thm env Γ (A =ₒ A')) (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (he1 : Tm env Γ e1 := by otype)
    (he2 : Tm env Γ e2 := by otype) (hA : Tm env Γ A := by otype)
    (hA' : Tm env Γ A' := by otype) :
    Thm env Γ (BDeriv T g e1 e2 A') :=
  BDeriv.congr hg hg he1 he1 he2 he2 hA hA' (Thm.refl hg) (Thm.refl he1) (Thm.refl he2) eA h

private theorem bcongr_tmt {T : Tables} {g e1 e1' e2 e2' A A' : VExpr}
    (ee1 : Thm env Γ (e1 =ₒ e1')) (ee2 : Thm env Γ (e2 =ₒ e2')) (eA : Thm env Γ (A =ₒ A'))
    (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype)
    (he1 : Tm env Γ e1 := by otype) (he1' : Tm env Γ e1' := by otype)
    (he2 : Tm env Γ e2 := by otype) (he2' : Tm env Γ e2' := by otype)
    (hA : Tm env Γ A := by otype) (hA' : Tm env Γ A' := by otype) :
    Thm env Γ (BDeriv T g e1' e2' A') :=
  BDeriv.congr hg hg he1 he1' he2 he2' hA hA' (Thm.refl hg) ee1 ee2 eA h

private theorem bsymm {T : Tables} {g e1 e2 A : VExpr}
    (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (he1 : Tm env Γ e1 := by otype)
    (he2 : Tm env Γ e2 := by otype) (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv T g e2 e1 A) :=
  BDeriv.symm hg he2 he1 hA h

private theorem btrans {T : Tables} {g e1 e2 e3 A : VExpr}
    (h1 : Thm env Γ (BDeriv T g e1 e2 A)) (h2 : Thm env Γ (BDeriv T g e2 e3 A))
    (hg : Tm env Γ g := by otype) (he1 : Tm env Γ e1 := by otype)
    (he2 : Tm env Γ e2 := by otype) (he3 : Tm env Γ e3 := by otype)
    (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv T g e1 e3 A) :=
  BDeriv.trans hg he1 he2 he3 hA h1 h2

private theorem bweak1 {g e1 e2 A D k : VExpr}
    (hD : Tm env Γ D) (hk : Tm env Γ k)
    (hd : Thm env Γ (BDeriv natT g e1 e2 A))
    (hg : Tm env Γ g := by otype) (he1 : Tm env Γ e1 := by otype)
    (he2 : Tm env Γ e2 := by otype) (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv natT (insCtxT D g k) (liftT (lit 1) e1 k) (liftT (lit 1) e2 k) (liftT (lit 1) A k)) :=
  BDeriv.weak1 natT_consts_closed natT_rules_closed hg he1 he2 hA hD hk hd

private theorem binst0 {g D e1 e2 B a : VExpr}
    (h1 : Thm env Γ (BDeriv natT (S (pair D g)) e1 e2 B))
    (h2 : Thm env Γ (BDeriv natT g a a D))
    (hg : Tm env Γ g := by otype) (hD : Tm env Γ D := by otype)
    (he1 : Tm env Γ e1 := by otype) (he2 : Tm env Γ e2 := by otype)
    (hB : Tm env Γ B := by otype) (ha : Tm env Γ a := by otype) :
    Thm env Γ (BDeriv natT g (instT e1 a zero) (instT e2 a zero) (instT B a zero)) :=
  BDeriv.inst0 natT_consts_closed natT_rules_closed hg hD he1 he2 hB ha h1 h2

private theorem bbvar {T : Tables} {g i A : VExpr}
    (hlook : Thm env Γ (lookT g i =ₒ S A))
    (hg : Tm env Γ g := by otype) (hi : Tm env Γ i := by otype) (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv T g (tagT 7 0 i) (tagT 7 0 i) A) :=
  BDeriv.bvar hg hi hA hlook

private theorem bdefeqDF {T : Tables} {g u A B e1 e2 : VExpr}
    (h1 : Thm env Γ (BDeriv T g A B (tagT 7 1 u)))
    (h2 : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (hu : Tm env Γ u := by otype)
    (hA : Tm env Γ A := by otype) (hB : Tm env Γ B := by otype)
    (he1 : Tm env Γ e1 := by otype) (he2 : Tm env Γ e2 := by otype) :
    Thm env Γ (BDeriv T g e1 e2 B) :=
  BDeriv.defeqDF hg hu hA hB he1 he2 h1 h2

theorem bappDF {T : Tables} {g A B f f' a a' : VExpr}
    (h1 : Thm env Γ (BDeriv T g f f' (tagT 7 5 (pair A B))))
    (h2 : Thm env Γ (BDeriv T g a a' A))
    (hg : Tm env Γ g := by otype) (hA : Tm env Γ A := by otype) (hB : Tm env Γ B := by otype)
    (hf : Tm env Γ f := by otype) (hf' : Tm env Γ f' := by otype)
    (ha : Tm env Γ a := by otype) (ha' : Tm env Γ a' := by otype) :
    Thm env Γ (BDeriv T g (tagT 7 3 (pair f a)) (tagT 7 3 (pair f' a')) (instT B a zero)) :=
  BDeriv.appDF hg hA hB hf hf' ha ha' h1 h2

private theorem bforallEDF {T : Tables} {g u v A A' B B' : VExpr}
    (hlu : Thm env Γ (le1T u =ₒ zero)) (hlv : Thm env Γ (le1T v =ₒ zero))
    (h1 : Thm env Γ (BDeriv T g A A' (tagT 7 1 u)))
    (h2 : Thm env Γ (BDeriv T (S (pair A g)) B B' (tagT 7 1 v)))
    (hg : Tm env Γ g := by otype) (hu : Tm env Γ u := by otype) (hv : Tm env Γ v := by otype)
    (hA : Tm env Γ A := by otype) (hA' : Tm env Γ A' := by otype)
    (hB : Tm env Γ B := by otype) (hB' : Tm env Γ B' := by otype) :
    Thm env Γ (BDeriv T g (tagT 7 5 (pair A B)) (tagT 7 5 (pair A' B')) (tagT 7 1 (tagT 4 3 (pair u v)))) :=
  BDeriv.forallEDF hg hu hv hA hA' hB hB' hlu hlv h1 h2

theorem bpi_prop {g D1 D2 B1 B2 u : VExpr}
    (hlu : Thm env Γ (le1T u =ₒ zero))
    (hD : Thm env Γ (BDeriv natT g D1 D2 (tagT 7 1 u)))
    (hB : Thm env Γ (BDeriv natT (S (pair D1 g)) B1 B2 (lit 1)))
    (hg : Tm env Γ g := by otype) (hD1 : Tm env Γ D1 := by otype) (hD2 : Tm env Γ D2 := by otype)
    (hB1 : Tm env Γ B1 := by otype) (hB2 : Tm env Γ B2 := by otype) (hu : Tm env Γ u := by otype) :
    Thm env Γ (BDeriv natT g (tagT 7 5 (pair D1 B1)) (tagT 7 5 (pair D2 B2)) (lit 1)) :=
  BDeriv_pi_prop hg hD1 hD2 hB1 hB2 hu hlu hD hB

theorem TyOKT_const {encA : Nat} {c ls g γ : VExpr}
    (hc : Tm env Γ c) (hls : Tm env Γ ls) (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (TyOKT encA (tagT 7 2 (pair c ls)) g γ) :=
  TyOKT_const_raw (by otype) hg hγ

theorem TyOKT_nat {encA : Nat} {g γ : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (TyOKT encA (numT (encExpr nat)) g γ) := by
  unfold nat; orw_ [numT_enc_const ``Nat []]; exact TyOKT_const (by otype) (by otype) hg hγ

theorem TyOKT_zero {encA : Nat} {g γ : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (TyOKT encA (numT (encExpr Incomplete.zero)) g γ) := by
  unfold Incomplete.zero; orw_ [numT_enc_const ``Nat.zero []]; exact TyOKT_const (by otype) (by otype) hg hγ

theorem TyOKT_succ {encA : Nat} {g γ : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (TyOKT encA (numT (encExpr Incomplete.succ)) g γ) := by
  unfold Incomplete.succ; orw_ [numT_enc_const ``Nat.succ []]; exact TyOKT_const (by otype) (by otype) hg hγ

theorem flevelT_sort_eq_succ {u γ : VExpr}
    (hu : Tm env Γ u) (hγ : Tm env Γ γ) (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (flevelT (tagT 7 1 u) γ =ₒ S (levT u)) := by
  have hd := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp hle
  refine Thm.disjEH (by otype) (by otype) (by otype) hd
    (fun h1 => by
      onorm_c at h1 ⊢
      orw_ [flevelT_sort (by otype) (by otype), h1, lit_sub 1 1, zero_add (litTy 2)]; orefl)
    (fun h2 => by
      onorm_c at h2 ⊢
      orw_ [flevelT_sort (by otype) (by otype), h2, lit_sub 2 1, add_lit 1 2]; orefl)

theorem ifzT_lit1 {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Thm env Γ (ifzT (lit 1) a b =ₒ b) :=
  ifzT_succ Obj.zeroTy ha hb

theorem ifzT_lit2 {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Thm env Γ (ifzT (lit 2) a b =ₒ b) :=
  ifzT_succ (litTy 1) ha hb

theorem erT_forallE_11 {encA : Nat} {D B γ : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ)
    (hD0 : Thm env Γ (sub (flevelT D γ) (lit 1) =ₒ zero))
    (hB1 : Thm env Γ (flevelT B (S (pair zero γ)) =ₒ lit 1)) :
    Thm env Γ (erT encA (tagT 7 5 (pair D B)) γ =ₒ
      tagT 7 5 (pair (ElT encA (erT encA D γ)) (ElT encA (erT encA B (S (pair zero γ)))))) := by
  have hB1' : Thm env Γ (flevelT B (S (pair (sub (flevelT D γ) (lit 1)) γ)) =ₒ lit 1) := by
    orw_ [hD0]; exact hB1
  orw_ [erT_forallE hD hB hγ, hB1', ifzT_lit1, lit_sub 1 1, ifzT_zero, hD0, ifzT_zero]

theorem erT_forallE_21 {encA : Nat} {D B γ k : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) (hk : Tm env Γ k)
    (hDk : Thm env Γ (sub (flevelT D γ) (lit 1) =ₒ S k))
    (hB1 : Thm env Γ (flevelT B (S (pair (sub (flevelT D γ) (lit 1)) γ)) =ₒ lit 1)) :
    Thm env Γ (erT encA (tagT 7 5 (pair D B)) γ =ₒ
      tagT 7 5 (pair (erT encA D γ) (ElT encA (erT encA B (S (pair (sub (flevelT D γ) (lit 1)) γ)))))) := by
  orw_ [erT_forallE hD hB hγ, hB1, ifzT_lit1, lit_sub 1 1, ifzT_zero, hDk, ifzT_succ]

theorem erT_forallE_21' {encA : Nat} {D B γ k : VExpr}
    (hDk : Thm env Γ (sub (flevelT D γ) (lit 1) =ₒ S k))
    (hB1 : Thm env Γ (flevelT B (S (pair (sub (flevelT D γ) (lit 1)) γ)) =ₒ lit 1))
    (hD : Tm env Γ D := by otype) (hB : Tm env Γ B := by otype)
    (hγ : Tm env Γ γ := by otype) (hk : Tm env Γ k := by otype) :
    Thm env Γ (erT encA (tagT 7 5 (pair D B)) γ =ₒ
      tagT 7 5 (pair (erT encA D γ) (ElT encA (erT encA B (S (pair (sub (flevelT D γ) (lit 1)) γ)))))) :=
  erT_forallE_21 hD hB hγ hk hDk hB1

theorem numT_encList_consNums : ∀ (Δ : List VExpr),
    Thm env Γ (numT (encList encExpr Δ) =ₒ consNums (Δ.map encExpr) zero)
  | [] => numT_encList_nil encExpr
  | T :: Δ => by
    simp only [List.map_cons, consNums]
    orw_ [numT_encList_cons encExpr T Δ, numT_encList_consNums Δ]

theorem insCtxT_consNums {D g : VExpr} (hD : Tm env Γ D) (hg : Tm env Γ g) :
    ∀ (Δ : List VExpr), ClosedPrefix Δ →
      Thm env Γ (insCtxT D (consNums (Δ.map encExpr) g) (lit Δ.length) =ₒ consNums (Δ.map encExpr) (S (pair D g)))
  | [], _ => by
    simp only [List.length_nil, lit_zero, List.map_nil, consNums]
    exact insCtxT_zero hD hg
  | T :: Δ, ⟨hTcl, hΔ⟩ => by
    simp only [List.length_cons, List.map_cons, consNums]
    rw [lit_eq_succ (j := Δ.length)]
    have hlt := liftT_closed_expr (env := env) (Γ := Γ) T Δ.length hTcl (litTy 1) (litTy Δ.length) (le_refl (litTy Δ.length))
    orw_ [insCtxT_cons_succ, hlt, insCtxT_consNums hD hg Δ hΔ]

/-- Lift any concrete external `BDefEq natEnv Δ e1 e2 A` (with closed prefix `Δ` and
`e1, e2, A` closed under `Δ.length`) into `BDeriv natT (consNums (Δ.map encExpr) g)` for ANY object context `g`! -/
theorem BDeriv.of_closed_prefix {Δ : List VExpr} {e1 e2 A : VExpr}
    (hΔ : ClosedPrefix Δ) (h1cl : e1.ClosedN Δ.length) (h2cl : e2.ClosedN Δ.length) (hAcl : A.ClosedN Δ.length)
    (h : BDefEq natEnv Δ e1 e2 A) {g : VExpr} (hg : Tm env Γ g) :
    Thm env Γ (BDeriv natT (consNums (Δ.map encExpr) g) (numT (encExpr e1)) (numT (encExpr e2)) (numT (encExpr A))) := by
  have hc_congr : ∀ c : Cert, c.check natT.env 0 natT.deciders = c.check natEnv 0 natT.deciders :=
    Cert.check_congr (fun n => (natEnv_tables.consts n).symm) (fun n => (natEnv_tables.inducts n).symm) 0 _
  obtain ⟨c, hk, hb, hj⟩ := Cert.check_bcomplete (Tables.deciders_spec natEnv_tables) h
  have hcert_num : certNum natT (fun _ => true) (encCert c) = 0 := by
    simp only [certNum, decCert_enc, Cert.usesOnly_all, Bool.true_and, hc_congr, hk, ite_true]
  have hleaf_num : leafNum (encCert c) = 0 :=
    leafNum_eq_zero.2 (by rw [decCert_enc]; exact hb)
  have hj_num : fld 0 (encCert c / 16) =
      pair (encList encExpr Δ) (pair (encExpr e1) (pair (encExpr e2) (encExpr A))) := by
    rw [j_enc, hj]; rfl
  have hcert : Thm env Γ (certT natT (fun _ => true) (numT (encCert c)) =ₒ zero) := by
    have h0 := ev_lits (env := env) (Γ := Γ) (certC natT (fun _ => true)) [encCert c]
    rw [certC_computes (T := natT) (fun _ => true), show ([encCert c] : List Nat).getD 0 0 = encCert c from rfl, hcert_num] at h0
    simp only [List.map_cons, List.map_nil, lit_zero] at h0
    show Thm env Γ (ev (certC natT (fun _ => true)) [numT (encCert c)] =ₒ zero)
    orw_ [numT_lit, h0]
  have hleaf : Thm env Γ (leafT (numT (encCert c)) =ₒ zero) := by
    have h0 := ev_lits (env := env) (Γ := Γ) leafC [encCert c]
    rw [leafC_computes, show ([encCert c] : List Nat).getD 0 0 = encCert c from rfl, hleaf_num] at h0
    simp only [List.map_cons, List.map_nil, lit_zero] at h0
    show Thm env Γ (ev leafC [numT (encCert c)] =ₒ zero)
    orw_ [numT_lit, h0]
  have hj_obj : Thm env Γ (jT (numT (encCert c)) =ₒ
      judgT (consNums (Δ.map encExpr) zero) (numT (encExpr e1)) (numT (encExpr e2)) (numT (encExpr A))) := by
    have hL := ev_lits (env := env) (Γ := Γ) jC [encCert c]
    have hR := ev_lits (env := env) (Γ := Γ) (judgC (var 0) (var 1) (var 2) (var 3))
      [encList encExpr Δ, encExpr e1, encExpr e2, encExpr A]
    simp only [eval_jC, eval_judgC, eval_var, List.getD_cons_zero, List.getD_cons_succ,
      List.map_cons, List.map_nil] at hL hR
    rw [hj_num] at hL
    have hL' : Thm env Γ (jT (numT (encCert c)) =ₒ
        lit (pair (encList encExpr Δ) (pair (encExpr e1) (pair (encExpr e2) (encExpr A))))) := by
      have h1 : Thm env Γ (ev jC [numT (encCert c)] =ₒ jT (numT (encCert c))) := by
        simp only [jC, xC, jT]
        orw_ [ev_fldC (by otype), ev_divC (by otype), ← div_eq]
      orw_ [← h1, numT_lit, hL]
    have hR' : Thm env Γ (judgT (consNums (Δ.map encExpr) zero) (numT (encExpr e1)) (numT (encExpr e2)) (numT (encExpr A)) =ₒ
        lit (pair (encList encExpr Δ) (pair (encExpr e1) (pair (encExpr e2) (encExpr A))))) := by
      have h1 : Thm env Γ (ev (judgC (var 0) (var 1) (var 2) (var 3))
          [lit (encList encExpr Δ), lit (encExpr e1), lit (encExpr e2), lit (encExpr A)] =ₒ
          judgT (consNums (Δ.map encExpr) zero) (numT (encExpr e1)) (numT (encExpr e2)) (numT (encExpr A))) := by
        have h2 := ev_judgC (env := env) (Γ := Γ) (p := var 0) (q := var 1) (r := var 2) (s := var 3)
          (l := [lit (encList encExpr Δ), lit (encExpr e1), lit (encExpr e2), lit (encExpr A)]) (by otype)
        simp only [obj_simp] at h2
        orw_ [h2, ← numT_lit (encList encExpr Δ), numT_encList_consNums Δ,
              ← numT_lit (encExpr e1), ← numT_lit (encExpr e2), ← numT_lit (encExpr A)]
      orw_ [← h1, hR]
    orw_ [hL', ← hR']
  have hd0 : Thm env Γ (BDeriv natT (consNums (Δ.map encExpr) zero) (numT (encExpr e1)) (numT (encExpr e2)) (numT (encExpr A))) :=
    BDeriv.intro (by otype) (by otype) (by otype) (by otype) (by otype) hcert hleaf hj_obj
  -- Generalize over all tail contexts `g'` by strong induction on `g'`:
  have hall : Thm env Γ (∀ₒ g', BDeriv natT (consNums (Δ.map encExpr) g') (numT (encExpr e1)) (numT (encExpr e2)) (numT (encExpr A))) := by
    refine Thm.sind (P := BDeriv natT (consNums (Δ.map encExpr) (.bvar 0)) (numT (encExpr e1)) (numT (encExpr e2)) (numT (encExpr A)))
      (by otype) ?_
    unfold below; onorm_c
    ointro_c ih
    let Γih := (fun {Γ} (_ : Thm env Γ _) => Γ) ih
    refine cases_zero_succ (by otype : Tm env Γih (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hz
      olift_c hd0
      let Γz := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
      have hctx : Thm env Γz (consNums (Δ.map encExpr) zero =ₒ consNums (Δ.map encExpr) (.bvar 2)) := by
        orw_ [hz]
      exact bcongr_ctx hctx hd0
    · ointro_c; ointro_c hS
      olift_c ih
      let ΓS := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
      have hgp := eq_succ_pair_of_eq_succ (by otype : Tm env ΓS (.bvar 3)) (by otype) hS
      have hlt : Thm env ΓS (snd (.bvar 1) <ₒ .bvar 3) := by
        orw_ [hgp]; exact lt_succ_pair_right (by otype) (by otype)
      have s := Thm.allE ih (by otype : Tm env ΓS (snd (.bvar 1))); onorm_c at s
      have hprev := s.mp hlt
      have hw := bweak1 (by otype : Tm env ΓS (fst (.bvar 1))) (litTy Δ.length) hprev
      have hctx : Thm env ΓS (insCtxT (fst (.bvar 1)) (consNums (Δ.map encExpr) (snd (.bvar 1))) (lit Δ.length) =ₒ consNums (Δ.map encExpr) (.bvar 3)) := by
        orw_ [insCtxT_consNums (by otype) (by otype) Δ hΔ, ← hgp]
      exact bcongr hctx
        (liftT_closed_expr (env := env) e1 Δ.length h1cl (litTy 1) (litTy Δ.length) (le_refl (litTy Δ.length)))
        (liftT_closed_expr (env := env) e2 Δ.length h2cl (litTy 1) (litTy Δ.length) (le_refl (litTy Δ.length)))
        (liftT_closed_expr (env := env) A Δ.length hAcl (litTy 1) (litTy Δ.length) (le_refl (litTy Δ.length))) hw
  have s := Thm.allE hall hg; onorm_c at s; exact s

private theorem El_closedN {A P : VExpr} {k : Nat} (hAc : A.ClosedN 0) (hP : P.ClosedN k) :
    (Friedman.El A P).ClosedN k := by
  unfold Friedman.El Obj.imp
  rw [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)]
  exact ⟨⟨hP, hAc.mono (Nat.zero_le _)⟩, hAc.mono (Nat.zero_le _)⟩

private theorem er_closedN {A : VExpr} (hAc : A.ClosedN 0) :
    ∀ (e : VExpr) (ks : List Nat) (k : Nat), e.ClosedN k → (Friedman.er A ks e).ClosedN k
  | .bvar i, ks, k, hi => by
    simp only [Friedman.er]
    split
    · exact (show trueI.ClosedN 0 by simp [trueI, VExpr.ClosedN]).mono (Nat.zero_le _)
    · exact hi
  | .sort _, _, _, _ => trivial
  | .const _ _, ks, k, _ => by
    simp only [Friedman.er]
    split
    · exact (show trueI.ClosedN 0 by simp [trueI, VExpr.ClosedN]).mono (Nat.zero_le _)
    · trivial
  | .app f a, ks, k, ⟨hf, ha⟩ => by
    simp only [Friedman.er]
    split
    · exact (show trueI.ClosedN 0 by simp [trueI, VExpr.ClosedN]).mono (Nat.zero_le _)
    · exact ⟨er_closedN hAc f ks k hf, er_closedN hAc a ks k ha⟩
  | .lam D b, ks, k, ⟨hD, hb⟩ => by
    simp only [Friedman.er]
    split
    · exact (show trueI.ClosedN 0 by simp [trueI, VExpr.ClosedN]).mono (Nat.zero_le _)
    · split
      · exact ⟨(show trueS.ClosedN 0 by simp [trueS, VExpr.ClosedN]).mono (Nat.zero_le _),
               er_closedN hAc b _ (k + 1) hb⟩
      · exact ⟨er_closedN hAc D ks k hD, er_closedN hAc b _ (k + 1) hb⟩
  | .forallE D B, ks, k, ⟨hD, hB⟩ => by
    simp only [Friedman.er]
    split
    · exact (show trueI.ClosedN 0 by simp [trueI, VExpr.ClosedN]).mono (Nat.zero_le _)
    · split
      · split
        · exact ⟨El_closedN hAc (er_closedN hAc D ks k hD), El_closedN hAc (er_closedN hAc B _ (k + 1) hB)⟩
        · exact ⟨er_closedN hAc D ks k hD, El_closedN hAc (er_closedN hAc B _ (k + 1) hB)⟩
      · split
        · exact ⟨(show trueS.ClosedN 0 by simp [trueS, VExpr.ClosedN]).mono (Nat.zero_le _),
                 er_closedN hAc B _ (k + 1) hB⟩
        · exact ⟨er_closedN hAc D ks k hD, er_closedN hAc B _ (k + 1) hB⟩
  | .proj _ _ e, ks, k, he => by
    simp only [Friedman.er]
    split
    · exact (show trueI.ClosedN 0 by simp [trueI, VExpr.ClosedN]).mono (Nat.zero_le _)
    · exact er_closedN hAc e ks k he

private theorem fCtx_length (A : VExpr) : ∀ (ks : List Nat) (Δ : List VExpr),
    Δ.length = ks.length → (Friedman.fCtx A ks Δ).length = Δ.length
  | [], [], _ => rfl
  | _ :: ks, _ :: Δ, h => by
    simp only [Friedman.fCtx, List.length_cons]
    exact congrArg (· + 1) (fCtx_length A ks Δ (Nat.succ.inj h))

private theorem ClosedPrefix_fCtx {A : VExpr} (hAc : A.ClosedN 0) :
    ∀ (ks : List Nat) (Δ : List VExpr), Δ.length = ks.length → ClosedPrefix Δ →
      ClosedPrefix (Friedman.fCtx A ks Δ)
  | [], [], _, _ => trivial
  | k :: ks, T :: Δ, hlen, ⟨hT, hΔ⟩ => by
    have hl' := Nat.succ.inj hlen
    simp only [Friedman.fCtx, ClosedPrefix, fCtx_length A ks Δ hl']
    refine ⟨?_, ClosedPrefix_fCtx hAc ks Δ hl' hΔ⟩
    split
    · exact El_closedN hAc (er_closedN hAc T ks Δ.length hT)
    · exact er_closedN hAc T ks Δ.length hT

theorem fCtxT_consNums_consLits {A : VExpr} (hAc : A.ClosedN 0) {g γ : VExpr}
    (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    ∀ (Δ : List VExpr) (ks : List Nat), Δ.length = ks.length → ClosedPrefix Δ →
      (∀ T ∈ Δ, ConstLevelsWF T) →
      Thm env Γ (fCtxT (encExpr A) (consNums (Δ.map encExpr) g) (consLits ks γ) =ₒ
        consNums ((Friedman.fCtx A ks Δ).map encExpr) (fCtxT (encExpr A) g γ))
  | [], [], _, _, _ => Thm.refl (by otype)
  | T :: Δ, k :: ks, hlen, ⟨hT, hΔ⟩, hWF => by
    have hl' := Nat.succ.inj hlen
    have hWFT : ConstLevelsWF T := hWF T List.mem_cons_self
    have hWFΔ : ∀ U ∈ Δ, ConstLevelsWF U := fun U hU => hWF U (List.mem_cons_of_mem _ hU)
    have ih := fCtxT_consNums_consLits hAc hg hγ Δ ks hl' hΔ hWFΔ
    have herT := erT_of_expr (env := env) (Γ := Γ) hAc T ks (hl' ▸ hT) hWFT hγ
    simp only [List.map_cons, consNums, consLits, Friedman.fCtx]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [↓reduceIte, lit_zero]
      orw_ [fCtxT_cons, ifzT_zero, herT, ← numT_enc_El hAc, ih]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [lit_eq_succ (j := m)]
      orw_ [fCtxT_cons, ifzT_succ (litTy m), herT, ih]

/-- Lift any concrete `Friedman.TyOK A Δ ks e` directly into `TyOKT (encExpr A)` over
`(consNums (Δ.map encExpr) g, consLits ks γ)` for ANY object tail `(g, γ)`! -/
theorem TyOKT_of_closed {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {g γ : VExpr}
    (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    ∀ (e : VExpr) (Δ : List VExpr) (ks : List Nat),
      Δ.length = ks.length → ClosedPrefix Δ → (∀ T ∈ Δ, ConstLevelsWF T) →
      e.ClosedN Δ.length → ConstLevelsWF e → Friedman.TyOK A Δ ks e →
      Thm env Γ (TyOKT (encExpr A) (numT (encExpr e)) (consNums (Δ.map encExpr) g) (consLits ks γ))
  | .bvar i, Δ, ks, _, _, _, _, _, _ => by
    orw_ [numT_enc_bvar_mul i]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype)
  | .sort l, Δ, ks, _, _, _, _, _, _ => by
    orw_ [numT_enc_sort l]; exact TyOKT_sort (by otype) (by otype) (by otype)
  | .const c ls, Δ, ks, _, _, _, _, _, _ => by
    orw_ [numT_enc_const c ls]; exact TyOKT_const (by otype) (by otype) (by otype) (by otype)
  | .app f a, Δ, ks, hlen, hΔ, hWFΔ, ⟨hf, ha⟩, ⟨hWFf, hWFa⟩, ⟨hokf, hoka⟩ => by
    orw_ [numT_enc_app f a]
    exact (Thm.iffE2 (by otype) (by otype) (TyOKT_app_iff (by otype) (by otype) (by otype) (by otype))).mp
      (Thm.conjI (by otype) (by otype)
        (TyOKT_of_closed hA hg hγ f Δ ks hlen hΔ hWFΔ hf hWFf hokf)
        (TyOKT_of_closed hA hg hγ a Δ ks hlen hΔ hWFΔ ha hWFa hoka))
  | .proj s i e, Δ, ks, hlen, hΔ, hWFΔ, he, hWFe, hoke => by
    orw_ [numT_enc_proj s i e]
    exact (Thm.iffE2 (by otype) (by otype) (TyOKT_proj_iff (by otype) (by otype) (by otype) (by otype) (by otype))).mp
      (TyOKT_of_closed hA hg hγ e Δ ks hlen hΔ hWFΔ he hWFe hoke)
  | .lam D b, Δ, ks, hlen, hΔ, hWFΔ, ⟨hD, hb⟩, ⟨hWFD, hWFb⟩, ⟨hokD, hokb⟩ => by
    orw_ [numT_enc_lam D b]
    have hflD := flevelT_of_expr (env := env) (Γ := Γ) D ks (hlen ▸ hD) hWFD hγ
    have hokD' := TyOKT_of_closed hA hg hγ D Δ ks hlen hΔ hWFΔ hD hWFD hokD
    have hWF' : ∀ U ∈ (D :: Δ), ConstLevelsWF U := fun U hU => by
      rcases List.mem_cons.1 hU with rfl | hU'
      · exact hWFD
      · exact hWFΔ U hU'
    have hokb' := TyOKT_of_closed hA hg hγ b (D :: Δ) ((Friedman.flevel ks D - 1) :: ks)
      (by simp [hlen]) ⟨hD, hΔ⟩ hWF' hb hWFb hokb
    simp only [List.map_cons, consNums, consLits] at hokb'
    have hokb'' : Thm env Γ (TyOKT (encExpr A) (numT (encExpr b))
        (S (pair (numT (encExpr D)) (consNums (Δ.map encExpr) g)))
        (S (pair (sub (flevelT (numT (encExpr D)) (consLits ks γ)) (lit 1)) (consLits ks γ)))) := by
      orw_ [hflD, lit_sub (Friedman.flevel ks D) 1]; exact hokb'
    exact (Thm.iffE2 (by otype) (by otype) (TyOKT_lam_iff (by otype) (by otype) (by otype) (by otype))).mp
      (Thm.conjI (by otype) (by otype) hokD' hokb'')
  | .forallE D B, Δ, ks, hlen, hΔ, hWFΔ, ⟨hD, hB⟩, ⟨hWFD, hWFB⟩, ⟨hokD, hokB, hBty⟩ => by
    have hAc : A.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hA).1
    orw_ [numT_enc_forallE D B]
    have hflD := flevelT_of_expr (env := env) (Γ := Γ) D ks (hlen ▸ hD) hWFD hγ
    have hokD' := TyOKT_of_closed hA hg hγ D Δ ks hlen hΔ hWFΔ hD hWFD hokD
    let kD := Friedman.flevel ks D - 1
    have hWF' : ∀ U ∈ (D :: Δ), ConstLevelsWF U := fun U hU => by
      rcases List.mem_cons.1 hU with rfl | hU'
      · exact hWFD
      · exact hWFΔ U hU'
    have hokB' := TyOKT_of_closed hA hg hγ B (D :: Δ) (kD :: ks)
      (by simp [hlen]) ⟨hD, hΔ⟩ hWF' hB hWFB hokB
    simp only [List.map_cons, consNums, consLits] at hokB'
    have hokB'' : Thm env Γ (TyOKT (encExpr A) (numT (encExpr B))
        (S (pair (numT (encExpr D)) (consNums (Δ.map encExpr) g)))
        (S (pair (sub (flevelT (numT (encExpr D)) (consLits ks γ)) (lit 1)) (consLits ks γ)))) := by
      orw_ [hflD, lit_sub (Friedman.flevel ks D) 1]; exact hokB'
    have hBty_obj : Thm env Γ (flevelT (numT (encExpr B)) (S (pair (sub (flevelT (numT (encExpr D)) (consLits ks γ)) (lit 1)) (consLits ks γ))) =ₒ lit 1 →ₒ
        BDeriv natT (fCtxT (encExpr A) (S (pair (numT (encExpr D)) (consNums (Δ.map encExpr) g))) (S (pair (sub (flevelT (numT (encExpr D)) (consLits ks γ)) (lit 1)) (consLits ks γ))))
          (erT (encExpr A) (numT (encExpr B)) (S (pair (sub (flevelT (numT (encExpr D)) (consLits ks γ)) (lit 1)) (consLits ks γ))))
          (erT (encExpr A) (numT (encExpr B)) (S (pair (sub (flevelT (numT (encExpr D)) (consLits ks γ)) (lit 1)) (consLits ks γ)))) (lit 1)) := by
      ointro_c hfl1
      olift_c hflD
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hfl1
      have hγc : Tm env Γc γ.lift := weakNat hγ
      have hgc : Tm env Γc g.lift := weakNat hg
      have hflB := flevelT_of_expr (env := env) (Γ := Γc) B (kD :: ks) (by simpa [hlen] using hB) hWFB hγc
      simp only [consLits] at hflB
      orw_ [hflD, lit_sub (Friedman.flevel ks D) 1, hflB] at hfl1
      by_cases h1 : Friedman.flevel (kD :: ks) B = 1
      · have hBext := hBty h1
        have hcp := ClosedPrefix_fCtx hAc (kD :: ks) (D :: Δ) (by simp [hlen]) ⟨hD, hΔ⟩
        have hlenf : (Friedman.fCtx A (kD :: ks) (D :: Δ)).length = (D :: Δ).length :=
          fCtx_length A (kD :: ks) (D :: Δ) (by simp [hlen])
        have hBcl : (Friedman.er A (kD :: ks) B).ClosedN (Friedman.fCtx A (kD :: ks) (D :: Δ)).length := by
          rw [hlenf]; exact er_closedN hAc B (kD :: ks) (D :: Δ).length hB
        have hlift := BDeriv.of_closed_prefix hcp hBcl hBcl (show (VExpr.sort .zero).ClosedN _ from trivial)
          hBext (by otype : Tm env Γc (fCtxT (encExpr A) g.lift γ.lift))
        have hfc := fCtxT_consNums_consLits hAc hgc hγc (D :: Δ) (kD :: ks)
          (by simp [hlen]) ⟨hD, hΔ⟩ hWF'
        have herB := erT_of_expr (env := env) (Γ := Γc) hAc B (kD :: ks) (by simpa [hlen] using hB) hWFB hγc
        simp only [List.map_cons, consNums, consLits] at hfc herB
        have hctx_eq : Thm env Γc (consNums ((Friedman.fCtx A (kD :: ks) (D :: Δ)).map encExpr) (fCtxT (encExpr A) g.lift γ.lift) =ₒ
            fCtxT (encExpr A) (S (pair (numT (encExpr D)) (consNums (Δ.map encExpr) g.lift))) (S (pair (sub (flevelT (numT (encExpr D)) (consLits ks γ.lift)) (lit 1)) (consLits ks γ.lift)))) := by
          orw_ [hflD, lit_sub (Friedman.flevel ks D) 1, ← hfc]
        have htm_eq : Thm env Γc (numT (encExpr (Friedman.er A (kD :: ks) B)) =ₒ
            erT (encExpr A) (numT (encExpr B)) (S (pair (sub (flevelT (numT (encExpr D)) (consLits ks γ.lift)) (lit 1)) (consLits ks γ.lift)))) := by
          orw_ [hflD, lit_sub (Friedman.flevel ks D) 1, ← herB]
        exact bcongr hctx_eq htm_eq htm_eq numT_enc_sort0 hlift
      · exact Thm.exfalso ((lit_ne h1).mp hfl1) (by otype)
    exact (Thm.iffE2 (by otype) (by otype) (TyOKT_forallE_iff (by otype) (by otype) (by otype) (by otype))).mp
      (Thm.conjI (by otype) (by otype) hokD' (Thm.conjI (by otype) (by otype) hokB'' hBty_obj))

/-! ### Section 2: Concrete & Parametric Leaf Witnesses (`dneS`, `recTyT`, `iotaZero*T`, `iotaSucc*T`) -/

private theorem dneS_closed : dneS.ClosedN 0 := by
  simp [dneS, imp, neg, falseS, VExpr.lift, VExpr.liftN, liftVar, VExpr.ClosedN]

private theorem dneS_constWF : ConstLevelsWF dneS := by
  simp [dneS, imp, neg, falseS, VExpr.lift, VExpr.liftN, liftVar, ConstLevelsWF, VLevel.WF]

private theorem recTy0_closed : (recTy.instL [.zero]).ClosedN 0 := by
  simp [recTy, motiveTy, zeroTy, succTy, nat, Incomplete.zero, Incomplete.succ,
    VExpr.instL, VLevel.inst, VExpr.ClosedN]

private theorem recTy0_constWF : ConstLevelsWF (recTy.instL [.zero]) := by
  simp [recTy, motiveTy, zeroTy, succTy, nat, Incomplete.zero, Incomplete.succ,
    VExpr.instL, VLevel.inst, ConstLevelsWF, VLevel.WF]

private theorem iotaZero0_closed :
    (iotaZero.lhs.instL [.zero]).ClosedN 0 ∧
    (iotaZero.rhs.instL [.zero]).ClosedN 0 ∧
    (iotaZero.type.instL [.zero]).ClosedN 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [iotaZero, VExpr.lams, VExpr.foralls, VExpr.appN, recC, motiveTy, zeroTy, succTy,
      nat, Incomplete.zero, Incomplete.succ, VExpr.instL, VLevel.inst, VExpr.ClosedN]

private theorem iotaZero0_constWF :
    ConstLevelsWF (iotaZero.lhs.instL [.zero]) ∧
    ConstLevelsWF (iotaZero.rhs.instL [.zero]) ∧
    ConstLevelsWF (iotaZero.type.instL [.zero]) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [iotaZero, VExpr.lams, VExpr.foralls, VExpr.appN, recC, motiveTy, zeroTy, succTy,
      nat, Incomplete.zero, Incomplete.succ, VExpr.instL, VLevel.inst, ConstLevelsWF, VLevel.WF]

private theorem iotaSucc0_closed :
    (iotaSucc.lhs.instL [.zero]).ClosedN 0 ∧
    (iotaSucc.rhs.instL [.zero]).ClosedN 0 ∧
    (iotaSucc.type.instL [.zero]).ClosedN 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [iotaSucc, VExpr.lams, VExpr.foralls, VExpr.appN, recC, motiveTy, zeroTy, succTy,
      nat, Incomplete.zero, Incomplete.succ, VExpr.instL, VLevel.inst, VExpr.ClosedN]

private theorem iotaSucc0_constWF :
    ConstLevelsWF (iotaSucc.lhs.instL [.zero]) ∧
    ConstLevelsWF (iotaSucc.rhs.instL [.zero]) ∧
    ConstLevelsWF (iotaSucc.type.instL [.zero]) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [iotaSucc, VExpr.lams, VExpr.foralls, VExpr.appN, recC, motiveTy, zeroTy, succTy,
      nat, Incomplete.zero, Incomplete.succ, VExpr.instL, VLevel.inst, ConstLevelsWF, VLevel.WF]

/-- Extract `Friedman.TyOK A [] [] dneS`, `BDefEq` for `er A [] dneS : Prop`, and `Thm` for `El A (er A [] dneS)`. -/
private theorem ext_dne_data {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) :
    Friedman.TyOK A [] [] dneS ∧
    BDefEq natEnv [] (Friedman.er A [] dneS) (Friedman.er A [] dneS) (.sort .zero) ∧
    Thm (bounded natEnv) [] (Friedman.El A (Friedman.er A [] dneS)) := by
  have hd : BDefEq clEnv [] (.const dneName []) (.const dneName []) dneS := by
    have h := BDefEq.constDF (env := clEnv) (c := dneName) (ci := ⟨0, dneS⟩) (ls := []) (ls' := []) (Γ := [])
      (by simp [clEnv, withConst]) (fun _ h => nomatch h) (fun _ h => nomatch h) rfl .nil (fun _ h => nomatch h)
    simpa [dneS, imp, neg, falseS, VExpr.lift, VExpr.liftN, liftVar, VExpr.instL, VLevel.inst] using h
  have hmain := Friedman.friedman_main hA hd (Friedman.FCtxWF.nil A)
  have h0 : Friedman.flevel [] (.const dneName []) = 0 := by simp [Friedman.flevel, dneName]
  obtain ⟨hprf, hty⟩ := hmain.2.2.2 h0
  exact ⟨hmain.2.2.1, hty, hprf⟩

private theorem ext_rec0_data {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) :
    Friedman.TyOK A [] [] (recTy.instL [.zero]) ∧
    BDefEq natEnv [] (Friedman.er A [] (recTy.instL [.zero])) (Friedman.er A [] (recTy.instL [.zero])) (.sort .zero) ∧
    Thm (bounded natEnv) [] (Friedman.El A (Friedman.er A [] (recTy.instL [.zero]))) := by
  have hd : BDefEq clEnv [] (.const ``Nat.rec [.zero]) (.const ``Nat.rec [.zero]) (recTy.instL [.zero]) :=
    BDefEq.constDF (env := clEnv) (c := ``Nat.rec) (ci := ⟨1, recTy⟩) (ls := [.zero]) (ls' := [.zero]) (Γ := [])
      (by simp [clEnv, withConst, natEnv, envI, envR, VEnv.addDefEq, dneName])
      (fun _ h => by simp at h; subst h; trivial)
      (fun _ h => by simp at h; subst h; trivial)
      rfl (List.Forall₂.cons rfl .nil) (fun _ h => by simp at h; subst h; decide)
  have hmain := Friedman.friedman_main hA hd (Friedman.FCtxWF.nil A)
  have h0 : Friedman.flevel [] (.const ``Nat.rec [.zero]) = 0 := by simp [Friedman.flevel, VLevel.eval]
  obtain ⟨hprf, hty⟩ := hmain.2.2.2 h0
  exact ⟨hmain.2.2.1, hty, hprf⟩

private theorem ext_iotaZero0_data {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) :
    Friedman.TyOK A [] [] (iotaZero.lhs.instL [.zero]) ∧
    Friedman.TyOK A [] [] (iotaZero.rhs.instL [.zero]) ∧
    Friedman.TyOK A [] [] (iotaZero.type.instL [.zero]) ∧
    BDefEq natEnv [] (Friedman.er A [] (iotaZero.type.instL [.zero])) (Friedman.er A [] (iotaZero.type.instL [.zero])) (.sort .zero) ∧
    Thm (bounded natEnv) [] (Friedman.El A (Friedman.er A [] (iotaZero.type.instL [.zero]))) := by
  have hd : BDefEq clEnv [] (iotaZero.lhs.instL [.zero]) (iotaZero.rhs.instL [.zero]) (iotaZero.type.instL [.zero]) :=
    BDefEq.extra (env := clEnv) (df := iotaZero) (ls := [.zero]) (Γ := [])
      (by simp [clEnv, withConst, natEnv, envI, VEnv.addDefEq])
      (fun _ h => by simp at h; subst h; trivial)
      rfl (fun _ h => by simp at h; subst h; decide)
  have hmain := Friedman.friedman_main hA hd (Friedman.FCtxWF.nil A)
  have h0 : Friedman.flevel [] (iotaZero.lhs.instL [.zero]) = 0 := by
    simp [iotaZero, VExpr.lams, VExpr.appN, recC, motiveTy, zeroTy, succTy, nat, Incomplete.zero, Incomplete.succ,
      VExpr.instL, VLevel.inst, Friedman.flevel, VLevel.eval]
  obtain ⟨hprf, hty⟩ := hmain.2.2.2 h0
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hty, hprf⟩

private theorem ext_iotaSucc0_data {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) :
    Friedman.TyOK A [] [] (iotaSucc.lhs.instL [.zero]) ∧
    Friedman.TyOK A [] [] (iotaSucc.rhs.instL [.zero]) ∧
    Friedman.TyOK A [] [] (iotaSucc.type.instL [.zero]) ∧
    BDefEq natEnv [] (Friedman.er A [] (iotaSucc.type.instL [.zero])) (Friedman.er A [] (iotaSucc.type.instL [.zero])) (.sort .zero) ∧
    Thm (bounded natEnv) [] (Friedman.El A (Friedman.er A [] (iotaSucc.type.instL [.zero]))) := by
  have hd : BDefEq clEnv [] (iotaSucc.lhs.instL [.zero]) (iotaSucc.rhs.instL [.zero]) (iotaSucc.type.instL [.zero]) :=
    BDefEq.extra (env := clEnv) (df := iotaSucc) (ls := [.zero]) (Γ := [])
      (by simp [clEnv, withConst, natEnv, envI, VEnv.addDefEq])
      (fun _ h => by simp at h; subst h; trivial)
      rfl (fun _ h => by simp at h; subst h; decide)
  have hmain := Friedman.friedman_main hA hd (Friedman.FCtxWF.nil A)
  have h0 : Friedman.flevel [] (iotaSucc.lhs.instL [.zero]) = 0 := by
    simp [iotaSucc, VExpr.lams, VExpr.appN, recC, motiveTy, zeroTy, succTy, nat, Incomplete.zero, Incomplete.succ,
      VExpr.instL, VLevel.inst, Friedman.flevel, VLevel.eval]
  obtain ⟨hprf, hty⟩ := hmain.2.2.2 h0
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hty, hprf⟩

/-- `TyOKT` + `BInhabT` + `erT : Prop` for `dneS` in any `(g, γ)`. -/
theorem dneS_friedman_obj {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {g γ : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (TyOKT (encExpr A) (numT (encExpr dneS)) g γ) ∧
    Thm env Γ (BInhabT (fCtxT (encExpr A) g γ) (ElT (encExpr A) (erT (encExpr A) (numT (encExpr dneS)) γ))) ∧
    Thm env Γ (BDeriv natT (fCtxT (encExpr A) g γ) (erT (encExpr A) (numT (encExpr dneS)) γ) (erT (encExpr A) (numT (encExpr dneS)) γ) (lit 1)) := by
  have hAc : A.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  obtain ⟨hok, hty, ⟨e, he⟩⟩ := ext_dne_data hA
  have her := erT_of_expr (env := env) (Γ := Γ) hAc dneS [] dneS_closed dneS_constWF hγ
  simp only [consLits] at her
  have hT_cl : (Friedman.er A [] dneS).ClosedN 0 := er_closedN hAc dneS [] 0 dneS_closed
  have he_cl : e.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) he).1
  have hEl_cl : (Friedman.El A (Friedman.er A [] dneS)).ClosedN 0 := El_closedN hAc hT_cl
  have hty_obj := bcongr_tmt (osymm her) (osymm her) numT_enc_sort0
    (BDeriv.of_closed hT_cl hT_cl (show (VExpr.sort .zero).ClosedN 0 from trivial) hty (by otype : Tm env Γ (fCtxT (encExpr A) g γ)))
  have hprf_obj := BDeriv.of_closed he_cl he_cl hEl_cl he (by otype : Tm env Γ (fCtxT (encExpr A) g γ))
  have hEl_eq : Thm env Γ (numT (encExpr (Friedman.El A (Friedman.er A [] dneS))) =ₒ
      ElT (encExpr A) (erT (encExpr A) (numT (encExpr dneS)) γ)) := by
    orw_ [numT_enc_El hAc, her]
  refine ⟨?_, BInhabT_intro (by otype) (by otype) (by otype) (bcongr_ty hEl_eq hprf_obj), hty_obj⟩
  simpa only [List.map_nil, consNums, consLits] using
    TyOKT_of_closed hA hg hγ dneS [] [] rfl trivial (fun _ h => nomatch h) dneS_closed dneS_constWF hok

/-- When `levT u = lit 1`, `motiveTyT u` and `motiveTyT zero` are definitionally equal at sort `imax 1 (succ u)` in `natT`. -/
theorem BDeriv_motiveTy_conv {g u : VExpr} (hg : Tm env Γ g) (hu : Tm env Γ u)
    (hu1 : Thm env Γ (levT u =ₒ lit 1)) :
    Thm env Γ (BDeriv natT g (motiveTyT u) (motiveTyT zero) (tagT 7 1 (tagT 4 3 (pair (tagT 4 1 zero) (tagT 4 1 u))))) := by
  unfold motiveTyT
  have hnat_ty : Thm env Γ (BDeriv natT g (numT (encExpr nat)) (numT (encExpr nat)) (tagT 7 1 (tagT 4 1 zero))) := by
    have hcl : nat.ClosedN 0 := trivial
    have h := BDeriv.of_closed hcl hcl (show (VExpr.sort (.succ .zero)).ClosedN 0 from trivial) hasNat_natEnv.bnatT hg
    have hs1 : Thm env Γ (numT (encExpr (.sort (.succ .zero))) =ₒ tagT 7 1 (tagT 4 1 zero)) := by
      have h0 : encLevel .zero = 0 := rfl
      have h1 : encLevel (.succ .zero) = 4 * 0 + 1 := rfl
      orw_ [numT_enc_sort (.succ .zero)]
      have h2 := numT_tag (env := env) (Γ := Γ) (k := 4) (by decide) 0 1 (by decide)
      rw [← h1] at h2; orw_ [h2, numT_lit 0]
    exact bcongr_ty hs1 h
  have hsort_eq : Thm env Γ (BDeriv natT (S (pair (numT (encExpr nat)) g)) (tagT 7 1 u) (tagT 7 1 zero) (tagT 7 1 (tagT 4 1 u))) :=
    BDeriv.sortDF (by otype) hu Obj.zeroTy hu1 levT_zero
  exact bforallEDF (le1T_succ_of_lev1 Obj.zeroTy levT_zero) (le1T_succ_of_lev1 hu hu1) hnat_ty hsort_eq

private theorem motiveTyT_zero_eq :
    Thm env Γ (motiveTyT zero =ₒ numT (encExpr (motiveTy.instL [.zero]))) := by
  unfold motiveTyT motiveTy
  have h0 : encLevel .zero = 0 := rfl
  simp only [VExpr.instL, VLevel.inst, List.getD, List.getElem?_cons_zero, Option.getD_some, nat_instL]
  orw_ [numT_enc_forallE nat (.sort .zero), numT_enc_sort .zero]
  rw [h0]; orw_ [numT_lit 0]

private theorem erT_motiveTyT_one {A : VExpr} (hAc : A.ClosedN 0) {u γ : VExpr}
    (hu : Tm env Γ u) (hγ : Tm env Γ γ) (h1 : Thm env Γ (levT u =ₒ lit 1)) :
    Thm env Γ (erT (encExpr A) (motiveTyT u) γ =ₒ motiveTyT u) := by
  unfold motiveTyT
  have hflN : Thm env Γ (flevelT (numT (encExpr nat)) γ =ₒ lit 2) :=
    flevelT_of_expr nat [] trivial (.inl rfl) hγ
  have herN : Thm env Γ (erT (encExpr A) (numT (encExpr nat)) γ =ₒ numT (encExpr nat)) :=
    erT_of_expr hAc nat [] trivial (.inl rfl) hγ
  have hflS : Thm env Γ (flevelT (tagT 7 1 u) (S (pair (lit 1) γ)) =ₒ lit 2) := by
    orw_ [flevelT_sort, h1, lit_sub 1 1, zero_add]
  orw_ [erT_forallE, hflN, lit_sub 2 1, hflS, ifzT_lit2, lit_sub 2 1, ifzT_lit1, ifzT_lit1, herN, erT_sort]

/-- Helper: transport `TyOKT` across replacing `motiveTyT zero` with `motiveTyT u` (at `levT u = lit 1`)
at the top of `(g, γ)`. -/
private theorem TyOKT_motive_transport {A : VExpr} (hAc : A.ClosedN 0) {e u g γ : VExpr}
    (he : Tm env Γ e) (hu : Tm env Γ u) (hg : Tm env Γ g) (hγ : Tm env Γ γ)
    (hlen : Thm env Γ (lenListT g =ₒ lenListT γ))
    (hu1 : Thm env Γ (levT u =ₒ lit 1))
    (hok : Thm env Γ (TyOKT (encExpr A) e (S (pair (motiveTyT zero) g)) (S (pair (lit 1) γ)))) :
    Thm env Γ (TyOKT (encExpr A) e (S (pair (motiveTyT u) g)) (S (pair (lit 1) γ))) := by
  have hconv := bsymm (BDeriv_motiveTy_conv (by otype : Tm env Γ (fCtxT (encExpr A) g γ)) hu hu1)
  have hXeq : Thm env Γ (BDeriv natT (fCtxT (encExpr A) g γ)
      (ifzT (lit 1) (ElT (encExpr A) (erT (encExpr A) (motiveTyT zero) γ)) (erT (encExpr A) (motiveTyT zero) γ))
      (ifzT (lit 1) (ElT (encExpr A) (erT (encExpr A) (motiveTyT u) γ)) (erT (encExpr A) (motiveTyT u) γ))
      (tagT 7 1 (tagT 4 3 (pair (tagT 4 1 zero) (tagT 4 1 u))))) := by
    have he0 : Thm env Γ (ifzT (lit 1) (ElT (encExpr A) (erT (encExpr A) (motiveTyT zero) γ)) (erT (encExpr A) (motiveTyT zero) γ) =ₒ motiveTyT zero) := by
      orw_ [ifzT_lit1, erT_motiveTyT_one hAc Obj.zeroTy hγ levT_zero]
    have heu : Thm env Γ (ifzT (lit 1) (ElT (encExpr A) (erT (encExpr A) (motiveTyT u) γ)) (erT (encExpr A) (motiveTyT u) γ) =ₒ motiveTyT u) := by
      orw_ [ifzT_lit1, erT_motiveTyT_one hAc hu hγ hu1]
    exact bcongr_tmt (osymm he0) (osymm heu) (Thm.refl (by otype)) hconv
  exact TyOKT_ctx_conv_zero hAc he (by otype) (by otype) (litTy 1) (by otype) hg hγ hlen hXeq hok

/-- Helper: `TyOKT` for `motiveTyT u` (vacuous since `flevelT (sort u) = levT u + 1 ≥ 2 ≠ 1` when `le1T u = 0`). -/
private theorem TyOKT_motiveTyT {A : VExpr} {u g γ : VExpr}
    (hu : Tm env Γ u) (hg : Tm env Γ g) (hγ : Tm env Γ γ)
    (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (TyOKT (encExpr A) (motiveTyT u) g γ) := by
  unfold motiveTyT
  refine (Thm.iffE2 (by otype) (by otype) (TyOKT_forallE_iff (by otype) (by otype) hg hγ)).mp
    (Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) (TyOKT_sort (by otype) (by otype) (by otype)) ?_))
  · exact TyOKT_nat hg hγ
  · ointro_c h1
    olift_c hle
    let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) h1
    have hge : Thm env Γ1 (lit 2 ≤ₒ flevelT (tagT 7 1 u.lift) (S (pair (sub (flevelT (numT (encExpr nat)) γ.lift) (lit 1)) γ.lift))) := by
      have hd := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT (by otype : Tm env Γ1 u.lift))).mp hle
      refine Thm.disjEH (by otype) (by otype) (by otype) hd
        (fun ha => by onorm_c at ha ⊢; orw_ [flevelT_sort, ha, lit_sub 1 1, zero_add]; exact le_refl (litTy 2))
        (fun hb => by onorm_c at hb ⊢; orw_ [flevelT_sort, hb, lit_sub 2 1, add_lit 1 2]; exact le_succ (litTy 2))
    orw_ [h1] at hge
    have hbot := not_lt_zero Obj.zeroTy (le_of_succ_le_succ (litTy 1) Obj.zeroTy hge)
    exact Thm.exfalso hbot (by otype)

/-- Helper: vacuous `TyOKT` for a `forallE D B` when `flevelT B = lit 2`. -/
theorem TyOKT_forallE_vac2 {A : VExpr} {D B g γ : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hg : Tm env Γ g) (hγ : Tm env Γ γ)
    (hokD : Thm env Γ (TyOKT (encExpr A) D g γ))
    (hokB : Thm env Γ (TyOKT (encExpr A) B (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))))
    (hflB : Thm env Γ (flevelT B (S (pair (sub (flevelT D γ) (lit 1)) γ)) =ₒ lit 2)) :
    Thm env Γ (TyOKT (encExpr A) (tagT 7 5 (pair D B)) g γ) := by
  refine (Thm.iffE2 (by otype) (by otype) (TyOKT_forallE_iff hD hB hg hγ)).mp
    (Thm.conjI (by otype) (by otype) hokD (Thm.conjI (by otype) (by otype) hokB ?_))
  ointro_c h1
  olift_c hflB
  exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp (otrans (osymm hflB) h1)) (by otype)

/-- Helper: `TyOKT` for `lam D b`. -/
theorem TyOKT_lam_mk {A : VExpr} {D b g γ : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (hg : Tm env Γ g) (hγ : Tm env Γ γ)
    (hokD : Thm env Γ (TyOKT (encExpr A) D g γ))
    (hokb : Thm env Γ (TyOKT (encExpr A) b (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ)))) :
    Thm env Γ (TyOKT (encExpr A) (tagT 7 4 (pair D b)) g γ) :=
  (Thm.iffE2 (by otype) (by otype) (TyOKT_lam_iff hD hb hg hγ)).mp (Thm.conjI (by otype) (by otype) hokD hokb)

/-- Helper: `TyOKT` for `app f a`. -/
theorem TyOKT_app_mk {A : VExpr} {f a g γ : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hg : Tm env Γ g) (hγ : Tm env Γ γ)
    (hokf : Thm env Γ (TyOKT (encExpr A) f g γ)) (hoka : Thm env Γ (TyOKT (encExpr A) a g γ)) :
    Thm env Γ (TyOKT (encExpr A) (tagT 7 3 (pair f a)) g γ) :=
  (oiffE2 (TyOKT_app_iff hf ha hg hγ)).mp (oconjI hokf hoka)

/-- Helper: `TyOKT` for `lam D b` (proof-first). -/
theorem tyOK_lam {A : VExpr} {D b g γ : VExpr}
    (hokD : Thm env Γ (TyOKT (encExpr A) D g γ))
    (hokb : Thm env Γ (TyOKT (encExpr A) b (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))))
    (hD : Tm env Γ D := by otype) (hb : Tm env Γ b := by otype)
    (hg : Tm env Γ g := by otype) (hγ : Tm env Γ γ := by otype) :
    Thm env Γ (TyOKT (encExpr A) (tagT 7 4 (pair D b)) g γ) :=
  TyOKT_lam_mk hD hb hg hγ hokD hokb

/-- Helper: `TyOKT` for `app f a` (proof-first). -/
theorem tyOK_app {A : VExpr} {f a g γ : VExpr}
    (hokf : Thm env Γ (TyOKT (encExpr A) f g γ)) (hoka : Thm env Γ (TyOKT (encExpr A) a g γ))
    (hf : Tm env Γ f := by otype) (ha : Tm env Γ a := by otype)
    (hg : Tm env Γ g := by otype) (hγ : Tm env Γ γ := by otype) :
    Thm env Γ (TyOKT (encExpr A) (tagT 7 3 (pair f a)) g γ) :=
  TyOKT_app_mk hf ha hg hγ hokf hoka

/-- Helper: vacuous `TyOKT` for `forallE D B` when `flevelT B = lit 2` (proof-first). -/
theorem tyOK_forallE_vac2 {A : VExpr} {D B g γ : VExpr}
    (hokD : Thm env Γ (TyOKT (encExpr A) D g γ))
    (hokB : Thm env Γ (TyOKT (encExpr A) B (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))))
    (hflB : Thm env Γ (flevelT B (S (pair (sub (flevelT D γ) (lit 1)) γ)) =ₒ lit 2))
    (hD : Tm env Γ D := by otype) (hB : Tm env Γ B := by otype)
    (hg : Tm env Γ g := by otype) (hγ : Tm env Γ γ := by otype) :
    Thm env Γ (TyOKT (encExpr A) (tagT 7 5 (pair D B)) g γ) :=
  TyOKT_forallE_vac2 hD hB hg hγ hokD hokB hflB

private theorem hok_zeroTy_two {A : VExpr} {g1 γ : VExpr} (hg1 : Tm env Γ g1) (hγ : Tm env Γ γ) :
    Thm env Γ (TyOKT (encExpr A) (numT (encExpr zeroTy)) g1 (S (pair (lit 2) γ))) := by
  unfold zeroTy; orw_ [numT_enc_app (.bvar 0) Incomplete.zero]
  exact TyOKT_app_mk (by otype) (by otype) hg1 (by otype)
    (by orw_ [numT_enc_bvar_mul 0]; exact TyOKT_bvar_mul (by otype) hg1 (by otype))
    (TyOKT_zero hg1 (by otype))

private theorem hok_succTy_two {A : VExpr} {g1 γ : VExpr} (hg1 : Tm env Γ g1) (hγ : Tm env Γ γ) :
    Thm env Γ (TyOKT (encExpr A) (numT (encExpr succTy)) g1 (S (pair (lit 1) (S (pair (lit 2) γ))))) := by
  unfold succTy
  have hflN2 : Thm env Γ (flevelT (numT (encExpr nat)) (S (pair (lit 1) (S (pair (lit 2) γ)))) =ₒ lit 2) :=
    flevelT_of_expr nat [1, 2] trivial (.inl rfl) hγ
  have hflM2 : Thm env Γ (flevelT (numT (encExpr (.app (.bvar 2) (.bvar 0)))) (S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) γ)))))) =ₒ lit 2) :=
    flevelT_of_expr (.app (.bvar 2) (.bvar 0)) [1, 1, 2] (by simp [VExpr.ClosedN]) (by simp [ConstLevelsWF]) hγ
  have hflM3 : Thm env Γ (flevelT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))) (S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) γ)))))))) =ₒ lit 2) :=
    flevelT_of_expr (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))) [1, 1, 1, 2] (by simp [Incomplete.succ, VExpr.ClosedN]) (by simp [Incomplete.succ, ConstLevelsWF]) hγ
  orw_ [numT_enc_forallE nat _, numT_enc_forallE _ _]
  refine TyOKT_forallE_vac2 (by otype) (by otype) hg1 (by otype) (TyOKT_nat hg1 (by otype)) ?_ ?_
  · orw_ [hflN2, lit_sub 2 1]
    refine tyOK_forallE_vac2 ?_ ?_ ?_
    · orw_ [numT_enc_app (.bvar 2) (.bvar 0)]
      exact tyOK_app
        (by orw_ [numT_enc_bvar_mul 2]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype))
        (by orw_ [numT_enc_bvar_mul 0]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype))
    · orw_ [numT_enc_app (.bvar 3) _, numT_enc_app Incomplete.succ (.bvar 1)]
      exact tyOK_app
        (by orw_ [numT_enc_bvar_mul 3]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype))
        (tyOK_app
          (TyOKT_succ (by otype) (by otype))
          (by orw_ [numT_enc_bvar_mul 1]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype)))
    · orw_ [hflM2, lit_sub 2 1, hflM3]
  · orw_ [hflN2, lit_sub 2 1, flevelT_forallE, hflM2, lit_sub 2 1, hflM3]

/-- `TyOKT` + `BInhabT` (when `levT u = 1`) for `recTyT u` for ANY `u` with `le1T u = 0`. -/
theorem recTyT_friedman_obj {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {u g γ : VExpr} (hu : Tm env Γ u) (hg : Tm env Γ g) (hγ : Tm env Γ γ)
    (hlen : Thm env Γ (lenListT g =ₒ lenListT γ))
    (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (TyOKT (encExpr A) (recTyT u) g γ) ∧
    Thm env Γ (levT u =ₒ lit 1 →ₒ
      BInhabT (fCtxT (encExpr A) g γ) (ElT (encExpr A) (erT (encExpr A) (recTyT u) γ)) ∧ₒ
      BDeriv natT (fCtxT (encExpr A) g γ) (erT (encExpr A) (recTyT u) γ) (erT (encExpr A) (recTyT u) γ) (lit 1)) := by
  have hAc : A.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have hd := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp hle
  have hall : Thm env Γ (TyOKT (encExpr A) (recTyT u) g γ ∧ₒ
      (levT u =ₒ lit 1 →ₒ
        BInhabT (fCtxT (encExpr A) g γ) (ElT (encExpr A) (erT (encExpr A) (recTyT u) γ)) ∧ₒ
        BDeriv natT (fCtxT (encExpr A) g γ) (erT (encExpr A) (recTyT u) γ) (erT (encExpr A) (recTyT u) γ) (lit 1))) := by
    refine Thm.disjEH (by otype) (by otype) (by otype) hd ?_ ?_
    · -- levT u = 1
      intro hu1; onorm_c at hu1 ⊢
      olift_c hlen; olift_c hle
      let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hu1
      have hu1' : Tm env Γ1 u.lift := weakNat hu
      have hg1' : Tm env Γ1 g.lift := weakNat hg
      have hγ1' : Tm env Γ1 γ.lift := weakNat hγ
      let bodyE : VExpr := .forallE zeroTy (.forallE succTy (.forallE nat (.app (.bvar 3) (.bvar 0))))
      have hrec0_eq : recTy.instL [.zero] = .forallE (motiveTy.instL [.zero]) bodyE := by
        simp [recTy, bodyE, motiveTy, zeroTy, succTy, nat, Incomplete.zero, Incomplete.succ, VExpr.instL, VLevel.inst]
      obtain ⟨hok0, hty0, ⟨e0, he0⟩⟩ := ext_rec0_data hA
      have hok0_obj : Thm env Γ1 (TyOKT (encExpr A) (numT (encExpr (recTy.instL [.zero]))) g.lift γ.lift) := by
        simpa only [List.map_nil, consNums, consLits] using
          TyOKT_of_closed hA hg1' hγ1' (recTy.instL [.zero]) [] [] rfl trivial (fun _ h => nomatch h) recTy0_closed recTy0_constWF hok0
      have hrecT0_eq : Thm env Γ1 (recTyT zero =ₒ numT (encExpr (recTy.instL [.zero]))) := by
        rw [hrec0_eq]; unfold recTyT bodyE
        orw_ [numT_enc_forallE, numT_enc_forallE, numT_enc_forallE, numT_enc_forallE, motiveTyT_zero_eq]
      orw_ [← hrecT0_eq] at hok0_obj
      unfold recTyT at hok0_obj
      obtain ⟨_, hbody0_ok, hbody0_ty⟩ := TyOKT_forallE_elim hok0_obj
      have hflM0 : Thm env Γ1 (sub (flevelT (motiveTyT zero) γ.lift) (lit 1) =ₒ lit 1) := by
        orw_ [flevelT_motiveTyT Obj.zeroTy hγ1' le1T_zero, levT_zero, add_lit 1 1, lit_sub 2 1]
      have hflMu : Thm env Γ1 (sub (flevelT (motiveTyT u.lift) γ.lift) (lit 1) =ₒ lit 1) := by
        orw_ [flevelT_motiveTyT hu1' hγ1' hle, hu1, add_lit 1 1, lit_sub 2 1]
      orw_ [hflM0] at hbody0_ok; orw_ [hflM0] at hbody0_ty
      have hbodyu_ok := TyOKT_motive_transport hAc (by otype) hu1' hg1' hγ1' hlen hu1 hbody0_ok
      have hflB1 : Thm env Γ1 (flevelT (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))))) (S (pair (lit 1) γ.lift)) =ₒ lit 1) := by
        have h := flevelT_recTyT Obj.zeroTy hγ1' le1T_zero
        unfold recTyT at h; orw_ [flevelT_forallE, hflM0, levT_zero] at h; exact h
      have hB0_prop := hbody0_ty.mp hflB1
      have hB0_ctx : Thm env Γ1 (fCtxT (encExpr A) (S (pair (motiveTyT zero) g.lift)) (S (pair (lit 1) γ.lift)) =ₒ
          insCtxT (motiveTyT zero) (fCtxT (encExpr A) g.lift γ.lift) zero) := by
        orw_ [fCtxT_cons, ifzT_lit1, erT_motiveTyT_one hAc Obj.zeroTy hγ1' levT_zero, insCtxT_zero]
      have hBu_ctx : Thm env Γ1 (insCtxT (motiveTyT u.lift) (fCtxT (encExpr A) g.lift γ.lift) zero =ₒ
          fCtxT (encExpr A) (S (pair (motiveTyT u.lift) g.lift)) (S (pair (lit 1) γ.lift))) := by
        orw_ [fCtxT_cons, ifzT_lit1, erT_motiveTyT_one hAc hu1' hγ1' hu1, insCtxT_zero]
      have hMconv := bsymm (BDeriv_motiveTy_conv (by otype : Tm env Γ1 (fCtxT (encExpr A) g.lift γ.lift)) hu1' hu1)
      have hBu_prop := bcongr_ctx hBu_ctx (bctx_conv0 hMconv (bcongr_ctx hB0_ctx hB0_prop))
      have hok_u : Thm env Γ1 (TyOKT (encExpr A) (recTyT u.lift) g.lift γ.lift) := by
        unfold recTyT
        refine TyOKT_forallE_intro (TyOKT_motiveTyT hu1' hg1' hγ1' hle) (by orw_ [hflMu]; exact hbodyu_ok) ?_
        ointro_c _h1
        dsimp only [Γ1] at hflMu hBu_prop ⊢
        olift_c hflMu; olift_c hBu_prop
        orw_ [hflMu]; exact hBu_prop
      -- Transport `erT (recTyT zero) γ` to `erT (recTyT u) γ`:
      have her_0_eq : Thm env Γ1 (erT (encExpr A) (recTyT zero) γ.lift =ₒ
          tagT 7 5 (pair (motiveTyT zero) (ElT (encExpr A) (erT (encExpr A) (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))))) (S (pair (lit 1) γ.lift)))))) := by
        unfold recTyT
        orw_ [erT_forallE_21' (encA := encExpr A) hflM0 (by orw_ [hflM0]; exact hflB1),
              hflM0, erT_motiveTyT_one hAc Obj.zeroTy hγ1' levT_zero]
      have her_u_eq : Thm env Γ1 (erT (encExpr A) (recTyT u.lift) γ.lift =ₒ
          tagT 7 5 (pair (motiveTyT u.lift) (ElT (encExpr A) (erT (encExpr A) (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))))) (S (pair (lit 1) γ.lift)))))) := by
        unfold recTyT
        orw_ [erT_forallE_21' (encA := encExpr A) hflMu (by orw_ [hflMu]; exact hflB1),
              hflMu, erT_motiveTyT_one hAc hu1' hγ1' hu1]
      have hle_im := ble1_imax (le1T_succ_of_lev1 Obj.zeroTy levT_zero) (le1T_succ_of_lev1 hu1' hu1)
      have her_conv : Thm env Γ1 (BDeriv natT (fCtxT (encExpr A) g.lift γ.lift)
          (erT (encExpr A) (recTyT zero) γ.lift) (erT (encExpr A) (recTyT u.lift) γ.lift) (lit 1)) := by
        have hB0_ctx' := otrans hB0_ctx (insCtxT_zero (by otype : Tm env Γ1 (motiveTyT zero)) (by otype : Tm env Γ1 (fCtxT (encExpr A) g.lift γ.lift)))
        have hElB := bEl_ty hA (bcongr_ctx hB0_ctx' hB0_prop)
        have hpi := bpi_prop hle_im hMconv hElB
        exact bcongr_tmt (osymm her_0_eq) (osymm her_u_eq) (Thm.refl (litTy 1)) hpi
      have her_u_ty := btrans (bsymm her_conv) her_conv
      have hEl_conv := bEl_defeq hA her_conv
      -- Lift closed witness `e0` of `El A (er A [] (recTy.instL [.zero]))`:
      have her0_cl : Thm env Γ1 (erT (encExpr A) (recTyT zero) γ.lift =ₒ numT (encExpr (Friedman.er A [] (recTy.instL [.zero])))) := by
        have h := erT_of_expr (env := env) (Γ := Γ1) hAc (recTy.instL [.zero]) [] recTy0_closed recTy0_constWF hγ1'
        simp only [consLits] at h; orw_ [hrecT0_eq, h]
      have hT0_cl : (Friedman.er A [] (recTy.instL [.zero])).ClosedN 0 := er_closedN hAc _ [] 0 recTy0_closed
      have he0_cl : e0.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) he0).1
      have hprf0 := BDeriv.of_closed he0_cl he0_cl (El_closedN hAc hT0_cl) he0 (by otype : Tm env Γ1 (fCtxT (encExpr A) g.lift γ.lift))
      have hEl0_eq : Thm env Γ1 (numT (encExpr (Friedman.El A (Friedman.er A [] (recTy.instL [.zero])))) =ₒ
          ElT (encExpr A) (erT (encExpr A) (recTyT zero) γ.lift)) := by
        orw_ [numT_enc_El hAc, her0_cl]
      have hprf0' := bcongr_ty hEl0_eq hprf0
      have hinh0 := binhab_intro hprf0'
      have hinh_u := binhab_defeq (bcongr_ty (osymm tag7_1_zero) hEl_conv) hinh0
      exact oconjI hok_u (Thm.introH (by otype) fun _ => (oconjI hinh_u her_u_ty).weak (A := _))
    · -- levT u = 2 (vacuous `TyOKT`, impossible `levT u = 1`)
      intro hu2; onorm_c at hu2 ⊢
      olift_c hle
      let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hu2
      have hu2' : Tm env Γ2 u.lift := weakNat hu
      have hg2' : Tm env Γ2 g.lift := weakNat hg
      have hγ2' : Tm env Γ2 γ.lift := weakNat hγ
      have hm_fl : Thm env Γ2 (flevelT (motiveTyT u.lift) γ.lift =ₒ lit 3) := by
        orw_ [flevelT_motiveTyT hu2' hγ2' hle, hu2, add_lit 2 1]
      have hz_fl : Thm env Γ2 (flevelT (numT (encExpr zeroTy)) (consLits [2] γ.lift) =ₒ lit 2) :=
        flevelT_of_expr zeroTy [2] (by simp [zeroTy, Incomplete.zero, VExpr.ClosedN])
          (by simp [zeroTy, Incomplete.zero, ConstLevelsWF]) hγ2'
      have hs_fl : Thm env Γ2 (flevelT (numT (encExpr succTy)) (consLits [1, 2] γ.lift) =ₒ lit 2) :=
        flevelT_of_expr succTy [1, 2] (by simp [succTy, nat, Incomplete.succ, VExpr.ClosedN])
          (by simp [succTy, nat, Incomplete.succ, ConstLevelsWF]) hγ2'
      have hn_fl : Thm env Γ2 (flevelT (numT (encExpr nat)) (consLits [1, 1, 2] γ.lift) =ₒ lit 2) :=
        flevelT_of_expr nat [1, 1, 2] trivial (.inl rfl) hγ2'
      have ha_fl : Thm env Γ2 (flevelT (numT (encExpr (.app (.bvar 3) (.bvar 0)))) (consLits [1, 1, 1, 2] γ.lift) =ₒ lit 2) :=
        flevelT_of_expr (.app (.bvar 3) (.bvar 0)) [1, 1, 1, 2] (by simp [VExpr.ClosedN]) (by simp [ConstLevelsWF]) hγ2'
      simp only [consLits] at hz_fl hs_fl hn_fl ha_fl
      let t3 := tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))
      let t2 := tagT 7 5 (pair (numT (encExpr succTy)) t3)
      let t1 := tagT 7 5 (pair (numT (encExpr zeroTy)) t2)
      have hfl3 : Thm env Γ2 (flevelT t3 (S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) γ.lift)))))) =ₒ lit 2) := by
        orw_ [flevelT_forallE, hn_fl, lit_sub 2 1, ha_fl]
      have hfl2 : Thm env Γ2 (flevelT t2 (S (pair (lit 1) (S (pair (lit 2) γ.lift)))) =ₒ lit 2) := by
        orw_ [flevelT_forallE, hs_fl, lit_sub 2 1, hfl3]
      have hfl1 : Thm env Γ2 (flevelT t1 (S (pair (lit 2) γ.lift)) =ₒ lit 2) := by
        orw_ [flevelT_forallE, hz_fl, lit_sub 2 1, hfl2]
      have hok_u : Thm env Γ2 (TyOKT (encExpr A) (recTyT u.lift) g.lift γ.lift) := by
        unfold recTyT
        refine TyOKT_forallE_vac2 (by otype) (by otype) hg2' hγ2'
          (TyOKT_motiveTyT hu2' hg2' hγ2' hle) ?_ (by orw_ [hm_fl, lit_sub 3 1, hfl1])
        orw_ [hm_fl, lit_sub 3 1]
        refine tyOK_forallE_vac2 (hok_zeroTy_two (by otype) hγ2') ?_ (by orw_ [hz_fl, lit_sub 2 1, hfl2])
        orw_ [hz_fl, lit_sub 2 1]
        refine tyOK_forallE_vac2 (hok_succTy_two (by otype) hγ2') ?_ (by orw_ [hs_fl, lit_sub 2 1, hfl3])
        orw_ [hs_fl, lit_sub 2 1]
        refine tyOK_forallE_vac2
          (TyOKT_nat (by otype) (by otype)) ?_ (by orw_ [hn_fl, lit_sub 2 1, ha_fl])
        orw_ [numT_enc_app (.bvar 3) (.bvar 0)]
        exact tyOK_app
          (by orw_ [numT_enc_bvar_mul 3]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype))
          (by orw_ [numT_enc_bvar_mul 0]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype))
      refine Thm.conjI (by otype) (by otype) hok_u ?_
      ointro_c h1; olift_c hu2
      exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp (otrans (osymm hu2) h1)) (by otype)
  exact ⟨Thm.conjE1 (by otype) (by otype) hall, Thm.conjE2 (by otype) (by otype) hall⟩

/-- `TyOKT` (for lhs, rhs, type) + `BInhabT` (when `levT u = 1`) for `iotaZero*T u` at `le1T u = 0`. -/
theorem iotaZeroT_friedman_obj {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {u g γ : VExpr} (hu : Tm env Γ u) (hg : Tm env Γ g) (hγ : Tm env Γ γ)
    (hlen : Thm env Γ (lenListT g =ₒ lenListT γ))
    (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (TyOKT (encExpr A) (iotaZeroLhsT u) g γ ∧ₒ
      TyOKT (encExpr A) (iotaZeroRhsT u) g γ ∧ₒ
      TyOKT (encExpr A) (iotaZeroTyT u) g γ) ∧
    Thm env Γ (levT u =ₒ lit 1 →ₒ
      BInhabT (fCtxT (encExpr A) g γ) (ElT (encExpr A) (erT (encExpr A) (iotaZeroTyT u) γ)) ∧ₒ
      BDeriv natT (fCtxT (encExpr A) g γ) (erT (encExpr A) (iotaZeroTyT u) γ) (erT (encExpr A) (iotaZeroTyT u) γ) (lit 1)) := by
  have hAc : A.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have hd := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp hle
  have hall : Thm env Γ ((TyOKT (encExpr A) (iotaZeroLhsT u) g γ ∧ₒ
      TyOKT (encExpr A) (iotaZeroRhsT u) g γ ∧ₒ
      TyOKT (encExpr A) (iotaZeroTyT u) g γ) ∧ₒ
      (levT u =ₒ lit 1 →ₒ
        BInhabT (fCtxT (encExpr A) g γ) (ElT (encExpr A) (erT (encExpr A) (iotaZeroTyT u) γ)) ∧ₒ
        BDeriv natT (fCtxT (encExpr A) g γ) (erT (encExpr A) (iotaZeroTyT u) γ) (erT (encExpr A) (iotaZeroTyT u) γ) (lit 1))) := by
    refine Thm.disjEH (by otype) (by otype) (by otype) hd ?_ ?_
    · -- levT u = 1
      intro hu1; onorm_c at hu1 ⊢
      olift_c hlen; olift_c hle
      let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hu1
      have hu1' : Tm env Γ1 u.lift := weakNat hu
      have hg1' : Tm env Γ1 g.lift := weakNat hg
      have hγ1' : Tm env Γ1 γ.lift := weakNat hγ
      obtain ⟨hokL0, hokR0, hokT0, hty0, ⟨e0, he0⟩⟩ := ext_iotaZero0_data hA
      obtain ⟨hclL, hclR, hclT⟩ := iotaZero0_closed
      obtain ⟨hwfL, hwfR, hwfT⟩ := iotaZero0_constWF
      have hflM0 : Thm env Γ1 (sub (flevelT (motiveTyT zero) γ.lift) (lit 1) =ₒ lit 1) := by
        orw_ [flevelT_motiveTyT Obj.zeroTy hγ1' le1T_zero, levT_zero, add_lit 1 1, lit_sub 2 1]
      have hflMu : Thm env Γ1 (sub (flevelT (motiveTyT u.lift) γ.lift) (lit 1) =ₒ lit 1) := by
        orw_ [flevelT_motiveTyT hu1' hγ1' hle, hu1, add_lit 1 1, lit_sub 2 1]
      -- Type part (identical transport pattern to `recTyT`):
      have hokT0_obj : Thm env Γ1 (TyOKT (encExpr A) (iotaZeroTyT zero) g.lift γ.lift) := by
        have h := TyOKT_of_closed hA hg1' hγ1' (iotaZero.type.instL [.zero]) [] [] rfl trivial (fun _ h => nomatch h) hclT hwfT hokT0
        simp only [List.map_nil, consNums, consLits] at h
        have heq : Thm env Γ1 (iotaZeroTyT zero =ₒ numT (encExpr (iotaZero.type.instL [.zero]))) := by
          have hz_i : zeroTy.instL [.zero] = zeroTy := rfl
          have hs_i : succTy.instL [.zero] = succTy := rfl
          have h0_i : Incomplete.zero.instL [.zero] = Incomplete.zero := rfl
          unfold iotaZeroTyT iotaZero
          simp only [VExpr.foralls, VExpr.instL, hz_i, hs_i, h0_i]
          orw_ [numT_enc_forallE, numT_enc_forallE, numT_enc_forallE, motiveTyT_zero_eq]
        orw_ [heq]; exact h
      unfold iotaZeroTyT at hokT0_obj
      obtain ⟨_, hbodyT0_ok, hbodyT0_ty⟩ := TyOKT_forallE_elim hokT0_obj
      orw_ [hflM0] at hbodyT0_ok; orw_ [hflM0] at hbodyT0_ty
      have hbodyTu_ok := TyOKT_motive_transport hAc (by otype) hu1' hg1' hγ1' hlen hu1 hbodyT0_ok
      have hflB1 : Thm env Γ1 (flevelT (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))))) (S (pair (lit 1) γ.lift)) =ₒ lit 1) := by
        have h := (flevelT_iotaZeroT Obj.zeroTy hγ1' le1T_zero).2.2
        unfold iotaZeroTyT at h; orw_ [flevelT_forallE, hflM0, levT_zero] at h; exact h
      have hB0_prop := hbodyT0_ty.mp hflB1
      have hB0_ctx : Thm env Γ1 (fCtxT (encExpr A) (S (pair (motiveTyT zero) g.lift)) (S (pair (lit 1) γ.lift)) =ₒ
          insCtxT (motiveTyT zero) (fCtxT (encExpr A) g.lift γ.lift) zero) := by
        orw_ [fCtxT_cons, ifzT_lit1, erT_motiveTyT_one hAc Obj.zeroTy hγ1' levT_zero, insCtxT_zero]
      have hBu_ctx : Thm env Γ1 (insCtxT (motiveTyT u.lift) (fCtxT (encExpr A) g.lift γ.lift) zero =ₒ
          fCtxT (encExpr A) (S (pair (motiveTyT u.lift) g.lift)) (S (pair (lit 1) γ.lift))) := by
        orw_ [fCtxT_cons, ifzT_lit1, erT_motiveTyT_one hAc hu1' hγ1' hu1, insCtxT_zero]
      have hMconv := bsymm (BDeriv_motiveTy_conv (by otype : Tm env Γ1 (fCtxT (encExpr A) g.lift γ.lift)) hu1' hu1)
      have hBu_prop := bcongr_ctx hBu_ctx (bctx_conv0 hMconv (bcongr_ctx hB0_ctx hB0_prop))
      have hokT_u : Thm env Γ1 (TyOKT (encExpr A) (iotaZeroTyT u.lift) g.lift γ.lift) := by
        unfold iotaZeroTyT
        refine TyOKT_forallE_intro (TyOKT_motiveTyT hu1' hg1' hγ1' hle) (by orw_ [hflMu]; exact hbodyTu_ok) ?_
        ointro_c _h1; dsimp only [Γ1] at hflMu hBu_prop ⊢; olift_c hflMu; olift_c hBu_prop; orw_ [hflMu]; exact hBu_prop
      -- RHS part (`lam motiveTyT (lam zeroTy (lam succTy (bvar 1)))`):
      have hokR_u : Thm env Γ1 (TyOKT (encExpr A) (iotaZeroRhsT u.lift) g.lift γ.lift) := by
        have h := TyOKT_of_closed hA hg1' hγ1' (iotaZero.rhs.instL [.zero]) [] [] rfl trivial (fun _ h => nomatch h) hclR hwfR hokR0
        simp only [List.map_nil, consNums, consLits] at h
        have heq : Thm env Γ1 (iotaZeroRhsT zero =ₒ numT (encExpr (iotaZero.rhs.instL [.zero]))) := by
          have hz_i : zeroTy.instL [.zero] = zeroTy := rfl
          have hs_i : succTy.instL [.zero] = succTy := rfl
          unfold iotaZeroRhsT iotaZero
          simp only [VExpr.lams, VExpr.instL, hz_i, hs_i]
          orw_ [numT_enc_lam, numT_enc_lam, numT_enc_lam, motiveTyT_zero_eq]
        orw_ [← heq] at h; unfold iotaZeroRhsT at h ⊢
        have hbody0 := (TyOKT_lam_elim h).2
        orw_ [hflM0] at hbody0
        have hbodyu := TyOKT_motive_transport hAc (by otype) hu1' hg1' hγ1' hlen hu1 hbody0
        exact TyOKT_lam_mk (by otype) (by otype) hg1' hγ1'
          (TyOKT_motiveTyT hu1' hg1' hγ1' hle) (by orw_ [hflMu]; exact hbodyu)
      -- LHS part: unwrap `zeroTy` and `succTy` from `hokR_u` and apply `TyOKT_app_mk`/`TyOKT_const`/`TyOKT_bvar_mul`:
      have hokL_u : Thm env Γ1 (TyOKT (encExpr A) (iotaZeroLhsT u.lift) g.lift γ.lift) := by
        have h1 := (TyOKT_lam_elim (by unfold iotaZeroRhsT at hokR_u; exact hokR_u)).2
        obtain ⟨hokZ, h2⟩ := TyOKT_lam_elim h1
        obtain ⟨hokS, _⟩ := TyOKT_lam_elim h2
        unfold iotaZeroLhsT
        refine TyOKT_lam_mk (by otype) (by otype) hg1' hγ1' (TyOKT_motiveTyT hu1' hg1' hγ1' hle)
          (tyOK_lam hokZ
            (tyOK_lam hokS ?_))
        exact tyOK_app
          (tyOK_app
            (tyOK_app
              (tyOK_app
                (by unfold recConstT; exact TyOKT_const (by otype) (by otype) (by otype) (by otype))
                (by orw_ [numT_enc_bvar_mul 2]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype)))
              (by orw_ [numT_enc_bvar_mul 1]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype)))
            (by orw_ [numT_enc_bvar_mul 0]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype)))
          (TyOKT_zero (by otype) (by otype))
      -- Inhabitance transport from `u = zero`:
      have her_0_eq : Thm env Γ1 (erT (encExpr A) (iotaZeroTyT zero) γ.lift =ₒ
          tagT 7 5 (pair (motiveTyT zero) (ElT (encExpr A) (erT (encExpr A) (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))))) (S (pair (lit 1) γ.lift)))))) := by
        unfold iotaZeroTyT
        orw_ [erT_forallE_21' (encA := encExpr A) hflM0 (by orw_ [hflM0]; exact hflB1),
              hflM0, erT_motiveTyT_one hAc Obj.zeroTy hγ1' levT_zero]
      have her_u_eq : Thm env Γ1 (erT (encExpr A) (iotaZeroTyT u.lift) γ.lift =ₒ
          tagT 7 5 (pair (motiveTyT u.lift) (ElT (encExpr A) (erT (encExpr A) (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))))) (S (pair (lit 1) γ.lift)))))) := by
        unfold iotaZeroTyT
        orw_ [erT_forallE_21' (encA := encExpr A) hflMu (by orw_ [hflMu]; exact hflB1),
              hflMu, erT_motiveTyT_one hAc hu1' hγ1' hu1]
      have hle_im := ble1_imax (le1T_succ_of_lev1 Obj.zeroTy levT_zero) (le1T_succ_of_lev1 hu1' hu1)
      have her_conv : Thm env Γ1 (BDeriv natT (fCtxT (encExpr A) g.lift γ.lift)
          (erT (encExpr A) (iotaZeroTyT zero) γ.lift) (erT (encExpr A) (iotaZeroTyT u.lift) γ.lift) (lit 1)) := by
        have hB0_ctx' := otrans hB0_ctx (insCtxT_zero (by otype : Tm env Γ1 (motiveTyT zero)) (by otype : Tm env Γ1 (fCtxT (encExpr A) g.lift γ.lift)))
        have hElB := bEl_ty hA (bcongr_ctx hB0_ctx' hB0_prop)
        have hpi := bpi_prop hle_im hMconv hElB
        exact bcongr_tmt (osymm her_0_eq) (osymm her_u_eq) (Thm.refl (litTy 1)) hpi
      have her_u_ty := btrans (bsymm her_conv) her_conv
      have hEl_conv := bEl_defeq hA her_conv
      have her0_cl : Thm env Γ1 (erT (encExpr A) (iotaZeroTyT zero) γ.lift =ₒ numT (encExpr (Friedman.er A [] (iotaZero.type.instL [.zero])))) := by
        have h := erT_of_expr (env := env) (Γ := Γ1) hAc (iotaZero.type.instL [.zero]) [] hclT hwfT hγ1'
        simp only [consLits] at h
        have heq : Thm env Γ1 (iotaZeroTyT zero =ₒ numT (encExpr (iotaZero.type.instL [.zero]))) := by
          have hz_i : zeroTy.instL [.zero] = zeroTy := rfl
          have hs_i : succTy.instL [.zero] = succTy := rfl
          have h0_i : Incomplete.zero.instL [.zero] = Incomplete.zero := rfl
          unfold iotaZeroTyT iotaZero
          simp only [VExpr.foralls, VExpr.instL, hz_i, hs_i, h0_i]
          orw_ [numT_enc_forallE, numT_enc_forallE, numT_enc_forallE, motiveTyT_zero_eq]
        orw_ [heq, h]
      have hT0_cl : (Friedman.er A [] (iotaZero.type.instL [.zero])).ClosedN 0 := er_closedN hAc _ [] 0 hclT
      have he0_cl : e0.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) he0).1
      have hprf0 := BDeriv.of_closed he0_cl he0_cl (El_closedN hAc hT0_cl) he0 (by otype : Tm env Γ1 (fCtxT (encExpr A) g.lift γ.lift))
      have hEl0_eq : Thm env Γ1 (numT (encExpr (Friedman.El A (Friedman.er A [] (iotaZero.type.instL [.zero])))) =ₒ
          ElT (encExpr A) (erT (encExpr A) (iotaZeroTyT zero) γ.lift)) := by
        orw_ [numT_enc_El hAc, her0_cl]
      have hprf0' := bcongr_ty hEl0_eq hprf0
      have hinh_u := binhab_defeq (bcongr_ty (osymm tag7_1_zero) hEl_conv) (binhab_intro hprf0')
      exact oconjI (oconjI hokL_u (oconjI hokR_u hokT_u))
        (Thm.introH (by otype) fun _ => (oconjI hinh_u her_u_ty).weak (A := _))
    · -- levT u = 2
      intro hu2; onorm_c at hu2 ⊢
      olift_c hle
      let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hu2
      have hu2' : Tm env Γ2 u.lift := weakNat hu
      have hg2' : Tm env Γ2 g.lift := weakNat hg
      have hγ2' : Tm env Γ2 γ.lift := weakNat hγ
      have hm_fl : Thm env Γ2 (flevelT (motiveTyT u.lift) γ.lift =ₒ lit 3) := by
        orw_ [flevelT_motiveTyT hu2' hγ2' hle, hu2, add_lit 2 1]
      have hz_fl : Thm env Γ2 (flevelT (numT (encExpr zeroTy)) (consLits [2] γ.lift) =ₒ lit 2) :=
        flevelT_of_expr zeroTy [2] (by simp [zeroTy, Incomplete.zero, VExpr.ClosedN])
          (by simp [zeroTy, Incomplete.zero, ConstLevelsWF]) hγ2'
      have hs_fl : Thm env Γ2 (flevelT (numT (encExpr succTy)) (consLits [1, 2] γ.lift) =ₒ lit 2) :=
        flevelT_of_expr succTy [1, 2] (by simp [succTy, nat, Incomplete.succ, VExpr.ClosedN])
          (by simp [succTy, nat, Incomplete.succ, ConstLevelsWF]) hγ2'
      have ha_fl : Thm env Γ2 (flevelT (numT (encExpr (.app (.bvar 2) Incomplete.zero))) (consLits [1, 1, 2] γ.lift) =ₒ lit 2) :=
        flevelT_of_expr (.app (.bvar 2) Incomplete.zero) [1, 1, 2] (by simp [Incomplete.zero, VExpr.ClosedN])
          (by simp [Incomplete.zero, ConstLevelsWF]) hγ2'
      simp only [consLits] at hz_fl hs_fl ha_fl
      have hokM := TyOKT_motiveTyT (A := A) hu2' hg2' hγ2' hle
      have hokL : Thm env Γ2 (TyOKT (encExpr A) (iotaZeroLhsT u.lift) g.lift γ.lift) := by
        unfold iotaZeroLhsT
        refine TyOKT_lam_mk (by otype) (by otype) hg2' hγ2' hokM ?_
        orw_ [hm_fl, lit_sub 3 1]
        refine tyOK_lam (hok_zeroTy_two (by otype) hγ2') ?_
        orw_ [hz_fl, lit_sub 2 1]
        refine tyOK_lam (hok_succTy_two (by otype) hγ2') ?_
        exact tyOK_app
          (tyOK_app
            (tyOK_app
              (tyOK_app
                (by unfold recConstT; exact TyOKT_const (by otype) (by otype) (by otype) (by otype))
                (by orw_ [numT_enc_bvar_mul 2]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype)))
              (by orw_ [numT_enc_bvar_mul 1]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype)))
            (by orw_ [numT_enc_bvar_mul 0]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype)))
          (TyOKT_zero (by otype) (by otype))
      have hokR : Thm env Γ2 (TyOKT (encExpr A) (iotaZeroRhsT u.lift) g.lift γ.lift) := by
        unfold iotaZeroRhsT
        refine TyOKT_lam_mk (by otype) (by otype) hg2' hγ2' hokM ?_
        orw_ [hm_fl, lit_sub 3 1]
        refine tyOK_lam (hok_zeroTy_two (by otype) hγ2') ?_
        orw_ [hz_fl, lit_sub 2 1]
        refine tyOK_lam (hok_succTy_two (by otype) hγ2') ?_
        orw_ [numT_enc_bvar_mul 1]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype)
      have hokT : Thm env Γ2 (TyOKT (encExpr A) (iotaZeroTyT u.lift) g.lift γ.lift) := by
        unfold iotaZeroTyT
        let z2 := tagT 7 5 (pair (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))
        let z1 := tagT 7 5 (pair (numT (encExpr zeroTy)) z2)
        have hfl2 : Thm env Γ2 (flevelT z2 (S (pair (lit 1) (S (pair (lit 2) γ.lift)))) =ₒ lit 2) := by
          orw_ [flevelT_forallE, hs_fl, lit_sub 2 1, ha_fl]
        have hfl1 : Thm env Γ2 (flevelT z1 (S (pair (lit 2) γ.lift)) =ₒ lit 2) := by
          orw_ [flevelT_forallE, hz_fl, lit_sub 2 1, hfl2]
        refine TyOKT_forallE_vac2 (by otype) (by otype) hg2' hγ2' hokM ?_ (by orw_ [hm_fl, lit_sub 3 1, hfl1])
        orw_ [hm_fl, lit_sub 3 1]
        refine tyOK_forallE_vac2 (hok_zeroTy_two (by otype) hγ2') ?_ (by orw_ [hz_fl, lit_sub 2 1, hfl2])
        orw_ [hz_fl, lit_sub 2 1]
        refine tyOK_forallE_vac2 (hok_succTy_two (by otype) hγ2') ?_ (by orw_ [hs_fl, lit_sub 2 1, ha_fl])
        orw_ [numT_enc_app (.bvar 2) Incomplete.zero]
        exact tyOK_app
          (by orw_ [numT_enc_bvar_mul 2]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype))
          (TyOKT_zero (by otype) (by otype))
      refine Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hokL (Thm.conjI (by otype) (by otype) hokR hokT)) ?_
      ointro_c h1; olift_c hu2
      exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp (otrans (osymm hu2) h1)) (by otype)
  exact ⟨Thm.conjE1 (by otype) (by otype) hall, Thm.conjE2 (by otype) (by otype) hall⟩

set_option maxHeartbeats 500000 in
/-- `TyOKT` (for lhs, rhs, type) + `BInhabT` (when `levT u = 1`) for `iotaSucc*T u` at `le1T u = 0`. -/
theorem iotaSuccT_friedman_obj {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {u g γ : VExpr} (hu : Tm env Γ u) (hg : Tm env Γ g) (hγ : Tm env Γ γ)
    (hlen : Thm env Γ (lenListT g =ₒ lenListT γ))
    (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (TyOKT (encExpr A) (iotaSuccLhsT u) g γ ∧ₒ
      TyOKT (encExpr A) (iotaSuccRhsT u) g γ ∧ₒ
      TyOKT (encExpr A) (iotaSuccTyT u) g γ) ∧
    Thm env Γ (levT u =ₒ lit 1 →ₒ
      BInhabT (fCtxT (encExpr A) g γ) (ElT (encExpr A) (erT (encExpr A) (iotaSuccTyT u) γ)) ∧ₒ
      BDeriv natT (fCtxT (encExpr A) g γ) (erT (encExpr A) (iotaSuccTyT u) γ) (erT (encExpr A) (iotaSuccTyT u) γ) (lit 1)) := by
  have hAc : A.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have hd := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp hle
  have hall : Thm env Γ ((TyOKT (encExpr A) (iotaSuccLhsT u) g γ ∧ₒ
      TyOKT (encExpr A) (iotaSuccRhsT u) g γ ∧ₒ
      TyOKT (encExpr A) (iotaSuccTyT u) g γ) ∧ₒ
      (levT u =ₒ lit 1 →ₒ
        BInhabT (fCtxT (encExpr A) g γ) (ElT (encExpr A) (erT (encExpr A) (iotaSuccTyT u) γ)) ∧ₒ
        BDeriv natT (fCtxT (encExpr A) g γ) (erT (encExpr A) (iotaSuccTyT u) γ) (erT (encExpr A) (iotaSuccTyT u) γ) (lit 1))) := by
    refine Thm.disjEH (by otype) (by otype) (by otype) hd ?_ ?_
    · -- levT u = 1
      intro hu1; onorm_c at hu1 ⊢
      olift_c hlen; olift_c hle
      let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hu1
      have hu1' : Tm env Γ1 u.lift := weakNat hu
      have hg1' : Tm env Γ1 g.lift := weakNat hg
      have hγ1' : Tm env Γ1 γ.lift := weakNat hγ
      obtain ⟨_, _, hokT0, _, ⟨e0, he0⟩⟩ := ext_iotaSucc0_data hA
      obtain ⟨_, _, hclT⟩ := iotaSucc0_closed
      obtain ⟨_, _, hwfT⟩ := iotaSucc0_constWF
      have hflM0 : Thm env Γ1 (sub (flevelT (motiveTyT zero) γ.lift) (lit 1) =ₒ lit 1) := by
        orw_ [flevelT_motiveTyT Obj.zeroTy hγ1' le1T_zero, levT_zero, add_lit 1 1, lit_sub 2 1]
      have hflMu : Thm env Γ1 (sub (flevelT (motiveTyT u.lift) γ.lift) (lit 1) =ₒ lit 1) := by
        orw_ [flevelT_motiveTyT hu1' hγ1' hle, hu1, add_lit 1 1, lit_sub 2 1]
      have hokT0_obj : Thm env Γ1 (TyOKT (encExpr A) (iotaSuccTyT zero) g.lift γ.lift) := by
        have h := TyOKT_of_closed hA hg1' hγ1' (iotaSucc.type.instL [.zero]) [] [] rfl trivial (fun _ h => nomatch h) hclT hwfT hokT0
        simp only [List.map_nil, consNums, consLits] at h
        have heq : Thm env Γ1 (iotaSuccTyT zero =ₒ numT (encExpr (iotaSucc.type.instL [.zero]))) := by
          have hz_i : zeroTy.instL [.zero] = zeroTy := rfl
          have hs_i : succTy.instL [.zero] = succTy := rfl
          have hn_i : nat.instL [.zero] = nat := rfl
          have hsc_i : Incomplete.succ.instL [.zero] = Incomplete.succ := rfl
          unfold iotaSuccTyT iotaSucc
          simp only [VExpr.foralls, VExpr.instL, hz_i, hs_i, hn_i, hsc_i]
          orw_ [numT_enc_forallE, numT_enc_forallE, numT_enc_forallE, numT_enc_forallE, motiveTyT_zero_eq]
        orw_ [heq]; exact h
      unfold iotaSuccTyT at hokT0_obj
      obtain ⟨_, hbodyT0_ok, hbodyT0_ty⟩ := TyOKT_forallE_elim hokT0_obj
      orw_ [hflM0] at hbodyT0_ok; orw_ [hflM0] at hbodyT0_ty
      have hbodyTu_ok := TyOKT_motive_transport hAc (by otype) hu1' hg1' hγ1' hlen hu1 hbodyT0_ok
      have hflB1 : Thm env Γ1 (flevelT (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))))))) (S (pair (lit 1) γ.lift)) =ₒ lit 1) := by
        have h := (flevelT_iotaSuccT Obj.zeroTy hγ1' le1T_zero).2.2
        unfold iotaSuccTyT at h; orw_ [flevelT_forallE, hflM0, levT_zero] at h; exact h
      have hB0_prop := hbodyT0_ty.mp hflB1
      have hB0_ctx : Thm env Γ1 (fCtxT (encExpr A) (S (pair (motiveTyT zero) g.lift)) (S (pair (lit 1) γ.lift)) =ₒ
          insCtxT (motiveTyT zero) (fCtxT (encExpr A) g.lift γ.lift) zero) := by
        orw_ [fCtxT_cons, ifzT_lit1, erT_motiveTyT_one hAc Obj.zeroTy hγ1' levT_zero, insCtxT_zero]
      have hBu_ctx : Thm env Γ1 (insCtxT (motiveTyT u.lift) (fCtxT (encExpr A) g.lift γ.lift) zero =ₒ
          fCtxT (encExpr A) (S (pair (motiveTyT u.lift) g.lift)) (S (pair (lit 1) γ.lift))) := by
        orw_ [fCtxT_cons, ifzT_lit1, erT_motiveTyT_one hAc hu1' hγ1' hu1, insCtxT_zero]
      have hMconv := bsymm (BDeriv_motiveTy_conv (by otype : Tm env Γ1 (fCtxT (encExpr A) g.lift γ.lift)) hu1' hu1)
      have hBu_prop := bcongr_ctx hBu_ctx (bctx_conv0 hMconv (bcongr_ctx hB0_ctx hB0_prop))
      have hokT_u : Thm env Γ1 (TyOKT (encExpr A) (iotaSuccTyT u.lift) g.lift γ.lift) := by
        unfold iotaSuccTyT
        refine TyOKT_forallE_intro (TyOKT_motiveTyT hu1' hg1' hγ1' hle) (by orw_ [hflMu]; exact hbodyTu_ok) ?_
        ointro_c _h1; dsimp only [Γ1] at hflMu hBu_prop ⊢; olift_c hflMu; olift_c hBu_prop; orw_ [hflMu]; exact hBu_prop
      -- Extract `TyOKT` for `zeroTy` and `succTy` from `hokT_u`:
      have hsp1 := (TyOKT_forallE_elim (by unfold iotaSuccTyT at hokT_u; exact hokT_u)).2.1
      obtain ⟨hokZ, hsp2, _⟩ := TyOKT_forallE_elim hsp1
      obtain ⟨hokS, _, _⟩ := TyOKT_forallE_elim hsp2
      have hrc3 : ∀ {g4 γ4 : VExpr}, Tm env Γ1 g4 → Tm env Γ1 γ4 →
          Thm env Γ1 (TyOKT (encExpr A) (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u.lift) (numT (encExpr (.bvar 3))))) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) g4 γ4) := fun hg4 hγ4 =>
        TyOKT_app_mk (by otype) (by otype) hg4 hγ4
          (TyOKT_app_mk (by otype) (by otype) hg4 hγ4
            (TyOKT_app_mk (by otype) (by otype) hg4 hγ4
              (by unfold recConstT; exact TyOKT_const (by otype) (by otype) hg4 hγ4)
              (by orw_ [numT_enc_bvar_mul 3]; exact TyOKT_bvar_mul (by otype) hg4 hγ4))
            (by orw_ [numT_enc_bvar_mul 2]; exact TyOKT_bvar_mul (by otype) hg4 hγ4))
          (by orw_ [numT_enc_bvar_mul 1]; exact TyOKT_bvar_mul (by otype) hg4 hγ4)
      have hokL_u : Thm env Γ1 (TyOKT (encExpr A) (iotaSuccLhsT u.lift) g.lift γ.lift) := by
        unfold iotaSuccLhsT
        refine TyOKT_lam_mk (by otype) (by otype) hg1' hγ1' (TyOKT_motiveTyT hu1' hg1' hγ1' hle)
          (tyOK_lam hokZ
            (tyOK_lam hokS
              (tyOK_lam (TyOKT_nat (by otype) (by otype)) ?_)))
        refine tyOK_app (hrc3 (by otype) (by otype)) ?_
        orw_ [numT_enc_app Incomplete.succ (.bvar 0)]
        exact tyOK_app
          (TyOKT_succ (by otype) (by otype))
          (by orw_ [numT_enc_bvar_mul 0]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype))
      have hokR_u : Thm env Γ1 (TyOKT (encExpr A) (iotaSuccRhsT u.lift) g.lift γ.lift) := by
        unfold iotaSuccRhsT
        refine TyOKT_lam_mk (by otype) (by otype) hg1' hγ1' (TyOKT_motiveTyT hu1' hg1' hγ1' hle)
          (tyOK_lam hokZ
            (tyOK_lam hokS
              (tyOK_lam (TyOKT_nat (by otype) (by otype)) ?_)))
        refine tyOK_app ?_
          (tyOK_app (hrc3 (by otype) (by otype))
            (by orw_ [numT_enc_bvar_mul 0]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype)))
        orw_ [numT_enc_app (.bvar 1) (.bvar 0)]
        exact tyOK_app
          (by orw_ [numT_enc_bvar_mul 1]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype))
          (by orw_ [numT_enc_bvar_mul 0]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype))
      -- Inhabitance transport from `u = zero`:
      have her_0_eq : Thm env Γ1 (erT (encExpr A) (iotaSuccTyT zero) γ.lift =ₒ
          tagT 7 5 (pair (motiveTyT zero) (ElT (encExpr A) (erT (encExpr A) (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))))))) (S (pair (lit 1) γ.lift)))))) := by
        unfold iotaSuccTyT
        orw_ [erT_forallE_21' (encA := encExpr A) hflM0 (by orw_ [hflM0]; exact hflB1),
              hflM0, erT_motiveTyT_one hAc Obj.zeroTy hγ1' levT_zero]
      have her_u_eq : Thm env Γ1 (erT (encExpr A) (iotaSuccTyT u.lift) γ.lift =ₒ
          tagT 7 5 (pair (motiveTyT u.lift) (ElT (encExpr A) (erT (encExpr A) (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))))))) (S (pair (lit 1) γ.lift)))))) := by
        unfold iotaSuccTyT
        orw_ [erT_forallE_21' (encA := encExpr A) hflMu (by orw_ [hflMu]; exact hflB1),
              hflMu, erT_motiveTyT_one hAc hu1' hγ1' hu1]
      have hle_im := ble1_imax (le1T_succ_of_lev1 Obj.zeroTy levT_zero) (le1T_succ_of_lev1 hu1' hu1)
      have her_conv : Thm env Γ1 (BDeriv natT (fCtxT (encExpr A) g.lift γ.lift)
          (erT (encExpr A) (iotaSuccTyT zero) γ.lift) (erT (encExpr A) (iotaSuccTyT u.lift) γ.lift) (lit 1)) := by
        have hB0_ctx' := otrans hB0_ctx (insCtxT_zero (by otype : Tm env Γ1 (motiveTyT zero)) (by otype : Tm env Γ1 (fCtxT (encExpr A) g.lift γ.lift)))
        have hElB := bEl_ty hA (bcongr_ctx hB0_ctx' hB0_prop)
        have hpi := bpi_prop hle_im hMconv hElB
        exact bcongr_tmt (osymm her_0_eq) (osymm her_u_eq) (Thm.refl (litTy 1)) hpi
      have her_u_ty := btrans (bsymm her_conv) her_conv
      have hEl_conv := bEl_defeq hA her_conv
      have her0_cl : Thm env Γ1 (erT (encExpr A) (iotaSuccTyT zero) γ.lift =ₒ numT (encExpr (Friedman.er A [] (iotaSucc.type.instL [.zero])))) := by
        have h := erT_of_expr (env := env) (Γ := Γ1) hAc (iotaSucc.type.instL [.zero]) [] hclT hwfT hγ1'
        simp only [consLits] at h
        have heq : Thm env Γ1 (iotaSuccTyT zero =ₒ numT (encExpr (iotaSucc.type.instL [.zero]))) := by
          have hz_i : zeroTy.instL [.zero] = zeroTy := rfl
          have hs_i : succTy.instL [.zero] = succTy := rfl
          have hn_i : nat.instL [.zero] = nat := rfl
          have hsc_i : Incomplete.succ.instL [.zero] = Incomplete.succ := rfl
          unfold iotaSuccTyT iotaSucc
          simp only [VExpr.foralls, VExpr.instL, hz_i, hs_i, hn_i, hsc_i]
          orw_ [numT_enc_forallE, numT_enc_forallE, numT_enc_forallE, numT_enc_forallE, motiveTyT_zero_eq]
        orw_ [heq, h]
      have hT0_cl : (Friedman.er A [] (iotaSucc.type.instL [.zero])).ClosedN 0 := er_closedN hAc _ [] 0 hclT
      have he0_cl : e0.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) he0).1
      have hprf0 := BDeriv.of_closed he0_cl he0_cl (El_closedN hAc hT0_cl) he0 (by otype : Tm env Γ1 (fCtxT (encExpr A) g.lift γ.lift))
      have hEl0_eq : Thm env Γ1 (numT (encExpr (Friedman.El A (Friedman.er A [] (iotaSucc.type.instL [.zero])))) =ₒ
          ElT (encExpr A) (erT (encExpr A) (iotaSuccTyT zero) γ.lift)) := by
        orw_ [numT_enc_El hAc, her0_cl]
      have hprf0' := bcongr_ty hEl0_eq hprf0
      have hinh_u := binhab_defeq (bcongr_ty (osymm tag7_1_zero) hEl_conv) (binhab_intro hprf0')
      exact oconjI (oconjI hokL_u (oconjI hokR_u hokT_u))
        (Thm.introH (by otype) fun _ => (oconjI hinh_u her_u_ty).weak (A := _))
    · -- levT u = 2
      intro hu2; onorm_c at hu2 ⊢
      olift_c hle
      let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hu2
      have hu2' : Tm env Γ2 u.lift := weakNat hu
      have hg2' : Tm env Γ2 g.lift := weakNat hg
      have hγ2' : Tm env Γ2 γ.lift := weakNat hγ
      have hm_fl : Thm env Γ2 (flevelT (motiveTyT u.lift) γ.lift =ₒ lit 3) := by
        orw_ [flevelT_motiveTyT hu2' hγ2' hle, hu2, add_lit 2 1]
      have hz_fl : Thm env Γ2 (flevelT (numT (encExpr zeroTy)) (consLits [2] γ.lift) =ₒ lit 2) :=
        flevelT_of_expr zeroTy [2] (by simp [zeroTy, Incomplete.zero, VExpr.ClosedN])
          (by simp [zeroTy, Incomplete.zero, ConstLevelsWF]) hγ2'
      have hs_fl : Thm env Γ2 (flevelT (numT (encExpr succTy)) (consLits [1, 2] γ.lift) =ₒ lit 2) :=
        flevelT_of_expr succTy [1, 2] (by simp [succTy, nat, Incomplete.succ, VExpr.ClosedN])
          (by simp [succTy, nat, Incomplete.succ, ConstLevelsWF]) hγ2'
      have hn_fl : Thm env Γ2 (flevelT (numT (encExpr nat)) (consLits [1, 1, 2] γ.lift) =ₒ lit 2) :=
        flevelT_of_expr nat [1, 1, 2] trivial (.inl rfl) hγ2'
      have ha3s_fl : Thm env Γ2 (flevelT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) (consLits [1, 1, 1, 2] γ.lift) =ₒ lit 2) :=
        flevelT_of_expr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))) [1, 1, 1, 2] (by simp [Incomplete.succ, VExpr.ClosedN])
          (by simp [Incomplete.succ, ConstLevelsWF]) hγ2'
      simp only [consLits] at hz_fl hs_fl hn_fl ha3s_fl
      have hokM := TyOKT_motiveTyT (A := A) hu2' hg2' hγ2' hle
      have hrc3 : ∀ {g4 γ4 : VExpr}, Tm env Γ2 g4 → Tm env Γ2 γ4 →
          Thm env Γ2 (TyOKT (encExpr A) (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u.lift) (numT (encExpr (.bvar 3))))) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) g4 γ4) := fun hg4 hγ4 =>
        TyOKT_app_mk (by otype) (by otype) hg4 hγ4
          (TyOKT_app_mk (by otype) (by otype) hg4 hγ4
            (TyOKT_app_mk (by otype) (by otype) hg4 hγ4
              (by unfold recConstT; exact TyOKT_const (by otype) (by otype) hg4 hγ4)
              (by orw_ [numT_enc_bvar_mul 3]; exact TyOKT_bvar_mul (by otype) hg4 hγ4))
            (by orw_ [numT_enc_bvar_mul 2]; exact TyOKT_bvar_mul (by otype) hg4 hγ4))
          (by orw_ [numT_enc_bvar_mul 1]; exact TyOKT_bvar_mul (by otype) hg4 hγ4)
      have hokL : Thm env Γ2 (TyOKT (encExpr A) (iotaSuccLhsT u.lift) g.lift γ.lift) := by
        unfold iotaSuccLhsT
        refine TyOKT_lam_mk (by otype) (by otype) hg2' hγ2' hokM ?_
        orw_ [hm_fl, lit_sub 3 1]
        refine tyOK_lam (hok_zeroTy_two (by otype) hγ2') ?_
        orw_ [hz_fl, lit_sub 2 1]
        refine tyOK_lam (hok_succTy_two (by otype) hγ2') ?_
        orw_ [hs_fl, lit_sub 2 1]
        refine tyOK_lam (TyOKT_nat (by otype) (by otype)) ?_
        refine tyOK_app (hrc3 (by otype) (by otype)) ?_
        orw_ [numT_enc_app Incomplete.succ (.bvar 0)]
        exact tyOK_app
          (TyOKT_succ (by otype) (by otype))
          (by orw_ [numT_enc_bvar_mul 0]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype))
      have hokR : Thm env Γ2 (TyOKT (encExpr A) (iotaSuccRhsT u.lift) g.lift γ.lift) := by
        unfold iotaSuccRhsT
        refine TyOKT_lam_mk (by otype) (by otype) hg2' hγ2' hokM ?_
        orw_ [hm_fl, lit_sub 3 1]
        refine tyOK_lam (hok_zeroTy_two (by otype) hγ2') ?_
        orw_ [hz_fl, lit_sub 2 1]
        refine tyOK_lam (hok_succTy_two (by otype) hγ2') ?_
        orw_ [hs_fl, lit_sub 2 1]
        refine tyOK_lam (TyOKT_nat (by otype) (by otype)) ?_
        refine tyOK_app ?_
          (tyOK_app (hrc3 (by otype) (by otype))
            (by orw_ [numT_enc_bvar_mul 0]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype)))
        orw_ [numT_enc_app (.bvar 1) (.bvar 0)]
        exact tyOK_app
          (by orw_ [numT_enc_bvar_mul 1]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype))
          (by orw_ [numT_enc_bvar_mul 0]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype))
      have hokT : Thm env Γ2 (TyOKT (encExpr A) (iotaSuccTyT u.lift) g.lift γ.lift) := by
        unfold iotaSuccTyT
        let s3 := tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))
        let s2 := tagT 7 5 (pair (numT (encExpr succTy)) s3)
        let s1 := tagT 7 5 (pair (numT (encExpr zeroTy)) s2)
        have hfl3 : Thm env Γ2 (flevelT s3 (S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) γ.lift)))))) =ₒ lit 2) := by
          orw_ [flevelT_forallE, hn_fl, lit_sub 2 1, ha3s_fl]
        have hfl2 : Thm env Γ2 (flevelT s2 (S (pair (lit 1) (S (pair (lit 2) γ.lift)))) =ₒ lit 2) := by
          orw_ [flevelT_forallE, hs_fl, lit_sub 2 1, hfl3]
        have hfl1 : Thm env Γ2 (flevelT s1 (S (pair (lit 2) γ.lift)) =ₒ lit 2) := by
          orw_ [flevelT_forallE, hz_fl, lit_sub 2 1, hfl2]
        refine TyOKT_forallE_vac2 (by otype) (by otype) hg2' hγ2' hokM ?_ (by orw_ [hm_fl, lit_sub 3 1, hfl1])
        orw_ [hm_fl, lit_sub 3 1]
        refine tyOK_forallE_vac2 (hok_zeroTy_two (by otype) hγ2') ?_ (by orw_ [hz_fl, lit_sub 2 1, hfl2])
        orw_ [hz_fl, lit_sub 2 1]
        refine tyOK_forallE_vac2 (hok_succTy_two (by otype) hγ2') ?_ (by orw_ [hs_fl, lit_sub 2 1, hfl3])
        orw_ [hs_fl, lit_sub 2 1]
        refine tyOK_forallE_vac2
          (TyOKT_nat (by otype) (by otype)) ?_ (by orw_ [hn_fl, lit_sub 2 1, ha3s_fl])
        orw_ [numT_enc_app (.bvar 3) _, numT_enc_app Incomplete.succ (.bvar 0)]
        exact tyOK_app
          (by orw_ [numT_enc_bvar_mul 3]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype))
          (tyOK_app
            (TyOKT_succ (by otype) (by otype))
            (by orw_ [numT_enc_bvar_mul 0]; exact TyOKT_bvar_mul (by otype) (by otype) (by otype)))
      refine Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hokL (Thm.conjI (by otype) (by otype) hokR hokT)) ?_
      ointro_c h1; olift_c hu2
      exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp (otrans (osymm hu2) h1)) (by otype)
  exact ⟨Thm.conjE1 (by otype) (by otype) hall, Thm.conjE2 (by otype) (by otype) hall⟩

end PrefixLift

end Incomplete.ElimDNE
