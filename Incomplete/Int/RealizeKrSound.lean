module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.RealizeKrAux
public meta import Lean

/-!
# Type-Level Realizability Soundness (`RealizeKrSound`)

Theorem A (`kr_sound_obj`): every `BDeriv natT g e1 e2 A` under `TypeEnvRelFull Δ g γ θ sh st`
satisfies `KrCasesOKFull Δ (parSubT θ sh e1) (parSubT θ sh e2) (parSubT θ sh A) st`.

Factored into:
- **Part 0**: Local helpers and `bdefeq_Case4HeadT_flevel1` (universal `flevel = 1` for Case 4 terms).
- **Part 1**: `TypeEnvRelFull` extractors (`CtxOkTyT_of_TypeEnvRel`, `domT` typing/hygiene helpers).
- **Part 2**: Rules `bvar`, `symm`, `trans`, `sortDF`, `defeqDF`, `proofIrrel`, `constDF`, `extra`.
- **Part 3**: Rules `forallEDF`, `lamDF`, `appDF`, `beta`, `eta`.
- **Part 4**: `kr_sound_obj` and `kr_sound_obj_closed`.
-/

@[expose] public section

namespace Incomplete.RealizeObj
noncomputable section
open Lean4Lean
open Obj hiding tlL appT appT_liftN appT_inst
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct
  FriedmanObj FriedmanCtx FriedmanSound Realize

attribute [local irreducible] krRzT flevelT nthLvlT nthExprT nthBvarT instL1T
  extSt liftListT instListT isLargeT
  krPiPropSmallT krPiPropLargeT rzPiSmallT rzPiLargeT
  krT rzT krLevelT packSt stγ stK stR stV stSh
  NoLargeSortT isLargeFamT okTyT lsPosT HygieneT
  parSubT extSubN extSubT Case4HeadT Case4BaseT
  appsLeftT appsRightT instSpineLeftT instSpineRightT lenListT
  rzFamTyT appsKrLeftT appsKrRightT swapSpineT reflLeftSpineT

theorem tagTTy_kr {env : Typing} [ObjEnv env] {Γ : List VExpr} {k t : Nat} {p : VExpr}
    (hp : Tm env Γ p) : Tm env Γ (tagT k t p) :=
  addTy (mulTy (litTy k) hp) (litTy t)

open Lean Meta Elab Tactic in
/-- O(1) head-constant dispatcher for `otype` over all `RealizeObj` / `FriedmanObj` / `CertRules`
definitions, avoiding linear scans through 200+ `otype_rules` macros and repeated `[ObjEnv env]`
typeclass synthesis. -/
elab "otype_kr_head" : tactic => withMainContext do
  let g ← getMainGoal
  let rest := (← getGoals).tail
  let raw ← instantiateMVars (← g.getType)
  if raw.isAppOfArity ``LE.le 4 then
    let lhs := raw.appFn!.appArg!
    if lhs.isAppOfArity `Incomplete.Obj.bnd 1 then
      evalTactic (← `(tactic| first | decide | (simp [Incomplete.Obj.bnd_simp]; done)))
      return
  let fastHead : Option Name :=
    let eOpt :=
      if raw.isAppOfArity `Incomplete.Obj.Tm 3 then some raw.appArg!
      else if raw.isAppOfArity ``Typing.HasType 4 then some raw.appFn!.appArg!
      else none
    match eOpt with
    | some e =>
      match e.getAppFn with
      | .const `Incomplete.Obj.tagT _ => some ``tagTTy_kr
      | .const `Incomplete.Obj.pair _ => some `Incomplete.RealizeObj.pairTy
      | .const `Incomplete.Obj.numT _ => some `Incomplete.RealizeObj.numTTy
      | .const `Incomplete.ExprPR.liftT _ => some `Incomplete.RealizeObj.liftTTy
      | .const `Incomplete.ExprPR.instT _ => some `Incomplete.RealizeObj.instTTy
      | _ => none
    | none => none
  let n ← match fastHead with
    | some n => pure n
    | none =>
      let tgt ← whnfR raw
      let_expr Typing.HasType _ _ e _ := tgt | throwError "otype_kr_head: not HasType"
      if e.isAppOfArity ``VExpr.liftN 3 then
        evalTactic (← `(tactic| first | (otype_liftN; otype) | ((with_reducible refine Incomplete.Obj.liftN11Ty ?_); otype)))
        return
      let .const c _ := e.getAppFn | throwError "otype_kr_head: no head"
      let cand : Option Name := match c with
        | `Incomplete.CertRules.BDeriv => some `Incomplete.CertRules.BDerivTy
        | `Incomplete.FriedmanObj.ifzT => some `Incomplete.FriedmanObj.ifzTTy
        | `Incomplete.FriedmanObj.eqzT => some `Incomplete.FriedmanObj.eqzTTy
        | `Incomplete.FriedmanObj.flevelT => some `Incomplete.FriedmanObj.flevelTTy
        | `Incomplete.FriedmanObj.sortsOKT => some `Incomplete.FriedmanObj.sortsOKTTy
        | `Incomplete.FriedmanObj.lenListT => some `Incomplete.FriedmanObj.lenListTTy
        | `Incomplete.FriedmanObj.trueST => some `Incomplete.FriedmanObj.trueSTTy
        | `Incomplete.FriedmanObj.trueIT => some `Incomplete.FriedmanObj.trueITTy
        | `Incomplete.FriedmanObj.nthLvlT => some `Incomplete.FriedmanObj.nthLvlTTy
        | `Incomplete.FriedmanObj.dropLvlT => some `Incomplete.FriedmanObj.dropLvlTTy
        | `Incomplete.FriedmanSound.motiveTyT => some `Incomplete.FriedmanSound.motiveTyT_ty
        | `Incomplete.FriedmanSound.CtxSortsOKT => some `Incomplete.FriedmanSound.CtxSortsOKTTy
        | `Incomplete.FriedmanCtx.FLevelOKT => some `Incomplete.FriedmanCtx.FLevelOKTTy
        | `Incomplete.RealizeObj.krT => some `Incomplete.RealizeObj.krTTy
        | `Incomplete.RealizeObj.rzT => some `Incomplete.RealizeObj.rzTTy
        | `Incomplete.RealizeObj.krLevelT => some `Incomplete.RealizeObj.krLevelTTy
        | `Incomplete.RealizeObj.krRzT => some `Incomplete.RealizeObj.krRzTTy
        | `Incomplete.RealizeObj.packSt => some `Incomplete.RealizeObj.packStTy
        | `Incomplete.RealizeObj.stγ => some `Incomplete.RealizeObj.stγTy
        | `Incomplete.RealizeObj.stK => some `Incomplete.RealizeObj.stKTy
        | `Incomplete.RealizeObj.stR => some `Incomplete.RealizeObj.stRTy
        | `Incomplete.RealizeObj.stV => some `Incomplete.RealizeObj.stVTy
        | `Incomplete.RealizeObj.stSh => some `Incomplete.RealizeObj.stShTy
        | `Incomplete.RealizeObj.extSt => some `Incomplete.RealizeObj.extStTy
        | `Incomplete.RealizeObj.krPiPropSmallT => some `Incomplete.RealizeObj.krPiPropSmallTTy
        | `Incomplete.RealizeObj.krPiPropLargeT => some `Incomplete.RealizeObj.krPiPropLargeTTy
        | `Incomplete.RealizeObj.rzPiSmallT => some `Incomplete.RealizeObj.rzPiSmallTTy
        | `Incomplete.RealizeObj.rzPiLargeT => some `Incomplete.RealizeObj.rzPiLargeTTy
        | `Incomplete.RealizeObj.isParamMotiveLamT => some `Incomplete.RealizeObj.isParamMotiveLamTTy
        | `Incomplete.RealizeObj.applyLargeT => some `Incomplete.RealizeObj.applyLargeTTy
        | `Incomplete.RealizeObj.isLargeBetaT => some `Incomplete.RealizeObj.isLargeBetaTTy
        | `Incomplete.RealizeObj.bvarE => some `Incomplete.RealizeObj.bvarETy
        | `Incomplete.RealizeObj.sortE => some `Incomplete.RealizeObj.sortETy
        | `Incomplete.RealizeObj.constE => some `Incomplete.RealizeObj.constETy
        | `Incomplete.RealizeObj.appE => some `Incomplete.RealizeObj.appETy
        | `Incomplete.RealizeObj.lamE => some `Incomplete.RealizeObj.lamETy
        | `Incomplete.RealizeObj.piE => some `Incomplete.RealizeObj.piETy
        | `Incomplete.RealizeObj.projE => some `Incomplete.RealizeObj.projETy
        | `Incomplete.RealizeObj.imaxLT => some `Incomplete.RealizeObj.imaxLTTy
        | `Incomplete.RealizeObj.allE => some `Incomplete.RealizeObj.allETy
        | `Incomplete.RealizeObj.impE => some `Incomplete.RealizeObj.impETy
        | `Incomplete.RealizeObj.natCode => some `Incomplete.RealizeObj.natCodeTy
        | `Incomplete.RealizeObj.predTyCode => some `Incomplete.RealizeObj.predTyCodeTy
        | `Incomplete.RealizeObj.relTyCode => some `Incomplete.RealizeObj.relTyCodeTy
        | `Incomplete.RealizeObj.truePredCode => some `Incomplete.RealizeObj.truePredCodeTy
        | `Incomplete.RealizeObj.rzNatCode => some `Incomplete.RealizeObj.rzNatCodeTy
        | `Incomplete.RealizeObj.param0Code => some `Incomplete.RealizeObj.param0CodeTy
        | `Incomplete.RealizeObj.lvl1Code => some `Incomplete.RealizeObj.lvl1CodeTy
        | `Incomplete.RealizeObj.lvlImax11Code => some `Incomplete.RealizeObj.lvlImax11CodeTy
        | `Incomplete.RealizeObj.nthExprT => some `Incomplete.RealizeObj.nthExprTTy
        | `Incomplete.RealizeObj.nthBvarT => some `Incomplete.RealizeObj.nthBvarTTy
        | `Incomplete.RealizeObj.liftListT => some `Incomplete.RealizeObj.liftListTTy
        | `Incomplete.RealizeObj.instListT => some `Incomplete.RealizeObj.instListTTy
        | `Incomplete.RealizeObj.instL1LvlT => some `Incomplete.RealizeObj.instL1LvlTTy
        | `Incomplete.RealizeObj.instL1LsT => some `Incomplete.RealizeObj.instL1LsTTy
        | `Incomplete.RealizeObj.instL1T => some `Incomplete.RealizeObj.instL1TTy
        | `Incomplete.RealizeObj.insExprT => some `Incomplete.RealizeObj.insExprTTy
        | `Incomplete.RealizeObj.isLargeT => some `Incomplete.RealizeObj.isLargeTTy
        | `Incomplete.RealizeObj.extSubT => some `Incomplete.RealizeObj.extSubTTy
        | `Incomplete.RealizeObj.parSubT => some `Incomplete.RealizeObj.parSubTTy
        | `Incomplete.RealizeObj.extSubN => some `Incomplete.RealizeObj.extSubNTy
        | `Incomplete.RealizeObj.appsLeftT => some `Incomplete.RealizeObj.appsLeftTTy
        | `Incomplete.RealizeObj.appsRightT => some `Incomplete.RealizeObj.appsRightTTy
        | `Incomplete.RealizeObj.instSpineLeftT => some `Incomplete.RealizeObj.instSpineLeftTTy
        | `Incomplete.RealizeObj.instSpineRightT => some `Incomplete.RealizeObj.instSpineRightTTy
        | `Incomplete.RealizeObj.NoLargeSortT => some `Incomplete.RealizeObj.NoLargeSortTTy
        | `Incomplete.RealizeObj.isLargeFamT => some `Incomplete.RealizeObj.isLargeFamTTy
        | `Incomplete.RealizeObj.okTyT => some `Incomplete.RealizeObj.okTyTTy
        | `Incomplete.RealizeObj.CtxOkTyT => some `Incomplete.RealizeObj.CtxOkTyTTy
        | `Incomplete.RealizeObj.CtxFLevel3IsLargeFamT => some `Incomplete.RealizeObj.CtxFLevel3IsLargeFamT_ty
        | `Incomplete.RealizeObj.lsPosT => some `Incomplete.RealizeObj.lsPosTTy
        | `Incomplete.RealizeObj.HygieneT => some `Incomplete.RealizeObj.HygieneTTy
        | `Incomplete.RealizeObj.CtxHygieneT => some `Incomplete.RealizeObj.CtxHygieneT_ty
        | `Incomplete.RealizeObj.AppCompat => some `Incomplete.RealizeObj.AppCompatTy
        | `Incomplete.RealizeObj.AppCompatAll => some `Incomplete.RealizeObj.AppCompatAllTy
        | `Incomplete.RealizeObj.Case4BaseT => some `Incomplete.RealizeObj.Case4BaseTTy
        | `Incomplete.RealizeObj.Case4HeadT => some `Incomplete.RealizeObj.Case4HeadTTy
        | `Incomplete.RealizeObj.CtxCase4HeadT => some `Incomplete.RealizeObj.CtxCase4HeadTTy
        | `Incomplete.RealizeObj.domT => some `Incomplete.RealizeObj.domTTy
        | `Incomplete.RealizeObj.rzFamTyT => some `Incomplete.RealizeObj.rzFamTyTTy
        | `Incomplete.RealizeObj.LiftStRel => some `Incomplete.RealizeObj.LiftStRelTy
        | `Incomplete.RealizeObj.LiftStRelAt => some `Incomplete.RealizeObj.LiftStRelAtTy
        | `Incomplete.RealizeObj.CtxExtRel => some `Incomplete.RealizeObj.CtxExtRelTy
        | `Incomplete.RealizeObj.CtxFLevel1NoLargeSortT => some `Incomplete.RealizeObj.CtxFLevel1NoLargeSortTTy
        | `Incomplete.RealizeObj.DomWellTyped => some `Incomplete.RealizeObj.DomWellTypedTy
        | `Incomplete.RealizeObj.CtxFLevelLe3T => some `Incomplete.RealizeObj.CtxFLevelLe3TTy
        | `Incomplete.RealizeObj.CtxSmallNoLargeT => some `Incomplete.RealizeObj.CtxSmallNoLargeTTy
        | `Incomplete.RealizeObj.FamDomsOK => some `Incomplete.RealizeObj.FamDomsOKTy
        | `Incomplete.RealizeObj.KrCase1OK => some `Incomplete.RealizeObj.KrCase1OKTy
        | `Incomplete.RealizeObj.KrCase2OK => some `Incomplete.RealizeObj.KrCase2OKTy
        | `Incomplete.RealizeObj.KrCase3OK => some `Incomplete.RealizeObj.KrCase3OKTy
        | `Incomplete.RealizeObj.Case4AppCompat => some `Incomplete.RealizeObj.Case4AppCompatTy
        | `Incomplete.RealizeObj.KrCase4OK => some `Incomplete.RealizeObj.KrCase4OKTy
        | `Incomplete.RealizeObj.KrCasesOK => some `Incomplete.RealizeObj.KrCasesOKTy
        | `Incomplete.RealizeObj.TypeEnvRel => some `Incomplete.RealizeObj.TypeEnvRelTy
        | `Incomplete.RealizeObj.Case4DomOK => some `Incomplete.RealizeObj.Case4DomOKTy
        | `Incomplete.RealizeObj.KrCasesOKFull => some `Incomplete.RealizeObj.KrCasesOKFullTy
        | `Incomplete.RealizeObj.TypeEnvRelFull => some `Incomplete.RealizeObj.TypeEnvRelFullTy
        | `Incomplete.RealizeObj.Case4VarLvl1Sub => some `Incomplete.RealizeObj.Case4VarLvl1SubTy
        | `Incomplete.RealizeObj.Case4NonBasePos => some `Incomplete.RealizeObj.Case4NonBasePosTy
        | `Incomplete.RealizeObj.EnvNonBasePos => some `Incomplete.RealizeObj.EnvNonBasePosTy
        | _ => none
      let some n := cand | throwError "otype_kr_head: unknown {c}"
      unless (← getEnv).contains n do throwError "otype_kr_head: {n} not in env yet"
      pure n
  let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels n))
  for g in gs do
    unless ← g.isAssigned do
      setGoals [g]
      evalTactic (← `(tactic| otype))
  setGoals rest

macro_rules | `(tactic| otype_rules) => `(tactic| otype_kr_head)

/-! ### Part 0: Local Helpers and `bdefeq_Case4HeadT_flevel1` -/

section Part0
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

private theorem osymm {a b : VExpr} (h : Thm env Γ (a =ₒ b))
    (ha : Tm env Γ a := by otype) (hb : Tm env Γ b := by otype) :
    Thm env Γ (b =ₒ a) := Thm.symm ha hb h

private theorem otrans {a b c : VExpr}
    (h1 : Thm env Γ (a =ₒ b)) (h2 : Thm env Γ (b =ₒ c))
    (ha : Tm env Γ a := by otype) (hb : Tm env Γ b := by otype) (hc : Tm env Γ c := by otype) :
    Thm env Γ (a =ₒ c) := Thm.trans ha hb hc h1 h2

private theorem pairTy {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Tm env Γ (pair a b) := by otype

private theorem numTTy (n : Nat) : Tm env Γ (numT n) := by otype

private theorem krT_congr_krRzT {e1 s1 e2 s2 : VExpr}
    (_he1 : Tm env Γ e1) (_hs1 : Tm env Γ s1) (_he2 : Tm env Γ e2) (_hs2 : Tm env Γ s2)
    (h : Thm env Γ (krRzT e1 s1 =ₒ krRzT e2 s2)) : Thm env Γ (krT e1 s1 =ₒ krT e2 s2) := by
  unfold krT; orw_ [h]

private theorem rzT_congr_krRzT {e1 s1 e2 s2 : VExpr}
    (_he1 : Tm env Γ e1) (_hs1 : Tm env Γ s1) (_he2 : Tm env Γ e2) (_hs2 : Tm env Γ s2)
    (h : Thm env Γ (krRzT e1 s1 =ₒ krRzT e2 s2)) : Thm env Γ (rzT e1 s1 =ₒ rzT e2 s2) := by
  unfold rzT; orw_ [h]

private theorem krLevelT_congr_krRzT {e1 s1 e2 s2 : VExpr}
    (_he1 : Tm env Γ e1) (_hs1 : Tm env Γ s1) (_he2 : Tm env Γ e2) (_hs2 : Tm env Γ s2)
    (h : Thm env Γ (krRzT e1 s1 =ₒ krRzT e2 s2)) : Thm env Γ (krLevelT e1 s1 =ₒ krLevelT e2 s2) := by
  unfold krLevelT; orw_ [h]

theorem lit_le {a b : Nat} (h : a ≤ b) : Thm env Γ (lit a ≤ₒ lit b) := by
  show Thm env Γ (sub (lit a) (lit b) =ₒ zero)
  orw_ [lit_sub a b]; rw [Nat.sub_eq_zero_of_le h]; exact Thm.refl Obj.zeroTy

theorem bdefeq_refl_right {g e1 e2 A : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (h : Thm env Γ (BDeriv natT g e1 e2 A)) :
    Thm env Γ (BDeriv natT g e2 e2 A) :=
  BDeriv.trans hg he2 he1 he2 hA (BDeriv.symm hg he2 he1 hA h) h

theorem levT_eq_one_or_two {u : VExpr} (hu : Tm env Γ u)
    (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (levT u =ₒ lit 1 ∨ₒ levT u =ₒ lit 2) :=
  (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp hle

theorem add_eq_zero_both' {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (h : Thm env Γ (add a b =ₒ zero)) : Thm env Γ (a =ₒ zero) ∧ Thm env Γ (b =ₒ zero) := by
  have hc := (Obj.add_eq_zero ha hb).mp h
  exact ⟨Thm.conjE1 (by otype) (by otype) hc, Thm.conjE2 (by otype) (by otype) hc⟩

private theorem Case4HeadT_of_lift1_zero {e : VExpr} (he : Tm env Γ e)
    (h : Thm env Γ (Case4HeadT (liftT (lit 1) e zero) =ₒ zero)) :
    Thm env Γ (Case4HeadT e =ₒ zero) := by
  have hi := Case4HeadT_instT (by otype) (bvarETy Obj.zeroTy) Obj.zeroTy h (NoLargeSortT_bvar Obj.zeroTy)
  orw_ [instT_liftT_self he (bvarETy Obj.zeroTy) Obj.zeroTy] at hi; exact hi

private theorem bweak_ctxExtRel {m Δ Δ' e1 e2 A : VExpr}
    (hm : Tm env Γ m) (hΔ : Tm env Γ Δ) (hΔ' : Tm env Γ Δ')
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hctx : Thm env Γ (CtxExtRel m Δ Δ'))
    (h : Thm env Γ (BDeriv natT Δ e1 e2 A)) :
    Thm env Γ (BDeriv natT Δ' (liftT m e1 zero) (liftT m e2 zero) (liftT m A zero)) :=
  CtxExtRel_apply hm hΔ hΔ' he1 he2 hA hctx h

theorem not_le_3_2 (h : Thm env Γ (lit 3 ≤ₒ lit 2)) : Thm env Γ falseS := by
  change Thm env Γ (sub (lit 3) (lit 2) =ₒ zero) at h
  orw_ [lit_sub 3 2] at h
  exact (succ_ne_zero Obj.zeroTy).mp h

theorem not_le_2_1 (h : Thm env Γ (lit 2 ≤ₒ lit 1)) : Thm env Γ falseS := by
  change Thm env Γ (sub (lit 2) (lit 1) =ₒ zero) at h
  orw_ [lit_sub 2 1] at h
  exact (succ_ne_zero Obj.zeroTy).mp h

theorem mod7_tag_ne4 (r : Nat) (hr : r < 7) (hne : r ≠ 4) {p : VExpr} (hp : Tm env Γ p) :
    Thm env Γ (¬ₒ (mod 7 (tagT 7 r p) =ₒ lit 4)) := by
  ointro_c h
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h
  have hm := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc p.lift) (litTy r) (lit_lt hr)
  unfold tagT at h; orw_ [hm] at h; exact (lit_ne hne).mp h

private theorem fst_div7_lam {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) :
    Thm env Γ (fst (div 7 (lamE D b)) =ₒ D) := by
  unfold lamE; orw_ [div_tag (k := 7) (by decide) (pairTy hD hb) (litTy 4) (lit_lt (by decide)), fst_pair hD hb]

private theorem snd_div7_lam {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) :
    Thm env Γ (snd (div 7 (lamE D b)) =ₒ b) := by
  unfold lamE; orw_ [div_tag (k := 7) (by decide) (pairTy hD hb) (litTy 4) (lit_lt (by decide)), snd_pair hD hb]

theorem fst_div7_pi {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) :
    Thm env Γ (fst (div 7 (piE D B)) =ₒ D) := by
  unfold piE; orw_ [div_tag (k := 7) (by decide) (pairTy hD hB) (litTy 5) (lit_lt (by decide)), fst_pair hD hB]

theorem snd_div7_pi {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) :
    Thm env Γ (snd (div 7 (piE D B)) =ₒ B) := by
  unfold piE; orw_ [div_tag (k := 7) (by decide) (pairTy hD hB) (litTy 5) (lit_lt (by decide)), snd_pair hD hB]

theorem piE_inj {D1 B1 D2 B2 : VExpr}
    (hD1 : Tm env Γ D1) (hB1 : Tm env Γ B1) (hD2 : Tm env Γ D2) (hB2 : Tm env Γ B2)
    (heq : Thm env Γ (piE D1 B1 =ₒ piE D2 B2)) :
    Thm env Γ (D1 =ₒ D2) ∧ Thm env Γ (B1 =ₒ B2) := by
  have hdiv := Thm.congr (f := div 7 (.bvar 0)) (by otype) (by otype) (by otype) heq
  onorm_c at hdiv
  have hd1 := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (pairTy hD1 hB1) (litTy 5) (lit_lt (by decide))
  have hd2 := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (pairTy hD2 hB2) (litTy 5) (lit_lt (by decide))
  unfold piE at hdiv; orw_ [hd1, hd2] at hdiv
  have hD : Thm env Γ (D1 =ₒ D2) := by
    have h := Thm.congr (f := fst (.bvar 0)) (by otype) (by otype) (by otype) hdiv
    onorm_c at h; orw_ [fst_pair hD1 hB1, fst_pair hD2 hB2] at h; exact h
  have hB : Thm env Γ (B1 =ₒ B2) := by
    have h := Thm.congr (f := snd (.bvar 0)) (by otype) (by otype) (by otype) hdiv
    onorm_c at h; orw_ [snd_pair hD1 hB1, snd_pair hD2 hB2] at h; exact h
  exact ⟨hD, hB⟩

theorem flevelT_nat_c {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (numT (encExpr nat)) γ =ₒ lit 2) := by
  have h := flevelT_of_expr nat [] (by simp [nat, VExpr.ClosedN]) (by simp [nat, ConstLevelsWF]) hγ
  simpa [consLits, Friedman.flevel, nat] using h

theorem flevelT_zero_c {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (numT (encExpr Incomplete.zero)) γ =ₒ lit 1) := by
  have h := flevelT_of_expr Incomplete.zero [] (by simp [Incomplete.zero, VExpr.ClosedN]) (by simp [Incomplete.zero, ConstLevelsWF]) hγ
  simpa [consLits, Friedman.flevel, Incomplete.zero] using h

theorem flevelT_succ_c {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (numT (encExpr Incomplete.succ)) γ =ₒ lit 1) := by
  have h := flevelT_of_expr Incomplete.succ [] (by simp [Incomplete.succ, VExpr.ClosedN]) (by simp [Incomplete.succ, ConstLevelsWF]) hγ
  simpa [consLits, Friedman.flevel, Incomplete.succ] using h

theorem flevelT_natToNat_c {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (numT (encExpr (.forallE nat nat))) γ =ₒ lit 2) := by
  have h := flevelT_of_expr (.forallE nat nat) [] (by simp [nat, VExpr.ClosedN]) (by simp [nat, ConstLevelsWF]) hγ
  simpa [consLits, Friedman.flevel, nat] using h

theorem flevelT_recConstT_u2 {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (flevelT (recConstT u) γ =ₒ lit 1) := by
  unfold recConstT; orw_ [flevelT_const, flevelConstT_rec hu, hu2, lit_sub 2 1]

private theorem flevelT_iota_u2 {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (flevelT (iotaZeroLhsT u) γ =ₒ lit 1) ∧
    Thm env Γ (flevelT (iotaZeroRhsT u) γ =ₒ lit 1) ∧
    Thm env Γ (flevelT (iotaSuccLhsT u) γ =ₒ lit 1) ∧
    Thm env Γ (flevelT (iotaSuccRhsT u) γ =ₒ lit 1) := by
  have hflM := flevelT_motiveTyT_u2 hu hγ hu2
  have h1 : Thm env Γ (flevelT (iotaZeroLhsT u) γ =ₒ lit 1) := by
    unfold iotaZeroLhsT
    orw_ [flevelT_lam, hflM, lit_sub 3 1, flevelT_lam, flevelT_lam,
      flevelT_app, flevelT_app, flevelT_app, flevelT_app, flevelT_recConstT_u2 hu (by otype) hu2]
  have h2 : Thm env Γ (flevelT (iotaZeroRhsT u) γ =ₒ lit 1) := by
    obtain ⟨hfl_b, _⟩ := krT_iotaZeroRhsBody_st1 hγ (bvarETy Obj.zeroTy) Obj.zeroTy truePredCodeTy Obj.zeroTy param0CodeTy Obj.zeroTy Obj.zeroTy
    orw_ [stγ_pack] at hfl_b
    unfold iotaZeroRhsT; orw_ [flevelT_lam, hflM, lit_sub 3 1, hfl_b]
  have h3 : Thm env Γ (flevelT (iotaSuccLhsT u) γ =ₒ lit 1) := by
    unfold iotaSuccLhsT
    orw_ [flevelT_lam, hflM, lit_sub 3 1, flevelT_lam, flevelT_lam, flevelT_lam,
      flevelT_app, flevelT_app, flevelT_app, flevelT_app, flevelT_recConstT_u2 hu (by otype) hu2]
  have h4 : Thm env Γ (flevelT (iotaSuccRhsT u) γ =ₒ lit 1) := by
    obtain ⟨hfl_b, _⟩ := krT_iotaSuccRhsBody_st1 hu hγ (bvarETy Obj.zeroTy) Obj.zeroTy truePredCodeTy Obj.zeroTy param0CodeTy Obj.zeroTy Obj.zeroTy hu2
    orw_ [stγ_pack] at hfl_b
    unfold iotaSuccRhsT; orw_ [flevelT_lam, hflM, lit_sub 3 1, hfl_b]
  exact ⟨h1, h2, h3, h4⟩

theorem flevelT_rec_parts_u1 {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hu1 : Thm env Γ (levT u =ₒ lit 1)) :
    Thm env Γ (flevelT (recTyT u) γ =ₒ lit 1) ∧
    Thm env Γ (flevelT (iotaZeroTyT u) γ =ₒ lit 1) ∧
    Thm env Γ (flevelT (iotaSuccTyT u) γ =ₒ lit 1) := by
  have hflM : Thm env Γ (flevelT (motiveTyT u) γ =ₒ lit 2) := by
    unfold motiveTyT; orw_ [flevelT_forallE, flevelT_sort, hu1, lit_sub 1 1, zero_add (litTy 2)]
  have hb : ∀ (k : Nat) (γ' : VExpr), Tm env Γ γ' →
      Thm env Γ (flevelT (numT (encExpr (.bvar k))) γ' =ₒ nthLvlT (lit k) γ') := fun k γ' hγ' => by
    orw_ [numT_enc_bvar_mul k, numT_lit k, flevelT_bvar0]
  have hrec : Thm env Γ (flevelT (recTyT u) γ =ₒ lit 1) := by
    unfold recTyT
    orw_ [flevelT_forallE, hflM, lit_sub 2 1, flevelT_forallE, flevelT_forallE, flevelT_forallE,
      numT_enc_app (.bvar 3) (.bvar 0), flevelT_app, hb 3 _ (by otype)]
    rw [show lit 3 = S (lit 2) from rfl]; orw_ [nthLvlT_succ_cons]
    rw [show lit 2 = S (lit 1) from rfl]; orw_ [nthLvlT_succ_cons]
    rw [show lit 1 = S zero from rfl]; orw_ [nthLvlT_succ_cons, nthLvlT_zero_cons]
  have hiz : Thm env Γ (flevelT (iotaZeroTyT u) γ =ₒ lit 1) := by
    unfold iotaZeroTyT
    orw_ [flevelT_forallE, hflM, lit_sub 2 1, flevelT_forallE, flevelT_forallE,
      numT_enc_app (.bvar 2) Incomplete.zero, flevelT_app, hb 2 _ (by otype)]
    rw [show lit 2 = S (lit 1) from rfl]; orw_ [nthLvlT_succ_cons]
    rw [show lit 1 = S zero from rfl]; orw_ [nthLvlT_succ_cons, nthLvlT_zero_cons]
  have his : Thm env Γ (flevelT (iotaSuccTyT u) γ =ₒ lit 1) := by
    unfold iotaSuccTyT
    orw_ [flevelT_forallE, hflM, lit_sub 2 1, flevelT_forallE, flevelT_forallE, flevelT_forallE,
      numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0)), flevelT_app, hb 3 _ (by otype)]
    rw [show lit 3 = S (lit 2) from rfl]; orw_ [nthLvlT_succ_cons]
    rw [show lit 2 = S (lit 1) from rfl]; orw_ [nthLvlT_succ_cons]
    rw [show lit 1 = S zero from rfl]; orw_ [nthLvlT_succ_cons, nthLvlT_zero_cons]
  exact ⟨hrec, hiz, his⟩

private theorem levT_succ_eq2 {l : VExpr} (hl : Tm env Γ l) (h1 : Thm env Γ (levT l =ₒ lit 1)) :
    Thm env Γ (levT (tagT 4 1 l) =ₒ lit 2) := by
  orw_ [levT_succ hl, h1, ifzT_eq_succ (litTy 1) Obj.zeroTy Obj.zeroTy (STy (litTy 1)) (Thm.refl (litTy 1))]
  exact Thm.refl (litTy 2)

theorem levT_lvl1 : Thm env Γ (levT lvl1Code =ₒ lit 2) := by
  unfold lvl1Code
  have h1t : Thm env Γ (tagT 4 1 zero =ₒ lit 1) := by unfold tagT; orw_ [mul_zero, zero_add]
  orw_ [← h1t, levT_succ Obj.zeroTy, levT_zero]
  rw [lit_eq_succ (j := 0)]; exact ifzT_succ Obj.zeroTy Obj.zeroTy (litTy 2)

private theorem le1T_zero_c : Thm env Γ (le1T zero =ₒ zero) :=
  (Thm.iffE2 (by otype) (by otype) (le1T_iff_levT Obj.zeroTy)).mp
    (Thm.disjI1 (by otype) (by otype) levT_zero)

private theorem flevelT_sort_lvl1 {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (numT (encExpr (.sort (.succ .zero)))) γ =ₒ lit 3) := by
  orw_ [numT_enc_sort (.succ .zero), flevelT_sort (by otype) hγ]
  have h1 : encLevel (.succ .zero) = 1 := rfl
  rw [h1]; orw_ [numT_lit 1]
  have hlv : Thm env Γ (levT (lit 1) =ₒ lit 2) := levT_lvl1
  orw_ [hlv, lit_sub 2 1, add_lit 1 2]

private theorem flevelT_sort_u {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hle1 : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (flevelT (sortE u) γ =ₒ S (levT u)) := by
  unfold sortE; orw_ [flevelT_sort hu hγ]
  refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two hu hle1)
    (fun h1 => by onorm_c at h1 ⊢; orw_ [h1, lit_sub 1 1, zero_add (litTy 2)]; orefl)
    (fun h2 => by onorm_c at h2 ⊢; orw_ [h2, lit_sub 2 1, add_lit 1 2]; orefl)

theorem flevelT_sort_eq_succ {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hle1 : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (flevelT (tagT 7 1 u) γ =ₒ S (levT u)) :=
  flevelT_sort_u hu hγ hle1

theorem flevelT_parSubT_all {θ sh γ1 γ2 : VExpr}
    (hvar : Thm env Γ (∀ₒ i, flevelT (nthBvarT i θ.lift sh.lift) γ2.lift =ₒ nthLvlT i γ1.lift))
    (hθ : Tm env Γ θ := by otype) (hsh : Tm env Γ sh := by otype)
    (hγ1 : Tm env Γ γ1 := by otype) (hγ2 : Tm env Γ γ2 := by otype) :
    Thm env Γ (∀ₒ e, flevelT (parSubT θ.lift sh.lift e) γ2.lift =ₒ flevelT e γ1.lift) := by
  ointro_c; olift_c hvar
  exact flevelT_parSubT (by otype) (by otype) (by otype : Tm env _ (.bvar 0)) (by otype) (by otype)
    (hvar.cast (by simp only [VExpr_lift_nr, obj_simp]))

theorem flevelT_parSubT_st {θ sh γ st : VExpr}
    (hvar : Thm env Γ (∀ₒ i, flevelT (nthBvarT i θ.lift sh.lift) (stγ st.lift) =ₒ nthLvlT i γ.lift))
    (hθ : Tm env Γ θ := by otype) (hsh : Tm env Γ sh := by otype)
    (hγ : Tm env Γ γ := by otype) (hst : Tm env Γ st := by otype)
    {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (flevelT (parSubT θ sh e) (stγ st) =ₒ flevelT e γ) :=
  flevelT_parSubT hθ hsh he hγ (stγTy hst) (hvar.cast (by simp only [VExpr_lift_nr, obj_simp]))

theorem lit_mul_k (a : Nat) : ∀ b : Nat, Thm env Γ (mul (lit a) (lit b) =ₒ lit (a * b))
  | 0 => by rw [Nat.mul_zero, lit_zero]; exact mul_zero (litTy a)
  | b + 1 => by
      rw [lit_eq_succ (j := b), Nat.mul_succ]
      orw_ [mul_succ (litTy a) (litTy b), lit_mul_k a b, add_lit (a * b) a]

theorem le1T_lvlImax11 : Thm env Γ (le1T lvlImax11Code =ₒ zero) := by
  have heq : Thm env Γ (lvlImax11Code =ₒ tagT 4 3 (pair lvl1Code lvl1Code)) := by
    have hp : Thm env Γ (pair (lit 1) (lit 1) =ₒ numT (PR.pair 1 1)) := by
      orw_ [← numT_lit 1, ← Obj.numT_pair 1 1]
    have hc : encLevel (.imax (.succ .zero) (.succ .zero)) = 4 * PR.pair 1 1 + 3 := rfl
    unfold lvlImax11Code lvl1Code tagT; rw [hc]
    orw_ [hp, numT_lit (PR.pair 1 1), lit_mul_k 4 (PR.pair 1 1), add_lit (4 * PR.pair 1 1) 3, numT_lit (4 * PR.pair 1 1 + 3)]
  orw_ [heq]; exact le1T_imax_of_le1 lvl1CodeTy lvl1CodeTy le1T_lvl1 le1T_lvl1

theorem levT_ge1_of_le1 {u : VExpr} (hu : Tm env Γ u) (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (lit 1 ≤ₒ levT u) :=
  Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two hu hle)
    (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact le_refl (litTy 1))
    (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact lit_le (by decide : 1 ≤ 2))

theorem bdefeq_refl_left {g e1 e2 A : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hd : Thm env Γ (BDeriv natT g e1 e2 A)) :
    Thm env Γ (BDeriv natT g e1 e1 A) :=
  BDeriv.trans hg he1 he2 he1 hA hd (BDeriv.symm hg he2 he1 hA hd)

theorem zero_lt_sub1_of_ge2 {x : VExpr} (hx : Tm env Γ x) (hge2 : Thm env Γ (lit 2 ≤ₒ x)) :
    Thm env Γ (zero <ₒ sub x (lit 1)) := by
  have h1 := le_trans (litTy 1) (litTy 2) hx (lit_le (by decide : 1 ≤ 2)) hge2
  have hs := succ_sub_one_of_pos hx h1
  orw_ [← hs] at hge2
  exact le_of_succ_le_succ (litTy 1) (by otype) hge2

theorem relTyCode_eq_pi_c : Thm env Γ (relTyCode =ₒ piE natCode predTyCode) := by
  unfold relTyCode relTy piE natCode predTyCode; exact numT_enc_forallE nat predTy

theorem isParamMotiveLamT_pos_liftT {m e : VExpr} (hm : Tm env Γ m) (he : Tm env Γ e)
    (hpos : Thm env Γ (zero <ₒ isParamMotiveLamT e)) :
    Thm env Γ (zero <ₒ isParamMotiveLamT (liftT m e zero)) := by
  refine cases_zero_succ (by otype : Tm env Γ (isParamMotiveLamT (liftT m e zero))) (by otype) ?_ ?_
  · ointro_c hz; olift_c hpos
    have hz0 := (Thm.iffE1 (by otype) (by otype) (isParamMotiveLamT_liftT (weakNat hm) (weakNat he) Obj.zeroTy)).mp hz
    orw_ [hz0] at hpos; exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype)
  · ointro_c; ointro_c hS; orw_ [hS]; exact zero_lt_succ (by otype)

theorem Case4BaseT_fst_div7 {A : VExpr} (hA : Tm env Γ A)
    (hcb : Thm env Γ (Case4BaseT A =ₒ zero)) :
    Thm env Γ (fst (div 7 A) =ₒ motiveTyT (div 7 (snd (div 7 (fst (div 7 A)))))) := by
  obtain ⟨_, _, hdisj⟩ := Case4BaseT_elim hA hcb
  have h1 : ∀ {E U : VExpr}, Tm env Γ E → Tm env Γ U →
      Thm env Γ (E =ₒ recTyT U ∨ₒ E =ₒ iotaZeroTyT U ∨ₒ E =ₒ iotaSuccTyT U) →
      Thm env Γ (fst (div 7 E) =ₒ motiveTyT U) := fun {E U} _ _ hd =>
    Thm.disjEH (by otype) (by otype) (by otype) hd
      (fun hr => by
        onorm_c at hr ⊢
        let Γr := (fun {Γ} (_ : Thm env Γ _) => Γ) hr
        have hl : Thm env Γr (fst (div 7 E.lift) =ₒ fst (div 7 (recTyT U.lift))) := by orw_ [hr]
        have hp : Thm env Γr (fst (div 7 (recTyT U.lift)) =ₒ motiveTyT U.lift) := by
          unfold recTyT
          have h := fst_div7_pi (by otype : Tm env Γr (motiveTyT U.lift))
            (by otype : Tm env Γr (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))))))
          unfold piE at h; exact h
        orw_ [hl, hp])
      (fun hrest => by
        onorm_c at hrest ⊢
        exact Thm.disjEH (by otype) (by otype) (by otype) hrest
          (fun hiz => by
            onorm_c at hiz ⊢
            let Γz := (fun {Γ} (_ : Thm env Γ _) => Γ) hiz
            have hl : Thm env Γz (fst (div 7 E.lift.lift) =ₒ fst (div 7 (iotaZeroTyT U.lift.lift))) := by orw_ [hiz]
            have hp : Thm env Γz (fst (div 7 (iotaZeroTyT U.lift.lift)) =ₒ motiveTyT U.lift.lift) := by
              unfold iotaZeroTyT
              have h := fst_div7_pi (by otype : Tm env Γz (motiveTyT U.lift.lift))
                (by otype : Tm env Γz (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))))))
              unfold piE at h; exact h
            orw_ [hl, hp])
          (fun his => by
            onorm_c at his ⊢
            let Γs := (fun {Γ} (_ : Thm env Γ _) => Γ) his
            have hl : Thm env Γs (fst (div 7 E.lift.lift) =ₒ fst (div 7 (iotaSuccTyT U.lift.lift))) := by orw_ [his]
            have hp : Thm env Γs (fst (div 7 (iotaSuccTyT U.lift.lift)) =ₒ motiveTyT U.lift.lift) := by
              unfold iotaSuccTyT
              have h := fst_div7_pi (by otype : Tm env Γs (motiveTyT U.lift.lift))
                (by otype : Tm env Γs (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))))))))
              unfold piE at h; exact h
            orw_ [hl, hp]))
  exact h1 hA (by otype) hdisj

theorem isLargeT_zero_of_flevel_le1 {e γ : VExpr} (he : Tm env Γ e) (hγ : Tm env Γ γ)
    (hle : Thm env Γ (sub (flevelT e γ) (lit 1) =ₒ zero)) :
    Thm env Γ (isLargeT e γ =ₒ zero) := by
  have hlt : Thm env Γ (mod 7 e <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env Γ (mod 7 e)) (by otype) hlt fun tg htg => ?_
  ointro_c htag; olift_c hle
  match tg, htg with
  | 0, _ =>
    have heq := expr_decomp_bvar (weakNat he) htag
    orw_ [heq]; exact isLargeT_bvar (by otype) (weakNat hγ)
  | 1, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_sort (weakNat he) htag
    orw_ [heq] at hle; orw_ [heq]
    have hs := flevelT_sort (by otype : Tm env Γc (div 7 e.lift)) (weakNat hγ)
    unfold sortE at hle; orw_ [hs] at hle
    rw [show lit 2 = S (S zero) from rfl] at hle
    orw_ [add_succ, sub_one_succ (by otype), add_succ] at hle
    exact Thm.exfalso ((succ_ne_zero (by otype)).mp hle) (by otype)
  | 2, _ =>
    have heq := expr_decomp_const (weakNat he) htag
    orw_ [heq]; exact isLargeT_const (by otype) (by otype) (weakNat hγ)
  | 3, _ =>
    have heq := expr_decomp_app (weakNat he) htag
    orw_ [heq]; exact isLargeT_app (by otype) (by otype) (weakNat hγ)
  | 4, _ =>
    have heq := expr_decomp_lam (weakNat he) htag
    orw_ [heq]; exact isLargeT_lam (by otype) (by otype) (weakNat hγ)
  | 5, _ =>
    have heq := expr_decomp_pi (weakNat he) htag
    orw_ [heq] at hle; orw_ [heq]
    unfold piE at hle; orw_ [flevelT_forallE] at hle
    orw_ [isLargeT_pi (by otype) (by otype) (weakNat hγ), hle, ifzT_zero]
  | 6, _ =>
    have heq := expr_decomp_proj (weakNat he) htag
    orw_ [heq]; exact isLargeT_proj (by otype) (by otype) (by otype) (weakNat hγ)

theorem NoLargeSortT_parSubT' {θ sh e : VExpr}
    (h0 : Thm env Γ (NoLargeSortT e =ₒ zero))
    (hns : Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero))
    (hθ : Tm env Γ θ := by otype) (hsh : Tm env Γ sh := by otype) (he : Tm env Γ e := by otype) :
    Thm env Γ (NoLargeSortT (parSubT θ sh e) =ₒ zero) :=
  NoLargeSortT_parSubT hθ hsh he h0 hns

theorem isLargeFamT_parSubT' {θ sh e : VExpr}
    (h0 : Thm env Γ (isLargeFamT e =ₒ zero))
    (hns : Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero))
    (hθ : Tm env Γ θ := by otype) (hsh : Tm env Γ sh := by otype) (he : Tm env Γ e := by otype) :
    Thm env Γ (isLargeFamT (parSubT θ sh e) =ₒ zero) :=
  isLargeFamT_parSubT hθ hsh he h0 hns

theorem isLargeT_nat_c {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (numT (encExpr nat)) γ =ₒ zero) := by
  unfold nat; orw_ [numT_enc_const ``Nat []]; exact isLargeT_const (by otype) (by otype) hγ

theorem isLargeT_natToNat_c {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (numT (encExpr (.forallE nat nat))) γ =ₒ zero) := by
  orw_ [numT_enc_forallE nat nat]
  have hp := isLargeT_pi (numTTy (encExpr nat)) (numTTy (encExpr nat)) hγ
  unfold piE at hp; orw_ [hp, flevelT_nat_c (by otype), lit_sub 2 1]
  rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, isLargeT_nat_c hγ, ifzT_zero, isLargeT_nat_c (by otype)]

private theorem isLargeT_sort_eq_zero_of_lev1 {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (h1 : Thm env Γ (levT u =ₒ lit 1)) :
    Thm env Γ (isLargeT (sortE u) γ =ₒ zero) := by
  orw_ [isLargeT_sort hu hγ, h1, lit_sub 1 1, ifzT_zero]

private theorem Case4DomOK_of_pos {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st)
    (hpos : Thm env Γ (zero <ₒ isParamMotiveLamT (krT e st))) :
    Thm env Γ (Case4DomOK e st) := by
  unfold Case4DomOK; ointro_c hz; olift_c hpos
  orw_ [hz] at hpos; exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype)

private theorem Case4DomOK_of_kr_eq {e1 e2 st : VExpr}
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hst : Tm env Γ st)
    (hkr : Thm env Γ (krT e1 st =ₒ krT e2 st))
    (hd : Thm env Γ (Case4DomOK e2 st)) :
    Thm env Γ (Case4DomOK e1 st) := by
  unfold Case4DomOK at hd ⊢; orw_ [hkr]; exact hd

/-! #### `bdefeq_Case4HeadT_flevel1` -/

def Case4VarLvl1Sub (g θ sh γ1 : VExpr) : VExpr :=
  ∀ₒ i, ∀ₒ A, lookT g.lift.lift i =ₒ S A →ₒ Case4HeadT A =ₒ zero →ₒ
    flevelT (nthBvarT i θ.lift.lift sh.lift.lift) γ1.lift.lift =ₒ lit 1

private def c4FLevel1P (g e1 e2 A : VExpr) : VExpr :=
  ∀ₒ γ, CtxSortsOKT g.lift →ₒ FLevelOKT g.lift γ →ₒ
    CtxFLevelLe3T g.lift γ →ₒ CtxFLevel3IsLargeFamT g.lift γ →ₒ
    CtxCase4HeadT g.lift γ →ₒ CtxSmallNoLargeT g.lift γ →ₒ
    flevelT A.lift γ =ₒ lit 2 →ₒ zero <ₒ isLargeT A.lift γ →ₒ
    ∀ₒ θ, ∀ₒ sh, ∀ₒ γ1,
      Case4VarLvl1Sub g.lift.lift.lift.lift θ sh γ1 →ₒ
      Obj.all (NoLargeSortT (nthBvarT (.bvar 0) (.bvar 3) (.bvar 2)) =ₒ zero) →ₒ
      flevelT (parSubT θ sh e1.lift.lift.lift.lift) γ1 =ₒ lit 1 ∧ₒ
      flevelT (parSubT θ sh e2.lift.lift.lift.lift) γ1 =ₒ lit 1

@[obj_simp] private theorem Case4VarLvl1Sub_liftN {g θ sh γ1 : VExpr} {m k : Nat} :
    (Case4VarLvl1Sub g θ sh γ1).liftN m k =
      Case4VarLvl1Sub (g.liftN m k) (θ.liftN m k) (sh.liftN m k) (γ1.liftN m k) := by
  simp only [Case4VarLvl1Sub, all_liftN_nr, imp_liftN, EqN_liftN, lookT_liftN, S_liftN_nr,
    Case4HeadT_liftN, zero_liftN, flevelT_liftN, nthBvarT_liftN, lit_liftN,
    VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] private theorem Case4VarLvl1Sub_inst {g θ sh γ1 x : VExpr} {k : Nat} :
    (Case4VarLvl1Sub g θ sh γ1).inst x k =
      Case4VarLvl1Sub (g.inst x k) (θ.inst x k) (sh.inst x k) (γ1.inst x k) := by
  simp only [Case4VarLvl1Sub, all_inst_nr, imp_inst, EqN_inst, lookT_inst, S_inst_nr,
    Case4HeadT_inst, zero_inst, flevelT_inst, nthBvarT_inst, lit_inst,
    VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] private theorem c4FLevel1P_liftN (g e1 e2 A : VExpr) (m k : Nat) :
    (c4FLevel1P g e1 e2 A).liftN m k =
      c4FLevel1P (g.liftN m k) (e1.liftN m k) (e2.liftN m k) (A.liftN m k) := by
  simp only [c4FLevel1P, all_liftN_nr, imp_liftN, conj_liftN, EqN_liftN, sub_liftN_eq, zero_liftN,
    S_liftN_nr, CtxSortsOKT_liftN, FLevelOKT_liftN, CtxFLevelLe3T_liftN, CtxFLevel3IsLargeFamT_liftN,
    CtxCase4HeadT_liftN, CtxSmallNoLargeT_liftN, flevelT_liftN, isLargeT_liftN, lit_liftN,
    Case4VarLvl1Sub_liftN, NoLargeSortT_liftN, nthBvarT_liftN, parSubT_liftN,
    VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ,
    show 3 < k + 1 + 1 + 1 + 1 + 1 by omega, ite_true]

@[obj_simp] private theorem c4FLevel1P_inst (g e1 e2 A x : VExpr) (k : Nat) :
    (c4FLevel1P g e1 e2 A).inst x k =
      c4FLevel1P (g.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k) := by
  simp only [c4FLevel1P, all_inst_nr, imp_inst, conj_inst, EqN_inst, sub_inst_eq, zero_inst,
    S_inst_nr, CtxSortsOKT_inst, FLevelOKT_inst, CtxFLevelLe3T_inst, CtxFLevel3IsLargeFamT_inst,
    CtxCase4HeadT_inst, CtxSmallNoLargeT_inst, flevelT_inst, isLargeT_inst, lit_inst,
    Case4VarLvl1Sub_inst, NoLargeSortT_inst, nthBvarT_inst, parSubT_inst,
    VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ,
    show 3 < k + 1 + 1 + 1 + 1 + 1 by omega, ite_true]

theorem Case4VarLvl1SubTy {g θ sh γ1 : VExpr}
    (hg : Tm env Γ g) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hγ1 : Tm env Γ γ1) :
    env.HasType Γ (Case4VarLvl1Sub g θ sh γ1) (.sort .zero) := by
  unfold Case4VarLvl1Sub; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine Case4VarLvl1SubTy ?_ ?_ ?_ ?_) <;> otype))

private theorem c4FLevel1PTy {g e1 e2 A : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) :
    env.HasType Γ (c4FLevel1P g e1 e2 A) (.sort .zero) := by
  unfold c4FLevel1P Case4VarLvl1Sub; otype

private theorem Case4VarLvl1Sub_ext {g D θ sh γ1 : VExpr}
    (hg : Tm env Γ g) (hD : Tm env Γ D) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hγ1 : Tm env Γ γ1)
    (hvar : Thm env Γ (Case4VarLvl1Sub g θ sh γ1))
    (hnsv : Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero)) :
    Thm env Γ (Case4VarLvl1Sub (S (pair D g)) (extSubT θ) (S sh)
      (S (pair (sub (flevelT (parSubT θ sh D) γ1) (lit 1)) γ1))) := by
  unfold Case4VarLvl1Sub at hvar ⊢
  ointro_c; ointro_c; ointro_c hlk; ointro_c hc4
  olift_c hvar; olift_c hvar; olift_c hvar; olift_c hvar
  olift_c hnsv; olift_c hnsv; olift_c hnsv; olift_c hnsv; olift_c hlk
  refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
  · ointro_c hi0; olift_c hlk; olift_c hc4; olift_c hnsv
    let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) hi0
    orw_ [hi0, lookT_cons_zero (by otype) (by otype)] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
    orw_ [hAeq] at hc4
    have hc4D := Case4HeadT_of_lift1_zero (by otype : Tm env Γ0 D.lift.lift.lift.lift.lift) hc4
    have hc4' := Case4HeadT_parSubT (by otype : Tm env Γ0 D.lift.lift.lift.lift.lift)
      (by otype : Tm env Γ0 θ.lift.lift.lift.lift.lift)
      (by otype : Tm env Γ0 sh.lift.lift.lift.lift.lift) hc4D
      (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
    have hfl2 := Thm.conjE1 (by otype) (by otype) (Case4HeadT_flevel2_isLarge_pos (by otype) (by otype : Tm env Γ0 γ1.lift.lift.lift.lift.lift) hc4')
    orw_ [hi0, nthBvarT_extSubT_zero (by otype) (by otype)]
    unfold bvarE tagT; rw [lit_zero]
    orw_ [add_zero, flevelT_bvar0, nthLvlT_zero_cons, hfl2, lit_sub 2 1]
  · ointro_c; ointro_c hiS; olift_c hlk; olift_c hc4; olift_c hvar
    orw_ [hiS, lookT_cons_succ (by otype) (by otype) (by otype)] at hlk
    refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
    · ointro_c hz; olift_c hlk; orw_ [hz, ifzT_zero] at hlk
      exact Thm.exfalso ((zero_ne_succ (by otype)).mp hlk) (by otype)
    · ointro_c; ointro_c hS; olift_c hlk; olift_c hc4; olift_c hvar; olift_c hiS
      let Γs := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
      orw_ [hS, ifzT_succ, sub_one_succ] at hlk
      have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
      orw_ [hAeq] at hc4
      have hc4B := Case4HeadT_of_lift1_zero (by otype : Tm env Γs (.bvar 1)) hc4
      have s := Thm.allE (Thm.allE hvar (by otype : Tm env Γs (.bvar 3))) (by otype : Tm env Γs (.bvar 1))
      onorm_c at s
      orw_ [hiS, nthBvarT_extSubT_succ (by otype) (by otype) (by otype), flevelT_lift1_zero]
      exact (s.mp hS).mp hc4B

private theorem Case4VarLvl1Sub_cons {g D a' θ sh γ1 : VExpr}
    (hg : Tm env Γ g) (hD : Tm env Γ D) (ha' : Tm env Γ a')
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hγ1 : Tm env Γ γ1)
    (hvar : Thm env Γ (Case4VarLvl1Sub g θ sh γ1))
    (ha'1 : Thm env Γ (Case4HeadT D =ₒ zero →ₒ flevelT a' γ1 =ₒ lit 1)) :
    Thm env Γ (Case4VarLvl1Sub (S (pair D g)) (S (pair a' θ)) sh γ1) := by
  unfold Case4VarLvl1Sub at hvar ⊢
  ointro_c; ointro_c; ointro_c hlk; ointro_c hc4
  olift_c hvar; olift_c hvar; olift_c hvar; olift_c hvar
  olift_c ha'1; olift_c ha'1; olift_c ha'1; olift_c ha'1; olift_c hlk
  refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
  · ointro_c hi0; olift_c hlk; olift_c hc4; olift_c ha'1
    let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) hi0
    orw_ [hi0, lookT_cons_zero (by otype) (by otype)] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
    orw_ [hAeq] at hc4
    have hc4D := Case4HeadT_of_lift1_zero (by otype : Tm env Γ0 D.lift.lift.lift.lift.lift) hc4
    orw_ [hi0, nthBvarT_zero_cons]; exact ha'1.mp hc4D
  · ointro_c; ointro_c hiS; olift_c hlk; olift_c hc4; olift_c hvar
    orw_ [hiS, lookT_cons_succ (by otype) (by otype) (by otype)] at hlk
    refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
    · ointro_c hz; olift_c hlk; orw_ [hz, ifzT_zero] at hlk
      exact Thm.exfalso ((zero_ne_succ (by otype)).mp hlk) (by otype)
    · ointro_c; ointro_c hS; olift_c hlk; olift_c hc4; olift_c hvar; olift_c hiS
      let Γs := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
      orw_ [hS, ifzT_succ, sub_one_succ] at hlk
      have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
      orw_ [hAeq] at hc4
      have hc4B := Case4HeadT_of_lift1_zero (by otype : Tm env Γs (.bvar 1)) hc4
      have s := Thm.allE (Thm.allE hvar (by otype : Tm env Γs (.bvar 3))) (by otype : Tm env Γs (.bvar 1))
      onorm_c at s
      orw_ [hiS, nthBvarT_succ_cons]; exact (s.mp hS).mp hc4B

private theorem nsv_ext {θ sh : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh)
    (hnsv : Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero)) :
    Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i (extSubT θ).lift (S sh).lift) =ₒ zero) := by
  ointro_c; olift_c hnsv
  refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
  · ointro_c hi0; orw_ [hi0, nthBvarT_extSubT_zero (by otype) (by otype)]; exact NoLargeSortT_bvar Obj.zeroTy
  · ointro_c; ointro_c hiS; olift_c hnsv
    have s := Thm.allE hnsv (by otype : Tm env _ (.bvar 1)); onorm_c at s
    orw_ [hiS, nthBvarT_extSubT_succ (by otype) (by otype) (by otype), NoLargeSortT_liftT (litTy 1) (by otype) Obj.zeroTy, s]

private theorem nsv_cons {a' θ sh : VExpr} (ha' : Tm env Γ a') (hθ : Tm env Γ θ) (hsh : Tm env Γ sh)
    (ha'ns : Thm env Γ (NoLargeSortT a' =ₒ zero))
    (hnsv : Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero)) :
    Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i (S (pair a' θ)).lift sh.lift) =ₒ zero) := by
  ointro_c; olift_c hnsv; olift_c ha'ns
  refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
  · ointro_c hi0; olift_c ha'ns; orw_ [hi0, nthBvarT_zero_cons]; exact ha'ns
  · ointro_c; ointro_c hiS; olift_c hnsv
    have s := Thm.allE hnsv (by otype : Tm env _ (.bvar 1)); onorm_c at s
    orw_ [hiS, nthBvarT_succ_cons, s]

set_option maxHeartbeats 4800000 in
/-- Every `BDeriv natT` judgment at a Case 4 type (`flevelT A γ = 2 ∧ 0 < isLargeT A γ`)
    has `flevelT (parSubT θ sh e1) γ1 = 1 ∧ flevelT (parSubT θ sh e2) γ1 = 1` for ANY `γ1`
    whenever `Case4VarLvl1Sub g θ sh γ1` and `∀ i, NoLargeSortT (nthBvarT i θ sh) = 0`. -/
theorem bdefeq_Case4HeadT_flevel1 {g e1 e2 A γ θ sh γ1 : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hγ : Tm env Γ γ) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hγ1 : Tm env Γ γ1)
    (hd : Thm env Γ (BDeriv natT g e1 e2 A))
    (hcs : Thm env Γ (CtxSortsOKT g)) (hfl : Thm env Γ (FLevelOKT g γ))
    (hle3 : Thm env Γ (CtxFLevelLe3T g γ)) (hc3 : Thm env Γ (CtxFLevel3IsLargeFamT g γ))
    (hc4 : Thm env Γ (CtxCase4HeadT g γ)) (hsn : Thm env Γ (CtxSmallNoLargeT g γ))
    (hf2 : Thm env Γ (flevelT A γ =ₒ lit 2)) (hlg : Thm env Γ (zero <ₒ isLargeT A γ))
    (hvar : Thm env Γ (Case4VarLvl1Sub g θ sh γ1))
    (hnsv : Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero)) :
    Thm env Γ (flevelT (parSubT θ sh e1) γ1 =ₒ lit 1 ∧ₒ flevelT (parSubT θ sh e2) γ1 =ₒ lit 1) := by
  have hPty : ∀ {Δ g e1 e2 A}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      env.HasType Δ (c4FLevel1P g e1 e2 A) (.sort .zero) := fun hg he1 he2 hA => c4FLevel1PTy hg he1 he2 hA
  have hP := BDeriv.ind c4FLevel1P hPty c4FLevel1P_liftN c4FLevel1P_inst
    -- 0: bvar
    (fun {Δ g i A} hg hi hA hlk => by
      unfold c4FLevel1P
      ointro_c; ointro_c _hcs; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c hc4; ointro_c _hsn
      ointro_c hf2; ointro_c hlg; ointro_c; ointro_c; ointro_c; ointro_c hvar; ointro_c _hnsv
      olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk
      olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk
      olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4
      olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2
      olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hvar
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _hnsv
      have sc4 := Thm.allE (Thm.allE hc4 (by otype : Tm env Γc i.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γc A.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
      onorm_c at sc4
      have hAc4 := ((sc4.mp hlk).mp hlg).mp hf2
      unfold Case4VarLvl1Sub at hvar
      have sv := Thm.allE (Thm.allE hvar (by otype : Tm env Γc i.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γc A.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
      onorm_c at sv
      have h1 := (sv.mp hlk).mp hAc4
      have hp := parSubT_bvar (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3))
        (by otype : Tm env Γc i.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
      unfold bvarE tagT at hp; rw [lit_zero] at hp
      orw_ [hp]; exact Thm.conjI (by otype) (by otype) h1 h1)
    -- 1: symm
    (fun _ _ _ _ _ ih => by
      unfold c4FLevel1P at ih ⊢
      ointro_c; ointro_c hcs; ointro_c hfl; ointro_c hle3; ointro_c hc3; ointro_c hc4; ointro_c hsn
      ointro_c hf2; ointro_c hlg; ointro_c; ointro_c; ointro_c; ointro_c hvar; ointro_c hnsv
      olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih
      olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih
      olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs
      olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl
      olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3
      olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3
      olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4
      olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn
      olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2
      olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hvar
      have s1 := Thm.allE ih (by otype : Tm env _ (.bvar 13)); onorm_c at s1
      have s2 := (((((((s1.mp hcs).mp hfl).mp hle3).mp hc3).mp hc4).mp hsn).mp hf2).mp hlg
      have s3 := Thm.allE (Thm.allE (Thm.allE s2 (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))
      onorm_c at s3
      have p := (s3.mp hvar).mp hnsv
      exact Thm.conjI (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) p) (Thm.conjE1 (by otype) (by otype) p))
    -- 2: trans
    (fun _ _ _ _ _ _ _ ih1 ih2 => by
      unfold c4FLevel1P at ih1 ih2 ⊢
      ointro_c; ointro_c hcs; ointro_c hfl; ointro_c hle3; ointro_c hc3; ointro_c hc4; ointro_c hsn
      ointro_c hf2; ointro_c hlg; ointro_c; ointro_c; ointro_c; ointro_c hvar; ointro_c hnsv
      olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1
      olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1
      olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2
      olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2
      olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs
      olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl
      olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3
      olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3
      olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4
      olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn
      olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2
      olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hvar
      have s1 := Thm.allE ih1 (by otype : Tm env _ (.bvar 13)); onorm_c at s1
      have a1 := Thm.allE (Thm.allE (Thm.allE ((((((((s1.mp hcs).mp hfl).mp hle3).mp hc3).mp hc4).mp hsn).mp hf2).mp hlg) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2)); onorm_c at a1
      have s2 := Thm.allE ih2 (by otype : Tm env _ (.bvar 13)); onorm_c at s2
      have a2 := Thm.allE (Thm.allE (Thm.allE ((((((((s2.mp hcs).mp hfl).mp hle3).mp hc3).mp hc4).mp hsn).mp hf2).mp hlg) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2)); onorm_c at a2
      exact Thm.conjI (by otype) (by otype)
        (Thm.conjE1 (by otype) (by otype) ((a1.mp hvar).mp hnsv))
        (Thm.conjE2 (by otype) (by otype) ((a2.mp hvar).mp hnsv)))
    -- 3: sortDF
    (fun {Δ _ l1 _} _ hl1 _ h1 _ => by
      unfold c4FLevel1P
      ointro_c; ointro_c _hcs; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn
      ointro_c hf2; ointro_c _hlg; ointro_c; ointro_c; ointro_c; ointro_c _hvar; ointro_c _hnsv
      olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1
      olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1
      olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2
      have hlv := levT_succ_eq2 (by otype) h1
      orw_ [flevelT_sort (by otype) (by otype), hlv, lit_sub 2 1, add_lit 1 2] at hf2
      exact Thm.exfalso ((lit_ne (by decide : 3 ≠ 2)).mp hf2) (by otype))
    -- 4: constDF
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_constDF_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k l1 l2 hl1 hl2 hle1 hlev_eq he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [c4FLevel1P_liftN]; unfold c4FLevel1P
          ointro_c; ointro_c _hcs; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn
          ointro_c hf2; ointro_c _hlg; ointro_c; ointro_c; ointro_c; ointro_c _hvar; ointro_c _hnsv
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
          olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq
          olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq
          olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
          olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
          olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
          olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2
          refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle1)
            (fun h1 => by
              onorm_c at h1 ⊢; olift_c hA'; olift_c hf2
              orw_ [hA', (flevelT_rec_parts_u1 (by otype) (by otype : Tm env _ (.bvar 14)) h1).1] at hf2
              exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype))
            (fun h2 => by
              onorm_c at h2 ⊢; olift_c he1'; olift_c he2'; olift_c hlev_eq
              let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
              orw_ [he1', he2', parSubT_recConstT (by otype) (by otype) (by otype),
                parSubT_recConstT (by otype) (by otype) (by otype)]
              have hfl1 := flevelT_recConstT_u2 (by otype) (by otype : Tm env Γ2 (.bvar 3)) h2
              have hle2_eq : Thm env Γ2 (levT l2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift =ₒ lit 2) := by
                orw_ [← hlev_eq]; exact h2
              exact Thm.conjI (by otype) (by otype) hfl1 (flevelT_recConstT_u2 (by otype) (by otype : Tm env Γ2 (.bvar 3)) hle2_eq)))
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [c4FLevel1P_liftN]; unfold c4FLevel1P
          ointro_c; ointro_c _hcs; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn
          ointro_c _hf2; ointro_c hlg; ointro_c; ointro_c; ointro_c; ointro_c _hvar; ointro_c _hnsv
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg
          orw_ [hA', isLargeT_natToNat_c (by otype : Tm env _ (.bvar 13))] at hlg
          exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [c4FLevel1P_liftN]; unfold c4FLevel1P
          ointro_c; ointro_c _hcs; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn
          ointro_c _hf2; ointro_c hlg; ointro_c; ointro_c; ointro_c; ointro_c _hvar; ointro_c _hnsv
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg
          orw_ [hA', isLargeT_nat_c (by otype : Tm env _ (.bvar 13))] at hlg
          exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [c4FLevel1P_liftN]; unfold c4FLevel1P
          ointro_c; ointro_c _hcs; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn
          ointro_c hf2; ointro_c _hlg; ointro_c; ointro_c; ointro_c; ointro_c _hvar; ointro_c _hnsv
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2
          orw_ [hA', flevelT_sort_lvl1 (by otype)] at hf2
          exact Thm.exfalso ((lit_ne (by decide : 3 ≠ 2)).mp hf2) (by otype)))
    -- 5: appDF
    (fun {Δ g D B f1 f2 a1 a2} _ _ _ _ _ _ _ _ hda ihf _iha => by
      unfold c4FLevel1P at ihf ⊢
      ointro_c; ointro_c hcs; ointro_c hfl; ointro_c hle3; ointro_c hc3; ointro_c hc4; ointro_c hsn
      ointro_c hf2; ointro_c hlg; ointro_c; ointro_c; ointro_c; ointro_c hvar; ointro_c hnsv
      olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf
      olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf
      olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda
      olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda
      olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs
      olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl
      olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3
      olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3
      olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4
      olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn
      olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2
      olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hvar
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hnsv
      have ha_ty := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 13)) hda hcs hfl).2
      have ha_sub : Thm env Γc (flevelT a1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13) =ₒ
          sub (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13)) (lit 1)) := by
        orw_ [← ha_ty, sub_one_succ]
      have hans := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hda)
      have hasm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γc (.bvar 13)) hans
      have hfl_pi : Thm env Γc (flevelT (piE D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
          B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 13) =ₒ lit 2) := by
        unfold piE tagT; orw_ [flevelT_forallE (by otype) (by otype) (by otype), ← ha_sub]
        orw_ [flevelT_inst_zero (by otype) (by otype) (by otype)] at hf2; exact hf2
      have hlg_pi : Thm env Γc (zero <ₒ isLargeT (piE D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
          B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 13)) := by
        have hBfl : Thm env Γc (flevelT B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
            (S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13)) (lit 1)) (.bvar 13))) =ₒ lit 2) := by
          orw_ [← ha_sub]; orw_ [flevelT_inst_zero (by otype) (by otype) (by otype)] at hf2; exact hf2
        have hBlg : Thm env Γc (zero <ₒ isLargeT B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
            (S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13)) (lit 1)) (.bvar 13)))) := by
          orw_ [← ha_sub]; orw_ [isLargeT_inst_zero (by otype) (by otype) (by otype) hasm] at hlg; exact hlg
        orw_ [isLargeT_pi (by otype) (by otype) (by otype), hBfl, lit_sub 2 1]
        rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
        dsimp only [Γc] at hBlg ⊢
        refine cases_zero_succ (by otype : Tm env _ (isLargeT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13))) (by otype) ?_ ?_
        · ointro_c hz; olift_c hBlg; orw_ [hz, ifzT_zero]; exact hBlg
        · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]; exact zero_lt_succ Obj.zeroTy
      have sf := Thm.allE ihf (by otype : Tm env Γc (.bvar 13)); onorm_c at sf
      have sf2 := Thm.allE (Thm.allE (Thm.allE ((((((((sf.mp hcs).mp hfl).mp hle3).mp hc3).mp hc4).mp hsn).mp hfl_pi).mp hlg_pi)
        (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))
      onorm_c at sf2
      have p := (sf2.mp hvar).mp hnsv
      have hp1 := parSubT_app (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3))
        (by otype : Tm env Γc f1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (by otype : Tm env Γc a1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
      have hp2 := parSubT_app (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3))
        (by otype : Tm env Γc f2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (by otype : Tm env Γc a2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
      unfold appE tagT at hp1 hp2
      orw_ [hp1, hp2, flevelT_app (by otype) (by otype) (by otype), flevelT_app (by otype) (by otype) (by otype)]
      exact p)
    -- 6: lamDF
    (fun {Δ g u D1 D2 b1 b2 B} _ _ _ _ _ _ _ hdD _ _ ihb => by
      unfold c4FLevel1P at ihb ⊢
      ointro_c; ointro_c hcs; ointro_c hfl; ointro_c hle3; ointro_c hc3; ointro_c hc4; ointro_c hsn
      ointro_c hf2; ointro_c hlg; ointro_c; ointro_c; ointro_c; ointro_c hvar; ointro_c hnsv
      olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb
      olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb
      olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD
      olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD
      olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs
      olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl
      olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3
      olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3
      olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4
      olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn
      olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2
      olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hvar
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hnsv
      have hDs := Thm.conjE1 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdD hcs)
      have hus := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdD hcs))
      orw_ [sortsOKT_sort (by otype)] at hus
      have hDfl_pair := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 13)) hdD hcs hfl
      have hDfl := hDfl_pair.2
      orw_ [flevelT_sort_eq_succ (by otype) (by otype) hus] at hDfl
      have hDeq := (succ_inj (by otype) (by otype)).mp hDfl
      have hDge1 : Thm env Γc (lit 1 ≤ₒ flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13)) := by
        orw_ [hDeq]; exact levT_ge1_of_le1 (by otype) hus
      have hDle2 : Thm env Γc (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13) ≤ₒ lit 2) := by
        orw_ [hDeq]
        exact Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hus)
          (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact lit_le (by decide : 1 ≤ 2))
          (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact le_refl (litTy 2))
      have hDns_p := bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hdD
      have hDns := Thm.conjE1 (by otype) (by otype) hDns_p
      have hDsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γc (.bvar 13)) hDns
      have hBfl : Thm env Γc (flevelT B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
          (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13)) (lit 1)) (.bvar 13))) =ₒ lit 2) := by
        orw_ [flevelT_forallE (by otype) (by otype) (by otype)] at hf2; exact hf2
      have hBlg : Thm env Γc (zero <ₒ isLargeT B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
          (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13)) (lit 1)) (.bvar 13)))) := by
        have hp := isLargeT_pi (by otype : Tm env Γc D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc (.bvar 13))
        unfold piE at hp; orw_ [hp, hBfl, lit_sub 2 1] at hlg
        rw [show lit 1 = S zero from rfl] at hlg; orw_ [ifzT_succ, hDsm, ifzT_zero] at hlg; exact hlg
      have hDle3 := le_trans (by otype) (litTy 2) (litTy 3) hDle2 (lit_le (by decide : 2 ≤ 3))
      have hD3 : Thm env Γc (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13) =ₒ lit 3 →ₒ
          isLargeFamT D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift =ₒ zero) := by
        dsimp only [Γc] at hDle2 ⊢; ointro_c h3; olift_c hDle2; orw_ [h3] at hDle2; exact Thm.exfalso (not_le_3_2 hDle2) (by otype)
      have hD4 : Thm env Γc (zero <ₒ isLargeT D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13) →ₒ
          flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13) =ₒ lit 2 →ₒ
          Case4HeadT D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift =ₒ zero) := by
        dsimp only [Γc] at hDsm ⊢; ointro_c hdl; ointro_c _h2; olift_c hDsm; olift_c hDsm; olift_c hdl
        orw_ [hDsm] at hdl; exact Thm.exfalso (not_lt_zero Obj.zeroTy hdl) (by otype)
      have hDsn : Thm env Γc (isLargeT D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13) =ₒ zero →ₒ
          NoLargeSortT D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift =ₒ zero) := by
        dsimp only [Γc] at hDns ⊢; ointro_c _h; olift_c hDns; exact hDns
      have sb := Thm.allE ihb (by otype : Tm env Γc (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13)) (lit 1)) (.bvar 13))))
      onorm_c at sb
      have sb' := (((((((sb.mp (CtxSortsOKT_cons (by otype) (by otype) hcs hDs)).mp
        (FLevelOKT_cons (by otype) (by otype) (by otype) hfl hDge1)).mp
        (CtxFLevelLe3T_cons (by otype) (by otype) (by otype) hle3 hDle3)).mp
        (CtxFLevel3IsLargeFamT_cons (by otype) (by otype) (by otype) hc3 hD3)).mp
        (CtxCase4HeadT_cons (by otype) (by otype) (by otype) hc4 hD4)).mp
        (CtxSmallNoLargeT_cons (by otype) (by otype) (by otype) hsn hDsn)).mp hBfl).mp hBlg
      have hvar1 := Case4VarLvl1Sub_ext (by otype) (by otype : Tm env Γc D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (by otype) (by otype) (by otype) hvar hnsv
      have hnsv1 := nsv_ext (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3)) hnsv
      onorm_c at hnsv1
      have s1 := Thm.allE (Thm.allE (Thm.allE sb' (by otype : Tm env Γc (extSubT (.bvar 4)))) (STy (by otype : Tm env Γc (.bvar 3))))
        (by otype : Tm env Γc (S (pair (sub (flevelT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2))))
      onorm_c at s1
      have r1 := Thm.conjE1 (by otype) (by otype) ((s1.mp hvar1).mp hnsv1)
      have hvar2 : Thm env Γc (Case4VarLvl1Sub (S (pair D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift g.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
          (extSubT (.bvar 4)) (S (.bvar 3))
          (S (pair (sub (flevelT (parSubT (.bvar 4) (.bvar 3) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2)))) := by
        unfold Case4VarLvl1Sub
        dsimp only [Γc] at hvar hDns ⊢
        ointro_c; ointro_c; ointro_c hlk; ointro_c hc4'; olift_c hvar; olift_c hvar; olift_c hvar; olift_c hvar
        olift_c hDns; olift_c hDns; olift_c hDns; olift_c hDns; olift_c hlk
        refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
        · ointro_c hi0; olift_c hlk; olift_c hc4'; olift_c hDns
          let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) hi0
          orw_ [hi0, lookT_cons_zero (by otype) (by otype)] at hlk
          have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
          orw_ [hAeq] at hc4'
          have hc4D := Case4HeadT_of_lift1_zero (by otype : Tm env Γ0 D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) hc4'
          have hlg0 := Thm.conjE2 (by otype) (by otype) (Case4HeadT_flevel2_isLarge_pos (by otype) Obj.zeroTy hc4D)
          have hsm0 := isLargeT_zero_of_NoLargeSortT (by otype) Obj.zeroTy hDns
          orw_ [hsm0] at hlg0; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg0) (by otype)
        · ointro_c; ointro_c hiS; olift_c hlk; olift_c hc4'; olift_c hvar
          orw_ [hiS, lookT_cons_succ (by otype) (by otype) (by otype)] at hlk
          refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
          · ointro_c hz; olift_c hlk; orw_ [hz, ifzT_zero] at hlk
            exact Thm.exfalso ((zero_ne_succ (by otype)).mp hlk) (by otype)
          · ointro_c; ointro_c hS; olift_c hlk; olift_c hc4'; olift_c hvar; olift_c hiS
            let Γs := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
            orw_ [hS, ifzT_succ, sub_one_succ] at hlk
            have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
            orw_ [hAeq] at hc4'
            have hc4B := Case4HeadT_of_lift1_zero (by otype : Tm env Γs (.bvar 1)) hc4'
            unfold Case4VarLvl1Sub at hvar
            have sv := Thm.allE (Thm.allE hvar (by otype : Tm env Γs (.bvar 3))) (by otype : Tm env Γs (.bvar 1))
            onorm_c at sv
            orw_ [hiS, nthBvarT_extSubT_succ (by otype) (by otype) (by otype), flevelT_lift1_zero]
            exact (sv.mp hS).mp hc4B
      have s2 := Thm.allE (Thm.allE (Thm.allE sb' (by otype : Tm env Γc (extSubT (.bvar 4)))) (STy (by otype : Tm env Γc (.bvar 3))))
        (by otype : Tm env Γc (S (pair (sub (flevelT (parSubT (.bvar 4) (.bvar 3) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2))))
      onorm_c at s2
      have r2 := Thm.conjE2 (by otype) (by otype) ((s2.mp hvar2).mp hnsv1)
      have hp1 := parSubT_lam (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3))
        (by otype : Tm env Γc D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (by otype : Tm env Γc b1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
      have hp2 := parSubT_lam (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3))
        (by otype : Tm env Γc D2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (by otype : Tm env Γc b2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
      unfold lamE tagT at hp1 hp2
      orw_ [hp1, hp2, flevelT_lam (by otype) (by otype) (by otype), flevelT_lam (by otype) (by otype) (by otype)]
      exact Thm.conjI (by otype) (by otype) r1 r2)
    -- 7: forallEDF
    (fun {Δ _ u v _ _ _ _} _ hu hv _ _ _ _ hlu hlv _ _ _ _ => by
      unfold c4FLevel1P
      ointro_c; ointro_c _hcs; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn
      ointro_c hf2; ointro_c hlg; ointro_c; ointro_c; ointro_c; ointro_c _hvar; ointro_c _hnsv
      olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu
      olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu
      olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv
      olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv
      olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2
      olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg
      have him := le1T_imax_of_le1 (by otype) (by otype) hlu hlv
      refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) him)
        (fun h1 => by
          onorm_c at h1 ⊢; olift_c hlg
          let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) h1
          have hs := isLargeT_sort
            (by otype : Tm env Γ1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
            (by otype : Tm env Γ1 (.bvar 14))
          unfold sortE tagT at hs; orw_ [hs, h1, lit_sub 1 1, ifzT_zero] at hlg
          exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
        (fun h2 => by
          onorm_c at h2 ⊢; olift_c hf2
          orw_ [flevelT_sort (by otype) (by otype), h2, lit_sub 2 1, add_lit 1 2] at hf2
          exact Thm.exfalso ((lit_ne (by decide : 3 ≠ 2)).mp hf2) (by otype)))
    -- 8: defeqDF
    (fun {Δ _ _ _ _ _ _} _ _ _ _ _ _ hdA _ _ _ => by
      unfold c4FLevel1P
      ointro_c; ointro_c _hcs; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn
      ointro_c _hf2; ointro_c hlg; ointro_c; ointro_c; ointro_c; ointro_c _hvar; ointro_c _hnsv
      olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA
      olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA
      olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg
      have hns := Thm.conjE2 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hdA)
      have hsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env _ (.bvar 13)) hns
      orw_ [hsm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
    -- 9: beta
    (fun {Δ g D b B a} _ _ _ _ _ _ hda ihb iha => by
      unfold c4FLevel1P at ihb iha ⊢
      ointro_c; ointro_c hcs; ointro_c hfl; ointro_c hle3; ointro_c hc3; ointro_c hc4; ointro_c hsn
      ointro_c hf2; ointro_c hlg; ointro_c; ointro_c; ointro_c; ointro_c hvar; ointro_c hnsv
      olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb
      olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb
      olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha
      olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha
      olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda
      olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda
      olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs
      olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl
      olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3
      olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3
      olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4
      olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn
      olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2
      olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hvar
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hnsv
      have hDs := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hda hcs))
      have ha_ty := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 13)) hda hcs hfl).2
      have hDge1 : Thm env Γc (lit 1 ≤ₒ flevelT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13)) := by
        orw_ [← ha_ty]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
      have ha_sub : Thm env Γc (flevelT a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13) =ₒ
          sub (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13)) (lit 1)) := by
        orw_ [← ha_ty, sub_one_succ]
      have hDle3 := bdefeq_flevel_le3_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 13)) hda hcs hfl hle3
      have hD3 : Thm env Γc (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13) =ₒ lit 3 →ₒ
          isLargeFamT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift =ₒ zero) := by
        dsimp only [Γc] at hda hcs hfl hc3 ⊢
        ointro_c h3; olift_c hda; olift_c hcs; olift_c hfl; olift_c hc3
        exact bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hda hcs hfl hc3 h3
      have hD4 : Thm env Γc (zero <ₒ isLargeT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13) →ₒ
          flevelT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13) =ₒ lit 2 →ₒ
          Case4HeadT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift =ₒ zero) := by
        dsimp only [Γc] at hda hcs hfl hc4 ⊢
        ointro_c hdl; ointro_c h2; olift_c hda; olift_c hda; olift_c hcs; olift_c hcs; olift_c hfl; olift_c hfl; olift_c hc4; olift_c hc4; olift_c hdl
        exact bdefeq_Case4HeadT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hda hcs hfl hc4 hdl h2
      have hDsn : Thm env Γc (isLargeT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13) =ₒ zero →ₒ
          NoLargeSortT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift =ₒ zero) := by
        dsimp only [Γc] at hda hcs hfl hle3 hc3 hc4 hsn ⊢
        ointro_c hsm; olift_c hda; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn
        exact bdefeq_small_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hda hcs hfl hle3 hc3 hc4 hsn hsm
      have hans := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hda)
      have hasm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γc (.bvar 13)) hans
      have hBfl : Thm env Γc (flevelT B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
          (S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13)) (lit 1)) (.bvar 13))) =ₒ lit 2) := by
        orw_ [← ha_sub]; orw_ [flevelT_inst_zero (by otype) (by otype) (by otype)] at hf2; exact hf2
      have hBlg : Thm env Γc (zero <ₒ isLargeT B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
          (S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13)) (lit 1)) (.bvar 13)))) := by
        orw_ [← ha_sub]; orw_ [isLargeT_inst_zero (by otype) (by otype) (by otype) hasm] at hlg; exact hlg
      have sb := Thm.allE ihb (by otype : Tm env Γc (S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 13)) (lit 1)) (.bvar 13))))
      onorm_c at sb
      have sb' := (((((((sb.mp (CtxSortsOKT_cons (by otype) (by otype) hcs hDs)).mp
        (FLevelOKT_cons (by otype) (by otype) (by otype) hfl hDge1)).mp
        (CtxFLevelLe3T_cons (by otype) (by otype) (by otype) hle3 hDle3)).mp
        (CtxFLevel3IsLargeFamT_cons (by otype) (by otype) (by otype) hc3 hD3)).mp
        (CtxCase4HeadT_cons (by otype) (by otype) (by otype) hc4 hD4)).mp
        (CtxSmallNoLargeT_cons (by otype) (by otype) (by otype) hsn hDsn)).mp hBfl).mp hBlg
      -- LHS: appE (lamE D b) a
      have hvar1 := Case4VarLvl1Sub_ext (by otype) (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (by otype) (by otype) (by otype) hvar hnsv
      have hnsv1 := nsv_ext (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3)) hnsv
      onorm_c at hnsv1
      have s1 := Thm.allE (Thm.allE (Thm.allE sb' (by otype : Tm env Γc (extSubT (.bvar 4)))) (STy (by otype : Tm env Γc (.bvar 3))))
        (by otype : Tm env Γc (S (pair (sub (flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2))))
      onorm_c at s1
      have r1 := Thm.conjE1 (by otype) (by otype) ((s1.mp hvar1).mp hnsv1)
      have hp1 : Thm env Γc (parSubT (.bvar 4) (.bvar 3) (tagT 7 3 (pair (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
          b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) =ₒ
          appE (lamE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
            (parSubT (.bvar 4) (.bvar 3) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) := by
        have hpa := parSubT_app (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3))
          (by otype : Tm env Γc (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
          (by otype : Tm env Γc a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        have hpl := parSubT_lam (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3))
          (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (by otype : Tm env Γc b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        unfold appE at hpa; unfold lamE at hpl; orw_ [hpa, hpl]; unfold appE lamE; orefl
      have hLHS : Thm env Γc (flevelT (parSubT (.bvar 4) (.bvar 3) (tagT 7 3 (pair (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
          b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 2) =ₒ lit 1) := by
        orw_ [hp1]; unfold appE lamE tagT; orw_ [flevelT_app (by otype) (by otype) (by otype), flevelT_lam (by otype) (by otype) (by otype)]; exact r1
      -- RHS: instT b a 0
      have ha'1 : Thm env Γc (Case4HeadT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift =ₒ zero →ₒ
          flevelT (parSubT (.bvar 4) (.bvar 3) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 2) =ₒ lit 1) := by
        dsimp only [Γc] at iha hcs hfl hle3 hc3 hc4 hsn hvar hnsv ⊢
        ointro_c hDc4; olift_c iha; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn; olift_c hvar; olift_c hnsv
        have hpD := Case4HeadT_flevel2_isLarge_pos (by otype) (by otype : Tm env _ (.bvar 14)) hDc4
        have sa := Thm.allE iha (by otype : Tm env _ (.bvar 14)); onorm_c at sa
        have sa2 := Thm.allE (Thm.allE (Thm.allE ((((((((sa.mp hcs).mp hfl).mp hle3).mp hc3).mp hc4).mp hsn).mp (Thm.conjE1 (by otype) (by otype) hpD)).mp (Thm.conjE2 (by otype) (by otype) hpD))
          (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))
        onorm_c at sa2
        exact Thm.conjE1 (by otype) (by otype) ((sa2.mp hvar).mp hnsv)
      have ha'ns := NoLargeSortT_parSubT (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3)) (by otype) hans hnsv
      have hvar2 := Case4VarLvl1Sub_cons (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hvar ha'1
      have hnsv2 := nsv_cons (by otype) (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3)) ha'ns hnsv
      onorm_c at hnsv2
      have s2 := Thm.allE (Thm.allE (Thm.allE sb' (by otype : Tm env Γc (S (pair (parSubT (.bvar 4) (.bvar 3) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))))
        (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))
      onorm_c at s2
      have r2 := Thm.conjE1 (by otype) (by otype) ((s2.mp hvar2).mp hnsv2)
      have hRHS : Thm env Γc (flevelT (parSubT (.bvar 4) (.bvar 3) (instT b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
          a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero)) (.bvar 2) =ₒ lit 1) := by
        orw_ [parSubT_inst0_zero (by otype) (by otype) (by otype) (by otype)]; exact r2
      exact Thm.conjI (by otype) (by otype) hLHS hRHS)
    -- 10: eta
    (fun {Δ g e D B} _ _ _ _ _ ihe => by
      unfold c4FLevel1P at ihe ⊢
      ointro_c; ointro_c hcs; ointro_c hfl; ointro_c hle3; ointro_c hc3; ointro_c hc4; ointro_c hsn
      ointro_c hf2; ointro_c hlg; ointro_c; ointro_c; ointro_c; ointro_c hvar; ointro_c hnsv
      olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe
      olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe
      olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs
      olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl
      olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3; olift_c hle3
      olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3; olift_c hc3
      olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4
      olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn; olift_c hsn
      olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2
      olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hlg; olift_c hvar
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hnsv
      have se := Thm.allE ihe (by otype : Tm env Γc (.bvar 13)); onorm_c at se
      have se2 := Thm.allE (Thm.allE (Thm.allE ((((((((se.mp hcs).mp hfl).mp hle3).mp hc3).mp hc4).mp hsn).mp hf2).mp hlg)
        (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))
      onorm_c at se2
      have he1 := Thm.conjE1 (by otype) (by otype) ((se2.mp hvar).mp hnsv)
      have hpl : Thm env Γc (parSubT (.bvar 4) (.bvar 3) (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
          (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) zero)))) =ₒ
          lamE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (appE (liftT (lit 1) (parSubT (.bvar 4) (.bvar 3) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) := by
        have h1 := parSubT_lam (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3))
          (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (by otype : Tm env Γc (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) zero)))
        have h2 := parSubT_app (by otype : Tm env Γc (extSubT (.bvar 4))) (STy (by otype : Tm env Γc (.bvar 3)))
          (by otype : Tm env Γc (liftT (lit 1) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero)) Obj.zeroTy
        have h3 := parSubT_bvar (by otype : Tm env Γc (extSubT (.bvar 4))) (STy (by otype : Tm env Γc (.bvar 3))) Obj.zeroTy
        unfold bvarE tagT at h3; rw [lit_zero] at h3; orw_ [mul_zero, add_zero, nthBvarT_extSubT_zero (by otype) (by otype)] at h3
        unfold lamE at h1; unfold appE at h2
        orw_ [h1, h2, parSubT_ext_lift1_zero (by otype) (by otype) (by otype), h3]
        unfold lamE appE; orefl
      have hLHS : Thm env Γc (flevelT (parSubT (.bvar 4) (.bvar 3) (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
          (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) zero))))) (.bvar 2) =ₒ lit 1) := by
        orw_ [hpl]; unfold lamE appE tagT
        orw_ [flevelT_lam (by otype) (by otype) (by otype), flevelT_app (by otype) (by otype) (by otype), flevelT_lift1_zero, he1]
      exact Thm.conjI (by otype) (by otype) hLHS he1)
    -- 11: proofIrrel
    (fun {Δ g p h1 h2} _ _ _ _ hdp _ _ _ _ _ => by
      unfold c4FLevel1P
      ointro_c; ointro_c hcs; ointro_c hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn
      ointro_c hf2; ointro_c _hlg; ointro_c; ointro_c; ointro_c; ointro_c _hvar; ointro_c _hnsv
      olift_c hdp; olift_c hdp; olift_c hdp; olift_c hdp; olift_c hdp; olift_c hdp; olift_c hdp
      olift_c hdp; olift_c hdp; olift_c hdp; olift_c hdp; olift_c hdp; olift_c hdp; olift_c hdp
      olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs; olift_c hcs
      olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl; olift_c hfl
      olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _hnsv
      have hp := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (litTy 1) (by otype : Tm env Γc (.bvar 13)) hdp hcs hfl).2
      have h1 : Thm env Γc (flevelT (lit 1) (.bvar 13) =ₒ lit 2) := by
        have hs := flevelT_sort (env := env) Obj.zeroTy (by otype : Tm env Γc (.bvar 13))
        unfold tagT at hs; orw_ [mul_zero, zero_add] at hs
        orw_ [hs, levT_zero, lit_sub 1 1, zero_add (litTy 2)]
      orw_ [h1] at hp
      have hp1 := (succ_inj (by otype) (litTy 1)).mp hp
      orw_ [hp1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype))
    -- 12: extra
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_extra_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k u hu hle1 he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [c4FLevel1P_liftN]; unfold c4FLevel1P
          ointro_c; ointro_c _hcs; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn
          ointro_c hf2; ointro_c _hlg; ointro_c; ointro_c; ointro_c; ointro_c _hvar; ointro_c _hnsv
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
          olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
          olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
          olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
          olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2
          refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype : Tm env _ u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) hle1)
            (fun h1 => by
              onorm_c at h1 ⊢; olift_c hA'; olift_c hf2
              orw_ [hA', (flevelT_rec_parts_u1 (by otype : Tm env _ u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env _ (.bvar 14)) h1).2.2] at hf2
              exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype))
            (fun h2 => by
              onorm_c at h2 ⊢; olift_c he1'; olift_c he2'
              let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
              orw_ [he1', he2',
                parSubT_iotaSuccLhsT (by otype : Tm env Γ2 (.bvar 5)) (by otype : Tm env Γ2 (.bvar 4)) (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift),
                parSubT_iotaSuccRhsT (by otype : Tm env Γ2 (.bvar 5)) (by otype : Tm env Γ2 (.bvar 4)) (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)]
              have hi := flevelT_iota_u2 (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γ2 (.bvar 3)) h2
              exact Thm.conjI (by otype) (by otype) hi.2.2.1 hi.2.2.2))
        (fun Δ' k u hu hle1 he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [c4FLevel1P_liftN]; unfold c4FLevel1P
          ointro_c; ointro_c _hcs; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn
          ointro_c hf2; ointro_c _hlg; ointro_c; ointro_c; ointro_c; ointro_c _hvar; ointro_c _hnsv
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
          olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
          olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
          olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
          olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2; olift_c hf2
          refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype : Tm env _ u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) hle1)
            (fun h1 => by
              onorm_c at h1 ⊢; olift_c hA'; olift_c hf2
              orw_ [hA', (flevelT_rec_parts_u1 (by otype : Tm env _ u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env _ (.bvar 14)) h1).2.1] at hf2
              exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype))
            (fun h2 => by
              onorm_c at h2 ⊢; olift_c he1'; olift_c he2'
              let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
              orw_ [he1', he2',
                parSubT_iotaZeroLhsT (by otype : Tm env Γ2 (.bvar 5)) (by otype : Tm env Γ2 (.bvar 4)) (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift),
                parSubT_iotaZeroRhsT (by otype : Tm env Γ2 (.bvar 5)) (by otype : Tm env Γ2 (.bvar 4)) (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)]
              have hi := flevelT_iota_u2 (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γ2 (.bvar 3)) h2
              exact Thm.conjI (by otype) (by otype) hi.1 hi.2.1)))
    hg he1 he2 hA hd
  have s1 := Thm.allE hP hγ; onorm_c at s1
  have s2 := Thm.allE (Thm.allE (Thm.allE ((((((((s1.mp hcs).mp hfl).mp hle3).mp hc3).mp hc4).mp hsn).mp hf2).mp hlg) hθ) hsh) hγ1
  onorm_c at s2; exact (s2.mp hvar).mp hnsv

end Part0

/-! ### Part 1: `TypeEnvRelFull` Extractors and Target Helpers -/

section Part1
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 2400000

def Case4NonBasePos (e1 e2 A st : VExpr) : VExpr :=
  flevelT A (stγ st) =ₒ lit 2 →ₒ zero <ₒ isLargeT A (stγ st) →ₒ
    (zero <ₒ Case4BaseT A →ₒ
      zero <ₒ isParamMotiveLamT (krT e1 st) ∧ₒ zero <ₒ isParamMotiveLamT (krT e2 st)) ∧ₒ
    HygieneT (krT A st) =ₒ lit 1

def EnvNonBasePos (g θ sh st : VExpr) : VExpr :=
  ∀ₒ i, ∀ₒ A, lookT g.lift.lift i =ₒ S A →ₒ
    flevelT (parSubT θ.lift.lift sh.lift.lift A) (stγ st.lift.lift) =ₒ lit 2 →ₒ
    zero <ₒ isLargeT (parSubT θ.lift.lift sh.lift.lift A) (stγ st.lift.lift) →ₒ
    (zero <ₒ Case4BaseT (parSubT θ.lift.lift sh.lift.lift A) →ₒ
      zero <ₒ isParamMotiveLamT (krT (nthBvarT i θ.lift.lift sh.lift.lift) st.lift.lift)) ∧ₒ
    HygieneT (krT (parSubT θ.lift.lift sh.lift.lift A) st.lift.lift) =ₒ lit 1

@[obj_simp] theorem Case4NonBasePos_liftN {e1 e2 A st : VExpr} {m k : Nat} :
    (Case4NonBasePos e1 e2 A st).liftN m k =
      Case4NonBasePos (e1.liftN m k) (e2.liftN m k) (A.liftN m k) (st.liftN m k) := by
  simp only [Case4NonBasePos, imp_liftN, conj_liftN, EqN_liftN, sub_liftN_eq, S_liftN_nr, flevelT_liftN,
    stγ_liftN, lit_liftN, zero_liftN, isLargeT_liftN, Case4BaseT_liftN, isParamMotiveLamT_liftN,
    krT_liftN, HygieneT_liftN]

@[obj_simp] theorem Case4NonBasePos_inst {e1 e2 A st x : VExpr} {k : Nat} :
    (Case4NonBasePos e1 e2 A st).inst x k =
      Case4NonBasePos (e1.inst x k) (e2.inst x k) (A.inst x k) (st.inst x k) := by
  simp only [Case4NonBasePos, imp_inst, conj_inst, EqN_inst, sub_inst_eq, S_inst_nr, flevelT_inst,
    stγ_inst, lit_inst, zero_inst, isLargeT_inst, Case4BaseT_inst, isParamMotiveLamT_inst,
    krT_inst, HygieneT_inst]

@[obj_simp] theorem EnvNonBasePos_liftN {g θ sh st : VExpr} {m k : Nat} :
    (EnvNonBasePos g θ sh st).liftN m k =
      EnvNonBasePos (g.liftN m k) (θ.liftN m k) (sh.liftN m k) (st.liftN m k) := by
  simp only [EnvNonBasePos, all_liftN_nr, imp_liftN, conj_liftN, EqN_liftN, sub_liftN_eq, lookT_liftN, S_liftN_nr,
    flevelT_liftN, parSubT_liftN, stγ_liftN, lit_liftN, zero_liftN, isLargeT_liftN, Case4BaseT_liftN,
    isParamMotiveLamT_liftN, krT_liftN, nthBvarT_liftN, HygieneT_liftN,
    VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] theorem EnvNonBasePos_inst {g θ sh st x : VExpr} {k : Nat} :
    (EnvNonBasePos g θ sh st).inst x k =
      EnvNonBasePos (g.inst x k) (θ.inst x k) (sh.inst x k) (st.inst x k) := by
  simp only [EnvNonBasePos, all_inst_nr, imp_inst, conj_inst, EqN_inst, sub_inst_eq, lookT_inst, S_inst_nr,
    flevelT_inst, parSubT_inst, stγ_inst, lit_inst, zero_inst, isLargeT_inst, Case4BaseT_inst,
    isParamMotiveLamT_inst, krT_inst, nthBvarT_inst, HygieneT_inst,
    VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

theorem Case4NonBasePosTy {e1 e2 A st : VExpr}
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) (hst : Tm env Γ st) :
    env.HasType Γ (Case4NonBasePos e1 e2 A st) (.sort .zero) := by unfold Case4NonBasePos; otype

theorem EnvNonBasePosTy {g θ sh st : VExpr}
    (hg : Tm env Γ g) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hst : Tm env Γ st) :
    env.HasType Γ (EnvNonBasePos g θ sh st) (.sort .zero) := by unfold EnvNonBasePos; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine Case4NonBasePosTy ?_ ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine EnvNonBasePosTy ?_ ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| otype_kr_head)

private theorem levT_param0 : Thm env Γ (levT param0Code =ₒ zero) := by
  have heq : Thm env Γ (param0Code =ₒ S (tagT 4 3 zero)) := by
    unfold param0Code tagT; orw_ [mul_zero, zero_add]; orefl
  orw_ [heq]
  let n := S (tagT 4 3 zero)
  have hn : Tm env Γ n := by otype
  have hsub : Thm env Γ (sub n (lit 1) =ₒ tagT 4 3 zero) := sub_one_succ (by otype)
  have hmod : Thm env Γ (mod 4 (sub n (lit 1)) =ₒ lit 3) := by
    orw_ [hsub, mod_tag (k := 4) (by decide) Obj.zeroTy (litTy 3) (lit_lt (by decide))]
  have hl2 : Tms env Γ [n, hist levStep n] := by otype
  have h0s : Thm env Γ (ev (var 0) [n, hist levStep n] =ₒ S (tagT 4 3 zero)) := by
    rw [ev_var]; simp only [List.getD_cons_zero]; orefl
  have hstep := otrans (levT_eq hn) (ev_ifz_succ (f := levStep) rfl hl2 (by otype) h0s)
  have ht3 : Thm env Γ (ev (modC 4 (leq (var 0) (num 1))) [n, hist levStep n] =ₒ lit 3) := by
    orw_ [ev_modC, ev_leq rfl]; exact otrans (osymm (mod_eq (by otype))) hmod
  have hstep1 := otrans hstep (ev_ifz_succ rfl hl2 (litTy 2) ht3)
  have heqz1 : Thm env Γ (ev (eqz (modC 4 (leq (var 0) (num 1))) (num 1)) [n, hist levStep n] =ₒ lit 2) := by
    orw_ [ev_eqz, ht3, lit_sub 1 3, lit_sub 3 1, zero_add (litTy 2)]
  have hstep2 := otrans hstep1 (ev_ifz_succ rfl hl2 (litTy 1) heqz1)
  have heqz2 : Thm env Γ (ev (eqz (modC 4 (leq (var 0) (num 1))) (num 2)) [n, hist levStep n] =ₒ lit 1) := by
    orw_ [ev_eqz, ht3, lit_sub 2 3, lit_sub 3 2, zero_add (litTy 1)]
  have hstep3 := otrans hstep2 (ev_ifz_succ rfl hl2 Obj.zeroTy heqz2)
  rw [ev_num, lit_zero] at hstep3
  exact hstep3

private theorem HygieneT_instT_eq_c :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ k, HygieneT a =ₒ zero →ₒ HygieneT (instT e a k) =ₒ HygieneT e) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ a, ∀ₒ k, HygieneT a =ₒ zero →ₒ HygieneT (instT (.bvar 2) a k) =ₒ HygieneT (.bvar 2))
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ha0
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 1)))
      (fun hl => by onorm_c at hl ⊢; orw_ [instT_bvar_lt (by otype) (by otype) (by otype) hl])
      (fun hg => by
        olift_c ha0; onorm_c at hg ⊢
        refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (by otype) hg)
          (fun he => by
            olift_c ha0; onorm_c at he ⊢
            orw_ [← he, instT_bvar_eq (by otype) (by otype), HygieneT_liftT (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 4)) Obj.zeroTy, ha0, HygieneT_bvar_mul])
          (fun hgt => by onorm_c at hgt ⊢; orw_ [instT_bvar_gt (by otype) (by otype) (by otype) hgt, HygieneT_bvar_mul, HygieneT_bvar_mul]))
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _h; orw_ [instT_sort]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _h; orw_ [instT_const]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c ha0
    olift_c ih1; olift_c ih2
    have s1 := Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1)); onorm_c at s1
    have s2 := Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1)); onorm_c at s2
    orw_ [instT_app, HygieneT_app (by otype) (by otype), HygieneT_app (by otype) (by otype), s1.mp ha0, s2.mp ha0]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c ha0
    olift_c ih1; olift_c ih2
    have s1 := Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1)); onorm_c at s1
    have s2 := Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 2))) (STy (by otype : Tm env _ (.bvar 1))); onorm_c at s2
    orw_ [instT_lam, HygieneT_lam (by otype) (by otype), HygieneT_lam (by otype) (by otype), s1.mp ha0, s2.mp ha0]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c ha0
    olift_c ih1; olift_c ih2
    have s1 := Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1)); onorm_c at s1
    have s2 := Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 2))) (STy (by otype : Tm env _ (.bvar 1))); onorm_c at s2
    orw_ [instT_forallE, HygieneT_pi (by otype) (by otype), HygieneT_pi (by otype) (by otype), s1.mp ha0, s2.mp ha0]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih; ointro_c; ointro_c; ointro_c ha0
    olift_c ih
    have s := Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1)); onorm_c at s
    orw_ [instT_proj, HygieneT_proj (by otype) (by otype) (by otype), HygieneT_proj (by otype) (by otype) (by otype), s.mp ha0]

private theorem HygieneT_instT_eq {e a k : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a) (hk : Tm env Γ k)
    (ha0 : Thm env Γ (HygieneT a =ₒ zero)) :
    Thm env Γ (HygieneT (instT e a k) =ₒ HygieneT e) := by
  have s := Thm.allE (Thm.allE (Thm.allE (HygieneT_instT_eq_c (env := env)).weak0 he) ha) hk
  onorm_c at s; exact s.mp ha0

private theorem HygieneT_krT_Case4BaseT_eq1 {A st : VExpr}
    (hA : Tm env Γ A) (hst : Tm env Γ st)
    (hcb : Thm env Γ (Case4BaseT A =ₒ zero)) :
    Thm env Γ (HygieneT (krT A st) =ₒ lit 1) := by
  have hnat : Thm env Γ (HygieneT (numT (encExpr nat)) =ₒ zero) := by
    have heq : encExpr nat = encExpr (.const ``Nat []) := rfl
    rw [heq]; orw_ [numT_enc_const ``Nat [], HygieneT_const (by otype) (by otype)]
    have h0 : encList encLevel [] = 0 := rfl
    rw [h0]; orw_ [numT_zero, lsPosT_zero, add_zero]
    have hpos : Thm env Γ (zero <ₒ numT (encName ``Nat)) := by
      orw_ [numT_lit (encName ``Nat)]; exact lit_lt (by decide : 0 < encName ``Nat)
    exact ifzT_of_pos (numTTy _) (litTy 1) Obj.zeroTy hpos
  have hzero : Thm env Γ (HygieneT (numT (encExpr Incomplete.zero)) =ₒ zero) := by
    have heq : encExpr Incomplete.zero = encExpr (.const ``Nat.zero []) := rfl
    rw [heq]; orw_ [numT_enc_const ``Nat.zero [], HygieneT_const (by otype) (by otype)]
    have h0 : encList encLevel [] = 0 := rfl
    rw [h0]; orw_ [numT_zero, lsPosT_zero, add_zero]
    have hpos : Thm env Γ (zero <ₒ numT (encName ``Nat.zero)) := by
      orw_ [numT_lit (encName ``Nat.zero)]; exact lit_lt (by decide : 0 < encName ``Nat.zero)
    exact ifzT_of_pos (numTTy _) (litTy 1) Obj.zeroTy hpos
  have hsucc : Thm env Γ (HygieneT (numT (encExpr Incomplete.succ)) =ₒ zero) := by
    have heq : encExpr Incomplete.succ = encExpr (.const ``Nat.succ []) := rfl
    rw [heq]; orw_ [numT_enc_const ``Nat.succ [], HygieneT_const (by otype) (by otype)]
    have h0 : encList encLevel [] = 0 := rfl
    rw [h0]; orw_ [numT_zero, lsPosT_zero, add_zero]
    have hpos : Thm env Γ (zero <ₒ numT (encName ``Nat.succ)) := by
      orw_ [numT_lit (encName ``Nat.succ)]; exact lit_lt (by decide : 0 < encName ``Nat.succ)
    exact ifzT_of_pos (numTTy _) (litTy 1) Obj.zeroTy hpos
  have hbv : ∀ (i : Nat), Thm env Γ (HygieneT (numT (encExpr (.bvar i))) =ₒ zero) := fun i => by
    orw_ [numT_enc_bvar_mul i, numT_lit i, HygieneT_bvar_mul (litTy i)]
  have hmot1 : Thm env Γ (HygieneT (motiveTyT param0Code) =ₒ lit 1) := by
    unfold motiveTyT
    orw_ [HygieneT_pi (by otype) (by otype), hnat, HygieneT_sort param0CodeTy, levT_param0, ifzT_zero, zero_add (litTy 1)]
  have hzt0 : Thm env Γ (HygieneT (numT (encExpr zeroTy)) =ₒ zero) := by
    unfold zeroTy; orw_ [numT_enc_app (.bvar 0) Incomplete.zero, HygieneT_app (by otype) (by otype), hbv 0, hzero, add_zero]
  have hst0 : Thm env Γ (HygieneT (numT (encExpr succTy)) =ₒ zero) := by
    have heq : succTy = .forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))) := rfl
    rw [heq]
    orw_ [numT_enc_forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))),
      HygieneT_pi (by otype) (by otype), hnat,
      numT_enc_forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))),
      HygieneT_pi (by otype) (by otype),
      numT_enc_app (.bvar 2) (.bvar 0), HygieneT_app (by otype) (by otype), hbv 2, hbv 0,
      numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1)), HygieneT_app (by otype) (by otype), hbv 3,
      numT_enc_app Incomplete.succ (.bvar 1), HygieneT_app (by otype) (by otype), hsucc, hbv 1,
      add_zero, add_zero, add_zero, add_zero]
  have hrec1 : Thm env Γ (HygieneT (recTyT param0Code) =ₒ lit 1) := by
    unfold recTyT
    orw_ [HygieneT_pi (by otype) (by otype), hmot1, HygieneT_pi (by otype) (by otype), hzt0,
      HygieneT_pi (by otype) (by otype), hst0, HygieneT_pi (by otype) (by otype), hnat,
      numT_enc_app (.bvar 3) (.bvar 0), HygieneT_app (by otype) (by otype), hbv 3, hbv 0,
      add_zero, add_zero, add_zero, add_zero, add_zero]
  have hiz1 : Thm env Γ (HygieneT (iotaZeroTyT param0Code) =ₒ lit 1) := by
    unfold iotaZeroTyT
    orw_ [HygieneT_pi (by otype) (by otype), hmot1, HygieneT_pi (by otype) (by otype), hzt0,
      HygieneT_pi (by otype) (by otype), hst0,
      numT_enc_app (.bvar 2) Incomplete.zero, HygieneT_app (by otype) (by otype), hbv 2, hzero,
      add_zero, add_zero, add_zero, add_zero]
  have his1 : Thm env Γ (HygieneT (iotaSuccTyT param0Code) =ₒ lit 1) := by
    unfold iotaSuccTyT
    orw_ [HygieneT_pi (by otype) (by otype), hmot1, HygieneT_pi (by otype) (by otype), hzt0,
      HygieneT_pi (by otype) (by otype), hst0, HygieneT_pi (by otype) (by otype), hnat,
      numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0)), HygieneT_app (by otype) (by otype), hbv 3,
      numT_enc_app Incomplete.succ (.bvar 0), HygieneT_app (by otype) (by otype), hsucc, hbv 0,
      add_zero, add_zero, add_zero, add_zero, add_zero, add_zero]
  obtain ⟨_, hu2, hdisj⟩ := Case4BaseT_elim hA hcb
  refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
    (fun hr => by onorm_c at hr; olift_c hu2; olift_c hrec1; orw_ [hr, krT_recTyT_u2 (by otype) (by otype) hu2, hrec1])
    (fun hrest => by
      onorm_c at hrest; olift_c hu2; olift_c hiz1; olift_c his1
      exact Thm.disjEH (by otype) (by otype) (by otype) hrest
        (fun hz => by onorm_c at hz; olift_c hu2; olift_c hiz1; orw_ [hz, krT_iotaZeroTyT_u2 (by otype) (by otype) hu2, hiz1])
        (fun hs => by onorm_c at hs; olift_c hu2; olift_c his1; orw_ [hs, krT_iotaSuccTyT_u2 (by otype) (by otype) hu2, his1]))

private theorem HygieneT_krT_Case4HeadT_pos_c :
    Thm env [] (∀ₒ A, ∀ₒ st, Case4HeadT A =ₒ zero →ₒ zero <ₒ HygieneT (krT A st)) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c hc4
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hc4
  have hpi := Case4HeadT_is_pi (by otype : Tm env Γc (.bvar 3)) hc4
  have hm5 : Thm env Γc (mod 7 (.bvar 3) =ₒ lit 5) := by
    orw_ [hpi]; unfold piE; exact mod_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide))
  have hltB := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype))
    (tag7_sub_lt (by decide) (by decide) (by otype : Tm env Γc (.bvar 3)) hm5)
  dsimp only [Γc] at hpi hltB ⊢
  orw_ [hpi] at hc4; orw_ [hpi]
  refine Thm.disjEH (by otype) (by otype) (by otype) (Case4HeadT_pi_cases (by otype) (by otype) hc4)
    (fun hb => by
      onorm_c at hb ⊢
      orw_ [HygieneT_krT_Case4BaseT_eq1 (by otype) (by otype) hb]
      exact zero_lt_succ Obj.zeroTy)
    (fun hstep => by
      onorm_c at hstep ⊢; olift_c ih; olift_c hltB
      let Γs := (fun {Γ} (_ : Thm env Γ _) => Γ) hstep
      have hBc4 := Thm.conjE2 (by otype) (by otype) hstep
      have hflB := Thm.conjE1 (by otype) (by otype)
        (Case4HeadT_flevel2_isLarge_pos (by otype) (by otype : Tm env Γs (S (pair (sub (flevelT (fst (div 7 (.bvar 4))) (stγ (.bvar 2))) (lit 1)) (stγ (.bvar 2))))) hBc4)
      have hkr_pi := krT_pi (by otype : Tm env Γs (fst (div 7 (.bvar 4)))) (by otype : Tm env Γs (snd (div 7 (.bvar 4)))) (by otype : Tm env Γs (.bvar 2))
      orw_ [hflB] at hkr_pi
      have hne21 : Thm env Γs (zero <ₒ eqzT (lit 2) (lit 1)) :=
        eqzT_pos_of_ne (litTy 2) (litTy 1) (by ointro_c h; exact (succ_ne_zero Obj.zeroTy).mp ((succ_inj (litTy 1) Obj.zeroTy).mp h))
      orw_ [ifzT_of_pos (hpos := lit_lt (by decide : 0 < 2)), ifzT_of_pos (hpos := hne21)] at hkr_pi
      have s := Thm.allE ih (by otype : Tm env Γs (snd (div 7 (.bvar 4)))); onorm_c at s
      have s2 := Thm.allE (s.mp hltB) (by otype : Tm env Γs (extSt (fst (div 7 (.bvar 4))) (.bvar 2))); onorm_c at s2
      have hposB := s2.mp hBc4
      orw_ [hkr_pi]; unfold piE; orw_ [HygieneT_pi (by otype) (by otype)]
      exact lt_of_lt_of_le Obj.zeroTy (by otype) (by otype) hposB (le_add_left (by otype) (by otype)))

private theorem HygieneT_krT_Case4HeadT_pos {A st : VExpr}
    (hA : Tm env Γ A) (hst : Tm env Γ st) (hc4 : Thm env Γ (Case4HeadT A =ₒ zero)) :
    Thm env Γ (zero <ₒ HygieneT (krT A st)) := by
  have s := Thm.allE (Thm.allE (HygieneT_krT_Case4HeadT_pos_c (env := env)).weak0 hA) hst
  onorm_c at s; exact s.mp hc4

private theorem isParamMotiveLamT_pos_of_lam_dom_hyg {D b : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (hhyg : Thm env Γ (HygieneT D =ₒ zero)) :
    Thm env Γ (zero <ₒ isParamMotiveLamT (lamE D b)) := by
  refine cases_zero_succ (by otype : Tm env Γ (isParamMotiveLamT (lamE D b))) (by otype) ?_ ?_
  · ointro_c hz; olift_c hhyg
    unfold isParamMotiveLamT at hz
    have h1 := (add_eq_zero_both' (by otype) (by otype) hz).2
    obtain ⟨h2a, h2b⟩ := add_eq_zero_both' (by otype) (by otype) h1
    orw_ [fst_div7_lam (by otype) (by otype)] at h2a
    orw_ [fst_div7_lam (by otype) (by otype)] at h2b
    have hm5 := eq_of_eqzT_eq_zero (by otype) (litTy 5) h2a
    have hsd := eq_of_eqzT_eq_zero (by otype) (by otype) h2b
    have hDeq := expr_decomp_pi (by otype : Tm env _ D.lift) hm5
    orw_ [hsd] at hDeq
    unfold sortE at hDeq
    orw_ [hDeq] at hhyg; unfold piE at hhyg
    orw_ [HygieneT_pi (by otype) (by otype), HygieneT_sort param0CodeTy, levT_param0, ifzT_zero] at hhyg
    have h10 := (add_eq_zero_both' (by otype) (litTy 1) hhyg).2
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h10) (by otype)
  · ointro_c; ointro_c hS; orw_ [hS]; exact zero_lt_succ (by otype)

private theorem isParamMotiveLamT_pos_of_hyg {e : VExpr}
    (he : Tm env Γ e) (hhyg : Thm env Γ (HygieneT e =ₒ zero)) :
    Thm env Γ (zero <ₒ isParamMotiveLamT e) := by
  refine cases_zero_succ (by otype : Tm env Γ (isParamMotiveLamT e)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hhyg
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
    unfold isParamMotiveLamT at hz
    have h1 := add_eq_zero_both' (by otype) (by otype) hz
    have hm4 := eq_of_eqzT_eq_zero (by otype) (litTy 4) h1.1
    have heq := expr_decomp_lam (by otype : Tm env Γc e.lift) hm4
    orw_ [heq] at hhyg; unfold lamE at hhyg; orw_ [HygieneT_lam (by otype) (by otype)] at hhyg
    have hDhyg := (add_eq_zero_both' (by otype) (by otype) hhyg).1
    have hpos := isParamMotiveLamT_pos_of_lam_dom_hyg (by otype : Tm env Γc (fst (div 7 e.lift)))
      (by otype : Tm env Γc (snd (div 7 e.lift))) hDhyg
    orw_ [← heq] at hpos; unfold isParamMotiveLamT at hpos; orw_ [hz] at hpos
    exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype)
  · ointro_c; ointro_c hS; orw_ [hS]; exact zero_lt_succ (by otype)

theorem EnvNonBasePos_zero : Thm env Γ (EnvNonBasePos zero zero zero (packSt zero zero zero zero zero)) := by
  unfold EnvNonBasePos; ointro_c; ointro_c; ointro_c hlk; ointro_c _h; ointro_c _h
  olift_c hlk; olift_c hlk
  orw_ [lookT_zero (by otype)] at hlk
  exact Thm.exfalso ((succ_ne_zero (by otype)).mp (osymm hlk)) (by otype)

theorem EnvNonBasePos_lift {m g θ sh st st' : VExpr}
    (hm : Tm env Γ m) (hg : Tm env Γ g) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh)
    (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hlst : Thm env Γ (LiftStRel m st st'))
    (hnbp : Thm env Γ (EnvNonBasePos g θ sh st)) :
    Thm env Γ (EnvNonBasePos g (liftListT m zero θ) (add m sh) st') := by
  unfold EnvNonBasePos at hnbp ⊢
  ointro_c; ointro_c; ointro_c hlk; ointro_c hf2; ointro_c hlg
  olift_c hlst; olift_c hlst; olift_c hlst; olift_c hlst; olift_c hlst
  olift_c hnbp; olift_c hnbp; olift_c hnbp; olift_c hnbp; olift_c hnbp
  olift_c hlk; olift_c hlk; olift_c hf2
  orw_ [parSubT_liftListT (by otype) (by otype) (by otype) (by otype),
    LiftStRel_flevel (by otype) (by otype) (by otype) (by otype) hlst] at hf2
  orw_ [parSubT_liftListT (by otype) (by otype) (by otype) (by otype),
    LiftStRel_isLarge (by otype) (by otype) (by otype) (by otype) hlst] at hlg
  have s := Thm.allE (Thm.allE hnbp (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)); onorm_c at s
  have hres := ((s.mp hlk).mp hf2).mp hlg
  have hpos_imp := Thm.conjE1 (by otype) (by otype) hres
  have hhyg1 := Thm.conjE2 (by otype) (by otype) hres
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · ointro_c hnb; olift_c hpos_imp; olift_c hlst
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hnb
    have hnb0 : Thm env Γc (zero <ₒ Case4BaseT (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift (.bvar 4))) := by
      dsimp only [Γc] at hnb ⊢
      refine cases_zero_succ (by otype : Tm env _ (Case4BaseT (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift (.bvar 4)))) (by otype) ?_ ?_
      · ointro_c hz; olift_c hnb
        orw_ [parSubT_liftListT (by otype) (by otype) (by otype) (by otype),
          Case4BaseT_closed_liftT (by otype) (by otype) Obj.zeroTy hz, hz] at hnb
        exact Thm.exfalso (not_lt_zero Obj.zeroTy hnb) (by otype)
      · ointro_c; ointro_c hS; orw_ [hS]; exact zero_lt_succ (by otype)
    dsimp only [Γc] at hnb0
    have hpos0 := hpos_imp.mp hnb0
    orw_ [nthBvarT_liftListT_zero (by otype) (by otype) (by otype) (by otype),
      LiftStRel_kr (by otype) (by otype) (by otype) (by otype) hlst]
    refine cases_zero_succ (by otype : Tm env _ (isParamMotiveLamT (liftT m.lift.lift.lift.lift.lift.lift
      (krT (nthBvarT (.bvar 5) θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift) zero))) (by otype) ?_ ?_
    · ointro_c hz; olift_c hpos0
      have hz0 := (Thm.iffE1 (by otype) (by otype) (isParamMotiveLamT_liftT (by otype) (by otype) Obj.zeroTy)).mp hz
      orw_ [hz0] at hpos0; exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos0) (by otype)
    · ointro_c; ointro_c hS; orw_ [hS]; exact zero_lt_succ (by otype)
  · orw_ [parSubT_liftListT (by otype) (by otype) (by otype) (by otype),
      LiftStRel_kr (by otype) (by otype) (by otype) (by otype) hlst,
      HygieneT_liftT (by otype) (by otype) Obj.zeroTy, hhyg1]

theorem EnvNonBasePos_ext_small {g θ sh st D : VExpr}
    (hg : Tm env Γ g) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hst : Tm env Γ st) (hD : Tm env Γ D)
    (hDns : Thm env Γ (NoLargeSortT D =ₒ zero))
    (hnsv : Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero))
    (hnbp : Thm env Γ (EnvNonBasePos g θ sh st)) :
    Thm env Γ (EnvNonBasePos (S (pair D g)) (extSubT θ) (S sh) (extSt (parSubT θ sh D) st)) := by
  unfold EnvNonBasePos at hnbp ⊢
  ointro_c; ointro_c; ointro_c hlk; ointro_c hf2; ointro_c hlg
  olift_c hDns; olift_c hDns; olift_c hDns; olift_c hDns; olift_c hDns
  olift_c hnsv; olift_c hnsv; olift_c hnsv; olift_c hnsv; olift_c hnsv
  olift_c hnbp; olift_c hnbp; olift_c hnbp; olift_c hnbp; olift_c hnbp
  olift_c hlk; olift_c hlk; olift_c hf2
  refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hlk; olift_c hlg; olift_c hDns; olift_c hnsv
    let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
    orw_ [hz, lookT_cons_zero (by otype) (by otype)] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
    have hDns' := NoLargeSortT_parSubT (by otype : Tm env Γ0 θ.lift.lift.lift.lift.lift.lift)
      (by otype : Tm env Γ0 sh.lift.lift.lift.lift.lift.lift)
      (by otype : Tm env Γ0 D.lift.lift.lift.lift.lift.lift) hDns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
    have hsm : Thm env Γ0 (isLargeT (parSubT (extSubT θ.lift.lift.lift.lift.lift.lift) (S sh.lift.lift.lift.lift.lift.lift) (.bvar 4))
        (stγ (extSt (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift D.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift)) =ₒ zero) := by
      orw_ [hAeq, parSubT_ext_lift1_zero (by otype) (by otype) (by otype)]
      exact isLargeT_zero_of_NoLargeSortT (by otype) (by otype) (by orw_ [NoLargeSortT_liftT (litTy 1) (by otype) Obj.zeroTy, hDns'])
    orw_ [hsm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)
  · ointro_c; ointro_c hS; olift_c hlk; olift_c hlk; olift_c hf2; olift_c hf2; olift_c hlg; olift_c hlg
    olift_c hnbp; olift_c hnbp
    orw_ [hS, lookT_cons_succ (by otype) (by otype) (by otype)] at hlk
    refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
    · ointro_c hz0; olift_c hlk; orw_ [hz0, ifzT_zero] at hlk
      exact Thm.exfalso ((succ_ne_zero (by otype)).mp (osymm hlk)) (by otype)
    · ointro_c; ointro_c hS0; olift_c hlk; olift_c hlk; olift_c hf2; olift_c hf2; olift_c hlg; olift_c hlg
      olift_c hnbp; olift_c hnbp; olift_c hS; olift_c hS
      let Γs := (fun {Γ} (_ : Thm env Γ _) => Γ) hS0
      orw_ [hS0, ifzT_succ, sub_one_succ] at hlk
      have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
      have hnb1 := EnvNonBasePos_lift (litTy 1) (by otype : Tm env Γs g.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (by otype : Tm env Γs θ.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (by otype : Tm env Γs sh.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (by otype : Tm env Γs st.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (by otype : Tm env Γs (extSt (parSubT θ.lift.lift.lift.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift.lift.lift.lift D.lift.lift.lift.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift.lift.lift.lift))
        (LiftStRel_ext (by otype) (by otype)) hnbp
      unfold EnvNonBasePos at hnb1
      have s := Thm.allE (Thm.allE hnb1 (by otype : Tm env Γs (.bvar 3))) (by otype : Tm env Γs (.bvar 1)); onorm_c at s
      have hps : Thm env Γs (parSubT (extSubT θ.lift.lift.lift.lift.lift.lift.lift.lift.lift) (S sh.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 7) =ₒ
          parSubT (liftListT (lit 1) zero θ.lift.lift.lift.lift.lift.lift.lift.lift.lift) (add (lit 1) sh.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 1)) := by
        orw_ [hAeq, parSubT_ext_lift1_zero (by otype) (by otype) (by otype),
          parSubT_liftListT (litTy 1) (by otype) (by otype) (by otype)]
      orw_ [hps] at hf2; orw_ [hps] at hlg; orw_ [hps]
      orw_ [hS, nthBvarT_extSubT_succ (by otype) (by otype) (by otype),
        ← nthBvarT_liftListT_zero (by otype) (litTy 1) (by otype) (by otype)]
      exact ((s.mp hS0).mp hf2).mp hlg

theorem EnvNonBasePos_beta_cons {g θ sh st D a' : VExpr}
    (hg : Tm env Γ g) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hst : Tm env Γ st)
    (hD : Tm env Γ D) (ha' : Tm env Γ a')
    (hnbp : Thm env Γ (EnvNonBasePos g θ sh st))
    (ha'nbp : Thm env Γ (flevelT (parSubT θ sh D) (stγ st) =ₒ lit 2 →ₒ
      zero <ₒ isLargeT (parSubT θ sh D) (stγ st) →ₒ
      (zero <ₒ Case4BaseT (parSubT θ sh D) →ₒ zero <ₒ isParamMotiveLamT (krT a' st)) ∧ₒ
      HygieneT (krT (parSubT θ sh D) st) =ₒ lit 1)) :
    Thm env Γ (EnvNonBasePos (S (pair D g)) (S (pair a' θ)) sh st) := by
  unfold EnvNonBasePos at hnbp ⊢
  ointro_c; ointro_c; ointro_c hlk; ointro_c hf2; ointro_c hlg
  olift_c hnbp; olift_c hnbp; olift_c hnbp; olift_c hnbp; olift_c hnbp
  olift_c ha'nbp; olift_c ha'nbp; olift_c ha'nbp; olift_c ha'nbp; olift_c ha'nbp
  olift_c hlk; olift_c hlk; olift_c hf2
  refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hlk; olift_c hf2; olift_c hlg; olift_c ha'nbp
    orw_ [hz, lookT_cons_zero (by otype) (by otype)] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
    orw_ [hAeq, parSubT_cons_lift1_zero (by otype) (by otype) (by otype) (by otype)] at hf2; orw_ [hAeq, parSubT_cons_lift1_zero (by otype) (by otype) (by otype) (by otype)] at hlg; orw_ [hAeq, parSubT_cons_lift1_zero (by otype) (by otype) (by otype) (by otype)]
    orw_ [hz, nthBvarT_zero_cons (by otype) (by otype) (by otype)]
    exact (ha'nbp.mp hf2).mp hlg
  · ointro_c; ointro_c hS; olift_c hlk; olift_c hlk; olift_c hf2; olift_c hf2; olift_c hlg; olift_c hlg
    olift_c hnbp; olift_c hnbp
    orw_ [hS, lookT_cons_succ (by otype) (by otype) (by otype)] at hlk
    refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
    · ointro_c hz0; olift_c hlk; orw_ [hz0, ifzT_zero] at hlk
      exact Thm.exfalso ((succ_ne_zero (by otype)).mp (osymm hlk)) (by otype)
    · ointro_c; ointro_c hS0; olift_c hlk; olift_c hlk; olift_c hf2; olift_c hf2; olift_c hlg; olift_c hlg
      olift_c hnbp; olift_c hnbp; olift_c hS; olift_c hS
      orw_ [hS0, ifzT_succ, sub_one_succ] at hlk
      have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
      orw_ [hAeq, parSubT_cons_lift1_zero (by otype) (by otype) (by otype) (by otype)] at hf2; orw_ [hAeq, parSubT_cons_lift1_zero (by otype) (by otype) (by otype) (by otype)] at hlg; orw_ [hAeq, parSubT_cons_lift1_zero (by otype) (by otype) (by otype) (by otype)]
      have s := Thm.allE (Thm.allE hnbp (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 1)); onorm_c at s
      orw_ [hS, nthBvarT_succ_cons (by otype) (by otype) (by otype) (by otype)]
      exact ((s.mp hS0).mp hf2).mp hlg

structure EnvData {env : Typing} [ObjEnv env] {Γ : List VExpr}
    (Δ g γ θ sh st : VExpr) where
  henvF : Thm env Γ (TypeEnvRelFull Δ g γ θ sh st)
  hnbp : Thm env Γ (EnvNonBasePos g θ sh st)
  hcs : Thm env Γ (CtxSortsOKT g)
  hfl : Thm env Γ (FLevelOKT g γ)
  hle3 : Thm env Γ (CtxFLevelLe3T g γ)
  hc3 : Thm env Γ (CtxFLevel3IsLargeFamT g γ)
  hc4 : Thm env Γ (CtxCase4HeadT g γ)
  hsn : Thm env Γ (CtxSmallNoLargeT g γ)
  hch : Thm env Γ (CtxHygieneT Δ)
  hfv : Thm env Γ (∀ₒ i, flevelT (nthBvarT i θ.lift sh.lift) (stγ st.lift) =ₒ nthLvlT i γ.lift)
  hnsv : Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero)
  hvars : Thm env Γ (∀ₒ i, ∀ₒ A, lookT g.lift.lift i =ₒ S A →ₒ
    KrCasesOK Δ.lift.lift (nthBvarT i θ.lift.lift sh.lift.lift)
      (nthBvarT i θ.lift.lift sh.lift.lift) (parSubT θ.lift.lift sh.lift.lift A) st.lift.lift)
  hfull : Thm env Γ (∀ₒ i, ∀ₒ A, lookT g.lift.lift i =ₒ S A →ₒ
    AppCompatAll (nthBvarT i θ.lift.lift sh.lift.lift) ∧ₒ
    (flevelT (parSubT θ.lift.lift sh.lift.lift A) (stγ st.lift.lift) =ₒ lit 2 →ₒ
     zero <ₒ isLargeT (parSubT θ.lift.lift sh.lift.lift A) (stγ st.lift.lift) →ₒ
     Case4DomOK (nthBvarT i θ.lift.lift sh.lift.lift) st.lift.lift) ∧ₒ
    (Case4HeadT A =ₒ zero →ₒ
     ∀ₒ m, ∀ₒ γ1, flevelT (liftT m (nthBvarT i θ.lift.lift.lift.lift sh.lift.lift.lift.lift) zero) γ1 =ₒ lit 1))

theorem unpackEnv {Δ g γ θ sh st : VExpr}
    (hΔ : Tm env Γ Δ) (hg : Tm env Γ g) (hγ : Tm env Γ γ)
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hst : Tm env Γ st)
    (henv : Thm env Γ (TypeEnvRelFull Δ g γ θ sh st ∧ₒ EnvNonBasePos g θ sh st)) :
    EnvData (env := env) (Γ := Γ) Δ g γ θ sh st := by
  have henvF := Thm.conjE1 (by otype) (by otype) henv
  have hnbp := Thm.conjE2 (by otype) (by otype) henv
  have hF := henvF
  unfold TypeEnvRelFull at hF
  have he := Thm.conjE1 (by otype) (by otype) hF
  have hfull := Thm.conjE2 (by otype) (by otype) hF
  unfold TypeEnvRel at he
  have hcs := Thm.conjE1 (by otype) (by otype) he; have r1 := Thm.conjE2 (by otype) (by otype) he
  have hfl := Thm.conjE1 (by otype) (by otype) r1; have r2 := Thm.conjE2 (by otype) (by otype) r1
  have hle3 := Thm.conjE1 (by otype) (by otype) r2; have r3 := Thm.conjE2 (by otype) (by otype) r2
  have hc3 := Thm.conjE1 (by otype) (by otype) r3; have r4 := Thm.conjE2 (by otype) (by otype) r3
  have hc4 := Thm.conjE1 (by otype) (by otype) r4; have r5 := Thm.conjE2 (by otype) (by otype) r4
  have hsn := Thm.conjE1 (by otype) (by otype) r5; have r6 := Thm.conjE2 (by otype) (by otype) r5
  have hch := Thm.conjE1 (by otype) (by otype) r6; have r7 := Thm.conjE2 (by otype) (by otype) r6
  have hfv := Thm.conjE1 (by otype) (by otype) r7; have r8 := Thm.conjE2 (by otype) (by otype) r7
  have hnsv := Thm.conjE1 (by otype) (by otype) r8; have hvars := Thm.conjE2 (by otype) (by otype) r8
  exact ⟨henvF, hnbp, hcs, hfl, hle3, hc3, hc4, hsn, hch, hfv, hnsv, hvars, hfull⟩

set_option maxHeartbeats 4800000 in
private theorem okTyT_of_Case4HeadT_c :
    Thm env [] (∀ₒ A, Case4HeadT A =ₒ zero →ₒ okTyT A =ₒ zero) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c hc4; olift_c ih
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hc4
  have hA : Tm env Γc (.bvar 2) := by otype
  have heq := Case4HeadT_is_pi hA hc4
  have hm5 : Thm env Γc (mod 7 (.bvar 2) =ₒ lit 5) := by
    orw_ [heq]; unfold piE; exact mod_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide))
  have hdiv := tag7_sub_lt (by decide) (by decide) hA hm5
  have hBlt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv
  orw_ [heq] at hc4; orw_ [heq]
  have hD_t : Tm env Γc (fst (div 7 (.bvar 2))) := by otype
  have hB_t : Tm env Γc (snd (div 7 (.bvar 2))) := by otype
  have hcases := Case4HeadT_pi_cases hD_t hB_t hc4
  dsimp only [Γc] at ih hBlt hcases ⊢
  refine Thm.disjEH (by otype) (by otype) (by otype) hcases
    (fun hbase => by
      onorm_c at hbase ⊢
      let Γb := (fun {Γ} (_ : Thm env Γ _) => Γ) hbase
      obtain ⟨hle1, _hu2, hdisj⟩ := Case4BaseT_elim (by otype) hbase
      have hBns := Case4BaseT_body_NoLargeSortT (by otype) (by otype) hbase
      have h1 := Case4BaseT_fst_div7 (by otype : Tm env Γb (piE (fst (div 7 (.bvar 3))) (snd (div 7 (.bvar 3))))) hbase
      have hm_eq := otrans (osymm (fst_div7_pi (by otype : Tm env Γb (fst (div 7 (.bvar 3)))) (by otype : Tm env Γb (snd (div 7 (.bvar 3)))))) h1
      orw_ [hm_eq]; exact okTyT_pi_motive (by otype) (by otype) hle1 hBns)
    (fun hstep => by
      onorm_c at hstep ⊢; olift_c ih; olift_c hBlt
      have hnsD := Thm.conjE1 (by otype) (by otype) hstep
      have hcB := Thm.conjE2 (by otype) (by otype) hstep
      have s := Thm.allE ih (by otype : Tm env _ (snd (div 7 (.bvar 3)))); onorm_c at s
      have hokB := (s.mp hBlt).mp hcB
      orw_ [okTyT_pi (by otype) (by otype), hnsD, hokB, add_zero, zero_mul])

private theorem okTyT_of_isLargeFamT_c :
    Thm env [] (∀ₒ A, isLargeFamT A =ₒ zero →ₒ okTyT A =ₒ zero) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c hlf; olift_c ih
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hlf
  have hA : Tm env Γc (.bvar 2) := by otype
  have hlt7 : Thm env Γc (mod 7 (.bvar 2) <ₒ lit 7) :=
    Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) hA)
  dsimp only [Γc] at ih hlf hlt7
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 2))) (by otype) hlt7 fun tg htg => ?_
  ointro_c htag; olift_c ih; olift_c hlf
  match tg, htg with
  | 0, _ =>
    have heq := expr_decomp_bvar (by otype : Tm env _ (.bvar 3)) htag
    orw_ [heq, bvarE_eq_mul7 (by otype), isLargeFamT_bvar_mul (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 1, _ =>
    have heq := expr_decomp_sort (by otype : Tm env _ (.bvar 3)) htag
    orw_ [heq] at hlf; orw_ [heq]
    orw_ [isLargeFamT_sort (by otype)] at hlf
    have h2 := eq_of_eqzT_eq_zero (by otype) (litTy 2) hlf
    orw_ [okTyT_sort (by otype)]
    exact (Thm.iffE2 (by otype) (by otype) (le1T_iff_levT (by otype))).mp (Thm.disjI2 (by otype) (by otype) h2)
  | 2, _ =>
    have heq := expr_decomp_const (by otype : Tm env _ (.bvar 3)) htag
    orw_ [heq] at hlf; unfold constE at hlf; orw_ [isLargeFamT_const_p (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 3, _ =>
    have heq := expr_decomp_app (by otype : Tm env _ (.bvar 3)) htag
    orw_ [heq, isLargeFamT_app (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 4, _ =>
    have heq := expr_decomp_lam (by otype : Tm env _ (.bvar 3)) htag
    orw_ [heq, isLargeFamT_lam (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 5, _ =>
    let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env Γc1 (.bvar 3)) htag
    have hBlt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv
    have heq := expr_decomp_pi (by otype : Tm env Γc1 (.bvar 3)) htag
    orw_ [heq] at hlf; orw_ [heq]
    orw_ [isLargeFamT_pi (by otype) (by otype)] at hlf
    have hp := add_eq_zero_both' (by otype) (by otype) hlf
    have s := Thm.allE ih (by otype : Tm env Γc1 (snd (div 7 (.bvar 3)))); onorm_c at s
    have hokB := (s.mp hBlt).mp hp.2
    orw_ [okTyT_pi (by otype) (by otype), hp.1, hokB, add_zero, zero_mul]
  | 6, _ =>
    have heq := expr_decomp_proj (by otype : Tm env _ (.bvar 3)) htag
    orw_ [heq, isLargeFamT_proj (by otype) (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)

theorem CtxOkTyT_of_EnvData {Δ g γ θ sh st : VExpr}
    (_hΔ : Tm env Γ Δ) (hg : Tm env Γ g) (hγ : Tm env Γ γ)
    (_hθ : Tm env Γ θ) (_hsh : Tm env Γ sh) (_hst : Tm env Γ st)
    (ed : EnvData (env := env) (Γ := Γ) Δ g γ θ sh st) :
    Thm env Γ (CtxOkTyT g) := by
  unfold CtxOkTyT
  have hfl := ed.hfl; have hle3 := ed.hle3; have hc3 := ed.hc3; have hc4 := ed.hc4; have hsn := ed.hsn
  ointro_c; ointro_c; ointro_c hlk
  olift_c hfl; olift_c hfl; olift_c hfl
  olift_c hle3; olift_c hle3; olift_c hle3
  olift_c hc3; olift_c hc3; olift_c hc3
  olift_c hc4; olift_c hc4; olift_c hc4
  olift_c hsn; olift_c hsn; olift_c hsn
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hlk
  have hi : Tm env Γc (.bvar 2) := by otype
  have hA : Tm env Γc (.bvar 1) := by otype
  unfold FLevelOKT at hfl
  have hfl_all := Thm.conjE2 (by otype) (by otype) hfl
  have sfl := Thm.allE (Thm.allE hfl_all hi) hA; onorm_c at sfl
  have hge1 : Thm env Γc (lit 1 ≤ₒ flevelT (.bvar 1) γ.lift.lift.lift) := by
    orw_ [← sfl.mp hlk]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
  have sl3 := Thm.allE (Thm.allE hle3 hi) hA; onorm_c at sl3
  have hle := sl3.mp hlk
  have sc3 := Thm.allE (Thm.allE hc3 hi) hA; onorm_c at sc3
  have h3 := sc3.mp hlk
  have sc4 := Thm.allE (Thm.allE hc4 hi) hA; onorm_c at sc4
  have h4 := sc4.mp hlk
  have ssn := Thm.allE (Thm.allE hsn hi) hA; onorm_c at ssn
  have hsm := ssn.mp hlk
  dsimp only [Γc] at hge1 hle h3 h4 hsm
  refine cases_zero_succ (by otype : Tm env _ (isLargeT (.bvar 1) γ.lift.lift.lift)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hsm; exact okTyT_of_NoLargeSortT (by otype) (hsm.mp hz)
  · ointro_c; ointro_c hS; olift_c hge1; olift_c hle; olift_c h3; olift_c h4
    let Γs := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
    have hpos : Thm env Γs (zero <ₒ isLargeT (.bvar 3) γ.lift.lift.lift.lift.lift) := by
      orw_ [hS]; exact zero_lt_succ (by otype)
    dsimp only [Γs] at hpos
    refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 3) hle)
      (fun hf3 => by
        onorm_c at hf3 ⊢; olift_c h3
        let Γ3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
        have s := Thm.allE (okTyT_of_isLargeFamT_c (env := env)).weak0 (by otype : Tm env Γ3 (.bvar 4)); onorm_c at s
        exact s.mp (h3.mp hf3))
      (fun hlt3 => by
        onorm_c at hlt3 ⊢; olift_c h4; olift_c hpos; olift_c hge1
        have hle2 := le_of_succ_le_succ (by otype) (litTy 2) hlt3
        refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 2) hle2)
          (fun hf2 => by
            onorm_c at hf2 ⊢; olift_c h4; olift_c hpos
            let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf2
            have s := Thm.allE (okTyT_of_Case4HeadT_c (env := env)).weak0 (by otype : Tm env Γ2 (.bvar 5)); onorm_c at s
            exact s.mp ((h4.mp hpos).mp hf2))
          (fun hlt2 => by
            onorm_c at hlt2 ⊢; olift_c hpos; olift_c hge1
            let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlt2
            have hle1 := le_of_succ_le_succ (by otype) (litTy 1) hlt2
            have hf1 := le_antisymm (by otype) (litTy 1) hle1 hge1
            -- If `flevelT A γ = 1` then `isLargeT A γ = 0`!
            have hsm0 : Thm env Γ2 (isLargeT (.bvar 5) γ.lift.lift.lift.lift.lift.lift.lift =ₒ zero) := by
              have hfl_lt2 : Thm env Γ2 (sub (flevelT (.bvar 5) γ.lift.lift.lift.lift.lift.lift.lift) (lit 1) =ₒ zero) := by
                orw_ [hf1, lit_sub 1 1]
              exact isLargeT_zero_of_flevel_le1 (by otype) (by otype) hfl_lt2
            orw_ [hsm0] at hpos; exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype)))

theorem bdefeq_Case4_flevel1_lift {Δ g γ θ sh st e1 e2 A : VExpr}
    (_hΔ : Tm env Γ Δ) (hg : Tm env Γ g) (hγ : Tm env Γ γ)
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hst : Tm env Γ st)
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (ed : EnvData (env := env) (Γ := Γ) Δ g γ θ sh st)
    (hd : Thm env Γ (BDeriv natT g e1 e2 A))
    (hf2 : Thm env Γ (flevelT A γ =ₒ lit 2)) (hlg : Thm env Γ (zero <ₒ isLargeT A γ)) :
    Thm env Γ ((∀ₒ m, ∀ₒ γ1, flevelT (liftT m (parSubT θ.lift.lift sh.lift.lift e1.lift.lift) zero) γ1 =ₒ lit 1) ∧ₒ
               (∀ₒ m, ∀ₒ γ1, flevelT (liftT m (parSubT θ.lift.lift sh.lift.lift e2.lift.lift) zero) γ1 =ₒ lit 1)) := by
  have hboth : Thm env Γ (∀ₒ m, ∀ₒ γ1,
      flevelT (liftT m (parSubT θ.lift.lift sh.lift.lift e1.lift.lift) zero) γ1 =ₒ lit 1 ∧ₒ
      flevelT (liftT m (parSubT θ.lift.lift sh.lift.lift e2.lift.lift) zero) γ1 =ₒ lit 1) := by
    have hcs := ed.hcs; have hfl := ed.hfl; have hle3 := ed.hle3; have hc3 := ed.hc3
    have hc4 := ed.hc4; have hsn := ed.hsn; have hnsv := ed.hnsv; have hfull := ed.hfull
    ointro_c; ointro_c
    olift_c hd; olift_c hd; olift_c hcs; olift_c hcs; olift_c hfl; olift_c hfl
    olift_c hle3; olift_c hle3; olift_c hc3; olift_c hc3; olift_c hc4; olift_c hc4
    olift_c hsn; olift_c hsn; olift_c hf2; olift_c hf2; olift_c hlg; olift_c hlg
    olift_c hnsv; olift_c hnsv; olift_c hfull; olift_c hfull
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hfull
    have hvar : Thm env Γc (Case4VarLvl1Sub g.lift.lift (liftListT (.bvar 1) zero θ.lift.lift) (add (.bvar 1) sh.lift.lift) (.bvar 0)) := by
      unfold Case4VarLvl1Sub; dsimp only [Γc] at hfull ⊢
      ointro_c; ointro_c; ointro_c hlk; ointro_c hc4'
      olift_c hfull; olift_c hfull; olift_c hfull; olift_c hfull; olift_c hlk
      have s := Thm.allE (Thm.allE hfull (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))
      onorm_c at s
      have s3 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (s.mp hlk))
      have s4 := Thm.allE (Thm.allE (s3.mp hc4') (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))
      onorm_c at s4
      orw_ [nthBvarT_liftListT_zero (by otype) (by otype) (by otype) (by otype)]; exact s4
    have hnsvL : Thm env Γc (∀ₒ i, NoLargeSortT (nthBvarT i (liftListT (.bvar 1) zero θ.lift.lift).lift (add (.bvar 1) sh.lift.lift).lift) =ₒ zero) := by
      dsimp only [Γc] at hnsv ⊢
      ointro_c; olift_c hnsv
      have s := Thm.allE hnsv (by otype : Tm env _ (.bvar 0)); onorm_c at s
      orw_ [nthBvarT_liftListT_zero (by otype) (by otype) (by otype) (by otype), NoLargeSortT_liftT (by otype) (by otype) Obj.zeroTy, s]
    have hr := bdefeq_Case4HeadT_flevel1 (by otype) (by otype) (by otype) (by otype) (by otype)
      (by otype) (by otype) (by otype) hd hcs hfl hle3 hc3 hc4 hsn hf2 hlg hvar hnsvL
    orw_ [parSubT_liftListT (by otype) (by otype) (by otype) (by otype),
      parSubT_liftListT (by otype) (by otype) (by otype) (by otype)] at hr
    exact hr
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · ointro_c; ointro_c; olift_c hboth; olift_c hboth
    have s := Thm.allE (Thm.allE hboth (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at s
    exact Thm.conjE1 (by otype) (by otype) s
  · ointro_c; ointro_c; olift_c hboth; olift_c hboth
    have s := Thm.allE (Thm.allE hboth (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at s
    exact Thm.conjE2 (by otype) (by otype) s

theorem instL1T_self_of_kr_small {Δ a D st : VExpr}
    (hΔ : Tm env Γ Δ) (ha : Tm env Γ a) (hD : Tm env Γ D) (hst : Tm env Γ st)
    (hch : Thm env Γ (CtxHygieneT Δ))
    (hDge1 : Thm env Γ (lit 1 ≤ₒ flevelT D (stγ st)))
    (hDle2 : Thm env Γ (flevelT D (stγ st) ≤ₒ lit 2))
    (hDsm : Thm env Γ (isLargeT D (stγ st) =ₒ zero))
    (hfl : Thm env Γ (S (flevelT a (stγ st)) =ₒ flevelT D (stγ st)))
    (hok : Thm env Γ (KrCasesOK Δ a a D st)) :
    Thm env Γ (∀ₒ v, instL1T (krT a st).lift v =ₒ (krT a st).lift) := by
  ointro_c
  olift_c hch; olift_c hDge1; olift_c hDle2; olift_c hDsm; olift_c hfl; olift_c hok
  refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 2) hDle2)
    (fun hf2 => by
      onorm_c at hf2 ⊢; olift_c hch; olift_c hDsm; olift_c hok
      let Γf := (fun {Γ} (_ : Thm env Γ _) => Γ) hf2
      unfold KrCasesOK at hok
      have h2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hok)
      have c2 := (h2.mp hf2).mp hDsm
      unfold KrCase2OK at c2
      have hbd := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c2)
      have hhyg := Thm.conjE1 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) hbd hch)
      exact instL1T_self_of_HygieneT (by otype) (by otype : Tm env Γf (.bvar 1)) hhyg)
    (fun hlt2 => by
      onorm_c at hlt2 ⊢; olift_c hDge1; olift_c hfl
      let Γl := (fun {Γ} (_ : Thm env Γ _) => Γ) hlt2
      have hle1 := le_of_succ_le_succ (by otype) (litTy 1) hlt2
      have hf1 := le_antisymm (by otype) (litTy 1) hle1 hDge1
      orw_ [hf1] at hfl
      have ha0 := (succ_inj (by otype) Obj.zeroTy).mp hfl
      orw_ [krT_eq_trueI_of_flevel_zero (by otype) (by otype) ha0, instL1T_trueIT (by otype : Tm env Γl (.bvar 1))])

theorem BDeriv_krT_domT_small {Δ a1 a2 D st : VExpr}
    (hΔ : Tm env Γ Δ) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hD : Tm env Γ D) (hst : Tm env Γ st)
    (hDge1 : Thm env Γ (lit 1 ≤ₒ flevelT D (stγ st)))
    (hDle2 : Thm env Γ (flevelT D (stγ st) ≤ₒ lit 2))
    (hDsm : Thm env Γ (isLargeT D (stγ st) =ₒ zero))
    (hfl1 : Thm env Γ (S (flevelT a1 (stγ st)) =ₒ flevelT D (stγ st)))
    (hfl2 : Thm env Γ (S (flevelT a2 (stγ st)) =ₒ flevelT D (stγ st)))
    (hok : Thm env Γ (KrCasesOK Δ a1 a2 D st)) :
    Thm env Γ (BDeriv natT Δ (krT a1 st) (krT a2 st) (domT D st)) := by
  refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 2) hDle2)
    (fun hf2 => by
      onorm_c at hf2 ⊢; olift_c hDsm; olift_c hok
      let Γf := (fun {Γ} (_ : Thm env Γ _) => Γ) hf2
      have hdom := domT_of_flevel_ge2 (by otype : Tm env Γf D.lift) (by otype : Tm env Γf st.lift)
        (by orw_ [hf2]; exact le_refl (litTy 2))
      unfold KrCasesOK at hok
      have h2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hok)
      have c2 := (h2.mp hf2).mp hDsm
      unfold KrCase2OK at c2
      orw_ [hdom]; exact Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c2))
    (fun hlt2 => by
      onorm_c at hlt2 ⊢; olift_c hDge1; olift_c hfl1; olift_c hfl2
      have hle1 := le_of_succ_le_succ (by otype) (litTy 1) hlt2
      have hf1 := le_antisymm (by otype) (litTy 1) hle1 hDge1
      orw_ [hf1] at hfl1; orw_ [hf1] at hfl2
      have ha10 := (succ_inj (by otype) Obj.zeroTy).mp hfl1
      have ha20 := (succ_inj (by otype) Obj.zeroTy).mp hfl2
      orw_ [krT_eq_trueI_of_flevel_zero (by otype) (by otype) ha10,
        krT_eq_trueI_of_flevel_zero (by otype) (by otype) ha20,
        domT_of_flevel1 (by otype) (by otype) hf1]
      exact BDeriv_trueI_ty (by otype))

end Part1

/-! ### Part 2: Simple Rules (`bvar`, `symm`, `trans`, `sortDF`, `defeqDF`, `proofIrrel`, `constDF`, `extra`) -/

section Part2
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 2400000

private def krSoundP (g e1 e2 A : VExpr) : VExpr :=
  ∀ₒ Δ, ∀ₒ γ, ∀ₒ θ, ∀ₒ sh, ∀ₒ st,
    (TypeEnvRelFull Δ g.lift.lift.lift.lift.lift γ θ sh st ∧ₒ
     EnvNonBasePos g.lift.lift.lift.lift.lift θ sh st) →ₒ
    (KrCasesOKFull Δ (parSubT θ sh e1.lift.lift.lift.lift.lift)
      (parSubT θ sh e2.lift.lift.lift.lift.lift) (parSubT θ sh A.lift.lift.lift.lift.lift) st ∧ₒ
     Case4NonBasePos (parSubT θ sh e1.lift.lift.lift.lift.lift)
      (parSubT θ sh e2.lift.lift.lift.lift.lift) (parSubT θ sh A.lift.lift.lift.lift.lift) st)

@[obj_simp] private theorem krSoundP_liftN (g e1 e2 A : VExpr) (m k : Nat) :
    (krSoundP g e1 e2 A).liftN m k =
      krSoundP (g.liftN m k) (e1.liftN m k) (e2.liftN m k) (A.liftN m k) := by
  simp only [krSoundP, all_liftN_nr, imp_liftN, conj_liftN, TypeEnvRelFull_liftN, EnvNonBasePos_liftN,
    KrCasesOKFull_liftN, Case4NonBasePos_liftN, parSubT_liftN,
    VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ,
    show 4 < k + 1 + 1 + 1 + 1 + 1 by omega, show 3 < k + 1 + 1 + 1 + 1 + 1 by omega, ite_true]

@[obj_simp] private theorem krSoundP_inst (g e1 e2 A x : VExpr) (k : Nat) :
    (krSoundP g e1 e2 A).inst x k =
      krSoundP (g.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k) := by
  simp only [krSoundP, all_inst_nr, imp_inst, conj_inst, TypeEnvRelFull_inst, EnvNonBasePos_inst,
    KrCasesOKFull_inst, Case4NonBasePos_inst, parSubT_inst,
    VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ,
    show 4 < k + 1 + 1 + 1 + 1 + 1 by omega, show 3 < k + 1 + 1 + 1 + 1 + 1 by omega, ite_true]

private theorem krSoundPTy {g e1 e2 A : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) :
    env.HasType Γ (krSoundP g e1 e2 A) (.sort .zero) := by
  unfold krSoundP; otype

private theorem krSoundP_elim {g e1 e2 A Δ γ θ sh st : VExpr}
    (h : Thm env Γ (krSoundP g e1 e2 A))
    (hΔ : Tm env Γ Δ) (hγ : Tm env Γ γ) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hst : Tm env Γ st) :
    Thm env Γ ((TypeEnvRelFull Δ g γ θ sh st ∧ₒ EnvNonBasePos g θ sh st) →ₒ
      (KrCasesOKFull Δ (parSubT θ sh e1) (parSubT θ sh e2) (parSubT θ sh A) st ∧ₒ
       Case4NonBasePos (parSubT θ sh e1) (parSubT θ sh e2) (parSubT θ sh A) st)) := by
  unfold krSoundP at h
  have h1 := Thm.allE h hΔ; onorm_c at h1
  have h2 := Thm.allE h1 hγ; onorm_c at h2
  have h3 := Thm.allE h2 hθ; onorm_c at h3
  have h4 := Thm.allE h3 hsh; onorm_c at h4
  have h5 := Thm.allE h4 hst; onorm_c at h5
  exact h5

private theorem Case4NonBasePos_of_fl_ne2 {e1 e2 A st : VExpr}
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) (hst : Tm env Γ st)
    (hne : Thm env Γ (¬ₒ (flevelT A (stγ st) =ₒ lit 2))) :
    Thm env Γ (Case4NonBasePos e1 e2 A st) := by
  unfold Case4NonBasePos; ointro_c hf2; ointro_c _h
  olift_c hne; olift_c hne; olift_c hf2
  exact Thm.exfalso (hne.mp hf2) (by otype)

private theorem Case4NonBasePos_of_small {e1 e2 A st : VExpr}
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) (hst : Tm env Γ st)
    (hsm : Thm env Γ (isLargeT A (stγ st) =ₒ zero)) :
    Thm env Γ (Case4NonBasePos e1 e2 A st) := by
  unfold Case4NonBasePos; ointro_c _h; ointro_c hlg
  olift_c hsm; olift_c hsm
  orw_ [hsm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)

private theorem Case4NonBasePos_of_base {e1 e2 A st : VExpr}
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) (hst : Tm env Γ st)
    (hcb : Thm env Γ (Case4BaseT A =ₒ zero)) :
    Thm env Γ (Case4NonBasePos e1 e2 A st) := by
  unfold Case4NonBasePos; ointro_c _h; ointro_c _h
  olift_c hcb; olift_c hcb
  refine Thm.conjI (by otype) (by otype) ?_ (HygieneT_krT_Case4BaseT_eq1 (by otype) (by otype) hcb)
  ointro_c hnb; olift_c hcb
  orw_ [hcb] at hnb; exact Thm.exfalso (not_lt_zero Obj.zeroTy hnb) (by otype)

private theorem kr_rule_bvar {g i A : VExpr}
    (hg : Tm env Γ g) (hi : Tm env Γ i) (hA : Tm env Γ A)
    (hlk : Thm env Γ (lookT g i =ₒ S A)) :
    Thm env Γ (krSoundP g (tagT 7 0 i) (tagT 7 0 i) A) := by
  unfold krSoundP
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
  have ed := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
  have sv := Thm.allE (Thm.allE ed.hvars (by otype : Tm env Γc i.lift.lift.lift.lift.lift.lift))
    (by otype : Tm env Γc A.lift.lift.lift.lift.lift.lift); onorm_c at sv
  have sf := Thm.allE (Thm.allE ed.hfull (by otype : Tm env Γc i.lift.lift.lift.lift.lift.lift))
    (by otype : Tm env Γc A.lift.lift.lift.lift.lift.lift); onorm_c at sf
  have sp := sf.mp hlk
  have hac := Thm.conjE1 (by otype) (by otype) sp
  have hdom := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) sp)
  have snb := Thm.allE (Thm.allE ed.hnbp (by otype : Tm env Γc i.lift.lift.lift.lift.lift.lift))
    (by otype : Tm env Γc A.lift.lift.lift.lift.lift.lift); onorm_c at snb
  have hnb0 := snb.mp hlk
  have hpb := parSubT_bvar (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc i.lift.lift.lift.lift.lift.lift)
  unfold bvarE tagT at hpb; rw [show lit 0 = zero from rfl] at hpb
  orw_ [hpb]; unfold KrCasesOKFull Case4NonBasePos
  refine Thm.conjI (by otype) (by otype)
    (Thm.conjI (by otype) (by otype) (sv.mp hlk)
      (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac hac) ?_)) ?_
  · ointro_c hf2; ointro_c hlg; olift_c hdom; olift_c hdom; olift_c hf2
    have hd0 := (hdom.mp hf2).mp hlg
    exact Thm.conjI (by otype) (by otype) hd0 hd0
  · ointro_c hf2; ointro_c hlg
    olift_c hnb0; olift_c hnb0; olift_c hf2
    have hres := (hnb0.mp hf2).mp hlg
    have hp_imp := Thm.conjE1 (by otype) (by otype) hres
    have hhyg1 := Thm.conjE2 (by otype) (by otype) hres
    refine Thm.conjI (by otype) (by otype) ?_ hhyg1
    ointro_c hnb; olift_c hp_imp
    have hp := hp_imp.mp hnb
    exact Thm.conjI (by otype) (by otype) hp hp

private theorem kr_rule_symm {g e1 e2 A : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hd : Thm env Γ (BDeriv natT g e1 e2 A))
    (ih : Thm env Γ (krSoundP g e1 e2 A)) :
    Thm env Γ (krSoundP g e2 e1 A) := by
  unfold krSoundP at ih ⊢
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hd; olift_c hd; olift_c hd; olift_c hd; olift_c hd; olift_c hd
  olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
  have ed := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env Γc (.bvar 5)))
    (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2)))
    (by otype : Tm env Γc (.bvar 1)); onorm_c at s
  have hres := s.mp henv
  have hok := Thm.conjE1 (by otype) (by otype) hres
  have hnb := Thm.conjE2 (by otype) (by otype) hres
  have h3lf : Thm env Γc (flevelT (parSubT (.bvar 3) (.bvar 2) A.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) =ₒ lit 3 →ₒ
      isLargeFamT (parSubT (.bvar 3) (.bvar 2) A.lift.lift.lift.lift.lift.lift) =ₒ zero) := by
    have hcs := ed.hcs; have hfl := ed.hfl; have hc3 := ed.hc3; have hfv := ed.hfv; have hnsv := ed.hnsv
    dsimp only [Γc] at hd hcs hfl hc3 hfv hnsv ⊢
    ointro_c hf3; olift_c hd; olift_c hcs; olift_c hfl; olift_c hc3; olift_c hfv; olift_c hnsv
    let Γ3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
    orw_ [flevelT_parSubT (by otype : Tm env Γ3 (.bvar 4)) (by otype : Tm env Γ3 (.bvar 3))
      (by otype : Tm env Γ3 A.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γ3 (.bvar 5))
      (by otype : Tm env Γ3 (stγ (.bvar 2))) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hf3
    exact isLargeFamT_parSubT (by otype : Tm env Γ3 (.bvar 4)) (by otype : Tm env Γ3 (.bvar 3))
      (by otype : Tm env Γ3 A.lift.lift.lift.lift.lift.lift.lift)
      (bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hd hcs hfl hc3 hf3)
      (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
  refine Thm.conjI (by otype) (by otype)
    (KrCasesOKFull_symm (by otype) (by otype) (by otype) (by otype) (by otype) ed.hch h3lf hok) ?_
  unfold Case4NonBasePos at hnb ⊢
  ointro_c hf2; ointro_c hlg
  olift_c hnb; olift_c hnb; olift_c hf2
  have hres0 := (hnb.mp hf2).mp hlg
  have hp_imp := Thm.conjE1 (by otype) (by otype) hres0
  have hhyg1 := Thm.conjE2 (by otype) (by otype) hres0
  refine Thm.conjI (by otype) (by otype) ?_ hhyg1
  ointro_c hcb; olift_c hp_imp
  have hp := hp_imp.mp hcb
  exact Thm.conjI (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hp) (Thm.conjE1 (by otype) (by otype) hp)

private theorem kr_rule_trans {g e1 m e2 A : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (hm : Tm env Γ m) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hd1 : Thm env Γ (BDeriv natT g e1 m A))
    (ih1 : Thm env Γ (krSoundP g e1 m A)) (ih2 : Thm env Γ (krSoundP g m e2 A)) :
    Thm env Γ (krSoundP g e1 e2 A) := by
  unfold krSoundP at ih1 ih2 ⊢
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hd1; olift_c hd1; olift_c hd1; olift_c hd1; olift_c hd1; olift_c hd1
  olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1
  olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
  have ed := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
  have s1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih1 (by otype : Tm env Γc (.bvar 5)))
    (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2)))
    (by otype : Tm env Γc (.bvar 1)); onorm_c at s1
  have s2 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih2 (by otype : Tm env Γc (.bvar 5)))
    (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2)))
    (by otype : Tm env Γc (.bvar 1)); onorm_c at s2
  have hr1 := s1.mp henv; have hr2 := s2.mp henv
  have hok1 := Thm.conjE1 (by otype) (by otype) hr1; have hnb1 := Thm.conjE2 (by otype) (by otype) hr1
  have hok2 := Thm.conjE1 (by otype) (by otype) hr2; have hnb2 := Thm.conjE2 (by otype) (by otype) hr2
  have h3lf : Thm env Γc (flevelT (parSubT (.bvar 3) (.bvar 2) A.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) =ₒ lit 3 →ₒ
      isLargeFamT (parSubT (.bvar 3) (.bvar 2) A.lift.lift.lift.lift.lift.lift) =ₒ zero) := by
    have hcs := ed.hcs; have hfl := ed.hfl; have hc3 := ed.hc3; have hfv := ed.hfv; have hnsv := ed.hnsv
    dsimp only [Γc] at hd1 hcs hfl hc3 hfv hnsv ⊢
    ointro_c hf3; olift_c hd1; olift_c hcs; olift_c hfl; olift_c hc3; olift_c hfv; olift_c hnsv
    let Γ3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
    orw_ [flevelT_parSubT (by otype : Tm env Γ3 (.bvar 4)) (by otype : Tm env Γ3 (.bvar 3))
      (by otype : Tm env Γ3 A.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γ3 (.bvar 5))
      (by otype : Tm env Γ3 (stγ (.bvar 2))) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hf3
    exact isLargeFamT_parSubT (by otype : Tm env Γ3 (.bvar 4)) (by otype : Tm env Γ3 (.bvar 3))
      (by otype : Tm env Γ3 A.lift.lift.lift.lift.lift.lift.lift)
      (bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hd1 hcs hfl hc3 hf3)
      (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
  refine Thm.conjI (by otype) (by otype)
    (KrCasesOKFull_trans (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) ed.hch h3lf hok1 hok2) ?_
  unfold Case4NonBasePos at hnb1 hnb2 ⊢
  ointro_c hf2; ointro_c hlg
  olift_c hnb1; olift_c hnb1; olift_c hnb2; olift_c hnb2; olift_c hf2
  have hr1' := (hnb1.mp hf2).mp hlg
  have hr2' := (hnb2.mp hf2).mp hlg
  have hp1_imp := Thm.conjE1 (by otype) (by otype) hr1'
  have hp2_imp := Thm.conjE1 (by otype) (by otype) hr2'
  have hhyg1 := Thm.conjE2 (by otype) (by otype) hr1'
  refine Thm.conjI (by otype) (by otype) ?_ hhyg1
  ointro_c hcb; olift_c hp1_imp; olift_c hp2_imp
  exact Thm.conjI (by otype) (by otype)
    (Thm.conjE1 (by otype) (by otype) (hp1_imp.mp hcb))
    (Thm.conjE2 (by otype) (by otype) (hp2_imp.mp hcb))

private theorem kr_rule_sortDF {g l1 l2 : VExpr}
    (hg : Tm env Γ g) (hl1 : Tm env Γ l1) (hl2 : Tm env Γ l2)
    (h1 : Thm env Γ (levT l1 =ₒ lit 1)) (h2 : Thm env Γ (levT l2 =ₒ lit 1)) :
    Thm env Γ (krSoundP g (tagT 7 1 l1) (tagT 7 1 l2) (tagT 7 1 (tagT 4 1 l1))) := by
  unfold krSoundP
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1
  olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
  have ps1 := parSubT_sort (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc l1.lift.lift.lift.lift.lift.lift)
  have ps2 := parSubT_sort (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc l2.lift.lift.lift.lift.lift.lift)
  have psA := parSubT_sort (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (tagT 4 1 l1.lift.lift.lift.lift.lift.lift))
  unfold sortE at ps1 ps2 psA; orw_ [ps1, ps2, psA]
  have hlvA := levT_succ_eq2 (by otype : Tm env Γc l1.lift.lift.lift.lift.lift.lift) h1
  have hflA : Thm env Γc (flevelT (tagT 7 1 (tagT 4 1 l1.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 1)) =ₒ lit 3) := by
    orw_ [flevelT_sort (by otype) (by otype), hlvA, lit_sub 2 1, add_lit 1 2]
  have hac1 := AppCompatAll_of_mod_ne4 (by otype : Tm env Γc (tagT 7 1 l1.lift.lift.lift.lift.lift.lift))
    (mod7_tag_ne4 1 (by decide) (by decide) (by otype))
  have hac2 := AppCompatAll_of_mod_ne4 (by otype : Tm env Γc (tagT 7 1 l2.lift.lift.lift.lift.lift.lift))
    (mod7_tag_ne4 1 (by decide) (by decide) (by otype))
  refine Thm.conjI (by otype) (by otype) ?_
    (Case4NonBasePos_of_fl_ne2 (by otype) (by otype) (by otype) (by otype)
      (by dsimp only [Γc] at hflA ⊢; ointro_c h; olift_c hflA; orw_ [hflA] at h; exact (lit_ne (by decide : 3 ≠ 2)).mp h))
  unfold KrCasesOKFull KrCasesOK
  refine Thm.conjI (by otype) (by otype)
    (Thm.conjI (by otype) (by otype)
      (by dsimp only [Γc] at hflA ⊢; ointro_c hf1; olift_c hflA; orw_ [hflA] at hf1; exact Thm.exfalso ((lit_ne (by decide : 3 ≠ 1)).mp hf1) (by otype))
    (Thm.conjI (by otype) (by otype)
      (by dsimp only [Γc] at hflA ⊢; ointro_c hf2; ointro_c _hsm; olift_c hflA; olift_c hflA; olift_c hf2; orw_ [hflA] at hf2; exact Thm.exfalso ((lit_ne (by decide : 3 ≠ 2)).mp hf2) (by otype))
    (Thm.conjI (by otype) (by otype) ?_
      (by dsimp only [Γc] at hflA ⊢; ointro_c hf2; ointro_c _hlg; olift_c hflA; olift_c hflA; olift_c hf2; orw_ [hflA] at hf2; exact Thm.exfalso ((lit_ne (by decide : 3 ≠ 2)).mp hf2) (by otype)))))
    (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac1 hac2)
      (by dsimp only [Γc] at hflA ⊢; ointro_c hf2; ointro_c _hlg; olift_c hflA; olift_c hflA; olift_c hf2; orw_ [hflA] at hf2; exact Thm.exfalso ((lit_ne (by decide : 3 ≠ 2)).mp hf2) (by otype)))
  · dsimp only [Γc] at h1 h2 hlvA ⊢
    ointro_c _hf3; olift_c h1; olift_c h2; olift_c hlvA
    let Γ3 := (fun {Γ} (_ : Thm env Γ _) => Γ) _hf3
    unfold KrCase3OK
    have hkr1 : Thm env Γ3 (krT (sortE l1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2) =ₒ predTyCode) := by
      orw_ [krT_sort (by otype) (by otype), h1, lit_sub 1 1, ifzT_zero]
    have hkr2 : Thm env Γ3 (krT (sortE l2.lift.lift.lift.lift.lift.lift.lift) (.bvar 2) =ₒ predTyCode) := by
      orw_ [krT_sort (by otype) (by otype), h2, lit_sub 1 1, ifzT_zero]
    have hkrA : Thm env Γ3 (krT (sortE (tagT 4 1 l1.lift.lift.lift.lift.lift.lift.lift)) (.bvar 2) =ₒ sortE param0Code) := by
      orw_ [krT_sort (by otype) (by otype), hlvA, lit_sub 2 1]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
    have hvl1 : Thm env Γ3 (krLevelT (sortE l1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2) =ₒ lvlImax11Code) :=
      krLevelT_sort (by otype) (by otype)
    have hvl2 : Thm env Γ3 (krLevelT (sortE l2.lift.lift.lift.lift.lift.lift.lift) (.bvar 2) =ₒ lvlImax11Code) :=
      krLevelT_sort (by otype) (by otype)
    have hrz1 : Thm env Γ3 (rzT (sortE l1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2) =ₒ lamE predTyCode truePredCode) :=
      rzT_sort (by otype) (by otype)
    have hrz2 : Thm env Γ3 (rzT (sortE l2.lift.lift.lift.lift.lift.lift.lift) (.bvar 2) =ₒ lamE predTyCode truePredCode) :=
      rzT_sort (by otype) (by otype)
    unfold sortE at hkr1 hkr2 hkrA hvl1 hvl2 hrz1 hrz2
    have hfd := FamDomsOK_sort (by otype : Tm env Γ3 (.bvar 6)) (by otype : Tm env Γ3 (tagT 4 1 l1.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γ3 (.bvar 2))
    unfold sortE at hfd
    have hrf := rzFamTyT_sort (by otype : Tm env Γ3 (tagT 4 1 l1.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γ3 (.bvar 2)) predTyCodeTy
    unfold sortE at hrf
    have hinst : Thm env Γ3 (instL1T (sortE param0Code) lvlImax11Code =ₒ sortE lvlImax11Code) := by
      orw_ [instL1T_sort param0CodeTy lvlImax11CodeTy, instL1LvlT_param0 lvlImax11CodeTy]
    unfold sortE tagT at hinst
    have hlam : Thm env Γ3 (BDeriv natT (.bvar 6) (lamE predTyCode truePredCode) (lamE predTyCode truePredCode) (piE predTyCode predTyCode)) :=
      BDeriv.lamDF (by otype) lvlImax11CodeTy predTyCodeTy predTyCodeTy truePredCodeTy truePredCodeTy predTyCodeTy
        (BDeriv_predTyCode_ty (by otype)) (BDeriv_truePredCode_ty (by otype))
    refine Thm.conjI (by otype) (by otype) (by orw_ [hvl1, hvl2])
      (Thm.conjI (by otype) (by otype) (by orw_ [hvl1]; exact le1T_lvlImax11)
      (Thm.conjI (by otype) (by otype) hfd
      (Thm.conjI (by otype) (by otype)
        (by orw_ [hkr1, hkr2, hkrA, hvl1, hinst]; exact BDeriv_predTyCode_ty (by otype))
        (by orw_ [hrz1, hrz2, hkr1, hrf]; exact hlam))))

private theorem kr_rule_defeqDF {g u A1 A2 e1 e2 : VExpr}
    (hg : Tm env Γ g) (hu : Tm env Γ u) (hA1 : Tm env Γ A1) (hA2 : Tm env Γ A2)
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2)
    (hdA : Thm env Γ (BDeriv natT g A1 A2 (tagT 7 1 u)))
    (ihA : Thm env Γ (krSoundP g A1 A2 (tagT 7 1 u)))
    (ihe : Thm env Γ (krSoundP g e1 e2 A1)) :
    Thm env Γ (krSoundP g e1 e2 A2) := by
  unfold krSoundP at ihA ihe ⊢
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA
  olift_c ihA; olift_c ihA; olift_c ihA; olift_c ihA; olift_c ihA; olift_c ihA
  olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
  have ed := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
  have sA := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihA (by otype : Tm env Γc (.bvar 5)))
    (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2)))
    (by otype : Tm env Γc (.bvar 1)); onorm_c at sA
  have se := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihe (by otype : Tm env Γc (.bvar 5)))
    (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2)))
    (by otype : Tm env Γc (.bvar 1)); onorm_c at se
  have hokA := Thm.conjE1 (by otype) (by otype) (sA.mp henv)
  have hoke := Thm.conjE1 (by otype) (by otype) (se.mp henv)
  unfold KrCasesOKFull at hoke
  have he_kr := Thm.conjE1 (by otype) (by otype) hoke
  have he_ac := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hoke)
  have hus := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdA ed.hcs))
  orw_ [sortsOKT_sort (by otype)] at hus
  have hfA := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 4)) hdA ed.hcs ed.hfl
  have hfA12 := hfA.1; have hfA_ty := hfA.2
  have hfS_u := flevelT_sort_u (by otype : Tm env Γc u.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc (.bvar 4)) hus
  unfold sortE at hfS_u; orw_ [hfS_u] at hfA_ty
  have hA1_lev := (succ_inj (by otype) (by otype)).mp hfA_ty
  have hnsA := bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hdA
  have hA1'ns := NoLargeSortT_parSubT (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc A1.lift.lift.lift.lift.lift.lift) (Thm.conjE1 (by otype) (by otype) hnsA) ed.hnsv
  have hA2'ns := NoLargeSortT_parSubT (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc A2.lift.lift.lift.lift.lift.lift) (Thm.conjE2 (by otype) (by otype) hnsA) ed.hnsv
  have hA1'sm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γc (stγ (.bvar 1))) hA1'ns
  have hA2'sm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γc (stγ (.bvar 1))) hA2'ns
  have hflA1' : Thm env Γc (flevelT (parSubT (.bvar 3) (.bvar 2) A1.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) =ₒ levT u.lift.lift.lift.lift.lift.lift) := by
    orw_ [flevelT_parSubT_st ed.hfv, hA1_lev]
  have hflA2' : Thm env Γc (flevelT (parSubT (.bvar 3) (.bvar 2) A2.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) =ₒ levT u.lift.lift.lift.lift.lift.lift) := by
    orw_ [flevelT_parSubT_st ed.hfv, ← hfA12, hA1_lev]
  have hA2le2 : Thm env Γc (flevelT (parSubT (.bvar 3) (.bvar 2) A2.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) ≤ₒ lit 2) := by
    orw_ [hflA2']
    exact Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hus)
      (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact lit_le (by decide : 1 ≤ 2))
      (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact le_refl (litTy 2))
  refine Thm.conjI (by otype) (by otype) ?_
    (Case4NonBasePos_of_small (by otype) (by otype) (by otype) (by otype) hA2'sm)
  unfold KrCasesOKFull KrCasesOK
  refine Thm.conjI (by otype) (by otype)
    (Thm.conjI (by otype) (by otype)
      (by ointro_c _hf1; olift_c he_ac; exact he_ac)
    (Thm.conjI (by otype) (by otype) ?_
    (Thm.conjI (by otype) (by otype)
      (by dsimp only [Γc] at hA2le2 ⊢; ointro_c hf3; olift_c hA2le2; orw_ [hf3] at hA2le2; exact Thm.exfalso (not_le_3_2 hA2le2) (by otype))
      (by dsimp only [Γc] at hA2'sm ⊢; ointro_c _hf2; ointro_c hlg; olift_c hA2'sm; olift_c hA2'sm; orw_ [hA2'sm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)))))
    (Thm.conjI (by otype) (by otype) he_ac
      (by dsimp only [Γc] at hA2'sm ⊢; ointro_c _hf2; ointro_c hlg; olift_c hA2'sm; olift_c hA2'sm; orw_ [hA2'sm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)))
  · dsimp only [Γc] at he_kr he_ac hokA hflA1' hflA2' hA1'sm ⊢
    ointro_c hf2; ointro_c _hsm
    olift_c he_kr; olift_c he_kr; olift_c he_ac; olift_c he_ac; olift_c hokA; olift_c hokA
    olift_c hflA1'; olift_c hflA1'; olift_c hflA2'; olift_c hflA2'; olift_c hA1'sm; olift_c hA1'sm; olift_c hf2
    let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) _hsm
    orw_ [hflA2'] at hf2
    have hflA1_2 : Thm env Γ2 (flevelT (parSubT (.bvar 5) (.bvar 4) A1.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3)) =ₒ lit 2) := by
      orw_ [hflA1', hf2]
    unfold KrCasesOK at he_kr
    have he2 := ((Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) he_kr)).mp hflA1_2).mp hA1'sm
    unfold KrCase2OK at he2 ⊢
    have hde := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) he2)
    unfold KrCasesOKFull at hokA
    have hA_kr := Thm.conjE1 (by otype) (by otype) hokA
    have hps_u := parSubT_sort (by otype : Tm env Γ2 (.bvar 5)) (by otype : Tm env Γ2 (.bvar 4)) (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift.lift)
    unfold sortE at hps_u
    have hfl_su : Thm env Γ2 (flevelT (parSubT (.bvar 5) (.bvar 4) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 3)) =ₒ lit 3) := by
      orw_ [hps_u, flevelT_sort (by otype) (by otype), hf2, lit_sub 2 1, add_lit 1 2]
    unfold KrCasesOK at hA_kr
    have hA3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hA_kr))).mp hfl_su
    unfold KrCase3OK at hA3
    have hdA_kr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hA3)))
    have hkr_su : Thm env Γ2 (instL1T (krT (parSubT (.bvar 5) (.bvar 4) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 3))
        (krLevelT (parSubT (.bvar 5) (.bvar 4) A1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)) =ₒ
        sortE (krLevelT (parSubT (.bvar 5) (.bvar 4) A1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))) := by
      orw_ [hps_u]
      have hks := krT_sort (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γ2 (.bvar 3))
      have h1s : Thm env Γ2 (sub (lit 2) (lit 1) =ₒ S zero) := lit_sub 2 1
      unfold sortE at hks; orw_ [hks, hf2, h1s, ifzT_succ]
      have hi := instL1T_sort param0CodeTy (by otype : Tm env Γ2 (krLevelT (parSubT (.bvar 5) (.bvar 4) A1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)))
      unfold sortE at hi; orw_ [hi, instL1LvlT_param0 (by otype)]
      unfold sortE; orefl
    orw_ [hkr_su] at hdA_kr
    unfold sortE at hdA_kr
    exact Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) he_ac)
      (Thm.conjI (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) he_ac)
        (BDeriv.defeqDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdA_kr hde))

private theorem kr_rule_proofIrrel {g p h1 h2 : VExpr}
    (hg : Tm env Γ g) (hp : Tm env Γ p) (hh1 : Tm env Γ h1) (hh2 : Tm env Γ h2)
    (hdp : Thm env Γ (BDeriv natT g p p (lit 1)))
    (ih1 : Thm env Γ (krSoundP g h1 h1 p)) (ih2 : Thm env Γ (krSoundP g h2 h2 p)) :
    Thm env Γ (krSoundP g h1 h2 p) := by
  unfold krSoundP at ih1 ih2 ⊢
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hdp; olift_c hdp; olift_c hdp; olift_c hdp; olift_c hdp; olift_c hdp
  olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1
  olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
  have ed := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
  have s1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih1 (by otype : Tm env Γc (.bvar 5)))
    (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2)))
    (by otype : Tm env Γc (.bvar 1)); onorm_c at s1
  have s2 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih2 (by otype : Tm env Γc (.bvar 5)))
    (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2)))
    (by otype : Tm env Γc (.bvar 1)); onorm_c at s2
  have hok1 := Thm.conjE1 (by otype) (by otype) (s1.mp henv)
  have hok2 := Thm.conjE1 (by otype) (by otype) (s2.mp henv)
  unfold KrCasesOKFull at hok1 hok2
  have hac1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hok1))
  have hac2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hok2))
  have hfp := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (litTy 1) (by otype : Tm env Γc (.bvar 4)) hdp ed.hcs ed.hfl).2
  have h1s : Thm env Γc (flevelT (lit 1) (.bvar 4) =ₒ lit 2) := by
    have hs := flevelT_sort (env := env) Obj.zeroTy (by otype : Tm env Γc (.bvar 4))
    unfold tagT at hs; orw_ [mul_zero, zero_add] at hs
    orw_ [hs, levT_zero, lit_sub 1 1, zero_add (litTy 2)]
  orw_ [h1s] at hfp
  have hp1 : Thm env Γc (flevelT (parSubT (.bvar 3) (.bvar 2) p.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) =ₒ lit 1) := by
    orw_ [flevelT_parSubT_st ed.hfv]
    exact (succ_inj (by otype) (litTy 1)).mp hfp
  refine Thm.conjI (by otype) (by otype) ?_
    (Case4NonBasePos_of_fl_ne2 (by otype) (by otype) (by otype) (by otype)
      (by dsimp only [Γc] at hp1 ⊢; ointro_c h; olift_c hp1; orw_ [hp1] at h; exact (lit_ne (by decide : 1 ≠ 2)).mp h))
  unfold KrCasesOKFull KrCasesOK
  refine Thm.conjI (by otype) (by otype)
    (Thm.conjI (by otype) (by otype)
      (by ointro_c _hf1; olift_c hac1; olift_c hac2; exact Thm.conjI (by otype) (by otype) hac1 hac2)
    (Thm.conjI (by otype) (by otype)
      (by dsimp only [Γc] at hp1 ⊢; ointro_c hf2; ointro_c _hsm; olift_c hp1; olift_c hp1; olift_c hf2; orw_ [hp1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype))
    (Thm.conjI (by otype) (by otype)
      (by dsimp only [Γc] at hp1 ⊢; ointro_c hf3; olift_c hp1; orw_ [hp1] at hf3; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 3)).mp hf3) (by otype))
      (by dsimp only [Γc] at hp1 ⊢; ointro_c hf2; ointro_c _hlg; olift_c hp1; olift_c hp1; olift_c hf2; orw_ [hp1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype)))))
    (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac1 hac2)
      (by dsimp only [Γc] at hp1 ⊢; ointro_c hf2; ointro_c _hlg; olift_c hp1; olift_c hp1; olift_c hf2; orw_ [hp1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype)))

private theorem kr_rule_constDF {c g e1 e2 A : VExpr}
    (hc : Tm env Γ c) (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (htag : Thm env Γ (mod 16 c =ₒ lit 4))
    (hcert : Thm env Γ (certT natT (fun _ => true) c =ₒ zero))
    (hleaf : Thm env Γ (leafT c =ₒ zero))
    (hj : Thm env Γ (jT c =ₒ judgT g e1 e2 A)) :
    Thm env Γ (krSoundP g e1 e2 A) := by
  refine nat_constDF_elim hc hg he1 he2 hA (krSoundPTy hg he1 he2 hA) htag hcert hleaf hj ?_ ?_ ?_ ?_
  · -- Nat.rec
    intro Δ' k l1 l2 hl1 hl2 hle1 hlev_eq he1' he2' hA' _ wkT _
    have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
    rw [krSoundP_liftN]; unfold krSoundP
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
    olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
    olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq
    olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
    olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
    olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
    orw_ [he1', he2', hA', parSubT_recConstT (by otype) (by otype) (by otype),
      parSubT_recConstT (by otype) (by otype) (by otype), parSubT_recTyT (by otype) (by otype) (by otype)]
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
    have hac1 := AppCompatAll_of_mod_ne4 (by otype : Tm env Γc (recConstT l1.lift.lift.lift.lift.lift.lift))
      (by unfold recConstT; exact mod7_tag_ne4 2 (by decide) (by decide) (by otype))
    have hac2 := AppCompatAll_of_mod_ne4 (by otype : Tm env Γc (recConstT l2.lift.lift.lift.lift.lift.lift))
      (by unfold recConstT; exact mod7_tag_ne4 2 (by decide) (by decide) (by otype))
    dsimp only [Γc] at hle1 hlev_eq hac1 hac2 ⊢
    refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle1)
      (fun h1 => by
        onorm_c at h1 ⊢; olift_c hac1; olift_c hac2
        have hf1 := (flevelT_rec_parts_u1 (by otype) (by otype : Tm env _ (stγ (.bvar 2))) h1).1
        refine Thm.conjI (by otype) (by otype) ?_
          (Case4NonBasePos_of_fl_ne2 (by otype) (by otype) (by otype) (by otype)
            (by ointro_c h; olift_c hf1; orw_ [hf1] at h; exact (lit_ne (by decide : 1 ≠ 2)).mp h))
        unfold KrCasesOKFull KrCasesOK
        refine Thm.conjI (by otype) (by otype)
          (Thm.conjI (by otype) (by otype) (by ointro_c _h; olift_c hac1; olift_c hac2; exact Thm.conjI (by otype) (by otype) hac1 hac2)
          (Thm.conjI (by otype) (by otype)
            (by ointro_c hf2; ointro_c _hsm; olift_c hf1; olift_c hf1; olift_c hf2; orw_ [hf1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype))
          (Thm.conjI (by otype) (by otype)
            (by ointro_c hf3; olift_c hf1; orw_ [hf1] at hf3; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 3)).mp hf3) (by otype))
            (by ointro_c hf2; ointro_c _hlg; olift_c hf1; olift_c hf1; olift_c hf2; orw_ [hf1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype)))))
          (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac1 hac2)
            (by ointro_c hf2; ointro_c _hlg; olift_c hf1; olift_c hf1; olift_c hf2; orw_ [hf1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype))))
      (fun h2 => by
        onorm_c at h2 ⊢; olift_c hle1; olift_c hlev_eq; olift_c hac1; olift_c hac2
        let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
        have h2' : Thm env Γ2 (levT l2.lift.lift.lift.lift.lift.lift.lift =ₒ lit 2) := by orw_ [← hlev_eq]; exact h2
        have hcb := Case4BaseT_recTyT (by otype : Tm env Γ2 l1.lift.lift.lift.lift.lift.lift.lift) hle1 h2
        have hfl_lg := Case4BaseT_flevel2_isLarge_pos (by otype) (by otype : Tm env Γ2 (stγ (.bvar 2))) hcb
        have hflA := Thm.conjE1 (by otype) (by otype) hfl_lg
        have hlgA := Thm.conjE2 (by otype) (by otype) hfl_lg
        have hkr_rc : ∀ {u : VExpr}, Tm env Γ2 u → Thm env Γ2 (levT u =ₒ lit 2) →
            Thm env Γ2 (krT (recConstT u) (.bvar 2) =ₒ recConstT param0Code) := fun hu hu2 => by
          unfold recConstT
          have hflr := flevelT_recConstT_u2 hu (by otype : Tm env Γ2 (stγ (.bvar 2))) hu2
          unfold recConstT at hflr
          have hk := krT_const (numTTy (encName ``Nat.rec)) (by otype : Tm env Γ2 (S (pair _ zero))) (by otype : Tm env Γ2 (.bvar 2))
          unfold constE at hk; orw_ [hk, hflr]
          rw [show lit 1 = S zero from rfl]
          orw_ [ifzT_succ, eqzT_eq_zero_of_eq (numTTy _) (numTTy _) (Thm.refl (numTTy _)), ifzT_zero]
          unfold recConstT; orefl
        have hkr1 := hkr_rc (by otype) h2
        have hkr2 := hkr_rc (by otype) h2'
        have hkrA := krT_recTyT_u2 (by otype) (by otype : Tm env Γ2 (.bvar 2)) h2
        have hposK : Thm env Γ2 (zero <ₒ isParamMotiveLamT (recConstT param0Code)) :=
          isParamMotiveLamT_pos_of_mod_ne4 (by otype) (by unfold recConstT; exact mod7_tag_ne4 2 (by decide) (by decide) (by otype))
        have hpoly_rec : Thm env Γ2 (∀ₒ v, le1T v =ₒ zero →ₒ
            BDeriv natT (.bvar 7) (instL1T (recConstT param0Code) v) (instL1T (recConstT param0Code) v)
              (instL1T (recTyT param0Code) v)) := by
          dsimp only [Γ2]; ointro_c; ointro_c hlv
          orw_ [instL1T_recConstT_param0 (by otype), instL1T_recTyT_param0 (by otype)]
          exact BDeriv_rec_constDF (by otype) (by otype) (by otype) hlv (Thm.refl (by otype))
        have hne1 : Thm env Γ2 (¬ₒ (mod 7 (recConstT l1.lift.lift.lift.lift.lift.lift.lift) =ₒ lit 4)) := by
          unfold recConstT; exact mod7_tag_ne4 2 (by decide) (by decide) (by otype)
        have hne2 : Thm env Γ2 (¬ₒ (mod 7 (recConstT l2.lift.lift.lift.lift.lift.lift.lift) =ₒ lit 4)) := by
          unfold recConstT; exact mod7_tag_ne4 2 (by decide) (by decide) (by otype)
        have hc4a1 : Thm env Γ2 (Case4AppCompat (.bvar 6) (recConstT l1.lift.lift.lift.lift.lift.lift.lift) (recTyT l1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) :=
          Case4AppCompat_of_ne4 (by otype) (by otype) (by otype) (by otype) hne1 (by orw_ [hkr1]; exact hposK)
            (flevelT_recConstT_u2 (by otype) (by otype) h2)
            (by dsimp only [Γ2] at hkr1 hkrA hpoly_rec ⊢; ointro_c; ointro_c hlv; olift_c hkr1; olift_c hkr1; olift_c hkrA; olift_c hkrA; olift_c hpoly_rec; olift_c hpoly_rec
                have s := Thm.allE hpoly_rec (by otype : Tm env _ (.bvar 1)); onorm_c at s
                orw_ [hkr1, hkrA]; exact s.mp hlv)
        have hc4a2 : Thm env Γ2 (Case4AppCompat (.bvar 6) (recConstT l2.lift.lift.lift.lift.lift.lift.lift) (recTyT l1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) :=
          Case4AppCompat_of_ne4 (by otype) (by otype) (by otype) (by otype) hne2 (by orw_ [hkr2]; exact hposK)
            (flevelT_recConstT_u2 (by otype) (by otype) h2')
            (by dsimp only [Γ2] at hkr2 hkrA hpoly_rec ⊢; ointro_c; ointro_c hlv; olift_c hkr2; olift_c hkr2; olift_c hkrA; olift_c hkrA; olift_c hpoly_rec; olift_c hpoly_rec
                have s := Thm.allE hpoly_rec (by otype : Tm env _ (.bvar 1)); onorm_c at s
                orw_ [hkr2, hkrA]; exact s.mp hlv)
        have hdom1 := Case4DomOK_of_pos (by otype : Tm env Γ2 (recConstT l1.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γ2 (.bvar 2)) (by orw_ [hkr1]; exact hposK)
        have hdom2 := Case4DomOK_of_pos (by otype : Tm env Γ2 (recConstT l2.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γ2 (.bvar 2)) (by orw_ [hkr2]; exact hposK)
        refine Thm.conjI (by otype) (by otype) ?_
          (Case4NonBasePos_of_base (by otype) (by otype) (by otype) (by otype) hcb)
        unfold KrCasesOKFull KrCasesOK
        dsimp only [Γ2] at hflA hlgA hkr1 hkr2 hkrA hpoly_rec hc4a1 hc4a2 hdom1 hdom2 hac1 hac2 ⊢
        refine Thm.conjI (by otype) (by otype)
          (Thm.conjI (by otype) (by otype) (by ointro_c hf1; olift_c hflA; orw_ [hflA] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype))
          (Thm.conjI (by otype) (by otype) (by ointro_c _hf2; ointro_c hsm; olift_c hlgA; olift_c hlgA; orw_ [hsm] at hlgA; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlgA) (by otype))
          (Thm.conjI (by otype) (by otype) (by ointro_c hf3; olift_c hflA; orw_ [hflA] at hf3; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 3)).mp hf3) (by otype))
            (by ointro_c _hf2; ointro_c _hlg
                olift_c hkr1; olift_c hkr1; olift_c hkr2; olift_c hkr2; olift_c hkrA; olift_c hkrA
                olift_c hpoly_rec; olift_c hpoly_rec; olift_c hc4a1; olift_c hc4a1; olift_c hc4a2; olift_c hc4a2
                unfold KrCase4OK
                refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) hc4a1 hc4a2)
                ointro_c; ointro_c hlv; olift_c hkr1; olift_c hkr1; olift_c hkr2; olift_c hkr2; olift_c hkrA; olift_c hkrA; olift_c hpoly_rec; olift_c hpoly_rec
                have s := Thm.allE hpoly_rec (by otype : Tm env _ (.bvar 1)); onorm_c at s
                orw_ [hkr1, hkr2, hkrA]; exact s.mp hlv))))
          (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac1 hac2)
            (by ointro_c _hf2; ointro_c _hlg; olift_c hdom1; olift_c hdom1; olift_c hdom2; olift_c hdom2
                exact Thm.conjI (by otype) (by otype) hdom1 hdom2)))
  · -- Nat.succ
    intro Δ' k he1' he2' hA' _ wkT _
    have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
    rw [krSoundP_liftN]; unfold krSoundP
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
    olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
    olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
    olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
    orw_ [he1', he2', hA',
      parSubT_closed_expr Incomplete.succ (by simp [Incomplete.succ, VExpr.ClosedN]) (by otype) (by otype),
      parSubT_closed_expr (.forallE nat nat) (by simp [nat, VExpr.ClosedN]) (by otype) (by otype)]
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
    have hflA := flevelT_natToNat_c (by otype : Tm env Γc (stγ (.bvar 1)))
    have hsmA := isLargeT_natToNat_c (by otype : Tm env Γc (stγ (.bvar 1)))
    have hne_s : Thm env Γc (¬ₒ (mod 7 (numT (encExpr Incomplete.succ)) =ₒ lit 4)) := by
      unfold Incomplete.succ; orw_ [numT_enc_const ``Nat.succ []]; exact mod7_tag_ne4 2 (by decide) (by decide) (by otype)
    have hac := AppCompatAll_of_mod_ne4 (numTTy _) hne_s
    have hkr_s : Thm env Γc (krT (numT (encExpr Incomplete.succ)) (.bvar 1) =ₒ numT (encExpr Incomplete.succ)) := by
      have hc : Thm env Γc (numT (encExpr Incomplete.succ) =ₒ constE (numT (encName ``Nat.succ)) (numT (encList encLevel []))) := by
        unfold Incomplete.succ; exact numT_enc_const ``Nat.succ []
      have hne : Thm env Γc (zero <ₒ eqzT (numT (encName ``Nat.succ)) (numT (encName ``Nat.rec))) :=
        eqzT_pos_of_ne (env := env) (numTTy (encName ``Nat.succ)) (numTTy (encName ``Nat.rec))
          (Bimodal.numT_ne (env := env) (by decide : encName ``Nat.succ ≠ encName ``Nat.rec))
      orw_ [hc, krT_const (numTTy _) (numTTy _) (by otype : Tm env Γc (.bvar 1)), ← hc, flevelT_succ_c (by otype : Tm env Γc (stγ (.bvar 1)))]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]
    have hkr_A : Thm env Γc (krT (numT (encExpr (.forallE nat nat))) (.bvar 1) =ₒ piE natCode natCode) := by
      have hkr_n : ∀ {st' : VExpr}, Tm env Γc st' → Thm env Γc (krT (numT (encExpr nat)) st' =ₒ natCode) := by
        intro st' hst'
        have hc : Thm env Γc (numT (encExpr nat) =ₒ constE (numT (encName ``Nat)) (numT (encList encLevel []))) := by
          unfold nat; exact numT_enc_const ``Nat []
        have hne : Thm env Γc (zero <ₒ eqzT (numT (encName ``Nat)) (numT (encName ``Nat.rec))) :=
          eqzT_pos_of_ne (env := env) (numTTy (encName ``Nat)) (numTTy (encName ``Nat.rec))
            (Bimodal.numT_ne (env := env) (by decide : encName ``Nat ≠ encName ``Nat.rec))
        have hfln : Thm env Γc (flevelT (numT (encExpr nat)) (stγ st') =ₒ lit 2) := flevelT_nat_c (stγTy hst')
        have hk := krT_const (numTTy (encName ``Nat)) (numTTy (encList encLevel [])) hst'
        orw_ [hc, hk, ← hc, hfln]
        rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]; unfold natCode; orefl
      have hne21 : Thm env Γc (zero <ₒ eqzT (lit 2) (lit 1)) := eqzT_pos_of_ne (litTy 2) (litTy 1) (lit_ne (by decide))
      have hp := krT_pi (numTTy (encExpr nat)) (numTTy (encExpr nat)) (by otype : Tm env Γc (.bvar 1))
      unfold piE tagT at hp
      orw_ [numT_enc_forallE nat nat, hp,
        flevelT_nat_c (by otype : Tm env Γc (stγ (.bvar 1))),
        flevelT_nat_c (by otype : Tm env Γc (S (pair (sub (lit 2) (lit 1)) (stγ (.bvar 1))))), lit_sub 2 1]
      rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ]
      rw [show S (lit 1) = lit 2 from rfl]; orw_ [ifzT_of_pos (hpos := hne21)]
      rw [show lit 1 = S zero from rfl]
      orw_ [ifzT_succ, hkr_n (by otype : Tm env Γc (.bvar 1)), hkr_n (by otype : Tm env Γc (extSt (numT (encExpr nat)) (.bvar 1)))]
      unfold piE tagT; orefl
    refine Thm.conjI (by otype) (by otype) ?_
      (by exact Case4NonBasePos_of_small (by otype) (by otype) (by otype) (by otype) hsmA)
    unfold KrCasesOKFull KrCasesOK
    dsimp only [Γc] at hflA hsmA hac hkr_s hkr_A ⊢
    refine Thm.conjI (by otype) (by otype)
      (Thm.conjI (by otype) (by otype) (by ointro_c hf1; olift_c hflA; orw_ [hflA] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype))
      (Thm.conjI (by otype) (by otype)
        (by ointro_c _hf2; ointro_c _hsm; olift_c hac; olift_c hac; olift_c hkr_s; olift_c hkr_s; olift_c hkr_A; olift_c hkr_A
            unfold KrCase2OK; refine Thm.conjI (by otype) (by otype) hac (Thm.conjI (by otype) (by otype) hac ?_)
            orw_ [hkr_s, hkr_A]; exact BDeriv_succ_ty (by otype))
      (Thm.conjI (by otype) (by otype) (by ointro_c hf3; olift_c hflA; orw_ [hflA] at hf3; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 3)).mp hf3) (by otype))
        (by ointro_c _hf2; ointro_c hlg; olift_c hsmA; olift_c hsmA; orw_ [hsmA] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)))))
      (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac hac)
        (by ointro_c _hf2; ointro_c hlg; olift_c hsmA; olift_c hsmA; orw_ [hsmA] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)))
  · -- Nat.zero
    intro Δ' k he1' he2' hA' _ wkT _
    have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
    rw [krSoundP_liftN]; unfold krSoundP
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
    olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
    olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
    olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
    orw_ [he1', he2', hA',
      parSubT_closed_expr Incomplete.zero (by simp [Incomplete.zero, VExpr.ClosedN]) (by otype) (by otype),
      parSubT_closed_expr nat (by simp [nat, VExpr.ClosedN]) (by otype) (by otype)]
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
    have hflA := flevelT_nat_c (by otype : Tm env Γc (stγ (.bvar 1)))
    have hsmA := isLargeT_nat_c (by otype : Tm env Γc (stγ (.bvar 1)))
    have hne_z : Thm env Γc (¬ₒ (mod 7 (numT (encExpr Incomplete.zero)) =ₒ lit 4)) := by
      have hc : encExpr Incomplete.zero = encExpr (.const ``Nat.zero []) := rfl
      rw [hc]; orw_ [numT_enc_const ``Nat.zero []]; exact mod7_tag_ne4 2 (by decide) (by decide) (by otype)
    have hac := AppCompatAll_of_mod_ne4 (numTTy _) hne_z
    have hkr_z : Thm env Γc (krT (numT (encExpr Incomplete.zero)) (.bvar 1) =ₒ numT (encExpr Incomplete.zero)) := by
      have hc : Thm env Γc (numT (encExpr Incomplete.zero) =ₒ constE (numT (encName ``Nat.zero)) (numT (encList encLevel []))) := by
        have heq : encExpr Incomplete.zero = encExpr (.const ``Nat.zero []) := rfl
        rw [heq]; exact numT_enc_const ``Nat.zero []
      have hne : Thm env Γc (zero <ₒ eqzT (numT (encName ``Nat.zero)) (numT (encName ``Nat.rec))) :=
        eqzT_pos_of_ne (numTTy _) (numTTy _) (Bimodal.numT_ne (env := env) (by decide : encName ``Nat.zero ≠ encName ``Nat.rec))
      orw_ [hc, krT_const (numTTy _) (numTTy _) (by otype : Tm env Γc (.bvar 1)), ← hc, flevelT_zero_c (by otype : Tm env Γc (stγ (.bvar 1)))]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]
    have hkr_n : Thm env Γc (krT (numT (encExpr nat)) (.bvar 1) =ₒ natCode) := by
      have hc : Thm env Γc (numT (encExpr nat) =ₒ constE (numT (encName ``Nat)) (numT (encList encLevel []))) := by
        unfold nat; exact numT_enc_const ``Nat []
      have hne : Thm env Γc (zero <ₒ eqzT (numT (encName ``Nat)) (numT (encName ``Nat.rec))) :=
        eqzT_pos_of_ne (numTTy _) (numTTy _) (Bimodal.numT_ne (env := env) (by decide : encName ``Nat ≠ encName ``Nat.rec))
      orw_ [hc, krT_const (numTTy _) (numTTy _) (by otype : Tm env Γc (.bvar 1)), ← hc, flevelT_nat_c (by otype : Tm env Γc (stγ (.bvar 1)))]
      rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]; unfold natCode; orefl
    refine Thm.conjI (by otype) (by otype) ?_
      (by exact Case4NonBasePos_of_small (by otype) (by otype) (by otype) (by otype) hsmA)
    unfold KrCasesOKFull KrCasesOK
    dsimp only [Γc] at hflA hsmA hac hkr_z hkr_n ⊢
    refine Thm.conjI (by otype) (by otype)
      (Thm.conjI (by otype) (by otype) (by ointro_c hf1; olift_c hflA; orw_ [hflA] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype))
      (Thm.conjI (by otype) (by otype)
        (by ointro_c _hf2; ointro_c _hsm; olift_c hac; olift_c hac; olift_c hkr_z; olift_c hkr_z; olift_c hkr_n; olift_c hkr_n
            unfold KrCase2OK; refine Thm.conjI (by otype) (by otype) hac (Thm.conjI (by otype) (by otype) hac ?_)
            orw_ [hkr_z, hkr_n]; exact BDeriv_zero_ty (by otype))
      (Thm.conjI (by otype) (by otype) (by ointro_c hf3; olift_c hflA; orw_ [hflA] at hf3; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 3)).mp hf3) (by otype))
        (by ointro_c _hf2; ointro_c hlg; olift_c hsmA; olift_c hsmA; orw_ [hsmA] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)))))
      (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac hac)
        (by ointro_c _hf2; ointro_c hlg; olift_c hsmA; olift_c hsmA; orw_ [hsmA] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)))
  · -- Nat
    intro Δ' k he1' he2' hA' _ wkT _
    have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
    rw [krSoundP_liftN]; unfold krSoundP
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
    olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
    olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
    olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
    orw_ [he1', he2', hA',
      parSubT_closed_expr nat (by simp [nat, VExpr.ClosedN]) (by otype) (by otype),
      parSubT_closed_expr (.sort (.succ .zero)) (by simp [VExpr.ClosedN]) (by otype) (by otype)]
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
    have hflA := flevelT_sort_lvl1 (by otype : Tm env Γc (stγ (.bvar 1)))
    have hne_n : Thm env Γc (¬ₒ (mod 7 (numT (encExpr nat)) =ₒ lit 4)) := by
      unfold nat; orw_ [numT_enc_const ``Nat []]; exact mod7_tag_ne4 2 (by decide) (by decide) (by otype)
    have hac := AppCompatAll_of_mod_ne4 (numTTy _) hne_n
    have hc_n : Thm env Γc (numT (encExpr nat) =ₒ constE (numT (encName ``Nat)) (numT (encList encLevel []))) := by
      unfold nat; exact numT_enc_const ``Nat []
    have hkr_n : Thm env Γc (krT (numT (encExpr nat)) (.bvar 1) =ₒ natCode) := by
      have hne : Thm env Γc (zero <ₒ eqzT (numT (encName ``Nat)) (numT (encName ``Nat.rec))) :=
        eqzT_pos_of_ne (numTTy _) (numTTy _) (Bimodal.numT_ne (env := env) (by decide : encName ``Nat ≠ encName ``Nat.rec))
      orw_ [hc_n, krT_const (numTTy _) (numTTy _) (by otype : Tm env Γc (.bvar 1)), ← hc_n, flevelT_nat_c (by otype : Tm env Γc (stγ (.bvar 1)))]
      rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]; unfold natCode; orefl
    have hrz_n : Thm env Γc (rzT (numT (encExpr nat)) (.bvar 1) =ₒ rzNatCode) := by
      orw_ [hc_n, rzT_const (numTTy _) (numTTy _) (by otype : Tm env Γc (.bvar 1)), eqzT_eq_zero_of_eq (numTTy _) (numTTy _) (Thm.refl (numTTy _)), ifzT_zero]
    have hvl_n : Thm env Γc (krLevelT (numT (encExpr nat)) (.bvar 1) =ₒ lvl1Code) := by
      orw_ [hc_n, krLevelT_const (numTTy _) (numTTy _) (by otype : Tm env Γc (.bvar 1)), ← hc_n, flevelT_nat_c (by otype : Tm env Γc (stγ (.bvar 1))), lit_sub 2 1]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
    have hs1 : Thm env Γc (numT (encExpr (.sort (.succ .zero))) =ₒ sortE lvl1Code) := by
      orw_ [numT_enc_sort (.succ .zero)]; unfold sortE lvl1Code
      have h1 : encLevel (.succ .zero) = 1 := rfl; rw [h1]; orw_ [numT_lit 1]
    have hkrA : Thm env Γc (krT (numT (encExpr (.sort (.succ .zero)))) (.bvar 1) =ₒ sortE param0Code) := by
      orw_ [hs1, krT_sort lvl1CodeTy (by otype : Tm env Γc (.bvar 1)), levT_lvl1, lit_sub 2 1]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
    have hinst : Thm env Γc (instL1T (sortE param0Code) lvl1Code =ₒ sortE lvl1Code) := by
      orw_ [instL1T_sort param0CodeTy lvl1CodeTy, instL1LvlT_param0 lvl1CodeTy]
    have hfd : Thm env Γc (FamDomsOK (.bvar 5) (numT (encExpr (.sort (.succ .zero)))) (.bvar 1)) := by
      orw_ [hs1]; exact FamDomsOK_sort (by otype : Tm env Γc (.bvar 5)) lvl1CodeTy (by otype : Tm env Γc (.bvar 1))
    have hrf : Thm env Γc (rzFamTyT (numT (encExpr (.sort (.succ .zero)))) (.bvar 1) natCode =ₒ piE natCode predTyCode) := by
      orw_ [hs1]; exact rzFamTyT_sort lvl1CodeTy (by otype : Tm env Γc (.bvar 1)) natCodeTy
    refine Thm.conjI (by otype) (by otype) ?_
      (by exact Case4NonBasePos_of_fl_ne2 (by otype) (by otype) (by otype) (by otype)
            (by dsimp only [Γc] at hflA ⊢; ointro_c h; olift_c hflA; orw_ [hflA] at h; exact (lit_ne (by decide : 3 ≠ 2)).mp h))
    unfold KrCasesOKFull KrCasesOK
    dsimp only [Γc] at hflA hac hkr_n hrz_n hvl_n hkrA hinst hfd hrf ⊢
    refine Thm.conjI (by otype) (by otype)
      (Thm.conjI (by otype) (by otype) (by ointro_c hf1; olift_c hflA; orw_ [hflA] at hf1; exact Thm.exfalso ((lit_ne (by decide : 3 ≠ 1)).mp hf1) (by otype))
      (Thm.conjI (by otype) (by otype) (by ointro_c hf2; ointro_c _hsm; olift_c hflA; olift_c hflA; olift_c hf2; orw_ [hflA] at hf2; exact Thm.exfalso ((lit_ne (by decide : 3 ≠ 2)).mp hf2) (by otype))
      (Thm.conjI (by otype) (by otype)
        (by ointro_c _hf3; olift_c hkr_n; olift_c hrz_n; olift_c hvl_n; olift_c hkrA; olift_c hinst; olift_c hfd; olift_c hrf
            let Γ3 := (fun {Γ} (_ : Thm env Γ _) => Γ) _hf3
            unfold KrCase3OK
            refine Thm.conjI (by otype) (by otype) (Thm.refl (by otype))
              (Thm.conjI (by otype) (by otype) (by orw_ [hvl_n]; exact le1T_lvl1)
              (Thm.conjI (by otype) (by otype) hfd
              (Thm.conjI (by otype) (by otype)
                (by orw_ [hkr_n, hkrA, hvl_n, hinst]; exact BDeriv_natCode_ty (by otype : Tm env Γ3 (.bvar 6)))
                (by orw_ [hrz_n, hkr_n, hrf, ← relTyCode_eq_pi_c]; exact BDeriv_rzNatCode_ty (by otype : Tm env Γ3 (.bvar 6)))))))
        (by ointro_c hf2; ointro_c _hlg; olift_c hflA; olift_c hflA; olift_c hf2; orw_ [hflA] at hf2; exact Thm.exfalso ((lit_ne (by decide : 3 ≠ 2)).mp hf2) (by otype)))))
      (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac hac)
        (by ointro_c hf2; ointro_c _hlg; olift_c hflA; olift_c hflA; olift_c hf2; orw_ [hflA] at hf2; exact Thm.exfalso ((lit_ne (by decide : 3 ≠ 2)).mp hf2) (by otype)))

private theorem Case4AppCompat_iota_helper {Δ u e A st : VExpr}
    (hΔ : Tm env Γ Δ) (hu : Tm env Γ u) (he : Tm env Γ e) (hA : Tm env Γ A) (hst : Tm env Γ st)
    (hu2 : Thm env Γ (levT u =ₒ lit 2))
    (hlift_e : Thm env Γ (∀ₒ m, liftT m e.lift zero =ₒ e.lift))
    (hlift_A : Thm env Γ (∀ₒ m, liftT m A.lift zero =ₒ A.lift))
    (hdom_e : Thm env Γ (mod 7 e =ₒ lit 4 ∧ₒ fst (div 7 e) =ₒ motiveTyT u))
    (happ : Thm env Γ (∀ₒ Δ', ∀ₒ st', ∀ₒ P,
      flevelT P (stγ st') =ₒ lit 2 →ₒ
      le1T (krLevelT P st') =ₒ zero →ₒ
      BDeriv natT Δ' (krT P st') (krT P st') (motiveTyT (krLevelT P st')) →ₒ
      BDeriv natT Δ' (krT (appE e.lift.lift.lift P) st')
        (appE (instL1T (krT e.lift.lift.lift st') (krLevelT P st')) (krT P st'))
        (instT (snd (div 7 (instL1T (krT A.lift.lift.lift st') (krLevelT P st')))) (krT P st') zero))) :
    Thm env Γ (Case4AppCompat Δ e A st) := by
  unfold Case4AppCompat
  ointro_c; ointro_c; ointro_c; ointro_c _hctx; ointro_c _hlst; ointro_c _hb
  olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2
  olift_c hlift_e; olift_c hlift_e; olift_c hlift_e; olift_c hlift_e; olift_c hlift_e; olift_c hlift_e
  olift_c hlift_A; olift_c hlift_A; olift_c hlift_A; olift_c hlift_A; olift_c hlift_A; olift_c hlift_A
  olift_c hdom_e; olift_c hdom_e; olift_c hdom_e; olift_c hdom_e; olift_c hdom_e; olift_c hdom_e
  olift_c happ; olift_c happ; olift_c happ; olift_c happ; olift_c happ; olift_c happ
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _hb
  have hle := Thm.allE hlift_e (by otype : Tm env Γc (.bvar 5)); onorm_c at hle
  have hlA := Thm.allE hlift_A (by otype : Tm env Γc (.bvar 5)); onorm_c at hlA
  orw_ [hle, hlA]
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · ointro_c _hm4; olift_c hu2; olift_c hdom_e
    orw_ [Thm.conjE2 (by otype) (by otype) hdom_e]
    exact Thm.conjI (by otype) (by otype)
      (by orw_ [isLargeT_motiveTyT_u2 (by otype) (by otype) hu2]; exact zero_lt_succ Obj.zeroTy)
      (Thm.conjI (by otype) (by otype) (flevelT_motiveTyT_u2 (by otype) (by otype) hu2)
        (krT_motiveTyT_u2 (by otype) (by otype) hu2))
  · ointro_c; ointro_c hflP; ointro_c hleP; ointro_c hdP
    olift_c happ; olift_c happ; olift_c happ; olift_c happ
    olift_c hflP; olift_c hflP; olift_c hleP
    have s := Thm.allE (Thm.allE (Thm.allE happ (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 3))
    onorm_c at s; exact ((s.mp hflP).mp hleP).mp hdP

set_option maxHeartbeats 4800000 in
private theorem kr_rule_extra {c g e1 e2 A : VExpr}
    (hc : Tm env Γ c) (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (htag : Thm env Γ (mod 16 c =ₒ lit 12))
    (hcert : Thm env Γ (certT natT (fun _ => true) c =ₒ zero))
    (hleaf : Thm env Γ (leafT c =ₒ zero))
    (hj : Thm env Γ (jT c =ₒ judgT g e1 e2 A)) :
    Thm env Γ (krSoundP g e1 e2 A) := by
  refine nat_extra_elim hc hg he1 he2 hA (krSoundPTy hg he1 he2 hA) htag hcert hleaf hj ?_ ?_
  · -- iotaSucc
    intro Δ' k u hu hle1 he1' he2' hA' _ wkT _
    have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
    rw [krSoundP_liftN]; unfold krSoundP
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
    olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
    olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
    olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
    olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
    orw_ [he1', he2', hA', parSubT_iotaSuccLhsT (by otype) (by otype) (by otype),
      parSubT_iotaSuccRhsT (by otype) (by otype) (by otype), parSubT_iotaSuccTyT (by otype) (by otype) (by otype)]
    refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle1)
      (fun h1 => by
        onorm_c at h1 ⊢
        let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) h1
        have hf1 := (flevelT_rec_parts_u1 (by otype) (by otype : Tm env Γ1 (stγ (.bvar 2))) h1).2.2
        have hnsM := NoLargeSortT_motiveTyT_u1 (by otype) h1
        have hac1 : Thm env Γ1 (AppCompatAll (iotaSuccLhsT u.lift.lift.lift.lift.lift.lift.lift)) := by
          unfold iotaSuccLhsT; exact AppCompatAll_lam_of_NoLargeSortT (by otype) (by otype) hnsM
        have hac2 : Thm env Γ1 (AppCompatAll (iotaSuccRhsT u.lift.lift.lift.lift.lift.lift.lift)) := by
          unfold iotaSuccRhsT; exact AppCompatAll_lam_of_NoLargeSortT (by otype) (by otype) hnsM
        dsimp only [Γ1] at hf1 hac1 hac2 ⊢
        refine Thm.conjI (by otype) (by otype) ?_
          (Case4NonBasePos_of_fl_ne2 (by otype) (by otype) (by otype) (by otype)
            (by ointro_c h; olift_c hf1; orw_ [hf1] at h; exact (lit_ne (by decide : 1 ≠ 2)).mp h))
        unfold KrCasesOKFull KrCasesOK
        refine Thm.conjI (by otype) (by otype)
          (Thm.conjI (by otype) (by otype) (by ointro_c _h; olift_c hac1; olift_c hac2; exact Thm.conjI (by otype) (by otype) hac1 hac2)
          (Thm.conjI (by otype) (by otype)
            (by ointro_c hf2; ointro_c _hsm; olift_c hf1; olift_c hf1; olift_c hf2; orw_ [hf1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype))
          (Thm.conjI (by otype) (by otype)
            (by ointro_c hf3; olift_c hf1; orw_ [hf1] at hf3; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 3)).mp hf3) (by otype))
            (by ointro_c hf2; ointro_c _hlg; olift_c hf1; olift_c hf1; olift_c hf2; orw_ [hf1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype)))))
          (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac1 hac2)
            (by ointro_c hf2; ointro_c _hlg; olift_c hf1; olift_c hf1; olift_c hf2; orw_ [hf1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype))))
      (fun h2 => by
        onorm_c at h2 ⊢; olift_c hle1
        let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
        have hcb := Case4BaseT_iotaSuccTyT (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift) hle1 h2
        have hfl_lg := Case4BaseT_flevel2_isLarge_pos (by otype) (by otype : Tm env Γ2 (stγ (.bvar 2))) hcb
        have hflA := Thm.conjE1 (by otype) (by otype) hfl_lg
        have hlgA := Thm.conjE2 (by otype) (by otype) hfl_lg
        have hac1 := AppCompatAll_iotaSuccLhsT_u2 (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift) h2
        have hac2 := AppCompatAll_iotaSuccRhsT_u2 (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift) h2
        have hkr1 := krT_iotaSuccLhsT_u2 (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γ2 (.bvar 2)) h2
        have hkr2 := krT_iotaSuccRhsT_u2 (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γ2 (.bvar 2)) h2
        have hkrA := krT_iotaSuccTyT_u2 (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γ2 (.bvar 2)) h2
        have hdom1 : Thm env Γ2 (Case4DomOK (iotaSuccLhsT u.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) := by
          unfold Case4DomOK; dsimp only [Γ2] at hkr1 ⊢; ointro_c _h0; olift_c hkr1
          orw_ [hkr1]; unfold iotaSuccLhsT; exact fst_div7_lam (by otype) (by otype)
        have hdom2 : Thm env Γ2 (Case4DomOK (iotaSuccRhsT u.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) := by
          unfold Case4DomOK; dsimp only [Γ2] at hkr2 ⊢; ointro_c _h0; olift_c hkr2
          orw_ [hkr2]; unfold iotaSuccRhsT; exact fst_div7_lam (by otype) (by otype)
        have hc4a1 : Thm env Γ2 (Case4AppCompat (.bvar 6) (iotaSuccLhsT u.lift.lift.lift.lift.lift.lift.lift) (iotaSuccTyT u.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) := by
          refine Case4AppCompat_iota_helper (by otype : Tm env Γ2 (.bvar 6))
            (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift)
            (by otype : Tm env Γ2 (iotaSuccLhsT u.lift.lift.lift.lift.lift.lift.lift))
            (by otype : Tm env Γ2 (iotaSuccTyT u.lift.lift.lift.lift.lift.lift.lift))
            (by otype : Tm env Γ2 (.bvar 2)) h2
            (by dsimp only [Γ2]; ointro_c; onorm_c; exact liftT_iotaSuccLhsT (by otype : Tm env _ (.bvar 0)) (by otype : Tm env _ u.lift.lift.lift.lift.lift.lift.lift.lift) Obj.zeroTy)
            (by dsimp only [Γ2]; ointro_c; onorm_c; exact liftT_iotaSuccTyT (by otype : Tm env _ (.bvar 0)) (by otype : Tm env _ u.lift.lift.lift.lift.lift.lift.lift.lift) Obj.zeroTy)
            (Thm.conjI (by otype) (by otype)
              (by unfold iotaSuccLhsT; exact mod_tag (k := 7) (by decide) (by otype) (litTy 4) (lit_lt (by decide)))
              (by unfold iotaSuccLhsT; exact fst_div7_lam (by otype) (by otype))) ?_
          dsimp only [Γ2] at h2 ⊢
          ointro_c; ointro_c; ointro_c; ointro_c hflP; ointro_c hleP; ointro_c hdP
          olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2
          olift_c hflP; olift_c hflP; olift_c hleP
          let Γp := (fun {Γ} (_ : Thm env Γ _) => Γ) hdP
          have hsubP : Thm env Γp (sub (lit 2) (flevelT (.bvar 3) (stγ (.bvar 4))) =ₒ zero) := by
            orw_ [hflP, lit_sub 2 2]
          orw_ [krT_app_iotaSuccLhsT_u2 (by otype : Tm env Γp u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γp (.bvar 3)) (by otype : Tm env Γp (.bvar 4)) h2 hsubP,
            krT_iotaSuccLhsT_u2 (by otype : Tm env Γp u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γp (.bvar 4)) h2,
            krT_iotaSuccTyT_u2 (by otype : Tm env Γp u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γp (.bvar 4)) h2,
            instL1T_iotaSuccLhsT_param0 (by otype : Tm env Γp (krLevelT (.bvar 3) (.bvar 4))),
            instL1T_iotaSuccTyT_param0 (by otype : Tm env Γp (krLevelT (.bvar 3) (.bvar 4)))]
          exact BDeriv.symm (by otype) (by otype) (by otype) (by otype)
            (BDeriv_iotaSuccLhs_beta (by otype : Tm env Γp (.bvar 5)) (by otype : Tm env Γp (krLevelT (.bvar 3) (.bvar 4))) (by otype : Tm env Γp (krT (.bvar 3) (.bvar 4))) hleP hdP)
        have hc4a2 : Thm env Γ2 (Case4AppCompat (.bvar 6) (iotaSuccRhsT u.lift.lift.lift.lift.lift.lift.lift) (iotaSuccTyT u.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) := by
          refine Case4AppCompat_iota_helper (by otype : Tm env Γ2 (.bvar 6))
            (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift)
            (by otype : Tm env Γ2 (iotaSuccRhsT u.lift.lift.lift.lift.lift.lift.lift))
            (by otype : Tm env Γ2 (iotaSuccTyT u.lift.lift.lift.lift.lift.lift.lift))
            (by otype : Tm env Γ2 (.bvar 2)) h2
            (by dsimp only [Γ2]; ointro_c; onorm_c; exact liftT_iotaSuccRhsT (by otype : Tm env _ (.bvar 0)) (by otype : Tm env _ u.lift.lift.lift.lift.lift.lift.lift.lift) Obj.zeroTy)
            (by dsimp only [Γ2]; ointro_c; onorm_c; exact liftT_iotaSuccTyT (by otype : Tm env _ (.bvar 0)) (by otype : Tm env _ u.lift.lift.lift.lift.lift.lift.lift.lift) Obj.zeroTy)
            (Thm.conjI (by otype) (by otype)
              (by unfold iotaSuccRhsT; exact mod_tag (k := 7) (by decide) (by otype) (litTy 4) (lit_lt (by decide)))
              (by unfold iotaSuccRhsT; exact fst_div7_lam (by otype) (by otype))) ?_
          dsimp only [Γ2] at h2 ⊢
          ointro_c; ointro_c; ointro_c; ointro_c hflP; ointro_c hleP; ointro_c hdP
          olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2
          olift_c hflP; olift_c hflP; olift_c hleP
          let Γp := (fun {Γ} (_ : Thm env Γ _) => Γ) hdP
          have hsubP : Thm env Γp (sub (lit 2) (flevelT (.bvar 3) (stγ (.bvar 4))) =ₒ zero) := by
            orw_ [hflP, lit_sub 2 2]
          orw_ [krT_app_iotaSuccRhsT_u2 (by otype : Tm env Γp u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γp (.bvar 3)) (by otype : Tm env Γp (.bvar 4)) h2 hsubP,
            krT_iotaSuccRhsT_u2 (by otype : Tm env Γp u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γp (.bvar 4)) h2,
            krT_iotaSuccTyT_u2 (by otype : Tm env Γp u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γp (.bvar 4)) h2,
            instL1T_iotaSuccRhsT_param0 (by otype : Tm env Γp (krLevelT (.bvar 3) (.bvar 4))),
            instL1T_iotaSuccTyT_param0 (by otype : Tm env Γp (krLevelT (.bvar 3) (.bvar 4)))]
          exact BDeriv.symm (by otype) (by otype) (by otype) (by otype)
            (BDeriv_iotaSuccRhs_beta (by otype : Tm env Γp (.bvar 5)) (by otype : Tm env Γp (krLevelT (.bvar 3) (.bvar 4))) (by otype : Tm env Γp (krT (.bvar 3) (.bvar 4))) hleP hdP)
        refine Thm.conjI (by otype) (by otype) ?_
          (Case4NonBasePos_of_base (by otype) (by otype) (by otype) (by otype) hcb)
        unfold KrCasesOKFull KrCasesOK
        dsimp only [Γ2] at hflA hlgA hkr1 hkr2 hkrA hac1 hac2 hdom1 hdom2 hc4a1 hc4a2 ⊢
        refine Thm.conjI (by otype) (by otype)
          (Thm.conjI (by otype) (by otype) (by ointro_c hf1; olift_c hflA; orw_ [hflA] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype))
          (Thm.conjI (by otype) (by otype) (by ointro_c _hf2; ointro_c hsm; olift_c hlgA; olift_c hlgA; orw_ [hsm] at hlgA; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlgA) (by otype))
          (Thm.conjI (by otype) (by otype) (by ointro_c hf3; olift_c hflA; orw_ [hflA] at hf3; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 3)).mp hf3) (by otype))
            (by ointro_c _hf2; ointro_c _hlg
                olift_c hkr1; olift_c hkr1; olift_c hkr2; olift_c hkr2; olift_c hkrA; olift_c hkrA
                olift_c hc4a1; olift_c hc4a1; olift_c hc4a2; olift_c hc4a2
                unfold KrCase4OK
                refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) hc4a1 hc4a2)
                ointro_c; ointro_c hlv; olift_c hkr1; olift_c hkr1; olift_c hkr2; olift_c hkr2; olift_c hkrA; olift_c hkrA
                orw_ [hkr1, hkr2, hkrA, instL1T_iotaSuccLhsT_param0 (by otype), instL1T_iotaSuccRhsT_param0 (by otype), instL1T_iotaSuccTyT_param0 (by otype)]
                exact BDeriv_iotaSucc_extra (by otype) (by otype) hlv))))
          (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac1 hac2)
            (by ointro_c _hf2; ointro_c _hlg; olift_c hdom1; olift_c hdom1; olift_c hdom2; olift_c hdom2
                exact Thm.conjI (by otype) (by otype) hdom1 hdom2)))
  · -- iotaZero
    intro Δ' k u hu hle1 he1' he2' hA' _ wkT _
    have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
    rw [krSoundP_liftN]; unfold krSoundP
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
    olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
    olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
    olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
    olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
    orw_ [he1', he2', hA', parSubT_iotaZeroLhsT (by otype) (by otype) (by otype),
      parSubT_iotaZeroRhsT (by otype) (by otype) (by otype), parSubT_iotaZeroTyT (by otype) (by otype) (by otype)]
    refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle1)
      (fun h1 => by
        onorm_c at h1 ⊢
        let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) h1
        have hf1 := (flevelT_rec_parts_u1 (by otype) (by otype : Tm env Γ1 (stγ (.bvar 2))) h1).2.1
        have hnsM := NoLargeSortT_motiveTyT_u1 (by otype) h1
        have hac1 : Thm env Γ1 (AppCompatAll (iotaZeroLhsT u.lift.lift.lift.lift.lift.lift.lift)) := by
          unfold iotaZeroLhsT; exact AppCompatAll_lam_of_NoLargeSortT (by otype) (by otype) hnsM
        have hac2 : Thm env Γ1 (AppCompatAll (iotaZeroRhsT u.lift.lift.lift.lift.lift.lift.lift)) := by
          unfold iotaZeroRhsT; exact AppCompatAll_lam_of_NoLargeSortT (by otype) (by otype) hnsM
        dsimp only [Γ1] at hf1 hac1 hac2 ⊢
        refine Thm.conjI (by otype) (by otype) ?_
          (Case4NonBasePos_of_fl_ne2 (by otype) (by otype) (by otype) (by otype)
            (by ointro_c h; olift_c hf1; orw_ [hf1] at h; exact (lit_ne (by decide : 1 ≠ 2)).mp h))
        unfold KrCasesOKFull KrCasesOK
        refine Thm.conjI (by otype) (by otype)
          (Thm.conjI (by otype) (by otype) (by ointro_c _h; olift_c hac1; olift_c hac2; exact Thm.conjI (by otype) (by otype) hac1 hac2)
          (Thm.conjI (by otype) (by otype)
            (by ointro_c hf2; ointro_c _hsm; olift_c hf1; olift_c hf1; olift_c hf2; orw_ [hf1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype))
          (Thm.conjI (by otype) (by otype)
            (by ointro_c hf3; olift_c hf1; orw_ [hf1] at hf3; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 3)).mp hf3) (by otype))
            (by ointro_c hf2; ointro_c _hlg; olift_c hf1; olift_c hf1; olift_c hf2; orw_ [hf1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype)))))
          (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac1 hac2)
            (by ointro_c hf2; ointro_c _hlg; olift_c hf1; olift_c hf1; olift_c hf2; orw_ [hf1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype))))
      (fun h2 => by
        onorm_c at h2 ⊢; olift_c hle1
        let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
        have hcb := Case4BaseT_iotaZeroTyT (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift) hle1 h2
        have hfl_lg := Case4BaseT_flevel2_isLarge_pos (by otype) (by otype : Tm env Γ2 (stγ (.bvar 2))) hcb
        have hflA := Thm.conjE1 (by otype) (by otype) hfl_lg
        have hlgA := Thm.conjE2 (by otype) (by otype) hfl_lg
        have hac1 := AppCompatAll_iotaZeroLhsT_u2 (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift) h2
        have hac2 := AppCompatAll_iotaZeroRhsT_u2 (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift) h2
        have hkr1 := krT_iotaZeroLhsT_u2 (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γ2 (.bvar 2)) h2
        have hkr2 := krT_iotaZeroRhsT_u2 (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γ2 (.bvar 2)) h2
        have hkrA := krT_iotaZeroTyT_u2 (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γ2 (.bvar 2)) h2
        have hdom1 : Thm env Γ2 (Case4DomOK (iotaZeroLhsT u.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) := by
          unfold Case4DomOK; dsimp only [Γ2] at hkr1 ⊢; ointro_c _h0; olift_c hkr1
          orw_ [hkr1]; unfold iotaZeroLhsT; exact fst_div7_lam (by otype) (by otype)
        have hdom2 : Thm env Γ2 (Case4DomOK (iotaZeroRhsT u.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) := by
          unfold Case4DomOK; dsimp only [Γ2] at hkr2 ⊢; ointro_c _h0; olift_c hkr2
          orw_ [hkr2]; unfold iotaZeroRhsT; exact fst_div7_lam (by otype) (by otype)
        have hc4a1 : Thm env Γ2 (Case4AppCompat (.bvar 6) (iotaZeroLhsT u.lift.lift.lift.lift.lift.lift.lift) (iotaZeroTyT u.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) := by
          refine Case4AppCompat_iota_helper (by otype : Tm env Γ2 (.bvar 6))
            (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift)
            (by otype : Tm env Γ2 (iotaZeroLhsT u.lift.lift.lift.lift.lift.lift.lift))
            (by otype : Tm env Γ2 (iotaZeroTyT u.lift.lift.lift.lift.lift.lift.lift))
            (by otype : Tm env Γ2 (.bvar 2)) h2
            (by dsimp only [Γ2]; ointro_c; onorm_c; exact liftT_iotaZeroLhsT (by otype : Tm env _ (.bvar 0)) (by otype : Tm env _ u.lift.lift.lift.lift.lift.lift.lift.lift) Obj.zeroTy)
            (by dsimp only [Γ2]; ointro_c; onorm_c; exact liftT_iotaZeroTyT (by otype : Tm env _ (.bvar 0)) (by otype : Tm env _ u.lift.lift.lift.lift.lift.lift.lift.lift) Obj.zeroTy)
            (Thm.conjI (by otype) (by otype)
              (by unfold iotaZeroLhsT; exact mod_tag (k := 7) (by decide) (by otype) (litTy 4) (lit_lt (by decide)))
              (by unfold iotaZeroLhsT; exact fst_div7_lam (by otype) (by otype))) ?_
          dsimp only [Γ2] at h2 ⊢
          ointro_c; ointro_c; ointro_c; ointro_c hflP; ointro_c hleP; ointro_c hdP
          olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2
          olift_c hflP; olift_c hflP; olift_c hleP
          let Γp := (fun {Γ} (_ : Thm env Γ _) => Γ) hdP
          have hsubP : Thm env Γp (sub (lit 2) (flevelT (.bvar 3) (stγ (.bvar 4))) =ₒ zero) := by
            orw_ [hflP, lit_sub 2 2]
          orw_ [krT_app_iotaZeroLhsT_u2 (by otype : Tm env Γp u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γp (.bvar 3)) (by otype : Tm env Γp (.bvar 4)) h2 hsubP,
            krT_iotaZeroLhsT_u2 (by otype : Tm env Γp u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γp (.bvar 4)) h2,
            krT_iotaZeroTyT_u2 (by otype : Tm env Γp u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γp (.bvar 4)) h2,
            instL1T_iotaZeroLhsT_param0 (by otype : Tm env Γp (krLevelT (.bvar 3) (.bvar 4))),
            instL1T_iotaZeroTyT_param0 (by otype : Tm env Γp (krLevelT (.bvar 3) (.bvar 4)))]
          exact BDeriv.symm (by otype) (by otype) (by otype) (by otype)
            (BDeriv_iotaZeroLhs_beta (by otype : Tm env Γp (.bvar 5)) (by otype : Tm env Γp (krLevelT (.bvar 3) (.bvar 4))) (by otype : Tm env Γp (krT (.bvar 3) (.bvar 4))) hleP hdP)
        have hc4a2 : Thm env Γ2 (Case4AppCompat (.bvar 6) (iotaZeroRhsT u.lift.lift.lift.lift.lift.lift.lift) (iotaZeroTyT u.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) := by
          refine Case4AppCompat_iota_helper (by otype : Tm env Γ2 (.bvar 6))
            (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift)
            (by otype : Tm env Γ2 (iotaZeroRhsT u.lift.lift.lift.lift.lift.lift.lift))
            (by otype : Tm env Γ2 (iotaZeroTyT u.lift.lift.lift.lift.lift.lift.lift))
            (by otype : Tm env Γ2 (.bvar 2)) h2
            (by dsimp only [Γ2]; ointro_c; onorm_c; exact liftT_iotaZeroRhsT (by otype : Tm env _ (.bvar 0)) (by otype : Tm env _ u.lift.lift.lift.lift.lift.lift.lift.lift) Obj.zeroTy)
            (by dsimp only [Γ2]; ointro_c; onorm_c; exact liftT_iotaZeroTyT (by otype : Tm env _ (.bvar 0)) (by otype : Tm env _ u.lift.lift.lift.lift.lift.lift.lift.lift) Obj.zeroTy)
            (Thm.conjI (by otype) (by otype)
              (by unfold iotaZeroRhsT; exact mod_tag (k := 7) (by decide) (by otype) (litTy 4) (lit_lt (by decide)))
              (by unfold iotaZeroRhsT; exact fst_div7_lam (by otype) (by otype))) ?_
          dsimp only [Γ2] at h2 ⊢
          ointro_c; ointro_c; ointro_c; ointro_c hflP; ointro_c hleP; ointro_c hdP
          olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2
          olift_c hflP; olift_c hflP; olift_c hleP
          let Γp := (fun {Γ} (_ : Thm env Γ _) => Γ) hdP
          have hsubP : Thm env Γp (sub (lit 2) (flevelT (.bvar 3) (stγ (.bvar 4))) =ₒ zero) := by
            orw_ [hflP, lit_sub 2 2]
          orw_ [krT_app_iotaZeroRhsT_u2 (by otype : Tm env Γp u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γp (.bvar 3)) (by otype : Tm env Γp (.bvar 4)) h2 hsubP,
            krT_iotaZeroRhsT_u2 (by otype : Tm env Γp u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γp (.bvar 4)) h2,
            krT_iotaZeroTyT_u2 (by otype : Tm env Γp u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γp (.bvar 4)) h2,
            instL1T_iotaZeroRhsT_param0 (by otype : Tm env Γp (krLevelT (.bvar 3) (.bvar 4))),
            instL1T_iotaZeroTyT_param0 (by otype : Tm env Γp (krLevelT (.bvar 3) (.bvar 4)))]
          exact BDeriv.symm (by otype) (by otype) (by otype) (by otype)
            (BDeriv_iotaZeroRhs_beta (by otype : Tm env Γp (.bvar 5)) (by otype : Tm env Γp (krLevelT (.bvar 3) (.bvar 4))) (by otype : Tm env Γp (krT (.bvar 3) (.bvar 4))) hleP hdP)
        refine Thm.conjI (by otype) (by otype) ?_
          (Case4NonBasePos_of_base (by otype) (by otype) (by otype) (by otype) hcb)
        unfold KrCasesOKFull KrCasesOK
        dsimp only [Γ2] at hflA hlgA hkr1 hkr2 hkrA hac1 hac2 hdom1 hdom2 hc4a1 hc4a2 ⊢
        refine Thm.conjI (by otype) (by otype)
          (Thm.conjI (by otype) (by otype) (by ointro_c hf1; olift_c hflA; orw_ [hflA] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype))
          (Thm.conjI (by otype) (by otype) (by ointro_c _hf2; ointro_c hsm; olift_c hlgA; olift_c hlgA; orw_ [hsm] at hlgA; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlgA) (by otype))
          (Thm.conjI (by otype) (by otype) (by ointro_c hf3; olift_c hflA; orw_ [hflA] at hf3; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 3)).mp hf3) (by otype))
            (by ointro_c _hf2; ointro_c _hlg
                olift_c hkr1; olift_c hkr1; olift_c hkr2; olift_c hkr2; olift_c hkrA; olift_c hkrA
                olift_c hc4a1; olift_c hc4a1; olift_c hc4a2; olift_c hc4a2
                unfold KrCase4OK
                refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) hc4a1 hc4a2)
                ointro_c; ointro_c hlv; olift_c hkr1; olift_c hkr1; olift_c hkr2; olift_c hkr2; olift_c hkrA; olift_c hkrA
                orw_ [hkr1, hkr2, hkrA, instL1T_iotaZeroLhsT_param0 (by otype), instL1T_iotaZeroRhsT_param0 (by otype), instL1T_iotaZeroTyT_param0 (by otype)]
                exact BDeriv_iotaZero_extra (by otype) (by otype) hlv))))
          (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac1 hac2)
            (by ointro_c _hf2; ointro_c _hlg; olift_c hdom1; olift_c hdom1; olift_c hdom2; olift_c hdom2
                exact Thm.conjI (by otype) (by otype) hdom1 hdom2)))

end Part2

/-! ### Part 3: Binding and Application Rules (`forallEDF`, `lamDF`, `appDF`, `beta`, `eta`) -/

section Part3
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 2400000

/-- From `BDeriv natT g D1 D2 (sortE u)` and `KrCasesOKFull Δ D1' D2' (sortE u) st`, extract
    a small universe level `uD` with `le1T uD = 0` and `BDeriv natT Δ (domT D1' st) (domT D2' st) (sortE uD)`. -/
private theorem dom_welltyped_of_sortDF {Δ g γ θ sh st u D1 D2 : VExpr}
    (hΔ : Tm env Γ Δ) (hg : Tm env Γ g) (hγ : Tm env Γ γ)
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hst : Tm env Γ st)
    (hu : Tm env Γ u) (hD1 : Tm env Γ D1) (hD2 : Tm env Γ D2)
    (ed : EnvData (env := env) (Γ := Γ) Δ g γ θ sh st)
    (hdD : Thm env Γ (BDeriv natT g D1 D2 (tagT 7 1 u)))
    (hokD : Thm env Γ (KrCasesOKFull Δ (parSubT θ sh D1) (parSubT θ sh D2) (parSubT θ sh (tagT 7 1 u)) st)) :
    let D1' := parSubT θ sh D1
    let D2' := parSubT θ sh D2
    Thm env Γ (le1T u =ₒ zero) ∧
    Thm env Γ (NoLargeSortT D1 =ₒ zero) ∧
    Thm env Γ (NoLargeSortT D2 =ₒ zero) ∧
    Thm env Γ (sortsOKT D1 =ₒ zero) ∧
    Thm env Γ (flevelT D1 γ =ₒ levT u) ∧
    Thm env Γ (flevelT D2 γ =ₒ levT u) ∧
    Thm env Γ (lit 1 ≤ₒ flevelT D1 γ) ∧
    Thm env Γ (flevelT D1 γ ≤ₒ lit 2) ∧
    Thm env Γ (extSt D2' st =ₒ extSt D1' st) ∧
    Thm env Γ (∃ₒ uD, le1T uD =ₒ zero ∧ₒ
      BDeriv natT Δ.lift (domT D1'.lift st.lift) (domT D2'.lift st.lift) (sortE uD)) := by
  intro D1' D2'
  have hsD := bdefeq_sorts_ok_nat hg hD1 hD2 (by otype) hdD ed.hcs
  have hDs := Thm.conjE1 (by otype) (by otype) hsD
  have hus := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hsD)
  orw_ [sortsOKT_sort hu] at hus
  have hnsD := bdefeq_NoLargeSortT_nat hg hD1 hD2 (by otype) hdD
  have hD1ns := Thm.conjE1 (by otype) (by otype) hnsD
  have hD2ns := Thm.conjE2 (by otype) (by otype) hnsD
  have hfD := bdefeq_flevel_nat hg hD1 hD2 (by otype) hγ hdD ed.hcs ed.hfl
  have hfD12 := hfD.1; have hfD_ty := hfD.2
  orw_ [flevelT_sort_eq_succ hu hγ hus] at hfD_ty
  have hflD1 := (succ_inj (by otype) (by otype)).mp hfD_ty
  have hflD2 : Thm env Γ (flevelT D2 γ =ₒ levT u) := by orw_ [← hfD12, hflD1]
  have hD1ge1 : Thm env Γ (lit 1 ≤ₒ flevelT D1 γ) := by
    orw_ [hflD1]
    exact Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two hu hus)
      (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact le_refl (litTy 1))
      (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact lit_le (by decide : 1 ≤ 2))
  have hD1le2 : Thm env Γ (flevelT D1 γ ≤ₒ lit 2) := by
    orw_ [hflD1]
    exact Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two hu hus)
      (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact lit_le (by decide : 1 ≤ 2))
      (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact le_refl (litTy 2))
  have hflD1' : Thm env Γ (flevelT D1' (stγ st) =ₒ levT u) := by
    dsimp only [D1']; orw_ [flevelT_parSubT_st ed.hfv, hflD1]
  have hflD2' : Thm env Γ (flevelT D2' (stγ st) =ₒ levT u) := by
    dsimp only [D2']; orw_ [flevelT_parSubT_st ed.hfv, hflD2]
  have hext : Thm env Γ (extSt D2' st =ₒ extSt D1' st) := by
    unfold extSt; orw_ [hflD2', hflD1']
  have hex : Thm env Γ (∃ₒ uD, le1T uD =ₒ zero ∧ₒ
      BDeriv natT Δ.lift (domT D1'.lift st.lift) (domT D2'.lift st.lift) (sortE uD)) := by
    refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two hu hus)
      (fun h1 => by
        onorm_c at h1 ⊢; olift_c hflD1'; olift_c hflD2'
        let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) h1
        refine Thm.exI (by otype) Obj.zeroTy ?_; onorm_c
        have hd1 : Thm env Γ1 (domT D1'.lift st.lift =ₒ trueST) :=
          domT_of_flevel1 (by otype : Tm env Γ1 D1'.lift) (by otype : Tm env Γ1 st.lift) (by orw_ [hflD1', h1])
        have hd2 : Thm env Γ1 (domT D2'.lift st.lift =ₒ trueST) :=
          domT_of_flevel1 (by otype : Tm env Γ1 D2'.lift) (by otype : Tm env Γ1 st.lift) (by orw_ [hflD2', h1])
        refine Thm.conjI (by otype) (by otype) le1T_zero ?_
        orw_ [hd1, hd2]
        have ht := BDeriv_trueS_ty (by otype : Tm env Γ1 Δ.lift)
        have h0s : Thm env Γ1 (lit 1 =ₒ sortE zero) := osymm tag7_1_zero
        orw_ [h0s] at ht; exact ht)
      (fun h2 => by
        onorm_c at h2 ⊢; olift_c hflD1'; olift_c hflD2'; olift_c hokD
        let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
        unfold KrCasesOKFull KrCasesOK at hokD
        have hokD3 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
          (Thm.conjE1 (by otype) (by otype) hokD)))
        have hpsu := parSubT_sort (by otype : Tm env Γ2 θ.lift) (by otype : Tm env Γ2 sh.lift) (by otype : Tm env Γ2 u.lift)
        unfold sortE at hpsu
        have hfl_su : Thm env Γ2 (flevelT (parSubT θ.lift sh.lift (tagT 7 1 u.lift)) (stγ st.lift) =ₒ lit 3) := by
          orw_ [hpsu, flevelT_sort (by otype) (by otype), h2, lit_sub 2 1, add_lit 1 2]
        have hc3 := hokD3.mp hfl_su
        unfold KrCase3OK at hc3
        have hle_v := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc3)
        have hbd := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
          (Thm.conjE2 (by otype) (by otype) hc3)))
        have hkr_su : Thm env Γ2 (instL1T (krT (parSubT θ.lift sh.lift (tagT 7 1 u.lift)) st.lift)
            (krLevelT D1'.lift st.lift) =ₒ sortE (krLevelT D1'.lift st.lift)) := by
          orw_ [hpsu]
          have hks := krT_sort (by otype : Tm env Γ2 u.lift) (by otype : Tm env Γ2 st.lift)
          have h1s : Thm env Γ2 (sub (lit 2) (lit 1) =ₒ S zero) := lit_sub 2 1
          unfold sortE at hks; orw_ [hks, h2, h1s, ifzT_succ]
          have hi := instL1T_sort param0CodeTy (by otype : Tm env Γ2 (krLevelT D1'.lift st.lift))
          unfold sortE at hi; orw_ [hi, instL1LvlT_param0 (by otype)]
          unfold sortE; orefl
        dsimp only [D1', tagT] at hkr_su; onorm_c at hkr_su
        orw_ [hkr_su] at hbd
        have hd1 : Thm env Γ2 (domT D1'.lift st.lift =ₒ krT D1'.lift st.lift) :=
          domT_of_flevel_ge2 (by otype : Tm env Γ2 D1'.lift) (by otype : Tm env Γ2 st.lift) (by orw_ [hflD1', h2]; exact le_refl (litTy 2))
        have hd2 : Thm env Γ2 (domT D2'.lift st.lift =ₒ krT D2'.lift st.lift) :=
          domT_of_flevel_ge2 (by otype : Tm env Γ2 D2'.lift) (by otype : Tm env Γ2 st.lift) (by orw_ [hflD2', h2]; exact le_refl (litTy 2))
        dsimp only [D1', D2'] at hd1 hd2 ⊢; onorm_c at hd1 hd2 ⊢
        refine Thm.exI (by otype) (by otype : Tm env Γ2 (krLevelT (parSubT θ.lift sh.lift D1.lift) st.lift)) ?_; onorm_c
        refine Thm.conjI (by otype) (by otype) hle_v ?_
        orw_ [hd1, hd2]; exact hbd)
  exact ⟨hus, hD1ns, hD2ns, hDs, hflD1, hflD2, hD1ge1, hD1le2, hext, hex⟩

set_option maxHeartbeats 8000000 in
private theorem kr_rule_forallEDF {g u v D1 D2 B1 B2 : VExpr}
    (hg : Tm env Γ g) (hu : Tm env Γ u) (hv : Tm env Γ v)
    (hD1 : Tm env Γ D1) (hD2 : Tm env Γ D2) (hB1 : Tm env Γ B1) (hB2 : Tm env Γ B2)
    (hleu : Thm env Γ (le1T u =ₒ zero)) (hlev : Thm env Γ (le1T v =ₒ zero))
    (hdD : Thm env Γ (BDeriv natT g D1 D2 (tagT 7 1 u)))
    (hdB : Thm env Γ (BDeriv natT (S (pair D1 g)) B1 B2 (tagT 7 1 v)))
    (ihD : Thm env Γ (krSoundP g D1 D2 (tagT 7 1 u)))
    (ihB : Thm env Γ (krSoundP (S (pair D1 g)) B1 B2 (tagT 7 1 v))) :
    Thm env Γ (krSoundP g (tagT 7 5 (pair D1 B1)) (tagT 7 5 (pair D2 B2)) (tagT 7 1 (tagT 4 3 (pair u v)))) := by
  unfold krSoundP
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hleu; olift_c hleu; olift_c hleu; olift_c hleu; olift_c hleu; olift_c hleu
  olift_c hlev; olift_c hlev; olift_c hlev; olift_c hlev; olift_c hlev; olift_c hlev
  olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD
  olift_c hdB; olift_c hdB; olift_c hdB; olift_c hdB; olift_c hdB; olift_c hdB
  olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD
  olift_c ihB; olift_c ihB; olift_c ihB; olift_c ihB; olift_c ihB; olift_c ihB
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
  have ed := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
  have sD := krSoundP_elim ihD (by otype : Tm env Γc (.bvar 5))
    (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc (.bvar 1))
  have hokD := Thm.conjE1 (by otype) (by otype) (sD.mp henv)
  obtain ⟨_, hD1ns, _, hDs, hflD1, hflD2, hD1ge1, hD1le2, hext, hexD⟩ :=
    dom_welltyped_of_sortDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      (by otype) (by otype) (by otype) ed hdD hokD
  -- Eliminate `∃ uD`
  refine Thm.exE (by otype) hexD ?_
  onorm_c
  ointro_c huDp
  olift_c hleu; olift_c hleu; olift_c hlev; olift_c hlev; olift_c hdB; olift_c hdB
  olift_c ihB; olift_c ihB; olift_c hokD; olift_c hokD
  olift_c hD1ns; olift_c hD1ns; olift_c hDs; olift_c hDs
  olift_c hflD1; olift_c hflD1; olift_c hflD2; olift_c hflD2
  olift_c hD1ge1; olift_c hD1ge1; olift_c hD1le2; olift_c hD1le2
  olift_c hext; olift_c hext
  have henvF := ed.henvF; have hnbp := ed.hnbp; have hfv := ed.hfv; have hnsv := ed.hnsv
  have hcs := ed.hcs; have hfl := ed.hfl
  olift_c henvF; olift_c henvF; olift_c hnbp; olift_c hnbp
  olift_c hfv; olift_c hfv; olift_c hnsv; olift_c hnsv
  olift_c hcs; olift_c hcs; olift_c hfl; olift_c hfl
  let Γe := (fun {Γ} (_ : Thm env Γ _) => Γ) huDp
  -- ctx: 0:huDp, 1:uD, 2:henv, 3:st, 4:sh, 5:θ, 6:γ, 7:Δ
  have hleuD := Thm.conjE1 (by otype) (by otype) huDp
  have hdDom := Thm.conjE2 (by otype) (by otype) huDp
  have hdDomL := bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) hdDom
  have henv1 := TypeEnvRelFull_ext_small (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (by otype) (by otype) henvF hDs hD1ns hD1ge1 hD1le2 hdDomL
  have hnbp1 := EnvNonBasePos_ext_small (by otype) (by otype) (by otype) (by otype) (by otype)
    hD1ns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp])) hnbp
  have sB := krSoundP_elim ihB
    (by otype : Tm env Γe (S (pair (domT (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)) (.bvar 7))))
    (by otype : Tm env Γe (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6)) (lit 1)) (.bvar 6))))
    (by otype : Tm env Γe (extSubT (.bvar 5)))
    (by otype : Tm env Γe (S (.bvar 4)))
    (by otype : Tm env Γe (extSt (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)))
  have hokB := Thm.conjE1 (by otype) (by otype) (sB.mp (Thm.conjI (by otype) (by otype) henv1 hnbp1))
  -- Rewrite parSubT on piE D1 B1, piE D2 B2, sortE (imax u v)
  have hps1 := parSubT_pi (by otype : Tm env Γe (.bvar 5)) (by otype : Tm env Γe (.bvar 4))
    (by otype : Tm env Γe D1.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γe B1.lift.lift.lift.lift.lift.lift.lift.lift)
  have hps2 := parSubT_pi (by otype : Tm env Γe (.bvar 5)) (by otype : Tm env Γe (.bvar 4))
    (by otype : Tm env Γe D2.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γe B2.lift.lift.lift.lift.lift.lift.lift.lift)
  have hpsA := parSubT_sort (by otype : Tm env Γe (.bvar 5)) (by otype : Tm env Γe (.bvar 4))
    (by otype : Tm env Γe (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift)))
  unfold piE at hps1 hps2; unfold sortE at hpsA
  orw_ [hps1, hps2, hpsA]
  have hflD1' : Thm env Γe (flevelT (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3)) =ₒ
      levT u.lift.lift.lift.lift.lift.lift.lift.lift) := by
    orw_ [flevelT_parSubT_st (θ := .bvar 5) (sh := .bvar 4) (γ := .bvar 6) (st := .bvar 3) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), hflD1]
  have hflD2' : Thm env Γe (flevelT (parSubT (.bvar 5) (.bvar 4) D2.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3)) =ₒ
      levT u.lift.lift.lift.lift.lift.lift.lift.lift) := by
    orw_ [flevelT_parSubT_st (θ := .bvar 5) (sh := .bvar 4) (γ := .bvar 6) (st := .bvar 3) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), hflD2]
  have ed1 := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.conjI (by otype) (by otype) henv1 hnbp1)
  have hfB := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype) hdB ed1.hcs ed1.hfl
  have hfB12 := hfB.1; have hfB_ty := hfB.2
  orw_ [flevelT_sort_eq_succ (by otype) (by otype) hlev] at hfB_ty
  have hflB1 := (succ_inj (by otype) (by otype)).mp hfB_ty
  have hflB2 : Thm env Γe (flevelT B2.lift.lift.lift.lift.lift.lift.lift.lift (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6)) (lit 1)) (.bvar 6))) =ₒ
      levT v.lift.lift.lift.lift.lift.lift.lift.lift) := by orw_ [← hfB12, hflB1]
  have hflB1' : Thm env Γe (flevelT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B1.lift.lift.lift.lift.lift.lift.lift.lift)
      (stγ (extSt (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))) =ₒ
      levT v.lift.lift.lift.lift.lift.lift.lift.lift) := by
    orw_ [flevelT_parSubT_st ed1.hfv, hflB1]
  have hflB2' : Thm env Γe (flevelT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B2.lift.lift.lift.lift.lift.lift.lift.lift)
      (stγ (extSt (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))) =ₒ
      levT v.lift.lift.lift.lift.lift.lift.lift.lift) := by
    orw_ [flevelT_parSubT_st ed1.hfv, hflB2]
  have hlv_im := levT_imax_of_le1 (by otype) (by otype) hleu hlev
  have hle_im := le1T_imax_of_le1 (by otype) (by otype) hleu hlev
  have hac1 := AppCompatAll_of_mod_ne4 (by otype : Tm env Γe (piE (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift)
    (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B1.lift.lift.lift.lift.lift.lift.lift.lift)))
    (by unfold piE; exact mod7_tag_ne4 5 (by decide) (by decide) (by otype))
  have hac2 := AppCompatAll_of_mod_ne4 (by otype : Tm env Γe (piE (parSubT (.bvar 5) (.bvar 4) D2.lift.lift.lift.lift.lift.lift.lift.lift)
    (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B2.lift.lift.lift.lift.lift.lift.lift.lift)))
    (by unfold piE; exact mod7_tag_ne4 5 (by decide) (by decide) (by otype))
  have hγe : Thm env Γe (stγ (extSt (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)) =ₒ
      S (pair (sub (flevelT (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3))) (lit 1)) (stγ (.bvar 3)))) := by
    unfold extSt; orw_ [stγ_pack]
  have hγe2 : Thm env Γe (stγ (extSt (parSubT (.bvar 5) (.bvar 4) D2.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)) =ₒ
      S (pair (sub (flevelT (parSubT (.bvar 5) (.bvar 4) D2.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3))) (lit 1)) (stγ (.bvar 3)))) := by
    unfold extSt; orw_ [stγ_pack]
  -- Split on `levT v = 1` (Case 2: Prop) vs `levT v = 2` (Case 3: Type 0)
  dsimp only [Γe] at hleu hlev hokD hokB hext hleuD hdDom hflD1' hflD2' hflB1' hflB2' hlv_im hle_im hac1 hac2 hγe hγe2 ⊢
  refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hlev)
    (fun hv1 => by
      onorm_c at hv1 ⊢
      olift_c hleu; olift_c hokD; olift_c hokB; olift_c hext; olift_c hleuD; olift_c hdDom
      olift_c hflD1'; olift_c hflD2'; olift_c hflB1'; olift_c hflB2'; olift_c hlv_im; olift_c hle_im
      olift_c hac1; olift_c hac2; olift_c hγe; olift_c hγe2
      let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hv1
      have hflA : Thm env Γ1 (flevelT (tagT 7 1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 4)) =ₒ lit 2) := by
        orw_ [flevelT_sort (by otype) (by otype), hlv_im, hv1, lit_sub 1 1, zero_add (litTy 2)]
      have hsmA : Thm env Γ1 (isLargeT (tagT 7 1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 4)) =ₒ zero) := by
        have hs := isLargeT_sort (by otype : Tm env Γ1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (by otype : Tm env Γ1 (stγ (.bvar 4)))
        unfold sortE at hs; orw_ [hs, hlv_im, hv1, lit_sub 1 1, ifzT_zero]
      have hkrA : Thm env Γ1 (krT (tagT 7 1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4) =ₒ predTyCode) := by
        have hks := krT_sort (by otype : Tm env Γ1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (by otype : Tm env Γ1 (.bvar 4))
        unfold sortE at hks; orw_ [hks, hlv_im, hv1, lit_sub 1 1, ifzT_zero]
      -- From `hokB` Case 2: `BDeriv natT (S (pair (domT D1' st) Δ)) (krT B1' st1) (krT B2' st1) predTyCode`
      have hdB_kr : Thm env Γ1 (BDeriv natT (S (pair (domT (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)) (.bvar 8)))
          (krT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))
          (krT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B2.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))
          predTyCode) := by
        unfold KrCasesOKFull KrCasesOK at hokB
        have hB2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokB))
        have hpsv := parSubT_sort (by otype : Tm env Γ1 (extSubT (.bvar 6))) (by otype : Tm env Γ1 (S (.bvar 5))) (by otype : Tm env Γ1 v.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        unfold sortE at hpsv
        have hfsv : Thm env Γ1 (flevelT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) (tagT 7 1 v.lift.lift.lift.lift.lift.lift.lift.lift.lift))
            (stγ (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))) =ₒ lit 2) := by
          orw_ [hpsv, flevelT_sort (by otype) (by otype), hv1, lit_sub 1 1, zero_add (litTy 2)]
        have hsmv : Thm env Γ1 (isLargeT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) (tagT 7 1 v.lift.lift.lift.lift.lift.lift.lift.lift.lift))
            (stγ (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))) =ₒ zero) := by
          have hs := isLargeT_sort (by otype : Tm env Γ1 v.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (by otype : Tm env Γ1 (stγ (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))))
          unfold sortE at hs; orw_ [hpsv, hs, hv1, lit_sub 1 1, ifzT_zero]
        have hc2 := (hB2.mp hfsv).mp hsmv
        unfold KrCase2OK at hc2
        have hbd := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc2)
        have hkv : Thm env Γ1 (krT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) (tagT 7 1 v.lift.lift.lift.lift.lift.lift.lift.lift.lift))
            (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)) =ₒ predTyCode) := by
          orw_ [hpsv]
          have hks := krT_sort (by otype : Tm env Γ1 v.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (by otype : Tm env Γ1 (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))
          unfold sortE at hks; orw_ [hks, hv1, lit_sub 1 1, ifzT_zero]
        orw_ [hkv] at hbd; exact hbd
      -- Now prove `BDeriv natT Δ (krT (piE D1' B1') st) (krT (piE D2' B2') st) predTyCode` by splitting on `levT u = 1` vs `levT u = 2`
      have hbd_pi : Thm env Γ1 (BDeriv natT (.bvar 8)
          (krT (tagT 7 5 (pair (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4))
          (krT (tagT 7 5 (pair (parSubT (.bvar 6) (.bvar 5) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B2.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4))
          predTyCode) := by
        dsimp only [Γ1] at hleu hokD hext hflD1' hflD2' hflB1' hflB2' hγe hγe2 hdB_kr hv1 ⊢
        refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype : Tm env _ u.lift.lift.lift.lift.lift.lift.lift.lift.lift) hleu)
          (fun hu1 => by
            onorm_c at hu1 ⊢
            olift_c hokD; olift_c hext; olift_c hflD1'; olift_c hflD2'; olift_c hflB1'; olift_c hflB2'
            olift_c hγe; olift_c hγe2; olift_c hdB_kr; olift_c hv1
            let Γu1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hu1
            have hkp1 := krT_pi (by otype : Tm env Γu1 (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu1 (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu1 (.bvar 5))
            have hkp2 := krT_pi (by otype : Tm env Γu1 (parSubT (.bvar 7) (.bvar 6) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu1 (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu1 (.bvar 5))
            unfold piE at hkp1 hkp2
            orw_ [← hγe, hflB1', hv1, hflD1', hu1, lit_sub 1 1, eqzT_eq_zero_of_eq (litTy 1) (litTy 1) (Thm.refl (litTy 1))] at hkp1
            rw [show lit 1 = S zero from rfl] at hkp1
            orw_ [ifzT_succ, ifzT_zero, ifzT_zero] at hkp1
            orw_ [← hγe2, hext, hflB2', hv1, hflD2', hu1, lit_sub 1 1, eqzT_eq_zero_of_eq (litTy 1) (litTy 1) (Thm.refl (litTy 1))] at hkp2
            rw [show lit 1 = S zero from rfl] at hkp2
            orw_ [ifzT_succ, ifzT_zero, ifzT_zero] at hkp2
            -- `hokD` Case 2 gives `krT D1' st ≡ krT D2' st : predTyCode`
            unfold KrCasesOKFull KrCasesOK at hokD
            have hD2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokD))
            have hpsu := parSubT_sort (by otype : Tm env Γu1 (.bvar 7)) (by otype : Tm env Γu1 (.bvar 6)) (by otype : Tm env Γu1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            unfold sortE at hpsu
            have hfsu : Thm env Γu1 (flevelT (parSubT (.bvar 7) (.bvar 6) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 5)) =ₒ lit 2) := by
              orw_ [hpsu, flevelT_sort (by otype) (by otype), hu1, lit_sub 1 1, zero_add (litTy 2)]
            have hsmu : Thm env Γu1 (isLargeT (parSubT (.bvar 7) (.bvar 6) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 5)) =ₒ zero) := by
              have hs := isLargeT_sort (by otype : Tm env Γu1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γu1 (stγ (.bvar 5)))
              unfold sortE at hs; orw_ [hpsu, hs, hu1, lit_sub 1 1, ifzT_zero]
            have hc2 := (hD2.mp hfsu).mp hsmu
            unfold KrCase2OK at hc2
            have hdD_kr := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc2)
            have hku : Thm env Γu1 (krT (parSubT (.bvar 7) (.bvar 6) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 5) =ₒ predTyCode) := by
              orw_ [hpsu]
              have hks := krT_sort (by otype : Tm env Γu1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γu1 (.bvar 5))
              unfold sortE at hks; orw_ [hks, hu1, lit_sub 1 1, ifzT_zero]
            orw_ [hku] at hdD_kr
            have hdom1 : Thm env Γu1 (domT (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5) =ₒ trueST) :=
              domT_of_flevel1 (by otype) (by otype) (by orw_ [hflD1', hu1])
            orw_ [hdom1] at hdB_kr
            orw_ [hkp1, hkp2]
            exact BDeriv_krPiPropSmallT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hdD_kr hdB_kr)
          (fun hu2 => by
            onorm_c at hu2 ⊢
            olift_c hokD; olift_c hext; olift_c hflD1'; olift_c hflD2'; olift_c hflB1'; olift_c hflB2'
            olift_c hγe; olift_c hγe2; olift_c hdB_kr; olift_c hv1
            let Γu2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hu2
            have hkp1 := krT_pi (by otype : Tm env Γu2 (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu2 (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu2 (.bvar 5))
            have hkp2 := krT_pi (by otype : Tm env Γu2 (parSubT (.bvar 7) (.bvar 6) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu2 (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu2 (.bvar 5))
            unfold piE at hkp1 hkp2
            orw_ [← hγe, hflB1', hv1, hflD1', hu2, lit_sub 2 1, eqzT_eq_zero_of_eq (litTy 1) (litTy 1) (Thm.refl (litTy 1))] at hkp1
            rw [show lit 1 = S zero from rfl] at hkp1
            orw_ [ifzT_succ, ifzT_zero, ifzT_succ] at hkp1
            orw_ [← hγe2, hext, hflB2', hv1, hflD2', hu2, lit_sub 2 1, eqzT_eq_zero_of_eq (litTy 1) (litTy 1) (Thm.refl (litTy 1))] at hkp2
            rw [show lit 1 = S zero from rfl] at hkp2
            orw_ [ifzT_succ, ifzT_zero, ifzT_succ] at hkp2
            -- `hokD` Case 3 gives `krT D1' st ≡ krT D2' st : sort uD'` and `rzT D1' st ≡ rzT D2' st : piE (krT D1' st) predTyCode`
            unfold KrCasesOKFull KrCasesOK at hokD
            have hD3 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokD)))
            have hpsu := parSubT_sort (by otype : Tm env Γu2 (.bvar 7)) (by otype : Tm env Γu2 (.bvar 6)) (by otype : Tm env Γu2 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            unfold sortE at hpsu
            have hfsu : Thm env Γu2 (flevelT (parSubT (.bvar 7) (.bvar 6) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 5)) =ₒ lit 3) := by
              orw_ [hpsu, flevelT_sort (by otype) (by otype), hu2, lit_sub 2 1, add_lit 1 2]
            have hc3 := hD3.mp hfsu
            unfold KrCase3OK at hc3
            have hle_v := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc3)
            have hdD_kr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc3)))
            have hdD_rz := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc3)))
            have hku : Thm env Γu2 (instL1T (krT (parSubT (.bvar 7) (.bvar 6) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 5))
                (krLevelT (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) =ₒ
                sortE (krLevelT (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5))) := by
              orw_ [hpsu]
              have hks := krT_sort (by otype : Tm env Γu2 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γu2 (.bvar 5))
              have h1s : Thm env Γu2 (sub (lit 2) (lit 1) =ₒ S zero) := lit_sub 2 1
              unfold sortE at hks; orw_ [hks, hu2, h1s, ifzT_succ]
              have hi := instL1T_sort param0CodeTy (by otype : Tm env Γu2 (krLevelT (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)))
              unfold sortE at hi; orw_ [hi, instL1LvlT_param0 (by otype)]
              unfold sortE; orefl
            have hrf := rzFamTyT_sort (by otype : Tm env Γu2 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γu2 (.bvar 5))
              (by otype : Tm env Γu2 (krT (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)))
            unfold sortE at hrf
            orw_ [hku] at hdD_kr; orw_ [hpsu, hrf] at hdD_rz
            have hdom2 : Thm env Γu2 (domT (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5) =ₒ
                krT (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) :=
              domT_of_flevel_ge2 (by otype) (by otype) (by orw_ [hflD1', hu2]; exact le_refl (litTy 2))
            orw_ [hdom2] at hdB_kr
            orw_ [hkp1, hkp2]
            exact BDeriv_krPiPropLargeT_defeq (by otype) (by otype) hle_v (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
              hdD_kr hdD_rz hdB_kr)
      refine Thm.conjI (by otype) (by otype) ?_
        (by exact Case4NonBasePos_of_small (by otype) (by otype) (by otype) (by otype) hsmA)
      unfold KrCasesOKFull KrCasesOK
      dsimp only [Γ1] at hflA hsmA hkrA hac1 hac2 hbd_pi ⊢
      refine Thm.conjI (by otype) (by otype)
        (Thm.conjI (by otype) (by otype) (by ointro_c hf1; olift_c hflA; orw_ [hflA] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype))
        (Thm.conjI (by otype) (by otype)
          (by ointro_c _hf2; ointro_c _hsm; olift_c hac1; olift_c hac1; olift_c hac2; olift_c hac2; olift_c hkrA; olift_c hkrA; olift_c hbd_pi; olift_c hbd_pi
              unfold KrCase2OK
              refine Thm.conjI (by otype) (by otype) hac1 (Thm.conjI (by otype) (by otype) hac2 ?_)
              orw_ [hkrA]; exact hbd_pi)
        (Thm.conjI (by otype) (by otype) (by ointro_c hf3; olift_c hflA; orw_ [hflA] at hf3; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 3)).mp hf3) (by otype))
          (by ointro_c _hf2; ointro_c hlg; olift_c hsmA; olift_c hsmA; orw_ [hsmA] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)))))
        (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac1 hac2)
          (by ointro_c _hf2; ointro_c hlg; olift_c hsmA; olift_c hsmA; orw_ [hsmA] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))))
    (fun hv2 => by
      onorm_c at hv2 ⊢
      olift_c hleu; olift_c hokD; olift_c hokB; olift_c hext; olift_c hleuD; olift_c hdDom
      olift_c hflD1'; olift_c hflD2'; olift_c hflB1'; olift_c hflB2'; olift_c hlv_im; olift_c hle_im
      olift_c hac1; olift_c hac2; olift_c hγe; olift_c hγe2
      let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hv2
      have hflA : Thm env Γ2 (flevelT (tagT 7 1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 4)) =ₒ lit 3) := by
        orw_ [flevelT_sort (by otype) (by otype), hlv_im, hv2, lit_sub 2 1, add_lit 1 2]
      have hkrA : Thm env Γ2 (krT (tagT 7 1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4) =ₒ sortE param0Code) := by
        have hks := krT_sort (by otype : Tm env Γ2 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (by otype : Tm env Γ2 (.bvar 4))
        have h1s : Thm env Γ2 (sub (lit 2) (lit 1) =ₒ S zero) := lit_sub 2 1
        unfold sortE at hks; orw_ [hks, hlv_im, hv2, h1s, ifzT_succ]; unfold sortE; orefl
      -- Extract `hokB` Case 3
      unfold KrCasesOKFull KrCasesOK at hokB
      have hB3 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokB)))
      have hpsv := parSubT_sort (by otype : Tm env Γ2 (extSubT (.bvar 6))) (by otype : Tm env Γ2 (S (.bvar 5))) (by otype : Tm env Γ2 v.lift.lift.lift.lift.lift.lift.lift.lift.lift)
      unfold sortE at hpsv
      have hfsv : Thm env Γ2 (flevelT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) (tagT 7 1 v.lift.lift.lift.lift.lift.lift.lift.lift.lift))
          (stγ (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))) =ₒ lit 3) := by
        orw_ [hpsv, flevelT_sort (by otype) (by otype), hv2, lit_sub 2 1, add_lit 1 2]
      have hcB3 := hB3.mp hfsv
      unfold KrCase3OK at hcB3
      have hvlB_eq := Thm.conjE1 (by otype) (by otype) hcB3
      have hvlB_le1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hcB3)
      have hdB_kr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hcB3)))
      have hdB_rz := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hcB3)))
      have hkv : Thm env Γ2 (instL1T (krT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) (tagT 7 1 v.lift.lift.lift.lift.lift.lift.lift.lift.lift))
          (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))
          (krLevelT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))) =ₒ
          sortE (krLevelT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))) := by
        orw_ [hpsv]
        have hks := krT_sort (by otype : Tm env Γ2 v.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (by otype : Tm env Γ2 (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))
        have h1s : Thm env Γ2 (sub (lit 2) (lit 1) =ₒ S zero) := lit_sub 2 1
        unfold sortE at hks; orw_ [hks, hv2, h1s, ifzT_succ]
        have hi := instL1T_sort param0CodeTy (by otype : Tm env Γ2 (krLevelT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))))
        unfold sortE at hi; orw_ [hi, instL1LvlT_param0 (by otype)]
        unfold sortE; orefl
      have hrfB := rzFamTyT_sort (by otype : Tm env Γ2 v.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (by otype : Tm env Γ2 (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))
        (by otype : Tm env Γ2 (krT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))))
      unfold sortE at hrfB
      orw_ [hkv] at hdB_kr; orw_ [hpsv, hrfB] at hdB_rz
      -- `krT (piE D1' B1') st = piE (domT D1' st) (krT B1' st1)`
      have hne21 : Thm env Γ2 (zero <ₒ eqzT (lit 2) (lit 1)) := eqzT_pos_of_ne (litTy 2) (litTy 1) (lit_ne (by decide))
      have hkp1 : Thm env Γ2 (krT (tagT 7 5 (pair (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4) =ₒ
          piE (domT (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))
            (krT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
              (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))) := by
        have h := krT_pi (by otype : Tm env Γ2 (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (.bvar 4))
        unfold piE at h ⊢; unfold domT
        orw_ [← hγe, hflB1', hv2] at h
        rw [show lit 2 = S (lit 1) from rfl] at h; orw_ [ifzT_succ] at h
        rw [show S (lit 1) = lit 2 from rfl] at h; orw_ [ifzT_of_pos (hpos := hne21)] at h
        exact h
      have hkp2 : Thm env Γ2 (krT (tagT 7 5 (pair (parSubT (.bvar 6) (.bvar 5) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B2.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4) =ₒ
          piE (domT (parSubT (.bvar 6) (.bvar 5) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))
            (krT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B2.lift.lift.lift.lift.lift.lift.lift.lift.lift)
              (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))) := by
        have h := krT_pi (by otype : Tm env Γ2 (parSubT (.bvar 6) (.bvar 5) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B2.lift.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (.bvar 4))
        unfold piE at h ⊢; unfold domT
        orw_ [← hγe2, hext, hflB2', hv2] at h
        rw [show lit 2 = S (lit 1) from rfl] at h; orw_ [ifzT_succ] at h
        rw [show S (lit 1) = lit 2 from rfl] at h; orw_ [ifzT_of_pos (hpos := hne21)] at h
        exact h
      -- Prove `KrCase3OK` by splitting on `levT u = 1` vs `levT u = 2`
      have hcase3 : Thm env Γ2 (KrCase3OK (.bvar 8)
          (tagT 7 5 (pair (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
          (tagT 7 5 (pair (parSubT (.bvar 6) (.bvar 5) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B2.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
          (tagT 7 1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
          (.bvar 4)) := by
        dsimp only [Γ2] at hleu hokD hext hflD1' hflD2' hflB1' hflB2' hγe hγe2 hkrA hvlB_eq hvlB_le1 hdB_kr hdB_rz hkp1 hkp2 hv2 ⊢
        refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype : Tm env _ u.lift.lift.lift.lift.lift.lift.lift.lift.lift) hleu)
          (fun hu1 => by
            onorm_c at hu1 ⊢
            olift_c hokD; olift_c hext; olift_c hflD1'; olift_c hflD2'; olift_c hflB1'; olift_c hflB2'
            olift_c hγe; olift_c hγe2; olift_c hkrA; olift_c hvlB_eq; olift_c hvlB_le1; olift_c hdB_kr
            olift_c hdB_rz; olift_c hkp1; olift_c hkp2; olift_c hv2
            let Γu1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hu1
            have hvl1 := krLevelT_pi (by otype : Tm env Γu1 (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu1 (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu1 (.bvar 5))
            have hvl2 := krLevelT_pi (by otype : Tm env Γu1 (parSubT (.bvar 7) (.bvar 6) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu1 (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu1 (.bvar 5))
            unfold piE at hvl1 hvl2
            orw_ [← hγe, hflB1', hv2, lit_sub 2 1, hflD1', hu1, lit_sub 1 1] at hvl1
            rw [show lit 1 = S zero from rfl] at hvl1; orw_ [ifzT_succ, ifzT_zero] at hvl1
            orw_ [← hγe2, hext, hflB2', hv2, lit_sub 2 1, hflD2', hu1, lit_sub 1 1] at hvl2
            rw [show lit 1 = S zero from rfl] at hvl2; orw_ [ifzT_succ, ifzT_zero] at hvl2
            have hrz1 := rzT_pi (by otype : Tm env Γu1 (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu1 (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu1 (.bvar 5))
            have hrz2 := rzT_pi (by otype : Tm env Γu1 (parSubT (.bvar 7) (.bvar 6) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu1 (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu1 (.bvar 5))
            unfold piE at hrz1 hrz2
            orw_ [← hγe, hflB1', hv2, lit_sub 2 1, hflD1', hu1, lit_sub 1 1] at hrz1
            rw [show lit 1 = S zero from rfl] at hrz1; orw_ [ifzT_succ, ifzT_zero] at hrz1
            orw_ [← hγe2, hext, hflB2', hv2, lit_sub 2 1, hflD2', hu1, lit_sub 1 1] at hrz2
            rw [show lit 1 = S zero from rfl] at hrz2; orw_ [ifzT_succ, ifzT_zero] at hrz2
            -- `hokD` Case 2: `krT D1' st ≡ krT D2' st : predTyCode`
            unfold KrCasesOKFull KrCasesOK at hokD
            have hD2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokD))
            have hpsu := parSubT_sort (by otype : Tm env Γu1 (.bvar 7)) (by otype : Tm env Γu1 (.bvar 6)) (by otype : Tm env Γu1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            unfold sortE at hpsu
            have hfsu : Thm env Γu1 (flevelT (parSubT (.bvar 7) (.bvar 6) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 5)) =ₒ lit 2) := by
              orw_ [hpsu, flevelT_sort (by otype) (by otype), hu1, lit_sub 1 1, zero_add (litTy 2)]
            have hsmu : Thm env Γu1 (isLargeT (parSubT (.bvar 7) (.bvar 6) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 5)) =ₒ zero) := by
              have hs := isLargeT_sort (by otype : Tm env Γu1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γu1 (stγ (.bvar 5)))
              unfold sortE at hs; orw_ [hpsu, hs, hu1, lit_sub 1 1, ifzT_zero]
            have hc2 := (hD2.mp hfsu).mp hsmu
            unfold KrCase2OK at hc2
            have hdD_kr := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc2)
            have hku : Thm env Γu1 (krT (parSubT (.bvar 7) (.bvar 6) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 5) =ₒ predTyCode) := by
              orw_ [hpsu]
              have hks := krT_sort (by otype : Tm env Γu1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γu1 (.bvar 5))
              unfold sortE at hks; orw_ [hks, hu1, lit_sub 1 1, ifzT_zero]
            orw_ [hku] at hdD_kr
            have hdom1 : Thm env Γu1 (domT (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5) =ₒ trueST) :=
              domT_of_flevel1 (by otype) (by otype) (by orw_ [hflD1', hu1])
            have hdom2 : Thm env Γu1 (domT (parSubT (.bvar 7) (.bvar 6) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5) =ₒ trueST) :=
              domT_of_flevel1 (by otype) (by otype) (by orw_ [hflD2', hu1])
            orw_ [hdom1] at hdB_kr; orw_ [hdom1] at hdB_rz; orw_ [hdom1] at hkp1; orw_ [hdom2] at hkp2
            have hfd := FamDomsOK_sort (by otype : Tm env Γu1 (.bvar 9))
              (by otype : Tm env Γu1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
              (by otype : Tm env Γu1 (.bvar 5))
            unfold sortE at hfd
            have hrf := rzFamTyT_sort (by otype : Tm env Γu1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
              (by otype : Tm env Γu1 (.bvar 5))
              (by otype : Tm env Γu1 (piE trueST (krT (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (extSt (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)))))
            unfold sortE at hrf
            unfold KrCase3OK
            refine Thm.conjI (by otype) (by otype) (by orw_ [hvl1, hvl2, hvlB_eq])
              (Thm.conjI (by otype) (by otype) (by orw_ [hvl1]; unfold imaxLT; exact le1T_imax_of_le1 Obj.zeroTy (by otype) le1T_zero hvlB_le1)
              (Thm.conjI (by otype) (by otype) hfd
              (Thm.conjI (by otype) (by otype) ?_ ?_)))
            · orw_ [hkp1, hkp2, hkrA, hvl1, instL1T_sort, instL1LvlT_param0]
              unfold piE imaxLT
              have hts := BDeriv_trueS_ty (by otype : Tm env Γu1 (.bvar 9))
              have h0s : Thm env Γu1 (lit 1 =ₒ tagT 7 1 zero) := osymm tag7_1_zero
              orw_ [h0s] at hts
              unfold sortE at hdB_kr
              exact BDeriv.forallEDF (by otype) Obj.zeroTy (by otype) trueSTTy trueSTTy (by otype) (by otype)
                le1T_zero hvlB_le1 hts hdB_kr
            · orw_ [hrz1, hrz2, hkp1, hrf]
              exact BDeriv_rzPiSmallT_defeq (by otype) (by otype) hvlB_le1 (by otype) (by otype) (by otype) (by otype)
                (by otype) (by otype) hdD_kr hdB_kr hdB_rz)
          (fun hu2 => by
            onorm_c at hu2 ⊢
            olift_c hokD; olift_c hext; olift_c hflD1'; olift_c hflD2'; olift_c hflB1'; olift_c hflB2'
            olift_c hγe; olift_c hγe2; olift_c hkrA; olift_c hvlB_eq; olift_c hvlB_le1; olift_c hdB_kr
            olift_c hdB_rz; olift_c hkp1; olift_c hkp2; olift_c hv2
            let Γu2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hu2
            have hvl1 := krLevelT_pi (by otype : Tm env Γu2 (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu2 (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu2 (.bvar 5))
            have hvl2 := krLevelT_pi (by otype : Tm env Γu2 (parSubT (.bvar 7) (.bvar 6) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu2 (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu2 (.bvar 5))
            unfold piE at hvl1 hvl2
            orw_ [← hγe, hflB1', hv2, lit_sub 2 1, hflD1', hu2, lit_sub 2 1] at hvl1
            rw [show lit 1 = S zero from rfl] at hvl1; orw_ [ifzT_succ, ifzT_succ] at hvl1
            orw_ [← hγe2, hext, hflB2', hv2, lit_sub 2 1, hflD2', hu2, lit_sub 2 1] at hvl2
            rw [show lit 1 = S zero from rfl] at hvl2; orw_ [ifzT_succ, ifzT_succ] at hvl2
            have hrz1 := rzT_pi (by otype : Tm env Γu2 (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu2 (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu2 (.bvar 5))
            have hrz2 := rzT_pi (by otype : Tm env Γu2 (parSubT (.bvar 7) (.bvar 6) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu2 (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γu2 (.bvar 5))
            unfold piE at hrz1 hrz2
            orw_ [← hγe, hflB1', hv2, lit_sub 2 1, hflD1', hu2, lit_sub 2 1] at hrz1
            rw [show lit 1 = S zero from rfl] at hrz1; orw_ [ifzT_succ, ifzT_succ] at hrz1
            orw_ [← hγe2, hext, hflB2', hv2, lit_sub 2 1, hflD2', hu2, lit_sub 2 1] at hrz2
            rw [show lit 1 = S zero from rfl] at hrz2; orw_ [ifzT_succ, ifzT_succ] at hrz2
            -- `hokD` Case 3
            unfold KrCasesOKFull KrCasesOK at hokD
            have hD3 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokD)))
            have hpsu := parSubT_sort (by otype : Tm env Γu2 (.bvar 7)) (by otype : Tm env Γu2 (.bvar 6)) (by otype : Tm env Γu2 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            unfold sortE at hpsu
            have hfsu : Thm env Γu2 (flevelT (parSubT (.bvar 7) (.bvar 6) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 5)) =ₒ lit 3) := by
              orw_ [hpsu, flevelT_sort (by otype) (by otype), hu2, lit_sub 2 1, add_lit 1 2]
            have hc3 := hD3.mp hfsu
            unfold KrCase3OK at hc3
            have hvlD_eq := Thm.conjE1 (by otype) (by otype) hc3
            have hvlD_le1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc3)
            have hdD_kr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc3)))
            have hdD_rz := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc3)))
            have hku : Thm env Γu2 (instL1T (krT (parSubT (.bvar 7) (.bvar 6) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 5))
                (krLevelT (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) =ₒ
                sortE (krLevelT (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5))) := by
              orw_ [hpsu]
              have hks := krT_sort (by otype : Tm env Γu2 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γu2 (.bvar 5))
              have h1s : Thm env Γu2 (sub (lit 2) (lit 1) =ₒ S zero) := lit_sub 2 1
              unfold sortE at hks; orw_ [hks, hu2, h1s, ifzT_succ]
              have hi := instL1T_sort param0CodeTy (by otype : Tm env Γu2 (krLevelT (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)))
              unfold sortE at hi; orw_ [hi, instL1LvlT_param0 (by otype)]
              unfold sortE; orefl
            have hrfD := rzFamTyT_sort (by otype : Tm env Γu2 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γu2 (.bvar 5))
              (by otype : Tm env Γu2 (krT (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)))
            unfold sortE at hrfD
            orw_ [hku] at hdD_kr; orw_ [hpsu, hrfD] at hdD_rz
            have hdom1 : Thm env Γu2 (domT (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5) =ₒ
                krT (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) :=
              domT_of_flevel_ge2 (by otype) (by otype) (by orw_ [hflD1', hu2]; exact le_refl (litTy 2))
            have hdom2 : Thm env Γu2 (domT (parSubT (.bvar 7) (.bvar 6) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5) =ₒ
                krT (parSubT (.bvar 7) (.bvar 6) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) :=
              domT_of_flevel_ge2 (by otype) (by otype) (by orw_ [hflD2', hu2]; exact le_refl (litTy 2))
            orw_ [hdom1] at hdB_kr; orw_ [hdom1] at hdB_rz; orw_ [hdom1] at hkp1; orw_ [hdom2] at hkp2
            have hfd := FamDomsOK_sort (by otype : Tm env Γu2 (.bvar 9))
              (by otype : Tm env Γu2 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
              (by otype : Tm env Γu2 (.bvar 5))
            unfold sortE at hfd
            have hrf := rzFamTyT_sort (by otype : Tm env Γu2 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
              (by otype : Tm env Γu2 (.bvar 5))
              (by otype : Tm env Γu2 (piE (krT (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5))
                (krT (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                  (extSt (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)))))
            unfold sortE at hrf
            unfold KrCase3OK
            refine Thm.conjI (by otype) (by otype) (by orw_ [hvl1, hvl2, hvlD_eq, hvlB_eq])
              (Thm.conjI (by otype) (by otype) (by orw_ [hvl1]; unfold imaxLT; exact le1T_imax_of_le1 (by otype) (by otype) hvlD_le1 hvlB_le1)
              (Thm.conjI (by otype) (by otype) hfd
              (Thm.conjI (by otype) (by otype) ?_ ?_)))
            · orw_ [hkp1, hkp2, hkrA, hvl1, instL1T_sort, instL1LvlT_param0]
              unfold piE imaxLT
              unfold sortE at hdD_kr hdB_kr
              exact BDeriv.forallEDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
                hvlD_le1 hvlB_le1 hdD_kr hdB_kr
            · orw_ [hrz1, hrz2, hkp1, hrf]
              exact BDeriv_rzPiLargeT_defeq (by otype) (by otype) (by otype) hvlD_le1 hvlB_le1
                (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
                hdD_kr hdD_rz hdB_kr hdB_rz)
      refine Thm.conjI (by otype) (by otype) ?_
        (by exact Case4NonBasePos_of_fl_ne2 (by otype) (by otype) (by otype) (by otype)
              (by dsimp only [Γ2] at hflA ⊢; ointro_c h; olift_c hflA; orw_ [hflA] at h; exact (lit_ne (by decide : 3 ≠ 2)).mp h))
      unfold KrCasesOKFull KrCasesOK
      dsimp only [Γ2] at hflA hac1 hac2 hcase3 ⊢
      refine Thm.conjI (by otype) (by otype)
        (Thm.conjI (by otype) (by otype) (by ointro_c hf1; olift_c hflA; orw_ [hflA] at hf1; exact Thm.exfalso ((lit_ne (by decide : 3 ≠ 1)).mp hf1) (by otype))
        (Thm.conjI (by otype) (by otype) (by ointro_c hf2; ointro_c _hsm; olift_c hflA; olift_c hflA; olift_c hf2; orw_ [hflA] at hf2; exact Thm.exfalso ((lit_ne (by decide : 3 ≠ 2)).mp hf2) (by otype))
        (Thm.conjI (by otype) (by otype) (by ointro_c _hf3; olift_c hcase3; exact hcase3)
          (by ointro_c hf2; ointro_c _hlg; olift_c hflA; olift_c hflA; olift_c hf2; orw_ [hflA] at hf2; exact Thm.exfalso ((lit_ne (by decide : 3 ≠ 2)).mp hf2) (by otype)))))
        (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac1 hac2)
          (by ointro_c hf2; ointro_c _hlg; olift_c hflA; olift_c hflA; olift_c hf2; orw_ [hflA] at hf2; exact Thm.exfalso ((lit_ne (by decide : 3 ≠ 2)).mp hf2) (by otype))))

/-- In `Δ1 = S (pair (domT D st) Δ)`, applying `liftT 1 (lamE (domT D st) b) 0` to `bvarE 0`
    is definitionally equal to `b` at type `B`. -/
private theorem BDeriv_beta_dom_self {Δ D st b B : VExpr}
    (hΔ : Tm env Γ Δ) (hD : Tm env Γ D) (hst : Tm env Γ st) (hb : Tm env Γ b) (hB : Tm env Γ B)
    (hdb : Thm env Γ (BDeriv natT (S (pair (domT D st) Δ)) b b B)) :
    Thm env Γ (BDeriv natT (S (pair (domT D st) Δ))
      (appE (liftT (lit 1) (lamE (domT D st) b) zero) (bvarE zero)) b B) := by
  let dom := domT D st
  let Δ1 := S (pair dom Δ)
  have hdomT : Tm env Γ dom := by otype
  have hΔ1 : Tm env Γ Δ1 := by otype
  have hll : Thm env Γ (liftT (lit 1) (lamE dom b) zero =ₒ lamE (liftT (lit 1) dom zero) (liftT (lit 1) b (lit 1))) := by
    unfold lamE tagT; exact liftT_lam (litTy 1) hdomT hb Obj.zeroTy
  have hbw := bweak1 hdomT (litTy 1) hdb
  have hins : Thm env Γ (insCtxT dom Δ1 (lit 1) =ₒ S (pair (liftT (lit 1) dom zero) Δ1)) := by
    change Thm env Γ (insCtxT dom Δ1 (S zero) =ₒ S (pair (liftT (lit 1) dom zero) Δ1))
    orw_ [insCtxT_cons_succ hdomT hdomT hΔ Obj.zeroTy, insCtxT_zero hdomT hΔ]
  have hbw' := bcongr hins (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) hbw
  have hb0_ty : Thm env Γ (BDeriv natT Δ1 (bvarE zero) (bvarE zero) (liftT (lit 1) dom zero)) := by
    have hlk : Thm env Γ (lookT Δ1 zero =ₒ S (liftT (lit 1) dom zero)) := lookT_cons_zero hdomT hΔ
    have h0 := BDeriv.bvar (T := natT) hΔ1 Obj.zeroTy (by otype) hlk
    unfold bvarE; exact h0
  have hbeta := BDeriv.beta hΔ1 (by otype) (by otype) (by otype) (bvarETy Obj.zeroTy) hbw' hb0_ty
  have hib : Thm env Γ (instT (liftT (lit 1) b (lit 1)) (bvarE zero) zero =ₒ b) := by
    have h := Thm.allE (Thm.allE (instT_liftT1_bvar0_c (env := env)).weak0 hb) Obj.zeroTy
    onorm_c at h; rw [show S zero = lit 1 from rfl] at h; exact h
  have hiB : Thm env Γ (instT (liftT (lit 1) B (lit 1)) (bvarE zero) zero =ₒ B) := by
    have h := Thm.allE (Thm.allE (instT_liftT1_bvar0_c (env := env)).weak0 hB) Obj.zeroTy
    onorm_c at h; rw [show S zero = lit 1 from rfl] at h; exact h
  have hbeta' : Thm env Γ (BDeriv natT Δ1
      (appE (lamE (liftT (lit 1) dom zero) (liftT (lit 1) b (lit 1))) (bvarE zero)) b B) := by
    unfold appE lamE; exact bcongr (Thm.refl hΔ1) (Thm.refl (by otype)) hib hiB hbeta
  orw_ [hll]; exact hbeta'

private theorem Case4BaseT_pi_small_false {D B : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B)
    (hDns : Thm env Γ (NoLargeSortT D =ₒ zero)) :
    Thm env Γ (¬ₒ (Case4BaseT (piE D B) =ₒ zero)) := by
  ointro_c hcb; olift_c hDns
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hcb
  obtain ⟨_, hu2, _⟩ := Case4BaseT_elim (by otype : Tm env Γc (piE D.lift B.lift)) hcb
  have h1 := Case4BaseT_fst_div7 (by otype : Tm env Γc (piE D.lift B.lift)) hcb
  have h2 : Thm env Γc (D.lift =ₒ motiveTyT (div 7 (snd (div 7 (fst (div 7 (piE D.lift B.lift))))))) :=
    otrans (osymm (fst_div7_pi (by otype : Tm env Γc D.lift) (by otype : Tm env Γc B.lift))) h1
  have hsm := isLargeT_zero_of_NoLargeSortT (by otype : Tm env Γc D.lift) Obj.zeroTy hDns
  orw_ [h2, isLargeT_motiveTyT_u2 (by otype) Obj.zeroTy hu2] at hsm
  exact (succ_ne_zero Obj.zeroTy).mp hsm

private theorem ValidTypeStep_refl_left {Δ A1 A2 a1 a2 st1 st2 A1' A2' : VExpr}
    (hΔ : Tm env Γ Δ) (h1 : Tm env Γ A1) (h2 : Tm env Γ A2)
    (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hs1 : Tm env Γ st1) (hs2 : Tm env Γ st2)
    (h1' : Tm env Γ A1') (h2' : Tm env Γ A2')
    (hs : Thm env Γ (ValidTypeStep Δ A1 A2 a1 a2 st1 st2 A1' A2')) :
    Thm env Γ (ValidTypeStep Δ A1 A1 a1 a1 st1 st1 A1' A1') := by
  unfold ValidTypeStep at hs ⊢
  have c1 := Thm.conjE1 (by otype) (by otype) hs
  have r1 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hs)
  have c3 := Thm.conjE1 (by otype) (by otype) r1
  have r2 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) r1))
  have c6 := Thm.conjE1 (by otype) (by otype) r2
  have r3 := Thm.conjE2 (by otype) (by otype) r2
  have c7 := Thm.conjE1 (by otype) (by otype) r3
  have r4 := Thm.conjE2 (by otype) (by otype) r3
  have c8 := Thm.conjE1 (by otype) (by otype) r4
  have r5 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) r4)
  have c10 := Thm.conjE1 (by otype) (by otype) r5
  have r6 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) r5)
  have c12 := Thm.conjE1 (by otype) (by otype) r6
  have r7 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) r6)
  have c14 := Thm.conjE1 (by otype) (by otype) r7
  have r8 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) r7)
  have c16 := Thm.conjE1 (by otype) (by otype) r8
  have r9 := Thm.conjE2 (by otype) (by otype) r8
  have c17 := Thm.conjE1 (by otype) (by otype) r9
  have c18 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) r9)
  have hdom : Thm env Γ (∃ₒ u, le1T u =ₒ zero ∧ₒ BDeriv natT Δ.lift (domT (fst (div 7 A1.lift)) st1.lift) (domT (fst (div 7 A1.lift)) st1.lift) (sortE u)) := by
    refine Thm.exEHT (by otype) (by otype) c16 (fun _ hw => ?_)
    onorm_c at hw ⊢
    refine Thm.exI (by otype) (by otype : Tm env _ (.bvar 1)) ?_; onorm_c
    exact Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hw)
      (bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw))
  exact Thm.conjI (by otype) (by otype) c1 (Thm.conjI (by otype) (by otype) c1
    (Thm.conjI (by otype) (by otype) c3 (Thm.conjI (by otype) (by otype) c3
    (Thm.conjI (by otype) (by otype) (Thm.refl (by otype))
    (Thm.conjI (by otype) (by otype) c6 (Thm.conjI (by otype) (by otype) c7
    (Thm.conjI (by otype) (by otype) c8 (Thm.conjI (by otype) (by otype) c8
    (Thm.conjI (by otype) (by otype) c10 (Thm.conjI (by otype) (by otype) c10
    (Thm.conjI (by otype) (by otype) c12 (Thm.conjI (by otype) (by otype) c12
    (Thm.conjI (by otype) (by otype) c14 (Thm.conjI (by otype) (by otype) c14
    (Thm.conjI (by otype) (by otype) hdom
    (Thm.conjI (by otype) (by otype) (bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) c17)
    (Thm.conjI (by otype) (by otype) c18 c18)))))))))))))))))

private theorem ValidTypeSpine_refl_left_c :
    Thm env [] (∀ₒ sp, ∀ₒ Δ, ∀ₒ A1, ∀ₒ A2, ∀ₒ st1, ∀ₒ st2,
      ValidTypeSpine Δ A1 A2 st1 st2 sp →ₒ ValidTypeSpine Δ A1 A1 st1 st1 (reflLeftSpineT sp)) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hv
  olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih
  refine cases_zero_succ (by otype : Tm env _ (.bvar 7)) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, reflLeftSpineT_zero]
    exact ValidTypeSpine_zero (by otype) (by otype) (by otype) (by otype) (by otype)
  · ointro_c; ointro_c hS; olift_c ih; olift_c ih; olift_c hv; olift_c hv
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
    have hlt : Thm env Γc (snd (.bvar 1) <ₒ .bvar 9) := by
      orw_ [hS]; exact lt_succ_of_le (by otype) (by otype) (Obj.snd_le (by otype))
    have hp : Thm env Γc (.bvar 9 =ₒ S (pair (pair (fst (fst (.bvar 1))) (snd (fst (.bvar 1)))) (snd (.bvar 1)))) := by
      orw_ [Obj.pair_fst_snd (by otype : Tm env Γc (fst (.bvar 1))), Obj.pair_fst_snd (by otype : Tm env Γc (.bvar 1)), hS]
    orw_ [hp] at hv; orw_ [hp, reflLeftSpineT_cons]
    have htb := ValidTypeSpine_tail (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hv
    have hstep := Thm.conjE1 (by otype) (by otype) htb
    have htail := Thm.conjE2 (by otype) (by otype) htb
    have hstepL := ValidTypeStep_refl_left (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hstep
    have hstepL_u := hstepL; unfold ValidTypeStep at hstepL_u
    have hA1pi := Thm.conjE1 (by otype) (by otype) hstepL_u
    have s0 := Thm.allE ih (by otype : Tm env Γc (snd (.bvar 1))); onorm_c at s0
    have s1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (s0.mp hlt)
      (by otype : Tm env Γc (.bvar 7)))
      (by otype : Tm env Γc (instT (snd (div 7 (.bvar 6))) (fst (fst (.bvar 1))) zero)))
      (by otype : Tm env Γc (instT (snd (div 7 (.bvar 5))) (snd (fst (.bvar 1))) zero)))
      (by otype : Tm env Γc (.bvar 4)))
      (by otype : Tm env Γc (.bvar 3))
    onorm_c at s1
    have htailL := s1.mp htail
    have hstepL' : Thm env Γc (ValidTypeStep (.bvar 7)
        (piE (fst (div 7 (.bvar 6))) (snd (div 7 (.bvar 6))))
        (piE (fst (div 7 (.bvar 6))) (snd (div 7 (.bvar 6))))
        (fst (fst (.bvar 1))) (fst (fst (.bvar 1))) (.bvar 4) (.bvar 4)
        (instT (snd (div 7 (.bvar 6))) (fst (fst (.bvar 1))) zero)
        (instT (snd (div 7 (.bvar 6))) (fst (fst (.bvar 1))) zero)) := by
      orw_ [← hA1pi]; exact hstepL
    have hcons := ValidTypeSpine_cons (by otype) (by otype) (by otype) (by otype) (by otype)
      (by otype) (by otype) (by otype) (by otype) (by otype) hstepL' htailL
    orw_ [← hA1pi] at hcons; exact hcons

private theorem ValidTypeSpine_refl_left {Δ A1 A2 st1 st2 sp : VExpr}
    (hΔ : Tm env Γ Δ) (h1 : Tm env Γ A1) (h2 : Tm env Γ A2)
    (hs1 : Tm env Γ st1) (hs2 : Tm env Γ st2) (hsp : Tm env Γ sp)
    (hv : Thm env Γ (ValidTypeSpine Δ A1 A2 st1 st2 sp)) :
    Thm env Γ (ValidTypeSpine Δ A1 A1 st1 st1 (reflLeftSpineT sp)) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ValidTypeSpine_refl_left_c (env := env)).weak0
    hsp) hΔ) h1) h2) hs1) hs2
  onorm_c at s; exact s.mp hv

set_option maxHeartbeats 16000000 in
private theorem kr_rule_lamDF {g u D1 D2 b1 b2 B : VExpr}
    (hg : Tm env Γ g) (hu : Tm env Γ u) (hD1 : Tm env Γ D1) (hD2 : Tm env Γ D2)
    (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2) (hB : Tm env Γ B)
    (hdD : Thm env Γ (BDeriv natT g D1 D2 (tagT 7 1 u)))
    (hdb : Thm env Γ (BDeriv natT (S (pair D1 g)) b1 b2 B))
    (ihD : Thm env Γ (krSoundP g D1 D2 (tagT 7 1 u)))
    (ihb : Thm env Γ (krSoundP (S (pair D1 g)) b1 b2 B)) :
    Thm env Γ (krSoundP g (tagT 7 4 (pair D1 b1)) (tagT 7 4 (pair D2 b2)) (tagT 7 5 (pair D1 B))) := by
  unfold krSoundP
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD
  olift_c hdb; olift_c hdb; olift_c hdb; olift_c hdb; olift_c hdb; olift_c hdb
  olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD
  olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
  have ed := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
  have sD := krSoundP_elim ihD (by otype : Tm env Γc (.bvar 5))
    (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc (.bvar 1))
  have hokD := Thm.conjE1 (by otype) (by otype) (sD.mp henv)
  obtain ⟨_, hD1ns, hD2ns, hDs, hflD1, _, hD1ge1, hD1le2, hext, hexD⟩ :=
    dom_welltyped_of_sortDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      (by otype) (by otype) (by otype) ed hdD hokD
  refine Thm.exE (by otype) hexD ?_
  onorm_c
  ointro_c huDp
  olift_c hdb; olift_c hdb; olift_c ihb; olift_c ihb
  olift_c hD1ns; olift_c hD1ns; olift_c hD2ns; olift_c hD2ns; olift_c hDs; olift_c hDs
  olift_c hflD1; olift_c hflD1; olift_c hD1ge1; olift_c hD1ge1; olift_c hD1le2; olift_c hD1le2
  olift_c hext; olift_c hext
  have henvF := ed.henvF; have hnbp := ed.hnbp; have hfv := ed.hfv; have hnsv := ed.hnsv; have hch := ed.hch
  olift_c henvF; olift_c henvF; olift_c hnbp; olift_c hnbp
  olift_c hfv; olift_c hfv; olift_c hnsv; olift_c hnsv; olift_c hch; olift_c hch
  let Γe := (fun {Γ} (_ : Thm env Γ _) => Γ) huDp
  -- ctx: 0:huDp, 1:uD, 2:henv, 3:st, 4:sh, 5:θ, 6:γ, 7:Δ
  have hleuD := Thm.conjE1 (by otype) (by otype) huDp
  have hdDom := Thm.conjE2 (by otype) (by otype) huDp
  have hdDomL := bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) hdDom
  have hDomHyg := Thm.conjE1 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) hdDomL hch)
  have hDomHyg2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) hdDom hch))
  have hDomInst : Thm env Γe (∀ₒ v, instL1T (domT (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)).lift v =ₒ
      (domT (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)).lift) := by
    dsimp only [Γe] at hDomHyg ⊢; ointro_c; olift_c hDomHyg; onorm_c
    exact instL1T_self_of_HygieneT (by otype) (by otype) hDomHyg
  have hDomInst2 : Thm env Γe (∀ₒ v, instL1T (domT (parSubT (.bvar 5) (.bvar 4) D2.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)).lift v =ₒ
      (domT (parSubT (.bvar 5) (.bvar 4) D2.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)).lift) := by
    dsimp only [Γe] at hDomHyg2 ⊢; ointro_c; olift_c hDomHyg2; onorm_c
    exact instL1T_self_of_HygieneT (by otype) (by otype) hDomHyg2
  have henv1 := TypeEnvRelFull_ext_small (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (by otype) (by otype) henvF hDs hD1ns hD1ge1 hD1le2 hdDomL
  have hnbp1 := EnvNonBasePos_ext_small (by otype) (by otype) (by otype) (by otype) (by otype)
    hD1ns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp])) hnbp
  have sb := krSoundP_elim ihb
    (by otype : Tm env Γe (S (pair (domT (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)) (.bvar 7))))
    (by otype : Tm env Γe (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6)) (lit 1)) (.bvar 6))))
    (by otype : Tm env Γe (extSubT (.bvar 5)))
    (by otype : Tm env Γe (S (.bvar 4)))
    (by otype : Tm env Γe (extSt (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)))
  have hresb := sb.mp (Thm.conjI (by otype) (by otype) henv1 hnbp1)
  have hokb := Thm.conjE1 (by otype) (by otype) hresb
  have hnb_b := Thm.conjE2 (by otype) (by otype) hresb
  have ed1 := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.conjI (by otype) (by otype) henv1 hnbp1)
  have hD1'ns := NoLargeSortT_parSubT' (θ := .bvar 5) (sh := .bvar 4) hD1ns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
  have hD2'ns := NoLargeSortT_parSubT' (θ := .bvar 5) (sh := .bvar 4) hD2ns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
  have hD1'sm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γe (stγ (.bvar 3))) hD1'ns
  -- Rewrite parSubT on lamE D1 b1, lamE D2 b2, piE D1 B
  have hps1 := parSubT_lam (by otype : Tm env Γe (.bvar 5)) (by otype : Tm env Γe (.bvar 4))
    (by otype : Tm env Γe D1.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γe b1.lift.lift.lift.lift.lift.lift.lift.lift)
  have hps2 := parSubT_lam (by otype : Tm env Γe (.bvar 5)) (by otype : Tm env Γe (.bvar 4))
    (by otype : Tm env Γe D2.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γe b2.lift.lift.lift.lift.lift.lift.lift.lift)
  have hpsA := parSubT_pi (by otype : Tm env Γe (.bvar 5)) (by otype : Tm env Γe (.bvar 4))
    (by otype : Tm env Γe D1.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γe B.lift.lift.lift.lift.lift.lift.lift.lift)
  unfold lamE at hps1 hps2; unfold piE at hpsA
  orw_ [hps1, hps2, hpsA]
  have hac1 : Thm env Γe (AppCompatAll (lamE (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift)
      (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b1.lift.lift.lift.lift.lift.lift.lift.lift))) :=
    AppCompatAll_lam_of_NoLargeSortT (by otype) (by otype) hD1'ns
  have hac2 : Thm env Γe (AppCompatAll (lamE (parSubT (.bvar 5) (.bvar 4) D2.lift.lift.lift.lift.lift.lift.lift.lift)
      (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b2.lift.lift.lift.lift.lift.lift.lift.lift))) :=
    AppCompatAll_lam_of_NoLargeSortT (by otype) (by otype) hD2'ns
  unfold lamE at hac1 hac2
  have hγe : Thm env Γe (stγ (extSt (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)) =ₒ
      S (pair (sub (flevelT (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3))) (lit 1)) (stγ (.bvar 3)))) := by
    unfold extSt; orw_ [stγ_pack]
  have hγe2 : Thm env Γe (stγ (extSt (parSubT (.bvar 5) (.bvar 4) D2.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)) =ₒ
      S (pair (sub (flevelT (parSubT (.bvar 5) (.bvar 4) D2.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3))) (lit 1)) (stγ (.bvar 3)))) := by
    unfold extSt; orw_ [stγ_pack]
  have hfl_pi : Thm env Γe (flevelT (tagT 7 5 (pair (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift)
      (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 3)) =ₒ
      flevelT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)
        (stγ (extSt (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)))) := by
    orw_ [flevelT_forallE (by otype) (by otype) (by otype), ← hγe]
  have hfb := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype) hdb ed1.hcs ed1.hfl
  have hfb12 := hfb.1; have hfb_ty := hfb.2
  have hflb1' : Thm env Γe (S (flevelT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b1.lift.lift.lift.lift.lift.lift.lift.lift)
      (stγ (extSt (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)))) =ₒ
      flevelT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)
        (stγ (extSt (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)))) := by
    have h1 := flevelT_parSubT_st (e := b1.lift.lift.lift.lift.lift.lift.lift.lift) ed1.hfv
    have h2 := flevelT_parSubT_st (e := B.lift.lift.lift.lift.lift.lift.lift.lift) ed1.hfv
    orw_ [h1, h2]; exact hfb_ty
  have hflb2' : Thm env Γe (flevelT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b2.lift.lift.lift.lift.lift.lift.lift.lift)
      (stγ (extSt (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))) =ₒ
      flevelT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b1.lift.lift.lift.lift.lift.lift.lift.lift)
        (stγ (extSt (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)))) := by
    have h1 := flevelT_parSubT_st (e := b2.lift.lift.lift.lift.lift.lift.lift.lift) ed1.hfv
    have h2 := flevelT_parSubT_st (e := b1.lift.lift.lift.lift.lift.lift.lift.lift) ed1.hfv
    orw_ [h1, h2]; exact osymm hfb12
  -- Helper for `krT (lamE D1' b1') st` and `krT (lamE D2' b2') st` when `flevel B' = S (S k)` (`flevel b1' = S k`)
  have hkr_lam_ge2 : Thm env Γe (lit 2 ≤ₒ flevelT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)
        (stγ (extSt (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))) →ₒ
      krT (tagT 7 4 (pair (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b1.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 3) =ₒ
        lamE (domT (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))
          (krT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b1.lift.lift.lift.lift.lift.lift.lift.lift)
            (extSt (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))) ∧ₒ
      krT (tagT 7 4 (pair (parSubT (.bvar 5) (.bvar 4) D2.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b2.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 3) =ₒ
        lamE (domT (parSubT (.bvar 5) (.bvar 4) D2.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))
          (krT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b2.lift.lift.lift.lift.lift.lift.lift.lift)
            (extSt (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))) ∧ₒ
      krT (tagT 7 5 (pair (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 3) =ₒ
        piE (domT (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))
          (krT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)
            (extSt (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)))) := by
    dsimp only [Γe] at hγe hγe2 hext hflb1' hflb2' ⊢
    ointro_c hge2; olift_c hγe; olift_c hγe2; olift_c hext; olift_c hflb1'; olift_c hflb2'
    let Γg := (fun {Γ} (_ : Thm env Γ _) => Γ) hge2
    have hpos_b1 : Thm env Γg (zero <ₒ flevelT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (stγ (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))) := by
      orw_ [← hflb1'] at hge2; exact le_of_succ_le_succ (litTy 1) (by otype) hge2
    have hpos_b2 : Thm env Γg (zero <ₒ flevelT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b2.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (stγ (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))) := by
      orw_ [hflb2']; exact hpos_b1
    have hpos_B : Thm env Γg (zero <ₒ flevelT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (stγ (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))) :=
      lt_of_lt_of_le Obj.zeroTy (litTy 2) (by otype) (lit_lt (by decide : 0 < 2)) hge2
    have hne_B1 : Thm env Γg (zero <ₒ eqzT (flevelT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (stγ (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))) (lit 1)) := by
      refine eqzT_pos_of_ne (by otype) (litTy 1) ?_
      dsimp only [Γg] at hge2 ⊢; ointro_c h1; olift_c hge2; orw_ [h1] at hge2; exact not_le_2_1 hge2
    refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
    · have h := krT_lam (by otype : Tm env Γg (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γg (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b1.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γg (.bvar 4))
      unfold lamE at h ⊢; unfold domT; orw_ [← hγe, ifzT_of_pos (hpos := hpos_b1)] at h; exact h
    · have h := krT_lam (by otype : Tm env Γg (parSubT (.bvar 6) (.bvar 5) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γg (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b2.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γg (.bvar 4))
      unfold lamE at h ⊢; unfold domT; orw_ [← hγe2, hext, ifzT_of_pos (hpos := hpos_b2)] at h; exact h
    · have h := krT_pi (by otype : Tm env Γg (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γg (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γg (.bvar 4))
      unfold piE at h ⊢; unfold domT; orw_ [← hγe, ifzT_of_pos (hpos := hpos_B), ifzT_of_pos (hpos := hne_B1)] at h; exact h
  -- Now prove `KrCasesOKFull ∧ Case4NonBasePos`
  have hnbp_res : Thm env Γe (Case4NonBasePos
      (tagT 7 4 (pair (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b1.lift.lift.lift.lift.lift.lift.lift.lift)))
      (tagT 7 4 (pair (parSubT (.bvar 5) (.bvar 4) D2.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b2.lift.lift.lift.lift.lift.lift.lift.lift)))
      (tagT 7 5 (pair (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)))
      (.bvar 3)) := by
    have hDomHyg2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) hdDom hch))
    dsimp only [Γe] at hfl_pi hkr_lam_ge2 hDomHyg hDomHyg2 hD1'sm hγe hnb_b ⊢
    unfold Case4NonBasePos
    ointro_c hf2; ointro_c hlg
    olift_c hfl_pi; olift_c hfl_pi; olift_c hkr_lam_ge2; olift_c hkr_lam_ge2
    olift_c hDomHyg; olift_c hDomHyg; olift_c hDomHyg2; olift_c hDomHyg2
    olift_c hD1'sm; olift_c hD1'sm; olift_c hγe; olift_c hγe; olift_c hnb_b; olift_c hnb_b; olift_c hf2
    orw_ [hfl_pi] at hf2
    have hk := hkr_lam_ge2.mp (by orw_ [hf2]; exact le_refl (litTy 2))
    have hk1 := Thm.conjE1 (by otype) (by otype) hk
    have hk2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
    have hkA := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
    refine Thm.conjI (by otype) (by otype) ?_ ?_
    · ointro_c _h; olift_c hk1; olift_c hk2; olift_c hDomHyg; olift_c hDomHyg2
      refine Thm.conjI (by otype) (by otype) ?_ ?_
      · orw_ [hk1]; exact isParamMotiveLamT_pos_of_lam_dom_hyg (by otype) (by otype) hDomHyg
      · orw_ [hk2]; exact isParamMotiveLamT_pos_of_lam_dom_hyg (by otype) (by otype) hDomHyg2
    · let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlg
      have hlgB : Thm env Γ2 (zero <ₒ isLargeT (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (stγ (extSt (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)))) := by
        have hp := isLargeT_pi (by otype : Tm env Γ2 (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (stγ (.bvar 5)))
        unfold piE tagT at hp; orw_ [hp, ← hγe, hf2, lit_sub 2 1, hD1'sm, ifzT_zero] at hlg
        rw [show lit 1 = S zero from rfl] at hlg; orw_ [ifzT_succ] at hlg; exact hlg
      unfold Case4NonBasePos at hnb_b
      have hhygB := Thm.conjE2 (by otype) (by otype) ((hnb_b.mp hf2).mp hlgB)
      orw_ [hkA]; unfold piE; orw_ [HygieneT_pi (by otype) (by otype), hDomHyg, hhygB, zero_add (litTy 1)]
  refine Thm.conjI (by otype) (by otype) ?_ hnbp_res
  unfold KrCasesOKFull KrCasesOK
  refine Thm.conjI (by otype) (by otype)
    (Thm.conjI (by otype) (by otype)
      (by dsimp only [Γe] at hac1 hac2 ⊢; ointro_c _hf1; olift_c hac1; olift_c hac2; exact Thm.conjI (by otype) (by otype) hac1 hac2)
    (Thm.conjI (by otype) (by otype) ?_
    (Thm.conjI (by otype) (by otype) ?_ ?_)))
    (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac1 hac2) ?_)
  · -- Case 2: `flevel (piE D1' B') = 2 ∧ isLarge (piE D1' B') = 0`
    dsimp only [Γe] at hfl_pi hD1'sm hγe hkr_lam_ge2 hokb hdDom hac1 hac2 ⊢
    ointro_c hf2; ointro_c hsm
    olift_c hfl_pi; olift_c hfl_pi; olift_c hD1'sm; olift_c hD1'sm; olift_c hγe; olift_c hγe
    olift_c hkr_lam_ge2; olift_c hkr_lam_ge2; olift_c hokb; olift_c hokb
    olift_c hdDom; olift_c hdDom; olift_c hac1; olift_c hac1; olift_c hac2; olift_c hac2; olift_c hf2
    let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hsm
    orw_ [hfl_pi] at hf2
    have hp := isLargeT_pi (by otype : Tm env Γ2 (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
      (by otype : Tm env Γ2 (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
      (by otype : Tm env Γ2 (stγ (.bvar 5)))
    unfold piE tagT at hp; orw_ [hp, ← hγe, hf2, lit_sub 2 1, hD1'sm, ifzT_zero] at hsm
    rw [show lit 1 = S zero from rfl] at hsm; orw_ [ifzT_succ] at hsm
    unfold KrCasesOKFull KrCasesOK at hokb
    have hb2 := ((Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokb))).mp hf2).mp hsm
    unfold KrCase2OK at hb2 ⊢
    have hdb_kr := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hb2)
    have hk := hkr_lam_ge2.mp (by orw_ [hf2]; exact le_refl (litTy 2))
    have hk1 := Thm.conjE1 (by otype) (by otype) hk
    have hk2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
    have hkA := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
    refine Thm.conjI (by otype) (by otype) hac1 (Thm.conjI (by otype) (by otype) hac2 ?_)
    orw_ [hk1, hk2, hkA]
    unfold lamE piE; unfold sortE at hdDom
    exact BDeriv.lamDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdDom hdb_kr
  · -- Case 3: `flevel (piE D1' B') = 3`
    dsimp only [Γe] at hfl_pi hγe hγe2 hext hflb1' hflb2' hkr_lam_ge2 hokb hleuD hdDom hDomInst hD1'ns hD1ns hDs hflD1 hD1ge1 hD1le2 henvF hnbp hfv hnsv ihb hch hdb ⊢
    ointro_c hf3
    olift_c hfl_pi; olift_c hγe; olift_c hγe2; olift_c hext; olift_c hflb1'; olift_c hflb2'
    olift_c hkr_lam_ge2; olift_c hokb; olift_c hleuD; olift_c hdDom; olift_c hDomInst
    olift_c hD1'ns; olift_c hD1ns; olift_c hDs; olift_c hflD1; olift_c hD1ge1; olift_c hD1le2
    olift_c henvF; olift_c hnbp; olift_c hfv; olift_c hnsv; olift_c ihb; olift_c hch; olift_c hdb
    let Γ3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
    orw_ [hfl_pi] at hf3
    have hflb1_2 : Thm env Γ3 (flevelT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (stγ (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))) =ₒ lit 2) := by
      orw_ [hf3] at hflb1'; exact (succ_inj (by otype) (litTy 2)).mp hflb1'
    have hflb2_2 : Thm env Γ3 (flevelT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b2.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (stγ (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))) =ₒ lit 2) := by
      orw_ [hflb2', hflb1_2]
    unfold KrCasesOKFull KrCasesOK at hokb
    have hb3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokb)))).mp hf3
    unfold KrCase3OK at hb3 ⊢
    have hvl_eq := Thm.conjE1 (by otype) (by otype) hb3
    have hvl_le1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hb3)
    have hfdB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hb3))
    have hdb_kr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hb3)))
    have hdb_rz := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hb3)))
    have hk := hkr_lam_ge2.mp (by orw_ [hf3]; exact lit_le (by decide : 2 ≤ 3))
    have hk1 := Thm.conjE1 (by otype) (by otype) hk
    have hk2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
    have hkA := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
    have hvl1 : Thm env Γ3 (krLevelT (tagT 7 4 (pair (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b1.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4) =ₒ
        krLevelT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))) := by
      have h := krLevelT_lam (by otype : Tm env Γ3 (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γ3 (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b1.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γ3 (.bvar 4))
      unfold lamE at h; orw_ [← hγe, hflb1_2, lit_sub 2 1] at h
      rw [show lit 1 = S zero from rfl] at h; orw_ [ifzT_succ] at h; exact h
    have hvl2 : Thm env Γ3 (krLevelT (tagT 7 4 (pair (parSubT (.bvar 6) (.bvar 5) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b2.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4) =ₒ
        krLevelT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b2.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))) := by
      have h := krLevelT_lam (by otype : Tm env Γ3 (parSubT (.bvar 6) (.bvar 5) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γ3 (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b2.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γ3 (.bvar 4))
      unfold lamE at h; orw_ [← hγe2, hext, hflb2_2, lit_sub 2 1] at h
      rw [show lit 1 = S zero from rfl] at h; orw_ [ifzT_succ] at h; exact h
    have hrz1 : Thm env Γ3 (rzT (tagT 7 4 (pair (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b1.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4) =ₒ
        lamE (domT (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))
          (rzT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))) := by
      have h := rzT_lam (by otype : Tm env Γ3 (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γ3 (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b1.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γ3 (.bvar 4))
      unfold lamE at h ⊢; unfold domT; orw_ [← hγe, hflb1_2, lit_sub 2 1] at h
      rw [show lit 1 = S zero from rfl] at h; orw_ [ifzT_succ] at h; exact h
    have hrz2 : Thm env Γ3 (rzT (tagT 7 4 (pair (parSubT (.bvar 6) (.bvar 5) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b2.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4) =ₒ
        lamE (domT (parSubT (.bvar 6) (.bvar 5) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))
          (rzT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b2.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))) := by
      have h := rzT_lam (by otype : Tm env Γ3 (parSubT (.bvar 6) (.bvar 5) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γ3 (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b2.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γ3 (.bvar 4))
      unfold lamE at h ⊢; unfold domT; orw_ [← hγe2, hext, hflb2_2, lit_sub 2 1] at h
      rw [show lit 1 = S zero from rfl] at h; orw_ [ifzT_succ] at h; exact h
    -- `FamDomsOK Δ (piE D1' B') st`
    have hflB_γ1 : Thm env Γ3 (flevelT B.lift.lift.lift.lift.lift.lift.lift.lift.lift
        (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 7)) (lit 1)) (.bvar 7))) =ₒ lit 3) := by
      have hed1_fv : Thm env Γ3 (∀ₒ i, flevelT (nthBvarT i (extSubT (.bvar 6)).lift (S (.bvar 5)).lift)
          (stγ (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)).lift) =ₒ
          nthLvlT i (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 7)) (lit 1)) (.bvar 7))).lift) := by
        have henv1' := TypeEnvRelFull_ext_small (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
          (by otype) (by otype) henvF hDs hD1ns hD1ge1 hD1le2 (bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) hdDom)
        have hnbp1' := EnvNonBasePos_ext_small (θ := .bvar 6) (sh := .bvar 5) (by otype) (by otype) (by otype) (by otype) (by otype)
          hD1ns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp])) hnbp
        exact (unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (Thm.conjI (by otype) (by otype) henv1' hnbp1')).hfv
      orw_ [flevelT_parSubT_st (e := B.lift.lift.lift.lift.lift.lift.lift.lift.lift) hed1_fv] at hf3
      exact hf3
    have hfd_pi : Thm env Γ3 (FamDomsOK (.bvar 8) (tagT 7 5 (pair (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4)) := by
      dsimp only [Γ3] at hleuD hdDom hD1ns hD1'ns hDs hD1ge1 hD1le2 henvF hnbp hfv hnsv ihb hflD1 hflB_γ1 ⊢
      unfold FamDomsOK DomWellTyped
      ointro_c; ointro_c; ointro_c; ointro_c hctxh'; ointro_c hlst'
      ointro_c; ointro_c hsp; ointro_c; ointro_c; ointro_c heq
      -- ctx: 0:heq, 1:B0, 2:D0, 3:hsp, 4:sp, 5:hlst', 6:hctxh', 7:st', 8:Δ', 9:m, ...
      olift_c hflB_γ1; olift_c hflB_γ1; olift_c hflB_γ1; olift_c hflB_γ1; olift_c hflB_γ1; olift_c hflB_γ1; olift_c hflB_γ1; olift_c hflB_γ1; olift_c hflB_γ1; olift_c hflB_γ1
      olift_c hleuD; olift_c hleuD; olift_c hleuD; olift_c hleuD; olift_c hleuD; olift_c hleuD; olift_c hleuD; olift_c hleuD; olift_c hleuD; olift_c hleuD
      olift_c hdDom; olift_c hdDom; olift_c hdDom; olift_c hdDom; olift_c hdDom; olift_c hdDom; olift_c hdDom; olift_c hdDom; olift_c hdDom; olift_c hdDom
      olift_c hD1ns; olift_c hD1ns; olift_c hD1ns; olift_c hD1ns; olift_c hD1ns; olift_c hD1ns; olift_c hD1ns; olift_c hD1ns; olift_c hD1ns; olift_c hD1ns
      olift_c hD1'ns; olift_c hD1'ns; olift_c hD1'ns; olift_c hD1'ns; olift_c hD1'ns; olift_c hD1'ns; olift_c hD1'ns; olift_c hD1'ns; olift_c hD1'ns; olift_c hD1'ns
      olift_c hDs; olift_c hDs; olift_c hDs; olift_c hDs; olift_c hDs; olift_c hDs; olift_c hDs; olift_c hDs; olift_c hDs; olift_c hDs
      olift_c hD1ge1; olift_c hD1ge1; olift_c hD1ge1; olift_c hD1ge1; olift_c hD1ge1; olift_c hD1ge1; olift_c hD1ge1; olift_c hD1ge1; olift_c hD1ge1; olift_c hD1ge1
      olift_c hD1le2; olift_c hD1le2; olift_c hD1le2; olift_c hD1le2; olift_c hD1le2; olift_c hD1le2; olift_c hD1le2; olift_c hD1le2; olift_c hD1le2; olift_c hD1le2
      olift_c henvF; olift_c henvF; olift_c henvF; olift_c henvF; olift_c henvF; olift_c henvF; olift_c henvF; olift_c henvF; olift_c henvF; olift_c henvF
      olift_c hnbp; olift_c hnbp; olift_c hnbp; olift_c hnbp; olift_c hnbp; olift_c hnbp; olift_c hnbp; olift_c hnbp; olift_c hnbp; olift_c hnbp
      olift_c hfv; olift_c hfv; olift_c hfv; olift_c hfv; olift_c hfv; olift_c hfv; olift_c hfv; olift_c hfv; olift_c hfv; olift_c hfv
      olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb
      olift_c hctxh'; olift_c hctxh'; olift_c hctxh'; olift_c hctxh'; olift_c hctxh'; olift_c hctxh'
      olift_c hlst'; olift_c hlst'; olift_c hlst'; olift_c hlst'; olift_c hlst'
      olift_c hsp; olift_c hsp; olift_c hsp
      let Γf := (fun {Γ} (_ : Thm env Γ _) => Γ) heq
      have hctx' := Thm.conjE1 (by otype) (by otype) hctxh'
      have hch' := Thm.conjE2 (by otype) (by otype) hctxh'
      have hpiL : Thm env Γf (liftT (.bvar 9) (tagT 7 5 (pair (parSubT (.bvar 16) (.bvar 15) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 16)) (S (.bvar 15)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) zero =ₒ
          piE (liftT (.bvar 9) (parSubT (.bvar 16) (.bvar 15) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero)
            (liftT (.bvar 9) (parSubT (extSubT (.bvar 16)) (S (.bvar 15)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (lit 1))) := by
        unfold piE; rw [show lit 1 = S zero from rfl]; exact liftT_forallE (by otype) (by otype) (by otype) Obj.zeroTy
      orw_ [hpiL] at hsp; orw_ [hpiL] at heq
      refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
      · -- `sp = 0`: head domain `D0 = liftT m D1' 0`
        ointro_c hz; olift_c heq; olift_c hleuD; olift_c hdDom; olift_c hD1ge1; olift_c hD1le2; olift_c hfv; olift_c hctx'; olift_c hlst'
        let Γz := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
        orw_ [hz, instSpineLeftT_zero] at heq
        have hDeq := (piE_inj (by otype) (by otype) (by otype) (by otype) heq).1
        have hflD' : Thm env Γz (flevelT (liftT (.bvar 10) (parSubT (.bvar 17) (.bvar 16) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (stγ (.bvar 8)) =ₒ
            flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 18)) := by
          orw_ [LiftStRel_flevel (by otype : Tm env Γz (.bvar 10)) (by otype : Tm env Γz (.bvar 15)) (by otype : Tm env Γz (.bvar 8))
            (by otype : Tm env Γz (parSubT (.bvar 17) (.bvar 16) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) hlst',
            flevelT_parSubT_st (θ := .bvar 17) (sh := .bvar 16) (γ := .bvar 18) (st := .bvar 15) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))]
        have hbdL := bweak_ctxExtRel (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hctx' (bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) hdDom)
        have hls : Thm env Γz (liftT (.bvar 10) (sortE (.bvar 13)) zero =ₒ sortE (.bvar 13)) := by
          unfold sortE tagT; exact liftT_sort (by otype) (by otype) Obj.zeroTy
        orw_ [← LiftStRel_domT (by otype : Tm env Γz (.bvar 10)) (by otype : Tm env Γz (.bvar 15)) (by otype : Tm env Γz (.bvar 8))
          (by otype : Tm env Γz (parSubT (.bvar 17) (.bvar 16) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) hlst', hls] at hbdL
        refine Thm.conjI (by otype) (by otype) (by orw_ [← hDeq, hflD']; exact hD1ge1)
          (Thm.conjI (by otype) (by otype) (by orw_ [← hDeq, hflD']; exact hD1le2) ?_)
        refine Thm.exI (by otype) (by otype : Tm env _ (.bvar 13)) ?_; onorm_c
        refine Thm.conjI (by otype) (by otype) hleuD ?_
        orw_ [← hDeq]; exact hbdL
      · -- `sp = S ...`: peel `a1` and apply `ihb` via `TypeEnvRelFull_lift` + `TypeEnvRelFull_beta_cons_raw`
        ointro_c; ointro_c hS
        olift_c hflB_γ1; olift_c hflB_γ1
        olift_c hsp; olift_c hsp; olift_c heq; olift_c heq
        olift_c hD1ns; olift_c hD1ns; olift_c hDs; olift_c hDs; olift_c hD1ge1; olift_c hD1ge1; olift_c hD1le2; olift_c hD1le2
        olift_c henvF; olift_c henvF; olift_c hnbp; olift_c hnbp; olift_c hfv; olift_c hfv; olift_c ihb; olift_c ihb
        olift_c hctx'; olift_c hctx'; olift_c hch'; olift_c hch'; olift_c hlst'; olift_c hlst'
        let Γf2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
        have hpS : Thm env Γf2 (.bvar 6 =ₒ S (pair (pair (fst (fst (.bvar 1))) (snd (fst (.bvar 1)))) (snd (.bvar 1)))) := by
          orw_ [Obj.pair_fst_snd (by otype : Tm env Γf2 (fst (.bvar 1))), Obj.pair_fst_snd (by otype : Tm env Γf2 (.bvar 1)), hS]
        orw_ [hpS] at hsp; orw_ [hpS] at heq
        have htail_both := ValidTypeSpine_tail (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hsp
        have hstep := Thm.conjE1 (by otype) (by otype) htail_both
        have hsp_tail := Thm.conjE2 (by otype) (by otype) htail_both
        unfold ValidTypeStep at hstep
        -- Unpack `ValidTypeStep` fields for `a1 = fst (fst (.bvar 1))`
        have hs1 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hstep) -- NoLargeSortT D1L = 0 ∧ ...
        have hDLns := Thm.conjE1 (by otype) (by otype) hs1
        have hs2 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hs1)) -- 1 ≤ fl D1L ∧ ...
        have hDLge1 := Thm.conjE1 (by otype) (by otype) hs2
        have hs3 := Thm.conjE2 (by otype) (by otype) hs2 -- fl D1L ≤ 2 ∧ ...
        have hDLle2 := Thm.conjE1 (by otype) (by otype) hs3
        have hs4 := Thm.conjE2 (by otype) (by otype) hs3 -- NoLargeSortT a1 = 0 ∧ ...
        have ha1ns := Thm.conjE1 (by otype) (by otype) hs4
        have hs5 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hs4) -- fl a1 = sub (fl D1L) 1 ∧ ...
        have ha1fl := Thm.conjE1 (by otype) (by otype) hs5
        have hs6 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hs5) -- AppCompatAll a1 ∧ ...
        have ha1ac := Thm.conjE1 (by otype) (by otype) hs6
        have hs7 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hs6) -- HygieneT (krT a1 st') = 0 ∧ ...
        have hs8 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hs7) -- (∃ u, ...) ∧ BDeriv ...
        have ha1bd := bdefeq_refl_left (by otype) (by otype) (by otype) (by otype)
          (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hs8))
        have hfst_pi : Thm env Γf2 (fst (div 7 (piE (liftT (.bvar 11) (parSubT (.bvar 18) (.bvar 17) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero)
            (liftT (.bvar 11) (parSubT (extSubT (.bvar 18)) (S (.bvar 17)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (lit 1)))) =ₒ
            liftT (.bvar 11) (parSubT (.bvar 18) (.bvar 17) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) :=
          fst_div7_pi (by otype) (by otype)
        have hsnd_pi : Thm env Γf2 (snd (div 7 (piE (liftT (.bvar 11) (parSubT (.bvar 18) (.bvar 17) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero)
            (liftT (.bvar 11) (parSubT (extSubT (.bvar 18)) (S (.bvar 17)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (lit 1)))) =ₒ
            liftT (.bvar 11) (parSubT (extSubT (.bvar 18)) (S (.bvar 17)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (lit 1)) :=
          snd_div7_pi (by otype) (by otype)
        orw_ [hfst_pi] at hDLns; orw_ [hfst_pi] at hDLge1; orw_ [hfst_pi] at hDLle2; orw_ [hfst_pi] at ha1fl; orw_ [hfst_pi] at ha1bd
        orw_ [hsnd_pi] at hsp_tail
        have hDLsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γf2 (stγ (.bvar 9))) hDLns
        have hDsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γf2 (.bvar 19)) hD1ns
        have hD1L_eq : Thm env Γf2 (parSubT (liftListT (.bvar 11) zero (.bvar 18)) (add (.bvar 11) (.bvar 17))
            D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift =ₒ
            liftT (.bvar 11) (parSubT (.bvar 18) (.bvar 17) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) :=
          parSubT_liftListT (by otype) (by otype) (by otype) (by otype)
        have ha1ok : Thm env Γf2 (KrCasesOKFull (.bvar 10) (fst (fst (.bvar 1))) (fst (fst (.bvar 1)))
            (parSubT (liftListT (.bvar 11) zero (.bvar 18)) (add (.bvar 11) (.bvar 17))
              D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 9)) := by
          orw_ [hD1L_eq]
          unfold KrCasesOKFull KrCasesOK
          dsimp only [Γf2] at hDLle2 hDLsm ha1ac ha1bd ⊢
          refine Thm.conjI (by otype) (by otype)
            (Thm.conjI (by otype) (by otype)
              (by ointro_c _h; olift_c ha1ac; exact Thm.conjI (by otype) (by otype) ha1ac ha1ac)
            (Thm.conjI (by otype) (by otype)
              (by ointro_c hf2; ointro_c _h; olift_c ha1ac; olift_c ha1ac; olift_c ha1bd; olift_c ha1bd; olift_c hf2
                  unfold KrCase2OK
                  refine Thm.conjI (by otype) (by otype) ha1ac (Thm.conjI (by otype) (by otype) ha1ac ?_)
                  let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf2
                  have hge2 : Thm env Γ2 (lit 2 ≤ₒ flevelT (liftT (.bvar 13) (parSubT (.bvar 20) (.bvar 19) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (stγ (.bvar 11))) := by
                    orw_ [hf2]; exact le_refl (litTy 2)
                  orw_ [domT_of_flevel_ge2 (by otype) (by otype) hge2] at ha1bd; exact ha1bd)
            (Thm.conjI (by otype) (by otype)
              (by ointro_c hf3; olift_c hDLle2; orw_ [hf3] at hDLle2; exact Thm.exfalso (not_le_3_2 hDLle2) (by otype))
              (by ointro_c _h; ointro_c hlg; olift_c hDLsm; olift_c hDLsm; orw_ [hDLsm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)))))
            (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) ha1ac ha1ac)
              (by ointro_c _h; ointro_c hlg; olift_c hDLsm; olift_c hDLsm; orw_ [hDLsm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)))
        have henvL := TypeEnvRelFull_lift (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
          hctx' hch' hlst' henvF
        have hnbpL := EnvNonBasePos_lift (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hlst' hnbp
        have ha1fl' : Thm env Γf2 (flevelT (fst (fst (.bvar 1))) (stγ (.bvar 9)) =ₒ
            sub (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 19)) (lit 1)) := by
          orw_ [ha1fl, LiftStRel_flevel (by otype : Tm env Γf2 (.bvar 11)) (by otype : Tm env Γf2 (.bvar 16)) (by otype : Tm env Γf2 (.bvar 9))
            (by otype : Tm env Γf2 (parSubT (.bvar 18) (.bvar 17) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) hlst',
            flevelT_parSubT_st (θ := .bvar 18) (sh := .bvar 17) (γ := .bvar 19) (st := .bvar 16)
              (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))]
        have henvB := TypeEnvRelFull_beta_cons_raw (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
          henvL hDs hD1ge1 (le_trans (by otype) (litTy 2) (litTy 3) hD1le2 (lit_le (by decide : 2 ≤ 3)))
          (by ointro_c hf3; olift_c hD1le2; orw_ [hf3] at hD1le2; exact Thm.exfalso (not_le_3_2 hD1le2) (by otype))
          (by dsimp only [Γf2] at hDsm ⊢; ointro_c hlg; ointro_c _h; olift_c hDsm; olift_c hDsm; olift_c hlg; orw_ [hDsm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
          (by ointro_c _h; olift_c hD1ns; exact hD1ns)
          ha1ns ha1fl' ha1ok
          (by dsimp only [Γf2] at hDsm ⊢; ointro_c hc4; olift_c hDsm
              have hpos := Thm.conjE2 (by otype) (by otype) (Case4HeadT_flevel2_isLarge_pos (by otype) (by otype : Tm env _ (.bvar 20)) hc4)
              orw_ [hDsm] at hpos; exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype))
        have hnbpB := EnvNonBasePos_beta_cons
          (by otype : Tm env Γf2 g.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (by otype : Tm env Γf2 (liftListT (.bvar 11) zero (.bvar 18))) (by otype : Tm env Γf2 (add (.bvar 11) (.bvar 17)))
          (by otype : Tm env Γf2 (.bvar 9))
          (by otype : Tm env Γf2 D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (by otype : Tm env Γf2 (fst (fst (.bvar 1)))) hnbpL
          (by dsimp only [Γf2] at hD1L_eq hDLsm ⊢; ointro_c _h; ointro_c hlg
              olift_c hD1L_eq; olift_c hD1L_eq; olift_c hDLsm; olift_c hDLsm
              orw_ [hD1L_eq, hDLsm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
        have sb2 := krSoundP_elim ihb
          (by otype : Tm env Γf2 (.bvar 10))
          (by otype : Tm env Γf2 (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 19)) (lit 1)) (.bvar 19))))
          (by otype : Tm env Γf2 (S (pair (fst (fst (.bvar 1))) (liftListT (.bvar 11) zero (.bvar 18)))))
          (by otype : Tm env Γf2 (add (.bvar 11) (.bvar 17)))
          (by otype : Tm env Γf2 (.bvar 9))
        have hokb2 := Thm.conjE1 (by otype) (by otype) (sb2.mp (Thm.conjI (by otype) (by otype) henvB hnbpB))
        -- Identify `parSubT (S (pair a1 (liftListT m 0 θ))) (add m sh) B = instT (liftT m B' 1) a1 0`
        have hBinst_eq : Thm env Γf2 (parSubT (S (pair (fst (fst (.bvar 1))) (liftListT (.bvar 11) zero (.bvar 18)))) (add (.bvar 11) (.bvar 17))
            B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift =ₒ
            instT (liftT (.bvar 11) (parSubT (extSubT (.bvar 18)) (S (.bvar 17)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (lit 1))
              (fst (fst (.bvar 1))) zero) := by
          have h1 := instT0_parSubT_ext_zero (by otype : Tm env Γf2 (fst (fst (.bvar 1))))
            (by otype : Tm env Γf2 (liftListT (.bvar 11) zero (.bvar 18))) (by otype : Tm env Γf2 (add (.bvar 11) (.bvar 17)))
            (by otype : Tm env Γf2 B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          have h2 : Thm env Γf2 (parSubT (extSubT (liftListT (.bvar 11) zero (.bvar 18))) (S (add (.bvar 11) (.bvar 17)))
              B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift =ₒ
              liftT (.bvar 11) (parSubT (extSubT (.bvar 18)) (S (.bvar 17)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (lit 1)) := by
            have hpi := parSubT_liftListT (by otype : Tm env Γf2 (.bvar 11))
              (by otype : Tm env Γf2 (.bvar 18)) (by otype : Tm env Γf2 (.bvar 17))
              (piETy Obj.zeroTy (by otype : Tm env Γf2 B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
            orw_ [parSubT_pi, parSubT_pi] at hpi
            have hlp := liftT_forallE (by otype : Tm env Γf2 (.bvar 11))
              (by otype : Tm env Γf2 (parSubT (.bvar 18) (.bvar 17) zero))
              (by otype : Tm env Γf2 (parSubT (extSubT (.bvar 18)) (S (.bvar 17)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) Obj.zeroTy
            rw [show S zero = lit 1 from rfl] at hlp
            unfold piE at hpi; orw_ [hlp] at hpi
            exact (piE_inj (by otype) (by otype) (by otype) (by otype) hpi).2
          orw_ [← h1, h2]
        -- Extract `FamDomsOK Δ' (instT (liftT m B' 1) a1 0) st'` from `hokb2` Case 3!
        have hedB := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
          (Thm.conjI (by otype) (by otype) henvB hnbpB)
        have hfl_inst3 : Thm env Γf2 (flevelT (parSubT (S (pair (fst (fst (.bvar 1))) (liftListT (.bvar 11) zero (.bvar 18)))) (add (.bvar 11) (.bvar 17))
            B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 9)) =ₒ lit 3) := by
          orw_ [flevelT_parSubT_st hedB.hfv, hflB_γ1]
        unfold KrCasesOKFull KrCasesOK at hokb2
        have hb2_3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokb2)))).mp hfl_inst3
        unfold KrCase3OK at hb2_3
        have hfd2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hb2_3))
        orw_ [hBinst_eq] at hfd2
        unfold FamDomsOK at hfd2
        have s0 := Thm.allE (Thm.allE (Thm.allE hfd2 Obj.zeroTy) (by otype : Tm env Γf2 (.bvar 10))) (by otype : Tm env Γf2 (.bvar 9))
        onorm_c at s0
        have hdw := (s0.mp (Thm.conjI (by otype) (by otype) (CtxExtRel_zero (by otype)) hch')).mp (LiftStRel_zero (by otype))
        orw_ [liftT_zero_n] at hdw
        unfold DomWellTyped at hdw
        have hsp_refl := ValidTypeSpine_refl_left (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hsp_tail
        have s1 := Thm.allE hdw (by otype : Tm env Γf2 (reflLeftSpineT (snd (.bvar 1)))); onorm_c at s1
        have s2 := Thm.allE (Thm.allE (s1.mp hsp_refl) (by otype : Tm env Γf2 (.bvar 4))) (by otype : Tm env Γf2 (.bvar 3))
        onorm_c at s2
        orw_ [instSpineLeftT_cons_pi, ← instSpineLeftT_reflLeftSpine] at heq
        exact s2.mp heq
    -- Now assemble `KrCase3OK` for `lamE D1' b1' ≡ lamE D2' b2' : piE D1' B'`
    have hbd_kr : Thm env Γ3 (BDeriv natT (.bvar 8)
        (krT (tagT 7 4 (pair (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b1.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4))
        (krT (tagT 7 4 (pair (parSubT (.bvar 6) (.bvar 5) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b2.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4))
        (instL1T (krT (tagT 7 5 (pair (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4))
          (krLevelT (tagT 7 4 (pair (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b1.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4)))) := by
      have hdi := Thm.allE hDomInst (by otype : Tm env Γ3 (krLevelT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))))
      onorm_c at hdi
      have hi_pi := instL1T_pi
        (by otype : Tm env Γ3 (domT (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))
        (by otype : Tm env Γ3 (krT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))))
        (by otype : Tm env Γ3 (krLevelT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))))
      orw_ [hk1, hk2, hkA, hvl1, hi_pi, hdi]
      unfold lamE piE; unfold sortE at hdDom
      exact BDeriv.lamDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdDom hdb_kr
    have hbd_rz : Thm env Γ3 (BDeriv natT (.bvar 8)
        (rzT (tagT 7 4 (pair (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b1.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4))
        (rzT (tagT 7 4 (pair (parSubT (.bvar 6) (.bvar 5) D2.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b2.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4))
        (rzFamTyT (tagT 7 5 (pair (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4)
          (krT (tagT 7 4 (pair (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b1.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4)))) := by
      -- Transport `hdb_rz` from `rzFamTyT B' st1 (krT b1' st1)` to `rzFamTyT B' st1 (appE (liftT 1 (lamE dom (krT b1' st1)) 0) (krT (bvarE 0) st1))`
      have hbeta_self := BDeriv_beta_dom_self (by otype) (by otype) (by otype) (by otype) (by otype)
        (bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) hdb_kr)
      have henv1_e := TypeEnvRelFull_ext_small (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        (by otype) (by otype) henvF hDs hD1ns hD1ge1 hD1le2 (bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) hdDom)
      have hnbp1_e := EnvNonBasePos_ext_small (θ := .bvar 6) (sh := .bvar 5) (by otype) (by otype) (by otype) (by otype) (by otype)
        hD1ns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp])) hnbp
      have ed1_e := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (Thm.conjI (by otype) (by otype) henv1_e hnbp1_e)
      have hlfB' : Thm env Γ3 (isLargeFamT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift) =ₒ zero) :=
        isLargeFamT_parSubT' (θ := extSubT (.bvar 6)) (sh := S (.bvar 5))
          (bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hdb ed1_e.hcs ed1_e.hfl ed1_e.hc3 hflB_γ1)
          (ed1_e.hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
      have hdb_rz_tr := BDeriv_transport_rzFamTyT (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        hlfB'
        (CtxHygieneT_cons (by otype) (by otype) hch (Thm.conjE1 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) (bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) hdDom) hch)))
        hfdB hvl_le1 (BDeriv.symm (by otype) (by otype) (by otype) (by otype) hbeta_self) hdb_rz
      have hrf_pi := rzFamTyT_pi (by otype : Tm env Γ3 (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γ3 (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γ3 (.bvar 4))
        (by otype : Tm env Γ3 (lamE (domT (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))
          (krT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b1.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (extSt (parSubT (.bvar 6) (.bvar 5) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))))
      unfold piE at hrf_pi
      orw_ [hrz1, hrz2, hk1, hrf_pi]
      unfold lamE at hdb_rz_tr ⊢; unfold sortE at hdDom
      exact BDeriv.lamDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdDom hdb_rz_tr
    refine Thm.conjI (by otype) (by otype) (by orw_ [hvl1, hvl2, hvl_eq])
      (Thm.conjI (by otype) (by otype) (by orw_ [hvl1]; exact hvl_le1)
      (Thm.conjI (by otype) (by otype) hfd_pi
      (Thm.conjI (by otype) (by otype) hbd_kr hbd_rz)))
  · -- Case 4: `flevel (piE D1' B') = 2 ∧ 0 < isLarge (piE D1' B')`
    dsimp only [Γe] at hfl_pi hD1'sm hD1'ns hγe hkr_lam_ge2 hokb hdDom hDomInst hDomInst2 ⊢
    ointro_c hf2; ointro_c hlg
    olift_c hfl_pi; olift_c hfl_pi; olift_c hD1'sm; olift_c hD1'sm; olift_c hD1'ns; olift_c hD1'ns
    olift_c hγe; olift_c hγe; olift_c hkr_lam_ge2; olift_c hkr_lam_ge2; olift_c hokb; olift_c hokb
    olift_c hdDom; olift_c hdDom; olift_c hDomInst; olift_c hDomInst; olift_c hDomInst2; olift_c hDomInst2; olift_c hf2
    let Γ4 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlg
    orw_ [hfl_pi] at hf2
    have hp := isLargeT_pi (by otype : Tm env Γ4 (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
      (by otype : Tm env Γ4 (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
      (by otype : Tm env Γ4 (stγ (.bvar 5)))
    unfold piE tagT at hp; orw_ [hp, ← hγe, hf2, lit_sub 2 1, hD1'sm, ifzT_zero] at hlg
    rw [show lit 1 = S zero from rfl] at hlg; orw_ [ifzT_succ] at hlg
    unfold KrCasesOKFull KrCasesOK at hokb
    have hb4 := ((Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokb)))).mp hf2).mp hlg
    unfold KrCase4OK at hb4 ⊢; onorm_c
    have hb4_v := Thm.conjE1 (by otype) (by otype) hb4
    have hk := hkr_lam_ge2.mp (by orw_ [hf2]; exact le_refl (litTy 2))
    have hk1 := Thm.conjE1 (by otype) (by otype) hk
    have hk2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
    have hkA := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
    have hc4_vac : ∀ (e : VExpr), Tm env Γ4 e →
        Thm env Γ4 (Case4AppCompat (.bvar 9) e (tagT 7 5 (pair (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 5)) := fun e he => by
      dsimp only [Γ4] at hD1'ns ⊢
      unfold Case4AppCompat
      ointro_c; ointro_c; ointro_c; ointro_c _h; ointro_c _h; ointro_c hcb
      olift_c hD1'ns; olift_c hD1'ns; olift_c hD1'ns; olift_c hD1'ns; olift_c hD1'ns; olift_c hD1'ns
      let Γcb := (fun {Γ} (_ : Thm env Γ _) => Γ) hcb
      orw_ [liftT_forallE] at hcb
      have hnsL : Thm env Γcb (NoLargeSortT (liftT (.bvar 5) (parSubT (.bvar 13) (.bvar 12) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) =ₒ zero) := by
        orw_ [NoLargeSortT_liftT]; exact hD1'ns
      have hnb := Case4BaseT_pi_small_false (by otype)
        (by otype : Tm env Γcb (liftT (.bvar 5) (parSubT (extSubT (.bvar 13)) (S (.bvar 12)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (S zero))) hnsL
      unfold piE at hnb; exact Thm.exfalso (hnb.mp hcb) (by otype)
    refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) (hc4_vac _ (by otype)) (hc4_vac _ (by otype)))
    ointro_c; ointro_c hlv
    olift_c hb4_v; olift_c hb4_v; olift_c hk1; olift_c hk1; olift_c hk2; olift_c hk2; olift_c hkA; olift_c hkA
    olift_c hdDom; olift_c hdDom; olift_c hDomInst; olift_c hDomInst; olift_c hDomInst2; olift_c hDomInst2
    have s := Thm.allE hb4_v (by otype : Tm env _ (.bvar 1)); onorm_c at s
    have hdb_v := s.mp hlv
    have hdi := Thm.allE hDomInst (by otype : Tm env _ (.bvar 1)); onorm_c at hdi
    have hdi2 := Thm.allE hDomInst2 (by otype : Tm env _ (.bvar 1)); onorm_c at hdi2
    orw_ [hk1, hk2, hkA, instL1T_lam, instL1T_lam, instL1T_pi, hdi, hdi2]
    unfold lamE piE; unfold sortE at hdDom
    exact BDeriv.lamDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdDom hdb_v
  · -- `Case4DomOK` for `lamE D1' b1'` and `lamE D2' b2'`
    have hDomHyg2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) hdDom hch))
    dsimp only [Γe] at hfl_pi hkr_lam_ge2 hDomHyg hDomHyg2 ⊢
    ointro_c hf2; ointro_c _h
    olift_c hfl_pi; olift_c hfl_pi; olift_c hkr_lam_ge2; olift_c hkr_lam_ge2
    olift_c hDomHyg; olift_c hDomHyg; olift_c hDomHyg2; olift_c hDomHyg2; olift_c hf2
    orw_ [hfl_pi] at hf2
    have hk := hkr_lam_ge2.mp (by orw_ [hf2]; exact le_refl (litTy 2))
    have hk1 := Thm.conjE1 (by otype) (by otype) hk
    have hk2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
    refine Thm.conjI (by otype) (by otype)
      (Case4DomOK_of_pos (by otype) (by otype) (by orw_ [hk1]; exact isParamMotiveLamT_pos_of_lam_dom_hyg (by otype) (by otype) hDomHyg))
      (Case4DomOK_of_pos (by otype) (by otype) (by orw_ [hk2]; exact isParamMotiveLamT_pos_of_lam_dom_hyg (by otype) (by otype) hDomHyg2))

theorem AppCompatAll_elim0 {f a st : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hac : Thm env Γ (AppCompatAll f)) :
    Thm env Γ (krRzT (appE f a) st =ₒ
      ifzT (flevelT f (stγ st))
        (pair (pair trueIT truePredCode) param0Code)
        (pair (pair (ifzT (sub (lit 2) (flevelT a (stγ st)))
                        (applyLargeT (krT f st) (krLevelT a st) (krT a st))
                        (appE (krT f st) (krT a st)))
                    (ifzT (sub (flevelT f (stγ st)) (lit 1)) truePredCode
                      (appE (rzT f st) (krT a st))))
              (ifzT (sub (flevelT f (stγ st)) (lit 1)) param0Code (krLevelT f st)))) := by
  unfold AppCompatAll AppCompat at hac
  have s := Thm.allE (Thm.allE (Thm.allE hac Obj.zeroTy) hst) ha; onorm_c at s
  orw_ [liftT_zero_n hf Obj.zeroTy] at s; exact s

theorem krT_app_of_AppCompatAll_small {f a st : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hac : Thm env Γ (AppCompatAll f))
    (hflf : Thm env Γ (zero <ₒ flevelT f (stγ st)))
    (hfla : Thm env Γ (flevelT a (stγ st) ≤ₒ lit 1)) :
    Thm env Γ (krT (appE f a) st =ₒ appE (krT f st) (krT a st)) := by
  have hk := krT_of_krRzT_app_norm hf ha hst (by otype) (AppCompatAll_elim0 hf ha hst hac)
  have hsub_pos : Thm env Γ (zero <ₒ sub (lit 2) (flevelT a (stγ st))) := by
    refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 1) hfla)
      (fun h1 => by onorm_c at h1 ⊢; orw_ [h1, lit_sub 2 1]; exact zero_lt_succ Obj.zeroTy)
      (fun hlt1 => by
        onorm_c at hlt1 ⊢
        have hz := le_antisymm (by otype) Obj.zeroTy (le_of_succ_le_succ (by otype) Obj.zeroTy hlt1) (zero_le (by otype))
        orw_ [hz, sub_zero (litTy 2)]; exact lit_lt (by decide : 0 < 2))
  orw_ [ifzT_of_pos (hpos := hflf), ifzT_of_pos (hpos := hsub_pos)] at hk; exact hk

private theorem krT_app_of_AppCompatAll_large {f a st : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hac : Thm env Γ (AppCompatAll f))
    (hflf : Thm env Γ (zero <ₒ flevelT f (stγ st)))
    (hfla : Thm env Γ (flevelT a (stγ st) =ₒ lit 2)) :
    Thm env Γ (krT (appE f a) st =ₒ applyLargeT (krT f st) (krLevelT a st) (krT a st)) := by
  have hk := krT_of_krRzT_app_norm hf ha hst (by otype) (AppCompatAll_elim0 hf ha hst hac)
  orw_ [ifzT_of_pos (hpos := hflf), hfla, lit_sub 2 2, ifzT_zero] at hk; exact hk

private theorem rzT_app_of_AppCompatAll_fl2 {f a st : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hac : Thm env Γ (AppCompatAll f))
    (hflf : Thm env Γ (flevelT f (stγ st) =ₒ lit 2)) :
    Thm env Γ (rzT (appE f a) st =ₒ appE (rzT f st) (krT a st)) := by
  have hr := rzT_of_krRzT_app_norm hf ha hst (by otype) (AppCompatAll_elim0 hf ha hst hac)
  orw_ [hflf, lit_sub 2 1] at hr
  rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl] at hr
  orw_ [ifzT_succ, ifzT_succ] at hr; exact hr

private theorem krLevelT_app_of_AppCompatAll_fl2 {f a st : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hac : Thm env Γ (AppCompatAll f))
    (hflf : Thm env Γ (flevelT f (stγ st) =ₒ lit 2)) :
    Thm env Γ (krLevelT (appE f a) st =ₒ krLevelT f st) := by
  have hv := krLevelT_of_krRzT_app_norm hf ha hst (by otype) (AppCompatAll_elim0 hf ha hst hac)
  orw_ [hflf, lit_sub 2 1] at hv
  rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl] at hv
  orw_ [ifzT_succ, ifzT_succ] at hv; exact hv

set_option maxHeartbeats 8000000 in
private theorem kr_rule_appDF {g D B f1 f2 a1 a2 : VExpr}
    (hg : Tm env Γ g) (hD : Tm env Γ D) (hB : Tm env Γ B)
    (hf1 : Tm env Γ f1) (hf2 : Tm env Γ f2) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2)
    (hdf : Thm env Γ (BDeriv natT g f1 f2 (tagT 7 5 (pair D B))))
    (hda : Thm env Γ (BDeriv natT g a1 a2 D))
    (ihf : Thm env Γ (krSoundP g f1 f2 (tagT 7 5 (pair D B))))
    (iha : Thm env Γ (krSoundP g a1 a2 D)) :
    Thm env Γ (krSoundP g (tagT 7 3 (pair f1 a1)) (tagT 7 3 (pair f2 a2)) (instT B a1 zero)) := by
  unfold krSoundP
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hdf; olift_c hdf; olift_c hdf; olift_c hdf; olift_c hdf; olift_c hdf
  olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda
  olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf
  olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
  have ed := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
  have sf := krSoundP_elim ihf (by otype : Tm env Γc (.bvar 5))
    (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc (.bvar 1))
  have sa := krSoundP_elim iha (by otype : Tm env Γc (.bvar 5))
    (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc (.bvar 1))
  have hresf := sf.mp henv
  have hokf := Thm.conjE1 (by otype) (by otype) hresf
  have hnbf := Thm.conjE2 (by otype) (by otype) hresf
  have hoka := Thm.conjE1 (by otype) (by otype) (sa.mp henv)
  have hps1 := parSubT_app (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc f1.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc a1.lift.lift.lift.lift.lift.lift)
  have hps2 := parSubT_app (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc f2.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc a2.lift.lift.lift.lift.lift.lift)
  have hpsA := parSubT_inst0_zero (by otype : Tm env Γc a1.lift.lift.lift.lift.lift.lift)
    (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift)
  have hpsA_inst := instT0_parSubT_ext_zero (by otype : Tm env Γc (parSubT (.bvar 3) (.bvar 2) a1.lift.lift.lift.lift.lift.lift))
    (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift)
  have hpsPi := parSubT_pi (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift)
  unfold appE at hps1 hps2; unfold piE at hpsPi
  orw_ [hps1, hps2, hpsA, ← hpsA_inst]
  have hac_app1 := AppCompatAll_of_mod_ne4 (by otype : Tm env Γc (tagT 7 3 (pair (parSubT (.bvar 3) (.bvar 2) f1.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 3) (.bvar 2) a1.lift.lift.lift.lift.lift.lift))))
    (mod7_tag_ne4 3 (by decide) (by decide) (by otype))
  have hac_app2 := AppCompatAll_of_mod_ne4 (by otype : Tm env Γc (tagT 7 3 (pair (parSubT (.bvar 3) (.bvar 2) f2.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 3) (.bvar 2) a2.lift.lift.lift.lift.lift.lift))))
    (mod7_tag_ne4 3 (by decide) (by decide) (by otype))
  have hok_ctx := CtxOkTyT_of_EnvData (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) ed
  have hok_pi := bdefeq_okTyT_nat (by otype) (by otype) (by otype) (by otype) hdf hok_ctx
  have hpi_cases := okTyT_pi_cases (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift) hok_pi
  have hfa := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 4)) hda ed.hcs ed.hfl
  have hff := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 4)) hdf ed.hcs ed.hfl
  have hDle3 := bdefeq_flevel_le3_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 4)) hda ed.hcs ed.hfl ed.hle3
  have hns_a := bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hda
  have ha1'ns := NoLargeSortT_parSubT' (Thm.conjE1 (by otype) (by otype) hns_a) ed.hnsv
  have ha1'sm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γc (stγ (.bvar 1))) ha1'ns
  have hokf_ac := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hokf)
  have hac_f1 := Thm.conjE1 (by otype) (by otype) hokf_ac
  have hac_f2 := Thm.conjE2 (by otype) (by otype) hokf_ac
  have hoka_ac := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hoka)
  have hac_a1 := Thm.conjE1 (by otype) (by otype) hoka_ac
  have hcs := ed.hcs; have hfl := ed.hfl; have hle3 := ed.hle3; have hc3 := ed.hc3
  have hc4 := ed.hc4; have hsn := ed.hsn; have hch := ed.hch; have hfv := ed.hfv; have hnsv := ed.hnsv
  have hfa12 := hfa.1; have hfa_ty := hfa.2
  have hff12 := hff.1; have hff_ty := hff.2
  dsimp only [Γc] at hdf hda hokf hnbf hoka hpsPi hac_app1 hac_app2 hpi_cases hDle3 ha1'sm hac_f1 hac_f2 hac_a1 hcs hfl hle3 hc3 hc4 hsn hch hfv hnsv hfa12 hfa_ty hff12 hff_ty ⊢
  refine Thm.disjEH (by otype) (by otype) (by otype) hpi_cases
    (fun hsubA => by
      -- Subcase A: small domain (`NoLargeSortT D = 0 ∧ okTyT B = 0`)
      onorm_c at hsubA ⊢
      olift_c hdf; olift_c hda; olift_c hokf; olift_c hnbf; olift_c hoka; olift_c hpsPi; olift_c hac_app1; olift_c hac_app2
      olift_c hDle3; olift_c ha1'sm; olift_c hac_f1; olift_c hac_f2; olift_c hac_a1
      olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn; olift_c hch; olift_c hfv; olift_c hnsv
      olift_c hfa12; olift_c hfa_ty; olift_c hff12; olift_c hff_ty
      let ΓA := (fun {Γ} (_ : Thm env Γ _) => Γ) hsubA
      have hDns := Thm.conjE1 (by otype) (by otype) hsubA
      have hD'ns := NoLargeSortT_parSubT' (θ := .bvar 4) (sh := .bvar 3) hDns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
      have hDsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env ΓA (.bvar 5)) hDns
      have hD'sm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env ΓA (stγ (.bvar 2))) hD'ns
      have hDge1 : Thm env ΓA (lit 1 ≤ₒ flevelT D.lift.lift.lift.lift.lift.lift.lift (.bvar 5)) := by
        orw_ [← hfa_ty]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
      have hDle2 : Thm env ΓA (flevelT D.lift.lift.lift.lift.lift.lift.lift (.bvar 5) ≤ₒ lit 2) := by
        dsimp only [ΓA] at hDle3 hda hcs hfl hc3 hDsm ⊢
        exact Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 3) hDle3)
          (fun hf3 => by
            onorm_c at hf3 ⊢
            olift_c hda; olift_c hcs; olift_c hfl; olift_c hc3; olift_c hDsm
            have hlf := bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hda hcs hfl hc3 hf3
            have hpos := isLargeFamT_isLargeT_pos (by otype) (by otype : Tm env _ (.bvar 6)) hlf
            orw_ [hDsm] at hpos; exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype))
          (fun hlt3 => by onorm_c at hlt3 ⊢; exact le_of_succ_le_succ (by otype) (litTy 2) hlt3)
      have hflD' : Thm env ΓA (flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ
          flevelT D.lift.lift.lift.lift.lift.lift.lift (.bvar 5)) := by
        orw_ [flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))]
      have hD'ge1 : Thm env ΓA (lit 1 ≤ₒ flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) := by
        orw_ [hflD']; exact hDge1
      have hD'le2 : Thm env ΓA (flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) ≤ₒ lit 2) := by
        orw_ [hflD']; exact hDle2
      have hfla1' : Thm env ΓA (S (flevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) =ₒ
          flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) := by
        orw_ [flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), hflD', hfa_ty]
      have hfla2' : Thm env ΓA (S (flevelT (parSubT (.bvar 4) (.bvar 3) a2.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) =ₒ
          flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) := by
        orw_ [flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), hflD', ← hfa12, hfa_ty]
      have hfla1_sub : Thm env ΓA (flevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ
          sub (flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) (lit 1)) := by
        orw_ [← hfla1', sub_one_succ]
      have hfla1_le1 : Thm env ΓA (flevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) ≤ₒ lit 1) := by
        orw_ [← hfla1'] at hD'le2; exact le_of_succ_le_succ (by otype) (litTy 1) hD'le2
      have hfla2_le1 : Thm env ΓA (flevelT (parSubT (.bvar 4) (.bvar 3) a2.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) ≤ₒ lit 1) := by
        orw_ [← hfla2'] at hD'le2; exact le_of_succ_le_succ (by otype) (litTy 1) hD'le2
      have hfla1_sub1 : Thm env ΓA (sub (flevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) (lit 1) =ₒ zero) := hfla1_le1
      have hflf1' : Thm env ΓA (S (flevelT (parSubT (.bvar 4) (.bvar 3) f1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) =ₒ
          flevelT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 2))) := by
        orw_ [flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])),
          flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), hff_ty]
      have hflf2' : Thm env ΓA (S (flevelT (parSubT (.bvar 4) (.bvar 3) f2.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) =ₒ
          flevelT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 2))) := by
        orw_ [flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])),
          flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), ← hff12, hff_ty]
      have hγe : Thm env ΓA (stγ (extSt (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) =ₒ
          S (pair (sub (flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) (lit 1)) (stγ (.bvar 2)))) := by
        unfold extSt; orw_ [stγ_pack]
      have hfl_inst : Thm env ΓA (flevelT (instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) zero) (stγ (.bvar 2)) =ₒ
          flevelT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 2))) := by
        orw_ [hpsPi, flevelT_forallE (by otype) (by otype) (by otype), flevelT_inst_zero (by otype) (by otype) (by otype), hfla1_sub]
      -- `BDeriv natT Δ (krT a1' st) (krT a2' st) (domT D' st)` and `instL1T (krT a1'/a2' st) v = krT a1'/a2' st`
      have hoka_kr := Thm.conjE1 (by otype) (by otype) hoka
      have ha_bd := BDeriv_krT_domT_small (by otype) (by otype) (by otype) (by otype) (by otype)
        hD'ge1 hD'le2 hD'sm hfla1' hfla2' hoka_kr
      have ha1_wf := instL1T_self_of_kr_small (by otype) (by otype) (by otype) (by otype)
        hch hD'ge1 hD'le2 hD'sm hfla1' (KrCasesOK_refl_left (by otype) (by otype) (by otype) (by otype) (by otype) hch
          (by dsimp only [ΓA] at hD'le2 ⊢; ointro_c hf3; olift_c hD'le2; orw_ [hf3] at hD'le2; exact Thm.exfalso (not_le_3_2 hD'le2) (by otype)) hoka_kr)
      have ha_hyg := bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) ha_bd hch
      have ha1_hyg := Thm.conjE1 (by otype) (by otype) ha_hyg
      have ha2_hyg := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ha_hyg)
      have hdom_hyg_a := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ha_hyg)
      have ha2_wf : Thm env ΓA (∀ₒ v, instL1T (krT (parSubT (.bvar 4) (.bvar 3) a2.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)).lift v =ₒ
          (krT (parSubT (.bvar 4) (.bvar 3) a2.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)).lift) := by
        dsimp only [ΓA] at ha2_hyg ⊢; ointro_c; olift_c ha2_hyg; onorm_c; exact instL1T_self_of_HygieneT (by otype) (by otype) ha2_hyg
      have hkr_Binst : Thm env ΓA (krT (instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 2) =ₒ
          instT (krT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
            (extSt (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))
            (krT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) zero) :=
        krT_inst_zero_small (by otype) (by otype) (by otype) (by otype) hfla1_sub hfla1_sub1 ha1'sm hac_a1 ha1_wf
      -- `isLargeT (instT B' a1' 0) (stγ st) = isLargeT (piE D' B') (stγ st)` when `flevel = 2`
      have hlg_eq : Thm env ΓA (flevelT (instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
            (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) zero) (stγ (.bvar 2)) =ₒ lit 2 →ₒ
          isLargeT (instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
            (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) zero) (stγ (.bvar 2)) =ₒ
          isLargeT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 2))) := by
        dsimp only [ΓA] at hpsPi hfl_inst hfla1_sub hD'sm ha1'sm ⊢
        ointro_c hf2; olift_c hpsPi; olift_c hfl_inst; olift_c hfla1_sub; olift_c hD'sm; olift_c ha1'sm
        let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf2
        have hi := isLargeT_inst_zero (by otype : Tm env Γ2 (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (parSubT (.bvar 5) (.bvar 4) a1.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (stγ (.bvar 3))) ha1'sm
        have hfB : Thm env Γ2 (flevelT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)
            (S (pair (sub (flevelT (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3))) (lit 1)) (stγ (.bvar 3)))) =ₒ lit 2) := by
          orw_ [flevelT_inst_zero (by otype) (by otype) (by otype), hfla1_sub] at hf2; exact hf2
        have hp := isLargeT_pi (by otype : Tm env Γ2 (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (stγ (.bvar 3)))
        have h1s : Thm env Γ2 (sub (lit 2) (lit 1) =ₒ S zero) := lit_sub 2 1
        unfold piE at hp
        orw_ [hpsPi, hp, hfB, h1s, hD'sm, ifzT_zero, ifzT_succ, hi, hfla1_sub]
      -- `krT (appE f1' a1') st = appE (krT f1' st) (krT a1' st)` whenever `flevel ≥ 2`
      have hkr_app_ge2 : Thm env ΓA (lit 2 ≤ₒ flevelT (instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
            (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) zero) (stγ (.bvar 2)) →ₒ
          krT (tagT 7 3 (pair (parSubT (.bvar 4) (.bvar 3) f1.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift))) (.bvar 2) =ₒ
            appE (krT (parSubT (.bvar 4) (.bvar 3) f1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) (krT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) ∧ₒ
          krT (tagT 7 3 (pair (parSubT (.bvar 4) (.bvar 3) f2.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 4) (.bvar 3) a2.lift.lift.lift.lift.lift.lift.lift))) (.bvar 2) =ₒ
            appE (krT (parSubT (.bvar 4) (.bvar 3) f2.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) (krT (parSubT (.bvar 4) (.bvar 3) a2.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) ∧ₒ
          krT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) (.bvar 2) =ₒ
            piE (domT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))
              (krT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
                (extSt (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))) := by
        dsimp only [ΓA] at hpsPi hfl_inst hflf1' hflf2' hfla1_le1 hfla2_le1 hac_f1 hac_f2 hfla1_sub ⊢
        ointro_c hge2; olift_c hpsPi; olift_c hfl_inst; olift_c hflf1'; olift_c hflf2'
        olift_c hfla1_le1; olift_c hfla2_le1; olift_c hac_f1; olift_c hac_f2; olift_c hfla1_sub
        let Γg := (fun {Γ} (_ : Thm env Γ _) => Γ) hge2
        orw_ [hfl_inst] at hge2
        have hpos_f1 : Thm env Γg (zero <ₒ flevelT (parSubT (.bvar 5) (.bvar 4) f1.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3))) := by
          orw_ [← hflf1'] at hge2; exact le_of_succ_le_succ (litTy 1) (by otype) hge2
        have hpos_f2 : Thm env Γg (zero <ₒ flevelT (parSubT (.bvar 5) (.bvar 4) f2.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3))) := by
          orw_ [← hflf2'] at hge2; exact le_of_succ_le_succ (litTy 1) (by otype) hge2
        have hfB_ge2 : Thm env Γg (lit 2 ≤ₒ flevelT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)
            (S (pair (sub (flevelT (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3))) (lit 1)) (stγ (.bvar 3))))) := by
          orw_ [hpsPi, flevelT_forallE (by otype) (by otype) (by otype)] at hge2; exact hge2
        have hpos_B := lt_of_lt_of_le Obj.zeroTy (litTy 2) (by otype) (lit_lt (by decide : 0 < 2)) hfB_ge2
        have hne_B1 : Thm env Γg (zero <ₒ eqzT (flevelT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)
            (S (pair (sub (flevelT (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3))) (lit 1)) (stγ (.bvar 3))))) (lit 1)) :=
          eqzT_pos_of_ne (by otype) (litTy 1) (by dsimp only [Γg] at hfB_ge2 ⊢; ointro_c h1; olift_c hfB_ge2; orw_ [h1] at hfB_ge2; exact not_le_2_1 hfB_ge2)
        refine Thm.conjI (by otype) (by otype)
          (krT_app_of_AppCompatAll_small (by otype) (by otype) (by otype) hac_f1 hpos_f1 hfla1_le1)
          (Thm.conjI (by otype) (by otype)
            (krT_app_of_AppCompatAll_small (by otype) (by otype) (by otype) hac_f2 hpos_f2 hfla2_le1) ?_)
        orw_ [hpsPi]
        have h := krT_pi (by otype : Tm env Γg (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γg (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γg (.bvar 3))
        unfold piE at h ⊢; unfold domT; orw_ [ifzT_of_pos (hpos := hpos_B), ifzT_of_pos (hpos := hne_B1)] at h; exact h
      -- `Case4NonBasePos` (from `mod 7 (appE ...) = 3 ≠ 4` and `HygieneT_instT_eq`)
      have hnbp_A : Thm env ΓA (Case4NonBasePos
          (tagT 7 3 (pair (parSubT (.bvar 4) (.bvar 3) f1.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift)))
          (tagT 7 3 (pair (parSubT (.bvar 4) (.bvar 3) f2.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 4) (.bvar 3) a2.lift.lift.lift.lift.lift.lift.lift)))
          (instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 2)) := by
        dsimp only [ΓA] at hkr_app_ge2 hfl_inst hlg_eq hnbf hkr_Binst ha1_hyg hdom_hyg_a ⊢
        unfold Case4NonBasePos; ointro_c hf2; ointro_c hlg
        olift_c hkr_app_ge2; olift_c hkr_app_ge2; olift_c hfl_inst; olift_c hfl_inst
        olift_c hlg_eq; olift_c hlg_eq; olift_c hnbf; olift_c hnbf
        olift_c hkr_Binst; olift_c hkr_Binst; olift_c ha1_hyg; olift_c ha1_hyg
        olift_c hdom_hyg_a; olift_c hdom_hyg_a; olift_c hf2
        have hk := hkr_app_ge2.mp (by orw_ [hf2]; exact le_refl (litTy 2))
        have hk1 := Thm.conjE1 (by otype) (by otype) hk
        have hk2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
        have hkPi := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
        refine Thm.conjI (by otype) (by otype) ?_ ?_
        · ointro_c _h; olift_c hk1; olift_c hk2
          exact Thm.conjI (by otype) (by otype)
            (by orw_ [hk1]; exact isParamMotiveLamT_pos_of_mod_ne4 (by otype) (by unfold appE; exact mod7_tag_ne4 3 (by decide) (by decide) (by otype)))
            (by orw_ [hk2]; exact isParamMotiveLamT_pos_of_mod_ne4 (by otype) (by unfold appE; exact mod7_tag_ne4 3 (by decide) (by decide) (by otype)))
        · let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlg
          have hf2_pi : Thm env Γ2 (flevelT (parSubT (.bvar 6) (.bvar 5) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 4)) =ₒ lit 2) := by
            orw_ [← hfl_inst, hf2]
          have hlg_pi : Thm env Γ2 (zero <ₒ isLargeT (parSubT (.bvar 6) (.bvar 5) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 4))) := by
            orw_ [← hlg_eq.mp hf2]; exact hlg
          unfold Case4NonBasePos at hnbf
          have hhyg_pi := Thm.conjE2 (by otype) (by otype) ((hnbf.mp hf2_pi).mp hlg_pi)
          orw_ [hkPi] at hhyg_pi; unfold piE at hhyg_pi
          orw_ [HygieneT_pi (by otype) (by otype), hdom_hyg_a, zero_add (by otype)] at hhyg_pi
          orw_ [hkr_Binst, HygieneT_instT_eq (by otype) (by otype) Obj.zeroTy ha1_hyg, hhyg_pi]
      refine Thm.conjI (by otype) (by otype) ?_ hnbp_A
      unfold KrCasesOKFull KrCasesOK
      refine Thm.conjI (by otype) (by otype)
        (Thm.conjI (by otype) (by otype)
          (by ointro_c _h; olift_c hac_app1; olift_c hac_app2; exact Thm.conjI (by otype) (by otype) hac_app1 hac_app2)
        (Thm.conjI (by otype) (by otype) ?_
        (Thm.conjI (by otype) (by otype) ?_ ?_)))
        (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac_app1 hac_app2) ?_)
      · -- Subcase A, Case 2
        dsimp only [ΓA] at hfl_inst hlg_eq hkr_app_ge2 hokf ha_bd hkr_Binst hac_app1 hac_app2 ⊢
        ointro_c hf2; ointro_c hsm
        olift_c hfl_inst; olift_c hfl_inst; olift_c hlg_eq; olift_c hlg_eq
        olift_c hkr_app_ge2; olift_c hkr_app_ge2; olift_c hokf; olift_c hokf
        olift_c ha_bd; olift_c ha_bd; olift_c hkr_Binst; olift_c hkr_Binst
        olift_c hac_app1; olift_c hac_app1; olift_c hac_app2; olift_c hac_app2; olift_c hf2
        let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hsm
        have hsm_pi : Thm env Γ2 (isLargeT (parSubT (.bvar 6) (.bvar 5) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 4)) =ₒ zero) := by
          orw_ [← hlg_eq.mp hf2]; exact hsm
        have hf2_pi : Thm env Γ2 (flevelT (parSubT (.bvar 6) (.bvar 5) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 4)) =ₒ lit 2) := by
          orw_ [← hfl_inst]; exact hf2
        unfold KrCasesOKFull KrCasesOK at hokf
        have hf2ok := ((Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokf))).mp hf2_pi).mp hsm_pi
        unfold KrCase2OK at hf2ok ⊢
        have hdf_kr := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hf2ok)
        have hk := hkr_app_ge2.mp (by orw_ [hf2]; exact le_refl (litTy 2))
        have hk1 := Thm.conjE1 (by otype) (by otype) hk
        have hk2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
        have hkPi := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
        orw_ [hkPi] at hdf_kr
        refine Thm.conjI (by otype) (by otype) hac_app1 (Thm.conjI (by otype) (by otype) hac_app2 ?_)
        orw_ [hk1, hk2, hkr_Binst]
        unfold appE; unfold piE at hdf_kr
        exact BDeriv.appDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdf_kr ha_bd
      · -- Subcase A, Case 3
        dsimp only [ΓA] at hdf hda hcs hfl hc3 hfv hnsv hch hpsPi hfl_inst hflf1' hflf2' hkr_app_ge2 hokf ha_bd hkr_Binst hac_f1 hac_f2 hac_a1 ha1_hyg ha1_wf ha1'sm hfla1_sub hfla1_sub1 hD'ns ⊢
        ointro_c hf3
        olift_c hdf; olift_c hda; olift_c hcs; olift_c hfl; olift_c hc3; olift_c hfv; olift_c hnsv; olift_c hch
        olift_c hpsPi; olift_c hfl_inst; olift_c hflf1'; olift_c hflf2'; olift_c hkr_app_ge2
        olift_c hokf; olift_c ha_bd; olift_c hkr_Binst; olift_c hac_f1; olift_c hac_f2; olift_c hac_a1
        olift_c ha1_hyg; olift_c ha1_wf; olift_c ha1'sm; olift_c hfla1_sub; olift_c hfla1_sub1; olift_c hD'ns
        let ΓA3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
        have hf3_pi : Thm env ΓA3 (flevelT (parSubT (.bvar 5) (.bvar 4) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 3)) =ₒ lit 3) := by
          orw_ [← hfl_inst]; exact hf3
        have hflf1_2 : Thm env ΓA3 (flevelT (parSubT (.bvar 5) (.bvar 4) f1.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3)) =ₒ lit 2) := by
          orw_ [hf3_pi] at hflf1'; exact (succ_inj (by otype) (litTy 2)).mp hflf1'
        have hflf2_2 : Thm env ΓA3 (flevelT (parSubT (.bvar 5) (.bvar 4) f2.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3)) =ₒ lit 2) := by
          orw_ [hf3_pi] at hflf2'; exact (succ_inj (by otype) (litTy 2)).mp hflf2'
        unfold KrCasesOKFull KrCasesOK at hokf
        have hf3ok := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokf)))).mp hf3_pi
        unfold KrCase3OK at hf3ok ⊢
        have hvl_eq := Thm.conjE1 (by otype) (by otype) hf3ok
        have hvl_le1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hf3ok)
        have hfdPi := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hf3ok))
        have hdf_kr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hf3ok)))
        have hdf_rz := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hf3ok)))
        have hk := hkr_app_ge2.mp (by orw_ [hf3]; exact lit_le (by decide : 2 ≤ 3))
        have hk1 := Thm.conjE1 (by otype) (by otype) hk
        have hk2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
        have hkPi := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
        have hrz1 := rzT_app_of_AppCompatAll_fl2 (by otype)
          (by otype : Tm env ΓA3 (parSubT (.bvar 5) (.bvar 4) a1.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype) hac_f1 hflf1_2
        have hrz2 := rzT_app_of_AppCompatAll_fl2 (by otype)
          (by otype : Tm env ΓA3 (parSubT (.bvar 5) (.bvar 4) a2.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype) hac_f2 hflf2_2
        have hvl1 := krLevelT_app_of_AppCompatAll_fl2 (by otype)
          (by otype : Tm env ΓA3 (parSubT (.bvar 5) (.bvar 4) a1.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype) hac_f1 hflf1_2
        have hvl2 := krLevelT_app_of_AppCompatAll_fl2 (by otype)
          (by otype : Tm env ΓA3 (parSubT (.bvar 5) (.bvar 4) a2.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype) hac_f2 hflf2_2
        unfold appE tagT at hrz1 hrz2 hvl1 hvl2
        have hdom_hyg := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) ha_bd hch))
        have hdom_inst := instL1T_self_of_HygieneT (by otype) (by otype : Tm env ΓA3 (krLevelT (parSubT (.bvar 5) (.bvar 4) f1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))) hdom_hyg
        have ha1_inst := Thm.allE ha1_wf (by otype : Tm env ΓA3 (krLevelT (parSubT (.bvar 5) (.bvar 4) f1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)))
        onorm_c at ha1_inst
        -- `isLargeFamT B' = 0` from `bdefeq_flevel3_isLargeFamT_nat`
        have hlf_pi : Thm env ΓA3 (isLargeFamT (parSubT (.bvar 5) (.bvar 4) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift))) =ₒ zero) := by
          have hf3_src : Thm env ΓA3 (flevelT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 6) =ₒ lit 3) := by
            orw_ [flevelT_parSubT_st (θ := .bvar 5) (sh := .bvar 4) (γ := .bvar 6) (st := .bvar 3) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hf3_pi
            exact hf3_pi
          exact isLargeFamT_parSubT' (θ := .bvar 5) (sh := .bvar 4)
            (bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hdf hcs hfl hc3 hf3_src)
            (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
        have hlf_p := isLargeFamT_pi (by otype : Tm env ΓA3 (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env ΓA3 (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift))
        unfold piE at hlf_p; orw_ [hpsPi, hlf_p] at hlf_pi
        have hlf_B' := (add_eq_zero_both' (by otype) (by otype) hlf_pi).2
        orw_ [hpsPi] at hfdPi
        have hfd_inst : Thm env ΓA3 (FamDomsOK (.bvar 7)
            (instT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)
              (parSubT (.bvar 5) (.bvar 4) a1.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 3)) :=
          FamDomsOK_inst_small (by otype) (by otype) (by otype) (by otype) (by otype)
            hch hD'ns (NoLargeSortT_parSubT' (θ := .bvar 5) (sh := .bvar 4) (Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hda)) (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp])))
            hfla1_sub hac_a1 ha1_hyg (bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) ha_bd) hfdPi
        refine Thm.conjI (by otype) (by otype) (by orw_ [hvl1, hvl2, hvl_eq])
          (Thm.conjI (by otype) (by otype) (by orw_ [hvl1]; exact hvl_le1)
          (Thm.conjI (by otype) (by otype) hfd_inst
          (Thm.conjI (by otype) (by otype) ?_ ?_)))
        · have hi_pi := instL1T_pi
            (by otype : Tm env ΓA3 (domT (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)))
            (by otype : Tm env ΓA3 (krT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)
              (extSt (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))))
            (by otype : Tm env ΓA3 (krLevelT (parSubT (.bvar 5) (.bvar 4) f1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)))
          have hi_inst := instL1T_instT
            (by otype : Tm env ΓA3 (krT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)
              (extSt (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))))
            (by otype : Tm env ΓA3 (krT (parSubT (.bvar 5) (.bvar 4) a1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)))
            Obj.zeroTy
            (by otype : Tm env ΓA3 (krLevelT (parSubT (.bvar 5) (.bvar 4) f1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)))
          orw_ [hkPi, hi_pi, hdom_inst] at hdf_kr
          orw_ [hk1, hk2, hvl1, hkr_Binst, hi_inst, ha1_inst]
          unfold appE; unfold piE at hdf_kr
          exact BDeriv.appDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdf_kr ha_bd
        · have hrf_pi := rzFamTyT_pi (by otype : Tm env ΓA3 (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
            (by otype : Tm env ΓA3 (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift))
            (by otype : Tm env ΓA3 (.bvar 3))
            (by otype : Tm env ΓA3 (krT (parSubT (.bvar 5) (.bvar 4) f1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)))
          unfold piE at hrf_pi
          orw_ [hpsPi, hrf_pi] at hdf_rz
          have hrf_inst := rzFamTyT_inst_zero_small
            (by otype : Tm env ΓA3 (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift))
            (by otype : Tm env ΓA3 (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
            (by otype : Tm env ΓA3 (parSubT (.bvar 5) (.bvar 4) a1.lift.lift.lift.lift.lift.lift.lift.lift))
            (by otype : Tm env ΓA3 (.bvar 3))
            (by otype : Tm env ΓA3 (appE (liftT (lit 1) (krT (parSubT (.bvar 5) (.bvar 4) f1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)) zero)
              (bvarE zero)))
            hlf_B' hfla1_sub hfla1_sub1 ha1'sm hac_a1 (ha1_wf.cast (by simp only [VExpr_lift_nr, obj_simp]))
          have hK_inst : Thm env ΓA3 (instT (appE (liftT (lit 1) (krT (parSubT (.bvar 5) (.bvar 4) f1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)) zero)
              (bvarE zero))
              (krT (parSubT (.bvar 5) (.bvar 4) a1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)) zero =ₒ
              appE (krT (parSubT (.bvar 5) (.bvar 4) f1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))
                (krT (parSubT (.bvar 5) (.bvar 4) a1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))) := by
            unfold appE bvarE tagT
            orw_ [instT_app (by otype) (by otype) (by otype) Obj.zeroTy, instT_liftT_self (by otype) (by otype) Obj.zeroTy, add_zero, instT_bvar_eq, liftT_zero_n]
          orw_ [hK_inst] at hrf_inst
          orw_ [hrz1, hrz2, hk1, hrf_inst]
          unfold appE
          exact BDeriv.appDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdf_rz ha_bd
      · -- Subcase A, Case 4
        dsimp only [ΓA] at hfl_inst hlg_eq hkr_app_ge2 hokf ha_bd hkr_Binst ha1_wf ha2_wf hch hflf1' hflf2' ⊢
        ointro_c hf2; ointro_c hlg
        olift_c hfl_inst; olift_c hfl_inst; olift_c hlg_eq; olift_c hlg_eq
        olift_c hkr_app_ge2; olift_c hkr_app_ge2; olift_c hokf; olift_c hokf
        olift_c ha_bd; olift_c ha_bd; olift_c hkr_Binst; olift_c hkr_Binst
        olift_c ha1_wf; olift_c ha1_wf; olift_c ha2_wf; olift_c ha2_wf
        olift_c hch; olift_c hch; olift_c hflf1'; olift_c hflf1'; olift_c hflf2'; olift_c hflf2'; olift_c hf2
        let Γ4 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlg
        have hlg_pi : Thm env Γ4 (zero <ₒ isLargeT (parSubT (.bvar 6) (.bvar 5) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 4))) := by
          orw_ [← hlg_eq.mp hf2]; exact hlg
        have hf2_pi : Thm env Γ4 (flevelT (parSubT (.bvar 6) (.bvar 5) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 4)) =ₒ lit 2) := by
          orw_ [← hfl_inst]; exact hf2
        unfold KrCasesOKFull KrCasesOK at hokf
        have hf4ok := ((Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokf)))).mp hf2_pi).mp hlg_pi
        unfold KrCase4OK at hf4ok ⊢; onorm_c
        have hf4_v := Thm.conjE1 (by otype) (by otype) hf4ok
        have hk := hkr_app_ge2.mp (by orw_ [hf2]; exact le_refl (litTy 2))
        have hk1 := Thm.conjE1 (by otype) (by otype) hk
        have hk2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
        have hkPi := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
        have hdom_hyg := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) ha_bd hch))
        have hpoly : Thm env Γ4 (∀ₒ v, le1T v =ₒ zero →ₒ
            BDeriv natT (.bvar 9)
              (instL1T (krT (tagT 7 3 (pair (parSubT (.bvar 7) (.bvar 6) f1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 7) (.bvar 6) a1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 5)) v)
              (instL1T (krT (tagT 7 3 (pair (parSubT (.bvar 7) (.bvar 6) f2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 7) (.bvar 6) a2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 5)) v)
              (instL1T (krT (instT (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 7) (.bvar 6) a1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 5)) v)) := by
          dsimp only [Γ4] at hf4_v hk1 hk2 hkPi ha_bd hkr_Binst ha1_wf ha2_wf hdom_hyg ⊢
          ointro_c; ointro_c hlv
          olift_c hf4_v; olift_c hf4_v; olift_c hk1; olift_c hk1; olift_c hk2; olift_c hk2
          olift_c hkPi; olift_c hkPi; olift_c ha_bd; olift_c ha_bd; olift_c hkr_Binst; olift_c hkr_Binst
          olift_c ha1_wf; olift_c ha1_wf; olift_c ha2_wf; olift_c ha2_wf; olift_c hdom_hyg; olift_c hdom_hyg
          have s := Thm.allE hf4_v (by otype : Tm env _ (.bvar 1)); onorm_c at s
          have hdf_v := s.mp hlv
          have hdi := instL1T_self_of_HygieneT (by otype) (by otype : Tm env _ (.bvar 1)) hdom_hyg
          have ha1i := Thm.allE ha1_wf (by otype : Tm env _ (.bvar 1)); onorm_c at ha1i
          have ha2i := Thm.allE ha2_wf (by otype : Tm env _ (.bvar 1)); onorm_c at ha2i
          orw_ [hkPi, instL1T_pi, hdi] at hdf_v
          orw_ [hk1, hk2, hkr_Binst, instL1T_app, instL1T_app, instL1T_instT, ha1i, ha2i]
          unfold appE; unfold piE at hdf_v
          exact BDeriv.appDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdf_v ha_bd
        have hfl_app1 : Thm env Γ4 (flevelT (tagT 7 3 (pair (parSubT (.bvar 6) (.bvar 5) f1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 6) (.bvar 5) a1.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 4)) =ₒ lit 1) := by
          orw_ [flevelT_app (by otype) (by otype) (by otype)]
          orw_ [hf2_pi] at hflf1'; exact (succ_inj (by otype) (litTy 1)).mp hflf1'
        have hfl_app2 : Thm env Γ4 (flevelT (tagT 7 3 (pair (parSubT (.bvar 6) (.bvar 5) f2.lift.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 6) (.bvar 5) a2.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 4)) =ₒ lit 1) := by
          orw_ [flevelT_app (by otype) (by otype) (by otype)]
          orw_ [hf2_pi] at hflf2'; exact (succ_inj (by otype) (litTy 1)).mp hflf2'
        have hc4a1 := Case4AppCompat_of_ne4 (by otype : Tm env Γ4 (.bvar 8))
          (by otype : Tm env Γ4 (tagT 7 3 (pair (parSubT (.bvar 6) (.bvar 5) f1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 6) (.bvar 5) a1.lift.lift.lift.lift.lift.lift.lift.lift.lift))))
          (by otype : Tm env Γ4 (instT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 6) (.bvar 5) a1.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero))
          (by otype : Tm env Γ4 (.bvar 4))
          (mod7_tag_ne4 3 (by decide) (by decide) (by otype))
          (by orw_ [hk1]; exact isParamMotiveLamT_pos_of_mod_ne4 (by otype) (by unfold appE; exact mod7_tag_ne4 3 (by decide) (by decide) (by otype)))
          hfl_app1
          (by dsimp only [Γ4] at hpoly ⊢; ointro_c; ointro_c hlv; olift_c hpoly; olift_c hpoly
              have s := Thm.allE hpoly (by otype : Tm env _ (.bvar 1)); onorm_c at s
              exact bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) (s.mp hlv))
        have hc4a2 := Case4AppCompat_of_ne4 (by otype : Tm env Γ4 (.bvar 8))
          (by otype : Tm env Γ4 (tagT 7 3 (pair (parSubT (.bvar 6) (.bvar 5) f2.lift.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 6) (.bvar 5) a2.lift.lift.lift.lift.lift.lift.lift.lift.lift))))
          (by otype : Tm env Γ4 (instT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 6) (.bvar 5) a1.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero))
          (by otype : Tm env Γ4 (.bvar 4))
          (mod7_tag_ne4 3 (by decide) (by decide) (by otype))
          (by orw_ [hk2]; exact isParamMotiveLamT_pos_of_mod_ne4 (by otype) (by unfold appE; exact mod7_tag_ne4 3 (by decide) (by decide) (by otype)))
          hfl_app2
          (by dsimp only [Γ4] at hpoly ⊢; ointro_c; ointro_c hlv; olift_c hpoly; olift_c hpoly
              have s := Thm.allE hpoly (by otype : Tm env _ (.bvar 1)); onorm_c at s
              exact bdefeq_refl_right (by otype) (by otype) (by otype) (by otype) (s.mp hlv))
        exact Thm.conjI (by otype) (by otype) hpoly (Thm.conjI (by otype) (by otype) hc4a1 hc4a2)
      · -- Subcase A, `Case4DomOK`
        dsimp only [ΓA] at hkr_app_ge2 ⊢
        ointro_c hf2; ointro_c _h; olift_c hkr_app_ge2; olift_c hkr_app_ge2; olift_c hf2
        have hk := hkr_app_ge2.mp (by orw_ [hf2]; exact le_refl (litTy 2))
        have hk1 := Thm.conjE1 (by otype) (by otype) hk
        have hk2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)
        exact Thm.conjI (by otype) (by otype)
          (Case4DomOK_of_pos (by otype) (by otype) (by orw_ [hk1]; exact isParamMotiveLamT_pos_of_mod_ne4 (by otype) (by unfold appE; exact mod7_tag_ne4 3 (by decide) (by decide) (by otype))))
          (Case4DomOK_of_pos (by otype) (by otype) (by orw_ [hk2]; exact isParamMotiveLamT_pos_of_mod_ne4 (by otype) (by unfold appE; exact mod7_tag_ne4 3 (by decide) (by decide) (by otype)))))
    (fun hsubB => by
      -- Subcase B: large domain (`isLargeFamT D = 0 ∧ NoLargeSortT B = 0`) → `Case4BaseT (piE D B) = 0`, result is Case 2!
      onorm_c at hsubB ⊢
      olift_c hdf; olift_c hda; olift_c hokf; olift_c hoka; olift_c hpsPi; olift_c hac_app1; olift_c hac_app2
      olift_c hac_a1; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn
      olift_c hfv; olift_c hnsv; olift_c hfa12; olift_c hfa_ty; olift_c hff_ty
      let ΓB := (fun {Γ} (_ : Thm env Γ _) => Γ) hsubB
      have hDlf := Thm.conjE1 (by otype) (by otype) hsubB
      have hBns := Thm.conjE2 (by otype) (by otype) hsubB
      have hDlg := isLargeFamT_isLargeT_pos (by otype) (by otype : Tm env ΓB (.bvar 5)) hDlf
      have hDfl3 := isLargeFamT_flevel_three (by otype) (by otype : Tm env ΓB (.bvar 5)) hDlf
      have hpi_le3 := bdefeq_flevel_le3_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env ΓB (.bvar 5)) hdf hcs hfl hle3
      have hpi_ge1 : Thm env ΓB (lit 1 ≤ₒ flevelT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift)) (.bvar 5)) := by
        orw_ [← hff_ty]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
      have hpi_fl2 : Thm env ΓB (flevelT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift)) (.bvar 5) =ₒ lit 2) := by
        dsimp only [ΓB] at hpi_le3 hdf hcs hfl hle3 hc3 hc4 hsn hpi_ge1 hDlg ⊢
        exact Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 3) hpi_le3)
          (fun hf3 => by
            onorm_c at hf3 ⊢
            olift_c hdf; olift_c hcs; olift_c hfl; olift_c hc3; olift_c hDlg
            let Γ3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
            have hlf := bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hdf hcs hfl hc3 hf3
            have hlf_p := isLargeFamT_pi (by otype : Tm env Γ3 D.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γ3 B.lift.lift.lift.lift.lift.lift.lift.lift)
            unfold piE at hlf_p; orw_ [hlf_p] at hlf
            have hDsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γ3 (.bvar 6)) (add_eq_zero_both' (by otype) (by otype) hlf).1
            orw_ [hDsm] at hDlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hDlg) (by otype))
          (fun hlt3 => by
            onorm_c at hlt3 ⊢
            olift_c hdf; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn; olift_c hpi_ge1; olift_c hDlg
            exact Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 2) (le_of_succ_le_succ (by otype) (litTy 2) hlt3))
              (fun hf2 => hf2)
              (fun hlt2 => by
                onorm_c at hlt2 ⊢
                olift_c hdf; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn; olift_c hpi_ge1; olift_c hDlg
                let Γlt2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlt2
                have hf1 := le_antisymm (by otype) (litTy 1) (le_of_succ_le_succ (by otype) (litTy 1) hlt2) hpi_ge1
                have hsm_pi := isLargeT_zero_of_flevel_le1
                  (by otype : Tm env Γlt2 (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
                  (by otype : Tm env Γlt2 (.bvar 7)) (by orw_ [hf1, lit_sub 1 1])
                have hns_pi := bdefeq_small_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hdf hcs hfl hle3 hc3 hc4 hsn hsm_pi
                have hns_p := NoLargeSortT_pi (by otype : Tm env Γlt2 D.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                  (by otype : Tm env Γlt2 B.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                unfold piE at hns_p; orw_ [hns_p] at hns_pi
                have hDsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γlt2 (.bvar 7)) (add_eq_zero_both' (by otype) (by otype) hns_pi).1
                orw_ [hDsm] at hDlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hDlg) (by otype)))
      have hpi_lg : Thm env ΓB (zero <ₒ isLargeT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift)) (.bvar 5)) := by
        orw_ [flevelT_forallE] at hpi_fl2
        have hlg_p := isLargeT_pi (by otype : Tm env ΓB D.lift.lift.lift.lift.lift.lift.lift)
          (by otype : Tm env ΓB B.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env ΓB (.bvar 5))
        unfold piE at hlg_p; orw_ [hlg_p, hpi_fl2, lit_sub 2 1]
        rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_of_pos (hpos := hDlg)]; exact zero_lt_succ Obj.zeroTy
      have hc4h := bdefeq_Case4HeadT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hdf hcs hfl hc4 hpi_lg hpi_fl2
      have hcb : Thm env ΓB (Case4BaseT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift)) =ₒ zero) := by
        dsimp only [ΓB] at hc4h hDlg ⊢
        exact Thm.disjEH (by otype) (by otype) (by otype) (Case4HeadT_pi_cases (by otype) (by otype) hc4h)
          (fun hb => hb)
          (fun hstep => by
            onorm_c at hstep ⊢; olift_c hDlg
            have hDsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env _ (.bvar 6)) (Thm.conjE1 (by otype) (by otype) hstep)
            orw_ [hDsm] at hDlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hDlg) (by otype))
      -- `piE D B` is closed under `parSubT`!
      have hpi_cl := Case4BaseT_closed_parSubT (by otype) (by otype : Tm env ΓB (.bvar 4)) (by otype : Tm env ΓB (.bvar 3)) hcb
      have hD_cl : Thm env ΓB (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift =ₒ D.lift.lift.lift.lift.lift.lift.lift) := by
        orw_ [hpsPi] at hpi_cl; exact (piE_inj (by otype) (by otype) (by otype) (by otype) hpi_cl).1
      have hB_cl : Thm env ΓB (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift =ₒ B.lift.lift.lift.lift.lift.lift.lift) := by
        orw_ [hpsPi] at hpi_cl; exact (piE_inj (by otype) (by otype) (by otype) (by otype) hpi_cl).2
      have hpi_fl2' : Thm env ΓB (flevelT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 2)) =ₒ lit 2) := by
        orw_ [flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), hpi_fl2]
      have hpi_lg' : Thm env ΓB (zero <ₒ isLargeT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 2))) := by
        orw_ [hpi_cl]
        exact Thm.conjE2 (by otype) (by otype) (Case4BaseT_flevel2_isLarge_pos (by otype) (by otype : Tm env ΓB (stγ (.bvar 2))) hcb)
      -- Unpack `Case4BaseT_elim` for `D = motiveTyT u`, `levT u = 2`, `krT D st = motiveTyT param0Code`
      obtain ⟨_, hu2, hcb_disj⟩ := Case4BaseT_elim (by otype) hcb
      have hD_mot : Thm env ΓB (D.lift.lift.lift.lift.lift.lift.lift =ₒ
          motiveTyT (div 7 (snd (div 7 (fst (div 7 (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift)))))))) := by
        have h1 := Case4BaseT_fst_div7 (by otype : Tm env ΓB (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) hcb
        have hfpi := fst_div7_pi (by otype : Tm env ΓB D.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env ΓB B.lift.lift.lift.lift.lift.lift.lift)
        unfold piE at hfpi; exact otrans (osymm hfpi) h1
      -- Extract `hoka` Case 3 (`flevel D' = 3`): `krLevelT a1' st = krLevelT a2' st`, `le1T v = 0`, `BDeriv natT Δ (krT a1' st) (krT a2' st) (motiveTyT v)`
      have hflD'3 : Thm env ΓB (flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ lit 3) := by
        orw_ [flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), hDfl3]
      have hfla1_2 : Thm env ΓB (flevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ lit 2) := by
        orw_ [flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))]
        orw_ [hDfl3] at hfa_ty; exact (succ_inj (by otype) (litTy 2)).mp hfa_ty
      have hfla2_2 : Thm env ΓB (flevelT (parSubT (.bvar 4) (.bvar 3) a2.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ lit 2) := by
        orw_ [flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), ← hfa12]
        orw_ [hDfl3] at hfa_ty; exact (succ_inj (by otype) (litTy 2)).mp hfa_ty
      unfold KrCasesOKFull KrCasesOK at hoka
      have ha3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hoka)))).mp hflD'3
      unfold KrCase3OK at ha3
      have hva_eq := Thm.conjE1 (by otype) (by otype) ha3
      have hva_le1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ha3)
      have hda_kr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ha3)))
      have hkrD_mot : Thm env ΓB (instL1T (krT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))
          (krLevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) =ₒ
          motiveTyT (krLevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))) := by
        orw_ [hD_cl, hD_mot, krT_motiveTyT_u2 (by otype) (by otype : Tm env ΓB (.bvar 2)) hu2, instL1T_motiveTyT_param0]
      orw_ [hkrD_mot] at hda_kr
      -- Extract `hokf` Case 4
      unfold KrCasesOKFull KrCasesOK at hokf
      have hf4 := ((Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokf)))).mp hpi_fl2').mp hpi_lg'
      unfold KrCase4OK at hf4
      have hf4_v := Thm.conjE1 (by otype) (by otype) hf4
      have hc4a1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hf4)
      have hc4a2 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hf4)
      -- Instantiate `hf4_v` at `v = krLevelT a1' st`
      have sfv := Thm.allE hf4_v (by otype : Tm env ΓB (krLevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))
      onorm_c at sfv
      have hdf_v := sfv.mp hva_le1
      orw_ [hpi_cl] at hdf_v
      -- Instantiate `hc4a1` at `m = 0, P = a1'` and `hc4a2` at `m = 0, P = a2'`
      unfold Case4AppCompat at hc4a1 hc4a2
      have sc1 := Thm.allE (Thm.allE (Thm.allE hc4a1 Obj.zeroTy) (by otype : Tm env ΓB (.bvar 6))) (by otype : Tm env ΓB (.bvar 2))
      onorm_c at sc1
      have hcbL0 : Thm env ΓB (Case4BaseT (liftT zero (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) zero) =ₒ zero) := by
        orw_ [liftT_zero_n (by otype) Obj.zeroTy, hpi_cl]; exact hcb
      have sc1p := Thm.allE (Thm.conjE2 (by otype) (by otype) (((sc1.mp (CtxExtRel_zero (by otype))).mp (LiftStRel_zero (by otype))).mp hcbL0))
        (by otype : Tm env ΓB (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift))
      onorm_c at sc1p
      have hbd_f1a1 := ((sc1p.mp hfla1_2).mp hva_le1).mp (bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) hda_kr)
      orw_ [liftT_zero_n, liftT_zero_n, hpi_cl] at hbd_f1a1
      have sc2 := Thm.allE (Thm.allE (Thm.allE hc4a2 Obj.zeroTy) (by otype : Tm env ΓB (.bvar 6))) (by otype : Tm env ΓB (.bvar 2))
      onorm_c at sc2
      have sc2p := Thm.allE (Thm.conjE2 (by otype) (by otype) (((sc2.mp (CtxExtRel_zero (by otype))).mp (LiftStRel_zero (by otype))).mp hcbL0))
        (by otype : Tm env ΓB (parSubT (.bvar 4) (.bvar 3) a2.lift.lift.lift.lift.lift.lift.lift))
      onorm_c at sc2p
      have hbd_f2a2 := ((sc2p.mp hfla2_2).mp (by orw_ [← hva_eq]; exact hva_le1)).mp
        (by orw_ [← hva_eq]; exact bdefeq_refl_right (by otype) (by otype) (by otype) (by otype) hda_kr)
      orw_ [liftT_zero_n, liftT_zero_n, hpi_cl, ← hva_eq] at hbd_f2a2
      -- Transport `hbd_f2a2` from `a2'`-instantiated body type to `a1'`-instantiated body type via `BDeriv_Case4BaseT_body_congr`
      have hcongr_ex := BDeriv_Case4BaseT_body_congr (by otype) (by otype) (by otype : Tm env ΓB (.bvar 2)) (by otype) (by otype) (by otype)
        hcb hva_le1 (BDeriv.symm (by otype) (by otype) (by otype) (by otype) hda_kr)
      have hbd_f2a2' : Thm env ΓB (BDeriv natT (.bvar 6)
          (krT (appE (parSubT (.bvar 4) (.bvar 3) f2.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 4) (.bvar 3) a2.lift.lift.lift.lift.lift.lift.lift)) (.bvar 2))
          (appE (instL1T (krT (parSubT (.bvar 4) (.bvar 3) f2.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) (krLevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))
            (krT (parSubT (.bvar 4) (.bvar 3) a2.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))
          (instT (snd (div 7 (instL1T (krT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift)) (.bvar 2))
            (krLevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))))
            (krT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) zero)) := by
        dsimp only [ΓB] at hbd_f2a2 hcongr_ex ⊢
        refine Thm.exE (by otype) hcongr_ex ?_; onorm_c
        ointro_c hteq; olift_c hbd_f2a2; olift_c hbd_f2a2
        unfold sortE at hteq
        exact BDeriv.defeqDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hteq hbd_f2a2
      -- Connect `appE (instL1T (krT f1' st) v) (krT a1' st) ≡ appE (instL1T (krT f2' st) v) (krT a2' st)` via `BDeriv.appDF`
      have hkrPi_decomp : Thm env ΓB (instL1T (krT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift)) (.bvar 2))
          (krLevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) =ₒ
          piE (motiveTyT (krLevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))
            (snd (div 7 (instL1T (krT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift)) (.bvar 2))
              (krLevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))))) := by
        dsimp only [ΓB] at hcb_disj hu2 ⊢
        refine Thm.disjEH (by otype) (by otype) (by otype) hcb_disj
          (fun hr => by
            onorm_c at hr ⊢; olift_c hu2; orw_ [hr, krT_recTyT_u2 (by otype) (by otype : Tm env _ (.bvar 3)) hu2, instL1T_recTyT_param0]
            unfold recTyT piE; orw_ [snd_div7_tag5])
          (fun hrest => by
            onorm_c at hrest ⊢; olift_c hu2
            exact Thm.disjEH (by otype) (by otype) (by otype) hrest
              (fun hiz => by
                onorm_c at hiz ⊢; olift_c hu2; orw_ [hiz, krT_iotaZeroTyT_u2 (by otype) (by otype : Tm env _ (.bvar 4)) hu2, instL1T_iotaZeroTyT_param0]
                unfold iotaZeroTyT piE; orw_ [snd_div7_tag5])
              (fun his => by
                onorm_c at his ⊢; olift_c hu2; orw_ [his, krT_iotaSuccTyT_u2 (by otype) (by otype : Tm env _ (.bvar 4)) hu2, instL1T_iotaSuccTyT_param0]
                unfold iotaSuccTyT piE; orw_ [snd_div7_tag5]))
      orw_ [hkrPi_decomp] at hdf_v
      unfold piE at hdf_v
      have hmid := BDeriv.appDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdf_v hda_kr
      have hchain := BDeriv.trans (by otype) (by otype) (by otype) (by otype) (by otype)
        (BDeriv.trans (by otype) (by otype) (by otype) (by otype) (by otype) hbd_f1a1 hmid)
        (BDeriv.symm (by otype) (by otype) (by otype) (by otype) hbd_f2a2')
      -- Finally identify the instantiated body via `krT_inst_Case4BaseT_body`!
      have hbody := krT_inst_Case4BaseT_body (by otype) (by otype) (by otype) hcb hfla1_2 hac_a1
      dsimp only at hbody
      have hsnd_pi : Thm env ΓB (snd (div 7 (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) =ₒ
          B.lift.lift.lift.lift.lift.lift.lift) := by
        have h := snd_div7_pi (by otype : Tm env ΓB D.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env ΓB B.lift.lift.lift.lift.lift.lift.lift)
        unfold piE at h; exact h
      orw_ [hsnd_pi] at hbody
      have hfl_res := Thm.conjE1 (by otype) (by otype) hbody
      have hsm_res := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hbody)
      have hkr_res := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hbody))
      orw_ [← hB_cl] at hfl_res; orw_ [← hB_cl] at hsm_res
      orw_ [← hkr_res, ← hB_cl] at hchain
      refine Thm.conjI (by otype) (by otype) ?_
        (by exact Case4NonBasePos_of_small (by otype) (by otype) (by otype) (by otype) hsm_res)
      unfold KrCasesOKFull KrCasesOK
      dsimp only [ΓB] at hfl_res hsm_res hchain hac_app1 hac_app2 ⊢
      refine Thm.conjI (by otype) (by otype)
        (Thm.conjI (by otype) (by otype) (by ointro_c hf1; olift_c hfl_res; orw_ [hfl_res] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype))
        (Thm.conjI (by otype) (by otype)
          (by ointro_c _h; ointro_c _h; olift_c hac_app1; olift_c hac_app1; olift_c hac_app2; olift_c hac_app2; olift_c hchain; olift_c hchain
              unfold KrCase2OK
              exact Thm.conjI (by otype) (by otype) hac_app1 (Thm.conjI (by otype) (by otype) hac_app2 hchain))
        (Thm.conjI (by otype) (by otype) (by ointro_c hf3; olift_c hfl_res; orw_ [hfl_res] at hf3; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 3)).mp hf3) (by otype))
          (by ointro_c _h; ointro_c hlg; olift_c hsm_res; olift_c hsm_res; orw_ [hsm_res] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)))))
        (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac_app1 hac_app2)
          (by ointro_c _h; ointro_c hlg; olift_c hsm_res; olift_c hsm_res; orw_ [hsm_res] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))))

set_option maxHeartbeats 8000000 in
private theorem kr_rule_beta {g D b B a : VExpr}
    (hg : Tm env Γ g) (hD : Tm env Γ D) (hb : Tm env Γ b) (hB : Tm env Γ B) (ha : Tm env Γ a)
    (hdb : Thm env Γ (BDeriv natT (S (pair D g)) b b B))
    (hda : Thm env Γ (BDeriv natT g a a D))
    (ihb : Thm env Γ (krSoundP (S (pair D g)) b b B))
    (iha : Thm env Γ (krSoundP g a a D)) :
    Thm env Γ (krSoundP g (tagT 7 3 (pair (tagT 7 4 (pair D b)) a)) (instT b a zero) (instT B a zero)) := by
  unfold krSoundP
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hdb; olift_c hdb; olift_c hdb; olift_c hdb; olift_c hdb; olift_c hdb
  olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda
  olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb
  olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
  have ed := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
  have sa := krSoundP_elim iha (by otype : Tm env Γc (.bvar 5))
    (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc (.bvar 1))
  have hresa := sa.mp henv
  have hoka := Thm.conjE1 (by otype) (by otype) hresa
  have hnbpa := Thm.conjE2 (by otype) (by otype) hresa
  -- Rewrite parSubT on LHS, RHS, Type
  have hps1 : Thm env Γc (parSubT (.bvar 3) (.bvar 2) (tagT 7 3 (pair (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift b.lift.lift.lift.lift.lift.lift)) a.lift.lift.lift.lift.lift.lift)) =ₒ
      tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 3) (.bvar 2) D.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 3)) (S (.bvar 2)) b.lift.lift.lift.lift.lift.lift)))
        (parSubT (.bvar 3) (.bvar 2) a.lift.lift.lift.lift.lift.lift))) := by
    have h1 := parSubT_app (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
      (by otype : Tm env Γc (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift b.lift.lift.lift.lift.lift.lift))) (by otype : Tm env Γc a.lift.lift.lift.lift.lift.lift)
    have h2 := parSubT_lam (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
      (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc b.lift.lift.lift.lift.lift.lift)
    unfold appE at h1; unfold lamE at h2; orw_ [h1, h2]
  have hps2 := parSubT_inst0_zero (by otype : Tm env Γc a.lift.lift.lift.lift.lift.lift)
    (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc b.lift.lift.lift.lift.lift.lift)
  have hpsA := parSubT_inst0_zero (by otype : Tm env Γc a.lift.lift.lift.lift.lift.lift)
    (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift)
  have hb_inst_eq := instT0_parSubT_ext_zero (by otype : Tm env Γc (parSubT (.bvar 3) (.bvar 2) a.lift.lift.lift.lift.lift.lift))
    (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc b.lift.lift.lift.lift.lift.lift)
  have hB_inst_eq := instT0_parSubT_ext_zero (by otype : Tm env Γc (parSubT (.bvar 3) (.bvar 2) a.lift.lift.lift.lift.lift.lift))
    (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift)
  orw_ [hps1, hps2, hpsA, ← hb_inst_eq, ← hB_inst_eq]
  -- Extract source metadata for `a : D`
  have hDs := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hda ed.hcs))
  have hfa := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 4)) hda ed.hcs ed.hfl
  have hfa_ty := hfa.2
  have hDge1 : Thm env Γc (lit 1 ≤ₒ flevelT D.lift.lift.lift.lift.lift.lift (.bvar 4)) := by
    orw_ [← hfa_ty]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
  have hDle3 := bdefeq_flevel_le3_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 4)) hda ed.hcs ed.hfl ed.hle3
  have hflD' : Thm env Γc (flevelT (parSubT (.bvar 3) (.bvar 2) D.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) =ₒ
      flevelT D.lift.lift.lift.lift.lift.lift (.bvar 4)) := by
    orw_ [flevelT_parSubT_st ed.hfv]
  have hfla' : Thm env Γc (S (flevelT (parSubT (.bvar 3) (.bvar 2) a.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1))) =ₒ
      flevelT (parSubT (.bvar 3) (.bvar 2) D.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1))) := by
    orw_ [flevelT_parSubT_st ed.hfv, hflD', hfa_ty]
  have hfla_sub : Thm env Γc (flevelT (parSubT (.bvar 3) (.bvar 2) a.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) =ₒ
      sub (flevelT D.lift.lift.lift.lift.lift.lift (.bvar 4)) (lit 1)) := by
    orw_ [← hflD', ← hfla', sub_one_succ]
  have hfla'_sub : Thm env Γc (flevelT (parSubT (.bvar 3) (.bvar 2) a.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) =ₒ
      sub (flevelT (parSubT (.bvar 3) (.bvar 2) D.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1))) (lit 1)) := by
    orw_ [hflD']; exact hfla_sub
  have ha'ns := NoLargeSortT_parSubT'
    (Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hda)) ed.hnsv
  have ha'sm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γc (stγ (.bvar 1))) ha'ns
  have hac_a := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hoka))
  -- Build `beta_cons_raw` environment unconditionally and apply `ihb` to get `hinst_ok` and `hinst_nbp`!
  have hcs := ed.hcs; have hfl := ed.hfl; have hle3 := ed.hle3; have hc3 := ed.hc3
  have hc4 := ed.hc4; have hsn := ed.hsn; have hch := ed.hch; have hfv := ed.hfv; have hnsv := ed.hnsv
  have henvB := TypeEnvRelFull_beta_cons_raw (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    ed.henvF hDs hDge1 hDle3
    (by ointro_c hf3; olift_c hda; olift_c hcs; olift_c hfl; olift_c hc3
        exact bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hda hcs hfl hc3 hf3)
    (by ointro_c hlg; ointro_c hf2
        olift_c hda; olift_c hda; olift_c hcs; olift_c hcs; olift_c hfl; olift_c hfl
        olift_c hc4; olift_c hc4; olift_c hlg
        exact bdefeq_Case4HeadT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hda hcs hfl hc4 hlg hf2)
    (by ointro_c hsm
        olift_c hda; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn
        exact bdefeq_small_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hda hcs hfl hle3 hc3 hc4 hsn hsm)
    ha'ns hfla_sub hoka
    (by have henv0 := henv
        ointro_c hc4d; olift_c hda; olift_c henv0
        have hfl_lg := Case4HeadT_flevel2_isLarge_pos (by otype) (by otype : Tm env _ (.bvar 5)) hc4d
        have hed' := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv0
        have hres := Thm.conjE1 (by otype) (by otype) (bdefeq_Case4_flevel1_lift (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
          (by otype) (by otype) (by otype) hed' hda (Thm.conjE1 (by otype) (by otype) hfl_lg) (Thm.conjE2 (by otype) (by otype) hfl_lg))
        onorm_c at hres ⊢; exact hres)
  have hnbpB := EnvNonBasePos_beta_cons
    (by otype : Tm env Γc g.lift.lift.lift.lift.lift.lift)
    (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1))
    (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift)
    (by otype : Tm env Γc (parSubT (.bvar 3) (.bvar 2) a.lift.lift.lift.lift.lift.lift)) ed.hnbp
    (by dsimp only [Γc] at hnbpa ⊢; unfold Case4NonBasePos at hnbpa
        ointro_c hf2; ointro_c hlg
        olift_c hnbpa; olift_c hnbpa; olift_c hf2
        have hr := (hnbpa.mp hf2).mp hlg
        refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjE2 (by otype) (by otype) hr)
        have hp := Thm.conjE1 (by otype) (by otype) hr
        ointro_c hcb; olift_c hp; exact Thm.conjE1 (by otype) (by otype) (hp.mp hcb))
  have sbB := krSoundP_elim ihb
    (by otype : Tm env Γc (.bvar 5))
    (by otype : Tm env Γc (S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift (.bvar 4)) (lit 1)) (.bvar 4))))
    (by otype : Tm env Γc (S (pair (parSubT (.bvar 3) (.bvar 2) a.lift.lift.lift.lift.lift.lift) (.bvar 3))))
    (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc (.bvar 1))
  have hresB := sbB.mp (Thm.conjI (by otype) (by otype) henvB hnbpB)
  have hinst_ok := Thm.conjE1 (by otype) (by otype) hresB
  have hinst_nbp := Thm.conjE2 (by otype) (by otype) hresB
  orw_ [← hb_inst_eq, ← hB_inst_eq] at hinst_ok; orw_ [← hb_inst_eq, ← hB_inst_eq] at hinst_nbp
  have hac_lhs := AppCompatAll_of_mod_ne4 (by otype : Tm env Γc (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 3) (.bvar 2) D.lift.lift.lift.lift.lift.lift)
    (parSubT (extSubT (.bvar 3)) (S (.bvar 2)) b.lift.lift.lift.lift.lift.lift))) (parSubT (.bvar 3) (.bvar 2) a.lift.lift.lift.lift.lift.lift))))
    (mod7_tag_ne4 3 (by decide) (by decide) (by otype))
  have hac_rhs := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hinst_ok))
  -- Split on `isLargeT D' (stγ st) = 0` (Subcase 1) vs `0 < isLargeT D' (stγ st)` (Subcase 2)
  have henvF := ed.henvF; have hnbp := ed.hnbp
  dsimp only [Γc] at hdb hda ihb hoka hDs hDge1 hDle3 hflD' hfla' hfla_sub hfla'_sub ha'ns ha'sm hac_a hinst_ok hinst_nbp hac_lhs hac_rhs henvF hnbp hcs hfl hle3 hc3 hc4 hsn hch hfv hnsv ⊢
  refine cases_zero_succ (by otype : Tm env _ (isLargeT (parSubT (.bvar 3) (.bvar 2) D.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)))) (by otype) ?_ ?_
  · -- Subcase 1: `isLargeT D' (stγ st) = 0` (small domain beta)
    ointro_c hD'sm
    olift_c hdb; olift_c hda; olift_c ihb; olift_c hoka; olift_c hDs; olift_c hDge1; olift_c hDle3
    olift_c hflD'; olift_c hfla'; olift_c hfla_sub; olift_c hfla'_sub; olift_c ha'ns; olift_c ha'sm; olift_c hac_a
    olift_c hinst_ok; olift_c hinst_nbp; olift_c hac_lhs; olift_c hac_rhs; olift_c henvF; olift_c hnbp
    olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn; olift_c hch; olift_c hfv; olift_c hnsv
    let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hD'sm
    have hDsm : Thm env Γ1 (isLargeT D.lift.lift.lift.lift.lift.lift.lift (.bvar 5) =ₒ zero) := by
      have h := isLargeT_parSubT (by otype : Tm env Γ1 (.bvar 4)) (by otype : Tm env Γ1 (.bvar 3))
        (by otype : Tm env Γ1 D.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γ1 (.bvar 5))
        (by otype : Tm env Γ1 (stγ (.bvar 2)))
        (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])) (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
      orw_ [h] at hD'sm; exact hD'sm
    have hDns := bdefeq_small_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hda hcs hfl hle3 hc3 hc4 hsn hDsm
    have hD'ns := NoLargeSortT_parSubT' (θ := .bvar 4) (sh := .bvar 3) hDns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
    have hDle2 : Thm env Γ1 (flevelT D.lift.lift.lift.lift.lift.lift.lift (.bvar 5) ≤ₒ lit 2) := by
      dsimp only [Γ1] at hDle3 hda hcs hfl hc3 hDsm ⊢
      exact Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 3) hDle3)
        (fun hf3 => by
          onorm_c at hf3 ⊢
          olift_c hda; olift_c hcs; olift_c hfl; olift_c hc3; olift_c hDsm
          have hpos := isLargeFamT_isLargeT_pos (by otype) (by otype : Tm env _ (.bvar 6))
            (bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hda hcs hfl hc3 hf3)
          orw_ [hDsm] at hpos; exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype))
        (fun hlt3 => by onorm_c at hlt3 ⊢; exact le_of_succ_le_succ (by otype) (litTy 2) hlt3)
    have hD'ge1 : Thm env Γ1 (lit 1 ≤ₒ flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) := by
      orw_ [hflD']; exact hDge1
    have hD'le2 : Thm env Γ1 (flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) ≤ₒ lit 2) := by
      orw_ [hflD']; exact hDle2
    have hfla_le1 : Thm env Γ1 (flevelT (parSubT (.bvar 4) (.bvar 3) a.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) ≤ₒ lit 1) := by
      orw_ [← hfla'] at hD'le2; exact le_of_succ_le_succ (by otype) (litTy 1) hD'le2
    have ha_bd := BDeriv_krT_domT_small (by otype) (by otype) (by otype) (by otype) (by otype)
      hD'ge1 hD'le2 hD'sm hfla' hfla' (Thm.conjE1 (by otype) (by otype) hoka)
    have ha_wf := instL1T_self_of_kr_small (by otype) (by otype) (by otype) (by otype)
      hch hD'ge1 hD'le2 hD'sm hfla' (Thm.conjE1 (by otype) (by otype) hoka)
    have hdom_hyg := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) ha_bd hch))
    -- Build `TypeEnvRelFull_ext_small_hyg` and apply `ihb`
    have henv1 := TypeEnvRelFull_ext_small_hyg (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      henvF hDs hDns hDge1 hDle2 hdom_hyg
    have hnbp1 := EnvNonBasePos_ext_small (θ := .bvar 4) (sh := .bvar 3) (by otype) (by otype) (by otype) (by otype) (by otype)
      hDns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp])) hnbp
    have sb1 := krSoundP_elim ihb
      (by otype : Tm env Γ1 (S (pair (domT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) (.bvar 6))))
      (by otype : Tm env Γ1 (S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift.lift (.bvar 5)) (lit 1)) (.bvar 5))))
      (by otype : Tm env Γ1 (extSubT (.bvar 4)))
      (by otype : Tm env Γ1 (S (.bvar 3)))
      (by otype : Tm env Γ1 (extSt (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))
    have hokb1 := Thm.conjE1 (by otype) (by otype) (sb1.mp (Thm.conjI (by otype) (by otype) henv1 hnbp1))
    have ed1 := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      (Thm.conjI (by otype) (by otype) henv1 hnbp1)
    have hγe : Thm env Γ1 (stγ (extSt (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) =ₒ
        S (pair (sub (flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) (lit 1)) (stγ (.bvar 2)))) := by
      unfold extSt; orw_ [stγ_pack]
    have hflB_eq : Thm env Γ1 (flevelT (instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (.bvar 4) (.bvar 3) a.lift.lift.lift.lift.lift.lift.lift) zero) (stγ (.bvar 2)) =ₒ
        flevelT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
          (stγ (extSt (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))) := by
      orw_ [flevelT_inst_zero (by otype) (by otype) (by otype), hfla'_sub, ← hγe]
    have hlgB_eq : Thm env Γ1 (isLargeT (instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (.bvar 4) (.bvar 3) a.lift.lift.lift.lift.lift.lift.lift) zero) (stγ (.bvar 2)) =ₒ
        isLargeT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
          (stγ (extSt (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))) := by
      orw_ [isLargeT_inst_zero (by otype) (by otype) (by otype) ha'sm, hfla'_sub, ← hγe]
    have hflb_ty : Thm env Γ1 (S (flevelT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) b.lift.lift.lift.lift.lift.lift.lift)
        (stγ (extSt (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))) =ₒ
        flevelT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
          (stγ (extSt (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))) := by
      have hfb := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype) hdb ed1.hcs ed1.hfl).2
      have h1 := flevelT_parSubT_st (e := b.lift.lift.lift.lift.lift.lift.lift) ed1.hfv
      have h2 := flevelT_parSubT_st (e := B.lift.lift.lift.lift.lift.lift.lift) ed1.hfv
      orw_ [h1, h2]; exact hfb
    -- `AppCompatAll (lamE D' b')` since `NoLargeSortT D' = 0`!
    have hac_lam := AppCompatAll_lam_of_NoLargeSortT (by otype : Tm env Γ1 (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift))
      (by otype : Tm env Γ1 (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) b.lift.lift.lift.lift.lift.lift.lift)) hD'ns
    have hfl_lam : Thm env Γ1 (flevelT (lamE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) b.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 2)) =ₒ
        flevelT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) b.lift.lift.lift.lift.lift.lift.lift)
          (stγ (extSt (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))) := by
      unfold lamE; orw_ [flevelT_lam (by otype) (by otype) (by otype), ← hγe]
    have hkr_lhs_ge2 : Thm env Γ1 (lit 2 ≤ₒ flevelT (instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (.bvar 4) (.bvar 3) a.lift.lift.lift.lift.lift.lift.lift) zero) (stγ (.bvar 2)) →ₒ
        krT (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) b.lift.lift.lift.lift.lift.lift.lift)))
          (parSubT (.bvar 4) (.bvar 3) a.lift.lift.lift.lift.lift.lift.lift))) (.bvar 2) =ₒ
          appE (lamE (domT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))
            (krT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) b.lift.lift.lift.lift.lift.lift.lift)
              (extSt (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))))
            (krT (parSubT (.bvar 4) (.bvar 3) a.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))) := by
      dsimp only [Γ1] at hflB_eq hflb_ty hfl_lam hac_lam hfla_le1 hγe ⊢
      ointro_c hge2; olift_c hflB_eq; olift_c hflb_ty; olift_c hfl_lam; olift_c hac_lam; olift_c hfla_le1; olift_c hγe
      let Γg := (fun {Γ} (_ : Thm env Γ _) => Γ) hge2
      orw_ [hflB_eq, ← hflb_ty] at hge2
      have hpos_b := le_of_succ_le_succ (litTy 1) (by otype) hge2
      have hpos_lam : Thm env Γg (zero <ₒ flevelT (lamE (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 3))) := by
        orw_ [hfl_lam]; exact hpos_b
      have h1 := krT_app_of_AppCompatAll_small
        (by otype : Tm env Γg (lamE (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift)))
        (by otype : Tm env Γg (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γg (.bvar 3)) hac_lam hpos_lam hfla_le1
      have h2 := krT_lam (by otype : Tm env Γg (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γg (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γg (.bvar 3))
      unfold appE at h1 ⊢; unfold lamE at h1 h2 ⊢; unfold domT; orw_ [← hγe, ifzT_of_pos (hpos := hpos_b)] at h2
      orw_ [h1, h2]
    have hkr_rhs := krT_inst_zero_small (by otype : Tm env Γ1 (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) b.lift.lift.lift.lift.lift.lift.lift))
      (by otype) (by otype) (by otype) hfla'_sub hfla_le1 ha'sm hac_a ha_wf
    have hkr_Binst := krT_inst_zero_small (by otype : Tm env Γ1 (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift))
      (by otype) (by otype) (by otype) hfla'_sub hfla_le1 ha'sm hac_a ha_wf
    have hrz_rhs := rzT_inst_zero_small (by otype : Tm env Γ1 (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) b.lift.lift.lift.lift.lift.lift.lift))
      (by otype) (by otype) (by otype) hfla'_sub hfla_le1 ha'sm hac_a ha_wf
    have hvl_rhs := krLevelT_inst_zero_small (by otype : Tm env Γ1 (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) b.lift.lift.lift.lift.lift.lift.lift))
      (by otype) (by otype) (by otype) hfla'_sub hfla_le1 ha'sm hac_a ha_wf
    -- `Case4NonBasePos`
    have hnbp_1 : Thm env Γ1 (Case4NonBasePos
        (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) b.lift.lift.lift.lift.lift.lift.lift))) (parSubT (.bvar 4) (.bvar 3) a.lift.lift.lift.lift.lift.lift.lift)))
        (instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) b.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 4) (.bvar 3) a.lift.lift.lift.lift.lift.lift.lift) zero)
        (instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 4) (.bvar 3) a.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 2)) := by
      dsimp only [Γ1] at hkr_lhs_ge2 hinst_nbp ⊢
      unfold Case4NonBasePos at hinst_nbp ⊢
      ointro_c hf2; ointro_c hlg
      olift_c hkr_lhs_ge2; olift_c hkr_lhs_ge2
      olift_c hinst_nbp; olift_c hinst_nbp; olift_c hf2
      have hkl := hkr_lhs_ge2.mp (by orw_ [hf2]; exact le_refl (litTy 2))
      have hr := (hinst_nbp.mp hf2).mp hlg
      have hp_imp := Thm.conjE1 (by otype) (by otype) hr
      refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjE2 (by otype) (by otype) hr)
      ointro_c hnb; olift_c hkl; olift_c hp_imp
      exact Thm.conjI (by otype) (by otype)
        (by orw_ [hkl]; exact isParamMotiveLamT_pos_of_mod_ne4 (by otype) (by unfold appE; exact mod7_tag_ne4 3 (by decide) (by decide) (by otype)))
        (Thm.conjE1 (by otype) (by otype) (hp_imp.mp hnb))
    refine Thm.conjI (by otype) (by otype) ?_ hnbp_1
    unfold KrCasesOKFull KrCasesOK
    refine Thm.conjI (by otype) (by otype)
      (Thm.conjI (by otype) (by otype)
        (by ointro_c _h; olift_c hac_lhs; olift_c hac_rhs; exact Thm.conjI (by otype) (by otype) hac_lhs hac_rhs)
      (Thm.conjI (by otype) (by otype) ?_
      (Thm.conjI (by otype) (by otype) ?_ ?_)))
      (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac_lhs hac_rhs) ?_)
    · -- Subcase 1, Case 2
      dsimp only [Γ1] at hflB_eq hlgB_eq hokb1 hkr_lhs_ge2 hkr_rhs hkr_Binst ha_bd hac_lhs hac_rhs ⊢
      ointro_c hf2; ointro_c hsm
      olift_c hflB_eq; olift_c hflB_eq; olift_c hlgB_eq; olift_c hlgB_eq; olift_c hokb1; olift_c hokb1
      olift_c hkr_lhs_ge2; olift_c hkr_lhs_ge2; olift_c hkr_rhs; olift_c hkr_rhs; olift_c hkr_Binst; olift_c hkr_Binst
      olift_c ha_bd; olift_c ha_bd; olift_c hac_lhs; olift_c hac_lhs; olift_c hac_rhs; olift_c hac_rhs; olift_c hf2
      let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hsm
      have hf2_b : Thm env Γ2 (flevelT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (stγ (extSt (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))) =ₒ lit 2) := by
        orw_ [← hflB_eq]; exact hf2
      have hsm_b : Thm env Γ2 (isLargeT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (stγ (extSt (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))) =ₒ zero) := by
        orw_ [← hlgB_eq]; exact hsm
      unfold KrCasesOKFull KrCasesOK at hokb1
      have hb2 := ((Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokb1))).mp hf2_b).mp hsm_b
      unfold KrCase2OK at hb2 ⊢
      have hdb_kr := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hb2)
      refine Thm.conjI (by otype) (by otype) hac_lhs (Thm.conjI (by otype) (by otype) hac_rhs ?_)
      orw_ [hkr_lhs_ge2.mp (by orw_ [hf2]; exact le_refl (litTy 2)), hkr_rhs, hkr_Binst]
      unfold appE lamE
      exact BDeriv.beta (by otype) (by otype) (by otype) (by otype) (by otype) hdb_kr ha_bd
    · -- Subcase 1, Case 3
      dsimp only [Γ1] at hdb ed1 hflB_eq hflb_ty hfl_lam hγe hac_lam hokb1 hinst_ok hkr_lhs_ge2 hkr_rhs hkr_Binst hrz_rhs hvl_rhs ha_bd ha_wf ha'sm ha'ns hac_a hfla'_sub hfla_le1 hdom_hyg hch ⊢
      ointro_c hf3
      olift_c hdb; olift_c hflB_eq; olift_c hflb_ty; olift_c hfl_lam; olift_c hγe; olift_c hac_lam
      olift_c hokb1; olift_c hinst_ok; olift_c hkr_lhs_ge2; olift_c hkr_rhs; olift_c hkr_Binst
      olift_c hrz_rhs; olift_c hvl_rhs; olift_c ha_bd; olift_c ha_wf; olift_c ha'sm; olift_c ha'ns; olift_c hac_a
      olift_c hfla'_sub; olift_c hfla_le1; olift_c hdom_hyg; olift_c hch
      have hcs1 := ed1.hcs; have hfl1 := ed1.hfl; have hc31 := ed1.hc3; have hfv1 := ed1.hfv; have hnsv1 := ed1.hnsv
      olift_c hcs1; olift_c hfl1; olift_c hc31; olift_c hfv1; olift_c hnsv1
      let Γ13 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
      have hf3_b : Thm env Γ13 (flevelT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)
          (stγ (extSt (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))) =ₒ lit 3) := by
        orw_ [← hflB_eq]; exact hf3
      have hflb_2 : Thm env Γ13 (flevelT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift)
          (stγ (extSt (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))) =ₒ lit 2) := by
        orw_ [hf3_b] at hflb_ty; exact (succ_inj (by otype) (litTy 2)).mp hflb_ty
      have hfl_lam_2 : Thm env Γ13 (flevelT (lamE (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 3)) =ₒ lit 2) := by
        orw_ [hfl_lam, hflb_2]
      unfold KrCasesOKFull KrCasesOK at hokb1 hinst_ok
      have hb3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokb1)))).mp hf3_b
      have hi3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hinst_ok)))).mp hf3
      unfold KrCase3OK at hb3 hi3 ⊢
      have hvl_le1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hb3)
      have hdb_kr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hb3)))
      have hdb_rz := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hb3)))
      have hfd_inst := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hi3))
      have hvl_lhs : Thm env Γ13 (krLevelT (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift))) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 3) =ₒ
          krLevelT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift)
            (extSt (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))) := by
        have h1 := krLevelT_app_of_AppCompatAll_fl2
          (by otype : Tm env Γ13 (lamE (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
            (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift)))
          (by otype : Tm env Γ13 (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ13 (.bvar 3)) hac_lam hfl_lam_2
        have h2 := krLevelT_lam (by otype : Tm env Γ13 (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ13 (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γ13 (.bvar 3))
        unfold appE lamE at h1 h2; orw_ [← hγe, hflb_2, lit_sub 2 1] at h2
        rw [show lit 1 = S zero from rfl] at h2; orw_ [ifzT_succ] at h2
        orw_ [h1, h2]
      have hrz_lhs : Thm env Γ13 (rzT (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift))) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 3) =ₒ
          appE (lamE (domT (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))
            (rzT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift)
              (extSt (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))))
            (krT (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))) := by
        have h1 := rzT_app_of_AppCompatAll_fl2 (by otype) (by otype : Tm env Γ13 (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype) hac_lam hfl_lam_2
        have h2 := rzT_lam (by otype : Tm env Γ13 (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ13 (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γ13 (.bvar 3))
        unfold appE at h1 ⊢; unfold lamE at h1 h2 ⊢; unfold domT; orw_ [← hγe, hflb_2, lit_sub 2 1] at h2
        rw [show lit 1 = S zero from rfl] at h2; orw_ [ifzT_succ] at h2; rw [show S zero = lit 1 from rfl] at h2
        orw_ [h1, h2]
      have ha_inst := Thm.allE ha_wf (by otype : Tm env Γ13 (krLevelT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift)
        (extSt (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))))
      onorm_c at ha_inst
      have hkr_beta : Thm env Γ13 (BDeriv natT (.bvar 7)
          (krT (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
            (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift))) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 3))
          (krT (instT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 3))
          (instL1T (krT (instT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 3))
            (krLevelT (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
              (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift))) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 3)))) := by
        orw_ [hkr_lhs_ge2.mp (by orw_ [hf3]; exact lit_le (by decide : 2 ≤ 3)), hkr_rhs, hvl_lhs, hkr_Binst,
          instL1T_instT, ha_inst]
        unfold appE lamE
        exact BDeriv.beta (by otype) (by otype) (by otype) (by otype) (by otype) hdb_kr ha_bd
      have hlf_B' : Thm env Γ13 (isLargeFamT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift) =ₒ zero) := by
        have hf3_src : Thm env Γ13 (flevelT B.lift.lift.lift.lift.lift.lift.lift.lift (S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6)) (lit 1)) (.bvar 6))) =ₒ lit 3) := by
          orw_ [flevelT_parSubT_st (θ := extSubT (.bvar 5)) (sh := S (.bvar 4))
            (γ := S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6)) (lit 1)) (.bvar 6)))
            (st := extSt (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))
            (hfv1.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hf3_b
          exact hf3_b
        exact isLargeFamT_parSubT' (θ := extSubT (.bvar 5)) (sh := S (.bvar 4))
          (bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hdb hcs1 hfl1 hc31 hf3_src)
          (hnsv1.cast (by simp only [VExpr_lift_nr, obj_simp]))
      have hrz_beta_rhs : Thm env Γ13 (BDeriv natT (.bvar 7)
          (rzT (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
            (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift))) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 3))
          (rzT (instT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 3))
          (rzFamTyT (instT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 3)
            (krT (instT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 3)))) := by
        have hrf := rzFamTyT_inst_zero_small
          (by otype : Tm env Γ13 (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ13 (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ13 (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ13 (.bvar 3))
          (by otype : Tm env Γ13 (krT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift)
            (extSt (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))))
          hlf_B' hfla'_sub hfla_le1 ha'sm hac_a (ha_wf.cast (by simp only [VExpr_lift_nr, obj_simp]))
        orw_ [hrz_lhs, hrz_rhs, hkr_rhs, hrf]
        unfold appE lamE
        exact BDeriv.beta (by otype) (by otype) (by otype) (by otype) (by otype) hdb_rz ha_bd
      have hlf_inst : Thm env Γ13 (isLargeFamT (instT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift) zero) =ₒ zero) :=
        isLargeFamT_instT (by otype) (by otype) Obj.zeroTy hlf_B' ha'ns
      have hrz_beta := BDeriv_transport_rzFamTyT (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        hlf_inst hch hfd_inst (by orw_ [hvl_lhs]; exact hvl_le1) (BDeriv.symm (by otype) (by otype) (by otype) (by otype) hkr_beta) hrz_beta_rhs
      refine Thm.conjI (by otype) (by otype) (by orw_ [hvl_lhs, hvl_rhs])
        (Thm.conjI (by otype) (by otype) (by orw_ [hvl_lhs]; exact hvl_le1)
        (Thm.conjI (by otype) (by otype) hfd_inst
        (Thm.conjI (by otype) (by otype) hkr_beta hrz_beta)))
    · -- Subcase 1, Case 4
      dsimp only [Γ1] at hflB_eq hlgB_eq hflb_ty hfl_lam hokb1 hinst_ok hkr_lhs_ge2 hkr_rhs hkr_Binst ha_bd ha_wf hdom_hyg ⊢
      ointro_c hf2; ointro_c hlg
      olift_c hflB_eq; olift_c hflB_eq; olift_c hlgB_eq; olift_c hlgB_eq; olift_c hflb_ty; olift_c hflb_ty
      olift_c hfl_lam; olift_c hfl_lam; olift_c hokb1; olift_c hokb1; olift_c hinst_ok; olift_c hinst_ok
      olift_c hkr_lhs_ge2; olift_c hkr_lhs_ge2; olift_c hkr_rhs; olift_c hkr_rhs; olift_c hkr_Binst; olift_c hkr_Binst
      olift_c ha_bd; olift_c ha_bd; olift_c ha_wf; olift_c ha_wf; olift_c hdom_hyg; olift_c hdom_hyg; olift_c hf2
      let Γ4 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlg
      have hf2_b : Thm env Γ4 (flevelT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (stγ (extSt (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))) =ₒ lit 2) := by
        orw_ [← hflB_eq]; exact hf2
      have hlg_b : Thm env Γ4 (zero <ₒ isLargeT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (stγ (extSt (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))) := by
        orw_ [← hlgB_eq]; exact hlg
      unfold KrCasesOKFull KrCasesOK at hokb1 hinst_ok
      have hb4 := ((Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokb1)))).mp hf2_b).mp hlg_b
      have hi4 := ((Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hinst_ok)))).mp hf2).mp hlg
      unfold KrCase4OK at hb4 hi4 ⊢; onorm_c
      have hb4_v := Thm.conjE1 (by otype) (by otype) hb4
      have hc4_rhs := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hi4)
      have hkl := hkr_lhs_ge2.mp (by orw_ [hf2]; exact le_refl (litTy 2))
      have hpoly : Thm env Γ4 (∀ₒ v, le1T v =ₒ zero →ₒ
          BDeriv natT (.bvar 9)
            (instL1T (krT (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 7) (.bvar 6) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
              (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
              (parSubT (.bvar 7) (.bvar 6) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 5)) v)
            (instL1T (krT (instT (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
              (parSubT (.bvar 7) (.bvar 6) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 5)) v)
            (instL1T (krT (instT (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
              (parSubT (.bvar 7) (.bvar 6) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 5)) v)) := by
        dsimp only [Γ4] at hb4_v hkl hkr_rhs hkr_Binst ha_bd ha_wf hdom_hyg ⊢
        ointro_c; ointro_c hlv
        olift_c hb4_v; olift_c hb4_v; olift_c hkl; olift_c hkl; olift_c hkr_rhs; olift_c hkr_rhs
        olift_c hkr_Binst; olift_c hkr_Binst; olift_c ha_bd; olift_c ha_bd; olift_c ha_wf; olift_c ha_wf; olift_c hdom_hyg; olift_c hdom_hyg
        have s := Thm.allE hb4_v (by otype : Tm env _ (.bvar 1)); onorm_c at s
        have hdb_v := s.mp hlv
        have hdi := instL1T_self_of_HygieneT (by otype) (by otype : Tm env _ (.bvar 1)) hdom_hyg
        have hai := Thm.allE ha_wf (by otype : Tm env _ (.bvar 1)); onorm_c at hai
        orw_ [hkl, hkr_rhs, hkr_Binst, instL1T_app, instL1T_lam, instL1T_instT, instL1T_instT, hdi, hai]
        unfold appE lamE
        exact BDeriv.beta (by otype) (by otype) (by otype) (by otype) (by otype) hdb_v ha_bd
      have hfl_lhs : Thm env Γ4 (flevelT (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
          (parSubT (.bvar 6) (.bvar 5) a.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 4)) =ₒ lit 1) := by
        orw_ [flevelT_app (by otype) (by otype) (by otype)]
        unfold lamE at hfl_lam; orw_ [hfl_lam]
        orw_ [hf2_b] at hflb_ty; exact (succ_inj (by otype) (litTy 1)).mp hflb_ty
      have hc4_lhs := Case4AppCompat_of_ne4 (by otype : Tm env Γ4 (.bvar 8))
        (by otype : Tm env Γ4 (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
          (parSubT (.bvar 6) (.bvar 5) a.lift.lift.lift.lift.lift.lift.lift.lift.lift))))
        (by otype : Tm env Γ4 (instT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (.bvar 6) (.bvar 5) a.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero))
        (by otype : Tm env Γ4 (.bvar 4))
        (mod7_tag_ne4 3 (by decide) (by decide) (by otype))
        (by orw_ [hkl]; exact isParamMotiveLamT_pos_of_mod_ne4 (by otype) (by unfold appE; exact mod7_tag_ne4 3 (by decide) (by decide) (by otype)))
        hfl_lhs
        (by dsimp only [Γ4] at hpoly ⊢; ointro_c; ointro_c hlv; olift_c hpoly; olift_c hpoly
            have s := Thm.allE hpoly (by otype : Tm env _ (.bvar 1)); onorm_c at s
            exact bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) (s.mp hlv))
      dsimp only [Γ4] at hpoly hc4_lhs
      exact Thm.conjI (by otype) (by otype) hpoly (Thm.conjI (by otype) (by otype) hc4_lhs hc4_rhs)
    · -- Subcase 1, `Case4DomOK`
      dsimp only [Γ1] at hkr_lhs_ge2 hinst_ok ⊢
      ointro_c hf2; ointro_c hlg
      olift_c hkr_lhs_ge2; olift_c hkr_lhs_ge2; olift_c hinst_ok; olift_c hinst_ok; olift_c hf2
      unfold KrCasesOKFull at hinst_ok
      have hdom_rhs := Thm.conjE1 (by otype) (by otype) (((Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hinst_ok)).mp hf2).mp hlg)
      exact Thm.conjI (by otype) (by otype)
        (Case4DomOK_of_pos (by otype) (by otype) (by orw_ [hkr_lhs_ge2.mp (by orw_ [hf2]; exact le_refl (litTy 2))]; exact isParamMotiveLamT_pos_of_mod_ne4 (by otype) (by unfold appE; exact mod7_tag_ne4 3 (by decide) (by decide) (by otype))))
        hdom_rhs
  · -- Subcase 2: `0 < isLargeT D' (stγ st)` (large domain beta → exact `krRzT` equality!)
    ointro_c; ointro_c hD'S
    olift_c hflD'; olift_c hflD'; olift_c hfla'; olift_c hfla'; olift_c hfla'_sub; olift_c hfla'_sub
    olift_c ha'sm; olift_c ha'sm; olift_c hac_a; olift_c hac_a
    olift_c hinst_ok; olift_c hinst_ok; olift_c hinst_nbp; olift_c hinst_nbp
    olift_c hac_lhs; olift_c hac_lhs; olift_c hac_rhs; olift_c hac_rhs; olift_c hDle3; olift_c hDle3
    let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hD'S
    have hD'lg : Thm env Γ2 (zero <ₒ isLargeT (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3))) := by
      orw_ [hD'S]; exact zero_lt_succ (by otype)
    have hD'le3 : Thm env Γ2 (flevelT (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3)) ≤ₒ lit 3) := by
      orw_ [hflD']; exact hDle3
    -- `0 < isLargeBetaT D' a' (stγ st)` (splitting on `flevel D' = 3` vs `flevel D' < 3`)
    have hlgBeta : Thm env Γ2 (zero <ₒ isLargeBetaT (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3))) := by
      dsimp only [Γ2] at hD'le3 hD'lg hfla' ⊢
      exact Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 3) hD'le3)
        (fun hf3 => by
          onorm_c at hf3 ⊢
          olift_c hD'lg; olift_c hfla'
          let Γ3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
          orw_ [hf3] at hfla'
          have ha2 := (succ_inj (by otype) (litTy 2)).mp hfla'
          have hsub : Thm env Γ3 (sub (lit 2) (flevelT (parSubT (.bvar 6) (.bvar 5) a.lift.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 4))) =ₒ zero) := by
            orw_ [ha2, lit_sub 2 2]
          exact isLargeBetaT_pos_of_largeArg (by otype) (by otype) (by otype) hD'lg hsub)
        (fun hlt3 => by
          onorm_c at hlt3 ⊢
          olift_c hD'lg
          let Γlt3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlt3
          have hne3 : Thm env Γlt3 (¬ₒ (flevelT (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 4)) =ₒ lit 3)) := by
            dsimp only [Γlt3] at hlt3 ⊢
            ointro_c h3; olift_c hlt3; orw_ [h3] at hlt3; exact lt_irrefl (litTy 3) hlt3
          exact isLargeBetaT_pos_of_ne3 (by otype) (by otype) (by otype) hD'lg hne3)
    have hkr_eq : Thm env Γ2 (krT (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift))) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 3) =ₒ
        krT (instT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 3)) := by
      have h1 := krT_app_largeBeta
        (by otype : Tm env Γ2 (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γ2 (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γ2 (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γ2 (.bvar 3)) hlgBeta
      have h2 := krT_congr_krRzT (by otype) (by otype) (by otype) (by otype)
        (krRzT_inst_zero
          (by otype : Tm env Γ2 (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (.bvar 3)) ha'sm hac_a)
      unfold appE lamE at h1; orw_ [h1, ← hfla'_sub, ← h2]
    have hrz_eq : Thm env Γ2 (rzT (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift))) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 3) =ₒ
        rzT (instT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 3)) := by
      have h1 := rzT_app_largeBeta
        (by otype : Tm env Γ2 (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γ2 (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γ2 (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γ2 (.bvar 3)) hlgBeta
      have h2 := rzT_congr_krRzT (by otype) (by otype) (by otype) (by otype)
        (krRzT_inst_zero
          (by otype : Tm env Γ2 (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (.bvar 3)) ha'sm hac_a)
      unfold appE lamE at h1; orw_ [h1, ← hfla'_sub, ← h2]
    have hvl_eq : Thm env Γ2 (krLevelT (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift))) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 3) =ₒ
        krLevelT (instT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 3)) := by
      have h1 := krLevelT_app_largeBeta
        (by otype : Tm env Γ2 (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γ2 (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γ2 (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γ2 (.bvar 3)) hlgBeta
      have h2 := krLevelT_congr_krRzT (by otype) (by otype) (by otype) (by otype)
        (krRzT_inst_zero
          (by otype : Tm env Γ2 (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (.bvar 3)) ha'sm hac_a)
      unfold appE lamE at h1; orw_ [h1, ← hfla'_sub, ← h2]
    -- `Case4NonBasePos` transfers by exact rewrite `hkr_eq`
    have hnbp_2 : Thm env Γ2 (Case4NonBasePos
        (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift))) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift)))
        (instT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) b.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift) zero)
        (instT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 5) (.bvar 4) a.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 3)) := by
      unfold Case4NonBasePos at hinst_nbp ⊢; orw_ [hkr_eq]; exact hinst_nbp
    refine Thm.conjI (by otype) (by otype) ?_ hnbp_2
    unfold KrCasesOKFull KrCasesOK at hinst_ok ⊢
    have hi_kr := Thm.conjE1 (by otype) (by otype) hinst_ok
    have hi_dom := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hinst_ok)
    have hi2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hi_kr)
    have hi3 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hi_kr))
    have hi4 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hi_kr))
    refine Thm.conjI (by otype) (by otype)
      (Thm.conjI (by otype) (by otype)
        (by ointro_c _h; olift_c hac_lhs; olift_c hac_rhs; exact Thm.conjI (by otype) (by otype) hac_lhs hac_rhs)
      (Thm.conjI (by otype) (by otype)
        (by dsimp only [Γ2] at hkr_eq ⊢; ointro_c hf2; ointro_c hsm
            olift_c hi2; olift_c hi2; olift_c hkr_eq; olift_c hkr_eq; olift_c hac_lhs; olift_c hac_lhs; olift_c hac_rhs; olift_c hac_rhs; olift_c hf2
            have h := (hi2.mp hf2).mp hsm; unfold KrCase2OK at h ⊢
            refine Thm.conjI (by otype) (by otype) hac_lhs (Thm.conjI (by otype) (by otype) hac_rhs ?_)
            orw_ [hkr_eq]; exact Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h))
      (Thm.conjI (by otype) (by otype)
        (by dsimp only [Γ2] at hkr_eq hrz_eq hvl_eq ⊢; ointro_c hf3
            olift_c hi3; olift_c hkr_eq; olift_c hrz_eq; olift_c hvl_eq
            have h := hi3.mp hf3; unfold KrCase3OK at h ⊢
            orw_ [hkr_eq, hrz_eq, hvl_eq]; exact h)
        (by -- Subcase 2, Case 4: `Case4AppCompat` transfers via `AppCompatAll rhs` + `hkr_eq` lifted!
            dsimp only [Γ2] at hkr_eq hD'lg hD'le3 ⊢
            ointro_c hf2; ointro_c hlg
            olift_c hi4; olift_c hi4; olift_c hkr_eq; olift_c hkr_eq; olift_c hac_rhs; olift_c hac_rhs
            olift_c hD'lg; olift_c hD'lg; olift_c hD'le3; olift_c hD'le3; olift_c hfla'; olift_c hfla'
            olift_c hfla'_sub; olift_c hfla'_sub; olift_c ha'sm; olift_c ha'sm; olift_c hac_a; olift_c hac_a; olift_c hf2
            have h := (hi4.mp hf2).mp hlg; unfold KrCase4OK at h ⊢
            have hv := Thm.conjE1 (by otype) (by otype) h
            have hc4r := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h)
            refine Thm.conjI (by otype) (by otype)
              (by ointro_c; ointro_c hlv; olift_c hv; olift_c hv; olift_c hkr_eq; olift_c hkr_eq
                  have sv := Thm.allE hv (by otype : Tm env _ (.bvar 1)); onorm_c at sv
                  orw_ [hkr_eq]; exact sv.mp hlv)
              (Thm.conjI (by otype) (by otype) ?_ hc4r)
            -- `Case4AppCompat` for LHS from `hc4r`!
            unfold Case4AppCompat at hc4r ⊢
            ointro_c; ointro_c; ointro_c; ointro_c hctx; ointro_c hlst; ointro_c hcb
            olift_c hc4r; olift_c hc4r; olift_c hc4r; olift_c hc4r; olift_c hc4r; olift_c hc4r
            olift_c hkr_eq; olift_c hkr_eq; olift_c hkr_eq; olift_c hkr_eq; olift_c hkr_eq; olift_c hkr_eq
            olift_c hac_rhs; olift_c hac_rhs; olift_c hac_rhs; olift_c hac_rhs; olift_c hac_rhs; olift_c hac_rhs
            olift_c hfla'_sub; olift_c hfla'_sub; olift_c hfla'_sub; olift_c hfla'_sub; olift_c hfla'_sub; olift_c hfla'_sub
            olift_c hctx; olift_c hctx; olift_c hlst
            have sc := Thm.allE (Thm.allE (Thm.allE hc4r (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))
            onorm_c at sc
            have hcr := ((sc.mp hctx).mp hlst).mp hcb
            have hcr2 := Thm.conjE2 (by otype) (by otype) hcr
            let Γc4 := (fun {Γ} (_ : Thm env Γ _) => Γ) hcb
            have hkr_lift : Thm env Γc4 (krT (liftT (.bvar 5) (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 13) (.bvar 12) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (parSubT (extSubT (.bvar 13)) (S (.bvar 12)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
                (parSubT (.bvar 13) (.bvar 12) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) zero) (.bvar 3) =ₒ
                krT (liftT (.bvar 5) (instT (parSubT (extSubT (.bvar 13)) (S (.bvar 12)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (parSubT (.bvar 13) (.bvar 12) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) zero) (.bvar 3)) := by
              have hl1 := LiftStRel_kr (by otype : Tm env Γc4 (.bvar 5)) (by otype : Tm env Γc4 (.bvar 11)) (by otype : Tm env Γc4 (.bvar 3))
                (by otype : Tm env Γc4 (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 13) (.bvar 12) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                  (parSubT (extSubT (.bvar 13)) (S (.bvar 12)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
                  (parSubT (.bvar 13) (.bvar 12) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))) hlst
              have hl2 := LiftStRel_kr (by otype : Tm env Γc4 (.bvar 5)) (by otype : Tm env Γc4 (.bvar 11)) (by otype : Tm env Γc4 (.bvar 3))
                (by otype : Tm env Γc4 (instT (parSubT (extSubT (.bvar 13)) (S (.bvar 12)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                  (parSubT (.bvar 13) (.bvar 12) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero)) hlst
              orw_ [hl1, hl2, hkr_eq]
            have hne4L : Thm env Γc4 (¬ₒ (mod 7 (liftT (.bvar 5) (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 13) (.bvar 12) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (parSubT (extSubT (.bvar 13)) (S (.bvar 12)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
                (parSubT (.bvar 13) (.bvar 12) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) zero) =ₒ lit 4)) := by
              orw_ [mod7_liftT (by otype) (by otype) Obj.zeroTy]
              exact mod7_tag_ne4 3 (by decide) (by decide) (by otype)
            dsimp only [Γc4] at hkr_lift hne4L ⊢
            refine Thm.conjI (by otype) (by otype)
              (by ointro_c hm4; olift_c hne4L; exact Thm.exfalso (hne4L.mp hm4) (by otype)) ?_
            ointro_c; ointro_c hflP; ointro_c hleP; ointro_c hdP
            olift_c hcr2; olift_c hcr2; olift_c hcr2; olift_c hcr2
            olift_c hkr_lift; olift_c hkr_lift; olift_c hkr_lift; olift_c hkr_lift
            olift_c hne4L; olift_c hne4L; olift_c hne4L; olift_c hne4L
            olift_c hac_rhs; olift_c hac_rhs; olift_c hac_rhs; olift_c hac_rhs
            olift_c hfla'_sub; olift_c hfla'_sub; olift_c hfla'_sub; olift_c hfla'_sub
            olift_c hlst; olift_c hlst; olift_c hlst; olift_c hlst
            olift_c hflP; olift_c hflP; olift_c hleP
            let ΓP := (fun {Γ} (_ : Thm env Γ _) => Γ) hdP
            have sP := Thm.allE hcr2 (by otype : Tm env ΓP (.bvar 3)); onorm_c at sP
            have hbdR := ((sP.mp hflP).mp hleP).mp hdP
            -- Show `krT (appE lhsL P) st' = krT (appE rhsL P) st'`!
            have hfl_lhs_rhs : Thm env ΓP (flevelT (liftT (.bvar 9) (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 17) (.bvar 16) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (parSubT (extSubT (.bvar 17)) (S (.bvar 16)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
                (parSubT (.bvar 17) (.bvar 16) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) zero) (stγ (.bvar 7)) =ₒ
                flevelT (liftT (.bvar 9) (instT (parSubT (extSubT (.bvar 17)) (S (.bvar 16)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (parSubT (.bvar 17) (.bvar 16) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) zero) (stγ (.bvar 7))) := by
              have hflL1 := LiftStRel_flevel (by otype : Tm env ΓP (.bvar 9)) (by otype : Tm env ΓP (.bvar 15)) (by otype : Tm env ΓP (.bvar 7))
                (by otype : Tm env ΓP (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 17) (.bvar 16) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                  (parSubT (extSubT (.bvar 17)) (S (.bvar 16)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
                  (parSubT (.bvar 17) (.bvar 16) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))) hlst
              have hflL2 := LiftStRel_flevel (by otype : Tm env ΓP (.bvar 9)) (by otype : Tm env ΓP (.bvar 15)) (by otype : Tm env ΓP (.bvar 7))
                (by otype : Tm env ΓP (instT (parSubT (extSubT (.bvar 17)) (S (.bvar 16)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                  (parSubT (.bvar 17) (.bvar 16) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero)) hlst
              orw_ [hflL1, hflL2,
                flevelT_app (by otype) (by otype) (by otype), flevelT_lam (by otype) (by otype) (by otype),
                flevelT_inst_zero (by otype) (by otype) (by otype), ← hfla'_sub]
            have hkaL := krT_app_ne4
              (by otype : Tm env ΓP (liftT (.bvar 9) (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 17) (.bvar 16) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (parSubT (extSubT (.bvar 17)) (S (.bvar 16)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
                (parSubT (.bvar 17) (.bvar 16) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) zero))
              (by otype : Tm env ΓP (.bvar 3)) (by otype : Tm env ΓP (.bvar 7)) hne4L
            have hkaR := krT_of_krRzT_app_norm
              (by otype : Tm env ΓP (liftT (.bvar 9) (instT (parSubT (extSubT (.bvar 17)) (S (.bvar 16)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (parSubT (.bvar 17) (.bvar 16) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) zero))
              (by otype : Tm env ΓP (.bvar 3)) (by otype : Tm env ΓP (.bvar 7)) (by otype)
              (AppCompatAll_elim0
                (by otype : Tm env ΓP (liftT (.bvar 9) (instT (parSubT (extSubT (.bvar 17)) (S (.bvar 16)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                  (parSubT (.bvar 17) (.bvar 16) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) zero))
                (by otype : Tm env ΓP (.bvar 3)) (by otype : Tm env ΓP (.bvar 7))
                (AppCompatAll_liftT (by otype : Tm env ΓP (.bvar 9))
                  (by otype : Tm env ΓP (instT (parSubT (extSubT (.bvar 17)) (S (.bvar 16)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                    (parSubT (.bvar 17) (.bvar 16) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero)) hac_rhs))
            orw_ [hflP, lit_sub 2 2, ifzT_zero] at hkaL; orw_ [hflP, lit_sub 2 2, ifzT_zero] at hkaR
            have happ_eq : Thm env ΓP (krT (appE (liftT (.bvar 9) (tagT 7 3 (pair (tagT 7 4 (pair (parSubT (.bvar 17) (.bvar 16) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (parSubT (extSubT (.bvar 17)) (S (.bvar 16)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
                (parSubT (.bvar 17) (.bvar 16) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) zero) (.bvar 3)) (.bvar 7) =ₒ
                krT (appE (liftT (.bvar 9) (instT (parSubT (extSubT (.bvar 17)) (S (.bvar 16)) b.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (parSubT (.bvar 17) (.bvar 16) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) zero) (.bvar 3)) (.bvar 7)) := by
              orw_ [hkaL, hkaR, hfl_lhs_rhs, hkr_lift]
            orw_ [happ_eq, hkr_lift]; exact hbdR))))
      (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac_lhs hac_rhs)
        (by dsimp only [Γ2] at hkr_eq ⊢; ointro_c hf2; ointro_c hlg
            olift_c hi_dom; olift_c hi_dom; olift_c hkr_eq; olift_c hkr_eq; olift_c hf2
            have hd := Thm.conjE1 (by otype) (by otype) ((hi_dom.mp hf2).mp hlg)
            refine Thm.conjI (by otype) (by otype) ?_ hd
            unfold Case4DomOK at hd ⊢; orw_ [hkr_eq]; exact hd))

/-- Under a small domain `D` (`0 < flevelT e (stγ st)` and `0 < isParamMotiveLamT (krT e st)`),
    `krT (lamE D (appE (liftT 1 e 0) (bvarE 0))) st = lamE (domT D st) (appE (liftT 1 (krT e st) 0) (krT (bvarE 0) (extSt D st)))`. -/
private theorem krT_eta_small_pos {D e st : VExpr}
    (hD : Tm env Γ D) (he : Tm env Γ e) (hst : Tm env Γ st)
    (hace : Thm env Γ (AppCompatAll e))
    (hfle : Thm env Γ (zero <ₒ flevelT e (stγ st)))
    (hposK : Thm env Γ (zero <ₒ isParamMotiveLamT (krT e st))) :
    Thm env Γ (krT (lamE D (appE (liftT (lit 1) e zero) (bvarE zero))) st =ₒ
      lamE (domT D st) (appE (liftT (lit 1) (krT e st) zero) (krT (bvarE zero) (extSt D st)))) := by
  have hγe : Thm env Γ (stγ (extSt D st) =ₒ S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st))) := by
    unfold extSt; orw_ [stγ_pack]
  have hfle1 : Thm env Γ (flevelT (liftT (lit 1) e zero) (stγ (extSt D st)) =ₒ flevelT e (stγ st)) := by
    orw_ [hγe, flevelT_lift1_zero (by otype) (by otype) (by otype)]
  have hfl_body : Thm env Γ (zero <ₒ flevelT (appE (liftT (lit 1) e zero) (bvarE zero)) (stγ (extSt D st))) := by
    unfold appE tagT; orw_ [flevelT_app (by otype) (by otype) (by otype), hfle1]; exact hfle
  have hkr_e1 : Thm env Γ (krT (liftT (lit 1) e zero) (extSt D st) =ₒ liftT (lit 1) (krT e st) zero) :=
    krT_lift1_ext he hD hst
  have hpos_e1 : Thm env Γ (zero <ₒ isParamMotiveLamT (liftT (lit 1) (krT e st) zero)) :=
    isParamMotiveLamT_pos_liftT (litTy 1) (by otype) hposK
  have hkr_body : Thm env Γ (krT (appE (liftT (lit 1) e zero) (bvarE zero)) (extSt D st) =ₒ
      appE (liftT (lit 1) (krT e st) zero) (krT (bvarE zero) (extSt D st))) := by
    have hk := krT_of_krRzT_app_norm (by otype) (bvarETy Obj.zeroTy) (extStTy hD hst) (by otype)
      (AppCompatAll_elim0 (by otype) (bvarETy Obj.zeroTy) (extStTy hD hst) (AppCompatAll_liftT (litTy 1) he hace))
    orw_ [hfle1, ifzT_of_pos (hpos := hfle), hkr_e1] at hk
    orw_ [hk]
    refine cases_zero_succ (by otype : Tm env Γ (sub (lit 2) (flevelT (bvarE zero) (stγ (extSt D st))))) (by otype) ?_ ?_
    · ointro_c hz; olift_c hpos_e1; olift_c hγe
      let Γz := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
      have hfb0 : Thm env Γz (flevelT (bvarE zero) (stγ (extSt D.lift st.lift)) =ₒ sub (flevelT D.lift (stγ st.lift)) (lit 1)) := by
        unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγe, flevelT_bvar0, nthLvlT_zero_cons]
      have hge2 : Thm env Γz (lit 2 ≤ₒ sub (flevelT D.lift (stγ st.lift)) (lit 1)) := by orw_ [← hfb0]; exact hz
      have hpos_s := lt_of_lt_of_le Obj.zeroTy (litTy 2) (by otype) (lit_lt (by decide : 0 < 2)) hge2
      have hsub_pos := zero_lt_sub1_of_ge2 (by otype) hge2
      have hvl_b0 : Thm env Γz (krLevelT (bvarE zero) (extSt D.lift st.lift) =ₒ param0Code) := by
        unfold extSt; orw_ [krLevelT_bvar, stγ_pack, stV_pack, nthLvlT_zero_cons, ifzT_of_pos (hpos := hsub_pos), nthExprT_zero_cons]
      orw_ [hz, ifzT_zero, applyLargeT_of_pos (by otype) (by otype) (by otype) hpos_e1, hvl_b0, instL1T_param0 (by otype)]
    · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]
  have hl := krT_lam hD (by otype : Tm env Γ (appE (liftT (lit 1) e zero) (bvarE zero))) hst
  unfold domT; orw_ [hl, ← hγe, ifzT_of_pos (hpos := hfl_body), hkr_body]

private theorem rzT_eta_small {D e st : VExpr}
    (hD : Tm env Γ D) (he : Tm env Γ e) (hst : Tm env Γ st)
    (hace : Thm env Γ (AppCompatAll e))
    (hfle : Thm env Γ (flevelT e (stγ st) =ₒ lit 2)) :
    Thm env Γ (rzT (lamE D (appE (liftT (lit 1) e zero) (bvarE zero))) st =ₒ
      lamE (domT D st) (appE (liftT (lit 1) (rzT e st) zero) (krT (bvarE zero) (extSt D st)))) := by
  have hγe : Thm env Γ (stγ (extSt D st) =ₒ S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st))) := by
    unfold extSt; orw_ [stγ_pack]
  have hfle1 : Thm env Γ (flevelT (liftT (lit 1) e zero) (stγ (extSt D st)) =ₒ lit 2) := by
    orw_ [hγe, flevelT_lift1_zero (by otype) (by otype) (by otype), hfle]
  have hfl_body : Thm env Γ (flevelT (appE (liftT (lit 1) e zero) (bvarE zero)) (stγ (extSt D st)) =ₒ lit 2) := by
    unfold appE tagT; orw_ [flevelT_app (by otype) (by otype) (by otype), hfle1]
  have hrz_e1 : Thm env Γ (rzT (liftT (lit 1) e zero) (extSt D st) =ₒ liftT (lit 1) (rzT e st) zero) :=
    rzT_lift1_ext he hD hst
  have hrz_body : Thm env Γ (rzT (appE (liftT (lit 1) e zero) (bvarE zero)) (extSt D st) =ₒ
      appE (liftT (lit 1) (rzT e st) zero) (krT (bvarE zero) (extSt D st))) := by
    have hr := rzT_of_krRzT_app_norm (by otype) (bvarETy Obj.zeroTy) (extStTy hD hst) (by otype)
      (AppCompatAll_elim0 (by otype) (bvarETy Obj.zeroTy) (extStTy hD hst) (AppCompatAll_liftT (litTy 1) he hace))
    orw_ [hfle1, lit_sub 2 1, hrz_e1] at hr
    rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl] at hr
    orw_ [ifzT_succ, ifzT_succ] at hr; exact hr
  have hl := rzT_lam hD (by otype : Tm env Γ (appE (liftT (lit 1) e zero) (bvarE zero))) hst
  unfold domT; orw_ [hl, ← hγe, hfl_body, lit_sub 2 1, hrz_body]
  rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]

private theorem krLevelT_eta_small {D e st : VExpr}
    (hD : Tm env Γ D) (he : Tm env Γ e) (hst : Tm env Γ st)
    (hace : Thm env Γ (AppCompatAll e))
    (hfle : Thm env Γ (flevelT e (stγ st) =ₒ lit 2)) :
    Thm env Γ (krLevelT (lamE D (appE (liftT (lit 1) e zero) (bvarE zero))) st =ₒ krLevelT e st) := by
  have hγe : Thm env Γ (stγ (extSt D st) =ₒ S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st))) := by
    unfold extSt; orw_ [stγ_pack]
  have hfle1 : Thm env Γ (flevelT (liftT (lit 1) e zero) (stγ (extSt D st)) =ₒ lit 2) := by
    orw_ [hγe, flevelT_lift1_zero (by otype) (by otype) (by otype), hfle]
  have hfl_body : Thm env Γ (flevelT (appE (liftT (lit 1) e zero) (bvarE zero)) (stγ (extSt D st)) =ₒ lit 2) := by
    unfold appE tagT; orw_ [flevelT_app (by otype) (by otype) (by otype), hfle1]
  have hvl_e1 : Thm env Γ (krLevelT (liftT (lit 1) e zero) (extSt D st) =ₒ krLevelT e st) :=
    krLevelT_lift1_ext he hD hst
  have hvl_body : Thm env Γ (krLevelT (appE (liftT (lit 1) e zero) (bvarE zero)) (extSt D st) =ₒ krLevelT e st) := by
    have hv := krLevelT_of_krRzT_app_norm (by otype) (bvarETy Obj.zeroTy) (extStTy hD hst) (by otype)
      (AppCompatAll_elim0 (by otype) (bvarETy Obj.zeroTy) (extStTy hD hst) (AppCompatAll_liftT (litTy 1) he hace))
    orw_ [hfle1, lit_sub 2 1, hvl_e1] at hv
    rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl] at hv
    orw_ [ifzT_succ, ifzT_succ] at hv; exact hv
  have hl := krLevelT_lam hD (by otype : Tm env Γ (appE (liftT (lit 1) e zero) (bvarE zero))) hst
  orw_ [hl, ← hγe, hfl_body, lit_sub 2 1, hvl_body]
  rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]

set_option maxHeartbeats 16000000 in
private theorem kr_rule_eta {g e D B : VExpr}
    (hg : Tm env Γ g) (he : Tm env Γ e) (hD : Tm env Γ D) (hB : Tm env Γ B)
    (hde : Thm env Γ (BDeriv natT g e e (tagT 7 5 (pair D B))))
    (ihe : Thm env Γ (krSoundP g e e (tagT 7 5 (pair D B)))) :
    Thm env Γ (krSoundP g (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))) e (tagT 7 5 (pair D B))) := by
  unfold krSoundP
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hde; olift_c hde; olift_c hde; olift_c hde; olift_c hde; olift_c hde
  olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
  have ed := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
  have se := krSoundP_elim ihe (by otype : Tm env Γc (.bvar 5))
    (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc (.bvar 1))
  have hrese := se.mp henv
  have hoke := Thm.conjE1 (by otype) (by otype) hrese
  have hnbpe := Thm.conjE2 (by otype) (by otype) hrese
  -- Rewrite parSubT on eta-expansion and `piE D B`
  have hps_eta : Thm env Γc (parSubT (.bvar 3) (.bvar 2) (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift
      (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift zero) zero)))) =ₒ
      lamE (parSubT (.bvar 3) (.bvar 2) D.lift.lift.lift.lift.lift.lift)
        (appE (liftT (lit 1) (parSubT (.bvar 3) (.bvar 2) e.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) := by
    have h1 := parSubT_lam (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
      (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift)
      (by otype : Tm env Γc (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift zero) zero)))
    have h2 := parSubT_app (by otype : Tm env Γc (extSubT (.bvar 3))) (by otype : Tm env Γc (S (.bvar 2)))
      (by otype : Tm env Γc (liftT (lit 1) e.lift.lift.lift.lift.lift.lift zero)) Obj.zeroTy
    have h3 := parSubT_ext_lift1_zero (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
      (by otype : Tm env Γc e.lift.lift.lift.lift.lift.lift)
    have h4 : Thm env Γc (parSubT (extSubT (.bvar 3)) (S (.bvar 2)) zero =ₒ bvarE zero) := by
      have hb := parSubT_bvar (by otype : Tm env Γc (extSubT (.bvar 3))) (by otype : Tm env Γc (S (.bvar 2))) Obj.zeroTy
      unfold bvarE tagT at hb ⊢; rw [lit_zero] at hb ⊢; orw_ [mul_zero, add_zero] at hb
      orw_ [hb, nthBvarT_extSubT_zero (by otype) (by otype)]
      unfold bvarE tagT; rw [lit_zero]; orw_ [mul_zero, add_zero]
    unfold lamE at h1; unfold appE at h2; orw_ [h1, h2, h3, h4]; unfold lamE appE; orefl
  have hpsPi := parSubT_pi (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift)
  unfold piE at hpsPi
  orw_ [hps_eta]
  have hok_ctx := CtxOkTyT_of_EnvData (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) ed
  have hok_pi := bdefeq_okTyT_nat (by otype) (by otype) (by otype) (by otype) hde hok_ctx
  have hpi_cases := okTyT_pi_cases (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift) hok_pi
  have hfe := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 4)) hde ed.hcs ed.hfl).2
  have hfle' : Thm env Γc (S (flevelT (parSubT (.bvar 3) (.bvar 2) e.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1))) =ₒ
      flevelT (parSubT (.bvar 3) (.bvar 2) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 1))) := by
    orw_ [flevelT_parSubT_st ed.hfv,
      flevelT_parSubT_st ed.hfv]; exact hfe
  have hace := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hoke))
  have hcs := ed.hcs; have hfl := ed.hfl; have hle3 := ed.hle3; have hc3 := ed.hc3
  have hc4 := ed.hc4; have hsn := ed.hsn; have hch := ed.hch; have hfv := ed.hfv; have hnsv := ed.hnsv
  dsimp only [Γc] at henv hde hoke hnbpe hpsPi hpi_cases hfe hfle' hace hcs hfl hle3 hc3 hc4 hsn hch hfv hnsv ⊢
  refine Thm.disjEH (by otype) (by otype) (by otype) hpi_cases
    (fun hsubA => by
      -- Subcase A: small domain (`NoLargeSortT D = 0 ∧ okTyT B = 0`)
      onorm_c at hsubA ⊢
      olift_c hde; olift_c hoke; olift_c hnbpe; olift_c hpsPi; olift_c hfe; olift_c hfle'; olift_c hace
      olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn; olift_c hch; olift_c hfv; olift_c hnsv
      let ΓA := (fun {Γ} (_ : Thm env Γ _) => Γ) hsubA
      have hDns := Thm.conjE1 (by otype) (by otype) hsubA
      have hD'ns := NoLargeSortT_parSubT' (θ := .bvar 4) (sh := .bvar 3) hDns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
      have hac1 := AppCompatAll_lam_of_NoLargeSortT
        (by otype : Tm env ΓA (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env ΓA (appE (liftT (lit 1) (parSubT (.bvar 4) (.bvar 3) e.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) hD'ns
      have hγe : Thm env ΓA (stγ (extSt (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) =ₒ
          S (pair (sub (flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) (lit 1)) (stγ (.bvar 2)))) := by
        unfold extSt; orw_ [stγ_pack]
      have hkrPi_ge2 : Thm env ΓA (lit 2 ≤ₒ flevelT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 2)) →ₒ
          krT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) (.bvar 2) =ₒ
            piE (domT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))
              (krT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
                (extSt (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))) := by
        dsimp only [ΓA] at hpsPi ⊢; ointro_c hge2; olift_c hpsPi
        orw_ [hpsPi] at hge2; orw_ [hpsPi]
        orw_ [flevelT_forallE (by otype) (by otype) (by otype)] at hge2
        let Γg := (fun {Γ} (_ : Thm env Γ _) => Γ) hge2
        have hposB := lt_of_lt_of_le Obj.zeroTy (litTy 2) (by otype) (lit_lt (by decide : 0 < 2)) hge2
        have hneB1 : Thm env Γg (zero <ₒ eqzT (flevelT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)
            (S (pair (sub (flevelT (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3))) (lit 1)) (stγ (.bvar 3))))) (lit 1)) :=
          eqzT_pos_of_ne (by otype) (litTy 1) (by dsimp only [Γg] at hge2 ⊢; ointro_c h1; olift_c hge2; orw_ [h1] at hge2; exact not_le_2_1 hge2)
        have h := krT_pi (by otype : Tm env Γg (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γg (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γg (.bvar 3))
        unfold piE at h ⊢; unfold domT; orw_ [ifzT_of_pos (hpos := hposB), ifzT_of_pos (hpos := hneB1)] at h; exact h
      have hnb_pi : Thm env ΓA (zero <ₒ Case4BaseT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift)))) := by
        dsimp only [ΓA] at hpsPi hD'ns ⊢
        refine cases_zero_succ (by otype : Tm env _ (Case4BaseT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))))) (by otype) ?_ ?_
        · ointro_c hz; olift_c hpsPi; olift_c hD'ns; orw_ [hpsPi] at hz
          exact Thm.exfalso ((Case4BaseT_pi_small_false (by otype) (by otype) hD'ns).mp hz) (by otype)
        · ointro_c; ointro_c hS; orw_ [hS]; exact zero_lt_succ (by otype)
      -- Helper: in Case 4 of Subcase A, `0 < isParamMotiveLamT (krT e' st)`, `HygieneT (domT D' st) = 0`, and `HygieneT (krT A' st) = lit 1`!
      have hc4_hyg : Thm env ΓA (flevelT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 2)) =ₒ lit 2 →ₒ
          zero <ₒ isLargeT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 2)) →ₒ
          zero <ₒ isParamMotiveLamT (krT (parSubT (.bvar 4) (.bvar 3) e.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) ∧ₒ
          HygieneT (domT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) =ₒ zero ∧ₒ
          HygieneT (krT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) (.bvar 2)) =ₒ lit 1) := by
        dsimp only [ΓA] at hnbpe hnb_pi hkrPi_ge2 hpsPi hde hcs hfl hle3 hc3 hc4 hsn hfv hnsv ⊢
        ointro_c hf2; ointro_c hlg
        olift_c hnbpe; olift_c hnbpe; olift_c hnb_pi; olift_c hnb_pi
        olift_c hkrPi_ge2; olift_c hkrPi_ge2; olift_c hpsPi; olift_c hpsPi
        olift_c hde; olift_c hde; olift_c hcs; olift_c hcs; olift_c hfl; olift_c hfl
        olift_c hle3; olift_c hle3; olift_c hc3; olift_c hc3; olift_c hc4; olift_c hc4
        olift_c hsn; olift_c hsn; olift_c hfv; olift_c hfv; olift_c hnsv; olift_c hnsv; olift_c hf2
        unfold Case4NonBasePos at hnbpe
        have hres_nb := (hnbpe.mp hf2).mp hlg
        have hpos_e := Thm.conjE1 (by otype) (by otype) ((Thm.conjE1 (by otype) (by otype) hres_nb).mp hnb_pi)
        have hhyg_pi1 := Thm.conjE2 (by otype) (by otype) hres_nb
        let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlg
        have hfl_src : Thm env Γ2 (flevelT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 7) =ₒ lit 2) := by
          orw_ [flevelT_parSubT_st (θ := .bvar 6) (sh := .bvar 5) (γ := .bvar 7) (st := .bvar 4) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hf2; exact hf2
        have hlg_src : Thm env Γ2 (zero <ₒ isLargeT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 7)) := by
          dsimp only [Γ2] at hde hcs hfl hle3 hc3 hc4 hsn hnsv hlg ⊢
          refine cases_zero_succ (by otype : Tm env _ (isLargeT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 7))) (by otype) ?_ ?_
          · ointro_c hsm; olift_c hde; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn; olift_c hnsv; olift_c hlg
            have hns := bdefeq_small_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hde hcs hfl hle3 hc3 hc4 hsn hsm
            have hns' := NoLargeSortT_parSubT' (θ := .bvar 7) (sh := .bvar 6) hns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
            have hsm' := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env _ (stγ (.bvar 5))) hns'
            orw_ [hsm'] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)
          · ointro_c; ointro_c hS; orw_ [hS]; exact zero_lt_succ (by otype)
        have hc4h := bdefeq_Case4HeadT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hde hcs hfl hc4 hlg_src hfl_src
        have hc4h' := Case4HeadT_parSubT (by otype : Tm env Γ2 (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
          (by otype : Tm env Γ2 (.bvar 6)) (by otype : Tm env Γ2 (.bvar 5)) hc4h (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
        orw_ [hpsPi] at hc4h'; orw_ [hpsPi] at hnb_pi
        have hBc4 : Thm env Γ2 (Case4HeadT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift) =ₒ zero) := by
          dsimp only [Γ2] at hc4h' hnb_pi ⊢
          exact Thm.disjEH (by otype) (by otype) (by otype) (Case4HeadT_pi_cases (by otype) (by otype) hc4h')
            (fun hb => by onorm_c at hb ⊢; olift_c hnb_pi; unfold piE tagT at hb; orw_ [hb] at hnb_pi; exact Thm.exfalso (not_lt_zero Obj.zeroTy hnb_pi) (by otype))
            (fun hs => by onorm_c at hs ⊢; exact Thm.conjE2 (by otype) (by otype) hs)
        have hposB := HygieneT_krT_Case4HeadT_pos (by otype) (by otype : Tm env Γ2 (extSt (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))) hBc4
        have hhyg_add := hhyg_pi1
        orw_ [hkrPi_ge2.mp (by orw_ [hf2]; exact le_refl (litTy 2))] at hhyg_add
        unfold piE at hhyg_add
        orw_ [HygieneT_pi (by otype) (by otype)] at hhyg_add
        have hdom_hyg : Thm env Γ2 (HygieneT (domT (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)) =ₒ zero) := by
          dsimp only [Γ2] at hposB hhyg_add ⊢
          refine cases_zero_succ (by otype : Tm env _ (HygieneT (domT (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))) (by otype)
            (by ointro_c hz; exact hz) ?_
          ointro_c; ointro_c hSk; olift_c hposB; olift_c hposB; olift_c hhyg_add; olift_c hhyg_add
          refine cases_zero_succ (by otype : Tm env _ (HygieneT (krT (parSubT (extSubT (.bvar 8)) (S (.bvar 7)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
              (extSt (parSubT (.bvar 8) (.bvar 7) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 6))))) (by otype)
            (by ointro_c hzB; olift_c hposB; orw_ [hzB] at hposB; exact Thm.exfalso (not_lt_zero Obj.zeroTy hposB) (by otype)) ?_
          ointro_c; ointro_c hSm; olift_c hSk; olift_c hSk; olift_c hhyg_add; olift_c hhyg_add
          orw_ [hSk, hSm, succ_add, add_succ] at hhyg_add
          have h1 := (succ_inj (by otype) Obj.zeroTy).mp hhyg_add
          exact Thm.exfalso ((succ_ne_zero (by otype)).mp h1) (by otype)
        exact Thm.conjI (by otype) (by otype) hpos_e (Thm.conjI (by otype) (by otype) hdom_hyg hhyg_pi1)
      -- Assemble `KrCasesOKFull ∧ Case4NonBasePos` for Subcase A
      have hnbp_A : Thm env ΓA (Case4NonBasePos
          (lamE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift)
            (appE (liftT (lit 1) (parSubT (.bvar 4) (.bvar 3) e.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero)))
          (parSubT (.bvar 4) (.bvar 3) e.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) (.bvar 2)) := by
        dsimp only [ΓA] at hc4_hyg hace hfle' ⊢
        unfold Case4NonBasePos; ointro_c hf2; ointro_c hlg
        olift_c hc4_hyg; olift_c hc4_hyg; olift_c hace; olift_c hace; olift_c hfle'; olift_c hfle'; olift_c hf2
        have hc4r := (hc4_hyg.mp hf2).mp hlg
        have hpos_e := Thm.conjE1 (by otype) (by otype) hc4r
        have hdom_hyg := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc4r)
        have hhyg_pi1 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc4r)
        refine Thm.conjI (by otype) (by otype) ?_ hhyg_pi1
        ointro_c _h; olift_c hpos_e; olift_c hdom_hyg; olift_c hace; olift_c hfle'; olift_c hf2
        let Γ3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hpos_e
        have hfle1 : Thm env Γ3 (zero <ₒ flevelT (parSubT (.bvar 7) (.bvar 6) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 5))) := by
          orw_ [hf2] at hfle'; orw_ [(succ_inj (by otype) (litTy 1)).mp hfle']; exact zero_lt_succ Obj.zeroTy
        have hk_eta := krT_eta_small_pos
          (by otype : Tm env Γ3 (parSubT (.bvar 7) (.bvar 6) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ3 (parSubT (.bvar 7) (.bvar 6) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ3 (.bvar 5)) hace hfle1 hpos_e
        exact Thm.conjI (by otype) (by otype)
          (by orw_ [hk_eta]; exact isParamMotiveLamT_pos_of_lam_dom_hyg (by otype) (by otype) hdom_hyg) hpos_e
      refine Thm.conjI (by otype) (by otype) ?_ hnbp_A
      unfold KrCasesOKFull KrCasesOK
      refine Thm.conjI (by otype) (by otype)
        (Thm.conjI (by otype) (by otype)
          (by dsimp only [ΓA] at hac1 hace ⊢; ointro_c _h; olift_c hac1; olift_c hace; exact Thm.conjI (by otype) (by otype) hac1 hace)
        (Thm.conjI (by otype) (by otype) ?_
        (Thm.conjI (by otype) (by otype) ?_ ?_)))
        (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac1 hace) ?_)
      · -- Subcase A, Case 2 (`flevel A' = 2 ∧ isLarge A' = 0`)
        dsimp only [ΓA] at hoke hkrPi_ge2 hfle' hac1 hace hch ⊢
        ointro_c hf2; ointro_c hsm
        olift_c hoke; olift_c hoke; olift_c hkrPi_ge2; olift_c hkrPi_ge2
        olift_c hfle'; olift_c hfle'; olift_c hac1; olift_c hac1; olift_c hace; olift_c hace; olift_c hch; olift_c hch; olift_c hf2
        let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hsm
        unfold KrCasesOKFull KrCasesOK at hoke
        have he2 := ((Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hoke))).mp hf2).mp hsm
        unfold KrCase2OK at he2 ⊢
        have hbd_e := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) he2)
        have hhyg_e := Thm.conjE1 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) hbd_e hch)
        have hpos_e := isParamMotiveLamT_pos_of_hyg (by otype) hhyg_e
        have hfle1 : Thm env Γ2 (zero <ₒ flevelT (parSubT (.bvar 6) (.bvar 5) e.lift.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 4))) := by
          orw_ [hf2] at hfle'; orw_ [(succ_inj (by otype) (litTy 1)).mp hfle']; exact zero_lt_succ Obj.zeroTy
        have hk_eta := krT_eta_small_pos
          (by otype : Tm env Γ2 (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (parSubT (.bvar 6) (.bvar 5) e.lift.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ2 (.bvar 4)) hace hfle1 hpos_e
        have hk_pi := hkrPi_ge2.mp (by orw_ [hf2]; exact le_refl (litTy 2))
        refine Thm.conjI (by otype) (by otype) hac1 (Thm.conjI (by otype) (by otype) hace ?_)
        orw_ [hk_eta, hk_pi]; orw_ [hk_pi] at hbd_e
        exact BDeriv_eta_dom (by otype) (by otype) (by otype) (by otype) (by otype) hbd_e
      · -- Subcase A, Case 3 (`flevel A' = 3`)
        dsimp only [ΓA] at hoke hkrPi_ge2 hpsPi hfle' hace hch hde hcs hfl hc3 hfv hnsv ⊢
        ointro_c hf3
        olift_c hoke; olift_c hkrPi_ge2; olift_c hpsPi; olift_c hfle'; olift_c hace; olift_c hch
        olift_c hde; olift_c hcs; olift_c hfl; olift_c hc3; olift_c hfv; olift_c hnsv
        let ΓA3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
        unfold KrCasesOKFull KrCasesOK at hoke
        have he3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hoke)))).mp hf3
        unfold KrCase3OK at he3 ⊢
        have hvl_le1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) he3)
        have hfd := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) he3))
        have hbd_kr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) he3)))
        have hbd_rz := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) he3)))
        have hfle2 : Thm env ΓA3 (flevelT (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3)) =ₒ lit 2) := by
          orw_ [hf3] at hfle'; exact (succ_inj (by otype) (litTy 2)).mp hfle'
        have hfle_pos : Thm env ΓA3 (zero <ₒ flevelT (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3))) := by
          orw_ [hfle2]; exact lit_lt (by decide : 0 < 2)
        have hhyg_e := Thm.conjE1 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) hbd_kr hch)
        have hpos_e := isParamMotiveLamT_pos_of_hyg (by otype) hhyg_e
        have hk_eta := krT_eta_small_pos
          (by otype : Tm env ΓA3 (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env ΓA3 (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env ΓA3 (.bvar 3)) hace hfle_pos hpos_e
        have hrz_eta := rzT_eta_small
          (by otype : Tm env ΓA3 (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env ΓA3 (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env ΓA3 (.bvar 3)) hace hfle2
        have hvl_eta := krLevelT_eta_small
          (by otype : Tm env ΓA3 (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env ΓA3 (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env ΓA3 (.bvar 3)) hace hfle2
        have hk_pi := hkrPi_ge2.mp (by orw_ [hf3]; exact lit_le (by decide : 2 ≤ 3))
        have hfd_pi : Thm env ΓA3 (FamDomsOK (.bvar 7) (piE (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
            (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 3)) := by
          unfold piE; orw_ [← hpsPi]; exact hfd
        have hexD := (FamDomsOK_head_pi (by otype) (by otype) (by otype) (by otype) hch hfd_pi).2.2
        have hdom_hyg : Thm env ΓA3 (HygieneT (domT (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)) =ₒ zero) := by
          dsimp only [ΓA3] at hexD hch ⊢
          refine Thm.exEHT (by otype) (by otype) hexD (fun _ hw => ?_)
          onorm_c at hw ⊢; olift_c hch; olift_c hch
          exact Thm.conjE1 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw) hch)
        have hdom_inst := instL1T_self_of_HygieneT (by otype) (by otype : Tm env ΓA3 (krLevelT (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))) hdom_hyg
        have hbd_kr_res : Thm env ΓA3 (BDeriv natT (.bvar 7)
            (krT (lamE (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
              (appE (liftT (lit 1) (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) (.bvar 3))
            (krT (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))
            (instL1T (krT (parSubT (.bvar 5) (.bvar 4) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 3))
              (krLevelT (lamE (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
                (appE (liftT (lit 1) (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) (.bvar 3)))) := by
          orw_ [hvl_eta, hk_eta, hk_pi, instL1T_pi, hdom_inst]
          orw_ [hk_pi, instL1T_pi, hdom_inst] at hbd_kr
          exact BDeriv_eta_dom (by otype) (by otype) (by otype) (by otype) (by otype) hbd_kr
        have hbd_rz_e : Thm env ΓA3 (BDeriv natT (.bvar 7)
            (rzT (lamE (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
              (appE (liftT (lit 1) (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) (.bvar 3))
            (rzT (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3))
            (rzFamTyT (parSubT (.bvar 5) (.bvar 4) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 3)
              (krT (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)))) := by
          have hrf := rzFamTyT_pi (by otype : Tm env ΓA3 (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
            (by otype : Tm env ΓA3 (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift))
            (by otype : Tm env ΓA3 (.bvar 3))
            (by otype : Tm env ΓA3 (krT (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)))
          unfold piE at hrf
          orw_ [hrz_eta, hpsPi, hrf]
          orw_ [hpsPi, hrf] at hbd_rz
          exact BDeriv_eta_dom (by otype) (by otype) (by otype) (by otype) (by otype) hbd_rz
        have hlfA : Thm env ΓA3 (isLargeFamT (parSubT (.bvar 5) (.bvar 4) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift))) =ₒ zero) := by
          have hf3_src : Thm env ΓA3 (flevelT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 6) =ₒ lit 3) := by
            orw_ [flevelT_parSubT_st (θ := .bvar 5) (sh := .bvar 4) (γ := .bvar 6) (st := .bvar 3) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hf3; exact hf3
          exact isLargeFamT_parSubT' (θ := .bvar 5) (sh := .bvar 4)
            (bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hde hcs hfl hc3 hf3_src)
            (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
        have hbd_kr_res' := hbd_kr_res
        orw_ [hvl_eta] at hbd_kr_res'
        have hbd_kr_sym := BDeriv.symm (by otype) (by otype) (by otype) (by otype) hbd_kr_res'
        have hbd_rz_res := BDeriv_transport_rzFamTyT (by otype) (by otype) (by otype) (by otype)
          (by otype) (by otype) (by otype) (by otype) hlfA hch hfd hvl_le1 hbd_kr_sym hbd_rz_e
        exact Thm.conjI (by otype) (by otype) hvl_eta
          (Thm.conjI (by otype) (by otype) (by orw_ [hvl_eta]; exact hvl_le1)
          (Thm.conjI (by otype) (by otype) hfd
          (Thm.conjI (by otype) (by otype) hbd_kr_res hbd_rz_res)))
      · -- Subcase A, Case 4 (`flevel A' = 2 ∧ 0 < isLarge A'`)
        dsimp only [ΓA] at hoke hc4_hyg hkrPi_ge2 hfle' hace hnb_pi hpsPi hD'ns ⊢
        ointro_c hf2; ointro_c hlg
        olift_c hoke; olift_c hoke; olift_c hc4_hyg; olift_c hc4_hyg
        olift_c hkrPi_ge2; olift_c hkrPi_ge2; olift_c hfle'; olift_c hfle'
        olift_c hace; olift_c hace; olift_c hnb_pi; olift_c hnb_pi; olift_c hpsPi; olift_c hpsPi; olift_c hD'ns; olift_c hD'ns; olift_c hf2
        let Γ4 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlg
        unfold KrCasesOKFull KrCasesOK at hoke
        have he4 := ((Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hoke)))).mp hf2).mp hlg
        unfold KrCase4OK at he4 ⊢; onorm_c
        have he4_v := Thm.conjE1 (by otype) (by otype) he4
        have hc4_e := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) he4)
        have hc4r := (hc4_hyg.mp hf2).mp hlg
        have hpos_e := Thm.conjE1 (by otype) (by otype) hc4r
        have hdom_hyg := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc4r)
        have hfle1 : Thm env Γ4 (zero <ₒ flevelT (parSubT (.bvar 6) (.bvar 5) e.lift.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 4))) := by
          orw_ [hf2] at hfle'; orw_ [(succ_inj (by otype) (litTy 1)).mp hfle']; exact zero_lt_succ Obj.zeroTy
        have hk_eta := krT_eta_small_pos
          (by otype : Tm env Γ4 (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ4 (parSubT (.bvar 6) (.bvar 5) e.lift.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ4 (.bvar 4)) hace hfle1 hpos_e
        have hk_pi := hkrPi_ge2.mp (by orw_ [hf2]; exact le_refl (litTy 2))
        have hc4_vac : Thm env Γ4 (Case4AppCompat (.bvar 8)
            (lamE (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift)
              (appE (liftT (lit 1) (parSubT (.bvar 6) (.bvar 5) e.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero)))
            (parSubT (.bvar 6) (.bvar 5) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 4)) := by
          dsimp only [Γ4] at hpsPi hD'ns ⊢
          unfold Case4AppCompat
          ointro_c; ointro_c; ointro_c; ointro_c _h; ointro_c _h; ointro_c hcb
          olift_c hpsPi; olift_c hpsPi; olift_c hpsPi; olift_c hpsPi; olift_c hpsPi; olift_c hpsPi
          olift_c hD'ns; olift_c hD'ns; olift_c hD'ns; olift_c hD'ns; olift_c hD'ns; olift_c hD'ns
          let Γcb := (fun {Γ} (_ : Thm env Γ _) => Γ) hcb
          have hlf := liftT_forallE (by otype : Tm env Γcb (.bvar 5))
            (by otype : Tm env Γcb (parSubT (.bvar 12) (.bvar 11) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
            (by otype : Tm env Γcb (parSubT (extSubT (.bvar 12)) (S (.bvar 11)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) Obj.zeroTy
          orw_ [hpsPi, hlf] at hcb
          have hnsL : Thm env Γcb (NoLargeSortT (liftT (.bvar 5) (parSubT (.bvar 12) (.bvar 11) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) =ₒ zero) := by
            orw_ [NoLargeSortT_liftT]; exact hD'ns
          have hnb := Case4BaseT_pi_small_false (by otype)
            (by otype : Tm env Γcb (liftT (.bvar 5) (parSubT (extSubT (.bvar 12)) (S (.bvar 11)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (S zero))) hnsL
          unfold piE at hnb; exact Thm.exfalso (hnb.mp hcb) (by otype)
        refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) hc4_vac hc4_e)
        dsimp only [Γ4] at he4_v hk_eta hk_pi hdom_hyg ⊢
        ointro_c; ointro_c hlv
        olift_c he4_v; olift_c he4_v; olift_c hk_eta; olift_c hk_eta; olift_c hk_pi; olift_c hk_pi; olift_c hdom_hyg; olift_c hdom_hyg
        let Γv := (fun {Γ} (_ : Thm env Γ _) => Γ) hlv
        have sv := Thm.allE he4_v (by otype : Tm env Γv (.bvar 1)); onorm_c at sv
        have hbd_v := sv.mp hlv
        have hdi := instL1T_self_of_HygieneT (by otype) (by otype : Tm env Γv (.bvar 1)) hdom_hyg
        have hkb0_inst : Thm env Γv (instL1T (krT (bvarE zero) (extSt (parSubT (.bvar 8) (.bvar 7) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 6))) (.bvar 1) =ₒ
            krT (bvarE zero) (extSt (parSubT (.bvar 8) (.bvar 7) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 6))) := by
          have hkb0 : Thm env Γv (krT (bvarE zero) (extSt (parSubT (.bvar 8) (.bvar 7) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 6)) =ₒ
              ifzT (sub (flevelT (parSubT (.bvar 8) (.bvar 7) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 6))) (lit 1)) trueIT (bvarE zero)) := by
            unfold extSt; orw_ [krT_bvar, stγ_pack, stK_pack, stSh_pack, nthLvlT_zero_cons, nthBvarT_zero_cons]
          orw_ [hkb0]
          refine cases_zero_succ (by otype : Tm env Γv (sub (flevelT (parSubT (.bvar 8) (.bvar 7) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 6))) (lit 1))) (by otype) ?_ ?_
          · ointro_c hz; orw_ [hz, ifzT_zero, instL1T_trueIT]
          · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ, instL1T_bvar]
        orw_ [hk_eta, hk_pi, instL1T_lam, instL1T_app, instL1T_liftT, instL1T_pi, hdi, hkb0_inst]
        orw_ [hk_pi, instL1T_pi, hdi] at hbd_v
        exact BDeriv_eta_dom (by otype) (by otype) (by otype) (by otype) (by otype) hbd_v
      · -- Subcase A, `Case4DomOK`
        dsimp only [ΓA] at hc4_hyg hace hfle' ⊢
        ointro_c hf2; ointro_c hlg
        olift_c hc4_hyg; olift_c hc4_hyg; olift_c hace; olift_c hace; olift_c hfle'; olift_c hfle'; olift_c hf2
        let Γ4 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlg
        have hc4r := (hc4_hyg.mp hf2).mp hlg
        have hpos_e := Thm.conjE1 (by otype) (by otype) hc4r
        have hdom_hyg := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc4r)
        have hfle1 : Thm env Γ4 (zero <ₒ flevelT (parSubT (.bvar 6) (.bvar 5) e.lift.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 4))) := by
          orw_ [hf2] at hfle'; orw_ [(succ_inj (by otype) (litTy 1)).mp hfle']; exact zero_lt_succ Obj.zeroTy
        have hk_eta := krT_eta_small_pos
          (by otype : Tm env Γ4 (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ4 (parSubT (.bvar 6) (.bvar 5) e.lift.lift.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γ4 (.bvar 4)) hace hfle1 hpos_e
        exact Thm.conjI (by otype) (by otype)
          (Case4DomOK_of_pos (by otype) (by otype) (by orw_ [hk_eta]; exact isParamMotiveLamT_pos_of_lam_dom_hyg (by otype) (by otype) hdom_hyg))
          (Case4DomOK_of_pos (by otype) (by otype) hpos_e))
    (fun hsubB => by
      -- Subcase B: large domain (`isLargeFamT D = 0 ∧ NoLargeSortT B = 0`) → `Case4BaseT (piE D B) = 0`!
      onorm_c at hsubB ⊢
      olift_c henv; olift_c hde; olift_c hoke; olift_c hpsPi; olift_c hfe; olift_c hfle'; olift_c hace
      olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn; olift_c hch; olift_c hfv; olift_c hnsv
      let ΓB := (fun {Γ} (_ : Thm env Γ _) => Γ) hsubB
      have hDlf := Thm.conjE1 (by otype) (by otype) hsubB
      have hDlg := isLargeFamT_isLargeT_pos (by otype) (by otype : Tm env ΓB (.bvar 5)) hDlf
      have hDfl3 := isLargeFamT_flevel_three (by otype) (by otype : Tm env ΓB (.bvar 5)) hDlf
      have hpi_le3 := bdefeq_flevel_le3_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env ΓB (.bvar 5)) hde hcs hfl hle3
      have hpi_ge1 : Thm env ΓB (lit 1 ≤ₒ flevelT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift)) (.bvar 5)) := by
        orw_ [← hfe]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
      have hpi_fl2 : Thm env ΓB (flevelT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift)) (.bvar 5) =ₒ lit 2) := by
        dsimp only [ΓB] at hpi_le3 hde hcs hfl hle3 hc3 hc4 hsn hpi_ge1 hDlg ⊢
        exact Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 3) hpi_le3)
          (fun hf3 => by
            onorm_c at hf3 ⊢
            olift_c hde; olift_c hcs; olift_c hfl; olift_c hc3; olift_c hDlg
            let Γf3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
            have hlf := bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hde hcs hfl hc3 hf3
            have hlf_p := isLargeFamT_pi (by otype : Tm env Γf3 D.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γf3 B.lift.lift.lift.lift.lift.lift.lift.lift)
            unfold piE at hlf_p; orw_ [hlf_p] at hlf
            have hDsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γf3 (.bvar 6)) (add_eq_zero_both' (by otype) (by otype) hlf).1
            orw_ [hDsm] at hDlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hDlg) (by otype))
          (fun hlt3 => by
            onorm_c at hlt3 ⊢
            olift_c hde; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn; olift_c hpi_ge1; olift_c hDlg
            exact Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 2) (le_of_succ_le_succ (by otype) (litTy 2) hlt3))
              (fun hf2 => hf2)
              (fun hlt2 => by
                onorm_c at hlt2 ⊢
                olift_c hde; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn; olift_c hpi_ge1; olift_c hDlg
                let Γlt2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlt2
                have hf1 := le_antisymm (by otype) (litTy 1) (le_of_succ_le_succ (by otype) (litTy 1) hlt2) hpi_ge1
                have hsm_pi := isLargeT_zero_of_flevel_le1
                  (by otype : Tm env Γlt2 (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
                  (by otype : Tm env Γlt2 (.bvar 7)) (by orw_ [hf1, lit_sub 1 1])
                have hns_pi := bdefeq_small_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hde hcs hfl hle3 hc3 hc4 hsn hsm_pi
                have hns_p := NoLargeSortT_pi (by otype : Tm env Γlt2 D.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                  (by otype : Tm env Γlt2 B.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                unfold piE at hns_p; orw_ [hns_p] at hns_pi
                have hDsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γlt2 (.bvar 7)) (add_eq_zero_both' (by otype) (by otype) hns_pi).1
                orw_ [hDsm] at hDlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hDlg) (by otype)))
      have hpi_lg : Thm env ΓB (zero <ₒ isLargeT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift)) (.bvar 5)) := by
        orw_ [flevelT_forallE] at hpi_fl2
        have hlg_p := isLargeT_pi (by otype : Tm env ΓB D.lift.lift.lift.lift.lift.lift.lift)
          (by otype : Tm env ΓB B.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env ΓB (.bvar 5))
        unfold piE at hlg_p; orw_ [hlg_p, hpi_fl2, lit_sub 2 1]
        rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_of_pos (hpos := hDlg)]; exact zero_lt_succ Obj.zeroTy
      have hc4h := bdefeq_Case4HeadT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hde hcs hfl hc4 hpi_lg hpi_fl2
      have hcb : Thm env ΓB (Case4BaseT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift)) =ₒ zero) := by
        dsimp only [ΓB] at hc4h hDlg ⊢
        exact Thm.disjEH (by otype) (by otype) (by otype) (Case4HeadT_pi_cases (by otype) (by otype) hc4h)
          (fun hb => hb)
          (fun hstep => by
            onorm_c at hstep ⊢; olift_c hDlg
            have hDsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env _ (.bvar 6)) (Thm.conjE1 (by otype) (by otype) hstep)
            orw_ [hDsm] at hDlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hDlg) (by otype))
      have hpi_cl := Case4BaseT_closed_parSubT (by otype) (by otype : Tm env ΓB (.bvar 4)) (by otype : Tm env ΓB (.bvar 3)) hcb
      have hD_cl : Thm env ΓB (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift =ₒ D.lift.lift.lift.lift.lift.lift.lift) := by
        orw_ [hpsPi] at hpi_cl; exact (piE_inj (by otype) (by otype) (by otype) (by otype) hpi_cl).1
      obtain ⟨_, hu2, hcb_disj⟩ := Case4BaseT_elim (by otype) hcb
      have hD_mot : Thm env ΓB (D.lift.lift.lift.lift.lift.lift.lift =ₒ
          motiveTyT (div 7 (snd (div 7 (fst (div 7 (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift)))))))) := by
        have h1 := Case4BaseT_fst_div7 (by otype : Tm env ΓB (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) hcb
        have hfpi := fst_div7_pi (by otype : Tm env ΓB D.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env ΓB B.lift.lift.lift.lift.lift.lift.lift)
        unfold piE at hfpi; exact otrans (osymm hfpi) h1
      have hpi_fl2' : Thm env ΓB (flevelT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 2)) =ₒ lit 2) := by
        orw_ [flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), hpi_fl2]
      have hpi_lg' : Thm env ΓB (zero <ₒ isLargeT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 2))) := by
        orw_ [hpi_cl]; exact Thm.conjE2 (by otype) (by otype) (Case4BaseT_flevel2_isLarge_pos (by otype) (by otype) hcb)
      have hedB := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
      have hfle_all := Thm.conjE1 (by otype) (by otype) (bdefeq_Case4_flevel1_lift (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        (by otype) (by otype) (by otype) hedB hde hpi_fl2 hpi_lg)
      -- `AppCompatAll (eta D' e')` via `AppCompatAll_eta_large`!
      have hac1 : Thm env ΓB (AppCompatAll (lamE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift)
          (appE (liftT (lit 1) (parSubT (.bvar 4) (.bvar 3) e.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero)))) := by
        refine AppCompatAll_eta_large (by otype) (by otype) ?_ ?_ ?_ (by onorm_c at hfle_all ⊢; exact hfle_all) hace
        · dsimp only [ΓB] at hD_cl hD_mot hu2 ⊢; ointro_c; ointro_c; olift_c hD_cl; olift_c hD_cl; olift_c hD_mot; olift_c hD_mot; olift_c hu2; olift_c hu2
          orw_ [hD_cl, hD_mot, liftT_motiveTyT, isLargeT_motiveTyT_u2 (by otype) (by otype : Tm env _ (.bvar 0)) hu2]; exact zero_lt_succ Obj.zeroTy
        · dsimp only [ΓB] at hD_cl hD_mot hu2 ⊢; ointro_c; ointro_c; olift_c hD_cl; olift_c hD_cl; olift_c hD_mot; olift_c hD_mot; olift_c hu2; olift_c hu2
          orw_ [hD_cl, hD_mot, liftT_motiveTyT]; exact flevelT_motiveTyT_u2 (by otype) (by otype) hu2
        · dsimp only [ΓB] at hD_cl hD_mot hu2 ⊢; ointro_c; ointro_c; olift_c hD_cl; olift_c hD_cl; olift_c hD_mot; olift_c hD_mot; olift_c hu2; olift_c hu2
          orw_ [hD_cl, hD_mot, liftT_motiveTyT]; exact krT_motiveTyT_u2 (by otype) (by otype) hu2
      -- Extract `hoke` Case 4 + `Case4DomOK e' st`
      unfold KrCasesOKFull KrCasesOK at hoke
      have he4 := ((Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hoke)))).mp hpi_fl2').mp hpi_lg'
      have hdom_e := Thm.conjE1 (by otype) (by otype) (((Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hoke)).mp hpi_fl2').mp hpi_lg')
      unfold KrCase4OK at he4
      have he4_v := Thm.conjE1 (by otype) (by otype) he4
      have hc4_e := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) he4)
      -- Prove the 3 Case 4 goals for `eta D' e'` by splitting on `mod 7 e' = 4` vs `≠ 4` (and `isParamMotiveLamT (krT e' st) = 0` vs `> 0`)
      have hsubB_core : Thm env ΓB (
          (∀ₒ v, le1T v =ₒ zero →ₒ
            BDeriv natT (.bvar 7)
              (instL1T (krT (lamE (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
                (appE (liftT (lit 1) (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) (.bvar 3)) v)
              (instL1T (krT (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)) v)
              (instL1T (krT (parSubT (.bvar 5) (.bvar 4) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 3)) v)) ∧ₒ
          Case4AppCompat (.bvar 6)
            (lamE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift)
              (appE (liftT (lit 1) (parSubT (.bvar 4) (.bvar 3) e.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero)))
            (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) (.bvar 2) ∧ₒ
          Case4DomOK (lamE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift)
            (appE (liftT (lit 1) (parSubT (.bvar 4) (.bvar 3) e.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) (.bvar 2)) := by
        dsimp only [ΓB] at hcb hcb_disj hpi_cl hD_cl hD_mot hu2 hfle_all he4_v hc4_e hdom_e ⊢
        refine cases_zero_succ (by otype : Tm env _ (eqzT (mod 7 (parSubT (.bvar 4) (.bvar 3) e.lift.lift.lift.lift.lift.lift.lift)) (lit 4))) (by otype) ?_ ?_
        · -- `mod 7 e' = 4`: `krT_eta_large_lam` + `krT_app_eta_large_lam` give exact equality with `e'`!
          ointro_c hm4z
          olift_c hcb; olift_c hpi_cl; olift_c hD_cl; olift_c hD_mot; olift_c hu2; olift_c he4_v; olift_c hc4_e; olift_c hdom_e
          let Γm4 := (fun {Γ} (_ : Thm env Γ _) => Γ) hm4z
          have hm4 := eq_of_eqzT_eq_zero (by otype) (litTy 4) hm4z
          have he_eq := expr_decomp_lam (by otype : Tm env Γm4 (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift)) hm4
          have hcb0 : Thm env Γm4 (Case4BaseT (liftT zero (parSubT (.bvar 5) (.bvar 4) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift))) zero) =ₒ zero) := by
            orw_ [liftT_zero_n, hpi_cl]; exact hcb
          have sc0 := Thm.allE (Thm.allE (Thm.allE hc4_e Obj.zeroTy) (by otype : Tm env Γm4 (.bvar 7))) (by otype : Tm env Γm4 (.bvar 3))
          onorm_c at sc0
          have hc0 := (Thm.conjE1 (by otype) (by otype) (((sc0.mp (CtxExtRel_zero (by otype))).mp (LiftStRel_zero (by otype))).mp hcb0)).mp
            (by orw_ [liftT_zero_n]; exact hm4)
          orw_ [liftT_zero_n] at hc0
          have hlg0 := Thm.conjE1 (by otype) (by otype) hc0
          have hfl0 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc0)
          have hkr0 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc0)
          have hkr_eq : Thm env Γm4 (krT (lamE (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift)
              (appE (liftT (lit 1) (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) (.bvar 3) =ₒ
              krT (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)) := by
            have h1 := krT_eta_large_lam (by otype : Tm env Γm4 (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
              (by otype : Tm env Γm4 (fst (div 7 (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift))))
              (by otype : Tm env Γm4 (snd (div 7 (parSubT (.bvar 5) (.bvar 4) e.lift.lift.lift.lift.lift.lift.lift.lift)))) (by otype : Tm env Γm4 (.bvar 3))
              hlg0 (by orw_ [hD_cl, hD_mot]; exact flevelT_motiveTyT_u2 (by otype) (by otype) hu2) hfl0
              (by orw_ [hD_cl, hD_mot, krT_motiveTyT_u2 (by otype) (by otype : Tm env Γm4 (.bvar 3)) hu2, hkr0])
            orw_ [← he_eq] at h1; exact h1
          refine Thm.conjI (by otype) (by otype) (by orw_ [hkr_eq]; exact he4_v)
            (Thm.conjI (by otype) (by otype) ?_ (by unfold Case4DomOK at hdom_e ⊢; orw_ [hkr_eq]; exact hdom_e))
          -- `Case4AppCompat` via `krT_app_eta_large_lam`
          dsimp only [Γm4] at hc4_e hD_cl hD_mot hu2 hkr_eq he_eq hlg0 hfl0 ⊢
          unfold Case4AppCompat at hc4_e ⊢
          ointro_c; ointro_c; ointro_c; ointro_c hctx; ointro_c hlst; ointro_c hcb'
          olift_c hc4_e; olift_c hc4_e; olift_c hc4_e; olift_c hc4_e; olift_c hc4_e; olift_c hc4_e
          olift_c hD_cl; olift_c hD_cl; olift_c hD_cl; olift_c hD_cl; olift_c hD_cl; olift_c hD_cl
          olift_c hD_mot; olift_c hD_mot; olift_c hD_mot; olift_c hD_mot; olift_c hD_mot; olift_c hD_mot
          olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2
          olift_c hkr_eq; olift_c hkr_eq; olift_c hkr_eq; olift_c hkr_eq; olift_c hkr_eq; olift_c hkr_eq
          olift_c he_eq; olift_c he_eq; olift_c he_eq; olift_c he_eq; olift_c he_eq; olift_c he_eq
          olift_c hlg0; olift_c hlg0; olift_c hlg0; olift_c hlg0; olift_c hlg0; olift_c hlg0
          olift_c hfl0; olift_c hfl0; olift_c hfl0; olift_c hfl0; olift_c hfl0; olift_c hfl0
          olift_c hctx; olift_c hctx; olift_c hlst
          let Γm4c := (fun {Γ} (_ : Thm env Γ _) => Γ) hcb'
          have hlift_eta : Thm env Γm4c (liftT (.bvar 5) (lamE (parSubT (.bvar 11) (.bvar 10) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
              (appE (liftT (lit 1) (parSubT (.bvar 11) (.bvar 10) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) zero =ₒ
              lamE (liftT (.bvar 5) (parSubT (.bvar 11) (.bvar 10) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero)
                (appE (liftT (lit 1) (liftT (.bvar 5) (parSubT (.bvar 11) (.bvar 10) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) zero) (bvarE zero))) := by
            have hcomm := liftT_liftT_comm (by otype : Tm env Γm4c (.bvar 5)) (by otype : Tm env Γm4c (parSubT (.bvar 11) (.bvar 10) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy)
            rw [show S zero = lit 1 from rfl] at hcomm
            unfold lamE appE tagT
            orw_ [liftT_lam]
            rw [show S zero = lit 1 from rfl]
            orw_ [liftT_app, ← hcomm, liftT_bvarE_lt (by otype : Tm env Γm4c (.bvar 5)) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy)]
          have hkrL : Thm env Γm4c (krT (liftT (.bvar 5) (lamE (parSubT (.bvar 11) (.bvar 10) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
              (appE (liftT (lit 1) (parSubT (.bvar 11) (.bvar 10) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) zero) (.bvar 3) =ₒ
              krT (liftT (.bvar 5) (parSubT (.bvar 11) (.bvar 10) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 3)) := by
            orw_ [LiftStRel_kr (by otype : Tm env Γm4c (.bvar 5)) (by otype : Tm env Γm4c (.bvar 9)) (by otype : Tm env Γm4c (.bvar 3))
              (by otype : Tm env Γm4c (lamE (parSubT (.bvar 11) (.bvar 10) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (appE (liftT (lit 1) (parSubT (.bvar 11) (.bvar 10) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero)))) hlst,
              LiftStRel_kr (by otype : Tm env Γm4c (.bvar 5)) (by otype : Tm env Γm4c (.bvar 9)) (by otype : Tm env Γm4c (.bvar 3))
              (by otype : Tm env Γm4c (parSubT (.bvar 11) (.bvar 10) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) hlst, hkr_eq]
          have sc := Thm.allE (Thm.allE (Thm.allE hc4_e (by otype : Tm env Γm4c (.bvar 5))) (by otype : Tm env Γm4c (.bvar 4))) (by otype : Tm env Γm4c (.bvar 3))
          onorm_c at sc
          have hce2 := Thm.conjE2 (by otype) (by otype) (((sc.mp hctx).mp hlst).mp hcb')
          dsimp only [Γm4c] at hce2 hlift_eta hkrL hD_cl hD_mot hu2 he_eq hlg0 hfl0 hlst ⊢
          refine Thm.conjI (by otype) (by otype) ?_ ?_
          · ointro_c _h; olift_c hlift_eta; olift_c hD_cl; olift_c hD_mot; olift_c hu2
            orw_ [hlift_eta, fst_div7_lam, hD_cl, hD_mot, liftT_motiveTyT]
            exact Thm.conjI (by otype) (by otype) (by orw_ [isLargeT_motiveTyT_u2 (by otype) (by otype : Tm env _ (stγ (.bvar 4))) hu2]; exact zero_lt_succ Obj.zeroTy)
              (Thm.conjI (by otype) (by otype) (flevelT_motiveTyT_u2 (by otype) (by otype) hu2) (krT_motiveTyT_u2 (by otype) (by otype) hu2))
          · ointro_c; ointro_c hflP; ointro_c hleP; ointro_c hdP
            olift_c hce2; olift_c hce2; olift_c hce2; olift_c hce2
            olift_c hlift_eta; olift_c hlift_eta; olift_c hlift_eta; olift_c hlift_eta
            olift_c hkrL; olift_c hkrL; olift_c hkrL; olift_c hkrL
            olift_c hD_cl; olift_c hD_cl; olift_c hD_cl; olift_c hD_cl
            olift_c hD_mot; olift_c hD_mot; olift_c hD_mot; olift_c hD_mot
            olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2
            olift_c he_eq; olift_c he_eq; olift_c he_eq; olift_c he_eq
            olift_c hlg0; olift_c hlg0; olift_c hlg0; olift_c hlg0
            olift_c hfl0; olift_c hfl0; olift_c hfl0; olift_c hfl0
            olift_c hlst; olift_c hlst; olift_c hlst; olift_c hlst
            olift_c hflP; olift_c hflP; olift_c hleP
            let Γm4P := (fun {Γ} (_ : Thm env Γ _) => Γ) hdP
            have sP := Thm.allE hce2 (by otype : Tm env Γm4P (.bvar 3)); onorm_c at sP
            have hbd := ((sP.mp hflP).mp hleP).mp hdP
            have hle_lam : Thm env Γm4P (liftT (.bvar 9) (parSubT (.bvar 15) (.bvar 14) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero =ₒ
                lamE (liftT (.bvar 9) (fst (div 7 (parSubT (.bvar 15) (.bvar 14) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) zero)
                  (liftT (.bvar 9) (snd (div 7 (parSubT (.bvar 15) (.bvar 14) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (lit 1))) := by
              have h1 := liftT_lam (by otype : Tm env Γm4P (.bvar 9))
                (by otype : Tm env Γm4P (fst (div 7 (parSubT (.bvar 15) (.bvar 14) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))))
                (by otype : Tm env Γm4P (snd (div 7 (parSubT (.bvar 15) (.bvar 14) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))) Obj.zeroTy
              rw [show S zero = lit 1 from rfl] at h1
              unfold lamE at he_eq ⊢; orw_ [← he_eq] at h1; exact h1
            have hsubP : Thm env Γm4P (sub (lit 2) (flevelT (.bvar 3) (stγ (.bvar 7))) =ₒ zero) := by
              orw_ [hflP, lit_sub 2 2]
            have happ_eq : Thm env Γm4P (krT (appE (liftT (.bvar 9) (lamE (parSubT (.bvar 15) (.bvar 14) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (appE (liftT (lit 1) (parSubT (.bvar 15) (.bvar 14) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) zero) (.bvar 3)) (.bvar 7) =ₒ
                krT (appE (liftT (.bvar 9) (parSubT (.bvar 15) (.bvar 14) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 3)) (.bvar 7)) := by
              orw_ [hlift_eta, hle_lam]
              exact krT_app_eta_large_lam (by otype) (by otype) (by otype) (by otype) (by otype)
                (by orw_ [hD_cl, hD_mot, liftT_motiveTyT, isLargeT_motiveTyT_u2 (by otype) (by otype : Tm env Γm4P (stγ (.bvar 7))) hu2]; exact zero_lt_succ Obj.zeroTy)
                (by orw_ [LiftStRel_isLarge (by otype : Tm env Γm4P (.bvar 9)) (by otype : Tm env Γm4P (.bvar 13)) (by otype : Tm env Γm4P (.bvar 7)) (by otype : Tm env Γm4P (fst (div 7 (parSubT (.bvar 15) (.bvar 14) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))) hlst]; exact hlg0)
                (by orw_ [hD_cl, hD_mot, liftT_motiveTyT]; exact flevelT_motiveTyT_u2 (by otype) (by otype) hu2)
                (by orw_ [LiftStRel_flevel (by otype : Tm env Γm4P (.bvar 9)) (by otype : Tm env Γm4P (.bvar 13)) (by otype : Tm env Γm4P (.bvar 7)) (by otype : Tm env Γm4P (fst (div 7 (parSubT (.bvar 15) (.bvar 14) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))) hlst]; exact hfl0) hsubP
            orw_ [happ_eq, hkrL]; exact hbd
        · -- `mod 7 e' ≠ 4`: split on `isParamMotiveLamT (krT e' st) = 0` vs `> 0`
          ointro_c; ointro_c hm4S
          olift_c hcb; olift_c hcb; olift_c hcb_disj; olift_c hcb_disj; olift_c hpi_cl; olift_c hpi_cl
          olift_c hD_cl; olift_c hD_cl; olift_c hD_mot; olift_c hD_mot; olift_c hu2; olift_c hu2
          olift_c hfle_all; olift_c hfle_all; olift_c he4_v; olift_c he4_v; olift_c hc4_e; olift_c hc4_e; olift_c hdom_e; olift_c hdom_e
          let Γnm4 := (fun {Γ} (_ : Thm env Γ _) => Γ) hm4S
          have hne4 : Thm env Γnm4 (¬ₒ (mod 7 (parSubT (.bvar 6) (.bvar 5) e.lift.lift.lift.lift.lift.lift.lift.lift.lift) =ₒ lit 4)) := by
            dsimp only [Γnm4] at hm4S ⊢
            ointro_c heq4; olift_c hm4S
            orw_ [heq4, eqzT_eq_zero_of_eq (litTy 4) (litTy 4) (Thm.refl (litTy 4))] at hm4S
            exact (succ_ne_zero (by otype)).mp (osymm hm4S)
          have hfle0 : Thm env Γnm4 (flevelT (parSubT (.bvar 6) (.bvar 5) e.lift.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 4)) =ₒ lit 1) := by
            have s := Thm.allE (Thm.allE hfle_all Obj.zeroTy) (by otype : Tm env Γnm4 (stγ (.bvar 4))); onorm_c at s
            orw_ [liftT_zero_n] at s; exact s
          have hkr_nl : Thm env Γnm4 (krT (lamE (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift)
              (appE (liftT (lit 1) (parSubT (.bvar 6) (.bvar 5) e.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) (.bvar 4) =ₒ
              lamE (motiveTyT param0Code)
                (applyLargeT (liftT (lit 1) (krT (parSubT (.bvar 6) (.bvar 5) e.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)) zero) param0Code (bvarE zero))) := by
            have h := krT_eta_large_nonlam (by otype : Tm env Γnm4 (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype) (by otype)
              (by orw_ [hD_cl, hD_mot]; exact flevelT_motiveTyT_u2 (by otype) (by otype) hu2) hfle0 hne4
            have hkrD : Thm env Γnm4 (krT (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4) =ₒ motiveTyT param0Code) := by
              orw_ [hD_cl, hD_mot]; exact krT_motiveTyT_u2 (by otype) (by otype) hu2
            orw_ [hkrD] at h; exact h
          have hdom_eta : Thm env Γnm4 (Case4DomOK (lamE (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift)
              (appE (liftT (lit 1) (parSubT (.bvar 6) (.bvar 5) e.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) (.bvar 4)) := by
            dsimp only [Γnm4] at hkr_nl ⊢
            unfold Case4DomOK; ointro_c _h; olift_c hkr_nl; orw_ [hkr_nl]; exact fst_div7_lam (by otype) (by otype)
          dsimp only [Γnm4] at hne4 hkr_nl hdom_eta hdom_e he4_v hc4_e hcb_disj hpi_cl hD_cl hD_mot hu2 ⊢
          refine cases_zero_succ (by otype : Tm env _ (isParamMotiveLamT (krT (parSubT (.bvar 6) (.bvar 5) e.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))) (by otype) ?_ ?_
          · -- `isParamMotiveLamT (krT e' st) = 0`: `Case4DomOK e' st` → `krT (eta D' e') st = krT e' st` (exact equality!)
            ointro_c hpm0
            olift_c hne4; olift_c hkr_nl; olift_c hdom_eta; olift_c hdom_e; olift_c he4_v; olift_c hc4_e
            olift_c hD_cl; olift_c hD_mot; olift_c hu2
            let Γpm0 := (fun {Γ} (_ : Thm env Γ _) => Γ) hpm0
            unfold Case4DomOK at hdom_e
            have hdm := hdom_e.mp hpm0
            have hm4k : Thm env Γpm0 (mod 7 (krT (parSubT (.bvar 7) (.bvar 6) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) =ₒ lit 4) := by
              unfold isParamMotiveLamT at hpm0; exact eq_of_eqzT_eq_zero (by otype) (litTy 4) (add_eq_zero_both' (by otype) (by otype) hpm0).1
            have hkeq := expr_decomp_lam (by otype : Tm env Γpm0 (krT (parSubT (.bvar 7) (.bvar 6) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5))) hm4k
            have hpm0L : Thm env Γpm0 (isParamMotiveLamT (liftT (lit 1) (krT (parSubT (.bvar 7) (.bvar 6) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) zero) =ₒ zero) :=
              (Thm.iffE2 (by otype) (by otype) (isParamMotiveLamT_liftT (litTy 1) (by otype) Obj.zeroTy)).mp hpm0
            have hkr_eq : Thm env Γpm0 (krT (lamE (parSubT (.bvar 7) (.bvar 6) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (appE (liftT (lit 1) (parSubT (.bvar 7) (.bvar 6) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) (.bvar 5) =ₒ
                krT (parSubT (.bvar 7) (.bvar 6) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) := by
              have hbody_eq : Thm env Γpm0 (applyLargeT (liftT (lit 1) (krT (parSubT (.bvar 7) (.bvar 6) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) zero) param0Code (bvarE zero) =ₒ
                  snd (div 7 (krT (parSubT (.bvar 7) (.bvar 6) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)))) := by
                orw_ [applyLargeT_of_zero (by otype) param0CodeTy (bvarETy Obj.zeroTy) hpm0L, instL1T_param0]
                have hll : Thm env Γpm0 (liftT (lit 1) (krT (parSubT (.bvar 7) (.bvar 6) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) zero =ₒ
                    lamE (liftT (lit 1) (fst (div 7 (krT (parSubT (.bvar 7) (.bvar 6) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)))) zero)
                      (liftT (lit 1) (snd (div 7 (krT (parSubT (.bvar 7) (.bvar 6) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)))) (lit 1))) := by
                  have h1 := liftT_lam (litTy 1)
                    (by otype : Tm env Γpm0 (fst (div 7 (krT (parSubT (.bvar 7) (.bvar 6) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)))))
                    (by otype : Tm env Γpm0 (snd (div 7 (krT (parSubT (.bvar 7) (.bvar 6) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5))))) Obj.zeroTy
                  rw [show S zero = lit 1 from rfl] at h1
                  unfold lamE at hkeq ⊢; orw_ [← hkeq] at h1; exact h1
                have hi := Thm.allE (Thm.allE (instT_liftT1_bvar0_c (env := env)).weak0
                  (by otype : Tm env Γpm0 (snd (div 7 (krT (parSubT (.bvar 7) (.bvar 6) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)))))) Obj.zeroTy
                onorm_c at hi; rw [show S zero = lit 1 from rfl] at hi
                orw_ [hll, snd_div7_lam, hi]
              orw_ [hkr_nl, hbody_eq, ← hdm, ← hkeq]
            refine Thm.conjI (by otype) (by otype) (by orw_ [hkr_eq]; exact he4_v)
              (Thm.conjI (by otype) (by otype) ?_ hdom_eta)
            -- `Case4AppCompat` via `krT_app_eta_large_nonlam` + `hkr_eq`
            dsimp only [Γpm0] at hc4_e hD_cl hD_mot hu2 hkr_eq hne4 ⊢
            unfold Case4AppCompat at hc4_e ⊢
            ointro_c; ointro_c; ointro_c; ointro_c hctx; ointro_c hlst; ointro_c hcb'
            olift_c hc4_e; olift_c hc4_e; olift_c hc4_e; olift_c hc4_e; olift_c hc4_e; olift_c hc4_e
            olift_c hD_cl; olift_c hD_cl; olift_c hD_cl; olift_c hD_cl; olift_c hD_cl; olift_c hD_cl
            olift_c hD_mot; olift_c hD_mot; olift_c hD_mot; olift_c hD_mot; olift_c hD_mot; olift_c hD_mot
            olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2
            olift_c hkr_eq; olift_c hkr_eq; olift_c hkr_eq; olift_c hkr_eq; olift_c hkr_eq; olift_c hkr_eq
            olift_c hne4; olift_c hne4; olift_c hne4; olift_c hne4; olift_c hne4; olift_c hne4
            olift_c hctx; olift_c hctx; olift_c hlst
            let Γcb := (fun {Γ} (_ : Thm env Γ _) => Γ) hcb'
            have hlift_eta : Thm env Γcb (liftT (.bvar 5) (lamE (parSubT (.bvar 13) (.bvar 12) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (appE (liftT (lit 1) (parSubT (.bvar 13) (.bvar 12) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) zero =ₒ
                lamE (liftT (.bvar 5) (parSubT (.bvar 13) (.bvar 12) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero)
                  (appE (liftT (lit 1) (liftT (.bvar 5) (parSubT (.bvar 13) (.bvar 12) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) zero) (bvarE zero))) := by
              have hcomm := liftT_liftT_comm (by otype : Tm env Γcb (.bvar 5)) (by otype : Tm env Γcb (parSubT (.bvar 13) (.bvar 12) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy)
              rw [show S zero = lit 1 from rfl] at hcomm
              unfold lamE appE tagT
              orw_ [liftT_lam]
              rw [show S zero = lit 1 from rfl]
              orw_ [liftT_app, ← hcomm, liftT_bvarE_lt (by otype : Tm env Γcb (.bvar 5)) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy)]
            have hkrL : Thm env Γcb (krT (liftT (.bvar 5) (lamE (parSubT (.bvar 13) (.bvar 12) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (appE (liftT (lit 1) (parSubT (.bvar 13) (.bvar 12) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) zero) (.bvar 3) =ₒ
                krT (liftT (.bvar 5) (parSubT (.bvar 13) (.bvar 12) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 3)) := by
              orw_ [LiftStRel_kr (by otype : Tm env Γcb (.bvar 5)) (by otype : Tm env Γcb (.bvar 11)) (by otype : Tm env Γcb (.bvar 3))
                (by otype : Tm env Γcb (lamE (parSubT (.bvar 13) (.bvar 12) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                  (appE (liftT (lit 1) (parSubT (.bvar 13) (.bvar 12) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero)))) hlst,
                LiftStRel_kr (by otype : Tm env Γcb (.bvar 5)) (by otype : Tm env Γcb (.bvar 11)) (by otype : Tm env Γcb (.bvar 3))
                (by otype : Tm env Γcb (parSubT (.bvar 13) (.bvar 12) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) hlst, hkr_eq]
            have sc := Thm.allE (Thm.allE (Thm.allE hc4_e (by otype : Tm env Γcb (.bvar 5))) (by otype : Tm env Γcb (.bvar 4))) (by otype : Tm env Γcb (.bvar 3))
            onorm_c at sc
            have hce2 := Thm.conjE2 (by otype) (by otype) (((sc.mp hctx).mp hlst).mp hcb')
            dsimp only [Γcb] at hce2 hlift_eta hkrL hD_cl hD_mot hu2 hne4 ⊢
            refine Thm.conjI (by otype) (by otype) ?_ ?_
            · ointro_c _h; olift_c hlift_eta; olift_c hD_cl; olift_c hD_mot; olift_c hu2
              orw_ [hlift_eta, fst_div7_lam, hD_cl, hD_mot, liftT_motiveTyT]
              exact Thm.conjI (by otype) (by otype) (by orw_ [isLargeT_motiveTyT_u2 (by otype) (by otype : Tm env _ (stγ (.bvar 4))) hu2]; exact zero_lt_succ Obj.zeroTy)
                (Thm.conjI (by otype) (by otype) (flevelT_motiveTyT_u2 (by otype) (by otype) hu2) (krT_motiveTyT_u2 (by otype) (by otype) hu2))
            · ointro_c; ointro_c hflP; ointro_c hleP; ointro_c hdP
              olift_c hce2; olift_c hce2; olift_c hce2; olift_c hce2
              olift_c hlift_eta; olift_c hlift_eta; olift_c hlift_eta; olift_c hlift_eta
              olift_c hkrL; olift_c hkrL; olift_c hkrL; olift_c hkrL
              olift_c hD_cl; olift_c hD_cl; olift_c hD_cl; olift_c hD_cl
              olift_c hD_mot; olift_c hD_mot; olift_c hD_mot; olift_c hD_mot
              olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2
              olift_c hne4; olift_c hne4; olift_c hne4; olift_c hne4
              olift_c hflP; olift_c hflP; olift_c hleP
              let Γpm0P := (fun {Γ} (_ : Thm env Γ _) => Γ) hdP
              have sP := Thm.allE hce2 (by otype : Tm env Γpm0P (.bvar 3)); onorm_c at sP
              have hbd := ((sP.mp hflP).mp hleP).mp hdP
              have hne4L : Thm env Γpm0P (¬ₒ (mod 7 (liftT (.bvar 9) (parSubT (.bvar 17) (.bvar 16) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) =ₒ lit 4)) := by
                orw_ [mod7_liftT]; exact hne4
              have happ_eq : Thm env Γpm0P (krT (appE (liftT (.bvar 9) (lamE (parSubT (.bvar 17) (.bvar 16) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                  (appE (liftT (lit 1) (parSubT (.bvar 17) (.bvar 16) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) zero) (.bvar 3)) (.bvar 7) =ₒ
                  krT (appE (liftT (.bvar 9) (parSubT (.bvar 17) (.bvar 16) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 3)) (.bvar 7)) := by
                orw_ [hlift_eta]
                exact krT_app_eta_large_nonlam (by otype) (by otype) (by otype) (by otype)
                  (by orw_ [hD_cl, hD_mot, liftT_motiveTyT, isLargeT_motiveTyT_u2 (by otype) (by otype : Tm env Γpm0P (stγ (.bvar 7))) hu2]; exact zero_lt_succ Obj.zeroTy)
                  (by orw_ [hD_cl, hD_mot, liftT_motiveTyT]; exact flevelT_motiveTyT_u2 (by otype) (by otype) hu2)
                  hflP hne4L
              orw_ [happ_eq, hkrL]; exact hbd
          · -- `0 < isParamMotiveLamT (krT e' st)`: `krT (eta D' e') st = lamE (motiveTyT param0Code) (appE (liftT 1 (krT e' st) 0) (bvarE 0))` → `BDeriv.eta`!
            ointro_c; ointro_c hpmS
            olift_c hne4; olift_c hne4; olift_c hkr_nl; olift_c hkr_nl; olift_c hdom_eta; olift_c hdom_eta
            olift_c he4_v; olift_c he4_v; olift_c hc4_e; olift_c hc4_e; olift_c hcb_disj; olift_c hcb_disj
            olift_c hpi_cl; olift_c hpi_cl; olift_c hD_cl; olift_c hD_cl; olift_c hD_mot; olift_c hD_mot; olift_c hu2; olift_c hu2
            let ΓpmS := (fun {Γ} (_ : Thm env Γ _) => Γ) hpmS
            have hpm_pos : Thm env ΓpmS (zero <ₒ isParamMotiveLamT (krT (parSubT (.bvar 8) (.bvar 7) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 6))) := by
              orw_ [hpmS]; exact zero_lt_succ (by otype)
            have hpm_posL : Thm env ΓpmS (zero <ₒ isParamMotiveLamT (liftT (lit 1) (krT (parSubT (.bvar 8) (.bvar 7) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 6)) zero)) :=
              isParamMotiveLamT_pos_liftT (litTy 1) (by otype) hpm_pos
            have hkr_eta : Thm env ΓpmS (krT (lamE (parSubT (.bvar 8) (.bvar 7) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (appE (liftT (lit 1) (parSubT (.bvar 8) (.bvar 7) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) (.bvar 6) =ₒ
                lamE (motiveTyT param0Code)
                  (appE (liftT (lit 1) (krT (parSubT (.bvar 8) (.bvar 7) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 6)) zero) (bvarE zero))) := by
              orw_ [hkr_nl, applyLargeT_of_pos (by otype) param0CodeTy (bvarETy Obj.zeroTy) hpm_posL, instL1T_param0]
            -- `krT (piE D B) st = piE (motiveTyT param0Code) body`
            have hkrPi_eq : Thm env ΓpmS (krT (parSubT (.bvar 8) (.bvar 7) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 6) =ₒ
                piE (motiveTyT param0Code) (snd (div 7 (krT (parSubT (.bvar 8) (.bvar 7) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 6))))) := by
              dsimp only [ΓpmS] at hpi_cl hcb_disj hu2 ⊢
              orw_ [hpi_cl]
              refine Thm.disjEH (by otype) (by otype) (by otype) hcb_disj
                (fun hr => by onorm_c at hr ⊢; olift_c hu2; orw_ [hr, krT_recTyT_u2 (by otype) (by otype : Tm env _ (.bvar 7)) hu2]; unfold recTyT piE; orw_ [snd_div7_tag5])
                (fun hrest => by
                  onorm_c at hrest ⊢; olift_c hu2
                  exact Thm.disjEH (by otype) (by otype) (by otype) hrest
                    (fun hiz => by onorm_c at hiz ⊢; olift_c hu2; orw_ [hiz, krT_iotaZeroTyT_u2 (by otype) (by otype : Tm env _ (.bvar 8)) hu2]; unfold iotaZeroTyT piE; orw_ [snd_div7_tag5])
                    (fun his => by onorm_c at his ⊢; olift_c hu2; orw_ [his, krT_iotaSuccTyT_u2 (by otype) (by otype : Tm env _ (.bvar 8)) hu2]; unfold iotaSuccTyT piE; orw_ [snd_div7_tag5]))
            have hpoly_eta : Thm env ΓpmS (∀ₒ v, le1T v =ₒ zero →ₒ
                BDeriv natT (.bvar 11)
                  (instL1T (krT (lamE (parSubT (.bvar 9) (.bvar 8) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                    (appE (liftT (lit 1) (parSubT (.bvar 9) (.bvar 8) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) (.bvar 7)) v)
                  (instL1T (krT (parSubT (.bvar 9) (.bvar 8) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 7)) v)
                  (instL1T (krT (parSubT (.bvar 9) (.bvar 8) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 7)) v)) := by
              dsimp only [ΓpmS] at he4_v hkr_eta hkrPi_eq ⊢
              ointro_c; ointro_c hlv
              olift_c he4_v; olift_c he4_v; olift_c hkr_eta; olift_c hkr_eta; olift_c hkrPi_eq; olift_c hkrPi_eq
              have s := Thm.allE he4_v (by otype : Tm env _ (.bvar 1)); onorm_c at s
              have hde_v := s.mp hlv
              orw_ [hkrPi_eq, instL1T_pi, instL1T_motiveTyT_param0] at hde_v; orw_ [hkrPi_eq, instL1T_pi, instL1T_motiveTyT_param0]
              orw_ [hkr_eta, instL1T_lam, instL1T_motiveTyT_param0, instL1T_app, instL1T_liftT, instL1T_bvar]
              unfold piE tagT at hde_v; unfold lamE appE bvarE piE tagT; orw_ [mul_zero, add_zero]
              exact BDeriv.eta (by otype) (by otype) (by otype) (by otype) hde_v
            refine Thm.conjI (by otype) (by otype) hpoly_eta (Thm.conjI (by otype) (by otype) ?_ hdom_eta)
            -- `Case4AppCompat`: `krT_app_eta_large_nonlam` + `hc4_e` + `BDeriv.appDF` with `BDeriv.symm hpoly_eta`!
            dsimp only [ΓpmS] at hc4_e hpoly_eta hkrPi_eq hD_cl hD_mot hu2 hne4 ⊢
            unfold Case4AppCompat at hc4_e ⊢
            ointro_c; ointro_c; ointro_c; ointro_c hctx; ointro_c hlst; ointro_c hcb'
            olift_c hc4_e; olift_c hc4_e; olift_c hc4_e; olift_c hc4_e; olift_c hc4_e; olift_c hc4_e
            olift_c hpoly_eta; olift_c hpoly_eta; olift_c hpoly_eta; olift_c hpoly_eta; olift_c hpoly_eta; olift_c hpoly_eta
            olift_c hkrPi_eq; olift_c hkrPi_eq; olift_c hkrPi_eq; olift_c hkrPi_eq; olift_c hkrPi_eq; olift_c hkrPi_eq
            olift_c hD_cl; olift_c hD_cl; olift_c hD_cl; olift_c hD_cl; olift_c hD_cl; olift_c hD_cl
            olift_c hD_mot; olift_c hD_mot; olift_c hD_mot; olift_c hD_mot; olift_c hD_mot; olift_c hD_mot
            olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2
            olift_c hne4; olift_c hne4; olift_c hne4; olift_c hne4; olift_c hne4; olift_c hne4
            olift_c hctx; olift_c hctx; olift_c hlst
            let ΓpmSc := (fun {Γ} (_ : Thm env Γ _) => Γ) hcb'
            have hlift_eta : Thm env ΓpmSc (liftT (.bvar 5) (lamE (parSubT (.bvar 14) (.bvar 13) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (appE (liftT (lit 1) (parSubT (.bvar 14) (.bvar 13) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) zero =ₒ
                lamE (liftT (.bvar 5) (parSubT (.bvar 14) (.bvar 13) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero)
                  (appE (liftT (lit 1) (liftT (.bvar 5) (parSubT (.bvar 14) (.bvar 13) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) zero) (bvarE zero))) := by
              have hcomm := liftT_liftT_comm (by otype : Tm env ΓpmSc (.bvar 5)) (by otype : Tm env ΓpmSc (parSubT (.bvar 14) (.bvar 13) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy)
              rw [show S zero = lit 1 from rfl] at hcomm
              unfold lamE appE tagT
              orw_ [liftT_lam]
              rw [show S zero = lit 1 from rfl]
              orw_ [liftT_app, ← hcomm, liftT_bvarE_lt (by otype : Tm env ΓpmSc (.bvar 5)) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy)]
            have sc := Thm.allE (Thm.allE (Thm.allE hc4_e (by otype : Tm env ΓpmSc (.bvar 5))) (by otype : Tm env ΓpmSc (.bvar 4))) (by otype : Tm env ΓpmSc (.bvar 3))
            onorm_c at sc
            have hce2 := Thm.conjE2 (by otype) (by otype) (((sc.mp hctx).mp hlst).mp hcb')
            dsimp only [ΓpmSc] at hce2 hpoly_eta hkrPi_eq hlift_eta hD_cl hD_mot hu2 hne4 hctx hlst ⊢
            refine Thm.conjI (by otype) (by otype) ?_ ?_
            · ointro_c _h; olift_c hlift_eta; olift_c hD_cl; olift_c hD_mot; olift_c hu2
              orw_ [hlift_eta, fst_div7_lam, hD_cl, hD_mot, liftT_motiveTyT]
              exact Thm.conjI (by otype) (by otype) (by orw_ [isLargeT_motiveTyT_u2 (by otype) (by otype : Tm env _ (stγ (.bvar 4))) hu2]; exact zero_lt_succ Obj.zeroTy)
                (Thm.conjI (by otype) (by otype) (flevelT_motiveTyT_u2 (by otype) (by otype) hu2) (krT_motiveTyT_u2 (by otype) (by otype) hu2))
            · ointro_c; ointro_c hflP; ointro_c hleP; ointro_c hdP
              olift_c hce2; olift_c hce2; olift_c hce2; olift_c hce2
              olift_c hpoly_eta; olift_c hpoly_eta; olift_c hpoly_eta; olift_c hpoly_eta
              olift_c hkrPi_eq; olift_c hkrPi_eq; olift_c hkrPi_eq; olift_c hkrPi_eq
              olift_c hlift_eta; olift_c hlift_eta; olift_c hlift_eta; olift_c hlift_eta
              olift_c hD_cl; olift_c hD_cl; olift_c hD_cl; olift_c hD_cl
              olift_c hD_mot; olift_c hD_mot; olift_c hD_mot; olift_c hD_mot
              olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2
              olift_c hne4; olift_c hne4; olift_c hne4; olift_c hne4
              olift_c hctx; olift_c hctx; olift_c hctx; olift_c hctx
              olift_c hlst; olift_c hlst; olift_c hlst; olift_c hlst
              olift_c hflP; olift_c hflP; olift_c hleP
              let ΓP := (fun {Γ} (_ : Thm env Γ _) => Γ) hdP
              have sP := Thm.allE hce2 (by otype : Tm env ΓP (.bvar 3)); onorm_c at sP
              have hbd_e := ((sP.mp hflP).mp hleP).mp hdP
              have hne4L : Thm env ΓP (¬ₒ (mod 7 (liftT (.bvar 9) (parSubT (.bvar 18) (.bvar 17) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) =ₒ lit 4)) := by
                orw_ [mod7_liftT]; exact hne4
              have happ_eq : Thm env ΓP (krT (appE (liftT (.bvar 9) (lamE (parSubT (.bvar 18) (.bvar 17) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                  (appE (liftT (lit 1) (parSubT (.bvar 18) (.bvar 17) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero))) zero) (.bvar 3)) (.bvar 7) =ₒ
                  krT (appE (liftT (.bvar 9) (parSubT (.bvar 18) (.bvar 17) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 3)) (.bvar 7)) := by
                orw_ [hlift_eta]
                exact krT_app_eta_large_nonlam (by otype) (by otype) (by otype) (by otype)
                  (by orw_ [hD_cl, hD_mot, liftT_motiveTyT, isLargeT_motiveTyT_u2 (by otype) (by otype : Tm env ΓP (stγ (.bvar 7))) hu2]; exact zero_lt_succ Obj.zeroTy)
                  (by orw_ [hD_cl, hD_mot, liftT_motiveTyT]; exact flevelT_motiveTyT_u2 (by otype) (by otype) hu2)
                  hflP hne4L
              -- Lift `hpoly_eta` at `v = krLevelT P st'` into `Δ'` and apply `BDeriv.appDF` with `hdP`!
              have sp := Thm.allE hpoly_eta (by otype : Tm env ΓP (krLevelT (.bvar 3) (.bvar 7))); onorm_c at sp
              have hpe := sp.mp hleP
              have hpeL := bweak_ctxExtRel (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hctx hpe
              orw_ [← instL1T_liftT, ← instL1T_liftT, ← instL1T_liftT,
                ← LiftStRel_kr (by otype : Tm env ΓP (.bvar 9)) (by otype : Tm env ΓP (.bvar 16)) (by otype : Tm env ΓP (.bvar 7))
                  (by otype : Tm env ΓP (lamE (parSubT (.bvar 18) (.bvar 17) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                    (appE (liftT (lit 1) (parSubT (.bvar 18) (.bvar 17) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (bvarE zero)))) hlst,
                ← LiftStRel_kr (by otype : Tm env ΓP (.bvar 9)) (by otype : Tm env ΓP (.bvar 16)) (by otype : Tm env ΓP (.bvar 7))
                  (by otype : Tm env ΓP (parSubT (.bvar 18) (.bvar 17) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) hlst,
                ← LiftStRel_kr (by otype : Tm env ΓP (.bvar 9)) (by otype : Tm env ΓP (.bvar 16)) (by otype : Tm env ΓP (.bvar 7))
                  (by otype : Tm env ΓP (parSubT (.bvar 18) (.bvar 17) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))) hlst] at hpeL
              have hkrPiL : Thm env ΓP (instL1T (krT (liftT (.bvar 9) (parSubT (.bvar 18) (.bvar 17) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) zero) (.bvar 7)) (krLevelT (.bvar 3) (.bvar 7)) =ₒ
                  piE (motiveTyT (krLevelT (.bvar 3) (.bvar 7)))
                    (snd (div 7 (instL1T (krT (liftT (.bvar 9) (parSubT (.bvar 18) (.bvar 17) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) zero) (.bvar 7)) (krLevelT (.bvar 3) (.bvar 7)))))) := by
                have h1a := LiftStRel_kr (by otype : Tm env ΓP (.bvar 9)) (by otype : Tm env ΓP (.bvar 16)) (by otype : Tm env ΓP (.bvar 7))
                  (by otype : Tm env ΓP (parSubT (.bvar 18) (.bvar 17) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)))) hlst
                have h1b : Thm env ΓP (liftT (.bvar 9) (krT (parSubT (.bvar 18) (.bvar 17) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 16)) zero =ₒ
                    piE (motiveTyT param0Code) (liftT (.bvar 9) (snd (div 7 (krT (parSubT (.bvar 18) (.bvar 17) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 16)))) (lit 1))) := by
                  have h2 := liftT_forallE (by otype : Tm env ΓP (.bvar 9)) (by otype : Tm env ΓP (motiveTyT param0Code))
                    (by otype : Tm env ΓP (snd (div 7 (krT (parSubT (.bvar 18) (.bvar 17) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 16))))) Obj.zeroTy
                  rw [show S zero = lit 1 from rfl] at h2
                  orw_ [liftT_motiveTyT] at h2
                  unfold piE at hkrPi_eq ⊢; orw_ [← hkrPi_eq] at h2; exact h2
                have h1 := otrans h1a h1b
                orw_ [h1, instL1T_pi, instL1T_motiveTyT_param0, snd_div7_pi]
              orw_ [hkrPiL] at hpeL
              unfold piE at hpeL
              have hstep := BDeriv.appDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
                (BDeriv.symm (by otype) (by otype) (by otype) (by otype) hpeL) hdP
              orw_ [happ_eq]
              exact BDeriv.trans (by otype) (by otype) (by otype) (by otype) (by otype) hbd_e hstep
      have hsub1 := Thm.conjE1 (by otype) (by otype) hsubB_core
      have hsub2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hsubB_core)
      have hsub3 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hsubB_core)
      refine Thm.conjI (by otype) (by otype) ?_
        (by exact Case4NonBasePos_of_base (by otype) (by otype) (by otype) (by otype) (by orw_ [hpi_cl]; exact hcb))
      unfold KrCasesOKFull KrCasesOK
      dsimp only [ΓB] at hpi_fl2' hpi_lg' hac1 hace hsub1 hsub2 hsub3 hc4_e hdom_e ⊢
      refine Thm.conjI (by otype) (by otype)
        (Thm.conjI (by otype) (by otype) (by ointro_c hf1; olift_c hpi_fl2'; orw_ [hpi_fl2'] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype))
        (Thm.conjI (by otype) (by otype) (by ointro_c _h; ointro_c hsm; olift_c hpi_lg'; olift_c hpi_lg'; orw_ [hsm] at hpi_lg'; exact Thm.exfalso (not_lt_zero Obj.zeroTy hpi_lg') (by otype))
        (Thm.conjI (by otype) (by otype) (by ointro_c hf3; olift_c hpi_fl2'; orw_ [hpi_fl2'] at hf3; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 3)).mp hf3) (by otype))
          (by ointro_c _h; ointro_c _h; olift_c hsub1; olift_c hsub1; olift_c hsub2; olift_c hsub2; olift_c hc4_e; olift_c hc4_e
              unfold KrCase4OK; onorm_c; exact Thm.conjI (by otype) (by otype) hsub1 (Thm.conjI (by otype) (by otype) hsub2 hc4_e)))))
        (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) hac1 hace)
          (by ointro_c _h; ointro_c _h; olift_c hsub3; olift_c hsub3; olift_c hdom_e; olift_c hdom_e
              exact Thm.conjI (by otype) (by otype) hsub3 hdom_e)))

end Part3

/-! ### Part 4: Main Soundness Theorem `kr_sound_obj` and Closed Corollary -/

section Part4
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 8000000

/-- Theorem A (object-level `krT`/`rzT` soundness over `BDeriv natT`):
    every derivation `BDeriv natT g e1 e2 A` preserves the 4-case realizability invariant
    `KrCasesOKFull` and `Case4NonBasePos` under any valid `TypeEnvRelFull ∧ EnvNonBasePos`. -/
theorem kr_sound_obj {g e1 e2 A Δ γ θ sh st : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hΔ : Tm env Γ Δ) (hγ : Tm env Γ γ) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hst : Tm env Γ st)
    (hd : Thm env Γ (BDeriv natT g e1 e2 A))
    (henv : Thm env Γ (TypeEnvRelFull Δ g γ θ sh st ∧ₒ EnvNonBasePos g θ sh st)) :
    Thm env Γ (KrCasesOKFull Δ (parSubT θ sh e1) (parSubT θ sh e2) (parSubT θ sh A) st ∧ₒ
      Case4NonBasePos (parSubT θ sh e1) (parSubT θ sh e2) (parSubT θ sh A) st) := by
  have hPty : ∀ {Γ' g e1 e2 A}, Tm env Γ' g → Tm env Γ' e1 → Tm env Γ' e2 → Tm env Γ' A →
      env.HasType Γ' (krSoundP g e1 e2 A) (.sort .zero) := fun hg he1 he2 hA => krSoundPTy hg he1 he2 hA
  have hP := BDeriv.ind krSoundP hPty krSoundP_liftN krSoundP_inst
    -- 0: bvar
    (fun {Γ' g i A} hg hi hA hlk => kr_rule_bvar hg hi hA hlk)
    -- 1: symm
    (fun {Γ' g e1 e2 A} hg he1 he2 hA hd' ih => kr_rule_symm hg he2 he1 hA hd' ih)
    -- 2: trans
    (fun {Γ' g e1 m e2 A} hg he1 hm he2 hA hd1 _ ih1 ih2 => kr_rule_trans hg he1 hm he2 hA hd1 ih1 ih2)
    -- 3: sortDF
    (fun {Γ' g l1 l2} hg hl1 hl2 h1 h2 => kr_rule_sortDF hg hl1 hl2 h1 h2)
    -- 4: constDF
    (fun {Γ' c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      kr_rule_constDF hc hg he1 he2 hA htag hcert hleaf hj)
    -- 5: appDF
    (fun {Γ' g D B f1 f2 a1 a2} hg hD hB hf1 hf2 ha1 ha2 hdf hda ihf iha =>
      kr_rule_appDF hg hD hB hf1 hf2 ha1 ha2 hdf hda ihf iha)
    -- 6: lamDF
    (fun {Γ' g u D1 D2 b1 b2 B} hg hu hD1 hD2 hb1 hb2 hB hdD hdb ihD ihb =>
      kr_rule_lamDF hg hu hD1 hD2 hb1 hb2 hB hdD hdb ihD ihb)
    -- 7: forallEDF
    (fun {Γ' g u v D1 D2 B1 B2} hg hu hv hD1 hD2 hB1 hB2 hleu hlev hdD hdB ihD ihB =>
      kr_rule_forallEDF hg hu hv hD1 hD2 hB1 hB2 hleu hlev hdD hdB ihD ihB)
    -- 8: defeqDF
    (fun {Γ' g u A1 A2 e1 e2} hg hu hA1 hA2 he1 he2 hdA _ ihA ihe =>
      kr_rule_defeqDF hg hu hA1 hA2 he1 he2 hdA ihA ihe)
    -- 9: beta
    (fun {Γ' g D b B a} hg hD hb hB ha hdb hda ihb iha =>
      kr_rule_beta hg hD hb hB ha hdb hda ihb iha)
    -- 10: eta
    (fun {Γ' g e D B} hg he hD hB hde ihe =>
      kr_rule_eta hg he hD hB hde ihe)
    -- 11: proofIrrel
    (fun {Γ' g p h1 h2} hg hp hh1 hh2 hdp _ _ _ ih1 ih2 =>
      kr_rule_proofIrrel hg hp hh1 hh2 hdp ih1 ih2)
    -- 12: extra
    (fun {Γ' c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      kr_rule_extra hc hg he1 he2 hA htag hcert hleaf hj)
    hg he1 he2 hA hd
  exact (krSoundP_elim hP hΔ hγ hθ hsh hst).mp henv

/-- Closed specialization of Theorem A: any closed derivation `BDeriv natT 0 e1 e2 A`
    satisfies `KrCasesOKFull 0 e1 e2 A (packSt 0 0 0 0 0)`. -/
theorem kr_sound_obj_closed {e1 e2 A : VExpr}
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hd : Thm env Γ (BDeriv natT zero e1 e2 A)) :
    Thm env Γ (KrCasesOKFull zero e1 e2 A (packSt zero zero zero zero zero)) := by
  have henv : Thm env Γ (TypeEnvRelFull zero zero zero zero zero (packSt zero zero zero zero zero) ∧ₒ
      EnvNonBasePos zero zero zero (packSt zero zero zero zero zero)) :=
    Thm.conjI (by otype) (by otype) TypeEnvRelFull_zero EnvNonBasePos_zero
  have hres := Thm.conjE1 (by otype) (by otype)
    (kr_sound_obj Obj.zeroTy he1 he2 hA Obj.zeroTy Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype) hd henv)
  orw_ [parSubT_zero_zero he1, parSubT_zero_zero he2, parSubT_zero_zero hA] at hres
  exact hres

end Part4
end
end Incomplete.RealizeObj
