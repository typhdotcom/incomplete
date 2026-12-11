module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.RealizeCompatIota

/-!
# Case-4 Structural Invariant (`RealizeCompat`)

Proves `Case4BaseT`, `Case4HeadT`, `CtxCase4HeadT`, `liftT`/`instT`/`parSubT` preservation,
and `bdefeq_Case4HeadT_nat` for `BDeriv natT`.
-/

@[expose] public section

namespace Incomplete.RealizeObj
open Lean4Lean
open Obj hiding tlL appT appT_liftN appT_inst
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct
  FriedmanObj FriedmanCtx FriedmanSound Realize

attribute [local irreducible] krRzT flevelT nthLvlT nthExprT nthBvarT instL1T
  extSt liftListT instListT isLargeT
  krPiPropSmallT krPiPropLargeT rzPiSmallT rzPiLargeT
  krT rzT krLevelT packSt stγ stK stR stV stSh
  NoLargeSortT isLargeFamT okTyT lsPosT HygieneT
  parSubT extSubN extSubT

/-! ### Part 3: Case-4 Structural Invariant (`Case4BaseT`, `Case4HeadT`, `bdefeq_Case4HeadT_nat`) -/

/-- `0` iff `A` is `recTyT u`, `iotaZeroTyT u`, or `iotaSuccTyT u` for `u` with `le1T u = 0 ∧ levT u = 2`. -/
def Case4BaseT (A : VExpr) : VExpr :=
  let u := div 7 (snd (div 7 (fst (div 7 A))))
  add (add (le1T u) (eqzT (levT u) (lit 2)))
      (mul (eqzT A (recTyT u)) (mul (eqzT A (iotaZeroTyT u)) (eqzT A (iotaSuccTyT u))))

def Case4HeadBody : VExpr :=
  disp7 (mod 7 (.bvar 1))
    (lit 1) (lit 1) (lit 1) (lit 1) (lit 1)
    (mul (Case4BaseT (.bvar 1))
         (add (NoLargeSortT (fst (div 7 (.bvar 1)))) (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) zero)))
    (lit 1)

def Case4HeadStep : VExpr := .lam fn2Ty (.lam nat (.lam nat Case4HeadBody))

/-- `0` iff `e` is a (possibly empty) small-domain (`NoLargeSortT D = 0`) `Pi`-spine around
`recTyT u`, `iotaZeroTyT u`, or `iotaSuccTyT u` (`le1T u = 0 ∧ levT u = 2`). -/
def Case4HeadT (e : VExpr) : VExpr := srecFn Case4HeadStep e zero

/-- Context-level `Case4HeadT`: every Case-4 binding (`0 < isLargeT U γ ∧ flevelT U γ = 2`) in `g`
satisfies `Case4HeadT U = 0`. -/
def CtxCase4HeadT (g γ : VExpr) : VExpr :=
  ∀ₒ i, ∀ₒ U, lookT g.lift.lift i =ₒ S U →ₒ zero <ₒ isLargeT U γ.lift.lift →ₒ
    flevelT U γ.lift.lift =ₒ lit 2 →ₒ Case4HeadT U =ₒ zero

section Case4SimpTy
variable {m k : Nat} {A e g γ x : VExpr}

@[obj_simp] theorem Case4BaseT_liftN : (Case4BaseT A).liftN m k = Case4BaseT (A.liftN m k) := by
  simp only [Case4BaseT, obj_simp, div]

@[obj_simp] theorem Case4BaseT_inst : (Case4BaseT A).inst x k = Case4BaseT (A.inst x k) := by
  simp only [Case4BaseT, obj_simp, div_inst', fst_inst', snd_inst']

private theorem inert_Case4HeadStep : Inert Case4HeadStep :=
  inert_of_lift1_eq (by
    simp only [Case4HeadStep, Case4HeadBody, div, mod, fst, snd, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN,
      disp7_liftN, mul_liftN, add_liftN, Case4BaseT_liftN, NoLargeSortT_liftN,
      app2_liftN, fn_liftN, lit_liftN, zero_liftN,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem Case4HeadT_liftN : (Case4HeadT e).liftN m k = Case4HeadT (e.liftN m k) := by
  simp only [Case4HeadT, srecFn_liftN inert_Case4HeadStep, zero_liftN]

@[obj_simp] theorem Case4HeadT_inst : (Case4HeadT e).inst x k = Case4HeadT (e.inst x k) := by
  simp only [Case4HeadT, srecFn_inst inert_Case4HeadStep, zero_inst]

@[obj_simp] theorem CtxCase4HeadT_liftN : (CtxCase4HeadT g γ).liftN m k = CtxCase4HeadT (g.liftN m k) (γ.liftN m k) := by
  simp only [CtxCase4HeadT, all_liftN_nr, imp_liftN, EqN_liftN, sub_liftN_eq, lookT_liftN, S_liftN_nr,
    zero_liftN, isLargeT_liftN, flevelT_liftN, lit_liftN, Case4HeadT_liftN, VExpr_lift_nr,
    liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] theorem CtxCase4HeadT_inst : (CtxCase4HeadT g γ).inst x k = CtxCase4HeadT (g.inst x k) (γ.inst x k) := by
  simp only [CtxCase4HeadT, all_inst_nr, imp_inst, EqN_inst, sub_inst_eq, lookT_inst, S_inst_nr,
    zero_inst, isLargeT_inst, flevelT_inst, lit_inst, Case4HeadT_inst, VExpr_lift_nr,
    inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem Case4BaseTTy (hA : Tm env Γ A) : Tm env Γ (Case4BaseT A) := by unfold Case4BaseT; otype

private theorem Case4HeadBody_ty :
    env.HasType (nat :: nat :: fn2Ty :: Γ) Case4HeadBody nat := by
  unfold Case4HeadBody
  refine disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) ?_ (litTy 1)
  refine mulTy (Case4BaseTTy (by otype)) (addTy (by otype) ?_)
  have hf : env.HasType (nat :: nat :: fn2Ty :: Γ) (.bvar 2) fn2Ty := by
    simpa only [inert_fn2Ty.liftN] using HasType.bvar (Γ := nat :: nat :: fn2Ty :: Γ) (.succ (.succ .zero))
  exact .app' (.app' hf (by otype) rfl) Obj.zeroTy rfl

private theorem Case4HeadStep_ty : env.HasType [] Case4HeadStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT Case4HeadBody_ty))

theorem Case4HeadTTy (he : Tm env Γ e) : Tm env Γ (Case4HeadT e) :=
  srecFn_ty Case4HeadStep_ty he Obj.zeroTy

theorem CtxCase4HeadTTy (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    env.HasType Γ (CtxCase4HeadT g γ) (.sort .zero) := by
  unfold CtxCase4HeadT
  exact allTy (allTy (impTy (by otype) (impTy (by otype) (impTy (by otype) (EqNTy (Case4HeadTTy (by otype)) Obj.zeroTy)))))

end Ty
end Case4SimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine Case4BaseTTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine Case4HeadTTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine CtxCase4HeadTTy ?_ ?_) <;> otype))

attribute [local irreducible] Case4HeadT

section Case4Laws
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 2400000

private theorem osymm {Δ : List VExpr} {a b : VExpr}
    (h : Thm env Δ (a =ₒ b)) (ha : Tm env Δ a := by otype) (hb : Tm env Δ b := by otype) :
    Thm env Δ (b =ₒ a) := Thm.symm ha hb h

private theorem otrans {Δ : List VExpr} {a b c : VExpr}
    (h1 : Thm env Δ (a =ₒ b)) (h2 : Thm env Δ (b =ₒ c))
    (ha : Tm env Δ a := by otype) (hb : Tm env Δ b := by otype) (hc : Tm env Δ c := by otype) :
    Thm env Δ (a =ₒ c) := Thm.trans ha hb hc h1 h2

private theorem Case4HeadBody_inst_red {f e γ : VExpr} :
    ((Case4HeadBody.inst f 2).inst e 1).inst γ 0 =
      disp7 (mod 7 e) (lit 1) (lit 1) (lit 1) (lit 1) (lit 1)
        (mul (Case4BaseT e) (add (NoLargeSortT (fst (div 7 e))) (.app (.app f (snd (div 7 e))) zero))) (lit 1) := by
  simp only [Case4HeadBody, disp7_inst, mod_inst', div_inst', fst_inst', snd_inst',
    Case4BaseT_inst, NoLargeSortT_inst, mul_inst, add_inst, lit_inst, zero_inst,
    VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
    inst_lift, inst_inst_liftN2]

private theorem app0_fn2_ty' {Δ : List VExpr} {f x : VExpr}
    (hf : env.HasType Δ f fn2Ty) (hx : Tm env Δ x) : Tm env Δ (.app (.app f x) zero) :=
  .app' (.app' hf hx rfl) Obj.zeroTy rfl

private theorem Case4HeadT_unfold {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (Case4HeadT e =ₒ
      disp7 (mod 7 e) (lit 1) (lit 1) (lit 1) (lit 1) (lit 1)
        (mul (Case4BaseT e) (add (NoLargeSortT (fst (div 7 e))) (Case4HeadT (snd (div 7 e))))) (lit 1)) := by
  have hext : ∀ {Δ : List VExpr} {f g e γ : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ γ →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ γ', .app (.app f.lift.lift e') γ' =ₒ .app (.app g.lift.lift e') γ') →
      Thm env Δ (.app (.app (.app Case4HeadStep f) e) γ =ₒ .app (.app (.app Case4HeadStep g) e) γ) := by
    intro Δ f g e γ hf hg he hγ hagree
    have bf := beta_srecFn Case4HeadBody_ty hf he hγ; rw [Case4HeadBody_inst_red] at bf
    have bg := beta_srecFn Case4HeadBody_ty hg he hγ; rw [Case4HeadBody_inst_red] at bg
    have hsf : Tm env Δ (.app (.app (.app Case4HeadStep f) e) γ) :=
      .app' (.app' (.app' (Case4HeadStep_ty.weak0 (Γ := Δ)) hf (by simp only [inert_fn2Ty.inst]; rfl)) he rfl) hγ rfl
    have hsg : Tm env Δ (.app (.app (.app Case4HeadStep g) e) γ) :=
      .app' (.app' (.app' (Case4HeadStep_ty.weak0 (Γ := Δ)) hg (by simp only [inert_fn2Ty.inst]; rfl)) he rfl) hγ rfl
    have hdf : Tm env Δ (disp7 (mod 7 e) (lit 1) (lit 1) (lit 1) (lit 1) (lit 1)
        (mul (Case4BaseT e) (add (NoLargeSortT (fst (div 7 e))) (.app (.app f (snd (div 7 e))) zero))) (lit 1)) :=
      disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1)
        (mulTy (by otype) (addTy (by otype) (app0_fn2_ty' hf (by otype)))) (litTy 1)
    have hdg : Tm env Δ (disp7 (mod 7 e) (lit 1) (lit 1) (lit 1) (lit 1) (lit 1)
        (mul (Case4BaseT e) (add (NoLargeSortT (fst (div 7 e))) (.app (.app g (snd (div 7 e))) zero))) (lit 1)) :=
      disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1)
        (mulTy (by otype) (addTy (by otype) (app0_fn2_ty' hg (by otype)))) (litTy 1)
    have mkft : ∀ {A : VExpr}, Tm env (A :: Δ) (mul (Case4BaseT e.lift) (add (NoLargeSortT (fst (div 7 e.lift))) (.app (.app f.lift (snd (div 7 e.lift))) zero))) := fun {A} =>
      mulTy (by otype) (addTy (by otype) (app0_fn2_ty' (by unfold VExpr.lift; simpa only [inert_fn2Ty.liftN] using hf.weak (B := A)) (by otype)))
    have mkgt : ∀ {A : VExpr}, Tm env (A :: Δ) (mul (Case4BaseT e.lift) (add (NoLargeSortT (fst (div 7 e.lift))) (.app (.app g.lift (snd (div 7 e.lift))) zero))) := fun {A} =>
      mulTy (by otype) (addTy (by otype) (app0_fn2_ty' (by unfold VExpr.lift; simpa only [inert_fn2Ty.liftN] using hg.weak (B := A)) (by otype)))
    have hmod_lt : Thm env Δ (mod 7 e <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
    have hmid : Thm env Δ (disp7 (mod 7 e) (lit 1) (lit 1) (lit 1) (lit 1) (lit 1)
          (mul (Case4BaseT e) (add (NoLargeSortT (fst (div 7 e))) (.app (.app f (snd (div 7 e))) zero))) (lit 1) =ₒ
        disp7 (mod 7 e) (lit 1) (lit 1) (lit 1) (lit 1) (lit 1)
          (mul (Case4BaseT e) (add (NoLargeSortT (fst (div 7 e))) (.app (.app g (snd (div 7 e))) zero))) (lit 1)) := by
      refine cases_lt7_h (by otype) hmod_lt (EqNTy hdf hdg)
        (fun hm => by
          onorm_c at hm ⊢
          have hd1 := disp7_0 (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkft (litTy 1) hm
          have hd2 := disp7_0 (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1) hm
          exact otrans hd1 (osymm hd2 (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1)) (litTy 1))
            (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkft (litTy 1)) (litTy 1)
            (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1)))
        (fun hm => by
          onorm_c at hm ⊢
          have hd1 := disp7_1 (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkft (litTy 1) hm
          have hd2 := disp7_1 (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1) hm
          exact otrans hd1 (osymm hd2 (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1)) (litTy 1))
            (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkft (litTy 1)) (litTy 1)
            (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1)))
        (fun hm => by
          onorm_c at hm ⊢
          have hd1 := disp7_2 (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkft (litTy 1) hm
          have hd2 := disp7_2 (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1) hm
          exact otrans hd1 (osymm hd2 (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1)) (litTy 1))
            (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkft (litTy 1)) (litTy 1)
            (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1)))
        (fun hm => by
          onorm_c at hm ⊢
          have hd1 := disp7_3 (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkft (litTy 1) hm
          have hd2 := disp7_3 (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1) hm
          exact otrans hd1 (osymm hd2 (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1)) (litTy 1))
            (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkft (litTy 1)) (litTy 1)
            (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1)))
        (fun hm => by
          onorm_c at hm ⊢
          have hd1 := disp7_4 (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkft (litTy 1) hm
          have hd2 := disp7_4 (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1) hm
          exact otrans hd1 (osymm hd2 (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1)) (litTy 1))
            (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkft (litTy 1)) (litTy 1)
            (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1)))
        (fun hm => by
          olift_c hagree; onorm_c at hm ⊢
          have hlt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype))
            (tag7_sub_lt (by decide) (by decide) (by otype) hm)
          have hfg0 := Thm.allE hagree (by otype : Tm env _ (snd (div 7 e.lift)))
          onorm_c at hfg0
          have hfg := Thm.allE (hfg0.mp hlt) Obj.zeroTy
          onorm_c at hfg
          have hf1 : env.HasType ((mod 7 e =ₒ lit 5) :: Δ) f.lift fn2Ty := by unfold VExpr.lift; simpa only [inert_fn2Ty.liftN] using hf.weak (B := mod 7 e =ₒ lit 5)
          have hg1 : env.HasType ((mod 7 e =ₒ lit 5) :: Δ) g.lift fn2Ty := by unfold VExpr.lift; simpa only [inert_fn2Ty.liftN] using hg.weak (B := mod 7 e =ₒ lit 5)
          have hft : Tm env _ (mul (Case4BaseT e.lift) (add (NoLargeSortT (fst (div 7 e.lift))) (.app (.app f.lift (snd (div 7 e.lift))) zero))) :=
            mulTy (by otype) (addTy (by otype) (app0_fn2_ty' hf1 (by otype)))
          have hgt : Tm env _ (mul (Case4BaseT e.lift) (add (NoLargeSortT (fst (div 7 e.lift))) (.app (.app g.lift (snd (div 7 e.lift))) zero))) :=
            mulTy (by otype) (addTy (by otype) (app0_fn2_ty' hg1 (by otype)))
          have hmod1 : Tm env ((mod 7 e =ₒ lit 5) :: Δ) (mod 7 e.lift) := by otype
          have hdt1 := disp7Ty hmod1 (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) hft (litTy 1)
          have hdt2 := disp7Ty hmod1 (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) hgt (litTy 1)
          have hd1 := disp7_5 hmod1 (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) hft (litTy 1) hm
          have hd2 := disp7_5 hmod1 (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) hgt (litTy 1) hm
          have hcon := Thm.congr (f := mul (Case4BaseT e.lift.lift) (add (NoLargeSortT (fst (div 7 e.lift.lift))) (.bvar 0)))
            (by otype) (app0_fn2_ty' hf1 (by otype)) (app0_fn2_ty' hg1 (by otype)) hfg
          onorm_c at hcon
          exact otrans hd1 (otrans hcon (osymm hd2 hdt2 hgt) hft hgt hdt2) hdt1 hft hdt2)
        (fun hm => by
          onorm_c at hm ⊢
          have hd1 := disp7_6 (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkft (litTy 1) hm
          have hd2 := disp7_6 (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1) hm
          exact otrans hd1 (osymm hd2 (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1)) (litTy 1))
            (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkft (litTy 1)) (litTy 1)
            (disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1) mkgt (litTy 1)))
    exact otrans bf (otrans hmid (osymm bg hsg hdg) hdf hdg hsg) hsf hdf hsg
  have hu := srecFn_unfold inert_Case4HeadStep Case4HeadStep_ty hext he Obj.zeroTy
  have hb := beta_srecFn Case4HeadBody_ty (srecFnLam_ty Case4HeadStep_ty) he Obj.zeroTy
  rw [Case4HeadBody_inst_red] at hb
  have hsl : Tm env Γ (.app (.app (.app Case4HeadStep (srecFnLam Case4HeadStep)) e) zero) :=
    .app' (.app' (.app' (Case4HeadStep_ty.weak0 (Γ := Γ)) (srecFnLam_ty Case4HeadStep_ty) (by simp only [inert_fn2Ty.inst]; rfl)) he rfl) Obj.zeroTy rfl
  have hdl : Tm env Γ (disp7 (mod 7 e) (lit 1) (lit 1) (lit 1) (lit 1) (lit 1)
      (mul (Case4BaseT e) (add (NoLargeSortT (fst (div 7 e))) (.app (.app (srecFnLam Case4HeadStep) (snd (div 7 e))) zero))) (lit 1)) :=
    disp7Ty (by otype) (litTy 1) (litTy 1) (litTy 1) (litTy 1) (litTy 1)
      (mulTy (by otype) (addTy (by otype) (app0_fn2_ty' (srecFnLam_ty Case4HeadStep_ty) (by otype)))) (litTy 1)
  have h1 := otrans hu hb (srecFn_ty Case4HeadStep_ty he Obj.zeroTy) hsl hdl
  have hlam : Thm env Γ (.app (.app (srecFnLam Case4HeadStep) (snd (div 7 e))) zero =ₒ Case4HeadT (snd (div 7 e))) := by
    unfold Case4HeadT
    exact srecLam_app inert_Case4HeadStep Case4HeadStep_ty (by otype : Tm env Γ (snd (div 7 e))) Obj.zeroTy
  have hcon := Thm.congr (f := disp7 (mod 7 e.lift) (lit 1) (lit 1) (lit 1) (lit 1) (lit 1)
      (mul (Case4BaseT e.lift) (add (NoLargeSortT (fst (div 7 e.lift))) (.bvar 0))) (lit 1))
    (by otype) (app0_fn2_ty' (srecFnLam_ty Case4HeadStep_ty) (by otype)) (by otype) hlam
  onorm_c at hcon
  rw [show Case4HeadT e = srecFn Case4HeadStep e zero by unfold Case4HeadT; rfl]
  exact otrans h1 hcon (srecFn_ty Case4HeadStep_ty he Obj.zeroTy) hdl (by otype)

theorem Case4HeadT_pi {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) :
    Thm env Γ (Case4HeadT (piE D B) =ₒ mul (Case4BaseT (piE D B)) (add (NoLargeSortT D) (Case4HeadT B))) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  have h1 := Case4HeadT_unfold (piETy hD hB)
  unfold piE at h1 ⊢
  orw_ [h1, disp7_5 (heq := hm), hd, fst_pair hD hB, snd_pair hD hB]

private theorem Case4HeadT_non_pi {e : VExpr} (he : Tm env Γ e)
    (hne : Thm env Γ (¬ₒ (mod 7 e =ₒ lit 5))) :
    Thm env Γ (Case4HeadT e =ₒ lit 1) := by
  have hlt : Thm env Γ (mod 7 e <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
  refine cases_lt7_h (by otype) hlt (by otype)
    (fun hm => by onorm_c at hm ⊢; orw_ [Case4HeadT_unfold (weakNat he), disp7_0 (heq := hm)])
    (fun hm => by onorm_c at hm ⊢; orw_ [Case4HeadT_unfold (weakNat he), disp7_1 (heq := hm)])
    (fun hm => by onorm_c at hm ⊢; orw_ [Case4HeadT_unfold (weakNat he), disp7_2 (heq := hm)])
    (fun hm => by onorm_c at hm ⊢; orw_ [Case4HeadT_unfold (weakNat he), disp7_3 (heq := hm)])
    (fun hm => by onorm_c at hm ⊢; orw_ [Case4HeadT_unfold (weakNat he), disp7_4 (heq := hm)])
    (fun hm => Thm.exfalso (hne.weak.mp (by simpa only [VExpr_lift_nr, obj_simp] using hm)) (by otype))
    (fun hm => by onorm_c at hm ⊢; orw_ [Case4HeadT_unfold (weakNat he), disp7_6 (heq := hm)])

theorem Case4HeadT_is_pi {e : VExpr} (he : Tm env Γ e) (h0 : Thm env Γ (Case4HeadT e =ₒ zero)) :
    Thm env Γ (e =ₒ piE (fst (div 7 e)) (snd (div 7 e))) := by
  have hspec := div_mod_spec (k := 7) (by decide) he
  have hdiv := Thm.conjE1 (by otype) (by otype) hspec
  have hlt := Thm.conjE2 (by otype) (by otype) hspec
  have hm5 : Thm env Γ (mod 7 e =ₒ lit 5) := by
    refine cases_lt7_h (by otype) hlt (by otype)
      (fun hm => by
        olift_c h0; onorm_c at hm ⊢; orw_ [Case4HeadT_unfold (weakNat he), disp7_0 (heq := hm)] at h0
        exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype))
      (fun hm => by
        olift_c h0; onorm_c at hm ⊢; orw_ [Case4HeadT_unfold (weakNat he), disp7_1 (heq := hm)] at h0
        exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype))
      (fun hm => by
        olift_c h0; onorm_c at hm ⊢; orw_ [Case4HeadT_unfold (weakNat he), disp7_2 (heq := hm)] at h0
        exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype))
      (fun hm => by
        olift_c h0; onorm_c at hm ⊢; orw_ [Case4HeadT_unfold (weakNat he), disp7_3 (heq := hm)] at h0
        exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype))
      (fun hm => by
        olift_c h0; onorm_c at hm ⊢; orw_ [Case4HeadT_unfold (weakNat he), disp7_4 (heq := hm)] at h0
        exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype))
      (fun hm => by onorm_c at hm ⊢; exact hm)
      (fun hm => by
        olift_c h0; onorm_c at hm ⊢; orw_ [Case4HeadT_unfold (weakNat he), disp7_6 (heq := hm)] at h0
        exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype))
  unfold piE tagT; orw_ [hm5, ← Obj.pair_fst_snd (by otype : Tm env Γ (div 7 e))] at hdiv; exact hdiv

private theorem add_eq_zero_iff_both {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (h : Thm env Γ (add a b =ₒ zero)) : Thm env Γ (a =ₒ zero) ∧ Thm env Γ (b =ₒ zero) := by
  have ha0 : Thm env Γ (a =ₒ zero) := by
    refine cases_zero_succ ha (by otype) (by ointro_c hz; exact hz) ?_
    ointro_c; ointro_c hS; olift_c h
    orw_ [hS, succ_add] at h
    exact Thm.exfalso ((succ_ne_zero (by otype)).mp h) (by otype)
  have hb0 : Thm env Γ (b =ₒ zero) := by
    orw_ [ha0, zero_add hb] at h; exact h
  exact ⟨ha0, hb0⟩

private theorem mul_eq_zero_disj {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (h : Thm env Γ (mul a b =ₒ zero)) : Thm env Γ (a =ₒ zero ∨ₒ b =ₒ zero) := by
  refine cases_zero_succ ha (by otype) (by ointro_c hz; exact Thm.disjI1 (by otype) (by otype) hz) ?_
  ointro_c; ointro_c haS; olift_c h
  refine cases_zero_succ (by otype : Tm env _ b.lift.lift) (by otype)
    (by ointro_c hz; exact Thm.disjI2 (by otype) (by otype) hz) ?_
  ointro_c; ointro_c hbS; olift_c h; olift_c haS
  orw_ [haS, hbS, mul_succ, add_succ] at h
  exact Thm.exfalso ((succ_ne_zero (by otype)).mp h) (by otype)

theorem Case4HeadT_pi_cases {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B)
    (h0 : Thm env Γ (Case4HeadT (piE D B) =ₒ zero)) :
    Thm env Γ (Case4BaseT (piE D B) =ₒ zero ∨ₒ (NoLargeSortT D =ₒ zero ∧ₒ Case4HeadT B =ₒ zero)) := by
  orw_ [Case4HeadT_pi hD hB] at h0
  refine Thm.disjEH (by otype) (by otype) (by otype) (mul_eq_zero_disj (by otype) (by otype) h0)
    (fun hL => by onorm_c at hL ⊢; exact Thm.disjI1 (by otype) (by otype) hL)
    (fun hR => by
      onorm_c at hR ⊢
      obtain ⟨h1, h2⟩ := add_eq_zero_iff_both (by otype) (by otype) hR
      exact Thm.disjI2 (by otype) (by otype) (Thm.conjI (by otype) (by otype) h1 h2))

theorem Case4BaseT_elim {A : VExpr} (hA : Tm env Γ A) (h0 : Thm env Γ (Case4BaseT A =ₒ zero)) :
    let u := div 7 (snd (div 7 (fst (div 7 A))))
    Thm env Γ (le1T u =ₒ zero) ∧ Thm env Γ (levT u =ₒ lit 2) ∧
    Thm env Γ (A =ₒ recTyT u ∨ₒ (A =ₒ iotaZeroTyT u ∨ₒ A =ₒ iotaSuccTyT u)) := by
  intro u
  unfold Case4BaseT at h0
  obtain ⟨h1, h2⟩ := add_eq_zero_iff_both (by otype) (by otype) h0
  obtain ⟨hle1, heq2⟩ := add_eq_zero_iff_both (by otype) (by otype) h1
  have hlev2 := eq_of_eqzT_eq_zero (by otype) (litTy 2) heq2
  have hdisj : Thm env Γ (A =ₒ recTyT u ∨ₒ (A =ₒ iotaZeroTyT u ∨ₒ A =ₒ iotaSuccTyT u)) := by
    refine Thm.disjEH (by otype) (by otype) (by otype) (mul_eq_zero_disj (by otype) (by otype) h2)
      (fun hr => by
        onorm_c at hr ⊢
        exact Thm.disjI1 (by otype) (by otype) (eq_of_eqzT_eq_zero (by otype) (by otype) hr))
      (fun hrest => by
        onorm_c at hrest ⊢
        refine Thm.disjI2 (by otype) (by otype) ?_
        refine Thm.disjEH (by otype) (by otype) (by otype) (mul_eq_zero_disj (by otype) (by otype) hrest)
          (fun hz => by onorm_c at hz ⊢; exact Thm.disjI1 (by otype) (by otype) (eq_of_eqzT_eq_zero (by otype) (by otype) hz))
          (fun hs => by onorm_c at hs ⊢; exact Thm.disjI2 (by otype) (by otype) (eq_of_eqzT_eq_zero (by otype) (by otype) hs)))
  exact ⟨hle1, hlev2, hdisj⟩

private theorem extract_u_of_pi_motive {u B : VExpr} (hu : Tm env Γ u) (hB : Tm env Γ B) :
    Thm env Γ (div 7 (snd (div 7 (fst (div 7 (piE (motiveTyT u) B))))) =ₒ u) := by
  have hd1 := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair (motiveTyT u) B)) (litTy 5) (lit_lt (by decide))
  have hd2 := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair (numT (encExpr nat)) (sortE u))) (litTy 5) (lit_lt (by decide))
  have hd3 := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) hu (litTy 1) (lit_lt (by decide))
  unfold piE motiveTyT at hd1 ⊢
  unfold sortE at hd2 hd3
  orw_ [hd1, fst_pair, hd2, snd_pair, hd3]

theorem Case4BaseT_recTyT {u : VExpr} (hu : Tm env Γ u)
    (hle1 : Thm env Γ (le1T u =ₒ zero)) (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (Case4BaseT (recTyT u) =ₒ zero) := by
  have hu_eq : Thm env Γ (div 7 (snd (div 7 (fst (div 7 (recTyT u))))) =ₒ u) := by
    unfold recTyT; exact extract_u_of_pi_motive hu (by otype)
  unfold Case4BaseT
  orw_ [hu_eq, hle1, hu2, eqzT_eq_zero_of_eq (litTy 2) (litTy 2) (Thm.refl (litTy 2)),
    eqzT_eq_zero_of_eq (by otype) (by otype) (Thm.refl (by otype)),
    zero_add Obj.zeroTy, zero_mul, zero_add Obj.zeroTy]

theorem Case4BaseT_iotaZeroTyT {u : VExpr} (hu : Tm env Γ u)
    (hle1 : Thm env Γ (le1T u =ₒ zero)) (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (Case4BaseT (iotaZeroTyT u) =ₒ zero) := by
  have hu_eq : Thm env Γ (div 7 (snd (div 7 (fst (div 7 (iotaZeroTyT u))))) =ₒ u) := by
    unfold iotaZeroTyT; exact extract_u_of_pi_motive hu (by otype)
  unfold Case4BaseT
  orw_ [hu_eq, hle1, hu2, eqzT_eq_zero_of_eq (litTy 2) (litTy 2) (Thm.refl (litTy 2)),
    eqzT_eq_zero_of_eq (by otype) (by otype) (Thm.refl (by otype)),
    zero_add Obj.zeroTy, zero_mul, mul_zero, zero_add Obj.zeroTy]

theorem Case4BaseT_iotaSuccTyT {u : VExpr} (hu : Tm env Γ u)
    (hle1 : Thm env Γ (le1T u =ₒ zero)) (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (Case4BaseT (iotaSuccTyT u) =ₒ zero) := by
  have hu_eq : Thm env Γ (div 7 (snd (div 7 (fst (div 7 (iotaSuccTyT u))))) =ₒ u) := by
    unfold iotaSuccTyT; exact extract_u_of_pi_motive hu (by otype)
  unfold Case4BaseT
  orw_ [hu_eq, hle1, hu2, eqzT_eq_zero_of_eq (litTy 2) (litTy 2) (Thm.refl (litTy 2)),
    eqzT_eq_zero_of_eq (by otype) (by otype) (Thm.refl (by otype)),
    zero_add Obj.zeroTy, mul_zero, mul_zero, zero_add Obj.zeroTy]

theorem Case4HeadT_of_base {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B)
    (hb : Thm env Γ (Case4BaseT (piE D B) =ₒ zero)) :
    Thm env Γ (Case4HeadT (piE D B) =ₒ zero) := by
  orw_ [Case4HeadT_pi hD hB, hb, zero_mul]

theorem Case4HeadT_pi_small {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B)
    (hns : Thm env Γ (NoLargeSortT D =ₒ zero)) (hB4 : Thm env Γ (Case4HeadT B =ₒ zero)) :
    Thm env Γ (Case4HeadT (piE D B) =ₒ zero) := by
  orw_ [Case4HeadT_pi hD hB, hns, hB4, zero_add Obj.zeroTy, mul_zero]

/-! #### `liftT` and `instT` invariance of `recTyT`, `iotaZeroTyT`, `iotaSuccTyT`, and `Case4HeadT` -/

private theorem tag7_pair_congr' (t : Nat) {a1 a2 b1 b2 : VExpr}
    (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2)
    (ha : Thm env Γ (a1 =ₒ a2)) (hb : Thm env Γ (b1 =ₒ b2)) :
    Thm env Γ (tagT 7 t (pair a1 b1) =ₒ tagT 7 t (pair a2 b2)) := by
  have hp : Thm env Γ (pair a1 b1 =ₒ pair a2 b2) := by orw_ [ha, hb]
  unfold tagT; orw_ [hp]

private theorem liftT_pi_fix' {m D B k : VExpr}
    (hm : Tm env Γ m) (hD : Tm env Γ D) (hB : Tm env Γ B) (hk : Tm env Γ k)
    (hDf : Thm env Γ (liftT m D k =ₒ D)) (hBf : Thm env Γ (liftT m B (S k) =ₒ B)) :
    Thm env Γ (liftT m (tagT 7 5 (pair D B)) k =ₒ tagT 7 5 (pair D B)) :=
  otrans (liftT_forallE hm hD hB hk) (tag7_pair_congr' 5 (by otype) hD (by otype) hB hDf hBf)

private theorem instT_pi_fix' {D B a k : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (ha : Tm env Γ a) (hk : Tm env Γ k)
    (hDf : Thm env Γ (instT D a k =ₒ D)) (hBf : Thm env Γ (instT B a (S k) =ₒ B)) :
    Thm env Γ (instT (tagT 7 5 (pair D B)) a k =ₒ tagT 7 5 (pair D B)) :=
  otrans (instT_forallE hD hB ha hk) (tag7_pair_congr' 5 (by otype) hD (by otype) hB hDf hBf)

theorem liftT_iotaZeroTyT {m u k : VExpr} (hm : Tm env Γ m) (hu : Tm env Γ u) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (iotaZeroTyT u) k =ₒ iotaZeroTyT u) := by
  have hc3 : (VExpr.app (.bvar 2) Incomplete.zero).ClosedN 3 := by simp [Incomplete.zero, VExpr.ClosedN]
  have h1 : Thm env Γ (lit 1 ≤ₒ S k) := succ_le_succ Obj.zeroTy hk (zero_le hk)
  have h2 : Thm env Γ (lit 2 ≤ₒ S (S k)) := succ_le_succ (litTy 1) (STy hk) h1
  have h3 : Thm env Γ (lit 3 ≤ₒ S (S (S k))) := succ_le_succ (litTy 2) (STy (STy hk)) h2
  exact liftT_pi_fix' hm (by otype) (by otype) hk (liftT_motiveTyT hm hu hk)
    (liftT_pi_fix' hm (by otype) (by otype) (STy hk) (liftT_closed_expr zeroTy 1 closed_zeroTy hm (STy hk) h1)
      (liftT_pi_fix' hm (by otype) (by otype) (STy (STy hk)) (liftT_closed_expr succTy 2 closed_succTy hm (STy (STy hk)) h2)
        (liftT_closed_expr (.app (.bvar 2) Incomplete.zero) 3 hc3 hm (STy (STy (STy hk))) h3)))

theorem liftT_iotaSuccTyT {m u k : VExpr} (hm : Tm env Γ m) (hu : Tm env Γ u) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (iotaSuccTyT u) k =ₒ iotaSuccTyT u) := by
  have hc4 : (VExpr.app (.bvar 3) (.app Incomplete.succ (.bvar 0))).ClosedN 4 := by simp [Incomplete.succ, VExpr.ClosedN]
  have h1 : Thm env Γ (lit 1 ≤ₒ S k) := succ_le_succ Obj.zeroTy hk (zero_le hk)
  have h2 : Thm env Γ (lit 2 ≤ₒ S (S k)) := succ_le_succ (litTy 1) (STy hk) h1
  have h3 : Thm env Γ (lit 3 ≤ₒ S (S (S k))) := succ_le_succ (litTy 2) (STy (STy hk)) h2
  have h4 : Thm env Γ (lit 4 ≤ₒ S (S (S (S k)))) := succ_le_succ (litTy 3) (STy (STy (STy hk))) h3
  exact liftT_pi_fix' hm (by otype) (by otype) hk (liftT_motiveTyT hm hu hk)
    (liftT_pi_fix' hm (by otype) (by otype) (STy hk) (liftT_closed_expr zeroTy 1 closed_zeroTy hm (STy hk) h1)
      (liftT_pi_fix' hm (by otype) (by otype) (STy (STy hk)) (liftT_closed_expr succTy 2 closed_succTy hm (STy (STy hk)) h2)
        (liftT_pi_fix' hm (by otype) (by otype) (STy (STy (STy hk)))
          (liftT_closed_expr nat 0 closed_nat' hm (STy (STy (STy hk))) (zero_le (STy (STy (STy hk)))))
          (liftT_closed_expr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))) 4 hc4 hm (STy (STy (STy (STy hk)))) h4))))

theorem instT_motiveTyT {u a k : VExpr} (hu : Tm env Γ u) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (motiveTyT u) a k =ₒ motiveTyT u) :=
  instT_pi_fix' (by otype) (by otype) ha hk (instT_closed_expr nat 0 closed_nat' ha hk (zero_le hk)) (instT_sort hu ha (STy hk))

theorem instT_recTyT {u a k : VExpr} (hu : Tm env Γ u) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (recTyT u) a k =ₒ recTyT u) := by
  have hc4 : (VExpr.app (.bvar 3) (.bvar 0)).ClosedN 4 := by simp [VExpr.ClosedN]
  have h1 : Thm env Γ (lit 1 ≤ₒ S k) := succ_le_succ Obj.zeroTy hk (zero_le hk)
  have h2 : Thm env Γ (lit 2 ≤ₒ S (S k)) := succ_le_succ (litTy 1) (STy hk) h1
  have h3 : Thm env Γ (lit 3 ≤ₒ S (S (S k))) := succ_le_succ (litTy 2) (STy (STy hk)) h2
  have h4 : Thm env Γ (lit 4 ≤ₒ S (S (S (S k)))) := succ_le_succ (litTy 3) (STy (STy (STy hk))) h3
  exact instT_pi_fix' (by otype) (by otype) ha hk (instT_motiveTyT hu ha hk)
    (instT_pi_fix' (by otype) (by otype) ha (STy hk) (instT_closed_expr zeroTy 1 closed_zeroTy ha (STy hk) h1)
      (instT_pi_fix' (by otype) (by otype) ha (STy (STy hk)) (instT_closed_expr succTy 2 closed_succTy ha (STy (STy hk)) h2)
        (instT_pi_fix' (by otype) (by otype) ha (STy (STy (STy hk)))
          (instT_closed_expr nat 0 closed_nat' ha (STy (STy (STy hk))) (zero_le (STy (STy (STy hk)))))
          (instT_closed_expr (.app (.bvar 3) (.bvar 0)) 4 hc4 ha (STy (STy (STy (STy hk)))) h4))))

theorem instT_iotaZeroTyT {u a k : VExpr} (hu : Tm env Γ u) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (iotaZeroTyT u) a k =ₒ iotaZeroTyT u) := by
  have hc3 : (VExpr.app (.bvar 2) Incomplete.zero).ClosedN 3 := by simp [Incomplete.zero, VExpr.ClosedN]
  have h1 : Thm env Γ (lit 1 ≤ₒ S k) := succ_le_succ Obj.zeroTy hk (zero_le hk)
  have h2 : Thm env Γ (lit 2 ≤ₒ S (S k)) := succ_le_succ (litTy 1) (STy hk) h1
  have h3 : Thm env Γ (lit 3 ≤ₒ S (S (S k))) := succ_le_succ (litTy 2) (STy (STy hk)) h2
  exact instT_pi_fix' (by otype) (by otype) ha hk (instT_motiveTyT hu ha hk)
    (instT_pi_fix' (by otype) (by otype) ha (STy hk) (instT_closed_expr zeroTy 1 closed_zeroTy ha (STy hk) h1)
      (instT_pi_fix' (by otype) (by otype) ha (STy (STy hk)) (instT_closed_expr succTy 2 closed_succTy ha (STy (STy hk)) h2)
        (instT_closed_expr (.app (.bvar 2) Incomplete.zero) 3 hc3 ha (STy (STy (STy hk))) h3)))

theorem instT_iotaSuccTyT {u a k : VExpr} (hu : Tm env Γ u) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (iotaSuccTyT u) a k =ₒ iotaSuccTyT u) := by
  have hc4 : (VExpr.app (.bvar 3) (.app Incomplete.succ (.bvar 0))).ClosedN 4 := by simp [Incomplete.succ, VExpr.ClosedN]
  have h1 : Thm env Γ (lit 1 ≤ₒ S k) := succ_le_succ Obj.zeroTy hk (zero_le hk)
  have h2 : Thm env Γ (lit 2 ≤ₒ S (S k)) := succ_le_succ (litTy 1) (STy hk) h1
  have h3 : Thm env Γ (lit 3 ≤ₒ S (S (S k))) := succ_le_succ (litTy 2) (STy (STy hk)) h2
  have h4 : Thm env Γ (lit 4 ≤ₒ S (S (S (S k)))) := succ_le_succ (litTy 3) (STy (STy (STy hk))) h3
  exact instT_pi_fix' (by otype) (by otype) ha hk (instT_motiveTyT hu ha hk)
    (instT_pi_fix' (by otype) (by otype) ha (STy hk) (instT_closed_expr zeroTy 1 closed_zeroTy ha (STy hk) h1)
      (instT_pi_fix' (by otype) (by otype) ha (STy (STy hk)) (instT_closed_expr succTy 2 closed_succTy ha (STy (STy hk)) h2)
        (instT_pi_fix' (by otype) (by otype) ha (STy (STy (STy hk)))
          (instT_closed_expr nat 0 closed_nat' ha (STy (STy (STy hk))) (zero_le (STy (STy (STy hk)))))
          (instT_closed_expr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))) 4 hc4 ha (STy (STy (STy (STy hk)))) h4))))

theorem Case4BaseT_closed_liftT {A m k : VExpr} (hA : Tm env Γ A) (hm : Tm env Γ m) (hk : Tm env Γ k)
    (hb : Thm env Γ (Case4BaseT A =ₒ zero)) :
    Thm env Γ (liftT m A k =ₒ A) := by
  obtain ⟨_, _, hdisj⟩ := Case4BaseT_elim hA hb
  refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
    (fun hr => by onorm_c at hr ⊢; orw_ [hr, liftT_recTyT])
    (fun hrest => by
      onorm_c at hrest ⊢
      refine Thm.disjEH (by otype) (by otype) (by otype) hrest
        (fun hz => by onorm_c at hz ⊢; orw_ [hz, liftT_iotaZeroTyT])
        (fun hs => by onorm_c at hs ⊢; orw_ [hs, liftT_iotaSuccTyT]))

theorem Case4BaseT_closed_instT {A a k : VExpr} (hA : Tm env Γ A) (ha : Tm env Γ a) (hk : Tm env Γ k)
    (hb : Thm env Γ (Case4BaseT A =ₒ zero)) :
    Thm env Γ (instT A a k =ₒ A) := by
  obtain ⟨_, _, hdisj⟩ := Case4BaseT_elim hA hb
  refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
    (fun hr => by onorm_c at hr ⊢; orw_ [hr, instT_recTyT])
    (fun hrest => by
      onorm_c at hrest ⊢
      refine Thm.disjEH (by otype) (by otype) (by otype) hrest
        (fun hz => by onorm_c at hz ⊢; orw_ [hz, instT_iotaZeroTyT])
        (fun hs => by onorm_c at hs ⊢; orw_ [hs, instT_iotaSuccTyT]))

theorem Case4BaseT_closed_parSubT {A θ sh : VExpr} (hA : Tm env Γ A) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh)
    (hb : Thm env Γ (Case4BaseT A =ₒ zero)) :
    Thm env Γ (parSubT θ sh A =ₒ A) := by
  obtain ⟨_, _, hdisj⟩ := Case4BaseT_elim hA hb
  refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
    (fun hr => by onorm_c at hr ⊢; orw_ [hr, parSubT_recTyT])
    (fun hrest => by
      onorm_c at hrest ⊢
      refine Thm.disjEH (by otype) (by otype) (by otype) hrest
        (fun hz => by onorm_c at hz ⊢; orw_ [hz, parSubT_iotaZeroTyT])
        (fun hs => by onorm_c at hs ⊢; orw_ [hs, parSubT_iotaSuccTyT]))

private theorem NoLargeSortT_rec_parts :
    Thm env Γ (NoLargeSortT (numT (encExpr nat)) =ₒ zero) ∧
    Thm env Γ (NoLargeSortT (numT (encExpr zeroTy)) =ₒ zero) ∧
    Thm env Γ (NoLargeSortT (numT (encExpr succTy)) =ₒ zero) := by
  have hnat0 : Thm env Γ (NoLargeSortT (numT (encExpr nat)) =ₒ zero) := by
    unfold nat; orw_ [numT_enc_const ``Nat []]; exact NoLargeSortT_const (by otype) (by otype)
  have hzt0 : Thm env Γ (NoLargeSortT (numT (encExpr zeroTy)) =ₒ zero) := by
    unfold zeroTy; orw_ [numT_enc_app (.bvar 0) Incomplete.zero]; exact NoLargeSortT_app (by otype) (by otype)
  have hst0 : Thm env Γ (NoLargeSortT (numT (encExpr succTy)) =ₒ zero) := by
    unfold succTy
    orw_ [numT_enc_forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))]
    have h1 := NoLargeSortT_pi (env := env) (Γ := Γ) (by otype : Tm env Γ (numT (encExpr nat))) (by otype : Tm env Γ (numT (encExpr (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))))))
    unfold piE at h1; orw_ [h1, hnat0, zero_add]
    orw_ [numT_enc_forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))]
    have h2 := NoLargeSortT_pi (env := env) (Γ := Γ) (by otype : Tm env Γ (numT (encExpr (.app (.bvar 2) (.bvar 0))))) (by otype : Tm env Γ (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))))
    unfold piE at h2; orw_ [h2]
    orw_ [numT_enc_app (.bvar 2) (.bvar 0), numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1))]
    ohave ha1 : (NoLargeSortT (appE (numT (encExpr (.bvar 2))) (numT (encExpr (.bvar 0)))) =ₒ zero) := NoLargeSortT_app (by otype) (by otype)
    ohave ha2 : (NoLargeSortT (appE (numT (encExpr (.bvar 3))) (numT (encExpr (.app Incomplete.succ (.bvar 1))))) =ₒ zero) := NoLargeSortT_app (by otype) (by otype)
    unfold appE tagT at ha1 ha2; orw_ [ha1, ha2, add_zero]
  exact ⟨hnat0, hzt0, hst0⟩

private theorem levT_eq_one_or_two {Δ : List VExpr} {u : VExpr} (hu : Tm env Δ u)
    (hle : Thm env Δ (le1T u =ₒ zero)) : Thm env Δ (levT u =ₒ lit 1 ∨ₒ levT u =ₒ lit 2) :=
  (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp hle

private theorem levT_ge1_of_le1 {Δ : List VExpr} {u : VExpr} (hu : Tm env Δ u)
    (hle : Thm env Δ (le1T u =ₒ zero)) : Thm env Δ (lit 1 ≤ₒ levT u) :=
  Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two hu hle)
    (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact le_refl (litTy 1))
    (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact le_succ (litTy 1))

private theorem flevelT_sort_eq_succ {Δ : List VExpr} {u γ : VExpr}
    (hu : Tm env Δ u) (hγ : Tm env Δ γ) (hle : Thm env Δ (le1T u =ₒ zero)) :
    Thm env Δ (flevelT (tagT 7 1 u) γ =ₒ S (levT u)) := by
  have hadd2 : Thm env Δ (add (sub (levT u) (lit 1)) (lit 2) =ₒ S (S (sub (levT u) (lit 1)))) := by
    show Thm env Δ (add (sub (levT u) (lit 1)) (S (S zero)) =ₒ S (S (sub (levT u) (lit 1))))
    orw_ [add_succ (by otype) (STy Obj.zeroTy), add_succ (by otype) Obj.zeroTy, add_zero (by otype)]
  orw_ [flevelT_sort hu hγ, hadd2, succ_sub_one_of_pos (by otype) (levT_ge1_of_le1 hu hle)]

private theorem flevelT_inst_zero {Δ : List VExpr} {B a γ : VExpr}
    (hB : Tm env Δ B) (ha : Tm env Δ a) (hγ : Tm env Δ γ) :
    Thm env Δ (flevelT (instT B a zero) γ =ₒ flevelT B (S (pair (flevelT a γ) γ))) := by
  have h := (flevelT_instT (env := env)).weak0 (Γ := Δ)
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE h hB) ha) Obj.zeroTy)
    (by otype : Tm env Δ (S (pair (flevelT a γ) γ)))
  onorm_c at s
  have hprem : Thm env Δ (nthLvlT zero (S (pair (flevelT a γ) γ)) =ₒ flevelT a (tlL (dropLvlT zero (S (pair (flevelT a γ) γ))))) := by
    orw_ [nthLvlT_zero_cons (by otype) hγ, dropLvlT_zero (by otype), tlL_cons (by otype) hγ]
  have res := s.mp hprem
  orw_ [delLvlT_zero_cons (by otype) hγ] at res
  exact res

/-- Every `Case4BaseT (piE D B) = 0` has `NoLargeSortT B = 0` (its body after peeling the motive has no large sorts!). -/
theorem Case4BaseT_body_NoLargeSortT {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B)
    (hb : Thm env Γ (Case4BaseT (piE D B) =ₒ zero)) :
    Thm env Γ (NoLargeSortT B =ₒ zero) := by
  obtain ⟨_, _, hdisj⟩ := Case4BaseT_elim (piETy hD hB) hb
  have getB : ∀ {Δ : List VExpr} {D1 B1 D2 B2 : VExpr},
      Tm env Δ D1 → Tm env Δ B1 → Tm env Δ D2 → Tm env Δ B2 →
      Thm env Δ (tagT 7 5 (pair D1 B1) =ₒ tagT 7 5 (pair D2 B2)) → Thm env Δ (B1 =ₒ B2) := by
    intro Δ D1 B1 D2 B2 hD1 hB1 hD2 hB2 heq
    have hcon := Thm.congr (f := snd (div 7 (.bvar 0))) (by otype) (by otype) (by otype) heq
    onorm_c at hcon
    have hd1 := div_tag (env := env) (Γ := Δ) (k := 7) (by decide) (by otype : Tm env Δ (pair D1 B1)) (litTy 5) (lit_lt (by decide))
    have hd2 := div_tag (env := env) (Γ := Δ) (k := 7) (by decide) (by otype : Tm env Δ (pair D2 B2)) (litTy 5) (lit_lt (by decide))
    orw_ [hd1, hd2, snd_pair, snd_pair] at hcon; exact hcon
  let u0 := div 7 (snd (div 7 (fst (div 7 (piE D B)))))
  refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
    (fun hr => by
      onorm_c at hr ⊢
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hr
      have hr' : Thm env Γc (tagT 7 5 (pair D.lift B.lift) =ₒ
          tagT 7 5 (pair (motiveTyT u0.lift) (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy))
            (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))))))) := by
        unfold piE recTyT at hr; exact hr
      have hBeq := getB (Δ := Γc) (by otype) (by otype) (by otype) (by otype) hr'
      obtain ⟨hnat0, hzt0, hst0⟩ := NoLargeSortT_rec_parts (env := env) (Γ := Γc)
      ohave hb0 : (NoLargeSortT (numT (encExpr (.app (.bvar 3) (.bvar 0)))) =ₒ zero) := by
        orw_ [numT_enc_app (.bvar 3) (.bvar 0)]; exact NoLargeSortT_app (by otype) (by otype)
      have hp1 := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr zeroTy))) (by otype : Tm env Γc (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))))
      have hp2 := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr succTy))) (by otype : Tm env Γc (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))
      have hp3 := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr nat))) (by otype : Tm env Γc (numT (encExpr (.app (.bvar 3) (.bvar 0)))))
      unfold piE at hp1 hp2 hp3
      orw_ [hBeq, hp1, hzt0, zero_add, hp2, hst0, zero_add, hp3, hnat0, zero_add, hb0])
    (fun hrest => by
      onorm_c at hrest ⊢
      refine Thm.disjEH (by otype) (by otype) (by otype) hrest
        (fun hz => by
          onorm_c at hz ⊢
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
          have hz' : Thm env Γc (tagT 7 5 (pair D.lift.lift B.lift.lift) =ₒ
              tagT 7 5 (pair (motiveTyT u0.lift.lift) (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy))
                (numT (encExpr (.app (.bvar 2) Incomplete.zero))))))))) := by
            unfold piE iotaZeroTyT at hz; exact hz
          have hBeq := getB (Δ := Γc) (by otype) (by otype) (by otype) (by otype) hz'
          obtain ⟨_, hzt0, hst0⟩ := NoLargeSortT_rec_parts (env := env) (Γ := Γc)
          ohave hb0 : (NoLargeSortT (numT (encExpr (.app (.bvar 2) Incomplete.zero))) =ₒ zero) := by
            orw_ [numT_enc_app (.bvar 2) Incomplete.zero]; exact NoLargeSortT_app (by otype) (by otype)
          have hp1 := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr zeroTy))) (by otype : Tm env Γc (tagT 7 5 (pair (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))))
          have hp2 := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr succTy))) (by otype : Tm env Γc (numT (encExpr (.app (.bvar 2) Incomplete.zero))))
          unfold piE at hp1 hp2
          orw_ [hBeq, hp1, hzt0, zero_add, hp2, hst0, zero_add, hb0])
        (fun hs => by
          onorm_c at hs ⊢
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hs
          have hs' : Thm env Γc (tagT 7 5 (pair D.lift.lift B.lift.lift) =ₒ
              tagT 7 5 (pair (motiveTyT u0.lift.lift) (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy))
                (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))))))))) := by
            unfold piE iotaSuccTyT at hs; exact hs
          have hBeq := getB (Δ := Γc) (by otype) (by otype) (by otype) (by otype) hs'
          obtain ⟨hnat0, hzt0, hst0⟩ := NoLargeSortT_rec_parts (env := env) (Γ := Γc)
          ohave hb0 : (NoLargeSortT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) =ₒ zero) := by
            orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0))]; exact NoLargeSortT_app (by otype) (by otype)
          have hp1 := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr zeroTy))) (by otype : Tm env Γc (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))))))
          have hp2 := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr succTy))) (by otype : Tm env Γc (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))))
          have hp3 := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr nat))) (by otype : Tm env Γc (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))
          unfold piE at hp1 hp2 hp3
          orw_ [hBeq, hp1, hzt0, zero_add, hp2, hst0, zero_add, hp3, hnat0, zero_add, hb0]))

private theorem Case4HeadT_liftT_c :
    Thm env [] (∀ₒ e, ∀ₒ m, ∀ₒ k, Case4HeadT e =ₒ zero →ₒ Case4HeadT (liftT m e k) =ₒ zero) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ m, ∀ₒ k, Case4HeadT (.bvar 2) =ₒ zero →ₒ Case4HeadT (liftT m (.bvar 2) k) =ₒ zero)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm0 : Thm env Γc (mod 7 (mul (lit 7) (.bvar 3)) =ₒ zero) := by
      have h := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (.bvar 3)) Obj.zeroTy (lit_lt (by decide : 0 < 7))
      orw_ [add_zero] at h; exact h
    orw_ [Case4HeadT_unfold (by otype), disp7_0 (heq := hm0)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm1 := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (.bvar 3)) (litTy 1) (lit_lt (by decide))
    orw_ [Case4HeadT_unfold (by otype), disp7_1 (heq := hm1)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm2 := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (.bvar 3)) (litTy 2) (lit_lt (by decide))
    orw_ [Case4HeadT_unfold (by otype), disp7_2 (heq := hm2)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c; ointro_c; ointro_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm3 := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (pair (.bvar 6) (.bvar 5))) (litTy 3) (lit_lt (by decide))
    orw_ [Case4HeadT_unfold (by otype), disp7_3 (heq := hm3)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c; ointro_c; ointro_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm4 := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (pair (.bvar 6) (.bvar 5))) (litTy 4) (lit_lt (by decide))
    orw_ [Case4HeadT_unfold (by otype), disp7_4 (heq := hm4)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c h0
    -- ctx: 0:h0, 1:k, 2:m, 3:ih2, 4:_ih1, 5:B, 6:D
    have hsp := Case4HeadT_pi_cases (by otype : Tm env _ (.bvar 6)) (by otype : Tm env _ (.bvar 5)) h0
    refine Thm.disjEH (by otype) (by otype) (by otype) hsp
      (fun hb => by
        olift_c h0; onorm_c at hb ⊢
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hb
        have hcl := Case4BaseT_closed_liftT (by otype : Tm env Γc (piE (.bvar 7) (.bvar 6))) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) hb
        unfold piE tagT at hcl; orw_ [hcl]; exact h0)
      (fun hsm => by
        olift_c ih2; onorm_c at hsm ⊢
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hsm
        have hns := Thm.conjE1 (by otype) (by otype) hsm
        have hB4 := Thm.conjE2 (by otype) (by otype) hsm
        have s := Thm.allE (Thm.allE ih2 (by otype : Tm env Γc (.bvar 3))) (STy (by otype : Tm env Γc (.bvar 2)))
        onorm_c at s
        have hl := liftT_forallE (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 2))
        unfold tagT at hl; orw_ [hl]
        have hp := Case4HeadT_pi_small (by otype : Tm env Γc (liftT (.bvar 3) (.bvar 7) (.bvar 2)))
          (by otype : Tm env Γc (liftT (.bvar 3) (.bvar 6) (S (.bvar 2)))) (by orw_ [NoLargeSortT_liftT, hns]) (s.mp hB4)
        unfold piE tagT at hp; exact hp)
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ih; ointro_c; ointro_c; ointro_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm6 := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (pair (.bvar 6) (pair (.bvar 5) (.bvar 4)))) (litTy 6) (lit_lt (by decide))
    orw_ [Case4HeadT_unfold (by otype), disp7_6 (heq := hm6)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)

theorem Case4HeadT_liftT {e m k : VExpr} (he : Tm env Γ e) (hm : Tm env Γ m) (hk : Tm env Γ k)
    (h0 : Thm env Γ (Case4HeadT e =ₒ zero)) :
    Thm env Γ (Case4HeadT (liftT m e k) =ₒ zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Case4HeadT_liftT_c (env := env)).weak0 he) hm) hk
  onorm_c at s; exact s.mp h0

private theorem Case4HeadT_instT_c :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ k, Case4HeadT e =ₒ zero →ₒ NoLargeSortT a =ₒ zero →ₒ
      Case4HeadT (instT e a k) =ₒ zero) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ a, ∀ₒ k, Case4HeadT (.bvar 2) =ₒ zero →ₒ NoLargeSortT a =ₒ zero →ₒ
      Case4HeadT (instT (.bvar 2) a k) =ₒ zero)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h0; ointro_c _ha; olift_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm0 : Thm env Γc (mod 7 (mul (lit 7) (.bvar 4)) =ₒ zero) := by
      have h := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (.bvar 4)) Obj.zeroTy (lit_lt (by decide : 0 < 7))
      orw_ [add_zero] at h; exact h
    orw_ [Case4HeadT_unfold (by otype), disp7_0 (heq := hm0)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h0; ointro_c _ha; olift_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm1 := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (.bvar 4)) (litTy 1) (lit_lt (by decide))
    orw_ [Case4HeadT_unfold (by otype), disp7_1 (heq := hm1)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h0; ointro_c _ha; olift_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm2 := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (.bvar 4)) (litTy 2) (lit_lt (by decide))
    orw_ [Case4HeadT_unfold (by otype), disp7_2 (heq := hm2)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c; ointro_c; ointro_c h0; ointro_c _ha; olift_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm3 := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (pair (.bvar 7) (.bvar 6))) (litTy 3) (lit_lt (by decide))
    orw_ [Case4HeadT_unfold (by otype), disp7_3 (heq := hm3)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c; ointro_c; ointro_c h0; ointro_c _ha; olift_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm4 := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (pair (.bvar 7) (.bvar 6))) (litTy 4) (lit_lt (by decide))
    orw_ [Case4HeadT_unfold (by otype), disp7_4 (heq := hm4)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c h0; ointro_c ha; olift_c h0
    -- ctx: 0:ha, 1:h0, 2:k, 3:a, 4:ih2, 5:_ih1, 6:B, 7:D
    have hsp := Case4HeadT_pi_cases (by otype : Tm env _ (.bvar 7)) (by otype : Tm env _ (.bvar 6)) h0
    refine Thm.disjEH (by otype) (by otype) (by otype) hsp
      (fun hb => by
        olift_c h0; onorm_c at hb ⊢
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hb
        have hcl := Case4BaseT_closed_instT (by otype : Tm env Γc (piE (.bvar 8) (.bvar 7))) (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3)) hb
        unfold piE tagT at hcl; orw_ [hcl]; exact h0)
      (fun hsm => by
        olift_c ih2; olift_c ha; onorm_c at hsm ⊢
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hsm
        have hns := Thm.conjE1 (by otype) (by otype) hsm
        have hB4 := Thm.conjE2 (by otype) (by otype) hsm
        have s := Thm.allE (Thm.allE ih2 (by otype : Tm env Γc (.bvar 4))) (STy (by otype : Tm env Γc (.bvar 3)))
        onorm_c at s
        have hi := instT_forallE (by otype : Tm env Γc (.bvar 8)) (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3))
        unfold tagT at hi; orw_ [hi]
        have hp := Case4HeadT_pi_small (by otype : Tm env Γc (instT (.bvar 8) (.bvar 4) (.bvar 3)))
          (by otype : Tm env Γc (instT (.bvar 7) (.bvar 4) (S (.bvar 3)))) (NoLargeSortT_instT (by otype) (by otype) (by otype) hns ha) ((s.mp hB4).mp ha)
        unfold piE tagT at hp; exact hp)
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ih; ointro_c; ointro_c; ointro_c h0; ointro_c _ha; olift_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm6 := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (pair (.bvar 7) (pair (.bvar 6) (.bvar 5)))) (litTy 6) (lit_lt (by decide))
    orw_ [Case4HeadT_unfold (by otype), disp7_6 (heq := hm6)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)

theorem Case4HeadT_instT {e a k : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a) (hk : Tm env Γ k)
    (h0 : Thm env Γ (Case4HeadT e =ₒ zero)) (hans : Thm env Γ (NoLargeSortT a =ₒ zero)) :
    Thm env Γ (Case4HeadT (instT e a k) =ₒ zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Case4HeadT_instT_c (env := env)).weak0 he) ha) hk
  onorm_c at s; exact (s.mp h0).mp hans

private theorem Case4HeadT_parSubT_c :
    Thm env [] (∀ₒ e, ∀ₒ θ, ∀ₒ sh, Case4HeadT e =ₒ zero →ₒ
      (∀ₒ i, NoLargeSortT (nthBvarT i θ sh) =ₒ zero) →ₒ
      Case4HeadT (parSubT θ sh e) =ₒ zero) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ θ, ∀ₒ sh, Case4HeadT (.bvar 2) =ₒ zero →ₒ
      (∀ₒ i, NoLargeSortT (nthBvarT i θ sh) =ₒ zero) →ₒ
      Case4HeadT (parSubT θ sh (.bvar 2)) =ₒ zero)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h0; ointro_c _hns; olift_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm0 : Thm env Γc (mod 7 (mul (lit 7) (.bvar 4)) =ₒ zero) := by
      have h := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (.bvar 4)) Obj.zeroTy (lit_lt (by decide : 0 < 7))
      orw_ [add_zero] at h; exact h
    orw_ [Case4HeadT_unfold (by otype), disp7_0 (heq := hm0)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h0; ointro_c _hns; olift_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm1 := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (.bvar 4)) (litTy 1) (lit_lt (by decide))
    orw_ [Case4HeadT_unfold (by otype), disp7_1 (heq := hm1)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h0; ointro_c _hns; olift_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm2 := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (.bvar 4)) (litTy 2) (lit_lt (by decide))
    orw_ [Case4HeadT_unfold (by otype), disp7_2 (heq := hm2)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c; ointro_c; ointro_c h0; ointro_c _hns; olift_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm3 := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (pair (.bvar 7) (.bvar 6))) (litTy 3) (lit_lt (by decide))
    orw_ [Case4HeadT_unfold (by otype), disp7_3 (heq := hm3)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c; ointro_c; ointro_c h0; ointro_c _hns; olift_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm4 := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (pair (.bvar 7) (.bvar 6))) (litTy 4) (lit_lt (by decide))
    orw_ [Case4HeadT_unfold (by otype), disp7_4 (heq := hm4)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c h0; ointro_c hns; olift_c h0
    -- ctx: 0:hns, 1:h0, 2:sh, 3:θ, 4:ih2, 5:_ih1, 6:B, 7:D
    have hsp := Case4HeadT_pi_cases (by otype : Tm env _ (.bvar 7)) (by otype : Tm env _ (.bvar 6)) h0
    refine Thm.disjEH (by otype) (by otype) (by otype) hsp
      (fun hb => by
        olift_c h0; onorm_c at hb ⊢
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hb
        have hcl := Case4BaseT_closed_parSubT (by otype : Tm env Γc (piE (.bvar 8) (.bvar 7))) (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3)) hb
        unfold piE tagT at hcl; orw_ [hcl]; exact h0)
      (fun hsm => by
        olift_c ih2; olift_c hns; onorm_c at hsm ⊢
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hsm
        have hDns := Thm.conjE1 (by otype) (by otype) hsm
        have hB4 := Thm.conjE2 (by otype) (by otype) hsm
        have hns_ext : Thm env Γc (∀ₒ i, NoLargeSortT (nthBvarT i (extSubT (.bvar 5)) (S (.bvar 4))) =ₒ zero) := by
          dsimp only [Γc]; ointro_c; olift_c hns
          refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
          · ointro_c hi0
            orw_ [hi0, nthBvarT_extSubT_zero (by otype) (by otype), NoLargeSortT_bvar Obj.zeroTy]
          · ointro_c; ointro_c hiS; olift_c hns
            have s := Thm.allE hns (by otype : Tm env _ (.bvar 1)); onorm_c at s
            orw_ [hiS, nthBvarT_extSubT_succ (by otype) (by otype) (by otype), NoLargeSortT_liftT (litTy 1) (by otype) Obj.zeroTy, s]
        have s := Thm.allE (Thm.allE ih2 (by otype : Tm env Γc (extSubT (.bvar 4)))) (STy (by otype : Tm env Γc (.bvar 3)))
        onorm_c at s
        have hp := parSubT_pi (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 8)) (by otype : Tm env Γc (.bvar 7))
        unfold piE tagT at hp; orw_ [hp]
        have hres := Case4HeadT_pi_small (by otype : Tm env Γc (parSubT (.bvar 4) (.bvar 3) (.bvar 8)))
          (by otype : Tm env Γc (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) (.bvar 7)))
          (NoLargeSortT_parSubT (by otype) (by otype) (by otype) hDns hns) ((s.mp hB4).mp hns_ext)
        unfold piE tagT at hres; exact hres)
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ih; ointro_c; ointro_c; ointro_c h0; ointro_c _hns; olift_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hm6 := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (pair (.bvar 7) (pair (.bvar 6) (.bvar 5)))) (litTy 6) (lit_lt (by decide))
    orw_ [Case4HeadT_unfold (by otype), disp7_6 (heq := hm6)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)

theorem Case4HeadT_parSubT {e θ sh : VExpr} (he : Tm env Γ e) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh)
    (h0 : Thm env Γ (Case4HeadT e =ₒ zero))
    (hns : Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero)) :
    Thm env Γ (Case4HeadT (parSubT θ sh e) =ₒ zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Case4HeadT_parSubT_c (env := env)).weak0 he) hθ) hsh
  onorm_c at s; exact (s.mp h0).mp hns

/-! #### `CtxCase4HeadT` and `bdefeq_Case4HeadT_nat` -/

theorem CtxCase4HeadT_zero {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (CtxCase4HeadT zero γ) := by
  unfold CtxCase4HeadT; ointro_c; ointro_c; ointro_c hlk; ointro_c _hlg; ointro_c _hf2
  olift_c hlk; olift_c hlk
  orw_ [lookT_zero (by otype)] at hlk
  exact Thm.exfalso ((succ_ne_zero (by otype : Tm env _ (.bvar 3))).mp (osymm hlk)) (by otype)

theorem CtxCase4HeadT_cons {g γ D : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) (hD : Tm env Γ D)
    (hok : Thm env Γ (CtxCase4HeadT g γ))
    (hD4 : Thm env Γ (zero <ₒ isLargeT D γ →ₒ flevelT D γ =ₒ lit 2 →ₒ Case4HeadT D =ₒ zero)) :
    Thm env Γ (CtxCase4HeadT (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))) := by
  unfold CtxCase4HeadT; ointro_c; ointro_c; ointro_c hlk; ointro_c hlg; ointro_c hf2
  -- ctx: 0:hf2, 1:hlg, 2:hlk, 3:U, 4:i
  refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
  · ointro_c hi0
    olift_c hlk; olift_c hlg; olift_c hf2; olift_c hD4
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hi0
    have hD6 : Tm env Γc D.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hD)))))
    have hg6 : Tm env Γc g.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hg)))))
    have hγ6 : Tm env Γc γ.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hγ)))))
    orw_ [hi0, lookT_cons_zero hD6 hg6] at hlk
    have hUeq := (succ_inj (by otype) (by otype)).mp hlk
    orw_ [← hUeq, flevelT_lift1_zero hD6 (by otype) hγ6] at hf2
    have hlgD : Thm env Γc (zero <ₒ isLargeT D.lift.lift.lift.lift.lift.lift γ.lift.lift.lift.lift.lift.lift) := by
      have h1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_lift1_c (env := env)).weak0 hD6)
        (by otype : Tm env Γc (sub (flevelT D.lift.lift.lift.lift.lift.lift γ.lift.lift.lift.lift.lift.lift) (lit 1)))) Obj.zeroTy) hγ6
      onorm_c at h1; orw_ [insLvlT_zero] at h1
      orw_ [← hUeq, h1] at hlg; exact hlg
    orw_ [← hUeq]
    exact Case4HeadT_liftT hD6 (litTy 1) Obj.zeroTy ((hD4.mp hlgD).mp hf2)
  · ointro_c; ointro_c hiS
    olift_c hlk; olift_c hlg; olift_c hf2; olift_c hok
    orw_ [hiS] at hlk
    refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
    · ointro_c hv0; olift_c hlk
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hv0
      have hz := lookT_cons_succ_zero (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift.lift.lift)
        (by otype : Tm env Γc g.lift.lift.lift.lift.lift.lift.lift.lift) (by otype) hv0
      exact Thm.exfalso ((succ_ne_zero (by otype : Tm env Γc (.bvar 6))).mp (otrans (osymm hlk) hz)) (by otype)
    · ointro_c; ointro_c hvS; olift_c hlk; olift_c hlg; olift_c hf2; olift_c hok
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hvS
      have hS := lookT_cons_succ_succ (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (by otype : Tm env Γc g.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype) (by otype) hvS
      have hUeq := (succ_inj (by otype) (by otype)).mp (otrans (osymm hlk) hS)
      orw_ [hUeq, flevelT_lift1_zero (by otype) (by otype) (by otype)] at hf2
      have hlgV : Thm env Γc (zero <ₒ isLargeT (.bvar 1) γ.lift.lift.lift.lift.lift.lift.lift.lift.lift) := by
        have h1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_lift1_c (env := env)).weak0 (by otype : Tm env Γc (.bvar 1)))
          (by otype : Tm env Γc (sub (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift.lift γ.lift.lift.lift.lift.lift.lift.lift.lift.lift) (lit 1)))) Obj.zeroTy)
          (by otype : Tm env Γc γ.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        onorm_c at h1; orw_ [insLvlT_zero] at h1
        orw_ [hUeq, h1] at hlg; exact hlg
      have s := Thm.allE (Thm.allE hok (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 1))
      onorm_c at s
      orw_ [hUeq]
      exact Case4HeadT_liftT (by otype) (litTy 1) Obj.zeroTy (((s.mp hvS).mp hlgV).mp hf2)

private def case4HeadP (g _e1 _e2 T : VExpr) : VExpr :=
  CtxSortsOKT g →ₒ ∀ₒ γ, FLevelOKT g.lift γ →ₒ CtxCase4HeadT g.lift γ →ₒ
    zero <ₒ isLargeT T.lift γ →ₒ flevelT T.lift γ =ₒ lit 2 →ₒ Case4HeadT T.lift =ₒ zero

private theorem case4HeadP_liftN {g e1 e2 T : VExpr} {m k : Nat} :
    (case4HeadP g e1 e2 T).liftN m k = case4HeadP (g.liftN m k) (e1.liftN m k) (e2.liftN m k) (T.liftN m k) := by
  simp only [case4HeadP, imp_liftN, all_liftN_nr, sub_liftN_eq, S_liftN_nr, EqN_liftN, CtxSortsOKT_liftN,
    FLevelOKT_liftN, CtxCase4HeadT_liftN, zero_liftN, isLargeT_liftN, flevelT_liftN, lit_liftN,
    Case4HeadT_liftN, VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ, ite_true]

private theorem case4HeadP_inst {g e1 e2 T x : VExpr} {k : Nat} :
    (case4HeadP g e1 e2 T).inst x k = case4HeadP (g.inst x k) (e1.inst x k) (e2.inst x k) (T.inst x k) := by
  simp only [case4HeadP, imp_inst, all_inst_nr, sub_inst_eq, S_inst_nr, EqN_inst, CtxSortsOKT_inst,
    FLevelOKT_inst, CtxCase4HeadT_inst, zero_inst, isLargeT_inst, flevelT_inst, lit_inst,
    Case4HeadT_inst, VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ, ite_true]

/-- Every Case-4 type (`0 < isLargeT T γ ∧ flevelT T γ = 2`) derived in `BDeriv natT`
satisfies `Case4HeadT T = 0` (i.e. is a small-domain `Pi`-spine around `recTyT u`, `iotaZeroTyT u`,
or `iotaSuccTyT u` with `le1T u = 0 ∧ levT u = 2`). -/
theorem bdefeq_Case4HeadT_nat {g e1 e2 T γ : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hT : Tm env Γ T) (hγ : Tm env Γ γ)
    (hd : Thm env Γ (BDeriv natT g e1 e2 T))
    (hcs : Thm env Γ (CtxSortsOKT g))
    (hfl : Thm env Γ (FLevelOKT g γ))
    (hc4 : Thm env Γ (CtxCase4HeadT g γ))
    (hlg : Thm env Γ (zero <ₒ isLargeT T γ))
    (hf2 : Thm env Γ (flevelT T γ =ₒ lit 2)) :
    Thm env Γ (Case4HeadT T =ₒ zero) := by
  have hPty : ∀ {Δ g e1 e2 T}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ T →
      env.HasType Δ (case4HeadP g e1 e2 T) (.sort .zero) := fun _ _ _ _ => by unfold case4HeadP; otype
  have hP := BDeriv.ind case4HeadP hPty (fun _ _ _ _ _ _ => case4HeadP_liftN) (fun _ _ _ _ _ _ => case4HeadP_inst)
    -- 0: bvar
    (fun {Δ g i A} _ hi _ hlk => by
      unfold case4HeadP; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c hc4; ointro_c hlg; ointro_c hf2
      olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk
      olift_c hc4; olift_c hc4; olift_c hlg
      have s := Thm.allE (Thm.allE hc4 (by otype : Tm env _ i.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env _ A.lift.lift.lift.lift.lift.lift)
      onorm_c at s; exact ((s.mp hlk).mp hlg).mp hf2)
    -- 1: symm
    (fun _ _ _ _ _ ih => ih)
    -- 2: trans
    (fun _ _ _ _ _ _ _ ih1 _ => ih1)
    -- 3: sortDF
    (fun {Δ _ l1 _} _ hl1 _ h1 _ => by
      unfold case4HeadP; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc4; ointro_c _hlg; ointro_c hf2
      olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1
      ohave hlv : (levT (tagT 4 1 l1.lift.lift.lift.lift.lift.lift) =ₒ lit 2) := by
        orw_ [levT_succ (by otype), h1, ifzT_eq_succ (litTy 1) Obj.zeroTy Obj.zeroTy (STy (litTy 1)) (Thm.refl (litTy 1))]
        exact Thm.refl (litTy 2)
      orw_ [flevelT_sort (by otype) (by otype), hlv, lit_sub 2 1, add_lit 1 2] at hf2
      exact Thm.exfalso ((lit_ne (i := 3) (j := 2) (by decide)).mp hf2) (by otype))
    -- 4: constDF
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_constDF_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k l1 _ hl1 _ hle1 _ _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [case4HeadP_liftN]; unfold case4HeadP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc4; ointro_c hlg; ointro_c _hf2
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hlg
          orw_ [hA'] at hlg; orw_ [hA']
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hlg
          have hlev2 : Thm env Γc (levT l1.lift.lift.lift.lift.lift.lift =ₒ lit 2) := by
            refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle1)
              (fun hu1 => by
                dsimp only [Γc]; olift_c hlg; onorm_c at hu1 ⊢
                let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hu1
                have hns : Thm env Γc1 (NoLargeSortT (recTyT l1.lift.lift.lift.lift.lift.lift.lift) =ₒ zero) := by
                  obtain ⟨hnat0, hzt0, hst0⟩ := NoLargeSortT_rec_parts (env := env) (Γ := Γc1)
                  ohave hb0 : (NoLargeSortT (numT (encExpr (.app (.bvar 3) (.bvar 0)))) =ₒ zero) := by
                    orw_ [numT_enc_app (.bvar 3) (.bvar 0)]; exact NoLargeSortT_app (by otype) (by otype)
                  unfold recTyT
                  have hp1 := NoLargeSortT_pi (by otype : Tm env Γc1 (motiveTyT l1.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γc1 (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))))))
                  have hp2 := NoLargeSortT_pi (by otype : Tm env Γc1 (numT (encExpr zeroTy))) (by otype : Tm env Γc1 (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))))
                  have hp3 := NoLargeSortT_pi (by otype : Tm env Γc1 (numT (encExpr succTy))) (by otype : Tm env Γc1 (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))
                  have hp4 := NoLargeSortT_pi (by otype : Tm env Γc1 (numT (encExpr nat))) (by otype : Tm env Γc1 (numT (encExpr (.app (.bvar 3) (.bvar 0)))))
                  unfold piE at hp1 hp2 hp3 hp4
                  orw_ [hp1, NoLargeSortT_motiveTyT_u1 (by otype) hu1, zero_add,
                    hp2, hzt0, zero_add, hp3, hst0, zero_add, hp4, hnat0, zero_add, hb0]
                orw_ [isLargeT_zero_of_NoLargeSortT (by otype) (by otype) hns] at hlg
                exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
              (fun hu2 => by onorm_c at hu2 ⊢; exact hu2)
          unfold recTyT
          exact Case4HeadT_of_base (by otype) (by otype) (Case4BaseT_recTyT (by otype) hle1 hlev2))
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [case4HeadP_liftN]; unfold case4HeadP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc4; ointro_c hlg; ointro_c _hf2
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hlg
          orw_ [hA'] at hlg
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hlg
          have hns : Thm env Γc (NoLargeSortT (numT (encExpr (.forallE nat nat))) =ₒ zero) := by
            have hnat0 : Thm env Γc (NoLargeSortT (numT (encExpr nat)) =ₒ zero) := by
              unfold nat; orw_ [numT_enc_const ``Nat []]; exact NoLargeSortT_const (by otype) (by otype)
            have hp := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr nat))) (by otype : Tm env Γc (numT (encExpr nat)))
            unfold piE tagT at hp; orw_ [numT_enc_forallE nat nat, hp, hnat0, zero_add Obj.zeroTy]
          orw_ [isLargeT_zero_of_NoLargeSortT (by otype) (by otype) hns] at hlg
          exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [case4HeadP_liftN]; unfold case4HeadP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc4; ointro_c hlg; ointro_c _hf2
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hlg
          orw_ [hA'] at hlg
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hlg
          have h0 : Thm env Γc (isLargeT (numT (encExpr nat)) (.bvar 4) =ₒ zero) := by
            unfold nat; orw_ [numT_enc_const ``Nat []]; exact isLargeT_const (by otype) (by otype) (by otype)
          orw_ [h0] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [case4HeadP_liftN]; unfold case4HeadP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc4; ointro_c _hlg; ointro_c hf2
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          orw_ [hA'] at hf2
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf2
          have hflN : Thm env Γc (flevelT (numT (encExpr (.sort (.succ .zero)))) (.bvar 4) =ₒ lit 3) := by
            have h1 : encLevel (.succ .zero) = 1 := rfl
            ohave h1t : (tagT 4 1 zero =ₒ lit 1) := by unfold tagT; orw_ [mul_zero, zero_add]
            ohave hlv : (levT (numT (encLevel (.succ .zero))) =ₒ lit 2) := by
              rw [h1]; orw_ [numT_lit 1, ← h1t, levT_succ Obj.zeroTy, levT_zero]
              rw [lit_eq_succ (j := 0)]; exact ifzT_succ Obj.zeroTy Obj.zeroTy (litTy 2)
            orw_ [numT_enc_sort (.succ .zero), flevelT_sort (by otype) (by otype), hlv, lit_sub 2 1, add_lit 1 2]
          orw_ [hflN] at hf2
          exact Thm.exfalso ((lit_ne (i := 3) (j := 2) (by decide)).mp hf2) (by otype)))
    -- 5: appDF
    (fun {Δ g D B f1 f2 a1 a2} _ _ _ _ _ _ _ _ hda ihf _iha => by
      unfold case4HeadP at ihf ⊢
      ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hc4; ointro_c hlg; ointro_c hf2
      olift_c ihf; olift_c hcs; olift_c hfl; olift_c hc4; olift_c hlg; olift_c hda
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf2
      have ha_ns := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hda)
      have ha_sm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γc (.bvar 4)) ha_ns
      have ha_ty := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 4)) hda hcs hfl).2
      ohave ha_sub : (flevelT a1.lift.lift.lift.lift.lift.lift (.bvar 4) =ₒ sub (flevelT D.lift.lift.lift.lift.lift.lift (.bvar 4)) (lit 1)) := by
        orw_ [← ha_ty, sub_one_succ (by otype)]
      orw_ [flevelT_inst_zero (by otype) (by otype) (by otype), ha_sub] at hf2
      have hlg_B : Thm env Γc (zero <ₒ isLargeT B.lift.lift.lift.lift.lift.lift (S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift (.bvar 4)) (lit 1)) (.bvar 4)))) := by
        have h1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_inst_c (env := env)).weak0
          (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γc a1.lift.lift.lift.lift.lift.lift)) Obj.zeroTy) (by otype : Tm env Γc (.bvar 4))
        onorm_c at h1
        orw_ [liftT_zero_n (by otype) Obj.zeroTy, insLvlT_zero] at h1
        orw_ [h1.mp ha_sm, ha_sub] at hlg; exact hlg
      have hfl_pi : Thm env Γc (flevelT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift)) (.bvar 4) =ₒ lit 2) := by
        orw_ [flevelT_forallE, hf2]
      have hlg_pi : Thm env Γc (zero <ₒ isLargeT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift)) (.bvar 4)) := by
        have hp := isLargeT_pi (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc (.bvar 4))
        unfold piE at hp; orw_ [hp, hf2, lit_sub 2 1]
        rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
        refine cases_zero_succ (by otype : Tm env Γc (isLargeT D.lift.lift.lift.lift.lift.lift (.bvar 4))) (by otype) ?_ ?_
        · ointro_c hz; olift_c hlg_B; orw_ [hz, ifzT_zero]; exact hlg_B
        · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]; exact zero_lt_succ Obj.zeroTy
      have sf := Thm.allE (ihf.mp hcs) (by otype : Tm env Γc (.bvar 4)); onorm_c at sf
      have hpi4 := (((sf.mp hfl).mp hc4).mp hlg_pi).mp hfl_pi
      have hsp := Case4HeadT_pi_cases (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift) hpi4
      refine Thm.disjEH (by otype) (by otype) (by otype) hsp
        (fun hb => by
          dsimp only [Γc] at hlg_B; olift_c hlg_B; onorm_c at hb ⊢
          have hBns := Case4BaseT_body_NoLargeSortT (by otype) (by otype) hb
          orw_ [isLargeT_zero_of_NoLargeSortT (by otype) (by otype) hBns] at hlg_B
          exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg_B) (by otype))
        (fun hsm => by
          olift_c ha_ns; onorm_c at hsm ⊢
          exact Case4HeadT_instT (by otype) (by otype) Obj.zeroTy (Thm.conjE2 (by otype) (by otype) hsm) ha_ns))
    -- 6: lamDF
    (fun {Δ g u D1 D2 b1 b2 B} _ _ _ _ _ _ _ hdD _ _ ihb => by
      unfold case4HeadP at ihb ⊢
      ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hc4; ointro_c hlg; ointro_c hf2
      olift_c ihb; olift_c hcs; olift_c hfl; olift_c hc4; olift_c hlg; olift_c hdD
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf2
      have hDns := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hdD)
      have hDsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γc (.bvar 4)) hDns
      have hDs := Thm.conjE1 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdD hcs)
      have hDfl := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 4)) hdD hcs hfl).2
      have hus := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdD hcs))
      orw_ [sortsOKT_sort (by otype)] at hus
      orw_ [flevelT_sort_eq_succ (by otype) (by otype) hus] at hDfl
      have hDge1 : Thm env Γc (lit 1 ≤ₒ flevelT D1.lift.lift.lift.lift.lift.lift (.bvar 4)) := by
        orw_ [(succ_inj (by otype) (by otype)).mp hDfl]; exact levT_ge1_of_le1 (by otype) hus
      orw_ [flevelT_forallE] at hf2
      have hlg_B : Thm env Γc (zero <ₒ isLargeT B.lift.lift.lift.lift.lift.lift (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift (.bvar 4)) (lit 1)) (.bvar 4)))) := by
        have hp := isLargeT_pi (by otype : Tm env Γc D1.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc (.bvar 4))
        unfold piE at hp; orw_ [hp, hf2, lit_sub 2 1] at hlg
        rw [show lit 1 = S zero from rfl] at hlg; orw_ [ifzT_succ, hDsm, ifzT_zero] at hlg; exact hlg
      have hD4 : Thm env Γc (zero <ₒ isLargeT D1.lift.lift.lift.lift.lift.lift (.bvar 4) →ₒ
          flevelT D1.lift.lift.lift.lift.lift.lift (.bvar 4) =ₒ lit 2 →ₒ Case4HeadT D1.lift.lift.lift.lift.lift.lift =ₒ zero) := by
        dsimp only [Γc] at hDsm ⊢; ointro_c hdl; ointro_c _hf; olift_c hDsm; olift_c hDsm; olift_c hdl
        orw_ [hDsm] at hdl; exact Thm.exfalso (not_lt_zero Obj.zeroTy hdl) (by otype)
      have sb := Thm.allE (ihb.mp (CtxSortsOKT_cons (by otype) (by otype) hcs hDs))
        (by otype : Tm env Γc (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift (.bvar 4)) (lit 1)) (.bvar 4))))
      onorm_c at sb
      have hB4 := (((sb.mp (FLevelOKT_cons (by otype) (by otype) (by otype) hfl hDge1)).mp
        (CtxCase4HeadT_cons (by otype) (by otype) (by otype) hc4 hD4)).mp hlg_B).mp hf2
      exact Case4HeadT_pi_small (by otype) (by otype) hDns hB4)
    -- 7: forallEDF
    (fun {Δ _ u v _ _ _ _} _ hu hv _ _ _ _ hlu hlv _ _ _ _ => by
      unfold case4HeadP; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc4; ointro_c hlg; ointro_c hf2
      olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu
      olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlg
      have him_le1 := le1T_imax_of_le1 (by otype : Tm env _ u.lift.lift.lift.lift.lift.lift) (by otype : Tm env _ v.lift.lift.lift.lift.lift.lift) hlu hlv
      refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) him_le1)
        (fun h1 => by
          olift_c hlg; onorm_c at h1 ⊢
          let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) h1
          have hs := isLargeT_sort (by otype : Tm env Γc1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift))) (by otype : Tm env Γc1 (.bvar 5))
          unfold sortE tagT at hs; orw_ [hs, h1, lit_sub 1 1, ifzT_zero] at hlg
          exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
        (fun h2 => by
          olift_c hf2; onorm_c at h2 ⊢
          orw_ [flevelT_sort (by otype) (by otype), h2, lit_sub 2 1, add_lit 1 2] at hf2
          exact Thm.exfalso ((lit_ne (i := 3) (j := 2) (by decide)).mp hf2) (by otype)))
    -- 8: defeqDF
    (fun {Δ g u A1 A2 _ _} _ _ _ _ _ _ hdA _ _ _ => by
      unfold case4HeadP; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc4; ointro_c hlg; ointro_c _hf2
      olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hlg
      have hA2ns := Thm.conjE2 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hdA)
      orw_ [isLargeT_zero_of_NoLargeSortT (by otype) (by otype) hA2ns] at hlg
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
    -- 9: beta
    (fun {Δ g D b B a} _ _ _ _ _ _ hda ihb iha => by
      unfold case4HeadP at ihb iha ⊢
      ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hc4; ointro_c hlg; ointro_c hf2
      olift_c ihb; olift_c iha; olift_c hcs; olift_c hfl; olift_c hc4; olift_c hlg; olift_c hda
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf2
      have ha_ns := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hda)
      have ha_sm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γc (.bvar 4)) ha_ns
      have ha_ty := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 4)) hda hcs hfl).2
      have hDs := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hda hcs))
      ohave hDge1 : (lit 1 ≤ₒ flevelT D.lift.lift.lift.lift.lift.lift (.bvar 4)) := by
        orw_ [← ha_ty]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
      ohave ha_sub : (flevelT a.lift.lift.lift.lift.lift.lift (.bvar 4) =ₒ sub (flevelT D.lift.lift.lift.lift.lift.lift (.bvar 4)) (lit 1)) := by
        orw_ [← ha_ty, sub_one_succ (by otype)]
      orw_ [flevelT_inst_zero (by otype) (by otype) (by otype), ha_sub] at hf2
      have hlg_B : Thm env Γc (zero <ₒ isLargeT B.lift.lift.lift.lift.lift.lift (S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift (.bvar 4)) (lit 1)) (.bvar 4)))) := by
        have h1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_inst_c (env := env)).weak0
          (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γc a.lift.lift.lift.lift.lift.lift)) Obj.zeroTy) (by otype : Tm env Γc (.bvar 4))
        onorm_c at h1
        orw_ [liftT_zero_n (by otype) Obj.zeroTy, insLvlT_zero] at h1
        orw_ [h1.mp ha_sm, ha_sub] at hlg; exact hlg
      have sa := Thm.allE (iha.mp hcs) (by otype : Tm env Γc (.bvar 4)); onorm_c at sa
      have hD4 := (sa.mp hfl).mp hc4
      have sb := Thm.allE (ihb.mp (CtxSortsOKT_cons (by otype) (by otype) hcs hDs))
        (by otype : Tm env Γc (S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift (.bvar 4)) (lit 1)) (.bvar 4))))
      onorm_c at sb
      have hB4 := (((sb.mp (FLevelOKT_cons (by otype) (by otype) (by otype) hfl hDge1)).mp
        (CtxCase4HeadT_cons (by otype) (by otype) (by otype) hc4 hD4)).mp hlg_B).mp hf2
      exact Case4HeadT_instT (by otype) (by otype) Obj.zeroTy hB4 ha_ns)
    -- 10: eta
    (fun _ _ _ _ _ ihe => ihe)
    -- 11: proofIrrel
    (fun _ _ _ _ _ _ _ _ ih1 _ => ih1)
    -- 12: extra
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_extra_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k u hu hle1 _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [case4HeadP_liftN]; unfold case4HeadP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc4; ointro_c hlg; ointro_c _hf2
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hlg
          orw_ [hA'] at hlg; orw_ [hA']
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hlg
          have hlev2 : Thm env Γc (levT u.lift.lift.lift.lift.lift.lift =ₒ lit 2) := by
            refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle1)
              (fun hu1 => by
                dsimp only [Γc]; olift_c hlg; onorm_c at hu1 ⊢
                let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hu1
                have hns : Thm env Γc1 (NoLargeSortT (iotaSuccTyT u.lift.lift.lift.lift.lift.lift.lift) =ₒ zero) := by
                  obtain ⟨hnat0, hzt0, hst0⟩ := NoLargeSortT_rec_parts (env := env) (Γ := Γc1)
                  ohave hb0 : (NoLargeSortT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) =ₒ zero) := by
                    orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0))]; exact NoLargeSortT_app (by otype) (by otype)
                  unfold iotaSuccTyT
                  have hp1 := NoLargeSortT_pi (by otype : Tm env Γc1 (motiveTyT u.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γc1 (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))))))))
                  have hp2 := NoLargeSortT_pi (by otype : Tm env Γc1 (numT (encExpr zeroTy))) (by otype : Tm env Γc1 (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))))))
                  have hp3 := NoLargeSortT_pi (by otype : Tm env Γc1 (numT (encExpr succTy))) (by otype : Tm env Γc1 (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))))
                  have hp4 := NoLargeSortT_pi (by otype : Tm env Γc1 (numT (encExpr nat))) (by otype : Tm env Γc1 (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))
                  unfold piE at hp1 hp2 hp3 hp4
                  orw_ [hp1, NoLargeSortT_motiveTyT_u1 (by otype) hu1, zero_add,
                    hp2, hzt0, zero_add, hp3, hst0, zero_add, hp4, hnat0, zero_add, hb0]
                orw_ [isLargeT_zero_of_NoLargeSortT (by otype) (by otype) hns] at hlg
                exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
              (fun hu2 => by onorm_c at hu2 ⊢; exact hu2)
          unfold iotaSuccTyT
          exact Case4HeadT_of_base (by otype) (by otype) (Case4BaseT_iotaSuccTyT (by otype) hle1 hlev2))
        (fun Δ' k u hu hle1 _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [case4HeadP_liftN]; unfold case4HeadP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc4; ointro_c hlg; ointro_c _hf2
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hlg
          orw_ [hA'] at hlg; orw_ [hA']
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hlg
          have hlev2 : Thm env Γc (levT u.lift.lift.lift.lift.lift.lift =ₒ lit 2) := by
            refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle1)
              (fun hu1 => by
                dsimp only [Γc]; olift_c hlg; onorm_c at hu1 ⊢
                let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hu1
                have hns : Thm env Γc1 (NoLargeSortT (iotaZeroTyT u.lift.lift.lift.lift.lift.lift.lift) =ₒ zero) := by
                  obtain ⟨_, hzt0, hst0⟩ := NoLargeSortT_rec_parts (env := env) (Γ := Γc1)
                  ohave hb0 : (NoLargeSortT (numT (encExpr (.app (.bvar 2) Incomplete.zero))) =ₒ zero) := by
                    orw_ [numT_enc_app (.bvar 2) Incomplete.zero]; exact NoLargeSortT_app (by otype) (by otype)
                  unfold iotaZeroTyT
                  have hp1 := NoLargeSortT_pi (by otype : Tm env Γc1 (motiveTyT u.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γc1 (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))))))
                  have hp2 := NoLargeSortT_pi (by otype : Tm env Γc1 (numT (encExpr zeroTy))) (by otype : Tm env Γc1 (tagT 7 5 (pair (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))))
                  have hp3 := NoLargeSortT_pi (by otype : Tm env Γc1 (numT (encExpr succTy))) (by otype : Tm env Γc1 (numT (encExpr (.app (.bvar 2) Incomplete.zero))))
                  unfold piE at hp1 hp2 hp3
                  orw_ [hp1, NoLargeSortT_motiveTyT_u1 (by otype) hu1, zero_add,
                    hp2, hzt0, zero_add, hp3, hst0, zero_add, hb0]
                orw_ [isLargeT_zero_of_NoLargeSortT (by otype) (by otype) hns] at hlg
                exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
              (fun hu2 => by onorm_c at hu2 ⊢; exact hu2)
          unfold iotaZeroTyT
          exact Case4HeadT_of_base (by otype) (by otype) (Case4BaseT_iotaZeroTyT (by otype) hle1 hlev2)))
    hg he1 he2 hT hd
  have s := Thm.allE (hP.mp hcs) hγ; onorm_c at s
  exact (((s.mp hfl).mp hc4).mp hlg).mp hf2

end Case4Laws

end Incomplete.RealizeObj
