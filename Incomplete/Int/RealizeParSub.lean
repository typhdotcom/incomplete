import Incomplete.Int.RealizeSound
import Incomplete.Int.RealizeHygiene

/-!
# Source Parallel Substitution and Spine Helpers (`RealizeParSub`)

Provides the auxiliary layers needed by `RealizeMain`:

1. **Source parallel substitution (`parSubT θ sh e`)**: simultaneous substitution of an encoded
   list `θ` of source expressions into `e`, shifting out-of-range variables by `sh` via `nthBvarT`.
   Proves constructor equations, `parSubT_zero_zero`, `parSubT_cons_lift1`, `parSubT_ext_lift1`,
   `parSubT_extSubN_lift`, `parSubT_inst0`, `instT0_parSubT_ext`, and preservation of `flevelT`,
   `isLargeT`, `NoLargeSortT`, `isLargeFamT`, `okTyT`, and `HygieneT`.
2. **Spine helpers for Case 4 (`appsLeftT`, `appsRightT`, `instSpineLeftT`, `instSpineRightT`)**:
   peels an encoded list of `(a1, a2)` argument pairs across a Case 4 `Pi`-prefix.
-/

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

/-! ### Part 1: Source Parallel Substitution (`parSubT`, `extSubT`, `extSubN`) -/

/-- Extend a source parallel substitution `θ` under one binder: `bvarE 0 :: liftListT 1 0 θ`. -/
def extSubT (θ : VExpr) : VExpr :=
  S (pair (bvarE zero) (liftListT (lit 1) zero θ))

private def parSubBody : VExpr :=
  let d := div 7 (.bvar 1)
  let θ := fst (.bvar 0)
  let sh := snd (.bvar 0)
  let p' := pair (extSubT θ) (S sh)
  disp7 (mod 7 (.bvar 1))
    (nthBvarT d θ sh)
    (.bvar 1)
    (.bvar 1)
    (appE (.app (.app (.bvar 2) (fst d)) (.bvar 0)) (.app (.app (.bvar 2) (snd d)) (.bvar 0)))
    (lamE (.app (.app (.bvar 2) (fst d)) (.bvar 0)) (.app (.app (.bvar 2) (snd d)) p'))
    (piE (.app (.app (.bvar 2) (fst d)) (.bvar 0)) (.app (.app (.bvar 2) (snd d)) p'))
    (projE (fst d) (fst (snd d)) (.app (.app (.bvar 2) (snd (snd d))) (.bvar 0)))

private def parSubStep : VExpr := .lam fn2Ty (.lam nat (.lam nat parSubBody))

/-- Simultaneous source substitution `parSubT θ sh e`. -/
def parSubT (θ sh e : VExpr) : VExpr := srecFn parSubStep e (pair θ sh)

private def extSubNBody : VExpr :=
  ifzT (.bvar 1) (.bvar 0) (extSubT (.app (.app (.bvar 2) (sub (.bvar 1) (lit 1))) (.bvar 0)))

private def extSubNStep : VExpr := .lam fn2Ty (.lam nat (.lam nat extSubNBody))

/-- Iterate `extSubT` `j` times on `θ`. -/
def extSubN (j θ : VExpr) : VExpr := srecFn extSubNStep j θ

section ParSubSimpTy

@[obj_simp] theorem extSubT_liftN {θ : VExpr} {m k : Nat} :
    (extSubT θ).liftN m k = extSubT (θ.liftN m k) := by
  simp only [extSubT, S_liftN_nr, pair_liftN_nr, bvarE_liftN, zero_liftN, liftListT_liftN, lit_liftN]

@[obj_simp] theorem extSubT_inst {θ x : VExpr} {k : Nat} :
    (extSubT θ).inst x k = extSubT (θ.inst x k) := by
  simp only [extSubT, S_inst_nr, pair_inst_nr, bvarE_inst, zero_inst, liftListT_inst, lit_inst]

private theorem inert_parSubStep : Inert parSubStep :=
  inert_of_lift1_eq (by
    simp only [parSubStep, parSubBody, div, mod, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN,
      disp7_liftN, nthBvarT_liftN, appE_liftN, lamE_liftN, piE_liftN, projE_liftN, extSubT_liftN,
      S_liftN_nr, app2_liftN, fn_liftN, obj_simp,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem parSubT_liftN {θ sh e : VExpr} {m k : Nat} :
    (parSubT θ sh e).liftN m k = parSubT (θ.liftN m k) (sh.liftN m k) (e.liftN m k) := by
  simp only [parSubT, srecFn_liftN inert_parSubStep, pair_liftN_nr]

@[obj_simp] theorem parSubT_inst {θ sh e x : VExpr} {k : Nat} :
    (parSubT θ sh e).inst x k = parSubT (θ.inst x k) (sh.inst x k) (e.inst x k) := by
  simp only [parSubT, srecFn_inst inert_parSubStep, pair_inst_nr]

private theorem inert_extSubNStep : Inert extSubNStep :=
  inert_of_lift1_eq (by
    simp only [extSubNStep, extSubNBody, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN,
      ifzT_liftN, extSubT_liftN, sub_liftN, lit_liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem extSubN_liftN {j θ : VExpr} {m k : Nat} :
    (extSubN j θ).liftN m k = extSubN (j.liftN m k) (θ.liftN m k) := by
  simp only [extSubN, srecFn_liftN inert_extSubNStep]

@[obj_simp] theorem extSubN_inst {j θ x : VExpr} {k : Nat} :
    (extSubN j θ).inst x k = extSubN (j.inst x k) (θ.inst x k) := by
  simp only [extSubN, srecFn_inst inert_extSubNStep]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem extSubTTy {θ : VExpr} (hθ : Tm env Γ θ) : Tm env Γ (extSubT θ) := by
  unfold extSubT; otype

private theorem parSubBody_ty {Δ : List VExpr} :
    Tm env (nat :: nat :: fn2Ty :: Δ) parSubBody := by
  unfold parSubBody
  have hp' : Tm env (nat :: nat :: fn2Ty :: Δ) (pair (extSubT (fst (.bvar 0))) (S (snd (.bvar 0)))) :=
    app2Ty (fnTy pairC) (STy (by otype)) (extSubTTy (by otype))
  refine disp7Ty (by otype) (by otype) (by otype) (by otype)
    (appETy (app2_bvar2_ty (by otype) (by otype)) (app2_bvar2_ty (by otype) (by otype)))
    (lamETy (app2_bvar2_ty (by otype) (by otype)) (app2_bvar2_ty (by otype) hp'))
    (piETy (app2_bvar2_ty (by otype) (by otype)) (app2_bvar2_ty (by otype) hp'))
    (projETy (by otype) (by otype) (app2_bvar2_ty (by otype) (by otype)))

private theorem parSubStep_ty : env.HasType [] parSubStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT parSubBody_ty))

theorem parSubTTy {θ sh e : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (he : Tm env Γ e) :
    Tm env Γ (parSubT θ sh e) :=
  srecFn_ty parSubStep_ty he (by otype)

private theorem extSubNBody_ty {Δ : List VExpr} :
    Tm env (nat :: nat :: fn2Ty :: Δ) extSubNBody := by
  unfold extSubNBody
  exact ifzTTy (by otype) (by otype) (extSubTTy (app2_bvar2_ty (by otype) (by otype)))

private theorem extSubNStep_ty : env.HasType [] extSubNStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT extSubNBody_ty))

theorem extSubNTy {j θ : VExpr} (hj : Tm env Γ j) (hθ : Tm env Γ θ) :
    Tm env Γ (extSubN j θ) :=
  srecFn_ty extSubNStep_ty hj hθ

end Ty
end ParSubSimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine extSubTTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine parSubTTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine extSubNTy ?_ ?_) <;> otype))

/-! ### Part 2: Spine Helpers for Case 4 (`appsLeftT`, `appsRightT`, `instSpineLeftT`, `instSpineRightT`) -/

private def appsLeftBody : VExpr :=
  ifzT (.bvar 1) (.bvar 0)
    (.app (.app (.bvar 2) (snd (sub (.bvar 1) (lit 1)))) (appE (.bvar 0) (fst (fst (sub (.bvar 1) (lit 1))))))

private def appsLeftStep : VExpr := .lam fn2Ty (.lam nat (.lam nat appsLeftBody))

/-- Apply the left arguments of an encoded spine `sp` to `e`. -/
def appsLeftT (e sp : VExpr) : VExpr := srecFn appsLeftStep sp e

private def appsRightBody : VExpr :=
  ifzT (.bvar 1) (.bvar 0)
    (.app (.app (.bvar 2) (snd (sub (.bvar 1) (lit 1)))) (appE (.bvar 0) (snd (fst (sub (.bvar 1) (lit 1))))))

private def appsRightStep : VExpr := .lam fn2Ty (.lam nat (.lam nat appsRightBody))

/-- Apply the right arguments of an encoded spine `sp` to `e`. -/
def appsRightT (e sp : VExpr) : VExpr := srecFn appsRightStep sp e

private def instSpineLeftBody : VExpr :=
  ifzT (.bvar 1) (.bvar 0)
    (.app (.app (.bvar 2) (snd (sub (.bvar 1) (lit 1))))
      (instT (snd (div 7 (.bvar 0))) (fst (fst (sub (.bvar 1) (lit 1)))) zero))

private def instSpineLeftStep : VExpr := .lam fn2Ty (.lam nat (.lam nat instSpineLeftBody))

/-- Instantiate a `Pi`-type `A` across the left arguments of spine `sp`. -/
def instSpineLeftT (A sp : VExpr) : VExpr := srecFn instSpineLeftStep sp A

private def instSpineRightBody : VExpr :=
  ifzT (.bvar 1) (.bvar 0)
    (.app (.app (.bvar 2) (snd (sub (.bvar 1) (lit 1))))
      (instT (snd (div 7 (.bvar 0))) (snd (fst (sub (.bvar 1) (lit 1)))) zero))

private def instSpineRightStep : VExpr := .lam fn2Ty (.lam nat (.lam nat instSpineRightBody))

/-- Instantiate a `Pi`-type `A` across the right arguments of spine `sp`. -/
def instSpineRightT (A sp : VExpr) : VExpr := srecFn instSpineRightStep sp A

section SpineSimpTy

private theorem inert_appsLeftStep : Inert appsLeftStep :=
  inert_of_lift1_eq (by
    simp only [appsLeftStep, appsLeftBody, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN,
      ifzT_liftN, appE_liftN, sub_liftN, lit_liftN, obj_simp,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem inert_appsRightStep : Inert appsRightStep :=
  inert_of_lift1_eq (by
    simp only [appsRightStep, appsRightBody, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN,
      ifzT_liftN, appE_liftN, sub_liftN, lit_liftN, obj_simp,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem inert_instSpineLeftStep : Inert instSpineLeftStep :=
  inert_of_lift1_eq (by
    simp only [instSpineLeftStep, instSpineLeftBody, div, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN,
      ifzT_liftN, instT_liftN, lit_liftN, zero_liftN, obj_simp,
      app2_liftN, fn_liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem inert_instSpineRightStep : Inert instSpineRightStep :=
  inert_of_lift1_eq (by
    simp only [instSpineRightStep, instSpineRightBody, div, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN,
      ifzT_liftN, instT_liftN, lit_liftN, zero_liftN, obj_simp,
      app2_liftN, fn_liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem appsLeftT_liftN {e sp : VExpr} {m k : Nat} :
    (appsLeftT e sp).liftN m k = appsLeftT (e.liftN m k) (sp.liftN m k) := by
  simp only [appsLeftT, srecFn_liftN inert_appsLeftStep]
@[obj_simp] theorem appsLeftT_inst {e sp x : VExpr} {k : Nat} :
    (appsLeftT e sp).inst x k = appsLeftT (e.inst x k) (sp.inst x k) := by
  simp only [appsLeftT, srecFn_inst inert_appsLeftStep]
@[obj_simp] theorem appsRightT_liftN {e sp : VExpr} {m k : Nat} :
    (appsRightT e sp).liftN m k = appsRightT (e.liftN m k) (sp.liftN m k) := by
  simp only [appsRightT, srecFn_liftN inert_appsRightStep]
@[obj_simp] theorem appsRightT_inst {e sp x : VExpr} {k : Nat} :
    (appsRightT e sp).inst x k = appsRightT (e.inst x k) (sp.inst x k) := by
  simp only [appsRightT, srecFn_inst inert_appsRightStep]
@[obj_simp] theorem instSpineLeftT_liftN {A sp : VExpr} {m k : Nat} :
    (instSpineLeftT A sp).liftN m k = instSpineLeftT (A.liftN m k) (sp.liftN m k) := by
  simp only [instSpineLeftT, srecFn_liftN inert_instSpineLeftStep]
@[obj_simp] theorem instSpineLeftT_inst {A sp x : VExpr} {k : Nat} :
    (instSpineLeftT A sp).inst x k = instSpineLeftT (A.inst x k) (sp.inst x k) := by
  simp only [instSpineLeftT, srecFn_inst inert_instSpineLeftStep]
@[obj_simp] theorem instSpineRightT_liftN {A sp : VExpr} {m k : Nat} :
    (instSpineRightT A sp).liftN m k = instSpineRightT (A.liftN m k) (sp.liftN m k) := by
  simp only [instSpineRightT, srecFn_liftN inert_instSpineRightStep]
@[obj_simp] theorem instSpineRightT_inst {A sp x : VExpr} {k : Nat} :
    (instSpineRightT A sp).inst x k = instSpineRightT (A.inst x k) (sp.inst x k) := by
  simp only [instSpineRightT, srecFn_inst inert_instSpineRightStep]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

private theorem appsLeftBody_ty {Δ : List VExpr} : Tm env (nat :: nat :: fn2Ty :: Δ) appsLeftBody := by
  unfold appsLeftBody; exact ifzTTy (by otype) (by otype) (app2_bvar2_ty (by otype) (by otype))
private theorem appsLeftStep_ty : env.HasType [] appsLeftStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT appsLeftBody_ty))
theorem appsLeftTTy {e sp : VExpr} (he : Tm env Γ e) (hsp : Tm env Γ sp) :
    Tm env Γ (appsLeftT e sp) := srecFn_ty appsLeftStep_ty hsp he

private theorem appsRightBody_ty {Δ : List VExpr} : Tm env (nat :: nat :: fn2Ty :: Δ) appsRightBody := by
  unfold appsRightBody; exact ifzTTy (by otype) (by otype) (app2_bvar2_ty (by otype) (by otype))
private theorem appsRightStep_ty : env.HasType [] appsRightStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT appsRightBody_ty))
theorem appsRightTTy {e sp : VExpr} (he : Tm env Γ e) (hsp : Tm env Γ sp) :
    Tm env Γ (appsRightT e sp) := srecFn_ty appsRightStep_ty hsp he

private theorem instSpineLeftBody_ty {Δ : List VExpr} : Tm env (nat :: nat :: fn2Ty :: Δ) instSpineLeftBody := by
  unfold instSpineLeftBody; exact ifzTTy (by otype) (by otype) (app2_bvar2_ty (by otype) (by otype))
private theorem instSpineLeftStep_ty : env.HasType [] instSpineLeftStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT instSpineLeftBody_ty))
theorem instSpineLeftTTy {A sp : VExpr} (hA : Tm env Γ A) (hsp : Tm env Γ sp) :
    Tm env Γ (instSpineLeftT A sp) := srecFn_ty instSpineLeftStep_ty hsp hA

private theorem instSpineRightBody_ty {Δ : List VExpr} : Tm env (nat :: nat :: fn2Ty :: Δ) instSpineRightBody := by
  unfold instSpineRightBody; exact ifzTTy (by otype) (by otype) (app2_bvar2_ty (by otype) (by otype))
private theorem instSpineRightStep_ty : env.HasType [] instSpineRightStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT instSpineRightBody_ty))
theorem instSpineRightTTy {A sp : VExpr} (hA : Tm env Γ A) (hsp : Tm env Γ sp) :
    Tm env Γ (instSpineRightT A sp) := srecFn_ty instSpineRightStep_ty hsp hA

end Ty
end SpineSimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine appsLeftTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine appsRightTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine instSpineLeftTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine instSpineRightTTy ?_ ?_) <;> otype))

attribute [local irreducible] parSubT extSubN appsLeftT appsRightT instSpineLeftT instSpineRightT

/-! ### Part 3: Unfoldings and Laws for Spines, `extSubN`, and `parSubT` -/

section SpineLaws
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

private theorem snd_sub1_lt {sp : VExpr} (hsp : Tm env Γ sp) {k : VExpr} (hk : Tm env Γ k)
    (heS : Thm env Γ (sp =ₒ S k)) : Thm env Γ (snd (sub sp (lit 1)) <ₒ sp) := by
  have h1 : Thm env Γ (sub sp (lit 1) =ₒ k) := by orw_ [heS, sub_one_succ hk]
  have hle : Thm env Γ (snd (sub sp (lit 1)) ≤ₒ k) := by
    orw_ [h1]; exact Obj.snd_le hk
  have hlt : Thm env Γ (snd (sub sp (lit 1)) <ₒ S k) := lt_succ_of_le (by otype) hk hle
  orw_ [← heS] at hlt; exact hlt

/-- Generic unfolding for `srecFn` of shape `ifzT sp acc (rec (snd (sub sp 1)) (step sp acc))`. -/
private theorem srec_spine_unfold {body step : VExpr}
    (hstep : step = .lam fn2Ty (.lam nat (.lam nat body)))
    (hInert : Inert step)
    (hBodyTy : ∀ {Δ : List VExpr}, Tm env (nat :: nat :: fn2Ty :: Δ) body)
    (next : VExpr → VExpr → VExpr)
    (hNextTy : ∀ {Δ : List VExpr} {s a : VExpr}, Tm env Δ s → Tm env Δ a → Tm env Δ (next s a))
    (hNextLift : ∀ {s a : VExpr}, (next s a).lift = next s.lift a.lift)
    (hBeta : ∀ {f s a : VExpr},
      ((body.inst f 2).inst s 1).inst a 0 = ifzT s a (.app (.app f (snd (sub s (lit 1)))) (next s a)))
    {sp acc : VExpr} (hsp : Tm env Γ sp) (hacc : Tm env Γ acc) :
    Thm env Γ (srecFn step sp acc =ₒ
      ifzT sp acc (srecFn step (snd (sub sp (lit 1))) (next sp acc))) := by
  subst hstep
  have hStepTy : env.HasType [] (.lam fn2Ty (.lam nat (.lam nat body))) (.forallE fn2Ty fn2Ty) :=
    .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT hBodyTy))
  have hext : ∀ {Δ : List VExpr} {f g e p : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ p →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ w, .app (.app f.lift.lift e') w =ₒ .app (.app g.lift.lift e') w) →
      Thm env Δ (.app (.app (.app (.lam fn2Ty (.lam nat (.lam nat body))) f) e) p =ₒ .app (.app (.app (.lam fn2Ty (.lam nat (.lam nat body))) g) e) p) := by
    intro Δ f g e p hf hg he hp hagree
    have bf := beta_srecFn (body := body) hBodyTy hf he hp
    have bg := beta_srecFn (body := body) hBodyTy hg he hp
    rw [hBeta] at bf bg
    have htf : Tm env Δ (ifzT e p (.app (.app f (snd (sub e (lit 1)))) (next e p))) :=
      ifzTTy he hp (app2_fn_ty' hf (by otype) (hNextTy he hp))
    have htg : Tm env Δ (ifzT e p (.app (.app g (snd (sub e (lit 1)))) (next e p))) :=
      ifzTTy he hp (app2_fn_ty' hg (by otype) (hNextTy he hp))
    have hmid : Thm env Δ
        (ifzT e p (.app (.app f (snd (sub e (lit 1)))) (next e p)) =ₒ
         ifzT e p (.app (.app g (snd (sub e (lit 1)))) (next e p))) := by
      refine cases_zero_succ he (EqNTy htf htg) ?_ ?_
      · ointro_c he0
        let Δ1 := (e =ₒ zero) :: Δ
        have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
        have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
        have he1 : Tm env Δ1 e.lift := weakNat he
        have hp1 : Tm env Δ1 p.lift := weakNat hp
        have hb1 := app2_fn_ty' hf1 (by otype : Tm env Δ1 (snd (sub e.lift (lit 1)))) (hNextTy he1 hp1)
        have hb2 := app2_fn_ty' hg1 (by otype : Tm env Δ1 (snd (sub e.lift (lit 1)))) (hNextTy he1 hp1)
        have h1 := ifzT_eq_zero he1 hp1 hb1 he0
        have h2 := ifzT_eq_zero he1 hp1 hb2 he0
        have hr := Thm.trans (ifzTTy he1 hp1 hb1) hp1 (ifzTTy he1 hp1 hb2) h1 (Thm.symm (ifzTTy he1 hp1 hb2) hp1 h2)
        simpa only [Δ1, VExpr_lift_nr, obj_simp, hNextLift] using hr
      · ointro_c; ointro_c heS
        let Δ2 := (e.lift =ₒ S (.bvar 0)) :: nat :: Δ
        have hf2 : env.HasType Δ2 f.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hf.weak (B := nat)).weak
        have hg2 : env.HasType Δ2 g.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hg.weak (B := nat)).weak
        have he2 : Tm env Δ2 e.lift.lift := weakNat (weakNat he)
        have hp2 : Tm env Δ2 p.lift.lift := weakNat (weakNat hp)
        have hlt := snd_sub1_lt he2 (by otype : Tm env Δ2 (.bvar 1)) (by simpa only [Δ2, VExpr_lift_nr, obj_simp] using heS)
        have hag2 := weaken_agree2 (A := nat) (B := e.lift =ₒ S (.bvar 0)) hagree
        have ha := agree_at (by otype) (hNextTy he2 hp2) hag2 hlt
        have hr := ifzT_congr_b he2 hp2
          (app2_fn_ty' hf2 (by otype) (hNextTy he2 hp2))
          (app2_fn_ty' hg2 (by otype) (hNextTy he2 hp2)) ha
        simpa only [Δ2, VExpr_lift_nr, obj_simp, hNextLift] using hr
    exact Thm.trans (srecStep_app_ty hStepTy hf he hp) htf (srecStep_app_ty hStepTy hg he hp)
      bf (Thm.trans htf htg (srecStep_app_ty hStepTy hg he hp) hmid
        (Thm.symm (srecStep_app_ty hStepTy hg he hp) htg bg))
  have hu := srecFn_unfold hInert hStepTy hext hsp hacc
  have hb := beta_srecFn (body := body) hBodyTy (srecFnLam_ty hStepTy) hsp hacc
  rw [hBeta] at hb
  have fl := srecFnLam_ty (env := env) (Γ := Γ) hStepTy
  have hlam := srecLam_app hInert hStepTy (by otype : Tm env Γ (snd (sub sp (lit 1)))) (hNextTy hsp hacc)
  have hrec_ty := app2_fn_ty' fl (by otype : Tm env Γ (snd (sub sp (lit 1)))) (hNextTy hsp hacc)
  have hsr_ty := srecFn_ty hStepTy (by otype : Tm env Γ (snd (sub sp (lit 1)))) (hNextTy hsp hacc)
  exact Thm.trans (srecFn_ty hStepTy hsp hacc) (srecStep_app_ty hStepTy fl hsp hacc) (ifzTTy hsp hacc hsr_ty)
    hu (Thm.trans (srecStep_app_ty hStepTy fl hsp hacc) (ifzTTy hsp hacc hrec_ty) (ifzTTy hsp hacc hsr_ty)
      hb (ifzT_congr_b hsp hacc hrec_ty hsr_ty hlam))

theorem appsLeftT_unfold {e sp : VExpr} (he : Tm env Γ e) (hsp : Tm env Γ sp) :
    Thm env Γ (appsLeftT e sp =ₒ
      ifzT sp e (appsLeftT (appE e (fst (fst (sub sp (lit 1))))) (snd (sub sp (lit 1))))) := by
  unfold appsLeftT
  exact srec_spine_unfold rfl inert_appsLeftStep appsLeftBody_ty
    (fun s a => appE a (fst (fst (sub s (lit 1))))) (fun _ _ => by otype)
    (fun {s a} => by simp only [VExpr_lift_nr, obj_simp])
    (fun {f s a} => by
      simp only [appsLeftBody, ifzT_inst, appE_inst, fst_inst', snd_inst', sub_inst, lit_inst,
        VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
        VExpr.liftN_zero, inst_lift, inst_inst_liftN2]) hsp he

theorem appsLeftT_zero {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (appsLeftT e zero =ₒ e) := by
  orw_ [appsLeftT_unfold he Obj.zeroTy, ifzT_zero he (by otype)]

theorem appsLeftT_cons {e a1 a2 sp : VExpr} (he : Tm env Γ e) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hsp : Tm env Γ sp) :
    Thm env Γ (appsLeftT e (S (pair (pair a1 a2) sp)) =ₒ appsLeftT (appE e a1) sp) := by
  orw_ [appsLeftT_unfold he (by otype), ifzT_succ (by otype) he (by otype),
    sub_one_succ (by otype), fst_pair (by otype) hsp, fst_pair ha1 ha2, snd_pair (by otype) hsp]

theorem appsRightT_unfold {e sp : VExpr} (he : Tm env Γ e) (hsp : Tm env Γ sp) :
    Thm env Γ (appsRightT e sp =ₒ
      ifzT sp e (appsRightT (appE e (snd (fst (sub sp (lit 1))))) (snd (sub sp (lit 1))))) := by
  unfold appsRightT
  exact srec_spine_unfold rfl inert_appsRightStep appsRightBody_ty
    (fun s a => appE a (snd (fst (sub s (lit 1))))) (fun _ _ => by otype)
    (fun {s a} => by simp only [VExpr_lift_nr, obj_simp])
    (fun {f s a} => by
      simp only [appsRightBody, ifzT_inst, appE_inst, fst_inst', snd_inst', sub_inst, lit_inst,
        VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
        VExpr.liftN_zero, inst_lift, inst_inst_liftN2]) hsp he

theorem appsRightT_zero {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (appsRightT e zero =ₒ e) := by
  orw_ [appsRightT_unfold he Obj.zeroTy, ifzT_zero he (by otype)]

theorem appsRightT_cons {e a1 a2 sp : VExpr} (he : Tm env Γ e) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hsp : Tm env Γ sp) :
    Thm env Γ (appsRightT e (S (pair (pair a1 a2) sp)) =ₒ appsRightT (appE e a2) sp) := by
  orw_ [appsRightT_unfold he (by otype), ifzT_succ (by otype) he (by otype),
    sub_one_succ (by otype), fst_pair (by otype) hsp, snd_pair ha1 ha2, snd_pair (by otype) hsp]

theorem instSpineLeftT_unfold {A sp : VExpr} (hA : Tm env Γ A) (hsp : Tm env Γ sp) :
    Thm env Γ (instSpineLeftT A sp =ₒ
      ifzT sp A (instSpineLeftT (instT (snd (div 7 A)) (fst (fst (sub sp (lit 1)))) zero) (snd (sub sp (lit 1))))) := by
  unfold instSpineLeftT
  exact srec_spine_unfold rfl inert_instSpineLeftStep instSpineLeftBody_ty
    (fun s a => instT (snd (div 7 a)) (fst (fst (sub s (lit 1)))) zero) (fun _ _ => by otype)
    (fun {s a} => by simp only [VExpr_lift_nr, obj_simp])
    (fun {f s a} => by
      simp only [instSpineLeftBody, ifzT_inst, instT_inst, div_inst', fst_inst', snd_inst', sub_inst,
        lit_inst, zero_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
        ite_true, ite_false, VExpr.liftN_zero, inst_lift, inst_inst_liftN2]) hsp hA

theorem instSpineLeftT_zero {A : VExpr} (hA : Tm env Γ A) :
    Thm env Γ (instSpineLeftT A zero =ₒ A) := by
  orw_ [instSpineLeftT_unfold hA Obj.zeroTy, ifzT_zero hA (by otype)]

theorem instSpineLeftT_cons_pi {D B a1 a2 sp : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hsp : Tm env Γ sp) :
    Thm env Γ (instSpineLeftT (piE D B) (S (pair (pair a1 a2) sp)) =ₒ instSpineLeftT (instT B a1 zero) sp) := by
  have hd : Thm env Γ (div 7 (piE D B) =ₒ pair D B) := by
    unfold piE; exact div_tag (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  orw_ [instSpineLeftT_unfold (by otype) (by otype), ifzT_succ (by otype) (by otype) (by otype),
    sub_one_succ (by otype), fst_pair (by otype) hsp, fst_pair ha1 ha2, snd_pair (by otype) hsp,
    hd, snd_pair hD hB]

theorem instSpineRightT_unfold {A sp : VExpr} (hA : Tm env Γ A) (hsp : Tm env Γ sp) :
    Thm env Γ (instSpineRightT A sp =ₒ
      ifzT sp A (instSpineRightT (instT (snd (div 7 A)) (snd (fst (sub sp (lit 1)))) zero) (snd (sub sp (lit 1))))) := by
  unfold instSpineRightT
  exact srec_spine_unfold rfl inert_instSpineRightStep instSpineRightBody_ty
    (fun s a => instT (snd (div 7 a)) (snd (fst (sub s (lit 1)))) zero) (fun _ _ => by otype)
    (fun {s a} => by simp only [VExpr_lift_nr, obj_simp])
    (fun {f s a} => by
      simp only [instSpineRightBody, ifzT_inst, instT_inst, div_inst', fst_inst', snd_inst', sub_inst,
        lit_inst, zero_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
        ite_true, ite_false, VExpr.liftN_zero, inst_lift, inst_inst_liftN2]) hsp hA

theorem instSpineRightT_zero {A : VExpr} (hA : Tm env Γ A) :
    Thm env Γ (instSpineRightT A zero =ₒ A) := by
  orw_ [instSpineRightT_unfold hA Obj.zeroTy, ifzT_zero hA (by otype)]

theorem instSpineRightT_cons_pi {D B a1 a2 sp : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hsp : Tm env Γ sp) :
    Thm env Γ (instSpineRightT (piE D B) (S (pair (pair a1 a2) sp)) =ₒ instSpineRightT (instT B a2 zero) sp) := by
  have hd : Thm env Γ (div 7 (piE D B) =ₒ pair D B) := by
    unfold piE; exact div_tag (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  orw_ [instSpineRightT_unfold (by otype) (by otype), ifzT_succ (by otype) (by otype) (by otype),
    sub_one_succ (by otype), fst_pair (by otype) hsp, snd_pair ha1 ha2, snd_pair (by otype) hsp,
    hd, snd_pair hD hB]

end SpineLaws

section ExtSubNLaws
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

theorem extSubN_unfold {j θ : VExpr} (hj : Tm env Γ j) (hθ : Tm env Γ θ) :
    Thm env Γ (extSubN j θ =ₒ ifzT j θ (extSubT (extSubN (sub j (lit 1)) θ))) := by
  unfold extSubN
  have hext : ∀ {Δ : List VExpr} {f g e p : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ p →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ w, .app (.app f.lift.lift e') w =ₒ .app (.app g.lift.lift e') w) →
      Thm env Δ (.app (.app (.app extSubNStep f) e) p =ₒ .app (.app (.app extSubNStep g) e) p) := by
    intro Δ f g e p hf hg he hp hagree
    have bf := beta_srecFn extSubNBody_ty hf he hp
    have bg := beta_srecFn extSubNBody_ty hg he hp
    simp only [extSubNBody, ifzT_inst, extSubT_inst, sub_inst, lit_inst, VExpr.inst, instVar,
      Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero,
      inst_lift, inst_inst_liftN2] at bf bg
    have htf := ifzTTy he hp (extSubTTy (app2_fn_ty' hf (by otype : Tm env Δ (sub e (lit 1))) hp))
    have htg := ifzTTy he hp (extSubTTy (app2_fn_ty' hg (by otype : Tm env Δ (sub e (lit 1))) hp))
    have hmid : Thm env Δ
        (ifzT e p (extSubT (.app (.app f (sub e (lit 1))) p)) =ₒ
         ifzT e p (extSubT (.app (.app g (sub e (lit 1))) p))) := by
      refine cases_zero_succ he (EqNTy htf htg) ?_ ?_
      · ointro_c he0
        let Δ1 := (e =ₒ zero) :: Δ
        have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
        have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
        have hb1 := extSubTTy (app2_fn_ty' hf1 (by otype : Tm env Δ1 (sub e.lift (lit 1))) (weakNat hp))
        have hb2 := extSubTTy (app2_fn_ty' hg1 (by otype : Tm env Δ1 (sub e.lift (lit 1))) (weakNat hp))
        have h1 := ifzT_eq_zero (weakNat he) (weakNat hp) hb1 he0
        have h2 := ifzT_eq_zero (weakNat he) (weakNat hp) hb2 he0
        have hr := Thm.trans (ifzTTy (weakNat he) (weakNat hp) hb1) (weakNat hp) (ifzTTy (weakNat he) (weakNat hp) hb2)
          h1 (Thm.symm (ifzTTy (weakNat he) (weakNat hp) hb2) (weakNat hp) h2)
        simpa only [Δ1, VExpr_lift_nr, obj_simp] using hr
      · ointro_c; ointro_c heS
        let Δ2 := (e.lift =ₒ S (.bvar 0)) :: nat :: Δ
        have hf2 : env.HasType Δ2 f.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hf.weak (B := nat)).weak
        have hg2 : env.HasType Δ2 g.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hg.weak (B := nat)).weak
        have he2 : Tm env Δ2 e.lift.lift := weakNat (weakNat he)
        have hp2 : Tm env Δ2 p.lift.lift := weakNat (weakNat hp)
        have hse2 : Tm env Δ2 (sub e.lift.lift (lit 1)) := by otype
        have hlt : Thm env Δ2 (sub e.lift.lift (lit 1) <ₒ e.lift.lift) := by
          orw_ [heS, sub_one_succ (by otype)]; exact le_refl (STy (by otype))
        have hag2 := weaken_agree2 (A := nat) (B := e.lift =ₒ S (.bvar 0)) hagree
        have ha := agree_at hse2 hp2 hag2 hlt
        have hpc := Thm.congr (f := extSubT (.bvar 0)) (by otype)
          (app2_fn_ty' hf2 hse2 hp2) (app2_fn_ty' hg2 hse2 hp2) ha
        simp only [extSubT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] at hpc
        have hr := ifzT_congr_b he2 hp2
          (extSubTTy (app2_fn_ty' hf2 hse2 hp2))
          (extSubTTy (app2_fn_ty' hg2 hse2 hp2)) hpc
        simpa only [Δ2, VExpr_lift_nr, obj_simp] using hr
    exact Thm.trans (srecStep_app_ty extSubNStep_ty hf he hp) htf (srecStep_app_ty extSubNStep_ty hg he hp)
      bf (Thm.trans htf htg (srecStep_app_ty extSubNStep_ty hg he hp) hmid
        (Thm.symm (srecStep_app_ty extSubNStep_ty hg he hp) htg bg))
  have hu := srecFn_unfold inert_extSubNStep extSubNStep_ty hext hj hθ
  have hb := beta_srecFn extSubNBody_ty (srecFnLam_ty extSubNStep_ty) hj hθ
  simp only [extSubNBody, ifzT_inst, extSubT_inst, sub_inst, lit_inst, VExpr.inst, instVar,
    Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero,
    inst_lift, inst_inst_liftN2] at hb
  have fl := srecFnLam_ty (env := env) (Γ := Γ) extSubNStep_ty
  have hsj : Tm env Γ (sub j (lit 1)) := by otype
  have hlam := srecLam_app inert_extSubNStep extSubNStep_ty hsj hθ
  have hrec_ty := app2_fn_ty' fl hsj hθ
  have hsr_ty := srecFn_ty extSubNStep_ty hsj hθ
  have hpc := Thm.congr (f := extSubT (.bvar 0)) (by otype) hrec_ty hsr_ty hlam
  simp only [extSubT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] at hpc
  exact Thm.trans (srecFn_ty extSubNStep_ty hj hθ) (srecStep_app_ty extSubNStep_ty fl hj hθ) (ifzTTy hj hθ (extSubTTy hsr_ty))
    hu (Thm.trans (srecStep_app_ty extSubNStep_ty fl hj hθ) (ifzTTy hj hθ (extSubTTy hrec_ty)) (ifzTTy hj hθ (extSubTTy hsr_ty))
      hb (ifzT_congr_b hj hθ (extSubTTy hrec_ty) (extSubTTy hsr_ty) hpc))

theorem extSubN_zero {θ : VExpr} (hθ : Tm env Γ θ) :
    Thm env Γ (extSubN zero θ =ₒ θ) := by
  orw_ [extSubN_unfold Obj.zeroTy hθ, ifzT_zero hθ (by otype)]

theorem extSubN_succ {j θ : VExpr} (hj : Tm env Γ j) (hθ : Tm env Γ θ) :
    Thm env Γ (extSubN (S j) θ =ₒ extSubT (extSubN j θ)) := by
  orw_ [extSubN_unfold (STy hj) hθ, ifzT_succ hj hθ (by otype), sub_one_succ hj]

theorem nthBvarT_extSubT_zero {θ sh : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) :
    Thm env Γ (nthBvarT zero (extSubT θ) sh =ₒ bvarE zero) := by
  unfold extSubT; exact nthBvarT_zero_cons (by otype) (by otype) hsh

theorem nthBvarT_extSubT_succ {i θ sh : VExpr} (hi : Tm env Γ i) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) :
    Thm env Γ (nthBvarT (S i) (extSubT θ) (S sh) =ₒ liftT (lit 1) (nthBvarT i θ sh) zero) := by
  unfold extSubT
  orw_ [nthBvarT_succ_cons hi (by otype) (by otype) (STy hsh), ← liftT1_nthBvarT hi hθ hsh]

private theorem nthBvarT_extSubN_spec_c :
    Thm env [] (∀ₒ j, ∀ₒ i, ∀ₒ θ, ∀ₒ sh,
      (i <ₒ j →ₒ nthBvarT i (extSubN j θ) (add j sh) =ₒ bvarE i) ∧ₒ
      (j ≤ₒ i →ₒ nthBvarT i (extSubN j θ) (add j sh) =ₒ liftT j (nthBvarT (sub i j) θ sh) zero)) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c
    refine Thm.conjI (by otype) (by otype) ?_ ?_
    · ointro_c hlt; exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)
    · ointro_c _hle
      orw_ [extSubN_zero (by otype), zero_add (by otype), sub_zero (by otype), liftT_zero_n (by otype) Obj.zeroTy]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c
    -- ctx: 0:sh, 1:θ, 2:i, 3:ih, 4:j
    refine Thm.conjI (by otype) (by otype) ?_ ?_
    · ointro_c hlt
      olift_c ih
      refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
      · ointro_c hi0
        orw_ [hi0, extSubN_succ (by otype) (by otype), nthBvarT_extSubT_zero (by otype) (by otype)]
      · ointro_c; ointro_c hiS
        olift_c ih; olift_c hlt
        orw_ [hiS] at hlt
        have hlt' := le_of_succ_le_succ (by otype) (by otype) hlt
        have s := Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))
        onorm_c at s
        have h1 := (Thm.conjE1 (by otype) (by otype) s).mp hlt'
        orw_ [hiS, extSubN_succ (by otype) (by otype), succ_add (by otype) (by otype),
          nthBvarT_extSubT_succ (by otype) (by otype) (by otype), h1,
          liftT_bvarE_ge (litTy 1) (by otype) Obj.zeroTy (zero_le (by otype)),
          add_comm (litTy 1) (by otype), add_lit_one (by otype)]
    · ointro_c hle
      olift_c ih
      refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
      · ointro_c hi0; olift_c hle; orw_ [hi0] at hle
        exact Thm.exfalso (not_lt_zero (by otype) hle) (by otype)
      · ointro_c; ointro_c hiS
        olift_c ih; olift_c hle
        orw_ [hiS] at hle
        have hle' := le_of_succ_le_succ (by otype) (by otype) hle
        have s := Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))
        onorm_c at s
        have h2 := (Thm.conjE2 (by otype) (by otype) s).mp hle'
        let Δ := (fun {Γ} (_ : Thm env Γ _) => Γ) hiS
        have habs := liftT_liftT_absorb (by otype : Tm env Δ (.bvar 7))
          (by otype : Tm env Δ (nthBvarT (sub (.bvar 1) (.bvar 7)) (.bvar 4) (.bvar 3)))
          Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
        orw_ [hiS, extSubN_succ (by otype) (by otype), succ_add (by otype) (by otype),
          nthBvarT_extSubT_succ (by otype) (by otype) (by otype), h2, habs, succ_sub_succ (by otype) (by otype)]

theorem nthBvarT_extSubN_lt {j i θ sh : VExpr} (hj : Tm env Γ j) (hi : Tm env Γ i) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh)
    (hlt : Thm env Γ (i <ₒ j)) :
    Thm env Γ (nthBvarT i (extSubN j θ) (add j sh) =ₒ bvarE i) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (nthBvarT_extSubN_spec_c (env := env)).weak0 hj) hi) hθ) hsh
  onorm_c at s; exact (Thm.conjE1 (by otype) (by otype) s).mp hlt

theorem nthBvarT_extSubN_ge {j i θ sh : VExpr} (hj : Tm env Γ j) (hi : Tm env Γ i) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh)
    (hle : Thm env Γ (j ≤ₒ i)) :
    Thm env Γ (nthBvarT i (extSubN j θ) (add j sh) =ₒ liftT j (nthBvarT (sub i j) θ sh) zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (nthBvarT_extSubN_spec_c (env := env)).weak0 hj) hi) hθ) hsh
  onorm_c at s; exact (Thm.conjE2 (by otype) (by otype) s).mp hle

theorem nthBvarT_extSubN_zero {j i : VExpr} (hj : Tm env Γ j) (hi : Tm env Γ i) :
    Thm env Γ (nthBvarT i (extSubN j zero) j =ₒ bvarE i) := by
  refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge hi hj)
    (fun hlt => by
      onorm_c at hlt ⊢
      have h := nthBvarT_extSubN_lt (weakNat hj) (weakNat hi) Obj.zeroTy Obj.zeroTy hlt
      orw_ [add_zero (weakNat hj)] at h; exact h)
    (fun hle => by
      onorm_c at hle ⊢
      have h := nthBvarT_extSubN_ge (weakNat hj) (weakNat hi) Obj.zeroTy Obj.zeroTy hle
      orw_ [add_zero (weakNat hj), nthBvarT_empty (by otype) Obj.zeroTy, add_zero (by otype),
        liftT_bvarE_ge (weakNat hj) (by otype) Obj.zeroTy (zero_le (by otype)),
        add_sub_of_le (weakNat hj) (weakNat hi) hle] at h
      exact h)

end ExtSubNLaws

section ParSubLaws
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 2400000

theorem parSubT_unfold {θ sh e : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (he : Tm env Γ e) :
    Thm env Γ (parSubT θ sh e =ₒ
      disp7 (mod 7 e)
        (nthBvarT (div 7 e) θ sh)
        e
        e
        (appE (parSubT θ sh (fst (div 7 e))) (parSubT θ sh (snd (div 7 e))))
        (lamE (parSubT θ sh (fst (div 7 e))) (parSubT (extSubT θ) (S sh) (snd (div 7 e))))
        (piE (parSubT θ sh (fst (div 7 e))) (parSubT (extSubT θ) (S sh) (snd (div 7 e))))
        (projE (fst (div 7 e)) (fst (snd (div 7 e))) (parSubT θ sh (snd (snd (div 7 e)))))) := by
  unfold parSubT
  have hext : ∀ {Δ : List VExpr} {f g e p : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ p →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ w, .app (.app f.lift.lift e') w =ₒ .app (.app g.lift.lift e') w) →
      Thm env Δ (.app (.app (.app parSubStep f) e) p =ₒ .app (.app (.app parSubStep g) e) p) := by
    intro Δ f g e p hf hg he hp hagree
    have bf := beta_srecFn parSubBody_ty hf he hp
    have bg := beta_srecFn parSubBody_ty hg he hp
    simp only [parSubBody, disp7_inst, nthBvarT_inst, appE_inst, lamE_inst, piE_inst, projE_inst,
      extSubT_inst, div_inst', mod_inst', fst_inst', snd_inst', pair_inst_nr, S_inst_nr,
      VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
      VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at bf bg
    let p' := pair (extSubT (fst p)) (S (snd p))
    have hp' : Tm env Δ p' := by otype
    have mkPair : ∀ (t : Nat) (w : VExpr), 1 ≤ t → t < 7 → Tm env Δ w →
        Thm env Δ (mod 7 e =ₒ lit t →ₒ
          tagT 7 t (pair (.app (.app f (fst (div 7 e))) p) (.app (.app f (snd (div 7 e))) w)) =ₒ
          tagT 7 t (pair (.app (.app g (fst (div 7 e))) p) (.app (.app g (snd (div 7 e))) w))) := fun t w ht1 ht7 hw => by
      refine Thm.introH (by otype) fun htag => ?_
      let Δ1 := (mod 7 e =ₒ lit t) :: Δ
      onorm_c at htag
      have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
      have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
      have he1 : Tm env Δ1 e.lift := weakNat he
      have hp1 : Tm env Δ1 p.lift := weakNat hp
      have hw1 : Tm env Δ1 w.lift := weakNat hw
      have hdiv := tag7_sub_lt ht1 ht7 he1 htag
      have hlt_f := lt_of_le_of_lt (by otype) (by otype) he1 (Obj.fst_le (by otype)) hdiv
      have hlt_s := lt_of_le_of_lt (by otype) (by otype) he1 (Obj.snd_le (by otype)) hdiv
      have hag1 := weaken_agree1 (A := mod 7 e =ₒ lit t) hagree
      have eqf := agree_at (by otype) hp1 hag1 hlt_f
      have eqs := agree_at (by otype) hw1 hag1 hlt_s
      have eqp := FriedmanEr.pair_congr (app2_fn_ty' hf1 (by otype) hp1) (app2_fn_ty' hg1 (by otype) hp1)
        (app2_fn_ty' hf1 (by otype) hw1) (app2_fn_ty' hg1 (by otype) hw1) eqf eqs
      have hres := FriedmanEr.tagT7_congr t (app2Ty (fnTy _) (app2_fn_ty' hf1 (by otype) hw1) (app2_fn_ty' hf1 (by otype) hp1))
        (app2Ty (fnTy _) (app2_fn_ty' hg1 (by otype) hw1) (app2_fn_ty' hg1 (by otype) hp1)) eqp
      simpa only [Δ1, VExpr_lift_nr, obj_simp] using hres
    have mkProj : Thm env Δ (mod 7 e =ₒ lit 6 →ₒ
        projE (fst (div 7 e)) (fst (snd (div 7 e))) (.app (.app f (snd (snd (div 7 e)))) p) =ₒ
        projE (fst (div 7 e)) (fst (snd (div 7 e))) (.app (.app g (snd (snd (div 7 e)))) p)) := by
      refine Thm.introH (by otype) fun htag => ?_
      let Δ1 := (mod 7 e =ₒ lit 6) :: Δ
      onorm_c at htag
      have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
      have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
      have he1 : Tm env Δ1 e.lift := weakNat he
      have hp1 : Tm env Δ1 p.lift := weakNat hp
      have hdiv := tag7_sub_lt (by decide) (by decide) he1 htag
      have hlt_ss := lt_of_le_of_lt (by otype) (by otype) he1
        (le_trans (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (Obj.snd_le (by otype))) hdiv
      have hag1 := weaken_agree1 (A := mod 7 e =ₒ lit 6) hagree
      have eqss := agree_at (by otype) hp1 hag1 hlt_ss
      have hfd1 : Tm env Δ1 (fst (div 7 e.lift)) := by otype
      have hfsd1 : Tm env Δ1 (fst (snd (div 7 e.lift))) := by otype
      have hssd1 : Tm env Δ1 (snd (snd (div 7 e.lift))) := by otype
      have hp1' := FriedmanEr.pair_congr hfsd1 hfsd1 (app2_fn_ty' hf1 hssd1 hp1) (app2_fn_ty' hg1 hssd1 hp1) (Thm.refl hfsd1) eqss
      have hp2' := FriedmanEr.pair_congr hfd1 hfd1
        (app2Ty (fnTy pairC) (app2_fn_ty' hf1 hssd1 hp1) hfsd1)
        (app2Ty (fnTy pairC) (app2_fn_ty' hg1 hssd1 hp1) hfsd1) (Thm.refl hfd1) hp1'
      have hres := FriedmanEr.tagT7_congr 6
        (app2Ty (fnTy pairC) (app2Ty (fnTy pairC) (app2_fn_ty' hf1 hssd1 hp1) hfsd1) hfd1)
        (app2Ty (fnTy pairC) (app2Ty (fnTy pairC) (app2_fn_ty' hg1 hssd1 hp1) hfsd1) hfd1) hp2'
      simpa only [Δ1, projE, VExpr_lift_nr, obj_simp] using hres
    have hnb : Tm env Δ (nthBvarT (div 7 e) (fst p) (snd p)) := by otype
    have hfd : Tm env Δ (fst (div 7 e)) := by otype
    have hsd : Tm env Δ (snd (div 7 e)) := by otype
    have hfsd : Tm env Δ (fst (snd (div 7 e))) := by otype
    have hssd : Tm env Δ (snd (snd (div 7 e))) := by otype
    have htf := disp7Ty (by otype : Tm env Δ (mod 7 e)) hnb he he
      (appETy (app2_fn_ty' hf hfd hp) (app2_fn_ty' hf hsd hp))
      (lamETy (app2_fn_ty' hf hfd hp) (app2_fn_ty' hf hsd hp'))
      (piETy (app2_fn_ty' hf hfd hp) (app2_fn_ty' hf hsd hp'))
      (projETy hfd hfsd (app2_fn_ty' hf hssd hp))
    have htg := disp7Ty (by otype : Tm env Δ (mod 7 e)) hnb he he
      (appETy (app2_fn_ty' hg hfd hp) (app2_fn_ty' hg hsd hp))
      (lamETy (app2_fn_ty' hg hfd hp) (app2_fn_ty' hg hsd hp'))
      (piETy (app2_fn_ty' hg hfd hp) (app2_fn_ty' hg hsd hp'))
      (projETy hfd hfsd (app2_fn_ty' hg hssd hp))
    have hmid := disp7_tag7_congr he hnb he he
      (appETy (app2_fn_ty' hf hfd hp) (app2_fn_ty' hf hsd hp))
      (lamETy (app2_fn_ty' hf hfd hp) (app2_fn_ty' hf hsd hp'))
      (piETy (app2_fn_ty' hf hfd hp) (app2_fn_ty' hf hsd hp'))
      (projETy hfd hfsd (app2_fn_ty' hf hssd hp))
      hnb he he
      (appETy (app2_fn_ty' hg hfd hp) (app2_fn_ty' hg hsd hp))
      (lamETy (app2_fn_ty' hg hfd hp) (app2_fn_ty' hg hsd hp'))
      (piETy (app2_fn_ty' hg hfd hp) (app2_fn_ty' hg hsd hp'))
      (projETy hfd hfsd (app2_fn_ty' hg hssd hp))
      (Thm.introH (by otype) fun _ => (Thm.refl (weakNat hnb)).cast (by simp only [VExpr_lift_nr, obj_simp]))
      (Thm.introH (by otype) fun _ => (Thm.refl (weakNat he)).cast (by simp only [VExpr_lift_nr, obj_simp]))
      (Thm.introH (by otype) fun _ => (Thm.refl (weakNat he)).cast (by simp only [VExpr_lift_nr, obj_simp]))
      (mkPair 3 p (by decide) (by decide) hp)
      (mkPair 4 p' (by decide) (by decide) hp')
      (mkPair 5 p' (by decide) (by decide) hp')
      mkProj
    exact Thm.trans (srecStep_app_ty parSubStep_ty hf he hp) htf (srecStep_app_ty parSubStep_ty hg he hp)
      bf (Thm.trans htf htg (srecStep_app_ty parSubStep_ty hg he hp) hmid
        (Thm.symm (srecStep_app_ty parSubStep_ty hg he hp) htg bg))
  have hp : Tm env Γ (pair θ sh) := by otype
  have hu := srecFn_unfold inert_parSubStep parSubStep_ty hext he hp
  have hb := beta_srecFn parSubBody_ty (srecFnLam_ty parSubStep_ty) he hp
  simp only [parSubBody, disp7_inst, nthBvarT_inst, appE_inst, lamE_inst, piE_inst, projE_inst,
    extSubT_inst, div_inst', mod_inst', fst_inst', snd_inst', pair_inst_nr, S_inst_nr,
    VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
    VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at hb
  have fl := srecFnLam_ty (env := env) (Γ := Γ) parSubStep_ty
  let p' := pair (extSubT (fst (pair θ sh))) (S (snd (pair θ sh)))
  have hp' : Tm env Γ p' := by otype
  have hnb1 : Tm env Γ (nthBvarT (div 7 e) (fst (pair θ sh)) (snd (pair θ sh))) := by otype
  have hnb2 : Tm env Γ (nthBvarT (div 7 e) θ sh) := by otype
  have hfd : Tm env Γ (fst (div 7 e)) := by otype
  have hsd : Tm env Γ (snd (div 7 e)) := by otype
  have hfsd : Tm env Γ (fst (snd (div 7 e))) := by otype
  have hssd : Tm env Γ (snd (snd (div 7 e))) := by otype
  have hfst : Thm env Γ (fst (pair θ sh) =ₒ θ) := fst_pair hθ hsh
  have hsnd : Thm env Γ (snd (pair θ sh) =ₒ sh) := snd_pair hθ hsh
  have hp'_eq : Thm env Γ (p' =ₒ pair (extSubT θ) (S sh)) := by dsimp only [p']; orw_ [hfst, hsnd]
  have hlam_congr_p : ∀ {x : VExpr}, Tm env Γ x →
      Thm env Γ (.app (.app (srecFnLam parSubStep) x) (pair θ sh) =ₒ srecFn parSubStep x (pair θ sh)) := fun hx =>
    srecLam_app inert_parSubStep parSubStep_ty hx hp
  have hlam_congr_p' : ∀ {x : VExpr}, Tm env Γ x →
      Thm env Γ (.app (.app (srecFnLam parSubStep) x) p' =ₒ srecFn parSubStep x (pair (extSubT θ) (S sh))) := fun {x} hx => by
    have h1 := srecLam_app inert_parSubStep parSubStep_ty hx hp'
    have h2 : Thm env Γ (srecFn parSubStep x p' =ₒ srecFn parSubStep x (pair (extSubT θ) (S sh))) := by
      have hc := Thm.congr (f := srecFn parSubStep x.lift (.bvar 0))
        (srecFn_ty parSubStep_ty (weakNat hx) (.bvar .zero)) hp' (by otype) hp'_eq
      simpa only [srecFn_inst inert_parSubStep, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true,
        VExpr.liftN_zero, inst_lift] using hc
    exact Thm.trans (app2_fn_ty' fl hx hp') (srecFn_ty parSubStep_ty hx hp') (srecFn_ty parSubStep_ty hx (by otype)) h1 h2
  have hb0 : Thm env Γ (nthBvarT (div 7 e) (fst (pair θ sh)) (snd (pair θ sh)) =ₒ nthBvarT (div 7 e) θ sh) := by
    orw_ [hfst, hsnd]
  have hsr_fd := srecFn_ty parSubStep_ty hfd hp
  have hsr_sd := srecFn_ty parSubStep_ty hsd hp
  have hsr_sdp := srecFn_ty parSubStep_ty hsd (by otype : Tm env Γ (pair (extSubT θ) (S sh)))
  have hsr_ssd := srecFn_ty parSubStep_ty hssd hp
  have hb3 : Thm env Γ (appE (.app (.app (srecFnLam parSubStep) (fst (div 7 e))) (pair θ sh))
        (.app (.app (srecFnLam parSubStep) (snd (div 7 e))) (pair θ sh)) =ₒ
      appE (srecFn parSubStep (fst (div 7 e)) (pair θ sh)) (srecFn parSubStep (snd (div 7 e)) (pair θ sh))) :=
    FriedmanEr.tagT7_congr 3 (app2Ty (fnTy pairC) (app2_fn_ty' fl hsd hp) (app2_fn_ty' fl hfd hp)) (app2Ty (fnTy pairC) hsr_sd hsr_fd)
      (FriedmanEr.pair_congr (app2_fn_ty' fl hfd hp) hsr_fd (app2_fn_ty' fl hsd hp) hsr_sd (hlam_congr_p hfd) (hlam_congr_p hsd))
  have hb4 : Thm env Γ (lamE (.app (.app (srecFnLam parSubStep) (fst (div 7 e))) (pair θ sh))
        (.app (.app (srecFnLam parSubStep) (snd (div 7 e))) p') =ₒ
      lamE (srecFn parSubStep (fst (div 7 e)) (pair θ sh)) (srecFn parSubStep (snd (div 7 e)) (pair (extSubT θ) (S sh)))) :=
    FriedmanEr.tagT7_congr 4 (app2Ty (fnTy pairC) (app2_fn_ty' fl hsd hp') (app2_fn_ty' fl hfd hp)) (app2Ty (fnTy pairC) hsr_sdp hsr_fd)
      (FriedmanEr.pair_congr (app2_fn_ty' fl hfd hp) hsr_fd (app2_fn_ty' fl hsd hp') hsr_sdp (hlam_congr_p hfd) (hlam_congr_p' hsd))
  have hb5 : Thm env Γ (piE (.app (.app (srecFnLam parSubStep) (fst (div 7 e))) (pair θ sh))
        (.app (.app (srecFnLam parSubStep) (snd (div 7 e))) p') =ₒ
      piE (srecFn parSubStep (fst (div 7 e)) (pair θ sh)) (srecFn parSubStep (snd (div 7 e)) (pair (extSubT θ) (S sh)))) :=
    FriedmanEr.tagT7_congr 5 (app2Ty (fnTy pairC) (app2_fn_ty' fl hsd hp') (app2_fn_ty' fl hfd hp)) (app2Ty (fnTy pairC) hsr_sdp hsr_fd)
      (FriedmanEr.pair_congr (app2_fn_ty' fl hfd hp) hsr_fd (app2_fn_ty' fl hsd hp') hsr_sdp (hlam_congr_p hfd) (hlam_congr_p' hsd))
  have hb6 : Thm env Γ (projE (fst (div 7 e)) (fst (snd (div 7 e))) (.app (.app (srecFnLam parSubStep) (snd (snd (div 7 e)))) (pair θ sh)) =ₒ
      projE (fst (div 7 e)) (fst (snd (div 7 e))) (srecFn parSubStep (snd (snd (div 7 e))) (pair θ sh))) :=
    FriedmanEr.tagT7_congr 6 (app2Ty (fnTy pairC) (app2Ty (fnTy pairC) (app2_fn_ty' fl hssd hp) hfsd) hfd)
      (app2Ty (fnTy pairC) (app2Ty (fnTy pairC) hsr_ssd hfsd) hfd)
      (FriedmanEr.pair_congr hfd hfd (app2Ty (fnTy pairC) (app2_fn_ty' fl hssd hp) hfsd) (app2Ty (fnTy pairC) hsr_ssd hfsd) (Thm.refl hfd)
        (FriedmanEr.pair_congr hfsd hfsd (app2_fn_ty' fl hssd hp) hsr_ssd (Thm.refl hfsd) (hlam_congr_p hssd)))
  have htl := disp7Ty (by otype : Tm env Γ (mod 7 e))
    hnb1 he he (appETy (app2_fn_ty' fl hfd hp) (app2_fn_ty' fl hsd hp))
    (lamETy (app2_fn_ty' fl hfd hp) (app2_fn_ty' fl hsd hp'))
    (piETy (app2_fn_ty' fl hfd hp) (app2_fn_ty' fl hsd hp'))
    (projETy hfd hfsd (app2_fn_ty' fl hssd hp))
  have htr := disp7Ty (by otype : Tm env Γ (mod 7 e))
    hnb2 he he (appETy hsr_fd hsr_sd) (lamETy hsr_fd hsr_sdp) (piETy hsr_fd hsr_sdp) (projETy hfd hfsd hsr_ssd)
  have hdisp := disp7_congr (by otype : Tm env Γ (mod 7 e))
    hnb1 he he (appETy (app2_fn_ty' fl hfd hp) (app2_fn_ty' fl hsd hp))
    (lamETy (app2_fn_ty' fl hfd hp) (app2_fn_ty' fl hsd hp'))
    (piETy (app2_fn_ty' fl hfd hp) (app2_fn_ty' fl hsd hp'))
    (projETy hfd hfsd (app2_fn_ty' fl hssd hp))
    hnb2 he he (appETy hsr_fd hsr_sd) (lamETy hsr_fd hsr_sdp) (piETy hsr_fd hsr_sdp) (projETy hfd hfsd hsr_ssd)
    hb0 (Thm.refl he) (Thm.refl he) hb3 hb4 hb5 hb6
  exact Thm.trans (srecFn_ty parSubStep_ty he hp) (srecStep_app_ty parSubStep_ty fl he hp) htr
    hu (Thm.trans (srecStep_app_ty parSubStep_ty fl he hp) htl htr hb hdisp)

theorem parSubT_bvar {θ sh i : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hi : Tm env Γ i) :
    Thm env Γ (parSubT θ sh (bvarE i) =ₒ nthBvarT i θ sh) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) hi (litTy 0) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) hi (litTy 0) (lit_lt (by decide))
  unfold bvarE tagT; rw [lit_zero] at hm hd ⊢
  orw_ [parSubT_unfold hθ hsh (by otype),
    disp7_0 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm, hd]

theorem parSubT_sort {θ sh l : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hl : Tm env Γ l) :
    Thm env Γ (parSubT θ sh (sortE l) =ₒ sortE l) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) hl (litTy 1) (lit_lt (by decide))
  exact Thm.trans (by otype) (by otype) (by otype) (parSubT_unfold hθ hsh (sortETy hl))
    (disp7_1 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by unfold sortE; exact hm))

theorem parSubT_const {θ sh c ls : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hc : Tm env Γ c) (hls : Tm env Γ ls) :
    Thm env Γ (parSubT θ sh (constE c ls) =ₒ constE c ls) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair c ls)) (litTy 2) (lit_lt (by decide))
  exact Thm.trans (by otype) (by otype) (by otype) (parSubT_unfold hθ hsh (constETy hc hls))
    (disp7_2 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by unfold constE; exact hm))

theorem parSubT_app {θ sh f a : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hf : Tm env Γ f) (ha : Tm env Γ a) :
    Thm env Γ (parSubT θ sh (appE f a) =ₒ appE (parSubT θ sh f) (parSubT θ sh a)) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair f a)) (litTy 3) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair f a)) (litTy 3) (lit_lt (by decide))
  have h1 := Thm.trans (by otype) (by otype) (by otype) (parSubT_unfold hθ hsh (appETy hf ha))
    (disp7_3 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by unfold appE; exact hm))
  unfold appE at h1 ⊢; orw_ [hd, fst_pair hf ha, snd_pair hf ha] at h1; exact h1

theorem parSubT_lam {θ sh D b : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hD : Tm env Γ D) (hb : Tm env Γ b) :
    Thm env Γ (parSubT θ sh (lamE D b) =ₒ lamE (parSubT θ sh D) (parSubT (extSubT θ) (S sh) b)) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide))
  have h1 := Thm.trans (by otype) (by otype) (by otype) (parSubT_unfold hθ hsh (lamETy hD hb))
    (disp7_4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by unfold lamE; exact hm))
  unfold lamE at h1 ⊢; orw_ [hd, fst_pair hD hb, snd_pair hD hb] at h1; exact h1

theorem parSubT_pi {θ sh D B : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hD : Tm env Γ D) (hB : Tm env Γ B) :
    Thm env Γ (parSubT θ sh (piE D B) =ₒ piE (parSubT θ sh D) (parSubT (extSubT θ) (S sh) B)) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  have h1 := Thm.trans (by otype) (by otype) (by otype) (parSubT_unfold hθ hsh (piETy hD hB))
    (disp7_5 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by unfold piE; exact hm))
  unfold piE at h1 ⊢; orw_ [hd, fst_pair hD hB, snd_pair hD hB] at h1; exact h1

theorem parSubT_proj {θ sh s i e : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh)
    (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) :
    Thm env Γ (parSubT θ sh (projE s i e) =ₒ projE s i (parSubT θ sh e)) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair s (pair i e))) (litTy 6) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair s (pair i e))) (litTy 6) (lit_lt (by decide))
  have h1 := Thm.trans (by otype) (by otype) (by otype) (parSubT_unfold hθ hsh (projETy hs hi he))
    (disp7_6 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by unfold projE; exact hm))
  unfold projE at h1 ⊢; orw_ [hd, fst_pair hs (by otype), snd_pair hs (by otype), fst_pair hi he, snd_pair hi he] at h1; exact h1

/-- Helper: decompose any expression `e` into its 7 syntactic constructors for strong induction. -/
private theorem expr_decomp_tag {e : VExpr} (he : Tm env Γ e) (t : Nat) (_ht : t < 7)
    (hm : Thm env Γ (mod 7 e =ₒ lit t)) :
    Thm env Γ (e =ₒ tagT 7 t (div 7 e)) := by
  have hd := Thm.conjE1 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
  exact Thm.trans he (by otype) (by otype) hd (by unfold tagT; orw_ [hm])

private theorem expr_decomp_bvar {e : VExpr} (he : Tm env Γ e) (hm : Thm env Γ (mod 7 e =ₒ lit 0)) :
    Thm env Γ (e =ₒ bvarE (div 7 e)) := expr_decomp_tag he 0 (by decide) hm

private theorem expr_decomp_sort {e : VExpr} (he : Tm env Γ e) (hm : Thm env Γ (mod 7 e =ₒ lit 1)) :
    Thm env Γ (e =ₒ sortE (div 7 e)) := expr_decomp_tag he 1 (by decide) hm

private theorem expr_decomp_const {e : VExpr} (he : Tm env Γ e) (hm : Thm env Γ (mod 7 e =ₒ lit 2)) :
    Thm env Γ (e =ₒ constE (fst (div 7 e)) (snd (div 7 e))) := by
  have h1 := expr_decomp_tag he 2 (by decide) hm
  have hp := Obj.pair_fst_snd (by otype : Tm env Γ (div 7 e))
  unfold constE; orw_ [← hp] at h1; exact h1

private theorem expr_decomp_app {e : VExpr} (he : Tm env Γ e) (hm : Thm env Γ (mod 7 e =ₒ lit 3)) :
    Thm env Γ (e =ₒ appE (fst (div 7 e)) (snd (div 7 e))) := by
  have h1 := expr_decomp_tag he 3 (by decide) hm
  have hp := Obj.pair_fst_snd (by otype : Tm env Γ (div 7 e))
  unfold appE; orw_ [← hp] at h1; exact h1

private theorem expr_decomp_lam {e : VExpr} (he : Tm env Γ e) (hm : Thm env Γ (mod 7 e =ₒ lit 4)) :
    Thm env Γ (e =ₒ lamE (fst (div 7 e)) (snd (div 7 e))) := by
  have h1 := expr_decomp_tag he 4 (by decide) hm
  have hp := Obj.pair_fst_snd (by otype : Tm env Γ (div 7 e))
  unfold lamE; orw_ [← hp] at h1; exact h1

private theorem expr_decomp_pi {e : VExpr} (he : Tm env Γ e) (hm : Thm env Γ (mod 7 e =ₒ lit 5)) :
    Thm env Γ (e =ₒ piE (fst (div 7 e)) (snd (div 7 e))) := by
  have h1 := expr_decomp_tag he 5 (by decide) hm
  have hp := Obj.pair_fst_snd (by otype : Tm env Γ (div 7 e))
  unfold piE; orw_ [← hp] at h1; exact h1

private theorem expr_decomp_proj {e : VExpr} (he : Tm env Γ e) (hm : Thm env Γ (mod 7 e =ₒ lit 6)) :
    Thm env Γ (e =ₒ projE (fst (div 7 e)) (fst (snd (div 7 e))) (snd (snd (div 7 e)))) := by
  have h1 := expr_decomp_tag he 6 (by decide) hm
  have hp1 := Obj.pair_fst_snd (by otype : Tm env Γ (div 7 e))
  have hp2 := Obj.pair_fst_snd (by otype : Tm env Γ (snd (div 7 e)))
  unfold projE; orw_ [← hp1, ← hp2] at h1; exact h1

private theorem sind_mp_bvar {k : Nat} {a P : VExpr}
    (ih : Thm env Γ (all (.bvar 0 <ₒ .bvar (k + 1) →ₒ P))) (ha : Tm env Γ a)
    (hlt : Thm env Γ (a <ₒ .bvar k)) : Thm env Γ (P.inst a 0) :=
  ((Thm.allE ih ha).cast (by simp only [obj_simp, VExpr.inst, instVar, ite_true, Nat.add_sub_cancel])).mp hlt

private theorem sind1 {k : Nat} {a b1 P : VExpr}
    (ih : Thm env Γ (all (.bvar 0 <ₒ .bvar (k + 1) →ₒ all P)))
    (ha : Tm env Γ a) (hlt : Thm env Γ (a <ₒ .bvar k)) (hb1 : Tm env Γ b1) :
    Thm env Γ ((P.inst a 1).inst b1 0) :=
  Thm.allE ((sind_mp_bvar ih ha hlt).cast (by simp only [all_inst_nr])) hb1

private theorem sind2 {k : Nat} {a b1 b2 P : VExpr}
    (ih : Thm env Γ (all (.bvar 0 <ₒ .bvar (k + 1) →ₒ all (all P))))
    (ha : Tm env Γ a) (hlt : Thm env Γ (a <ₒ .bvar k)) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2) :
    Thm env Γ (((P.inst a 2).inst b1 1).inst b2 0) :=
  Thm.allE ((sind1 ih ha hlt hb1).cast (by simp only [all_inst_nr])) hb2

private theorem sind3 {k : Nat} {a b1 b2 b3 P : VExpr}
    (ih : Thm env Γ (all (.bvar 0 <ₒ .bvar (k + 1) →ₒ all (all (all P)))))
    (ha : Tm env Γ a) (hlt : Thm env Γ (a <ₒ .bvar k)) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2) (hb3 : Tm env Γ b3) :
    Thm env Γ ((((P.inst a 3).inst b1 2).inst b2 1).inst b3 0) :=
  Thm.allE ((sind2 ih ha hlt hb1 hb2).cast (by simp only [all_inst_nr])) hb3

private theorem sind4 {k : Nat} {a b1 b2 b3 b4 P : VExpr}
    (ih : Thm env Γ (all (.bvar 0 <ₒ .bvar (k + 1) →ₒ all (all (all (all P))))))
    (ha : Tm env Γ a) (hlt : Thm env Γ (a <ₒ .bvar k)) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2) (hb3 : Tm env Γ b3) (hb4 : Tm env Γ b4) :
    Thm env Γ (((((P.inst a 4).inst b1 3).inst b2 2).inst b3 1).inst b4 0) :=
  Thm.allE ((sind3 ih ha hlt hb1 hb2 hb3).cast (by simp only [all_inst_nr])) hb4

private theorem flevelT_sortE {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (sortE u) γ =ₒ add (sub (levT u) (lit 1)) (lit 2)) := by
  unfold sortE; exact flevelT_sort hu hγ

private theorem flevelT_constE {c ls γ : VExpr} (hc : Tm env Γ c) (hls : Tm env Γ ls) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (constE c ls) γ =ₒ flevelConstT c ls) := by
  unfold constE; exact flevelT_const hc hls hγ

private theorem flevelT_appE {f a γ : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (appE f a) γ =ₒ flevelT f γ) := by
  unfold appE; exact flevelT_app hf ha hγ

private theorem flevelT_lamE {D b γ : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (lamE D b) γ =ₒ flevelT b (S (pair (sub (flevelT D γ) (lit 1)) γ))) := by
  unfold lamE; exact flevelT_lam hD hb hγ

private theorem flevelT_piE {D B γ : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (piE D B) γ =ₒ flevelT B (S (pair (sub (flevelT D γ) (lit 1)) γ))) := by
  unfold piE; exact flevelT_forallE hD hB hγ

private theorem flevelT_projE {s i x γ : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i) (hx : Tm env Γ x) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (projE s i x) γ =ₒ flevelT x γ) := by
  unfold projE; exact flevelT_proj hs hi hx hγ

private theorem liftT_sortE {m u k : VExpr} (hm : Tm env Γ m) (hu : Tm env Γ u) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (sortE u) k =ₒ sortE u) := by
  unfold sortE; exact liftT_sort hm hu hk

private theorem liftT_constE {m c ls k : VExpr} (hm : Tm env Γ m) (hc : Tm env Γ c) (hls : Tm env Γ ls) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (constE c ls) k =ₒ constE c ls) := by
  unfold constE; exact liftT_const hm (by otype : Tm env Γ (pair c ls)) hk

private theorem instT_sortE {u a k : VExpr} (hu : Tm env Γ u) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (sortE u) a k =ₒ sortE u) := by
  unfold sortE; exact instT_sort hu ha hk

private theorem instT_constE {c ls a k : VExpr} (hc : Tm env Γ c) (hls : Tm env Γ ls) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (constE c ls) a k =ₒ constE c ls) := by
  unfold constE; exact instT_const (by otype : Tm env Γ (pair c ls)) ha hk

private theorem liftT_j_lift1_zero {j e : VExpr} (hj : Tm env Γ j) (he : Tm env Γ e) :
    Thm env Γ (liftT j (liftT (lit 1) e zero) zero =ₒ liftT (lit 1) (liftT j e zero) j) := by
  have h := liftT_liftT_above hj he Obj.zeroTy hj (by orw_ [zero_add hj]; exact le_refl hj)
  orw_ [sub_self hj] at h; exact Thm.symm (by otype) (by otype) h

private theorem instT_appE' {f a x k : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (appE f a) x k =ₒ appE (instT f x k) (instT a x k)) := by
  unfold appE; exact instT_app hf ha hx hk

private theorem instT_lamE' {D b x k : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (lamE D b) x k =ₒ lamE (instT D x k) (instT b x (S k))) := by
  unfold lamE; exact instT_lam hD hb hx hk

private theorem instT_piE' {D B x k : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (piE D B) x k =ₒ piE (instT D x k) (instT B x (S k))) := by
  unfold piE; exact instT_forallE hD hB hx hk

private theorem instT_projE' {s i e x k : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (projE s i e) x k =ₒ projE s i (instT e x k)) := by
  unfold projE; exact instT_proj hs hi he hx hk

private theorem sub_succ_left {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (h : Thm env Γ (b ≤ₒ a)) : Thm env Γ (sub (S a) b =ₒ S (sub a b)) := by
  have heq : Thm env Γ (add b (sub a b) =ₒ a) := add_sub_of_le hb ha h
  have h1 : Thm env Γ (add b (S (sub a b)) =ₒ S a) := by orw_ [add_succ hb (by otype), heq]
  have h2 : Thm env Γ (sub (add b (S (sub a b))) b =ₒ S (sub a b)) := by
    orw_ [add_comm hb (STy (by otype)), add_sub_cancel (STy (by otype)) hb]
  orw_ [← h1]; exact h2

private theorem mul_eq_zero_cases {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (h : Thm env Γ (mul a b =ₒ zero)) : Thm env Γ (a =ₒ zero ∨ₒ b =ₒ zero) := by
  refine cases_zero_succ ha (by otype)
    (by ointro_c ha0; exact Thm.disjI1 (by otype) (by otype) ha0)
    (by
      ointro_c; ointro_c haS; olift_c h
      refine cases_zero_succ (weakNat (weakNat hb)) (by otype)
        (by ointro_c hb0; exact Thm.disjI2 (by otype) (by otype) hb0)
        (by
          ointro_c; ointro_c hbS; olift_c h; olift_c haS
          orw_ [haS, hbS, mul_succ (by otype) (by otype), add_succ (by otype) (by otype)] at h
          exact Thm.exfalso ((succ_ne_zero (by otype)).mp h) (by otype)))

private theorem add_eq_zero_both {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (h : Thm env Γ (add a b =ₒ zero)) :
    Thm env Γ (a =ₒ zero) ∧ Thm env Γ (b =ₒ zero) :=
  let hc := (add_eq_zero ha hb).mp h
  ⟨Thm.conjE1 (by otype) (by otype) hc, Thm.conjE2 (by otype) (by otype) hc⟩

private theorem parSubT_extSubN_zero_c :
    Thm env [] (∀ₒ e, ∀ₒ j, parSubT (extSubN j zero) j e =ₒ e) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c
  -- ctx: 0:j, 1:ih, 2:e
  ohave hlt : (mod 7 (.bvar 2) <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype))
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 2))) (by otype) hlt fun t ht => ?_
  ointro_c htag; olift_c ih
  match t, ht with
  | 0, _ =>
    orw_ [expr_decomp_bvar (by otype) htag,
      parSubT_bvar (by otype) (by otype) (by otype), nthBvarT_extSubN_zero (by otype) (by otype)]
  | 1, _ =>
    orw_ [expr_decomp_sort (by otype) htag,
      parSubT_sort (by otype) (by otype) (by otype)]
  | 2, _ =>
    orw_ [expr_decomp_const (by otype) htag,
      parSubT_const (by otype) (by otype) (by otype) (by otype)]
  | 3, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 3)) htag
    have ihf := sind1 ih (by otype : Tm env _ (fst (div 7 (.bvar 3))))
      (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv) (by otype : Tm env _ (.bvar 1))
    have ihs := sind1 ih (by otype : Tm env _ (snd (div 7 (.bvar 3))))
      (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv) (by otype : Tm env _ (.bvar 1))
    onorm_c at ihf ihs
    orw_ [expr_decomp_app (by otype) htag,
      parSubT_app (by otype) (by otype) (by otype) (by otype), ihf, ihs]
  | 4, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 3)) htag
    have ihf := sind1 ih (by otype : Tm env _ (fst (div 7 (.bvar 3))))
      (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv) (by otype : Tm env _ (.bvar 1))
    have ihs := sind1 ih (by otype : Tm env _ (snd (div 7 (.bvar 3))))
      (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv) (STy (by otype : Tm env _ (.bvar 1)))
    onorm_c at ihf ihs
    orw_ [expr_decomp_lam (by otype) htag,
      parSubT_lam (by otype) (by otype) (by otype) (by otype), ← extSubN_succ (by otype) Obj.zeroTy, ihf, ihs]
  | 5, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 3)) htag
    have ihf := sind1 ih (by otype : Tm env _ (fst (div 7 (.bvar 3))))
      (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv) (by otype : Tm env _ (.bvar 1))
    have ihs := sind1 ih (by otype : Tm env _ (snd (div 7 (.bvar 3))))
      (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv) (STy (by otype : Tm env _ (.bvar 1)))
    onorm_c at ihf ihs
    orw_ [expr_decomp_pi (by otype) htag,
      parSubT_pi (by otype) (by otype) (by otype) (by otype), ← extSubN_succ (by otype) Obj.zeroTy, ihf, ihs]
  | 6, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 3)) htag
    have ihss := sind1 ih (by otype : Tm env _ (snd (snd (div 7 (.bvar 3)))))
      (lt_of_le_of_lt (by otype) (by otype) (by otype) (le_trans (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (Obj.snd_le (by otype))) hdiv)
      (by otype : Tm env _ (.bvar 1))
    onorm_c at ihss
    orw_ [expr_decomp_proj (by otype) htag,
      parSubT_proj (by otype) (by otype) (by otype) (by otype) (by otype), ihss]

theorem parSubT_zero_zero {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (parSubT zero zero e =ₒ e) := by
  have s := Thm.allE (Thm.allE (parSubT_extSubN_zero_c (env := env)).weak0 he) Obj.zeroTy
  onorm_c at s; orw_ [extSubN_zero Obj.zeroTy] at s; exact s

private theorem parSubT_cons_lift1_c :
    Thm env [] (∀ₒ e, ∀ₒ j, ∀ₒ a, ∀ₒ θ, ∀ₒ sh,
      parSubT (extSubN j (S (pair a θ))) (add j sh) (liftT (lit 1) e j) =ₒ parSubT (extSubN j θ) (add j sh) e) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c
  -- ctx: 0:sh, 1:θ, 2:a, 3:j, 4:ih, 5:e
  ohave hlt : (mod 7 (.bvar 5) <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype))
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 5))) (by otype) hlt fun t ht => ?_
  ointro_c htag; olift_c ih
  -- ctx: 0:htag, 1:sh, 2:θ, 3:a, 4:j, 5:ih, 6:e
  match t, ht with
  | 0, _ =>
    orw_ [expr_decomp_bvar (by otype) htag]
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (div 7 (.bvar 6))) (by otype : Tm env _ (.bvar 4)))
      (fun hlti => by
        onorm_c at hlti ⊢
        orw_ [liftT_bvarE_lt (litTy 1) (by otype) (by otype) hlti,
          parSubT_bvar (by otype) (by otype) (by otype), parSubT_bvar (by otype) (by otype) (by otype),
          nthBvarT_extSubN_lt (by otype) (by otype) (by otype) (by otype) hlti,
          nthBvarT_extSubN_lt (by otype) (by otype) (by otype) (by otype) hlti])
      (fun hlei => by
        onorm_c at hlei ⊢
        ohave hleS : (.bvar 5 ≤ₒ S (div 7 (.bvar 7))) :=
          le_trans (by otype) (by otype) (by otype) hlei (le_succ (by otype))
        ohave hsubS : (sub (S (div 7 (.bvar 7))) (.bvar 5) =ₒ S (sub (div 7 (.bvar 7)) (.bvar 5))) :=
          sub_succ_left (by otype) (by otype) hlei
        orw_ [liftT_bvarE_ge (litTy 1) (by otype) (by otype) hlei,
          add_comm (litTy 1) (by otype), add_lit_one (by otype),
          parSubT_bvar (by otype) (by otype) (by otype), parSubT_bvar (by otype) (by otype) (by otype),
          nthBvarT_extSubN_ge (by otype) (by otype) (by otype) (by otype) hleS,
          nthBvarT_extSubN_ge (by otype) (by otype) (by otype) (by otype) hlei,
          hsubS, nthBvarT_succ_cons (by otype) (by otype) (by otype) (by otype)])
  | 1, _ =>
    orw_ [expr_decomp_sort (by otype) htag,
      liftT_sortE (litTy 1) (by otype) (by otype),
      parSubT_sort (by otype) (by otype) (by otype), parSubT_sort (by otype) (by otype) (by otype)]
  | 2, _ =>
    orw_ [expr_decomp_const (by otype) htag,
      liftT_constE (litTy 1) (by otype) (by otype) (by otype),
      parSubT_const (by otype) (by otype) (by otype) (by otype), parSubT_const (by otype) (by otype) (by otype) (by otype)]
  | 3, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have ihf := sind4 ih (by otype : Tm env _ (fst (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv)
        (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    have ihs := sind4 ih (by otype : Tm env _ (snd (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv)
        (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    onorm_c at ihf ihs
    ohave hla : (liftT (lit 1) (appE (fst (div 7 (.bvar 6))) (snd (div 7 (.bvar 6)))) (.bvar 4) =ₒ
        appE (liftT (lit 1) (fst (div 7 (.bvar 6))) (.bvar 4)) (liftT (lit 1) (snd (div 7 (.bvar 6))) (.bvar 4))) := by
      unfold appE; exact liftT_app (litTy 1) (by otype) (by otype) (by otype)
    orw_ [expr_decomp_app (by otype) htag,
      hla, parSubT_app (by otype) (by otype) (by otype) (by otype), parSubT_app (by otype) (by otype) (by otype) (by otype), ihf, ihs]
  | 4, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have ihf := sind4 ih (by otype : Tm env _ (fst (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv)
        (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    have ihs := sind4 ih (by otype : Tm env _ (snd (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv)
        (STy (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    onorm_c at ihf ihs
    ohave hll : (liftT (lit 1) (lamE (fst (div 7 (.bvar 6))) (snd (div 7 (.bvar 6)))) (.bvar 4) =ₒ
        lamE (liftT (lit 1) (fst (div 7 (.bvar 6))) (.bvar 4)) (liftT (lit 1) (snd (div 7 (.bvar 6))) (S (.bvar 4)))) := by
      unfold lamE; exact liftT_lam (litTy 1) (by otype) (by otype) (by otype)
    orw_ [expr_decomp_lam (by otype) htag,
      hll, parSubT_lam (by otype) (by otype) (by otype) (by otype), parSubT_lam (by otype) (by otype) (by otype) (by otype),
      ← extSubN_succ (by otype) (by otype), ← extSubN_succ (by otype) (by otype), ← succ_add (by otype) (by otype), ihf, ihs]
  | 5, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have ihf := sind4 ih (by otype : Tm env _ (fst (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv)
        (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    have ihs := sind4 ih (by otype : Tm env _ (snd (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv)
        (STy (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    onorm_c at ihf ihs
    ohave hlp : (liftT (lit 1) (piE (fst (div 7 (.bvar 6))) (snd (div 7 (.bvar 6)))) (.bvar 4) =ₒ
        piE (liftT (lit 1) (fst (div 7 (.bvar 6))) (.bvar 4)) (liftT (lit 1) (snd (div 7 (.bvar 6))) (S (.bvar 4)))) := by
      unfold piE; exact liftT_forallE (litTy 1) (by otype) (by otype) (by otype)
    orw_ [expr_decomp_pi (by otype) htag,
      hlp, parSubT_pi (by otype) (by otype) (by otype) (by otype), parSubT_pi (by otype) (by otype) (by otype) (by otype),
      ← extSubN_succ (by otype) (by otype), ← extSubN_succ (by otype) (by otype), ← succ_add (by otype) (by otype), ihf, ihs]
  | 6, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have ihss := sind4 ih (by otype : Tm env _ (snd (snd (div 7 (.bvar 6)))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (le_trans (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (Obj.snd_le (by otype))) hdiv)
        (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    onorm_c at ihss
    ohave hlj : (liftT (lit 1) (projE (fst (div 7 (.bvar 6))) (fst (snd (div 7 (.bvar 6)))) (snd (snd (div 7 (.bvar 6))))) (.bvar 4) =ₒ
        projE (fst (div 7 (.bvar 6))) (fst (snd (div 7 (.bvar 6)))) (liftT (lit 1) (snd (snd (div 7 (.bvar 6)))) (.bvar 4))) := by
      unfold projE; exact liftT_proj (litTy 1) (by otype) (by otype) (by otype) (by otype)
    orw_ [expr_decomp_proj (by otype) htag,
      hlj, parSubT_proj (by otype) (by otype) (by otype) (by otype) (by otype),
      parSubT_proj (by otype) (by otype) (by otype) (by otype) (by otype), ihss]

theorem parSubT_cons_lift1 {j a θ sh e : VExpr}
    (hj : Tm env Γ j) (ha : Tm env Γ a) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (he : Tm env Γ e) :
    Thm env Γ (parSubT (extSubN j (S (pair a θ))) (add j sh) (liftT (lit 1) e j) =ₒ parSubT (extSubN j θ) (add j sh) e) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (parSubT_cons_lift1_c (env := env)).weak0 he) hj) ha) hθ) hsh
  onorm_c at s; exact s

theorem parSubT_cons_lift1_zero {a θ sh e : VExpr}
    (ha : Tm env Γ a) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (he : Tm env Γ e) :
    Thm env Γ (parSubT (S (pair a θ)) sh (liftT (lit 1) e zero) =ₒ parSubT θ sh e) := by
  have h := parSubT_cons_lift1 Obj.zeroTy ha hθ hsh he
  orw_ [extSubN_zero (by otype), extSubN_zero hθ, zero_add hsh] at h; exact h

private theorem parSubT_ext_lift1_c :
    Thm env [] (∀ₒ e, ∀ₒ j, ∀ₒ θ, ∀ₒ sh,
      parSubT (extSubN j (extSubT θ)) (add j (S sh)) (liftT (lit 1) e j) =ₒ
      liftT (lit 1) (parSubT (extSubN j θ) (add j sh) e) j) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c
  -- ctx: 0:sh, 1:θ, 2:j, 3:ih, 4:e
  ohave hlt : (mod 7 (.bvar 4) <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype))
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 4))) (by otype) hlt fun t ht => ?_
  ointro_c htag; olift_c ih
  -- ctx: 0:htag, 1:sh, 2:θ, 3:j, 4:ih, 5:e
  match t, ht with
  | 0, _ =>
    orw_ [expr_decomp_bvar (by otype) htag]
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (div 7 (.bvar 5))) (by otype : Tm env _ (.bvar 3)))
      (fun hlti => by
        onorm_c at hlti ⊢
        orw_ [liftT_bvarE_lt (litTy 1) (by otype) (by otype) hlti,
          parSubT_bvar (by otype) (by otype) (by otype), parSubT_bvar (by otype) (by otype) (by otype),
          nthBvarT_extSubN_lt (by otype) (by otype) (by otype) (by otype) hlti,
          nthBvarT_extSubN_lt (by otype) (by otype) (by otype) (by otype) hlti,
          liftT_bvarE_lt (litTy 1) (by otype) (by otype) hlti])
      (fun hlei => by
        onorm_c at hlei ⊢
        ohave hleS : (.bvar 4 ≤ₒ S (div 7 (.bvar 6))) :=
          le_trans (by otype) (by otype) (by otype) hlei (le_succ (by otype))
        ohave hsubS : (sub (S (div 7 (.bvar 6))) (.bvar 4) =ₒ S (sub (div 7 (.bvar 6)) (.bvar 4))) :=
          sub_succ_left (by otype) (by otype) hlei
        orw_ [liftT_bvarE_ge (litTy 1) (by otype) (by otype) hlei,
          add_comm (litTy 1) (by otype), add_lit_one (by otype),
          parSubT_bvar (by otype) (by otype) (by otype), parSubT_bvar (by otype) (by otype) (by otype),
          nthBvarT_extSubN_ge (by otype) (by otype) (by otype) (by otype) hleS,
          nthBvarT_extSubN_ge (by otype) (by otype) (by otype) (by otype) hlei,
          hsubS, nthBvarT_extSubT_succ (by otype) (by otype) (by otype),
          liftT_j_lift1_zero (by otype) (by otype)])
  | 1, _ =>
    orw_ [expr_decomp_sort (by otype) htag,
      liftT_sortE (litTy 1) (by otype) (by otype),
      parSubT_sort (by otype) (by otype) (by otype), parSubT_sort (by otype) (by otype) (by otype),
      liftT_sortE (litTy 1) (by otype) (by otype)]
  | 2, _ =>
    orw_ [expr_decomp_const (by otype) htag,
      liftT_constE (litTy 1) (by otype) (by otype) (by otype),
      parSubT_const (by otype) (by otype) (by otype) (by otype), parSubT_const (by otype) (by otype) (by otype) (by otype),
      liftT_constE (litTy 1) (by otype) (by otype) (by otype)]
  | 3, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 5)) htag
    have ihf := sind3 ih (by otype : Tm env _ (fst (div 7 (.bvar 5))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv)
        (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    have ihs := sind3 ih (by otype : Tm env _ (snd (div 7 (.bvar 5))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv)
        (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    onorm_c at ihf ihs
    ohave hla1 : (liftT (lit 1) (appE (fst (div 7 (.bvar 5))) (snd (div 7 (.bvar 5)))) (.bvar 3) =ₒ
        appE (liftT (lit 1) (fst (div 7 (.bvar 5))) (.bvar 3)) (liftT (lit 1) (snd (div 7 (.bvar 5))) (.bvar 3))) := by
      unfold appE; exact liftT_app (litTy 1) (by otype) (by otype) (by otype)
    ohave hla2 : (liftT (lit 1) (appE (parSubT (extSubN (.bvar 3) (.bvar 2)) (add (.bvar 3) (.bvar 1)) (fst (div 7 (.bvar 5))))
          (parSubT (extSubN (.bvar 3) (.bvar 2)) (add (.bvar 3) (.bvar 1)) (snd (div 7 (.bvar 5))))) (.bvar 3) =ₒ
        appE (liftT (lit 1) (parSubT (extSubN (.bvar 3) (.bvar 2)) (add (.bvar 3) (.bvar 1)) (fst (div 7 (.bvar 5)))) (.bvar 3))
          (liftT (lit 1) (parSubT (extSubN (.bvar 3) (.bvar 2)) (add (.bvar 3) (.bvar 1)) (snd (div 7 (.bvar 5)))) (.bvar 3))) := by
      unfold appE; exact liftT_app (litTy 1) (by otype) (by otype) (by otype)
    orw_ [expr_decomp_app (by otype) htag,
      hla1, parSubT_app (by otype) (by otype) (by otype) (by otype),
      parSubT_app (by otype) (by otype) (by otype) (by otype), hla2, ihf, ihs]
  | 4, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 5)) htag
    have ihf := sind3 ih (by otype : Tm env _ (fst (div 7 (.bvar 5))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv)
        (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    have ihs := sind3 ih (by otype : Tm env _ (snd (div 7 (.bvar 5))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv)
        (STy (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    onorm_c at ihf ihs
    ohave hll1 : (liftT (lit 1) (lamE (fst (div 7 (.bvar 5))) (snd (div 7 (.bvar 5)))) (.bvar 3) =ₒ
        lamE (liftT (lit 1) (fst (div 7 (.bvar 5))) (.bvar 3)) (liftT (lit 1) (snd (div 7 (.bvar 5))) (S (.bvar 3)))) := by
      unfold lamE; exact liftT_lam (litTy 1) (by otype) (by otype) (by otype)
    ohave hll2 : (liftT (lit 1) (lamE (parSubT (extSubN (.bvar 3) (.bvar 2)) (add (.bvar 3) (.bvar 1)) (fst (div 7 (.bvar 5))))
          (parSubT (extSubT (extSubN (.bvar 3) (.bvar 2))) (S (add (.bvar 3) (.bvar 1))) (snd (div 7 (.bvar 5))))) (.bvar 3) =ₒ
        lamE (liftT (lit 1) (parSubT (extSubN (.bvar 3) (.bvar 2)) (add (.bvar 3) (.bvar 1)) (fst (div 7 (.bvar 5)))) (.bvar 3))
          (liftT (lit 1) (parSubT (extSubT (extSubN (.bvar 3) (.bvar 2))) (S (add (.bvar 3) (.bvar 1))) (snd (div 7 (.bvar 5)))) (S (.bvar 3)))) := by
      unfold lamE; exact liftT_lam (litTy 1) (by otype) (by otype) (by otype)
    orw_ [expr_decomp_lam (by otype) htag,
      hll1, parSubT_lam (by otype) (by otype) (by otype) (by otype),
      parSubT_lam (by otype) (by otype) (by otype) (by otype), hll2,
      ← extSubN_succ (by otype) (by otype), ← extSubN_succ (by otype) (by otype),
      ← succ_add (by otype) (by otype), ← succ_add (by otype) (by otype), ihf, ihs]
  | 5, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 5)) htag
    have ihf := sind3 ih (by otype : Tm env _ (fst (div 7 (.bvar 5))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv)
        (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    have ihs := sind3 ih (by otype : Tm env _ (snd (div 7 (.bvar 5))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv)
        (STy (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    onorm_c at ihf ihs
    ohave hlp1 : (liftT (lit 1) (piE (fst (div 7 (.bvar 5))) (snd (div 7 (.bvar 5)))) (.bvar 3) =ₒ
        piE (liftT (lit 1) (fst (div 7 (.bvar 5))) (.bvar 3)) (liftT (lit 1) (snd (div 7 (.bvar 5))) (S (.bvar 3)))) := by
      unfold piE; exact liftT_forallE (litTy 1) (by otype) (by otype) (by otype)
    ohave hlp2 : (liftT (lit 1) (piE (parSubT (extSubN (.bvar 3) (.bvar 2)) (add (.bvar 3) (.bvar 1)) (fst (div 7 (.bvar 5))))
          (parSubT (extSubT (extSubN (.bvar 3) (.bvar 2))) (S (add (.bvar 3) (.bvar 1))) (snd (div 7 (.bvar 5))))) (.bvar 3) =ₒ
        piE (liftT (lit 1) (parSubT (extSubN (.bvar 3) (.bvar 2)) (add (.bvar 3) (.bvar 1)) (fst (div 7 (.bvar 5)))) (.bvar 3))
          (liftT (lit 1) (parSubT (extSubT (extSubN (.bvar 3) (.bvar 2))) (S (add (.bvar 3) (.bvar 1))) (snd (div 7 (.bvar 5)))) (S (.bvar 3)))) := by
      unfold piE; exact liftT_forallE (litTy 1) (by otype) (by otype) (by otype)
    orw_ [expr_decomp_pi (by otype) htag,
      hlp1, parSubT_pi (by otype) (by otype) (by otype) (by otype),
      parSubT_pi (by otype) (by otype) (by otype) (by otype), hlp2,
      ← extSubN_succ (by otype) (by otype), ← extSubN_succ (by otype) (by otype),
      ← succ_add (by otype) (by otype), ← succ_add (by otype) (by otype), ihf, ihs]
  | 6, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 5)) htag
    have ihss := sind3 ih (by otype : Tm env _ (snd (snd (div 7 (.bvar 5)))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (le_trans (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (Obj.snd_le (by otype))) hdiv)
        (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    onorm_c at ihss
    ohave hlj1 : (liftT (lit 1) (projE (fst (div 7 (.bvar 5))) (fst (snd (div 7 (.bvar 5)))) (snd (snd (div 7 (.bvar 5))))) (.bvar 3) =ₒ
        projE (fst (div 7 (.bvar 5))) (fst (snd (div 7 (.bvar 5)))) (liftT (lit 1) (snd (snd (div 7 (.bvar 5)))) (.bvar 3))) := by
      unfold projE; exact liftT_proj (litTy 1) (by otype) (by otype) (by otype) (by otype)
    ohave hlj2 : (liftT (lit 1) (projE (fst (div 7 (.bvar 5))) (fst (snd (div 7 (.bvar 5))))
          (parSubT (extSubN (.bvar 3) (.bvar 2)) (add (.bvar 3) (.bvar 1)) (snd (snd (div 7 (.bvar 5)))))) (.bvar 3) =ₒ
        projE (fst (div 7 (.bvar 5))) (fst (snd (div 7 (.bvar 5))))
          (liftT (lit 1) (parSubT (extSubN (.bvar 3) (.bvar 2)) (add (.bvar 3) (.bvar 1)) (snd (snd (div 7 (.bvar 5))))) (.bvar 3))) := by
      unfold projE; exact liftT_proj (litTy 1) (by otype) (by otype) (by otype) (by otype)
    orw_ [expr_decomp_proj (by otype) htag,
      hlj1, parSubT_proj (by otype) (by otype) (by otype) (by otype) (by otype),
      parSubT_proj (by otype) (by otype) (by otype) (by otype) (by otype), hlj2, ihss]

theorem parSubT_ext_lift1 {j θ sh e : VExpr}
    (hj : Tm env Γ j) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (he : Tm env Γ e) :
    Thm env Γ (parSubT (extSubN j (extSubT θ)) (add j (S sh)) (liftT (lit 1) e j) =ₒ
      liftT (lit 1) (parSubT (extSubN j θ) (add j sh) e) j) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (parSubT_ext_lift1_c (env := env)).weak0 he) hj) hθ) hsh
  onorm_c at s; exact s

theorem parSubT_ext_lift1_zero {θ sh e : VExpr}
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (he : Tm env Γ e) :
    Thm env Γ (parSubT (extSubT θ) (S sh) (liftT (lit 1) e zero) =ₒ liftT (lit 1) (parSubT θ sh e) zero) := by
  have h := parSubT_ext_lift1 Obj.zeroTy hθ hsh he
  orw_ [extSubN_zero (by otype), extSubN_zero hθ, zero_add (STy hsh), zero_add hsh] at h; exact h

private theorem parSubT_extSubN_lift_c :
    Thm env [] (∀ₒ j, ∀ₒ θ, ∀ₒ sh, ∀ₒ a,
      parSubT (extSubN j θ) (add j sh) (liftT j a zero) =ₒ liftT j (parSubT θ sh a) zero) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c
    orw_ [extSubN_zero (by otype), zero_add (by otype), liftT_zero_n (by otype) Obj.zeroTy, liftT_zero_n (by otype) Obj.zeroTy]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c
    -- ctx: 0:a, 1:sh, 2:θ, 3:ih, 4:j
    olift_c ih
    have s := Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0))
    onorm_c at s
    let Δ := (fun {Γ} (_ : Thm env Γ _) => Γ) s
    have h1 := liftT_liftT_absorb (by otype : Tm env Δ (.bvar 4)) (by otype : Tm env Δ (.bvar 0))
      Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
    have h2 := liftT_liftT_absorb (by otype : Tm env Δ (.bvar 4)) (by otype : Tm env Δ (parSubT (.bvar 2) (.bvar 1) (.bvar 0)))
      Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
    orw_ [extSubN_succ (by otype) (by otype), succ_add (by otype) (by otype), ← h1, ← h2,
      parSubT_ext_lift1_zero (by otype) (by otype) (by otype), s]

theorem parSubT_extSubN_lift {j θ sh a : VExpr}
    (hj : Tm env Γ j) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (ha : Tm env Γ a) :
    Thm env Γ (parSubT (extSubN j θ) (add j sh) (liftT j a zero) =ₒ liftT j (parSubT θ sh a) zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (parSubT_extSubN_lift_c (env := env)).weak0 hj) hθ) hsh) ha
  onorm_c at s; exact s

set_option maxHeartbeats 4000000 in
private theorem parSubT_inst0_c :
    Thm env [] (∀ₒ b, ∀ₒ j, ∀ₒ a, ∀ₒ θ, ∀ₒ sh,
      parSubT (extSubN j θ) (add j sh) (instT b a j) =ₒ
      parSubT (extSubN j (S (pair (parSubT θ sh a) θ))) (add j sh) b) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c
  -- ctx: 0:sh, 1:θ, 2:a, 3:j, 4:ih, 5:b
  ohave hlt : (mod 7 (.bvar 5) <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype))
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 5))) (by otype) hlt fun t ht => ?_
  ointro_c htag; olift_c ih
  -- ctx: 0:htag, 1:sh, 2:θ, 3:a, 4:j, 5:ih, 6:b
  match t, ht with
  | 0, _ =>
    orw_ [expr_decomp_bvar (by otype) htag]
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (div 7 (.bvar 6))) (by otype : Tm env _ (.bvar 4)))
      (fun hlti => by
        onorm_c at hlti ⊢
        orw_ [instT_bvarE_lt (by otype) (by otype) (by otype) hlti,
          parSubT_bvar (by otype) (by otype) (by otype), parSubT_bvar (by otype) (by otype) (by otype),
          nthBvarT_extSubN_lt (by otype) (by otype) (by otype) (by otype) hlti,
          nthBvarT_extSubN_lt (by otype) (by otype) (by otype) (by otype) hlti])
      (fun hlei => by
        onorm_c at hlei ⊢
        refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (by otype) hlei)
          (fun heqi => by
            onorm_c at heqi ⊢
            orw_ [← heqi, instT_bvarE_eq (by otype) (by otype),
              parSubT_bvar (by otype) (by otype) (by otype),
              nthBvarT_extSubN_ge (by otype) (by otype) (by otype) (by otype) (le_refl (by otype)),
              sub_self (by otype), nthBvarT_zero_cons (by otype) (by otype) (by otype),
              parSubT_extSubN_lift (by otype) (by otype) (by otype) (by otype)])
          (fun hgti => by
            onorm_c at hgti ⊢
            ohave hle_sub : (.bvar 6 ≤ₒ sub (div 7 (.bvar 8)) (lit 1)) := by
              ohave hpos : (zero <ₒ div 7 (.bvar 8)) := lt_of_le_of_lt Obj.zeroTy (by otype) (by otype) (zero_le (by otype)) hgti
              ohave hS : (S (sub (div 7 (.bvar 8)) (lit 1)) =ₒ div 7 (.bvar 8)) := succ_sub_one_of_pos (by otype) hpos
              orw_ [← hS] at hgti
              exact le_of_succ_le_succ (by otype) (by otype) hgti
            ohave hle_i : (.bvar 6 ≤ₒ div 7 (.bvar 8)) :=
              le_trans (by otype) (by otype) (by otype) (le_succ (by otype)) hgti
            ohave hsub_eq : (sub (div 7 (.bvar 8)) (.bvar 6) =ₒ S (sub (sub (div 7 (.bvar 8)) (lit 1)) (.bvar 6))) := by
              ohave hpos : (zero <ₒ div 7 (.bvar 8)) := lt_of_le_of_lt Obj.zeroTy (by otype) (by otype) (zero_le (by otype)) hgti
              ohave hS : (S (sub (div 7 (.bvar 8)) (lit 1)) =ₒ div 7 (.bvar 8)) := succ_sub_one_of_pos (by otype) hpos
              ohave h1 : (sub (S (sub (div 7 (.bvar 8)) (lit 1))) (.bvar 6) =ₒ S (sub (sub (div 7 (.bvar 8)) (lit 1)) (.bvar 6))) :=
                sub_succ_left (by otype) (by otype) hle_sub
              orw_ [hS] at h1; exact h1
            orw_ [instT_bvarE_gt (by otype) (by otype) (by otype) hgti,
              parSubT_bvar (by otype) (by otype) (by otype), parSubT_bvar (by otype) (by otype) (by otype),
              nthBvarT_extSubN_ge (by otype) (by otype) (by otype) (by otype) hle_sub,
              nthBvarT_extSubN_ge (by otype) (by otype) (by otype) (by otype) hle_i,
              hsub_eq, nthBvarT_succ_cons (by otype) (by otype) (by otype) (by otype)]))
  | 1, _ =>
    orw_ [expr_decomp_sort (by otype) htag,
      instT_sortE (by otype) (by otype) (by otype),
      parSubT_sort (by otype) (by otype) (by otype), parSubT_sort (by otype) (by otype) (by otype)]
  | 2, _ =>
    orw_ [expr_decomp_const (by otype) htag,
      instT_constE (by otype) (by otype) (by otype) (by otype),
      parSubT_const (by otype) (by otype) (by otype) (by otype), parSubT_const (by otype) (by otype) (by otype) (by otype)]
  | 3, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have ihf := sind4 ih (by otype : Tm env _ (fst (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv)
        (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    have ihs := sind4 ih (by otype : Tm env _ (snd (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv)
        (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    onorm_c at ihf ihs
    ohave hia : (instT (appE (fst (div 7 (.bvar 6))) (snd (div 7 (.bvar 6)))) (.bvar 3) (.bvar 4) =ₒ
        appE (instT (fst (div 7 (.bvar 6))) (.bvar 3) (.bvar 4)) (instT (snd (div 7 (.bvar 6))) (.bvar 3) (.bvar 4))) := by
      unfold appE; exact instT_app (by otype) (by otype) (by otype) (by otype)
    orw_ [expr_decomp_app (by otype) htag,
      hia, parSubT_app (by otype) (by otype) (by otype) (by otype), parSubT_app (by otype) (by otype) (by otype) (by otype), ihf, ihs]
  | 4, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have ihf := sind4 ih (by otype : Tm env _ (fst (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv)
        (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    have ihs := sind4 ih (by otype : Tm env _ (snd (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv)
        (STy (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    onorm_c at ihf ihs
    ohave hil : (instT (lamE (fst (div 7 (.bvar 6))) (snd (div 7 (.bvar 6)))) (.bvar 3) (.bvar 4) =ₒ
        lamE (instT (fst (div 7 (.bvar 6))) (.bvar 3) (.bvar 4)) (instT (snd (div 7 (.bvar 6))) (.bvar 3) (S (.bvar 4)))) := by
      unfold lamE; exact instT_lam (by otype) (by otype) (by otype) (by otype)
    ohave he1 : (extSubT (extSubN (.bvar 4) (.bvar 2)) =ₒ extSubN (S (.bvar 4)) (.bvar 2)) :=
      Thm.symm (by otype) (by otype) (extSubN_succ (by otype) (by otype))
    ohave he2 : (extSubT (extSubN (.bvar 4) (S (pair (parSubT (.bvar 2) (.bvar 1) (.bvar 3)) (.bvar 2)))) =ₒ
        extSubN (S (.bvar 4)) (S (pair (parSubT (.bvar 2) (.bvar 1) (.bvar 3)) (.bvar 2)))) :=
      Thm.symm (by otype) (by otype) (extSubN_succ (by otype) (by otype))
    orw_ [expr_decomp_lam (by otype) htag,
      hil, parSubT_lam (by otype) (by otype) (by otype) (by otype), parSubT_lam (by otype) (by otype) (by otype) (by otype),
      he1, he2, ← succ_add (by otype) (by otype), ihf, ihs]
  | 5, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have ihf := sind4 ih (by otype : Tm env _ (fst (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv)
        (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    have ihs := sind4 ih (by otype : Tm env _ (snd (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv)
        (STy (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    onorm_c at ihf ihs
    ohave hip : (instT (piE (fst (div 7 (.bvar 6))) (snd (div 7 (.bvar 6)))) (.bvar 3) (.bvar 4) =ₒ
        piE (instT (fst (div 7 (.bvar 6))) (.bvar 3) (.bvar 4)) (instT (snd (div 7 (.bvar 6))) (.bvar 3) (S (.bvar 4)))) := by
      unfold piE; exact instT_forallE (by otype) (by otype) (by otype) (by otype)
    ohave he1 : (extSubT (extSubN (.bvar 4) (.bvar 2)) =ₒ extSubN (S (.bvar 4)) (.bvar 2)) :=
      Thm.symm (by otype) (by otype) (extSubN_succ (by otype) (by otype))
    ohave he2 : (extSubT (extSubN (.bvar 4) (S (pair (parSubT (.bvar 2) (.bvar 1) (.bvar 3)) (.bvar 2)))) =ₒ
        extSubN (S (.bvar 4)) (S (pair (parSubT (.bvar 2) (.bvar 1) (.bvar 3)) (.bvar 2)))) :=
      Thm.symm (by otype) (by otype) (extSubN_succ (by otype) (by otype))
    orw_ [expr_decomp_pi (by otype) htag,
      hip, parSubT_pi (by otype) (by otype) (by otype) (by otype), parSubT_pi (by otype) (by otype) (by otype) (by otype),
      he1, he2, ← succ_add (by otype) (by otype), ihf, ihs]
  | 6, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have ihss := sind4 ih (by otype : Tm env _ (snd (snd (div 7 (.bvar 6)))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (le_trans (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (Obj.snd_le (by otype))) hdiv)
        (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    onorm_c at ihss
    ohave hij : (instT (projE (fst (div 7 (.bvar 6))) (fst (snd (div 7 (.bvar 6)))) (snd (snd (div 7 (.bvar 6))))) (.bvar 3) (.bvar 4) =ₒ
        projE (fst (div 7 (.bvar 6))) (fst (snd (div 7 (.bvar 6)))) (instT (snd (snd (div 7 (.bvar 6)))) (.bvar 3) (.bvar 4))) := by
      unfold projE; exact instT_proj (by otype) (by otype) (by otype) (by otype) (by otype)
    orw_ [expr_decomp_proj (by otype) htag,
      hij, parSubT_proj (by otype) (by otype) (by otype) (by otype) (by otype),
      parSubT_proj (by otype) (by otype) (by otype) (by otype) (by otype), ihss]

theorem parSubT_inst0 {j a θ sh b : VExpr}
    (hj : Tm env Γ j) (ha : Tm env Γ a) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hb : Tm env Γ b) :
    Thm env Γ (parSubT (extSubN j θ) (add j sh) (instT b a j) =ₒ
      parSubT (extSubN j (S (pair (parSubT θ sh a) θ))) (add j sh) b) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (parSubT_inst0_c (env := env)).weak0 hb) hj) ha) hθ) hsh
  onorm_c at s; exact s

theorem parSubT_inst0_zero {a θ sh b : VExpr}
    (ha : Tm env Γ a) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hb : Tm env Γ b) :
    Thm env Γ (parSubT θ sh (instT b a zero) =ₒ parSubT (S (pair (parSubT θ sh a) θ)) sh b) := by
  have h := parSubT_inst0 Obj.zeroTy ha hθ hsh hb
  orw_ [extSubN_zero hθ, extSubN_zero (by otype), zero_add hsh] at h; exact h

set_option maxHeartbeats 4000000 in
private theorem instT0_parSubT_ext_c :
    Thm env [] (∀ₒ b, ∀ₒ j, ∀ₒ a', ∀ₒ θ, ∀ₒ sh,
      instT (parSubT (extSubN j (extSubT θ)) (add j (S sh)) b) a' j =ₒ
      parSubT (extSubN j (S (pair a' θ))) (add j sh) b) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c
  -- ctx: 0:sh, 1:θ, 2:a', 3:j, 4:ih, 5:b
  ohave hlt : (mod 7 (.bvar 5) <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype))
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 5))) (by otype) hlt fun t ht => ?_
  ointro_c htag; olift_c ih
  -- ctx: 0:htag, 1:sh, 2:θ, 3:a', 4:j, 5:ih, 6:b
  match t, ht with
  | 0, _ =>
    orw_ [expr_decomp_bvar (by otype) htag,
      parSubT_bvar (by otype) (by otype) (by otype), parSubT_bvar (by otype) (by otype) (by otype)]
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (div 7 (.bvar 6))) (by otype : Tm env _ (.bvar 4)))
      (fun hlti => by
        onorm_c at hlti ⊢
        orw_ [nthBvarT_extSubN_lt (by otype) (by otype) (by otype) (by otype) hlti,
          nthBvarT_extSubN_lt (by otype) (by otype) (by otype) (by otype) hlti,
          instT_bvarE_lt (by otype) (by otype) (by otype) hlti])
      (fun hlei => by
        onorm_c at hlei ⊢
        refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (by otype) hlei)
          (fun heqi => by
            onorm_c at heqi ⊢
            orw_ [← heqi,
              nthBvarT_extSubN_ge (by otype) (by otype) (by otype) (by otype) (le_refl (by otype)),
              nthBvarT_extSubN_ge (by otype) (by otype) (by otype) (by otype) (le_refl (by otype)),
              sub_self (by otype), nthBvarT_extSubT_zero (by otype) (by otype),
              nthBvarT_zero_cons (by otype) (by otype) (by otype),
              liftT_bvarE_ge (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (by otype),
              instT_bvarE_eq (by otype) (by otype)])
          (fun hgti => by
            onorm_c at hgti ⊢
            ohave hle_sub : (.bvar 6 ≤ₒ sub (div 7 (.bvar 8)) (lit 1)) := by
              ohave hpos : (zero <ₒ div 7 (.bvar 8)) := lt_of_le_of_lt Obj.zeroTy (by otype) (by otype) (zero_le (by otype)) hgti
              ohave hS : (S (sub (div 7 (.bvar 8)) (lit 1)) =ₒ div 7 (.bvar 8)) := succ_sub_one_of_pos (by otype) hpos
              orw_ [← hS] at hgti
              exact le_of_succ_le_succ (by otype) (by otype) hgti
            ohave hle_i : (.bvar 6 ≤ₒ div 7 (.bvar 8)) :=
              le_trans (by otype) (by otype) (by otype) (le_succ (by otype)) hgti
            ohave hsub_eq : (sub (div 7 (.bvar 8)) (.bvar 6) =ₒ S (sub (sub (div 7 (.bvar 8)) (lit 1)) (.bvar 6))) := by
              ohave hpos : (zero <ₒ div 7 (.bvar 8)) := lt_of_le_of_lt Obj.zeroTy (by otype) (by otype) (zero_le (by otype)) hgti
              ohave hS : (S (sub (div 7 (.bvar 8)) (lit 1)) =ₒ div 7 (.bvar 8)) := succ_sub_one_of_pos (by otype) hpos
              ohave h1 : (sub (S (sub (div 7 (.bvar 8)) (lit 1))) (.bvar 6) =ₒ S (sub (sub (div 7 (.bvar 8)) (lit 1)) (.bvar 6))) :=
                sub_succ_left (by otype) (by otype) hle_sub
              orw_ [hS] at h1; exact h1
            orw_ [nthBvarT_extSubN_ge (by otype) (by otype) (by otype) (by otype) hle_i,
              nthBvarT_extSubN_ge (by otype) (by otype) (by otype) (by otype) hle_i,
              hsub_eq, nthBvarT_extSubT_succ (by otype) (by otype) (by otype),
              nthBvarT_succ_cons (by otype) (by otype) (by otype) (by otype),
              liftT_j_lift1_zero (by otype) (by otype), instT_liftT_self (by otype) (by otype) (by otype)]))
  | 1, _ =>
    orw_ [expr_decomp_sort (by otype) htag,
      parSubT_sort (by otype) (by otype) (by otype), parSubT_sort (by otype) (by otype) (by otype),
      instT_sortE (by otype) (by otype) (by otype)]
  | 2, _ =>
    orw_ [expr_decomp_const (by otype) htag,
      parSubT_const (by otype) (by otype) (by otype) (by otype), parSubT_const (by otype) (by otype) (by otype) (by otype),
      instT_constE (by otype) (by otype) (by otype) (by otype)]
  | 3, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have ihf := sind4 ih (by otype : Tm env _ (fst (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv)
        (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    have ihs := sind4 ih (by otype : Tm env _ (snd (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv)
        (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    onorm_c at ihf ihs
    orw_ [expr_decomp_app (by otype) htag,
      parSubT_app (by otype) (by otype) (by otype) (by otype), parSubT_app (by otype) (by otype) (by otype) (by otype),
      instT_appE' (by otype) (by otype) (by otype) (by otype), ihf, ihs]
  | 4, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have ihf := sind4 ih (by otype : Tm env _ (fst (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv)
        (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    have ihs := sind4 ih (by otype : Tm env _ (snd (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv)
        (STy (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    onorm_c at ihf ihs
    orw_ [expr_decomp_lam (by otype) htag,
      parSubT_lam (by otype) (by otype) (by otype) (by otype), parSubT_lam (by otype) (by otype) (by otype) (by otype),
      instT_lamE' (by otype) (by otype) (by otype) (by otype), ← extSubN_succ (by otype) (by otype), ← extSubN_succ (by otype) (by otype),
      ← succ_add (by otype) (by otype), ← succ_add (by otype) (by otype), ihf, ihs]
  | 5, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have ihf := sind4 ih (by otype : Tm env _ (fst (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv)
        (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    have ihs := sind4 ih (by otype : Tm env _ (snd (div 7 (.bvar 6))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv)
        (STy (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    onorm_c at ihf ihs
    orw_ [expr_decomp_pi (by otype) htag,
      parSubT_pi (by otype) (by otype) (by otype) (by otype), parSubT_pi (by otype) (by otype) (by otype) (by otype),
      instT_piE' (by otype) (by otype) (by otype) (by otype), ← extSubN_succ (by otype) (by otype), ← extSubN_succ (by otype) (by otype),
      ← succ_add (by otype) (by otype), ← succ_add (by otype) (by otype), ihf, ihs]
  | 6, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have ihss := sind4 ih (by otype : Tm env _ (snd (snd (div 7 (.bvar 6)))))
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (le_trans (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (Obj.snd_le (by otype))) hdiv)
        (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
    onorm_c at ihss
    orw_ [expr_decomp_proj (by otype) htag,
      parSubT_proj (by otype) (by otype) (by otype) (by otype) (by otype),
      parSubT_proj (by otype) (by otype) (by otype) (by otype) (by otype), instT_projE' (by otype) (by otype) (by otype) (by otype) (by otype), ihss]

theorem instT0_parSubT_ext {j a' θ sh b : VExpr}
    (hj : Tm env Γ j) (ha' : Tm env Γ a') (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hb : Tm env Γ b) :
    Thm env Γ (instT (parSubT (extSubN j (extSubT θ)) (add j (S sh)) b) a' j =ₒ
      parSubT (extSubN j (S (pair a' θ))) (add j sh) b) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (instT0_parSubT_ext_c (env := env)).weak0 hb) hj) ha') hθ) hsh
  onorm_c at s; exact s

theorem instT0_parSubT_ext_zero {a' θ sh b : VExpr}
    (ha' : Tm env Γ a') (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hb : Tm env Γ b) :
    Thm env Γ (instT (parSubT (extSubT θ) (S sh) b) a' zero =ₒ parSubT (S (pair a' θ)) sh b) := by
  have h := instT0_parSubT_ext Obj.zeroTy ha' hθ hsh hb
  orw_ [extSubN_zero (by otype), extSubN_zero (by otype), zero_add (STy hsh), zero_add hsh] at h; exact h

end ParSubLaws

/-! ### Part 4: Preservation of `flevelT`, `isLargeT`, `NoLargeSortT`, `isLargeFamT`, `okTyT`, `HygieneT` under `parSubT` -/

section ParSubPreservation
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 2400000

private theorem flevelT_extSubT {θ sh γ1 γ2 L : VExpr}
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hγ1 : Tm env Γ γ1) (hγ2 : Tm env Γ γ2) (hL : Tm env Γ L)
    (hvar : Thm env Γ (∀ₒ i, flevelT (nthBvarT i θ.lift sh.lift) γ2.lift =ₒ nthLvlT i γ1.lift)) :
    Thm env Γ (∀ₒ i, flevelT (nthBvarT i (extSubT θ).lift (S sh).lift) (S (pair L γ2)).lift =ₒ nthLvlT i (S (pair L γ1)).lift) := by
  ointro_c; olift_c hvar
  refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
  · ointro_c hi0
    ohave hfb : (flevelT (bvarE zero) (S (pair L.lift.lift γ2.lift.lift)) =ₒ nthLvlT zero (S (pair L.lift.lift γ2.lift.lift))) := by
      unfold bvarE; exact flevelT_bvar Obj.zeroTy (by otype)
    orw_ [hi0, nthBvarT_extSubT_zero (by otype) (by otype), hfb, nthLvlT_zero_cons (by otype) (by otype), nthLvlT_zero_cons (by otype) (by otype)]
  · ointro_c; ointro_c hiS
    olift_c hvar
    have s := Thm.allE hvar (by otype : Tm env _ (.bvar 1)); onorm_c at s
    ohave hfl1 : (flevelT (liftT (lit 1) (nthBvarT (.bvar 1) θ.lift.lift.lift sh.lift.lift.lift) zero) (S (pair L.lift.lift.lift γ2.lift.lift.lift)) =ₒ
        flevelT (nthBvarT (.bvar 1) θ.lift.lift.lift sh.lift.lift.lift) γ2.lift.lift.lift) := by
      ohave h : (flevelT (liftT (lit 1) (nthBvarT (.bvar 1) θ.lift.lift.lift sh.lift.lift.lift) zero) (insLvlT L.lift.lift.lift zero γ2.lift.lift.lift) =ₒ
          flevelT (nthBvarT (.bvar 1) θ.lift.lift.lift sh.lift.lift.lift) γ2.lift.lift.lift) :=
        flevelT_lift1_at (by otype) (by otype) Obj.zeroTy (by otype)
      orw_ [insLvlT_zero (by otype) (by otype)] at h; exact h
    orw_ [hiS, nthBvarT_extSubT_succ (by otype) (by otype) (by otype), hfl1, s, nthLvlT_succ_cons (by otype) (by otype) (by otype)]

set_option maxHeartbeats 4000000 in
private theorem flevelT_parSubT_c :
    Thm env [] (∀ₒ e, ∀ₒ θ, ∀ₒ sh, ∀ₒ γ1, ∀ₒ γ2,
      (∀ₒ i, flevelT (nthBvarT i θ sh) γ2 =ₒ nthLvlT i γ1) →ₒ
      flevelT (parSubT θ sh e) γ2 =ₒ flevelT e γ1) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hvar
  -- ctx: 0:hvar, 1:γ2, 2:γ1, 3:sh, 4:θ, 5:ih, 6:e
  ohave hlt : (mod 7 (.bvar 6) <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype))
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 6))) (by otype) hlt fun t ht => ?_
  ointro_c htag; olift_c ih; olift_c hvar
  -- ctx: 0:htag, 1:hvar, 2:γ2, 3:γ1, 4:sh, 5:θ, 6:ih, 7:e
  match t, ht with
  | 0, _ =>
    have s := Thm.allE hvar (by otype : Tm env _ (div 7 (.bvar 7))); onorm_c at s
    ohave hfb : (flevelT (bvarE (div 7 (.bvar 7))) (.bvar 3) =ₒ nthLvlT (div 7 (.bvar 7)) (.bvar 3)) := by
      unfold bvarE; exact flevelT_bvar (by otype) (by otype)
    orw_ [expr_decomp_bvar (by otype) htag,
      parSubT_bvar (by otype) (by otype) (by otype), hfb, s]
  | 1, _ =>
    orw_ [expr_decomp_sort (by otype) htag,
      parSubT_sort (by otype) (by otype) (by otype),
      flevelT_sortE (by otype) (by otype), flevelT_sortE (by otype) (by otype)]
  | 2, _ =>
    orw_ [expr_decomp_const (by otype) htag,
      parSubT_const (by otype) (by otype) (by otype) (by otype),
      flevelT_constE (by otype) (by otype) (by otype), flevelT_constE (by otype) (by otype) (by otype)]
  | 3, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 7)) htag
    have ihf_0 := sind4 ih (by otype : Tm env _ (fst (div 7 (.bvar 7)))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv) (by otype : Tm env _ (.bvar 5)) (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)); onorm_c at ihf_0

    have ihf := ihf_0.mp hvar
    orw_ [expr_decomp_app (by otype) htag,
      parSubT_app (by otype) (by otype) (by otype) (by otype),
      flevelT_appE (by otype) (by otype) (by otype),
      flevelT_appE (by otype) (by otype) (by otype),
      ihf]
  | 4, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 7)) htag
    have ihD_0 := sind4 ih (by otype : Tm env _ (fst (div 7 (.bvar 7)))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv) (by otype : Tm env _ (.bvar 5)) (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)); onorm_c at ihD_0

    have ihD := ihD_0.mp hvar
    let L := sub (flevelT (fst (div 7 (.bvar 7))) (.bvar 3)) (lit 1)
    have hvar' := flevelT_extSubT (by otype : Tm env _ (.bvar 5)) (by otype : Tm env _ (.bvar 4))
      (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ L) (hvar.cast (by simp only [VExpr_lift_nr, obj_simp]))
    onorm_c at hvar'
    have ihB_0 := sind4 ih (by otype : Tm env _ (snd (div 7 (.bvar 7)))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv) (by otype : Tm env _ (extSubT (.bvar 5))) (STy (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (S (pair L (.bvar 3)))) (by otype : Tm env _ (S (pair L (.bvar 2)))); onorm_c at ihB_0

    have ihB := ihB_0.mp hvar'
    orw_ [expr_decomp_lam (by otype) htag,
      parSubT_lam (by otype) (by otype) (by otype) (by otype),
      flevelT_lamE (by otype) (by otype) (by otype),
      flevelT_lamE (by otype) (by otype) (by otype),
      ihD, ihB]
  | 5, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 7)) htag
    have ihD_0 := sind4 ih (by otype : Tm env _ (fst (div 7 (.bvar 7)))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv) (by otype : Tm env _ (.bvar 5)) (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)); onorm_c at ihD_0

    have ihD := ihD_0.mp hvar
    let L := sub (flevelT (fst (div 7 (.bvar 7))) (.bvar 3)) (lit 1)
    have hvar' := flevelT_extSubT (by otype : Tm env _ (.bvar 5)) (by otype : Tm env _ (.bvar 4))
      (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ L) (hvar.cast (by simp only [VExpr_lift_nr, obj_simp]))
    onorm_c at hvar'
    have ihB_0 := sind4 ih (by otype : Tm env _ (snd (div 7 (.bvar 7)))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv) (by otype : Tm env _ (extSubT (.bvar 5))) (STy (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (S (pair L (.bvar 3)))) (by otype : Tm env _ (S (pair L (.bvar 2)))); onorm_c at ihB_0

    have ihB := ihB_0.mp hvar'
    orw_ [expr_decomp_pi (by otype) htag,
      parSubT_pi (by otype) (by otype) (by otype) (by otype),
      flevelT_piE (by otype) (by otype) (by otype),
      flevelT_piE (by otype) (by otype) (by otype),
      ihD, ihB]
  | 6, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 7)) htag
    have ihss_0 := sind4 ih (by otype : Tm env _ (snd (snd (div 7 (.bvar 7))))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (le_trans (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (Obj.snd_le (by otype))) hdiv) (by otype : Tm env _ (.bvar 5)) (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)); onorm_c at ihss_0

    have ihss := ihss_0.mp hvar
    orw_ [expr_decomp_proj (by otype) htag,
      parSubT_proj (by otype) (by otype) (by otype) (by otype) (by otype),
      flevelT_projE (by otype) (by otype) (by otype) (by otype),
      flevelT_projE (by otype) (by otype) (by otype) (by otype),
      ihss]

theorem flevelT_parSubT {θ sh e γ1 γ2 : VExpr}
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (he : Tm env Γ e) (hγ1 : Tm env Γ γ1) (hγ2 : Tm env Γ γ2)
    (hvar : Thm env Γ (∀ₒ i, flevelT (nthBvarT i θ.lift sh.lift) γ2.lift =ₒ nthLvlT i γ1.lift)) :
    Thm env Γ (flevelT (parSubT θ sh e) γ2 =ₒ flevelT e γ1) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (flevelT_parSubT_c (env := env)).weak0 he) hθ) hsh) hγ1) hγ2
  onorm_c at s; exact s.mp hvar

private theorem isLargeT_parSubT_c :
    Thm env [] (∀ₒ e, ∀ₒ θ, ∀ₒ sh, ∀ₒ γ1, ∀ₒ γ2,
      (∀ₒ i, flevelT (nthBvarT i θ sh) γ2 =ₒ nthLvlT i γ1) →ₒ
      (∀ₒ i, NoLargeSortT (nthBvarT i θ sh) =ₒ zero) →ₒ
      isLargeT (parSubT θ sh e) γ2 =ₒ isLargeT e γ1) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hfv; ointro_c hnsv
  -- ctx: 0:hnsv, 1:hfv, 2:γ2, 3:γ1, 4:sh, 5:θ, 6:ih, 7:e
  ohave hlt : (mod 7 (.bvar 7) <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype))
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 7))) (by otype) hlt fun t ht => ?_
  ointro_c htag; olift_c ih; olift_c hfv; olift_c hnsv
  -- ctx: 0:htag, 1:hnsv, 2:hfv, 3:γ2, 4:γ1, 5:sh, 6:θ, 7:ih, 8:e
  match t, ht with
  | 0, _ =>
    have s := Thm.allE hnsv (by otype : Tm env _ (div 7 (.bvar 8))); onorm_c at s
    have h0 := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env _ (.bvar 3)) s
    orw_ [expr_decomp_bvar (by otype) htag,
      parSubT_bvar (by otype) (by otype) (by otype), h0]
    exact Thm.symm (by otype) Obj.zeroTy (isLargeT_bvar (by otype) (by otype))
  | 1, _ =>
    orw_ [expr_decomp_sort (by otype) htag,
      parSubT_sort (by otype) (by otype) (by otype),
      isLargeT_sort (by otype) (by otype), isLargeT_sort (by otype) (by otype)]
  | 2, _ =>
    orw_ [expr_decomp_const (by otype) htag,
      parSubT_const (by otype) (by otype) (by otype) (by otype),
      isLargeT_const (by otype) (by otype) (by otype),
      isLargeT_const (by otype) (by otype) (by otype)]
  | 3, _ =>
    orw_ [expr_decomp_app (by otype) htag,
      parSubT_app (by otype) (by otype) (by otype) (by otype),
      isLargeT_app (by otype) (by otype) (by otype),
      isLargeT_app (by otype) (by otype) (by otype)]
  | 4, _ =>
    orw_ [expr_decomp_lam (by otype) htag,
      parSubT_lam (by otype) (by otype) (by otype) (by otype),
      isLargeT_lam (by otype) (by otype) (by otype),
      isLargeT_lam (by otype) (by otype) (by otype)]
  | 5, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 8)) htag
    have hflD := flevelT_parSubT (by otype : Tm env _ (.bvar 6)) (by otype : Tm env _ (.bvar 5))
      (by otype : Tm env _ (fst (div 7 (.bvar 8)))) (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3))
      (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))
    let L := sub (flevelT (fst (div 7 (.bvar 8))) (.bvar 4)) (lit 1)
    have hfv' := flevelT_extSubT (by otype : Tm env _ (.bvar 6)) (by otype : Tm env _ (.bvar 5))
      (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ L)
      (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))
    onorm_c at hfv'
    ohave hnsv' : (∀ₒ i, NoLargeSortT (nthBvarT i (extSubT (.bvar 6)).lift (S (.bvar 5)).lift) =ₒ zero) := by
      ointro_c; olift_c hnsv
      refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
      · ointro_c hi0
        orw_ [hi0, nthBvarT_extSubT_zero (by otype) (by otype)]
        unfold bvarE; exact NoLargeSortT_bvar Obj.zeroTy
      · ointro_c; ointro_c hiS
        olift_c hnsv
        have s := Thm.allE hnsv (by otype : Tm env _ (.bvar 1)); onorm_c at s
        orw_ [hiS, nthBvarT_extSubT_succ (by otype) (by otype) (by otype), NoLargeSortT_liftT (litTy 1) (by otype) Obj.zeroTy, s]
    onorm_c at hnsv'
    have hflB := flevelT_parSubT (by otype : Tm env _ (extSubT (.bvar 6))) (STy (by otype : Tm env _ (.bvar 5)))
      (by otype : Tm env _ (snd (div 7 (.bvar 8)))) (by otype : Tm env _ (S (pair L (.bvar 4)))) (by otype : Tm env _ (S (pair L (.bvar 3))))
      (hfv'.cast (by simp only [VExpr_lift_nr, obj_simp]))
    have ihD_0 := sind4 ih (by otype : Tm env _ (fst (div 7 (.bvar 8)))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv) (by otype : Tm env _ (.bvar 6)) (by otype : Tm env _ (.bvar 5)) (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)); onorm_c at ihD_0
    have ihD := (ihD_0.mp hfv).mp hnsv
    have ihB_0 := sind4 ih (by otype : Tm env _ (snd (div 7 (.bvar 8)))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv) (by otype : Tm env _ (extSubT (.bvar 6))) (STy (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (S (pair L (.bvar 4)))) (by otype : Tm env _ (S (pair L (.bvar 3)))); onorm_c at ihB_0
    have ihB := (ihB_0.mp hfv').mp hnsv'
    orw_ [expr_decomp_pi (by otype) htag,
      parSubT_pi (by otype) (by otype) (by otype) (by otype),
      isLargeT_pi (by otype) (by otype) (by otype),
      isLargeT_pi (by otype) (by otype) (by otype),
      hflD, hflB, ihD, ihB]
  | 6, _ =>
    orw_ [expr_decomp_proj (by otype) htag,
      parSubT_proj (by otype) (by otype) (by otype) (by otype) (by otype),
      isLargeT_proj (by otype) (by otype) (by otype) (by otype),
      isLargeT_proj (by otype) (by otype) (by otype) (by otype)]

theorem isLargeT_parSubT {θ sh e γ1 γ2 : VExpr}
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (he : Tm env Γ e) (hγ1 : Tm env Γ γ1) (hγ2 : Tm env Γ γ2)
    (hfv : Thm env Γ (∀ₒ i, flevelT (nthBvarT i θ.lift sh.lift) γ2.lift =ₒ nthLvlT i γ1.lift))
    (hnsv : Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero)) :
    Thm env Γ (isLargeT (parSubT θ sh e) γ2 =ₒ isLargeT e γ1) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_parSubT_c (env := env)).weak0 he) hθ) hsh) hγ1) hγ2
  onorm_c at s; exact (s.mp hfv).mp hnsv

private theorem NoLargeSortT_extSubT {θ sh : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh)
    (hvar : Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero)) :
    Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i (extSubT θ).lift (S sh).lift) =ₒ zero) := by
  ointro_c; olift_c hvar
  refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
  · ointro_c hi0
    orw_ [hi0, nthBvarT_extSubT_zero (by otype) (by otype)]
    unfold bvarE; exact NoLargeSortT_bvar Obj.zeroTy
  · ointro_c; ointro_c hiS
    olift_c hvar
    have s := Thm.allE hvar (by otype : Tm env _ (.bvar 1)); onorm_c at s
    orw_ [hiS, nthBvarT_extSubT_succ (by otype) (by otype) (by otype),
      NoLargeSortT_liftT (litTy 1) (by otype) Obj.zeroTy, s]

private theorem NoLargeSortT_parSubT_c :
    Thm env [] (∀ₒ e, ∀ₒ θ, ∀ₒ sh,
      NoLargeSortT e =ₒ zero →ₒ
      (∀ₒ i, NoLargeSortT (nthBvarT i θ sh) =ₒ zero) →ₒ
      NoLargeSortT (parSubT θ sh e) =ₒ zero) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c hns; ointro_c hvar
  -- ctx: 0:hvar, 1:hns, 2:sh, 3:θ, 4:ih, 5:e
  ohave hlt : (mod 7 (.bvar 5) <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype))
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 5))) (by otype) hlt fun t ht => ?_
  ointro_c htag; olift_c ih; olift_c hns; olift_c hvar
  -- ctx: 0:htag, 1:hvar, 2:hns, 3:sh, 4:θ, 5:ih, 6:e
  match t, ht with
  | 0, _ =>
    have s := Thm.allE hvar (by otype : Tm env _ (div 7 (.bvar 6))); onorm_c at s
    orw_ [expr_decomp_bvar (by otype) htag,
      parSubT_bvar (by otype) (by otype) (by otype), s]
  | 1, _ =>
    have heq := expr_decomp_sort (by otype : Tm env _ (.bvar 6)) htag
    orw_ [heq, parSubT_sort (by otype) (by otype) (by otype), ← heq]; exact hns
  | 2, _ =>
    orw_ [expr_decomp_const (by otype) htag,
      parSubT_const (by otype) (by otype) (by otype) (by otype)]
    unfold constE; exact NoLargeSortT_const (by otype) (by otype)
  | 3, _ =>
    orw_ [expr_decomp_app (by otype) htag,
      parSubT_app (by otype) (by otype) (by otype) (by otype)]
    unfold appE; exact NoLargeSortT_app (by otype) (by otype)
  | 4, _ =>
    orw_ [expr_decomp_lam (by otype) htag,
      parSubT_lam (by otype) (by otype) (by otype) (by otype)]
    unfold lamE; exact NoLargeSortT_lam (by otype) (by otype)
  | 5, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have heq := expr_decomp_pi (by otype : Tm env _ (.bvar 6)) htag
    orw_ [heq, NoLargeSortT_pi (by otype) (by otype)] at hns
    obtain ⟨hnsD, hnsB⟩ := add_eq_zero_both (by otype) (by otype) hns
    have ihD_0 := sind2 ih (by otype : Tm env _ (fst (div 7 (.bvar 6)))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv) (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)); onorm_c at ihD_0
    have ihD := (ihD_0.mp hnsD).mp hvar
    have hvar' := NoLargeSortT_extSubT (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (hvar.cast (by simp only [VExpr_lift_nr, obj_simp]))
    onorm_c at hvar'
    have ihB_0 := sind2 ih (by otype : Tm env _ (snd (div 7 (.bvar 6)))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv) (by otype : Tm env _ (extSubT (.bvar 4))) (STy (by otype : Tm env _ (.bvar 3))); onorm_c at ihB_0
    have ihB := (ihB_0.mp hnsB).mp hvar'
    orw_ [expr_decomp_pi (by otype) htag,
      parSubT_pi (by otype) (by otype) (by otype) (by otype),
      NoLargeSortT_pi (by otype) (by otype), ihD, ihB, add_zero Obj.zeroTy]
  | 6, _ =>
    orw_ [expr_decomp_proj (by otype) htag,
      parSubT_proj (by otype) (by otype) (by otype) (by otype) (by otype)]
    unfold projE; exact NoLargeSortT_proj (by otype) (by otype) (by otype)

theorem NoLargeSortT_parSubT {θ sh e : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (he : Tm env Γ e)
    (hns : Thm env Γ (NoLargeSortT e =ₒ zero))
    (hvar : Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero)) :
    Thm env Γ (NoLargeSortT (parSubT θ sh e) =ₒ zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (NoLargeSortT_parSubT_c (env := env)).weak0 he) hθ) hsh
  onorm_c at s; exact (s.mp hns).mp hvar

private theorem isLargeFamT_parSubT_c :
    Thm env [] (∀ₒ e, ∀ₒ θ, ∀ₒ sh,
      isLargeFamT e =ₒ zero →ₒ
      (∀ₒ i, NoLargeSortT (nthBvarT i θ sh) =ₒ zero) →ₒ
      isLargeFamT (parSubT θ sh e) =ₒ zero) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c hlf; ointro_c hvar
  ohave hlt : (mod 7 (.bvar 5) <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype))
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 5))) (by otype) hlt fun t ht => ?_
  ointro_c htag; olift_c ih; olift_c hlf; olift_c hvar
  match t, ht with
  | 0, _ =>
    have heq := expr_decomp_bvar (by otype : Tm env _ (.bvar 6)) htag
    orw_ [heq, bvarE_eq_mul7 (by otype), isLargeFamT_bvar_mul (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 1, _ =>
    have heq := expr_decomp_sort (by otype : Tm env _ (.bvar 6)) htag
    orw_ [heq, parSubT_sort (by otype) (by otype) (by otype), ← heq]
    exact hlf
  | 2, _ =>
    have heq := expr_decomp_const (by otype : Tm env _ (.bvar 6)) htag
    orw_ [heq] at hlf; unfold constE at hlf; orw_ [isLargeFamT_const_p (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 3, _ =>
    have heq := expr_decomp_app (by otype : Tm env _ (.bvar 6)) htag
    orw_ [heq, isLargeFamT_app (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 4, _ =>
    have heq := expr_decomp_lam (by otype : Tm env _ (.bvar 6)) htag
    orw_ [heq, isLargeFamT_lam (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 5, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have heq := expr_decomp_pi (by otype : Tm env _ (.bvar 6)) htag
    orw_ [heq, isLargeFamT_pi (by otype) (by otype)] at hlf
    obtain ⟨hnsD, hlfB⟩ := add_eq_zero_both (by otype) (by otype) hlf
    have hnsD' := NoLargeSortT_parSubT (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype) hnsD (hvar.cast (by simp only [VExpr_lift_nr, obj_simp]))
    have hvar' := NoLargeSortT_extSubT (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (hvar.cast (by simp only [VExpr_lift_nr, obj_simp]))
    onorm_c at hvar'
    have ihB_0 := sind2 ih (by otype : Tm env _ (snd (div 7 (.bvar 6)))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv) (by otype : Tm env _ (extSubT (.bvar 4))) (STy (by otype : Tm env _ (.bvar 3))); onorm_c at ihB_0
    have ihB := (ihB_0.mp hlfB).mp hvar'
    orw_ [heq, parSubT_pi (by otype) (by otype) (by otype) (by otype),
      isLargeFamT_pi (by otype) (by otype), hnsD', ihB, add_zero Obj.zeroTy]
  | 6, _ =>
    have heq := expr_decomp_proj (by otype : Tm env _ (.bvar 6)) htag
    orw_ [heq, isLargeFamT_proj (by otype) (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)

theorem isLargeFamT_parSubT {θ sh e : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (he : Tm env Γ e)
    (hlf : Thm env Γ (isLargeFamT e =ₒ zero))
    (hvar : Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero)) :
    Thm env Γ (isLargeFamT (parSubT θ sh e) =ₒ zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (isLargeFamT_parSubT_c (env := env)).weak0 he) hθ) hsh
  onorm_c at s; exact (s.mp hlf).mp hvar

private theorem okTyT_parSubT_c :
    Thm env [] (∀ₒ e, ∀ₒ θ, ∀ₒ sh,
      okTyT e =ₒ zero →ₒ
      (∀ₒ i, NoLargeSortT (nthBvarT i θ sh) =ₒ zero) →ₒ
      okTyT (parSubT θ sh e) =ₒ zero) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c hok; ointro_c hvar
  ohave hlt : (mod 7 (.bvar 5) <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype))
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 5))) (by otype) hlt fun t ht => ?_
  ointro_c htag; olift_c ih; olift_c hok; olift_c hvar
  match t, ht with
  | 0, _ =>
    have s := Thm.allE hvar (by otype : Tm env _ (div 7 (.bvar 6))); onorm_c at s
    orw_ [expr_decomp_bvar (by otype) htag,
      parSubT_bvar (by otype) (by otype) (by otype)]
    exact okTyT_of_NoLargeSortT (by otype) s
  | 1, _ =>
    have heq := expr_decomp_sort (by otype : Tm env _ (.bvar 6)) htag
    orw_ [heq, parSubT_sort (by otype) (by otype) (by otype), ← heq]
    exact hok
  | 2, _ =>
    orw_ [expr_decomp_const (by otype) htag,
      parSubT_const (by otype) (by otype) (by otype) (by otype)]
    unfold constE; exact okTyT_const (by otype) (by otype)
  | 3, _ =>
    orw_ [expr_decomp_app (by otype) htag,
      parSubT_app (by otype) (by otype) (by otype) (by otype)]
    unfold appE; exact okTyT_app (by otype) (by otype)
  | 4, _ =>
    orw_ [expr_decomp_lam (by otype) htag,
      parSubT_lam (by otype) (by otype) (by otype) (by otype)]
    unfold lamE; exact okTyT_lam (by otype) (by otype)
  | 5, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have heq := expr_decomp_pi (by otype : Tm env _ (.bvar 6)) htag
    orw_ [heq, okTyT_pi (by otype) (by otype)] at hok
    have hvar' := NoLargeSortT_extSubT (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (hvar.cast (by simp only [VExpr_lift_nr, obj_simp]))
    onorm_c at hvar'
    refine Thm.disjEH (by otype) (by otype) (by otype) (mul_eq_zero_cases (by otype) (by otype) hok)
      (fun h1 => by
        onorm_c at h1 ⊢
        olift_c ih; olift_c hvar; olift_c hvar'; olift_c hdiv; olift_c heq
        obtain ⟨hnsD, hokB⟩ := add_eq_zero_both (by otype) (by otype) h1
        have hnsD' := NoLargeSortT_parSubT (by otype : Tm env _ (.bvar 5)) (by otype : Tm env _ (.bvar 4)) (by otype) hnsD (hvar.cast (by simp only [VExpr_lift_nr, obj_simp]))
        have ihB_0 := sind2 ih (by otype : Tm env _ (snd (div 7 (.bvar 7)))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv) (by otype : Tm env _ (extSubT (.bvar 5))) (STy (by otype : Tm env _ (.bvar 4))); onorm_c at ihB_0
        have ihB := (ihB_0.mp hokB).mp hvar'
        orw_ [heq, parSubT_pi (by otype) (by otype) (by otype) (by otype),
          okTyT_pi (by otype) (by otype), hnsD', ihB, add_zero Obj.zeroTy, zero_mul (by otype)])
      (fun h2 => by
        onorm_c at h2 ⊢
        olift_c hvar; olift_c hvar'; olift_c heq
        obtain ⟨hlfD, hnsB⟩ := add_eq_zero_both (by otype) (by otype) h2
        have hlfD' := isLargeFamT_parSubT (by otype : Tm env _ (.bvar 5)) (by otype : Tm env _ (.bvar 4)) (by otype) hlfD (hvar.cast (by simp only [VExpr_lift_nr, obj_simp]))
        have hnsB' := NoLargeSortT_parSubT (by otype : Tm env _ (extSubT (.bvar 5))) (STy (by otype : Tm env _ (.bvar 4))) (by otype) hnsB (hvar'.cast (by simp only [VExpr_lift_nr, obj_simp]))
        orw_ [heq, parSubT_pi (by otype) (by otype) (by otype) (by otype),
          okTyT_pi (by otype) (by otype), hlfD', hnsB', add_zero Obj.zeroTy, mul_zero (by otype)])
  | 6, _ =>
    orw_ [expr_decomp_proj (by otype) htag,
      parSubT_proj (by otype) (by otype) (by otype) (by otype) (by otype)]
    unfold projE; exact okTyT_proj (by otype) (by otype) (by otype)

theorem okTyT_parSubT {θ sh e : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (he : Tm env Γ e)
    (hok : Thm env Γ (okTyT e =ₒ zero))
    (hvar : Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero)) :
    Thm env Γ (okTyT (parSubT θ sh e) =ₒ zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (okTyT_parSubT_c (env := env)).weak0 he) hθ) hsh
  onorm_c at s; exact (s.mp hok).mp hvar

private theorem HygieneT_extSubT {θ sh : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh)
    (hvar : Thm env Γ (∀ₒ i, HygieneT (nthBvarT i θ.lift sh.lift) =ₒ zero)) :
    Thm env Γ (∀ₒ i, HygieneT (nthBvarT i (extSubT θ).lift (S sh).lift) =ₒ zero) := by
  ointro_c; olift_c hvar
  refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
  · ointro_c hi0
    orw_ [hi0, nthBvarT_extSubT_zero (by otype) (by otype)]
    unfold bvarE; exact HygieneT_bvar Obj.zeroTy
  · ointro_c; ointro_c hiS
    olift_c hvar
    have s := Thm.allE hvar (by otype : Tm env _ (.bvar 1)); onorm_c at s
    orw_ [hiS, nthBvarT_extSubT_succ (by otype) (by otype) (by otype),
      HygieneT_liftT (litTy 1) (by otype) Obj.zeroTy, s]

private theorem HygieneT_parSubT_c :
    Thm env [] (∀ₒ e, ∀ₒ θ, ∀ₒ sh,
      HygieneT e =ₒ zero →ₒ
      (∀ₒ i, HygieneT (nthBvarT i θ sh) =ₒ zero) →ₒ
      HygieneT (parSubT θ sh e) =ₒ zero) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c hh; ointro_c hvar
  ohave hlt : (mod 7 (.bvar 5) <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype))
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 5))) (by otype) hlt fun t ht => ?_
  ointro_c htag; olift_c ih; olift_c hh; olift_c hvar
  match t, ht with
  | 0, _ =>
    have s := Thm.allE hvar (by otype : Tm env _ (div 7 (.bvar 6))); onorm_c at s
    orw_ [expr_decomp_bvar (by otype) htag,
      parSubT_bvar (by otype) (by otype) (by otype), s]
  | 1, _ =>
    have heq := expr_decomp_sort (by otype : Tm env _ (.bvar 6)) htag
    orw_ [heq, parSubT_sort (by otype) (by otype) (by otype), ← heq]
    exact hh
  | 2, _ =>
    have heq := expr_decomp_const (by otype : Tm env _ (.bvar 6)) htag
    orw_ [heq, parSubT_const (by otype) (by otype) (by otype) (by otype), ← heq]
    exact hh
  | 3, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have heq := expr_decomp_app (by otype : Tm env _ (.bvar 6)) htag
    orw_ [heq] at hh; unfold appE at hh; orw_ [HygieneT_app (by otype) (by otype)] at hh
    obtain ⟨hh1, hh2⟩ := add_eq_zero_both (by otype) (by otype) hh
    have ih1_0 := sind2 ih (by otype : Tm env _ (fst (div 7 (.bvar 6)))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv) (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)); onorm_c at ih1_0
    have ih1 := (ih1_0.mp hh1).mp hvar
    have ih2_0 := sind2 ih (by otype : Tm env _ (snd (div 7 (.bvar 6)))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv) (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)); onorm_c at ih2_0
    have ih2 := (ih2_0.mp hh2).mp hvar
    orw_ [heq, parSubT_app (by otype) (by otype) (by otype) (by otype)]
    unfold appE; orw_ [HygieneT_app (by otype) (by otype), ih1, ih2, add_zero Obj.zeroTy]
  | 4, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have heq := expr_decomp_lam (by otype : Tm env _ (.bvar 6)) htag
    orw_ [heq] at hh; unfold lamE at hh; orw_ [HygieneT_lam (by otype) (by otype)] at hh
    obtain ⟨hh1, hh2⟩ := add_eq_zero_both (by otype) (by otype) hh
    have ih1_0 := sind2 ih (by otype : Tm env _ (fst (div 7 (.bvar 6)))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv) (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)); onorm_c at ih1_0
    have ih1 := (ih1_0.mp hh1).mp hvar
    have hvar' := HygieneT_extSubT (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (hvar.cast (by simp only [VExpr_lift_nr, obj_simp]))
    onorm_c at hvar'
    have ih2_0 := sind2 ih (by otype : Tm env _ (snd (div 7 (.bvar 6)))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv) (by otype : Tm env _ (extSubT (.bvar 4))) (STy (by otype : Tm env _ (.bvar 3))); onorm_c at ih2_0
    have ih2 := (ih2_0.mp hh2).mp hvar'
    orw_ [heq, parSubT_lam (by otype) (by otype) (by otype) (by otype)]
    unfold lamE; orw_ [HygieneT_lam (by otype) (by otype), ih1, ih2, add_zero Obj.zeroTy]
  | 5, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have heq := expr_decomp_pi (by otype : Tm env _ (.bvar 6)) htag
    orw_ [heq] at hh; unfold piE at hh; orw_ [HygieneT_pi (by otype) (by otype)] at hh
    obtain ⟨hh1, hh2⟩ := add_eq_zero_both (by otype) (by otype) hh
    have ih1_0 := sind2 ih (by otype : Tm env _ (fst (div 7 (.bvar 6)))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv) (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)); onorm_c at ih1_0
    have ih1 := (ih1_0.mp hh1).mp hvar
    have hvar' := HygieneT_extSubT (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (hvar.cast (by simp only [VExpr_lift_nr, obj_simp]))
    onorm_c at hvar'
    have ih2_0 := sind2 ih (by otype : Tm env _ (snd (div 7 (.bvar 6)))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv) (by otype : Tm env _ (extSubT (.bvar 4))) (STy (by otype : Tm env _ (.bvar 3))); onorm_c at ih2_0
    have ih2 := (ih2_0.mp hh2).mp hvar'
    orw_ [heq, parSubT_pi (by otype) (by otype) (by otype) (by otype)]
    unfold piE; orw_ [HygieneT_pi (by otype) (by otype), ih1, ih2, add_zero Obj.zeroTy]
  | 6, _ =>
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 6)) htag
    have heq := expr_decomp_proj (by otype : Tm env _ (.bvar 6)) htag
    orw_ [heq] at hh; unfold projE at hh; orw_ [HygieneT_proj (by otype) (by otype) (by otype)] at hh
    have ihss_0 := sind2 ih (by otype : Tm env _ (snd (snd (div 7 (.bvar 6))))) (lt_of_le_of_lt (by otype) (by otype) (by otype) (le_trans (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (Obj.snd_le (by otype))) hdiv) (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)); onorm_c at ihss_0
    have ihss := (ihss_0.mp hh).mp hvar
    orw_ [heq, parSubT_proj (by otype) (by otype) (by otype) (by otype) (by otype)]
    unfold projE; orw_ [HygieneT_proj (by otype) (by otype) (by otype), ihss]

theorem HygieneT_parSubT {θ sh e : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (he : Tm env Γ e)
    (hh : Thm env Γ (HygieneT e =ₒ zero))
    (hvar : Thm env Γ (∀ₒ i, HygieneT (nthBvarT i θ.lift sh.lift) =ₒ zero)) :
    Thm env Γ (HygieneT (parSubT θ sh e) =ₒ zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (HygieneT_parSubT_c (env := env)).weak0 he) hθ) hsh
  onorm_c at s; exact (s.mp hh).mp hvar

end ParSubPreservation

end Incomplete.RealizeObj
