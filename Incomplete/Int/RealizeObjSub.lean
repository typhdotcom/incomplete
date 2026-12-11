module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.RealizeObjCore
public import Incomplete.Int.FriedmanObj

/-!
# List insertion and large-type classifier (`RealizeObjSub`)

Provides the encoded list-insertion primitive `insExprT` (with unconditional
`liftListT` / `lenListT` / `nthBvarT` / `nthExprT` laws) and the object-level
large-type classifier `isLargeT e γ` (`0` = small, `1` = large) together with
its constructor equations and `liftT`/`instT` stability laws (`isLargeT_lift1`,
`isLargeT_inst`).
-/

@[expose] public section

namespace Incomplete.RealizeObj
open Lean4Lean
open Obj hiding tlL appT appT_liftN appT_inst
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct FriedmanObj FriedmanSound Realize

/-! ### Part 1: List insertion `insExprT` and lookup laws -/

/-- Insert element `x` at position `j` in an encoded list `σ`. -/
def insExprStep : VExpr :=
  .lam fn2Ty (.lam nat (.lam nat (
    let j := VExpr.bvar 1
    let p := VExpr.bvar 0
    let x := fst p
    let σ := snd p
    let rc := fun a b => VExpr.app (.app (.bvar 2) a) b
    ifzT j (S (pair x σ))
      (ifzT σ zero (S (pair (hdL σ) (rc (sub j (lit 1)) (pair x (tlL σ)))))))))

def insExprT (j x σ : VExpr) : VExpr := srecFn insExprStep j (pair x σ)

section InsSimpTy
private theorem inert_insExprStep : Inert insExprStep :=
  inert_of_lift1_eq (by
    simp only [insExprStep, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, ifzT_liftN, hdL_liftN,
      tlL_liftN, lit_liftN, zero_liftN, S_liftN, app2_liftN, fn_liftN,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem insExprT_liftN {j x σ : VExpr} {m k : Nat} :
    (insExprT j x σ).liftN m k = insExprT (j.liftN m k) (x.liftN m k) (σ.liftN m k) := by
  simp only [insExprT, srecFn_liftN inert_insExprStep, obj_simp]

@[obj_simp] theorem insExprT_inst {j x σ y : VExpr} {k : Nat} :
    (insExprT j x σ).inst y k = insExprT (j.inst y k) (x.inst y k) (σ.inst y k) := by
  simp only [insExprT, srecFn_inst inert_insExprStep, obj_simp]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

private theorem insExprStep_body_ty {Δ : List VExpr} :
    Tm env (nat :: nat :: fn2Ty :: Δ)
      (ifzT (.bvar 1) (S (pair (fst (.bvar 0)) (snd (.bvar 0))))
        (ifzT (snd (.bvar 0)) zero
          (S (pair (hdL (snd (.bvar 0))) (.app (.app (.bvar 2) (sub (.bvar 1) (lit 1))) (pair (fst (.bvar 0)) (tlL (snd (.bvar 0))))))))) :=
  ifzTTy (by otype) (by otype) (ifzTTy (by otype) Obj.zeroTy
    (STy (app2Ty (fnTy pairC) (app2_bvar2_ty (by otype) (by otype)) (by otype))))

private theorem insExprStep_ty : env.HasType [] insExprStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT insExprStep_body_ty))

theorem insExprTTy {j x σ : VExpr} (hj : Tm env Γ j) (hx : Tm env Γ x) (hσ : Tm env Γ σ) :
    Tm env Γ (insExprT j x σ) := srecFn_ty insExprStep_ty hj (by otype)

end Ty
end InsSimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine insExprTTy ?_ ?_ ?_) <;> otype))

section InsLemmas
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

theorem insExprT_unfold {j x σ : VExpr} (hj : Tm env Γ j) (hx : Tm env Γ x) (hσ : Tm env Γ σ) :
    Thm env Γ (insExprT j x σ =ₒ
      ifzT j (S (pair x σ)) (ifzT σ zero (S (pair (hdL σ) (insExprT (sub j (lit 1)) x (tlL σ)))))) := by
  have hext : ∀ {Δ : List VExpr} {f g e p : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ p →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ w, .app (.app f.lift.lift e') w =ₒ .app (.app g.lift.lift e') w) →
      Thm env Δ (.app (.app (.app insExprStep f) e) p =ₒ .app (.app (.app insExprStep g) e) p) := by
    intro Δ f g e p hf hg he hp hagree
    have bf := beta_srecFn insExprStep_body_ty hf he hp
    have bg := beta_srecFn insExprStep_body_ty hg he hp
    simp only [ifzT_inst, zero_inst, S_inst_nr, pair_inst_nr, fst_inst', snd_inst', hdL_inst,
      tlL_inst, sub_inst, lit_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
      Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at bf bg
    have hse : Tm env Δ (sub e (lit 1)) := by otype
    have hpt : Tm env Δ (pair (fst p) (tlL (snd p))) := by otype
    have hhd : Tm env Δ (hdL (snd p)) := by otype
    have htf : Tm env Δ (ifzT e (S (pair (fst p) (snd p))) (ifzT (snd p) zero (S (pair (hdL (snd p)) (.app (.app f (sub e (lit 1))) (pair (fst p) (tlL (snd p)))))))) :=
      ifzTTy he (by otype : Tm env Δ (S (pair (fst p) (snd p))))
        (ifzTTy (by otype) Obj.zeroTy (STy (app2Ty (fnTy pairC) (app2_fn_ty' hf hse hpt) hhd)))
    have htg : Tm env Δ (ifzT e (S (pair (fst p) (snd p))) (ifzT (snd p) zero (S (pair (hdL (snd p)) (.app (.app g (sub e (lit 1))) (pair (fst p) (tlL (snd p)))))))) :=
      ifzTTy he (by otype : Tm env Δ (S (pair (fst p) (snd p))))
        (ifzTTy (by otype) Obj.zeroTy (STy (app2Ty (fnTy pairC) (app2_fn_ty' hg hse hpt) hhd)))
    have hmid : Thm env Δ
        (ifzT e (S (pair (fst p) (snd p))) (ifzT (snd p) zero (S (pair (hdL (snd p)) (.app (.app f (sub e (lit 1))) (pair (fst p) (tlL (snd p))))))) =ₒ
         ifzT e (S (pair (fst p) (snd p))) (ifzT (snd p) zero (S (pair (hdL (snd p)) (.app (.app g (sub e (lit 1))) (pair (fst p) (tlL (snd p)))))))) := by
      refine cases_zero_succ he (EqNTy htf htg) ?_ ?_
      · ointro_c he0
        let Δ1 := (e =ₒ zero) :: Δ
        have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
        have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
        have hse1 : Tm env Δ1 (sub e.lift (lit 1)) := by otype
        have hpt1 : Tm env Δ1 (pair (fst p.lift) (tlL (snd p.lift))) := by otype
        have hhd1 : Tm env Δ1 (hdL (snd p.lift)) := by otype
        have ht1 : Tm env Δ1 (ifzT (snd p.lift) zero (S (pair (hdL (snd p.lift)) (.app (.app f.lift (sub e.lift (lit 1))) (pair (fst p.lift) (tlL (snd p.lift))))))) :=
          ifzTTy (by otype) Obj.zeroTy (STy (app2Ty (fnTy pairC) (app2_fn_ty' hf1 hse1 hpt1) hhd1))
        have ht2 : Tm env Δ1 (ifzT (snd p.lift) zero (S (pair (hdL (snd p.lift)) (.app (.app g.lift (sub e.lift (lit 1))) (pair (fst p.lift) (tlL (snd p.lift))))))) :=
          ifzTTy (by otype) Obj.zeroTy (STy (app2Ty (fnTy pairC) (app2_fn_ty' hg1 hse1 hpt1) hhd1))
        have h1 := ifzT_eq_zero (by otype : Tm env Δ1 e.lift) (by otype : Tm env Δ1 (S (pair (fst p.lift) (snd p.lift)))) ht1 he0
        have h2 := ifzT_eq_zero (by otype : Tm env Δ1 e.lift) (by otype : Tm env Δ1 (S (pair (fst p.lift) (snd p.lift)))) ht2 he0
        have hr := Thm.trans (ifzTTy (by otype) (by otype) ht1) (by otype) (ifzTTy (by otype) (by otype) ht2) h1
          (Thm.symm (ifzTTy (by otype) (by otype) ht2) (by otype) h2)
        simpa only [Δ1, VExpr_lift_nr, obj_simp] using hr
      · ointro_c; ointro_c heS
        let Δ2 := (e.lift =ₒ S (.bvar 0)) :: nat :: Δ
        have hf2 : env.HasType Δ2 f.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hf.weak (B := nat)).weak
        have hg2 : env.HasType Δ2 g.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hg.weak (B := nat)).weak
        have he2 : Tm env Δ2 e.lift.lift := weakNat (weakNat he)
        have hse2 : Tm env Δ2 (sub e.lift.lift (lit 1)) := by otype
        have hpt2 : Tm env Δ2 (pair (fst p.lift.lift) (tlL (snd p.lift.lift))) := by otype
        have hhd2 : Tm env Δ2 (hdL (snd p.lift.lift)) := by otype
        have hlt : Thm env Δ2 (sub e.lift.lift (lit 1) <ₒ e.lift.lift) := by
          orw_ [heS, sub_one_succ]; exact le_refl (STy (by otype))
        have hag2 := weaken_agree2 (A := nat) (B := e.lift =ₒ S (.bvar 0)) hagree
        have ha := agree_at hse2 hpt2 hag2 hlt
        have hpc := Thm.congr (f := S (pair (hdL (snd p.lift.lift.lift)) (.bvar 0)))
          (by otype) (app2_fn_ty' hf2 hse2 hpt2) (app2_fn_ty' hg2 hse2 hpt2) ha
        simp only [S_inst_nr, pair_inst_nr, snd_inst', hdL_inst, VExpr.inst, instVar,
          Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at hpc
        have hi := ifzT_congr_b (by otype : Tm env Δ2 (snd p.lift.lift)) Obj.zeroTy
          (STy (app2Ty (fnTy pairC) (app2_fn_ty' hf2 hse2 hpt2) hhd2))
          (STy (app2Ty (fnTy pairC) (app2_fn_ty' hg2 hse2 hpt2) hhd2)) hpc
        have hr := ifzT_congr_b he2 (by otype : Tm env Δ2 (S (pair (fst p.lift.lift) (snd p.lift.lift))))
          (ifzTTy (by otype) Obj.zeroTy (STy (app2Ty (fnTy pairC) (app2_fn_ty' hf2 hse2 hpt2) hhd2)))
          (ifzTTy (by otype) Obj.zeroTy (STy (app2Ty (fnTy pairC) (app2_fn_ty' hg2 hse2 hpt2) hhd2))) hi
        simpa only [Δ2, VExpr_lift_nr, obj_simp] using hr
    exact Thm.trans (srecStep_app_ty insExprStep_ty hf he hp) htf (srecStep_app_ty insExprStep_ty hg he hp)
      bf (Thm.trans htf htg (srecStep_app_ty insExprStep_ty hg he hp) hmid (Thm.symm (srecStep_app_ty insExprStep_ty hg he hp) htg bg))
  have hu := srecFn_unfold inert_insExprStep insExprStep_ty hext hj (by otype : Tm env Γ (pair x σ))
  have hb := beta_srecFn insExprStep_body_ty (srecFnLam_ty insExprStep_ty) hj (by otype : Tm env Γ (pair x σ))
  simp only [ifzT_inst, zero_inst, S_inst_nr, pair_inst_nr, fst_inst', snd_inst', hdL_inst,
    tlL_inst, sub_inst, lit_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at hb
  have fl := srecFnLam_ty (env := env) (Γ := Γ) insExprStep_ty
  have hsj : Tm env Γ (sub j (lit 1)) := by otype
  have hpt : Tm env Γ (pair (fst (pair x σ)) (tlL (snd (pair x σ)))) := by otype
  have hhd : Tm env Γ (hdL (snd (pair x σ))) := by otype
  have hlam : Thm env Γ (.app (.app (srecFnLam insExprStep) (sub j (lit 1))) (pair (fst (pair x σ)) (tlL (snd (pair x σ)))) =ₒ
      insExprT (sub j (lit 1)) (fst (pair x σ)) (tlL (snd (pair x σ)))) :=
    srecLam_app inert_insExprStep insExprStep_ty hsj hpt
  have hrec_ty : Tm env Γ (.app (.app (srecFnLam insExprStep) (sub j (lit 1))) (pair (fst (pair x σ)) (tlL (snd (pair x σ))))) :=
    app2_fn_ty' fl hsj hpt
  have hins_ty : Tm env Γ (insExprT (sub j (lit 1)) (fst (pair x σ)) (tlL (snd (pair x σ)))) := by otype
  have hpc := Thm.congr (f := S (pair (hdL (snd (pair x.lift σ.lift))) (.bvar 0)))
    (by otype) hrec_ty hins_ty hlam
  simp only [S_inst_nr, pair_inst_nr, snd_inst', hdL_inst, VExpr.inst, instVar,
    Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at hpc
  have hsp : Tm env Γ (snd (pair x σ)) := by otype
  have hzero : Tm env Γ (S (pair (fst (pair x σ)) (snd (pair x σ)))) := by otype
  have hm := ifzTTy hj hzero (ifzTTy hsp Obj.zeroTy (STy (app2Ty (fnTy pairC) hrec_ty hhd)))
  have hmr := ifzTTy hj hzero (ifzTTy hsp Obj.zeroTy (STy (app2Ty (fnTy pairC) hins_ty hhd)))
  have h1 := Thm.trans (insExprTTy hj hx hσ) (srecStep_app_ty insExprStep_ty fl hj (by otype)) hmr
    hu (Thm.trans (srecStep_app_ty insExprStep_ty fl hj (by otype)) hm hmr
      hb (ifzT_congr_b hj hzero
        (ifzTTy hsp Obj.zeroTy (STy (app2Ty (fnTy pairC) hrec_ty hhd)))
        (ifzTTy hsp Obj.zeroTy (STy (app2Ty (fnTy pairC) hins_ty hhd)))
        (ifzT_congr_b hsp Obj.zeroTy (STy (app2Ty (fnTy pairC) hrec_ty hhd))
          (STy (app2Ty (fnTy pairC) hins_ty hhd)) hpc)))
  orw_ [h1, fst_pair hx hσ, snd_pair hx hσ]

theorem insExprT_zero {x σ : VExpr} (hx : Tm env Γ x) (hσ : Tm env Γ σ) :
    Thm env Γ (insExprT zero x σ =ₒ S (pair x σ)) := by
  orw_ [insExprT_unfold Obj.zeroTy hx hσ, ifzT_zero]

theorem insExprT_succ_cons {j x y σ : VExpr} (hj : Tm env Γ j) (hx : Tm env Γ x)
    (hy : Tm env Γ y) (hσ : Tm env Γ σ) :
    Thm env Γ (insExprT (S j) x (S (pair y σ)) =ₒ S (pair y (insExprT j x σ))) := by
  orw_ [insExprT_unfold (STy hj) hx (by otype), ifzT_succ, ifzT_succ, sub_one_succ, hdL_cons, tlL_cons]

theorem lenListT_liftListT_c :
    Thm env [] (∀ₒ σ, ∀ₒ n, ∀ₒ k, lenListT (liftListT n k σ) =ₒ lenListT σ) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c
  refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
  · ointro_c h0; orw_ [h0, liftListT_zero, lenListT_zero]
  · ointro_c; ointro_c hS
    olift_c ih
    have hp := eq_succ_pair_of_eq_succ (by otype) (by otype) hS
    have s1 := Thm.allE ih (by otype : Tm env _ (snd (.bvar 1))); onorm_c at s1
    have hlt := s1.mp (by
      orw_ [hS]
      exact lt_of_le_of_lt (by otype) (by otype) (STy (by otype)) (Obj.snd_le (by otype)) (le_refl (STy (by otype))))
    have hi := Thm.allE (Thm.allE hlt (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))
    onorm_c at hi
    orw_ [hp, liftListT_cons, lenListT_cons, lenListT_cons, hi]

theorem lenListT_liftListT {n k σ : VExpr} (hn : Tm env Γ n) (hk : Tm env Γ k) (hσ : Tm env Γ σ) :
    Thm env Γ (lenListT (liftListT n k σ) =ₒ lenListT σ) := by
  have s := Thm.allE (Thm.allE (Thm.allE (lenListT_liftListT_c (env := env)).weak0 hσ) hn) hk
  onorm_c at s; exact s

theorem liftListT_insExprT_c :
    Thm env [] (∀ₒ j, ∀ₒ x, ∀ₒ σ, ∀ₒ n, ∀ₒ k,
      liftListT n k (insExprT j x σ) =ₒ insExprT j (liftT n x k) (liftListT n k σ)) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [insExprT_zero, liftListT_cons, insExprT_zero]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c
    refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
    · ointro_c h0
      orw_ [h0, insExprT_unfold (STy (by otype)) (by otype) Obj.zeroTy,
        ifzT_succ, ifzT_zero, liftListT_zero,
        insExprT_unfold (STy (by otype)) (by otype) Obj.zeroTy, ifzT_succ, ifzT_zero]
    · ointro_c; ointro_c hS
      olift_c ih
      have hp := eq_succ_pair_of_eq_succ (by otype) (by otype) hS
      have hi := Thm.allE (Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (snd (.bvar 1)))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))
      onorm_c at hi
      orw_ [hp, insExprT_succ_cons, liftListT_cons, liftListT_cons, insExprT_succ_cons, hi]

theorem liftListT_insExprT {n k j x σ : VExpr} (hn : Tm env Γ n) (hk : Tm env Γ k)
    (hj : Tm env Γ j) (hx : Tm env Γ x) (hσ : Tm env Γ σ) :
    Thm env Γ (liftListT n k (insExprT j x σ) =ₒ insExprT j (liftT n x k) (liftListT n k σ)) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (liftListT_insExprT_c (env := env)).weak0 hj) hx) hσ) hn) hk
  onorm_c at s; exact s

theorem nthBvarT_lift_ins_c :
    Thm env [] (∀ₒ j, ∀ₒ i, ∀ₒ x, ∀ₒ σ, ∀ₒ sh, j ≤ₒ lenListT σ →ₒ
      (i <ₒ j →ₒ nthBvarT i (insExprT j x σ) sh =ₒ nthBvarT i σ sh) ∧ₒ
      (j ≤ₒ i →ₒ nthBvarT (S i) (insExprT j x σ) sh =ₒ nthBvarT i σ sh)) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _hle
    refine Thm.conjI (by otype) (by otype) ?_ ?_
    · ointro_c hlt; exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)
    · ointro_c _hge; orw_ [insExprT_zero, nthBvarT_succ_cons]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hle
    refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
    · ointro_c hσ0; olift_c hle; orw_ [hσ0, lenListT_zero] at hle
      exact Thm.exfalso (not_lt_zero (by otype) hle) (by otype)
    · ointro_c; ointro_c hσS
      have hσp := eq_succ_pair_of_eq_succ (by otype) (by otype) hσS
      olift_c hle; olift_c ih
      orw_ [hσp, lenListT_cons] at hle
      have hle' := le_of_succ_le_succ (by otype) (by otype) hle
      refine cases_zero_succ (by otype : Tm env _ (.bvar 6)) (by otype) ?_ ?_
      · ointro_c hi0; olift_c hσp
        refine Thm.conjI (by otype) (by otype) ?_ ?_
        · ointro_c _hlt; olift_c hi0; olift_c hσp
          orw_ [hi0, hσp, insExprT_succ_cons, nthBvarT_zero_cons, nthBvarT_zero_cons]
        · ointro_c hge; olift_c hi0; orw_ [hi0] at hge
          exact Thm.exfalso (not_lt_zero (by otype) hge) (by otype)
      · ointro_c; ointro_c hiS
        olift_c hσp; olift_c ih; olift_c hle'
        have hih := (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 1)))
          (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (snd (.bvar 3)))) (by otype : Tm env _ (.bvar 5)))
        onorm_c at hih
        have hih' := hih.mp hle'
        have hlt_ih := Thm.conjE1 (by otype) (by otype) hih'
        have hge_ih := Thm.conjE2 (by otype) (by otype) hih'
        refine Thm.conjI (by otype) (by otype) ?_ ?_
        · ointro_c hlt; olift_c hiS; olift_c hσp; olift_c hlt_ih
          orw_ [hiS] at hlt
          have hlt' := le_of_succ_le_succ (by otype) (by otype) hlt
          orw_ [hiS, hσp, insExprT_succ_cons, nthBvarT_succ_cons, nthBvarT_succ_cons, hlt_ih.mp hlt']
        · ointro_c hge; olift_c hiS; olift_c hσp; olift_c hge_ih
          orw_ [hiS] at hge
          have hge' := le_of_succ_le_succ (by otype) (by otype) hge
          orw_ [hiS, hσp, insExprT_succ_cons, nthBvarT_succ_cons, nthBvarT_succ_cons, hge_ih.mp hge']

theorem nthBvarT_inst_ins_c :
    Thm env [] (∀ₒ j, ∀ₒ i, ∀ₒ a, ∀ₒ σ, ∀ₒ sh, j ≤ₒ lenListT σ →ₒ
      (i <ₒ j →ₒ nthBvarT i (insExprT j a σ) sh =ₒ nthBvarT i σ sh) ∧ₒ
      (i =ₒ j →ₒ nthBvarT i (insExprT j a σ) sh =ₒ a) ∧ₒ
      (j <ₒ i →ₒ nthBvarT i (insExprT j a σ) sh =ₒ nthBvarT (sub i (lit 1)) σ sh)) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _hle
    refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
    · ointro_c hlt; exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)
    · ointro_c heq; orw_ [heq, insExprT_zero, nthBvarT_zero_cons]
    · ointro_c hgt
      have hpos := succ_sub_one_of_pos (by otype) hgt
      orw_ [← hpos, insExprT_zero, nthBvarT_succ_cons, sub_one_succ]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hle
    refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
    · ointro_c hσ0; olift_c hle; orw_ [hσ0, lenListT_zero] at hle
      exact Thm.exfalso (not_lt_zero (by otype) hle) (by otype)
    · ointro_c; ointro_c hσS
      have hσp := eq_succ_pair_of_eq_succ (by otype) (by otype) hσS
      olift_c hle; olift_c ih
      orw_ [hσp, lenListT_cons] at hle
      have hle' := le_of_succ_le_succ (by otype) (by otype) hle
      refine cases_zero_succ (by otype : Tm env _ (.bvar 6)) (by otype) ?_ ?_
      · ointro_c hi0; olift_c hσp
        refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
        · ointro_c _hlt; olift_c hi0; olift_c hσp
          orw_ [hi0, hσp, insExprT_succ_cons, nthBvarT_zero_cons, nthBvarT_zero_cons]
        · ointro_c heq; olift_c hi0; orw_ [hi0] at heq
          exact Thm.exfalso ((succ_ne_zero (by otype)).mp (Thm.symm Obj.zeroTy (by otype) heq)) (by otype)
        · ointro_c hgt; olift_c hi0; orw_ [hi0] at hgt
          exact Thm.exfalso (not_lt_zero (by otype) hgt) (by otype)
      · ointro_c; ointro_c hiS
        olift_c hσp; olift_c ih; olift_c hle'
        have hih := (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 1)))
          (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (snd (.bvar 3)))) (by otype : Tm env _ (.bvar 5)))
        onorm_c at hih
        have hih' := hih.mp hle'
        have hlt_ih := Thm.conjE1 (by otype) (by otype) hih'
        have heq_ih := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hih')
        have hgt_ih := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hih')
        refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
        · ointro_c hlt; olift_c hiS; olift_c hσp; olift_c hlt_ih
          orw_ [hiS] at hlt
          have hlt' := le_of_succ_le_succ (by otype) (by otype) hlt
          orw_ [hiS, hσp, insExprT_succ_cons, nthBvarT_succ_cons, nthBvarT_succ_cons, hlt_ih.mp hlt']
        · ointro_c heq; olift_c hiS; olift_c hσp; olift_c heq_ih
          orw_ [hiS] at heq
          have heq' := (succ_inj (by otype) (by otype)).mp heq
          orw_ [hiS, hσp, insExprT_succ_cons, nthBvarT_succ_cons, heq_ih.mp heq']
        · ointro_c hgt; olift_c hiS; olift_c hσp; olift_c hgt_ih
          orw_ [hiS] at hgt
          have hgt' := le_of_succ_le_succ (by otype) (by otype) hgt
          have hpos := succ_sub_one_of_pos (by otype) (lt_of_le_of_lt Obj.zeroTy (by otype) (by otype) (zero_le (by otype)) hgt')
          orw_ [hiS, hσp, insExprT_succ_cons, nthBvarT_succ_cons, sub_one_succ, hgt_ih.mp hgt',
            ← hpos, nthBvarT_succ_cons, sub_one_succ]

theorem nthExprT_lift_ins_c :
    Thm env [] (∀ₒ j, ∀ₒ i, ∀ₒ x, ∀ₒ σ, ∀ₒ d, j ≤ₒ lenListT σ →ₒ
      (i <ₒ j →ₒ nthExprT i (insExprT j x σ) d =ₒ nthExprT i σ d) ∧ₒ
      (j ≤ₒ i →ₒ nthExprT (S i) (insExprT j x σ) d =ₒ nthExprT i σ d)) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _hle
    refine Thm.conjI (by otype) (by otype) ?_ ?_
    · ointro_c hlt; exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)
    · ointro_c _hge; orw_ [insExprT_zero, nthExprT_succ_cons]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hle
    refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
    · ointro_c hσ0; olift_c hle; orw_ [hσ0, lenListT_zero] at hle
      exact Thm.exfalso (not_lt_zero (by otype) hle) (by otype)
    · ointro_c; ointro_c hσS
      have hσp := eq_succ_pair_of_eq_succ (by otype) (by otype) hσS
      olift_c hle; olift_c ih
      orw_ [hσp, lenListT_cons] at hle
      have hle' := le_of_succ_le_succ (by otype) (by otype) hle
      refine cases_zero_succ (by otype : Tm env _ (.bvar 6)) (by otype) ?_ ?_
      · ointro_c hi0; olift_c hσp
        refine Thm.conjI (by otype) (by otype) ?_ ?_
        · ointro_c _hlt; olift_c hi0; olift_c hσp
          orw_ [hi0, hσp, insExprT_succ_cons, nthExprT_zero_cons, nthExprT_zero_cons]
        · ointro_c hge; olift_c hi0; orw_ [hi0] at hge
          exact Thm.exfalso (not_lt_zero (by otype) hge) (by otype)
      · ointro_c; ointro_c hiS
        olift_c hσp; olift_c ih; olift_c hle'
        have hih := (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 1)))
          (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (snd (.bvar 3)))) (by otype : Tm env _ (.bvar 5)))
        onorm_c at hih
        have hih' := hih.mp hle'
        have hlt_ih := Thm.conjE1 (by otype) (by otype) hih'
        have hge_ih := Thm.conjE2 (by otype) (by otype) hih'
        refine Thm.conjI (by otype) (by otype) ?_ ?_
        · ointro_c hlt; olift_c hiS; olift_c hσp; olift_c hlt_ih
          orw_ [hiS] at hlt
          have hlt' := le_of_succ_le_succ (by otype) (by otype) hlt
          orw_ [hiS, hσp, insExprT_succ_cons, nthExprT_succ_cons, nthExprT_succ_cons, hlt_ih.mp hlt']
        · ointro_c hge; olift_c hiS; olift_c hσp; olift_c hge_ih
          orw_ [hiS] at hge
          have hge' := le_of_succ_le_succ (by otype) (by otype) hge
          orw_ [hiS, hσp, insExprT_succ_cons, nthExprT_succ_cons, nthExprT_succ_cons, hge_ih.mp hge']

theorem nthExprT_inst_ins_c :
    Thm env [] (∀ₒ j, ∀ₒ i, ∀ₒ a, ∀ₒ σ, ∀ₒ d, j ≤ₒ lenListT σ →ₒ
      (i <ₒ j →ₒ nthExprT i (insExprT j a σ) d =ₒ nthExprT i σ d) ∧ₒ
      (i =ₒ j →ₒ nthExprT i (insExprT j a σ) d =ₒ a) ∧ₒ
      (j <ₒ i →ₒ nthExprT i (insExprT j a σ) d =ₒ nthExprT (sub i (lit 1)) σ d)) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _hle
    refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
    · ointro_c hlt; exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)
    · ointro_c heq; orw_ [heq, insExprT_zero, nthExprT_zero_cons]
    · ointro_c hgt
      have hpos := succ_sub_one_of_pos (by otype) hgt
      orw_ [← hpos, insExprT_zero, nthExprT_succ_cons, sub_one_succ]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hle
    refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
    · ointro_c hσ0; olift_c hle; orw_ [hσ0, lenListT_zero] at hle
      exact Thm.exfalso (not_lt_zero (by otype) hle) (by otype)
    · ointro_c; ointro_c hσS
      have hσp := eq_succ_pair_of_eq_succ (by otype) (by otype) hσS
      olift_c hle; olift_c ih
      orw_ [hσp, lenListT_cons] at hle
      have hle' := le_of_succ_le_succ (by otype) (by otype) hle
      refine cases_zero_succ (by otype : Tm env _ (.bvar 6)) (by otype) ?_ ?_
      · ointro_c hi0; olift_c hσp
        refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
        · ointro_c _hlt; olift_c hi0; olift_c hσp
          orw_ [hi0, hσp, insExprT_succ_cons, nthExprT_zero_cons, nthExprT_zero_cons]
        · ointro_c heq; olift_c hi0; orw_ [hi0] at heq
          exact Thm.exfalso ((succ_ne_zero (by otype)).mp (Thm.symm Obj.zeroTy (by otype) heq)) (by otype)
        · ointro_c hgt; olift_c hi0; orw_ [hi0] at hgt
          exact Thm.exfalso (not_lt_zero (by otype) hgt) (by otype)
      · ointro_c; ointro_c hiS
        olift_c hσp; olift_c ih; olift_c hle'
        have hih := (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 1)))
          (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (snd (.bvar 3)))) (by otype : Tm env _ (.bvar 5)))
        onorm_c at hih
        have hih' := hih.mp hle'
        have hlt_ih := Thm.conjE1 (by otype) (by otype) hih'
        have heq_ih := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hih')
        have hgt_ih := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hih')
        refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
        · ointro_c hlt; olift_c hiS; olift_c hσp; olift_c hlt_ih
          orw_ [hiS] at hlt
          have hlt' := le_of_succ_le_succ (by otype) (by otype) hlt
          orw_ [hiS, hσp, insExprT_succ_cons, nthExprT_succ_cons, nthExprT_succ_cons, hlt_ih.mp hlt']
        · ointro_c heq; olift_c hiS; olift_c hσp; olift_c heq_ih
          orw_ [hiS] at heq
          have heq' := (succ_inj (by otype) (by otype)).mp heq
          orw_ [hiS, hσp, insExprT_succ_cons, nthExprT_succ_cons, heq_ih.mp heq']
        · ointro_c hgt; olift_c hiS; olift_c hσp; olift_c hgt_ih
          orw_ [hiS] at hgt
          have hgt' := le_of_succ_le_succ (by otype) (by otype) hgt
          have hpos := succ_sub_one_of_pos (by otype) (lt_of_le_of_lt Obj.zeroTy (by otype) (by otype) (zero_le (by otype)) hgt')
          orw_ [hiS, hσp, insExprT_succ_cons, nthExprT_succ_cons, sub_one_succ, hgt_ih.mp hgt',
            ← hpos, nthExprT_succ_cons, sub_one_succ]

end InsLemmas

/-! ### Part 2: `isLargeT e γ` (`0` = small, `1` = large) -/

def isLargeStep : VExpr :=
  .lam fn2Ty (.lam nat (.lam nat (
    let e := VExpr.bvar 1
    let γ := VExpr.bvar 0
    let x := div 7 e
    let r := mod 7 e
    let rc := fun a b => VExpr.app (.app (.bvar 2) a) b
    let kD := sub (flevelT (fst x) γ) (lit 1)
    let γD := S (pair kD γ)
    let fb := flevelT (snd x) γD
    disp7 r
      zero
      (ifzT (sub (levT x) (lit 1)) zero (lit 1))
      zero
      zero
      zero
      (ifzT (sub fb (lit 1)) zero (ifzT (rc (fst x) γ) (rc (snd x) γD) (lit 1)))
      zero)))

/-- Object-level large-type classifier (`0` = small, `1` = large), mirroring `Realize.isLarge`. -/
def isLargeT (e γ : VExpr) : VExpr := srecFn isLargeStep e γ

section IsLargeSimpTy
private theorem inert_isLargeStep : Inert isLargeStep :=
  inert_of_lift1_eq (by
    simp only [isLargeStep, div, mod, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, disp7_liftN,
      ifzT_liftN, flevelT_liftN, levT_liftN, lit_liftN, zero_liftN, S_liftN,
      app2_liftN, fn_liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem isLargeT_liftN {e γ : VExpr} {m k : Nat} :
    (isLargeT e γ).liftN m k = isLargeT (e.liftN m k) (γ.liftN m k) :=
  srecFn_liftN inert_isLargeStep m k

@[obj_simp] theorem isLargeT_inst {e γ x : VExpr} {k : Nat} :
    (isLargeT e γ).inst x k = isLargeT (e.inst x k) (γ.inst x k) :=
  srecFn_inst inert_isLargeStep k

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

private theorem isLargeStep_body_ty {Δ : List VExpr} :
    Tm env (nat :: nat :: fn2Ty :: Δ)
      (disp7 (mod 7 (.bvar 1))
        zero
        (ifzT (sub (levT (div 7 (.bvar 1))) (lit 1)) zero (lit 1))
        zero zero zero
        (ifzT (sub (flevelT (snd (div 7 (.bvar 1))) (S (pair (sub (flevelT (fst (div 7 (.bvar 1))) (.bvar 0)) (lit 1)) (.bvar 0)))) (lit 1))
          zero
          (ifzT (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) (.bvar 0))
            (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) (S (pair (sub (flevelT (fst (div 7 (.bvar 1))) (.bvar 0)) (lit 1)) (.bvar 0))))
            (lit 1)))
        zero) :=
  disp7Ty (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy
    (ifzTTy (by otype) Obj.zeroTy (ifzTTy (app2_bvar2_ty (by otype) (by otype)) (app2_bvar2_ty (by otype) (by otype)) (litTy 1)))
    Obj.zeroTy

private theorem isLargeStep_ty : env.HasType [] isLargeStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT isLargeStep_body_ty))

theorem isLargeTTy {e γ : VExpr} (he : Tm env Γ e) (hγ : Tm env Γ γ) :
    Tm env Γ (isLargeT e γ) := srecFn_ty isLargeStep_ty he hγ

end Ty
end IsLargeSimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine isLargeTTy ?_ ?_) <;> otype))

section IsLargeLemmas
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

theorem isLargeT_unfold {e γ : VExpr} (he : Tm env Γ e) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT e γ =ₒ
      disp7 (mod 7 e)
        zero
        (ifzT (sub (levT (div 7 e)) (lit 1)) zero (lit 1))
        zero zero zero
        (ifzT (sub (flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (lit 1))
          zero
          (ifzT (isLargeT (fst (div 7 e)) γ)
            (isLargeT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
            (lit 1)))
        zero) := by
  have hext : ∀ {Δ : List VExpr} {f g e γ' : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ γ' →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ w, .app (.app f.lift.lift e') w =ₒ .app (.app g.lift.lift e') w) →
      Thm env Δ (.app (.app (.app isLargeStep f) e) γ' =ₒ .app (.app (.app isLargeStep g) e) γ') := by
    intro Δ f g e γ' hf hg he hγ' hagree
    have bf := beta_srecFn isLargeStep_body_ty hf he hγ'
    have bg := beta_srecFn isLargeStep_body_ty hg he hγ'
    simp only [div_inst', mod_inst', fst_inst', snd_inst', pair_inst_nr, disp7_inst, ifzT_inst,
      flevelT_inst, levT_inst, sub_inst, lit_inst, zero_inst, S_inst_nr, VExpr.inst, instVar,
      Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero,
      inst_lift, inst_inst_liftN2] at bf bg
    let γD := S (pair (sub (flevelT (fst (div 7 e)) γ') (lit 1)) γ')
    have mkPi : Thm env Δ (mod 7 e =ₒ lit 5 →ₒ
        ifzT (sub (flevelT (snd (div 7 e)) γD) (lit 1)) zero (ifzT (.app (.app f (fst (div 7 e))) γ') (.app (.app f (snd (div 7 e))) γD) (lit 1)) =ₒ
        ifzT (sub (flevelT (snd (div 7 e)) γD) (lit 1)) zero (ifzT (.app (.app g (fst (div 7 e))) γ') (.app (.app g (snd (div 7 e))) γD) (lit 1))) := by
      refine Thm.introH (by otype) fun htag => ?_
      let Δ1 := (mod 7 e =ₒ lit 5) :: Δ
      onorm_c at htag
      have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
      have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
      have he1 : Tm env Δ1 e.lift := weakNat he
      have hγ1 : Tm env Δ1 γ'.lift := weakNat hγ'
      have hdiv := tag7_sub_lt (by decide) (by decide) he1 htag
      have hlt_f := lt_of_le_of_lt (by otype) (by otype) he1 (Obj.fst_le (by otype)) hdiv
      have hlt_s := lt_of_le_of_lt (by otype) (by otype) he1 (Obj.snd_le (by otype)) hdiv
      have hag1 := weaken_agree1 (A := mod 7 e =ₒ lit 5) hagree
      have hfd1 : Tm env Δ1 (fst (div 7 e.lift)) := by otype
      have hsd1 : Tm env Δ1 (snd (div 7 e.lift)) := by otype
      have hγD1 : Tm env Δ1 γD.lift := by otype
      have eqf := agree_at hfd1 hγ1 hag1 hlt_f
      have eqs := agree_at hsd1 hγD1 hag1 hlt_s
      have hi1 := Thm.trans (ifzTTy (app2_fn_ty' hf1 hfd1 hγ1) (app2_fn_ty' hf1 hsd1 hγD1) (litTy 1))
        (ifzTTy (app2_fn_ty' hg1 hfd1 hγ1) (app2_fn_ty' hf1 hsd1 hγD1) (litTy 1))
        (ifzTTy (app2_fn_ty' hg1 hfd1 hγ1) (app2_fn_ty' hg1 hsd1 hγD1) (litTy 1))
        (ifzT_congr_c (app2_fn_ty' hf1 hfd1 hγ1) (app2_fn_ty' hg1 hfd1 hγ1) (app2_fn_ty' hf1 hsd1 hγD1) (litTy 1) eqf)
        (ifzT_congr_a (app2_fn_ty' hg1 hfd1 hγ1) (app2_fn_ty' hf1 hsd1 hγD1) (app2_fn_ty' hg1 hsd1 hγD1) (litTy 1) eqs)
      have hres := ifzT_congr_b (by otype : Tm env Δ1 (sub (flevelT (snd (div 7 e.lift)) γD.lift) (lit 1))) Obj.zeroTy
        (ifzTTy (app2_fn_ty' hf1 hfd1 hγ1) (app2_fn_ty' hf1 hsd1 hγD1) (litTy 1))
        (ifzTTy (app2_fn_ty' hg1 hfd1 hγ1) (app2_fn_ty' hg1 hsd1 hγD1) (litTy 1)) hi1
      simpa only [Δ1, γD, VExpr_lift_nr, obj_simp] using hres
    have hsort : Tm env Δ (ifzT (sub (levT (div 7 e)) (lit 1)) zero (lit 1)) := by otype
    have hfd : Tm env Δ (fst (div 7 e)) := by otype
    have hsd : Tm env Δ (snd (div 7 e)) := by otype
    have hγD : Tm env Δ γD := by otype
    have hfb : Tm env Δ (sub (flevelT (snd (div 7 e)) γD) (lit 1)) := by otype
    have htf := disp7Ty (by otype : Tm env Δ (mod 7 e)) Obj.zeroTy hsort Obj.zeroTy Obj.zeroTy Obj.zeroTy
      (ifzTTy hfb Obj.zeroTy (ifzTTy (app2_fn_ty' hf hfd hγ') (app2_fn_ty' hf hsd hγD) (litTy 1))) Obj.zeroTy
    have htg := disp7Ty (by otype : Tm env Δ (mod 7 e)) Obj.zeroTy hsort Obj.zeroTy Obj.zeroTy Obj.zeroTy
      (ifzTTy hfb Obj.zeroTy (ifzTTy (app2_fn_ty' hg hfd hγ') (app2_fn_ty' hg hsd hγD) (litTy 1))) Obj.zeroTy
    have hmid := disp7_tag7_congr he Obj.zeroTy hsort Obj.zeroTy Obj.zeroTy Obj.zeroTy
      (ifzTTy hfb Obj.zeroTy (ifzTTy (app2_fn_ty' hf hfd hγ') (app2_fn_ty' hf hsd hγD) (litTy 1))) Obj.zeroTy
      Obj.zeroTy hsort Obj.zeroTy Obj.zeroTy Obj.zeroTy
      (ifzTTy hfb Obj.zeroTy (ifzTTy (app2_fn_ty' hg hfd hγ') (app2_fn_ty' hg hsd hγD) (litTy 1))) Obj.zeroTy
      (Thm.introH (by otype) fun _ => Thm.refl Obj.zeroTy)
      (Thm.introH (by otype) fun _ => by simpa only [VExpr_lift_nr, obj_simp] using (Thm.refl hsort).weak (A := mod 7 e =ₒ lit 1))
      (Thm.introH (by otype) fun _ => Thm.refl Obj.zeroTy)
      (Thm.introH (by otype) fun _ => Thm.refl Obj.zeroTy)
      (Thm.introH (by otype) fun _ => Thm.refl Obj.zeroTy)
      mkPi
      (Thm.introH (by otype) fun _ => Thm.refl Obj.zeroTy)
    exact Thm.trans (srecStep_app_ty isLargeStep_ty hf he hγ') htf (srecStep_app_ty isLargeStep_ty hg he hγ')
      bf (Thm.trans htf htg (srecStep_app_ty isLargeStep_ty hg he hγ') hmid (Thm.symm (srecStep_app_ty isLargeStep_ty hg he hγ') htg bg))
  have hu := srecFn_unfold inert_isLargeStep isLargeStep_ty hext he hγ
  have hb := beta_srecFn isLargeStep_body_ty (srecFnLam_ty isLargeStep_ty) he hγ
  simp only [div_inst', mod_inst', fst_inst', snd_inst', pair_inst_nr, disp7_inst, ifzT_inst,
    flevelT_inst, levT_inst, sub_inst, lit_inst, zero_inst, S_inst_nr, VExpr.inst, instVar,
    Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero,
    inst_lift, inst_inst_liftN2] at hb
  let γD := S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)
  have fl := srecFnLam_ty (env := env) (Γ := Γ) isLargeStep_ty
  have hfd : Tm env Γ (fst (div 7 e)) := by otype
  have hsd : Tm env Γ (snd (div 7 e)) := by otype
  have hγD : Tm env Γ γD := by otype
  have lf : Thm env Γ (.app (.app (srecFnLam isLargeStep) (fst (div 7 e))) γ =ₒ isLargeT (fst (div 7 e)) γ) :=
    srecLam_app inert_isLargeStep isLargeStep_ty hfd hγ
  have ls : Thm env Γ (.app (.app (srecFnLam isLargeStep) (snd (div 7 e))) γD =ₒ isLargeT (snd (div 7 e)) γD) :=
    srecLam_app inert_isLargeStep isLargeStep_ty hsd hγD
  have hsort : Tm env Γ (ifzT (sub (levT (div 7 e)) (lit 1)) zero (lit 1)) := by otype
  have htpi := ifzTTy (by otype : Tm env Γ (sub (flevelT (snd (div 7 e)) γD) (lit 1))) Obj.zeroTy
    (ifzTTy (app2_fn_ty' fl hfd hγ) (app2_fn_ty' fl hsd hγD) (litTy 1))
  have htpi_r : Tm env Γ (ifzT (sub (flevelT (snd (div 7 e)) γD) (lit 1)) zero (ifzT (isLargeT (fst (div 7 e)) γ) (isLargeT (snd (div 7 e)) γD) (lit 1))) := by otype
  have hi := ifzT_congr_b (by otype : Tm env Γ (sub (flevelT (snd (div 7 e)) γD) (lit 1))) Obj.zeroTy
    (ifzTTy (app2_fn_ty' fl hfd hγ) (app2_fn_ty' fl hsd hγD) (litTy 1))
    (by otype : Tm env Γ (ifzT (isLargeT (fst (div 7 e)) γ) (isLargeT (snd (div 7 e)) γD) (lit 1)))
    (Thm.trans (ifzTTy (app2_fn_ty' fl hfd hγ) (app2_fn_ty' fl hsd hγD) (litTy 1))
      (ifzTTy (isLargeTTy hfd hγ) (app2_fn_ty' fl hsd hγD) (litTy 1))
      (by otype : Tm env Γ (ifzT (isLargeT (fst (div 7 e)) γ) (isLargeT (snd (div 7 e)) γD) (lit 1)))
      (ifzT_congr_c (app2_fn_ty' fl hfd hγ) (isLargeTTy hfd hγ) (app2_fn_ty' fl hsd hγD) (litTy 1) lf)
      (ifzT_congr_a (isLargeTTy hfd hγ) (app2_fn_ty' fl hsd hγD) (isLargeTTy hsd hγD) (litTy 1) ls))
  have hm := disp7Ty (by otype : Tm env Γ (mod 7 e)) Obj.zeroTy hsort Obj.zeroTy Obj.zeroTy Obj.zeroTy htpi Obj.zeroTy
  have hmid := disp7_tag7_congr he Obj.zeroTy hsort Obj.zeroTy Obj.zeroTy Obj.zeroTy htpi Obj.zeroTy
    Obj.zeroTy hsort Obj.zeroTy Obj.zeroTy Obj.zeroTy htpi_r Obj.zeroTy
    (Thm.introH (by otype) fun _ => Thm.refl Obj.zeroTy)
    (Thm.introH (by otype) fun _ => by simpa only [VExpr_lift_nr, obj_simp] using (Thm.refl hsort).weak (A := mod 7 e =ₒ lit 1))
    (Thm.introH (by otype) fun _ => Thm.refl Obj.zeroTy)
    (Thm.introH (by otype) fun _ => Thm.refl Obj.zeroTy)
    (Thm.introH (by otype) fun _ => Thm.refl Obj.zeroTy)
    (Thm.introH (by otype) fun _ => by have h := hi.weak (A := mod 7 e =ₒ lit 5); simpa only [γD, VExpr_lift_nr, obj_simp] using h)
    (Thm.introH (by otype) fun _ => Thm.refl Obj.zeroTy)
  exact Thm.trans (isLargeTTy he hγ) (srecStep_app_ty isLargeStep_ty fl he hγ) (by otype)
    hu (Thm.trans (srecStep_app_ty isLargeStep_ty fl he hγ) hm (by otype) hb hmid)

theorem isLargeT_bvar {i γ : VExpr} (hi : Tm env Γ i) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (bvarE i) γ =ₒ zero) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) hi (litTy 0) (lit_lt (by decide))
  unfold bvarE tagT; rw [lit_zero] at hm ⊢
  orw_ [isLargeT_unfold (by otype) hγ, disp7_0 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm]

theorem isLargeT_bvar_mul {i γ : VExpr} (hi : Tm env Γ i) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (mul (lit 7) i) γ =ₒ zero) := by
  orw_ [← bvarE_eq_mul7 hi, isLargeT_bvar hi hγ]

theorem isLargeT_sort {l γ : VExpr} (hl : Tm env Γ l) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (sortE l) γ =ₒ ifzT (sub (levT l) (lit 1)) zero (lit 1)) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) hl (litTy 1) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) hl (litTy 1) (lit_lt (by decide))
  unfold sortE tagT
  orw_ [isLargeT_unfold (by otype) hγ, disp7_1 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm, hd]

theorem isLargeT_const_p {p γ : VExpr} (hp : Tm env Γ p) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (tagT 7 2 p) γ =ₒ zero) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) hp (litTy 2) (lit_lt (by decide))
  unfold tagT
  orw_ [isLargeT_unfold (by otype) hγ, disp7_2 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm]

theorem isLargeT_const {c ls γ : VExpr} (hc : Tm env Γ c) (hls : Tm env Γ ls) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (constE c ls) γ =ₒ zero) :=
  isLargeT_const_p (by otype : Tm env Γ (pair c ls)) hγ

theorem isLargeT_app {f a γ : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (appE f a) γ =ₒ zero) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair f a)) (litTy 3) (lit_lt (by decide))
  unfold appE tagT
  orw_ [isLargeT_unfold (by otype) hγ, disp7_3 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm]

theorem isLargeT_lam {D b γ : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (lamE D b) γ =ₒ zero) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide))
  unfold lamE tagT
  orw_ [isLargeT_unfold (by otype) hγ, disp7_4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm]

theorem isLargeT_pi {D B γ : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (piE D B) γ =ₒ
      ifzT (sub (flevelT B (S (pair (sub (flevelT D γ) (lit 1)) γ))) (lit 1))
        zero
        (ifzT (isLargeT D γ) (isLargeT B (S (pair (sub (flevelT D γ) (lit 1)) γ))) (lit 1))) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  unfold piE tagT
  orw_ [isLargeT_unfold (by otype) hγ, disp7_5 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm, hd, fst_pair hD hB, snd_pair hD hB]

theorem isLargeT_proj {s i e γ : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (projE s i e) γ =ₒ zero) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair s (pair i e))) (litTy 6) (lit_lt (by decide))
  unfold projE tagT
  orw_ [isLargeT_unfold (by otype) hγ, disp7_6 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm]

private theorem isLargeT_sort_raw {l γ : VExpr} (hl : Tm env Γ l) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (add (mul (lit 7) l) (lit 1)) γ =ₒ ifzT (sub (levT l) (lit 1)) zero (lit 1)) :=
  isLargeT_sort hl hγ
private theorem isLargeT_const_p_raw {p γ : VExpr} (hp : Tm env Γ p) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (add (mul (lit 7) p) (lit 2)) γ =ₒ zero) := isLargeT_const_p hp hγ
private theorem isLargeT_app_raw {f a γ : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (add (mul (lit 7) (pair f a)) (lit 3)) γ =ₒ zero) := isLargeT_app hf ha hγ
private theorem isLargeT_lam_raw {D b γ : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (add (mul (lit 7) (pair D b)) (lit 4)) γ =ₒ zero) := isLargeT_lam hD hb hγ
private theorem isLargeT_pi_raw {D B γ : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (add (mul (lit 7) (pair D B)) (lit 5)) γ =ₒ
      ifzT (sub (flevelT B (S (pair (sub (flevelT D γ) (lit 1)) γ))) (lit 1))
        zero (ifzT (isLargeT D γ) (isLargeT B (S (pair (sub (flevelT D γ) (lit 1)) γ))) (lit 1))) :=
  isLargeT_pi hD hB hγ
private theorem isLargeT_proj_raw {s i e γ : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (add (mul (lit 7) (pair s (pair i e))) (lit 6)) γ =ₒ zero) := isLargeT_proj hs hi he hγ

/-- Helper: weaken a closed theorem to the exact context of an existing theorem `h`. -/
theorem atCtx {A B : VExpr} (_ : Thm env Γ A) (h : Thm env [] B) : Thm env Γ B := h.weak0

theorem flevelT_lift1_at {e k j γ : VExpr} (he : Tm env Γ e) (hk : Tm env Γ k)
    (hj : Tm env Γ j) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (liftT (lit 1) e j) (insLvlT k j γ) =ₒ flevelT e γ) := by
  have h := (flevelT_lift1 (env := env)).weak0 (Γ := Γ)
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE h he) hk) hj) hγ
  onorm_c at s; exact s

/-- `flevelT` commutes with `instT e a j` via `insLvlT`. -/
theorem flevelT_inst_ins_c :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ j, ∀ₒ γ,
      flevelT (instT e a j) γ =ₒ flevelT e (insLvlT (flevelT (liftT j a zero) γ) j γ)) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ a, ∀ₒ j, ∀ₒ γ, flevelT (instT (.bvar 3) a j) γ =ₒ flevelT (.bvar 3) (insLvlT (flevelT (liftT j a zero) γ) j γ))
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    refine Thm.disjEH (by otype) (by otype) (by otype)
      (lt_or_ge (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 1)))
      (fun hlt => by
        onorm_c at hlt ⊢
        have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hlt nthLvlT_insLvlT_lt)
          (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 4)))
          (by otype : Tm env _ (flevelT (liftT (.bvar 2) (.bvar 3) zero) (.bvar 1))))
          (by otype : Tm env _ (.bvar 1))
        onorm_c at s
        orw_ [instT_bvar_lt (by otype) (by otype) (by otype) hlt, flevelT_bvar0, flevelT_bvar0, s.mp hlt])
      (fun hge => by
        onorm_c at hge ⊢
        refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (by otype) hge)
          (fun heq => by
            onorm_c at heq ⊢
            have s := Thm.allE (Thm.allE (Thm.allE (atCtx heq nthLvlT_insLvlT_eq)
              (by otype : Tm env _ (.bvar 3)))
              (by otype : Tm env _ (flevelT (liftT (.bvar 3) (.bvar 4) zero) (.bvar 2))))
              (by otype : Tm env _ (.bvar 2))
            onorm_c at s
            orw_ [← heq, instT_bvar_eq (by otype) (by otype), flevelT_bvar0, s])
          (fun hgt => by
            onorm_c at hgt ⊢
            have hpos := succ_sub_one_of_pos (by otype) (lt_of_le_of_lt Obj.zeroTy (by otype) (by otype) (zero_le (by otype)) hgt)
            have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hgt nthLvlT_insLvlT_ge)
              (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (sub (.bvar 5) (lit 1))))
              (by otype : Tm env _ (flevelT (liftT (.bvar 3) (.bvar 4) zero) (.bvar 2))))
              (by otype : Tm env _ (.bvar 2))
            onorm_c at s
            have hnth := s.mp (le_of_succ_le_succ (by otype) (by otype) (by orw_ [hpos]; exact hgt))
            orw_ [hpos] at hnth
            orw_ [instT_bvar_gt (by otype) (by otype) (by otype) hgt, flevelT_bvar0, flevelT_bvar0, hnth]))
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [instT_sort, flevelT_sort, flevelT_sort]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [instT_const, flevelT_const_p, flevelT_const_p]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c _ih2; ointro_c; ointro_c; ointro_c
    olift_c ih1
    have h1 := Thm.allE (Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at h1
    orw_ [instT_app, flevelT_app, flevelT_app, h1]
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihb; ointro_c; ointro_c; ointro_c
    olift_c ihD; olift_c ihb
    have hD := Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at hD
    have habs := Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hD liftT_liftT_absorb_c)
      (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) Obj.zeroTy) Obj.zeroTy
    onorm_c at habs
    have habs' := (habs.mp (le_refl Obj.zeroTy)).mp (zero_le (by otype))
    let kD' := sub (flevelT (instT (.bvar 6) (.bvar 2) (.bvar 1)) (.bvar 0)) (lit 1)
    have hfl_ext := Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hD flevelT_lift1)
      (by otype : Tm env _ (liftT (.bvar 1) (.bvar 2) zero))) (by otype : Tm env _ kD')) Obj.zeroTy) (by otype : Tm env _ (.bvar 0))
    onorm_c at hfl_ext; orw_ [insLvlT_zero, habs'] at hfl_ext
    have hb := Thm.allE (Thm.allE (Thm.allE ihb (by otype : Tm env _ (.bvar 2))) (STy (by otype : Tm env _ (.bvar 1))))
      (by otype : Tm env _ (S (pair kD' (.bvar 0)))); onorm_c at hb
    orw_ [hfl_ext, insLvlT_succ_cons] at hb
    dsimp only [kD'] at hb
    orw_ [instT_lam, flevelT_lam, flevelT_lam, hb, hD]
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c
    olift_c ihD; olift_c ihB
    have hD := Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at hD
    have habs := Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hD liftT_liftT_absorb_c)
      (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) Obj.zeroTy) Obj.zeroTy
    onorm_c at habs
    have habs' := (habs.mp (le_refl Obj.zeroTy)).mp (zero_le (by otype))
    let kD' := sub (flevelT (instT (.bvar 6) (.bvar 2) (.bvar 1)) (.bvar 0)) (lit 1)
    have hfl_ext := Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hD flevelT_lift1)
      (by otype : Tm env _ (liftT (.bvar 1) (.bvar 2) zero))) (by otype : Tm env _ kD')) Obj.zeroTy) (by otype : Tm env _ (.bvar 0))
    onorm_c at hfl_ext; orw_ [insLvlT_zero, habs'] at hfl_ext
    have hB := Thm.allE (Thm.allE (Thm.allE ihB (by otype : Tm env _ (.bvar 2))) (STy (by otype : Tm env _ (.bvar 1))))
      (by otype : Tm env _ (S (pair kD' (.bvar 0)))); onorm_c at hB
    orw_ [hfl_ext, insLvlT_succ_cons] at hB
    dsimp only [kD'] at hB
    orw_ [instT_forallE, flevelT_forallE, flevelT_forallE, hB, hD]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih; ointro_c; ointro_c; ointro_c
    olift_c ih
    have h1 := Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at h1
    orw_ [instT_proj, flevelT_proj, flevelT_proj, h1]

theorem flevelT_inst_ins_at {e a j γ : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a)
    (hj : Tm env Γ j) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (instT e a j) γ =ₒ flevelT e (insLvlT (flevelT (liftT j a zero) γ) j γ)) := by
  have h := (flevelT_inst_ins_c (env := env)).weak0 (Γ := Γ)
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE h he) ha) hj) hγ
  onorm_c at s; exact s

/-- `isLargeT` is invariant under 1-step lifting `liftT 1 e j` with `insLvlT k j γ`. -/
theorem isLargeT_lift1_c :
    Thm env [] (∀ₒ e, ∀ₒ k, ∀ₒ j, ∀ₒ γ, isLargeT (liftT (lit 1) e j) (insLvlT k j γ) =ₒ isLargeT e γ) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ k, ∀ₒ j, ∀ₒ γ, isLargeT (liftT (lit 1) (.bvar 3) j) (insLvlT k j γ) =ₒ isLargeT (.bvar 3) γ)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    refine Thm.disjEH (by otype) (by otype) (by otype)
      (lt_or_ge (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 1)))
      (fun hlt => by onorm_c at hlt ⊢; orw_ [liftT_bvar_lt (litTy 1) (by otype) (by otype) hlt, isLargeT_bvar_mul, isLargeT_bvar_mul])
      (fun hge => by onorm_c at hge ⊢; orw_ [liftT_bvar_ge (litTy 1) (by otype) (by otype) hge, isLargeT_bvar_mul, isLargeT_bvar_mul])
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_sort, isLargeT_sort_raw, isLargeT_sort_raw]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_const, isLargeT_const_p_raw, isLargeT_const_p_raw]
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c; ointro_c; ointro_c
    orw_ [liftT_app, isLargeT_app_raw, isLargeT_app_raw]
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c; ointro_c; ointro_c
    orw_ [liftT_lam, isLargeT_lam_raw, isLargeT_lam_raw]
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c
    olift_c ihD; olift_c ihB
    have hD := Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at hD
    have hB := Thm.allE (Thm.allE (Thm.allE ihB (by otype : Tm env _ (.bvar 2))) (STy (by otype : Tm env _ (.bvar 1))))
      (by otype : Tm env _ (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0)))); onorm_c at hB
    orw_ [insLvlT_succ_cons] at hB
    have hfl0 := atCtx hD flevelT_lift1
    have hflD := Thm.allE (Thm.allE (Thm.allE (Thm.allE hfl0 (by otype : Tm env _ (.bvar 6)))
      (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at hflD
    have hflB := Thm.allE (Thm.allE (Thm.allE (Thm.allE hfl0 (by otype : Tm env _ (.bvar 5)))
      (by otype : Tm env _ (.bvar 2))) (STy (by otype : Tm env _ (.bvar 1))))
      (by otype : Tm env _ (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0)))); onorm_c at hflB
    orw_ [insLvlT_succ_cons] at hflB
    orw_ [liftT_forallE, isLargeT_pi_raw, isLargeT_pi_raw, hflD, hflB, hD, hB]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ih; ointro_c; ointro_c; ointro_c
    orw_ [liftT_proj, isLargeT_proj_raw, isLargeT_proj_raw]

theorem isLargeT_lift1_zero {e k γ : VExpr} (he : Tm env Γ e) (hk : Tm env Γ k) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (liftT (lit 1) e zero) (S (pair k γ)) =ₒ isLargeT e γ) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_lift1_c (env := env)).weak0 he) hk) Obj.zeroTy) hγ
  onorm_c at s; orw_ [insLvlT_zero hk hγ] at s; exact s

/-- `isLargeT` commutes with `instT e a j` when `isLargeT a γ = 0` (which holds for every
well-typed term `a` in `BDefEq natEnv`). -/
theorem isLargeT_inst_c :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ j, ∀ₒ γ, isLargeT (liftT j a zero) γ =ₒ zero →ₒ
      isLargeT (instT e a j) γ =ₒ isLargeT e (insLvlT (flevelT (liftT j a zero) γ) j γ)) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ a, ∀ₒ j, ∀ₒ γ, isLargeT (liftT j a zero) γ =ₒ zero →ₒ
      isLargeT (instT (.bvar 3) a j) γ =ₒ isLargeT (.bvar 3) (insLvlT (flevelT (liftT j a zero) γ) j γ))
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hsm
    refine Thm.disjEH (by otype) (by otype) (by otype)
      (lt_or_ge (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 2)))
      (fun hlt => by
        onorm_c at hlt ⊢
        orw_ [instT_bvar_lt (by otype) (by otype) (by otype) hlt, isLargeT_bvar_mul, isLargeT_bvar_mul])
      (fun hge => by
        olift_c hsm; onorm_c at hge ⊢
        refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (by otype) hge)
          (fun heq => by
            olift_c hsm; onorm_c at heq ⊢
            orw_ [← heq, instT_bvar_eq (by otype) (by otype), isLargeT_bvar_mul, hsm])
          (fun hgt => by
            onorm_c at hgt ⊢
            orw_ [instT_bvar_gt (by otype) (by otype) (by otype) hgt, isLargeT_bvar_mul, isLargeT_bvar_mul]))
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _hsm
    orw_ [instT_sort, isLargeT_sort_raw, isLargeT_sort_raw]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _hsm
    orw_ [instT_const, isLargeT_const_p_raw, isLargeT_const_p_raw]
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c; ointro_c; ointro_c; ointro_c _hsm
    orw_ [instT_app, isLargeT_app_raw, isLargeT_app_raw]
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c; ointro_c; ointro_c; ointro_c _hsm
    orw_ [instT_lam, isLargeT_lam_raw, isLargeT_lam_raw]
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c; ointro_c hsm
    olift_c ihD; olift_c ihB
    have hD := (Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))); onorm_c at hD
    have hD' := hD.mp hsm
    have hfl0 := atCtx hD' flevelT_inst_ins_c
    have hflD := Thm.allE (Thm.allE (Thm.allE (Thm.allE hfl0 (by otype : Tm env _ (.bvar 7)))
      (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1)); onorm_c at hflD
    have habs := Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hD' liftT_liftT_absorb_c)
      (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))) Obj.zeroTy) Obj.zeroTy
    onorm_c at habs
    have habs' := (habs.mp (le_refl Obj.zeroTy)).mp (zero_le (by otype))
    let kD' := sub (flevelT (instT (.bvar 7) (.bvar 3) (.bvar 2)) (.bvar 1)) (lit 1)
    have hsm_ext := Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hD' isLargeT_lift1_c)
      (by otype : Tm env _ (liftT (.bvar 2) (.bvar 3) zero))) (by otype : Tm env _ kD')) Obj.zeroTy) (by otype : Tm env _ (.bvar 1))
    onorm_c at hsm_ext; orw_ [insLvlT_zero, habs', hsm] at hsm_ext
    have hfl_ext := Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hD' flevelT_lift1)
      (by otype : Tm env _ (liftT (.bvar 2) (.bvar 3) zero))) (by otype : Tm env _ kD')) Obj.zeroTy) (by otype : Tm env _ (.bvar 1))
    onorm_c at hfl_ext; orw_ [insLvlT_zero, habs'] at hfl_ext
    have hB := Thm.allE (Thm.allE (Thm.allE ihB (by otype : Tm env _ (.bvar 3))) (STy (by otype : Tm env _ (.bvar 2))))
      (by otype : Tm env _ (S (pair kD' (.bvar 1)))); onorm_c at hB
    have hB' := hB.mp hsm_ext
    orw_ [hfl_ext, insLvlT_succ_cons] at hB'
    have hflB := Thm.allE (Thm.allE (Thm.allE (Thm.allE hfl0 (by otype : Tm env _ (.bvar 6)))
      (by otype : Tm env _ (.bvar 3))) (STy (by otype : Tm env _ (.bvar 2))))
      (by otype : Tm env _ (S (pair kD' (.bvar 1)))); onorm_c at hflB
    orw_ [hfl_ext, insLvlT_succ_cons] at hflB
    dsimp only [kD'] at hB' hflB
    orw_ [instT_forallE, isLargeT_pi_raw, isLargeT_pi_raw, hflB, hB', hD', hflD]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ih; ointro_c; ointro_c; ointro_c; ointro_c _hsm
    orw_ [instT_proj, isLargeT_proj_raw, isLargeT_proj_raw]

theorem isLargeT_inst_zero {e a γ : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a) (hγ : Tm env Γ γ)
    (hsm : Thm env Γ (isLargeT a γ =ₒ zero)) :
    Thm env Γ (isLargeT (instT e a zero) γ =ₒ isLargeT e (S (pair (flevelT a γ) γ))) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_inst_c (env := env)).weak0 he) ha) Obj.zeroTy) hγ
  onorm_c at s
  orw_ [liftT_zero_n ha Obj.zeroTy, insLvlT_zero (by otype) hγ] at s
  exact s.mp hsm

end IsLargeLemmas

end Incomplete.RealizeObj
