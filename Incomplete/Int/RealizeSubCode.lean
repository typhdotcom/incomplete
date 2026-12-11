module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.RealizeTarget

/-!
# Target Code-Substitution Laws and `BInhabT` Combinators (`RealizeSubCode`)

Provides outermost-first `subCodeT ρ k t`, `CtxNatCodeT`, `BInhabT` combinators,
`instArgsT` distributivity, `ok_exists`-based `BInhabT_pr_eq`, and all 7 unconditional
`subCodeT` laws (`zero`, `cons`, `bvar`, `const`, `app`, `lam`, `inst0`, `lift1`, `cons_lift1`).
-/

@[expose] public section

namespace Incomplete.RealizeObj
open Lean4Lean
open Obj hiding tlL appT appT_liftN appT_inst
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct
  FriedmanObj FriedmanCtx FriedmanSound Realize EvalPR EvalLaws EvalClose

attribute [local irreducible] krRzT flevelT nthLvlT nthExprT nthBvarT instL1T
  extSt liftListT instListT isLargeT
  krPiPropSmallT krPiPropLargeT rzPiSmallT rzPiLargeT
  krT rzT krLevelT packSt stγ stK stR stV stSh
  NoLargeSortT isLargeFamT okTyT lsPosT HygieneT
  evTmplCode appTTmplCode eqNTmplCode lamTTmplCode
  evalTTmplCode instTTmplCode liftTTmplCode bvarETmplCode constETmplCode leqS1TmplCode

section Helpers
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

private theorem osymm {Δ : List VExpr} {a b : VExpr}
    (h : Thm env Δ (a =ₒ b)) (ha : Tm env Δ a := by otype) (hb : Tm env Δ b := by otype) :
    Thm env Δ (b =ₒ a) := Thm.symm ha hb h

private theorem otrans {Δ : List VExpr} {a b c : VExpr}
    (h1 : Thm env Δ (a =ₒ b)) (h2 : Thm env Δ (b =ₒ c))
    (ha : Tm env Δ a := by otype) (hb : Tm env Δ b := by otype) (hc : Tm env Δ c := by otype) :
    Thm env Δ (a =ₒ c) := Thm.trans ha hb hc h1 h2

private theorem snd_lt_succ_pair {Δ : List VExpr} {p : VExpr} (hp : Tm env Δ p) :
    Thm env Δ (snd p <ₒ S (pair (fst p) (snd p))) := by
  have h1 : Thm env Δ (snd p <ₒ S p) :=
    Obj.lt_of_le_of_lt (by otype) hp (STy hp) (Obj.snd_le hp) (lt_succ hp)
  orw_ [Obj.pair_fst_snd hp]; exact h1

theorem instTTy {Δ : List VExpr} {e a k : VExpr}
    (he : Tm env Δ e) (ha : Tm env Δ a) (hk : Tm env Δ k) :
    Tm env Δ (instT e a k) := by otype

theorem liftTTy {Δ : List VExpr} {m e k : VExpr}
    (hm : Tm env Δ m) (he : Tm env Δ e) (hk : Tm env Δ k) :
    Tm env Δ (liftT m e k) := by otype

theorem litTTy {Δ : List VExpr} {v : VExpr} (hv : Tm env Δ v) : Tm env Δ (litT v) := by otype

theorem numTTy {Δ : List VExpr} (n : Nat) : Tm env Δ (numT n) := by otype

theorem pairTy {Δ : List VExpr} {a b : VExpr} (ha : Tm env Δ a) (hb : Tm env Δ b) : Tm env Δ (pair a b) := by otype

end Helpers

/-! ### Part 3: Outermost-First `subCodeT` and Unconditional Code-Substitution Laws -/

noncomputable def subCodeBody : VExpr :=
  ifzT (.bvar 1) (snd (.bvar 0))
    (instTT (.app (.app (.bvar 2) (tlL (.bvar 1))) (pair (S (fst (.bvar 0))) (snd (.bvar 0))))
            (hdL (.bvar 1)) (litT (fst (.bvar 0))))

noncomputable def subCodeStep : VExpr := .lam fn2Ty (.lam nat (.lam nat subCodeBody))

/-- Outermost-first target-code substitution:
`subCodeT zero k t = t` and
`subCodeT (S (pair r ρ)) k t = instTT (subCodeT ρ (S k) t) r (litT k)`. -/
noncomputable def subCodeT (ρ k t : VExpr) : VExpr := srecFn subCodeStep ρ (pair k t)

/-- Every entry `r` of target-code list `ρ` has `BDeriv natT Δ r r natCode`. -/
noncomputable def CtxNatCodeT (Δ ρ : VExpr) : VExpr :=
  ∀ₒ i, i <ₒ lenListT ρ.lift →ₒ BDeriv natT Δ.lift (nthExprT i ρ.lift zero) (nthExprT i ρ.lift zero) natCode

section SubCodeSimpTy

private theorem inert_subCodeStep : Inert subCodeStep :=
  inert_of_lift1_eq (by
    simp only [subCodeStep, subCodeBody, VExpr.liftN, inert_fn2Ty.liftN, obj_simp,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem subCodeT_liftN {ρ k t : VExpr} {m j : Nat} :
    (subCodeT ρ k t).liftN m j = subCodeT (ρ.liftN m j) (k.liftN m j) (t.liftN m j) := by
  simp only [subCodeT, srecFn_liftN inert_subCodeStep, pair_liftN_nr]

@[obj_simp] theorem subCodeT_inst {ρ k t x : VExpr} {j : Nat} :
    (subCodeT ρ k t).inst x j = subCodeT (ρ.inst x j) (k.inst x j) (t.inst x j) := by
  simp only [subCodeT, srecFn_inst inert_subCodeStep, pair_inst_nr]

@[obj_simp] theorem CtxNatCodeT_liftN {Δ ρ : VExpr} {m j : Nat} :
    (CtxNatCodeT Δ ρ).liftN m j = CtxNatCodeT (Δ.liftN m j) (ρ.liftN m j) := by
  simp only [CtxNatCodeT, obj_simp, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem CtxNatCodeT_inst {Δ ρ x : VExpr} {j : Nat} :
    (CtxNatCodeT Δ ρ).inst x j = CtxNatCodeT (Δ.inst x j) (ρ.inst x j) := by
  simp only [CtxNatCodeT, obj_simp, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, ite_true]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

private theorem subCodeBody_ty {Δ : List VExpr} : Tm env (nat :: nat :: fn2Ty :: Δ) subCodeBody := by
  unfold subCodeBody
  exact ifzTTy (by otype) (by otype) (instTTTy (app2_bvar2_ty (by otype) (by otype)) (by otype) (by otype))

private theorem subCodeStep_ty : env.HasType [] subCodeStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT subCodeBody_ty))

theorem subCodeTTy {ρ k t : VExpr} (hρ : Tm env Γ ρ) (hk : Tm env Γ k) (ht : Tm env Γ t) :
    Tm env Γ (subCodeT ρ k t) :=
  srecFn_ty subCodeStep_ty hρ (by otype)

theorem CtxNatCodeTTy {Δ ρ : VExpr} (hΔ : Tm env Γ Δ) (hρ : Tm env Γ ρ) :
    env.HasType Γ (CtxNatCodeT Δ ρ) (.sort .zero) := by
  unfold CtxNatCodeT; otype

end Ty

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine subCodeTTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine CtxNatCodeTTy ?_ ?_) <;> otype))

end SubCodeSimpTy

section SubCodeLaws
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 600000

private theorem instTT_congr1 {a1 a2 b c : VExpr} (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2)
    (hb : Tm env Γ b) (hc : Tm env Γ c) (h : Thm env Γ (a1 =ₒ a2)) :
    Thm env Γ (instTT a1 b c =ₒ instTT a2 b c) := by
  orw_ [h]

private theorem subCodeBody_inst_red {f ρ p : VExpr} :
    ((subCodeBody.inst f 2).inst ρ 1).inst p 0 =
      ifzT ρ (snd p) (instTT (.app (.app f (tlL ρ)) (pair (S (fst p)) (snd p))) (hdL ρ) (litT (fst p))) := by
  simp only [subCodeBody, obj_simp, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, ite_true, ite_false, inst_lift]

theorem subCodeT_unfold {ρ k t : VExpr} (hρ : Tm env Γ ρ) (hk : Tm env Γ k) (ht : Tm env Γ t) :
    Thm env Γ (subCodeT ρ k t =ₒ ifzT ρ t (instTT (subCodeT (tlL ρ) (S k) t) (hdL ρ) (litT k))) := by
  have hext : ∀ {Δ : List VExpr} {f g e p : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ p →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ p', .app (.app f.lift.lift e') p' =ₒ .app (.app g.lift.lift e') p') →
      Thm env Δ (.app (.app (.app subCodeStep f) e) p =ₒ .app (.app (.app subCodeStep g) e) p) := by
    intro Δ f g e p hf hg he hp hagree
    have bf := beta_srecFn subCodeBody_ty hf he hp; rw [subCodeBody_inst_red] at bf
    have bg := beta_srecFn subCodeBody_ty hg he hp; rw [subCodeBody_inst_red] at bg
    have hstf := srecStep_app_ty subCodeStep_ty hf he hp
    have hstg := srecStep_app_ty subCodeStep_ty hg he hp
    have hif1 : Tm env Δ (ifzT e (snd p) (instTT (.app (.app f (tlL e)) (pair (S (fst p)) (snd p))) (hdL e) (litT (fst p)))) :=
      ifzTTy he (by otype) (instTTTy (app2_fn_ty' hf (by otype) (by otype)) (by otype) (by otype))
    have hif2 : Tm env Δ (ifzT e (snd p) (instTT (.app (.app g (tlL e)) (pair (S (fst p)) (snd p))) (hdL e) (litT (fst p)))) :=
      ifzTTy he (by otype) (instTTTy (app2_fn_ty' hg (by otype) (by otype)) (by otype) (by otype))
    have hmid : Thm env Δ (ifzT e (snd p) (instTT (.app (.app f (tlL e)) (pair (S (fst p)) (snd p))) (hdL e) (litT (fst p))) =ₒ
        ifzT e (snd p) (instTT (.app (.app g (tlL e)) (pair (S (fst p)) (snd p))) (hdL e) (litT (fst p)))) := by
      refine cases_zero_succ he (EqNTy hif1 hif2) ?_ ?_
      · ointro_c hz
        have he1 : Tm env ((e =ₒ zero) :: Δ) e.lift := by otype
        have hsnd1 : Tm env ((e =ₒ zero) :: Δ) (snd p.lift) := by otype
        have hf1 : env.HasType ((e =ₒ zero) :: Δ) f.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf.weak (B := e =ₒ zero)
        have hg1 : env.HasType ((e =ₒ zero) :: Δ) g.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hg.weak (B := e =ₒ zero)
        have hft : Tm env ((e =ₒ zero) :: Δ) (instTT (.app (.app f.lift (tlL e.lift)) (pair (S (fst p.lift)) (snd p.lift))) (hdL e.lift) (litT (fst p.lift))) :=
          instTTTy (app2_fn_ty' hf1 (by otype) (by otype)) (by otype) (by otype)
        have hgt : Tm env ((e =ₒ zero) :: Δ) (instTT (.app (.app g.lift (tlL e.lift)) (pair (S (fst p.lift)) (snd p.lift))) (hdL e.lift) (litT (fst p.lift))) :=
          instTTTy (app2_fn_ty' hg1 (by otype) (by otype)) (by otype) (by otype)
        exact Thm.trans (ifzTTy he1 hsnd1 hft) hsnd1 (ifzTTy he1 hsnd1 hgt)
          (ifzT_eq_zero he1 hsnd1 hft hz)
          (Thm.symm (ifzTTy he1 hsnd1 hgt) hsnd1 (ifzT_eq_zero he1 hsnd1 hgt hz))
      · ointro_c; ointro_c hS; olift_c hagree
        have he2 : Tm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) e.lift.lift := by otype
        have hsnd2 : Tm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (snd p.lift.lift) := by otype
        have hm2 : Tm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (.bvar 1) := by otype
        have hf2 : env.HasType ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) f.lift.lift fn2Ty := by
          simpa only [inert_fn2Ty.liftN, VExpr.lift] using (hf.weak (B := nat)).weak (B := e.lift =ₒ S (.bvar 0))
        have hg2 : env.HasType ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) g.lift.lift fn2Ty := by
          simpa only [inert_fn2Ty.liftN, VExpr.lift] using (hg.weak (B := nat)).weak (B := e.lift =ₒ S (.bvar 0))
        ohave htl_lt : (tlL e.lift.lift <ₒ e.lift.lift) := by
          orw_ [hS]; unfold tlL; orw_ [sub_one_succ (by otype)]
          exact Obj.lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (lt_succ (by otype))
        have hrec := agree_at (by otype : Tm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (tlL e.lift.lift))
          (by otype : Tm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (pair (S (fst p.lift.lift)) (snd p.lift.lift))) hagree htl_lt
        have hft : Tm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (instTT (.app (.app f.lift.lift (tlL e.lift.lift)) (pair (S (fst p.lift.lift)) (snd p.lift.lift))) (hdL e.lift.lift) (litT (fst p.lift.lift))) :=
          instTTTy (app2_fn_ty' hf2 (by otype) (by otype)) (by otype) (by otype)
        have hgt : Tm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (instTT (.app (.app g.lift.lift (tlL e.lift.lift)) (pair (S (fst p.lift.lift)) (snd p.lift.lift))) (hdL e.lift.lift) (litT (fst p.lift.lift))) :=
          instTTTy (app2_fn_ty' hg2 (by otype) (by otype)) (by otype) (by otype)
        have hinst : Thm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ)
            (instTT (.app (.app f.lift.lift (tlL e.lift.lift)) (pair (S (fst p.lift.lift)) (snd p.lift.lift))) (hdL e.lift.lift) (litT (fst p.lift.lift)) =ₒ
             instTT (.app (.app g.lift.lift (tlL e.lift.lift)) (pair (S (fst p.lift.lift)) (snd p.lift.lift))) (hdL e.lift.lift) (litT (fst p.lift.lift))) :=
          instTT_congr1 (app2_fn_ty' hf2 (by otype) (by otype)) (app2_fn_ty' hg2 (by otype) (by otype)) (by otype) (by otype) hrec
        exact Thm.trans (ifzTTy he2 hsnd2 hft) hft (ifzTTy he2 hsnd2 hgt)
          (ifzT_eq_succ he2 hm2 hsnd2 hft hS)
          (Thm.trans hft hgt (ifzTTy he2 hsnd2 hgt) hinst
            (Thm.symm (ifzTTy he2 hsnd2 hgt) hgt (ifzT_eq_succ he2 hm2 hsnd2 hgt hS)))
    exact Thm.trans hstf hif1 hstg bf (Thm.trans hif1 hif2 hstg hmid (Thm.symm hstg hif2 bg))
  have huf := srecFn_unfold inert_subCodeStep subCodeStep_ty hext hρ (by otype : Tm env Γ (pair k t))
  have hlam : env.HasType Γ (srecFnLam subCodeStep) fn2Ty := srecFnLam_ty subCodeStep_ty
  have b1 := beta_srecFn subCodeBody_ty hlam hρ (by otype : Tm env Γ (pair k t)); rw [subCodeBody_inst_red] at b1
  have hst := srecStep_app_ty subCodeStep_ty hlam hρ (by otype : Tm env Γ (pair k t))
  have hif_l : Tm env Γ (ifzT ρ (snd (pair k t)) (instTT (.app (.app (srecFnLam subCodeStep) (tlL ρ)) (pair (S (fst (pair k t))) (snd (pair k t)))) (hdL ρ) (litT (fst (pair k t))))) :=
    ifzTTy hρ (by otype) (instTTTy (app2_fn_ty' hlam (by otype) (by otype)) (by otype) (by otype))
  have huf2 := Thm.trans (subCodeTTy hρ hk ht) hst hif_l huf b1
  have happ := srecLam_app inert_subCodeStep subCodeStep_ty (by otype : Tm env Γ (tlL ρ)) (by otype : Tm env Γ (pair (S (fst (pair k t))) (snd (pair k t))))
  have hfst := fst_pair hk ht; have hsnd := snd_pair hk ht
  have hlam_app : Tm env Γ (.app (.app (srecFnLam subCodeStep) (tlL ρ)) (pair (S (fst (pair k t))) (snd (pair k t)))) :=
    app2_fn_ty' hlam (by otype) (by otype)
  have hsrec_app : Tm env Γ (srecFn subCodeStep (tlL ρ) (pair (S (fst (pair k t))) (snd (pair k t)))) :=
    srecFn_ty subCodeStep_ty (by otype) (by otype)
  have hsub : Thm env Γ (.app (.app (srecFnLam subCodeStep) (tlL ρ)) (pair (S (fst (pair k t))) (snd (pair k t))) =ₒ subCodeT (tlL ρ) (S k) t) := by
    have hsub1 : Thm env Γ (subCodeT (tlL ρ) (S (fst (pair k t))) (snd (pair k t)) =ₒ subCodeT (tlL ρ) (S k) t) := by
      orw_ [hfst, hsnd]
    exact Thm.trans hlam_app hsrec_app (subCodeTTy (by otype) (STy hk) ht) happ hsub1
  have hif : Thm env Γ (ifzT ρ (snd (pair k t)) (instTT (.app (.app (srecFnLam subCodeStep) (tlL ρ)) (pair (S (fst (pair k t))) (snd (pair k t)))) (hdL ρ) (litT (fst (pair k t)))) =ₒ
      ifzT ρ t (instTT (subCodeT (tlL ρ) (S k) t) (hdL ρ) (litT k))) :=
    ifzT_congr hρ (by otype) ht (instTTTy hlam_app (by otype) (by otype)) (by otype)
      hsnd (by orw_ [hsub, hfst])
  exact Thm.trans (subCodeTTy hρ hk ht) hif_l (by otype) huf2 hif

attribute [local irreducible] subCodeT

theorem subCodeT_zero {k t : VExpr} (hk : Tm env Γ k) (ht : Tm env Γ t) :
    Thm env Γ (subCodeT zero k t =ₒ t) := by
  orw_ [subCodeT_unfold Obj.zeroTy hk ht, ifzT_zero]

theorem subCodeT_cons {r ρ k t : VExpr} (hr : Tm env Γ r) (hρ : Tm env Γ ρ) (hk : Tm env Γ k) (ht : Tm env Γ t) :
    Thm env Γ (subCodeT (S (pair r ρ)) k t =ₒ instTT (subCodeT ρ (S k) t) r (litT k)) := by
  orw_ [subCodeT_unfold (by otype) hk ht, ifzT_succ, hdL_cons hr hρ, tlL_cons hr hρ]

theorem liftT_subCodeT_c :
    Thm env [] (∀ₒ ρ, ∀ₒ m, ∀ₒ j, ∀ₒ k, ∀ₒ t,
      liftT m (subCodeT ρ k t) j =ₒ subCodeT (liftListT m j ρ) k (liftT m t j)) := by
  refine Thm.sind (P := ∀ₒ m, ∀ₒ j, ∀ₒ k, ∀ₒ t,
      liftT m (subCodeT (.bvar 4) k t) j =ₒ subCodeT (liftListT m j (.bvar 4)) k (liftT m t j)) (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c
  -- ctx: 0: t, 1: k, 2: j, 3: m, 4: ih, 5: ρ
  refine cases_zero_succ (by otype : Tm env _ (.bvar 5)) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, subCodeT_zero, liftListT_zero, subCodeT_zero]
  · ointro_c; ointro_c hS; olift_c ih
    ohave hρp : (.bvar 7 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by orw_ [hS, Obj.pair_fst_snd]
    ohave hlt : (snd (.bvar 1) <ₒ .bvar 7) := by
      orw_ [hS]; exact Obj.lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (lt_succ (by otype))
    have s1 := Thm.allE ih (by otype : Tm env _ (snd (.bvar 1))); onorm_c at s1
    have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (s1.mp hlt)
      (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))) (STy (by otype : Tm env _ (.bvar 3)))) (by otype : Tm env _ (.bvar 2))
    onorm_c at s
    ohave hlit : (liftT (.bvar 5) (litT (.bvar 3)) (.bvar 4) =ₒ litT (.bvar 3)) :=
      Obj.liftT_litT (by otype) (by otype) (by otype)
    orw_ [hρp, subCodeT_cons, liftListT_cons, subCodeT_cons, liftT_instTT, s, hlit]

theorem liftT_subCodeT {ρ m j k t : VExpr}
    (hρ : Tm env Γ ρ) (hm : Tm env Γ m) (hj : Tm env Γ j) (hk : Tm env Γ k) (ht : Tm env Γ t) :
    Thm env Γ (liftT m (subCodeT ρ k t) j =ₒ subCodeT (liftListT m j ρ) k (liftT m t j)) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (liftT_subCodeT_c (env := env)).weak0 hρ) hm) hj) hk) ht
  onorm_c at s; exact s

theorem CtxNatCodeT_zero {Δ : VExpr} (hΔ : Tm env Γ Δ) : Thm env Γ (CtxNatCodeT Δ zero) := by
  unfold CtxNatCodeT; ointro_c; ointro_c hlt
  orw_ [lenListT_zero] at hlt
  exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)

theorem CtxNatCodeT_cons {Δ r ρ : VExpr} (hΔ : Tm env Γ Δ) (hr : Tm env Γ r) (hρ : Tm env Γ ρ)
    (hdr : Thm env Γ (BDeriv natT Δ r r natCode)) (hc : Thm env Γ (CtxNatCodeT Δ ρ)) :
    Thm env Γ (CtxNatCodeT Δ (S (pair r ρ))) := by
  unfold CtxNatCodeT; ointro_c; ointro_c hlt
  refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
  · ointro_c hi0; olift_c hdr
    orw_ [hi0, nthExprT_zero_cons]; exact hdr
  · ointro_c; ointro_c hiS; olift_c hlt; olift_c hc
    orw_ [hiS, lenListT_cons] at hlt
    have hlt' := le_of_succ_le_succ (by otype) (by otype) hlt
    have s := Thm.allE hc (by otype : Tm env _ (.bvar 1)); onorm_c at s
    orw_ [hiS, nthExprT_succ_cons]; exact s.mp hlt'

theorem CtxNatCodeT_tail {Δ r ρ : VExpr}
    (hc : Thm env Γ (CtxNatCodeT Δ (S (pair r ρ))))
    (hΔ : Tm env Γ Δ := by otype) (hr : Tm env Γ r := by otype) (hρ : Tm env Γ ρ := by otype) :
    Thm env Γ (CtxNatCodeT Δ ρ) := by
  unfold CtxNatCodeT at hc ⊢; ointro_c; ointro_c hlt; olift_c hc
  have s := Thm.allE hc (STy (by otype : Tm env _ (.bvar 1))); onorm_c at s
  orw_ [lenListT_cons, nthExprT_succ_cons] at s
  exact s.mp (succ_le_succ (by otype) (by otype) hlt)

theorem CtxNatCodeT_head {Δ r ρ : VExpr}
    (hc : Thm env Γ (CtxNatCodeT Δ (S (pair r ρ))))
    (hΔ : Tm env Γ Δ := by otype) (hr : Tm env Γ r := by otype) (hρ : Tm env Γ ρ := by otype) :
    Thm env Γ (BDeriv natT Δ r r natCode) := by
  unfold CtxNatCodeT at hc
  have s := Thm.allE hc Obj.zeroTy; onorm_c at s
  orw_ [lenListT_cons, nthExprT_zero_cons] at s
  exact s.mp (succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype)))

private theorem CtxNatCodeT_weak1_c :
    Thm env [] (∀ₒ ρ, ∀ₒ Δ, ∀ₒ D, CtxNatCodeT Δ ρ →ₒ CtxNatCodeT (S (pair D Δ)) (liftListT (lit 1) zero ρ)) := by
  refine Thm.sind (P := ∀ₒ Δ, ∀ₒ D, CtxNatCodeT Δ (.bvar 2) →ₒ CtxNatCodeT (S (pair D Δ)) (liftListT (lit 1) zero (.bvar 2))) (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c hc
  -- ctx: 0: hc, 1: D, 2: Δ, 3: ih, 4: ρ
  refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, liftListT_zero]; exact CtxNatCodeT_zero (by otype)
  · ointro_c; ointro_c hS; olift_c ih; olift_c hc
    ohave hρp : (.bvar 6 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by orw_ [hS, Obj.pair_fst_snd]
    orw_ [hρp] at hc; orw_ [hρp]
    have hhd := CtxNatCodeT_head hc
    have htl := CtxNatCodeT_tail hc
    ohave hlt : (snd (.bvar 1) <ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) :=
      snd_lt_succ_pair (by otype : Tm env _ (.bvar 1))
    orw_ [← hρp] at hlt
    have s1 := Thm.allE ih (by otype : Tm env _ (snd (.bvar 1))); onorm_c at s1
    have s2 := Thm.allE (Thm.allE (s1.mp hlt) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)); onorm_c at s2
    have hrec := s2.mp htl
    have hw := bcongr_ty lift1_natCode (bweak1_cons (.bvar 3) (by otype) (by otype) (by otype) (by otype) natCodeTy hhd)
    orw_ [liftListT_cons]
    exact CtxNatCodeT_cons (by otype) (by otype) (by otype) hw hrec

theorem CtxNatCodeT_weak1 {Δ D ρ : VExpr} (hΔ : Tm env Γ Δ) (hD : Tm env Γ D) (hρ : Tm env Γ ρ)
    (hc : Thm env Γ (CtxNatCodeT Δ ρ)) :
    Thm env Γ (CtxNatCodeT (S (pair D Δ)) (liftListT (lit 1) zero ρ)) := by
  have s := Thm.allE (Thm.allE (Thm.allE (CtxNatCodeT_weak1_c (env := env)).weak0 hρ) hΔ) hD
  onorm_c at s; exact s.mp hc

/-- Target typing of `subCodeT ρ k t`: under `CtxNatCodeT Δ ρ` and `t : natCode`, `subCodeT ρ k t : natCode`. -/
theorem BDeriv_subCodeT_ty_c :
    Thm env [] (∀ₒ ρ, ∀ₒ Δ, ∀ₒ k, ∀ₒ t,
      CtxNatCodeT Δ ρ →ₒ BDeriv natT Δ t t natCode →ₒ BDeriv natT Δ (subCodeT ρ k t) (subCodeT ρ k t) natCode) := by
  refine Thm.sind (P := ∀ₒ Δ, ∀ₒ k, ∀ₒ t,
      CtxNatCodeT Δ (.bvar 3) →ₒ BDeriv natT Δ t t natCode →ₒ
        BDeriv natT Δ (subCodeT (.bvar 3) k t) (subCodeT (.bvar 3) k t) natCode) (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hc; ointro_c hdt
  -- ctx: 0: hdt, 1: hc, 2: t, 3: k, 4: Δ, 5: ih, 6: ρ
  refine cases_zero_succ (by otype : Tm env _ (.bvar 6)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hdt; orw_ [hz, subCodeT_zero]; exact hdt
  · ointro_c; ointro_c hS; olift_c ih; olift_c hc; olift_c hdt
    ohave hρp : (.bvar 8 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by orw_ [hS, Obj.pair_fst_snd]
    orw_ [hρp] at hc; orw_ [hρp]
    have hhd := CtxNatCodeT_head hc
    have htl := CtxNatCodeT_tail hc
    ohave hlt : (snd (.bvar 1) <ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) :=
      snd_lt_succ_pair (by otype : Tm env _ (.bvar 1))
    orw_ [← hρp] at hlt
    have s1 := Thm.allE ih (by otype : Tm env _ (snd (.bvar 1))); onorm_c at s1
    have s2 := Thm.allE (Thm.allE (Thm.allE (s1.mp hlt) (by otype : Tm env _ (.bvar 6))) (STy (by otype : Tm env _ (.bvar 5)))) (by otype : Tm env _ (.bvar 4))
    onorm_c at s2
    have hrec := (s2.mp htl).mp hdt
    orw_ [subCodeT_cons]
    exact BDeriv_instTT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      hrec hhd (BDeriv_litT_ty (by otype) (by otype))

theorem BDeriv_subCodeT_ty {Δ ρ k t : VExpr}
    (hΔ : Tm env Γ Δ) (hρ : Tm env Γ ρ) (hk : Tm env Γ k) (ht : Tm env Γ t)
    (hc : Thm env Γ (CtxNatCodeT Δ ρ)) (hdt : Thm env Γ (BDeriv natT Δ t t natCode)) :
    Thm env Γ (BDeriv natT Δ (subCodeT ρ k t) (subCodeT ρ k t) natCode) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (BDeriv_subCodeT_ty_c (env := env)).weak0 hρ) hΔ) hk) ht
  onorm_c at s; exact (s.mp hc).mp hdt

/-! ### Closed Theorem Lifting into `BInhabT` & `ok_exists` PR Equality -/

/-- Weakening of `BInhabT` by pushing one domain `D` onto the target context. -/
theorem BInhabT_weak1_cons {Δ D P : VExpr}
    (hΔ : Tm env Γ Δ) (hD : Tm env Γ D) (hP : Tm env Γ P)
    (h : Thm env Γ (BInhabT Δ P)) :
    Thm env Γ (BInhabT (S (pair D Δ)) (liftT (lit 1) P zero)) := by
  unfold BInhabT at h
  refine Thm.exEHT (by otype) (by otype) h fun _ hdp => ?_
  have wk2 : ∀ {X : VExpr}, Tm env Γ X → Tm env (BDeriv natT Δ.lift (.bvar 0) (.bvar 0) P.lift :: nat :: Γ) (X.liftN 2 0) :=
    fun hX => by simpa only [VExpr.lift, VExpr.liftN_liftN] using weakNat (weakNat hX)
  have hΔ2 := wk2 hΔ; have hD2 := wk2 hD; have hP2 := wk2 hP
  have hdp2 : Thm env (BDeriv natT Δ.lift (.bvar 0) (.bvar 0) P.lift :: nat :: Γ)
      (BDeriv natT (Δ.liftN 2 0) (.bvar 1) (.bvar 1) (P.liftN 2 0)) := by
    have _h := hdp
    simp only [VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hw := bweak1_cons (D.liftN 2 0) hΔ2 hD2 (.bvar (.succ .zero)) (.bvar (.succ .zero)) hP2 hdp2
  have hb := BInhabT_intro (by otype : Tm env _ (S (pair (D.liftN 2 0) (Δ.liftN 2 0))))
    (by otype : Tm env _ (liftT (lit 1) (.bvar 1) zero))
    (by otype : Tm env _ (liftT (lit 1) (P.liftN 2 0) zero)) hw
  simp only [VExpr_lift_nr, obj_simp] at hb ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hb ⊢; exact hb

private theorem BInhabT_weak_zero_c :
    Thm env [] (∀ₒ Δ, ∀ₒ P, BInhabT zero P →ₒ BInhabT Δ (liftT (lenListT Δ) P zero)) := by
  refine Thm.sind (P := ∀ₒ P, BInhabT zero P →ₒ BInhabT (.bvar 1) (liftT (lenListT (.bvar 1)) P zero)) (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c hp
  refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hp
    orw_ [hz, lenListT_zero, liftT_zero_n]; exact hp
  · ointro_c; ointro_c hS; olift_c ih; olift_c hp
    ohave hΔp : (.bvar 5 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by
      orw_ [hS, Obj.pair_fst_snd]
    orw_ [hΔp]
    ohave hlt : (snd (.bvar 1) <ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) :=
      snd_lt_succ_pair (by otype : Tm env _ (.bvar 1))
    orw_ [← hΔp] at hlt
    have s1 := Thm.allE ih (by otype : Tm env _ (snd (.bvar 1))); onorm_c at s1
    have s2 := Thm.allE (s1.mp hlt) (by otype : Tm env _ (.bvar 3)); onorm_c at s2
    have hrec := BInhabT_weak1_cons (by otype : Tm env _ (snd (.bvar 1))) (by otype : Tm env _ (fst (.bvar 1)))
      (by otype : Tm env _ (liftT (lenListT (snd (.bvar 1))) (.bvar 3) zero)) (s2.mp hp)
    ohave hab : (liftT (lit 1) (liftT (lenListT (snd (.bvar 1))) (.bvar 3) zero) zero =ₒ
        liftT (S (lenListT (snd (.bvar 1)))) (.bvar 3) zero) :=
      liftT_liftT_absorb (by otype) (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy)
        (by orw_ [zero_add]; exact zero_le (by otype))
    orw_ [lenListT_cons, ← hab]
    exact hrec

/-- Lift any `prf (bchkT natT) P c = 0` for a closed `P` (`liftT (lenListT Δ) P 0 = P`) into `BInhabT Δ P`. -/
theorem BInhabT_of_bchk_closed {Δ P c : VExpr}
    (hΔ : Tm env Γ Δ) (hP : Tm env Γ P) (hc : Tm env Γ c)
    (hPcl : Thm env Γ (liftT (lenListT Δ) P zero =ₒ P))
    (h : Thm env Γ (prf (bchkT natT) P c =ₒ zero)) :
    Thm env Γ (BInhabT Δ P) := by
  obtain ⟨k, l⟩ := (bprf_iff (T := natT) hP hc).1 h
  obtain ⟨hcert, hj⟩ := prfT_inv hP hc k
  have hd0 := BDeriv.intro Obj.zeroTy (by otype) (by otype) hP hc hcert l hj
  have h0 := BInhabT_intro Obj.zeroTy (by otype) hP hd0
  have s := Thm.allE (Thm.allE (BInhabT_weak_zero_c (env := env)).weak0 hΔ) hP
  onorm_c at s
  exact BInhabT_congr hΔ hΔ (by otype) hP (Thm.refl hΔ) hPcl (s.mp h0)

/-- Lift any closed `Thm (bounded natEnv) [] P` into `BInhabT Δ (numT (encExpr P))`. -/
theorem BInhabT_of_closed {P : VExpr} (hP : Thm (bounded natEnv) [] P) {Δ : VExpr} (hΔ : Tm env Γ Δ) :
    Thm env Γ (BInhabT Δ (numT (encExpr P))) := by
  obtain ⟨e, he⟩ := hP
  have hecl : e.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) he).1
  have hPcl : P.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) he).2
  exact BInhabT_intro hΔ (by otype) (by otype) (BDeriv.of_closed hecl hecl hPcl he hΔ)

/-- Apply a universally quantified `BInhabT Δ (piE A B)` to a `BDeriv natT Δ a a A` argument. -/
theorem BInhabT_app {Δ A B a : VExpr}
    (hΔ : Tm env Γ Δ) (hA : Tm env Γ A) (hB : Tm env Γ B) (ha : Tm env Γ a)
    (hf : Thm env Γ (BInhabT Δ (piE A B))) (hda : Thm env Γ (BDeriv natT Δ a a A)) :
    Thm env Γ (BInhabT Δ (instT B a zero)) := by
  unfold BInhabT at hf
  refine Thm.exEHT (by otype) (by otype) hf fun _ hdf => ?_
  have wk2 : ∀ {X : VExpr}, Tm env Γ X →
      Tm env (BDeriv natT Δ.lift (.bvar 0) (.bvar 0) (piE A B).lift :: nat :: Γ) (X.liftN 2 0) :=
    fun hX => by simpa only [VExpr.lift, VExpr.liftN_liftN] using weakNat (weakNat hX)
  have hΔ2 := wk2 hΔ; have hA2 := wk2 hA; have hB2 := wk2 hB; have ha2 := wk2 ha
  have hda2 : Thm env (BDeriv natT Δ.lift (.bvar 0) (.bvar 0) (piE A B).lift :: nat :: Γ)
      (BDeriv natT (Δ.liftN 2 0) (a.liftN 2 0) (a.liftN 2 0) (A.liftN 2 0)) := by
    have _h := (hda.weak (A := nat)).weak (A := BDeriv natT Δ.lift (.bvar 0) (.bvar 0) (piE A B).lift)
    simp only [VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hdf2 : Thm env (BDeriv natT Δ.lift (.bvar 0) (.bvar 0) (piE A B).lift :: nat :: Γ)
      (BDeriv natT (Δ.liftN 2 0) (.bvar 1) (.bvar 1) (piE (A.liftN 2 0) (B.liftN 2 0))) := by
    have _h := hdf; simp only [VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have happ := BDeriv.appDF hΔ2 hA2 hB2 (.bvar (.succ .zero)) (.bvar (.succ .zero)) ha2 ha2 hdf2 hda2
  have hb := BInhabT_intro hΔ2 (appETy (.bvar (.succ .zero)) ha2) (by otype : Tm env _ (instT (B.liftN 2 0) (a.liftN 2 0) zero)) happ
  simp only [VExpr_lift_nr, obj_simp] at hb ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hb ⊢; exact hb

/-- Modus ponens for `BInhabT Δ (impE P Q)`. -/
theorem BInhabT_mp {Δ P Q : VExpr}
    (hΔ : Tm env Γ Δ) (hP : Tm env Γ P) (hQ : Tm env Γ Q)
    (hf : Thm env Γ (BInhabT Δ (impE P Q))) (hp : Thm env Γ (BInhabT Δ P)) :
    Thm env Γ (BInhabT Δ Q) := by
  unfold BInhabT at hp
  refine Thm.exEHT (by otype) (by otype) hp fun _ hdp => ?_
  have wk2 : ∀ {X : VExpr}, Tm env Γ X →
      Tm env (BDeriv natT Δ.lift (.bvar 0) (.bvar 0) P.lift :: nat :: Γ) (X.liftN 2 0) :=
    fun hX => by simpa only [VExpr.lift, VExpr.liftN_liftN] using weakNat (weakNat hX)
  have hΔ2 := wk2 hΔ; have hP2 := wk2 hP; have hQ2 := wk2 hQ
  have hf2 : Thm env (BDeriv natT Δ.lift (.bvar 0) (.bvar 0) P.lift :: nat :: Γ)
      (BInhabT (Δ.liftN 2 0) (impE (P.liftN 2 0) (Q.liftN 2 0))) := by
    have _h := (hf.weak (A := nat)).weak (A := BDeriv natT Δ.lift (.bvar 0) (.bvar 0) P.lift)
    simp only [VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hdp2 : Thm env (BDeriv natT Δ.lift (.bvar 0) (.bvar 0) P.lift :: nat :: Γ)
      (BDeriv natT (Δ.liftN 2 0) (.bvar 1) (.bvar 1) (P.liftN 2 0)) := by
    have _h := hdp; simp only [VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hQ2l : Tm env (BDeriv natT Δ.lift (.bvar 0) (.bvar 0) P.lift :: nat :: Γ) (liftT (lit 1) (Q.liftN 2 0) zero) := by otype
  have hres := BInhabT_app hΔ2 hP2 hQ2l (.bvar (.succ .zero)) hf2 hdp2
  have hb := BInhabT_congr hΔ2 hΔ2 (by otype) hQ2 (Thm.refl hΔ2)
    (instT_liftT_self hQ2 (.bvar (.succ .zero)) Obj.zeroTy) hres
  simp only [VExpr_lift_nr, obj_simp] at hb ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hb ⊢; exact hb

/-- `BInhabT` lambda introduction for `piE A B` when `A : sortE u`. -/
theorem BInhabT_pi_intro {Δ u A B : VExpr}
    (hΔ : Tm env Γ Δ) (hu : Tm env Γ u) (hA : Tm env Γ A) (hB : Tm env Γ B)
    (hAty : Thm env Γ (BDeriv natT Δ A A (sortE u)))
    (hb : Thm env Γ (BInhabT (S (pair A Δ)) B)) :
    Thm env Γ (BInhabT Δ (piE A B)) := by
  unfold BInhabT at hb
  refine Thm.exEHT (by otype) (by otype) hb fun _ hdb => ?_
  have wk2 : ∀ {X : VExpr}, Tm env Γ X →
      Tm env (BDeriv natT (S (pair A Δ)).lift (.bvar 0) (.bvar 0) B.lift :: nat :: Γ) (X.liftN 2 0) :=
    fun hX => by simpa only [VExpr.lift, VExpr.liftN_liftN] using weakNat (weakNat hX)
  have hΔ2 := wk2 hΔ; have hu2 := wk2 hu; have hA2 := wk2 hA; have hB2 := wk2 hB
  have hAty2 : Thm env (BDeriv natT (S (pair A Δ)).lift (.bvar 0) (.bvar 0) B.lift :: nat :: Γ)
      (BDeriv natT (Δ.liftN 2 0) (A.liftN 2 0) (A.liftN 2 0) (sortE (u.liftN 2 0))) := by
    have _h := (hAty.weak (A := nat)).weak (A := BDeriv natT (S (pair A Δ)).lift (.bvar 0) (.bvar 0) B.lift)
    simp only [VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hdb2 : Thm env (BDeriv natT (S (pair A Δ)).lift (.bvar 0) (.bvar 0) B.lift :: nat :: Γ)
      (BDeriv natT (S (pair (A.liftN 2 0) (Δ.liftN 2 0))) (.bvar 1) (.bvar 1) (B.liftN 2 0)) := by
    have _h := hdb; simp only [VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hlam := BDeriv.lamDF hΔ2 hu2 hA2 hA2 (.bvar (.succ .zero)) (.bvar (.succ .zero)) hB2 hAty2 hdb2
  have hres := BInhabT_intro hΔ2 (lamETy hA2 (.bvar (.succ .zero))) (piETy hA2 hB2) hlam
  simp only [VExpr_lift_nr, obj_simp] at hres ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hres ⊢; exact hres

/-- `BInhabT` implication introduction (`P : lit 1`). -/
theorem BInhabT_imp_intro {Δ P Q : VExpr}
    (hΔ : Tm env Γ Δ) (hP : Tm env Γ P) (hQ : Tm env Γ Q)
    (hPty : Thm env Γ (BDeriv natT Δ P P (lit 1)))
    (hq : Thm env Γ (BInhabT (S (pair P Δ)) (liftT (lit 1) Q zero))) :
    Thm env Γ (BInhabT Δ (impE P Q)) :=
  BInhabT_pi_intro hΔ Obj.zeroTy hP (by otype) (bcongr_ty (osymm tag7_1_zero) hPty) hq

/-- `BInhabT` universal `Nat` introduction. -/
theorem BInhabT_all_intro {Δ P : VExpr}
    (hΔ : Tm env Γ Δ) (hP : Tm env Γ P)
    (hb : Thm env Γ (BInhabT (S (pair natCode Δ)) P)) :
    Thm env Γ (BInhabT Δ (allE P)) :=
  BInhabT_pi_intro hΔ lvl1CodeTy natCodeTy hP (BDeriv_natCode_ty hΔ) hb

/-- Repeated `instT` instantiation for `n`-argument closed theorems (`allN n B`). -/
def instArgsT : List VExpr → VExpr → VExpr
  | [], B => B
  | a :: as, B => instArgsT as (instT B a (lit as.length))

theorem instArgsT_nil (B : VExpr) : instArgsT [] B = B := rfl
theorem instArgsT_cons (a : VExpr) (as : List VExpr) (B : VExpr) :
    instArgsT (a :: as) B = instArgsT as (instT B a (lit as.length)) := rfl

@[obj_simp] theorem instArgsT_liftN : ∀ (as : List VExpr) (B : VExpr) (m j : Nat),
    (instArgsT as B).liftN m j = instArgsT (as.map (·.liftN m j)) (B.liftN m j)
  | [], _, _, _ => rfl
  | a :: as, B, m, j => by
    simp only [instArgsT, List.map_cons, instArgsT_liftN, instT_liftN, lit_liftN, List.length_map]

@[obj_simp] theorem instArgsT_inst : ∀ (as : List VExpr) (B x : VExpr) (j : Nat),
    (instArgsT as B).inst x j = instArgsT (as.map (·.inst x j)) (B.inst x j)
  | [], _, _, _ => rfl
  | a :: as, B, x, j => by
    simp only [instArgsT, List.map_cons, instArgsT_inst, instT_inst, lit_inst, List.length_map]

theorem instArgsTTy : ∀ (as : List VExpr) {B : VExpr}, Tms env Γ as → Tm env Γ B → Tm env Γ (instArgsT as B)
  | [], _, _, hB => hB
  | _ :: as, _, .cons ha has, hB => instArgsTTy as has (by otype)

attribute [irreducible] instArgsT

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine instArgsTTy (_ :: _) ?_ ?_) <;> otype))

theorem numT_bvarE_lit (i : Nat) : Thm env Γ (numT (encExpr (.bvar i)) =ₒ bvarE (lit i)) := by
  orw_ [numT_bvar i, numT_lit i]; unfold bvarE tagT; orw_ [add_zero (by otype)]

theorem EqNT_numT (a b : VExpr) :
    Thm env Γ (EqNT (numT (encExpr a)) (numT (encExpr b)) =ₒ numT (encExpr (EqN a b))) := by
  unfold EqNT eqNTmplCode
  have heq : ((EqN (.bvar 1) (.bvar 0)).inst a 1).inst b 0 = EqN a b := by
    simp only [EqN_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      ite_true, ite_false, VExpr.liftN_zero, ← VExpr_lift_nr, VExpr.inst_lift]
  rw [← heq]; orw_ [instT_numT 1 (EqN (.bvar 1) (.bvar 0)) a, instT_numT0 _ b]

theorem lamTT_numT (a b : VExpr) :
    Thm env Γ (lamTT (numT (encExpr a)) (numT (encExpr b)) =ₒ numT (encExpr (EvalPR.lamT a b))) := by
  unfold lamTT lamTTmplCode
  have heq : ((EvalPR.lamT (.bvar 1) (.bvar 0)).inst a 1).inst b 0 = EvalPR.lamT a b := by
    simp only [EvalPR.lamT_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      ite_true, ite_false, VExpr.liftN_zero, ← VExpr_lift_nr, VExpr.inst_lift]
  rw [← heq]; orw_ [instT_numT 1 (EvalPR.lamT (.bvar 1) (.bvar 0)) a, instT_numT0 _ b]

theorem EvalTT_numT (a b : VExpr) :
    Thm env Γ (EvalTT (numT (encExpr a)) (numT (encExpr b)) =ₒ numT (encExpr (EvalT a b))) := by
  unfold EvalTT evalTTmplCode
  have heq : ((EvalT (.bvar 1) (.bvar 0)).inst a 1).inst b 0 = EvalT a b := by
    simp only [EvalT_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      ite_true, ite_false, VExpr.liftN_zero, ← VExpr_lift_nr, VExpr.inst_lift]
  rw [← heq]; orw_ [instT_numT 1 (EvalT (.bvar 1) (.bvar 0)) a, instT_numT0 _ b]

theorem instTT_numT (a b c : VExpr) :
    Thm env Γ (instTT (numT (encExpr a)) (numT (encExpr b)) (numT (encExpr c)) =ₒ numT (encExpr (instT a b c))) := by
  unfold instTT instTTmplCode
  have heq : (((instT (.bvar 2) (.bvar 1) (.bvar 0)).inst a 2).inst b 1).inst c 0 = instT a b c := by
    simp only [instT_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      ite_true, ite_false, VExpr.liftN_zero, ← VExpr_lift_nr, VExpr.inst_lift, inst_inst_liftN2]
  rw [← heq]
  orw_ [instT_numT 2 (instT (.bvar 2) (.bvar 1) (.bvar 0)) a, instT_numT 1 _ b, instT_numT0 _ c]

theorem liftTT_numT (a b c : VExpr) :
    Thm env Γ (liftTT (numT (encExpr a)) (numT (encExpr b)) (numT (encExpr c)) =ₒ numT (encExpr (liftT a b c))) := by
  unfold liftTT liftTTmplCode
  have heq : (((liftT (.bvar 2) (.bvar 1) (.bvar 0)).inst a 2).inst b 1).inst c 0 = liftT a b c := by
    simp only [liftT_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      ite_true, ite_false, VExpr.liftN_zero, ← VExpr_lift_nr, VExpr.inst_lift, inst_inst_liftN2]
  rw [← heq]
  orw_ [instT_numT 2 (liftT (.bvar 2) (.bvar 1) (.bvar 0)) a, instT_numT 1 _ b, instT_numT0 _ c]

theorem bvarETT_numT (a : VExpr) :
    Thm env Γ (bvarETT (numT (encExpr a)) =ₒ numT (encExpr (bvarE a))) := by
  unfold bvarETT bvarETmplCode
  have heq : (bvarE (.bvar 0)).inst a 0 = bvarE a := by
    simp only [bvarE_inst, VExpr.inst, instVar, Nat.reduceLT, ite_true, ite_false, VExpr.liftN_zero]
  rw [← heq]; exact instT_numT0 (bvarE (.bvar 0)) a

theorem constETT_numT (a b : VExpr) :
    Thm env Γ (constETT (numT (encExpr a)) (numT (encExpr b)) =ₒ numT (encExpr (constE a b))) := by
  unfold constETT constETmplCode
  have heq : ((constE (.bvar 1) (.bvar 0)).inst a 1).inst b 0 = constE a b := by
    simp only [constE_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      ite_true, ite_false, VExpr.liftN_zero, ← VExpr_lift_nr, VExpr.inst_lift]
  rw [← heq]; orw_ [instT_numT 1 (constE (.bvar 1) (.bvar 0)) a, instT_numT0 _ b]

theorem leqS1TT_numT (a b : VExpr) :
    Thm env Γ (leqS1TT (numT (encExpr a)) (numT (encExpr b)) =ₒ numT (encExpr (sub (S a) b))) := by
  unfold leqS1TT leqS1TmplCode
  have heq : ((sub (S (.bvar 1)) (.bvar 0)).inst a 1).inst b 0 = sub (S a) b := by
    simp only [sub_inst, S_inst_nr, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      ite_true, ite_false, VExpr.liftN_zero, ← VExpr_lift_nr, VExpr.inst_lift]
  rw [← heq]; orw_ [instT_numT 1 (sub (S (.bvar 1)) (.bvar 0)) a, instT_numT0 _ b]

theorem impE_numT (P Q : VExpr) :
    Thm env Γ (impE (numT (encExpr P)) (numT (encExpr Q)) =ₒ numT (encExpr (Obj.imp P Q))) := by
  unfold Obj.imp impE
  have h1 := liftT_numT (env := env) (Γ := Γ) 1 0 Q
  rw [lit_zero] at h1
  orw_ [numT_enc_forallE P Q.lift, h1]; unfold piE; orefl

theorem numT_S (x : VExpr) :
    Thm env Γ (numT (encExpr (S x)) =ₒ appE (numT (encExpr Incomplete.succ)) (numT (encExpr x))) := by
  have hsc : S x = .app Incomplete.succ x := rfl
  rw [hsc]; exact numT_enc_app Incomplete.succ x

theorem appE_succ_litT {k : VExpr} (hk : Tm env Γ k) :
    Thm env Γ (appE (numT (encExpr Incomplete.succ)) (litT k) =ₒ litT (S k)) :=
  Thm.symm (litTTy (STy hk)) (appETy (numTTy _) (litTTy hk)) (litT_succ hk)

theorem numT_zero_litT : Thm env Γ (numT (encExpr zero) =ₒ litT zero) :=
  Thm.symm (litTTy Obj.zeroTy) (numTTy _) litT_zero

theorem numT_lit1_litT : Thm env Γ (numT (encExpr (lit 1)) =ₒ litT (lit 1)) := by
  have h1eq : numT (encExpr (lit 1)) = numT (encExpr (.app Incomplete.succ zero)) := rfl
  rw [h1eq]
  orw_ [numT_enc_app Incomplete.succ zero, ← litT_zero, ← litT_succ Obj.zeroTy]
  orefl

/-! ### `instArgsT` Distributivity & Variable Evaluation -/

theorem instArgsT_congr (as : List VExpr) : ∀ {B1 B2 : VExpr},
    Tms env Γ as → Thm env Γ (B1 =ₒ B2) → (hB1 : Tm env Γ B1 := by otype) → (hB2 : Tm env Γ B2 := by otype) →
    Thm env Γ (instArgsT as B1 =ₒ instArgsT as B2) := by
  induction as with
  | nil => intro _ _ _ h _ _; rw [instArgsT_nil, instArgsT_nil]; exact h
  | cons a as ih =>
    intro B1 B2 h heq hB1 hB2
    cases h with | cons ha has =>
      rw [instArgsT_cons, instArgsT_cons]
      exact ih has (by orw_ [heq]) (instTTy hB1 ha (litTy as.length)) (instTTy hB2 ha (litTy as.length))

theorem instArgsT_impE (as : List VExpr) : ∀ {P Q : VExpr},
    Tms env Γ as → Tm env Γ P → Tm env Γ Q →
    Thm env Γ (instArgsT as (impE P Q) =ₒ impE (instArgsT as P) (instArgsT as Q)) := by
  induction as with
  | nil => intro P Q _ hP hQ; rw [instArgsT_nil, instArgsT_nil, instArgsT_nil]; exact Thm.refl (impETy hP hQ)
  | cons x as ih =>
    intro P Q h hP hQ
    cases h with | cons hx has =>
      rw [instArgsT_cons, instArgsT_cons, instArgsT_cons]
      have hP' := instTTy hP hx (litTy as.length)
      have hQ' := instTTy hQ hx (litTy as.length)
      exact Thm.trans
        (instArgsTTy as has (instTTy (impETy hP hQ) hx (litTy as.length)))
        (instArgsTTy as has (impETy hP' hQ'))
        (impETy (instArgsTTy as has hP') (instArgsTTy as has hQ'))
        (instArgsT_congr as has (instT_impE hP hQ hx (litTy as.length)) (instTTy (impETy hP hQ) hx (litTy as.length)) (impETy hP' hQ'))
        (ih has hP' hQ')

theorem instArgsT_EqNT (as : List VExpr) : ∀ {a b : VExpr},
    Tms env Γ as → Tm env Γ a → Tm env Γ b →
    Thm env Γ (instArgsT as (EqNT a b) =ₒ EqNT (instArgsT as a) (instArgsT as b)) := by
  induction as with
  | nil => intro a b _ ha hb; rw [instArgsT_nil, instArgsT_nil, instArgsT_nil]; exact Thm.refl (EqNTTy ha hb)
  | cons x as ih =>
    intro a b h ha hb
    cases h with | cons hx has =>
      rw [instArgsT_cons, instArgsT_cons, instArgsT_cons]
      have ha' := instTTy ha hx (litTy as.length)
      have hb' := instTTy hb hx (litTy as.length)
      exact Thm.trans
        (instArgsTTy as has (instTTy (EqNTTy ha hb) hx (litTy as.length)))
        (instArgsTTy as has (EqNTTy ha' hb'))
        (EqNTTy (instArgsTTy as has ha') (instArgsTTy as has hb'))
        (instArgsT_congr as has (instT_EqNT ha hb hx (litTy as.length)) (instTTy (EqNTTy ha hb) hx (litTy as.length)) (EqNTTy ha' hb'))
        (ih has ha' hb')

theorem instArgsT_appTT (as : List VExpr) : ∀ {a b : VExpr},
    Tms env Γ as → Tm env Γ a → Tm env Γ b →
    Thm env Γ (instArgsT as (appTT a b) =ₒ appTT (instArgsT as a) (instArgsT as b)) := by
  induction as with
  | nil => intro a b _ ha hb; rw [instArgsT_nil, instArgsT_nil, instArgsT_nil]; exact Thm.refl (appTTTy ha hb)
  | cons x as ih =>
    intro a b h ha hb
    cases h with | cons hx has =>
      rw [instArgsT_cons, instArgsT_cons, instArgsT_cons]
      have ha' := instTTy ha hx (litTy as.length)
      have hb' := instTTy hb hx (litTy as.length)
      exact Thm.trans
        (instArgsTTy as has (instTTy (appTTTy ha hb) hx (litTy as.length)))
        (instArgsTTy as has (appTTTy ha' hb'))
        (appTTTy (instArgsTTy as has ha') (instArgsTTy as has hb'))
        (instArgsT_congr as has (instT_appTT ha hb hx (litTy as.length)) (instTTy (appTTTy ha hb) hx (litTy as.length)) (appTTTy ha' hb'))
        (ih has ha' hb')

theorem instArgsT_lamTT (as : List VExpr) : ∀ {a b : VExpr},
    Tms env Γ as → Tm env Γ a → Tm env Γ b →
    Thm env Γ (instArgsT as (lamTT a b) =ₒ lamTT (instArgsT as a) (instArgsT as b)) := by
  induction as with
  | nil => intro a b _ ha hb; rw [instArgsT_nil, instArgsT_nil, instArgsT_nil]; exact Thm.refl (lamTTTy ha hb)
  | cons x as ih =>
    intro a b h ha hb
    cases h with | cons hx has =>
      rw [instArgsT_cons, instArgsT_cons, instArgsT_cons]
      have ha' := instTTy ha hx (litTy as.length)
      have hb' := instTTy hb hx (litTy as.length)
      exact Thm.trans
        (instArgsTTy as has (instTTy (lamTTTy ha hb) hx (litTy as.length)))
        (instArgsTTy as has (lamTTTy ha' hb'))
        (lamTTTy (instArgsTTy as has ha') (instArgsTTy as has hb'))
        (instArgsT_congr as has (instT_lamTT ha hb hx (litTy as.length)) (instTTy (lamTTTy ha hb) hx (litTy as.length)) (lamTTTy ha' hb'))
        (ih has ha' hb')

theorem instArgsT_EvalTT (as : List VExpr) : ∀ {a b : VExpr},
    Tms env Γ as → Tm env Γ a → Tm env Γ b →
    Thm env Γ (instArgsT as (EvalTT a b) =ₒ EvalTT (instArgsT as a) (instArgsT as b)) := by
  induction as with
  | nil => intro a b _ ha hb; rw [instArgsT_nil, instArgsT_nil, instArgsT_nil]; exact Thm.refl (EvalTTTy ha hb)
  | cons x as ih =>
    intro a b h ha hb
    cases h with | cons hx has =>
      rw [instArgsT_cons, instArgsT_cons, instArgsT_cons]
      have ha' := instTTy ha hx (litTy as.length)
      have hb' := instTTy hb hx (litTy as.length)
      exact Thm.trans
        (instArgsTTy as has (instTTy (EvalTTTy ha hb) hx (litTy as.length)))
        (instArgsTTy as has (EvalTTTy ha' hb'))
        (EvalTTTy (instArgsTTy as has ha') (instArgsTTy as has hb'))
        (instArgsT_congr as has (instT_EvalTT ha hb hx (litTy as.length)) (instTTy (EvalTTTy ha hb) hx (litTy as.length)) (EvalTTTy ha' hb'))
        (ih has ha' hb')

theorem instArgsT_instTT (as : List VExpr) : ∀ {a b c : VExpr},
    Tms env Γ as → Tm env Γ a → Tm env Γ b → Tm env Γ c →
    Thm env Γ (instArgsT as (instTT a b c) =ₒ instTT (instArgsT as a) (instArgsT as b) (instArgsT as c)) := by
  induction as with
  | nil => intro a b c _ ha hb hc; rw [instArgsT_nil, instArgsT_nil, instArgsT_nil, instArgsT_nil]; exact Thm.refl (instTTTy ha hb hc)
  | cons x as ih =>
    intro a b c h ha hb hc
    cases h with | cons hx has =>
      rw [instArgsT_cons, instArgsT_cons, instArgsT_cons, instArgsT_cons]
      have ha' := instTTy ha hx (litTy as.length)
      have hb' := instTTy hb hx (litTy as.length)
      have hc' := instTTy hc hx (litTy as.length)
      exact Thm.trans
        (instArgsTTy as has (instTTy (instTTTy ha hb hc) hx (litTy as.length)))
        (instArgsTTy as has (instTTTy ha' hb' hc'))
        (instTTTy (instArgsTTy as has ha') (instArgsTTy as has hb') (instArgsTTy as has hc'))
        (instArgsT_congr as has (instT_instTT ha hb hc hx (litTy as.length)) (instTTy (instTTTy ha hb hc) hx (litTy as.length)) (instTTTy ha' hb' hc'))
        (ih has ha' hb' hc')

theorem instArgsT_liftTT (as : List VExpr) : ∀ {a b c : VExpr},
    Tms env Γ as → Tm env Γ a → Tm env Γ b → Tm env Γ c →
    Thm env Γ (instArgsT as (liftTT a b c) =ₒ liftTT (instArgsT as a) (instArgsT as b) (instArgsT as c)) := by
  induction as with
  | nil => intro a b c _ ha hb hc; rw [instArgsT_nil, instArgsT_nil, instArgsT_nil, instArgsT_nil]; exact Thm.refl (liftTTTy ha hb hc)
  | cons x as ih =>
    intro a b c h ha hb hc
    cases h with | cons hx has =>
      rw [instArgsT_cons, instArgsT_cons, instArgsT_cons, instArgsT_cons]
      have ha' := instTTy ha hx (litTy as.length)
      have hb' := instTTy hb hx (litTy as.length)
      have hc' := instTTy hc hx (litTy as.length)
      exact Thm.trans
        (instArgsTTy as has (instTTy (liftTTTy ha hb hc) hx (litTy as.length)))
        (instArgsTTy as has (liftTTTy ha' hb' hc'))
        (liftTTTy (instArgsTTy as has ha') (instArgsTTy as has hb') (instArgsTTy as has hc'))
        (instArgsT_congr as has (instT_liftTT ha hb hc hx (litTy as.length)) (instTTy (liftTTTy ha hb hc) hx (litTy as.length)) (liftTTTy ha' hb' hc'))
        (ih has ha' hb' hc')

theorem instArgsT_bvarETT (as : List VExpr) : ∀ {a : VExpr},
    Tms env Γ as → Tm env Γ a →
    Thm env Γ (instArgsT as (bvarETT a) =ₒ bvarETT (instArgsT as a)) := by
  induction as with
  | nil => intro a _ ha; rw [instArgsT_nil, instArgsT_nil]; exact Thm.refl (bvarETTTy ha)
  | cons x as ih =>
    intro a h ha
    cases h with | cons hx has =>
      rw [instArgsT_cons, instArgsT_cons]
      have ha' := instTTy ha hx (litTy as.length)
      exact Thm.trans
        (instArgsTTy as has (instTTy (bvarETTTy ha) hx (litTy as.length)))
        (instArgsTTy as has (bvarETTTy ha'))
        (bvarETTTy (instArgsTTy as has ha'))
        (instArgsT_congr as has (instT_bvarETT ha hx (litTy as.length)) (instTTy (bvarETTTy ha) hx (litTy as.length)) (bvarETTTy ha'))
        (ih has ha')

theorem instArgsT_constETT (as : List VExpr) : ∀ {a b : VExpr},
    Tms env Γ as → Tm env Γ a → Tm env Γ b →
    Thm env Γ (instArgsT as (constETT a b) =ₒ constETT (instArgsT as a) (instArgsT as b)) := by
  induction as with
  | nil => intro a b _ ha hb; rw [instArgsT_nil, instArgsT_nil, instArgsT_nil]; exact Thm.refl (constETTTy ha hb)
  | cons x as ih =>
    intro a b h ha hb
    cases h with | cons hx has =>
      rw [instArgsT_cons, instArgsT_cons, instArgsT_cons]
      have ha' := instTTy ha hx (litTy as.length)
      have hb' := instTTy hb hx (litTy as.length)
      exact Thm.trans
        (instArgsTTy as has (instTTy (constETTTy ha hb) hx (litTy as.length)))
        (instArgsTTy as has (constETTTy ha' hb'))
        (constETTTy (instArgsTTy as has ha') (instArgsTTy as has hb'))
        (instArgsT_congr as has (instT_constETT ha hb hx (litTy as.length)) (instTTy (constETTTy ha hb) hx (litTy as.length)) (constETTTy ha' hb'))
        (ih has ha' hb')

theorem instArgsT_leqS1TT (as : List VExpr) : ∀ {a b : VExpr},
    Tms env Γ as → Tm env Γ a → Tm env Γ b →
    Thm env Γ (instArgsT as (leqS1TT a b) =ₒ leqS1TT (instArgsT as a) (instArgsT as b)) := by
  induction as with
  | nil => intro a b _ ha hb; rw [instArgsT_nil, instArgsT_nil, instArgsT_nil]; exact Thm.refl (leqS1TTTy ha hb)
  | cons x as ih =>
    intro a b h ha hb
    cases h with | cons hx has =>
      rw [instArgsT_cons, instArgsT_cons, instArgsT_cons]
      have ha' := instTTy ha hx (litTy as.length)
      have hb' := instTTy hb hx (litTy as.length)
      exact Thm.trans
        (instArgsTTy as has (instTTy (leqS1TTTy ha hb) hx (litTy as.length)))
        (instArgsTTy as has (leqS1TTTy ha' hb'))
        (leqS1TTTy (instArgsTTy as has ha') (instArgsTTy as has hb'))
        (instArgsT_congr as has (instT_leqS1TT ha hb hx (litTy as.length)) (instTTy (leqS1TTTy ha hb) hx (litTy as.length)) (leqS1TTTy ha' hb'))
        (ih has ha' hb')

theorem instArgsT_EvT (as : List VExpr) : ∀ {P e : VExpr},
    Tms env Γ as → Tm env Γ P → Tm env Γ e →
    Thm env Γ (instArgsT as (EvT P e) =ₒ EvT (instArgsT as P) (instArgsT as e)) := by
  induction as with
  | nil => intro P e _ hP he; rw [instArgsT_nil, instArgsT_nil, instArgsT_nil]; exact Thm.refl (EvTTy hP he)
  | cons x as ih =>
    intro P e h hP he
    cases h with | cons hx has =>
      rw [instArgsT_cons, instArgsT_cons, instArgsT_cons]
      have hP' := instTTy hP hx (litTy as.length)
      have he' := instTTy he hx (litTy as.length)
      exact Thm.trans
        (instArgsTTy as has (instTTy (EvTTy hP he) hx (litTy as.length)))
        (instArgsTTy as has (EvTTy hP' he'))
        (EvTTy (instArgsTTy as has hP') (instArgsTTy as has he'))
        (instArgsT_congr as has (instT_EvT hP he hx (litTy as.length)) (instTTy (EvTTy hP he) hx (litTy as.length)) (EvTTy hP' he'))
        (ih has hP' he')

theorem instArgsT_appE (as : List VExpr) : ∀ {f a : VExpr},
    Tms env Γ as → Tm env Γ f → Tm env Γ a →
    Thm env Γ (instArgsT as (appE f a) =ₒ appE (instArgsT as f) (instArgsT as a)) := by
  induction as with
  | nil => intro f a _ hf ha; rw [instArgsT_nil, instArgsT_nil, instArgsT_nil]; exact Thm.refl (appETy hf ha)
  | cons x as ih =>
    intro f a h hf ha
    cases h with | cons hx has =>
      rw [instArgsT_cons, instArgsT_cons, instArgsT_cons]
      have hf' := instTTy hf hx (litTy as.length)
      have ha' := instTTy ha hx (litTy as.length)
      exact Thm.trans
        (instArgsTTy as has (instTTy (appETy hf ha) hx (litTy as.length)))
        (instArgsTTy as has (appETy hf' ha'))
        (appETy (instArgsTTy as has hf') (instArgsTTy as has ha'))
        (instArgsT_congr as has (instT_app hf ha hx (litTy as.length)) (instTTy (appETy hf ha) hx (litTy as.length)) (appETy hf' ha'))
        (ih has hf' ha')

theorem instArgsT_litT (as : List VExpr) : ∀ {v : VExpr},
    Tms env Γ as → Tm env Γ v →
    Thm env Γ (instArgsT as (litT v) =ₒ litT v) := by
  induction as with
  | nil => intro v _ hv; rw [instArgsT_nil]; exact Thm.refl (litTTy hv)
  | cons x as ih =>
    intro v h hv
    cases h with | cons hx has =>
      rw [instArgsT_cons]
      exact Thm.trans
        (instArgsTTy as has (instTTy (litTTy hv) hx (litTy as.length)))
        (instArgsTTy as has (litTTy hv))
        (litTTy hv)
        (instArgsT_congr as has (Obj.instT_litT hx (litTy as.length) hv) (instTTy (litTTy hv) hx (litTy as.length)) (litTTy hv))
        (ih has hv)

theorem instArgsT_closed_expr (e : VExpr) (hcl : e.ClosedN 0) (as : List VExpr) :
    Tms env Γ as →
    Thm env Γ (instArgsT as (numT (encExpr e)) =ₒ numT (encExpr e)) := by
  induction as with
  | nil => intro _; rw [instArgsT_nil]; exact Thm.refl (numTTy _)
  | cons x as ih =>
    intro h
    cases h with | cons hx has =>
      rw [instArgsT_cons]
      exact Thm.trans
        (instArgsTTy as has (instTTy (numTTy _) hx (litTy as.length)))
        (instArgsTTy as has (numTTy _))
        (numTTy _)
        (instArgsT_congr as has
          (instT_closed_expr e 0 hcl hx (litTy as.length) (zero_le (litTy as.length)))
          (instTTy (numTTy _) hx (litTy as.length)) (numTTy _))
        (ih has)

theorem instArgsT_liftT_len (as : List VExpr) : ∀ {x : VExpr},
    Tms env Γ as → Tm env Γ x →
    Thm env Γ (instArgsT as (liftT (lit as.length) x zero) =ₒ x) := by
  induction as with
  | nil =>
    intro x _ hx
    rw [instArgsT_nil, List.length_nil, lit_zero]
    exact liftT_zero_n hx Obj.zeroTy
  | cons a as ih =>
    intro x h hx
    cases h with | cons ha has =>
      rw [instArgsT_cons, List.length_cons]
      have hab : Thm env Γ (liftT (lit (as.length + 1)) x zero =ₒ
          liftT (lit 1) (liftT (lit as.length) x zero) (lit as.length)) := by
        rw [lit_eq_succ (j := as.length)]
        exact osymm (liftT_liftT_absorb (litTy as.length) hx Obj.zeroTy (litTy as.length)
          (zero_le (litTy as.length)) (by orw_ [zero_add (litTy as.length)]; exact le_refl (litTy as.length)))
      have hstep : Thm env Γ (instT (liftT (lit (as.length + 1)) x zero) a (lit as.length) =ₒ
          liftT (lit as.length) x zero) := by
        orw_ [hab, instT_liftT_self (liftTTy (litTy as.length) hx Obj.zeroTy) ha (litTy as.length)]
      have h1 := instTTy (liftTTy (litTy (as.length + 1)) hx Obj.zeroTy) ha (litTy as.length)
      have h2 := liftTTy (litTy as.length) hx Obj.zeroTy
      exact Thm.trans
        (instArgsTTy as has h1)
        (instArgsTTy as has h2)
        hx
        (instArgsT_congr as has hstep h1 h2)
        (ih has hx)

omit [ObjEnv env] in
private theorem tms_getElem : ∀ {as : List VExpr}, Tms env Γ as → ∀ (j : Nat) (hj : j < as.length),
    Tm env Γ (as[j]'hj)
  | _ :: _, .cons ha _, 0, _ => ha
  | _ :: _, .cons _ has, j + 1, hj => tms_getElem has j (Nat.lt_of_succ_lt_succ hj)

theorem instArgsT_bvarE (as : List VExpr) : ∀ (_ : Tms env Γ as) (i : Nat) (hi : i < as.length),
    Thm env Γ (instArgsT as (bvarE (lit i)) =ₒ as[as.length - 1 - i]'(by omega)) := by
  induction as with
  | nil => intro _ _ hi; exact absurd hi (Nat.not_lt_zero _)
  | cons a as ih =>
    intro h i hi
    cases h with | cons ha has =>
      rw [instArgsT_cons]
      by_cases heq : i = as.length
      · subst heq
        have hidx : (a :: as)[(a :: as).length - 1 - as.length]'(by simp) = a := by
          simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self, List.getElem_cons_zero]
        rw [hidx]
        have h1 := instTTy (bvarETy (litTy as.length)) ha (litTy as.length)
        have h2 := liftTTy (litTy as.length) ha Obj.zeroTy
        exact Thm.trans
          (instArgsTTy as has h1)
          (instArgsTTy as has h2)
          ha
          (instArgsT_congr as has (instT_bvarE_eq ha (litTy as.length)) h1 h2)
          (instArgsT_liftT_len as has ha)
      · have hlt : i < as.length := by simp only [List.length_cons] at hi; omega
        have hidx : (a :: as)[(a :: as).length - 1 - i]'(by simp; omega) = as[as.length - 1 - i]'(by omega) := by
          simp only [List.length_cons]
          have hpos : as.length + 1 - 1 - i = (as.length - 1 - i) + 1 := by omega
          simp only [hpos, List.getElem_cons_succ]
        rw [hidx]
        have h1 := instTTy (bvarETy (litTy i)) ha (litTy as.length)
        have h2 : Tm env Γ (bvarE (lit i)) := bvarETy (litTy i)
        exact Thm.trans
          (instArgsTTy as has h1)
          (instArgsTTy as has h2)
          (tms_getElem has (as.length - 1 - i) (by omega))
          (instArgsT_congr as has
            (instT_bvarE_lt (litTy i) ha (litTy as.length) (lit_lt hlt)) h1 h2)
          (ih has i hlt)

theorem instArgsT_bvarE_val (as : List VExpr) (has : Tms env Γ as) (i : Nat) (x : VExpr)
    (hi : i < as.length := by simp) (hx : as[as.length - 1 - i]'(by omega) = x := by simp) :
    Thm env Γ (instArgsT as (bvarE (lit i)) =ₒ x) := by
  have h := instArgsT_bvarE as has i hi; rw [hx] at h; exact h

theorem instArgsT_bvarE_val0 (as : List VExpr) (has : Tms env Γ as) (x : VExpr)
    (hi : 0 < as.length := by simp) (hx : as[as.length - 1]'(by omega) = x := by simp) :
    Thm env Γ (instArgsT as (bvarE zero) =ₒ x) := by
  have h := instArgsT_bvarE as has 0 hi
  simp only [lit_zero, Nat.sub_zero] at h
  rw [hx] at h; exact h

/-- Internalized `EqN` reflexivity lifted into `BInhabT Δ (EqNT a a)`. -/
theorem BInhabT_EqNT_refl {Δ a : VExpr} (hΔ : Tm env Γ Δ) (ha : Tm env Γ a)
    (hda : Thm env Γ (BDeriv natT Δ a a natCode)) : Thm env Γ (BInhabT Δ (EqNT a a)) := by
  have hc : Thm (bounded natEnv) [] (∀ₒ x, x =ₒ x) := Thm.allI (Thm.refl (.bvar .zero))
  have hl := BInhabT_of_closed hc hΔ
  have hty : Thm env Γ (numT (encExpr (∀ₒ x, x =ₒ x)) =ₒ piE natCode (EqNT (bvarE zero) (bvarE zero))) := by
    have h1 := numT_enc_forallE (env := env) (Γ := Γ) nat (EqN (.bvar 0) (.bvar 0))
    have h2 : Thm env Γ (numT (encExpr (EqN (.bvar 0) (.bvar 0))) =ₒ EqNT (bvarE zero) (bvarE zero)) := by
      have hb0 := numT_bvarE_lit (env := env) (Γ := Γ) 0
      rw [lit_zero] at hb0
      orw_ [← EqNT_numT, hb0]
    unfold all; orw_ [h1, h2]; unfold piE natCode; orefl
  have happ := BInhabT_app hΔ natCodeTy (by otype) ha (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hty hl) hda
  have hi : Thm env Γ (instT (EqNT (bvarE zero) (bvarE zero)) a zero =ₒ EqNT a a) := by
    orw_ [instT_EqNT (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) ha Obj.zeroTy,
      instT_bvarE_eq ha Obj.zeroTy, liftT_zero_n ha Obj.zeroTy]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hi happ

private theorem foldr_piE_natCode_ty : ∀ (l : List VExpr) {C : VExpr},
    Tm env Γ C → Tm env Γ (l.foldr (fun _ acc => piE natCode acc) C)
  | [], _, hC => hC
  | _ :: t, _, hC => piETy natCodeTy (foldr_piE_natCode_ty t hC)

theorem piE_congr {A1 A2 B1 B2 : VExpr}
    (hA1 : Tm env Γ A1) (hA2 : Tm env Γ A2) (hB1 : Tm env Γ B1) (hB2 : Tm env Γ B2)
    (hA : Thm env Γ (A1 =ₒ A2)) (hB : Thm env Γ (B1 =ₒ B2)) :
    Thm env Γ (piE A1 B1 =ₒ piE A2 B2) := by
  orw_ [hA, hB]

theorem instT_piE {A B a k : VExpr}
    (hA : Tm env Γ A) (hB : Tm env Γ B) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (piE A B) a k =ₒ piE (instT A a k) (instT B a (S k))) := by
  unfold piE; exact instT_forallE hA hB ha hk

private theorem BInhabT_allN_apply (as : List VExpr) : ∀ {Δ B : VExpr},
    Tm env Γ Δ → Tms env Γ as → Tm env Γ B →
    Thm env Γ (BInhabT Δ (as.foldr (fun _ acc => piE natCode acc) B)) →
    (∀ i (hi : i < as.length), Thm env Γ (BDeriv natT Δ (as[i]) (as[i]) natCode)) →
    Thm env Γ (BInhabT Δ (instArgsT as B)) := by
  induction as with
  | nil => intro Δ B _ _ _ hB _; rw [instArgsT_nil]; rw [List.foldr_nil] at hB; exact hB
  | cons a as ih =>
    intro Δ B hΔ h hB hpi hds
    cases h with | cons ha has =>
      rw [instArgsT_cons]
      rw [List.foldr_cons] at hpi
      have hda : Thm env Γ (BDeriv natT Δ a a natCode) := hds 0 (Nat.zero_lt_succ _)
      have hft := foldr_piE_natCode_ty as hB
      have happ := BInhabT_app hΔ natCodeTy hft ha hpi hda
      have hfold : ∀ (l : List VExpr) (k : Nat) {C : VExpr} (hC : Tm env Γ C),
          Thm env Γ (instT (l.foldr (fun _ acc => piE natCode acc) C) a (lit k) =ₒ
            l.foldr (fun _ acc => piE natCode acc) (instT C a (lit (k + l.length)))) := fun l => by
        induction l with
        | nil => intro k C hC; rw [List.foldr_nil, List.foldr_nil, List.length_nil, Nat.add_zero]; exact Thm.refl (instTTy hC ha (litTy k))
        | cons _ t iht =>
          intro k C hC
          rw [List.foldr_cons, List.foldr_cons, List.length_cons]
          have hft' := foldr_piE_natCode_ty t hC
          have h1 := instT_piE natCodeTy hft' ha (litTy k)
          have hN : Thm env Γ (instT natCode a (lit k) =ₒ natCode) :=
            instT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) ha (litTy k) (zero_le (litTy k))
          have iht' := iht (k + 1) hC
          rw [lit_eq_succ (j := k), show k + 1 + t.length = k + (t.length + 1) by omega] at iht'
          have h2 := piE_congr (instTTy natCodeTy ha (litTy k)) natCodeTy
            (instTTy hft' ha (STy (litTy k))) (foldr_piE_natCode_ty t (instTTy hC ha (litTy (k + (t.length + 1))))) hN iht'
          exact Thm.trans
            (instTTy (piETy natCodeTy hft') ha (litTy k))
            (piETy (instTTy natCodeTy ha (litTy k)) (instTTy hft' ha (STy (litTy k))))
            (piETy natCodeTy (foldr_piE_natCode_ty t (instTTy hC ha (litTy (k + (t.length + 1)))))) h1 h2
      have hf0 := hfold as 0 hB
      rw [lit_zero, Nat.zero_add] at hf0
      have hBi := instTTy hB ha (litTy as.length)
      have happ' := BInhabT_congr hΔ hΔ (instTTy hft ha Obj.zeroTy) (foldr_piE_natCode_ty as hBi) (Thm.refl hΔ) hf0 happ
      exact ih hΔ has hBi happ' (fun i hi => hds (i + 1) (Nat.succ_lt_succ hi))

private theorem numT_allN_eq (n : Nat) (B : VExpr) :
    Thm env Γ (numT (encExpr (allN n B)) =ₒ (List.replicate n zero).foldr (fun _ acc => piE natCode acc) (numT (encExpr B))) := by
  induction n with
  | zero => simp only [allN, List.replicate_zero, List.foldr_nil]; exact Thm.refl (numTTy _)
  | succ n ih =>
    simp only [allN, all, List.replicate_succ, List.foldr_cons]
    have h1 : Thm env Γ (numT (encExpr (.forallE nat (allN n B))) =ₒ piE natCode (numT (encExpr (allN n B)))) :=
      numT_enc_forallE (env := env) (Γ := Γ) nat (allN n B)
    have h2 := piE_congr natCodeTy natCodeTy (numTTy (encExpr (allN n B)))
      (foldr_piE_natCode_ty (List.replicate n zero) (numTTy _)) (Thm.refl natCodeTy) ih
    exact Thm.trans (numTTy _) (piETy natCodeTy (numTTy _))
      (piETy natCodeTy (foldr_piE_natCode_ty (List.replicate n zero) (numTTy _))) h1 h2

private theorem foldr_const_eq_replicate : ∀ (as : List VExpr) (B : VExpr),
    as.foldr (fun _ acc => piE natCode acc) B = (List.replicate as.length zero).foldr (fun _ acc => piE natCode acc) B
  | [], _ => rfl
  | _ :: t, B => congrArg (piE natCode) (foldr_const_eq_replicate t B)

/-- Lift any closed `Thm (bounded natEnv) [] (allN n B)` and instantiate at `n` target `natCode` terms. -/
theorem BInhabT_closed_allN {n : Nat} {B : VExpr}
    (hB : Thm (bounded natEnv) [] (allN n B))
    {Δ : VExpr} {as : List VExpr} (hΔ : Tm env Γ Δ) (has : Tms env Γ as) (hlen : as.length = n)
    (hds : ∀ i (hi : i < as.length), Thm env Γ (BDeriv natT Δ (as[i]) (as[i]) natCode)) :
    Thm env Γ (BInhabT Δ (instArgsT as (numT (encExpr B)))) := by
  subst hlen
  have hl := BInhabT_of_closed hB hΔ
  have heq := numT_allN_eq (env := env) (Γ := Γ) as.length B
  rw [← foldr_const_eq_replicate as (numT (encExpr B))] at heq
  have hl' := BInhabT_congr hΔ hΔ (numTTy _) (foldr_piE_natCode_ty as (numTTy _)) (Thm.refl hΔ) heq hl
  exact BInhabT_allN_apply as hΔ has (numTTy _) hl' hds

theorem BInhabT_EqNT_symm {Δ a b : VExpr} (hΔ : Tm env Γ Δ) (ha : Tm env Γ a) (hb : Tm env Γ b)
    (hda : Thm env Γ (BDeriv natT Δ a a natCode)) (hdb : Thm env Γ (BDeriv natT Δ b b natCode))
    (hab : Thm env Γ (BInhabT Δ (EqNT a b))) : Thm env Γ (BInhabT Δ (EqNT b a)) := by
  have hc : Thm (bounded natEnv) [] (allN 2 (Obj.imp (EqN (.bvar 1) (.bvar 0)) (EqN (.bvar 0) (.bvar 1)))) :=
    Thm.allI (Thm.allI (Thm.introH (EqNTy (.bvar (.succ .zero)) (.bvar .zero)) fun h =>
      Thm.symm (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero)) (h.cast (by simp only [VExpr.lift, obj_simp, liftVar]))))
  have has : Tms env Γ [a, b] := .cons ha (.cons hb .nil)
  have hl := BInhabT_closed_allN (as := [a, b]) hc hΔ has rfl
    (fun i hi => by match i with | 0 => exact hda | 1 => exact hdb)
  have heq : Thm env Γ (instArgsT [a, b] (numT (encExpr (Obj.imp (EqN (.bvar 1) (.bvar 0)) (EqN (.bvar 0) (.bvar 1))))) =ₒ
      impE (EqNT a b) (EqNT b a)) := by
    orw_ [← impE_numT, ← EqNT_numT, ← EqNT_numT, numT_bvarE_lit 1, numT_bvarE_lit 0,
      instArgsT_impE _ has, instArgsT_EqNT _ has, instArgsT_EqNT _ has,
      instArgsT_bvarE_val _ has 1 a, instArgsT_bvarE_val0 _ has b]
  exact BInhabT_mp hΔ (by otype) (by otype) (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) heq hl) hab

theorem BInhabT_EqNT_trans {Δ a b c : VExpr}
    (hΔ : Tm env Γ Δ) (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c)
    (hda : Thm env Γ (BDeriv natT Δ a a natCode)) (hdb : Thm env Γ (BDeriv natT Δ b b natCode))
    (hdc : Thm env Γ (BDeriv natT Δ c c natCode))
    (hab : Thm env Γ (BInhabT Δ (EqNT a b))) (hbc : Thm env Γ (BInhabT Δ (EqNT b c))) :
    Thm env Γ (BInhabT Δ (EqNT a c)) := by
  have hcl : Thm (bounded natEnv) [] (allN 3 (Obj.imp (EqN (.bvar 2) (.bvar 1)) (Obj.imp (EqN (.bvar 1) (.bvar 0)) (EqN (.bvar 2) (.bvar 0))))) := by
    refine Thm.allI (Thm.allI (Thm.allI (Thm.introH (EqNTy (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero))) fun h1 => ?_)))
    refine (Thm.introH (Q := (.bvar 3) =ₒ (.bvar 1)) (EqNTy (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero))) fun h2 => ?_).cast (by simp only [VExpr.lift, obj_simp])
    have h1' : Thm (bounded natEnv) _ ((.bvar 4) =ₒ (.bvar 3)) := (h1.weak (A := (.bvar 2) =ₒ (.bvar 1))).cast (by simp only [VExpr.lift, obj_simp])
    have h2' : Thm (bounded natEnv) _ ((.bvar 3) =ₒ (.bvar 2)) := h2.cast (by simp only [VExpr.lift, obj_simp])
    exact (Thm.trans (.bvar (.succ (.succ (.succ (.succ .zero))))) (.bvar (.succ (.succ (.succ .zero)))) (.bvar (.succ (.succ .zero))) h1' h2').cast (by simp only [VExpr.lift, obj_simp])
  have has : Tms env Γ [a, b, c] := .cons ha (.cons hb (.cons hc .nil))
  have hl := BInhabT_closed_allN (as := [a, b, c]) hcl hΔ has rfl
    (fun i hi => by match i with | 0 => exact hda | 1 => exact hdb | 2 => exact hdc)
  have heq : Thm env Γ (instArgsT [a, b, c] (numT (encExpr (Obj.imp (EqN (.bvar 2) (.bvar 1)) (Obj.imp (EqN (.bvar 1) (.bvar 0)) (EqN (.bvar 2) (.bvar 0)))))) =ₒ
      impE (EqNT a b) (impE (EqNT b c) (EqNT a c))) := by
    orw_ [← impE_numT, ← impE_numT, ← EqNT_numT, ← EqNT_numT, ← EqNT_numT,
      numT_bvarE_lit 2, numT_bvarE_lit 1, numT_bvarE_lit 0,
      instArgsT_impE _ has, instArgsT_impE _ has,
      instArgsT_EqNT _ has, instArgsT_EqNT _ has, instArgsT_EqNT _ has,
      instArgsT_bvarE_val _ has 2 a, instArgsT_bvarE_val _ has 1 b, instArgsT_bvarE_val0 _ has c]
  have h1 := BInhabT_mp hΔ (by otype) (by otype) (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) heq hl) hab
  exact BInhabT_mp hΔ (by otype) (by otype) h1 hbc

private theorem liftT_tmplH_closed {hs : List VExpr} {m : VExpr}
    (hh : Tms env Γ hs) (hm : Tm env Γ m)
    (hin : ∀ x ∈ hs, ∀ k : Nat, Thm env Γ (liftT m x (lit k) =ₒ x)) :
    ∀ (B : VExpr) (j : Nat), B.ClosedN (j + hs.length) →
      Thm env Γ (liftT m (tmplH hs B j) (lit j) =ₒ tmplH hs B j)
  | .bvar i, j, hcl => by
    simp only [tmplH]
    by_cases h1 : i < j
    · simp only [ite_eq_left h1]; orw_ [numT_bvar i, numT_lit i, liftT_bvar_lt hm (litTy i) (litTy j) (lit_lt h1), ← numT_lit i, ← numT_bvar i]
    · simp only [ite_eq_right h1]
      have h2 : i - j < hs.length := by simp [VExpr.ClosedN] at hcl; omega
      simp only [ite_eq_left h2]
      exact hin _ (getD_mem h2) j
  | .sort u, j, _ => by simp only [tmplH]; orw_ [numT_sort, liftT_sort]
  | .const c ls, j, _ => by simp only [tmplH]; orw_ [numT_const, liftT_const]
  | .app f b, j, hcl => by
    simp only [tmplH]; orw_ [liftT_app, liftT_tmplH_closed hh hm hin f j hcl.1, liftT_tmplH_closed hh hm hin b j hcl.2]
  | .lam A b, j, hcl => by
    have ihb := liftT_tmplH_closed hh hm hin b (j + 1) (by simpa [Nat.add_right_comm] using hcl.2)
    rw [lit_eq_succ] at ihb
    simp only [tmplH]; orw_ [liftT_lam, liftT_tmplH_closed hh hm hin A j hcl.1, ihb]
  | .forallE A b, j, hcl => by
    have ihb := liftT_tmplH_closed hh hm hin b (j + 1) (by simpa [Nat.add_right_comm] using hcl.2)
    rw [lit_eq_succ] at ihb
    simp only [tmplH]; orw_ [liftT_forallE, liftT_tmplH_closed hh hm hin A j hcl.1, ihb]
  | .proj s i e, j, hcl => by
    simp only [tmplH]; orw_ [liftT_proj, liftT_tmplH_closed hh hm hin e j hcl]

private theorem lookup_replicate_nat : ∀ {k i : Nat}, i < k → Lookup (List.replicate k nat) i nat
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, 0, _ => .zero
  | _ + 1, _ + 1, hi => (lookup_replicate_nat (Nat.lt_of_succ_lt_succ hi)).succ

private theorem bvar_replicate_nat {k i : Nat} (hi : i < k) :
    Tm (bounded natEnv) (List.replicate k nat) (.bvar i) :=
  .bvar (lookup_replicate_nat hi)

private theorem valF_closedN (f : PR) (n : Nat) : (valF f n).ClosedN (n + 1) := by
  have hargT : ∀ (s k : Nat), s + k ≤ n + 1 → Tms (bounded natEnv) (List.replicate (n + 1) nat) (args s k) := fun s k hsk => by
    induction k generalizing s with
    | zero => exact .nil
    | succ k ih => exact .cons (bvar_replicate_nat (by omega)) (ih (s + 1) (by omega))
  exact bdefeq_closedN_nats (k := n + 1) (EqNTy (env := bounded natEnv) (Γ := List.replicate (n + 1) nat)
    (evTy (hargT 1 n (by omega))) (bvar_replicate_nat (Nat.zero_lt_succ n)))

private theorem Tms_map_litT : ∀ {vs : List VExpr}, Tms env Γ vs → Tms env Γ (vs.map litT)
  | [], .nil => .nil
  | _ :: _, .cons hv hvs => .cons (litTTy hv) (Tms_map_litT hvs)

omit [ObjEnv env] in
private theorem Tms_append : ∀ {l1 l2 : List VExpr}, Tms env Γ l1 → Tms env Γ l2 → Tms env Γ (l1 ++ l2)
  | [], _, .nil, h2 => h2
  | _ :: _, _, .cons h1 hl1, h2 => .cons h1 (Tms_append hl1 h2)

omit [ObjEnv env] in
private theorem Tms_reverse : ∀ {vs : List VExpr}, Tms env Γ vs → Tms env Γ vs.reverse
  | [], .nil => .nil
  | _ :: _, .cons hv hvs => by
    rw [List.reverse_cons]; exact Tms_append (Tms_reverse hvs) (.cons hv .nil)

private theorem tmplH_litT_aux (B : VExpr) (l : List VExpr) :
    ∀ (hs : List VExpr), Tms env Γ l → Tms env Γ hs →
    Thm env Γ (instArgsT (l.map litT) (tmplH (hs.map litT) B l.length) =ₒ
      tmplH ((l.reverse ++ hs).map litT) B 0) := by
  induction l with
  | nil =>
    intro hs _ hhs
    simp only [List.map_nil, List.length_nil, List.reverse_nil, List.nil_append]
    rw [instArgsT_nil]
    exact Thm.refl (tmplHTy (Tms_map_litT hhs) B 0)
  | cons v t ih =>
    intro hs h hhs
    cases h with | cons hv ht =>
      simp only [List.map_cons, List.length_cons]
      rw [instArgsT_cons, List.length_map]
      have hhs_in : ∀ x ∈ hs.map litT, ∀ k : Nat, Thm env Γ (instT x (litT v) (lit k) =ₒ x) := by
        intro x hx k
        rcases List.mem_map.1 hx with ⟨y, hy, rfl⟩
        have hyT : Tm env Γ y := by
          clear hv ht hx; induction hhs with
          | nil => cases hy
          | cons h1 _ ih => rcases List.mem_cons.1 hy with rfl | hm; exact h1; exact ih hm
        exact Obj.instT_litT (litTTy hv) (litTy k) hyT
      have hstep := instT_tmplH_num (env := env) (Γ := Γ) (hs := hs.map litT)
        (Tms_map_litT hhs) hhs_in (litTTy hv) (fun k => Obj.liftT_litT (litTy k) Obj.zeroTy hv) B t.length
      have hcon := instArgsT_congr (t.map litT) (Tms_map_litT ht) hstep
        (instTTy (tmplHTy (Tms_map_litT hhs) B (t.length + 1)) (litTTy hv) (litTy t.length))
        (tmplHTy (Tms_map_litT (.cons hv hhs)) B t.length)
      have hih := ih (v :: hs) ht (.cons hv hhs)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hih ⊢
      exact Thm.trans
        (instArgsTTy (t.map litT) (Tms_map_litT ht) (instTTy (tmplHTy (Tms_map_litT hhs) B _) (litTTy hv) (litTy _)))
        (instArgsTTy (t.map litT) (Tms_map_litT ht) (tmplHTy (Tms_map_litT (.cons hv hhs)) B _))
        (tmplHTy (Tms_map_litT (Tms_append (Tms_reverse ht) (.cons hv hhs))) B 0)
        hcon hih

/-- Rewrite `tmplH (vs.map litT) B 0` directly to `instArgsT (vs.reverse.map litT) (numT (encExpr B))`. -/
theorem tmplH_litT_eq_instArgsT (B : VExpr) {vs : List VExpr} (hvs : Tms env Γ vs) :
    Thm env Γ (tmplH (vs.map litT) B 0 =ₒ instArgsT (vs.reverse.map litT) (numT (encExpr B))) := by
  have hrm := Tms_map_litT (Tms_reverse hvs)
  have h1 := tmplH_litT_aux B vs.reverse [] (Tms_reverse hvs) .nil
  simp only [List.reverse_reverse, List.append_nil, List.map_nil] at h1
  have hnil := tmplH_nil (env := env) (Γ := Γ) B vs.reverse.length
  have h2 := instArgsT_congr (vs.reverse.map litT) hrm hnil (tmplHTy .nil B vs.reverse.length) (by otype)
  exact Thm.trans
    (tmplHTy (Tms_map_litT hvs) B 0)
    (instArgsTTy (vs.reverse.map litT) hrm (tmplHTy .nil B vs.reverse.length))
    (instArgsTTy (vs.reverse.map litT) hrm (by otype))
    (Thm.symm (instArgsTTy (vs.reverse.map litT) hrm (tmplHTy .nil B vs.reverse.length))
      (tmplHTy (Tms_map_litT hvs) B 0) h1) h2

private theorem allN_all : ∀ (k : Nat) (P : VExpr), allN k (all P) = allN (k + 1) P
  | 0, _ => rfl
  | k + 1, P => congrArg all (allN_all k P)

private theorem allN_intro : ∀ (k : Nat) {P : VExpr},
    Thm (bounded natEnv) (List.replicate k nat) P → Thm (bounded natEnv) [] (allN k P)
  | 0, _, h => h
  | k + 1, P, h => by
    rw [← allN_all k P]
    exact allN_intro k (Thm.allI (by simpa only [List.replicate_succ] using h))

end SubCodeLaws

section SubCodeNat
variable {Γ : List VExpr}
set_option maxHeartbeats 1200000

/-- Internalized PR graph equality via `ok_exists`: for any PR code `f` and `n`-element list `xs`,
`BInhabT Δ (tmplH (litT (ev f xs) :: xs.map litT) (valF f n) 0)`. -/
theorem BInhabT_pr_valF (f : PR) (n : Nat) {Δ : VExpr} {xs : List VExpr}
    (hΔ : Tm (bounded natEnv) Γ Δ) (hxs : Tms (bounded natEnv) Γ xs) (hlen : xs.length = n) :
    Thm (bounded natEnv) Γ (BInhabT Δ (tmplH (litT (ev f xs) :: xs.map litT) (valF f n) 0)) := by
  obtain ⟨z, s, hA⟩ := bchkNat_isChecker.allH
  obtain ⟨τ, hτ⟩ := ok_exists hA bchkNat_isChecker f n
  have hp := hτ (Γ := Γ) hxs hlen
  unfold okF at hp
  have hhsT : Tms (bounded natEnv) Γ (litT (ev f xs) :: xs.map litT) := by
    refine .cons (by otype) ?_
    clear hp hlen; induction hxs with
    | nil => exact .nil
    | cons hx _ ih => exact .cons (by otype) ih
  have hin : ∀ x ∈ (litT (ev f xs) :: xs.map litT), ∀ k : Nat, Thm (bounded natEnv) Γ (liftT (lenListT Δ) x (lit k) =ₒ x) := by
    intro x hx k
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · exact Obj.liftT_litT (by otype) (litTy k) (by otype)
    · have hyT : Tm (bounded natEnv) Γ y := by
        clear hp hlen hhsT; induction hxs with
        | nil => cases hy
        | cons h1 _ ih => rcases List.mem_cons.1 hy with rfl | hm; exact h1; exact ih hm
      exact Obj.liftT_litT (by otype) (litTy k) hyT
  have hcl := liftT_tmplH_closed hhsT (by otype : Tm (bounded natEnv) Γ (lenListT Δ)) hin (valF f n) 0
    (by simp [List.length_map, hlen]; exact valF_closedN f n)
  rw [lit_zero] at hcl
  exact BInhabT_of_bchk_closed hΔ (tmplHTy hhsT (valF f n) 0) (by otype) hcl hp

/-- Generic PR graph-to-target bridge: given `ev f (args 1 n) =ₒ target` in `bounded natEnv`,
derives `BInhabT Δ (instArgsT ((ev f xs :: xs).reverse.map litT) (numT (encExpr (EqN target (.bvar 0)))))`. -/
theorem BInhabT_pr_eq (f : PR) (n : Nat) (target : VExpr)
    (htarget : Tm (bounded natEnv) (List.replicate (n + 1) nat) target)
    (hev_gen : Thm (bounded natEnv) (List.replicate (n + 1) nat) (ev f (args 1 n) =ₒ target))
    {Δ : VExpr} {xs : List VExpr} (hΔ : Tm (bounded natEnv) Γ Δ) (hxs : Tms (bounded natEnv) Γ xs) (hlen : xs.length = n) :
    Thm (bounded natEnv) Γ (BInhabT Δ (instArgsT ((ev f xs :: xs).reverse.map litT) (numT (encExpr (EqN target (.bvar 0)))))) := by
  have h1 := BInhabT_pr_valF f n hΔ hxs hlen
  have hvs : Tms (bounded natEnv) Γ (ev f xs :: xs) := .cons (evTy hxs) hxs
  let as := (ev f xs :: xs).reverse.map litT
  have has : Tms (bounded natEnv) Γ as := Tms_map_litT (Tms_reverse hvs)
  have htm := tmplH_litT_eq_instArgsT (valF f n) hvs
  have h1' : Thm (bounded natEnv) Γ (BInhabT Δ (instArgsT as (numT (encExpr (valF f n))))) :=
    BInhabT_congr hΔ hΔ (tmplHTy (Tms_map_litT hvs) (valF f n) 0) (instArgsTTy as has (by otype)) (Thm.refl hΔ) htm h1
  have hargT : ∀ (s k : Nat), s + k ≤ n + 1 → Tms (bounded natEnv) (List.replicate (n + 1) nat) (args s k) := fun s k hsk => by
    induction k generalizing s with
    | zero => exact .nil
    | succ k ih => exact .cons (bvar_replicate_nat (by omega)) (ih (s + 1) (by omega))
  have hbridge_open : Thm (bounded natEnv) (List.replicate (n + 1) nat) (Obj.imp (valF f n) (EqN target (.bvar 0))) := by
    refine Thm.introH (EqNTy (evTy (hargT 1 n (by omega))) (bvar_replicate_nat (Nat.zero_lt_succ n))) fun h => ?_
    have hev_w : Thm (bounded natEnv) (valF f n :: List.replicate (n + 1) nat)
        ((ev f (args 1 n)).lift =ₒ target.lift) := by
      simpa only [VExpr.lift, EqN_liftN] using hev_gen.weak (A := valF f n)
    have h' : Thm (bounded natEnv) (valF f n :: List.replicate (n + 1) nat)
        ((ev f (args 1 n)).lift =ₒ (VExpr.bvar 0).lift) := by
      simpa only [valF, VExpr.lift, EqN_liftN] using h
    have htr := Thm.trans (htarget.weak (B := valF f n)) ((evTy (hargT 1 n (by omega))).weak (B := valF f n))
      ((bvar_replicate_nat (Nat.zero_lt_succ n)).weak (B := valF f n))
      (Thm.symm ((evTy (hargT 1 n (by omega))).weak (B := valF f n)) (htarget.weak (B := valF f n)) hev_w) h'
    simpa only [VExpr.lift, EqN_liftN] using htr
  have hbridge : Thm (bounded natEnv) [] (allN (n + 1) (Obj.imp (valF f n) (EqN target (.bvar 0)))) :=
    allN_intro (n + 1) hbridge_open
  have has_len : as.length = n + 1 := by simp [as, hlen]
  have hds : ∀ i (hi : i < as.length), Thm (bounded natEnv) Γ (BDeriv natT Δ (as[i]) (as[i]) natCode) := by
    intro i hi
    have hmem : as[i] ∈ as := List.getElem_mem hi
    rcases List.mem_map.1 hmem with ⟨y, hy, heq⟩
    have hyT : Tm (bounded natEnv) Γ y := by
      rcases List.mem_cons.1 (List.mem_reverse.1 hy) with rfl | hy'
      · exact evTy hxs
      · clear h1 h1' htm hbridge hbridge_open hi hmem heq hy hvs has has_len hlen; induction hxs with
        | nil => cases hy'
        | cons h1 _ ih => rcases List.mem_cons.1 hy' with rfl | hm; exact h1; exact ih hm
    rw [← heq]; exact BDeriv_litT_ty hΔ hyT
  have hcl := BInhabT_closed_allN (as := as) hbridge hΔ has has_len hds
  have himp : Thm (bounded natEnv) Γ (instArgsT as (numT (encExpr (Obj.imp (valF f n) (EqN target (.bvar 0))))) =ₒ
      impE (instArgsT as (numT (encExpr (valF f n)))) (instArgsT as (numT (encExpr (EqN target (.bvar 0)))))) := by
    have h1 := instArgsT_congr as has (osymm (impE_numT (valF f n) (EqN target (.bvar 0))))
    have h2 := instArgsT_impE as has (by otype : Tm (bounded natEnv) Γ (numT (encExpr (valF f n)))) (by otype : Tm (bounded natEnv) Γ (numT (encExpr (EqN target (.bvar 0)))))
    exact Thm.trans (instArgsTTy as has (by otype)) (instArgsTTy as has (by otype))
      (impETy (instArgsTTy as has (by otype)) (instArgsTTy as has (by otype))) h1 h2
  exact BInhabT_mp hΔ (instArgsTTy as has (by otype)) (instArgsTTy as has (by otype))
    (BInhabT_congr hΔ hΔ (instArgsTTy as has (by otype))
      (impETy (instArgsTTy as has (by otype)) (instArgsTTy as has (by otype))) (Thm.refl hΔ) himp hcl) h1'

/-- Convert `ok_exists` PR graph equality into `EqNT` for `appE`, `lamE`, `instT`, `liftT`. -/
theorem BInhabT_litT_app {Δ a b : VExpr} (hΔ : Tm (bounded natEnv) Γ Δ) (ha : Tm (bounded natEnv) Γ a) (hb : Tm (bounded natEnv) Γ b) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (appTT (litT a) (litT b)) (litT (appE a b)))) := by
  let f : PR := tagC 7 3 (cpair (var 0) (var 1))
  have hev_gen : Thm (bounded natEnv) (List.replicate 3 nat) (ev f (args 1 2) =ₒ EvalPR.appT (.bvar 1) (.bvar 2)) := by
    simp only [f, args, EvalPR.appT, tagT, List.replicate]
    orw_ [ev_tagC (by otype), ev_cpair (by otype)]
  have hev : Thm (bounded natEnv) Γ (ev f [a, b] =ₒ appE a b) := by
    unfold f appE tagT
    orw_ [ev_tagC (by otype), ev_cpair (by otype)]
  have h1 := BInhabT_pr_eq f 2 (EvalPR.appT (.bvar 1) (.bvar 2)) (by otype) hev_gen hΔ (.cons ha (.cons hb .nil)) rfl
  have has : Tms (bounded natEnv) Γ [litT b, litT a, litT (ev f [a, b])] := by otype
  have hred : Thm (bounded natEnv) Γ (instArgsT [litT b, litT a, litT (ev f [a, b])]
      (numT (encExpr (EqN (EvalPR.appT (.bvar 1) (.bvar 2)) (.bvar 0)))) =ₒ
      EqNT (appTT (litT a) (litT b)) (litT (appE a b))) := by
    orw_ [← EqNT_numT, ← appTT_numT, numT_bvarE_lit 1, numT_bvarE_lit 2, numT_bvarE_lit 0,
      instArgsT_EqNT _ has, instArgsT_appTT _ has,
      instArgsT_bvarE_val _ has 1 (litT a), instArgsT_bvarE_val _ has 2 (litT b), instArgsT_bvarE_val0 _ has (litT (ev f [a, b])), hev]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred h1

theorem BInhabT_litT_lam {Δ D b : VExpr} (hΔ : Tm (bounded natEnv) Γ Δ) (hD : Tm (bounded natEnv) Γ D) (hb : Tm (bounded natEnv) Γ b) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (lamTT (litT D) (litT b)) (litT (lamE D b)))) := by
  let f : PR := tagC 7 4 (cpair (var 0) (var 1))
  have hev_gen : Thm (bounded natEnv) (List.replicate 3 nat) (ev f (args 1 2) =ₒ EvalPR.lamT (.bvar 1) (.bvar 2)) := by
    simp only [f, args, EvalPR.lamT, tagT, List.replicate]
    orw_ [ev_tagC (by otype), ev_cpair (by otype)]
  have hev : Thm (bounded natEnv) Γ (ev f [D, b] =ₒ lamE D b) := by
    unfold f lamE tagT
    orw_ [ev_tagC (by otype), ev_cpair (by otype)]
  have h1 := BInhabT_pr_eq f 2 (EvalPR.lamT (.bvar 1) (.bvar 2)) (by otype) hev_gen hΔ (.cons hD (.cons hb .nil)) rfl
  have has : Tms (bounded natEnv) Γ [litT b, litT D, litT (ev f [D, b])] := by otype
  have hred : Thm (bounded natEnv) Γ (instArgsT [litT b, litT D, litT (ev f [D, b])]
      (numT (encExpr (EqN (EvalPR.lamT (.bvar 1) (.bvar 2)) (.bvar 0)))) =ₒ
      EqNT (lamTT (litT D) (litT b)) (litT (lamE D b))) := by
    orw_ [← EqNT_numT, ← lamTT_numT, numT_bvarE_lit 1, numT_bvarE_lit 2, numT_bvarE_lit 0,
      instArgsT_EqNT _ has, instArgsT_lamTT _ has,
      instArgsT_bvarE_val _ has 1 (litT D), instArgsT_bvarE_val _ has 2 (litT b), instArgsT_bvarE_val0 _ has (litT (ev f [D, b])), hev]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred h1

theorem BInhabT_litT_inst {Δ e a k : VExpr} (hΔ : Tm (bounded natEnv) Γ Δ) (he : Tm (bounded natEnv) Γ e) (ha : Tm (bounded natEnv) Γ a) (hk : Tm (bounded natEnv) Γ k) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (instTT (litT e) (litT a) (litT k)) (litT (instT e a k)))) := by
  have hev_gen : Thm (bounded natEnv) (List.replicate 4 nat) (ev instC (args 1 3) =ₒ instT (.bvar 1) (.bvar 2) (.bvar 3)) := by
    simp only [args, List.replicate]; exact Thm.refl (by otype)
  have h1 := BInhabT_pr_eq instC 3 (instT (.bvar 1) (.bvar 2) (.bvar 3)) (by otype) hev_gen hΔ (.cons he (.cons ha (.cons hk .nil))) rfl
  have has : Tms (bounded natEnv) Γ [litT k, litT a, litT e, litT (instT e a k)] := by otype
  have hred : Thm (bounded natEnv) Γ (instArgsT [litT k, litT a, litT e, litT (instT e a k)]
      (numT (encExpr (EqN (instT (.bvar 1) (.bvar 2) (.bvar 3)) (.bvar 0)))) =ₒ
      EqNT (instTT (litT e) (litT a) (litT k)) (litT (instT e a k))) := by
    orw_ [← EqNT_numT, ← instTT_numT, numT_bvarE_lit 1, numT_bvarE_lit 2, numT_bvarE_lit 3, numT_bvarE_lit 0,
      instArgsT_EqNT _ has, instArgsT_instTT _ has,
      instArgsT_bvarE_val _ has 1 (litT e), instArgsT_bvarE_val _ has 2 (litT a),
      instArgsT_bvarE_val _ has 3 (litT k), instArgsT_bvarE_val0 _ has (litT (instT e a k))]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred h1

theorem BInhabT_litT_lift {Δ m e k : VExpr} (hΔ : Tm (bounded natEnv) Γ Δ) (hm : Tm (bounded natEnv) Γ m) (he : Tm (bounded natEnv) Γ e) (hk : Tm (bounded natEnv) Γ k) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (liftTT (litT m) (litT e) (litT k)) (litT (liftT m e k)))) := by
  have hev_gen : Thm (bounded natEnv) (List.replicate 4 nat) (ev liftC (args 1 3) =ₒ liftT (.bvar 1) (.bvar 2) (.bvar 3)) := by
    simp only [args, List.replicate]; exact Thm.refl (by otype)
  have h1 := BInhabT_pr_eq liftC 3 (liftT (.bvar 1) (.bvar 2) (.bvar 3)) (by otype) hev_gen hΔ (.cons hm (.cons he (.cons hk .nil))) rfl
  have has : Tms (bounded natEnv) Γ [litT k, litT e, litT m, litT (liftT m e k)] := by otype
  have hred : Thm (bounded natEnv) Γ (instArgsT [litT k, litT e, litT m, litT (liftT m e k)]
      (numT (encExpr (EqN (liftT (.bvar 1) (.bvar 2) (.bvar 3)) (.bvar 0)))) =ₒ
      EqNT (liftTT (litT m) (litT e) (litT k)) (litT (liftT m e k))) := by
    orw_ [← EqNT_numT, ← liftTT_numT, numT_bvarE_lit 1, numT_bvarE_lit 2, numT_bvarE_lit 3, numT_bvarE_lit 0,
      instArgsT_EqNT _ has, instArgsT_liftTT _ has,
      instArgsT_bvarE_val _ has 1 (litT m), instArgsT_bvarE_val _ has 2 (litT e),
      instArgsT_bvarE_val _ has 3 (litT k), instArgsT_bvarE_val0 _ has (litT (liftT m e k))]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred h1

/-! ### Unconditional `subCodeT` Laws (All 7) -/

private theorem eqNT_trans {Δ a b c : VExpr}
    (hda : Thm (bounded natEnv) Γ (BDeriv natT Δ a a natCode))
    (hdb : Thm (bounded natEnv) Γ (BDeriv natT Δ b b natCode))
    (hdc : Thm (bounded natEnv) Γ (BDeriv natT Δ c c natCode))
    (hab : Thm (bounded natEnv) Γ (BInhabT Δ (EqNT a b))) (hbc : Thm (bounded natEnv) Γ (BInhabT Δ (EqNT b c)))
    (hΔ : Tm (bounded natEnv) Γ Δ := by otype) (ha : Tm (bounded natEnv) Γ a := by otype) (hb : Tm (bounded natEnv) Γ b := by otype) (hc : Tm (bounded natEnv) Γ c := by otype) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT a c)) :=
  BInhabT_EqNT_trans hΔ ha hb hc hda hdb hdc hab hbc

private theorem instTT_df {Δ e1 e2 a1 a2 k1 k2 : VExpr}
    (hde : Thm (bounded natEnv) Γ (BDeriv natT Δ e1 e2 natCode))
    (hda : Thm (bounded natEnv) Γ (BDeriv natT Δ a1 a2 natCode))
    (hdk : Thm (bounded natEnv) Γ (BDeriv natT Δ k1 k2 natCode))
    (hΔ : Tm (bounded natEnv) Γ Δ := by otype) (he1 : Tm (bounded natEnv) Γ e1 := by otype) (he2 : Tm (bounded natEnv) Γ e2 := by otype)
    (ha1 : Tm (bounded natEnv) Γ a1 := by otype) (ha2 : Tm (bounded natEnv) Γ a2 := by otype)
    (hk1 : Tm (bounded natEnv) Γ k1 := by otype) (hk2 : Tm (bounded natEnv) Γ k2 := by otype) :
    Thm (bounded natEnv) Γ (BDeriv natT Δ (instTT e1 a1 k1) (instTT e2 a2 k2) natCode) :=
  BDeriv_instTT_defeq hΔ he1 he2 ha1 ha2 hk1 hk2 hde hda hdk

private theorem liftTT_df {Δ m1 m2 e1 e2 k1 k2 : VExpr}
    (hdm : Thm (bounded natEnv) Γ (BDeriv natT Δ m1 m2 natCode))
    (hde : Thm (bounded natEnv) Γ (BDeriv natT Δ e1 e2 natCode))
    (hdk : Thm (bounded natEnv) Γ (BDeriv natT Δ k1 k2 natCode))
    (hΔ : Tm (bounded natEnv) Γ Δ := by otype) (hm1 : Tm (bounded natEnv) Γ m1 := by otype) (hm2 : Tm (bounded natEnv) Γ m2 := by otype)
    (he1 : Tm (bounded natEnv) Γ e1 := by otype) (he2 : Tm (bounded natEnv) Γ e2 := by otype)
    (hk1 : Tm (bounded natEnv) Γ k1 := by otype) (hk2 : Tm (bounded natEnv) Γ k2 := by otype) :
    Thm (bounded natEnv) Γ (BDeriv natT Δ (liftTT m1 e1 k1) (liftTT m2 e2 k2) natCode) :=
  BDeriv_liftTT_defeq hΔ hm1 hm2 he1 he2 hk1 hk2 hdm hde hdk

private theorem appTT_df {Δ f1 f2 a1 a2 : VExpr}
    (hdf : Thm (bounded natEnv) Γ (BDeriv natT Δ f1 f2 natCode))
    (hda : Thm (bounded natEnv) Γ (BDeriv natT Δ a1 a2 natCode))
    (hΔ : Tm (bounded natEnv) Γ Δ := by otype) (hf1 : Tm (bounded natEnv) Γ f1 := by otype) (hf2 : Tm (bounded natEnv) Γ f2 := by otype)
    (ha1 : Tm (bounded natEnv) Γ a1 := by otype) (ha2 : Tm (bounded natEnv) Γ a2 := by otype) :
    Thm (bounded natEnv) Γ (BDeriv natT Δ (appTT f1 a1) (appTT f2 a2) natCode) :=
  BDeriv_appTT_defeq hΔ hf1 hf2 ha1 ha2 hdf hda

private theorem lamTT_df {Δ D1 D2 b1 b2 : VExpr}
    (hdD : Thm (bounded natEnv) Γ (BDeriv natT Δ D1 D2 natCode))
    (hdb : Thm (bounded natEnv) Γ (BDeriv natT Δ b1 b2 natCode))
    (hΔ : Tm (bounded natEnv) Γ Δ := by otype) (hD1 : Tm (bounded natEnv) Γ D1 := by otype) (hD2 : Tm (bounded natEnv) Γ D2 := by otype)
    (hb1 : Tm (bounded natEnv) Γ b1 := by otype) (hb2 : Tm (bounded natEnv) Γ b2 := by otype) :
    Thm (bounded natEnv) Γ (BDeriv natT Δ (lamTT D1 b1) (lamTT D2 b2) natCode) :=
  BDeriv_lamTT_defeq hΔ hD1 hD2 hb1 hb2 hdD hdb

private theorem subCodeT_df {Δ ρ t : VExpr} (k : VExpr)
    (hc : Thm (bounded natEnv) Γ (CtxNatCodeT Δ ρ)) (hdt : Thm (bounded natEnv) Γ (BDeriv natT Δ t t natCode))
    (hΔ : Tm (bounded natEnv) Γ Δ := by otype) (hρ : Tm (bounded natEnv) Γ ρ := by otype) (hk : Tm (bounded natEnv) Γ k := by otype) (ht : Tm (bounded natEnv) Γ t := by otype) :
    Thm (bounded natEnv) Γ (BDeriv natT Δ (subCodeT ρ k t) (subCodeT ρ k t) natCode) :=
  BDeriv_subCodeT_ty hΔ hρ hk ht hc hdt

private theorem litT_of_ctx {Δ ρ : VExpr} (t : VExpr)
    (_ : Thm (bounded natEnv) Γ (CtxNatCodeT Δ ρ))
    (hΔ : Tm (bounded natEnv) Γ Δ := by otype) (ht : Tm (bounded natEnv) Γ t := by otype) :
    Thm (bounded natEnv) Γ (BDeriv natT Δ (litT t) (litT t) natCode) :=
  BDeriv_litT_ty hΔ ht

private theorem BInhabT_instTT_congr_left {Δ e1 e2 a k : VExpr}
    (hd1 : Thm (bounded natEnv) Γ (BDeriv natT Δ e1 e1 natCode)) (hd2 : Thm (bounded natEnv) Γ (BDeriv natT Δ e2 e2 natCode))
    (hda : Thm (bounded natEnv) Γ (BDeriv natT Δ a a natCode)) (hdk : Thm (bounded natEnv) Γ (BDeriv natT Δ k k natCode))
    (heq : Thm (bounded natEnv) Γ (BInhabT Δ (EqNT e1 e2)))
    (hΔ : Tm (bounded natEnv) Γ Δ := by otype) (he1 : Tm (bounded natEnv) Γ e1 := by otype) (he2 : Tm (bounded natEnv) Γ e2 := by otype)
    (ha : Tm (bounded natEnv) Γ a := by otype) (hk : Tm (bounded natEnv) Γ k := by otype) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (instTT e1 a k) (instTT e2 a k))) := by
  have hc : Thm (bounded natEnv) [] (allN 4 (Obj.imp (EqN (.bvar 3) (.bvar 2))
      (EqN (instT (.bvar 3) (.bvar 1) (.bvar 0)) (instT (.bvar 2) (.bvar 1) (.bvar 0))))) :=
    Thm.allI (Thm.allI (Thm.allI (Thm.allI (Thm.introH (by otype) fun h => by
      have h' : Thm (bounded natEnv) _ ((.bvar 4) =ₒ (.bvar 3)) := h.cast (by simp only [VExpr.lift, obj_simp])
      orw_ [h']))))
  have has : Tms (bounded natEnv) Γ [e1, e2, a, k] := .cons he1 (.cons he2 (.cons ha (.cons hk .nil)))
  have hl := BInhabT_closed_allN (as := [e1, e2, a, k]) hc hΔ has rfl
    (fun i hi => by match i with | 0 => exact hd1 | 1 => exact hd2 | 2 => exact hda | 3 => exact hdk)
  have hred : Thm (bounded natEnv) Γ (instArgsT [e1, e2, a, k] (numT (encExpr (Obj.imp (EqN (.bvar 3) (.bvar 2))
      (EqN (instT (.bvar 3) (.bvar 1) (.bvar 0)) (instT (.bvar 2) (.bvar 1) (.bvar 0)))))) =ₒ
      impE (EqNT e1 e2) (EqNT (instTT e1 a k) (instTT e2 a k))) := by
    orw_ [← impE_numT, ← EqNT_numT, ← EqNT_numT, ← instTT_numT, ← instTT_numT,
      numT_bvarE_lit 3, numT_bvarE_lit 2, numT_bvarE_lit 1, numT_bvarE_lit 0,
      instArgsT_impE _ has,
      instArgsT_EqNT _ has, instArgsT_EqNT _ has,
      instArgsT_instTT _ has,
      instArgsT_instTT _ has,
      instArgsT_bvarE_val _ has 3 e1, instArgsT_bvarE_val _ has 2 e2,
      instArgsT_bvarE_val _ has 1 a, instArgsT_bvarE_val0 _ has k]
  exact BInhabT_mp hΔ (by otype) (by otype) (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl) heq

theorem BInhabT_subCodeT_congr_c :
    Thm (bounded natEnv) [] (∀ₒ ρ, ∀ₒ Δ, ∀ₒ k, ∀ₒ t1, ∀ₒ t2,
      CtxNatCodeT Δ ρ →ₒ BDeriv natT Δ t1 t1 natCode →ₒ BDeriv natT Δ t2 t2 natCode →ₒ
      BInhabT Δ (EqNT t1 t2) →ₒ BInhabT Δ (EqNT (subCodeT ρ k t1) (subCodeT ρ k t2))) := by
  refine Thm.sind (P := ∀ₒ Δ, ∀ₒ k, ∀ₒ t1, ∀ₒ t2,
      CtxNatCodeT Δ (.bvar 4) →ₒ BDeriv natT Δ t1 t1 natCode →ₒ BDeriv natT Δ t2 t2 natCode →ₒ
      BInhabT Δ (EqNT t1 t2) →ₒ BInhabT Δ (EqNT (subCodeT (.bvar 4) k t1) (subCodeT (.bvar 4) k t2))) (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hc; ointro_c hd1; ointro_c hd2; ointro_c heq
  -- ctx: 0: heq, 1: hd2, 2: hd1, 3: hc, 4: t2, 5: t1, 6: k, 7: Δ, 8: ih, 9: ρ
  refine cases_zero_succ (by otype : Tm (bounded natEnv) _ (.bvar 9)) (by otype) ?_ ?_
  · ointro_c hz; olift_c heq; orw_ [hz, subCodeT_zero, subCodeT_zero]; exact heq
  · ointro_c; ointro_c hS; olift_c ih; olift_c hc; olift_c hd1; olift_c hd2; olift_c heq
    ohave hρp : (.bvar 11 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by orw_ [hS, Obj.pair_fst_snd]
    orw_ [hρp] at hc; orw_ [hρp]
    have hhd := CtxNatCodeT_head hc
    have htl := CtxNatCodeT_tail hc
    ohave hlt : (snd (.bvar 1) <ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) :=
      snd_lt_succ_pair (by otype : Tm (bounded natEnv) _ (.bvar 1))
    orw_ [← hρp] at hlt
    have s1 := Thm.allE ih (by otype : Tm (bounded natEnv) _ (snd (.bvar 1))); onorm_c at s1
    have s2 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (s1.mp hlt) (by otype : Tm (bounded natEnv) _ (.bvar 9))) (STy (by otype : Tm (bounded natEnv) _ (.bvar 8))))
      (by otype : Tm (bounded natEnv) _ (.bvar 7))) (by otype : Tm (bounded natEnv) _ (.bvar 6)); onorm_c at s2
    have hrec := (((s2.mp htl).mp hd1).mp hd2).mp heq
    orw_ [subCodeT_cons, subCodeT_cons]
    exact BInhabT_instTT_congr_left
      (subCodeT_df (S (.bvar 8)) htl hd1)
      (subCodeT_df (S (.bvar 8)) htl hd2)
      hhd (litT_of_ctx (.bvar 8) htl) hrec

theorem BInhabT_subCodeT_congr {Δ ρ k t1 t2 : VExpr}
    (hΔ : Tm (bounded natEnv) Γ Δ) (hρ : Tm (bounded natEnv) Γ ρ) (hk : Tm (bounded natEnv) Γ k) (ht1 : Tm (bounded natEnv) Γ t1) (ht2 : Tm (bounded natEnv) Γ t2)
    (hc : Thm (bounded natEnv) Γ (CtxNatCodeT Δ ρ))
    (hd1 : Thm (bounded natEnv) Γ (BDeriv natT Δ t1 t1 natCode)) (hd2 : Thm (bounded natEnv) Γ (BDeriv natT Δ t2 t2 natCode))
    (heq : Thm (bounded natEnv) Γ (BInhabT Δ (EqNT t1 t2))) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (subCodeT ρ k t1) (subCodeT ρ k t2))) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE BInhabT_subCodeT_congr_c.weak0 hρ) hΔ) hk) ht1) ht2
  onorm_c at s; exact (((s.mp hc).mp hd1).mp hd2).mp heq

private theorem instT_liftT_succ_c :
    Thm (bounded natEnv) [] (allN 3 (EqN (instT (liftT (S (.bvar 0)) (.bvar 2) zero) (.bvar 1) (.bvar 0))
      (liftT (.bvar 0) (.bvar 2) zero))) := by
  refine Thm.allI (Thm.allI (Thm.allI ?_))
  simp only [allN]
  have h0 : Tm (bounded natEnv) [nat, nat, nat] (.bvar 0) := .bvar .zero
  have h1 : Tm (bounded natEnv) [nat, nat, nat] (.bvar 1) := .bvar (.succ .zero)
  have h2 : Tm (bounded natEnv) [nat, nat, nat] (.bvar 2) := .bvar (.succ (.succ .zero))
  have hab : Thm (bounded natEnv) [nat, nat, nat]
      (liftT (S (.bvar 0)) (.bvar 2) zero =ₒ liftT (lit 1) (liftT (.bvar 0) (.bvar 2) zero) (.bvar 0)) :=
    osymm (liftT_liftT_absorb h0 h2 Obj.zeroTy h0 (zero_le h0) (by orw_ [zero_add h0]; exact le_refl h0))
  orw_ [hab, instT_liftT_self (liftTTy h0 h2 Obj.zeroTy) h1 h0]

/-- Helper: `instTT (liftTT (litT (S k)) r (litT 0)) a (litT k) = liftTT (litT k) r (litT 0)`. -/
private theorem BInhabT_instTT_liftT_succ {Δ r a k : VExpr}
    (hk : Tm (bounded natEnv) Γ k)
    (hdr : Thm (bounded natEnv) Γ (BDeriv natT Δ r r natCode)) (hda : Thm (bounded natEnv) Γ (BDeriv natT Δ a a natCode))
    (hΔ : Tm (bounded natEnv) Γ Δ := by otype) (hr : Tm (bounded natEnv) Γ r := by otype) (ha : Tm (bounded natEnv) Γ a := by otype) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (instTT (liftTT (litT (S k)) r (litT zero)) a (litT k)) (liftTT (litT k) r (litT zero)))) := by
  have has : Tms (bounded natEnv) Γ [r, a, litT k] := .cons hr (.cons ha (.cons (by otype) .nil))
  have hl := BInhabT_closed_allN (as := [r, a, litT k]) instT_liftT_succ_c hΔ has rfl
    (fun i hi => by match i with | 0 => exact hdr | 1 => exact hda | 2 => exact BDeriv_litT_ty hΔ hk)
  have hred : Thm (bounded natEnv) Γ (instArgsT [r, a, litT k] (numT (encExpr (EqN (instT (liftT (S (.bvar 0)) (.bvar 2) zero) (.bvar 1) (.bvar 0))
      (liftT (.bvar 0) (.bvar 2) zero)))) =ₒ
      EqNT (instTT (liftTT (litT (S k)) r (litT zero)) a (litT k)) (liftTT (litT k) r (litT zero))) := by
    orw_ [← EqNT_numT, ← instTT_numT, ← liftTT_numT, ← liftTT_numT,
      numT_S (.bvar 0), numT_bvarE_lit 2, numT_bvarE_lit 1, numT_bvarE_lit 0, numT_zero_litT,
      instArgsT_EqNT _ has,
      instArgsT_instTT _ has,
      instArgsT_liftTT _ has,
      instArgsT_liftTT _ has,
      instArgsT_appE _ has,
      instArgsT_closed_expr Incomplete.succ (by simp [Incomplete.succ, VExpr.ClosedN]) _ has,
      instArgsT_litT _ has Obj.zeroTy,
      instArgsT_bvarE_val _ has 2 r, instArgsT_bvarE_val _ has 1 a, instArgsT_bvarE_val0 _ has (litT k),
      appE_succ_litT hk]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl

theorem BInhabT_litT_bvarE {Δ i : VExpr} (hΔ : Tm (bounded natEnv) Γ Δ) (hi : Tm (bounded natEnv) Γ i) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (bvarETT (litT i)) (litT (bvarE i)))) := by
  let f : PR := tagC 7 0 (var 0)
  have hev_gen : Thm (bounded natEnv) (List.replicate 2 nat) (ev f (args 1 1) =ₒ bvarE (.bvar 1)) := by
    simp only [f, args, bvarE, tagT, List.replicate]
    orw_ [ev_tagC (by otype)]
  have hev : Thm (bounded natEnv) Γ (ev f [i] =ₒ bvarE i) := by
    unfold f bvarE tagT
    orw_ [ev_tagC (by otype)]
  have h1 := BInhabT_pr_eq f 1 (bvarE (.bvar 1)) (by otype) hev_gen hΔ (.cons hi .nil) rfl
  have has : Tms (bounded natEnv) Γ [litT i, litT (ev f [i])] := by otype
  have hred : Thm (bounded natEnv) Γ (instArgsT [litT i, litT (ev f [i])]
      (numT (encExpr (EqN (bvarE (.bvar 1)) (.bvar 0)))) =ₒ
      EqNT (bvarETT (litT i)) (litT (bvarE i))) := by
    orw_ [← EqNT_numT, ← bvarETT_numT, numT_bvarE_lit 1, numT_bvarE_lit 0,
      instArgsT_EqNT _ has, instArgsT_bvarETT _ has,
      instArgsT_bvarE_val _ has 1 (litT i), instArgsT_bvarE_val0 _ has (litT (ev f [i])), hev]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred h1

theorem BInhabT_litT_const {Δ c ls : VExpr} (hΔ : Tm (bounded natEnv) Γ Δ) (hc : Tm (bounded natEnv) Γ c) (hls : Tm (bounded natEnv) Γ ls) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (constETT (litT c) (litT ls)) (litT (constE c ls)))) := by
  let f : PR := tagC 7 2 (cpair (var 0) (var 1))
  have hev_gen : Thm (bounded natEnv) (List.replicate 3 nat) (ev f (args 1 2) =ₒ constE (.bvar 1) (.bvar 2)) := by
    simp only [f, args, constE, tagT, List.replicate]
    orw_ [ev_tagC (by otype), ev_cpair (by otype)]
  have hev : Thm (bounded natEnv) Γ (ev f [c, ls] =ₒ constE c ls) := by
    unfold f constE tagT
    orw_ [ev_tagC (by otype), ev_cpair (by otype)]
  have h1 := BInhabT_pr_eq f 2 (constE (.bvar 1) (.bvar 2)) (by otype) hev_gen hΔ (.cons hc (.cons hls .nil)) rfl
  have has : Tms (bounded natEnv) Γ [litT ls, litT c, litT (ev f [c, ls])] := by otype
  have hred : Thm (bounded natEnv) Γ (instArgsT [litT ls, litT c, litT (ev f [c, ls])]
      (numT (encExpr (EqN (constE (.bvar 1) (.bvar 2)) (.bvar 0)))) =ₒ
      EqNT (constETT (litT c) (litT ls)) (litT (constE c ls))) := by
    orw_ [← EqNT_numT, ← constETT_numT, numT_bvarE_lit 1, numT_bvarE_lit 2, numT_bvarE_lit 0,
      instArgsT_EqNT _ has, instArgsT_constETT _ has,
      instArgsT_bvarE_val _ has 1 (litT c), instArgsT_bvarE_val _ has 2 (litT ls), instArgsT_bvarE_val0 _ has (litT (ev f [c, ls])), hev]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred h1

private theorem BInhabT_litT_leqS1 {Δ k m : VExpr} (hΔ : Tm (bounded natEnv) Γ Δ) (hk : Tm (bounded natEnv) Γ k) (hm : Tm (bounded natEnv) Γ m)
    (hlt : Thm (bounded natEnv) Γ (k <ₒ m)) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (leqS1TT (litT k) (litT m)) (litT zero))) := by
  let f : PR := leq (PR.succ (var 0)) (var 1)
  have hev_gen : Thm (bounded natEnv) (List.replicate 3 nat) (ev f (args 1 2) =ₒ sub (S (.bvar 1)) (.bvar 2)) := by
    simp only [f, args, List.replicate]; orw_ [ev_leq rfl (by otype)]
  have hev : Thm (bounded natEnv) Γ (ev f [k, m] =ₒ zero) := by
    unfold f; orw_ [ev_leq rfl (by otype)]; exact hlt
  have h1 := BInhabT_pr_eq f 2 (sub (S (.bvar 1)) (.bvar 2)) (by otype) hev_gen hΔ (.cons hk (.cons hm .nil)) rfl
  have has : Tms (bounded natEnv) Γ [litT m, litT k, litT (ev f [k, m])] := by otype
  have hred : Thm (bounded natEnv) Γ (instArgsT [litT m, litT k, litT (ev f [k, m])]
      (numT (encExpr (EqN (sub (S (.bvar 1)) (.bvar 2)) (.bvar 0)))) =ₒ
      EqNT (leqS1TT (litT k) (litT m)) (litT zero)) := by
    orw_ [← EqNT_numT, ← leqS1TT_numT, numT_bvarE_lit 1, numT_bvarE_lit 2, numT_bvarE_lit 0,
      instArgsT_EqNT _ has, instArgsT_leqS1TT _ has,
      instArgsT_bvarE_val _ has 1 (litT k), instArgsT_bvarE_val _ has 2 (litT m), instArgsT_bvarE_val0 _ has (litT (ev f [k, m])), hev]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred h1

private theorem BInhabT_instTT_bvarE_lt {Δ k r m : VExpr}
    (hΔ : Tm (bounded natEnv) Γ Δ) (hk : Tm (bounded natEnv) Γ k) (hr : Tm (bounded natEnv) Γ r) (hm : Tm (bounded natEnv) Γ m)
    (hdr : Thm (bounded natEnv) Γ (BDeriv natT Δ r r natCode)) (hkm : Thm (bounded natEnv) Γ (k <ₒ m)) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (instTT (litT (bvarE k)) r (litT m)) (litT (bvarE k)))) := by
  have hlt_closed : Thm (bounded natEnv) [] (allN 3 (Obj.imp (EqN (sub (S (.bvar 2)) (.bvar 0)) zero)
      (EqN (instT (bvarE (.bvar 2)) (.bvar 1) (.bvar 0)) (bvarE (.bvar 2))))) := by
    refine Thm.allI (Thm.allI (Thm.allI (Thm.introH (EqNTy (by otype) Obj.zeroTy) fun hle => ?_)))
    have hlt_i : Thm (bounded natEnv) _ (.bvar 3 <ₒ .bvar 1) :=
      hle.cast (by simp only [VExpr.lift, obj_simp])
    exact (instT_bvarE_lt (.bvar (.succ (.succ (.succ .zero)))) (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero)) hlt_i).cast
      (by simp only [VExpr.lift, obj_simp])
  have has : Tms (bounded natEnv) Γ [litT k, r, litT m] := .cons (by otype) (.cons hr (.cons (by otype) .nil))
  have hl := BInhabT_closed_allN (as := [litT k, r, litT m]) hlt_closed hΔ has rfl
    (fun j hj => by match j with | 0 => exact BDeriv_litT_ty hΔ hk | 1 => exact hdr | 2 => exact BDeriv_litT_ty hΔ hm)
  have hred : Thm (bounded natEnv) Γ (instArgsT [litT k, r, litT m] (numT (encExpr (Obj.imp (EqN (sub (S (.bvar 2)) (.bvar 0)) zero)
      (EqN (instT (bvarE (.bvar 2)) (.bvar 1) (.bvar 0)) (bvarE (.bvar 2)))))) =ₒ
      impE (EqNT (leqS1TT (litT k) (litT m)) (litT zero)) (EqNT (instTT (bvarETT (litT k)) r (litT m)) (bvarETT (litT k)))) := by
    orw_ [← impE_numT, ← EqNT_numT, ← EqNT_numT, ← leqS1TT_numT, ← instTT_numT, ← bvarETT_numT,
      numT_bvarE_lit 2, numT_bvarE_lit 1, numT_bvarE_lit 0, numT_zero_litT,
      instArgsT_impE _ has,
      instArgsT_EqNT _ has, instArgsT_EqNT _ has,
      instArgsT_leqS1TT _ has,
      instArgsT_instTT _ has,
      instArgsT_bvarETT _ has,
      instArgsT_litT _ has Obj.zeroTy,
      instArgsT_bvarE_val _ has 2 (litT k), instArgsT_bvarE_val _ has 1 r, instArgsT_bvarE_val0 _ has (litT m)]
  have hstep := BInhabT_mp hΔ (by otype) (by otype) (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl)
    (BInhabT_litT_leqS1 hΔ hk hm hkm)
  have hbv := BInhabT_litT_bvarE hΔ hk
  have hdbv := BDeriv_bvarETT_defeq hΔ (by otype) (by otype) (BDeriv_litT_ty hΔ hk)
  have hdlit := BDeriv_litT_ty hΔ (bvarETy hk)
  have hbv_s := BInhabT_EqNT_symm hΔ (by otype) (by otype) hdbv hdlit hbv
  have hc1 := BInhabT_instTT_congr_left hdlit hdbv hdr (BDeriv_litT_ty hΔ hm) hbv_s
  have hc2 := eqNT_trans (instTT_df hdlit hdr (BDeriv_litT_ty hΔ hm))
    (instTT_df hdbv hdr (BDeriv_litT_ty hΔ hm)) hdbv hc1 hstep
  exact eqNT_trans (instTT_df hdlit hdr (BDeriv_litT_ty hΔ hm)) hdbv hdlit hc2 hbv

private theorem BInhabT_instTT_bvarE_eq {Δ k r : VExpr}
    (hΔ : Tm (bounded natEnv) Γ Δ) (hk : Tm (bounded natEnv) Γ k) (hr : Tm (bounded natEnv) Γ r)
    (hdr : Thm (bounded natEnv) Γ (BDeriv natT Δ r r natCode)) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (instTT (litT (bvarE k)) r (litT k)) (liftTT (litT k) r (litT zero)))) := by
  have heq_closed : Thm (bounded natEnv) [] (allN 2 (EqN (instT (bvarE (.bvar 0)) (.bvar 1) (.bvar 0)) (liftT (.bvar 0) (.bvar 1) zero))) :=
    Thm.allI (Thm.allI (instT_bvarE_eq (by otype) (by otype)))
  have has : Tms (bounded natEnv) Γ [r, litT k] := .cons hr (.cons (by otype) .nil)
  have hl := BInhabT_closed_allN (as := [r, litT k]) heq_closed hΔ has rfl
    (fun j hj => by match j with | 0 => exact hdr | 1 => exact BDeriv_litT_ty hΔ hk)
  have hred : Thm (bounded natEnv) Γ (instArgsT [r, litT k] (numT (encExpr (EqN (instT (bvarE (.bvar 0)) (.bvar 1) (.bvar 0)) (liftT (.bvar 0) (.bvar 1) zero)))) =ₒ
      EqNT (instTT (bvarETT (litT k)) r (litT k)) (liftTT (litT k) r (litT zero))) := by
    orw_ [← EqNT_numT, ← instTT_numT, ← bvarETT_numT, ← liftTT_numT,
      numT_bvarE_lit 1, numT_bvarE_lit 0, numT_zero_litT,
      instArgsT_EqNT _ has,
      instArgsT_instTT _ has,
      instArgsT_bvarETT _ has,
      instArgsT_liftTT _ has,
      instArgsT_litT _ has Obj.zeroTy,
      instArgsT_bvarE_val _ has 1 r, instArgsT_bvarE_val0 _ has (litT k)]
  have hstep := BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl
  have hdbv := BDeriv_bvarETT_defeq hΔ (by otype) (by otype) (BDeriv_litT_ty hΔ hk)
  have hdlit := BDeriv_litT_ty hΔ (bvarETy hk)
  have hbv_s := BInhabT_EqNT_symm hΔ (by otype) (by otype) hdbv hdlit (BInhabT_litT_bvarE hΔ hk)
  have hc1 := BInhabT_instTT_congr_left hdlit hdbv hdr (BDeriv_litT_ty hΔ hk) hbv_s
  exact eqNT_trans (instTT_df hdlit hdr (BDeriv_litT_ty hΔ hk))
    (instTT_df hdbv hdr (BDeriv_litT_ty hΔ hk))
    (liftTT_df (BDeriv_litT_ty hΔ hk) hdr (BDeriv_litT_ty hΔ Obj.zeroTy))
    hc1 hstep

/-- **SubCode Law 1 (`bvar`, general `k`)**: unconditionally, for `i < lenListT ρ`,
`subCodeT ρ k (litT (bvarE (add i k))) = liftTT (litT k) (nthExprT i ρ 0) (litT 0)`. -/
theorem BInhabT_subCodeT_bvar_gen_c :
    Thm (bounded natEnv) [] (∀ₒ ρ, ∀ₒ Δ, ∀ₒ i, ∀ₒ k,
      CtxNatCodeT Δ ρ →ₒ i <ₒ lenListT ρ →ₒ
      BInhabT Δ (EqNT (subCodeT ρ k (litT (bvarE (add i k)))) (liftTT (litT k) (nthExprT i ρ zero) (litT zero)))) := by
  refine Thm.sind (P := ∀ₒ Δ, ∀ₒ i, ∀ₒ k,
      CtxNatCodeT Δ (.bvar 3) →ₒ i <ₒ lenListT (.bvar 3) →ₒ
      BInhabT Δ (EqNT (subCodeT (.bvar 3) k (litT (bvarE (add i k)))) (liftTT (litT k) (nthExprT i (.bvar 3) zero) (litT zero)))) (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hc; ointro_c hlt
  -- ctx: 0: hlt, 1: hc, 2: k, 3: i, 4: Δ, 5: ih, 6: ρ
  refine cases_zero_succ (by otype : Tm (bounded natEnv) _ (.bvar 6)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hlt; orw_ [hz, lenListT_zero] at hlt
    exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)
  · ointro_c; ointro_c hS; olift_c ih; olift_c hc; olift_c hlt
    ohave hρp : (.bvar 8 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by orw_ [hS, Obj.pair_fst_snd]
    orw_ [hρp] at hc; orw_ [hρp] at hlt; orw_ [hρp]
    have hhd := CtxNatCodeT_head hc
    have htl := CtxNatCodeT_tail hc
    orw_ [subCodeT_cons]
    refine cases_zero_succ (by otype : Tm (bounded natEnv) _ (.bvar 5)) (by otype) ?_ ?_
    · ointro_c hi0; olift_c hhd; olift_c htl
      orw_ [hi0, zero_add, nthExprT_zero_cons]
      ohave hlt_sub : (∀ₒ ρ', ∀ₒ m, .bvar 7 <ₒ m →ₒ
          CtxNatCodeT (.bvar 9) ρ' →ₒ
          BInhabT (.bvar 9) (EqNT (subCodeT ρ' m (litT (bvarE (.bvar 7)))) (litT (bvarE (.bvar 7))))) := by
        refine Thm.sind (P := ∀ₒ m, .bvar 7 <ₒ m →ₒ CtxNatCodeT (.bvar 9) (.bvar 1) →ₒ
            BInhabT (.bvar 9) (EqNT (subCodeT (.bvar 1) m (litT (bvarE (.bvar 7)))) (litT (bvarE (.bvar 7))))) (by otype) ?_
        unfold below; onorm_c; ointro_c ih'; ointro_c; ointro_c hkm; ointro_c hc'
        refine cases_zero_succ (by otype : Tm (bounded natEnv) _ (.bvar 4)) (by otype) ?_ ?_
        · ointro_c hz'; orw_ [hz', subCodeT_zero]
          exact BInhabT_EqNT_refl (by otype) (by otype) (BDeriv_litT_ty (by otype) (by otype))
        · ointro_c; ointro_c hS'; olift_c ih'; olift_c hkm; olift_c hc'
          ohave hρ' : (.bvar 6 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by orw_ [hS', Obj.pair_fst_snd]
          orw_ [hρ'] at hc'; orw_ [hρ']
          have hhd' := CtxNatCodeT_head hc'
          have htl' := CtxNatCodeT_tail hc'
          ohave hlt' : (snd (.bvar 1) <ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) :=
            snd_lt_succ_pair (by otype : Tm (bounded natEnv) _ (.bvar 1))
          orw_ [← hρ'] at hlt'
          have s1 := Thm.allE ih' (by otype : Tm (bounded natEnv) _ (snd (.bvar 1))); onorm_c at s1
          have s2 := Thm.allE (s1.mp hlt') (STy (by otype : Tm (bounded natEnv) _ (.bvar 4))); onorm_c at s2
          have hrec := (s2.mp (lt_of_lt_of_le (by otype) (by otype) (by otype) hkm (le_succ (by otype)))).mp htl'
          orw_ [subCodeT_cons]
          have hdlit := litT_of_ctx (bvarE (.bvar 12)) htl'
          have hdsub := subCodeT_df (S (.bvar 4)) htl' hdlit
          have hdm := litT_of_ctx (.bvar 4) htl'
          have hc1 := BInhabT_instTT_congr_left hdsub hdlit hhd' hdm hrec
          have hc2 := BInhabT_instTT_bvarE_lt (by otype : Tm (bounded natEnv) _ (.bvar 14)) (by otype : Tm (bounded natEnv) _ (.bvar 12))
            (by otype : Tm (bounded natEnv) _ (fst (.bvar 1))) (by otype : Tm (bounded natEnv) _ (.bvar 4)) hhd' hkm
          exact eqNT_trans (instTT_df hdsub hhd' hdm) (instTT_df hdlit hhd' hdm) hdlit hc1 hc2
      have s1 := Thm.allE (Thm.allE hlt_sub (by otype : Tm (bounded natEnv) _ (snd (.bvar 2)))) (STy (by otype : Tm (bounded natEnv) _ (.bvar 5))); onorm_c at s1
      have hinner := (s1.mp (lt_succ (by otype))).mp htl
      have hdlit := litT_of_ctx (bvarE (.bvar 5)) htl
      have hdsub := subCodeT_df (S (.bvar 5)) htl hdlit
      have hdk := litT_of_ctx (.bvar 5) htl
      have hc1 := BInhabT_instTT_congr_left hdsub hdlit hhd hdk hinner
      have hc2 := BInhabT_instTT_bvarE_eq (by otype : Tm (bounded natEnv) _ (.bvar 7)) (by otype : Tm (bounded natEnv) _ (.bvar 5))
        (by otype : Tm (bounded natEnv) _ (fst (.bvar 2))) hhd
      exact eqNT_trans (instTT_df hdsub hhd hdk) (instTT_df hdlit hhd hdk)
        (liftTT_df hdk hhd (litT_of_ctx zero htl)) hc1 hc2
    · ointro_c; ointro_c hiS; olift_c ih; olift_c hhd; olift_c htl; olift_c hlt; olift_c hρp
      orw_ [hiS, lenListT_cons] at hlt
      have hlt_j := le_of_succ_le_succ (by otype) (by otype) hlt
      orw_ [hiS, nthExprT_succ_cons]
      ohave hadd : (add (S (.bvar 1)) (.bvar 6) =ₒ add (.bvar 1) (S (.bvar 6))) := by
        orw_ [succ_add, add_succ]
      orw_ [hadd]
      ohave hlt_snd : (snd (.bvar 3) <ₒ S (pair (fst (.bvar 3)) (snd (.bvar 3)))) :=
        snd_lt_succ_pair (by otype : Tm (bounded natEnv) _ (.bvar 3))
      orw_ [← hρp] at hlt_snd
      have s1 := Thm.allE ih (by otype : Tm (bounded natEnv) _ (snd (.bvar 3))); onorm_c at s1
      have s2 := Thm.allE (Thm.allE (Thm.allE (s1.mp hlt_snd) (by otype : Tm (bounded natEnv) _ (.bvar 8))) (by otype : Tm (bounded natEnv) _ (.bvar 1))) (STy (by otype : Tm (bounded natEnv) _ (.bvar 6)))
      onorm_c at s2
      have hrec := (s2.mp htl).mp hlt_j
      ohave hdr : (BDeriv natT (.bvar 8) (nthExprT (.bvar 1) (snd (.bvar 3)) zero) (nthExprT (.bvar 1) (snd (.bvar 3)) zero) natCode) := by
        unfold CtxNatCodeT at htl
        have s := Thm.allE htl (by otype : Tm (bounded natEnv) _ (.bvar 1)); onorm_c at s; exact s.mp hlt_j
      have hdsub := subCodeT_df (S (.bvar 6)) htl (litT_of_ctx (bvarE (add (.bvar 1) (S (.bvar 6)))) htl)
      have hdz := litT_of_ctx zero htl
      have hdliftS := liftTT_df (litT_of_ctx (S (.bvar 6)) htl) hdr hdz
      have hdk := litT_of_ctx (.bvar 6) htl
      have hc1 := BInhabT_instTT_congr_left hdsub hdliftS hhd hdk hrec
      have hc2 := BInhabT_instTT_liftT_succ (by otype : Tm (bounded natEnv) _ (.bvar 6)) hdr hhd
      exact eqNT_trans (instTT_df hdsub hhd hdk) (instTT_df hdliftS hhd hdk) (liftTT_df hdk hdr hdz) hc1 hc2

/-- **SubCode Law 1 (`bvar` at `k = 0`)**: `subCodeT ρ 0 (litT (bvarE i)) = nthExprT i ρ 0`. -/
theorem BInhabT_subCodeT_bvar {Δ ρ i : VExpr}
    (hΔ : Tm (bounded natEnv) Γ Δ) (hρ : Tm (bounded natEnv) Γ ρ) (hi : Tm (bounded natEnv) Γ i)
    (hc : Thm (bounded natEnv) Γ (CtxNatCodeT Δ ρ)) (hlt : Thm (bounded natEnv) Γ (i <ₒ lenListT ρ)) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (subCodeT ρ zero (litT (bvarE i))) (nthExprT i ρ zero))) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE BInhabT_subCodeT_bvar_gen_c.weak0 hρ) hΔ) hi) Obj.zeroTy
  onorm_c at s; have h1 := (s.mp hc).mp hlt; orw_ [add_zero hi] at h1
  have hdr : Thm (bounded natEnv) Γ (BDeriv natT Δ (nthExprT i ρ zero) (nthExprT i ρ zero) natCode) := by
    unfold CtxNatCodeT at hc; have sc := Thm.allE hc hi; onorm_c at sc; exact sc.mp hlt
  have hz_closed : Thm (bounded natEnv) [] (allN 1 (EqN (liftT zero (.bvar 0) zero) (.bvar 0))) :=
    Thm.allI (liftT_zero_n (by otype) Obj.zeroTy)
  have has : Tms (bounded natEnv) Γ [nthExprT i ρ zero] := .cons (by otype) .nil
  have hl := BInhabT_closed_allN (as := [nthExprT i ρ zero]) hz_closed hΔ has rfl
    (fun j hj => by match j with | 0 => exact hdr)
  have hred : Thm (bounded natEnv) Γ (instArgsT [nthExprT i ρ zero] (numT (encExpr (EqN (liftT zero (.bvar 0) zero) (.bvar 0)))) =ₒ
      EqNT (liftTT (litT zero) (nthExprT i ρ zero) (litT zero)) (nthExprT i ρ zero)) := by
    orw_ [← EqNT_numT, ← liftTT_numT, numT_bvarE_lit 0, numT_zero_litT,
      instArgsT_EqNT _ has,
      instArgsT_liftTT _ has,
      instArgsT_litT _ has Obj.zeroTy,
      instArgsT_bvarE_val0 _ has (nthExprT i ρ zero)]
  have h2 := BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl
  have hdz := BDeriv_litT_ty hΔ Obj.zeroTy
  exact eqNT_trans (subCodeT_df zero hc (BDeriv_litT_ty hΔ (bvarETy hi))) (liftTT_df hdz hdr hdz) hdr h1 h2

private theorem BInhabT_instTT_const_lit {Δ c ls r k : VExpr}
    (hΔ : Tm (bounded natEnv) Γ Δ) (hc : Tm (bounded natEnv) Γ c) (hls : Tm (bounded natEnv) Γ ls) (hr : Tm (bounded natEnv) Γ r) (hk : Tm (bounded natEnv) Γ k)
    (hdr : Thm (bounded natEnv) Γ (BDeriv natT Δ r r natCode)) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (instTT (litT (constE c ls)) r (litT k)) (litT (constE c ls)))) := by
  have hc_closed : Thm (bounded natEnv) [] (allN 4 (EqN (instT (constE (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0)) (constE (.bvar 3) (.bvar 2)))) := by
    refine Thm.allI (Thm.allI (Thm.allI (Thm.allI ?_)))
    unfold constE tagT; exact instT_const (by otype) (by otype) (by otype)
  have has : Tms (bounded natEnv) Γ [litT c, litT ls, r, litT k] := .cons (by otype) (.cons (by otype) (.cons hr (.cons (by otype) .nil)))
  have hl := BInhabT_closed_allN (as := [litT c, litT ls, r, litT k]) hc_closed hΔ has rfl
    (fun j hj => by match j with | 0 => exact BDeriv_litT_ty hΔ hc | 1 => exact BDeriv_litT_ty hΔ hls | 2 => exact hdr | 3 => exact BDeriv_litT_ty hΔ hk)
  have hred : Thm (bounded natEnv) Γ (instArgsT [litT c, litT ls, r, litT k]
      (numT (encExpr (EqN (instT (constE (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0)) (constE (.bvar 3) (.bvar 2))))) =ₒ
      EqNT (instTT (constETT (litT c) (litT ls)) r (litT k)) (constETT (litT c) (litT ls))) := by
    orw_ [← EqNT_numT, ← instTT_numT, ← constETT_numT,
      numT_bvarE_lit 3, numT_bvarE_lit 2, numT_bvarE_lit 1, numT_bvarE_lit 0,
      instArgsT_EqNT _ has,
      instArgsT_instTT _ has,
      instArgsT_constETT _ has,
      instArgsT_bvarE_val _ has 3 (litT c), instArgsT_bvarE_val _ has 2 (litT ls),
      instArgsT_bvarE_val _ has 1 r, instArgsT_bvarE_val0 _ has (litT k)]
  have hstep := BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl
  have hcl := BInhabT_litT_const hΔ hc hls
  have hdt := BDeriv_constETT_defeq hΔ (by otype) (by otype) (by otype) (by otype) (BDeriv_litT_ty hΔ hc) (BDeriv_litT_ty hΔ hls)
  have hdlit := BDeriv_litT_ty hΔ (constETy hc hls)
  have hcl_s := BInhabT_EqNT_symm hΔ (by otype) (by otype) hdt hdlit hcl
  have hdk := BDeriv_litT_ty hΔ hk
  have hc1 := BInhabT_instTT_congr_left hdlit hdt hdr hdk hcl_s
  have hc2 := eqNT_trans (instTT_df hdlit hdr hdk) (instTT_df hdt hdr hdk) hdt hc1 hstep
  exact eqNT_trans (instTT_df hdlit hdr hdk) hdt hdlit hc2 hcl

/-- **SubCode Law 2 (`const`)**: `subCodeT ρ k (litT (constE c ls)) = litT (constE c ls)`. -/
theorem BInhabT_subCodeT_const_c :
    Thm (bounded natEnv) [] (∀ₒ ρ, ∀ₒ Δ, ∀ₒ c, ∀ₒ ls, ∀ₒ k,
      CtxNatCodeT Δ ρ →ₒ BInhabT Δ (EqNT (subCodeT ρ k (litT (constE c ls))) (litT (constE c ls)))) := by
  refine Thm.sind (P := ∀ₒ Δ, ∀ₒ c, ∀ₒ ls, ∀ₒ k,
      CtxNatCodeT Δ (.bvar 4) →ₒ BInhabT Δ (EqNT (subCodeT (.bvar 4) k (litT (constE c ls))) (litT (constE c ls)))) (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hc
  -- ctx: 0: hc, 1: k, 2: ls, 3: c, 4: Δ, 5: ih, 6: ρ
  refine cases_zero_succ (by otype : Tm (bounded natEnv) _ (.bvar 6)) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, subCodeT_zero]
    exact BInhabT_EqNT_refl (by otype) (by otype) (BDeriv_litT_ty (by otype) (by otype))
  · ointro_c; ointro_c hS; olift_c ih; olift_c hc
    ohave hρp : (.bvar 8 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by orw_ [hS, Obj.pair_fst_snd]
    orw_ [hρp] at hc; orw_ [hρp]
    have hhd := CtxNatCodeT_head hc
    have htl := CtxNatCodeT_tail hc
    ohave hlt : (snd (.bvar 1) <ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) :=
      snd_lt_succ_pair (by otype : Tm (bounded natEnv) _ (.bvar 1))
    orw_ [← hρp] at hlt
    have s1 := Thm.allE ih (by otype : Tm (bounded natEnv) _ (snd (.bvar 1))); onorm_c at s1
    have s2 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (s1.mp hlt) (by otype : Tm (bounded natEnv) _ (.bvar 6))) (by otype : Tm (bounded natEnv) _ (.bvar 5)))
      (by otype : Tm (bounded natEnv) _ (.bvar 4))) (STy (by otype : Tm (bounded natEnv) _ (.bvar 3))); onorm_c at s2
    have hrec := s2.mp htl
    orw_ [subCodeT_cons]
    have hdlit := litT_of_ctx (constE (.bvar 5) (.bvar 4)) htl
    have hdsub := subCodeT_df (S (.bvar 3)) htl hdlit
    have hdk := litT_of_ctx (.bvar 3) htl
    have hc1 := BInhabT_instTT_congr_left hdsub hdlit hhd hdk hrec
    have hc2 := BInhabT_instTT_const_lit (by otype : Tm (bounded natEnv) _ (.bvar 6)) (by otype : Tm (bounded natEnv) _ (.bvar 5))
      (by otype : Tm (bounded natEnv) _ (.bvar 4)) (by otype : Tm (bounded natEnv) _ (fst (.bvar 1))) (by otype : Tm (bounded natEnv) _ (.bvar 3)) hhd
    exact eqNT_trans (instTT_df hdsub hhd hdk) (instTT_df hdlit hhd hdk) hdlit hc1 hc2

theorem BInhabT_subCodeT_const {Δ ρ c ls k : VExpr}
    (hΔ : Tm (bounded natEnv) Γ Δ) (hρ : Tm (bounded natEnv) Γ ρ) (hc : Tm (bounded natEnv) Γ c) (hls : Tm (bounded natEnv) Γ ls) (hk : Tm (bounded natEnv) Γ k)
    (hctx : Thm (bounded natEnv) Γ (CtxNatCodeT Δ ρ)) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (subCodeT ρ k (litT (constE c ls))) (litT (constE c ls)))) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE BInhabT_subCodeT_const_c.weak0 hρ) hΔ) hc) hls) hk
  onorm_c at s; exact s.mp hctx

private theorem BInhabT_instTT_appTT {Δ f a r k : VExpr}
    (hk : Tm (bounded natEnv) Γ k)
    (hdf : Thm (bounded natEnv) Γ (BDeriv natT Δ f f natCode)) (hda : Thm (bounded natEnv) Γ (BDeriv natT Δ a a natCode))
    (hdr : Thm (bounded natEnv) Γ (BDeriv natT Δ r r natCode))
    (hΔ : Tm (bounded natEnv) Γ Δ := by otype) (hf : Tm (bounded natEnv) Γ f := by otype) (ha : Tm (bounded natEnv) Γ a := by otype) (hr : Tm (bounded natEnv) Γ r := by otype) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (instTT (appTT f a) r (litT k)) (appTT (instTT f r (litT k)) (instTT a r (litT k))))) := by
  have hc : Thm (bounded natEnv) [] (allN 4 (EqN (instT (EvalPR.appT (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0))
      (EvalPR.appT (instT (.bvar 3) (.bvar 1) (.bvar 0)) (instT (.bvar 2) (.bvar 1) (.bvar 0))))) :=
    Thm.allI (Thm.allI (Thm.allI (Thm.allI (instT_app (by otype) (by otype) (by otype) (by otype)))))
  have has : Tms (bounded natEnv) Γ [f, a, r, litT k] := .cons hf (.cons ha (.cons hr (.cons (by otype) .nil)))
  have hl := BInhabT_closed_allN (as := [f, a, r, litT k]) hc hΔ has rfl
    (fun j hj => by match j with | 0 => exact hdf | 1 => exact hda | 2 => exact hdr | 3 => exact BDeriv_litT_ty hΔ hk)
  have hred : Thm (bounded natEnv) Γ (instArgsT [f, a, r, litT k] (numT (encExpr (EqN (instT (EvalPR.appT (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0))
      (EvalPR.appT (instT (.bvar 3) (.bvar 1) (.bvar 0)) (instT (.bvar 2) (.bvar 1) (.bvar 0)))))) =ₒ
      EqNT (instTT (appTT f a) r (litT k)) (appTT (instTT f r (litT k)) (instTT a r (litT k)))) := by
    orw_ [← EqNT_numT, ← instTT_numT, ← appTT_numT, ← appTT_numT, ← instTT_numT, ← instTT_numT,
      numT_bvarE_lit 3, numT_bvarE_lit 2, numT_bvarE_lit 1, numT_bvarE_lit 0,
      instArgsT_EqNT _ has,
      instArgsT_instTT _ has,
      instArgsT_appTT _ has,
      instArgsT_appTT _ has,
      instArgsT_instTT _ has,
      instArgsT_instTT _ has,
      instArgsT_bvarE_val _ has 3 f, instArgsT_bvarE_val _ has 2 a,
      instArgsT_bvarE_val _ has 1 r, instArgsT_bvarE_val0 _ has (litT k)]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl

/-- **SubCode Law 3 (`app`)**: `subCodeT ρ k (litT (appE f a)) = appTT (subCodeT ρ k (litT f)) (subCodeT ρ k (litT a))`. -/
theorem BInhabT_subCodeT_app_c :
    Thm (bounded natEnv) [] (∀ₒ ρ, ∀ₒ Δ, ∀ₒ f, ∀ₒ a, ∀ₒ k,
      CtxNatCodeT Δ ρ →ₒ
      BInhabT Δ (EqNT (subCodeT ρ k (litT (appE f a))) (appTT (subCodeT ρ k (litT f)) (subCodeT ρ k (litT a))))) := by
  refine Thm.sind (P := ∀ₒ Δ, ∀ₒ f, ∀ₒ a, ∀ₒ k,
      CtxNatCodeT Δ (.bvar 4) →ₒ
      BInhabT Δ (EqNT (subCodeT (.bvar 4) k (litT (appE f a))) (appTT (subCodeT (.bvar 4) k (litT f)) (subCodeT (.bvar 4) k (litT a))))) (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hc
  refine cases_zero_succ (by otype : Tm (bounded natEnv) _ (.bvar 6)) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, subCodeT_zero, subCodeT_zero, subCodeT_zero]
    exact BInhabT_EqNT_symm (by otype) (by otype) (by otype)
      (BDeriv_appTT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) (BDeriv_litT_ty (by otype) (by otype)) (BDeriv_litT_ty (by otype) (by otype)))
      (BDeriv_litT_ty (by otype) (by otype)) (BInhabT_litT_app (by otype) (by otype) (by otype))
  · ointro_c; ointro_c hS; olift_c ih; olift_c hc
    ohave hρp : (.bvar 8 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by orw_ [hS, Obj.pair_fst_snd]
    orw_ [hρp] at hc; orw_ [hρp]
    have hhd := CtxNatCodeT_head hc
    have htl := CtxNatCodeT_tail hc
    ohave hlt : (snd (.bvar 1) <ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) :=
      snd_lt_succ_pair (by otype : Tm (bounded natEnv) _ (.bvar 1))
    orw_ [← hρp] at hlt
    have s1 := Thm.allE ih (by otype : Tm (bounded natEnv) _ (snd (.bvar 1))); onorm_c at s1
    have s2 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (s1.mp hlt) (by otype : Tm (bounded natEnv) _ (.bvar 6))) (by otype : Tm (bounded natEnv) _ (.bvar 5)))
      (by otype : Tm (bounded natEnv) _ (.bvar 4))) (STy (by otype : Tm (bounded natEnv) _ (.bvar 3))); onorm_c at s2
    have hrec := s2.mp htl
    orw_ [subCodeT_cons, subCodeT_cons, subCodeT_cons]
    have hdf := subCodeT_df (S (.bvar 3)) htl (litT_of_ctx (.bvar 5) htl)
    have hda := subCodeT_df (S (.bvar 3)) htl (litT_of_ctx (.bvar 4) htl)
    have hdapp := subCodeT_df (S (.bvar 3)) htl (litT_of_ctx (appE (.bvar 5) (.bvar 4)) htl)
    have hdk := litT_of_ctx (.bvar 3) htl
    have hc1 := BInhabT_instTT_congr_left hdapp (appTT_df hdf hda) hhd hdk hrec
    have hc2 := BInhabT_instTT_appTT (by otype : Tm (bounded natEnv) _ (.bvar 3)) hdf hda hhd
    exact eqNT_trans (instTT_df hdapp hhd hdk) (instTT_df (appTT_df hdf hda) hhd hdk)
      (appTT_df (instTT_df hdf hhd hdk) (instTT_df hda hhd hdk)) hc1 hc2

theorem BInhabT_subCodeT_app {Δ ρ f a k : VExpr}
    (hΔ : Tm (bounded natEnv) Γ Δ) (hρ : Tm (bounded natEnv) Γ ρ) (hf : Tm (bounded natEnv) Γ f) (ha : Tm (bounded natEnv) Γ a) (hk : Tm (bounded natEnv) Γ k)
    (hc : Thm (bounded natEnv) Γ (CtxNatCodeT Δ ρ)) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (subCodeT ρ k (litT (appE f a))) (appTT (subCodeT ρ k (litT f)) (subCodeT ρ k (litT a))))) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE BInhabT_subCodeT_app_c.weak0 hρ) hΔ) hf) ha) hk
  onorm_c at s; exact s.mp hc

private theorem BInhabT_instTT_lamTT {Δ D b r k : VExpr}
    (hk : Tm (bounded natEnv) Γ k)
    (hdD : Thm (bounded natEnv) Γ (BDeriv natT Δ D D natCode)) (hdb : Thm (bounded natEnv) Γ (BDeriv natT Δ b b natCode))
    (hdr : Thm (bounded natEnv) Γ (BDeriv natT Δ r r natCode))
    (hΔ : Tm (bounded natEnv) Γ Δ := by otype) (hD : Tm (bounded natEnv) Γ D := by otype) (hb : Tm (bounded natEnv) Γ b := by otype) (hr : Tm (bounded natEnv) Γ r := by otype) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (instTT (lamTT D b) r (litT k)) (lamTT (instTT D r (litT k)) (instTT b r (litT (S k)))))) := by
  have hc : Thm (bounded natEnv) [] (allN 4 (EqN (instT (EvalPR.lamT (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0))
      (EvalPR.lamT (instT (.bvar 3) (.bvar 1) (.bvar 0)) (instT (.bvar 2) (.bvar 1) (S (.bvar 0)))))) :=
    Thm.allI (Thm.allI (Thm.allI (Thm.allI (instT_lam (by otype) (by otype) (by otype) (by otype)))))
  have has : Tms (bounded natEnv) Γ [D, b, r, litT k] := .cons hD (.cons hb (.cons hr (.cons (by otype) .nil)))
  have hl := BInhabT_closed_allN (as := [D, b, r, litT k]) hc hΔ has rfl
    (fun j hj => by match j with | 0 => exact hdD | 1 => exact hdb | 2 => exact hdr | 3 => exact BDeriv_litT_ty hΔ hk)
  have hred : Thm (bounded natEnv) Γ (instArgsT [D, b, r, litT k] (numT (encExpr (EqN (instT (EvalPR.lamT (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0))
      (EvalPR.lamT (instT (.bvar 3) (.bvar 1) (.bvar 0)) (instT (.bvar 2) (.bvar 1) (S (.bvar 0))))))) =ₒ
      EqNT (instTT (lamTT D b) r (litT k)) (lamTT (instTT D r (litT k)) (instTT b r (litT (S k))))) := by
    orw_ [← EqNT_numT, ← instTT_numT, ← lamTT_numT, ← lamTT_numT, ← instTT_numT, ← instTT_numT,
      numT_S (.bvar 0), numT_bvarE_lit 3, numT_bvarE_lit 2, numT_bvarE_lit 1, numT_bvarE_lit 0,
      instArgsT_EqNT _ has,
      instArgsT_instTT _ has,
      instArgsT_lamTT _ has,
      instArgsT_lamTT _ has,
      instArgsT_instTT _ has,
      instArgsT_instTT _ has,
      instArgsT_appE _ has,
      instArgsT_closed_expr Incomplete.succ (by simp [Incomplete.succ, VExpr.ClosedN]) _ has,
      instArgsT_bvarE_val _ has 3 D, instArgsT_bvarE_val _ has 2 b,
      instArgsT_bvarE_val _ has 1 r, instArgsT_bvarE_val0 _ has (litT k),
      appE_succ_litT hk]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl

/-- **SubCode Law 4 (`lam`)**: `subCodeT ρ k (litT (lamE D b)) = lamTT (subCodeT ρ k (litT D)) (subCodeT ρ (S k) (litT b))`. -/
theorem BInhabT_subCodeT_lam_c :
    Thm (bounded natEnv) [] (∀ₒ ρ, ∀ₒ Δ, ∀ₒ D, ∀ₒ b, ∀ₒ k,
      CtxNatCodeT Δ ρ →ₒ
      BInhabT Δ (EqNT (subCodeT ρ k (litT (lamE D b))) (lamTT (subCodeT ρ k (litT D)) (subCodeT ρ (S k) (litT b))))) := by
  refine Thm.sind (P := ∀ₒ Δ, ∀ₒ D, ∀ₒ b, ∀ₒ k,
      CtxNatCodeT Δ (.bvar 4) →ₒ
      BInhabT Δ (EqNT (subCodeT (.bvar 4) k (litT (lamE D b))) (lamTT (subCodeT (.bvar 4) k (litT D)) (subCodeT (.bvar 4) (S k) (litT b))))) (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hc
  refine cases_zero_succ (by otype : Tm (bounded natEnv) _ (.bvar 6)) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, subCodeT_zero, subCodeT_zero, subCodeT_zero]
    exact BInhabT_EqNT_symm (by otype) (by otype) (by otype)
      (BDeriv_lamTT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) (BDeriv_litT_ty (by otype) (by otype)) (BDeriv_litT_ty (by otype) (by otype)))
      (BDeriv_litT_ty (by otype) (by otype)) (BInhabT_litT_lam (by otype) (by otype) (by otype))
  · ointro_c; ointro_c hS; olift_c ih; olift_c hc
    ohave hρp : (.bvar 8 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by orw_ [hS, Obj.pair_fst_snd]
    orw_ [hρp] at hc; orw_ [hρp]
    have hhd := CtxNatCodeT_head hc
    have htl := CtxNatCodeT_tail hc
    ohave hlt : (snd (.bvar 1) <ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) :=
      snd_lt_succ_pair (by otype : Tm (bounded natEnv) _ (.bvar 1))
    orw_ [← hρp] at hlt
    have s1 := Thm.allE ih (by otype : Tm (bounded natEnv) _ (snd (.bvar 1))); onorm_c at s1
    have s2 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (s1.mp hlt) (by otype : Tm (bounded natEnv) _ (.bvar 6))) (by otype : Tm (bounded natEnv) _ (.bvar 5)))
      (by otype : Tm (bounded natEnv) _ (.bvar 4))) (STy (by otype : Tm (bounded natEnv) _ (.bvar 3))); onorm_c at s2
    have hrec := s2.mp htl
    orw_ [subCodeT_cons, subCodeT_cons, subCodeT_cons]
    have hdD := subCodeT_df (S (.bvar 3)) htl (litT_of_ctx (.bvar 5) htl)
    have hdb := subCodeT_df (S (S (.bvar 3))) htl (litT_of_ctx (.bvar 4) htl)
    have hdlam := subCodeT_df (S (.bvar 3)) htl (litT_of_ctx (lamE (.bvar 5) (.bvar 4)) htl)
    have hdk := litT_of_ctx (.bvar 3) htl
    have hdSk := litT_of_ctx (S (.bvar 3)) htl
    have hc1 := BInhabT_instTT_congr_left hdlam (lamTT_df hdD hdb) hhd hdk hrec
    have hc2 := BInhabT_instTT_lamTT (by otype : Tm (bounded natEnv) _ (.bvar 3)) hdD hdb hhd
    exact eqNT_trans (instTT_df hdlam hhd hdk) (instTT_df (lamTT_df hdD hdb) hhd hdk)
      (lamTT_df (instTT_df hdD hhd hdk) (instTT_df hdb hhd hdSk)) hc1 hc2

theorem BInhabT_subCodeT_lam {Δ ρ D b k : VExpr}
    (hΔ : Tm (bounded natEnv) Γ Δ) (hρ : Tm (bounded natEnv) Γ ρ) (hD : Tm (bounded natEnv) Γ D) (hb : Tm (bounded natEnv) Γ b) (hk : Tm (bounded natEnv) Γ k)
    (hc : Thm (bounded natEnv) Γ (CtxNatCodeT Δ ρ)) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (subCodeT ρ k (litT (lamE D b))) (lamTT (subCodeT ρ k (litT D)) (subCodeT ρ (S k) (litT b))))) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE BInhabT_subCodeT_lam_c.weak0 hρ) hΔ) hD) hb) hk
  onorm_c at s; exact s.mp hc

private theorem BInhabT_instTT_instTT0 {Δ b a r k : VExpr}
    (hk : Tm (bounded natEnv) Γ k)
    (hdb : Thm (bounded natEnv) Γ (BDeriv natT Δ b b natCode)) (hda : Thm (bounded natEnv) Γ (BDeriv natT Δ a a natCode))
    (hdr : Thm (bounded natEnv) Γ (BDeriv natT Δ r r natCode))
    (hΔ : Tm (bounded natEnv) Γ Δ := by otype) (hb : Tm (bounded natEnv) Γ b := by otype) (ha : Tm (bounded natEnv) Γ a := by otype) (hr : Tm (bounded natEnv) Γ r := by otype) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (instTT (instTT b a (litT zero)) r (litT k))
      (instTT (instTT b r (litT (S k))) (instTT a r (litT k)) (litT zero)))) := by
  have hc : Thm (bounded natEnv) [] (allN 4 (EqN (instT (instT (.bvar 3) (.bvar 2) zero) (.bvar 1) (.bvar 0))
      (instT (instT (.bvar 3) (.bvar 1) (S (.bvar 0))) (instT (.bvar 2) (.bvar 1) (.bvar 0)) zero))) := by
    refine Thm.allI (Thm.allI (Thm.allI (Thm.allI ?_)))
    simp only [allN]
    have h0 : Tm (bounded natEnv) [nat, nat, nat, nat] (.bvar 0) := .bvar .zero
    have h1 : Tm (bounded natEnv) [nat, nat, nat, nat] (.bvar 1) := .bvar (.succ .zero)
    have h2 : Tm (bounded natEnv) [nat, nat, nat, nat] (.bvar 2) := .bvar (.succ (.succ .zero))
    have h3 : Tm (bounded natEnv) [nat, nat, nat, nat] (.bvar 3) := .bvar (.succ (.succ (.succ .zero)))
    orw_ [instT_instT h3 h2 h1 Obj.zeroTy h0 (zero_le h0), sub_zero h0]
  have has : Tms (bounded natEnv) Γ [b, a, r, litT k] := .cons hb (.cons ha (.cons hr (.cons (by otype) .nil)))
  have hl := BInhabT_closed_allN (as := [b, a, r, litT k]) hc hΔ has rfl
    (fun j hj => by match j with | 0 => exact hdb | 1 => exact hda | 2 => exact hdr | 3 => exact BDeriv_litT_ty hΔ hk)
  have hred : Thm (bounded natEnv) Γ (instArgsT [b, a, r, litT k] (numT (encExpr (EqN (instT (instT (.bvar 3) (.bvar 2) zero) (.bvar 1) (.bvar 0))
      (instT (instT (.bvar 3) (.bvar 1) (S (.bvar 0))) (instT (.bvar 2) (.bvar 1) (.bvar 0)) zero)))) =ₒ
      EqNT (instTT (instTT b a (litT zero)) r (litT k))
        (instTT (instTT b r (litT (S k))) (instTT a r (litT k)) (litT zero))) := by
    orw_ [← EqNT_numT, ← instTT_numT, ← instTT_numT, ← instTT_numT, ← instTT_numT, ← instTT_numT,
      numT_S (.bvar 0), numT_bvarE_lit 3, numT_bvarE_lit 2, numT_bvarE_lit 1, numT_bvarE_lit 0, numT_zero_litT,
      instArgsT_EqNT _ has,
      instArgsT_instTT _ has,
      instArgsT_instTT _ has,
      instArgsT_instTT _ has,
      instArgsT_instTT _ has,
      instArgsT_instTT _ has,
      instArgsT_appE _ has,
      instArgsT_closed_expr Incomplete.succ (by simp [Incomplete.succ, VExpr.ClosedN]) _ has,
      instArgsT_litT _ has Obj.zeroTy,
      instArgsT_bvarE_val _ has 3 b, instArgsT_bvarE_val _ has 2 a,
      instArgsT_bvarE_val _ has 1 r, instArgsT_bvarE_val0 _ has (litT k),
      appE_succ_litT hk]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl

/-- **SubCode Law 5 (`inst0`)**: `subCodeT ρ k (litT (instT b a 0)) = instTT (subCodeT ρ (S k) (litT b)) (subCodeT ρ k (litT a)) (litT 0)`. -/
theorem BInhabT_subCodeT_inst0_c :
    Thm (bounded natEnv) [] (∀ₒ ρ, ∀ₒ Δ, ∀ₒ b, ∀ₒ a, ∀ₒ k,
      CtxNatCodeT Δ ρ →ₒ
      BInhabT Δ (EqNT (subCodeT ρ k (litT (instT b a zero))) (instTT (subCodeT ρ (S k) (litT b)) (subCodeT ρ k (litT a)) (litT zero)))) := by
  refine Thm.sind (P := ∀ₒ Δ, ∀ₒ b, ∀ₒ a, ∀ₒ k,
      CtxNatCodeT Δ (.bvar 4) →ₒ
      BInhabT Δ (EqNT (subCodeT (.bvar 4) k (litT (instT b a zero))) (instTT (subCodeT (.bvar 4) (S k) (litT b)) (subCodeT (.bvar 4) k (litT a)) (litT zero)))) (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hc
  refine cases_zero_succ (by otype : Tm (bounded natEnv) _ (.bvar 6)) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, subCodeT_zero, subCodeT_zero, subCodeT_zero]
    exact BInhabT_EqNT_symm (by otype) (by otype) (by otype)
      (BDeriv_instTT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        (BDeriv_litT_ty (by otype) (by otype)) (BDeriv_litT_ty (by otype) (by otype)) (BDeriv_litT_ty (by otype) Obj.zeroTy))
      (BDeriv_litT_ty (by otype) (by otype)) (BInhabT_litT_inst (by otype) (by otype) (by otype) Obj.zeroTy)
  · ointro_c; ointro_c hS; olift_c ih; olift_c hc
    ohave hρp : (.bvar 8 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by orw_ [hS, Obj.pair_fst_snd]
    orw_ [hρp] at hc; orw_ [hρp]
    have hhd := CtxNatCodeT_head hc
    have htl := CtxNatCodeT_tail hc
    ohave hlt : (snd (.bvar 1) <ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) :=
      snd_lt_succ_pair (by otype : Tm (bounded natEnv) _ (.bvar 1))
    orw_ [← hρp] at hlt
    have s1 := Thm.allE ih (by otype : Tm (bounded natEnv) _ (snd (.bvar 1))); onorm_c at s1
    have s2 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (s1.mp hlt) (by otype : Tm (bounded natEnv) _ (.bvar 6))) (by otype : Tm (bounded natEnv) _ (.bvar 5)))
      (by otype : Tm (bounded natEnv) _ (.bvar 4))) (STy (by otype : Tm (bounded natEnv) _ (.bvar 3))); onorm_c at s2
    have hrec := s2.mp htl
    orw_ [subCodeT_cons, subCodeT_cons, subCodeT_cons]
    have hdb := subCodeT_df (S (S (.bvar 3))) htl (litT_of_ctx (.bvar 5) htl)
    have hda := subCodeT_df (S (.bvar 3)) htl (litT_of_ctx (.bvar 4) htl)
    have hdz := litT_of_ctx zero htl
    have hdi := instTT_df hdb hda hdz
    have hdsub := subCodeT_df (S (.bvar 3)) htl (litT_of_ctx (instT (.bvar 5) (.bvar 4) zero) htl)
    have hdk := litT_of_ctx (.bvar 3) htl
    have hdSk := litT_of_ctx (S (.bvar 3)) htl
    have hc1 := BInhabT_instTT_congr_left hdsub hdi hhd hdk hrec
    have hc2 := BInhabT_instTT_instTT0 (by otype : Tm (bounded natEnv) _ (.bvar 3)) hdb hda hhd
    exact eqNT_trans (instTT_df hdsub hhd hdk) (instTT_df hdi hhd hdk)
      (instTT_df (instTT_df hdb hhd hdSk) (instTT_df hda hhd hdk) hdz) hc1 hc2

theorem BInhabT_subCodeT_inst0 {Δ ρ b a k : VExpr}
    (hΔ : Tm (bounded natEnv) Γ Δ) (hρ : Tm (bounded natEnv) Γ ρ) (hb : Tm (bounded natEnv) Γ b) (ha : Tm (bounded natEnv) Γ a) (hk : Tm (bounded natEnv) Γ k)
    (hc : Thm (bounded natEnv) Γ (CtxNatCodeT Δ ρ)) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (subCodeT ρ k (litT (instT b a zero))) (instTT (subCodeT ρ (S k) (litT b)) (subCodeT ρ k (litT a)) (litT zero)))) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE BInhabT_subCodeT_inst0_c.weak0 hρ) hΔ) hb) ha) hk
  onorm_c at s; exact s.mp hc

private theorem BInhabT_instTT_liftTT1 {Δ e r k : VExpr}
    (hk : Tm (bounded natEnv) Γ k)
    (hde : Thm (bounded natEnv) Γ (BDeriv natT Δ e e natCode)) (hdr : Thm (bounded natEnv) Γ (BDeriv natT Δ r r natCode))
    (hΔ : Tm (bounded natEnv) Γ Δ := by otype) (he : Tm (bounded natEnv) Γ e := by otype) (hr : Tm (bounded natEnv) Γ r := by otype) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (instTT (liftTT (litT (lit 1)) e (litT zero)) r (litT (S k)))
      (liftTT (litT (lit 1)) (instTT e r (litT k)) (litT zero)))) := by
  have hc : Thm (bounded natEnv) [] (allN 3 (EqN (instT (liftT (lit 1) (.bvar 2) zero) (.bvar 1) (S (.bvar 0)))
      (liftT (lit 1) (instT (.bvar 2) (.bvar 1) (.bvar 0)) zero))) :=
    Thm.allI (Thm.allI (Thm.allI (instT_liftT_lo (by otype) (by otype) Obj.zeroTy (by otype) (zero_le (by otype)))))
  have has : Tms (bounded natEnv) Γ [e, r, litT k] := .cons he (.cons hr (.cons (by otype) .nil))
  have hl := BInhabT_closed_allN (as := [e, r, litT k]) hc hΔ has rfl
    (fun j hj => by match j with | 0 => exact hde | 1 => exact hdr | 2 => exact BDeriv_litT_ty hΔ hk)
  have hred : Thm (bounded natEnv) Γ (instArgsT [e, r, litT k] (numT (encExpr (EqN (instT (liftT (lit 1) (.bvar 2) zero) (.bvar 1) (S (.bvar 0)))
      (liftT (lit 1) (instT (.bvar 2) (.bvar 1) (.bvar 0)) zero)))) =ₒ
      EqNT (instTT (liftTT (litT (lit 1)) e (litT zero)) r (litT (S k)))
        (liftTT (litT (lit 1)) (instTT e r (litT k)) (litT zero))) := by
    orw_ [← EqNT_numT, ← instTT_numT, ← liftTT_numT, ← liftTT_numT, ← instTT_numT,
      numT_S (.bvar 0), numT_bvarE_lit 2, numT_bvarE_lit 1, numT_bvarE_lit 0, numT_zero_litT, numT_lit1_litT,
      instArgsT_EqNT _ has,
      instArgsT_instTT _ has,
      instArgsT_liftTT _ has,
      instArgsT_liftTT _ has,
      instArgsT_instTT _ has,
      instArgsT_appE _ has,
      instArgsT_closed_expr Incomplete.succ (by simp [Incomplete.succ, VExpr.ClosedN]) _ has,
      instArgsT_litT _ has (litTy 1), instArgsT_litT _ has Obj.zeroTy,
      instArgsT_bvarE_val _ has 2 e, instArgsT_bvarE_val _ has 1 r, instArgsT_bvarE_val0 _ has (litT k),
      appE_succ_litT hk]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl

/-- **SubCode Law 6 (`lift1`)**: `subCodeT ρ (S k) (litT (liftT 1 e 0)) = liftTT (litT 1) (subCodeT ρ k (litT e)) (litT 0)`. -/
theorem BInhabT_subCodeT_lift1_c :
    Thm (bounded natEnv) [] (∀ₒ ρ, ∀ₒ Δ, ∀ₒ e, ∀ₒ k,
      CtxNatCodeT Δ ρ →ₒ
      BInhabT Δ (EqNT (subCodeT ρ (S k) (litT (liftT (lit 1) e zero))) (liftTT (litT (lit 1)) (subCodeT ρ k (litT e)) (litT zero)))) := by
  refine Thm.sind (P := ∀ₒ Δ, ∀ₒ e, ∀ₒ k,
      CtxNatCodeT Δ (.bvar 3) →ₒ
      BInhabT Δ (EqNT (subCodeT (.bvar 3) (S k) (litT (liftT (lit 1) e zero))) (liftTT (litT (lit 1)) (subCodeT (.bvar 3) k (litT e)) (litT zero)))) (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hc
  -- ctx: 0: hc, 1: k, 2: e, 3: Δ, 4: ih, 5: ρ
  refine cases_zero_succ (by otype : Tm (bounded natEnv) _ (.bvar 5)) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, subCodeT_zero, subCodeT_zero]
    exact BInhabT_EqNT_symm (by otype) (by otype) (by otype)
      (BDeriv_liftTT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        (BDeriv_litT_ty (by otype) (litTy 1)) (BDeriv_litT_ty (by otype) (by otype)) (BDeriv_litT_ty (by otype) Obj.zeroTy))
      (BDeriv_litT_ty (by otype) (by otype)) (BInhabT_litT_lift (by otype) (litTy 1) (by otype) Obj.zeroTy)
  · ointro_c; ointro_c hS; olift_c ih; olift_c hc
    ohave hρp : (.bvar 7 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by orw_ [hS, Obj.pair_fst_snd]
    orw_ [hρp] at hc; orw_ [hρp]
    have hhd := CtxNatCodeT_head hc
    have htl := CtxNatCodeT_tail hc
    ohave hlt : (snd (.bvar 1) <ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) :=
      snd_lt_succ_pair (by otype : Tm (bounded natEnv) _ (.bvar 1))
    orw_ [← hρp] at hlt
    have s1 := Thm.allE ih (by otype : Tm (bounded natEnv) _ (snd (.bvar 1))); onorm_c at s1
    have s2 := Thm.allE (Thm.allE (Thm.allE (s1.mp hlt) (by otype : Tm (bounded natEnv) _ (.bvar 5))) (by otype : Tm (bounded natEnv) _ (.bvar 4)))
      (STy (by otype : Tm (bounded natEnv) _ (.bvar 3))); onorm_c at s2
    have hrec := s2.mp htl
    orw_ [subCodeT_cons, subCodeT_cons]
    have hde := subCodeT_df (S (.bvar 3)) htl (litT_of_ctx (.bvar 4) htl)
    have hd1 := litT_of_ctx (lit 1) htl
    have hdz := litT_of_ctx zero htl
    have hdl := liftTT_df hd1 hde hdz
    have hdsub := subCodeT_df (S (S (.bvar 3))) htl (litT_of_ctx (liftT (lit 1) (.bvar 4) zero) htl)
    have hdk := litT_of_ctx (.bvar 3) htl
    have hdSk := litT_of_ctx (S (.bvar 3)) htl
    have hc1 := BInhabT_instTT_congr_left hdsub hdl hhd hdSk hrec
    have hc2 := BInhabT_instTT_liftTT1 (by otype : Tm (bounded natEnv) _ (.bvar 3)) hde hhd
    exact eqNT_trans (instTT_df hdsub hhd hdSk) (instTT_df hdl hhd hdSk)
      (liftTT_df hd1 (instTT_df hde hhd hdk) hdz) hc1 hc2

theorem BInhabT_subCodeT_lift1 {Δ ρ e k : VExpr}
    (hΔ : Tm (bounded natEnv) Γ Δ) (hρ : Tm (bounded natEnv) Γ ρ) (he : Tm (bounded natEnv) Γ e) (hk : Tm (bounded natEnv) Γ k)
    (hc : Thm (bounded natEnv) Γ (CtxNatCodeT Δ ρ)) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (subCodeT ρ (S k) (litT (liftT (lit 1) e zero))) (liftTT (litT (lit 1)) (subCodeT ρ k (litT e)) (litT zero)))) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE BInhabT_subCodeT_lift1_c.weak0 hρ) hΔ) he) hk
  onorm_c at s; exact s.mp hc

/-- **SubCode Law 7 (`cons_lift1`)**: `subCodeT (S (pair r ρ)) 0 (litT (liftT 1 e 0)) = subCodeT ρ 0 (litT e)`. -/
theorem BInhabT_subCodeT_cons_lift1 {Δ r ρ e : VExpr}
    (hΔ : Tm (bounded natEnv) Γ Δ) (hr : Tm (bounded natEnv) Γ r) (hρ : Tm (bounded natEnv) Γ ρ) (he : Tm (bounded natEnv) Γ e)
    (hdr : Thm (bounded natEnv) Γ (BDeriv natT Δ r r natCode)) (hc : Thm (bounded natEnv) Γ (CtxNatCodeT Δ ρ)) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (subCodeT (S (pair r ρ)) zero (litT (liftT (lit 1) e zero))) (subCodeT ρ zero (litT e)))) := by
  orw_ [subCodeT_cons]
  have h1 := BInhabT_subCodeT_lift1 hΔ hρ he Obj.zeroTy hc
  have hde := subCodeT_df zero hc (BDeriv_litT_ty hΔ he)
  have hdz := BDeriv_litT_ty hΔ Obj.zeroTy
  have hdl := liftTT_df (BDeriv_litT_ty hΔ (litTy 1)) hde hdz
  have hdsub := subCodeT_df (lit 1) hc (BDeriv_litT_ty hΔ (liftTTy (litTy 1) he Obj.zeroTy))
  have hc1 := BInhabT_instTT_congr_left hdsub hdl hdr hdz h1
  have hself_closed : Thm (bounded natEnv) [] (allN 2 (EqN (instT (liftT (lit 1) (.bvar 1) zero) (.bvar 0) zero) (.bvar 1))) :=
    Thm.allI (Thm.allI (instT_liftT_self (by otype) (by otype) Obj.zeroTy))
  have has : Tms (bounded natEnv) Γ [subCodeT ρ zero (litT e), r] := .cons (by otype) (.cons hr .nil)
  have hl := BInhabT_closed_allN (as := [subCodeT ρ zero (litT e), r]) hself_closed hΔ has rfl
    (fun j hj => by match j with | 0 => exact hde | 1 => exact hdr)
  have hred : Thm (bounded natEnv) Γ (instArgsT [subCodeT ρ zero (litT e), r]
      (numT (encExpr (EqN (instT (liftT (lit 1) (.bvar 1) zero) (.bvar 0) zero) (.bvar 1)))) =ₒ
      EqNT (instTT (liftTT (litT (lit 1)) (subCodeT ρ zero (litT e)) (litT zero)) r (litT zero)) (subCodeT ρ zero (litT e))) := by
    orw_ [← EqNT_numT, ← instTT_numT, ← liftTT_numT,
      numT_bvarE_lit 1, numT_bvarE_lit 0, numT_zero_litT, numT_lit1_litT,
      instArgsT_EqNT _ has,
      instArgsT_instTT _ has,
      instArgsT_liftTT _ has,
      instArgsT_litT _ has (litTy 1), instArgsT_litT _ has Obj.zeroTy,
      instArgsT_bvarE_val _ has 1 (subCodeT ρ zero (litT e)), instArgsT_bvarE_val0 _ has r]
  have hc2 := BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl
  exact eqNT_trans (instTT_df hdsub hdr hdz) (instTT_df hdl hdr hdz) hde hc1 hc2

end SubCodeNat

end Incomplete.RealizeObj
