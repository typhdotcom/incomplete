import Incomplete.Int.CertWeak

/-!
# Object-level substitution admissibility (`BDeriv.inst1`, `BDeriv.inst0`)

Built on top of `Incomplete.Int.CertWeak` (`BDeriv.ind`, `recontext_*_inst`, `BDeriv.weak1`).
-/

namespace Incomplete.CertStruct
open Lean4Lean
open VExpr Typing Obj PR CertRules ExprPR ExprComm CtxPR

section
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 600000

private noncomputable def inst1Inv (T : Tables) (g a k : VExpr) : VExpr :=
  ∀ₒ B, lookT g.lift k.lift =ₒ S B →ₒ
    BDeriv T (delCtxT a.lift g.lift k.lift) (liftT k.lift a.lift zero) (liftT k.lift a.lift zero)
      (instT B a.lift k.lift)

private theorem tm_weak_liftN {Δ : List VExpr} {B X : VExpr} {n : Nat}
    (h : Tm env Δ (X.liftN n 0)) : Tm env (B :: Δ) (X.liftN (n + 1) 0) := by
  have h1 : Tm env (B :: Δ) (X.liftN n 0).lift := weakNat (B := B) h
  have e : (X.liftN n 0).lift = X.liftN (n + 1) 0 := by simp only [VExpr.lift, VExpr.liftN_liftN]
  rwa [e] at h1

private theorem tm_weak2 {Δ : List VExpr} {A B X : VExpr}
    (h : Tm env Δ X) : Tm env (B :: A :: Δ) (X.liftN 2 0) := by
  have h1 : Tm env (B :: A :: Δ) X.lift.lift := weakNat (B := B) (weakNat (B := A) h)
  have e : X.lift.lift = X.liftN 2 0 := by simp only [VExpr.lift, VExpr.liftN_liftN]
  rwa [e] at h1

private theorem tm_weak3 {Δ : List VExpr} {A B C X : VExpr}
    (h : Tm env Δ X) : Tm env (C :: B :: A :: Δ) (X.liftN 3 0) := by
  have h1 : Tm env (C :: B :: A :: Δ) X.lift.lift.lift :=
    weakNat (B := C) (weakNat (B := B) (weakNat (B := A) h))
  have e : X.lift.lift.lift = X.liftN 3 0 := by simp only [VExpr.lift, VExpr.liftN_liftN]
  rwa [e] at h1

private theorem thm_weak3 {Δ : List VExpr} {A B C P : VExpr}
    (h : Thm env Δ P) : Thm env (C :: B :: A :: Δ) (P.liftN 3 0) :=
  (((h.weak (A := A)).weak (A := B)).weak (A := C)).cast (by simp only [VExpr.lift, VExpr.liftN_liftN])

private noncomputable def inst1P (T : Tables) (g e1 e2 A : VExpr) : VExpr :=
  ∀ₒ a, ∀ₒ k, inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0) →ₒ
    BDeriv T (delCtxT a (g.liftN 2 0) k) (instT (e1.liftN 2 0) a k) (instT (e2.liftN 2 0) a k) (instT (A.liftN 2 0) a k)

@[obj_simp] private theorem inst1Inv_liftN (T : Tables) (g a k : VExpr) (n j : Nat) :
    (inst1Inv T g a k).liftN n j = inst1Inv T (g.liftN n j) (a.liftN n j) (k.liftN n j) := by
  simp only [inst1Inv, all_liftN_nr, imp_liftN, EqN_liftN, lookT_liftN, S_liftN_nr, BDeriv_liftN,
    delCtxT_liftN, liftT_liftN, instT_liftN, zero_liftN, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] private theorem inst1Inv_inst (T : Tables) (g a k x : VExpr) (j : Nat) :
    (inst1Inv T g a k).inst x j = inst1Inv T (g.inst x j) (a.inst x j) (k.inst x j) := by
  simp only [inst1Inv, all_inst_nr, imp_inst, EqN_inst, lookT_inst, S_inst_nr, BDeriv_inst,
    delCtxT_inst, liftT_inst, instT_inst, zero_inst, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, ite_true]

private theorem liftN2_eq (x : VExpr) : x.liftN 2 0 = x.lift.lift := by
  simp only [VExpr.lift, VExpr.liftN_liftN]

@[obj_simp] private theorem inst1P_liftN (T : Tables) (g e1 e2 A : VExpr) (n j : Nat) :
    (inst1P T g e1 e2 A).liftN n j = inst1P T (g.liftN n j) (e1.liftN n j) (e2.liftN n j) (A.liftN n j) := by
  simp only [inst1P, liftN2_eq, all_liftN_nr, imp_liftN, inst1Inv_liftN, BDeriv_liftN, delCtxT_liftN, instT_liftN,
    VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ,
    show 1 < j + 1 + 1 by omega, ite_true]

@[obj_simp] private theorem inst1P_inst (T : Tables) (g e1 e2 A x : VExpr) (j : Nat) :
    (inst1P T g e1 e2 A).inst x j = inst1P T (g.inst x j) (e1.inst x j) (e2.inst x j) (A.inst x j) := by
  simp only [inst1P, liftN2_eq, all_inst_nr, imp_inst, inst1Inv_inst, BDeriv_inst, delCtxT_inst, instT_inst,
    VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ,
    show 1 < j + 1 + 1 by omega, ite_true]

private theorem inst1Inv_ty {T : Tables} {Δ : List VExpr} {g a k : VExpr}
    (hg : Tm env Δ g) (ha : Tm env Δ a) (hk : Tm env Δ k) :
    env.HasType Δ (inst1Inv T g a k) (.sort .zero) :=
  allTy (impTy (by otype) (BDerivTy (by otype) (by otype) (by otype) (by otype)))

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine inst1Inv_ty ?_ ?_ ?_) <;> otype))

private theorem inst1P_ty {T : Tables} {Δ : List VExpr} {g e1 e2 A : VExpr}
    (hg : Tm env Δ g) (he1 : Tm env Δ e1) (he2 : Tm env Δ e2) (hA : Tm env Δ A) :
    env.HasType Δ (inst1P T g e1 e2 A) (.sort .zero) := by
  have hg2 := tm_weak2 (A := nat) (B := nat) hg
  have he12 := tm_weak2 (A := nat) (B := nat) he1
  have he22 := tm_weak2 (A := nat) (B := nat) he2
  have hA2 := tm_weak2 (A := nat) (B := nat) hA
  exact allTy (allTy (impTy (inst1Inv_ty hg2 (by otype) (by otype))
    (BDerivTy (by otype) (by otype) (by otype) (by otype))))

private theorem inst1_specP {T : Tables} {Δ : List VExpr} {g e1 e2 A : VExpr}
    (a k : VExpr) (ha : Tm env Δ a) (hk : Tm env Δ k) (hp : Thm env Δ (inst1P T g e1 e2 A))
    (hinv : Thm env Δ (inst1Inv T g a k)) :
    Thm env Δ (BDeriv T (delCtxT a g k) (instT e1 a k) (instT e2 a k) (instT A a k)) := by
  have s1 := Thm.allE hp ha
  simp only [liftN2_eq, VExpr_lift_nr, obj_simp] at s1
  have s2 := Thm.allE s1 hk; simp only [obj_simp] at s2
  exact s2.mp hinv

private theorem inst1_liftInv {T : Tables}
    (hclC : ∀ p ∈ T.consts, p.2.type.ClosedN 0)
    (hclR : ∀ d ∈ T.rules, d.lhs.ClosedN 0 ∧ d.rhs.ClosedN 0 ∧ d.type.ClosedN 0)
    {Δ : List VExpr} {g D a k : VExpr} (hg : Tm env Δ g) (hD : Tm env Δ D) (ha : Tm env Δ a) (hk : Tm env Δ k)
    (hinv : Thm env Δ (inst1Inv T g a k)) :
    Thm env Δ (inst1Inv T (S (pair D g)) a (S k)) := by
  refine Thm.allI (Thm.introH (by otype) fun hlk => ?_)
  onorm_c at hlk
  let Δ2 := (lookT (S (pair D g)).lift (S k).lift =ₒ S (.bvar 0)) :: nat :: Δ
  have wkT2 : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ2 (X.liftN 2 0) := fun hX => by
    have h := weakNat (B := lookT (S (pair D g)).lift (S k).lift =ₒ S (.bvar 0)) (weakNat (B := nat) hX)
    simpa only [VExpr.lift, VExpr.liftN_liftN] using h
  have wkP2 : ∀ {P : VExpr}, Thm env Δ P → Thm env Δ2 (P.liftN 2 0) := fun hP => by
    have h := (hP.weak (A := nat)).weak (A := lookT (S (pair D g)).lift (S k).lift =ₒ S (.bvar 0))
    simpa only [VExpr.lift, VExpr.liftN_liftN] using h
  have hlk' : Thm env Δ2 (lookT (S (pair (D.liftN 2 0) (g.liftN 2 0))) (S (k.liftN 2 0)) =ₒ S (.bvar 1)) := by
    have _h := hlk; simp only [Δ2, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hgoal_eq : (BDeriv T (delCtxT a.lift (S (pair D g)).lift (S k).lift)
      (liftT (S k).lift a.lift zero) (liftT (S k).lift a.lift zero) (instT (.bvar 0) a.lift (S k).lift)).lift =
      BDeriv T (delCtxT (a.liftN 2 0) (S (pair (D.liftN 2 0) (g.liftN 2 0))) (S (k.liftN 2 0)))
        (liftT (S (k.liftN 2 0)) (a.liftN 2 0) zero) (liftT (S (k.liftN 2 0)) (a.liftN 2 0) zero)
        (instT (.bvar 1) (a.liftN 2 0) (S (k.liftN 2 0))) := by
    simp only [VExpr_lift_nr, obj_simp]; try simp only [VExpr.liftN_liftN, Nat.reduceAdd]
  rw [hgoal_eq]
  have hg2 := wkT2 hg; have hD2 := wkT2 hD; have ha2 := wkT2 ha; have hk2 := wkT2 hk
  refine cases_zero_succ (Γ := Δ2) (by otype : Tm env Δ2 (lookT (g.liftN 2 0) (k.liftN 2 0))) (by otype) ?_ ?_
  · refine Thm.introH (by otype) fun hv0 => ?_
    let Δ3 := (lookT (g.liftN 2 0) (k.liftN 2 0) =ₒ zero) :: Δ2
    have hv0' : Thm env Δ3 (lookT (g.liftN 3 0) (k.liftN 3 0) =ₒ zero) := by
      have _h := hv0; simp only [Δ3, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
    have hD3 : Tm env Δ3 (D.liftN 3 0) := by simpa only [Δ3, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := lookT (g.liftN 2 0) (k.liftN 2 0) =ₒ zero) hD2
    have hg3 : Tm env Δ3 (g.liftN 3 0) := by simpa only [Δ3, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := lookT (g.liftN 2 0) (k.liftN 2 0) =ₒ zero) hg2
    have hk3 : Tm env Δ3 (k.liftN 3 0) := by simpa only [Δ3, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := lookT (g.liftN 2 0) (k.liftN 2 0) =ₒ zero) hk2
    have hlk3 : Thm env Δ3 (lookT (S (pair (D.liftN 3 0) (g.liftN 3 0))) (S (k.liftN 3 0)) =ₒ S (.bvar 2)) := by
      have _h := hlk'.weak (A := lookT (g.liftN 2 0) (k.liftN 2 0) =ₒ zero)
      simp only [Δ3, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
    have hz := lookT_cons_succ_zero hD3 hg3 hk3 hv0'
    have hbot := (succ_ne_zero (by otype : Tm env Δ3 (.bvar 2))).mp (Thm.symm Obj.zeroTy (by otype)
      (Thm.trans Obj.zeroTy (by otype) (by otype) (Thm.symm (by otype) Obj.zeroTy hz) hlk3))
    exact Thm.exfalso hbot (by
      have := weakNat (B := lookT (g.liftN 2 0) (k.liftN 2 0) =ₒ zero) ha2
      otype)
  · ointro_c; ointro_c hvS
    let Δ4 := (lookT (g.liftN 3 0) (k.liftN 3 0) =ₒ S (.bvar 0)) :: nat :: Δ2
    have wkT4 : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ4 (X.liftN 4 0) := fun hX => by
      have h := weakNat (B := lookT (g.liftN 3 0) (k.liftN 3 0) =ₒ S (.bvar 0)) (weakNat (B := nat) (wkT2 hX))
      simpa only [VExpr.lift, VExpr.liftN_liftN] using h
    have wkP4 : ∀ {P : VExpr}, Thm env Δ P → Thm env Δ4 (P.liftN 4 0) := fun hP => by
      have h := ((wkP2 hP).weak (A := nat)).weak (A := lookT (g.liftN 3 0) (k.liftN 3 0) =ₒ S (.bvar 0))
      simpa only [VExpr.lift, VExpr.liftN_liftN] using h
    have hD4 := wkT4 hD; have hg4 := wkT4 hg; have ha4 := wkT4 ha; have hk4 := wkT4 hk
    have hvS' : Thm env Δ4 (lookT (g.liftN 4 0) (k.liftN 4 0) =ₒ S (.bvar 1)) := by
      have _h := hvS; simp only [Δ4, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
    have hlk4 := (hlk'.weak (A := nat)).weak (A := lookT (g.liftN 3 0) (k.liftN 3 0) =ₒ S (.bvar 0))
    simp only [VExpr_lift_nr, obj_simp] at hlk4; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hlk4
    have hBeq : Thm env Δ4 (liftT (lit 1) (.bvar 1) zero =ₒ .bvar 3) := by
      have h1 := lookT_cons_succ_succ hD4 hg4 hk4 (by otype) hvS'
      exact (succ_inj (by otype) (by otype)).mp (Thm.trans (by otype) (by otype) (by otype)
        (Thm.symm (by otype) (by otype) h1) hlk4)
    have hinv4 := wkP4 hinv; rw [inst1Inv_liftN] at hinv4
    have hdb := Thm.allE hinv4 (by otype : Tm env Δ4 (.bvar 1))
    simp only [VExpr_lift_nr, obj_simp] at hdb; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hdb
    have hd_prev := hdb.mp hvS'
    have hwk := BDeriv.weak1 hclC hclR (by otype) (by otype) (by otype) (by otype)
      (by otype : Tm env Δ4 (instT (D.liftN 4 0) (a.liftN 4 0) (k.liftN 4 0))) Obj.zeroTy hd_prev
    have hdel_eq : Thm env Δ4 (insCtxT (instT (D.liftN 4 0) (a.liftN 4 0) (k.liftN 4 0))
          (delCtxT (a.liftN 4 0) (g.liftN 4 0) (k.liftN 4 0)) zero =ₒ
        delCtxT (a.liftN 4 0) (S (pair (D.liftN 4 0) (g.liftN 4 0))) (S (k.liftN 4 0))) := by
      orw_ [insCtxT_zero, delCtxT_cons_succ]
    have ha_eq : Thm env Δ4 (liftT (lit 1) (liftT (k.liftN 4 0) (a.liftN 4 0) zero) zero =ₒ
        liftT (S (k.liftN 4 0)) (a.liftN 4 0) zero) :=
      liftT_liftT_absorb hk4 ha4 Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
    have hB_eq : Thm env Δ4 (liftT (lit 1) (instT (.bvar 1) (a.liftN 4 0) (k.liftN 4 0)) zero =ₒ
        instT (.bvar 3) (a.liftN 4 0) (S (k.liftN 4 0))) := by
      have hlo := Thm.symm (by otype) (by otype)
        (instT_liftT_lo (by otype : Tm env Δ4 (.bvar 1)) ha4 Obj.zeroTy hk4 (zero_le hk4))
      have h1 : Thm env Δ4 (instT (liftT (lit 1) (.bvar 1) zero) (a.liftN 4 0) (S (k.liftN 4 0)) =ₒ
          instT (.bvar 3) (a.liftN 4 0) (S (k.liftN 4 0))) := by
        orw_ [hBeq]
      exact Thm.trans (by otype) (by otype) (by otype) hlo h1
    have hres := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      hdel_eq ha_eq ha_eq hB_eq hwk
    have _h := hres; simp only [Δ4, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h

private theorem inst1_bvar {T : Tables} {Δ : List VExpr} {g i A : VExpr}
    (hg : Tm env Δ g) (hi : Tm env Δ i) (hA : Tm env Δ A)
    (hlk : Thm env Δ (lookT g i =ₒ S A)) :
    Thm env Δ (inst1P T g (tagT 7 0 i) (tagT 7 0 i) A) := by
  refine Thm.allI (Thm.allI (Thm.introH (inst1Inv_ty (tm_weak2 hg) (by otype) (by otype)) fun hinv => ?_))
  let Δ3 := (inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0)) :: nat :: nat :: Δ
  have wkT : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ3 (X.liftN 3 0) := fun hX => tm_weak3 hX
  have wkP : ∀ {P : VExpr}, Thm env Δ P → Thm env Δ3 (P.liftN 3 0) := fun hP => thm_weak3 hP
  have hinv' : Thm env Δ3 (inst1Inv T (g.liftN 3 0) (.bvar 2) (.bvar 1)) := by
    have _h := hinv; simp only [Δ3, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have _hg3 := wkT hg; have _hi3 := wkT hi; have _hA3 := wkT hA
  have hlk3 := wkP hlk; onorm_c at hlk3
  simp only [VExpr_lift_nr, obj_simp]; try simp only [VExpr.liftN_liftN, Nat.reduceAdd]
  refine Thm.disjE (by otype) (by otype) (by otype) (trichotomy _hi3 (by otype : Tm env Δ3 (.bvar 1))) ?_ ?_
  · let Δ4 := (i.liftN 3 0 <ₒ .bvar 1) :: Δ3
    have hg4 : Tm env Δ4 (g.liftN 4 0) := tm_weak_liftN _hg3
    have hi4 : Tm env Δ4 (i.liftN 4 0) := tm_weak_liftN _hi3
    have hA4 : Tm env Δ4 (A.liftN 4 0) := tm_weak_liftN _hA3
    have hlt : Thm env Δ4 (i.liftN 4 0 <ₒ .bvar 2) := by
      have h := Thm.hyp (env := env) (Γ := Δ4) .zero
      have _h := h; simp only [Δ4, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
    have hlk4 := hlk3.weak (A := i.liftN 3 0 <ₒ .bvar 1)
    simp only [VExpr_lift_nr, obj_simp] at hlk4; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hlk4
    have hlk' := lookT_delCtxT_lt (by otype : Tm env Δ4 (.bvar 3)) hg4 (by otype : Tm env Δ4 (.bvar 2)) hi4 hA4 hlk4 hlt
    have hgx : Tm env Δ4 (delCtxT (.bvar 3) (g.liftN 4 0) (.bvar 2)) := by otype
    have hAx : Tm env Δ4 (instT (A.liftN 4 0) (.bvar 3) (.bvar 2)) := by otype
    have hix : Tm env Δ4 (tagT 7 0 (i.liftN 4 0)) := by otype
    have hix' : Tm env Δ4 (instT (tagT 7 0 (i.liftN 4 0)) (.bvar 3) (.bvar 2)) := by otype
    have hb := BDeriv.bvar (T := T) hgx hi4 hAx hlk'
    have hi_eq := instT_tag0_lt hi4 (by otype : Tm env Δ4 (.bvar 3)) (by otype : Tm env Δ4 (.bvar 2)) hlt
    have hres := BDeriv.congr hgx hgx hix hix' hix hix' hAx hAx
      (Thm.refl hgx) (Thm.symm hix' hix hi_eq) (Thm.symm hix' hix hi_eq) (Thm.refl hAx) hb
    have _h := hres; simp only [Δ4, Δ3, delCtxT, instT, tagT, lit_zero, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  · let Δ4 := ((i.liftN 3 0 =ₒ .bvar 1) ∨ₒ (.bvar 1 <ₒ i.liftN 3 0)) :: Δ3
    have _hg4 : Tm env Δ4 (g.liftN 4 0) := tm_weak_liftN _hg3
    have _hi4 : Tm env Δ4 (i.liftN 4 0) := tm_weak_liftN _hi3
    have _hA4 : Tm env Δ4 (A.liftN 4 0) := tm_weak_liftN _hA3
    have hdisj : Thm env Δ4 ((i.liftN 4 0 =ₒ .bvar 2) ∨ₒ (.bvar 2 <ₒ i.liftN 4 0)) := by
      have h := Thm.hyp (env := env) (Γ := Δ4) .zero
      have _h := h; simp only [Δ4, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
    simp only [VExpr_lift_nr, obj_simp]; try simp only [VExpr.liftN_liftN, Nat.reduceAdd]
    refine Thm.disjE (by otype) (by otype) (by otype) hdisj ?_ ?_
    · let Δ5 := (i.liftN 4 0 =ₒ .bvar 2) :: Δ4
      have hg5 : Tm env Δ5 (g.liftN 5 0) := tm_weak_liftN _hg4
      have hi5 : Tm env Δ5 (i.liftN 5 0) := tm_weak_liftN _hi4
      have hA5 : Tm env Δ5 (A.liftN 5 0) := tm_weak_liftN _hA4
      have heq : Thm env Δ5 (i.liftN 5 0 =ₒ .bvar 3) := by
        have h := Thm.hyp (env := env) (Γ := Δ5) .zero
        have _h := h; simp only [Δ5, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
      have hlk5 := (hlk3.weak (A := (i.liftN 3 0 =ₒ .bvar 1) ∨ₒ (.bvar 1 <ₒ i.liftN 3 0))).weak (A := i.liftN 4 0 =ₒ .bvar 2)
      simp only [VExpr_lift_nr, obj_simp] at hlk5; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hlk5
      orw_ [heq] at hlk5
      try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hlk5
      have hinv5 := (hinv'.weak (A := (i.liftN 3 0 =ₒ .bvar 1) ∨ₒ (.bvar 1 <ₒ i.liftN 3 0))).weak (A := i.liftN 4 0 =ₒ .bvar 2)
      simp only [VExpr_lift_nr, obj_simp] at hinv5; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hinv5
      have hdb5 := Thm.allE hinv5 hA5
      simp only [obj_simp] at hdb5; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hdb5
      have hd5 := hdb5.mp hlk5
      have hi_eq : Thm env Δ5
          (instT (tagT 7 0 (i.liftN 5 0)) (.bvar 4) (.bvar 3) =ₒ liftT (.bvar 3) (.bvar 4) zero) := by
        have heq_n := heq; simp only [obj_simp] at heq_n
        have h0 := instT_tag0_eq (by otype : Tm env Δ5 (.bvar 4)) (by otype : Tm env Δ5 (.bvar 3))
        simp only [tagT, lit_zero, obj_simp] at h0 ⊢
        orw_ [heq_n, h0]
      have hgx : Tm env Δ5 (delCtxT (.bvar 4) (g.liftN 5 0) (.bvar 3)) := by otype
      have hAx : Tm env Δ5 (instT (A.liftN 5 0) (.bvar 4) (.bvar 3)) := by otype
      have hlx : Tm env Δ5 (liftT (.bvar 3) (.bvar 4) zero) := by otype
      have hix' : Tm env Δ5 (instT (tagT 7 0 (i.liftN 5 0)) (.bvar 4) (.bvar 3)) := by otype
      have hres := BDeriv.congr hgx hgx hlx hix' hlx hix' hAx hAx
        (Thm.refl hgx) (Thm.symm hix' hlx hi_eq) (Thm.symm hix' hlx hi_eq) (Thm.refl hAx) hd5
      have _h := hres; simp only [Δ5, Δ4, Δ3, delCtxT, instT, liftT, tagT, lit_zero, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
    · let Δ5 := (.bvar 2 <ₒ i.liftN 4 0) :: Δ4
      have hg5 : Tm env Δ5 (g.liftN 5 0) := tm_weak_liftN _hg4
      have hi5 : Tm env Δ5 (i.liftN 5 0) := tm_weak_liftN _hi4
      have hA5 : Tm env Δ5 (A.liftN 5 0) := tm_weak_liftN _hA4
      have hgt : Thm env Δ5 (.bvar 3 <ₒ i.liftN 5 0) := by
        have h := Thm.hyp (env := env) (Γ := Δ5) .zero
        have _h := h; simp only [Δ5, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
      have hlk5 := (hlk3.weak (A := (i.liftN 3 0 =ₒ .bvar 1) ∨ₒ (.bvar 1 <ₒ i.liftN 3 0))).weak (A := .bvar 2 <ₒ i.liftN 4 0)
      simp only [VExpr_lift_nr, obj_simp] at hlk5; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hlk5
      have hlk' := lookT_delCtxT_gt (by otype : Tm env Δ5 (.bvar 4)) hg5 (by otype : Tm env Δ5 (.bvar 3)) hi5 hA5 hlk5 hgt
      have hgx : Tm env Δ5 (delCtxT (.bvar 4) (g.liftN 5 0) (.bvar 3)) := by otype
      have hAx : Tm env Δ5 (instT (A.liftN 5 0) (.bvar 4) (.bvar 3)) := by otype
      have hp5 : Tm env Δ5 (sub (i.liftN 5 0) (lit 1)) := by otype
      have hpx : Tm env Δ5 (tagT 7 0 (sub (i.liftN 5 0) (lit 1))) := by otype
      have hix' : Tm env Δ5 (instT (tagT 7 0 (i.liftN 5 0)) (.bvar 4) (.bvar 3)) := by otype
      have hb := BDeriv.bvar (T := T) hgx hp5 hAx hlk'
      have hi_eq := instT_tag0_gt hi5 (by otype : Tm env Δ5 (.bvar 4)) (by otype : Tm env Δ5 (.bvar 3)) hgt
      have hres := BDeriv.congr hgx hgx hpx hix' hpx hix' hAx hAx
        (Thm.refl hgx) (Thm.symm hix' hpx hi_eq) (Thm.symm hix' hpx hi_eq) (Thm.refl hAx) hb
      have _h := hres; simp only [Δ5, Δ4, Δ3, delCtxT, instT, liftT, tagT, lit_zero, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h

private theorem inst1_appDF {T : Tables} {Δ : List VExpr} {g D B f1 f2 a1 a2 : VExpr}
    (hg : Tm env Δ g) (hD : Tm env Δ D) (hB : Tm env Δ B)
    (hf1 : Tm env Δ f1) (hf2 : Tm env Δ f2) (ha1 : Tm env Δ a1) (ha2 : Tm env Δ a2)
    (ih1 : Thm env Δ (inst1P T g f1 f2 (tagT 7 5 (pair D B))))
    (ih2 : Thm env Δ (inst1P T g a1 a2 D)) :
    Thm env Δ (inst1P T g (tagT 7 3 (pair f1 a1)) (tagT 7 3 (pair f2 a2)) (instT B a1 zero)) := by
  refine Thm.allI (Thm.allI (Thm.introH (inst1Inv_ty (tm_weak2 hg) (by otype) (by otype)) fun hinv => ?_))
  let Δ3 := (inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0)) :: nat :: nat :: Δ
  have wkT : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ3 (X.liftN 3 0) := fun hX => tm_weak3 hX
  have ih1w := ((ih1.weak (A := nat)).weak (A := nat)).weak (A := inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0))
  have ih2w := ((ih2.weak (A := nat)).weak (A := nat)).weak (A := inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0))
  simp only [VExpr_lift_nr, obj_simp] at ih1w ih2w; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at ih1w ih2w
  have hinv' : Thm env Δ3 (inst1Inv T (g.liftN 3 0) (.bvar 2) (.bvar 1)) := by
    have _h := hinv; simp only [Δ3, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have _hg3 := wkT hg; have _hD3 := wkT hD; have _hB3 := wkT hB
  have _hf13 := wkT hf1; have _hf23 := wkT hf2; have _ha13 := wkT ha1; have _ha23 := wkT ha2
  have d1 := inst1_specP (.bvar 2) (.bvar 1) (by otype) (by otype) ih1w hinv'
  have d2 := inst1_specP (.bvar 2) (.bvar 1) (by otype) (by otype) ih2w hinv'
  have hfor := instT_forallE (wkT hD) (wkT hB) (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1))
  have d1' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) hfor d1
  have da := BDeriv.appDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) d1' d2
  have hcomm := instT_instT (wkT hB) (wkT ha1) (by otype : Tm env Δ3 (.bvar 2)) Obj.zeroTy (by otype : Tm env Δ3 (.bvar 1))
    (zero_le (by otype))
  orw_ [sub_zero (by otype : Tm env Δ3 (.bvar 1))] at hcomm
  try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hcomm
  have hres := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype))
    (Thm.symm (by otype) (by otype) (instT_app _hf13 _ha13 (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1))))
    (Thm.symm (by otype) (by otype) (instT_app _hf23 _ha23 (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1))))
    (Thm.symm (by otype) (by otype) hcomm) da
  have _h := hres; simp only [Δ3, delCtxT, instT, liftT, tagT, lit_zero, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h

private theorem inst1_lamDF {T : Tables}
    (hclC : ∀ p ∈ T.consts, p.2.type.ClosedN 0)
    (hclR : ∀ d ∈ T.rules, d.lhs.ClosedN 0 ∧ d.rhs.ClosedN 0 ∧ d.type.ClosedN 0)
    {Δ : List VExpr} {g u D1 D2 b1 b2 B : VExpr}
    (hg : Tm env Δ g) (hu : Tm env Δ u) (hD1 : Tm env Δ D1) (hD2 : Tm env Δ D2)
    (hb1 : Tm env Δ b1) (hb2 : Tm env Δ b2) (hB : Tm env Δ B)
    (ih1 : Thm env Δ (inst1P T g D1 D2 (tagT 7 1 u)))
    (ih2 : Thm env Δ (inst1P T (S (pair D1 g)) b1 b2 B)) :
    Thm env Δ (inst1P T g (tagT 7 4 (pair D1 b1)) (tagT 7 4 (pair D2 b2)) (tagT 7 5 (pair D1 B))) := by
  refine Thm.allI (Thm.allI (Thm.introH (inst1Inv_ty (tm_weak2 hg) (by otype) (by otype)) fun hinv => ?_))
  let Δ3 := (inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0)) :: nat :: nat :: Δ
  have wkT : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ3 (X.liftN 3 0) := fun hX => tm_weak3 hX
  have ih1w := ((ih1.weak (A := nat)).weak (A := nat)).weak (A := inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0))
  have ih2w := ((ih2.weak (A := nat)).weak (A := nat)).weak (A := inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0))
  simp only [VExpr_lift_nr, obj_simp] at ih1w ih2w; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at ih1w ih2w
  have hinv' : Thm env Δ3 (inst1Inv T (g.liftN 3 0) (.bvar 2) (.bvar 1)) := by
    have _h := hinv; simp only [Δ3, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have _hg3 := wkT hg; have _hu3 := wkT hu; have _hD13 := wkT hD1; have _hD23 := wkT hD2
  have _hb13 := wkT hb1; have _hb23 := wkT hb2; have _hB3 := wkT hB
  have d1 := inst1_specP (.bvar 2) (.bvar 1) (by otype) (by otype) ih1w hinv'
  have hinvS := inst1_liftInv hclC hclR _hg3 _hD13 (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1)) hinv'
  have d2 := inst1_specP (.bvar 2) (S (.bvar 1)) (by otype) (by otype) ih2w hinvS
  have hs := instT_sort _hu3 (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1))
  have d1' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) hs d1
  have hdel := delCtxT_cons_succ (by otype : Tm env Δ3 (.bvar 2)) (wkT hD1) (wkT hg) (by otype : Tm env Δ3 (.bvar 1))
  have d2' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hdel (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) d2
  have dl := BDeriv.lamDF (by otype) (wkT hu) (by otype) (by otype) (by otype) (by otype) (by otype) d1' d2'
  have hres := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype))
    (Thm.symm (by otype) (by otype) (instT_lam (wkT hD1) (wkT hb1) (by otype) (by otype)))
    (Thm.symm (by otype) (by otype) (instT_lam (wkT hD2) (wkT hb2) (by otype) (by otype)))
    (Thm.symm (by otype) (by otype) (instT_forallE (wkT hD1) (wkT hB) (by otype) (by otype))) dl
  have _h := hres; simp only [Δ3, delCtxT, instT, liftT, tagT, lit_zero, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h

private theorem inst1_forallEDF {T : Tables}
    (hclC : ∀ p ∈ T.consts, p.2.type.ClosedN 0)
    (hclR : ∀ d ∈ T.rules, d.lhs.ClosedN 0 ∧ d.rhs.ClosedN 0 ∧ d.type.ClosedN 0)
    {Δ : List VExpr} {g u v D1 D2 B1 B2 : VExpr}
    (hg : Tm env Δ g) (hu : Tm env Δ u) (hv : Tm env Δ v)
    (hD1 : Tm env Δ D1) (hD2 : Tm env Δ D2) (hB1 : Tm env Δ B1) (hB2 : Tm env Δ B2)
    (hlu : Thm env Δ (le1T u =ₒ zero)) (hlv : Thm env Δ (le1T v =ₒ zero))
    (ih1 : Thm env Δ (inst1P T g D1 D2 (tagT 7 1 u)))
    (ih2 : Thm env Δ (inst1P T (S (pair D1 g)) B1 B2 (tagT 7 1 v))) :
    Thm env Δ (inst1P T g (tagT 7 5 (pair D1 B1)) (tagT 7 5 (pair D2 B2)) (tagT 7 1 (tagT 4 3 (pair u v)))) := by
  refine Thm.allI (Thm.allI (Thm.introH (inst1Inv_ty (tm_weak2 hg) (by otype) (by otype)) fun hinv => ?_))
  let Δ3 := (inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0)) :: nat :: nat :: Δ
  have wkT : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ3 (X.liftN 3 0) := fun hX => tm_weak3 hX
  have wkP : ∀ {P : VExpr}, Thm env Δ P → Thm env Δ3 (P.liftN 3 0) := fun hP => thm_weak3 hP
  have ih1w := wkP ih1; simp only [VExpr_lift_nr, obj_simp] at ih1w; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at ih1w
  have ih2w := wkP ih2; simp only [VExpr_lift_nr, obj_simp] at ih2w; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at ih2w
  have hluw := wkP hlu; onorm_c at hluw; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hluw
  have hlvw := wkP hlv; onorm_c at hlvw; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hlvw
  have hinv' : Thm env Δ3 (inst1Inv T (g.liftN 3 0) (.bvar 2) (.bvar 1)) := by
    have _h := hinv; simp only [Δ3, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have _hg3 := wkT hg; have _hu3 := wkT hu; have _hv3 := wkT hv
  have _hD13 := wkT hD1; have _hD23 := wkT hD2; have _hB13 := wkT hB1; have _hB23 := wkT hB2
  have d1 := inst1_specP (.bvar 2) (.bvar 1) (by otype) (by otype) ih1w hinv'
  have hinvS := inst1_liftInv hclC hclR _hg3 _hD13 (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1)) hinv'
  have d2 := inst1_specP (.bvar 2) (S (.bvar 1)) (by otype) (by otype) ih2w hinvS
  have hs1 := instT_sort _hu3 (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1))
  have hs2 := instT_sort (wkT hv) (by otype : Tm env Δ3 (.bvar 2)) (STy (by otype : Tm env Δ3 (.bvar 1)))
  have d1' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) hs1 d1
  have hdel := delCtxT_cons_succ (by otype : Tm env Δ3 (.bvar 2)) (wkT hD1) (wkT hg) (by otype : Tm env Δ3 (.bvar 1))
  have d2' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hdel (Thm.refl (by otype)) (Thm.refl (by otype)) hs2 d2
  have df := BDeriv.forallEDF (by otype) (wkT hu) (wkT hv) (by otype) (by otype) (by otype) (by otype) hluw hlvw d1' d2'
  have hres := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype))
    (Thm.symm (by otype) (by otype) (instT_forallE _hD13 _hB13 (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1))))
    (Thm.symm (by otype) (by otype) (instT_forallE _hD23 _hB23 (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1))))
    (Thm.symm (by otype) (by otype) (instT_sort (by otype : Tm env Δ3 (tagT 4 3 (pair (u.liftN 3 0) (v.liftN 3 0)))) (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1)))) df
  have _h := hres; simp only [Δ3, delCtxT, instT, liftT, tagT, lit_zero, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h

private theorem inst1_beta {T : Tables}
    (hclC : ∀ p ∈ T.consts, p.2.type.ClosedN 0)
    (hclR : ∀ d ∈ T.rules, d.lhs.ClosedN 0 ∧ d.rhs.ClosedN 0 ∧ d.type.ClosedN 0)
    {Δ : List VExpr} {g D b B a : VExpr}
    (hg : Tm env Δ g) (hD : Tm env Δ D) (hb : Tm env Δ b) (hB : Tm env Δ B) (ha : Tm env Δ a)
    (ih1 : Thm env Δ (inst1P T (S (pair D g)) b b B))
    (ih2 : Thm env Δ (inst1P T g a a D)) :
    Thm env Δ (inst1P T g (tagT 7 3 (pair (tagT 7 4 (pair D b)) a)) (instT b a zero) (instT B a zero)) := by
  refine Thm.allI (Thm.allI (Thm.introH (inst1Inv_ty (tm_weak2 hg) (by otype) (by otype)) fun hinv => ?_))
  let Δ3 := (inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0)) :: nat :: nat :: Δ
  have wkT : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ3 (X.liftN 3 0) := fun hX => tm_weak3 hX
  have ih1w := ((ih1.weak (A := nat)).weak (A := nat)).weak (A := inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0))
  have ih2w := ((ih2.weak (A := nat)).weak (A := nat)).weak (A := inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0))
  simp only [VExpr_lift_nr, obj_simp] at ih1w ih2w; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at ih1w ih2w
  have hinv' : Thm env Δ3 (inst1Inv T (g.liftN 3 0) (.bvar 2) (.bvar 1)) := by
    have _h := hinv; simp only [Δ3, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have _hg3 := wkT hg; have _hD3 := wkT hD; have _hb3 := wkT hb; have _hB3 := wkT hB; have _ha3 := wkT ha
  have hinvS := inst1_liftInv hclC hclR _hg3 _hD3 (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1)) hinv'
  have d1 := inst1_specP (.bvar 2) (S (.bvar 1)) (by otype) (by otype) ih1w hinvS
  have d2 := inst1_specP (.bvar 2) (.bvar 1) (by otype) (by otype) ih2w hinv'
  have hdel := delCtxT_cons_succ (by otype : Tm env Δ3 (.bvar 2)) (wkT hD) (wkT hg) (by otype : Tm env Δ3 (.bvar 1))
  have d1' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hdel (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) d1
  have db := BDeriv.beta (by otype) (by otype) (by otype) (by otype) (by otype) d1' d2
  have hlhs : Thm env Δ3
      (instT (tagT 7 3 (pair (tagT 7 4 (pair (D.liftN 3 0) (b.liftN 3 0))) (a.liftN 3 0))) (.bvar 2) (.bvar 1) =ₒ
        tagT 7 3 (pair (tagT 7 4 (pair (instT (D.liftN 3 0) (.bvar 2) (.bvar 1)) (instT (b.liftN 3 0) (.bvar 2) (S (.bvar 1)))))
          (instT (a.liftN 3 0) (.bvar 2) (.bvar 1)))) := by
    orw_ [instT_app, instT_lam]
  have hcb := instT_instT (wkT hb) (wkT ha) (by otype : Tm env Δ3 (.bvar 2)) Obj.zeroTy (by otype : Tm env Δ3 (.bvar 1))
    (zero_le (by otype))
  orw_ [sub_zero (by otype : Tm env Δ3 (.bvar 1))] at hcb
  try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hcb
  have hcB := instT_instT (wkT hB) (wkT ha) (by otype : Tm env Δ3 (.bvar 2)) Obj.zeroTy (by otype : Tm env Δ3 (.bvar 1))
    (zero_le (by otype))
  orw_ [sub_zero (by otype : Tm env Δ3 (.bvar 1))] at hcB
  try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hcB
  have hres := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype)) (Thm.symm (by otype) (by otype) hlhs)
    (Thm.symm (by otype) (by otype) hcb) (Thm.symm (by otype) (by otype) hcB) db
  have _h := hres; simp only [Δ3, delCtxT, instT, liftT, tagT, lit_zero, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h

private theorem inst1_eta {T : Tables} {Δ : List VExpr} {g e D B : VExpr}
    (hg : Tm env Δ g) (he : Tm env Δ e) (hD : Tm env Δ D) (hB : Tm env Δ B)
    (ih : Thm env Δ (inst1P T g e e (tagT 7 5 (pair D B)))) :
    Thm env Δ (inst1P T g (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))) e (tagT 7 5 (pair D B))) := by
  refine Thm.allI (Thm.allI (Thm.introH (inst1Inv_ty (tm_weak2 hg) (by otype) (by otype)) fun hinv => ?_))
  let Δ3 := (inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0)) :: nat :: nat :: Δ
  have wkT : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ3 (X.liftN 3 0) := fun hX => tm_weak3 hX
  have ihw := ((ih.weak (A := nat)).weak (A := nat)).weak (A := inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0))
  simp only [VExpr_lift_nr, obj_simp] at ihw; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at ihw
  have hinv' : Thm env Δ3 (inst1Inv T (g.liftN 3 0) (.bvar 2) (.bvar 1)) := by
    have _h := hinv; simp only [Δ3, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have _hg3 := wkT hg; have _he3 := wkT he; have _hD3 := wkT hD; have _hB3 := wkT hB
  have d1 := inst1_specP (.bvar 2) (.bvar 1) (by otype) (by otype) ihw hinv'
  have hfor := instT_forallE (wkT hD) (wkT hB) (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1))
  have d1' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) hfor d1
  have de := BDeriv.eta (by otype) (by otype) (by otype) (by otype) d1'
  have h0le : Thm env Δ3 (zero <ₒ S (.bvar 1)) := lt_succ_of_le Obj.zeroTy (by otype) (zero_le (by otype))
  have hlo := instT_liftT_lo (wkT he) (by otype : Tm env Δ3 (.bvar 2)) Obj.zeroTy
    (by otype : Tm env Δ3 (.bvar 1)) (zero_le (by otype))
  have hi0 : Thm env Δ3 (instT zero (.bvar 2) (S (.bvar 1)) =ₒ zero) := by
    have h0 := instT_bvar_lt Obj.zeroTy (by otype : Tm env Δ3 (.bvar 2)) (STy (by otype : Tm env Δ3 (.bvar 1))) h0le
    orw_ [mul_zero (litTy 7)] at h0
    exact h0
  have hlhs : Thm env Δ3
      (instT (tagT 7 4 (pair (D.liftN 3 0) (tagT 7 3 (pair (liftT (lit 1) (e.liftN 3 0) zero) zero)))) (.bvar 2) (.bvar 1) =ₒ
        tagT 7 4 (pair (instT (D.liftN 3 0) (.bvar 2) (.bvar 1))
          (tagT 7 3 (pair (liftT (lit 1) (instT (e.liftN 3 0) (.bvar 2) (.bvar 1)) zero) zero)))) := by
    have hlo' := hlo; simp only [obj_simp] at hlo'
    orw_ [instT_lam, instT_app, hi0, hlo']
  have hres := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype)) (Thm.symm (by otype) (by otype) hlhs) (Thm.refl (by otype))
    (Thm.symm (by otype) (by otype) hfor) de
  have _h := hres; simp only [Δ3, delCtxT, instT, liftT, tagT, lit_zero, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h

set_option maxHeartbeats 800000 in
/-- Single-variable substitution admissibility inside `env`. -/
theorem BDeriv.inst1 {T : Tables}
    (hclC : ∀ p ∈ T.consts, p.2.type.ClosedN 0)
    (hclR : ∀ d ∈ T.rules, d.lhs.ClosedN 0 ∧ d.rhs.ClosedN 0 ∧ d.type.ClosedN 0)
    {g e1 e2 A a k : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (ha : Tm env Γ a) (hk : Tm env Γ k)
    (hd : Thm env Γ (BDeriv T g e1 e2 A))
    (hsub : Thm env Γ (∀ₒ B, lookT g.lift k.lift =ₒ S B →ₒ
      BDeriv T (delCtxT a.lift g.lift k.lift) (liftT k.lift a.lift zero) (liftT k.lift a.lift zero)
        (instT B a.lift k.lift))) :
    Thm env Γ (BDeriv T (delCtxT a g k) (instT e1 a k) (instT e2 a k) (instT A a k)) := by
  have hP := BDeriv.ind (inst1P T) inst1P_ty (inst1P_liftN T) (inst1P_inst T)
    -- 0: bvar
    (fun hg hi hA hlk => inst1_bvar hg hi hA hlk)
    -- 1: symm
    (fun {Δ g e1 e2 A} hg he1 he2 hA _ ih => by
      refine Thm.allI (Thm.allI (Thm.introH (inst1Inv_ty (tm_weak2 hg) (by otype) (by otype)) fun hinv => ?_))
      let Δ3 := (inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0)) :: nat :: nat :: Δ
      have wkT : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ3 (X.liftN 3 0) := fun hX => tm_weak3 hX
      have _hg3 := wkT hg; have _he13 := wkT he1; have _he23 := wkT he2; have _hA3 := wkT hA
      have ihw := ((ih.weak (A := nat)).weak (A := nat)).weak (A := inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0))
      simp only [VExpr_lift_nr, obj_simp] at ihw; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at ihw
      have hinv' : Thm env Δ3 (inst1Inv T (g.liftN 3 0) (.bvar 2) (.bvar 1)) := by
        have _h := hinv; simp only [Δ3, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
      have hres := BDeriv.symm (by otype) (by otype) (by otype) (by otype) (inst1_specP (.bvar 2) (.bvar 1) (by otype) (by otype) ihw hinv')
      have _h := hres; simp only [Δ3, delCtxT, instT, liftT, tagT, lit_zero, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h)
    -- 2: trans
    (fun {Δ g e1 m e2 A} hg he1 hm he2 hA _ _ ih1 ih2 => by
      refine Thm.allI (Thm.allI (Thm.introH (inst1Inv_ty (tm_weak2 hg) (by otype) (by otype)) fun hinv => ?_))
      let Δ3 := (inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0)) :: nat :: nat :: Δ
      have wkT : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ3 (X.liftN 3 0) := fun hX => tm_weak3 hX
      have _hg3 := wkT hg; have _he13 := wkT he1; have _hm3 := wkT hm; have _he23 := wkT he2; have _hA3 := wkT hA
      have ih1w := ((ih1.weak (A := nat)).weak (A := nat)).weak (A := inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0))
      have ih2w := ((ih2.weak (A := nat)).weak (A := nat)).weak (A := inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0))
      simp only [VExpr_lift_nr, obj_simp] at ih1w ih2w; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at ih1w ih2w
      have hinv' : Thm env Δ3 (inst1Inv T (g.liftN 3 0) (.bvar 2) (.bvar 1)) := by
        have _h := hinv; simp only [Δ3, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
      have hres := BDeriv.trans (by otype) (by otype) (by otype) (by otype) (by otype)
        (inst1_specP (.bvar 2) (.bvar 1) (by otype) (by otype) ih1w hinv')
        (inst1_specP (.bvar 2) (.bvar 1) (by otype) (by otype) ih2w hinv')
      have _h := hres; simp only [Δ3, delCtxT, instT, liftT, tagT, lit_zero, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h)
    -- 3: sortDF
    (fun {Δ g l1 l2} hg hl1 hl2 he1 he2 => by
      refine Thm.allI (Thm.allI (Thm.introH (inst1Inv_ty (tm_weak2 hg) (by otype) (by otype)) fun _h => ?_))
      let Δ3 := (inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0)) :: nat :: nat :: Δ
      have wkT : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ3 (X.liftN 3 0) := fun hX => tm_weak3 hX
      have he1w := ((he1.weak (A := nat)).weak (A := nat)).weak (A := inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0))
      have he2w := ((he2.weak (A := nat)).weak (A := nat)).weak (A := inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0))
      simp only [VExpr_lift_nr, obj_simp] at he1w he2w; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at he1w he2w
      have hl1w := wkT hl1; have hl2w := wkT hl2; have hg3 := wkT hg
      have hgx : Tm env Δ3 (delCtxT (.bvar 2) (g.liftN 3 0) (.bvar 1)) := by otype
      have hs := BDeriv.sortDF (T := T) hgx hl1w hl2w he1w he2w
      have hres := BDeriv.congr hgx hgx (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        (Thm.refl hgx)
        (Thm.symm (by otype) (by otype) (instT_sort hl1w (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1))))
        (Thm.symm (by otype) (by otype) (instT_sort hl2w (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1))))
        (Thm.symm (by otype) (by otype) (instT_sort (by otype : Tm env Δ3 (tagT 4 1 (l1.liftN 3 0))) (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1)))) hs
      have _h := hres; simp only [Δ3, delCtxT, instT, liftT, tagT, lit_zero, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h)
    -- 4: constDF
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj => by
      refine Thm.allI (Thm.allI (Thm.introH (inst1Inv_ty (tm_weak2 hg) (by otype) (by otype)) fun _h => ?_))
      let Δ3 := (inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0)) :: nat :: nat :: Δ
      have wkT : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ3 (X.liftN 3 0) := fun hX => tm_weak3 hX
      have wkP : ∀ {P : VExpr}, Thm env Δ P → Thm env Δ3 (P.liftN 3 0) := fun hP => thm_weak3 hP
      have htagw := wkP htag; have hcertw := wkP hcert; have hleafw := wkP hleaf; have hjw := wkP hj
      simp only [Δ3, VExpr_lift_nr, obj_simp] at htagw hcertw hleafw hjw
      try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at htagw hcertw hleafw hjw
      have _hg3 := wkT hg
      have hres := recontext_const_inst hclC (wkT hc) _hg3
        (by otype : Tm env Δ3 (delCtxT (.bvar 2) (g.liftN 3 0) (.bvar 1)))
        (wkT he1) (wkT he2) (wkT hA) (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1))
        htagw hcertw hleafw hjw
      have _h := hres; simp only [Δ3, delCtxT, instT, liftT, tagT, lit_zero, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h)
    -- 5: appDF
    (fun hg hD hB hf1 hf2 ha1 ha2 _ _ ih1 ih2 => inst1_appDF hg hD hB hf1 hf2 ha1 ha2 ih1 ih2)
    -- 6: lamDF
    (fun hg hu hD1 hD2 hb1 hb2 hB _ _ ih1 ih2 => inst1_lamDF hclC hclR hg hu hD1 hD2 hb1 hb2 hB ih1 ih2)
    -- 7: forallEDF
    (fun hg hu hv hD1 hD2 hB1 hB2 hlu hlv _ _ ih1 ih2 => inst1_forallEDF hclC hclR hg hu hv hD1 hD2 hB1 hB2 hlu hlv ih1 ih2)
    -- 8: defeqDF
    (fun {Δ g u A1 A2 e1 e2} hg hu hA1 hA2 he1 he2 _ _ ih1 ih2 => by
      refine Thm.allI (Thm.allI (Thm.introH (inst1Inv_ty (tm_weak2 hg) (by otype) (by otype)) fun hinv => ?_))
      let Δ3 := (inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0)) :: nat :: nat :: Δ
      have wkT : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ3 (X.liftN 3 0) := fun hX => tm_weak3 hX
      have ih1w := ((ih1.weak (A := nat)).weak (A := nat)).weak (A := inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0))
      have ih2w := ((ih2.weak (A := nat)).weak (A := nat)).weak (A := inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0))
      simp only [VExpr_lift_nr, obj_simp] at ih1w ih2w; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at ih1w ih2w
      have hinv' : Thm env Δ3 (inst1Inv T (g.liftN 3 0) (.bvar 2) (.bvar 1)) := by
        have _h := hinv; simp only [Δ3, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
      have _hg3 := wkT hg; have _hu3 := wkT hu; have _hA13 := wkT hA1; have _hA23 := wkT hA2; have _he13 := wkT he1; have _he23 := wkT he2
      have d1 := inst1_specP (.bvar 2) (.bvar 1) (by otype) (by otype) ih1w hinv'
      have d2 := inst1_specP (.bvar 2) (.bvar 1) (by otype) (by otype) ih2w hinv'
      have hs := instT_sort _hu3 (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1))
      have d1' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) hs d1
      have hres := BDeriv.defeqDF (by otype) (wkT hu) (by otype) (by otype) (by otype) (by otype) d1' d2
      have _h := hres; simp only [Δ3, delCtxT, instT, liftT, tagT, lit_zero, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h)
    -- 9: beta
    (fun hg hD hb hB ha _ _ ih1 ih2 => inst1_beta hclC hclR hg hD hb hB ha ih1 ih2)
    -- 10: eta
    (fun hg he hD hB _ ih => inst1_eta hg he hD hB ih)
    -- 11: proofIrrel
    (fun {Δ g p h1 h2} hg hp hh1 hh2 _ _ _ ih1 ih2 ih3 => by
      refine Thm.allI (Thm.allI (Thm.introH (inst1Inv_ty (tm_weak2 hg) (by otype) (by otype)) fun hinv => ?_))
      let Δ3 := (inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0)) :: nat :: nat :: Δ
      have wkT : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ3 (X.liftN 3 0) := fun hX => tm_weak3 hX
      have _hg3 := wkT hg; have _hp3 := wkT hp; have _hh13 := wkT hh1; have _hh23 := wkT hh2
      have ih1w := ((ih1.weak (A := nat)).weak (A := nat)).weak (A := inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0))
      have ih2w := ((ih2.weak (A := nat)).weak (A := nat)).weak (A := inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0))
      have ih3w := ((ih3.weak (A := nat)).weak (A := nat)).weak (A := inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0))
      simp only [VExpr_lift_nr, obj_simp] at ih1w ih2w ih3w; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at ih1w ih2w ih3w
      have hinv' : Thm env Δ3 (inst1Inv T (g.liftN 3 0) (.bvar 2) (.bvar 1)) := by
        have _h := hinv; simp only [Δ3, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
      have d1 := inst1_specP (.bvar 2) (.bvar 1) (by otype) (by otype) ih1w hinv'
      have d2 := inst1_specP (.bvar 2) (.bvar 1) (by otype) (by otype) ih2w hinv'
      have d3 := inst1_specP (.bvar 2) (.bvar 1) (by otype) (by otype) ih3w hinv'
      have h1eq : Thm env Δ3 (tagT 7 1 zero =ₒ lit 1) := by
        simp only [tagT]
        orw_ [mul_zero (litTy 7), zero_add (litTy 1)]
      have hi1 : Thm env Δ3 (instT (lit 1) (.bvar 2) (.bvar 1) =ₒ lit 1) := by
        have hs := instT_sort Obj.zeroTy (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1))
        orw_ [h1eq] at hs
        exact hs
      have d1' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) hi1 d1
      have hres := BDeriv.proofIrrel (by otype) (by otype) (by otype) (by otype) d1' d2 d3
      have _h := hres; simp only [Δ3, delCtxT, instT, liftT, tagT, lit_zero, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h)
    -- 12: extra
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj => by
      refine Thm.allI (Thm.allI (Thm.introH (inst1Inv_ty (tm_weak2 hg) (by otype) (by otype)) fun _h => ?_))
      let Δ3 := (inst1Inv T (g.liftN 2 0) (.bvar 1) (.bvar 0)) :: nat :: nat :: Δ
      have wkT : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ3 (X.liftN 3 0) := fun hX => tm_weak3 hX
      have wkP : ∀ {P : VExpr}, Thm env Δ P → Thm env Δ3 (P.liftN 3 0) := fun hP => thm_weak3 hP
      have htagw := wkP htag; have hcertw := wkP hcert; have hleafw := wkP hleaf; have hjw := wkP hj
      simp only [Δ3, VExpr_lift_nr, obj_simp] at htagw hcertw hleafw hjw
      try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at htagw hcertw hleafw hjw
      have _hg3 := wkT hg
      have hres := recontext_extra_inst hclR (wkT hc) _hg3
        (by otype : Tm env Δ3 (delCtxT (.bvar 2) (g.liftN 3 0) (.bvar 1)))
        (wkT he1) (wkT he2) (wkT hA) (by otype : Tm env Δ3 (.bvar 2)) (by otype : Tm env Δ3 (.bvar 1))
        htagw hcertw hleafw hjw
      have _h := hres; simp only [Δ3, delCtxT, instT, liftT, tagT, lit_zero, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h)
    hg he1 he2 hA hd
  exact inst1_specP a k ha hk hP hsub

/-- Top-of-context substitution admissibility (`k = zero`):
`BDeriv T (S (pair D g)) e1 e2 A → BDeriv T g a a D → BDeriv T g (instT e1 a zero) (instT e2 a zero) (instT A a zero)`. -/
theorem BDeriv.inst0 {T : Tables}
    (hclC : ∀ p ∈ T.consts, p.2.type.ClosedN 0)
    (hclR : ∀ d ∈ T.rules, d.lhs.ClosedN 0 ∧ d.rhs.ClosedN 0 ∧ d.type.ClosedN 0)
    {g D e1 e2 A a : VExpr}
    (hg : Tm env Γ g) (hD : Tm env Γ D) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2)
    (hA : Tm env Γ A) (ha : Tm env Γ a)
    (hd : Thm env Γ (BDeriv T (S (pair D g)) e1 e2 A))
    (hda : Thm env Γ (BDeriv T g a a D)) :
    Thm env Γ (BDeriv T g (instT e1 a zero) (instT e2 a zero) (instT A a zero)) := by
  have hsub : Thm env Γ (∀ₒ B, lookT (S (pair D g)).lift zero.lift =ₒ S B →ₒ
      BDeriv T (delCtxT a.lift (S (pair D g)).lift zero.lift) (liftT zero.lift a.lift zero)
        (liftT zero.lift a.lift zero) (instT B a.lift zero.lift)) := by
    refine Thm.allI (Thm.introH (by otype) fun hlk => ?_)
    let Δ2 := (lookT (S (pair D g)).lift zero.lift =ₒ S (.bvar 0)) :: nat :: Γ
    have hlk' : Thm env Δ2
        (lookT (S (pair (D.liftN 2 0) (g.liftN 2 0))) zero =ₒ S (.bvar 1)) := by
      have _h := hlk; simp only [Δ2, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
    have hD2 : Tm env Δ2 (D.liftN 2 0) := tm_weak2 hD
    have hg2 : Tm env Δ2 (g.liftN 2 0) := tm_weak2 hg
    have ha2 : Tm env Δ2 (a.liftN 2 0) := tm_weak2 ha
    have hBeq : Thm env Δ2
        (liftT (lit 1) (D.liftN 2 0) zero =ₒ .bvar 1) := by
      have h0 := lookT_cons_zero hD2 hg2
      exact (succ_inj (by otype) (by otype)).mp (Thm.trans (by otype) (by otype) (by otype)
        (Thm.symm (by otype) (by otype) h0) hlk')
    have hda2 := (hda.weak (A := nat)).weak (A := lookT (S (pair D g)).lift zero.lift =ₒ S (.bvar 0))
    simp only [VExpr_lift_nr, obj_simp] at hda2; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hda2
    have hdel : Thm env Δ2
        (g.liftN 2 0 =ₒ delCtxT (a.liftN 2 0) (S (pair (D.liftN 2 0) (g.liftN 2 0))) zero) :=
      Thm.symm (by otype) hg2 (delCtxT_cons_zero ha2 hD2 hg2)
    have hla : Thm env Δ2
        (a.liftN 2 0 =ₒ liftT zero (a.liftN 2 0) zero) :=
      Thm.symm (by otype) ha2 (liftT_zero_n ha2 Obj.zeroTy)
    have hiD : Thm env Δ2
        (D.liftN 2 0 =ₒ instT (.bvar 1) (a.liftN 2 0) zero) := by
      orw_ [← hBeq, instT_liftT_self]
    have hres := BDeriv.congr hg2 (by otype) ha2 (by otype) ha2 (by otype) hD2 (by otype)
      hdel hla hla hiD hda2
    have _h := hres; simp only [Δ2, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have h1 := BDeriv.inst1 hclC hclR (by otype) he1 he2 hA ha Obj.zeroTy hd hsub
  exact BDeriv.congr (by otype) hg (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (delCtxT_cons_zero ha hD hg) (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) h1

end
end Incomplete.CertStruct
