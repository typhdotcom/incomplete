import Incomplete.Int.FriedmanCtx

/-!
# Object-level structural typing invariant `TyOKT` and `FCtxWFT`

Defines inside any `ObjEnv env` (in particular `bounded natEnv`):
- `disp7P`: 7-way propositional dispatch (`r = lit t →ₒ p_t` conjunction);
- `TyOKT encA e g γ` via `SRec.srecProp` (mirroring `Friedman.TyOK`);
- `fCtxT_insCtxT` and `fCtxT_delCtxT`: commutation of `fCtxT` with `insCtxT` and `delCtxT`;
- `TyOKT_lift1`, `TyOKT_lift1_zero`, `TyOKT_lift_zero`, `TyOKT_ctx_conv`, `TyOKT_ctx_conv_zero`,
  `TyOKT_inst`, `TyOKT_inst_zero`;
- `FCtxWFT encA g γ` with `FCtxWFT_zero` and `FCtxWFT_cons`.
-/

namespace Incomplete.FriedmanTyOK
open Lean4Lean
open Obj hiding tlL
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct FriedmanObj FriedmanEr FriedmanCtx

/-! ### Propositional 7-way dispatch `disp7P` and `Inert` helper -/

private theorem closedN_of_liftN1_eq_t : ∀ (e : VExpr) (k : Nat), e.liftN 1 k = e → e.ClosedN k
  | .bvar i, k, h => by
    simp only [VExpr.liftN, liftVar] at h
    by_cases hi : i < k
    · exact hi
    · rw [ite_eq_right hi] at h; injection h with h'; omega
  | .sort _, _, _ => trivial
  | .const _ _, _, _ => trivial
  | .app f a, k, h => by
    simp only [VExpr.liftN] at h; injection h with h1 h2
    exact ⟨closedN_of_liftN1_eq_t f k h1, closedN_of_liftN1_eq_t a k h2⟩
  | .lam A b, k, h => by
    simp only [VExpr.liftN] at h; injection h with h1 h2
    exact ⟨closedN_of_liftN1_eq_t A k h1, closedN_of_liftN1_eq_t b (k + 1) h2⟩
  | .forallE A b, k, h => by
    simp only [VExpr.liftN] at h; injection h with h1 h2
    exact ⟨closedN_of_liftN1_eq_t A k h1, closedN_of_liftN1_eq_t b (k + 1) h2⟩
  | .proj _ _ e, k, h => by
    simp only [VExpr.liftN] at h; injection h with _ _ h1
    exact closedN_of_liftN1_eq_t e k h1

private theorem inert_of_lift1_eq_t {e : VExpr} (h : e.liftN 1 0 = e) : Inert e := by
  have hcl : e.ClosedN 0 := closedN_of_liftN1_eq_t e 0 h
  exact ⟨fun _ _ => hcl.liftN_eq (Nat.zero_le _),
         fun _ _ => hcl.instN_eq (Nat.zero_le _),
         fun _ => hcl.subst_eq fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem inst_liftN_hi_eq_t : ∀ (e a : VExpr) (m k j : Nat), k ≤ j → j ≤ k + m →
    (e.liftN (m + 1) k).inst a j = e.liftN m k
  | .bvar i, _, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, liftVar, instVar]
    by_cases h1 : i < k
    · have h2 : i < j := by omega
      simp [h1, h2]
    · have h2 : ¬ (m + 1 + i < j) := by omega
      have h3 : m + 1 + i ≠ j := by omega
      simp only [h1, h2, h3, ite_false]; congr 1; omega
  | .sort _, _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _, _ => rfl
  | .app f b, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_t f a m k j hkj hjm,
      inst_liftN_hi_eq_t b a m k j hkj hjm]
  | .lam A b, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_t A a m k j hkj hjm,
      inst_liftN_hi_eq_t b a m (k + 1) (j + 1) (by omega) (by omega)]
  | .forallE A b, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_t A a m k j hkj hjm,
      inst_liftN_hi_eq_t b a m (k + 1) (j + 1) (by omega) (by omega)]
  | .proj _ _ e, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_t e a m k j hkj hjm]

/-- Propositional 7-way dispatch on `r ∈ {0..6}`. -/
def disp7P (r p0 p1 p2 p3 p4 p5 p6 : VExpr) : VExpr :=
  (r =ₒ lit 0 →ₒ p0) ∧ₒ (r =ₒ lit 1 →ₒ p1) ∧ₒ (r =ₒ lit 2 →ₒ p2) ∧ₒ
  (r =ₒ lit 3 →ₒ p3) ∧ₒ (r =ₒ lit 4 →ₒ p4) ∧ₒ (r =ₒ lit 5 →ₒ p5) ∧ₒ (r =ₒ lit 6 →ₒ p6)

@[obj_simp] theorem disp7P_liftN {r p0 p1 p2 p3 p4 p5 p6 : VExpr} {n k : Nat} :
    (disp7P r p0 p1 p2 p3 p4 p5 p6).liftN n k =
      disp7P (r.liftN n k) (p0.liftN n k) (p1.liftN n k) (p2.liftN n k)
        (p3.liftN n k) (p4.liftN n k) (p5.liftN n k) (p6.liftN n k) := by
  simp only [disp7P, obj_simp]

@[obj_simp] theorem disp7P_inst {r p0 p1 p2 p3 p4 p5 p6 x : VExpr} {k : Nat} :
    (disp7P r p0 p1 p2 p3 p4 p5 p6).inst x k =
      disp7P (r.inst x k) (p0.inst x k) (p1.inst x k) (p2.inst x k)
        (p3.inst x k) (p4.inst x k) (p5.inst x k) (p6.inst x k) := by
  simp only [disp7P, obj_simp]

section Disp7PLemmas
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem disp7PTy {r p0 p1 p2 p3 p4 p5 p6 : VExpr}
    (hr : Tm env Γ r)
    (h0 : env.HasType Γ p0 (.sort .zero)) (h1 : env.HasType Γ p1 (.sort .zero))
    (h2 : env.HasType Γ p2 (.sort .zero)) (h3 : env.HasType Γ p3 (.sort .zero))
    (h4 : env.HasType Γ p4 (.sort .zero)) (h5 : env.HasType Γ p5 (.sort .zero))
    (h6 : env.HasType Γ p6 (.sort .zero)) :
    env.HasType Γ (disp7P r p0 p1 p2 p3 p4 p5 p6) (.sort .zero) := by
  unfold disp7P
  exact conjTy (impTy (by otype) h0) (conjTy (impTy (by otype) h1)
    (conjTy (impTy (by otype) h2) (conjTy (impTy (by otype) h3)
      (conjTy (impTy (by otype) h4) (conjTy (impTy (by otype) h5) (impTy (by otype) h6))))))

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine disp7PTy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> otype))

private theorem disjE_with {A B C : VExpr}
    (hA : env.HasType Γ A (.sort .zero)) (hB : env.HasType Γ B (.sort .zero)) (hC : env.HasType Γ C (.sort .zero))
    (h : Thm env Γ (A ∨ₒ B))
    (fA : Thm env (A :: Γ) A.lift → Thm env (A :: Γ) C.lift)
    (fB : Thm env (B :: Γ) B.lift → Thm env (B :: Γ) C.lift) : Thm env Γ C :=
  Thm.disjE hA hB hC h (fA (Thm.hyp .zero)) (fB (Thm.hyp .zero))

private theorem lit_ne_lit {a b : Nat} (hne : a ≠ b) : Thm env Γ (neg (lit a =ₒ lit b)) := by
  ointro heq
  have h1 : Thm env ((lit a =ₒ lit b) :: Γ) (numT a =ₒ numT b) := by orw_ [numT_lit a, numT_lit b, heq]
  exact (Bimodal.numT_ne hne).mp h1

private theorem imp_of_ne {r p : VExpr} {a b : Nat} (hne : a ≠ b)
    (hr : Tm env Γ r) (hp : env.HasType Γ p (.sort .zero)) (h : Thm env Γ (r =ₒ lit a)) :
    Thm env Γ (r =ₒ lit b →ₒ p) := by
  refine Thm.introH (by otype) fun hb => ?_
  have ha1 := h.weak (A := r =ₒ lit b); onorm_c at ha1
  have hb1 : Thm env ((r =ₒ lit b) :: Γ) (r.lift =ₒ lit b) := by have _h := hb; onorm_c at _h; exact _h
  have hab : Thm env ((r =ₒ lit b) :: Γ) (lit a =ₒ lit b) :=
    Thm.trans (litTy a) (weakNat hr) (litTy b) (Thm.symm (weakNat hr) (litTy a) ha1) hb1
  exact Thm.exfalso ((lit_ne_lit hne).mp hab) (weakTy hp)

private theorem disp7P_iff_of_eq {r p0 p1 p2 p3 p4 p5 p6 : VExpr} {t : Nat}
    (hr : Tm env Γ r)
    (h0 : env.HasType Γ p0 (.sort .zero)) (h1 : env.HasType Γ p1 (.sort .zero))
    (h2 : env.HasType Γ p2 (.sort .zero)) (h3 : env.HasType Γ p3 (.sort .zero))
    (h4 : env.HasType Γ p4 (.sort .zero)) (h5 : env.HasType Γ p5 (.sort .zero))
    (h6 : env.HasType Γ p6 (.sort .zero))
    (ht : t < 7) (heq : Thm env Γ (r =ₒ lit t)) :
    Thm env Γ (disp7P r p0 p1 p2 p3 p4 p5 p6 ↔ₒ
      match t with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4 | 5 => p5 | _ => p6) := by
  have hd_ty := disp7PTy hr h0 h1 h2 h3 h4 h5 h6
  match t, ht with
  | 0, _ =>
    refine Thm.iffI hd_ty h0 (Thm.introH hd_ty fun hd => ?_) (Thm.introH h0 fun hp => ?_)
    · unfold disp7P at hd; onorm_c at hd
      have h0' := Thm.conjE1 (by exact impTy (by otype) (weakTy h0)) (by exact conjTy (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))) hd
      have heq1 := heq.weak (A := disp7P r p0 p1 p2 p3 p4 p5 p6); onorm_c at heq1
      exact h0'.mp heq1
    · have hw : Thm env (p0 :: Γ) (r.lift =ₒ lit 0) := by have _h := heq.weak (A := p0); onorm_c at _h; exact _h
      unfold disp7P; onorm_c
      exact Thm.conjI (impTy (by otype) (weakTy h0)) (conjTy (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))))))
        (Thm.introH (by otype) fun _ => hp.weak (A := _))
        (Thm.conjI (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))))) (imp_of_ne (by decide) (weakNat hr) (weakTy h1) hw)
        (Thm.conjI (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))) (imp_of_ne (by decide) (weakNat hr) (weakTy h2) hw)
        (Thm.conjI (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))) (imp_of_ne (by decide) (weakNat hr) (weakTy h3) hw)
        (Thm.conjI (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))) (imp_of_ne (by decide) (weakNat hr) (weakTy h4) hw)
        (Thm.conjI (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)) (imp_of_ne (by decide) (weakNat hr) (weakTy h5) hw)
          (imp_of_ne (by decide) (weakNat hr) (weakTy h6) hw))))))
  | 1, _ =>
    refine Thm.iffI hd_ty h1 (Thm.introH hd_ty fun hd => ?_) (Thm.introH h1 fun hp => ?_)
    · unfold disp7P at hd; onorm_c at hd
      have h1' := Thm.conjE1 (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))
        (Thm.conjE2 (impTy (by otype) (weakTy h0)) (conjTy (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))) hd)
      have heq1 := heq.weak (A := disp7P r p0 p1 p2 p3 p4 p5 p6); onorm_c at heq1
      exact h1'.mp heq1
    · have hw : Thm env (p1 :: Γ) (r.lift =ₒ lit 1) := by have _h := heq.weak (A := p1); onorm_c at _h; exact _h
      unfold disp7P; onorm_c
      exact Thm.conjI (impTy (by otype) (weakTy h0)) (conjTy (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))) (imp_of_ne (b := 0) (by decide) (weakNat hr) (weakTy h0) hw)
        (Thm.conjI (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))))) (Thm.introH (by otype) fun _ => hp.weak (A := _))
        (Thm.conjI (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))) (imp_of_ne (by decide) (weakNat hr) (weakTy h2) hw)
        (Thm.conjI (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))) (imp_of_ne (by decide) (weakNat hr) (weakTy h3) hw)
        (Thm.conjI (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))) (imp_of_ne (by decide) (weakNat hr) (weakTy h4) hw)
        (Thm.conjI (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)) (imp_of_ne (by decide) (weakNat hr) (weakTy h5) hw)
          (imp_of_ne (by decide) (weakNat hr) (weakTy h6) hw))))))
  | 2, _ =>
    refine Thm.iffI hd_ty h2 (Thm.introH hd_ty fun hd => ?_) (Thm.introH h2 fun hp => ?_)
    · unfold disp7P at hd; onorm_c at hd
      have h2' := Thm.conjE1 (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))))
        (Thm.conjE2 (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))
        (Thm.conjE2 (impTy (by otype) (weakTy h0)) (conjTy (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))) hd))
      have heq1 := heq.weak (A := disp7P r p0 p1 p2 p3 p4 p5 p6); onorm_c at heq1
      exact h2'.mp heq1
    · have hw : Thm env (p2 :: Γ) (r.lift =ₒ lit 2) := by have _h := heq.weak (A := p2); onorm_c at _h; exact _h
      unfold disp7P; onorm_c
      exact Thm.conjI (impTy (by otype) (weakTy h0)) (conjTy (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))) (imp_of_ne (b := 0) (by decide) (weakNat hr) (weakTy h0) hw)
        (Thm.conjI (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))))) (imp_of_ne (by decide) (weakNat hr) (weakTy h1) hw)
        (Thm.conjI (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))) (Thm.introH (by otype) fun _ => hp.weak (A := _))
        (Thm.conjI (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))) (imp_of_ne (by decide) (weakNat hr) (weakTy h3) hw)
        (Thm.conjI (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))) (imp_of_ne (by decide) (weakNat hr) (weakTy h4) hw)
        (Thm.conjI (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)) (imp_of_ne (by decide) (weakNat hr) (weakTy h5) hw)
          (imp_of_ne (by decide) (weakNat hr) (weakTy h6) hw))))))
  | 3, _ =>
    refine Thm.iffI hd_ty h3 (Thm.introH hd_ty fun hd => ?_) (Thm.introH h3 fun hp => ?_)
    · unfold disp7P at hd; onorm_c at hd
      have h3' := Thm.conjE1 (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))
        (Thm.conjE2 (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))))
        (Thm.conjE2 (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))
        (Thm.conjE2 (impTy (by otype) (weakTy h0)) (conjTy (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))) hd)))
      have heq1 := heq.weak (A := disp7P r p0 p1 p2 p3 p4 p5 p6); onorm_c at heq1
      exact h3'.mp heq1
    · have hw : Thm env (p3 :: Γ) (r.lift =ₒ lit 3) := by have _h := heq.weak (A := p3); onorm_c at _h; exact _h
      unfold disp7P; onorm_c
      exact Thm.conjI (impTy (by otype) (weakTy h0)) (conjTy (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))) (imp_of_ne (b := 0) (by decide) (weakNat hr) (weakTy h0) hw)
        (Thm.conjI (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))))) (imp_of_ne (by decide) (weakNat hr) (weakTy h1) hw)
        (Thm.conjI (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))) (imp_of_ne (by decide) (weakNat hr) (weakTy h2) hw)
        (Thm.conjI (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))) (Thm.introH (by otype) fun _ => hp.weak (A := _))
        (Thm.conjI (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))) (imp_of_ne (by decide) (weakNat hr) (weakTy h4) hw)
        (Thm.conjI (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)) (imp_of_ne (by decide) (weakNat hr) (weakTy h5) hw)
          (imp_of_ne (by decide) (weakNat hr) (weakTy h6) hw))))))
  | 4, _ =>
    refine Thm.iffI hd_ty h4 (Thm.introH hd_ty fun hd => ?_) (Thm.introH h4 fun hp => ?_)
    · unfold disp7P at hd; onorm_c at hd
      have h4' := Thm.conjE1 (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))
        (Thm.conjE2 (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))
        (Thm.conjE2 (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))))
        (Thm.conjE2 (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))
        (Thm.conjE2 (impTy (by otype) (weakTy h0)) (conjTy (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))) hd))))
      have heq1 := heq.weak (A := disp7P r p0 p1 p2 p3 p4 p5 p6); onorm_c at heq1
      exact h4'.mp heq1
    · have hw : Thm env (p4 :: Γ) (r.lift =ₒ lit 4) := by have _h := heq.weak (A := p4); onorm_c at _h; exact _h
      unfold disp7P; onorm_c
      exact Thm.conjI (impTy (by otype) (weakTy h0)) (conjTy (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))) (imp_of_ne (b := 0) (by decide) (weakNat hr) (weakTy h0) hw)
        (Thm.conjI (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))))) (imp_of_ne (by decide) (weakNat hr) (weakTy h1) hw)
        (Thm.conjI (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))) (imp_of_ne (by decide) (weakNat hr) (weakTy h2) hw)
        (Thm.conjI (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))) (imp_of_ne (by decide) (weakNat hr) (weakTy h3) hw)
        (Thm.conjI (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))) (Thm.introH (by otype) fun _ => hp.weak (A := _))
        (Thm.conjI (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)) (imp_of_ne (by decide) (weakNat hr) (weakTy h5) hw)
          (imp_of_ne (by decide) (weakNat hr) (weakTy h6) hw))))))
  | 5, _ =>
    refine Thm.iffI hd_ty h5 (Thm.introH hd_ty fun hd => ?_) (Thm.introH h5 fun hp => ?_)
    · unfold disp7P at hd; onorm_c at hd
      have h5' := Thm.conjE1 (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))
        (Thm.conjE2 (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))
        (Thm.conjE2 (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))
        (Thm.conjE2 (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))))
        (Thm.conjE2 (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))
        (Thm.conjE2 (impTy (by otype) (weakTy h0)) (conjTy (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))) hd)))))
      have heq1 := heq.weak (A := disp7P r p0 p1 p2 p3 p4 p5 p6); onorm_c at heq1
      exact h5'.mp heq1
    · have hw : Thm env (p5 :: Γ) (r.lift =ₒ lit 5) := by have _h := heq.weak (A := p5); onorm_c at _h; exact _h
      unfold disp7P; onorm_c
      exact Thm.conjI (impTy (by otype) (weakTy h0)) (conjTy (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))) (imp_of_ne (b := 0) (by decide) (weakNat hr) (weakTy h0) hw)
        (Thm.conjI (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))))) (imp_of_ne (by decide) (weakNat hr) (weakTy h1) hw)
        (Thm.conjI (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))) (imp_of_ne (by decide) (weakNat hr) (weakTy h2) hw)
        (Thm.conjI (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))) (imp_of_ne (by decide) (weakNat hr) (weakTy h3) hw)
        (Thm.conjI (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))) (imp_of_ne (by decide) (weakNat hr) (weakTy h4) hw)
        (Thm.conjI (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)) (Thm.introH (by otype) fun _ => hp.weak (A := _))
          (imp_of_ne (by decide) (weakNat hr) (weakTy h6) hw))))))
  | 6, _ =>
    refine Thm.iffI hd_ty h6 (Thm.introH hd_ty fun hd => ?_) (Thm.introH h6 fun hp => ?_)
    · unfold disp7P at hd; onorm_c at hd
      have h6' := Thm.conjE2 (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))
        (Thm.conjE2 (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))
        (Thm.conjE2 (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))
        (Thm.conjE2 (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))))
        (Thm.conjE2 (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))
        (Thm.conjE2 (impTy (by otype) (weakTy h0)) (conjTy (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))) hd)))))
      have heq1 := heq.weak (A := disp7P r p0 p1 p2 p3 p4 p5 p6); onorm_c at heq1
      exact h6'.mp heq1
    · have hw : Thm env (p6 :: Γ) (r.lift =ₒ lit 6) := by have _h := heq.weak (A := p6); onorm_c at _h; exact _h
      unfold disp7P; onorm_c
      exact Thm.conjI (impTy (by otype) (weakTy h0)) (conjTy (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))))) (imp_of_ne (b := 0) (by decide) (weakNat hr) (weakTy h0) hw)
        (Thm.conjI (impTy (by otype) (weakTy h1)) (conjTy (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))))) (imp_of_ne (by decide) (weakNat hr) (weakTy h1) hw)
        (Thm.conjI (impTy (by otype) (weakTy h2)) (conjTy (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))))) (imp_of_ne (by decide) (weakNat hr) (weakTy h2) hw)
        (Thm.conjI (impTy (by otype) (weakTy h3)) (conjTy (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)))) (imp_of_ne (by decide) (weakNat hr) (weakTy h3) hw)
        (Thm.conjI (impTy (by otype) (weakTy h4)) (conjTy (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6))) (imp_of_ne (by decide) (weakNat hr) (weakTy h4) hw)
        (Thm.conjI (impTy (by otype) (weakTy h5)) (impTy (by otype) (weakTy h6)) (imp_of_ne (by decide) (weakNat hr) (weakTy h5) hw)
          (Thm.introH (by otype) fun _ => hp.weak (A := _)))))))

end Disp7PLemmas

/-! ### `TyOKT`: object-level structural typing invariant -/

private noncomputable def tyOKStep (encA : Nat) : VExpr :=
  .lam rel3Ty (.lam nat (.lam nat (.lam nat (
    let e := VExpr.bvar 2
    let g := VExpr.bvar 1
    let γ := VExpr.bvar 0
    let x := div 7 e
    let r := mod 7 e
    let rc := fun a b c => VExpr.app (.app (.app (.bvar 3) a) b) c
    let kD := sub (flevelT (fst x) γ) (lit 1)
    let g' := S (pair (fst x) g)
    let γ' := S (pair kD γ)
    disp7P r
      (zero =ₒ zero)
      (zero =ₒ zero)
      (zero =ₒ zero)
      (rc (fst x) g γ ∧ₒ rc (snd x) g γ)
      (rc (fst x) g γ ∧ₒ rc (snd x) g' γ')
      (rc (fst x) g γ ∧ₒ rc (snd x) g' γ' ∧ₒ
        (flevelT (snd x) γ' =ₒ lit 1 →ₒ
          BDeriv natT (fCtxT encA g' γ') (erT encA (snd x) γ') (erT encA (snd x) γ') (lit 1)))
      (rc (snd (snd x)) g γ)))))

/-- Object-level `Friedman.TyOK`: every `Prop`-codomain `forallE` subexpression of `e` has
`erT encA B γ' : Prop` in `fCtxT encA g' γ'`. -/
noncomputable def TyOKT (encA : Nat) (e g γ : VExpr) : VExpr := srecProp (tyOKStep encA) e g γ

private theorem inert_tyOKStep (encA : Nat) : Inert (tyOKStep encA) :=
  inert_of_lift1_eq_t (by
    simp only [tyOKStep, VExpr.liftN, inert_rel3Ty.liftN, nat_liftN, disp7P_liftN, EqN_liftN,
      conj_liftN, imp_liftN, zero_liftN, div, mod, flevelT_liftN, sub_liftN, lit_liftN,
      S_liftN_nr, app2_liftN, fn_liftN, BDeriv_liftN, fCtxT_liftN, erT_liftN, liftVar,
      Nat.reduceLT, Nat.reduceAdd, ite_true])

@[obj_simp] theorem TyOKT_liftN {encA : Nat} {e g γ : VExpr} {m k : Nat} :
    (TyOKT encA e g γ).liftN m k = TyOKT encA (e.liftN m k) (g.liftN m k) (γ.liftN m k) :=
  srecProp_liftN (inert_tyOKStep encA) m k

@[obj_simp] theorem TyOKT_inst {encA : Nat} {e g γ x : VExpr} {k : Nat} :
    (TyOKT encA e g γ).inst x k = TyOKT encA (e.inst x k) (g.inst x k) (γ.inst x k) :=
  srecProp_inst (inert_tyOKStep encA) k

section TyOKCore
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 800000

private theorem tyOKStep_body_ty {encA : Nat} {Δ : List VExpr} :
    env.HasType (nat :: nat :: nat :: rel3Ty :: Δ) (
      let e := VExpr.bvar 2
      let g := VExpr.bvar 1
      let γ := VExpr.bvar 0
      let x := div 7 e
      let r := mod 7 e
      let rc := fun a b c => VExpr.app (.app (.app (.bvar 3) a) b) c
      let kD := sub (flevelT (fst x) γ) (lit 1)
      let g' := S (pair (fst x) g)
      let γ' := S (pair kD γ)
      disp7P r
        (zero =ₒ zero) (zero =ₒ zero) (zero =ₒ zero)
        (rc (fst x) g γ ∧ₒ rc (snd x) g γ)
        (rc (fst x) g γ ∧ₒ rc (snd x) g' γ')
        (rc (fst x) g γ ∧ₒ rc (snd x) g' γ' ∧ₒ
          (flevelT (snd x) γ' =ₒ lit 1 →ₒ
            BDeriv natT (fCtxT encA g' γ') (erT encA (snd x) γ') (erT encA (snd x) γ') (lit 1)))
        (rc (snd (snd x)) g γ)) (.sort .zero) := by
  have hrec : ∀ {a b c : VExpr}, Tm env (nat :: nat :: nat :: rel3Ty :: Δ) a →
      Tm env (nat :: nat :: nat :: rel3Ty :: Δ) b → Tm env (nat :: nat :: nat :: rel3Ty :: Δ) c →
      env.HasType (nat :: nat :: nat :: rel3Ty :: Δ) (.app (.app (.app (.bvar 3) a) b) c) (.sort .zero) := fun ha hb hc => by
    have h1 := HasType.app (.bvar (.succ (.succ (.succ .zero))) : env.HasType _ (.bvar 3) rel3Ty) ha
    rw [inert_rel2Ty.inst] at h1
    have h2 := HasType.app h1 hb; simp only [VExpr.inst, nat_inst] at h2
    exact HasType.app h2 hc
  refine disp7PTy (by otype) (by otype) (by otype) (by otype)
    (conjTy (hrec (by otype) (by otype) (by otype)) (hrec (by otype) (by otype) (by otype)))
    (conjTy (hrec (by otype) (by otype) (by otype)) (hrec (by otype) (by otype) (by otype)))
    (conjTy (hrec (by otype) (by otype) (by otype))
      (conjTy (hrec (by otype) (by otype) (by otype)) (impTy (by otype) (BDerivTy (by otype) (by otype) (by otype) (by otype)))))
    (hrec (by otype) (by otype) (by otype))

private theorem tyOKStep_ty (encA : Nat) : env.HasType [] (tyOKStep encA) (.forallE rel3Ty rel3Ty) :=
  .lam rel3Ty_ty (.lam Obj.natT (.lam Obj.natT (.lam Obj.natT (tyOKStep_body_ty (encA := encA)))))

theorem TyOKTTy {encA : Nat} {e g γ : VExpr} (he : Tm env Γ e) (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    env.HasType Γ (TyOKT encA e g γ) (.sort .zero) :=
  srecProp_ty (tyOKStep_ty encA) he hg hγ

end TyOKCore

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine TyOKTTy ?_ ?_ ?_) <;> otype))

section TyOKLemmas
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 2400000

private theorem beta_srecProp {body f e g γ : VExpr}
    (hb : env.HasType (nat :: nat :: nat :: rel3Ty :: Γ) body (.sort .zero))
    (hf : env.HasType Γ f rel3Ty) (he : Tm env Γ e) (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (.app (.app (.app (.app (.lam rel3Ty (.lam nat (.lam nat (.lam nat body)))) f) e) g) γ ↔ₒ
      (((body.inst f 3).inst e 2).inst g 1).inst γ 0) := by
  have h1 := IsDefEq.beta (.lam Obj.natT (.lam Obj.natT (.lam Obj.natT hb))) hf
  simp only [VExpr.inst, inert_rel3Ty.inst, inert_rel2Ty.inst, nat_inst] at h1
  have hb1 : env.HasType (nat :: nat :: nat :: Γ) (body.inst f 3) (.sort .zero) := by
    have := HasType.instN (.succ (.succ (.succ .zero))) hb hf
    simpa only [VExpr.inst, nat_inst] using this
  have h2 := (IsDefEq.appDF h1 he).trans (IsDefEq.beta (.lam Obj.natT (.lam Obj.natT hb1)) he)
  simp only [VExpr.inst, inert_rel2Ty.inst, nat_inst] at h2
  have hb2 : env.HasType (nat :: nat :: Γ) ((body.inst f 3).inst e 2) (.sort .zero) := by
    have := HasType.instN (.succ (.succ .zero)) hb1 he
    simpa only [VExpr.inst, nat_inst] using this
  have h3 := (IsDefEq.appDF h2 hg).trans (IsDefEq.beta (.lam Obj.natT hb2) hg)
  simp only [VExpr.inst, nat_inst] at h3
  have hb3 : env.HasType (nat :: Γ) (((body.inst f 3).inst e 2).inst g 1) (.sort .zero) := by
    have := HasType.instN (.succ .zero) hb2 hg
    simpa only [VExpr.inst, nat_inst] using this
  have h4 := (IsDefEq.appDF h3 hγ).trans (IsDefEq.beta hb3 hγ)
  have hty1 : env.HasType Γ (.app (.app (.app (.app (.lam rel3Ty (.lam nat (.lam nat (.lam nat body)))) f) e) g) γ) (.sort .zero) := by
    have a0 := HasType.app (.lam rel3Ty_ty (.lam Obj.natT (.lam Obj.natT (.lam Obj.natT hb)))) hf
    simp only [VExpr.inst, nat_inst] at a0
    have a1 := HasType.app a0 he; simp only [VExpr.inst, nat_inst] at a1
    have a2 := HasType.app a1 hg; simp only [VExpr.inst, nat_inst] at a2
    exact HasType.app a2 hγ
  have hty2 : env.HasType Γ ((((body.inst f 3).inst e 2).inst g 1).inst γ 0) (.sort .zero) :=
    HasType.instN .zero hb3 hγ
  exact Thm.iffI hty1 hty2
    (Thm.introH hty1 fun hh => by obtain ⟨t, ht⟩ := hh; exact ⟨t, .defeqDF h4.weak ht⟩)
    (Thm.introH hty2 fun hh => by obtain ⟨t, ht⟩ := hh; exact ⟨t, .defeqDF h4.symm.weak ht⟩)

private theorem tyOKStep_inst_red {encA : Nat} {h e g γ : VExpr} :
    (((((let e0 := VExpr.bvar 2
        let g0 := VExpr.bvar 1
        let γ0 := VExpr.bvar 0
        let x := div 7 e0
        let r := mod 7 e0
        let rc := fun a b c => VExpr.app (.app (.app (.bvar 3) a) b) c
        let kD := sub (flevelT (fst x) γ0) (lit 1)
        let g' := S (pair (fst x) g0)
        let γ' := S (pair kD γ0)
        disp7P r
          (zero =ₒ zero) (zero =ₒ zero) (zero =ₒ zero)
          (rc (fst x) g0 γ0 ∧ₒ rc (snd x) g0 γ0)
          (rc (fst x) g0 γ0 ∧ₒ rc (snd x) g' γ')
          (rc (fst x) g0 γ0 ∧ₒ rc (snd x) g' γ' ∧ₒ
            (flevelT (snd x) γ' =ₒ lit 1 →ₒ
              BDeriv natT (fCtxT encA g' γ') (erT encA (snd x) γ') (erT encA (snd x) γ') (lit 1)))
          (rc (snd (snd x)) g0 γ0)).inst h 3).inst e 2).inst g 1).inst γ 0) =
    (let x := div 7 e
     let r := mod 7 e
     let rc := fun a b c => VExpr.app (.app (.app h a) b) c
     let kD := sub (flevelT (fst x) γ) (lit 1)
     let g' := S (pair (fst x) g)
     let γ' := S (pair kD γ)
     disp7P r
       (zero =ₒ zero) (zero =ₒ zero) (zero =ₒ zero)
       (rc (fst x) g γ ∧ₒ rc (snd x) g γ)
       (rc (fst x) g γ ∧ₒ rc (snd x) g' γ')
       (rc (fst x) g γ ∧ₒ rc (snd x) g' γ' ∧ₒ
         (flevelT (snd x) γ' =ₒ lit 1 →ₒ
           BDeriv natT (fCtxT encA g' γ') (erT encA (snd x) γ') (erT encA (snd x) γ') (lit 1)))
       (rc (snd (snd x)) g γ)) := by
  have hi : (((h.liftN 3 0).inst e 2).inst g 1).inst γ 0 = h := by
    have h1 : (h.liftN 3 0).inst e 2 = h.liftN 2 0 :=
      inst_liftN_hi_eq_t h e 2 0 2 (Nat.zero_le _) (by omega)
    have h2 : (h.liftN 2 0).inst g 1 = h.liftN 1 0 :=
      inst_liftN_hi_eq_t h g 1 0 1 (Nat.zero_le _) (by omega)
    rw [h1, h2]; exact inst_lift h γ
  have he_i : ((e.liftN 2 0).inst g 1).inst γ 0 = e := by
    have h1 : (e.liftN 2 0).inst g 1 = e.liftN 1 0 :=
      inst_liftN_hi_eq_t e g 1 0 1 (Nat.zero_le _) (by omega)
    rw [h1]; exact inst_lift e γ
  simp only [disp7P_inst, EqN_inst, conj_inst, imp_inst, zero_inst, div, mod,
    flevelT_inst, sub_inst, lit_inst, S_inst_nr, app2_inst, fn_inst, BDeriv_inst, fCtxT_inst,
    erT_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true,
    ite_false, VExpr.liftN_zero, inst_lift, hi, he_i]

private theorem iff_conj {A1 A2 B1 B2 : VExpr}
    (hA1 : env.HasType Γ A1 (.sort .zero)) (hA2 : env.HasType Γ A2 (.sort .zero))
    (hB1 : env.HasType Γ B1 (.sort .zero)) (hB2 : env.HasType Γ B2 (.sort .zero))
    (h1 : Thm env Γ (A1 ↔ₒ A2)) (h2 : Thm env Γ (B1 ↔ₒ B2)) :
    Thm env Γ ((A1 ∧ₒ B1) ↔ₒ (A2 ∧ₒ B2)) := by
  refine Thm.iffI (conjTy hA1 hB1) (conjTy hA2 hB2) (Thm.introH (conjTy hA1 hB1) fun h => ?_) (Thm.introH (conjTy hA2 hB2) fun h => ?_)
  · have h1w := h1.weak (A := A1 ∧ₒ B1); have h2w := h2.weak (A := A1 ∧ₒ B1)
    onorm_c at h1w h2w h ⊢
    exact Thm.conjI (weakTy hA2) (weakTy hB2)
      ((Thm.iffE1 (weakTy hA1) (weakTy hA2) h1w).mp (Thm.conjE1 (weakTy hA1) (weakTy hB1) h))
      ((Thm.iffE1 (weakTy hB1) (weakTy hB2) h2w).mp (Thm.conjE2 (weakTy hA1) (weakTy hB1) h))
  · have h1w := h1.weak (A := A2 ∧ₒ B2); have h2w := h2.weak (A := A2 ∧ₒ B2)
    onorm_c at h1w h2w h ⊢
    exact Thm.conjI (weakTy hA1) (weakTy hB1)
      ((Thm.iffE2 (weakTy hA1) (weakTy hA2) h1w).mp (Thm.conjE1 (weakTy hA2) (weakTy hB2) h))
      ((Thm.iffE2 (weakTy hB1) (weakTy hB2) h2w).mp (Thm.conjE2 (weakTy hA2) (weakTy hB2) h))

private theorem iff_imp_of_cond {C A B : VExpr}
    (hC : env.HasType Γ C (.sort .zero)) (hA : env.HasType Γ A (.sort .zero)) (hB : env.HasType Γ B (.sort .zero))
    (h : Thm env Γ (C →ₒ (A ↔ₒ B))) :
    Thm env Γ ((C →ₒ A) ↔ₒ (C →ₒ B)) := by
  refine Thm.iffI (impTy hC hA) (impTy hC hB)
    (Thm.introH (impTy hC hA) fun f => by
      onorm_c; exact Thm.introH (weakTy hC) fun hc => by
        have hw := (h.weak (A := C →ₒ A)).weak (A := C.lift)
        have f1 := f.weak (A := C.lift)
        onorm_c at hw f1 hc
        exact (Thm.iffE1 (weakTy (weakTy hA)) (weakTy (weakTy hB)) (hw.mp hc)).mp (f1.mp hc))
    (Thm.introH (impTy hC hB) fun f => by
      onorm_c; exact Thm.introH (weakTy hC) fun hc => by
        have hw := (h.weak (A := C →ₒ B)).weak (A := C.lift)
        have f1 := f.weak (A := C.lift)
        onorm_c at hw f1 hc
        exact (Thm.iffE2 (weakTy (weakTy hA)) (weakTy (weakTy hB)) (hw.mp hc)).mp (f1.mp hc))

theorem TyOKT_unfold {encA : Nat} {e g γ : VExpr} (he : Tm env Γ e) (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (TyOKT encA e g γ ↔ₒ
      let x := div 7 e
      let r := mod 7 e
      let kD := sub (flevelT (fst x) γ) (lit 1)
      let g' := S (pair (fst x) g)
      let γ' := S (pair kD γ)
      disp7P r
        (zero =ₒ zero) (zero =ₒ zero) (zero =ₒ zero)
        (TyOKT encA (fst x) g γ ∧ₒ TyOKT encA (snd x) g γ)
        (TyOKT encA (fst x) g γ ∧ₒ TyOKT encA (snd x) g' γ')
        (TyOKT encA (fst x) g γ ∧ₒ TyOKT encA (snd x) g' γ' ∧ₒ
          (flevelT (snd x) γ' =ₒ lit 1 →ₒ
            BDeriv natT (fCtxT encA g' γ') (erT encA (snd x) γ') (erT encA (snd x) γ') (lit 1)))
        (TyOKT encA (snd (snd x)) g γ)) := by
  have hext : ∀ {Δ : List VExpr} {f1 f2 e g γ : VExpr},
      env.HasType Δ f1 rel3Ty → env.HasType Δ f2 rel3Ty → Tm env Δ e → Tm env Δ g → Tm env Δ γ →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ g', ∀ₒ γ',
        .app (.app (.app f1.lift.lift.lift e') g') γ' ↔ₒ .app (.app (.app f2.lift.lift.lift e') g') γ') →
      Thm env Δ (.app (.app (.app (.app (tyOKStep encA) f1) e) g) γ ↔ₒ
        .app (.app (.app (.app (tyOKStep encA) f2) e) g) γ) := by
    intro Δ f1 f2 e g γ hf1 hf2 he hg hγ hag
    have b1 := beta_srecProp (tyOKStep_body_ty (encA := encA)) hf1 he hg hγ; rw [tyOKStep_inst_red] at b1
    have b2 := beta_srecProp (tyOKStep_body_ty (encA := encA)) hf2 he hg hγ; rw [tyOKStep_inst_red] at b2
    have hty_rec : ∀ {Δ' : List VExpr} {f a b c : VExpr}, env.HasType Δ' f rel3Ty → Tm env Δ' a → Tm env Δ' b → Tm env Δ' c →
        env.HasType Δ' (.app (.app (.app f a) b) c) (.sort .zero) := fun hf ha hb hc => by
      have t1 := HasType.app hf ha; rw [inert_rel2Ty.inst] at t1
      have t2 := HasType.app t1 hb; simp only [VExpr.inst, nat_inst] at t2
      exact HasType.app t2 hc
    have hmid : Thm env Δ (
        disp7P (mod 7 e) (zero =ₒ zero) (zero =ₒ zero) (zero =ₒ zero)
          (.app (.app (.app f1 (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app f1 (snd (div 7 e))) g) γ)
          (.app (.app (.app f1 (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app f1 (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
          (.app (.app (.app f1 (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app f1 (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) ∧ₒ
            (flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) =ₒ lit 1 →ₒ
              BDeriv natT (fCtxT encA (S (pair (fst (div 7 e)) g)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
                (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
                (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (lit 1)))
          (.app (.app (.app f1 (snd (snd (div 7 e)))) g) γ) ↔ₒ
        disp7P (mod 7 e) (zero =ₒ zero) (zero =ₒ zero) (zero =ₒ zero)
          (.app (.app (.app f2 (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app f2 (snd (div 7 e))) g) γ)
          (.app (.app (.app f2 (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app f2 (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
          (.app (.app (.app f2 (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app f2 (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) ∧ₒ
            (flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) =ₒ lit 1 →ₒ
              BDeriv natT (fCtxT encA (S (pair (fst (div 7 e)) g)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
                (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
                (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (lit 1)))
          (.app (.app (.app f2 (snd (snd (div 7 e)))) g) γ)) := by
      have useAg : ∀ {Δ1 : List VExpr} {f1' f2' e' a b c : VExpr},
          env.HasType Δ1 f1' rel3Ty → env.HasType Δ1 f2' rel3Ty → Tm env Δ1 e' →
          Tm env Δ1 a → Tm env Δ1 b → Tm env Δ1 c →
          Thm env Δ1 (∀ₒ e0, e0 <ₒ e'.lift →ₒ ∀ₒ g0, ∀ₒ γ0,
            .app (.app (.app f1'.lift.lift.lift e0) g0) γ0 ↔ₒ .app (.app (.app f2'.lift.lift.lift e0) g0) γ0) →
          Thm env Δ1 (a <ₒ e') →
          Thm env Δ1 (.app (.app (.app f1' a) b) c ↔ₒ .app (.app (.app f2' a) b) c) :=
        fun _ _ _ ha hb hc hagg hlt => by
          have s1 := Thm.allE hagg ha
          simp only [VExpr_lift_nr, obj_simp, inst_lift_succ, liftN_lift_succ, inst_lift] at s1
          have s2 := Thm.allE (s1.mp hlt) hb
          simp only [VExpr_lift_nr, obj_simp, inst_lift_succ, liftN_lift_succ, inst_lift] at s2
          have s3 := Thm.allE s2 hc
          simp only [VExpr_lift_nr, obj_simp, inst_lift] at s3
          exact s3
      have branch : ∀ (t : Nat) (ht : 1 ≤ t) (ht7 : t < 7) {P1 P2 : VExpr},
          env.HasType Δ P1 (.sort .zero) → env.HasType Δ P2 (.sort .zero) →
          (∀ (htag : Thm env ((mod 7 e =ₒ lit t) :: Δ) (mod 7 e.lift =ₒ lit t)),
            Thm env ((mod 7 e =ₒ lit t) :: Δ) (P1.lift ↔ₒ P2.lift)) →
          Thm env Δ ((mod 7 e =ₒ lit t →ₒ P1) ↔ₒ (mod 7 e =ₒ lit t →ₒ P2)) := by
        intro t _ _ P1 P2 hP1 hP2 f
        refine iff_imp_of_cond (by otype) hP1 hP2 (Thm.introH (by otype) fun htag => ?_)
        have htag' : Thm env ((mod 7 e =ₒ lit t) :: Δ) (mod 7 e.lift =ₒ lit t) := by
          have _h := htag; onorm_c at _h; exact _h
        exact (f htag').cast (by simp only [VExpr_lift_nr, obj_simp])
      have refl_imp : ∀ {t : Nat}, Thm env Δ ((mod 7 e =ₒ lit t →ₒ zero =ₒ zero) ↔ₒ (mod 7 e =ₒ lit t →ₒ zero =ₒ zero)) :=
        fun {t} => Thm.iffI (by otype) (by otype) (Thm.introH (by otype) fun h => h) (Thm.introH (by otype) fun h => h)
      have hp3_1 : env.HasType Δ (mod 7 e =ₒ lit 3 →ₒ (.app (.app (.app f1 (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app f1 (snd (div 7 e))) g) γ)) (.sort .zero) :=
        impTy (by otype) (conjTy (hty_rec hf1 (by otype) hg hγ) (hty_rec hf1 (by otype) hg hγ))
      have hp3_2 : env.HasType Δ (mod 7 e =ₒ lit 3 →ₒ (.app (.app (.app f2 (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app f2 (snd (div 7 e))) g) γ)) (.sort .zero) :=
        impTy (by otype) (conjTy (hty_rec hf2 (by otype) hg hγ) (hty_rec hf2 (by otype) hg hγ))
      have hp4_1 : env.HasType Δ (mod 7 e =ₒ lit 4 →ₒ (.app (.app (.app f1 (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app f1 (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))) (.sort .zero) :=
        impTy (by otype) (conjTy (hty_rec hf1 (by otype) hg hγ) (hty_rec hf1 (by otype) (by otype) (by otype)))
      have hp4_2 : env.HasType Δ (mod 7 e =ₒ lit 4 →ₒ (.app (.app (.app f2 (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app f2 (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))) (.sort .zero) :=
        impTy (by otype) (conjTy (hty_rec hf2 (by otype) hg hγ) (hty_rec hf2 (by otype) (by otype) (by otype)))
      have hp5_1 : env.HasType Δ (mod 7 e =ₒ lit 5 →ₒ (.app (.app (.app f1 (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app f1 (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) ∧ₒ (flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) =ₒ lit 1 →ₒ BDeriv natT (fCtxT encA (S (pair (fst (div 7 e)) g)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (lit 1)))) (.sort .zero) :=
        impTy (by otype) (conjTy (hty_rec hf1 (by otype) hg hγ) (conjTy (hty_rec hf1 (by otype) (by otype) (by otype)) (impTy (by otype) (BDerivTy (by otype) (by otype) (by otype) (by otype)))))
      have hp5_2 : env.HasType Δ (mod 7 e =ₒ lit 5 →ₒ (.app (.app (.app f2 (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app f2 (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) ∧ₒ (flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) =ₒ lit 1 →ₒ BDeriv natT (fCtxT encA (S (pair (fst (div 7 e)) g)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (lit 1)))) (.sort .zero) :=
        impTy (by otype) (conjTy (hty_rec hf2 (by otype) hg hγ) (conjTy (hty_rec hf2 (by otype) (by otype) (by otype)) (impTy (by otype) (BDerivTy (by otype) (by otype) (by otype) (by otype)))))
      have hp6_1 : env.HasType Δ (mod 7 e =ₒ lit 6 →ₒ .app (.app (.app f1 (snd (snd (div 7 e)))) g) γ) (.sort .zero) :=
        impTy (by otype) (hty_rec hf1 (by otype) hg hγ)
      have hp6_2 : env.HasType Δ (mod 7 e =ₒ lit 6 →ₒ .app (.app (.app f2 (snd (snd (div 7 e)))) g) γ) (.sort .zero) :=
        impTy (by otype) (hty_rec hf2 (by otype) hg hγ)
      unfold disp7P
      refine iff_conj (by otype) (by otype)
          (conjTy (by otype) (conjTy (by otype) (conjTy hp3_1 (conjTy hp4_1 (conjTy hp5_1 hp6_1)))))
          (conjTy (by otype) (conjTy (by otype) (conjTy hp3_2 (conjTy hp4_2 (conjTy hp5_2 hp6_2))))) refl_imp
        (iff_conj (by otype) (by otype)
          (conjTy (by otype) (conjTy hp3_1 (conjTy hp4_1 (conjTy hp5_1 hp6_1))))
          (conjTy (by otype) (conjTy hp3_2 (conjTy hp4_2 (conjTy hp5_2 hp6_2)))) refl_imp
        (iff_conj (by otype) (by otype)
          (conjTy hp3_1 (conjTy hp4_1 (conjTy hp5_1 hp6_1)))
          (conjTy hp3_2 (conjTy hp4_2 (conjTy hp5_2 hp6_2))) refl_imp
        (iff_conj hp3_1 hp3_2
          (conjTy hp4_1 (conjTy hp5_1 hp6_1))
          (conjTy hp4_2 (conjTy hp5_2 hp6_2)) ?_
        (iff_conj hp4_1 hp4_2 (conjTy hp5_1 hp6_1) (conjTy hp5_2 hp6_2) ?_
        (iff_conj hp5_1 hp5_2 hp6_1 hp6_2 ?_ ?_)))))
      · refine branch 3 (by decide) (by decide) (conjTy (hty_rec hf1 (by otype) hg hγ) (hty_rec hf1 (by otype) hg hγ))
          (conjTy (hty_rec hf2 (by otype) hg hγ) (hty_rec hf2 (by otype) hg hγ)) fun htag => ?_
        have hf1w : env.HasType ((mod 7 e =ₒ lit 3) :: Δ) f1.lift rel3Ty := by simpa only [inert_rel3Ty.liftN, VExpr.lift] using hf1.weak (B := mod 7 e =ₒ lit 3)
        have hf2w : env.HasType ((mod 7 e =ₒ lit 3) :: Δ) f2.lift rel3Ty := by simpa only [inert_rel3Ty.liftN, VExpr.lift] using hf2.weak (B := mod 7 e =ₒ lit 3)
        have hagw := hag.weak (A := mod 7 e =ₒ lit 3); simp only [VExpr_lift_nr, obj_simp] at hagw
        have hlt_x := tag7_sub_lt (by decide) (by decide) (weakNat he) htag
        simp only [VExpr_lift_nr, obj_simp]
        exact iff_conj (hty_rec hf1w (by otype) (weakNat hg) (weakNat hγ)) (hty_rec hf2w (by otype) (weakNat hg) (weakNat hγ))
          (hty_rec hf1w (by otype) (weakNat hg) (weakNat hγ)) (hty_rec hf2w (by otype) (weakNat hg) (weakNat hγ))
          (useAg hf1w hf2w (weakNat he) (by otype) (weakNat hg) (weakNat hγ) hagw (lt_of_le_of_lt (by otype) (by otype) (weakNat he) (Obj.fst_le (by otype)) hlt_x))
          (useAg hf1w hf2w (weakNat he) (by otype) (weakNat hg) (weakNat hγ) hagw (lt_of_le_of_lt (by otype) (by otype) (weakNat he) (Obj.snd_le (by otype)) hlt_x))
      · refine branch 4 (by decide) (by decide) (conjTy (hty_rec hf1 (by otype) hg hγ) (hty_rec hf1 (by otype) (by otype) (by otype)))
          (conjTy (hty_rec hf2 (by otype) hg hγ) (hty_rec hf2 (by otype) (by otype) (by otype))) fun htag => ?_
        have hf1w : env.HasType ((mod 7 e =ₒ lit 4) :: Δ) f1.lift rel3Ty := by simpa only [inert_rel3Ty.liftN, VExpr.lift] using hf1.weak (B := mod 7 e =ₒ lit 4)
        have hf2w : env.HasType ((mod 7 e =ₒ lit 4) :: Δ) f2.lift rel3Ty := by simpa only [inert_rel3Ty.liftN, VExpr.lift] using hf2.weak (B := mod 7 e =ₒ lit 4)
        have hagw := hag.weak (A := mod 7 e =ₒ lit 4); simp only [VExpr_lift_nr, obj_simp] at hagw
        have hlt_x := tag7_sub_lt (by decide) (by decide) (weakNat he) htag
        simp only [VExpr_lift_nr, obj_simp]
        exact iff_conj (hty_rec hf1w (by otype) (weakNat hg) (weakNat hγ)) (hty_rec hf2w (by otype) (weakNat hg) (weakNat hγ))
          (hty_rec hf1w (by otype) (by otype) (by otype)) (hty_rec hf2w (by otype) (by otype) (by otype))
          (useAg hf1w hf2w (weakNat he) (by otype) (weakNat hg) (weakNat hγ) hagw (lt_of_le_of_lt (by otype) (by otype) (weakNat he) (Obj.fst_le (by otype)) hlt_x))
          (useAg hf1w hf2w (weakNat he) (by otype) (by otype) (by otype) hagw (lt_of_le_of_lt (by otype) (by otype) (weakNat he) (Obj.snd_le (by otype)) hlt_x))
      · refine branch 5 (by decide) (by decide)
          (conjTy (hty_rec hf1 (by otype) hg hγ) (conjTy (hty_rec hf1 (by otype) (by otype) (by otype)) (impTy (by otype) (BDerivTy (by otype) (by otype) (by otype) (by otype)))))
          (conjTy (hty_rec hf2 (by otype) hg hγ) (conjTy (hty_rec hf2 (by otype) (by otype) (by otype)) (impTy (by otype) (BDerivTy (by otype) (by otype) (by otype) (by otype))))) fun htag => ?_
        have hf1w : env.HasType ((mod 7 e =ₒ lit 5) :: Δ) f1.lift rel3Ty := by simpa only [inert_rel3Ty.liftN, VExpr.lift] using hf1.weak (B := mod 7 e =ₒ lit 5)
        have hf2w : env.HasType ((mod 7 e =ₒ lit 5) :: Δ) f2.lift rel3Ty := by simpa only [inert_rel3Ty.liftN, VExpr.lift] using hf2.weak (B := mod 7 e =ₒ lit 5)
        have hagw := hag.weak (A := mod 7 e =ₒ lit 5); simp only [VExpr_lift_nr, obj_simp] at hagw
        have hlt_x := tag7_sub_lt (by decide) (by decide) (weakNat he) htag
        simp only [VExpr_lift_nr, obj_simp]
        exact iff_conj (hty_rec hf1w (by otype) (weakNat hg) (weakNat hγ)) (hty_rec hf2w (by otype) (weakNat hg) (weakNat hγ))
          (conjTy (hty_rec hf1w (by otype) (by otype) (by otype)) (by otype)) (conjTy (hty_rec hf2w (by otype) (by otype) (by otype)) (by otype))
          (useAg hf1w hf2w (weakNat he) (by otype) (weakNat hg) (weakNat hγ) hagw (lt_of_le_of_lt (by otype) (by otype) (weakNat he) (Obj.fst_le (by otype)) hlt_x))
          (iff_conj (hty_rec hf1w (by otype) (by otype) (by otype)) (hty_rec hf2w (by otype) (by otype) (by otype)) (by otype) (by otype)
            (useAg hf1w hf2w (weakNat he) (by otype) (by otype) (by otype) hagw (lt_of_le_of_lt (by otype) (by otype) (weakNat he) (Obj.snd_le (by otype)) hlt_x))
            (Thm.iffI (by otype) (by otype) (Thm.introH (by otype) fun h => h) (Thm.introH (by otype) fun h => h)))
      · refine branch 6 (by decide) (by decide) (hty_rec hf1 (by otype) hg hγ) (hty_rec hf2 (by otype) hg hγ) fun htag => ?_
        have hf1w : env.HasType ((mod 7 e =ₒ lit 6) :: Δ) f1.lift rel3Ty := by simpa only [inert_rel3Ty.liftN, VExpr.lift] using hf1.weak (B := mod 7 e =ₒ lit 6)
        have hf2w : env.HasType ((mod 7 e =ₒ lit 6) :: Δ) f2.lift rel3Ty := by simpa only [inert_rel3Ty.liftN, VExpr.lift] using hf2.weak (B := mod 7 e =ₒ lit 6)
        have hagw := hag.weak (A := mod 7 e =ₒ lit 6); simp only [VExpr_lift_nr, obj_simp] at hagw
        have hlt_x := tag7_sub_lt (by decide) (by decide) (weakNat he) htag
        simp only [VExpr_lift_nr, obj_simp]
        exact useAg hf1w hf2w (weakNat he) (by otype) (weakNat hg) (weakNat hγ) hagw
          (lt_of_le_of_lt (by otype) (by otype) (weakNat he) (le_trans (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (Obj.snd_le (by otype))) hlt_x)
    have hty_b : ∀ {f : VExpr}, env.HasType Δ f rel3Ty →
        env.HasType Δ (.app (.app (.app (.app (tyOKStep encA) f) e) g) γ) (.sort .zero) := fun hf => by
      have t0 := HasType.app ((tyOKStep_ty encA).weak0 (Γ := Δ)) hf; rw [inert_rel3Ty.inst] at t0
      exact hty_rec t0 he hg hγ
    have hty_m : ∀ {f : VExpr}, env.HasType Δ f rel3Ty →
        env.HasType Δ (disp7P (mod 7 e) (zero =ₒ zero) (zero =ₒ zero) (zero =ₒ zero)
          (.app (.app (.app f (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app f (snd (div 7 e))) g) γ)
          (.app (.app (.app f (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app f (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
          (.app (.app (.app f (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app f (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) ∧ₒ
            (flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) =ₒ lit 1 →ₒ
              BDeriv natT (fCtxT encA (S (pair (fst (div 7 e)) g)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
                (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
                (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (lit 1)))
          (.app (.app (.app f (snd (snd (div 7 e)))) g) γ)) (.sort .zero) := fun hf =>
      disp7PTy (by otype) (by otype) (by otype) (by otype)
        (conjTy (hty_rec hf (by otype) hg hγ) (hty_rec hf (by otype) hg hγ))
        (conjTy (hty_rec hf (by otype) hg hγ) (hty_rec hf (by otype) (by otype) (by otype)))
        (conjTy (hty_rec hf (by otype) hg hγ) (conjTy (hty_rec hf (by otype) (by otype) (by otype)) (by otype)))
        (hty_rec hf (by otype) hg hγ)
    exact iff_trans (hty_b hf1) (hty_m hf1) (hty_b hf2) b1
      (iff_trans (hty_m hf1) (hty_m hf2) (hty_b hf2) hmid (iff_symm (hty_b hf2) (hty_m hf2) b2))
  have hu := srecProp_unfold (inert_tyOKStep encA) (tyOKStep_ty encA) hext he hg hγ
  have hb := beta_srecProp (tyOKStep_body_ty (encA := encA)) (srecPropLam_ty (tyOKStep_ty encA)) he hg hγ
  rw [tyOKStep_inst_red] at hb
  have hty_lam : ∀ {a b c : VExpr}, Tm env Γ a → Tm env Γ b → Tm env Γ c →
      env.HasType Γ (.app (.app (.app (srecPropLam (tyOKStep encA)) a) b) c) (.sort .zero) := fun ha hb' hc => by
    have t1 := HasType.app (srecPropLam_ty (tyOKStep_ty encA)) ha; rw [inert_rel2Ty.inst] at t1
    have t2 := HasType.app t1 hb'; simp only [VExpr.inst, nat_inst] at t2
    exact HasType.app t2 hc
  have hlam : ∀ {a b c : VExpr}, Tm env Γ a → Tm env Γ b → Tm env Γ c →
      Thm env Γ (.app (.app (.app (srecPropLam (tyOKStep encA)) a) b) c ↔ₒ TyOKT encA a b c) := fun {a b c} ha hb' hc => by
    have h1 := IsDefEq.beta (.lam Obj.natT (.lam Obj.natT (TyOKTTy (encA := encA) (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero)) (.bvar .zero)))) ha
    simp only [VExpr.inst, nat_inst, TyOKT_inst, instVar, Nat.lt_irrefl, Nat.lt_succ_self,
      Nat.zero_lt_succ, ite_true, ite_false] at h1
    have ha2 : Tm env (nat :: nat :: Γ) (a.liftN 2 0) := by
      simpa only [VExpr.lift, VExpr.liftN_liftN] using weakNat (B := nat) (weakNat (B := nat) ha)
    have h2 := (IsDefEq.appDF h1 hb').trans (IsDefEq.beta (.lam Obj.natT (TyOKTTy (encA := encA) ha2 (.bvar (.succ .zero)) (.bvar .zero))) hb')
    simp only [VExpr.inst, nat_inst, TyOKT_inst, instVar,
      inst_liftN_hi_eq_t a b 1 0 1 (Nat.zero_le _) (by omega),
      Nat.lt_irrefl, Nat.zero_lt_succ, ite_true, ite_false] at h2
    have h3 := (IsDefEq.appDF h2 hc).trans (IsDefEq.beta (TyOKTTy (encA := encA) (weakNat ha) (weakNat hb') (.bvar .zero)) hc)
    have hinst_a : (a.liftN 1 0).inst c 0 = a := inst_lift (e1 := a) (e2 := c)
    have hinst_b : (b.liftN (0 + 1) 0).inst c 0 = b := by simpa only [Nat.zero_add] using inst_lift (e1 := b) (e2 := c)
    simp only [VExpr.inst, TyOKT_inst, instVar, hinst_a, hinst_b, Nat.lt_irrefl, ite_true, ite_false, VExpr.liftN_zero] at h3
    have h3' : env.IsDefEq Γ (.app (.app (.app (srecPropLam (tyOKStep encA)) a) b) c) (TyOKT encA a b c) (.sort .zero) := h3
    exact Thm.iffI (hty_lam ha hb' hc) (TyOKTTy ha hb' hc)
      (Thm.introH (hty_lam ha hb' hc) fun hh => by obtain ⟨t, ht⟩ := hh; exact ⟨t, .defeqDF h3'.weak ht⟩)
      (Thm.introH (TyOKTTy ha hb' hc) fun hh => by obtain ⟨t, ht⟩ := hh; exact ⟨t, .defeqDF h3'.symm.weak ht⟩)
  have hconv : Thm env Γ (
      disp7P (mod 7 e) (zero =ₒ zero) (zero =ₒ zero) (zero =ₒ zero)
        (.app (.app (.app (srecPropLam (tyOKStep encA)) (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app (srecPropLam (tyOKStep encA)) (snd (div 7 e))) g) γ)
        (.app (.app (.app (srecPropLam (tyOKStep encA)) (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app (srecPropLam (tyOKStep encA)) (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
        (.app (.app (.app (srecPropLam (tyOKStep encA)) (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app (srecPropLam (tyOKStep encA)) (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) ∧ₒ
          (flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) =ₒ lit 1 →ₒ
            BDeriv natT (fCtxT encA (S (pair (fst (div 7 e)) g)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
              (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
              (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (lit 1)))
        (.app (.app (.app (srecPropLam (tyOKStep encA)) (snd (snd (div 7 e)))) g) γ) ↔ₒ
      disp7P (mod 7 e) (zero =ₒ zero) (zero =ₒ zero) (zero =ₒ zero)
        (TyOKT encA (fst (div 7 e)) g γ ∧ₒ TyOKT encA (snd (div 7 e)) g γ)
        (TyOKT encA (fst (div 7 e)) g γ ∧ₒ TyOKT encA (snd (div 7 e)) (S (pair (fst (div 7 e)) g)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
        (TyOKT encA (fst (div 7 e)) g γ ∧ₒ TyOKT encA (snd (div 7 e)) (S (pair (fst (div 7 e)) g)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) ∧ₒ
          (flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) =ₒ lit 1 →ₒ
            BDeriv natT (fCtxT encA (S (pair (fst (div 7 e)) g)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
              (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
              (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (lit 1)))
        (TyOKT encA (snd (snd (div 7 e))) g γ)) := by
    have rflI : ∀ {P : VExpr}, env.HasType Γ P (.sort .zero) → Thm env Γ (P ↔ₒ P) :=
      fun hP => Thm.iffI hP hP (Thm.introH hP fun h => h) (Thm.introH hP fun h => h)
    have l1 := hlam (by otype : Tm env Γ (fst (div 7 e))) hg hγ
    have l2 := hlam (by otype : Tm env Γ (snd (div 7 e))) hg hγ
    have l3 := hlam (by otype : Tm env Γ (snd (div 7 e))) (by otype : Tm env Γ (S (pair (fst (div 7 e)) g))) (by otype : Tm env Γ (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
    have l4 := hlam (by otype : Tm env Γ (snd (snd (div 7 e)))) hg hγ
    have liftI : ∀ {t : Nat} {P Q : VExpr}, env.HasType Γ P (.sort .zero) → env.HasType Γ Q (.sort .zero) →
        Thm env Γ (P ↔ₒ Q) → Thm env Γ ((mod 7 e =ₒ lit t →ₒ P) ↔ₒ (mod 7 e =ₒ lit t →ₒ Q)) :=
      fun hP hQ h => iff_imp_of_cond (by otype) hP hQ (Thm.introH (by otype) fun _ => h.weak (A := _))
    have hc3_l : env.HasType Γ (mod 7 e =ₒ lit 3 →ₒ (.app (.app (.app (srecPropLam (tyOKStep encA)) (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app (srecPropLam (tyOKStep encA)) (snd (div 7 e))) g) γ)) (.sort .zero) :=
      impTy (by otype) (conjTy (hty_lam (by otype) hg hγ) (hty_lam (by otype) hg hγ))
    have hc4_l : env.HasType Γ (mod 7 e =ₒ lit 4 →ₒ (.app (.app (.app (srecPropLam (tyOKStep encA)) (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app (srecPropLam (tyOKStep encA)) (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))) (.sort .zero) :=
      impTy (by otype) (conjTy (hty_lam (by otype) hg hγ) (hty_lam (by otype) (by otype) (by otype)))
    have hc5_l : env.HasType Γ (mod 7 e =ₒ lit 5 →ₒ (.app (.app (.app (srecPropLam (tyOKStep encA)) (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app (srecPropLam (tyOKStep encA)) (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) ∧ₒ (flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) =ₒ lit 1 →ₒ BDeriv natT (fCtxT encA (S (pair (fst (div 7 e)) g)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (lit 1)))) (.sort .zero) :=
      impTy (by otype) (conjTy (hty_lam (by otype) hg hγ) (conjTy (hty_lam (by otype) (by otype) (by otype)) (by otype)))
    have hc6_l : env.HasType Γ (mod 7 e =ₒ lit 6 →ₒ .app (.app (.app (srecPropLam (tyOKStep encA)) (snd (snd (div 7 e)))) g) γ) (.sort .zero) :=
      impTy (by otype) (hty_lam (by otype) hg hγ)
    unfold disp7P
    exact iff_conj (by otype) (by otype)
        (conjTy (by otype) (conjTy (by otype) (conjTy hc3_l (conjTy hc4_l (conjTy hc5_l hc6_l))))) (by otype) (rflI (by otype))
      (iff_conj (by otype) (by otype)
        (conjTy (by otype) (conjTy hc3_l (conjTy hc4_l (conjTy hc5_l hc6_l)))) (by otype) (rflI (by otype))
      (iff_conj (by otype) (by otype)
        (conjTy hc3_l (conjTy hc4_l (conjTy hc5_l hc6_l))) (by otype) (rflI (by otype))
      (iff_conj hc3_l (by otype) (conjTy hc4_l (conjTy hc5_l hc6_l)) (by otype)
        (liftI (conjTy (hty_lam (by otype) hg hγ) (hty_lam (by otype) hg hγ)) (by otype)
          (iff_conj (hty_lam (by otype) hg hγ) (by otype) (hty_lam (by otype) hg hγ) (by otype) l1 l2))
      (iff_conj hc4_l (by otype) (conjTy hc5_l hc6_l) (by otype)
        (liftI (conjTy (hty_lam (by otype) hg hγ) (hty_lam (by otype) (by otype) (by otype))) (by otype)
          (iff_conj (hty_lam (by otype) hg hγ) (by otype) (hty_lam (by otype) (by otype) (by otype)) (by otype) l1 l3))
      (iff_conj hc5_l (by otype) hc6_l (by otype)
        (liftI (conjTy (hty_lam (by otype) hg hγ) (conjTy (hty_lam (by otype) (by otype) (by otype)) (by otype))) (by otype)
          (iff_conj (hty_lam (by otype) hg hγ) (by otype) (conjTy (hty_lam (by otype) (by otype) (by otype)) (by otype)) (by otype) l1
            (iff_conj (hty_lam (by otype) (by otype) (by otype)) (by otype) (by otype) (by otype) l3 (rflI (by otype)))))
        (liftI (hty_lam (by otype) hg hγ) (by otype) l4))))))
  have hty_step_app : env.HasType Γ (.app (.app (.app (.app (tyOKStep encA) (srecPropLam (tyOKStep encA))) e) g) γ) (.sort .zero) := by
    have t0 := HasType.app ((tyOKStep_ty (env := env) encA).weak0 (Γ := Γ)) (srecPropLam_ty (tyOKStep_ty (env := env) encA)); rw [inert_rel3Ty.inst] at t0
    have t1 := HasType.app t0 he; rw [inert_rel2Ty.inst] at t1
    have t2 := HasType.app t1 hg; simp only [VExpr.inst, nat_inst] at t2
    exact HasType.app t2 hγ
  have hty_lhs_conv : env.HasType Γ (disp7P (mod 7 e) (zero =ₒ zero) (zero =ₒ zero) (zero =ₒ zero)
      (.app (.app (.app (srecPropLam (tyOKStep encA)) (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app (srecPropLam (tyOKStep encA)) (snd (div 7 e))) g) γ)
      (.app (.app (.app (srecPropLam (tyOKStep encA)) (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app (srecPropLam (tyOKStep encA)) (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
      (.app (.app (.app (srecPropLam (tyOKStep encA)) (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app (srecPropLam (tyOKStep encA)) (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) ∧ₒ
        (flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) =ₒ lit 1 →ₒ
          BDeriv natT (fCtxT encA (S (pair (fst (div 7 e)) g)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
            (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
            (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (lit 1)))
      (.app (.app (.app (srecPropLam (tyOKStep encA)) (snd (snd (div 7 e)))) g) γ)) (.sort .zero) :=
    disp7PTy (by otype) (by otype) (by otype) (by otype)
      (conjTy (hty_lam (by otype) hg hγ) (hty_lam (by otype) hg hγ))
      (conjTy (hty_lam (by otype) hg hγ) (hty_lam (by otype) (by otype) (by otype)))
      (conjTy (hty_lam (by otype) hg hγ) (conjTy (hty_lam (by otype) (by otype) (by otype)) (by otype)))
      (hty_lam (by otype) hg hγ)
  have hty_rhs : env.HasType Γ (disp7P (mod 7 e) (zero =ₒ zero) (zero =ₒ zero) (zero =ₒ zero)
      (TyOKT encA (fst (div 7 e)) g γ ∧ₒ TyOKT encA (snd (div 7 e)) g γ)
      (TyOKT encA (fst (div 7 e)) g γ ∧ₒ TyOKT encA (snd (div 7 e)) (S (pair (fst (div 7 e)) g)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
      (TyOKT encA (fst (div 7 e)) g γ ∧ₒ TyOKT encA (snd (div 7 e)) (S (pair (fst (div 7 e)) g)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) ∧ₒ
        (flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) =ₒ lit 1 →ₒ
          BDeriv natT (fCtxT encA (S (pair (fst (div 7 e)) g)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
            (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
            (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (lit 1)))
      (TyOKT encA (snd (snd (div 7 e))) g γ)) (.sort .zero) :=
    disp7PTy (by otype) (by otype) (by otype) (by otype)
      (conjTy (TyOKTTy (by otype) hg hγ) (TyOKTTy (by otype) hg hγ))
      (conjTy (TyOKTTy (by otype) hg hγ) (TyOKTTy (by otype) (by otype) (by otype)))
      (conjTy (TyOKTTy (by otype) hg hγ) (conjTy (TyOKTTy (by otype) (by otype) (by otype)) (by otype)))
      (TyOKTTy (by otype) hg hγ)
  have hb' : Thm env Γ (.app (.app (.app (.app (tyOKStep encA) (srecPropLam (tyOKStep encA))) e) g) γ ↔ₒ
      disp7P (mod 7 e) (zero =ₒ zero) (zero =ₒ zero) (zero =ₒ zero)
        (.app (.app (.app (srecPropLam (tyOKStep encA)) (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app (srecPropLam (tyOKStep encA)) (snd (div 7 e))) g) γ)
        (.app (.app (.app (srecPropLam (tyOKStep encA)) (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app (srecPropLam (tyOKStep encA)) (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
        (.app (.app (.app (srecPropLam (tyOKStep encA)) (fst (div 7 e))) g) γ ∧ₒ .app (.app (.app (srecPropLam (tyOKStep encA)) (snd (div 7 e))) (S (pair (fst (div 7 e)) g))) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) ∧ₒ
          (flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) =ₒ lit 1 →ₒ
            BDeriv natT (fCtxT encA (S (pair (fst (div 7 e)) g)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
              (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
              (erT encA (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) (lit 1)))
        (.app (.app (.app (srecPropLam (tyOKStep encA)) (snd (snd (div 7 e)))) g) γ)) := hb
  exact iff_trans (TyOKTTy he hg hγ) hty_step_app hty_rhs hu
    (iff_trans hty_step_app hty_lhs_conv hty_rhs hb' hconv)

theorem TyOKT_bvar {encA : Nat} {i g γ : VExpr} (hi : Tm env Γ i) (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (TyOKT encA (tagT 7 0 i) g γ) := by
  have hu := TyOKT_unfold (encA := encA) (by otype : Tm env Γ (tagT 7 0 i)) hg hγ
  have h1 : Thm env Γ (TyOKT encA (tagT 7 0 i) g γ ↔ₒ (zero =ₒ zero)) :=
    iff_trans (by otype) (by otype) (by otype) hu
      (disp7P_iff_of_eq (t := 0) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by decide)
        (mod_tag (by decide) hi (litTy 0) (lit_lt (by decide))))
  exact (Thm.iffE2 (by otype) (by otype) h1).mp (Thm.refl Obj.zeroTy)

theorem TyOKT_bvar_mul {encA : Nat} {i g γ : VExpr} (hi : Tm env Γ i) (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (TyOKT encA (mul (lit 7) i) g γ) := by
  have h := TyOKT_bvar (encA := encA) hi hg hγ
  simp only [tagT, lit_zero] at h
  orw_ [add_zero (by otype : Tm env Γ (mul (lit 7) i))] at h; exact h

theorem TyOKT_sort {encA : Nat} {l g γ : VExpr} (hl : Tm env Γ l) (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (TyOKT encA (tagT 7 1 l) g γ) := by
  have hu := TyOKT_unfold (encA := encA) (by otype : Tm env Γ (tagT 7 1 l)) hg hγ
  have h1 : Thm env Γ (TyOKT encA (tagT 7 1 l) g γ ↔ₒ (zero =ₒ zero)) :=
    iff_trans (by otype) (by otype) (by otype) hu
      (disp7P_iff_of_eq (t := 1) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by decide)
        (mod_tag (by decide) hl (litTy 1) (lit_lt (by decide))))
  exact (Thm.iffE2 (by otype) (by otype) h1).mp (Thm.refl Obj.zeroTy)

theorem TyOKT_const_raw {encA : Nat} {p g γ : VExpr} (hp : Tm env Γ p) (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (TyOKT encA (tagT 7 2 p) g γ) := by
  have hu := TyOKT_unfold (encA := encA) (by otype : Tm env Γ (tagT 7 2 p)) hg hγ
  have h1 : Thm env Γ (TyOKT encA (tagT 7 2 p) g γ ↔ₒ (zero =ₒ zero)) :=
    iff_trans (by otype) (by otype) (by otype) hu
      (disp7P_iff_of_eq (t := 2) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by decide)
        (mod_tag (by decide) hp (litTy 2) (lit_lt (by decide))))
  exact (Thm.iffE2 (by otype) (by otype) h1).mp (Thm.refl Obj.zeroTy)

theorem TyOKT_app_iff {encA : Nat} {f a g γ : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (TyOKT encA (tagT 7 3 (pair f a)) g γ ↔ₒ (TyOKT encA f g γ ∧ₒ TyOKT encA a g γ)) := by
  have hu := TyOKT_unfold (encA := encA) (by otype : Tm env Γ (tagT 7 3 (pair f a))) hg hγ
  have h1 : Thm env Γ (TyOKT encA (tagT 7 3 (pair f a)) g γ ↔ₒ
      (TyOKT encA (fst (div 7 (tagT 7 3 (pair f a)))) g γ ∧ₒ TyOKT encA (snd (div 7 (tagT 7 3 (pair f a)))) g γ)) :=
    iff_trans (by otype) (by otype) (by otype) hu
      (disp7P_iff_of_eq (t := 3) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by decide)
        (mod_tag (by decide) (by otype) (litTy 3) (lit_lt (by decide))))
  orw_ [div_tag (by decide) (by otype) (litTy 3) (lit_lt (by decide)), fst_pair hf ha, snd_pair hf ha] at h1
  exact h1

theorem TyOKT_lam_iff {encA : Nat} {D b g γ : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (TyOKT encA (tagT 7 4 (pair D b)) g γ ↔ₒ
      (TyOKT encA D g γ ∧ₒ TyOKT encA b (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ)))) := by
  have hu := TyOKT_unfold (encA := encA) (by otype : Tm env Γ (tagT 7 4 (pair D b))) hg hγ
  have h1 : Thm env Γ (TyOKT encA (tagT 7 4 (pair D b)) g γ ↔ₒ
      (TyOKT encA (fst (div 7 (tagT 7 4 (pair D b)))) g γ ∧ₒ
        TyOKT encA (snd (div 7 (tagT 7 4 (pair D b))))
          (S (pair (fst (div 7 (tagT 7 4 (pair D b)))) g))
          (S (pair (sub (flevelT (fst (div 7 (tagT 7 4 (pair D b)))) γ) (lit 1)) γ)))) :=
    iff_trans (by otype) (by otype) (by otype) hu
      (disp7P_iff_of_eq (t := 4) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by decide)
        (mod_tag (by decide) (by otype) (litTy 4) (lit_lt (by decide))))
  orw_ [div_tag (by decide) (by otype) (litTy 4) (lit_lt (by decide)), fst_pair hD hb, snd_pair hD hb] at h1
  exact h1

theorem TyOKT_forallE_iff {encA : Nat} {D B g γ : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (TyOKT encA (tagT 7 5 (pair D B)) g γ ↔ₒ
      let γ' := S (pair (sub (flevelT D γ) (lit 1)) γ)
      (TyOKT encA D g γ ∧ₒ TyOKT encA B (S (pair D g)) γ' ∧ₒ
        (flevelT B γ' =ₒ lit 1 →ₒ BDeriv natT (fCtxT encA (S (pair D g)) γ') (erT encA B γ') (erT encA B γ') (lit 1)))) := by
  have hu := TyOKT_unfold (encA := encA) (by otype : Tm env Γ (tagT 7 5 (pair D B))) hg hγ
  have h1 : Thm env Γ (TyOKT encA (tagT 7 5 (pair D B)) g γ ↔ₒ
      let x := div 7 (tagT 7 5 (pair D B))
      let g' := S (pair (fst x) g)
      let γ' := S (pair (sub (flevelT (fst x) γ) (lit 1)) γ)
      (TyOKT encA (fst x) g γ ∧ₒ TyOKT encA (snd x) g' γ' ∧ₒ
        (flevelT (snd x) γ' =ₒ lit 1 →ₒ BDeriv natT (fCtxT encA g' γ') (erT encA (snd x) γ') (erT encA (snd x) γ') (lit 1)))) :=
    iff_trans (by otype) (by otype) (by otype) hu
      (disp7P_iff_of_eq (t := 5) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by decide)
        (mod_tag (by decide) (by otype) (litTy 5) (lit_lt (by decide))))
  dsimp only at h1 ⊢
  orw_ [div_tag (by decide) (by otype) (litTy 5) (lit_lt (by decide)), fst_pair hD hB, snd_pair hD hB] at h1
  exact h1

theorem TyOKT_proj_iff {encA : Nat} {s i e g γ : VExpr}
    (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (TyOKT encA (tagT 7 6 (pair s (pair i e))) g γ ↔ₒ TyOKT encA e g γ) := by
  have hu := TyOKT_unfold (encA := encA) (by otype : Tm env Γ (tagT 7 6 (pair s (pair i e)))) hg hγ
  have h1 : Thm env Γ (TyOKT encA (tagT 7 6 (pair s (pair i e))) g γ ↔ₒ
      TyOKT encA (snd (snd (div 7 (tagT 7 6 (pair s (pair i e)))))) g γ) :=
    iff_trans (by otype) (by otype) (by otype) hu
      (disp7P_iff_of_eq (t := 6) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by decide)
        (mod_tag (by decide) (by otype) (litTy 6) (lit_lt (by decide))))
  orw_ [div_tag (by decide) (by otype) (litTy 6) (lit_lt (by decide)), snd_pair hs (by otype), snd_pair hi he] at h1
  exact h1

/-! ### `fCtxT` commutation with `insCtxT` and `delCtxT` -/

theorem fCtxT_insCtxT {A : VExpr} (hAc : A.ClosedN 0) :
    Thm env [] (∀ₒ j, ∀ₒ X, ∀ₒ kx, ∀ₒ g, ∀ₒ γ,
      lenListT g =ₒ lenListT γ →ₒ j ≤ₒ lenListT g →ₒ
      fCtxT (encExpr A) (insCtxT X g j) (insLvlT kx j γ) =ₒ
        insCtxT (ifzT kx (ElT (encExpr A) (erT (encExpr A) X (dropLvlT j γ))) (erT (encExpr A) X (dropLvlT j γ)))
          (fCtxT (encExpr A) g γ) j) := by
  refine Thm.ind (P := ∀ₒ X, ∀ₒ kx, ∀ₒ g, ∀ₒ γ,
      lenListT g =ₒ lenListT γ →ₒ (.bvar 4) ≤ₒ lenListT g →ₒ
      fCtxT (encExpr A) (insCtxT X g (.bvar 4)) (insLvlT kx (.bvar 4) γ) =ₒ
        insCtxT (ifzT kx (ElT (encExpr A) (erT (encExpr A) X (dropLvlT (.bvar 4) γ))) (erT (encExpr A) X (dropLvlT (.bvar 4) γ)))
          (fCtxT (encExpr A) g γ) (.bvar 4))
    (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _hlen; ointro_c _hle
    orw_ [insCtxT_zero, insLvlT_zero, fCtxT_cons, dropLvlT_zero, insCtxT_zero]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hlen; ointro_c hle
    refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
    · ointro_c hg0
      olift_c hle
      orw_ [hg0, lenListT_zero] at hle
      exact Thm.exfalso (not_lt_zero (by otype) hle) (by otype)
    · ointro_c; ointro_c hgS
      olift_c hlen; olift_c hle; olift_c ih
      refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
      · ointro_c hγ0
        olift_c hlen; olift_c hgS
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
        orw_ [hgp, hγ0, lenListT_cons, lenListT_zero] at hlen
        exact Thm.exfalso ((succ_ne_zero (by otype)).mp hlen) (by otype)
      · ointro_c; ointro_c hγS
        olift_c hlen; olift_c hle; olift_c hgS; olift_c ih
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
        have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
        orw_ [hgp, hγp, lenListT_cons, lenListT_cons] at hlen
        have hlen_t := (succ_inj (by otype) (by otype)).mp hlen
        orw_ [hgp, lenListT_cons] at hle
        have hle_t := le_of_succ_le_succ (by otype) (by otype) hle
        have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (snd (.bvar 3)))) (by otype : Tm env _ (snd (.bvar 1)))
        onorm_c at s
        have hprev := (s.mp hlen_t).mp hle_t
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hγS
        have her := (erT_lift1 (env := env) hAc).weak0 (Γ := Γc)
        have ser := Thm.allE (Thm.allE (Thm.allE (Thm.allE her (by otype : Tm env Γc (fst (.bvar 3)))) (by otype : Tm env Γc (.bvar 8))) (by otype : Tm env Γc (.bvar 11))) (by otype : Tm env Γc (snd (.bvar 1)))
        onorm_c at ser
        orw_ [hgp, hγp, insCtxT_cons_succ, insLvlT_succ_cons, fCtxT_cons, fCtxT_cons,
              insCtxT_cons_succ, dropLvlT_succ_cons, liftT_ifzT, liftT_ElT hAc, ser, hprev]

theorem fCtxT_delCtxT {A : VExpr} (hAc : A.ClosedN 0) :
    Thm env [] (∀ₒ j, ∀ₒ a, ∀ₒ ea, ∀ₒ g, ∀ₒ γ,
      lenListT g =ₒ lenListT γ →ₒ j <ₒ lenListT g →ₒ
      ((nthLvlT j γ =ₒ zero ∧ₒ flevelT a (tlL (dropLvlT j γ)) =ₒ zero) ∨ₒ
        (∃ₒ k', nthLvlT j γ =ₒ S k' ∧ₒ flevelT a (tlL (dropLvlT j γ)) =ₒ S k' ∧ₒ ea =ₒ erT (encExpr A) a (tlL (dropLvlT j γ)))) →ₒ
      fCtxT (encExpr A) (delCtxT a g j) (delLvlT j γ) =ₒ delCtxT ea (fCtxT (encExpr A) g γ) j) := by
  refine Thm.ind (P := ∀ₒ a, ∀ₒ ea, ∀ₒ g, ∀ₒ γ,
      lenListT g =ₒ lenListT γ →ₒ (.bvar 4) <ₒ lenListT g →ₒ
      ((nthLvlT (.bvar 4) γ =ₒ zero ∧ₒ flevelT a (tlL (dropLvlT (.bvar 4) γ)) =ₒ zero) ∨ₒ
        (∃ₒ k', nthLvlT (.bvar 5) γ =ₒ S k' ∧ₒ flevelT a (tlL (dropLvlT (.bvar 5) γ)) =ₒ S k' ∧ₒ ea =ₒ erT (encExpr A) a (tlL (dropLvlT (.bvar 5) γ)))) →ₒ
      fCtxT (encExpr A) (delCtxT a g (.bvar 4)) (delLvlT (.bvar 4) γ) =ₒ delCtxT ea (fCtxT (encExpr A) g γ) (.bvar 4))
    (by otype) ?_ ?_
  · -- j = 0
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hlen; ointro_c hlt; ointro_c _hea
    refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
    · ointro_c hg0
      olift_c hlt
      orw_ [hg0, lenListT_zero] at hlt
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hlt) (by otype)
    · ointro_c; ointro_c hgS
      olift_c hlen
      refine cases_zero_succ (by otype : Tm env _ (.bvar 5)) (by otype) ?_ ?_
      · ointro_c hγ0
        olift_c hlen; olift_c hgS
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
        orw_ [hgp, hγ0, lenListT_cons, lenListT_zero] at hlen
        exact Thm.exfalso ((succ_ne_zero (by otype)).mp hlen) (by otype)
      · ointro_c; ointro_c hγS
        olift_c hgS
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
        have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
        orw_ [hgp, hγp, delCtxT_cons_zero, delLvlT_zero_cons, fCtxT_cons, delCtxT_cons_zero]
  · -- j = S j'
    onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hlen; ointro_c hlt; ointro_c hea
    refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
    · ointro_c hg0
      olift_c hlt
      orw_ [hg0, lenListT_zero] at hlt
      exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)
    · ointro_c; ointro_c hgS
      olift_c hlen; olift_c hlt; olift_c hea; olift_c ih
      refine cases_zero_succ (by otype : Tm env _ (.bvar 5)) (by otype) ?_ ?_
      · ointro_c hγ0
        olift_c hlen; olift_c hgS
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
        orw_ [hgp, hγ0, lenListT_cons, lenListT_zero] at hlen
        exact Thm.exfalso ((succ_ne_zero (by otype)).mp hlen) (by otype)
      · ointro_c; ointro_c hγS
        olift_c hlen; olift_c hlt; olift_c hea; olift_c hgS; olift_c ih
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
        have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
        orw_ [hgp, hγp, lenListT_cons, lenListT_cons] at hlen
        have hlen_t := (succ_inj (by otype) (by otype)).mp hlen
        orw_ [hgp, lenListT_cons] at hlt
        have hlt_t := le_of_succ_le_succ (by otype) (by otype) hlt
        orw_ [hγp, nthLvlT_succ_cons, dropLvlT_succ_cons] at hea
        have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 10))) (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (snd (.bvar 3)))) (by otype : Tm env _ (snd (.bvar 1)))
        onorm_c at s
        have hprev := ((s.mp hlen_t).mp hlt_t).mp hea
        -- Show erT (instT T a j') (delLvlT j' γ') = instT (erT T γ') ea j' by cases on hea!
        let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) hγS
        have her_eq : Thm env Γ0 (erT (encExpr A) (instT (fst (.bvar 3)) (.bvar 10) (.bvar 12)) (delLvlT (.bvar 12) (snd (.bvar 1))) =ₒ
            instT (erT (encExpr A) (fst (.bvar 3)) (snd (.bvar 1))) (.bvar 9) (.bvar 12)) := by
          refine disjE_with (by otype) (by otype) (by otype) hea (fun hc => ?_) (fun hex => ?_)
          · onorm_c at hc ⊢
            have h1 := Thm.conjE1 (by otype) (by otype) hc
            have h2 := Thm.conjE2 (by otype) (by otype) hc
            let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h1
            have hcomm := (erT_inst_comm (env := env) hAc).weak0 (Γ := Γc)
            have sc := Thm.allE (Thm.allE (Thm.allE (Thm.allE hcomm (by otype : Tm env Γc (fst (.bvar 4)))) (by otype : Tm env Γc (.bvar 11))) (by otype : Tm env Γc (.bvar 13))) (by otype : Tm env Γc (snd (.bvar 2)))
            onorm_c at sc
            have hir := (erT_inst_zero_irrel (env := env) hAc).weak0 (Γ := Γc)
            have sir := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE hir (by otype : Tm env Γc (fst (.bvar 4))))
              (by otype : Tm env Γc (erT (encExpr A) (.bvar 11) (tlL (dropLvlT (.bvar 13) (snd (.bvar 2)))))))
              (by otype : Tm env Γc (.bvar 10))) (by otype : Tm env Γc (.bvar 13))) (by otype : Tm env Γc (snd (.bvar 2)))
            onorm_c at sir
            orw_ [sc.mp (Thm.trans (by otype) Obj.zeroTy (by otype) h1 (Thm.symm (by otype) Obj.zeroTy h2)), sir.mp h1]
          · onorm_c at hex ⊢
            refine Thm.exE (by otype) hex (Thm.introH (by otype) fun hw => ?_)
            onorm_c at hw
            have h1 := Thm.conjE1 (by otype) (by otype) hw
            have h23 := Thm.conjE2 (by otype) (by otype) hw
            have h2 := Thm.conjE1 (by otype) (by otype) h23
            have h3 := Thm.conjE2 (by otype) (by otype) h23
            let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h1
            have hcomm := (erT_inst_comm (env := env) hAc).weak0 (Γ := Γc)
            have sc := Thm.allE (Thm.allE (Thm.allE (Thm.allE hcomm (by otype : Tm env Γc (fst (.bvar 6)))) (by otype : Tm env Γc (.bvar 13))) (by otype : Tm env Γc (.bvar 15))) (by otype : Tm env Γc (snd (.bvar 4)))
            onorm_c at sc
            orw_ [sc.mp (Thm.trans (by otype) (by otype) (by otype) h1 (Thm.symm (by otype) (by otype) h2)), ← h3]
        orw_ [hgp, hγp, delCtxT_cons_succ, delLvlT_succ_cons, fCtxT_cons, fCtxT_cons,
              delCtxT_cons_succ, instT_ifzT, instT_ElT hAc, her_eq, hprev]

/-! ### `TyOKT` weakening, context conversion, and substitution -/

theorem TyOKT_lift1 {A : VExpr} (hAc : A.ClosedN 0) :
    Thm env [] (∀ₒ e, ∀ₒ X, ∀ₒ kx, ∀ₒ j, ∀ₒ g, ∀ₒ γ,
      lenListT g =ₒ lenListT γ →ₒ j ≤ₒ lenListT g →ₒ TyOKT (encExpr A) e g γ →ₒ
      TyOKT (encExpr A) (liftT (lit 1) e j) (insCtxT X g j) (insLvlT kx j γ)) := by
  refine expr_ind (P := ∀ₒ X, ∀ₒ kx, ∀ₒ j, ∀ₒ g, ∀ₒ γ,
      lenListT g =ₒ lenListT γ →ₒ j ≤ₒ lenListT g →ₒ TyOKT (encExpr A) (.bvar 5) g γ →ₒ
      TyOKT (encExpr A) (liftT (lit 1) (.bvar 5) j) (insCtxT X g j) (insLvlT kx j γ))
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- bvar
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _hlen; ointro_c _hle; ointro_c _hok
    refine disjE_with (by otype) (by otype) (by otype)
      (lt_or_ge (by otype : Tm env _ (.bvar 8)) (by otype : Tm env _ (.bvar 5))) (fun hlt => ?_) (fun hle => ?_)
    · onorm_c at hlt ⊢
      orw_ [liftT_bvar_lt (h := hlt)]
      exact TyOKT_bvar_mul (by otype) (by otype) (by otype)
    · onorm_c at hle ⊢
      orw_ [liftT_bvar_ge (h := hle)]
      exact TyOKT_bvar_mul (by otype) (by otype) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _h1; ointro_c _h2; ointro_c _h3
    orw_ [liftT_sort]
    exact TyOKT_sort (by otype) (by otype) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _h1; ointro_c _h2; ointro_c _h3
    orw_ [liftT_const]
    exact TyOKT_const_raw (by otype) (by otype) (by otype)
  · -- app
    onorm_c; ointro_c; ointro_c; ointro_c ihf; ointro_c iha; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hlen; ointro_c hle; ointro_c hok
    olift_c ihf; olift_c iha; olift_c hlen; olift_c hle
    have hp := (Thm.iffE1 (by otype) (by otype) (TyOKT_app_iff (by otype) (by otype) (by otype) (by otype))).mp hok
    have hf := Thm.conjE1 (by otype) (by otype) hp; have ha := Thm.conjE2 (by otype) (by otype) hp
    have sf := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihf (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)); onorm_c at sf
    have sa := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE iha (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)); onorm_c at sa
    orw_ [liftT_app]
    exact (Thm.iffE2 (by otype) (by otype) (TyOKT_app_iff (by otype) (by otype) (by otype) (by otype))).mp
      (Thm.conjI (by otype) (by otype) (((sf.mp hlen).mp hle).mp hf) (((sa.mp hlen).mp hle).mp ha))
  · -- lam
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihb; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hlen; ointro_c hle; ointro_c hok
    olift_c ihD; olift_c ihb; olift_c hlen; olift_c hle
    have hp := (Thm.iffE1 (by otype) (by otype) (TyOKT_lam_iff (by otype) (by otype) (by otype) (by otype))).mp hok
    have hD := Thm.conjE1 (by otype) (by otype) hp; have hb := Thm.conjE2 (by otype) (by otype) hp
    have sD := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)); onorm_c at sD
    have sb := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihb (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (S (.bvar 5))))
      (by otype : Tm env _ (S (pair (.bvar 11) (.bvar 4))))) (by otype : Tm env _ (S (pair (sub (flevelT (.bvar 11) (.bvar 3)) (lit 1)) (.bvar 3)))); onorm_c at sb
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hok
    have hlen' : Thm env Γc (lenListT (S (pair (.bvar 11) (.bvar 4))) =ₒ lenListT (S (pair (sub (flevelT (.bvar 11) (.bvar 3)) (lit 1)) (.bvar 3)))) := by
      orw_ [lenListT_cons, lenListT_cons, hlen]
    have hle' : Thm env Γc (S (.bvar 5) ≤ₒ lenListT (S (pair (.bvar 11) (.bvar 4)))) := by
      orw_ [lenListT_cons]; exact succ_le_succ (by otype) (by otype) hle
    have hb' := ((sb.mp hlen').mp hle').mp hb
    have hflD := Thm.allE (Thm.allE (Thm.allE (Thm.allE ((flevelT_lift1 (env := env)).weak0 (Γ := Γc)) (by otype : Tm env Γc (.bvar 11))) (by otype : Tm env Γc (.bvar 6))) (by otype : Tm env Γc (.bvar 5))) (by otype : Tm env Γc (.bvar 3)); onorm_c at hflD
    orw_ [insCtxT_cons_succ, insLvlT_succ_cons, ← hflD] at hb'
    orw_ [liftT_lam]
    exact (Thm.iffE2 (by otype) (by otype) (TyOKT_lam_iff (by otype) (by otype) (by otype) (by otype))).mp
      (Thm.conjI (by otype) (by otype) (((sD.mp hlen).mp hle).mp hD) hb')
  · -- forallE
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hlen; ointro_c hle; ointro_c hok
    olift_c ihD; olift_c ihB; olift_c hlen; olift_c hle
    have hp := (Thm.iffE1 (by otype) (by otype) (TyOKT_forallE_iff (by otype) (by otype) (by otype) (by otype))).mp hok
    have hD := Thm.conjE1 (by otype) (by otype) hp
    have hB_and := Thm.conjE2 (by otype) (by otype) hp
    have hB := Thm.conjE1 (by otype) (by otype) hB_and
    have hBty := Thm.conjE2 (by otype) (by otype) hB_and
    have sD := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)); onorm_c at sD
    have sB := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihB (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (S (.bvar 5))))
      (by otype : Tm env _ (S (pair (.bvar 11) (.bvar 4))))) (by otype : Tm env _ (S (pair (sub (flevelT (.bvar 11) (.bvar 3)) (lit 1)) (.bvar 3)))); onorm_c at sB
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hok
    have hlen' : Thm env Γc (lenListT (S (pair (.bvar 11) (.bvar 4))) =ₒ lenListT (S (pair (sub (flevelT (.bvar 11) (.bvar 3)) (lit 1)) (.bvar 3)))) := by
      orw_ [lenListT_cons, lenListT_cons, hlen]
    have hle' : Thm env Γc (S (.bvar 5) ≤ₒ lenListT (S (pair (.bvar 11) (.bvar 4)))) := by
      orw_ [lenListT_cons]; exact succ_le_succ (by otype) (by otype) hle
    have hB' := ((sB.mp hlen').mp hle').mp hB
    have hflD := Thm.allE (Thm.allE (Thm.allE (Thm.allE ((flevelT_lift1 (env := env)).weak0 (Γ := Γc)) (by otype : Tm env Γc (.bvar 11))) (by otype : Tm env Γc (.bvar 6))) (by otype : Tm env Γc (.bvar 5))) (by otype : Tm env Γc (.bvar 3)); onorm_c at hflD
    orw_ [insCtxT_cons_succ, insLvlT_succ_cons, ← hflD] at hB'
    have hBty' : Thm env Γc (flevelT (liftT (lit 1) (.bvar 10) (S (.bvar 5)))
          (S (pair (sub (flevelT (liftT (lit 1) (.bvar 11) (.bvar 5)) (insLvlT (.bvar 6) (.bvar 5) (.bvar 3))) (lit 1)) (insLvlT (.bvar 6) (.bvar 5) (.bvar 3)))) =ₒ lit 1 →ₒ
        BDeriv natT
          (fCtxT (encExpr A) (S (pair (liftT (lit 1) (.bvar 11) (.bvar 5)) (insCtxT (.bvar 7) (.bvar 4) (.bvar 5))))
            (S (pair (sub (flevelT (liftT (lit 1) (.bvar 11) (.bvar 5)) (insLvlT (.bvar 6) (.bvar 5) (.bvar 3))) (lit 1)) (insLvlT (.bvar 6) (.bvar 5) (.bvar 3)))))
          (erT (encExpr A) (liftT (lit 1) (.bvar 10) (S (.bvar 5)))
            (S (pair (sub (flevelT (liftT (lit 1) (.bvar 11) (.bvar 5)) (insLvlT (.bvar 6) (.bvar 5) (.bvar 3))) (lit 1)) (insLvlT (.bvar 6) (.bvar 5) (.bvar 3)))))
          (erT (encExpr A) (liftT (lit 1) (.bvar 10) (S (.bvar 5)))
            (S (pair (sub (flevelT (liftT (lit 1) (.bvar 11) (.bvar 5)) (insLvlT (.bvar 6) (.bvar 5) (.bvar 3))) (lit 1)) (insLvlT (.bvar 6) (.bvar 5) (.bvar 3)))))
          (lit 1)) := by
      refine Thm.introH (by otype) fun hfl1 => ?_
      dsimp only [Γc] at hflD hlen' hle' ⊢
      olift_c hflD; olift_c hlen'; olift_c hle'; olift_c hBty
      let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hfl1
      have hflB := Thm.allE (Thm.allE (Thm.allE (Thm.allE ((flevelT_lift1 (env := env)).weak0 (Γ := Γc1)) (by otype : Tm env Γc1 (.bvar 11))) (by otype : Tm env Γc1 (.bvar 7))) (by otype : Tm env Γc1 (S (.bvar 6))))
        (by otype : Tm env Γc1 (S (pair (sub (flevelT (.bvar 12) (.bvar 4)) (lit 1)) (.bvar 4)))); onorm_c at hflB
      have hfl1' : Thm env Γc1 (flevelT (.bvar 11) (S (pair (sub (flevelT (.bvar 12) (.bvar 4)) (lit 1)) (.bvar 4))) =ₒ lit 1) := by
        have _h := hfl1; onorm_c at _h
        orw_ [hflD, ← insLvlT_succ_cons, hflB] at _h
        exact _h
      have hbd := hBty.mp hfl1'
      have hwk := bweak1
        (by otype : Tm env Γc1 (ifzT (.bvar 7) (ElT (encExpr A) (erT (encExpr A) (.bvar 8) (dropLvlT (S (.bvar 6)) (S (pair (sub (flevelT (.bvar 12) (.bvar 4)) (lit 1)) (.bvar 4))))))
          (erT (encExpr A) (.bvar 8) (dropLvlT (S (.bvar 6)) (S (pair (sub (flevelT (.bvar 12) (.bvar 4)) (lit 1)) (.bvar 4)))))))
        (STy (by otype : Tm env Γc1 (.bvar 6))) hbd
      have hfc := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ((fCtxT_insCtxT (env := env) hAc).weak0 (Γ := Γc1)) (by otype : Tm env Γc1 (S (.bvar 6)))) (by otype : Tm env Γc1 (.bvar 8))) (by otype : Tm env Γc1 (.bvar 7)))
        (by otype : Tm env Γc1 (S (pair (.bvar 12) (.bvar 5))))) (by otype : Tm env Γc1 (S (pair (sub (flevelT (.bvar 12) (.bvar 4)) (lit 1)) (.bvar 4)))); onorm_c at hfc
      have hfc' := (hfc.mp hlen').mp hle'
      orw_ [insCtxT_cons_succ, insLvlT_succ_cons] at hfc'
      have herB := Thm.allE (Thm.allE (Thm.allE (Thm.allE ((erT_lift1 (env := env) hAc).weak0 (Γ := Γc1)) (by otype : Tm env Γc1 (.bvar 11))) (by otype : Tm env Γc1 (.bvar 7))) (by otype : Tm env Γc1 (S (.bvar 6))))
        (by otype : Tm env Γc1 (S (pair (sub (flevelT (.bvar 12) (.bvar 4)) (lit 1)) (.bvar 4)))); onorm_c at herB
      orw_ [insLvlT_succ_cons] at herB
      have hl1 : Thm env Γc1 (liftT (lit 1) (lit 1) (S (.bvar 6)) =ₒ lit 1) := by
        have h1eq : Thm env Γc1 (tagT 7 1 zero =ₒ lit 1) := by
          simp only [tagT]; orw_ [mul_zero (litTy 7), zero_add (litTy 1)]
        have hs := liftT_sort (litTy 1) Obj.zeroTy (STy (by otype : Tm env Γc1 (.bvar 6)))
        orw_ [h1eq] at hs
        exact hs
      have hres := bcongr (osymm hfc') (osymm herB) (osymm herB) hl1 hwk
      orw_ [← hflD] at hres
      have _h := hres; simp only [VExpr_lift_nr, obj_simp] at _h ⊢; exact _h
    orw_ [liftT_forallE]
    exact (Thm.iffE2 (by otype) (by otype) (TyOKT_forallE_iff (by otype) (by otype) (by otype) (by otype))).mp
      (Thm.conjI (by otype) (by otype) (((sD.mp hlen).mp hle).mp hD) (Thm.conjI (by otype) (by otype) hB' hBty'))
  · -- proj
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ihe; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hlen; ointro_c hle; ointro_c hok
    olift_c ihe; olift_c hlen; olift_c hle
    have he := (Thm.iffE1 (by otype) (by otype) (TyOKT_proj_iff (by otype) (by otype) (by otype) (by otype) (by otype))).mp hok
    have se := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihe (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)); onorm_c at se
    orw_ [liftT_proj]
    exact (Thm.iffE2 (by otype) (by otype) (TyOKT_proj_iff (by otype) (by otype) (by otype) (by otype) (by otype))).mp
      (((se.mp hlen).mp hle).mp he)

theorem TyOKT_lift1_zero {A : VExpr} (hAc : A.ClosedN 0) {e X kx g γ : VExpr}
    (he : Tm env Γ e) (hX : Tm env Γ X) (hkx : Tm env Γ kx) (hg : Tm env Γ g) (hγ : Tm env Γ γ)
    (hlen : Thm env Γ (lenListT g =ₒ lenListT γ)) (hok : Thm env Γ (TyOKT (encExpr A) e g γ)) :
    Thm env Γ (TyOKT (encExpr A) (liftT (lit 1) e zero) (S (pair X g)) (S (pair kx γ))) := by
  have h := (TyOKT_lift1 (env := env) hAc).weak0 (Γ := Γ)
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE h he) hX) hkx) Obj.zeroTy) hg) hγ
  simp only [VExpr_lift_nr, obj_simp] at s
  have hres := ((s.mp hlen).mp (zero_le (by otype))).mp hok
  orw_ [insCtxT_zero hX hg, insLvlT_zero hkx hγ] at hres
  exact hres

/-- Context conversion for `TyOKT` at arbitrary depth `j` via `replaceCtxT`. -/
theorem TyOKT_ctx_conv {A : VExpr} (hAc : A.ClosedN 0) :
    Thm env [] (∀ₒ e, ∀ₒ X1, ∀ₒ X2, ∀ₒ u, ∀ₒ j, ∀ₒ g, ∀ₒ γ,
      lenListT g =ₒ lenListT γ →ₒ j <ₒ lenListT g →ₒ
      BDeriv natT (fCtxT (encExpr A) (dropLvlT (S j) g) (dropLvlT (S j) γ))
        (ifzT (nthLvlT j γ) (ElT (encExpr A) (erT (encExpr A) X1 (dropLvlT (S j) γ))) (erT (encExpr A) X1 (dropLvlT (S j) γ)))
        (ifzT (nthLvlT j γ) (ElT (encExpr A) (erT (encExpr A) X2 (dropLvlT (S j) γ))) (erT (encExpr A) X2 (dropLvlT (S j) γ)))
        (tagT 7 1 u) →ₒ
      TyOKT (encExpr A) e (replaceCtxT X1 g j) γ →ₒ
      TyOKT (encExpr A) e (replaceCtxT X2 g j) γ) := by
  refine expr_ind (P := ∀ₒ X1, ∀ₒ X2, ∀ₒ u, ∀ₒ j, ∀ₒ g, ∀ₒ γ,
      lenListT g =ₒ lenListT γ →ₒ j <ₒ lenListT g →ₒ
      BDeriv natT (fCtxT (encExpr A) (dropLvlT (S j) g) (dropLvlT (S j) γ))
        (ifzT (nthLvlT j γ) (ElT (encExpr A) (erT (encExpr A) X1 (dropLvlT (S j) γ))) (erT (encExpr A) X1 (dropLvlT (S j) γ)))
        (ifzT (nthLvlT j γ) (ElT (encExpr A) (erT (encExpr A) X2 (dropLvlT (S j) γ))) (erT (encExpr A) X2 (dropLvlT (S j) γ)))
        (tagT 7 1 u) →ₒ
      TyOKT (encExpr A) (.bvar 6) (replaceCtxT X1 g j) γ →ₒ
      TyOKT (encExpr A) (.bvar 6) (replaceCtxT X2 g j) γ)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _h1; ointro_c _h2; ointro_c _h3; ointro_c _h4
    exact TyOKT_bvar_mul (by otype) (by otype) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _h1; ointro_c _h2; ointro_c _h3; ointro_c _h4
    exact TyOKT_sort (by otype) (by otype) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _h1; ointro_c _h2; ointro_c _h3; ointro_c _h4
    exact TyOKT_const_raw (by otype) (by otype) (by otype)
  · -- app
    onorm_c; ointro_c; ointro_c; ointro_c ihf; ointro_c iha; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    ointro_c hlen; ointro_c hlt; ointro_c hXeq; ointro_c hok
    olift_c ihf; olift_c iha; olift_c hlen; olift_c hlt; olift_c hXeq
    have hp := (Thm.iffE1 (by otype) (by otype) (TyOKT_app_iff (by otype) (by otype) (by otype) (by otype))).mp hok
    have sf := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihf (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))
    have sa := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE iha (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))
    simp only [obj_simp] at sf sa
    exact (Thm.iffE2 (by otype) (by otype) (TyOKT_app_iff (by otype) (by otype) (by otype) (by otype))).mp
      (Thm.conjI (by otype) (by otype) ((((sf.mp hlen).mp hlt).mp hXeq).mp (Thm.conjE1 (by otype) (by otype) hp))
        ((((sa.mp hlen).mp hlt).mp hXeq).mp (Thm.conjE2 (by otype) (by otype) hp)))
  · -- lam: push D onto g and kD onto γ at depth S j
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihb; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    ointro_c hlen; ointro_c hlt; ointro_c hXeq; ointro_c hok
    olift_c ihD; olift_c ihb; olift_c hlen; olift_c hlt; olift_c hXeq
    have hp := (Thm.iffE1 (by otype) (by otype) (TyOKT_lam_iff (by otype) (by otype) (by otype) (by otype))).mp hok
    have hD := Thm.conjE1 (by otype) (by otype) hp; have hb := Thm.conjE2 (by otype) (by otype) hp
    have sD := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))
    have sb := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihb (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (S (.bvar 6))))
      (by otype : Tm env _ (S (pair (.bvar 13) (.bvar 5))))) (by otype : Tm env _ (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))))
    simp only [VExpr_lift_nr, obj_simp] at sD sb
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hok
    have hlen' : Thm env Γc (lenListT (S (pair (.bvar 13) (.bvar 5))) =ₒ lenListT (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4)))) := by
      orw_ [lenListT_cons, lenListT_cons, hlen]
    have hlt' : Thm env Γc (S (.bvar 6) <ₒ lenListT (S (pair (.bvar 13) (.bvar 5)))) := by
      orw_ [lenListT_cons]; exact succ_le_succ (by otype) (by otype) hlt
    have hXeq' : Thm env Γc (BDeriv natT
        (fCtxT (encExpr A) (dropLvlT (S (S (.bvar 6))) (S (pair (.bvar 13) (.bvar 5)))) (dropLvlT (S (S (.bvar 6))) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4)))))
        (ifzT (nthLvlT (S (.bvar 6)) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))))
          (ElT (encExpr A) (erT (encExpr A) (.bvar 9) (dropLvlT (S (S (.bvar 6))) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))))))
          (erT (encExpr A) (.bvar 9) (dropLvlT (S (S (.bvar 6))) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))))))
        (ifzT (nthLvlT (S (.bvar 6)) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))))
          (ElT (encExpr A) (erT (encExpr A) (.bvar 8) (dropLvlT (S (S (.bvar 6))) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))))))
          (erT (encExpr A) (.bvar 8) (dropLvlT (S (S (.bvar 6))) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))))))
        (tagT 7 1 (.bvar 7))) := by
      have hd1 : Thm env Γc (dropLvlT (S (S (.bvar 6))) (S (pair (.bvar 13) (.bvar 5))) =ₒ dropLvlT (S (.bvar 6)) (.bvar 5)) :=
        dropLvlT_succ_cons (by otype) (by otype) (by otype)
      have hd2 : Thm env Γc (dropLvlT (S (S (.bvar 6))) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))) =ₒ dropLvlT (S (.bvar 6)) (.bvar 4)) :=
        dropLvlT_succ_cons (by otype) (by otype) (by otype)
      have hn1 : Thm env Γc (nthLvlT (S (.bvar 6)) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))) =ₒ nthLvlT (.bvar 6) (.bvar 4)) :=
        nthLvlT_succ_cons (by otype) (by otype) (by otype)
      exact BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        (by orw_ [hd1, hd2]) (by orw_ [hn1, hd2]) (by orw_ [hn1, hd2]) (Thm.refl (by otype)) hXeq
    have hb1 : Thm env Γc (TyOKT (encExpr A) (.bvar 12) (replaceCtxT (.bvar 9) (S (pair (.bvar 13) (.bvar 5))) (S (.bvar 6)))
        (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4)))) := by
      orw_ [replaceCtxT_cons_succ]; exact hb
    have hb2 := (((sb.mp hlen').mp hlt').mp hXeq').mp hb1
    orw_ [replaceCtxT_cons_succ] at hb2
    exact (Thm.iffE2 (by otype) (by otype) (TyOKT_lam_iff (by otype) (by otype) (by otype) (by otype))).mp
      (Thm.conjI (by otype) (by otype) ((((sD.mp hlen).mp hlt).mp hXeq).mp hD) hb2)
  · -- forallE: push D onto g and kD onto γ at depth S j, plus BDeriv.ctx_conv_replace on third conjunct
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    ointro_c hlen; ointro_c hlt; ointro_c hXeq; ointro_c hok
    olift_c ihD; olift_c ihB; olift_c hlen; olift_c hlt; olift_c hXeq
    have hp := (Thm.iffE1 (by otype) (by otype) (TyOKT_forallE_iff (by otype) (by otype) (by otype) (by otype))).mp hok
    have hD := Thm.conjE1 (by otype) (by otype) hp
    have hB_and := Thm.conjE2 (by otype) (by otype) hp
    have hB := Thm.conjE1 (by otype) (by otype) hB_and
    have hBty := Thm.conjE2 (by otype) (by otype) hB_and
    have sD := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))
    have sB := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihB (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (S (.bvar 6))))
      (by otype : Tm env _ (S (pair (.bvar 13) (.bvar 5))))) (by otype : Tm env _ (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))))
    simp only [VExpr_lift_nr, obj_simp] at sD sB
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hok
    have hlen' : Thm env Γc (lenListT (S (pair (.bvar 13) (.bvar 5))) =ₒ lenListT (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4)))) := by
      orw_ [lenListT_cons, lenListT_cons, hlen]
    have hlt' : Thm env Γc (S (.bvar 6) <ₒ lenListT (S (pair (.bvar 13) (.bvar 5)))) := by
      orw_ [lenListT_cons]; exact succ_le_succ (by otype) (by otype) hlt
    have hXeq' : Thm env Γc (BDeriv natT
        (fCtxT (encExpr A) (dropLvlT (S (S (.bvar 6))) (S (pair (.bvar 13) (.bvar 5)))) (dropLvlT (S (S (.bvar 6))) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4)))))
        (ifzT (nthLvlT (S (.bvar 6)) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))))
          (ElT (encExpr A) (erT (encExpr A) (.bvar 9) (dropLvlT (S (S (.bvar 6))) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))))))
          (erT (encExpr A) (.bvar 9) (dropLvlT (S (S (.bvar 6))) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))))))
        (ifzT (nthLvlT (S (.bvar 6)) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))))
          (ElT (encExpr A) (erT (encExpr A) (.bvar 8) (dropLvlT (S (S (.bvar 6))) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))))))
          (erT (encExpr A) (.bvar 8) (dropLvlT (S (S (.bvar 6))) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))))))
        (tagT 7 1 (.bvar 7))) := by
      have hd1 : Thm env Γc (dropLvlT (S (S (.bvar 6))) (S (pair (.bvar 13) (.bvar 5))) =ₒ dropLvlT (S (.bvar 6)) (.bvar 5)) :=
        dropLvlT_succ_cons (by otype) (by otype) (by otype)
      have hd2 : Thm env Γc (dropLvlT (S (S (.bvar 6))) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))) =ₒ dropLvlT (S (.bvar 6)) (.bvar 4)) :=
        dropLvlT_succ_cons (by otype) (by otype) (by otype)
      have hn1 : Thm env Γc (nthLvlT (S (.bvar 6)) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))) =ₒ nthLvlT (.bvar 6) (.bvar 4)) :=
        nthLvlT_succ_cons (by otype) (by otype) (by otype)
      exact BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        (by orw_ [hd1, hd2]) (by orw_ [hn1, hd2]) (by orw_ [hn1, hd2]) (Thm.refl (by otype)) hXeq
    have hB1 : Thm env Γc (TyOKT (encExpr A) (.bvar 12) (replaceCtxT (.bvar 9) (S (pair (.bvar 13) (.bvar 5))) (S (.bvar 6)))
        (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4)))) := by
      orw_ [replaceCtxT_cons_succ]; exact hB
    have hB2 := (((sB.mp hlen').mp hlt').mp hXeq').mp hB1
    orw_ [replaceCtxT_cons_succ] at hB2
    have hBty2 : Thm env Γc (flevelT (.bvar 12) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))) =ₒ lit 1 →ₒ
        BDeriv natT (fCtxT (encExpr A) (S (pair (.bvar 13) (replaceCtxT (.bvar 8) (.bvar 5) (.bvar 6))))
            (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))))
          (erT (encExpr A) (.bvar 12) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4))))
          (erT (encExpr A) (.bvar 12) (S (pair (sub (flevelT (.bvar 13) (.bvar 4)) (lit 1)) (.bvar 4)))) (lit 1)) := by
      refine Thm.introH (by otype) fun hfl1 => ?_
      dsimp only [Γc] at hBty hlen' hlt' hXeq' ⊢
      olift_c hBty; olift_c hlen'; olift_c hlt'; olift_c hXeq'
      let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hfl1
      have hfl1' : Thm env Γc1 (flevelT (.bvar 13) (S (pair (sub (flevelT (.bvar 14) (.bvar 5)) (lit 1)) (.bvar 5))) =ₒ lit 1) := by
        have _h := hfl1; onorm_c at _h; exact _h
      have hbd := hBty.mp hfl1'
      let Γc := Γc1
      have hfr1 := (fCtxT_replaceCtxT (env := env) (encExpr A)).weak0 (Γ := Γc)
      have sfr1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE hfr1 (by otype : Tm env Γc (S (.bvar 7)))) (by otype : Tm env Γc (.bvar 10)))
        (by otype : Tm env Γc (S (pair (.bvar 14) (.bvar 6))))) (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 14) (.bvar 5)) (lit 1)) (.bvar 5))))
      simp only [VExpr_lift_nr, obj_simp] at sfr1
      have hfr1' := (sfr1.mp hlen').mp hlt'
      orw_ [replaceCtxT_cons_succ] at hfr1'
      have hfr2 := (fCtxT_replaceCtxT (env := env) (encExpr A)).weak0 (Γ := Γc)
      have sfr2 := Thm.allE (Thm.allE (Thm.allE (Thm.allE hfr2 (by otype : Tm env Γc (S (.bvar 7)))) (by otype : Tm env Γc (.bvar 9)))
        (by otype : Tm env Γc (S (pair (.bvar 14) (.bvar 6))))) (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 14) (.bvar 5)) (lit 1)) (.bvar 5))))
      simp only [VExpr_lift_nr, obj_simp] at sfr2
      have hfr2' := (sfr2.mp hlen').mp hlt'
      orw_ [replaceCtxT_cons_succ] at hfr2'
      have hbd1 := bcongr_ctx hfr1' hbd
      have hlenf := (lenListT_fCtxT (env := env) (encExpr A)).weak0 (Γ := Γc)
      have slenf := Thm.allE (Thm.allE hlenf (by otype : Tm env Γc (S (pair (.bvar 14) (.bvar 6)))))
        (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 14) (.bvar 5)) (lit 1)) (.bvar 5))))
      onorm_c at slenf
      have hltf : Thm env Γc (S (.bvar 7) <ₒ lenListT (fCtxT (encExpr A) (S (pair (.bvar 14) (.bvar 6))) (S (pair (sub (flevelT (.bvar 14) (.bvar 5)) (lit 1)) (.bvar 5))))) := by
        orw_ [slenf.mp hlen']; exact hlt'
      have hdropf := (dropLvlT_fCtxT (env := env) (encExpr A)).weak0 (Γ := Γc)
      have sdropf := Thm.allE (Thm.allE (Thm.allE hdropf (by otype : Tm env Γc (S (S (.bvar 7)))))
        (by otype : Tm env Γc (S (pair (.bvar 14) (.bvar 6))))) (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 14) (.bvar 5)) (lit 1)) (.bvar 5))))
      onorm_c at sdropf
      have hXeq_f := bcongr_ctx (osymm (sdropf.mp hlen')) hXeq'
      have hconv := BDeriv.ctx_conv_replace (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (litTy 1) hltf hXeq_f hbd1
      have hres := bcongr_ctx (osymm hfr2') hconv
      have _h := hres; simp only [VExpr_lift_nr, obj_simp] at _h ⊢; exact _h
    exact (Thm.iffE2 (by otype) (by otype) (TyOKT_forallE_iff (by otype) (by otype) (by otype) (by otype))).mp
      (Thm.conjI (by otype) (by otype) ((((sD.mp hlen).mp hlt).mp hXeq).mp hD) (Thm.conjI (by otype) (by otype) hB2 hBty2))
  · -- proj
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ihe; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    ointro_c hlen; ointro_c hlt; ointro_c hXeq; ointro_c hok
    olift_c ihe; olift_c hlen; olift_c hlt; olift_c hXeq
    have he := (Thm.iffE1 (by otype) (by otype) (TyOKT_proj_iff (by otype) (by otype) (by otype) (by otype) (by otype))).mp hok
    have se := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihe (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))
    simp only [VExpr_lift_nr, obj_simp] at se
    exact (Thm.iffE2 (by otype) (by otype) (TyOKT_proj_iff (by otype) (by otype) (by otype) (by otype) (by otype))).mp
      ((((se.mp hlen).mp hlt).mp hXeq).mp he)

theorem TyOKT_ctx_conv_zero {A : VExpr} (hAc : A.ClosedN 0) {e X1 X2 kx u g γ : VExpr}
    (he : Tm env Γ e) (hX1 : Tm env Γ X1) (hX2 : Tm env Γ X2) (hkx : Tm env Γ kx) (hu : Tm env Γ u)
    (hg : Tm env Γ g) (hγ : Tm env Γ γ)
    (hlen : Thm env Γ (lenListT g =ₒ lenListT γ))
    (hXeq : Thm env Γ (BDeriv natT (fCtxT (encExpr A) g γ)
      (ifzT kx (ElT (encExpr A) (erT (encExpr A) X1 γ)) (erT (encExpr A) X1 γ))
      (ifzT kx (ElT (encExpr A) (erT (encExpr A) X2 γ)) (erT (encExpr A) X2 γ))
      (tagT 7 1 u)))
    (hok : Thm env Γ (TyOKT (encExpr A) e (S (pair X1 g)) (S (pair kx γ)))) :
    Thm env Γ (TyOKT (encExpr A) e (S (pair X2 g)) (S (pair kx γ))) := by
  have h := (TyOKT_ctx_conv (env := env) hAc).weak0 (Γ := Γ)
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE h he) hX1) hX2) hu) Obj.zeroTy)
    (by otype : Tm env Γ (S (pair X1 g)))) (by otype : Tm env Γ (S (pair kx γ)))
  simp only [VExpr_lift_nr, obj_simp] at s
  have hlen' : Thm env Γ (lenListT (S (pair X1 g)) =ₒ lenListT (S (pair kx γ))) := by
    orw_ [lenListT_cons hX1 hg, lenListT_cons hkx hγ, hlen]
  have hlt' : Thm env Γ (zero <ₒ lenListT (S (pair X1 g))) := by
    orw_ [lenListT_cons hX1 hg]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
  have hd1 : Thm env Γ (dropLvlT (S zero) (S (pair X1 g)) =ₒ g) := by
    orw_ [dropLvlT_succ_cons Obj.zeroTy hX1 hg, dropLvlT_zero hg]
  have hd2 : Thm env Γ (dropLvlT (S zero) (S (pair kx γ)) =ₒ γ) := by
    orw_ [dropLvlT_succ_cons Obj.zeroTy hkx hγ, dropLvlT_zero hγ]
  have hn : Thm env Γ (nthLvlT zero (S (pair kx γ)) =ₒ kx) := nthLvlT_zero_cons hkx hγ
  have hXeq' : Thm env Γ (BDeriv natT (fCtxT (encExpr A) (dropLvlT (S zero) (S (pair X1 g))) (dropLvlT (S zero) (S (pair kx γ))))
      (ifzT (nthLvlT zero (S (pair kx γ))) (ElT (encExpr A) (erT (encExpr A) X1 (dropLvlT (S zero) (S (pair kx γ))))) (erT (encExpr A) X1 (dropLvlT (S zero) (S (pair kx γ)))))
      (ifzT (nthLvlT zero (S (pair kx γ))) (ElT (encExpr A) (erT (encExpr A) X2 (dropLvlT (S zero) (S (pair kx γ))))) (erT (encExpr A) X2 (dropLvlT (S zero) (S (pair kx γ)))))
      (tagT 7 1 u)) := by
    orw_ [hd1, hd2, hn]; exact hXeq
  have hok' : Thm env Γ (TyOKT (encExpr A) e (replaceCtxT X1 (S (pair X1 g)) zero) (S (pair kx γ))) := by
    orw_ [replaceCtxT_cons_zero hX1 hX1 hg]; exact hok
  have hres := (((s.mp hlen').mp hlt').mp hXeq').mp hok'
  orw_ [replaceCtxT_cons_zero hX2 hX1 hg] at hres
  exact hres

/-! ### `TyOKT_inst` and `FCtxWFT` -/

theorem dropLvlT_succ_eq_tlL :
    Thm env [] (∀ₒ j, ∀ₒ γ, dropLvlT (S j) γ =ₒ tlL (dropLvlT j γ)) := by
  refine Thm.ind (P := ∀ₒ γ, dropLvlT (S (.bvar 1)) γ =ₒ tlL (dropLvlT (.bvar 1) γ)) (by otype) ?_ ?_
  · onorm_c; ointro_c
    refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
    · ointro_c h0
      orw_ [h0, dropLvlT_succ_zero Obj.zeroTy, dropLvlT_zero Obj.zeroTy]
      unfold tlL; orw_ [zero_sub (litTy 1), le_zero (by otype) (Obj.snd_le Obj.zeroTy)]
    · ointro_c; ointro_c hS
      have hp := eq_succ_pair_of_eq_succ (by otype) (by otype) hS
      orw_ [hp, dropLvlT_succ_cons, dropLvlT_zero, dropLvlT_zero, tlL_cons]
  · onorm_c; ointro_c ih; ointro_c
    refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
    · ointro_c h0
      orw_ [h0, dropLvlT_succ_zero, dropLvlT_succ_zero]
      unfold tlL; orw_ [zero_sub (litTy 1), le_zero (by otype) (Obj.snd_le Obj.zeroTy)]
    · ointro_c; ointro_c hS
      olift_c ih
      have hp := eq_succ_pair_of_eq_succ (by otype) (by otype) hS
      have s := Thm.allE ih (by otype : Tm env _ (snd (.bvar 1))); onorm_c at s
      orw_ [hp, dropLvlT_succ_cons, dropLvlT_succ_cons, s]

private theorem lenListT_delCtxT :
    Thm env [] (∀ₒ k, ∀ₒ a, ∀ₒ g, k <ₒ lenListT g →ₒ lenListT (delCtxT a g k) =ₒ sub (lenListT g) (lit 1)) := by
  refine Thm.ind (P := ∀ₒ a, ∀ₒ g, (.bvar 2) <ₒ lenListT g →ₒ lenListT (delCtxT a g (.bvar 2)) =ₒ sub (lenListT g) (lit 1))
    (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c hlt
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hg0
      olift_c hlt
      orw_ [hg0, lenListT_zero] at hlt
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hlt) (by otype)
    · ointro_c; ointro_c hgS
      have hgp := eq_succ_pair_of_eq_succ (by otype : Tm env _ (.bvar 3)) (by otype) hgS
      orw_ [hgp, delCtxT_cons_zero, lenListT_cons, sub_succ_one]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c hlt
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hg0
      olift_c hlt
      orw_ [hg0, lenListT_zero] at hlt
      exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)
    · ointro_c; ointro_c hgS
      olift_c hlt; olift_c ih
      have hgp := eq_succ_pair_of_eq_succ (by otype : Tm env _ (.bvar 3)) (by otype) hgS
      orw_ [hgp, lenListT_cons] at hlt
      have hlt_t := le_of_succ_le_succ (by otype) (by otype) hlt
      have hpos : Thm env _ (zero <ₒ lenListT (snd (.bvar 1))) :=
        lt_of_le_of_lt Obj.zeroTy (by otype) (by otype) (zero_le (by otype)) hlt_t
      have s := Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (snd (.bvar 1))); onorm_c at s
      orw_ [hgp, delCtxT_cons_succ, lenListT_cons, lenListT_cons,
            s.mp hlt_t, succ_sub_one_of_pos (h := hpos), sub_succ_one]

private theorem lenListT_delLvlT :
    Thm env [] (∀ₒ k, ∀ₒ γ, k <ₒ lenListT γ →ₒ lenListT (delLvlT k γ) =ₒ sub (lenListT γ) (lit 1)) := by
  refine Thm.ind (P := ∀ₒ γ, (.bvar 1) <ₒ lenListT γ →ₒ lenListT (delLvlT (.bvar 1) γ) =ₒ sub (lenListT γ) (lit 1))
    (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c hlt
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hγ0
      olift_c hlt
      orw_ [hγ0, lenListT_zero] at hlt
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hlt) (by otype)
    · ointro_c; ointro_c hγS
      have hγp := eq_succ_pair_of_eq_succ (by otype : Tm env _ (.bvar 3)) (by otype) hγS
      orw_ [hγp, delLvlT_zero_cons, lenListT_cons, sub_succ_one]
  · onorm_c; ointro_c ih; ointro_c; ointro_c hlt
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hγ0
      olift_c hlt
      orw_ [hγ0, lenListT_zero] at hlt
      exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)
    · ointro_c; ointro_c hγS
      olift_c hlt; olift_c ih
      have hγp := eq_succ_pair_of_eq_succ (by otype : Tm env _ (.bvar 3)) (by otype) hγS
      orw_ [hγp, lenListT_cons] at hlt
      have hlt_t := le_of_succ_le_succ (by otype) (by otype) hlt
      have hpos : Thm env _ (zero <ₒ lenListT (snd (.bvar 1))) :=
        lt_of_le_of_lt Obj.zeroTy (by otype) (by otype) (zero_le (by otype)) hlt_t
      have s := Thm.allE ih (by otype : Tm env _ (snd (.bvar 1))); onorm_c at s
      orw_ [hγp, delLvlT_succ_cons, lenListT_cons, lenListT_cons,
            s.mp hlt_t, succ_sub_one_of_pos (h := hpos), sub_succ_one]

theorem TyOKT_lift_delCtxT {A : VExpr} (hAc : A.ClosedN 0) :
    Thm env [] (∀ₒ j, ∀ₒ a, ∀ₒ g, ∀ₒ γ,
      lenListT g =ₒ lenListT γ →ₒ j <ₒ lenListT g →ₒ
      TyOKT (encExpr A) a (dropLvlT (S j) g) (dropLvlT (S j) γ) →ₒ
      TyOKT (encExpr A) (liftT j a zero) (delCtxT a g j) (delLvlT j γ)) := by
  refine Thm.ind (P := ∀ₒ a, ∀ₒ g, ∀ₒ γ,
      lenListT g =ₒ lenListT γ →ₒ (.bvar 3) <ₒ lenListT g →ₒ
      TyOKT (encExpr A) a (dropLvlT (S (.bvar 3)) g) (dropLvlT (S (.bvar 3)) γ) →ₒ
      TyOKT (encExpr A) (liftT (.bvar 3) a zero) (delCtxT a g (.bvar 3)) (delLvlT (.bvar 3) γ))
    (by otype) ?_ ?_
  · -- j = 0
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c hlen; ointro_c hlt; ointro_c hok
    refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
    · ointro_c hg0
      olift_c hlt
      orw_ [hg0, lenListT_zero] at hlt
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hlt) (by otype)
    · ointro_c; ointro_c hgS
      olift_c hlen; olift_c hok
      refine cases_zero_succ (by otype : Tm env _ (.bvar 5)) (by otype) ?_ ?_
      · ointro_c hγ0
        olift_c hlen; olift_c hgS
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
        orw_ [hgp, hγ0, lenListT_cons, lenListT_zero] at hlen
        exact Thm.exfalso ((succ_ne_zero (by otype)).mp hlen) (by otype)
      · ointro_c; ointro_c hγS
        olift_c hok; olift_c hgS
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
        have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
        orw_ [hgp, hγp, dropLvlT_succ_cons, dropLvlT_zero, dropLvlT_succ_cons, dropLvlT_zero] at hok
        orw_ [hgp, hγp, liftT_zero_n, delCtxT_cons_zero, delLvlT_zero_cons]
        exact hok
  · -- j = S j'
    onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hlen; ointro_c hlt; ointro_c hok
    refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
    · ointro_c hg0
      olift_c hlt
      orw_ [hg0, lenListT_zero] at hlt
      exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)
    · ointro_c; ointro_c hgS
      refine cases_zero_succ (by otype : Tm env _ (.bvar 5)) (by otype) ?_ ?_
      · ointro_c hγ0
        olift_c hlen; olift_c hgS
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
        orw_ [hgp, hγ0, lenListT_cons, lenListT_zero] at hlen
        exact Thm.exfalso ((succ_ne_zero (by otype)).mp hlen) (by otype)
      · ointro_c; ointro_c hγS
        olift_c hlen; olift_c hlt; olift_c hok; olift_c hgS; olift_c ih
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
        have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
        orw_ [hgp, hγp, lenListT_cons, lenListT_cons] at hlen
        have hlen_t := (succ_inj (by otype) (by otype)).mp hlen
        orw_ [hgp, lenListT_cons] at hlt
        have hlt_t := le_of_succ_le_succ (by otype) (by otype) hlt
        orw_ [hgp, hγp, dropLvlT_succ_cons, dropLvlT_succ_cons] at hok
        have s := Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (snd (.bvar 3)))) (by otype : Tm env _ (snd (.bvar 1)))
        simp only [VExpr_lift_nr, obj_simp] at s
        have hprev := ((s.mp hlen_t).mp hlt_t).mp hok
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hγS
        have hlen_del : Thm env Γc (lenListT (delCtxT (.bvar 9) (snd (.bvar 3)) (.bvar 11)) =ₒ lenListT (delLvlT (.bvar 11) (snd (.bvar 1)))) := by
          have hd1 := (lenListT_delCtxT (env := env)).weak0 (Γ := Γc)
          have sd1 := Thm.allE (Thm.allE (Thm.allE hd1 (by otype : Tm env Γc (.bvar 11))) (by otype : Tm env Γc (.bvar 9))) (by otype : Tm env Γc (snd (.bvar 3))); onorm_c at sd1
          have hd2 := (lenListT_delLvlT (env := env)).weak0 (Γ := Γc)
          have sd2 := Thm.allE (Thm.allE hd2 (by otype : Tm env Γc (.bvar 11))) (by otype : Tm env Γc (snd (.bvar 1))); onorm_c at sd2
          have hlt_γ : Thm env Γc (.bvar 11 <ₒ lenListT (snd (.bvar 1))) := by orw_ [← hlen_t]; exact hlt_t
          orw_ [sd1.mp hlt_t, sd2.mp hlt_γ, hlen_t]
        have hw := TyOKT_lift1_zero hAc (by otype : Tm env Γc (liftT (.bvar 11) (.bvar 9) zero)) (by otype : Tm env Γc (instT (fst (.bvar 3)) (.bvar 9) (.bvar 11)))
          (by otype : Tm env Γc (fst (.bvar 1))) (by otype : Tm env Γc (delCtxT (.bvar 9) (snd (.bvar 3)) (.bvar 11))) (by otype : Tm env Γc (delLvlT (.bvar 11) (snd (.bvar 1)))) hlen_del hprev
        have habs := liftT_liftT_absorb (by otype : Tm env Γc (.bvar 11)) (by otype : Tm env Γc (.bvar 9)) Obj.zeroTy Obj.zeroTy
          (le_refl Obj.zeroTy) (by orw_ [zero_add (by otype : Tm env Γc (.bvar 11))]; exact zero_le (by otype))
        orw_ [hgp, hγp, delCtxT_cons_succ, delLvlT_succ_cons, ← habs]
        exact hw

/-- Helper: lift a substitution invariant across `S (pair D g)` at depth `S k`. -/
private theorem fCtx_inst1_liftInv {g D a k : VExpr}
    (hg : Tm env Γ g) (hD : Tm env Γ D) (ha : Tm env Γ a) (hk : Tm env Γ k)
    (hinv : Thm env Γ (∀ₒ B, lookT g.lift k.lift =ₒ S B →ₒ
      BDeriv natT (delCtxT a.lift g.lift k.lift) (liftT k.lift a.lift zero) (liftT k.lift a.lift zero)
        (instT B a.lift k.lift))) :
    Thm env Γ (∀ₒ B, lookT (S (pair D g)).lift (S k).lift =ₒ S B →ₒ
      BDeriv natT (delCtxT a.lift (S (pair D g)).lift (S k).lift) (liftT (S k).lift a.lift zero) (liftT (S k).lift a.lift zero)
        (instT B a.lift (S k).lift)) := by
  refine Thm.allI (Thm.introH (by otype) fun hlk => ?_)
  let hyp2 := lookT (S (pair D g)).lift (S k).lift =ₒ S (.bvar 0)
  let Δ2 := hyp2 :: nat :: Γ
  have wkT2 : ∀ {X : VExpr}, Tm env Γ X → Tm env Δ2 (X.liftN 2 0) := fun hX => by
    simpa only [Δ2, hyp2, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := hyp2) (weakNat (B := nat) hX)
  have hg2 := wkT2 hg; have hD2 := wkT2 hD; have ha2 := wkT2 ha; have hk2 := wkT2 hk
  have hlk' : Thm env Δ2 (lookT (S (pair (D.liftN 2 0) (g.liftN 2 0))) (S (k.liftN 2 0)) =ₒ S (.bvar 1)) := by
    have _h := hlk; simp only [Δ2, hyp2, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  refine cases_zero_succ (by otype : Tm env Δ2 (lookT (g.liftN 2 0) (k.liftN 2 0))) (by otype) ?_ ?_
  · ointro_c hz
    let Γ3 := (lookT (g.lift.lift) (k.lift.lift) =ₒ zero) :: Δ2
    have hlk3 : Thm env Γ3 (lookT (S (pair (D.liftN 3 0) (g.liftN 3 0))) (S (k.liftN 3 0)) =ₒ S (.bvar 2)) :=
      (hlk'.weak (A := _)).cast (by simp only [VExpr_lift_nr, obj_simp]; try simp only [VExpr.liftN_liftN, Nat.reduceAdd])
    have hz3 : Thm env Γ3 (lookT (g.liftN 3 0) (k.liftN 3 0) =ₒ zero) :=
      hz.cast (by simp only [VExpr_lift_nr, obj_simp]; try simp only [VExpr.liftN_liftN, Nat.reduceAdd])
    have hD3 : Tm env Γ3 (D.liftN 3 0) := by
      simpa only [Γ3, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := lookT (g.lift.lift) (k.lift.lift) =ₒ zero) hD2
    have hg3 : Tm env Γ3 (g.liftN 3 0) := by
      simpa only [Γ3, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := lookT (g.lift.lift) (k.lift.lift) =ₒ zero) hg2
    have hk3 : Tm env Γ3 (k.liftN 3 0) := by
      simpa only [Γ3, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := lookT (g.lift.lift) (k.lift.lift) =ₒ zero) hk2
    have hcz := lookT_cons_succ_zero hD3 hg3 hk3 hz3
    have hbot := (succ_ne_zero (by otype : Tm env Γ3 (.bvar 2))).mp
      (otrans (osymm hlk3) hcz)
    exact Thm.exfalso hbot (by otype)
  · ointro_c; ointro_c hs
    let hyp4 := lookT (g.liftN 3 0) (k.liftN 3 0) =ₒ S (.bvar 0)
    let Δ4 := hyp4 :: nat :: Δ2
    have wkT4 : ∀ {X : VExpr}, Tm env Δ2 X → Tm env Δ4 (X.liftN 2 0) := fun hX => by
      simpa only [Δ4, hyp4, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := hyp4) (weakNat (B := nat) hX)
    have hg4 : Tm env Δ4 (g.liftN 4 0) := by simpa only [VExpr.liftN_liftN] using wkT4 hg2
    have hD4 : Tm env Δ4 (D.liftN 4 0) := by simpa only [VExpr.liftN_liftN] using wkT4 hD2
    have ha4 : Tm env Δ4 (a.liftN 4 0) := by simpa only [VExpr.liftN_liftN] using wkT4 ha2
    have hk4 : Tm env Δ4 (k.liftN 4 0) := by simpa only [VExpr.liftN_liftN] using wkT4 hk2
    have hlk4 := (hlk'.weak (A := nat)).weak (A := hyp4)
    simp only [hyp4, VExpr_lift_nr, obj_simp] at hlk4; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hlk4
    have hs4 : Thm env Δ4 (lookT (g.liftN 4 0) (k.liftN 4 0) =ₒ S (.bvar 1)) := by
      have _h := hs; simp only [Δ4, hyp4, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
    have hcs := lookT_cons_succ_succ hD4 hg4 hk4 (by otype : Tm env Δ4 (.bvar 1)) hs4
    have hBeq := (succ_inj (by otype) (by otype)).mp (otrans (osymm hcs) hlk4)
    have hinv4 := (((hinv.weak (A := nat)).weak (A := hyp2)).weak (A := nat)).weak (A := hyp4)
    simp only [hyp4, hyp2, VExpr_lift_nr, obj_simp] at hinv4; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hinv4
    have hdb := Thm.allE hinv4 (by otype : Tm env Δ4 (.bvar 1))
    simp only [Δ4, obj_simp] at hdb; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hdb
    have hd := hdb.mp hs4
    have hstep : ∀ (g4 D4 a4 k4 : VExpr),
        Tm env Δ4 g4 → Tm env Δ4 D4 → Tm env Δ4 a4 → Tm env Δ4 k4 →
        Thm env Δ4 (liftT (lit 1) (.bvar 1) zero =ₒ .bvar 3) →
        Thm env Δ4 (BDeriv natT (delCtxT a4 g4 k4) (liftT k4 a4 zero) (liftT k4 a4 zero) (instT (.bvar 1) a4 k4)) →
        Thm env Δ4 (BDeriv natT (delCtxT a4 (S (pair D4 g4)) (S k4)) (liftT (S k4) a4 zero) (liftT (S k4) a4 zero) (instT (.bvar 3) a4 (S k4))) :=
      fun g4 D4 a4 k4 hg4 hD4 ha4 hk4 hBeq hd => by
        have hwk := bweak1 (by otype : Tm env Δ4 (instT D4 a4 k4)) Obj.zeroTy hd
        have hdel_eq : Thm env Δ4 (insCtxT (instT D4 a4 k4) (delCtxT a4 g4 k4) zero =ₒ
            delCtxT a4 (S (pair D4 g4)) (S k4)) := by
          orw_ [insCtxT_zero, delCtxT_cons_succ]
        have ha_eq : Thm env Δ4 (liftT (lit 1) (liftT k4 a4 zero) zero =ₒ liftT (S k4) a4 zero) :=
          liftT_liftT_absorb hk4 ha4 Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (by orw_ [zero_add hk4]; exact zero_le hk4)
        have hB_eq : Thm env Δ4 (liftT (lit 1) (instT (.bvar 1) a4 k4) zero =ₒ instT (.bvar 3) a4 (S k4)) := by
          have hlo := osymm (instT_liftT_lo (by otype : Tm env Δ4 (.bvar 1)) ha4 Obj.zeroTy hk4 (zero_le hk4))
          orw_ [← hBeq]; exact hlo
        exact bcongr hdel_eq ha_eq ha_eq hB_eq hwk
    have hres := hstep (g.liftN 4 0) (D.liftN 4 0) (a.liftN 4 0) (k.liftN 4 0) hg4 hD4 ha4 hk4 hBeq hd
    have _h := hres; simp only [Δ4, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h

/-- Substitution preservation for `TyOKT` at arbitrary depth `j`. -/
theorem TyOKT_subst {A : VExpr} (hAc : A.ClosedN 0) :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ ea, ∀ₒ j, ∀ₒ g, ∀ₒ γ,
      lenListT g =ₒ lenListT γ →ₒ j <ₒ lenListT g →ₒ
      ((nthLvlT j γ =ₒ zero ∧ₒ flevelT a (tlL (dropLvlT j γ)) =ₒ zero) ∨ₒ
        (∃ₒ k', nthLvlT j γ =ₒ S k' ∧ₒ flevelT a (tlL (dropLvlT j γ)) =ₒ S k' ∧ₒ ea =ₒ erT (encExpr A) a (tlL (dropLvlT j γ)))) →ₒ
      TyOKT (encExpr A) a (dropLvlT (S j) g) (dropLvlT (S j) γ) →ₒ
      (∀ₒ B, lookT (fCtxT (encExpr A) g γ) j =ₒ S B →ₒ
        BDeriv natT (delCtxT ea (fCtxT (encExpr A) g γ) j)
          (liftT j ea zero) (liftT j ea zero) (instT B ea j)) →ₒ
      TyOKT (encExpr A) e g γ →ₒ
      TyOKT (encExpr A) (instT e a j) (delCtxT a g j) (delLvlT j γ)) := by
  refine expr_ind (P := ∀ₒ a, ∀ₒ ea, ∀ₒ j, ∀ₒ g, ∀ₒ γ,
      lenListT g =ₒ lenListT γ →ₒ j <ₒ lenListT g →ₒ
      ((nthLvlT j γ =ₒ zero ∧ₒ flevelT a (tlL (dropLvlT j γ)) =ₒ zero) ∨ₒ
        (∃ₒ k', nthLvlT j γ =ₒ S k' ∧ₒ flevelT a (tlL (dropLvlT j γ)) =ₒ S k' ∧ₒ ea =ₒ erT (encExpr A) a (tlL (dropLvlT j γ)))) →ₒ
      TyOKT (encExpr A) a (dropLvlT (S j) g) (dropLvlT (S j) γ) →ₒ
      (∀ₒ B, lookT (fCtxT (encExpr A) g γ) j =ₒ S B →ₒ
        BDeriv natT (delCtxT ea (fCtxT (encExpr A) g γ) j)
          (liftT j ea zero) (liftT j ea zero) (instT B ea j)) →ₒ
      TyOKT (encExpr A) (.bvar 5) g γ →ₒ
      TyOKT (encExpr A) (instT (.bvar 5) a j) (delCtxT a g j) (delLvlT j γ))
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- bvar
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    ointro_c hlen; ointro_c hlt; ointro_c _hea; ointro_c haok; ointro_c _hsub; ointro_c _hok
    refine disjE_with (by otype) (by otype) (by otype)
      (trichotomy (by otype : Tm env _ (.bvar 11)) (by otype : Tm env _ (.bvar 8))) (fun h1 => ?_) (fun hdisj => ?_)
    · onorm_c at h1 ⊢
      orw_ [instT_bvar_lt (h := h1)]
      exact TyOKT_bvar_mul (by otype) (by otype) (by otype)
    · onorm_c at hdisj ⊢
      refine disjE_with (by otype) (by otype) (by otype) hdisj (fun heq => ?_) (fun hgt => ?_)
      · onorm_c at heq ⊢
        olift_c hlen; olift_c hlt; olift_c haok
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) heq
        have hld := (TyOKT_lift_delCtxT (env := env) hAc).weak0 (Γ := Γc)
        have sld := Thm.allE (Thm.allE (Thm.allE (Thm.allE hld (by otype : Tm env Γc (.bvar 10))) (by otype : Tm env Γc (.bvar 12)))
          (by otype : Tm env Γc (.bvar 9))) (by otype : Tm env Γc (.bvar 8))
        simp only [obj_simp] at sld
        orw_ [heq, instT_bvar_eq]
        exact ((sld.mp hlen).mp hlt).mp haok
      · onorm_c at hgt ⊢
        orw_ [instT_bvar_gt (h := hgt)]
        exact TyOKT_bvar_mul (by otype) (by otype) (by otype)
  · -- sort
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    ointro_c _h1; ointro_c _h2; ointro_c _h3; ointro_c _h4; ointro_c _h5; ointro_c _h6
    orw_ [instT_sort]
    exact TyOKT_sort (by otype) (by otype) (by otype)
  · -- const
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    ointro_c _h1; ointro_c _h2; ointro_c _h3; ointro_c _h4; ointro_c _h5; ointro_c _h6
    orw_ [instT_const]
    exact TyOKT_const_raw (by otype) (by otype) (by otype)
  · -- app
    onorm_c; ointro_c; ointro_c; ointro_c ihf; ointro_c iha; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    ointro_c hlen; ointro_c hlt; ointro_c hea; ointro_c haok; ointro_c hsub; ointro_c hok
    olift_c ihf; olift_c iha; olift_c hlen; olift_c hlt; olift_c hea; olift_c haok; olift_c hsub
    have hp := (Thm.iffE1 (by otype) (by otype) (TyOKT_app_iff (by otype) (by otype) (by otype) (by otype))).mp hok
    have sf := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihf (by otype : Tm env _ (.bvar 10))) (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))
    have sa := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE iha (by otype : Tm env _ (.bvar 10))) (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))
    simp only [obj_simp] at sf sa
    orw_ [instT_app]
    exact (Thm.iffE2 (by otype) (by otype) (TyOKT_app_iff (by otype) (by otype) (by otype) (by otype))).mp
      (Thm.conjI (by otype) (by otype)
        ((((((sf.mp hlen).mp hlt).mp hea).mp haok).mp hsub).mp (Thm.conjE1 (by otype) (by otype) hp))
        ((((((sa.mp hlen).mp hlt).mp hea).mp haok).mp hsub).mp (Thm.conjE2 (by otype) (by otype) hp)))
  · -- lam
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihb; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    ointro_c hlen; ointro_c hlt; ointro_c hea; ointro_c haok; ointro_c hsub; ointro_c hok
    olift_c ihD; olift_c ihb; olift_c hlen; olift_c hlt; olift_c hea; olift_c haok; olift_c hsub
    have hp := (Thm.iffE1 (by otype) (by otype) (TyOKT_lam_iff (by otype) (by otype) (by otype) (by otype))).mp hok
    have hD := Thm.conjE1 (by otype) (by otype) hp; have hb := Thm.conjE2 (by otype) (by otype) hp
    have sD := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env _ (.bvar 10))) (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))
    have sb := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihb (by otype : Tm env _ (.bvar 10))) (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (S (.bvar 8))))
      (by otype : Tm env _ (S (pair (.bvar 14) (.bvar 7))))) (by otype : Tm env _ (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))))
    simp only [obj_simp] at sD sb
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hok
    have hlen' : Thm env Γc (lenListT (S (pair (.bvar 14) (.bvar 7))) =ₒ lenListT (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6)))) := by
      orw_ [lenListT_cons, lenListT_cons, hlen]
    have hlt' : Thm env Γc (S (.bvar 8) <ₒ lenListT (S (pair (.bvar 14) (.bvar 7)))) := by
      orw_ [lenListT_cons]; exact succ_le_succ (by otype) (by otype) hlt
    have hea' : Thm env Γc ((nthLvlT (S (.bvar 8)) (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))) =ₒ zero ∧ₒ
        flevelT (.bvar 10) (tlL (dropLvlT (S (.bvar 8)) (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))))) =ₒ zero) ∨ₒ
      (∃ₒ k', nthLvlT (S (VExpr.bvar 8)).lift (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))).lift =ₒ S k' ∧ₒ
        flevelT (VExpr.bvar 10).lift (tlL (dropLvlT (S (VExpr.bvar 8)).lift (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))).lift)) =ₒ S k' ∧ₒ
        (VExpr.bvar 9).lift =ₒ erT (encExpr A) (VExpr.bvar 10).lift (tlL (dropLvlT (S (VExpr.bvar 8)).lift (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))).lift)))) := by
      have hn : Thm env Γc (nthLvlT (S (.bvar 8)) (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))) =ₒ nthLvlT (.bvar 8) (.bvar 6)) :=
        nthLvlT_succ_cons (by otype) (by otype) (by otype)
      have hd : Thm env Γc (dropLvlT (S (.bvar 8)) (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))) =ₒ dropLvlT (.bvar 8) (.bvar 6)) :=
        dropLvlT_succ_cons (by otype) (by otype) (by otype)
      orw_ [hn, hd]; exact hea
    have haok' : Thm env Γc (TyOKT (encExpr A) (.bvar 10) (dropLvlT (S (S (.bvar 8))) (S (pair (.bvar 14) (.bvar 7))))
        (dropLvlT (S (S (.bvar 8))) (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))))) := by
      orw_ [dropLvlT_succ_cons, dropLvlT_succ_cons]; exact haok
    have hsub' : Thm env Γc (∀ₒ B, lookT (fCtxT (encExpr A) (S (pair (.bvar 14) (.bvar 7))) (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6)))).lift (S (VExpr.bvar 8)).lift =ₒ S B →ₒ
        BDeriv natT (delCtxT (VExpr.bvar 9).lift (fCtxT (encExpr A) (S (pair (.bvar 14) (.bvar 7))) (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6)))).lift (S (VExpr.bvar 8)).lift)
          (liftT (S (VExpr.bvar 8)).lift (VExpr.bvar 9).lift zero) (liftT (S (VExpr.bvar 8)).lift (VExpr.bvar 9).lift zero) (instT B (VExpr.bvar 9).lift (S (VExpr.bvar 8)).lift)) := by
      have hsub_l : Thm env Γc (∀ₒ B, lookT (fCtxT (encExpr A) (.bvar 7) (.bvar 6)).lift (VExpr.bvar 8).lift =ₒ S B →ₒ
          BDeriv natT (delCtxT (VExpr.bvar 9).lift (fCtxT (encExpr A) (.bvar 7) (.bvar 6)).lift (VExpr.bvar 8).lift)
            (liftT (VExpr.bvar 8).lift (VExpr.bvar 9).lift zero) (liftT (VExpr.bvar 8).lift (VExpr.bvar 9).lift zero)
            (instT B (VExpr.bvar 9).lift (VExpr.bvar 8).lift)) :=
        hsub.cast (by simp only [VExpr_lift_nr, obj_simp])
      have hli := fCtx_inst1_liftInv (by otype : Tm env Γc (fCtxT (encExpr A) (.bvar 7) (.bvar 6)))
        (by otype : Tm env Γc (ifzT (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1))
          (ElT (encExpr A) (erT (encExpr A) (.bvar 14) (.bvar 6))) (erT (encExpr A) (.bvar 14) (.bvar 6))))
        (by otype : Tm env Γc (.bvar 9)) (by otype : Tm env Γc (.bvar 8)) hsub_l
      have hfc := fCtxT_cons (encA := encExpr A) (by otype : Tm env Γc (.bvar 14)) (by otype : Tm env Γc (.bvar 7))
        (by otype : Tm env Γc (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1))) (by otype : Tm env Γc (.bvar 6))
      orw_ [hfc]; exact hli.cast (by simp only [VExpr_lift_nr, obj_simp])
    have hea'_n := hea'; simp only [VExpr_lift_nr, obj_simp] at hea'_n
    have hsub'_n := hsub'; simp only [VExpr_lift_nr, obj_simp] at hsub'_n
    have hb' := (((((sb.mp hlen').mp hlt').mp hea'_n).mp haok').mp hsub'_n).mp hb
    have hfl_eq : Thm env Γc (flevelT (.bvar 10) (tlL (dropLvlT (.bvar 8) (.bvar 6))) =ₒ nthLvlT (.bvar 8) (.bvar 6)) := by
      refine disjE_with (by otype) (by otype) (by otype) hea (fun hc => ?_) (fun hex => ?_)
      · onorm_c at hc ⊢
        orw_ [Thm.conjE1 (by otype) (by otype) hc, Thm.conjE2 (by otype) (by otype) hc]
      · onorm_c at hex ⊢
        refine Thm.exE (by otype) hex ?_
        ointro_c hc
        have h1 := Thm.conjE1 (by otype) (by otype) hc
        have h2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc)
        orw_ [h1, h2]
    have hflD := Thm.allE (Thm.allE (Thm.allE (Thm.allE ((flevelT_instT (env := env)).weak0 (Γ := Γc)) (by otype : Tm env Γc (.bvar 14))) (by otype : Tm env Γc (.bvar 10))) (by otype : Tm env Γc (.bvar 8))) (by otype : Tm env Γc (.bvar 6))
    onorm_c at hflD
    have hflD' := hflD.mp (Thm.symm (by otype) (by otype) hfl_eq)
    orw_ [delCtxT_cons_succ, delLvlT_succ_cons, ← hflD'] at hb'
    orw_ [instT_lam]
    exact (Thm.iffE2 (by otype) (by otype) (TyOKT_lam_iff (by otype) (by otype) (by otype) (by otype))).mp
      (Thm.conjI (by otype) (by otype) ((((((sD.mp hlen).mp hlt).mp hea).mp haok).mp hsub).mp hD) hb')
  · -- forallE
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    ointro_c hlen; ointro_c hlt; ointro_c hea; ointro_c haok; ointro_c hsub; ointro_c hok
    olift_c ihD; olift_c ihB; olift_c hlen; olift_c hlt; olift_c hea; olift_c haok; olift_c hsub
    have hp := (Thm.iffE1 (by otype) (by otype) (TyOKT_forallE_iff (by otype) (by otype) (by otype) (by otype))).mp hok
    have hD := Thm.conjE1 (by otype) (by otype) hp
    have hB_and := Thm.conjE2 (by otype) (by otype) hp
    have hB := Thm.conjE1 (by otype) (by otype) hB_and
    have hBty := Thm.conjE2 (by otype) (by otype) hB_and
    have sD := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env _ (.bvar 10))) (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))
    have sB := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihB (by otype : Tm env _ (.bvar 10))) (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (S (.bvar 8))))
      (by otype : Tm env _ (S (pair (.bvar 14) (.bvar 7))))) (by otype : Tm env _ (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))))
    simp only [obj_simp] at sD sB
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hok
    have hlen' : Thm env Γc (lenListT (S (pair (.bvar 14) (.bvar 7))) =ₒ lenListT (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6)))) := by
      orw_ [lenListT_cons, lenListT_cons, hlen]
    have hlt' : Thm env Γc (S (.bvar 8) <ₒ lenListT (S (pair (.bvar 14) (.bvar 7)))) := by
      orw_ [lenListT_cons]; exact succ_le_succ (by otype) (by otype) hlt
    have hea' : Thm env Γc ((nthLvlT (S (.bvar 8)) (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))) =ₒ zero ∧ₒ
        flevelT (.bvar 10) (tlL (dropLvlT (S (.bvar 8)) (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))))) =ₒ zero) ∨ₒ
      (∃ₒ k', nthLvlT (S (VExpr.bvar 8)).lift (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))).lift =ₒ S k' ∧ₒ
        flevelT (VExpr.bvar 10).lift (tlL (dropLvlT (S (VExpr.bvar 8)).lift (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))).lift)) =ₒ S k' ∧ₒ
        (VExpr.bvar 9).lift =ₒ erT (encExpr A) (VExpr.bvar 10).lift (tlL (dropLvlT (S (VExpr.bvar 8)).lift (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))).lift)))) := by
      have hn : Thm env Γc (nthLvlT (S (.bvar 8)) (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))) =ₒ nthLvlT (.bvar 8) (.bvar 6)) :=
        nthLvlT_succ_cons (by otype) (by otype) (by otype)
      have hd : Thm env Γc (dropLvlT (S (.bvar 8)) (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))) =ₒ dropLvlT (.bvar 8) (.bvar 6)) :=
        dropLvlT_succ_cons (by otype) (by otype) (by otype)
      orw_ [hn, hd]; exact hea
    have haok' : Thm env Γc (TyOKT (encExpr A) (.bvar 10) (dropLvlT (S (S (.bvar 8))) (S (pair (.bvar 14) (.bvar 7))))
        (dropLvlT (S (S (.bvar 8))) (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6))))) := by
      orw_ [dropLvlT_succ_cons, dropLvlT_succ_cons]; exact haok
    have hsub' : Thm env Γc (∀ₒ B, lookT (fCtxT (encExpr A) (S (pair (.bvar 14) (.bvar 7))) (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6)))).lift (S (VExpr.bvar 8)).lift =ₒ S B →ₒ
        BDeriv natT (delCtxT (VExpr.bvar 9).lift (fCtxT (encExpr A) (S (pair (.bvar 14) (.bvar 7))) (S (pair (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1)) (.bvar 6)))).lift (S (VExpr.bvar 8)).lift)
          (liftT (S (VExpr.bvar 8)).lift (VExpr.bvar 9).lift zero) (liftT (S (VExpr.bvar 8)).lift (VExpr.bvar 9).lift zero) (instT B (VExpr.bvar 9).lift (S (VExpr.bvar 8)).lift)) := by
      have hsub_l : Thm env Γc (∀ₒ B, lookT (fCtxT (encExpr A) (.bvar 7) (.bvar 6)).lift (VExpr.bvar 8).lift =ₒ S B →ₒ
          BDeriv natT (delCtxT (VExpr.bvar 9).lift (fCtxT (encExpr A) (.bvar 7) (.bvar 6)).lift (VExpr.bvar 8).lift)
            (liftT (VExpr.bvar 8).lift (VExpr.bvar 9).lift zero) (liftT (VExpr.bvar 8).lift (VExpr.bvar 9).lift zero)
            (instT B (VExpr.bvar 9).lift (VExpr.bvar 8).lift)) :=
        hsub.cast (by simp only [VExpr_lift_nr, obj_simp])
      have hli := fCtx_inst1_liftInv (by otype : Tm env Γc (fCtxT (encExpr A) (.bvar 7) (.bvar 6)))
        (by otype : Tm env Γc (ifzT (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1))
          (ElT (encExpr A) (erT (encExpr A) (.bvar 14) (.bvar 6))) (erT (encExpr A) (.bvar 14) (.bvar 6))))
        (by otype : Tm env Γc (.bvar 9)) (by otype : Tm env Γc (.bvar 8)) hsub_l
      have hfc := fCtxT_cons (encA := encExpr A) (by otype : Tm env Γc (.bvar 14)) (by otype : Tm env Γc (.bvar 7))
        (by otype : Tm env Γc (sub (flevelT (.bvar 14) (.bvar 6)) (lit 1))) (by otype : Tm env Γc (.bvar 6))
      orw_ [hfc]; exact hli.cast (by simp only [VExpr_lift_nr, obj_simp])
    have hea'_n := hea'; simp only [VExpr_lift_nr, obj_simp] at hea'_n
    have hsub'_n := hsub'; simp only [VExpr_lift_nr, obj_simp] at hsub'_n
    have hB' := (((((sB.mp hlen').mp hlt').mp hea'_n).mp haok').mp hsub'_n).mp hB
    have hfl_eq : Thm env Γc (flevelT (.bvar 10) (tlL (dropLvlT (.bvar 8) (.bvar 6))) =ₒ nthLvlT (.bvar 8) (.bvar 6)) := by
      refine disjE_with (by otype) (by otype) (by otype) hea (fun hc => ?_) (fun hex => ?_)
      · onorm_c at hc ⊢
        orw_ [Thm.conjE1 (by otype) (by otype) hc, Thm.conjE2 (by otype) (by otype) hc]
      · onorm_c at hex ⊢
        refine Thm.exE (by otype) hex ?_
        ointro_c hc
        have h1 := Thm.conjE1 (by otype) (by otype) hc
        have h2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc)
        orw_ [h1, h2]
    have hflD := Thm.allE (Thm.allE (Thm.allE (Thm.allE ((flevelT_instT (env := env)).weak0 (Γ := Γc)) (by otype : Tm env Γc (.bvar 14))) (by otype : Tm env Γc (.bvar 10))) (by otype : Tm env Γc (.bvar 8))) (by otype : Tm env Γc (.bvar 6))
    onorm_c at hflD
    have hflD' := hflD.mp (Thm.symm (by otype) (by otype) hfl_eq)
    orw_ [delCtxT_cons_succ, delLvlT_succ_cons, ← hflD'] at hB'
    have hBty' : Thm env Γc (flevelT (instT (.bvar 13) (.bvar 10) (S (.bvar 8)))
          (S (pair (sub (flevelT (instT (.bvar 14) (.bvar 10) (.bvar 8)) (delLvlT (.bvar 8) (.bvar 6))) (lit 1)) (delLvlT (.bvar 8) (.bvar 6)))) =ₒ lit 1 →ₒ
        BDeriv natT
          (fCtxT (encExpr A) (S (pair (instT (.bvar 14) (.bvar 10) (.bvar 8)) (delCtxT (.bvar 10) (.bvar 7) (.bvar 8))))
            (S (pair (sub (flevelT (instT (.bvar 14) (.bvar 10) (.bvar 8)) (delLvlT (.bvar 8) (.bvar 6))) (lit 1)) (delLvlT (.bvar 8) (.bvar 6)))))
          (erT (encExpr A) (instT (.bvar 13) (.bvar 10) (S (.bvar 8)))
            (S (pair (sub (flevelT (instT (.bvar 14) (.bvar 10) (.bvar 8)) (delLvlT (.bvar 8) (.bvar 6))) (lit 1)) (delLvlT (.bvar 8) (.bvar 6)))))
          (erT (encExpr A) (instT (.bvar 13) (.bvar 10) (S (.bvar 8)))
            (S (pair (sub (flevelT (instT (.bvar 14) (.bvar 10) (.bvar 8)) (delLvlT (.bvar 8) (.bvar 6))) (lit 1)) (delLvlT (.bvar 8) (.bvar 6)))))
          (lit 1)) := by
      refine Thm.introH (by otype) fun hfl1 => ?_
      dsimp only [Γc] at hflD' hlen' hlt' hea' hea'_n hsub' hfl_eq ⊢
      olift_c hflD'; olift_c hlen'; olift_c hlt'; olift_c hea'; olift_c hea'_n; olift_c hsub'; olift_c hBty; olift_c hfl_eq
      let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hfl1
      have hflB := Thm.allE (Thm.allE (Thm.allE (Thm.allE ((flevelT_instT (env := env)).weak0 (Γ := Γc1)) (by otype : Tm env Γc1 (.bvar 14))) (by otype : Tm env Γc1 (.bvar 11))) (by otype : Tm env Γc1 (S (.bvar 9))))
        (by otype : Tm env Γc1 (S (pair (sub (flevelT (.bvar 15) (.bvar 7)) (lit 1)) (.bvar 7))))
      onorm_c at hflB
      have hflB' := hflB.mp (by orw_ [nthLvlT_succ_cons, dropLvlT_succ_cons]; exact osymm hfl_eq)
      have hfl1' : Thm env Γc1 (flevelT (.bvar 14) (S (pair (sub (flevelT (.bvar 15) (.bvar 7)) (lit 1)) (.bvar 7))) =ₒ lit 1) := by
        have _h := hfl1; onorm_c at _h
        orw_ [hflD', ← delLvlT_succ_cons, hflB'] at _h
        exact _h
      have hbd := hBty.mp hfl1'
      have hsub'_l : Thm env Γc1 (∀ₒ B, lookT (fCtxT (encExpr A) (S (pair (.bvar 15) (.bvar 8))) (S (pair (sub (flevelT (.bvar 15) (.bvar 7)) (lit 1)) (.bvar 7)))).lift (S (VExpr.bvar 9)).lift =ₒ S B →ₒ
          BDeriv natT (delCtxT (VExpr.bvar 10).lift (fCtxT (encExpr A) (S (pair (.bvar 15) (.bvar 8))) (S (pair (sub (flevelT (.bvar 15) (.bvar 7)) (lit 1)) (.bvar 7)))).lift (S (VExpr.bvar 9)).lift)
            (liftT (S (VExpr.bvar 9)).lift (VExpr.bvar 10).lift zero) (liftT (S (VExpr.bvar 9)).lift (VExpr.bvar 10).lift zero)
            (instT B (VExpr.bvar 10).lift (S (VExpr.bvar 9)).lift)) :=
        hsub'.cast (by simp only [VExpr_lift_nr, obj_simp])
      have hinst := binst1 (by otype : Tm env Γc1 (.bvar 10)) (STy (by otype : Tm env Γc1 (.bvar 9))) hbd hsub'_l
      have hfc := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ((fCtxT_delCtxT (env := env) hAc).weak0 (Γ := Γc1)) (by otype : Tm env Γc1 (S (.bvar 9)))) (by otype : Tm env Γc1 (.bvar 11))) (by otype : Tm env Γc1 (.bvar 10)))
        (by otype : Tm env Γc1 (S (pair (.bvar 15) (.bvar 8))))) (by otype : Tm env Γc1 (S (pair (sub (flevelT (.bvar 15) (.bvar 7)) (lit 1)) (.bvar 7))))
      simp only [obj_simp] at hfc
      have hfc' := ((hfc.mp hlen').mp hlt').mp hea'_n
      orw_ [delCtxT_cons_succ, delLvlT_succ_cons] at hfc'
      have herB : Thm env Γc1 (instT (erT (encExpr A) (.bvar 14) (S (pair (sub (flevelT (.bvar 15) (.bvar 7)) (lit 1)) (.bvar 7)))) (.bvar 10) (S (.bvar 9)) =ₒ
          erT (encExpr A) (instT (.bvar 14) (.bvar 11) (S (.bvar 9))) (S (pair (sub (flevelT (.bvar 15) (.bvar 7)) (lit 1)) (delLvlT (.bvar 9) (.bvar 7))))) := by
        orw_ [← delLvlT_succ_cons]
        refine disjE_with (by otype) (by otype) (by otype) hea' (fun hc => ?_) (fun hex => ?_)
        · onorm_c at hc ⊢
          have h1 := Thm.conjE1 (by otype) (by otype) hc; have h2 := Thm.conjE2 (by otype) (by otype) hc
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h1
          have hcomm := (erT_inst_comm (env := env) hAc).weak0 (Γ := Γc)
          have sc := Thm.allE (Thm.allE (Thm.allE (Thm.allE hcomm (by otype : Tm env Γc (.bvar 15))) (by otype : Tm env Γc (.bvar 12))) (by otype : Tm env Γc (S (.bvar 10))))
            (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 16) (.bvar 8)) (lit 1)) (.bvar 8)))); onorm_c at sc
          have hir := (erT_inst_zero_irrel (env := env) hAc).weak0 (Γ := Γc)
          have sir := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE hir (by otype : Tm env Γc (.bvar 15)))
            (by otype : Tm env Γc (.bvar 11)))
            (by otype : Tm env Γc (erT (encExpr A) (.bvar 12) (tlL (dropLvlT (S (.bvar 10)) (S (pair (sub (flevelT (.bvar 16) (.bvar 8)) (lit 1)) (.bvar 8))))))))
            (by otype : Tm env Γc (S (.bvar 10))))
            (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 16) (.bvar 8)) (lit 1)) (.bvar 8)))); onorm_c at sir
          orw_ [sir.mp h1, ← sc.mp (otrans h1 (osymm h2))]
        · onorm_c at hex ⊢
          refine Thm.exE (by otype) hex ?_
          ointro_c hc
          have h1 := Thm.conjE1 (by otype) (by otype) hc
          have h23 := Thm.conjE2 (by otype) (by otype) hc
          have h2 := Thm.conjE1 (by otype) (by otype) h23
          have h3 := Thm.conjE2 (by otype) (by otype) h23
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h1
          have hcomm := (erT_inst_comm (env := env) hAc).weak0 (Γ := Γc)
          have sc := Thm.allE (Thm.allE (Thm.allE (Thm.allE hcomm (by otype : Tm env Γc (.bvar 17))) (by otype : Tm env Γc (.bvar 14))) (by otype : Tm env Γc (S (.bvar 12))))
            (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 18) (.bvar 10)) (lit 1)) (.bvar 10)))); onorm_c at sc
          orw_ [h3, ← sc.mp (otrans h1 (osymm h2))]
      have hi1 : Thm env Γc1 (instT (lit 1) (.bvar 10) (S (.bvar 9)) =ₒ lit 1) := by
        have h1eq : Thm env Γc1 (tagT 7 1 zero =ₒ lit 1) := by
          simp only [tagT]; orw_ [mul_zero (litTy 7), zero_add (litTy 1)]
        have hs := instT_sort Obj.zeroTy (by otype : Tm env Γc1 (.bvar 10)) (STy (by otype : Tm env Γc1 (.bvar 9)))
        orw_ [h1eq] at hs
        exact hs
      have hres := bcongr (osymm hfc') herB herB hi1 hinst
      orw_ [← hflD'] at hres
      have _h := hres; simp only [VExpr_lift_nr, obj_simp] at _h ⊢; exact _h
    orw_ [instT_forallE]
    exact (Thm.iffE2 (by otype) (by otype) (TyOKT_forallE_iff (by otype) (by otype) (by otype) (by otype))).mp
      (Thm.conjI (by otype) (by otype) ((((((sD.mp hlen).mp hlt).mp hea).mp haok).mp hsub).mp hD) (Thm.conjI (by otype) (by otype) hB' hBty'))
  · -- proj
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ihe; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    ointro_c hlen; ointro_c hlt; ointro_c hea; ointro_c haok; ointro_c hsub; ointro_c hok
    olift_c ihe; olift_c hlen; olift_c hlt; olift_c hea; olift_c haok; olift_c hsub
    have he := (Thm.iffE1 (by otype) (by otype) (TyOKT_proj_iff (by otype) (by otype) (by otype) (by otype) (by otype))).mp hok
    have se := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihe (by otype : Tm env _ (.bvar 10))) (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))
    simp only [obj_simp] at se
    orw_ [instT_proj]
    exact (Thm.iffE2 (by otype) (by otype) (TyOKT_proj_iff (by otype) (by otype) (by otype) (by otype) (by otype))).mp
      ((((((se.mp hlen).mp hlt).mp hea).mp haok).mp hsub).mp he)

/-- Top-of-context substitution preservation (`j = 0`) for `TyOKT`. -/
theorem TyOKT_inst_zero {A : VExpr} (hAc : A.ClosedN 0) {e D kD a ea g γ : VExpr}
    (he : Tm env Γ e) (hD : Tm env Γ D) (hkD : Tm env Γ kD) (ha : Tm env Γ a) (hea : Tm env Γ ea)
    (hg : Tm env Γ g) (hγ : Tm env Γ γ)
    (hlen : Thm env Γ (lenListT g =ₒ lenListT γ))
    (hea_ok : Thm env Γ ((kD =ₒ zero ∧ₒ flevelT a γ =ₒ zero) ∨ₒ
      (∃ₒ k', kD.lift =ₒ S k' ∧ₒ flevelT a.lift γ.lift =ₒ S k' ∧ₒ ea.lift =ₒ erT (encExpr A) a.lift γ.lift)))
    (haok : Thm env Γ (TyOKT (encExpr A) a g γ))
    (hea_ty : Thm env Γ (BDeriv natT (fCtxT (encExpr A) g γ) ea ea
      (ifzT kD (ElT (encExpr A) (erT (encExpr A) D γ)) (erT (encExpr A) D γ))))
    (hok : Thm env Γ (TyOKT (encExpr A) e (S (pair D g)) (S (pair kD γ)))) :
    Thm env Γ (TyOKT (encExpr A) (instT e a zero) g γ) := by
  have h := (TyOKT_subst (env := env) hAc).weak0 (Γ := Γ)
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE h he) ha) hea) Obj.zeroTy)
    (by otype : Tm env Γ (S (pair D g)))) (by otype : Tm env Γ (S (pair kD γ)))
  simp only [VExpr_lift_nr, obj_simp] at s
  have hlen' : Thm env Γ (lenListT (S (pair D g)) =ₒ lenListT (S (pair kD γ))) := by
    orw_ [lenListT_cons hD hg, lenListT_cons hkD hγ, hlen]
  have hlt' : Thm env Γ (zero <ₒ lenListT (S (pair D g))) := by
    orw_ [lenListT_cons hD hg]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
  have htl0 : Thm env Γ (tlL (dropLvlT zero (S (pair kD γ))) =ₒ γ) := by
    orw_ [dropLvlT_zero (by otype), tlL_cons hkD hγ]
  have hea' : Thm env Γ ((nthLvlT zero (S (pair kD γ)) =ₒ zero ∧ₒ flevelT a (tlL (dropLvlT zero (S (pair kD γ)))) =ₒ zero) ∨ₒ
      (∃ₒ k', nthLvlT zero (S (pair kD γ)).lift =ₒ S k' ∧ₒ flevelT a.lift (tlL (dropLvlT zero (S (pair kD γ)).lift)) =ₒ S k' ∧ₒ
        ea.lift =ₒ erT (encExpr A) a.lift (tlL (dropLvlT zero (S (pair kD γ)).lift)))) := by
    orw_ [nthLvlT_zero_cons hkD hγ, htl0]; exact hea_ok
  have haok' : Thm env Γ (TyOKT (encExpr A) a (dropLvlT (S zero) (S (pair D g))) (dropLvlT (S zero) (S (pair kD γ)))) := by
    orw_ [dropLvlT_succ_cons Obj.zeroTy hD hg, dropLvlT_zero hg,
          dropLvlT_succ_cons Obj.zeroTy hkD hγ, dropLvlT_zero hγ]; exact haok
  have hsub : Thm env Γ (∀ₒ B, lookT (fCtxT (encExpr A) (S (pair D g)) (S (pair kD γ))).lift zero.lift =ₒ S B →ₒ
      BDeriv natT (delCtxT ea.lift (fCtxT (encExpr A) (S (pair D g)) (S (pair kD γ))).lift zero.lift)
        (liftT zero.lift ea.lift zero) (liftT zero.lift ea.lift zero) (instT B ea.lift zero.lift)) := by
    refine Thm.allI (Thm.introH (by otype) fun hlkB => ?_)
    let hyp2 := lookT (fCtxT (encExpr A) (S (pair D g)) (S (pair kD γ))).lift zero.lift =ₒ S (.bvar 0)
    let Δ2 := hyp2 :: nat :: Γ
    have wkT2 : ∀ {X : VExpr}, Tm env Γ X → Tm env Δ2 (X.liftN 2 0) := fun hX => by
      simpa only [Δ2, hyp2, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := hyp2) (weakNat (B := nat) hX)
    have hD2 := wkT2 hD; have hkD2 := wkT2 hkD; have hea2 := wkT2 hea; have hg2 := wkT2 hg; have hγ2 := wkT2 hγ
    have hty2 : Thm env Δ2 (BDeriv natT (fCtxT (encExpr A) (g.liftN 2 0) (γ.liftN 2 0)) (ea.liftN 2 0) (ea.liftN 2 0)
        (ifzT (kD.liftN 2 0) (ElT (encExpr A) (erT (encExpr A) (D.liftN 2 0) (γ.liftN 2 0))) (erT (encExpr A) (D.liftN 2 0) (γ.liftN 2 0)))) :=
      ((hea_ty.weak (A := nat)).weak (A := hyp2)).cast (by simp only [VExpr_lift_nr, obj_simp]; try simp only [VExpr.liftN_liftN, Nat.reduceAdd])
    have hlk2 : Thm env Δ2 (lookT (fCtxT (encExpr A) (S (pair (D.liftN 2 0) (g.liftN 2 0))) (S (pair (kD.liftN 2 0) (γ.liftN 2 0)))) zero =ₒ S (.bvar 1)) :=
      hlkB.cast (by simp only [VExpr_lift_nr, obj_simp]; try simp only [VExpr.liftN_liftN, Nat.reduceAdd])
    have hstep : ∀ (D2 kD2 ea2 g2 γ2 : VExpr),
        Tm env Δ2 D2 → Tm env Δ2 kD2 → Tm env Δ2 ea2 → Tm env Δ2 g2 → Tm env Δ2 γ2 →
        Thm env Δ2 (lookT (fCtxT (encExpr A) (S (pair D2 g2)) (S (pair kD2 γ2))) zero =ₒ S (.bvar 1)) →
        Thm env Δ2 (BDeriv natT (fCtxT (encExpr A) g2 γ2) ea2 ea2
          (ifzT kD2 (ElT (encExpr A) (erT (encExpr A) D2 γ2)) (erT (encExpr A) D2 γ2))) →
        Thm env Δ2 (BDeriv natT (delCtxT ea2 (fCtxT (encExpr A) (S (pair D2 g2)) (S (pair kD2 γ2))) zero)
          (liftT zero ea2 zero) (liftT zero ea2 zero) (instT (.bvar 1) ea2 zero)) :=
      fun D2 kD2 ea2 g2 γ2 hD2 hkD2 hea2 hg2 hγ2 hlk2 hty2 => by
        have hfc := fCtxT_cons (encA := encExpr A) hD2 hg2 hkD2 hγ2
        orw_ [hfc, lookT_cons_zero] at hlk2
        have hBeq := (succ_inj (by otype) (by otype)).mp hlk2
        have hdel : Thm env Δ2 (fCtxT (encExpr A) g2 γ2 =ₒ
            delCtxT ea2 (fCtxT (encExpr A) (S (pair D2 g2)) (S (pair kD2 γ2))) zero) := by
          orw_ [hfc, delCtxT_cons_zero]
        have hl0 : Thm env Δ2 (ea2 =ₒ liftT zero ea2 zero) :=
          osymm (liftT_zero_n hea2 Obj.zeroTy)
        have hBi : Thm env Δ2 (ifzT kD2 (ElT (encExpr A) (erT (encExpr A) D2 γ2)) (erT (encExpr A) D2 γ2) =ₒ
            instT (.bvar 1) ea2 zero) := by
          orw_ [← hBeq, instT_liftT_self]
        exact bcongr hdel hl0 hl0 hBi hty2
    have hres := hstep (D.liftN 2 0) (kD.liftN 2 0) (ea.liftN 2 0) (g.liftN 2 0) (γ.liftN 2 0) hD2 hkD2 hea2 hg2 hγ2 hlk2 hty2
    exact hres.cast (by simp only [VExpr_lift_nr, obj_simp]; try simp only [VExpr.liftN_liftN, Nat.reduceAdd])
  have hea'_n := hea'; simp only [VExpr_lift_nr, obj_simp] at hea'_n
  have hsub_n := hsub; simp only [VExpr_lift_nr, obj_simp] at hsub_n
  have hres := (((((s.mp hlen').mp hlt').mp hea'_n).mp haok').mp hsub_n).mp hok
  orw_ [delCtxT_cons_zero ha hD hg, delLvlT_zero_cons hkD hγ] at hres
  exact hres

/-! ### Object-level well-formed context `FCtxWFT` -/

/-- Object-level well-formedness of `(g, γ)`: `FLevelOKT g γ` and every looked-up type satisfies `TyOKT`. -/
noncomputable def FCtxWFT (encA : Nat) (g γ : VExpr) : VExpr :=
  FLevelOKT g γ ∧ₒ ∀ₒ i, ∀ₒ T, lookT g.lift.lift i =ₒ S T →ₒ TyOKT encA T g.lift.lift γ.lift.lift

@[obj_simp] theorem FCtxWFT_liftN {encA : Nat} {g γ : VExpr} {n k : Nat} :
    (FCtxWFT encA g γ).liftN n k = FCtxWFT encA (g.liftN n k) (γ.liftN n k) := by
  simp only [FCtxWFT, conj_liftN, FLevelOKT_liftN, all_liftN_nr, imp_liftN, EqN_liftN,
    lookT_liftN, S_liftN_nr, TyOKT_liftN, VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar,
    Nat.zero_lt_succ, show 1 < k + 1 + 1 by omega, ite_true]

@[obj_simp] theorem FCtxWFT_inst {encA : Nat} {g γ x : VExpr} {k : Nat} :
    (FCtxWFT encA g γ).inst x k = FCtxWFT encA (g.inst x k) (γ.inst x k) := by
  simp only [FCtxWFT, conj_inst, FLevelOKT_inst, all_inst_nr, imp_inst, EqN_inst,
    lookT_inst, S_inst_nr, TyOKT_inst, VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar,
    Nat.zero_lt_succ, show 1 < k + 1 + 1 by omega, ite_true]

theorem FCtxWFTTy {encA : Nat} {g γ : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    env.HasType Γ (FCtxWFT encA g γ) (.sort .zero) := by
  unfold FCtxWFT; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine FCtxWFTTy ?_ ?_) <;> otype))

theorem FCtxWFT_zero {encA : Nat} : Thm env Γ (FCtxWFT encA zero zero) := by
  refine Thm.conjI (by otype) (by otype) FLevelOKT_zero ?_
  ointro_c; ointro_c; ointro_c hlk
  orw_ [lookT_zero (by otype)] at hlk
  exact Thm.exfalso ((succ_ne_zero (by otype : Tm env _ (.bvar 1))).mp (Thm.symm Obj.zeroTy (by otype) hlk)) (by otype)

theorem FCtxWFT_cons {A : VExpr} (hAc : A.ClosedN 0) {g γ D : VExpr}
    (hg : Tm env Γ g) (hγ : Tm env Γ γ) (hD : Tm env Γ D)
    (hwf : Thm env Γ (FCtxWFT (encExpr A) g γ))
    (hD1 : Thm env Γ (lit 1 ≤ₒ flevelT D γ))
    (hDok : Thm env Γ (TyOKT (encExpr A) D g γ)) :
    Thm env Γ (FCtxWFT (encExpr A) (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))) := by
  have hfl := Thm.conjE1 (by otype) (by otype) hwf
  have hall := Thm.conjE2 (by otype) (by otype) hwf
  have hlen := Thm.conjE1 (by otype) (by otype) hfl
  refine Thm.conjI (by otype) (by otype) (FLevelOKT_cons hg hγ hD hfl hD1) ?_
  ointro_c; ointro_c; ointro_c hlk
  refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
  · ointro_c hi0
    olift_c hlk; olift_c hlen; olift_c hDok
    orw_ [hi0, lookT_cons_zero] at hlk
    have hTeq := (succ_inj (by otype) (by otype)).mp hlk
    orw_ [← hTeq]
    exact TyOKT_lift1_zero hAc (by otype) (by otype) (by otype) (by otype) (by otype) hlen hDok
  · ointro_c; ointro_c hiS
    olift_c hlk; olift_c hlen; olift_c hall
    orw_ [hiS] at hlk
    refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
    · ointro_c hv0
      olift_c hlk
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hv0
      have hD6 : Tm env Γc D.lift.lift.lift.lift.lift.lift :=
        weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hD)))))
      have hz := lookT_cons_succ_zero hD6 (by otype) (by otype) hv0
      have hbot := (succ_ne_zero (by otype : Tm env Γc (.bvar 4))).mp (otrans (osymm hlk) hz)
      exact Thm.exfalso hbot (by otype)
    · ointro_c; ointro_c hvS
      olift_c hlk; olift_c hlen; olift_c hall
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hvS
      have hD7 : Tm env Γc D.lift.lift.lift.lift.lift.lift.lift :=
        weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hD))))))
      have hcs := lookT_cons_succ_succ hD7 (by otype) (by otype) (by otype) hvS
      have hTeq := (succ_inj (by otype) (by otype)).mp (otrans (osymm hcs) hlk)
      have s := Thm.allE (Thm.allE hall (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 1))
      simp only [VExpr_lift_nr, obj_simp] at s
      orw_ [← hTeq]
      exact TyOKT_lift1_zero hAc (by otype) (by otype) (by otype) (by otype) (by otype) hlen (s.mp hvS)

end TyOKLemmas

end Incomplete.FriedmanTyOK
