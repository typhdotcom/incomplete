module

public import Incomplete.Int.FriedmanErCore

/-!
# Commutation and proof-slot irrelevance for `erT`

Continues `FriedmanErCore` inside any `ObjEnv env`:
- Commutation of `erT` with `liftT` and `instT` for closed `A` (`erT_lift1`, `erT_lift1_zero`,
  `erT_lift_zero`, `erT_inst`, `erT_inst_zero`, `erT_zero_pad`);
- Proof-slot irrelevance (`erT_inst_zero_irrel` and `erT_lift1_inst_zero`).
-/

@[expose] public section

namespace Incomplete.FriedmanEr
open Lean4Lean
open VExpr Typing Obj PR CertRules ExprPR ExprComm CtxPR SRec CertStruct FriedmanObj

section ErUnfold
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 800000

private theorem ocongr (f : VExpr) {a b : VExpr}
    (h : Thm env Γ (a =ₒ b))
    (hf : Tm env (nat :: Γ) f := by otype) (ha : Tm env Γ a := by otype) (hb : Tm env Γ b := by otype) :
    Thm env Γ (f.inst a 0 =ₒ f.inst b 0) := Thm.congr hf ha hb h

private theorem oerT_app_congr {fl1 fl2 ef1 ef2 ea1 ea2 : VExpr}
    (efl : Thm env Γ (fl1 =ₒ fl2)) (eef : Thm env Γ (ef1 =ₒ ef2)) (eea : Thm env Γ (ea1 =ₒ ea2))
    (hfl1 : Tm env Γ fl1 := by otype) (hfl2 : Tm env Γ fl2 := by otype)
    (hef1 : Tm env Γ ef1 := by otype) (hef2 : Tm env Γ ef2 := by otype)
    (hea1 : Tm env Γ ea1 := by otype) (hea2 : Tm env Γ ea2 := by otype) :
    Thm env Γ (ifzT fl1 trueIT (tagT 7 3 (pair ef1 ea1)) =ₒ
      ifzT fl2 trueIT (tagT 7 3 (pair ef2 ea2))) :=
  erT_app_congr hfl1 hfl2 hef1 hef2 hea1 hea2 efl eef eea

private theorem oerT_lam_congr {flb1 flb2 kD1 kD2 eD1 eD2 eb01 eb02 ebD1 ebD2 : VExpr}
    (eflb : Thm env Γ (flb1 =ₒ flb2)) (ekD : Thm env Γ (kD1 =ₒ kD2))
    (eeD : Thm env Γ (eD1 =ₒ eD2)) (eeb0 : Thm env Γ (eb01 =ₒ eb02)) (eebD : Thm env Γ (ebD1 =ₒ ebD2))
    (hflb1 : Tm env Γ flb1 := by otype) (hflb2 : Tm env Γ flb2 := by otype)
    (hkD1 : Tm env Γ kD1 := by otype) (hkD2 : Tm env Γ kD2 := by otype)
    (heD1 : Tm env Γ eD1 := by otype) (heD2 : Tm env Γ eD2 := by otype)
    (heb01 : Tm env Γ eb01 := by otype) (heb02 : Tm env Γ eb02 := by otype)
    (hebD1 : Tm env Γ ebD1 := by otype) (hebD2 : Tm env Γ ebD2 := by otype) :
    Thm env Γ (ifzT flb1 trueIT (ifzT kD1 (tagT 7 4 (pair trueST eb01)) (tagT 7 4 (pair eD1 ebD1))) =ₒ
      ifzT flb2 trueIT (ifzT kD2 (tagT 7 4 (pair trueST eb02)) (tagT 7 4 (pair eD2 ebD2)))) :=
  erT_lam_congr hflb1 hflb2 hkD1 hkD2 heD1 heD2 heb01 heb02 hebD1 hebD2 eflb ekD eeD eeb0 eebD

private theorem oerT_forallE_congr (encA : Nat) {flB1 flB2 kD1 kD2 eD1 eD2 eB01 eB02 eBD1 eBD2 : VExpr}
    (eflB : Thm env Γ (flB1 =ₒ flB2)) (ekD : Thm env Γ (kD1 =ₒ kD2))
    (eeD : Thm env Γ (eD1 =ₒ eD2)) (eeB0 : Thm env Γ (eB01 =ₒ eB02)) (eeBD : Thm env Γ (eBD1 =ₒ eBD2))
    (hflB1 : Tm env Γ flB1 := by otype) (hflB2 : Tm env Γ flB2 := by otype)
    (hkD1 : Tm env Γ kD1 := by otype) (hkD2 : Tm env Γ kD2 := by otype)
    (heD1 : Tm env Γ eD1 := by otype) (heD2 : Tm env Γ eD2 := by otype)
    (heB01 : Tm env Γ eB01 := by otype) (heB02 : Tm env Γ eB02 := by otype)
    (heBD1 : Tm env Γ eBD1 := by otype) (heBD2 : Tm env Γ eBD2 := by otype) :
    Thm env Γ (ifzT flB1 trueIT
        (ifzT (sub flB1 (lit 1))
          (ifzT kD1 (tagT 7 5 (pair (ElT encA eD1) (ElT encA eB01))) (tagT 7 5 (pair eD1 (ElT encA eBD1))))
          (ifzT kD1 (tagT 7 5 (pair trueST eB01)) (tagT 7 5 (pair eD1 eBD1)))) =ₒ
      ifzT flB2 trueIT
        (ifzT (sub flB2 (lit 1))
          (ifzT kD2 (tagT 7 5 (pair (ElT encA eD2) (ElT encA eB02))) (tagT 7 5 (pair eD2 (ElT encA eBD2))))
          (ifzT kD2 (tagT 7 5 (pair trueST eB02)) (tagT 7 5 (pair eD2 eBD2))))) :=
  erT_forallE_congr hflB1 hflB2 hkD1 hkD2 heD1 heD2 heB01 heB02 heBD1 heBD2 eflB ekD eeD eeB0 eeBD

private theorem oerT_proj_congr {s i fl1 fl2 ee1 ee2 : VExpr}
    (hs : Tm env Γ s) (hi : Tm env Γ i)
    (efl : Thm env Γ (fl1 =ₒ fl2)) (eee : Thm env Γ (ee1 =ₒ ee2))
    (hfl1 : Tm env Γ fl1 := by otype) (hfl2 : Tm env Γ fl2 := by otype)
    (hee1 : Tm env Γ ee1 := by otype) (hee2 : Tm env Γ ee2 := by otype) :
    Thm env Γ (ifzT fl1 trueIT (tagT 7 6 (pair s (pair i ee1))) =ₒ
      ifzT fl2 trueIT (tagT 7 6 (pair s (pair i ee2)))) :=
  erT_proj_congr hs hi hfl1 hfl2 hee1 hee2 efl eee

private theorem liftT_erT_proj_rhs {s i fl ee j : VExpr}
    (hs : Tm env Γ s) (hi : Tm env Γ i) (hfl : Tm env Γ fl) (hee : Tm env Γ ee) (hj : Tm env Γ j) :
    Thm env Γ (liftT (lit 1) (ifzT fl trueIT (tagT 7 6 (pair s (pair i ee)))) j =ₒ
      ifzT fl trueIT (tagT 7 6 (pair s (pair i (liftT (lit 1) ee j))))) := by
  have h1 := liftT_ifzT (litTy 1) hfl trueITTy (by otype : Tm env Γ (tagT 7 6 (pair s (pair i ee)))) hj
  have h2 := ifzT_congr_a hfl (by otype : Tm env Γ (liftT (lit 1) trueIT j)) trueITTy
    (by otype : Tm env Γ (liftT (lit 1) (tagT 7 6 (pair s (pair i ee))) j)) (liftT_trueIT (litTy 1) hj)
  have h3 := ifzT_congr_b hfl trueITTy (by otype : Tm env Γ (liftT (lit 1) (tagT 7 6 (pair s (pair i ee))) j))
    (by otype : Tm env Γ (tagT 7 6 (pair s (pair i (liftT (lit 1) ee j))))) (liftT_proj (litTy 1) hs hi hee hj)
  exact otrans h1 (otrans h2 h3)

private theorem instT_erT_proj_rhs {s i fl ee a j : VExpr}
    (hs : Tm env Γ s) (hi : Tm env Γ i) (hfl : Tm env Γ fl) (hee : Tm env Γ ee)
    (ha : Tm env Γ a) (hj : Tm env Γ j) :
    Thm env Γ (instT (ifzT fl trueIT (tagT 7 6 (pair s (pair i ee)))) a j =ₒ
      ifzT fl trueIT (tagT 7 6 (pair s (pair i (instT ee a j))))) := by
  have h1 := instT_ifzT hfl trueITTy (by otype : Tm env Γ (tagT 7 6 (pair s (pair i ee)))) ha hj
  have h2 := ifzT_congr_a hfl (by otype : Tm env Γ (instT trueIT a j)) trueITTy
    (by otype : Tm env Γ (instT (tagT 7 6 (pair s (pair i ee))) a j)) (instT_trueIT ha hj)
  have h3 := ifzT_congr_b hfl trueITTy (by otype : Tm env Γ (instT (tagT 7 6 (pair s (pair i ee))) a j))
    (by otype : Tm env Γ (tagT 7 6 (pair s (pair i (instT ee a j))))) (instT_proj hs hi hee ha hj)
  exact otrans h1 (otrans h2 h3)

/-- Extensionality of `erT` in the level context `γ`. -/
theorem erT_ext (encA : Nat) :
    Thm env [] (∀ₒ e, ∀ₒ γ₁, ∀ₒ γ₂,
      (∀ₒ i, nthLvlT i γ₁ =ₒ nthLvlT i γ₂) →ₒ erT encA e γ₁ =ₒ erT encA e γ₂) := by
  have agree_cons : ∀ {Δ : List VExpr} {k1 k2 γ1 γ2 : VExpr},
      Tm env Δ k1 → Tm env Δ k2 → Tm env Δ γ1 → Tm env Δ γ2 →
      Thm env Δ (k1 =ₒ k2) →
      Thm env Δ (∀ₒ i, nthLvlT i γ1.lift =ₒ nthLvlT i γ2.lift) →
      Thm env Δ (∀ₒ i, nthLvlT i (S (pair k1 γ1)).lift =ₒ nthLvlT i (S (pair k2 γ2)).lift) := by
    intro Δ k1 k2 γ1 γ2 hk1 hk2 hγ1 hγ2 ek hag
    ointro_c
    refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
    · ointro_c hi0
      have ek2 := (ek.weak (A := nat)).weak (A := .bvar 0 =ₒ zero); onorm_c at ek2
      orw_ [hi0, nthLvlT_zero_cons (by otype) (by otype), nthLvlT_zero_cons (by otype) (by otype), ek2]
    · ointro_c; ointro_c hiS
      have hag2 := ((hag.weak (A := nat)).weak (A := nat)).weak (A := .bvar 1 =ₒ S (.bvar 0)); onorm_c at hag2
      have s := Thm.allE hag2 (by otype : Tm env _ (.bvar 1)); onorm_c at s
      orw_ [hiS, nthLvlT_succ_cons (by otype) (by otype) (by otype),
            nthLvlT_succ_cons (by otype) (by otype) (by otype), s]
  have useFl : ∀ {Δ : List VExpr} {e γ1 γ2 : VExpr},
      Tm env Δ e → Tm env Δ γ1 → Tm env Δ γ2 →
      Thm env Δ (∀ₒ i, nthLvlT i γ1.lift =ₒ nthLvlT i γ2.lift) →
      Thm env Δ (flevelT e γ1 =ₒ flevelT e γ2) := by
    intro Δ e γ1 γ2 he hγ1 hγ2 hag
    have h := (flevelT_ext (env := env)).weak0 (Γ := Δ)
    have s := Thm.allE (Thm.allE (Thm.allE h he) hγ1) hγ2; onorm_c at s
    exact s.mp hag
  refine expr_ind (P := ∀ₒ γ₁, ∀ₒ γ₂,
      (∀ₒ i, nthLvlT i γ₁ =ₒ nthLvlT i γ₂) →ₒ erT encA (.bvar 2) γ₁ =ₒ erT encA (.bvar 2) γ₂)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- bvar
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c hag
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hag
    have s := Thm.allE hag (by otype : Tm env Γc (.bvar 3)); onorm_c at s
    have h1 := erT_bvar_mul (encA := encA) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have h2 := erT_bvar_mul (encA := encA) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 1))
    have hmid := ifzT_congr_c (by otype) (by otype) trueITTy (by otype : Tm env Γc (mul (lit 7) (.bvar 3))) s
    exact otrans h1
      (otrans hmid (osymm h2))
  · -- sort
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h
    have h1 := erT_sort (encA := encA) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have h2 := erT_sort (encA := encA) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 1))
    exact otrans h1 (osymm h2)
  · -- const
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h
    have h1 := erT_const_raw (encA := encA) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have h2 := erT_const_raw (encA := encA) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 1))
    exact otrans h1 (osymm h2)
  · -- app
    onorm_c; ointro_c; ointro_c; ointro_c ihf; ointro_c iha; ointro_c; ointro_c; ointro_c hag
    olift_c ihf; olift_c iha
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hag
    have sf := Thm.allE (Thm.allE ihf (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at sf
    have sa := Thm.allE (Thm.allE iha (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at sa
    have hf := useFl (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) hag
    have h1 := erT_app (encA := encA) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 2))
    have h2 := erT_app (encA := encA) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 1))
    have hmid := oerT_app_congr hf (sf.mp hag) (sa.mp hag)
    exact otrans h1
      (otrans hmid (osymm h2))
  · -- lam
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihb; ointro_c; ointro_c; ointro_c hag
    olift_c ihD; olift_c ihb
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hag
    have sD := Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at sD
    have hflD := useFl (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) hag
    have hkD : Thm env Γc (sub (flevelT (.bvar 6) (.bvar 2)) (lit 1) =ₒ sub (flevelT (.bvar 6) (.bvar 1)) (lit 1)) := by
      have hc := ocongr (sub (.bvar 0) (lit 1)) hflD
      simpa only [obj_simp, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] using hc
    have hag0 := agree_cons Obj.zeroTy Obj.zeroTy (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) (Thm.refl Obj.zeroTy) hag
    have hagD := agree_cons (by otype : Tm env Γc (sub (flevelT (.bvar 6) (.bvar 2)) (lit 1)))
      (by otype : Tm env Γc (sub (flevelT (.bvar 6) (.bvar 1)) (lit 1)))
      (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) hkD hag
    have hflb := useFl (by otype : Tm env Γc (.bvar 5))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 6) (.bvar 2)) (lit 1)) (.bvar 2))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 6) (.bvar 1)) (lit 1)) (.bvar 1)))) hagD
    onorm_c at hag0 hagD
    have sb0 := Thm.allE (Thm.allE ihb (by otype : Tm env Γc (S (pair zero (.bvar 2))))) (by otype : Tm env Γc (S (pair zero (.bvar 1)))); onorm_c at sb0
    have sbD := Thm.allE (Thm.allE ihb (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 6) (.bvar 2)) (lit 1)) (.bvar 2)))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 6) (.bvar 1)) (lit 1)) (.bvar 1)))); onorm_c at sbD
    have h1 := erT_lam (encA := encA) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 2))
    have h2 := erT_lam (encA := encA) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 1))
    have hmid := oerT_lam_congr hflb hkD (sD.mp hag) (sb0.mp hag0) (sbD.mp hagD)
    exact otrans h1
      (otrans hmid (osymm h2))
  · -- forallE
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c hag
    olift_c ihD; olift_c ihB
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hag
    have sD := Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at sD
    have hflD := useFl (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) hag
    have hkD : Thm env Γc (sub (flevelT (.bvar 6) (.bvar 2)) (lit 1) =ₒ sub (flevelT (.bvar 6) (.bvar 1)) (lit 1)) := by
      have hc := ocongr (sub (.bvar 0) (lit 1)) hflD
      simpa only [obj_simp, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] using hc
    have hag0 := agree_cons Obj.zeroTy Obj.zeroTy (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) (Thm.refl Obj.zeroTy) hag
    have hagD := agree_cons (by otype : Tm env Γc (sub (flevelT (.bvar 6) (.bvar 2)) (lit 1)))
      (by otype : Tm env Γc (sub (flevelT (.bvar 6) (.bvar 1)) (lit 1)))
      (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) hkD hag
    have hflB := useFl (by otype : Tm env Γc (.bvar 5))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 6) (.bvar 2)) (lit 1)) (.bvar 2))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 6) (.bvar 1)) (lit 1)) (.bvar 1)))) hagD
    onorm_c at hag0 hagD
    have sB0 := Thm.allE (Thm.allE ihB (by otype : Tm env Γc (S (pair zero (.bvar 2))))) (by otype : Tm env Γc (S (pair zero (.bvar 1)))); onorm_c at sB0
    have sBD := Thm.allE (Thm.allE ihB (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 6) (.bvar 2)) (lit 1)) (.bvar 2)))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 6) (.bvar 1)) (lit 1)) (.bvar 1)))); onorm_c at sBD
    have h1 := erT_forallE (encA := encA) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 2))
    have h2 := erT_forallE (encA := encA) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 1))
    have hmid := oerT_forallE_congr encA hflB hkD (sD.mp hag) (sB0.mp hag0) (sBD.mp hagD)
    exact otrans h1
      (otrans hmid (osymm h2))
  · -- proj
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ihe; ointro_c; ointro_c; ointro_c hag
    olift_c ihe
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hag
    have se := Thm.allE (Thm.allE ihe (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at se
    have hfle := useFl (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) hag
    have h1 := erT_proj (encA := encA) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 2))
    have h2 := erT_proj (encA := encA) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 1))
    have hmid := oerT_proj_congr (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) hfle (se.mp hag)
    exact otrans h1
      (otrans hmid (osymm h2))

theorem erT_zero_pad {encA : Nat} {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (erT encA e (S (pair zero zero)) =ₒ erT encA e zero) := by
  have h := (erT_ext (env := env) encA).weak0 (Γ := Γ)
  have s := Thm.allE (Thm.allE (Thm.allE h he) (by otype : Tm env Γ (S (pair zero zero)))) Obj.zeroTy
  onorm_c at s
  refine s.mp ?_
  ointro_c
  refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
  · ointro_c hi0; orw_ [hi0, nthLvlT_zero_cons Obj.zeroTy Obj.zeroTy, nthLvlT_zero_zero]
  · ointro_c; ointro_c hiS
    orw_ [hiS, nthLvlT_succ_cons (by otype) Obj.zeroTy Obj.zeroTy, nthLvlT_any_zero (by otype), nthLvlT_succ_zero (by otype)]

/-! ### Commutation of `erT` with `liftT` and `instT` (for closed `A`) -/

theorem erT_lift1 {A : VExpr} (hAc : A.ClosedN 0) :
    Thm env [] (∀ₒ e, ∀ₒ k, ∀ₒ j, ∀ₒ γ,
      erT (encExpr A) (liftT (lit 1) e j) (insLvlT k j γ) =ₒ liftT (lit 1) (erT (encExpr A) e γ) j) := by
  have useFl : ∀ {Δ : List VExpr} {e k j γ : VExpr},
      Tm env Δ e → Tm env Δ k → Tm env Δ j → Tm env Δ γ →
      Thm env Δ (flevelT (liftT (lit 1) e j) (insLvlT k j γ) =ₒ flevelT e γ) := by
    intro Δ e k j γ he hk hj hγ
    have h := (flevelT_lift1 (env := env)).weak0 (Γ := Δ)
    have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE h he) hk) hj) hγ; onorm_c at s; exact s
  refine expr_ind (P := ∀ₒ k, ∀ₒ j, ∀ₒ γ,
      erT (encExpr A) (liftT (lit 1) (.bvar 3) j) (insLvlT k j γ) =ₒ liftT (lit 1) (erT (encExpr A) (.bvar 3) γ) j)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- bvar
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    refine Thm.disjEH (by otype) (by otype) (by otype)
      (lt_or_ge (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 1)))
      (fun hlt => by
        onorm_c at hlt ⊢
        have hnth := (nthLvlT_insLvlT_lt (env := env)).weak0 (Γ := (.bvar 3 <ₒ .bvar 1) :: [nat, nat, nat, nat])
        have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE hnth (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 1))
        onorm_c at s
        orw_ [liftT_bvar_lt (litTy 1) (by otype) (by otype) hlt,
              erT_bvar_mul (by otype) (by otype), erT_bvar_mul (by otype) (by otype),
              s.mp hlt, liftT_ifzT (litTy 1) (by otype) trueITTy (by otype) (by otype),
              liftT_trueIT (litTy 1) (by otype), liftT_bvar_lt (litTy 1) (by otype) (by otype) hlt])
      (fun hle => by
        onorm_c at hle ⊢
        have hnth := (nthLvlT_insLvlT_ge (env := env)).weak0 (Γ := (.bvar 1 ≤ₒ .bvar 3) :: [nat, nat, nat, nat])
        have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE hnth (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 1))
        onorm_c at s
        orw_ [liftT_bvar_ge (litTy 1) (by otype) (by otype) hle, add_one_eq_succ,
              erT_bvar_mul (by otype) (by otype), erT_bvar_mul (by otype) (by otype),
              s.mp hle, liftT_ifzT (litTy 1) (by otype) trueITTy (by otype) (by otype),
              liftT_trueIT (litTy 1) (by otype), liftT_bvar_ge (litTy 1) (by otype) (by otype) hle, add_one_eq_succ])
  · -- sort
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_sort (litTy 1) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 1)),
          erT_sort (by otype) (by otype), erT_sort (by otype) (by otype),
          liftT_sort (litTy 1) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 1))]
  · -- const
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_const (litTy 1) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 1)),
          erT_const_raw (by otype) (by otype), erT_const_raw (by otype) (by otype),
          liftT_ifzT (litTy 1) (by otype) trueITTy (by otype) (by otype),
          liftT_trueIT (litTy 1) (by otype), liftT_const (litTy 1) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 1))]
  · -- app
    onorm_c; ointro_c; ointro_c; ointro_c ihf; ointro_c iha; ointro_c; ointro_c; ointro_c
    olift_c ihf; olift_c iha
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ihf
    have sf := Thm.allE (Thm.allE (Thm.allE ihf (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1))) (by otype : Tm env Γc (.bvar 0)); onorm_c at sf
    have sa := Thm.allE (Thm.allE (Thm.allE iha (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1))) (by otype : Tm env Γc (.bvar 0)); onorm_c at sa
    have hf := useFl (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) (by otype : Tm env Γc (.bvar 0))
    orw_ [liftT_app (litTy 1) (by otype) (by otype) (by otype),
          erT_app (by otype) (by otype) (by otype), erT_app (by otype) (by otype) (by otype),
          hf, sf, sa,
          liftT_ifzT (litTy 1) (by otype) trueITTy (by otype) (by otype),
          liftT_trueIT (litTy 1) (by otype), liftT_app (litTy 1) (by otype) (by otype) (by otype)]
  · -- lam
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihb; ointro_c; ointro_c; ointro_c
    olift_c ihD; olift_c ihb
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ihD
    have sD := Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1))) (by otype : Tm env Γc (.bvar 0)); onorm_c at sD
    have sb0 := Thm.allE (Thm.allE (Thm.allE ihb (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (S (.bvar 1))))
      (by otype : Tm env Γc (S (pair zero (.bvar 0)))); onorm_c at sb0
    have sbD := Thm.allE (Thm.allE (Thm.allE ihb (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (S (.bvar 1))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0)))); onorm_c at sbD
    have hflD := useFl (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) (by otype : Tm env Γc (.bvar 0))
    have hflb := useFl (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (S (.bvar 1)))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0))))
    have hkD : Thm env Γc (sub (flevelT (ev liftC [lit 1, .bvar 6, .bvar 1]) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0))) (lit 1) =ₒ
        sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) := by
      have hc := ocongr (sub (.bvar 0) (lit 1)) hflD
      simpa only [obj_simp, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] using hc
    have hins0 := insLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) Obj.zeroTy (by otype : Tm env Γc (.bvar 0))
    have hinsD := insLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1))
      (by otype : Tm env Γc (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1))) (by otype : Tm env Γc (.bvar 0))
    have hγD : Thm env Γc (S (pair (sub (flevelT (ev liftC [lit 1, .bvar 6, .bvar 1]) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0))) (lit 1)) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0))) =ₒ
        insLvlT (.bvar 2) (S (.bvar 1)) (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0)))) := by
      have hc := ocongr (S (pair (.bvar 0) (insLvlT (.bvar 3) (.bvar 2) (.bvar 1)))) hkD
      simp only [obj_simp, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hc
      exact otrans hc (osymm hinsD)
    have hflb' : Thm env Γc (flevelT (ev liftC [lit 1, .bvar 5, S (.bvar 1)]) (S (pair (sub (flevelT (ev liftC [lit 1, .bvar 6, .bvar 1]) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0))) (lit 1)) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0)))) =ₒ
        flevelT (.bvar 5) (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0)))) := by
      have hc := ocongr (flevelT (ev liftC [lit 1, .bvar 6, S (.bvar 2)]) (.bvar 0)) hγD
      simp only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hc
      exact otrans hc hflb
    have sb0' : Thm env Γc (erT (encExpr A) (ev liftC [lit 1, .bvar 5, S (.bvar 1)]) (S (pair zero (insLvlT (.bvar 2) (.bvar 1) (.bvar 0)))) =ₒ
        ev liftC [lit 1, erT (encExpr A) (.bvar 5) (S (pair zero (.bvar 0))), S (.bvar 1)]) := by
      have hc := ocongr (erT (encExpr A) (ev liftC [lit 1, .bvar 6, S (.bvar 2)]) (.bvar 0)) (osymm hins0)
      simp only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hc
      exact otrans hc sb0
    have sbD' : Thm env Γc (erT (encExpr A) (ev liftC [lit 1, .bvar 5, S (.bvar 1)]) (S (pair (sub (flevelT (ev liftC [lit 1, .bvar 6, .bvar 1]) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0))) (lit 1)) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0)))) =ₒ
        ev liftC [lit 1, erT (encExpr A) (.bvar 5) (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0))), S (.bvar 1)]) := by
      have hc := ocongr (erT (encExpr A) (ev liftC [lit 1, .bvar 6, S (.bvar 2)]) (.bvar 0)) hγD
      simp only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hc
      exact otrans hc sbD
    have hlif := liftT_lam (litTy 1) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 1))
    have hc0 : Thm env Γc (erT (encExpr A) (ev liftC [lit 1, tagT 7 4 (pair (.bvar 6) (.bvar 5)), .bvar 1]) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0)) =ₒ
        erT (encExpr A) (tagT 7 4 (pair (ev liftC [lit 1, .bvar 6, .bvar 1]) (ev liftC [lit 1, .bvar 5, S (.bvar 1)]))) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0))) := by
      have hc := ocongr (erT (encExpr A) (.bvar 0) (insLvlT (.bvar 3) (.bvar 2) (.bvar 1))) hlif
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hc1 := erT_lam (encA := encExpr A) (by otype : Tm env Γc (ev liftC [lit 1, .bvar 6, .bvar 1]))
      (by otype : Tm env Γc (ev liftC [lit 1, .bvar 5, S (.bvar 1)])) (by otype : Tm env Γc (insLvlT (.bvar 2) (.bvar 1) (.bvar 0)))
    have hmid := oerT_lam_congr hflb' hkD sD sb0' sbD'
    have hc2 := liftT_erT_lam_rhs (by otype : Tm env Γc (flevelT (.bvar 5) (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0)))))
      (by otype : Tm env Γc (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 6) (.bvar 0)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 5) (S (pair zero (.bvar 0)))))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 5) (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0)))))
      (by otype : Tm env Γc (.bvar 1))
    have herR := erT_lam (encA := encExpr A) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 0))
    have hc3 : Thm env Γc (ev liftC [lit 1, erT (encExpr A) (tagT 7 4 (pair (.bvar 6) (.bvar 5))) (.bvar 0), .bvar 1] =ₒ
        ev liftC [lit 1, ifzT (flevelT (.bvar 5) (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0)))) trueIT
          (ifzT (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1))
            (tagT 7 4 (pair trueST (erT (encExpr A) (.bvar 5) (S (pair zero (.bvar 0))))))
            (tagT 7 4 (pair (erT (encExpr A) (.bvar 6) (.bvar 0)) (erT (encExpr A) (.bvar 5) (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0))))))), .bvar 1]) := by
      have hc := ocongr (ev liftC [lit 1, .bvar 0, .bvar 2]) herR
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    exact otrans hc0
      (otrans hc1
        (otrans hmid
          (otrans (osymm hc2) (osymm hc3))))
  · -- forallE
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c
    olift_c ihD; olift_c ihB
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ihD
    have sD := Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1))) (by otype : Tm env Γc (.bvar 0)); onorm_c at sD
    have sB0 := Thm.allE (Thm.allE (Thm.allE ihB (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (S (.bvar 1))))
      (by otype : Tm env Γc (S (pair zero (.bvar 0)))); onorm_c at sB0
    have sBD := Thm.allE (Thm.allE (Thm.allE ihB (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (S (.bvar 1))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0)))); onorm_c at sBD
    have hflD := useFl (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) (by otype : Tm env Γc (.bvar 0))
    have hflB := useFl (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (S (.bvar 1)))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0))))
    have hkD : Thm env Γc (sub (flevelT (ev liftC [lit 1, .bvar 6, .bvar 1]) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0))) (lit 1) =ₒ
        sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) := by
      have hc := ocongr (sub (.bvar 0) (lit 1)) hflD
      simpa only [obj_simp, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] using hc
    have hins0 := insLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) Obj.zeroTy (by otype : Tm env Γc (.bvar 0))
    have hinsD := insLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1))
      (by otype : Tm env Γc (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1))) (by otype : Tm env Γc (.bvar 0))
    have hγD : Thm env Γc (S (pair (sub (flevelT (ev liftC [lit 1, .bvar 6, .bvar 1]) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0))) (lit 1)) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0))) =ₒ
        insLvlT (.bvar 2) (S (.bvar 1)) (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0)))) := by
      have hc := ocongr (S (pair (.bvar 0) (insLvlT (.bvar 3) (.bvar 2) (.bvar 1)))) hkD
      simp only [obj_simp, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hc
      exact otrans hc (osymm hinsD)
    have hflB' : Thm env Γc (flevelT (ev liftC [lit 1, .bvar 5, S (.bvar 1)]) (S (pair (sub (flevelT (ev liftC [lit 1, .bvar 6, .bvar 1]) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0))) (lit 1)) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0)))) =ₒ
        flevelT (.bvar 5) (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0)))) := by
      have hc := ocongr (flevelT (ev liftC [lit 1, .bvar 6, S (.bvar 2)]) (.bvar 0)) hγD
      simp only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hc
      exact otrans hc hflB
    have sB0' : Thm env Γc (erT (encExpr A) (ev liftC [lit 1, .bvar 5, S (.bvar 1)]) (S (pair zero (insLvlT (.bvar 2) (.bvar 1) (.bvar 0)))) =ₒ
        ev liftC [lit 1, erT (encExpr A) (.bvar 5) (S (pair zero (.bvar 0))), S (.bvar 1)]) := by
      have hc := ocongr (erT (encExpr A) (ev liftC [lit 1, .bvar 6, S (.bvar 2)]) (.bvar 0)) (osymm hins0)
      simp only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hc
      exact otrans hc sB0
    have sBD' : Thm env Γc (erT (encExpr A) (ev liftC [lit 1, .bvar 5, S (.bvar 1)]) (S (pair (sub (flevelT (ev liftC [lit 1, .bvar 6, .bvar 1]) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0))) (lit 1)) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0)))) =ₒ
        ev liftC [lit 1, erT (encExpr A) (.bvar 5) (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0))), S (.bvar 1)]) := by
      have hc := ocongr (erT (encExpr A) (ev liftC [lit 1, .bvar 6, S (.bvar 2)]) (.bvar 0)) hγD
      simp only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hc
      exact otrans hc sBD
    have hlif := liftT_forallE (litTy 1) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 1))
    have hc0 : Thm env Γc (erT (encExpr A) (ev liftC [lit 1, tagT 7 5 (pair (.bvar 6) (.bvar 5)), .bvar 1]) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0)) =ₒ
        erT (encExpr A) (tagT 7 5 (pair (ev liftC [lit 1, .bvar 6, .bvar 1]) (ev liftC [lit 1, .bvar 5, S (.bvar 1)]))) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0))) := by
      have hc := ocongr (erT (encExpr A) (.bvar 0) (insLvlT (.bvar 3) (.bvar 2) (.bvar 1))) hlif
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hc1 := erT_forallE (encA := encExpr A) (by otype : Tm env Γc (ev liftC [lit 1, .bvar 6, .bvar 1]))
      (by otype : Tm env Γc (ev liftC [lit 1, .bvar 5, S (.bvar 1)])) (by otype : Tm env Γc (insLvlT (.bvar 2) (.bvar 1) (.bvar 0)))
    have hmid := oerT_forallE_congr (encExpr A) hflB' hkD sD sB0' sBD'
    have hc2 := liftT_erT_forallE_rhs hAc (by otype : Tm env Γc (flevelT (.bvar 5) (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0)))))
      (by otype : Tm env Γc (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 6) (.bvar 0)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 5) (S (pair zero (.bvar 0)))))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 5) (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0)))))
      (by otype : Tm env Γc (.bvar 1))
    have herR := erT_forallE (encA := encExpr A) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 0))
    have hc3 : Thm env Γc (ev liftC [lit 1, erT (encExpr A) (tagT 7 5 (pair (.bvar 6) (.bvar 5))) (.bvar 0), .bvar 1] =ₒ
        ev liftC [lit 1, ifzT (flevelT (.bvar 5) (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0)))) trueIT
          (ifzT (sub (flevelT (.bvar 5) (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0)))) (lit 1))
            (ifzT (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1))
              (tagT 7 5 (pair (ElT (encExpr A) (erT (encExpr A) (.bvar 6) (.bvar 0))) (ElT (encExpr A) (erT (encExpr A) (.bvar 5) (S (pair zero (.bvar 0)))))))
              (tagT 7 5 (pair (erT (encExpr A) (.bvar 6) (.bvar 0)) (ElT (encExpr A) (erT (encExpr A) (.bvar 5) (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0))))))))
            (ifzT (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1))
              (tagT 7 5 (pair trueST (erT (encExpr A) (.bvar 5) (S (pair zero (.bvar 0))))))
              (tagT 7 5 (pair (erT (encExpr A) (.bvar 6) (.bvar 0)) (erT (encExpr A) (.bvar 5) (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0)))))))), .bvar 1]) := by
      have hc := ocongr (ev liftC [lit 1, .bvar 0, .bvar 2]) herR
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    exact otrans hc0
      (otrans hc1
        (otrans hmid
          (otrans (osymm hc2) (osymm hc3))))
  · -- proj
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ihe; ointro_c; ointro_c; ointro_c
    olift_c ihe
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ihe
    have se := Thm.allE (Thm.allE (Thm.allE ihe (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1))) (by otype : Tm env Γc (.bvar 0)); onorm_c at se
    have hfle := useFl (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) (by otype : Tm env Γc (.bvar 0))
    have hlif := liftT_proj (litTy 1) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 1))
    have hc0 : Thm env Γc (erT (encExpr A) (liftT (lit 1) (tagT 7 6 (pair (.bvar 6) (pair (.bvar 5) (.bvar 4)))) (.bvar 1)) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0)) =ₒ
        erT (encExpr A) (tagT 7 6 (pair (.bvar 6) (pair (.bvar 5) (liftT (lit 1) (.bvar 4) (.bvar 1))))) (insLvlT (.bvar 2) (.bvar 1) (.bvar 0))) := by
      have hc := ocongr (erT (encExpr A) (.bvar 0) (insLvlT (.bvar 3) (.bvar 2) (.bvar 1))) hlif
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hc1 := erT_proj (encA := encExpr A) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5))
      (by otype : Tm env Γc (liftT (lit 1) (.bvar 4) (.bvar 1))) (by otype : Tm env Γc (insLvlT (.bvar 2) (.bvar 1) (.bvar 0)))
    have hmid := oerT_proj_congr (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) hfle se
    have hc2 := liftT_erT_proj_rhs (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5))
      (by otype : Tm env Γc (flevelT (.bvar 4) (.bvar 0))) (by otype : Tm env Γc (erT (encExpr A) (.bvar 4) (.bvar 0)))
      (by otype : Tm env Γc (.bvar 1))
    have herR := erT_proj (encA := encExpr A) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5))
      (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 0))
    have hc3 : Thm env Γc (liftT (lit 1) (erT (encExpr A) (tagT 7 6 (pair (.bvar 6) (pair (.bvar 5) (.bvar 4)))) (.bvar 0)) (.bvar 1) =ₒ
        liftT (lit 1) (ifzT (flevelT (.bvar 4) (.bvar 0)) trueIT (tagT 7 6 (pair (.bvar 6) (pair (.bvar 5) (erT (encExpr A) (.bvar 4) (.bvar 0)))))) (.bvar 1)) := by
      have hc := ocongr (liftT (lit 1) (.bvar 0) (.bvar 2)) herR
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    exact otrans hc0 (otrans hc1 (otrans hmid (otrans (osymm hc2) (osymm hc3))))

theorem erT_lift1_zero {A : VExpr} (hAc : A.ClosedN 0) {e k γ : VExpr}
    (he : Tm env Γ e) (hk : Tm env Γ k) (hγ : Tm env Γ γ) :
    Thm env Γ (erT (encExpr A) (liftT (lit 1) e zero) (S (pair k γ)) =ₒ
      liftT (lit 1) (erT (encExpr A) e γ) zero) := by
  have h := (erT_lift1 (env := env) hAc).weak0 (Γ := Γ)
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE h he) hk) Obj.zeroTy) hγ; onorm_c at s
  orw_ [insLvlT_zero hk hγ] at s; exact s

theorem erT_lift_zero {A : VExpr} (hAc : A.ClosedN 0) :
    Thm env [] (∀ₒ n, ∀ₒ e, ∀ₒ γ,
      erT (encExpr A) (liftT n e zero) γ =ₒ liftT n (erT (encExpr A) e (dropLvlT n γ)) zero) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c
    orw_ [liftT_zero_n (by otype) Obj.zeroTy, dropLvlT_zero (by otype), liftT_zero_n (by otype) Obj.zeroTy]
  · onorm_c; ointro_c ih; ointro_c; ointro_c
    have ihw := (ih.weak (A := nat)).weak (A := nat); onorm_c at ihw
    have habs : ∀ {Δ : List VExpr} {n e : VExpr}, Tm env Δ n → Tm env Δ e →
        Thm env Δ (liftT (lit 1) (liftT n e zero) zero =ₒ liftT (S n) e zero) := fun hn he =>
      liftT_liftT_absorb hn he Obj.zeroTy Obj.zeroTy (zero_le Obj.zeroTy) (zero_le (by otype))
    refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
    · ointro_c hγ0
      let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) hγ0
      have s := Thm.allE (Thm.allE (ihw.weak (A := .bvar 0 =ₒ zero)) (by otype : Tm env Γ0 (.bvar 2))) Obj.zeroTy
      onorm_c at s
      have hsp := osymm (habs (by otype : Tm env Γ0 (.bvar 4)) (by otype : Tm env Γ0 (.bvar 2)))
      have hpad := erT_zero_pad (encA := encExpr A) (by otype : Tm env Γ0 (liftT (lit 1) (liftT (.bvar 4) (.bvar 2) zero) zero))
      orw_ [erT_lift1_zero hAc (by otype : Tm env Γ0 (liftT (.bvar 4) (.bvar 2) zero)) Obj.zeroTy Obj.zeroTy] at hpad
      orw_ [hγ0, hsp, osymm hpad, s,
            habs (by otype : Tm env Γ0 (.bvar 4)) (by otype : Tm env Γ0 (erT (encExpr A) (.bvar 2) (dropLvlT (.bvar 4) zero))),
            dropLvlT_any_zero (by otype), dropLvlT_succ_zero (by otype)]
    · ointro_c; ointro_c hγS
      let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hγS
      have s := Thm.allE (Thm.allE ((ihw.weak (A := nat)).weak (A := .bvar 1 =ₒ S (.bvar 0))) (by otype : Tm env Γ1 (.bvar 3))) (by otype : Tm env Γ1 (snd (.bvar 1)))
      onorm_c at s
      have hsp := osymm (habs (by otype : Tm env Γ1 (.bvar 5)) (by otype : Tm env Γ1 (.bvar 3)))
      have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
      orw_ [hsp, hγp, erT_lift1_zero hAc (by otype) (by otype) (by otype), s,
            habs (by otype : Tm env Γ1 (.bvar 5)) (by otype : Tm env Γ1 (erT (encExpr A) (.bvar 3) (dropLvlT (.bvar 5) (snd (.bvar 1))))),
            dropLvlT_succ_cons (by otype) (by otype) (by otype)]

set_option maxHeartbeats 2000000 in
/-- Unconditional commutation of `erT` with substitution `instT e a j` under `delLvlT j γ`. -/
theorem erT_inst_comm {A : VExpr} (hAc : A.ClosedN 0) :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ j, ∀ₒ γ,
      nthLvlT j γ =ₒ flevelT a (FriedmanObj.tlL (dropLvlT j γ)) →ₒ
      erT (encExpr A) (instT e a j) (delLvlT j γ) =ₒ
        instT (erT (encExpr A) e γ) (erT (encExpr A) a (FriedmanObj.tlL (dropLvlT j γ))) j) := by
  have useFl : ∀ {Δ : List VExpr} {e a j γ : VExpr},
      Tm env Δ e → Tm env Δ a → Tm env Δ j → Tm env Δ γ →
      Thm env Δ (nthLvlT j γ =ₒ flevelT a (FriedmanObj.tlL (dropLvlT j γ))) →
      Thm env Δ (flevelT (instT e a j) (delLvlT j γ) =ₒ flevelT e γ) := by
    intro Δ e a j γ he ha hj hγ hpre
    have h := (flevelT_instT (env := env)).weak0 (Γ := Δ)
    have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE h he) ha) hj) hγ; onorm_c at s
    exact s.mp hpre
  refine expr_ind (P := ∀ₒ a, ∀ₒ j, ∀ₒ γ,
      nthLvlT j γ =ₒ flevelT a (FriedmanObj.tlL (dropLvlT j γ)) →ₒ
      erT (encExpr A) (instT (.bvar 3) a j) (delLvlT j γ) =ₒ
        instT (erT (encExpr A) (.bvar 3) γ) (erT (encExpr A) a (FriedmanObj.tlL (dropLvlT j γ))) j)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- bvar
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c ha_fl
    -- ctx: 0: ha_fl, 1: γ, 2: j, 3: a, 4: i
    let Γ0 : List VExpr := [nthLvlT (.bvar 1) (.bvar 0) =ₒ flevelT (.bvar 2) (FriedmanObj.tlL (dropLvlT (.bvar 1) (.bvar 0))), nat, nat, nat, nat]
    refine Thm.disjEH (by otype) (by otype) (by otype)
      (lt_or_ge (by otype : Tm env Γ0 (.bvar 4)) (by otype : Tm env Γ0 (.bvar 2)))
      (fun hlt => by
        onorm_c at hlt ⊢
        let Γ1 := (.bvar 4 <ₒ .bvar 2) :: Γ0
        have hnth := (nthLvlT_delLvlT_lt (env := env)).weak0 (Γ := Γ1)
        have s := Thm.allE (Thm.allE (Thm.allE hnth (by otype : Tm env Γ1 (.bvar 3))) (by otype : Tm env Γ1 (.bvar 5))) (by otype : Tm env Γ1 (.bvar 2))
        onorm_c at s
        orw_ [instT_bvar_lt (by otype) (by otype) (by otype) hlt,
              erT_bvar_mul (by otype) (by otype), erT_bvar_mul (by otype) (by otype),
              s.mp hlt, instT_ifzT (by otype) trueITTy (by otype) (by otype) (by otype),
              instT_trueIT (by otype) (by otype), instT_bvar_lt (by otype) (by otype) (by otype) hlt])
      (fun hle => by
        onorm_c at hle ⊢
        let Γ1 := (.bvar 2 ≤ₒ .bvar 4) :: Γ0
        refine Thm.disjEH (by otype) (by otype) (by otype)
          (eq_or_lt_of_le (by otype : Tm env Γ1 (.bvar 3)) (by otype : Tm env Γ1 (.bvar 5)) hle)
          (fun heq => by
            onorm_c at heq ⊢
            let Γ2 := (.bvar 3 =ₒ .bvar 5) :: Γ1
            have ha2 := (ha_fl.weak (A := .bvar 2 ≤ₒ .bvar 4)).weak (A := .bvar 3 =ₒ .bvar 5); onorm_c at ha2
            have hlf := (erT_lift_zero (env := env) hAc).weak0 (Γ := Γ2)
            have sl := Thm.allE (Thm.allE (Thm.allE hlf (by otype : Tm env Γ2 (.bvar 4))) (by otype : Tm env Γ2 (.bvar 5)))
              (by otype : Tm env Γ2 (delLvlT (.bvar 4) (.bvar 3))); onorm_c at sl
            have hdd := (dropLvlT_delLvlT (env := env)).weak0 (Γ := Γ2)
            have sd := Thm.allE (Thm.allE hdd (by otype : Tm env Γ2 (.bvar 4))) (by otype : Tm env Γ2 (.bvar 3)); onorm_c at sd
            orw_ [← heq, instT_bvar_eq (by otype) (by otype), sl, sd,
                  erT_bvar_mul (by otype) (by otype),
                  instT_ifzT (by otype) trueITTy (by otype) (by otype) (by otype),
                  instT_trueIT (by otype) (by otype), instT_bvar_eq (by otype) (by otype)]
            refine cases_zero_succ (by otype : Tm env Γ2 (nthLvlT (.bvar 4) (.bvar 3))) (by otype) ?_ ?_
            · ointro_c hz
              have ha3 := ha2.weak (A := nthLvlT (.bvar 4) (.bvar 3) =ₒ zero); onorm_c at ha3
              have hfa0 : Thm env _ (flevelT (.bvar 6) (FriedmanObj.tlL (dropLvlT (.bvar 5) (.bvar 4))) =ₒ zero) :=
                otrans (osymm ha3) hz
              orw_ [ifzT_eq_zero (by otype) trueITTy (by otype) hz,
                    erT_eq_trueI_of_zero (by otype) (by otype) hfa0,
                    liftT_trueIT (by otype) Obj.zeroTy]
            · ointro_c; ointro_c hs
              orw_ [ifzT_eq_succ (by otype) (by otype) trueITTy (by otype) hs])
          (fun hgt => by
            onorm_c at hgt ⊢
            let Γ2 := (.bvar 3 <ₒ .bvar 5) :: Γ1
            have hpos := lt_of_le_of_lt Obj.zeroTy (by otype : Tm env Γ2 (.bvar 4)) (by otype : Tm env Γ2 (.bvar 6)) (zero_le (by otype)) hgt
            have hsub_ge := le_of_succ_le_succ (by otype : Tm env Γ2 (.bvar 4)) (by otype : Tm env Γ2 (sub (.bvar 6) (lit 1)))
              (by show Thm env Γ2 (.bvar 4 <ₒ S (sub (.bvar 6) (lit 1)))
                  orw_ [succ_sub_one_of_pos (by otype : Tm env Γ2 (.bvar 6)) hpos]; exact hgt)
            have hnth := (nthLvlT_delLvlT_ge (env := env)).weak0 (Γ := Γ2)
            have s := Thm.allE (Thm.allE (Thm.allE hnth (by otype : Tm env Γ2 (.bvar 4))) (by otype : Tm env Γ2 (sub (.bvar 6) (lit 1)))) (by otype : Tm env Γ2 (.bvar 3))
            onorm_c at s
            orw_ [instT_bvar_gt (by otype) (by otype) (by otype) hgt,
                  erT_bvar_mul (by otype) (by otype), erT_bvar_mul (by otype) (by otype),
                  s.mp hsub_ge, succ_sub_one_of_pos (by otype : Tm env Γ2 (.bvar 6)) hpos,
                  instT_ifzT (by otype) trueITTy (by otype) (by otype) (by otype),
                  instT_trueIT (by otype) (by otype), instT_bvar_gt (by otype) (by otype) (by otype) hgt]))
  · -- sort
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _h
    orw_ [instT_sort (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)),
          erT_sort (by otype) (by otype), erT_sort (by otype) (by otype),
          instT_sort (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (erT (encExpr A) (.bvar 3) (FriedmanObj.tlL (dropLvlT (.bvar 2) (.bvar 1))))) (by otype : Tm env _ (.bvar 2))]
  · -- const
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _h
    orw_ [instT_const (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)),
          erT_const_raw (by otype) (by otype), erT_const_raw (by otype) (by otype),
          instT_ifzT (by otype) trueITTy (by otype) (by otype) (by otype),
          instT_trueIT (by otype) (by otype),
          instT_const (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (erT (encExpr A) (.bvar 3) (FriedmanObj.tlL (dropLvlT (.bvar 2) (.bvar 1))))) (by otype : Tm env _ (.bvar 2))]
  · -- app
    onorm_c; ointro_c; ointro_c; ointro_c ihf; ointro_c iha; ointro_c; ointro_c; ointro_c; ointro_c ha_fl
    olift_c ihf; olift_c iha
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ha_fl
    have sf := Thm.allE (Thm.allE (Thm.allE ihf (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at sf
    have sa := Thm.allE (Thm.allE (Thm.allE iha (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at sa
    have hf := useFl (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) ha_fl
    orw_ [instT_app (by otype) (by otype) (by otype) (by otype),
          erT_app (by otype) (by otype) (by otype), erT_app (by otype) (by otype) (by otype),
          hf, sf.mp ha_fl, sa.mp ha_fl,
          instT_ifzT (by otype) trueITTy (by otype) (by otype) (by otype),
          instT_trueIT (by otype) (by otype), instT_app (by otype) (by otype) (by otype) (by otype)]
  · -- lam
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihb; ointro_c; ointro_c; ointro_c; ointro_c ha_fl
    olift_c ihD; olift_c ihb
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ha_fl
    have sD := Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at sD
    have hflD := useFl (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) ha_fl
    have hkD : Thm env Γc (sub (flevelT (ev instC [.bvar 7, .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1))) (lit 1) =ₒ
        sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) := by
      have hc := ocongr (sub (.bvar 0) (lit 1)) hflD
      simpa only [obj_simp, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] using hc
    have ha_fl_c : ∀ {k : VExpr}, Tm env Γc k →
        Thm env Γc (nthLvlT (S (.bvar 2)) (S (pair k (.bvar 1))) =ₒ
          flevelT (.bvar 3) (FriedmanObj.tlL (dropLvlT (S (.bvar 2)) (S (pair k (.bvar 1)))))) := fun hk => by
      have h1 := nthLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) hk (by otype : Tm env Γc (.bvar 1))
      have h2 := dropLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) hk (by otype : Tm env Γc (.bvar 1))
      have h3 := ocongr (flevelT (.bvar 4) (FriedmanObj.tlL (.bvar 0))) h2
      simp only [obj_simp, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at h3
      exact otrans h1
        (otrans ha_fl (osymm h3))
    have sb0 := (Thm.allE (Thm.allE (Thm.allE ihb (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (S (.bvar 2))))
      (by otype : Tm env Γc (S (pair zero (.bvar 1))))); onorm_c at sb0
    have sbD := (Thm.allE (Thm.allE (Thm.allE ihb (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (S (.bvar 2))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))))); onorm_c at sbD
    have hflb := useFl (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (S (.bvar 2)))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) (ha_fl_c (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))))
    have hdel0 := delLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) Obj.zeroTy (by otype : Tm env Γc (.bvar 1))
    have hdrop0 := dropLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) Obj.zeroTy (by otype : Tm env Γc (.bvar 1))
    have hdelD := delLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))) (by otype : Tm env Γc (.bvar 1))
    have hdropD := dropLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))) (by otype : Tm env Γc (.bvar 1))
    have hγD : Thm env Γc (S (pair (sub (flevelT (ev instC [.bvar 7, .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1))) (lit 1)) (delLvlT (.bvar 2) (.bvar 1))) =ₒ
        delLvlT (S (.bvar 2)) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) := by
      have hc := ocongr (S (pair (.bvar 0) (delLvlT (.bvar 3) (.bvar 2)))) hkD
      simp only [obj_simp, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hc
      exact otrans hc (osymm hdelD)
    have hflb' : Thm env Γc (flevelT (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]) (S (pair (sub (flevelT (ev instC [.bvar 7, .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1))) (lit 1)) (delLvlT (.bvar 2) (.bvar 1)))) =ₒ
        flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) := by
      have hc := ocongr (flevelT (ev instC [.bvar 7, .bvar 4, S (.bvar 3)]) (.bvar 0)) hγD
      simp only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hc
      exact otrans hc hflb
    have sb0' : Thm env Γc (erT (encExpr A) (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]) (S (pair zero (delLvlT (.bvar 2) (.bvar 1)))) =ₒ
        ev instC [erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1))), erT (encExpr A) (.bvar 3) (FriedmanObj.tlL (dropLvlT (.bvar 2) (.bvar 1))), S (.bvar 2)]) := by
      have hcL := ocongr (erT (encExpr A) (ev instC [.bvar 7, .bvar 4, S (.bvar 3)]) (.bvar 0)) (osymm hdel0)
      simp only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hcL
      have hcR := ocongr (ev instC [erT (encExpr A) (.bvar 7) (S (pair zero (.bvar 2))), erT (encExpr A) (.bvar 4) (FriedmanObj.tlL (.bvar 0)), S (.bvar 3)]) hdrop0
      simp only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hcR
      exact otrans hcL
        (otrans (sb0.mp (ha_fl_c Obj.zeroTy)) hcR)
    have sbD' : Thm env Γc (erT (encExpr A) (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]) (S (pair (sub (flevelT (ev instC [.bvar 7, .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1))) (lit 1)) (delLvlT (.bvar 2) (.bvar 1)))) =ₒ
        ev instC [erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))), erT (encExpr A) (.bvar 3) (FriedmanObj.tlL (dropLvlT (.bvar 2) (.bvar 1))), S (.bvar 2)]) := by
      have hcL := ocongr (erT (encExpr A) (ev instC [.bvar 7, .bvar 4, S (.bvar 3)]) (.bvar 0)) hγD
      simp only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hcL
      have hcR := ocongr (ev instC [erT (encExpr A) (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 2)) (lit 1)) (.bvar 2))), erT (encExpr A) (.bvar 4) (FriedmanObj.tlL (.bvar 0)), S (.bvar 3)]) hdropD
      simp only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hcR
      exact otrans hcL
        (otrans (sbD.mp (ha_fl_c (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))))) hcR)
    have hinst := instT_lam (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have hc0 : Thm env Γc (erT (encExpr A) (ev instC [tagT 7 4 (pair (.bvar 7) (.bvar 6)), .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1)) =ₒ
        erT (encExpr A) (tagT 7 4 (pair (ev instC [.bvar 7, .bvar 3, .bvar 2]) (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]))) (delLvlT (.bvar 2) (.bvar 1))) := by
      have hc := ocongr (erT (encExpr A) (.bvar 0) (delLvlT (.bvar 3) (.bvar 2))) hinst
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hc1 := erT_lam (encA := encExpr A) (by otype : Tm env Γc (ev instC [.bvar 7, .bvar 3, .bvar 2]))
      (by otype : Tm env Γc (ev instC [.bvar 6, .bvar 3, S (.bvar 2)])) (by otype : Tm env Γc (delLvlT (.bvar 2) (.bvar 1)))
    have hmid := oerT_lam_congr hflb' hkD (sD.mp ha_fl) sb0' sbD'
    have hc2 := instT_erT_lam_rhs (by otype : Tm env Γc (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 7) (.bvar 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1)))))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 3) (FriedmanObj.tlL (dropLvlT (.bvar 2) (.bvar 1)))))
      (by otype : Tm env Γc (.bvar 2))
    have herR := erT_lam (encA := encExpr A) (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 1))
    have hc3 : Thm env Γc (ev instC [erT (encExpr A) (tagT 7 4 (pair (.bvar 7) (.bvar 6))) (.bvar 1), erT (encExpr A) (.bvar 3) (FriedmanObj.tlL (dropLvlT (.bvar 2) (.bvar 1))), .bvar 2] =ₒ
        ev instC [ifzT (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) trueIT
          (ifzT (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))
            (tagT 7 4 (pair trueST (erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1))))))
            (tagT 7 4 (pair (erT (encExpr A) (.bvar 7) (.bvar 1)) (erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))))))),
          erT (encExpr A) (.bvar 3) (FriedmanObj.tlL (dropLvlT (.bvar 2) (.bvar 1))), .bvar 2]) := by
      have hc := ocongr (ev instC [.bvar 0, erT (encExpr A) (.bvar 4) (FriedmanObj.tlL (dropLvlT (.bvar 3) (.bvar 2))), .bvar 3]) herR
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    exact otrans hc0
      (otrans hc1
        (otrans hmid
          (otrans (osymm hc2) (osymm hc3))))
  · -- forallE
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c; ointro_c ha_fl
    olift_c ihD; olift_c ihB
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ha_fl
    have sD := Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at sD
    have hflD := useFl (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) ha_fl
    have hkD : Thm env Γc (sub (flevelT (ev instC [.bvar 7, .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1))) (lit 1) =ₒ
        sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) := by
      have hc := ocongr (sub (.bvar 0) (lit 1)) hflD
      simpa only [obj_simp, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] using hc
    have ha_fl_c : ∀ {k : VExpr}, Tm env Γc k →
        Thm env Γc (nthLvlT (S (.bvar 2)) (S (pair k (.bvar 1))) =ₒ
          flevelT (.bvar 3) (FriedmanObj.tlL (dropLvlT (S (.bvar 2)) (S (pair k (.bvar 1)))))) := fun hk => by
      have h1 := nthLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) hk (by otype : Tm env Γc (.bvar 1))
      have h2 := dropLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) hk (by otype : Tm env Γc (.bvar 1))
      have h3 := ocongr (flevelT (.bvar 4) (FriedmanObj.tlL (.bvar 0))) h2
      simp only [obj_simp, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at h3
      exact otrans h1
        (otrans ha_fl (osymm h3))
    have sB0 := (Thm.allE (Thm.allE (Thm.allE ihB (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (S (.bvar 2))))
      (by otype : Tm env Γc (S (pair zero (.bvar 1))))); onorm_c at sB0
    have sBD := (Thm.allE (Thm.allE (Thm.allE ihB (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (S (.bvar 2))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))))); onorm_c at sBD
    have hflB := useFl (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (S (.bvar 2)))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) (ha_fl_c (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))))
    have hdel0 := delLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) Obj.zeroTy (by otype : Tm env Γc (.bvar 1))
    have hdrop0 := dropLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) Obj.zeroTy (by otype : Tm env Γc (.bvar 1))
    have hdelD := delLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))) (by otype : Tm env Γc (.bvar 1))
    have hdropD := dropLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))) (by otype : Tm env Γc (.bvar 1))
    have hγD : Thm env Γc (S (pair (sub (flevelT (ev instC [.bvar 7, .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1))) (lit 1)) (delLvlT (.bvar 2) (.bvar 1))) =ₒ
        delLvlT (S (.bvar 2)) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) := by
      have hc := ocongr (S (pair (.bvar 0) (delLvlT (.bvar 3) (.bvar 2)))) hkD
      simp only [obj_simp, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hc
      exact otrans hc (osymm hdelD)
    have hflB' : Thm env Γc (flevelT (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]) (S (pair (sub (flevelT (ev instC [.bvar 7, .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1))) (lit 1)) (delLvlT (.bvar 2) (.bvar 1)))) =ₒ
        flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) := by
      have hc := ocongr (flevelT (ev instC [.bvar 7, .bvar 4, S (.bvar 3)]) (.bvar 0)) hγD
      simp only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hc
      exact otrans hc hflB
    have sB0' : Thm env Γc (erT (encExpr A) (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]) (S (pair zero (delLvlT (.bvar 2) (.bvar 1)))) =ₒ
        ev instC [erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1))), erT (encExpr A) (.bvar 3) (FriedmanObj.tlL (dropLvlT (.bvar 2) (.bvar 1))), S (.bvar 2)]) := by
      have hcL := ocongr (erT (encExpr A) (ev instC [.bvar 7, .bvar 4, S (.bvar 3)]) (.bvar 0)) (osymm hdel0)
      simp only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hcL
      have hcR := ocongr (ev instC [erT (encExpr A) (.bvar 7) (S (pair zero (.bvar 2))), erT (encExpr A) (.bvar 4) (FriedmanObj.tlL (.bvar 0)), S (.bvar 3)]) hdrop0
      simp only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hcR
      exact otrans hcL
        (otrans (sB0.mp (ha_fl_c Obj.zeroTy)) hcR)
    have sBD' : Thm env Γc (erT (encExpr A) (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]) (S (pair (sub (flevelT (ev instC [.bvar 7, .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1))) (lit 1)) (delLvlT (.bvar 2) (.bvar 1)))) =ₒ
        ev instC [erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))), erT (encExpr A) (.bvar 3) (FriedmanObj.tlL (dropLvlT (.bvar 2) (.bvar 1))), S (.bvar 2)]) := by
      have hcL := ocongr (erT (encExpr A) (ev instC [.bvar 7, .bvar 4, S (.bvar 3)]) (.bvar 0)) hγD
      simp only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hcL
      have hcR := ocongr (ev instC [erT (encExpr A) (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 2)) (lit 1)) (.bvar 2))), erT (encExpr A) (.bvar 4) (FriedmanObj.tlL (.bvar 0)), S (.bvar 3)]) hdropD
      simp only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at hcR
      exact otrans hcL
        (otrans (sBD.mp (ha_fl_c (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))))) hcR)
    have hinst := instT_forallE (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have hc0 : Thm env Γc (erT (encExpr A) (ev instC [tagT 7 5 (pair (.bvar 7) (.bvar 6)), .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1)) =ₒ
        erT (encExpr A) (tagT 7 5 (pair (ev instC [.bvar 7, .bvar 3, .bvar 2]) (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]))) (delLvlT (.bvar 2) (.bvar 1))) := by
      have hc := ocongr (erT (encExpr A) (.bvar 0) (delLvlT (.bvar 3) (.bvar 2))) hinst
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hc1 := erT_forallE (encA := encExpr A) (by otype : Tm env Γc (ev instC [.bvar 7, .bvar 3, .bvar 2]))
      (by otype : Tm env Γc (ev instC [.bvar 6, .bvar 3, S (.bvar 2)])) (by otype : Tm env Γc (delLvlT (.bvar 2) (.bvar 1)))
    have hmid := oerT_forallE_congr (encExpr A) hflB' hkD (sD.mp ha_fl) sB0' sBD'
    have hc2 := instT_erT_forallE_rhs hAc (by otype : Tm env Γc (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 7) (.bvar 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1)))))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 3) (FriedmanObj.tlL (dropLvlT (.bvar 2) (.bvar 1)))))
      (by otype : Tm env Γc (.bvar 2))
    have herR := erT_forallE (encA := encExpr A) (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 1))
    have hc3 : Thm env Γc (ev instC [erT (encExpr A) (tagT 7 5 (pair (.bvar 7) (.bvar 6))) (.bvar 1), erT (encExpr A) (.bvar 3) (FriedmanObj.tlL (dropLvlT (.bvar 2) (.bvar 1))), .bvar 2] =ₒ
        ev instC [ifzT (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) trueIT
          (ifzT (sub (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) (lit 1))
            (ifzT (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))
              (tagT 7 5 (pair (ElT (encExpr A) (erT (encExpr A) (.bvar 7) (.bvar 1))) (ElT (encExpr A) (erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1)))))))
              (tagT 7 5 (pair (erT (encExpr A) (.bvar 7) (.bvar 1)) (ElT (encExpr A) (erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))))))))
            (ifzT (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))
              (tagT 7 5 (pair trueST (erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1))))))
              (tagT 7 5 (pair (erT (encExpr A) (.bvar 7) (.bvar 1)) (erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))))))),
          erT (encExpr A) (.bvar 3) (FriedmanObj.tlL (dropLvlT (.bvar 2) (.bvar 1))), .bvar 2]) := by
      have hc := ocongr (ev instC [.bvar 0, erT (encExpr A) (.bvar 4) (FriedmanObj.tlL (dropLvlT (.bvar 3) (.bvar 2))), .bvar 3]) herR
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    exact otrans hc0
      (otrans hc1
        (otrans hmid
          (otrans (osymm hc2) (osymm hc3))))
  · -- proj
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ihe; ointro_c; ointro_c; ointro_c; ointro_c ha_fl
    olift_c ihe
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ha_fl
    have se := Thm.allE (Thm.allE (Thm.allE ihe (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at se
    have hfle := useFl (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) ha_fl
    have hinst := instT_proj (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5))
      (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have hc0 : Thm env Γc (erT (encExpr A) (instT (tagT 7 6 (pair (.bvar 7) (pair (.bvar 6) (.bvar 5)))) (.bvar 3) (.bvar 2)) (delLvlT (.bvar 2) (.bvar 1)) =ₒ
        erT (encExpr A) (tagT 7 6 (pair (.bvar 7) (pair (.bvar 6) (instT (.bvar 5) (.bvar 3) (.bvar 2))))) (delLvlT (.bvar 2) (.bvar 1))) := by
      have hc := ocongr (erT (encExpr A) (.bvar 0) (delLvlT (.bvar 3) (.bvar 2))) hinst
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hc1 := erT_proj (encA := encExpr A) (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6))
      (by otype : Tm env Γc (instT (.bvar 5) (.bvar 3) (.bvar 2))) (by otype : Tm env Γc (delLvlT (.bvar 2) (.bvar 1)))
    have hmid := oerT_proj_congr (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) hfle (se.mp ha_fl)
    have hc2 := instT_erT_proj_rhs (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6))
      (by otype : Tm env Γc (flevelT (.bvar 5) (.bvar 1))) (by otype : Tm env Γc (erT (encExpr A) (.bvar 5) (.bvar 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 3) (FriedmanObj.tlL (dropLvlT (.bvar 2) (.bvar 1)))))
      (by otype : Tm env Γc (.bvar 2))
    have herR := erT_proj (encA := encExpr A) (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6))
      (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 1))
    have hc3 : Thm env Γc (instT (erT (encExpr A) (tagT 7 6 (pair (.bvar 7) (pair (.bvar 6) (.bvar 5)))) (.bvar 1))
          (erT (encExpr A) (.bvar 3) (FriedmanObj.tlL (dropLvlT (.bvar 2) (.bvar 1)))) (.bvar 2) =ₒ
        instT (ifzT (flevelT (.bvar 5) (.bvar 1)) trueIT (tagT 7 6 (pair (.bvar 7) (pair (.bvar 6) (erT (encExpr A) (.bvar 5) (.bvar 1))))))
          (erT (encExpr A) (.bvar 3) (FriedmanObj.tlL (dropLvlT (.bvar 2) (.bvar 1)))) (.bvar 2)) := by
      have hc := ocongr (instT (.bvar 0) (erT (encExpr A) (.bvar 4) (FriedmanObj.tlL (dropLvlT (.bvar 3) (.bvar 2)))) (.bvar 3)) herR
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    exact otrans hc0 (otrans hc1 (otrans hmid (otrans (osymm hc2) (osymm hc3))))

theorem erT_inst_zero {A : VExpr} (hAc : A.ClosedN 0) {e a γ : VExpr}
    (he : Tm env Γ e) (ha : Tm env Γ a) (hγ : Tm env Γ γ) :
    Thm env Γ (erT (encExpr A) (instT e a zero) γ =ₒ
      instT (erT (encExpr A) e (S (pair (flevelT a γ) γ))) (erT (encExpr A) a γ) zero) := by
  have h := (erT_inst_comm (env := env) hAc).weak0 (Γ := Γ)
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE h he) ha) Obj.zeroTy) (by otype : Tm env Γ (S (pair (flevelT a γ) γ)))
  onorm_c at s
  have hpre : Thm env Γ (nthLvlT zero (S (pair (flevelT a γ) γ)) =ₒ
      flevelT a (FriedmanObj.tlL (dropLvlT zero (S (pair (flevelT a γ) γ))))) := by
    orw_ [nthLvlT_zero_cons (by otype) hγ, dropLvlT_zero (by otype), tlL_cons (by otype) hγ]
  have hres := s.mp hpre
  orw_ [delLvlT_zero_cons (by otype) hγ, dropLvlT_zero (by otype), tlL_cons (by otype) hγ] at hres
  exact hres

/-! ### Proof-slot irrelevance: `erT_inst_zero_irrel` and `erT_lift1_inst_zero` -/

set_option maxHeartbeats 1600000 in
/-- `erT encA e γ` never mentions `.bvar j` when `nthLvlT j γ = 0`, so substituting any two
terms `a, b` at depth `j` yields the same expression. -/
theorem erT_inst_zero_irrel {A : VExpr} (hAc : A.ClosedN 0) :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ b, ∀ₒ j, ∀ₒ γ,
      nthLvlT j γ =ₒ zero →ₒ
      instT (erT (encExpr A) e γ) a j =ₒ instT (erT (encExpr A) e γ) b j) := by
  refine expr_ind (P := ∀ₒ a, ∀ₒ b, ∀ₒ j, ∀ₒ γ,
      nthLvlT j γ =ₒ zero →ₒ
      instT (erT (encExpr A) (.bvar 4) γ) a j =ₒ instT (erT (encExpr A) (.bvar 4) γ) b j)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- bvar
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hj0
    -- ctx: 0: hj0, 1: γ, 2: j, 3: b, 4: a, 5: i
    orw_ [erT_bvar_mul (by otype) (by otype),
          instT_ifzT (by otype) trueITTy (by otype) (by otype) (by otype),
          instT_ifzT (by otype) trueITTy (by otype) (by otype) (by otype),
          instT_trueIT (by otype) (by otype), instT_trueIT (by otype) (by otype)]
    refine cases_zero_succ (by otype : Tm env _ (nthLvlT (.bvar 5) (.bvar 1))) (by otype) ?_ ?_
    · ointro_c hz
      orw_ [ifzT_eq_zero (by otype) trueITTy (by otype) hz, ifzT_eq_zero (by otype) trueITTy (by otype) hz]
    · ointro_c; ointro_c hs
      orw_ [ifzT_eq_succ (by otype) (by otype) trueITTy (by otype) hs,
            ifzT_eq_succ (by otype) (by otype) trueITTy (by otype) hs]
      have hj0' := (hj0.weak (A := nat)).weak (A := nthLvlT (.bvar 6) (.bvar 2) =ₒ S (.bvar 0)); onorm_c at hj0'
      refine Thm.disjEH (by otype) (by otype) (by otype)
        (trichotomy (by otype : Tm env _ (.bvar 7)) (by otype : Tm env _ (.bvar 4)))
        (fun hlt => by
          onorm_c at hlt ⊢
          orw_ [instT_bvar_lt (by otype) (by otype) (by otype) hlt, instT_bvar_lt (by otype) (by otype) (by otype) hlt])
        (fun hdisj => by
          onorm_c at hdisj ⊢
          refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
            (fun heq => by
              onorm_c at heq ⊢
              have hs2 := (hs.weak (A := (.bvar 7 =ₒ .bvar 4) ∨ₒ (.bvar 4 <ₒ .bvar 7))).weak (A := .bvar 8 =ₒ .bvar 5); onorm_c at hs2
              have hj2 := (hj0'.weak (A := (.bvar 7 =ₒ .bvar 4) ∨ₒ (.bvar 4 <ₒ .bvar 7))).weak (A := .bvar 8 =ₒ .bvar 5); onorm_c at hj2
              orw_ [heq] at hs2
              have hbot := (succ_ne_zero (by otype : Tm env _ (.bvar 3))).mp
                (otrans (osymm hs2) hj2)
              exact Thm.exfalso hbot (by otype))
            (fun hgt => by
              onorm_c at hgt ⊢
              orw_ [instT_bvar_gt (by otype) (by otype) (by otype) hgt, instT_bvar_gt (by otype) (by otype) (by otype) hgt]))
  · -- sort
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _h
    orw_ [erT_sort (by otype) (by otype),
          instT_sort (by otype : Tm env _ (.bvar 5)) (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 2)),
          instT_sort (by otype : Tm env _ (.bvar 5)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2))]
  · -- const
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _h
    orw_ [erT_const_raw (by otype) (by otype),
          instT_ifzT (by otype) trueITTy (by otype) (by otype) (by otype),
          instT_ifzT (by otype) trueITTy (by otype) (by otype) (by otype),
          instT_trueIT (by otype) (by otype), instT_trueIT (by otype) (by otype),
          instT_const (by otype : Tm env _ (.bvar 5)) (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 2)),
          instT_const (by otype : Tm env _ (.bvar 5)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2))]
  · -- app
    onorm_c; ointro_c; ointro_c; ointro_c ihf; ointro_c iha; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hj0
    olift_c ihf; olift_c iha
    have sf := Thm.allE (Thm.allE (Thm.allE (Thm.allE ihf (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1)); onorm_c at sf
    have sa := Thm.allE (Thm.allE (Thm.allE (Thm.allE iha (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1)); onorm_c at sa
    orw_ [erT_app (by otype) (by otype) (by otype),
          instT_ifzT (by otype) trueITTy (by otype) (by otype) (by otype),
          instT_ifzT (by otype) trueITTy (by otype) (by otype) (by otype),
          instT_trueIT (by otype) (by otype), instT_trueIT (by otype) (by otype),
          instT_app (by otype) (by otype) (by otype) (by otype), instT_app (by otype) (by otype) (by otype) (by otype),
          sf.mp hj0, sa.mp hj0]
  · -- lam
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihb; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hj0
    olift_c ihD; olift_c ihb
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hj0
    have sD := Thm.allE (Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at sD
    have hj_c : ∀ {k : VExpr}, Tm env Γc k → Thm env Γc (nthLvlT (S (.bvar 2)) (S (pair k (.bvar 1))) =ₒ zero) := fun hk =>
      otrans (nthLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) hk (by otype : Tm env Γc (.bvar 1))) hj0
    have sb0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE ihb (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (S (.bvar 2)))) (by otype : Tm env Γc (S (pair zero (.bvar 1)))); onorm_c at sb0
    have sbD := Thm.allE (Thm.allE (Thm.allE (Thm.allE ihb (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (S (.bvar 2)))) (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))); onorm_c at sbD
    have her := erT_lam (encA := encExpr A) (by otype : Tm env Γc (.bvar 8)) (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 1))
    have hcL : Thm env Γc (ev instC [erT (encExpr A) (tagT 7 4 (pair (.bvar 8) (.bvar 7))) (.bvar 1), .bvar 4, .bvar 2] =ₒ
        ev instC [ifzT (flevelT (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))) trueIT
          (ifzT (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1))
            (tagT 7 4 (pair trueST (erT (encExpr A) (.bvar 7) (S (pair zero (.bvar 1))))))
            (tagT 7 4 (pair (erT (encExpr A) (.bvar 8) (.bvar 1)) (erT (encExpr A) (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1))))))), .bvar 4, .bvar 2]) := by
      have hc := ocongr (ev instC [.bvar 0, .bvar 5, .bvar 3]) her
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hcR : Thm env Γc (ev instC [erT (encExpr A) (tagT 7 4 (pair (.bvar 8) (.bvar 7))) (.bvar 1), .bvar 3, .bvar 2] =ₒ
        ev instC [ifzT (flevelT (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))) trueIT
          (ifzT (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1))
            (tagT 7 4 (pair trueST (erT (encExpr A) (.bvar 7) (S (pair zero (.bvar 1))))))
            (tagT 7 4 (pair (erT (encExpr A) (.bvar 8) (.bvar 1)) (erT (encExpr A) (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1))))))), .bvar 3, .bvar 2]) := by
      have hc := ocongr (ev instC [.bvar 0, .bvar 4, .bvar 3]) her
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hiL := instT_erT_lam_rhs (by otype : Tm env Γc (flevelT (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 8) (.bvar 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 7) (S (pair zero (.bvar 1)))))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 2))
    have hiR := instT_erT_lam_rhs (by otype : Tm env Γc (flevelT (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 8) (.bvar 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 7) (S (pair zero (.bvar 1)))))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have hmid := oerT_lam_congr
      (Thm.refl (by otype : Tm env Γc (flevelT (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1))))))
      (Thm.refl (by otype : Tm env Γc (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1))))
      (sD.mp hj0) (sb0.mp (hj_c Obj.zeroTy)) (sbD.mp (hj_c (by otype : Tm env Γc (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)))))
    exact otrans hcL
      (otrans hiL
        (otrans hmid
          (otrans (osymm hiR) (osymm hcR))))
  · -- forallE
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hj0
    olift_c ihD; olift_c ihB
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hj0
    have sD := Thm.allE (Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at sD
    have hj_c : ∀ {k : VExpr}, Tm env Γc k → Thm env Γc (nthLvlT (S (.bvar 2)) (S (pair k (.bvar 1))) =ₒ zero) := fun hk =>
      otrans (nthLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) hk (by otype : Tm env Γc (.bvar 1))) hj0
    have sB0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE ihB (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (S (.bvar 2)))) (by otype : Tm env Γc (S (pair zero (.bvar 1)))); onorm_c at sB0
    have sBD := Thm.allE (Thm.allE (Thm.allE (Thm.allE ihB (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (S (.bvar 2)))) (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))); onorm_c at sBD
    have her := erT_forallE (encA := encExpr A) (by otype : Tm env Γc (.bvar 8)) (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 1))
    have hcL : Thm env Γc (ev instC [erT (encExpr A) (tagT 7 5 (pair (.bvar 8) (.bvar 7))) (.bvar 1), .bvar 4, .bvar 2] =ₒ
        ev instC [ifzT (flevelT (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))) trueIT
          (ifzT (sub (flevelT (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))) (lit 1))
            (ifzT (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1))
              (tagT 7 5 (pair (ElT (encExpr A) (erT (encExpr A) (.bvar 8) (.bvar 1))) (ElT (encExpr A) (erT (encExpr A) (.bvar 7) (S (pair zero (.bvar 1)))))))
              (tagT 7 5 (pair (erT (encExpr A) (.bvar 8) (.bvar 1)) (ElT (encExpr A) (erT (encExpr A) (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1))))))))
            (ifzT (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1))
              (tagT 7 5 (pair trueST (erT (encExpr A) (.bvar 7) (S (pair zero (.bvar 1))))))
              (tagT 7 5 (pair (erT (encExpr A) (.bvar 8) (.bvar 1)) (erT (encExpr A) (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))))))), .bvar 4, .bvar 2]) := by
      have hc := ocongr (ev instC [.bvar 0, .bvar 5, .bvar 3]) her
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hcR : Thm env Γc (ev instC [erT (encExpr A) (tagT 7 5 (pair (.bvar 8) (.bvar 7))) (.bvar 1), .bvar 3, .bvar 2] =ₒ
        ev instC [ifzT (flevelT (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))) trueIT
          (ifzT (sub (flevelT (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))) (lit 1))
            (ifzT (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1))
              (tagT 7 5 (pair (ElT (encExpr A) (erT (encExpr A) (.bvar 8) (.bvar 1))) (ElT (encExpr A) (erT (encExpr A) (.bvar 7) (S (pair zero (.bvar 1)))))))
              (tagT 7 5 (pair (erT (encExpr A) (.bvar 8) (.bvar 1)) (ElT (encExpr A) (erT (encExpr A) (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1))))))))
            (ifzT (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1))
              (tagT 7 5 (pair trueST (erT (encExpr A) (.bvar 7) (S (pair zero (.bvar 1))))))
              (tagT 7 5 (pair (erT (encExpr A) (.bvar 8) (.bvar 1)) (erT (encExpr A) (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))))))), .bvar 3, .bvar 2]) := by
      have hc := ocongr (ev instC [.bvar 0, .bvar 4, .bvar 3]) her
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hiL := instT_erT_forallE_rhs hAc (by otype : Tm env Γc (flevelT (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 8) (.bvar 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 7) (S (pair zero (.bvar 1)))))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 2))
    have hiR := instT_erT_forallE_rhs hAc (by otype : Tm env Γc (flevelT (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 8) (.bvar 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 7) (S (pair zero (.bvar 1)))))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have hmid := oerT_forallE_congr (encExpr A)
      (Thm.refl (by otype : Tm env Γc (flevelT (.bvar 7) (S (pair (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)) (.bvar 1))))))
      (Thm.refl (by otype : Tm env Γc (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1))))
      (sD.mp hj0) (sB0.mp (hj_c Obj.zeroTy)) (sBD.mp (hj_c (by otype : Tm env Γc (sub (flevelT (.bvar 8) (.bvar 1)) (lit 1)))))
    exact otrans hcL
      (otrans hiL
        (otrans hmid
          (otrans (osymm hiR) (osymm hcR))))
  · -- proj
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ihe; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hj0
    olift_c ihe
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hj0
    have se := Thm.allE (Thm.allE (Thm.allE (Thm.allE ihe (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at se
    have her := erT_proj (encA := encExpr A) (by otype : Tm env Γc (.bvar 8)) (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 1))
    have hcL : Thm env Γc (instT (erT (encExpr A) (tagT 7 6 (pair (.bvar 8) (pair (.bvar 7) (.bvar 6)))) (.bvar 1)) (.bvar 4) (.bvar 2) =ₒ
        instT (ifzT (flevelT (.bvar 6) (.bvar 1)) trueIT (tagT 7 6 (pair (.bvar 8) (pair (.bvar 7) (erT (encExpr A) (.bvar 6) (.bvar 1)))))) (.bvar 4) (.bvar 2)) := by
      have hc := ocongr (instT (.bvar 0) (.bvar 5) (.bvar 3)) her
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hcR : Thm env Γc (instT (erT (encExpr A) (tagT 7 6 (pair (.bvar 8) (pair (.bvar 7) (.bvar 6)))) (.bvar 1)) (.bvar 3) (.bvar 2) =ₒ
        instT (ifzT (flevelT (.bvar 6) (.bvar 1)) trueIT (tagT 7 6 (pair (.bvar 8) (pair (.bvar 7) (erT (encExpr A) (.bvar 6) (.bvar 1)))))) (.bvar 3) (.bvar 2)) := by
      have hc := ocongr (instT (.bvar 0) (.bvar 4) (.bvar 3)) her
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hiL := instT_erT_proj_rhs (by otype : Tm env Γc (.bvar 8)) (by otype : Tm env Γc (.bvar 7))
      (by otype : Tm env Γc (flevelT (.bvar 6) (.bvar 1))) (by otype : Tm env Γc (erT (encExpr A) (.bvar 6) (.bvar 1)))
      (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 2))
    have hiR := instT_erT_proj_rhs (by otype : Tm env Γc (.bvar 8)) (by otype : Tm env Γc (.bvar 7))
      (by otype : Tm env Γc (flevelT (.bvar 6) (.bvar 1))) (by otype : Tm env Γc (erT (encExpr A) (.bvar 6) (.bvar 1)))
      (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have hmid := oerT_proj_congr (by otype : Tm env Γc (.bvar 8)) (by otype : Tm env Γc (.bvar 7))
      (Thm.refl (by otype : Tm env Γc (flevelT (.bvar 6) (.bvar 1)))) (se.mp hj0)
    exact otrans hcL (otrans hiL (otrans hmid (otrans (osymm hiR) (osymm hcR))))

set_option maxHeartbeats 1600000 in
/-- Key identity for transporting `BDeriv` from `erCtxT` to `fCtxT`:
when `nthLvlT j γ = 0`, deleting slot `j` via `instT _ a j` and reinserting via `liftT 1 _ j`
leaves `erT encA e γ` completely unchanged! -/
theorem erT_lift1_inst_zero {A : VExpr} (hAc : A.ClosedN 0) :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ j, ∀ₒ γ,
      nthLvlT j γ =ₒ zero →ₒ
      liftT (lit 1) (instT (erT (encExpr A) e γ) a j) j =ₒ erT (encExpr A) e γ) := by
  refine expr_ind (P := ∀ₒ a, ∀ₒ j, ∀ₒ γ,
      nthLvlT j γ =ₒ zero →ₒ
      liftT (lit 1) (instT (erT (encExpr A) (.bvar 3) γ) a j) j =ₒ erT (encExpr A) (.bvar 3) γ)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- bvar
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hj0
    -- ctx: 0: hj0, 1: γ, 2: j, 3: a, 4: i
    orw_ [erT_bvar_mul (by otype) (by otype),
          instT_ifzT (by otype) trueITTy (by otype) (by otype) (by otype),
          instT_trueIT (by otype) (by otype),
          liftT_ifzT (litTy 1) (by otype) trueITTy (by otype) (by otype),
          liftT_trueIT (litTy 1) (by otype)]
    refine cases_zero_succ (by otype : Tm env _ (nthLvlT (.bvar 4) (.bvar 1))) (by otype) ?_ ?_
    · ointro_c hz
      orw_ [ifzT_eq_zero (by otype) trueITTy (by otype) hz, ifzT_eq_zero (by otype) trueITTy (by otype) hz]
    · ointro_c; ointro_c hs
      orw_ [ifzT_eq_succ (by otype) (by otype) trueITTy (by otype) hs,
            ifzT_eq_succ (by otype) (by otype) trueITTy (by otype) hs]
      have hj0' := (hj0.weak (A := nat)).weak (A := nthLvlT (.bvar 5) (.bvar 2) =ₒ S (.bvar 0)); onorm_c at hj0'
      refine Thm.disjEH (by otype) (by otype) (by otype)
        (trichotomy (by otype : Tm env _ (.bvar 6)) (by otype : Tm env _ (.bvar 4)))
        (fun hlt => by
          onorm_c at hlt ⊢
          orw_ [instT_bvar_lt (by otype) (by otype) (by otype) hlt, liftT_bvar_lt (litTy 1) (by otype) (by otype) hlt])
        (fun hdisj => by
          onorm_c at hdisj ⊢
          refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
            (fun heq => by
              onorm_c at heq ⊢
              have hs2 := (hs.weak (A := (.bvar 6 =ₒ .bvar 4) ∨ₒ (.bvar 4 <ₒ .bvar 6))).weak (A := .bvar 7 =ₒ .bvar 5); onorm_c at hs2
              have hj2 := (hj0'.weak (A := (.bvar 6 =ₒ .bvar 4) ∨ₒ (.bvar 4 <ₒ .bvar 6))).weak (A := .bvar 7 =ₒ .bvar 5); onorm_c at hj2
              orw_ [heq] at hs2
              have hbot := (succ_ne_zero (by otype : Tm env _ (.bvar 3))).mp
                (otrans (osymm hs2) hj2)
              exact Thm.exfalso hbot (by otype))
            (fun hgt => by
              onorm_c at hgt ⊢
              let Γg := (fun {Γ} (_ : Thm env Γ _) => Γ) hgt
              have hpos := lt_of_le_of_lt Obj.zeroTy (by otype : Tm env Γg (.bvar 6)) (by otype : Tm env Γg (.bvar 8)) (zero_le (by otype)) hgt
              have hsub_ge := le_of_succ_le_succ (by otype : Tm env Γg (.bvar 6)) (by otype : Tm env Γg (sub (.bvar 8) (lit 1)))
                (by show Thm env Γg (.bvar 6 <ₒ S (sub (.bvar 8) (lit 1)))
                    orw_ [succ_sub_one_of_pos (by otype : Tm env Γg (.bvar 8)) hpos]; exact hgt)
              orw_ [instT_bvar_gt (by otype) (by otype) (by otype) hgt,
                    liftT_bvar_ge (litTy 1) (by otype) (by otype) hsub_ge,
                    add_one_eq_succ, succ_sub_one_of_pos (by otype : Tm env Γg (.bvar 8)) hpos]))
  · -- sort
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _h
    orw_ [erT_sort (by otype) (by otype),
          instT_sort (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)),
          liftT_sort (litTy 1) (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 2))]
  · -- const
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _h
    orw_ [erT_const_raw (by otype) (by otype),
          instT_ifzT (by otype) trueITTy (by otype) (by otype) (by otype),
          instT_trueIT (by otype) (by otype),
          instT_const (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)),
          liftT_ifzT (litTy 1) (by otype) trueITTy (by otype) (by otype),
          liftT_trueIT (litTy 1) (by otype),
          liftT_const (litTy 1) (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 2))]
  · -- app
    onorm_c; ointro_c; ointro_c; ointro_c ihf; ointro_c iha; ointro_c; ointro_c; ointro_c; ointro_c hj0
    olift_c ihf; olift_c iha
    have sf := Thm.allE (Thm.allE (Thm.allE ihf (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1)); onorm_c at sf
    have sa := Thm.allE (Thm.allE (Thm.allE iha (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1)); onorm_c at sa
    orw_ [erT_app (by otype) (by otype) (by otype),
          instT_ifzT (by otype) trueITTy (by otype) (by otype) (by otype),
          instT_trueIT (by otype) (by otype), instT_app (by otype) (by otype) (by otype) (by otype),
          liftT_ifzT (litTy 1) (by otype) trueITTy (by otype) (by otype),
          liftT_trueIT (litTy 1) (by otype), liftT_app (litTy 1) (by otype) (by otype) (by otype),
          sf.mp hj0, sa.mp hj0]
  · -- lam
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihb; ointro_c; ointro_c; ointro_c; ointro_c hj0
    olift_c ihD; olift_c ihb
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hj0
    have sD := Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at sD
    have hj_c : ∀ {k : VExpr}, Tm env Γc k → Thm env Γc (nthLvlT (S (.bvar 2)) (S (pair k (.bvar 1))) =ₒ zero) := fun hk =>
      otrans (nthLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) hk (by otype : Tm env Γc (.bvar 1))) hj0
    have sb0 := Thm.allE (Thm.allE (Thm.allE ihb (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (S (.bvar 2)))) (by otype : Tm env Γc (S (pair zero (.bvar 1)))); onorm_c at sb0
    have sbD := Thm.allE (Thm.allE (Thm.allE ihb (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (S (.bvar 2)))) (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))); onorm_c at sbD
    have her := erT_lam (encA := encExpr A) (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 1))
    have hc0 : Thm env Γc (ev liftC [lit 1, ev instC [erT (encExpr A) (tagT 7 4 (pair (.bvar 7) (.bvar 6))) (.bvar 1), .bvar 3, .bvar 2], .bvar 2] =ₒ
        ev liftC [lit 1, ev instC [ifzT (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) trueIT
          (ifzT (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))
            (tagT 7 4 (pair trueST (erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1))))))
            (tagT 7 4 (pair (erT (encExpr A) (.bvar 7) (.bvar 1)) (erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))))))), .bvar 3, .bvar 2], .bvar 2]) := by
      have hc := ocongr (ev liftC [lit 1, ev instC [.bvar 0, .bvar 4, .bvar 3], .bvar 3]) her
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hi := instT_erT_lam_rhs (by otype : Tm env Γc (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 7) (.bvar 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1)))))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have hc1 : Thm env Γc (ev liftC [lit 1, ev instC [ifzT (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) trueIT
          (ifzT (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))
            (tagT 7 4 (pair trueST (erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1))))))
            (tagT 7 4 (pair (erT (encExpr A) (.bvar 7) (.bvar 1)) (erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))))))), .bvar 3, .bvar 2], .bvar 2] =ₒ
        ev liftC [lit 1, ifzT (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) trueIT
          (ifzT (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))
            (tagT 7 4 (pair trueST (ev instC [erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1))), .bvar 3, S (.bvar 2)])))
            (tagT 7 4 (pair (ev instC [erT (encExpr A) (.bvar 7) (.bvar 1), .bvar 3, .bvar 2]) (ev instC [erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))), .bvar 3, S (.bvar 2)])))), .bvar 2]) := by
      have hc := ocongr (ev liftC [lit 1, .bvar 0, .bvar 3]) hi
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hl := liftT_erT_lam_rhs (by otype : Tm env Γc (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)))
      (by otype : Tm env Γc (ev instC [erT (encExpr A) (.bvar 7) (.bvar 1), .bvar 3, .bvar 2]))
      (by otype : Tm env Γc (ev instC [erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1))), .bvar 3, S (.bvar 2)]))
      (by otype : Tm env Γc (ev instC [erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))), .bvar 3, S (.bvar 2)]))
      (by otype : Tm env Γc (.bvar 2))
    have hmid := oerT_lam_congr
      (Thm.refl (by otype : Tm env Γc (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))))))
      (Thm.refl (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))))
      (sD.mp hj0) (sb0.mp (hj_c Obj.zeroTy)) (sbD.mp (hj_c (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)))))
    exact otrans hc0
      (otrans hc1
        (otrans hl
          (otrans hmid (osymm her))))
  · -- forallE
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c; ointro_c hj0
    olift_c ihD; olift_c ihB
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hj0
    have sD := Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at sD
    have hj_c : ∀ {k : VExpr}, Tm env Γc k → Thm env Γc (nthLvlT (S (.bvar 2)) (S (pair k (.bvar 1))) =ₒ zero) := fun hk =>
      otrans (nthLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) hk (by otype : Tm env Γc (.bvar 1))) hj0
    have sB0 := Thm.allE (Thm.allE (Thm.allE ihB (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (S (.bvar 2)))) (by otype : Tm env Γc (S (pair zero (.bvar 1)))); onorm_c at sB0
    have sBD := Thm.allE (Thm.allE (Thm.allE ihB (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (S (.bvar 2)))) (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))); onorm_c at sBD
    have her := erT_forallE (encA := encExpr A) (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 1))
    have hc0 : Thm env Γc (ev liftC [lit 1, ev instC [erT (encExpr A) (tagT 7 5 (pair (.bvar 7) (.bvar 6))) (.bvar 1), .bvar 3, .bvar 2], .bvar 2] =ₒ
        ev liftC [lit 1, ev instC [ifzT (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) trueIT
          (ifzT (sub (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) (lit 1))
            (ifzT (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))
              (tagT 7 5 (pair (ElT (encExpr A) (erT (encExpr A) (.bvar 7) (.bvar 1))) (ElT (encExpr A) (erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1)))))))
              (tagT 7 5 (pair (erT (encExpr A) (.bvar 7) (.bvar 1)) (ElT (encExpr A) (erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))))))))
            (ifzT (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))
              (tagT 7 5 (pair trueST (erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1))))))
              (tagT 7 5 (pair (erT (encExpr A) (.bvar 7) (.bvar 1)) (erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))))))), .bvar 3, .bvar 2], .bvar 2]) := by
      have hc := ocongr (ev liftC [lit 1, ev instC [.bvar 0, .bvar 4, .bvar 3], .bvar 3]) her
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hi := instT_erT_forallE_rhs hAc (by otype : Tm env Γc (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 7) (.bvar 1)))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1)))))
      (by otype : Tm env Γc (erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have hc1 : Thm env Γc (ev liftC [lit 1, ev instC [ifzT (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) trueIT
          (ifzT (sub (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) (lit 1))
            (ifzT (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))
              (tagT 7 5 (pair (ElT (encExpr A) (erT (encExpr A) (.bvar 7) (.bvar 1))) (ElT (encExpr A) (erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1)))))))
              (tagT 7 5 (pair (erT (encExpr A) (.bvar 7) (.bvar 1)) (ElT (encExpr A) (erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))))))))
            (ifzT (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))
              (tagT 7 5 (pair trueST (erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1))))))
              (tagT 7 5 (pair (erT (encExpr A) (.bvar 7) (.bvar 1)) (erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))))))), .bvar 3, .bvar 2], .bvar 2] =ₒ
        ev liftC [lit 1, ifzT (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) trueIT
          (ifzT (sub (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))) (lit 1))
            (ifzT (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))
              (tagT 7 5 (pair (ElT (encExpr A) (ev instC [erT (encExpr A) (.bvar 7) (.bvar 1), .bvar 3, .bvar 2])) (ElT (encExpr A) (ev instC [erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1))), .bvar 3, S (.bvar 2)]))))
              (tagT 7 5 (pair (ev instC [erT (encExpr A) (.bvar 7) (.bvar 1), .bvar 3, .bvar 2]) (ElT (encExpr A) (ev instC [erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))), .bvar 3, S (.bvar 2)])))))
            (ifzT (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))
              (tagT 7 5 (pair trueST (ev instC [erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1))), .bvar 3, S (.bvar 2)])))
              (tagT 7 5 (pair (ev instC [erT (encExpr A) (.bvar 7) (.bvar 1), .bvar 3, .bvar 2]) (ev instC [erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))), .bvar 3, S (.bvar 2)]))))), .bvar 2]) := by
      have hc := ocongr (ev liftC [lit 1, .bvar 0, .bvar 3]) hi
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hl := liftT_erT_forallE_rhs hAc (by otype : Tm env Γc (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1)))))
      (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)))
      (by otype : Tm env Γc (ev instC [erT (encExpr A) (.bvar 7) (.bvar 1), .bvar 3, .bvar 2]))
      (by otype : Tm env Γc (ev instC [erT (encExpr A) (.bvar 6) (S (pair zero (.bvar 1))), .bvar 3, S (.bvar 2)]))
      (by otype : Tm env Γc (ev instC [erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))), .bvar 3, S (.bvar 2)]))
      (by otype : Tm env Γc (.bvar 2))
    have hmid := oerT_forallE_congr (encExpr A)
      (Thm.refl (by otype : Tm env Γc (flevelT (.bvar 6) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))))))
      (Thm.refl (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))))
      (sD.mp hj0) (sB0.mp (hj_c Obj.zeroTy)) (sBD.mp (hj_c (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)))))
    exact otrans hc0
      (otrans hc1
        (otrans hl
          (otrans hmid (osymm her))))
  · -- proj
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ihe; ointro_c; ointro_c; ointro_c; ointro_c hj0
    olift_c ihe
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hj0
    have se := Thm.allE (Thm.allE (Thm.allE ihe (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at se
    have her := erT_proj (encA := encExpr A) (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 1))
    have hc0 : Thm env Γc (liftT (lit 1) (instT (erT (encExpr A) (tagT 7 6 (pair (.bvar 7) (pair (.bvar 6) (.bvar 5)))) (.bvar 1)) (.bvar 3) (.bvar 2)) (.bvar 2) =ₒ
        liftT (lit 1) (instT (ifzT (flevelT (.bvar 5) (.bvar 1)) trueIT (tagT 7 6 (pair (.bvar 7) (pair (.bvar 6) (erT (encExpr A) (.bvar 5) (.bvar 1)))))) (.bvar 3) (.bvar 2)) (.bvar 2)) := by
      have hc := ocongr (liftT (lit 1) (instT (.bvar 0) (.bvar 4) (.bvar 3)) (.bvar 3)) her
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hi := instT_erT_proj_rhs (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6))
      (by otype : Tm env Γc (flevelT (.bvar 5) (.bvar 1))) (by otype : Tm env Γc (erT (encExpr A) (.bvar 5) (.bvar 1)))
      (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have hc1 : Thm env Γc (liftT (lit 1) (instT (ifzT (flevelT (.bvar 5) (.bvar 1)) trueIT (tagT 7 6 (pair (.bvar 7) (pair (.bvar 6) (erT (encExpr A) (.bvar 5) (.bvar 1)))))) (.bvar 3) (.bvar 2)) (.bvar 2) =ₒ
        liftT (lit 1) (ifzT (flevelT (.bvar 5) (.bvar 1)) trueIT (tagT 7 6 (pair (.bvar 7) (pair (.bvar 6) (instT (erT (encExpr A) (.bvar 5) (.bvar 1)) (.bvar 3) (.bvar 2)))))) (.bvar 2)) := by
      have hc := ocongr (liftT (lit 1) (.bvar 0) (.bvar 3)) hi
      simpa only [obj_simp, List.map_nil, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hl := liftT_erT_proj_rhs (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6))
      (by otype : Tm env Γc (flevelT (.bvar 5) (.bvar 1)))
      (by otype : Tm env Γc (instT (erT (encExpr A) (.bvar 5) (.bvar 1)) (.bvar 3) (.bvar 2)))
      (by otype : Tm env Γc (.bvar 2))
    have hmid := oerT_proj_congr (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6))
      (Thm.refl (by otype : Tm env Γc (flevelT (.bvar 5) (.bvar 1)))) (se.mp hj0)
    exact otrans hc0 (otrans hc1 (otrans hl (otrans hmid (osymm her))))

end ErUnfold

end Incomplete.FriedmanEr
