module

public import Incomplete.Int.EvalPR

/-!
# Structural laws of `EvalT` (`EvalT_det`, `EvalT_val_id`, `EvalT_app_left`, `β`/`ι` equivalences)

Proves all semantic laws of the call-by-name big-step evaluator `EvalT` from `EvalPR` inside any
`ObjEnv env` (in particular `bounded natEnv`):

- Trace-inversion lemmas `evalChkT_inv0..6` with strict `< t` bounds on all sub-traces;
- Pairwise disjointness of the 6 application value shapes (`lam`, `Nat.succ`, `IsRec0T..3T`);
- Determinism (`EvalT_det`: `EvalT e v₁ → EvalT e v₂ → v₁ = v₂`) by `Thm.sind`;
- Value idempotence (`EvalT_val_id`: `EvalT e v → EvalT v v`) by `Thm.sind`;
- Left-application congruence (`EvalT_app_left`: `EvalT f vf → EvalT (app vf a) v → EvalT (app f a) v`);
- Exact `β`, `ι₀`, and `ι_S` equivalences (`EvalT_beta_fw/bw`, `EvalT_iotaZero_fw/bw`,
  `EvalT_iotaSucc_fw/bw`).
-/

@[expose] public section

namespace Incomplete.EvalLaws
open Lean4Lean
open Obj hiding appT appT_liftN appT_inst lt_of_le_of_lt
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct FriedmanObj FriedmanSound Bimodal EvalPR

section
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

/-! ### Generic `ifz` zero-elimination and trace-step extraction -/

private theorem disjEH {A B Q : VExpr} (hA : env.HasType Γ A (.sort .zero))
    (hB : env.HasType Γ B (.sort .zero)) (hQ : env.HasType Γ Q (.sort .zero))
    (h : Thm env Γ (A ∨ₒ B))
    (k1 : Thm env (A :: Γ) A.lift → (∀ {P : VExpr}, Thm env Γ P → Thm env (A :: Γ) P.lift) → Thm env (A :: Γ) Q.lift)
    (k2 : Thm env (B :: Γ) B.lift → (∀ {P : VExpr}, Thm env Γ P → Thm env (B :: Γ) P.lift) → Thm env (B :: Γ) Q.lift) :
    Thm env Γ Q :=
  Thm.disjE hA hB hQ h (k1 (Thm.hyp .zero) fun hP => hP.weak (A := A)) (k2 (Thm.hyp .zero) fun hP => hP.weak (A := B))

/-- CPS elimination for `ev (ifz c a b) l = 0`: avoids lifting big PR terms inside `disjE`. -/
theorem ev_ifz_zero_elim {cP aP bP : PR} {l : List VExpr} {Q' : VExpr}
    (hl : Tms env Γ l) (hQ : env.HasType Γ Q' (.sort .zero))
    (h : Thm env Γ (ev (ifz cP aP bP) l =ₒ zero))
    (k0 : ∀ (Δ : List VExpr), Tms env Δ (l.map (fun x => x.liftN 1 0)) →
      Thm env Δ (ev cP (l.map (fun x => x.liftN 1 0)) =ₒ zero) →
      Thm env Δ (ev aP (l.map (fun x => x.liftN 1 0)) =ₒ zero) →
      (∀ {X : VExpr}, Tm env Γ X → Tm env Δ X.lift) →
      (∀ {P : VExpr}, env.HasType Γ P (.sort .zero) → env.HasType Δ P.lift (.sort .zero)) →
      Thm env Δ Q'.lift)
    (k1 : ∀ (Δ : List VExpr), Tms env Δ ((l.map (fun x => x.liftN 1 0)).map (fun x => x.liftN 1 0)) →
      Thm env Δ (ev bP ((l.map (fun x => x.liftN 1 0)).map (fun x => x.liftN 1 0)) =ₒ zero) →
      (∀ {X : VExpr}, Tm env Γ X → Tm env Δ X.lift.lift) →
      (∀ {P : VExpr}, env.HasType Γ P (.sort .zero) → env.HasType Δ P.lift.lift (.sort .zero)) →
      Thm env Δ Q'.lift.lift) :
    Thm env Γ Q' := by
  refine cases_zero_succ (evTy (f := cP) hl) hQ ?_ ?_
  · ointro h0
    let A0 := ev cP l =ₒ zero
    let Δ1 := A0 :: Γ
    have hl1 : Tms env Δ1 (l.map (fun x => x.liftN 1 0)) := hl.weak
    have h' : Thm env Δ1 (ev (ifz cP aP bP) (l.map (fun x => x.liftN 1 0)) =ₒ zero) := by
      have hw := h.weak (A := A0)
      rw [VExpr.lift, EqN_liftN, ev_liftN, zero_liftN] at hw; exact hw
    have ha0 : Thm env Δ1 (ev aP (l.map (fun x => x.liftN 1 0)) =ₒ zero) :=
      Thm.trans (evTy hl1) (evTy hl1) Obj.zeroTy
        (Thm.symm (evTy hl1) (evTy hl1) (ev_ifz_zero rfl hl1 h0)) h'
    exact k0 Δ1 hl1 h0 ha0 (fun hX => weakNat (B := A0) hX) (fun hP => weakTy (B := A0) hP)
  · ointro; ointro hm
    let A1 := ev cP (l.map (fun x => x.liftN 1 0)) =ₒ S (.bvar 0)
    let Δ2 := A1 :: nat :: Γ
    have hl2 : Tms env Δ2 ((l.map (fun x => x.liftN 1 0)).map (fun x => x.liftN 1 0)) := hl.weak.weak
    have h' : Thm env Δ2 (ev (ifz cP aP bP) ((l.map (fun x => x.liftN 1 0)).map (fun x => x.liftN 1 0)) =ₒ zero) := by
      have hw := (h.weak (A := nat)).weak (A := A1)
      rw [VExpr.lift, VExpr.lift, EqN_liftN, ev_liftN, zero_liftN, EqN_liftN, ev_liftN, zero_liftN] at hw; exact hw
    have hb0 : Thm env Δ2 (ev bP ((l.map (fun x => x.liftN 1 0)).map (fun x => x.liftN 1 0)) =ₒ zero) :=
      Thm.trans (evTy hl2) (evTy hl2) Obj.zeroTy
        (Thm.symm (evTy hl2) (evTy hl2) (ev_ifz_succ rfl hl2 (by otype : Tm env Δ2 (.bvar 1)) hm)) h'
    exact k1 Δ2 hl2 hb0 (fun hX => weakNat (B := A1) (weakNat (B := nat) hX)) (fun hP => weakTy (B := A1) (weakTy (B := nat) hP))

private theorem evalChkT_rule_zero {k : Nat} (hk : k < 7) {t : VExpr} (ht : Tm env Γ t)
    (hchk : Thm env Γ (evalChkT t =ₒ zero)) (hmod : Thm env Γ (Obj.mod 7 t =ₒ lit k)) :
    Thm env Γ (ev (evalRuleOf k) [t, hist evalStep t] =ₒ zero) := by
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  have h1 : Thm env Γ (evalChkT t =ₒ ev evalStep [t, hist evalStep t]) := evalChkT_unfold ht
  have h2 : Thm env Γ (ev evalStep [t, hist evalStep t] =ₒ ev (evalRuleOf k) [t, hist evalStep t]) :=
    ev_evalStep_tag hk ht (by otype) hmod
  have h3 : Thm env Γ (evalChkT t =ₒ ev (evalRuleOf k) [t, hist evalStep t]) :=
    Thm.trans (evalChkTTy ht) (evTy hl) (evTy hl) h1 h2
  exact Thm.trans (evTy hl) (evalChkTTy ht) Obj.zeroTy (Thm.symm (evalChkTTy ht) (evTy hl) h3) hchk

/-! ### Trace-inversion lemmas (`evalChkT_inv0..6`) -/

theorem evalChkT_inv0 {t : VExpr} (ht : Tm env Γ t)
    (hchk : Thm env Γ (evalChkT t =ₒ zero)) (hmod : Thm env Γ (Obj.mod 7 t =ₒ lit 0)) :
    Thm env Γ (neg (Obj.mod 7 (trET t) =ₒ lit 3)) ∧ Thm env Γ (trVT t =ₒ trET t) := by
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  have hr : Thm env Γ (ev evalRule0 [t, hist evalStep t] =ₒ zero) := evalChkT_rule_zero (by decide) ht hchk hmod
  simp only [evalRule0] at hr
  obtain ⟨h1, h2⟩ := andz_zero hl hr
  have h1' := ne_of_ev_notz_zero hl h1
  have h2' := eqz_zero hl h2
  orw [ev_trVC hl, ev_trEC hl] at h2'
  refine ⟨?_, h2'⟩
  ointro hm3
  let Δ := (Obj.mod 7 (trET t) =ₒ lit 3) :: Γ
  have hl' : Tms env Δ [t.lift, (hist evalStep t).lift] := by otype
  have h1'' : Thm env Δ (neg (ev (eqz (modC 7 (trEC (var 0))) (num 3)) [t.lift, (hist evalStep t).lift] =ₒ zero)) := by
    have hw := h1'.weak (A := Obj.mod 7 (trET t) =ₒ lit 3)
    rw [VExpr.lift, neg_liftN, EqN_liftN, ev_liftN, zero_liftN, List.map_cons, List.map_cons, List.map_nil] at hw
    exact hw
  have hm3' : Thm env Δ (Obj.mod 7 (trET t.lift) =ₒ lit 3) := by
    simpa only [obj_simp] using hm3
  refine h1''.mp (ev_eqz_of_eq hl' ?_)
  have hmc : Thm env Δ (ev (modC 7 (trEC (var 0))) [t.lift, (hist evalStep t).lift] =ₒ Obj.mod 7 (trET t.lift)) := by
    have h1 := ev_modC (k := 7) (f := trEC (var 0)) hl'
    have htr : Thm env Δ (ev (trEC (var 0)) [t.lift, (hist evalStep t).lift] =ₒ trET t.lift) := by
      have h0 := ev_trEC (c := var 0) hl'
      simpa only [ev_var, List.getD_cons_zero] using h0
    have h2 : Thm env Δ (Obj.mod 7 (ev (trEC (var 0)) [t.lift, (hist evalStep t).lift]) =ₒ Obj.mod 7 (trET t.lift)) :=
      (Thm.subst (M := Obj.mod 7 (.bvar 0) =ₒ Obj.mod 7 (trET t.lift).lift) (by otype)
        (Thm.symm (evTy hl') (by otype) htr) (by otype) (evTy hl')
        ((Thm.refl (by otype : Tm env Δ (Obj.mod 7 (trET t.lift)))).cast (by simp only [obj_simp]))).cast (by simp only [obj_simp])
    have h3 : Thm env Δ (ev (modC 7 (trEC (var 0))) [t.lift, (hist evalStep t).lift] =ₒ
        Obj.mod 7 (ev (trEC (var 0)) [t.lift, (hist evalStep t).lift])) := by
      exact Thm.trans (evTy hl') (by otype) (by otype) h1 (Thm.symm (by otype) (by otype) (mod_eq (evTy hl')))
    exact Thm.trans (evTy hl') (by otype) (by otype) h3 h2
  exact Thm.trans (evTy hl') (by otype) (litTy 3) hmc hm3'

theorem evalChkT_inv1 {t : VExpr} (ht : Tm env Γ t)
    (hchk : Thm env Γ (evalChkT t =ₒ zero)) (hmod : Thm env Γ (Obj.mod 7 t =ₒ lit 1)) :
    let e := trET t; let v := trVT t; let t1 := fst (trBT t); let t2 := snd (trBT t)
    Thm env Γ (Obj.mod 7 e =ₒ lit 3) ∧
    Thm env Γ (t1 <ₒ t) ∧ Thm env Γ (t2 <ₒ t) ∧
    Thm env Γ (evalChkT t1 =ₒ zero) ∧ Thm env Γ (evalChkT t2 =ₒ zero) ∧
    Thm env Γ (trET t1 =ₒ fst (Obj.div 7 e)) ∧
    Thm env Γ (Obj.mod 7 (trVT t1) =ₒ lit 4) ∧
    Thm env Γ (trET t2 =ₒ instT (snd (Obj.div 7 (trVT t1))) (snd (Obj.div 7 e)) zero) ∧
    Thm env Γ (trVT t2 =ₒ v) := by
  intro e v t1 t2
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  have hr : Thm env Γ (ev evalRule1 [t, hist evalStep t] =ₒ zero) := evalChkT_rule_zero (by decide) ht hchk hmod
  simp only [evalRule1] at hr
  obtain ⟨hmod3, hr⟩ := andz_zero hl hr
  obtain ⟨hht1, hr⟩ := andz_zero hl hr
  obtain ⟨hht2, hr⟩ := andz_zero hl hr
  obtain ⟨hE1, hr⟩ := andz_zero hl hr
  obtain ⟨hmod4, hr⟩ := andz_zero hl hr
  obtain ⟨hE2, hV2⟩ := andz_zero hl hr
  have hbd_lt : Thm env Γ (trBT t <ₒ t) := trBT_lt_of_mod_pos (by decide) ht hmod
  have ht1_lt : Thm env Γ (t1 <ₒ t) := EvalPR.lt_of_le_of_lt (by otype) (by otype) ht (ExprPR.fst_le (by otype)) hbd_lt
  have ht2_lt : Thm env Γ (t2 <ₒ t) := EvalPR.lt_of_le_of_lt (by otype) (by otype) ht (ExprPR.snd_le (by otype)) hbd_lt
  have hft1 : Thm env Γ (ev (fstC (trBC (var 0))) [t, hist evalStep t] =ₒ t1) := by
    orw [ev_fstC hl, ev_trBC hl]
  have hft2 : Thm env Γ (ev (sndC (trBC (var 0))) [t, hist evalStep t] =ₒ t2) := by
    orw [ev_sndC hl, ev_trBC hl]
  have hlt1 : Thm env Γ (ev (fstC (trBC (var 0))) [t, hist evalStep t] <ₒ t) := by orw [hft1]; exact ht1_lt
  have hlt2 : Thm env Γ (ev (sndC (trBC (var 0))) [t, hist evalStep t] <ₒ t) := by orw [hft2]; exact ht2_lt
  refine ⟨?_, ht1_lt, ht2_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := eqz_zero hl hmod3; orw [ev_modC hl, ← mod_eq, ev_trEC hl] at h; exact h
  · orw [ev_histAt_eval ht hlt1, hft1] at hht1; exact hht1
  · orw [ev_histAt_eval ht hlt2, hft2] at hht2; exact hht2
  · have h := eqz_zero hl hE1; orw [ev_trEC hl, hft1, ev_fstC hl, ev_divC hl, ← div_eq, ev_trEC hl] at h; exact h
  · have h := eqz_zero hl hmod4; orw [ev_modC hl, ← mod_eq, ev_trVC hl, hft1] at h; exact h
  · have h := eqz_zero hl hE2
    orw [ev_trEC hl, hft2, ev_instP hl, ev_sndC hl, ev_divC hl, ← div_eq, ev_trVC hl, hft1,
      ev_sndC hl, ev_divC hl, ← div_eq, ev_trEC hl] at h
    exact h
  · have h := eqz_zero hl hV2; orw [ev_trVC hl, hft2, ev_trVC hl] at h; exact h

theorem evalChkT_inv2 {t : VExpr} (ht : Tm env Γ t)
    (hchk : Thm env Γ (evalChkT t =ₒ zero)) (hmod : Thm env Γ (Obj.mod 7 t =ₒ lit 2)) :
    let e := trET t; let v := trVT t; let t1 := trBT t
    Thm env Γ (Obj.mod 7 e =ₒ lit 3) ∧
    Thm env Γ (t1 <ₒ t) ∧ Thm env Γ (evalChkT t1 =ₒ zero) ∧
    Thm env Γ (trET t1 =ₒ fst (Obj.div 7 e)) ∧
    Thm env Γ (trVT t1 =ₒ numT succCode) ∧
    Thm env Γ (v =ₒ appT (numT succCode) (snd (Obj.div 7 e))) := by
  intro e v t1
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  have hr : Thm env Γ (ev evalRule2 [t, hist evalStep t] =ₒ zero) := evalChkT_rule_zero (by decide) ht hchk hmod
  simp only [evalRule2] at hr
  obtain ⟨hmod3, hr⟩ := andz_zero hl hr
  obtain ⟨hht1, hr⟩ := andz_zero hl hr
  obtain ⟨hE1, hr⟩ := andz_zero hl hr
  obtain ⟨hV1, hv_eq⟩ := andz_zero hl hr
  have ht1_lt : Thm env Γ (t1 <ₒ t) := trBT_lt_of_mod_pos (by decide) ht hmod
  have hlt1 : Thm env Γ (ev (trBC (var 0)) [t, hist evalStep t] <ₒ t) := by
    orw [ev_trBC hl]; exact ht1_lt
  refine ⟨?_, ht1_lt, ?_, ?_, ?_, ?_⟩
  · have h := eqz_zero hl hmod3; orw [ev_modC hl, ← mod_eq, ev_trEC hl] at h; exact h
  · orw [ev_histAt_eval ht hlt1, ev_trBC hl] at hht1; exact hht1
  · have h := eqz_zero hl hE1; orw [ev_trEC hl, ev_trBC hl, ev_fstC hl, ev_divC hl, ← div_eq, ev_trEC hl] at h; exact h
  · have h := eqz_zero hl hV1; rw [ev_numC_ctx] at h; orw [ev_trVC hl, ev_trBC hl] at h; exact h
  · have h := eqz_zero hl hv_eq
    orw [ev_trVC hl, ev_appPR hl, ev_sndC hl, ev_divC hl, ← div_eq, ev_trEC hl] at h
    rw [ev_numC_ctx] at h; exact h

theorem evalChkT_inv3 {t : VExpr} (ht : Tm env Γ t)
    (hchk : Thm env Γ (evalChkT t =ₒ zero)) (hmod : Thm env Γ (Obj.mod 7 t =ₒ lit 3)) :
    let e := trET t; let v := trVT t; let t1 := trBT t
    Thm env Γ (Obj.mod 7 e =ₒ lit 3) ∧
    Thm env Γ (t1 <ₒ t) ∧ Thm env Γ (evalChkT t1 =ₒ zero) ∧
    Thm env Γ (trET t1 =ₒ fst (Obj.div 7 e)) ∧
    Thm env Γ (IsRec0T (trVT t1)) ∧
    Thm env Γ (v =ₒ appT (trVT t1) (snd (Obj.div 7 e))) := by
  intro e v t1
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  have hr : Thm env Γ (ev evalRule3 [t, hist evalStep t] =ₒ zero) := evalChkT_rule_zero (by decide) ht hchk hmod
  simp only [evalRule3] at hr
  obtain ⟨hmod3, hr⟩ := andz_zero hl hr
  obtain ⟨hht1, hr⟩ := andz_zero hl hr
  obtain ⟨hE1, hr⟩ := andz_zero hl hr
  obtain ⟨hrec, hv_eq⟩ := andz_zero hl hr
  have ht1_lt : Thm env Γ (t1 <ₒ t) := trBT_lt_of_mod_pos (by decide) ht hmod
  have hlt1 : Thm env Γ (ev (trBC (var 0)) [t, hist evalStep t] <ₒ t) := by
    orw [ev_trBC hl]; exact ht1_lt
  refine ⟨?_, ht1_lt, ?_, ?_, ?_, ?_⟩
  · have h := eqz_zero hl hmod3; orw [ev_modC hl, ← mod_eq, ev_trEC hl] at h; exact h
  · orw [ev_histAt_eval ht hlt1, ev_trBC hl] at hht1; exact hht1
  · have h := eqz_zero hl hE1; orw [ev_trEC hl, ev_trBC hl, ev_fstC hl, ev_divC hl, ← div_eq, ev_trEC hl] at h; exact h
  · have h := (ev_isRec0C_iff hl).1 hrec; orw [ev_trVC hl, ev_trBC hl] at h; exact h
  · have h := eqz_zero hl hv_eq
    orw [ev_trVC hl, ev_appPR hl, ev_trVC hl, ev_trBC hl, ev_sndC hl, ev_divC hl, ← div_eq, ev_trEC hl] at h
    exact h

theorem evalChkT_inv4 {t : VExpr} (ht : Tm env Γ t)
    (hchk : Thm env Γ (evalChkT t =ₒ zero)) (hmod : Thm env Γ (Obj.mod 7 t =ₒ lit 4)) :
    let e := trET t; let v := trVT t; let t1 := trBT t
    Thm env Γ (Obj.mod 7 e =ₒ lit 3) ∧
    Thm env Γ (t1 <ₒ t) ∧ Thm env Γ (evalChkT t1 =ₒ zero) ∧
    Thm env Γ (trET t1 =ₒ fst (Obj.div 7 e)) ∧
    Thm env Γ (IsRec1T (trVT t1)) ∧
    Thm env Γ (v =ₒ appT (trVT t1) (snd (Obj.div 7 e))) := by
  intro e v t1
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  have hr : Thm env Γ (ev evalRule4 [t, hist evalStep t] =ₒ zero) := evalChkT_rule_zero (by decide) ht hchk hmod
  simp only [evalRule4] at hr
  obtain ⟨hmod3, hr⟩ := andz_zero hl hr
  obtain ⟨hht1, hr⟩ := andz_zero hl hr
  obtain ⟨hE1, hr⟩ := andz_zero hl hr
  obtain ⟨hrec, hv_eq⟩ := andz_zero hl hr
  have ht1_lt : Thm env Γ (t1 <ₒ t) := trBT_lt_of_mod_pos (by decide) ht hmod
  have hlt1 : Thm env Γ (ev (trBC (var 0)) [t, hist evalStep t] <ₒ t) := by
    orw [ev_trBC hl]; exact ht1_lt
  refine ⟨?_, ht1_lt, ?_, ?_, ?_, ?_⟩
  · have h := eqz_zero hl hmod3; orw [ev_modC hl, ← mod_eq, ev_trEC hl] at h; exact h
  · orw [ev_histAt_eval ht hlt1, ev_trBC hl] at hht1; exact hht1
  · have h := eqz_zero hl hE1; orw [ev_trEC hl, ev_trBC hl, ev_fstC hl, ev_divC hl, ← div_eq, ev_trEC hl] at h; exact h
  · have h := (ev_isRec1C_iff hl).1 hrec; orw [ev_trVC hl, ev_trBC hl] at h; exact h
  · have h := eqz_zero hl hv_eq
    orw [ev_trVC hl, ev_appPR hl, ev_trVC hl, ev_trBC hl, ev_sndC hl, ev_divC hl, ← div_eq, ev_trEC hl] at h
    exact h

theorem evalChkT_inv5 {t : VExpr} (ht : Tm env Γ t)
    (hchk : Thm env Γ (evalChkT t =ₒ zero)) (hmod : Thm env Γ (Obj.mod 7 t =ₒ lit 5)) :
    let e := trET t; let v := trVT t; let t1 := trBT t
    Thm env Γ (Obj.mod 7 e =ₒ lit 3) ∧
    Thm env Γ (t1 <ₒ t) ∧ Thm env Γ (evalChkT t1 =ₒ zero) ∧
    Thm env Γ (trET t1 =ₒ fst (Obj.div 7 e)) ∧
    Thm env Γ (IsRec2T (trVT t1)) ∧
    Thm env Γ (v =ₒ appT (trVT t1) (snd (Obj.div 7 e))) := by
  intro e v t1
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  have hr : Thm env Γ (ev evalRule5 [t, hist evalStep t] =ₒ zero) := evalChkT_rule_zero (by decide) ht hchk hmod
  simp only [evalRule5] at hr
  obtain ⟨hmod3, hr⟩ := andz_zero hl hr
  obtain ⟨hht1, hr⟩ := andz_zero hl hr
  obtain ⟨hE1, hr⟩ := andz_zero hl hr
  obtain ⟨hrec, hv_eq⟩ := andz_zero hl hr
  have ht1_lt : Thm env Γ (t1 <ₒ t) := trBT_lt_of_mod_pos (by decide) ht hmod
  have hlt1 : Thm env Γ (ev (trBC (var 0)) [t, hist evalStep t] <ₒ t) := by
    orw [ev_trBC hl]; exact ht1_lt
  refine ⟨?_, ht1_lt, ?_, ?_, ?_, ?_⟩
  · have h := eqz_zero hl hmod3; orw [ev_modC hl, ← mod_eq, ev_trEC hl] at h; exact h
  · orw [ev_histAt_eval ht hlt1, ev_trBC hl] at hht1; exact hht1
  · have h := eqz_zero hl hE1; orw [ev_trEC hl, ev_trBC hl, ev_fstC hl, ev_divC hl, ← div_eq, ev_trEC hl] at h; exact h
  · have h := (ev_isRec2C_iff hl).1 hrec; orw [ev_trVC hl, ev_trBC hl] at h; exact h
  · have h := eqz_zero hl hv_eq
    orw [ev_trVC hl, ev_appPR hl, ev_trVC hl, ev_trBC hl, ev_sndC hl, ev_divC hl, ← div_eq, ev_trEC hl] at h
    exact h

/-- Helper unpacking the `r6Zero` branch of `evalRule6`. -/
private theorem evalRule6_zero_inv {t : VExpr} (ht : Tm env Γ t)
    (hvn : Thm env Γ (ev (eqz (trVC (fstC (sndC (trBC (var 0))))) (numC zeroCode)) [t, hist evalStep t] =ₒ zero))
    (hbr : Thm env Γ (ev (andz (eqz (trEC (sndC (sndC (trBC (var 0)))))
        (sndC (divC 7 (fstC (divC 7 (trVC (fstC (trBC (var 0)))))))))
      (eqz (trVC (sndC (sndC (trBC (var 0))))) (trVC (var 0)))) [t, hist evalStep t] =ₒ zero)) :
    let t1 := fst (trBT t); let t2 := fst (snd (trBT t)); let t3 := snd (snd (trBT t))
    Thm env Γ (trVT t2 =ₒ numT zeroCode ∧ₒ
      (trET t3 =ₒ snd (Obj.div 7 (fst (Obj.div 7 (trVT t1)))) ∧ₒ trVT t3 =ₒ trVT t)) := by
  intro t1 t2 t3
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  obtain ⟨h3e, h3v⟩ := andz_zero hl hbr
  have hft1 : Thm env Γ (ev (fstC (trBC (var 0))) [t, hist evalStep t] =ₒ t1) := by orw [ev_fstC hl, ev_trBC hl]
  have hft2 : Thm env Γ (ev (fstC (sndC (trBC (var 0)))) [t, hist evalStep t] =ₒ t2) := by
    orw [ev_fstC hl, ev_sndC hl, ev_trBC hl]
  have hft3 : Thm env Γ (ev (sndC (sndC (trBC (var 0)))) [t, hist evalStep t] =ₒ t3) := by
    orw [ev_sndC hl, ev_sndC hl, ev_trBC hl]
  have hvn0 : Thm env Γ (trVT t2 =ₒ numT zeroCode) := by
    have h := eqz_zero hl hvn; rw [ev_numC_ctx] at h; orw [ev_trVC hl, hft2] at h; exact h
  have h3e' : Thm env Γ (trET t3 =ₒ snd (Obj.div 7 (fst (Obj.div 7 (trVT t1))))) := by
    have h := eqz_zero hl h3e
    orw [ev_trEC hl, hft3, ev_sndC hl, ev_divC hl, ← div_eq, ev_fstC hl, ev_divC hl, ← div_eq,
      ev_trVC hl, hft1] at h
    exact h
  have h3v' : Thm env Γ (trVT t3 =ₒ trVT t) := by
    have h := eqz_zero hl h3v; orw [ev_trVC hl, hft3, ev_trVC hl] at h; exact h
  exact Thm.conjI (by otype) (by otype) hvn0 (Thm.conjI (by otype) (by otype) h3e' h3v')

/-- Helper unpacking the `r6Succ` branch of `evalRule6` (part 1: `vn` shape). -/
private theorem evalRule6_succ_vn {t : VExpr} (ht : Tm env Γ t)
    (hvm3 : Thm env Γ (ev (eqz (modC 7 (trVC (fstC (sndC (trBC (var 0)))))) (num 3)) [t, hist evalStep t] =ₒ zero))
    (hvf_s : Thm env Γ (ev (eqz (fstC (divC 7 (trVC (fstC (sndC (trBC (var 0))))))) (numC succCode)) [t, hist evalStep t] =ₒ zero)) :
    let vn := trVT (fst (snd (trBT t)))
    Thm env Γ (Obj.mod 7 vn =ₒ lit 3) ∧ Thm env Γ (fst (Obj.div 7 vn) =ₒ numT succCode) := by
  intro vn
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  have hft2 : Thm env Γ (ev (fstC (sndC (trBC (var 0)))) [t, hist evalStep t] =ₒ fst (snd (trBT t))) := by
    orw [ev_fstC hl, ev_sndC hl, ev_trBC hl]
  have hvn_ev : Thm env Γ (ev (trVC (fstC (sndC (trBC (var 0))))) [t, hist evalStep t] =ₒ vn) := by
    orw [ev_trVC hl, hft2]
  refine ⟨?_, ?_⟩
  · have h := eqz_zero hl hvm3; orw [ev_modC hl, ← mod_eq, hvn_ev] at h; exact h
  · have h := eqz_zero hl hvf_s; rw [ev_numC_ctx] at h; orw [ev_fstC hl, ev_divC hl, ← div_eq, hvn_ev] at h; exact h

/-- Helper unpacking the `r6Succ` branch of `evalRule6` (part 2: `t3` expression). -/
private theorem evalRule6_succ_e3 {t : VExpr} (ht : Tm env Γ t)
    (h3e : Thm env Γ (ev (eqz (trEC (sndC (sndC (trBC (var 0)))))
      (appPR (appPR (sndC (divC 7 (trVC (fstC (trBC (var 0)))))) (sndC (divC 7 (trVC (fstC (sndC (trBC (var 0))))))))
        (appPR (trVC (fstC (trBC (var 0)))) (sndC (divC 7 (trVC (fstC (sndC (trBC (var 0)))))))))) [t, hist evalStep t] =ₒ zero)) :
    let t1 := fst (trBT t); let t2 := fst (snd (trBT t)); let t3 := snd (snd (trBT t))
    let vf := trVT t1; let vn := trVT t2
    Thm env Γ (trET t3 =ₒ appT (appT (snd (Obj.div 7 vf)) (snd (Obj.div 7 vn))) (appT vf (snd (Obj.div 7 vn)))) := by
  intro t1 t2 t3 vf vn
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  have hft1 : Thm env Γ (ev (fstC (trBC (var 0))) [t, hist evalStep t] =ₒ t1) := by orw [ev_fstC hl, ev_trBC hl]
  have hft2 : Thm env Γ (ev (fstC (sndC (trBC (var 0)))) [t, hist evalStep t] =ₒ t2) := by
    orw [ev_fstC hl, ev_sndC hl, ev_trBC hl]
  have hft3 : Thm env Γ (ev (sndC (sndC (trBC (var 0)))) [t, hist evalStep t] =ₒ t3) := by
    orw [ev_sndC hl, ev_sndC hl, ev_trBC hl]
  have hvf_ev : Thm env Γ (ev (trVC (fstC (trBC (var 0)))) [t, hist evalStep t] =ₒ vf) := by orw [ev_trVC hl, hft1]
  have hvn_ev : Thm env Γ (ev (trVC (fstC (sndC (trBC (var 0))))) [t, hist evalStep t] =ₒ vn) := by orw [ev_trVC hl, hft2]
  have hs_ev : Thm env Γ (ev (sndC (divC 7 (trVC (fstC (trBC (var 0)))))) [t, hist evalStep t] =ₒ snd (Obj.div 7 vf)) := by
    orw [ev_sndC hl, ev_divC hl, ← div_eq, hvf_ev]
  have hk_ev : Thm env Γ (ev (sndC (divC 7 (trVC (fstC (sndC (trBC (var 0))))))) [t, hist evalStep t] =ₒ snd (Obj.div 7 vn)) := by
    orw [ev_sndC hl, ev_divC hl, ← div_eq, hvn_ev]
  have hTvf : Tm env Γ vf := by otype
  have hTvn : Tm env Γ vn := by otype
  have hTs : Tm env Γ (snd (Obj.div 7 vf)) := by otype
  have hTk : Tm env Γ (snd (Obj.div 7 vn)) := by otype
  have hrhs1 : Thm env Γ (ev (appPR (sndC (divC 7 (trVC (fstC (trBC (var 0))))))
        (sndC (divC 7 (trVC (fstC (sndC (trBC (var 0)))))))) [t, hist evalStep t] =ₒ
      appT (snd (Obj.div 7 vf)) (snd (Obj.div 7 vn))) :=
    Thm.trans (evTy hl) (appTTy (evTy hl) (evTy hl)) (appTTy hTs hTk) (ev_appPR hl)
      (appT_congr (evTy hl) hTs (evTy hl) hTk hs_ev hk_ev)
  have hrhs2 : Thm env Γ (ev (appPR (trVC (fstC (trBC (var 0))))
        (sndC (divC 7 (trVC (fstC (sndC (trBC (var 0)))))))) [t, hist evalStep t] =ₒ
      appT vf (snd (Obj.div 7 vn))) :=
    Thm.trans (evTy hl) (appTTy (evTy hl) (evTy hl)) (appTTy hTvf hTk) (ev_appPR hl)
      (appT_congr (evTy hl) hTvf (evTy hl) hTk hvf_ev hk_ev)
  have hrhs : Thm env Γ (ev (appPR (appPR (sndC (divC 7 (trVC (fstC (trBC (var 0))))))
        (sndC (divC 7 (trVC (fstC (sndC (trBC (var 0))))))))
      (appPR (trVC (fstC (trBC (var 0)))) (sndC (divC 7 (trVC (fstC (sndC (trBC (var 0)))))))))
      [t, hist evalStep t] =ₒ appT (appT (snd (Obj.div 7 vf)) (snd (Obj.div 7 vn))) (appT vf (snd (Obj.div 7 vn)))) :=
    Thm.trans (evTy hl) (appTTy (evTy hl) (evTy hl)) (appTTy (appTTy hTs hTk) (appTTy hTvf hTk)) (ev_appPR hl)
      (appT_congr (evTy hl) (appTTy hTs hTk) (evTy hl) (appTTy hTvf hTk) hrhs1 hrhs2)
  have h := eqz_zero hl h3e
  have hlhs : Thm env Γ (ev (trEC (sndC (sndC (trBC (var 0))))) [t, hist evalStep t] =ₒ trET t3) := by
    orw [ev_trEC hl, hft3]
  exact Thm.trans (trETTy (by otype)) (evTy hl) (appTTy (appTTy hTs hTk) (appTTy hTvf hTk))
    (Thm.symm (evTy hl) (trETTy (by otype)) hlhs)
    (Thm.trans (evTy hl) (evTy hl) (appTTy (appTTy hTs hTk) (appTTy hTvf hTk)) h hrhs)

/-- Helper unpacking the `r6Succ` branch of `evalRule6`. -/
private theorem evalRule6_succ_inv {t : VExpr} (ht : Tm env Γ t)
    (hbr : Thm env Γ (ev (andz (eqz (modC 7 (trVC (fstC (sndC (trBC (var 0)))))) (num 3))
      (andz (eqz (fstC (divC 7 (trVC (fstC (sndC (trBC (var 0))))))) (numC succCode))
        (andz (eqz (trEC (sndC (sndC (trBC (var 0)))))
          (appPR (appPR (sndC (divC 7 (trVC (fstC (trBC (var 0)))))) (sndC (divC 7 (trVC (fstC (sndC (trBC (var 0))))))))
            (appPR (trVC (fstC (trBC (var 0)))) (sndC (divC 7 (trVC (fstC (sndC (trBC (var 0))))))))))
          (eqz (trVC (sndC (sndC (trBC (var 0))))) (trVC (var 0)))))) [t, hist evalStep t] =ₒ zero)) :
    let t1 := fst (trBT t); let t2 := fst (snd (trBT t)); let t3 := snd (snd (trBT t))
    let vf := trVT t1; let vn := trVT t2
    Thm env Γ (Obj.mod 7 vn =ₒ lit 3 ∧ₒ (fst (Obj.div 7 vn) =ₒ numT succCode ∧ₒ
      (trET t3 =ₒ appT (appT (snd (Obj.div 7 vf)) (snd (Obj.div 7 vn))) (appT vf (snd (Obj.div 7 vn))) ∧ₒ
        trVT t3 =ₒ trVT t))) := by
  intro t1 t2 t3 vf vn
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  obtain ⟨hvm3, hbr⟩ := andz_zero hl hbr
  obtain ⟨hvf_s, hbr⟩ := andz_zero hl hbr
  obtain ⟨h3e, h3v⟩ := andz_zero hl hbr
  obtain ⟨hvm3', hvf_s'⟩ := evalRule6_succ_vn ht hvm3 hvf_s
  have h3e' := evalRule6_succ_e3 ht h3e
  have h3v' : Thm env Γ (trVT t3 =ₒ trVT t) := by
    have hft3 : Thm env Γ (ev (sndC (sndC (trBC (var 0)))) [t, hist evalStep t] =ₒ t3) := by
      orw [ev_sndC hl, ev_sndC hl, ev_trBC hl]
    have h := eqz_zero hl h3v; orw [ev_trVC hl, hft3, ev_trVC hl] at h; exact h
  have hT3e : env.HasType Γ (trET t3 =ₒ appT (appT (snd (Obj.div 7 vf)) (snd (Obj.div 7 vn))) (appT vf (snd (Obj.div 7 vn)))) (.sort .zero) :=
    EqNTy (by otype) (appTTy (appTTy (by otype) (by otype)) (appTTy (by otype) (by otype)))
  have hT3v : env.HasType Γ (trVT t3 =ₒ trVT t) (.sort .zero) := EqNTy (by otype) (by otype)
  have hTfs : env.HasType Γ (fst (Obj.div 7 vn) =ₒ numT succCode) (.sort .zero) := EqNTy (by otype) (by otype)
  have hTm3 : env.HasType Γ (Obj.mod 7 vn =ₒ lit 3) (.sort .zero) := EqNTy (by otype) (litTy 3)
  exact Thm.conjI hTm3 (conjTy hTfs (conjTy hT3e hT3v)) hvm3'
    (Thm.conjI hTfs (conjTy hT3e hT3v) hvf_s' (Thm.conjI hT3e hT3v h3e' h3v'))

theorem evalChkT_inv6 {t : VExpr} (ht : Tm env Γ t)
    (hchk : Thm env Γ (evalChkT t =ₒ zero)) (hmod : Thm env Γ (Obj.mod 7 t =ₒ lit 6)) :
    let e := trET t; let v := trVT t
    let t1 := fst (trBT t); let t2 := fst (snd (trBT t)); let t3 := snd (snd (trBT t))
    let vf := trVT t1; let vn := trVT t2
    Thm env Γ (Obj.mod 7 e =ₒ lit 3) ∧
    Thm env Γ (t1 <ₒ t) ∧ Thm env Γ (t2 <ₒ t) ∧ Thm env Γ (t3 <ₒ t) ∧
    Thm env Γ (evalChkT t1 =ₒ zero) ∧ Thm env Γ (evalChkT t2 =ₒ zero) ∧ Thm env Γ (evalChkT t3 =ₒ zero) ∧
    Thm env Γ (trET t1 =ₒ fst (Obj.div 7 e)) ∧
    Thm env Γ (IsRec3T vf) ∧
    Thm env Γ (trET t2 =ₒ snd (Obj.div 7 e)) ∧
    Thm env Γ (
      (vn =ₒ numT zeroCode ∧ₒ (trET t3 =ₒ snd (Obj.div 7 (fst (Obj.div 7 vf))) ∧ₒ trVT t3 =ₒ v)) ∨ₒ
      (Obj.mod 7 vn =ₒ lit 3 ∧ₒ (fst (Obj.div 7 vn) =ₒ numT succCode ∧ₒ
        (trET t3 =ₒ appT (appT (snd (Obj.div 7 vf)) (snd (Obj.div 7 vn))) (appT vf (snd (Obj.div 7 vn))) ∧ₒ
          trVT t3 =ₒ v)))) := by
  intro e v t1 t2 t3 vf vn
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  have hr : Thm env Γ (ev evalRule6 [t, hist evalStep t] =ₒ zero) := evalChkT_rule_zero (by decide) ht hchk hmod
  simp only [evalRule6] at hr
  obtain ⟨hmod3, hr⟩ := andz_zero hl hr
  obtain ⟨hht1, hr⟩ := andz_zero hl hr
  obtain ⟨hht2, hr⟩ := andz_zero hl hr
  obtain ⟨hht3, hr⟩ := andz_zero hl hr
  obtain ⟨hE1, hr⟩ := andz_zero hl hr
  obtain ⟨hrec, hr⟩ := andz_zero hl hr
  obtain ⟨hE2, hbranch⟩ := andz_zero hl hr
  have hbd_lt : Thm env Γ (trBT t <ₒ t) := trBT_lt_of_mod_pos (by decide) ht hmod
  have ht1_lt : Thm env Γ (t1 <ₒ t) := EvalPR.lt_of_le_of_lt (by otype) (by otype) ht (ExprPR.fst_le (by otype)) hbd_lt
  have hsnd_lt : Thm env Γ (snd (trBT t) <ₒ t) :=
    EvalPR.lt_of_le_of_lt (by otype) (by otype) ht (ExprPR.snd_le (by otype)) hbd_lt
  have ht2_lt : Thm env Γ (t2 <ₒ t) := EvalPR.lt_of_le_of_lt (by otype) (by otype) ht (ExprPR.fst_le (by otype)) hsnd_lt
  have ht3_lt : Thm env Γ (t3 <ₒ t) := EvalPR.lt_of_le_of_lt (by otype) (by otype) ht (ExprPR.snd_le (by otype)) hsnd_lt
  have hft1 : Thm env Γ (ev (fstC (trBC (var 0))) [t, hist evalStep t] =ₒ t1) := by
    orw [ev_fstC hl, ev_trBC hl]
  have hft2 : Thm env Γ (ev (fstC (sndC (trBC (var 0)))) [t, hist evalStep t] =ₒ t2) := by
    orw [ev_fstC hl, ev_sndC hl, ev_trBC hl]
  have hft3 : Thm env Γ (ev (sndC (sndC (trBC (var 0)))) [t, hist evalStep t] =ₒ t3) := by
    orw [ev_sndC hl, ev_sndC hl, ev_trBC hl]
  have hlt1 : Thm env Γ (ev (fstC (trBC (var 0))) [t, hist evalStep t] <ₒ t) := by orw [hft1]; exact ht1_lt
  have hlt2 : Thm env Γ (ev (fstC (sndC (trBC (var 0)))) [t, hist evalStep t] <ₒ t) := by orw [hft2]; exact ht2_lt
  have hlt3 : Thm env Γ (ev (sndC (sndC (trBC (var 0)))) [t, hist evalStep t] <ₒ t) := by orw [hft3]; exact ht3_lt
  refine ⟨?_, ht1_lt, ht2_lt, ht3_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := eqz_zero hl hmod3; orw [ev_modC hl, ← mod_eq, ev_trEC hl] at h; exact h
  · orw [ev_histAt_eval ht hlt1, hft1] at hht1; exact hht1
  · orw [ev_histAt_eval ht hlt2, hft2] at hht2; exact hht2
  · orw [ev_histAt_eval ht hlt3, hft3] at hht3; exact hht3
  · have h := eqz_zero hl hE1; orw [ev_trEC hl, hft1, ev_fstC hl, ev_divC hl, ← div_eq, ev_trEC hl] at h; exact h
  · have h := (ev_isRec3C_iff hl).1 hrec; orw [ev_trVC hl, hft1] at h; exact h
  · have h := eqz_zero hl hE2; orw [ev_trEC hl, hft2, ev_sndC hl, ev_divC hl, ← div_eq, ev_trEC hl] at h; exact h
  · have hAty : env.HasType Γ (vn =ₒ numT zeroCode ∧ₒ (trET t3 =ₒ snd (Obj.div 7 (fst (Obj.div 7 vf))) ∧ₒ trVT t3 =ₒ v)) (.sort .zero) := by otype
    have hBty : env.HasType Γ (Obj.mod 7 vn =ₒ lit 3 ∧ₒ (fst (Obj.div 7 vn) =ₒ numT succCode ∧ₒ
        (trET t3 =ₒ appT (appT (snd (Obj.div 7 vf)) (snd (Obj.div 7 vn))) (appT vf (snd (Obj.div 7 vn))) ∧ₒ
          trVT t3 =ₒ v))) (.sort .zero) := by otype
    refine ev_ifz_zero_elim hl (disjTy hAty hBty) hbranch
      (fun Δ1 _ hvn hbr0 wk1 wk1Ty => ?_) (fun Δ2 _ hbr1 wk2 wk2Ty => ?_)
    · have ht1 : Tm env Δ1 t.lift := wk1 ht
      have hlist1 : List.map (fun x => x.liftN 1 0) [t, hist evalStep t] = [t.lift, hist evalStep t.lift] := by
        simp only [List.map_cons, List.map_nil, VExpr.lift, ev_liftN]
      have hvn' := hvn.cast (by rw [hlist1])
      have hbr0' := hbr0.cast (by rw [hlist1])
      rw [VExpr.lift, disj_liftN]
      refine Thm.disjI1 (wk1Ty hAty) (wk1Ty hBty) ?_
      exact (evalRule6_zero_inv ht1 hvn' hbr0').cast (by dsimp only [e, v, t1, t2, t3, vf, vn]; simp only [VExpr.lift, obj_simp])
    · have ht2 : Tm env Δ2 t.lift.lift := wk2 ht
      have hlist2 : List.map (fun x => x.liftN 1 0) (List.map (fun x => x.liftN 1 0) [t, hist evalStep t]) =
          [t.lift.lift, hist evalStep t.lift.lift] := by
        simp only [List.map_cons, List.map_nil, VExpr.lift, ev_liftN]
      have hbr1' := hbr1.cast (by rw [hlist2])
      rw [VExpr.lift, VExpr.lift, disj_liftN, disj_liftN]
      refine Thm.disjI2 (wk2Ty hAty) (wk2Ty hBty) ?_
      exact (evalRule6_succ_inv ht2 hbr1').cast (by dsimp only [e, v, t1, t2, t3, vf, vn]; simp only [VExpr.lift, obj_simp])

/-! ### Pairwise disjointness of value shapes -/

theorem mod_eq_false {x : VExpr} {a b : Nat} (hne : a ≠ b) (hx : Tm env Γ x)
    (ha : Thm env Γ (Obj.mod 7 x =ₒ lit a)) (hb : Thm env Γ (Obj.mod 7 x =ₒ lit b)) :
    Thm env Γ falseS :=
  (lit_ne_lit hne).mp (Thm.trans (litTy a) (by otype) (litTy b) (Thm.symm (by otype) (litTy a) ha) hb)

theorem not_succ_isRec0 {x : VExpr} (hx : Tm env Γ x)
    (hs : Thm env Γ (x =ₒ numT succCode)) (hr : Thm env Γ (IsRec0T x)) : Thm env Γ falseS := by
  have h1 := Thm.conjE2 (by otype) (by otype) hr
  have h2 : Thm env Γ (fst (Obj.div 7 (numT succCode)) =ₒ numT recNameCode) := by orw [← hs]; exact h1
  exact succNameCode_ne_recNameCode.mp (Thm.trans (by otype) (by otype) (by otype)
    (Thm.symm (by otype) (by otype) fst_div7_succCode) h2)

theorem not_isRec0_isRec1 {x : VExpr} (hx : Tm env Γ x)
    (h0 : Thm env Γ (IsRec0T x)) (h1 : Thm env Γ (IsRec1T x)) : Thm env Γ falseS :=
  mod_eq_false (a := 2) (b := 3) (by decide) hx (Thm.conjE1 (by otype) (by otype) h0) (Thm.conjE1 (by otype) (by otype) h1)

theorem not_isRec0_isRec2 {x : VExpr} (hx : Tm env Γ x)
    (h0 : Thm env Γ (IsRec0T x)) (h2 : Thm env Γ (IsRec2T x)) : Thm env Γ falseS :=
  mod_eq_false (a := 2) (b := 3) (by decide) hx (Thm.conjE1 (by otype) (by otype) h0) (Thm.conjE1 (by otype) (by otype) h2)

theorem not_isRec0_isRec3 {x : VExpr} (hx : Tm env Γ x)
    (h0 : Thm env Γ (IsRec0T x)) (h3 : Thm env Γ (IsRec3T x)) : Thm env Γ falseS :=
  mod_eq_false (a := 2) (b := 3) (by decide) hx (Thm.conjE1 (by otype) (by otype) h0) (Thm.conjE1 (by otype) (by otype) h3)

theorem not_isRec1_isRec2 {x : VExpr} (hx : Tm env Γ x)
    (h1 : Thm env Γ (IsRec1T x)) (h2 : Thm env Γ (IsRec2T x)) : Thm env Γ falseS :=
  not_isRec0_isRec1 (by otype) (Thm.conjE2 (by otype) (by otype) h1) (Thm.conjE2 (by otype) (by otype) h2)

theorem not_isRec1_isRec3 {x : VExpr} (hx : Tm env Γ x)
    (h1 : Thm env Γ (IsRec1T x)) (h3 : Thm env Γ (IsRec3T x)) : Thm env Γ falseS :=
  not_isRec0_isRec2 (by otype) (Thm.conjE2 (by otype) (by otype) h1) (Thm.conjE2 (by otype) (by otype) h3)

theorem not_isRec2_isRec3 {x : VExpr} (hx : Tm env Γ x)
    (h2 : Thm env Γ (IsRec2T x)) (h3 : Thm env Γ (IsRec3T x)) : Thm env Γ falseS :=
  not_isRec1_isRec2 (by otype) (Thm.conjE2 (by otype) (by otype) h2) (Thm.conjE2 (by otype) (by otype) h3)

/-- Helper: reconstruct `x = appT (fst (div 7 x)) (snd (div 7 x))` when `mod 7 x = 3`. -/
theorem eq_appT_of_mod3 {x : VExpr} (hx : Tm env Γ x) (hmod : Thm env Γ (Obj.mod 7 x =ₒ lit 3)) :
    Thm env Γ (x =ₒ appT (fst (Obj.div 7 x)) (snd (Obj.div 7 x))) := by
  have hsp := Thm.conjE1 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) hx)
  have hp := ExprPR.pair_fst_snd (by otype : Tm env Γ (Obj.div 7 x))
  simp only [EvalPR.appT, tagT]
  orw [hp, ← hmod]
  exact hsp

/-! ### Determinism (`EvalT_det`) by strong induction -/

/-- Head sub-trace of an application rule (`k ∈ 1..6`), computing definitionally on `1..6`. -/
private def headTr : Nat → VExpr → VExpr
  | 1, t => fst (trBT t)
  | 6, t => fst (trBT t)
  | _, t => trBT t

private theorem headTrTy {k : Nat} {t : VExpr} (ht : Tm env Γ t) : Tm env Γ (headTr k t) := by
  match k with
  | 1 => simp only [headTr]; otype
  | 6 => simp only [headTr]; otype
  | 0 | 2 | 3 | 4 | 5 | _ + 7 => simp only [headTr]; otype

private theorem evalChkT_mod3_of_pos {s : VExpr} {k : Nat} (hs : Tm env Γ s) (hge : 1 ≤ k) (hlt : k < 7)
    (hcs : Thm env Γ (evalChkT s =ₒ zero)) (hms : Thm env Γ (Obj.mod 7 s =ₒ lit k)) :
    Thm env Γ (Obj.mod 7 (trET s) =ₒ lit 3) := by
  match k, hge, hlt with
  | 1, _, _ => exact (evalChkT_inv1 hs hcs hms).1
  | 2, _, _ => exact (evalChkT_inv2 hs hcs hms).1
  | 3, _, _ => exact (evalChkT_inv3 hs hcs hms).1
  | 4, _, _ => exact (evalChkT_inv4 hs hcs hms).1
  | 5, _, _ => exact (evalChkT_inv5 hs hcs hms).1
  | 6, _, _ => exact (evalChkT_inv6 hs hcs hms).1

private theorem evalChkT_app_head {t : VExpr} {k : Nat} (ht : Tm env Γ t) (hge : 1 ≤ k) (hlt : k < 7)
    (hc : Thm env Γ (evalChkT t =ₒ zero)) (hm : Thm env Γ (Obj.mod 7 t =ₒ lit k)) :
    Thm env Γ (headTr k t <ₒ t) ∧ Thm env Γ (evalChkT (headTr k t) =ₒ zero) ∧
    Thm env Γ (trET (headTr k t) =ₒ fst (Obj.div 7 (trET t))) := by
  match k, hge, hlt with
  | 1, _, _ => obtain ⟨_, hs1, _, hcs1, _, hEs1, _, _, _⟩ := evalChkT_inv1 ht hc hm; exact ⟨hs1, hcs1, hEs1⟩
  | 2, _, _ => obtain ⟨_, hs1, hcs1, hEs1, _, _⟩ := evalChkT_inv2 ht hc hm; exact ⟨hs1, hcs1, hEs1⟩
  | 3, _, _ => obtain ⟨_, hs1, hcs1, hEs1, _, _⟩ := evalChkT_inv3 ht hc hm; exact ⟨hs1, hcs1, hEs1⟩
  | 4, _, _ => obtain ⟨_, hs1, hcs1, hEs1, _, _⟩ := evalChkT_inv4 ht hc hm; exact ⟨hs1, hcs1, hEs1⟩
  | 5, _, _ => obtain ⟨_, hs1, hcs1, hEs1, _, _⟩ := evalChkT_inv5 ht hc hm; exact ⟨hs1, hcs1, hEs1⟩
  | 6, _, _ => obtain ⟨_, hs1, _, _, hcs1, _, _, hEs1, _, _, _⟩ := evalChkT_inv6 ht hc hm; exact ⟨hs1, hcs1, hEs1⟩

private theorem evalChkT_tag_disjoint {t1 t2 : VExpr} {k1 k2 : Nat}
    (ht1 : Tm env Γ t1) (ht2 : Tm env Γ t2) (h1 : 1 ≤ k1) (h1' : k1 < 7) (h2 : 1 ≤ k2) (h2' : k2 < 7)
    (hne : k1 ≠ k2) (hc1 : Thm env Γ (evalChkT t1 =ₒ zero)) (hc2 : Thm env Γ (evalChkT t2 =ₒ zero))
    (hm1 : Thm env Γ (Obj.mod 7 t1 =ₒ lit k1)) (hm2 : Thm env Γ (Obj.mod 7 t2 =ₒ lit k2))
    (hvf : Thm env Γ (trVT (headTr k1 t1) =ₒ trVT (headTr k2 t2))) :
    Thm env Γ falseS := by
  have h1m : ∀ (hk1 : k1 = 1), Thm env Γ (Obj.mod 7 (trVT (headTr k1 t1)) =ₒ lit 4) := fun h => by
    subst h; exact (evalChkT_inv1 ht1 hc1 hm1).2.2.2.2.2.2.1
  have h2m : ∀ (hk2 : k2 = 1), Thm env Γ (Obj.mod 7 (trVT (headTr k2 t2)) =ₒ lit 4) := fun h => by
    subst h; exact (evalChkT_inv1 ht2 hc2 hm2).2.2.2.2.2.2.1
  have h1s : ∀ (hk1 : k1 = 2), Thm env Γ (trVT (headTr k1 t1) =ₒ numT succCode) := fun h => by
    subst h; exact (evalChkT_inv2 ht1 hc1 hm1).2.2.2.2.1
  have h2s : ∀ (hk2 : k2 = 2), Thm env Γ (trVT (headTr k2 t2) =ₒ numT succCode) := fun h => by
    subst h; exact (evalChkT_inv2 ht2 hc2 hm2).2.2.2.2.1
  have h1r0 : ∀ (hk1 : k1 = 3), Thm env Γ (IsRec0T (trVT (headTr k1 t1))) := fun h => by
    subst h; exact (evalChkT_inv3 ht1 hc1 hm1).2.2.2.2.1
  have h2r0 : ∀ (hk2 : k2 = 3), Thm env Γ (IsRec0T (trVT (headTr k2 t2))) := fun h => by
    subst h; exact (evalChkT_inv3 ht2 hc2 hm2).2.2.2.2.1
  have h1r1 : ∀ (hk1 : k1 = 4), Thm env Γ (IsRec1T (trVT (headTr k1 t1))) := fun h => by
    subst h; exact (evalChkT_inv4 ht1 hc1 hm1).2.2.2.2.1
  have h2r1 : ∀ (hk2 : k2 = 4), Thm env Γ (IsRec1T (trVT (headTr k2 t2))) := fun h => by
    subst h; exact (evalChkT_inv4 ht2 hc2 hm2).2.2.2.2.1
  have h1r2 : ∀ (hk1 : k1 = 5), Thm env Γ (IsRec2T (trVT (headTr k1 t1))) := fun h => by
    subst h; exact (evalChkT_inv5 ht1 hc1 hm1).2.2.2.2.1
  have h2r2 : ∀ (hk2 : k2 = 5), Thm env Γ (IsRec2T (trVT (headTr k2 t2))) := fun h => by
    subst h; exact (evalChkT_inv5 ht2 hc2 hm2).2.2.2.2.1
  have h1r3 : ∀ (hk1 : k1 = 6), Thm env Γ (IsRec3T (trVT (headTr k1 t1))) := fun h => by
    subst h; exact (evalChkT_inv6 ht1 hc1 hm1).2.2.2.2.2.2.2.2.1
  have h2r3 : ∀ (hk2 : k2 = 6), Thm env Γ (IsRec3T (trVT (headTr k2 t2))) := fun h => by
    subst h; exact (evalChkT_inv6 ht2 hc2 hm2).2.2.2.2.2.2.2.2.1
  have hv1T : Tm env Γ (trVT (headTr k1 t1)) := trVTTy (headTrTy ht1)
  have hv2T : Tm env Γ (trVT (headTr k2 t2)) := trVTTy (headTrTy ht2)
  match k1, h1, h1', k2, h2, h2', hne with
  | 1, _, _, 2, _, _, _ =>
    exact mod_eq_false (a := 4) (b := 2) (by decide) hv1T (h1m rfl) (by orw [hvf, h2s rfl]; exact mod7_succCode)
  | 1, _, _, 3, _, _, _ =>
    exact mod_eq_false (a := 4) (b := 2) (by decide) hv1T (h1m rfl) (by orw [hvf]; exact Thm.conjE1 (by otype) (by otype) (h2r0 rfl))
  | 1, _, _, 4, _, _, _ =>
    exact mod_eq_false (a := 4) (b := 3) (by decide) hv1T (h1m rfl) (by orw [hvf]; exact Thm.conjE1 (by otype) (by otype) (h2r1 rfl))
  | 1, _, _, 5, _, _, _ =>
    exact mod_eq_false (a := 4) (b := 3) (by decide) hv1T (h1m rfl) (by orw [hvf]; exact Thm.conjE1 (by otype) (by otype) (h2r2 rfl))
  | 1, _, _, 6, _, _, _ =>
    exact mod_eq_false (a := 4) (b := 3) (by decide) hv1T (h1m rfl) (by orw [hvf]; exact Thm.conjE1 (by otype) (by otype) (h2r3 rfl))
  | 2, _, _, 1, _, _, _ =>
    exact mod_eq_false (a := 4) (b := 2) (by decide) hv2T (h2m rfl) (by orw [← hvf, h1s rfl]; exact mod7_succCode)
  | 2, _, _, 3, _, _, _ =>
    exact not_succ_isRec0 hv2T (by orw [← hvf]; exact h1s rfl) (h2r0 rfl)
  | 2, _, _, 4, _, _, _ =>
    exact mod_eq_false (a := 2) (b := 3) (by decide) hv2T (by orw [← hvf, h1s rfl]; exact mod7_succCode) (Thm.conjE1 (by otype) (by otype) (h2r1 rfl))
  | 2, _, _, 5, _, _, _ =>
    exact mod_eq_false (a := 2) (b := 3) (by decide) hv2T (by orw [← hvf, h1s rfl]; exact mod7_succCode) (Thm.conjE1 (by otype) (by otype) (h2r2 rfl))
  | 2, _, _, 6, _, _, _ =>
    exact mod_eq_false (a := 2) (b := 3) (by decide) hv2T (by orw [← hvf, h1s rfl]; exact mod7_succCode) (Thm.conjE1 (by otype) (by otype) (h2r3 rfl))
  | 3, _, _, 1, _, _, _ =>
    exact mod_eq_false (a := 4) (b := 2) (by decide) hv2T (h2m rfl) (by orw [← hvf]; exact Thm.conjE1 (by otype) (by otype) (h1r0 rfl))
  | 3, _, _, 2, _, _, _ =>
    exact not_succ_isRec0 hv1T (by orw [hvf]; exact h2s rfl) (h1r0 rfl)
  | 3, _, _, 4, _, _, _ =>
    exact not_isRec0_isRec1 hv1T (h1r0 rfl) (by orw [hvf]; exact h2r1 rfl)
  | 3, _, _, 5, _, _, _ =>
    exact not_isRec0_isRec2 hv1T (h1r0 rfl) (by orw [hvf]; exact h2r2 rfl)
  | 3, _, _, 6, _, _, _ =>
    exact not_isRec0_isRec3 hv1T (h1r0 rfl) (by orw [hvf]; exact h2r3 rfl)
  | 4, _, _, 1, _, _, _ =>
    exact mod_eq_false (a := 4) (b := 3) (by decide) hv2T (h2m rfl) (by orw [← hvf]; exact Thm.conjE1 (by otype) (by otype) (h1r1 rfl))
  | 4, _, _, 2, _, _, _ =>
    exact mod_eq_false (a := 2) (b := 3) (by decide) hv1T (by orw [hvf, h2s rfl]; exact mod7_succCode) (Thm.conjE1 (by otype) (by otype) (h1r1 rfl))
  | 4, _, _, 3, _, _, _ =>
    exact not_isRec0_isRec1 hv1T (by orw [hvf]; exact h2r0 rfl) (h1r1 rfl)
  | 4, _, _, 5, _, _, _ =>
    exact not_isRec1_isRec2 hv1T (h1r1 rfl) (by orw [hvf]; exact h2r2 rfl)
  | 4, _, _, 6, _, _, _ =>
    exact not_isRec1_isRec3 hv1T (h1r1 rfl) (by orw [hvf]; exact h2r3 rfl)
  | 5, _, _, 1, _, _, _ =>
    exact mod_eq_false (a := 4) (b := 3) (by decide) hv2T (h2m rfl) (by orw [← hvf]; exact Thm.conjE1 (by otype) (by otype) (h1r2 rfl))
  | 5, _, _, 2, _, _, _ =>
    exact mod_eq_false (a := 2) (b := 3) (by decide) hv1T (by orw [hvf, h2s rfl]; exact mod7_succCode) (Thm.conjE1 (by otype) (by otype) (h1r2 rfl))
  | 5, _, _, 3, _, _, _ =>
    exact not_isRec0_isRec2 hv1T (by orw [hvf]; exact h2r0 rfl) (h1r2 rfl)
  | 5, _, _, 4, _, _, _ =>
    exact not_isRec1_isRec2 hv1T (by orw [hvf]; exact h2r1 rfl) (h1r2 rfl)
  | 5, _, _, 6, _, _, _ =>
    exact not_isRec2_isRec3 hv1T (h1r2 rfl) (by orw [hvf]; exact h2r3 rfl)
  | 6, _, _, 1, _, _, _ =>
    exact mod_eq_false (a := 4) (b := 3) (by decide) hv2T (h2m rfl) (by orw [← hvf]; exact Thm.conjE1 (by otype) (by otype) (h1r3 rfl))
  | 6, _, _, 2, _, _, _ =>
    exact mod_eq_false (a := 2) (b := 3) (by decide) hv1T (by orw [hvf, h2s rfl]; exact mod7_succCode) (Thm.conjE1 (by otype) (by otype) (h1r3 rfl))
  | 6, _, _, 3, _, _, _ =>
    exact not_isRec0_isRec3 hv1T (by orw [hvf]; exact h2r0 rfl) (h1r3 rfl)
  | 6, _, _, 4, _, _, _ =>
    exact not_isRec1_isRec3 hv1T (by orw [hvf]; exact h2r1 rfl) (h1r3 rfl)
  | 6, _, _, 5, _, _, _ =>
    exact not_isRec2_isRec3 hv1T (by orw [hvf]; exact h2r2 rfl) (h1r3 rfl)
  | 1, _, _, 1, _, _, hne | 2, _, _, 2, _, _, hne | 3, _, _, 3, _, _, hne
  | 4, _, _, 4, _, _, hne | 5, _, _, 5, _, _, hne | 6, _, _, 6, _, _, hne => exact absurd rfl hne
  | 0, h1, _, _, _, _, _ | _, _, _, 0, h2, _, _ => omega
  | _ + 7, _, h1', _, _, _, _ | _, _, _, _ + 7, _, h2', _ => omega

/-- Helper for the `k1 = k2 = 6` diagonal case of `evalChkT_det_c`. -/
private theorem evalChkT_det_tag6 {t1 t2 : VExpr}
    (ht1 : Tm env Γ t1) (ht2 : Tm env Γ t2)
    (hih : Thm env Γ (∀ₒ m, m <ₒ t1.lift →ₒ
      ∀ₒ u2, evalChkT (.bvar 1) =ₒ zero →ₒ evalChkT u2 =ₒ zero →ₒ
        trET (.bvar 1) =ₒ trET u2 →ₒ trVT (.bvar 1) =ₒ trVT u2))
    (hc1 : Thm env Γ (evalChkT t1 =ₒ zero)) (hc2 : Thm env Γ (evalChkT t2 =ₒ zero))
    (hm1 : Thm env Γ (Obj.mod 7 t1 =ₒ lit 6)) (hm2 : Thm env Γ (Obj.mod 7 t2 =ₒ lit 6))
    (hE : Thm env Γ (trET t1 =ₒ trET t2)) :
    Thm env Γ (trVT t1 =ₒ trVT t2) := by
  have useIH : ∀ {Δ : List VExpr} {s1 s2 u : VExpr},
      Tm env Δ s1 → Tm env Δ s2 →
      Thm env Δ (∀ₒ m, m <ₒ u.lift →ₒ
        ∀ₒ u2, evalChkT (.bvar 1) =ₒ zero →ₒ evalChkT u2 =ₒ zero →ₒ
          trET (.bvar 1) =ₒ trET u2 →ₒ trVT (.bvar 1) =ₒ trVT u2) →
      Thm env Δ (s1 <ₒ u) →
      Thm env Δ (evalChkT s1 =ₒ zero) → Thm env Δ (evalChkT s2 =ₒ zero) →
      Thm env Δ (trET s1 =ₒ trET s2) → Thm env Δ (trVT s1 =ₒ trVT s2) := by
    intro Δ s1 s2 u hs1 hs2 hI hlt h1 h2 heq
    have ha1 := Thm.allE hI hs1; onorm at ha1
    have ha2 := ha1.mp hlt
    have ha3 := Thm.allE ha2 hs2; onorm at ha3
    exact ((ha3.mp h1).mp h2).mp heq
  obtain ⟨_, hs1, hs2, hs3, hcs1, hcs2, hcs3, hEs1, _, hEs2, hbr1⟩ := evalChkT_inv6 ht1 hc1 hm1
  obtain ⟨_, _, _, _, hct1, hct2, hct3, hEt1, _, hEt2, hbr2⟩ := evalChkT_inv6 ht2 hc2 hm2
  have hvf_eq := useIH (by otype) (by otype) hih hs1 hcs1 hct1 (by orw [hEs1, hE, ← hEt1])
  have hvn_eq := useIH (by otype) (by otype) hih hs2 hcs2 hct2 (by orw [hEs2, hE, ← hEt2])
  refine disjEH (by otype) (by otype) (by otype) hbr1 (fun h1a wk1 => ?_) (fun h1a wk1 => ?_)
  · have hbr2' := wk1 hbr2; onorm at hbr2'
    refine disjEH (by otype) (by otype) (by otype) hbr2' (fun h2a wk2 => ?_) (fun h2a wk2 => ?_)
    · have h1 := wk2 h1a; onorm at h1; onorm at h2a
      let Δ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2a
      have _ : Tm env Δ2 t1.lift.lift := weakNat (weakNat ht1)
      have _ : Tm env Δ2 t2.lift.lift := weakNat (weakNat ht2)
      have h1b := Thm.conjE2 (by otype) (by otype) h1
      have h2b := Thm.conjE2 (by otype) (by otype) h2a
      have h1e := Thm.conjE1 (by otype) (by otype) h1b
      have h1v := Thm.conjE2 (by otype) (by otype) h1b
      have h2e := Thm.conjE1 (by otype) (by otype) h2b
      have h2v := Thm.conjE2 (by otype) (by otype) h2b
      have hvf' := wk2 (wk1 hvf_eq); onorm at hvf'
      have hs3' := wk2 (wk1 hs3); onorm at hs3'
      have hcs3' := wk2 (wk1 hcs3); onorm at hcs3'
      have hct3' := wk2 (wk1 hct3); onorm at hct3'
      have hih' := wk2 (wk1 hih); onorm at hih'
      have hv3 := useIH (u := t1.lift.lift) (by otype) (by otype) hih'
        hs3' hcs3' hct3' (by orw [h1e, hvf', ← h2e])
      orw [← h1v, hv3, h2v]
    · let Δ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2a
      have _ : Tm env Δ2 t1.lift.lift := weakNat (weakNat ht1)
      have _ : Tm env Δ2 t2.lift.lift := weakNat (weakNat ht2)
      have h1w := wk2 h1a; onorm at h1w; onorm at h2a
      have h1 := Thm.conjE1 (by otype) (by otype) h1w
      have h2 := Thm.conjE1 (by otype) (by otype) h2a
      have hvn' := wk2 (wk1 hvn_eq); onorm at hvn'
      have h2m : Thm env Δ2 (Obj.mod 7 (trVT (fst (snd (trBT t2.lift.lift)))) =ₒ lit 2) := by
        orw [← hvn', h1]; exact mod7_zeroCode
      exact Thm.exfalso (mod_eq_false (a := 2) (b := 3) (by decide) (by otype) h2m h2) (by otype)
  · have hbr2' := wk1 hbr2; onorm at hbr2'
    refine disjEH (by otype) (by otype) (by otype) hbr2' (fun h2a wk2 => ?_) (fun h2a wk2 => ?_)
    · let Δ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2a
      have _ : Tm env Δ2 t1.lift.lift := weakNat (weakNat ht1)
      have _ : Tm env Δ2 t2.lift.lift := weakNat (weakNat ht2)
      have h1w := wk2 h1a; onorm at h1w; onorm at h2a
      have h1 := Thm.conjE1 (by otype) (by otype) h1w
      have h2 := Thm.conjE1 (by otype) (by otype) h2a
      have hvn' := wk2 (wk1 hvn_eq); onorm at hvn'
      have h1m : Thm env Δ2 (Obj.mod 7 (trVT (fst (snd (trBT t1.lift.lift)))) =ₒ lit 2) := by
        orw [hvn', h2]; exact mod7_zeroCode
      exact Thm.exfalso (mod_eq_false (a := 2) (b := 3) (by decide) (by otype) h1m h1) (by otype)
    · let Δ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2a
      have _ : Tm env Δ2 t1.lift.lift := weakNat (weakNat ht1)
      have _ : Tm env Δ2 t2.lift.lift := weakNat (weakNat ht2)
      have h1 := wk2 h1a; onorm at h1; onorm at h2a
      have h1b := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h1)
      have h2b := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h2a)
      have h1e := Thm.conjE1 (by otype) (by otype) h1b
      have h1v := Thm.conjE2 (by otype) (by otype) h1b
      have h2e := Thm.conjE1 (by otype) (by otype) h2b
      have h2v := Thm.conjE2 (by otype) (by otype) h2b
      have hvf' := wk2 (wk1 hvf_eq); onorm at hvf'
      have hvn' := wk2 (wk1 hvn_eq); onorm at hvn'
      have hs3' := wk2 (wk1 hs3); onorm at hs3'
      have hcs3' := wk2 (wk1 hcs3); onorm at hcs3'
      have hct3' := wk2 (wk1 hct3); onorm at hct3'
      have hih' := wk2 (wk1 hih); onorm at hih'
      have hv3 := useIH (u := t1.lift.lift) (by otype) (by otype) hih'
        hs3' hcs3' hct3' (by orw [h1e, hvf', hvn', ← h2e])
      orw [← h1v, hv3, h2v]

/-- Helper for `evalChkT_det_c` at fixed tags `k1, k2 < 7`. -/
private theorem evalChkT_det_step {t1 t2 : VExpr} {k1 k2 : Nat} (hk1 : k1 < 7) (hk2 : k2 < 7)
    (ht1 : Tm env Γ t1) (ht2 : Tm env Γ t2)
    (hih : Thm env Γ (∀ₒ m, m <ₒ t1.lift →ₒ
      ∀ₒ u2, evalChkT (.bvar 1) =ₒ zero →ₒ evalChkT u2 =ₒ zero →ₒ
        trET (.bvar 1) =ₒ trET u2 →ₒ trVT (.bvar 1) =ₒ trVT u2))
    (hc1 : Thm env Γ (evalChkT t1 =ₒ zero)) (hc2 : Thm env Γ (evalChkT t2 =ₒ zero))
    (hm1 : Thm env Γ (Obj.mod 7 t1 =ₒ lit k1)) (hm2 : Thm env Γ (Obj.mod 7 t2 =ₒ lit k2))
    (hE : Thm env Γ (trET t1 =ₒ trET t2)) :
    Thm env Γ (trVT t1 =ₒ trVT t2) := by
  have useIH : ∀ {s1 s2 : VExpr}, Tm env Γ s1 → Tm env Γ s2 →
      Thm env Γ (s1 <ₒ t1) → Thm env Γ (evalChkT s1 =ₒ zero) → Thm env Γ (evalChkT s2 =ₒ zero) →
      Thm env Γ (trET s1 =ₒ trET s2) → Thm env Γ (trVT s1 =ₒ trVT s2) := by
    intro s1 s2 hs1 hs2 hlt h1 h2 heq
    have ha1 := Thm.allE hih hs1; onorm at ha1
    have ha2 := ha1.mp hlt
    have ha3 := Thm.allE ha2 hs2; onorm at ha3
    exact ((ha3.mp h1).mp h2).mp heq
  by_cases h01 : k1 = 0
  · subst h01
    obtain ⟨hne1, hv1⟩ := evalChkT_inv0 ht1 hc1 hm1
    by_cases h02 : k2 = 0
    · subst h02
      obtain ⟨_, hv2⟩ := evalChkT_inv0 ht2 hc2 hm2
      orw [hv1, hE, ← hv2]
    · have hm3 := evalChkT_mod3_of_pos ht2 (by omega) hk2 hc2 hm2
      exact Thm.exfalso (hne1.mp (by orw [hE]; exact hm3)) (by otype)
  · by_cases h02 : k2 = 0
    · subst h02
      obtain ⟨hne2, _⟩ := evalChkT_inv0 ht2 hc2 hm2
      have hm3 := evalChkT_mod3_of_pos ht1 (by omega) hk1 hc1 hm1
      exact Thm.exfalso (hne2.mp (by orw [← hE]; exact hm3)) (by otype)
    · by_cases hkeq : k1 = k2
      · subst hkeq
        match k1, hk1, h01 with
        | 1, _, _ =>
          obtain ⟨_, hs1, hs2, hcs1, hcs2, hEs1, _, hEs2, hVs2⟩ := evalChkT_inv1 ht1 hc1 hm1
          obtain ⟨_, _, _, hct1, hct2, hEt1, _, hEt2, hVt2⟩ := evalChkT_inv1 ht2 hc2 hm2
          have hvf_eq := useIH (by otype) (by otype) hs1 hcs1 hct1 (by orw [hEs1, hE, ← hEt1])
          have harg_eq : Thm env Γ (trET (snd (trBT t1)) =ₒ trET (snd (trBT t2))) := by
            orw [hEs2, hvf_eq, hE, ← hEt2]
          have hv_eq := useIH (by otype) (by otype) hs2 hcs2 hct2 harg_eq
          orw [← hVs2, hv_eq, hVt2]
        | 2, _, _ =>
          obtain ⟨_, _, _, _, _, hv1⟩ := evalChkT_inv2 ht1 hc1 hm1
          obtain ⟨_, _, _, _, _, hv2⟩ := evalChkT_inv2 ht2 hc2 hm2
          orw [hv1, hE, ← hv2]
        | 3, _, _ =>
          obtain ⟨_, hs1, hcs1, hEs1, _, hv1⟩ := evalChkT_inv3 ht1 hc1 hm1
          obtain ⟨_, _, hct1, hEt1, _, hv2⟩ := evalChkT_inv3 ht2 hc2 hm2
          have hvf_eq := useIH (by otype) (by otype) hs1 hcs1 hct1 (by orw [hEs1, hE, ← hEt1])
          orw [hv1, hvf_eq, hE, ← hv2]
        | 4, _, _ =>
          obtain ⟨_, hs1, hcs1, hEs1, _, hv1⟩ := evalChkT_inv4 ht1 hc1 hm1
          obtain ⟨_, _, hct1, hEt1, _, hv2⟩ := evalChkT_inv4 ht2 hc2 hm2
          have hvf_eq := useIH (by otype) (by otype) hs1 hcs1 hct1 (by orw [hEs1, hE, ← hEt1])
          orw [hv1, hvf_eq, hE, ← hv2]
        | 5, _, _ =>
          obtain ⟨_, hs1, hcs1, hEs1, _, hv1⟩ := evalChkT_inv5 ht1 hc1 hm1
          obtain ⟨_, _, hct1, hEt1, _, hv2⟩ := evalChkT_inv5 ht2 hc2 hm2
          have hvf_eq := useIH (by otype) (by otype) hs1 hcs1 hct1 (by orw [hEs1, hE, ← hEt1])
          orw [hv1, hvf_eq, hE, ← hv2]
        | 6, _, _ => exact evalChkT_det_tag6 ht1 ht2 hih hc1 hc2 hm1 hm2 hE
      · obtain ⟨hs1, hcs1, hEs1⟩ := evalChkT_app_head ht1 (by omega) hk1 hc1 hm1
        obtain ⟨_, hct1, hEt1⟩ := evalChkT_app_head ht2 (by omega) hk2 hc2 hm2
        have hht1 : Tm env Γ (headTr k1 t1) := headTrTy ht1
        have hht2 : Tm env Γ (headTr k2 t2) := headTrTy ht2
        have hmid : Thm env Γ (fst (Obj.div 7 (trET t1)) =ₒ fst (Obj.div 7 (trET t2))) := by orw [hE]
        have hEf : Thm env Γ (trET (headTr k1 t1) =ₒ trET (headTr k2 t2)) :=
          Thm.trans (trETTy hht1) (by otype) (trETTy hht2) hEs1
            (Thm.trans (by otype) (by otype) (trETTy hht2) hmid (Thm.symm (trETTy hht2) (by otype) hEt1))
        have hvf := useIH hht1 hht2 hs1 hcs1 hct1 hEf
        exact Thm.exfalso (evalChkT_tag_disjoint ht1 ht2 (by omega) hk1 (by omega) hk2 hkeq hc1 hc2 hm1 hm2 hvf) (by otype)

/-- Trace-level determinism: two valid traces for the same expression yield the same value. -/
theorem evalChkT_det_c :
    Thm env [] (∀ₒ t1 t2, evalChkT t1 =ₒ zero →ₒ evalChkT t2 =ₒ zero →ₒ
      trET t1 =ₒ trET t2 →ₒ trVT t1 =ₒ trVT t2) := by
  osind
  ointro hih; ointro; ointro hc1; ointro hc2; ointro hE
  let Δ := (fun {Γ} (_ : Thm env Γ _) => Γ) hE
  let t1 : VExpr := .bvar 5
  let t2 : VExpr := .bvar 3
  have ht1 : Tm env Δ t1 := by otype
  have ht2 : Tm env Δ t2 := by otype
  have hih_norm : Thm env Δ (∀ₒ m, m <ₒ t1.lift →ₒ
      ∀ₒ u2, evalChkT (.bvar 1) =ₒ zero →ₒ evalChkT u2 =ₒ zero →ₒ
        trET (.bvar 1) =ₒ trET u2 →ₒ trVT (.bvar 1) =ₒ trVT u2) :=
    (hih.weak.weak.weak.weak).cast (by dsimp only [t1]; simp only [VExpr.lift, obj_simp])
  have hc1_w : Thm env Δ (evalChkT t1 =ₒ zero) :=
    (hc1.weak.weak).cast (by dsimp only [t1]; simp only [VExpr.lift, obj_simp])
  have hc2_w : Thm env Δ (evalChkT t2 =ₒ zero) :=
    (hc2.weak).cast (by dsimp only [t2]; simp only [VExpr.lift, obj_simp])
  have hm1_lt : Thm env Δ (Obj.mod 7 t1 <ₒ lit 7) :=
    Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) ht1)
  refine cases_lt_lit 7 (by otype) (by otype) hm1_lt fun k1 hk1 => ?_
  refine Thm.introH (by otype) fun hm1 => ?_
  have hm2_lt : Thm env ((Obj.mod 7 t1 =ₒ lit k1) :: Δ) (Obj.mod 7 t2.lift <ₒ lit 7) :=
    Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (weakNat ht2))
  refine cases_lt_lit 7 (by otype) (by otype) hm2_lt fun k2 hk2 => ?_
  refine Thm.introH (by otype) fun hm2 => ?_
  let Δ2 := (Obj.mod 7 t2.lift =ₒ lit k2) :: (Obj.mod 7 t1 =ₒ lit k1) :: Δ
  let t1' : VExpr := .bvar 7
  let t2' : VExpr := .bvar 5
  have ht1' : Tm env Δ2 t1' := by otype
  have ht2' : Tm env Δ2 t2' := by otype
  have hc1' : Thm env Δ2 (evalChkT t1' =ₒ zero) :=
    (hc1_w.weak.weak).cast (by dsimp only [t1, t1']; simp only [VExpr.lift, obj_simp])
  have hc2' : Thm env Δ2 (evalChkT t2' =ₒ zero) :=
    (hc2_w.weak.weak).cast (by dsimp only [t2, t2']; simp only [VExpr.lift, obj_simp])
  have hE' : Thm env Δ2 (trET t1' =ₒ trET t2') :=
    (hE.weak.weak).cast (by dsimp only [t1', t2']; simp only [VExpr.lift, obj_simp])
  have hm1' : Thm env Δ2 (Obj.mod 7 t1' =ₒ lit k1) :=
    (hm1.weak).cast (by dsimp only [t1, t1']; simp only [VExpr.lift, obj_simp])
  have hm2' : Thm env Δ2 (Obj.mod 7 t2' =ₒ lit k2) :=
    hm2.cast (by dsimp only [t2, t2']; simp only [VExpr.lift, obj_simp])
  have hih' : Thm env Δ2 (∀ₒ m, m <ₒ t1'.lift →ₒ
      ∀ₒ u2, evalChkT (.bvar 1) =ₒ zero →ₒ evalChkT u2 =ₒ zero →ₒ
        trET (.bvar 1) =ₒ trET u2 →ₒ trVT (.bvar 1) =ₒ trVT u2) :=
    (hih_norm.weak.weak).cast (by dsimp only [t1, t1']; simp only [VExpr.lift, obj_simp])
  exact (evalChkT_det_step hk1 hk2 ht1' ht2' hih' hc1' hc2' hm1' hm2' hE').cast
    (by dsimp only [t1', t2']; simp only [VExpr.lift, obj_simp])

/-- **Determinism**: `EvalT e v₁ → EvalT e v₂ → v₁ = v₂`. -/
theorem EvalT_det {e v₁ v₂ : VExpr}
    (he : Tm env Γ e) (hv₁ : Tm env Γ v₁) (hv₂ : Tm env Γ v₂)
    (h1 : Thm env Γ (EvalT e v₁)) (h2 : Thm env Γ (EvalT e v₂)) :
    Thm env Γ (v₁ =ₒ v₂) := by
  refine EvalT.elim he hv₁ (by otype) h1 fun Δ1 t1 ht1 hchk1 hE1 hV1 wk1 _ wkP1 => ?_
  rw [EqN_liftN]
  have he1 := wk1 he; have hv1' := wk1 hv₁; have hv2' := wk1 hv₂
  have h2' : Thm env Δ1 (EvalT (e.liftN 2 0) (v₂.liftN 2 0)) :=
    (wkP1 h2).cast (by simp only [obj_simp])
  refine EvalT.elim he1 hv2' (by otype) h2' fun Δ2 t2 ht2 hchk2 hE2 hV2 wk2 _ wkP2 => ?_
  rw [EqN_liftN]
  have hchk1' : Thm env Δ2 (evalChkT (t1.liftN 2 0) =ₒ zero) :=
    (wkP2 hchk1).cast (by simp only [obj_simp])
  have hE1' : Thm env Δ2 (trET (t1.liftN 2 0) =ₒ (e.liftN 2 0).liftN 2 0) :=
    (wkP2 hE1).cast (by simp only [obj_simp])
  have hV1' : Thm env Δ2 (trVT (t1.liftN 2 0) =ₒ (v₁.liftN 2 0).liftN 2 0) :=
    (wkP2 hV1).cast (by simp only [obj_simp])
  have hv1'' := wk2 hv1'; have hv2'' := wk2 hv2'; have he2 := wk2 he1
  have hd : Thm env Δ2 (evalChkT (t1.liftN 2 0) =ₒ zero →ₒ evalChkT t2 =ₒ zero →ₒ
      trET (t1.liftN 2 0) =ₒ trET t2 →ₒ trVT (t1.liftN 2 0) =ₒ trVT t2) :=
    (Thm.allE (Thm.allE (evalChkT_det_c.weak0 (Γ := Δ2)) (wk2 ht1)) ht2).cast (by simp only [obj_simp])
  have hveq := ((hd.mp hchk1').mp hchk2).mp
    (Thm.trans (trETTy (wk2 ht1)) he2 (trETTy ht2) hE1' (Thm.symm (trETTy ht2) he2 hE2))
  exact Thm.trans hv1'' (trVTTy (wk2 ht1)) hv2'' (Thm.symm (trVTTy (wk2 ht1)) hv1'' hV1')
    (Thm.trans (trVTTy (wk2 ht1)) (trVTTy ht2) hv2'' hveq hV2)

/-! ### Value idempotence (`EvalT_val_id`) by strong induction -/

theorem evalChkT_val_id_c :
    Thm env [] (∀ₒ t, evalChkT t =ₒ zero →ₒ EvalT (trVT t) (trVT t)) := by
  osind
  ointro hih; ointro hc
  let Δ := (fun {Γ} (_ : Thm env Γ _) => Γ) hc
  let t : VExpr := .bvar 2
  have ht : Tm env Δ t := by otype
  have hih_norm : Thm env Δ (∀ₒ m, m <ₒ t.lift →ₒ evalChkT m =ₒ zero →ₒ EvalT (trVT m) (trVT m)) :=
    hih.weak.cast (by dsimp only [t]; simp only [VExpr.lift, obj_simp])
  have hm_lt : Thm env Δ (Obj.mod 7 t <ₒ lit 7) :=
    Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) ht)
  refine cases_lt_lit 7 (by otype) (by otype) hm_lt fun k hk => ?_
  refine Thm.introH (by otype) fun hm => ?_
  let Δ1 := (Obj.mod 7 t =ₒ lit k) :: Δ
  let t' : VExpr := .bvar 3
  have ht' : Tm env Δ1 t' := by otype
  have hc' : Thm env Δ1 (evalChkT t' =ₒ zero) :=
    hc.weak.cast (by dsimp only [t']; simp only [VExpr.lift, obj_simp])
  have hm' : Thm env Δ1 (Obj.mod 7 t' =ₒ lit k) :=
    hm.cast (by dsimp only [t, t']; simp only [VExpr.lift, obj_simp])
  have hih' : Thm env Δ1 (∀ₒ m, m <ₒ t'.lift →ₒ evalChkT m =ₒ zero →ₒ EvalT (trVT m) (trVT m)) :=
    hih_norm.weak.cast (by dsimp only [t, t']; simp only [VExpr.lift, obj_simp])
  have hres : Thm env Δ1 (EvalT (trVT t') (trVT t')) := by
    match k, hk with
    | 0, _ =>
      obtain ⟨hne, hv⟩ := evalChkT_inv0 ht' hc' hm'
      exact EvalT_val (by otype) (by orw [hv]; exact hne)
    | 1, _ =>
      obtain ⟨_, _, ht2_lt, _, hct2, _, _, _, hvt2⟩ := evalChkT_inv1 ht' hc' hm'
      have ha := (Thm.allE hih' (by otype : Tm env _ (snd (trBT t')))).cast (by simp only [obj_simp]; rfl)
      have res := (ha.mp ht2_lt).mp hct2
      exact EvalT.congr (by otype) (by otype) (by otype) (by otype) hvt2 hvt2 res
    | 2, _ =>
      obtain ⟨_, _, _, _, _, hv⟩ := evalChkT_inv2 ht' hc' hm'
      have hv_s := Thm.symm (by otype) (by otype) hv
      exact EvalT.congr (by otype) (by otype) (by otype) (by otype) hv_s hv_s (EvalT_succ_app (by otype))
    | 3, _ =>
      obtain ⟨_, _, _, _, hrec, hv⟩ := evalChkT_inv3 ht' hc' hm'
      have hvf_val : Thm env Δ1 (EvalT (trVT (trBT t')) (trVT (trBT t'))) :=
        EvalT_val (by otype) (by
          refine Thm.introH (by otype) fun h3 => ?_
          have h2 := ((Thm.conjE1 (by otype) (by otype) hrec).weak (A := Obj.mod 7 (trVT (trBT t')) =ₒ lit 3)).cast
            (by simp only [VExpr.lift, obj_simp]; rfl)
          have h3' := h3.cast (by simp only [VExpr.lift, obj_simp]; rfl)
          exact ((lit_ne_lit (a := 2) (b := 3) (by decide)).mp
            (Thm.trans (litTy 2) (by otype) (litTy 3) (Thm.symm (by otype) (litTy 2) h2) h3')).cast
            (by simp only [VExpr.lift, obj_simp]))
      have hv_s := Thm.symm (by otype) (by otype) hv
      exact EvalT.congr (by otype) (by otype) (by otype) (by otype) hv_s hv_s
        (EvalT_app_rec1 (by otype) (by otype) (by otype) hvf_val hrec)
    | 4, _ =>
      obtain ⟨_, ht1_lt, hct1, _, hrec, hv⟩ := evalChkT_inv4 ht' hc' hm'
      have ha := (Thm.allE hih' (by otype : Tm env _ (trBT t'))).cast (by simp only [obj_simp]; rfl)
      have hvf_val := (ha.mp ht1_lt).mp hct1
      have hv_s := Thm.symm (by otype) (by otype) hv
      exact EvalT.congr (by otype) (by otype) (by otype) (by otype) hv_s hv_s
        (EvalT_app_rec2 (by otype) (by otype) (by otype) hvf_val hrec)
    | 5, _ =>
      obtain ⟨_, ht1_lt, hct1, _, hrec, hv⟩ := evalChkT_inv5 ht' hc' hm'
      have ha := (Thm.allE hih' (by otype : Tm env _ (trBT t'))).cast (by simp only [obj_simp]; rfl)
      have hvf_val := (ha.mp ht1_lt).mp hct1
      have hv_s := Thm.symm (by otype) (by otype) hv
      exact EvalT.congr (by otype) (by otype) (by otype) (by otype) hv_s hv_s
        (EvalT_app_rec3 (by otype) (by otype) (by otype) hvf_val hrec)
    | 6, _ =>
      obtain ⟨_, _, _, ht3_lt, _, _, hct3, _, _, _, hbr⟩ := evalChkT_inv6 ht' hc' hm'
      have ha := (Thm.allE hih' (by otype : Tm env _ (snd (snd (trBT t'))))).cast (by simp only [obj_simp]; rfl)
      have res := (ha.mp ht3_lt).mp hct3
      have hvt3 : Thm env Δ1 (trVT (snd (snd (trBT t'))) =ₒ trVT t') := by
        refine disjEH (by otype) (by otype) (by otype) hbr (fun h _ => ?_) (fun h _ => ?_)
        · let Δb := (fun {Γ} (_ : Thm env Γ _) => Γ) h
          have _ : Tm env Δb t'.lift := weakNat ht'
          have h' := h.cast (by simp only [VExpr.lift, obj_simp]; rfl)
          exact (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h')).cast (by simp only [VExpr.lift, obj_simp])
        · let Δb := (fun {Γ} (_ : Thm env Γ _) => Γ) h
          have _ : Tm env Δb t'.lift := weakNat ht'
          have h' := h.cast (by simp only [VExpr.lift, obj_simp]; rfl)
          have h1 := Thm.conjE2 (by otype) (by otype) h'
          have h2 := Thm.conjE2 (by otype) (by otype) h1
          exact (Thm.conjE2 (by otype) (by otype) h2).cast (by simp only [VExpr.lift, obj_simp])
      exact EvalT.congr (by otype) (by otype) (by otype) (by otype) hvt3 hvt3 res
  exact hres.cast (by dsimp only [t']; simp only [VExpr.lift, obj_simp])

/-- **Value idempotence**: `EvalT e v → EvalT v v`. -/
theorem EvalT_val_id {e v : VExpr} (he : Tm env Γ e) (hv : Tm env Γ v)
    (h : Thm env Γ (EvalT e v)) : Thm env Γ (EvalT v v) := by
  refine EvalT.elim he hv (by otype) h fun Δ t ht hchk _ hV wk _ _ => ?_
  rw [EvalT_liftN]
  have hv' := wk hv
  have ha := (Thm.allE (evalChkT_val_id_c.weak0 (Γ := Δ)) ht).cast (by simp only [obj_simp]; rfl)
  have res := ha.mp hchk
  exact EvalT.congr (by otype) hv' (by otype) hv' hV hV res

/-! ### Left-application congruence (`EvalT_app_left`) and exact `β`/`ι` equivalences -/

set_option maxHeartbeats 600000 in
/-- Trace-level helper for `EvalT_app_left` (given a trace `t` for `app vf a ⇓ v` at a fixed tag `k`). -/
private theorem evalT_app_left_tag {f vf a v t : VExpr} {k : Nat} (hk : k < 7)
    (hf : Tm env Γ f) (hvf : Tm env Γ vf) (ha : Tm env Γ a) (hv : Tm env Γ v) (ht : Tm env Γ t)
    (h1 : Thm env Γ (EvalT f vf)) (hvf_id : Thm env Γ (EvalT vf vf))
    (hchk : Thm env Γ (evalChkT t =ₒ zero)) (hm : Thm env Γ (Obj.mod 7 t =ₒ lit k))
    (hE : Thm env Γ (trET t =ₒ appT vf a)) (hV : Thm env Γ (trVT t =ₒ v)) :
    Thm env Γ (EvalT (appT f a) v) := by
  obtain ⟨he_mod, he_fst, he_snd⟩ := appT_mod_div hvf ha
  match k, hk with
  | 0, _ =>
    obtain ⟨hne, _⟩ := evalChkT_inv0 ht hchk hm
    exact Thm.exfalso (hne.mp (by orw [hE]; exact he_mod)) (by otype)
  | 1, _ =>
    obtain ⟨_, _, _, hcs1, hcs2, hEs1, hmod4, hEs2, hVs2⟩ := evalChkT_inv1 ht hchk hm
    have hvf_eq : Thm env Γ (trVT (fst (trBT t)) =ₒ vf) :=
      EvalT_det hvf (by otype) hvf
        (EvalT.intro hvf (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hvf_id
    have hmod4' : Thm env Γ (Obj.mod 7 vf =ₒ lit 4) := by orw [← hvf_eq]; exact hmod4
    have h2_ev : Thm env Γ (EvalT (instT (snd (Obj.div 7 vf)) a zero) v) :=
      EvalT.intro (by otype) hv (by otype) hcs2 (by orw [hEs2, hvf_eq, hE, he_snd]) (by orw [hVs2, hV])
    exact EvalT_app_lam_gen hf ha hvf hv h1 hmod4' h2_ev
  | 2, _ =>
    obtain ⟨_, _, hcs1, hEs1, hvs, hv_eq⟩ := evalChkT_inv2 ht hchk hm
    have hvf_eq : Thm env Γ (trVT (trBT t) =ₒ vf) :=
      EvalT_det hvf (by otype) hvf
        (EvalT.intro hvf (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hvf_id
    have h1_s : Thm env Γ (EvalT f (numT succCode)) := by orw [← hvs, hvf_eq]; exact h1
    have hv_eq' : Thm env Γ (v =ₒ appT (numT succCode) a) := by orw [← hV, hv_eq, hE, he_snd]
    orw [hv_eq']; exact EvalT_app_succ hf ha h1_s
  | 3, _ =>
    obtain ⟨_, _, hcs1, hEs1, hrec, hv_eq⟩ := evalChkT_inv3 ht hchk hm
    have hvf_eq : Thm env Γ (trVT (trBT t) =ₒ vf) :=
      EvalT_det hvf (by otype) hvf
        (EvalT.intro hvf (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hvf_id
    have hrec' : Thm env Γ (IsRec0T vf) := by orw [← hvf_eq]; exact hrec
    have hv_eq' : Thm env Γ (v =ₒ appT vf a) := by orw [← hV, hv_eq, hvf_eq, hE, he_snd]
    orw [hv_eq']; exact EvalT_app_rec1 hf ha hvf h1 hrec'
  | 4, _ =>
    obtain ⟨_, _, hcs1, hEs1, hrec, hv_eq⟩ := evalChkT_inv4 ht hchk hm
    have hvf_eq : Thm env Γ (trVT (trBT t) =ₒ vf) :=
      EvalT_det hvf (by otype) hvf
        (EvalT.intro hvf (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hvf_id
    have hrec' : Thm env Γ (IsRec1T vf) := by orw [← hvf_eq]; exact hrec
    have hv_eq' : Thm env Γ (v =ₒ appT vf a) := by orw [← hV, hv_eq, hvf_eq, hE, he_snd]
    orw [hv_eq']; exact EvalT_app_rec2 hf ha hvf h1 hrec'
  | 5, _ =>
    obtain ⟨_, _, hcs1, hEs1, hrec, hv_eq⟩ := evalChkT_inv5 ht hchk hm
    have hvf_eq : Thm env Γ (trVT (trBT t) =ₒ vf) :=
      EvalT_det hvf (by otype) hvf
        (EvalT.intro hvf (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hvf_id
    have hrec' : Thm env Γ (IsRec2T vf) := by orw [← hvf_eq]; exact hrec
    have hv_eq' : Thm env Γ (v =ₒ appT vf a) := by orw [← hV, hv_eq, hvf_eq, hE, he_snd]
    orw [hv_eq']; exact EvalT_app_rec3 hf ha hvf h1 hrec'
  | 6, _ =>
    obtain ⟨_, _, _, _, hcs1, hcs2, hcs3, hEs1, hrec, hEs2, hbr⟩ := evalChkT_inv6 ht hchk hm
    have hvf_eq : Thm env Γ (trVT (fst (trBT t)) =ₒ vf) :=
      EvalT_det hvf (by otype) hvf
        (EvalT.intro hvf (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hvf_id
    have hrec' : Thm env Γ (IsRec3T vf) := by orw [← hvf_eq]; exact hrec
    have ha_ev : Thm env Γ (EvalT a (trVT (fst (snd (trBT t))))) :=
      EvalT.intro ha (by otype) (by otype) hcs2 (by orw [hEs2, hE, he_snd]) (by orefl)
    refine disjEH (by otype) (by otype) (by otype) hbr (fun hb wk => ?_) (fun hb wk => ?_)
    · have hb' := hb.cast (by simp only [VExpr.lift, obj_simp]; rfl)
      have hvn0 := Thm.conjE1 (by otype) (by otype) hb'
      have hb2 := Thm.conjE2 (by otype) (by otype) hb'
      have h3e := Thm.conjE1 (by otype) (by otype) hb2
      have h3v := Thm.conjE2 (by otype) (by otype) hb2
      have h1_w := (wk h1).cast (by simp only [VExpr.lift, obj_simp]; rfl)
      have hrec_w := (wk hrec').cast (by simp only [VExpr.lift, obj_simp]; rfl)
      have hvf_w := (wk hvf_eq).cast (by simp only [VExpr.lift, obj_simp]; rfl)
      have ha_w := (wk ha_ev).cast (by simp only [VExpr.lift, obj_simp]; rfl)
      have hcs3_w := (wk hcs3).cast (by simp only [VExpr.lift, obj_simp]; rfl)
      have hV_w := (wk hV).cast (by simp only [VExpr.lift, obj_simp]; rfl)
      let Δz := (fun {Γ} (_ : Thm env Γ _) => Γ) hb
      have _ : Tm env Δz t.lift := weakNat ht
      have h3_ev : Thm env Δz (EvalT (snd (Obj.div 7 (fst (Obj.div 7 vf.lift)))) v.lift) :=
        EvalT.intro (by otype) (weakNat hv) (by otype) hcs3_w
          (Thm.trans (by otype) (by otype) (by otype) h3e (by orw [hvf_w]))
          (Thm.trans (by otype) (by otype) (weakNat hv) h3v hV_w)
      have ha_ev0 : Thm env Δz (EvalT a.lift (numT zeroCode)) :=
        EvalT.congr (weakNat ha) (weakNat ha) (by otype) (by otype) (Thm.refl (weakNat ha)) hvn0 ha_w
      exact (EvalT_app_rec_zero (weakNat hf) (weakNat ha) (weakNat hvf) (weakNat hv) h1_w hrec_w ha_ev0 h3_ev).cast
        (by simp only [VExpr.lift, obj_simp])
    · let Δs := (fun {Γ} (_ : Thm env Γ _) => Γ) hb
      have _ : Tm env Δs t.lift := weakNat ht
      let kArg := snd (Obj.div 7 (trVT (fst (snd (trBT t.lift)))))
      have hb' := hb.cast (by simp only [VExpr.lift, obj_simp]; rfl)
      have hvm3 : Thm env Δs (Obj.mod 7 (trVT (fst (snd (trBT t.lift)))) =ₒ lit 3) :=
        (Thm.conjE1 (by otype) (by otype) hb').cast (by simp only [VExpr.lift, obj_simp])
      have hb1 := Thm.conjE2 (by otype) (by otype) hb'
      have hvfs : Thm env Δs (fst (Obj.div 7 (trVT (fst (snd (trBT t.lift))))) =ₒ numT succCode) :=
        (Thm.conjE1 (by otype) (by otype) hb1).cast (by simp only [VExpr.lift, obj_simp])
      have hb2 := Thm.conjE2 (by otype) (by otype) hb1
      have h3e : Thm env Δs (trET (snd (snd (trBT t.lift))) =ₒ
          appT (appT (snd (Obj.div 7 (trVT (fst (trBT t.lift))))) kArg) (appT (trVT (fst (trBT t.lift))) kArg)) :=
        (Thm.conjE1 (by otype) (by otype) hb2).cast (by simp only [kArg, VExpr.lift, obj_simp])
      have h3v : Thm env Δs (trVT (snd (snd (trBT t.lift))) =ₒ trVT t.lift) :=
        (Thm.conjE2 (by otype) (by otype) hb2).cast (by simp only [VExpr.lift, obj_simp])
      have h1_w : Thm env Δs (EvalT f.lift vf.lift) := (wk h1).cast (by simp only [VExpr.lift, obj_simp])
      have hrec_w : Thm env Δs (IsRec3T vf.lift) := (wk hrec').cast (by simp only [VExpr.lift, obj_simp])
      have hvf_w : Thm env Δs (trVT (fst (trBT t.lift)) =ₒ vf.lift) := (wk hvf_eq).cast (by simp only [VExpr.lift, obj_simp])
      have ha_w : Thm env Δs (EvalT a.lift (trVT (fst (snd (trBT t.lift))))) := (wk ha_ev).cast (by simp only [VExpr.lift, obj_simp])
      have hcs3_w : Thm env Δs (evalChkT (snd (snd (trBT t.lift))) =ₒ zero) := (wk hcs3).cast (by simp only [VExpr.lift, obj_simp])
      have hV_w : Thm env Δs (trVT t.lift =ₒ v.lift) := (wk hV).cast (by simp only [VExpr.lift, obj_simp])
      have hkArg : Tm env Δs kArg := by otype
      have hvn_app : Thm env Δs (trVT (fst (snd (trBT t.lift))) =ₒ appT (numT succCode) kArg) :=
        Thm.trans (by otype) (by otype) (by otype)
          (eq_appT_of_mod3 (by otype : Tm env Δs (trVT (fst (snd (trBT t.lift))))) hvm3)
          (appT_congr (by otype) (by otype) hkArg hkArg hvfs (Thm.refl hkArg))
      have ha_evs : Thm env Δs (EvalT a.lift (appT (numT succCode) kArg)) :=
        EvalT.congr (weakNat ha) (weakNat ha) (by otype) (by otype) (Thm.refl (weakNat ha)) hvn_app ha_w
      have hsnd_vf : Thm env Δs (snd (Obj.div 7 (trVT (fst (trBT t.lift)))) =ₒ snd (Obj.div 7 vf.lift)) :=
        (Thm.congr (f := snd (Obj.div 7 (.bvar 0))) (by otype) (by otype) (weakNat hvf) hvf_w).cast
          (by simp only [VExpr.lift, obj_simp])
      have h3e_rhs : Thm env Δs (
          appT (appT (snd (Obj.div 7 (trVT (fst (trBT t.lift))))) kArg) (appT (trVT (fst (trBT t.lift))) kArg) =ₒ
          appT (appT (snd (Obj.div 7 vf.lift)) kArg) (appT vf.lift kArg)) :=
        appT_congr (by otype) (by otype) (by otype) (by otype)
          (appT_congr (by otype) (by otype) hkArg hkArg hsnd_vf (Thm.refl hkArg))
          (appT_congr (by otype) (weakNat hvf) hkArg hkArg hvf_w (Thm.refl hkArg))
      have h3_ev : Thm env Δs (EvalT (appT (appT (snd (Obj.div 7 vf.lift)) kArg) (appT vf.lift kArg)) v.lift) :=
        EvalT.intro (by otype) (weakNat hv) (by otype) hcs3_w
          (Thm.trans (by otype) (by otype) (by otype) h3e h3e_rhs)
          (Thm.trans (by otype) (by otype) (weakNat hv) h3v hV_w)
      exact (EvalT_app_rec_succ (weakNat hf) (weakNat ha) (weakNat hvf) (by otype) (weakNat hv) h1_w hrec_w ha_evs h3_ev).cast
        (by simp only [VExpr.lift, obj_simp])

/-- **Left-application congruence**: if `f ⇓ vf` and `app vf a ⇓ v`, then `app f a ⇓ v`. -/
theorem EvalT_app_left {f vf a v : VExpr}
    (hf : Tm env Γ f) (hvf : Tm env Γ vf) (ha : Tm env Γ a) (hv : Tm env Γ v)
    (h1 : Thm env Γ (EvalT f vf)) (h2 : Thm env Γ (EvalT (appT vf a) v)) :
    Thm env Γ (EvalT (appT f a) v) := by
  have hvf_id : Thm env Γ (EvalT vf vf) := EvalT_val_id hf hvf h1
  refine EvalT.elim (by otype) hv (by otype) h2 fun Δ t ht hchk hE hV wk _ wkP => ?_
  rw [EvalT_liftN, appT_liftN]
  have hf' := wk hf; have hvf' := wk hvf; have ha' := wk ha; have hv' := wk hv
  have h1' : Thm env Δ (EvalT (f.liftN 2 0) (vf.liftN 2 0)) := by simpa only [obj_simp] using wkP h1
  have hvf_id' : Thm env Δ (EvalT (vf.liftN 2 0) (vf.liftN 2 0)) := by simpa only [obj_simp] using wkP hvf_id
  have hE' : Thm env Δ (trET t =ₒ appT (vf.liftN 2 0) (a.liftN 2 0)) := by simpa only [obj_simp] using hE
  have hm_lt : Thm env Δ (Obj.mod 7 t <ₒ lit 7) :=
    Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) ht)
  refine cases_lt_lit 7 (by otype) (by otype) hm_lt fun k hk => ?_
  ointro hm
  let A0 := Obj.mod 7 t =ₒ lit k
  have hres := evalT_app_left_tag hk (weakNat (B := A0) hf') (weakNat (B := A0) hvf')
    (weakNat (B := A0) ha') (weakNat (B := A0) hv') (weakNat (B := A0) ht)
    (by simpa only [obj_simp] using h1'.weak (A := A0))
    (by simpa only [obj_simp] using hvf_id'.weak (A := A0))
    (by simpa only [obj_simp] using hchk.weak (A := A0))
    (by simpa only [obj_simp] using hm)
    (by simpa only [obj_simp] using hE'.weak (A := A0))
    (by simpa only [obj_simp] using hV.weak (A := A0))
  simpa only [obj_simp] using hres

/-- Exact `β`-equivalence (backward): `b[a/0] ⇓ v → (λ D. b) a ⇓ v`. -/
theorem EvalT_beta_bw {D b a v : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a) (hv : Tm env Γ v)
    (h : Thm env Γ (EvalT (instT b a zero) v)) :
    Thm env Γ (EvalT (appT (lamT D b) a) v) :=
  EvalT_app_lam (by otype) ha hD hb hv (EvalT_lam hD hb) h

private theorem evalT_beta_fw_tag {D b a v t : VExpr} {k : Nat} (hk : k < 7)
    (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a) (hv : Tm env Γ v) (ht : Tm env Γ t)
    (hchk : Thm env Γ (evalChkT t =ₒ zero)) (hm : Thm env Γ (Obj.mod 7 t =ₒ lit k))
    (hE : Thm env Γ (trET t =ₒ appT (lamT D b) a)) (hV : Thm env Γ (trVT t =ₒ v)) :
    Thm env Γ (EvalT (instT b a zero) v) := by
  obtain ⟨he_mod, he_fst, he_snd⟩ := appT_mod_div (by otype : Tm env Γ (lamT D b)) ha
  obtain ⟨hl_mod, _, hl_snd⟩ := lamT_mod_div hD hb
  have hlam_ev : Thm env Γ (EvalT (lamT D b) (lamT D b)) := EvalT_lam hD hb
  match k, hk with
  | 0, _ =>
    obtain ⟨hne, _⟩ := evalChkT_inv0 ht hchk hm
    exact Thm.exfalso (hne.mp (by orw [hE]; exact he_mod)) (by otype)
  | 1, _ =>
    obtain ⟨_, _, _, hcs1, hcs2, hEs1, _, hEs2, hVs2⟩ := evalChkT_inv1 ht hchk hm
    have hvf_eq : Thm env Γ (trVT (fst (trBT t)) =ₒ lamT D b) := EvalT_det (by otype) (by otype) (by otype)
      (EvalT.intro (by otype) (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hlam_ev
    exact EvalT.intro (by otype) hv (by otype) hcs2
      (by orw [hEs2, hvf_eq, hl_snd, hE, he_snd]) (by orw [hVs2, hV])
  | 2, _ =>
    obtain ⟨_, _, hcs1, hEs1, hvs, _⟩ := evalChkT_inv2 ht hchk hm
    have hvf_eq : Thm env Γ (trVT (trBT t) =ₒ lamT D b) := EvalT_det (by otype) (by otype) (by otype)
      (EvalT.intro (by otype) (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hlam_ev
    exact Thm.exfalso (mod_eq_false (a := 4) (b := 2) (by decide) (by otype) hl_mod (by orw [← hvf_eq, hvs]; exact mod7_succCode)) (by otype)
  | 3, _ =>
    obtain ⟨_, _, hcs1, hEs1, hr, _⟩ := evalChkT_inv3 ht hchk hm
    have hvf_eq : Thm env Γ (trVT (trBT t) =ₒ lamT D b) := EvalT_det (by otype) (by otype) (by otype)
      (EvalT.intro (by otype) (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hlam_ev
    exact Thm.exfalso (mod_eq_false (a := 4) (b := 2) (by decide) (by otype) hl_mod (by orw [← hvf_eq]; exact Thm.conjE1 (by otype) (by otype) hr)) (by otype)
  | 4, _ =>
    obtain ⟨_, _, hcs1, hEs1, hr, _⟩ := evalChkT_inv4 ht hchk hm
    have hvf_eq : Thm env Γ (trVT (trBT t) =ₒ lamT D b) := EvalT_det (by otype) (by otype) (by otype)
      (EvalT.intro (by otype) (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hlam_ev
    exact Thm.exfalso (mod_eq_false (a := 4) (b := 3) (by decide) (by otype) hl_mod (by orw [← hvf_eq]; exact Thm.conjE1 (by otype) (by otype) hr)) (by otype)
  | 5, _ =>
    obtain ⟨_, _, hcs1, hEs1, hr, _⟩ := evalChkT_inv5 ht hchk hm
    have hvf_eq : Thm env Γ (trVT (trBT t) =ₒ lamT D b) := EvalT_det (by otype) (by otype) (by otype)
      (EvalT.intro (by otype) (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hlam_ev
    exact Thm.exfalso (mod_eq_false (a := 4) (b := 3) (by decide) (by otype) hl_mod (by orw [← hvf_eq]; exact Thm.conjE1 (by otype) (by otype) hr)) (by otype)
  | 6, _ =>
    obtain ⟨_, _, _, _, hcs1, _, _, hEs1, hr, _, _⟩ := evalChkT_inv6 ht hchk hm
    have hvf_eq : Thm env Γ (trVT (fst (trBT t)) =ₒ lamT D b) := EvalT_det (by otype) (by otype) (by otype)
      (EvalT.intro (by otype) (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hlam_ev
    exact Thm.exfalso (mod_eq_false (a := 4) (b := 3) (by decide) (by otype) hl_mod (by orw [← hvf_eq]; exact Thm.conjE1 (by otype) (by otype) hr)) (by otype)

/-- Exact `β`-equivalence (forward): `(λ D. b) a ⇓ v → b[a/0] ⇓ v`. -/
theorem EvalT_beta_fw {D b a v : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a) (hv : Tm env Γ v)
    (h : Thm env Γ (EvalT (appT (lamT D b) a) v)) :
    Thm env Γ (EvalT (instT b a zero) v) := by
  refine EvalT.elim (by otype) hv (by otype) h fun Δ t ht hchk hE hV wk _ _ => ?_
  rw [EvalT_liftN, instT_liftN, zero_liftN]
  have hD' := wk hD; have hb' := wk hb; have ha' := wk ha; have hv' := wk hv
  have hE' : Thm env Δ (trET t =ₒ appT (lamT (D.liftN 2 0) (b.liftN 2 0)) (a.liftN 2 0)) := by
    simpa only [obj_simp] using hE
  have hm_lt : Thm env Δ (Obj.mod 7 t <ₒ lit 7) :=
    Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) ht)
  refine cases_lt_lit 7 (by otype) (by otype) hm_lt fun k hk => ?_
  ointro hm
  let A0 := Obj.mod 7 t =ₒ lit k
  have hres := evalT_beta_fw_tag hk (weakNat (B := A0) hD') (weakNat (B := A0) hb')
    (weakNat (B := A0) ha') (weakNat (B := A0) hv') (weakNat (B := A0) ht)
    (by simpa only [obj_simp] using hchk.weak (A := A0))
    (by simpa only [obj_simp] using hm)
    (by simpa only [obj_simp] using hE'.weak (A := A0))
    (by simpa only [obj_simp] using hV.weak (A := A0))
  simpa only [obj_simp] using hres

/-- Exact `ι₀`-equivalence (backward): `z ⇓ v → Nat.rec m z s 0 ⇓ v`. -/
theorem EvalT_iotaZero_bw {ls m z s v : VExpr}
    (hls : Tm env Γ ls) (hm : Tm env Γ m) (hz : Tm env Γ z) (hs : Tm env Γ s) (hv : Tm env Γ v)
    (h : Thm env Γ (EvalT z v)) :
    Thm env Γ (EvalT (appT (appT (appT (appT (recCode ls) m) z) s) (numT zeroCode)) v) := by
  let R : VExpr := appT (appT (appT (recCode ls) m) z) s
  obtain ⟨_, hR_fst, _⟩ := appT_mod_div (by otype : Tm env Γ (appT (appT (recCode ls) m) z)) hs
  obtain ⟨_, _, hR2_snd⟩ := appT_mod_div (by otype : Tm env Γ (appT (recCode ls) m)) hz
  have hz_arg : Thm env Γ (snd (Obj.div 7 (fst (Obj.div 7 R))) =ₒ z) := by
    orw [hR_fst, hR2_snd]
  refine EvalT_app_rec_zero (by otype) (by otype) (by otype) hv
    (EvalT_rec3 hls hm hz hs) (IsRec3T_rec3 hls hm hz hs) EvalT_zero ?_
  orw [hz_arg]; exact h

/-- Exact `ι_S`-equivalence (backward): `s k (Nat.rec m z s k) ⇓ v → Nat.rec m z s (succ k) ⇓ v`. -/
theorem EvalT_iotaSucc_bw {ls m z s k v : VExpr}
    (hls : Tm env Γ ls) (hm : Tm env Γ m) (hz : Tm env Γ z) (hs : Tm env Γ s)
    (hk : Tm env Γ k) (hv : Tm env Γ v)
    (h : Thm env Γ (EvalT (appT (appT s k) (appT (appT (appT (appT (recCode ls) m) z) s) k)) v)) :
    Thm env Γ (EvalT (appT (appT (appT (appT (recCode ls) m) z) s) (appT (numT succCode) k)) v) := by
  obtain ⟨_, _, hR_snd⟩ := appT_mod_div (by otype : Tm env Γ (appT (appT (recCode ls) m) z)) hs
  refine EvalT_app_rec_succ (by otype) (by otype) (by otype) hk hv
    (EvalT_rec3 hls hm hz hs) (IsRec3T_rec3 hls hm hz hs) (EvalT_succ_app hk) ?_
  orw [hR_snd]; exact h

set_option maxHeartbeats 600000 in
private theorem evalT_rec3_app_inv_tag {R a v t : VExpr} {k : Nat} (hk : k < 7)
    (hR : Tm env Γ R) (ha : Tm env Γ a) (hv : Tm env Γ v) (ht : Tm env Γ t)
    (hR_ev : Thm env Γ (EvalT R R)) (hR_is3 : Thm env Γ (IsRec3T R))
    (hchk : Thm env Γ (evalChkT t =ₒ zero)) (hm : Thm env Γ (Obj.mod 7 t =ₒ lit k))
    (hE : Thm env Γ (trET t =ₒ appT R a)) (hV : Thm env Γ (trVT t =ₒ v)) :
    Thm env Γ (
      (EvalT a (numT zeroCode) ∧ₒ EvalT (snd (Obj.div 7 (fst (Obj.div 7 R)))) v) ∨ₒ
      (∃ₒ j, EvalT a.lift (appT (numT succCode) j) ∧ₒ
        EvalT (appT (appT (snd (Obj.div 7 R.lift)) j) (appT R.lift j)) v.lift)) := by
  obtain ⟨he_mod, he_fst, he_snd⟩ := appT_mod_div hR ha
  match k, hk with
  | 0, _ =>
    obtain ⟨hne, _⟩ := evalChkT_inv0 ht hchk hm
    exact Thm.exfalso (hne.mp (by orw [hE]; exact he_mod)) (by otype)
  | 1, _ =>
    obtain ⟨_, _, _, hcs1, _, hEs1, hm4, _, _⟩ := evalChkT_inv1 ht hchk hm
    have hvf : Thm env Γ (trVT (fst (trBT t)) =ₒ R) := EvalT_det hR (by otype) hR
      (EvalT.intro hR (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hR_ev
    exact Thm.exfalso (mod_eq_false (a := 4) (b := 3) (by decide) hR (by orw [← hvf]; exact hm4) (Thm.conjE1 (by otype) (by otype) hR_is3)) (by otype)
  | 2, _ =>
    obtain ⟨_, _, hcs1, hEs1, hvs, _⟩ := evalChkT_inv2 ht hchk hm
    have hvf : Thm env Γ (trVT (trBT t) =ₒ R) := EvalT_det hR (by otype) hR
      (EvalT.intro hR (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hR_ev
    exact Thm.exfalso (mod_eq_false (a := 2) (b := 3) (by decide) hR (by orw [← hvf, hvs]; exact mod7_succCode) (Thm.conjE1 (by otype) (by otype) hR_is3)) (by otype)
  | 3, _ =>
    obtain ⟨_, _, hcs1, hEs1, hr, _⟩ := evalChkT_inv3 ht hchk hm
    have hvf : Thm env Γ (trVT (trBT t) =ₒ R) := EvalT_det hR (by otype) hR
      (EvalT.intro hR (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hR_ev
    exact Thm.exfalso (not_isRec0_isRec3 hR (by orw [← hvf]; exact hr) hR_is3) (by otype)
  | 4, _ =>
    obtain ⟨_, _, hcs1, hEs1, hr, _⟩ := evalChkT_inv4 ht hchk hm
    have hvf : Thm env Γ (trVT (trBT t) =ₒ R) := EvalT_det hR (by otype) hR
      (EvalT.intro hR (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hR_ev
    exact Thm.exfalso (not_isRec1_isRec3 hR (by orw [← hvf]; exact hr) hR_is3) (by otype)
  | 5, _ =>
    obtain ⟨_, _, hcs1, hEs1, hr, _⟩ := evalChkT_inv5 ht hchk hm
    have hvf : Thm env Γ (trVT (trBT t) =ₒ R) := EvalT_det hR (by otype) hR
      (EvalT.intro hR (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hR_ev
    exact Thm.exfalso (not_isRec2_isRec3 hR (by orw [← hvf]; exact hr) hR_is3) (by otype)
  | 6, _ =>
    obtain ⟨_, _, _, _, hcs1, hcs2, hcs3, hEs1, _, hEs2, hbr⟩ := evalChkT_inv6 ht hchk hm
    have hvf : Thm env Γ (trVT (fst (trBT t)) =ₒ R) := EvalT_det hR (by otype) hR
      (EvalT.intro hR (by otype) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (by orefl)) hR_ev
    have ha_ev : Thm env Γ (EvalT a (trVT (fst (snd (trBT t))))) :=
      EvalT.intro ha (by otype) (by otype) hcs2 (by orw [hEs2, hE, he_snd]) (by orefl)
    have hAty : env.HasType Γ (EvalT a (numT zeroCode) ∧ₒ EvalT (snd (Obj.div 7 (fst (Obj.div 7 R)))) v) (.sort .zero) := by otype
    have hBty : env.HasType Γ (∃ₒ j, EvalT a.lift (appT (numT succCode) j) ∧ₒ
        EvalT (appT (appT (snd (Obj.div 7 R.lift)) j) (appT R.lift j)) v.lift) (.sort .zero) := by otype
    refine disjEH (by otype) (by otype) (disjTy hAty hBty) hbr (fun hb wk => ?_) (fun hb wk => ?_)
    · let Δz := (fun {Γ} (_ : Thm env Γ _) => Γ) hb
      have _ : Tm env Δz t.lift := weakNat ht
      have hb' := hb.cast (by simp only [VExpr.lift, obj_simp]; rfl)
      have hvn0 : Thm env Δz (trVT (fst (snd (trBT t.lift))) =ₒ numT zeroCode) :=
        (Thm.conjE1 (by otype) (by otype) hb').cast (by simp only [VExpr.lift, obj_simp])
      have hb2 := Thm.conjE2 (by otype) (by otype) hb'
      have h3e : Thm env Δz (trET (snd (snd (trBT t.lift))) =ₒ snd (Obj.div 7 (fst (Obj.div 7 (trVT (fst (trBT t.lift))))))) :=
        (Thm.conjE1 (by otype) (by otype) hb2).cast (by simp only [VExpr.lift, obj_simp])
      have h3v : Thm env Δz (trVT (snd (snd (trBT t.lift))) =ₒ trVT t.lift) :=
        (Thm.conjE2 (by otype) (by otype) hb2).cast (by simp only [VExpr.lift, obj_simp])
      have hvf2 : Thm env Δz (trVT (fst (trBT t.lift)) =ₒ R.lift) := (wk hvf).cast (by simp only [VExpr.lift, obj_simp])
      have ha_ev2 : Thm env Δz (EvalT a.lift (trVT (fst (snd (trBT t.lift))))) := (wk ha_ev).cast (by simp only [VExpr.lift, obj_simp])
      have hcs3_2 : Thm env Δz (evalChkT (snd (snd (trBT t.lift))) =ₒ zero) := (wk hcs3).cast (by simp only [VExpr.lift, obj_simp])
      have hV2 : Thm env Δz (trVT t.lift =ₒ v.lift) := (wk hV).cast (by simp only [VExpr.lift, obj_simp])
      have ha_ev0 : Thm env Δz (EvalT a.lift (numT zeroCode)) :=
        EvalT.congr (weakNat ha) (weakNat ha) (by otype) (by otype) (Thm.refl (weakNat ha)) hvn0 ha_ev2
      have h3e_rhs : Thm env Δz (
          snd (Obj.div 7 (fst (Obj.div 7 (trVT (fst (trBT t.lift)))))) =ₒ
          snd (Obj.div 7 (fst (Obj.div 7 R.lift)))) :=
        (Thm.congr (f := snd (Obj.div 7 (fst (Obj.div 7 (.bvar 0)))))
          (by otype) (by otype) (weakNat hR) hvf2).cast (by simp only [VExpr.lift, obj_simp])
      have h3_ev : Thm env Δz (EvalT (snd (Obj.div 7 (fst (Obj.div 7 R.lift)))) v.lift) :=
        EvalT.intro (by otype) (weakNat hv) (by otype) hcs3_2
          (Thm.trans (by otype) (by otype) (by otype) h3e h3e_rhs)
          (Thm.trans (by otype) (by otype) (weakNat hv) h3v hV2)
      rw [VExpr.lift, disj_liftN]
      refine Thm.disjI1 (weakTy hAty) (weakTy hBty) ?_
      exact (Thm.conjI (by otype) (by otype) ha_ev0 h3_ev).cast (by simp only [VExpr.lift, obj_simp])
    · let Δs := (fun {Γ} (_ : Thm env Γ _) => Γ) hb
      have _ : Tm env Δs t.lift := weakNat ht
      let kArg := snd (Obj.div 7 (trVT (fst (snd (trBT t.lift)))))
      have hb' := hb.cast (by simp only [VExpr.lift, obj_simp]; rfl)
      have hvm3 : Thm env Δs (Obj.mod 7 (trVT (fst (snd (trBT t.lift)))) =ₒ lit 3) :=
        (Thm.conjE1 (by otype) (by otype) hb').cast (by simp only [VExpr.lift, obj_simp])
      have hb1 := Thm.conjE2 (by otype) (by otype) hb'
      have hvfs : Thm env Δs (fst (Obj.div 7 (trVT (fst (snd (trBT t.lift))))) =ₒ numT succCode) :=
        (Thm.conjE1 (by otype) (by otype) hb1).cast (by simp only [VExpr.lift, obj_simp])
      have hb2 := Thm.conjE2 (by otype) (by otype) hb1
      have h3e : Thm env Δs (trET (snd (snd (trBT t.lift))) =ₒ
          appT (appT (snd (Obj.div 7 (trVT (fst (trBT t.lift))))) kArg) (appT (trVT (fst (trBT t.lift))) kArg)) :=
        (Thm.conjE1 (by otype) (by otype) hb2).cast (by simp only [kArg, VExpr.lift, obj_simp])
      have h3v : Thm env Δs (trVT (snd (snd (trBT t.lift))) =ₒ trVT t.lift) :=
        (Thm.conjE2 (by otype) (by otype) hb2).cast (by simp only [VExpr.lift, obj_simp])
      have hvf2 : Thm env Δs (trVT (fst (trBT t.lift)) =ₒ R.lift) := (wk hvf).cast (by simp only [VExpr.lift, obj_simp])
      have ha_ev2 : Thm env Δs (EvalT a.lift (trVT (fst (snd (trBT t.lift))))) := (wk ha_ev).cast (by simp only [VExpr.lift, obj_simp])
      have hcs3_2 : Thm env Δs (evalChkT (snd (snd (trBT t.lift))) =ₒ zero) := (wk hcs3).cast (by simp only [VExpr.lift, obj_simp])
      have hV2 : Thm env Δs (trVT t.lift =ₒ v.lift) := (wk hV).cast (by simp only [VExpr.lift, obj_simp])
      have hkArg : Tm env Δs kArg := by otype
      have hvn_app : Thm env Δs (trVT (fst (snd (trBT t.lift))) =ₒ appT (numT succCode) kArg) :=
        Thm.trans (by otype) (by otype) (by otype)
          (eq_appT_of_mod3 (by otype : Tm env Δs (trVT (fst (snd (trBT t.lift))))) hvm3)
          (appT_congr (by otype) (by otype) hkArg hkArg hvfs (Thm.refl hkArg))
      have ha_evs : Thm env Δs (EvalT a.lift (appT (numT succCode) kArg)) :=
        EvalT.congr (weakNat ha) (weakNat ha) (by otype) (by otype) (Thm.refl (weakNat ha)) hvn_app ha_ev2
      have hsnd_R : Thm env Δs (snd (Obj.div 7 (trVT (fst (trBT t.lift)))) =ₒ snd (Obj.div 7 R.lift)) :=
        (Thm.congr (f := snd (Obj.div 7 (.bvar 0))) (by otype) (by otype) (weakNat hR) hvf2).cast
          (by simp only [VExpr.lift, obj_simp])
      have h3e_rhs : Thm env Δs (
          appT (appT (snd (Obj.div 7 (trVT (fst (trBT t.lift))))) kArg) (appT (trVT (fst (trBT t.lift))) kArg) =ₒ
          appT (appT (snd (Obj.div 7 R.lift)) kArg) (appT R.lift kArg)) :=
        appT_congr (by otype) (by otype) (by otype) (by otype)
          (appT_congr (by otype) (by otype) hkArg hkArg hsnd_R (Thm.refl hkArg))
          (appT_congr (by otype) (weakNat hR) hkArg hkArg hvf2 (Thm.refl hkArg))
      have h3_ev : Thm env Δs (EvalT (appT (appT (snd (Obj.div 7 R.lift)) kArg) (appT R.lift kArg)) v.lift) :=
        EvalT.intro (by otype) (weakNat hv) (by otype) hcs3_2
          (Thm.trans (by otype) (by otype) (by otype) h3e h3e_rhs)
          (Thm.trans (by otype) (by otype) (weakNat hv) h3v hV2)
      rw [VExpr.lift, disj_liftN]
      refine Thm.disjI2 (weakTy hAty) (weakTy hBty) ?_
      have hex : Thm env Δs (∃ₒ j, EvalT a.lift.lift (appT (numT succCode) j) ∧ₒ
          EvalT (appT (appT (snd (Obj.div 7 R.lift.lift)) j) (appT R.lift.lift j)) v.lift.lift) :=
        Thm.exI (by otype) (by otype : Tm env Δs kArg)
          ((Thm.conjI (by otype) (by otype) ha_evs h3_ev).cast (by simp only [VExpr.lift, obj_simp]))
      exact hex.cast (by simp only [VExpr.lift, obj_simp])

private theorem evalT_rec3_app_inv {R a v : VExpr}
    (hR : Tm env Γ R) (ha : Tm env Γ a) (hv : Tm env Γ v)
    (hR_ev : Thm env Γ (EvalT R R)) (hR_is3 : Thm env Γ (IsRec3T R))
    (h : Thm env Γ (EvalT (appT R a) v)) :
    Thm env Γ (
      (EvalT a (numT zeroCode) ∧ₒ EvalT (snd (Obj.div 7 (fst (Obj.div 7 R)))) v) ∨ₒ
      (∃ₒ j, EvalT a.lift (appT (numT succCode) j) ∧ₒ
        EvalT (appT (appT (snd (Obj.div 7 R.lift)) j) (appT R.lift j)) v.lift)) := by
  refine EvalT.elim (by otype) hv (by otype) h fun Δ t ht hchk hE hV wk wkTy wkP => ?_
  have hR' := wk hR; have ha' := wk ha; have hv' := wk hv
  have hR_ev' : Thm env Δ (EvalT (R.liftN 2 0) (R.liftN 2 0)) := (wkP hR_ev).cast (by simp only [obj_simp])
  have hR_is3' : Thm env Δ (IsRec3T (R.liftN 2 0)) := (wkP hR_is3).cast (by simp only [obj_simp])
  have hE' : Thm env Δ (trET t =ₒ appT (R.liftN 2 0) (a.liftN 2 0)) := hE.cast (by simp only [obj_simp])
  have hm_lt : Thm env Δ (Obj.mod 7 t <ₒ lit 7) :=
    Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) ht)
  refine cases_lt_lit 7 (by otype) (wkTy (by otype)) hm_lt fun k hk => ?_
  refine Thm.introH (by otype) fun hm => ?_
  let A0 := Obj.mod 7 t =ₒ lit k
  have hres := evalT_rec3_app_inv_tag hk (weakNat (B := A0) hR') (weakNat (B := A0) ha')
    (weakNat (B := A0) hv') (weakNat (B := A0) ht)
    ((hR_ev'.weak (A := A0)).cast (by simp only [VExpr.lift, obj_simp]))
    ((hR_is3'.weak (A := A0)).cast (by simp only [VExpr.lift, obj_simp]))
    ((hchk.weak (A := A0)).cast (by simp only [VExpr.lift, obj_simp]))
    (hm.cast (by simp only [VExpr.lift, obj_simp]))
    ((hE'.weak (A := A0)).cast (by simp only [VExpr.lift, obj_simp]))
    ((hV.weak (A := A0)).cast (by simp only [VExpr.lift, obj_simp]))
  exact hres.cast (by simp only [VExpr.lift, obj_simp])

/-- Exact `ι₀`-equivalence (forward): `Nat.rec m z s 0 ⇓ v → z ⇓ v`. -/
theorem EvalT_iotaZero_fw {ls m z s v : VExpr}
    (hls : Tm env Γ ls) (hm : Tm env Γ m) (hz : Tm env Γ z) (hs : Tm env Γ s) (hv : Tm env Γ v)
    (h : Thm env Γ (EvalT (appT (appT (appT (appT (recCode ls) m) z) s) (numT zeroCode)) v)) :
    Thm env Γ (EvalT z v) := by
  obtain ⟨_, hR_fst, _⟩ := appT_mod_div (by otype : Tm env Γ (appT (appT (recCode ls) m) z)) hs
  obtain ⟨_, _, hR2_snd⟩ := appT_mod_div (by otype : Tm env Γ (appT (recCode ls) m)) hz
  have hz_arg : Thm env Γ (snd (Obj.div 7 (fst (Obj.div 7 (appT (appT (appT (recCode ls) m) z) s)))) =ₒ z) := by
    orw [hR_fst, hR2_snd]
  have hinv := evalT_rec3_app_inv (by otype) (by otype) hv (EvalT_rec3 hls hm hz hs) (IsRec3T_rec3 hls hm hz hs) h
  refine disjEH (by otype) (by otype) (by otype) hinv (fun hb wk => ?_) (fun hb _ => ?_)
  · have hb' := hb.cast (by simp only [VExpr.lift, obj_simp]; rfl)
    have h2 := Thm.conjE2 (by otype) (by otype) hb'
    have hz_arg' := (wk hz_arg).cast (by simp only [VExpr.lift, obj_simp]; rfl)
    exact (EvalT.congr (by otype) (weakNat hz) (weakNat hv) (weakNat hv) hz_arg' (Thm.refl (weakNat hv)) h2).cast
      (by simp only [VExpr.lift, obj_simp])
  · let Δb := (fun {Γ} (_ : Thm env Γ _) => Γ) hb
    have hb' : Thm env Δb (∃ₒ j, EvalT (numT zeroCode) (appT (numT succCode) j) ∧ₒ
        EvalT (appT (appT (snd (Obj.div 7 (appT (appT (appT (recCode ls.lift.lift) m.lift.lift) z.lift.lift) s.lift.lift))) j)
          (appT (appT (appT (appT (recCode ls.lift.lift) m.lift.lift) z.lift.lift) s.lift.lift) j)) v.lift.lift) :=
      hb.cast (by simp only [VExpr.lift, obj_simp])
    refine Thm.exEHT (by otype) (weakTy (EvalTTy hz hv)) hb' fun hkT hp => ?_
    have hp' := hp.cast (by simp only [VExpr.lift, obj_simp]; rfl)
    have hp1 := Thm.conjE1 (by otype) (by otype) hp'
    have heq := EvalT_det (by otype) (by otype) (by otype) hp1 EvalT_zero
    exact Thm.exfalso ((appT_ne_zeroCode (by otype) hkT).mp heq) (by otype)

/-- Exact `ι_S`-equivalence (forward): `Nat.rec m z s (succ k) ⇓ v → s k (Nat.rec m z s k) ⇓ v`. -/
theorem EvalT_iotaSucc_fw {ls m z s k v : VExpr}
    (hls : Tm env Γ ls) (hm : Tm env Γ m) (hz : Tm env Γ z) (hs : Tm env Γ s)
    (hk : Tm env Γ k) (hv : Tm env Γ v)
    (h : Thm env Γ (EvalT (appT (appT (appT (appT (recCode ls) m) z) s) (appT (numT succCode) k)) v)) :
    Thm env Γ (EvalT (appT (appT s k) (appT (appT (appT (appT (recCode ls) m) z) s) k)) v) := by
  obtain ⟨_, _, hR_snd⟩ := appT_mod_div (by otype : Tm env Γ (appT (appT (recCode ls) m) z)) hs
  have hinv := evalT_rec3_app_inv (by otype) (by otype) hv (EvalT_rec3 hls hm hz hs) (IsRec3T_rec3 hls hm hz hs) h
  refine disjEH (by otype) (by otype) (by otype) hinv (fun hb _ => ?_) (fun hb wk => ?_)
  · have hb' := hb.cast (by simp only [VExpr.lift, obj_simp]; rfl)
    have h1 := Thm.conjE1 (by otype) (by otype) hb'
    have heq := EvalT_det (by otype) (by otype) (by otype) (EvalT_succ_app (weakNat hk)) h1
    exact Thm.exfalso ((appT_ne_zeroCode (by otype) (weakNat hk)).mp heq) (by otype)
  · let Δb := (fun {Γ} (_ : Thm env Γ _) => Γ) hb
    have hb' : Thm env Δb (∃ₒ j, EvalT (appT (numT succCode) k.lift.lift) (appT (numT succCode) j) ∧ₒ
        EvalT (appT (appT (snd (Obj.div 7 (appT (appT (appT (recCode ls.lift.lift) m.lift.lift) z.lift.lift) s.lift.lift))) j)
          (appT (appT (appT (appT (recCode ls.lift.lift) m.lift.lift) z.lift.lift) s.lift.lift) j)) v.lift.lift) :=
      hb.cast (by simp only [VExpr.lift, obj_simp])
    refine Thm.exEHT (by otype) (weakTy (EvalTTy (by otype) hv)) hb' fun hk'T hp => ?_
    let Δs := (fun {Γ} (_ : Thm env Γ _) => Γ) hp
    have hp' := hp.cast (by simp only [VExpr.lift, obj_simp]; rfl)
    have hp1 := Thm.conjE1 (by otype) (by otype) hp'
    have hp2 := Thm.conjE2 (by otype) (by otype) hp'
    have heq := EvalT_det (by otype) (by otype) (by otype) hp1 (EvalT_succ_app (by otype : Tm env Δs k.lift.lift.lift))
    have hk_eq : Thm env Δs (.bvar 1 =ₒ k.lift.lift.lift) := by
      have h1 := (appT_mod_div (by otype : Tm env Δs (numT succCode)) hk'T).2.2
      have h2 := (appT_mod_div (by otype : Tm env Δs (numT succCode)) (by otype : Tm env Δs k.lift.lift.lift)).2.2
      have hmid : Thm env Δs (snd (Obj.div 7 (appT (numT succCode) (.bvar 1))) =ₒ
          snd (Obj.div 7 (appT (numT succCode) k.lift.lift.lift))) :=
        (Thm.congr (f := snd (Obj.div 7 (.bvar 0))) (by otype) (by otype) (by otype) heq).cast (by simp only [obj_simp])
      exact Thm.trans hk'T (by otype) (by otype) (Thm.symm (by otype) hk'T h1)
        (Thm.trans (by otype) (by otype) (by otype) hmid h2)
    have hR_snd' : Thm env Δs (snd (Obj.div 7 (appT (appT (appT (recCode ls.lift.lift.lift) m.lift.lift.lift) z.lift.lift.lift) s.lift.lift.lift)) =ₒ s.lift.lift.lift) :=
      ((wk hR_snd).weak.weak).cast (by simp only [VExpr.lift, obj_simp])
    let R3 := appT (appT (appT (recCode ls.lift.lift.lift) m.lift.lift.lift) z.lift.lift.lift) s.lift.lift.lift
    have he_eq : Thm env Δs (
        appT (appT (snd (Obj.div 7 R3)) (.bvar 1)) (appT R3 (.bvar 1)) =ₒ
        appT (appT s.lift.lift.lift k.lift.lift.lift) (appT R3 k.lift.lift.lift)) :=
      appT_congr (by otype) (by otype) (by otype) (by otype)
        (appT_congr (by otype) (by otype) hk'T (by otype) hR_snd' hk_eq)
        (appT_congr (by otype) (by otype) hk'T (by otype) (Thm.refl (by otype)) hk_eq)
    exact (EvalT.congr (by otype) (by otype) (by otype) (by otype) he_eq (Thm.refl (by otype)) hp2).cast
      (by dsimp only [R3]; simp only [VExpr.lift, obj_simp])

end

end Incomplete.EvalLaws
