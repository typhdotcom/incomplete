import Incomplete.Int.CtxPR

/-!
# Structural metatheory of bounded certificates (`BDeriv.ind`, weakening, closed lifting, substitution)

All proofs run inside any `ObjEnv env` (in particular `bounded natEnv`):
- `BDeriv.ind`: reusable 13-rule induction principle over bounded certificates `BDeriv T g e1 e2 A`
  (unpacks `certStep`/`leafStep` across tags `0..12`, rules out `13..15` via `leafT`, and hands
  each branch both the `BDeriv` premises and the induction hypotheses);
- `constDFC_elim`, `extraC_elim`: finite entry eliminators for tag 4 (`constDF`) and tag 12 (`extra`);
- `recontext_const`, `recontext_extra`: context-change and `liftT`/`instT`-invariance for closed
  constant and rule tables (`natT`, `clT`), plus `BDeriv.of_extra_cl_to_nat`;
- `BDeriv.weak1`, `BDeriv.weak0`, `BDeriv.of_closed` (lifts any external `BDefEq natEnv [] e1 e2 A`
  via `Cert.check_bcomplete`);
- `BDeriv.inst1`, `BDeriv.inst0` (object-level substitution admissibility).
-/

namespace Incomplete.CertStruct
open Lean4Lean
open VExpr Typing Obj PR CertRules ExprPR ExprComm CtxPR

section
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 600000

/-! ### Basic projection, judgment, and certificate helpers -/

theorem judgT_inj {g1 a1 b1 c1 g2 a2 b2 c2 : VExpr}
    (hg1 : Tm env Γ g1) (ha1 : Tm env Γ a1) (hb1 : Tm env Γ b1) (hc1 : Tm env Γ c1)
    (hg2 : Tm env Γ g2) (ha2 : Tm env Γ a2) (hb2 : Tm env Γ b2) (hc2 : Tm env Γ c2)
    (h : Thm env Γ (judgT g1 a1 b1 c1 =ₒ judgT g2 a2 b2 c2)) :
    Thm env Γ (g1 =ₒ g2) ∧ Thm env Γ (a1 =ₒ a2) ∧ Thm env Γ (b1 =ₒ b2) ∧ Thm env Γ (c1 =ₒ c2) := by
  have t1 := tuple4 hg1 ha1 hb1 hc1 (x := judgT g1 a1 b1 c1) rfl
  have t2 := tuple4 hg2 ha2 hb2 hc2 (x := judgT g2 a2 b2 c2) rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · orw_ [← t1.1, ← t2.1, h]
  · orw_ [← t1.2.1, ← t2.2.1, h]
  · orw_ [← t1.2.2.1, ← t2.2.2.1, h]
  · orw_ [← t1.2.2.2, ← t2.2.2.2, h]

@[obj_simp] theorem certT_liftN {T : Tables} {R : Nat → Bool} {c : VExpr} {n k : Nat} :
    (certT T R c).liftN n k = certT T R (c.liftN n k) := by simp only [obj_simp]

@[obj_simp] theorem leafT_liftN {c : VExpr} {n k : Nat} :
    (leafT c).liftN n k = leafT (c.liftN n k) := by simp only [obj_simp]

@[obj_simp] theorem jT_liftN {c : VExpr} {n k : Nat} :
    (jT c).liftN n k = jT (c.liftN n k) := by simp only [obj_simp]

@[obj_simp] theorem tagT_liftN {m t : Nat} {x : VExpr} {n k : Nat} :
    (tagT m t x).liftN n k = tagT m t (x.liftN n k) := by simp only [tagT, obj_simp]

@[obj_simp] theorem tagT_inst {m t : Nat} {x a : VExpr} {k : Nat} :
    (tagT m t x).inst a k = tagT m t (x.inst a k) := by simp only [tagT, obj_simp]

@[obj_simp] theorem judgT_liftN {g e1 e2 A : VExpr} {n k : Nat} :
    (judgT g e1 e2 A).liftN n k = judgT (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (A.liftN n k) := by
  simp only [judgT, obj_simp]

@[obj_simp] theorem judgT_inst {g e1 e2 A a : VExpr} {k : Nat} :
    (judgT g e1 e2 A).inst a k = judgT (g.inst a k) (e1.inst a k) (e2.inst a k) (A.inst a k) := by
  simp only [judgT, obj_simp]

theorem tag7_0_eq {p : VExpr} (hp : Tm env Γ p) :
    Thm env Γ (tagT 7 0 p =ₒ mul (lit 7) p) := by
  simp only [tagT, lit_zero]; exact add_zero (by otype)

theorem liftT_tag0_lt {n p k : VExpr} (hn : Tm env Γ n) (hp : Tm env Γ p) (hk : Tm env Γ k)
    (h : Thm env Γ (p <ₒ k)) : Thm env Γ (liftT n (tagT 7 0 p) k =ₒ tagT 7 0 p) := by
  simp only [tagT, lit_zero]
  orw_ [add_zero (mulTy (litTy 7) hp), liftT_bvar_lt hn hp hk h]

theorem liftT_tag0_ge {n p k : VExpr} (hn : Tm env Γ n) (hp : Tm env Γ p) (hk : Tm env Γ k)
    (h : Thm env Γ (k ≤ₒ p)) : Thm env Γ (liftT n (tagT 7 0 p) k =ₒ tagT 7 0 (add n p)) := by
  simp only [tagT, lit_zero]
  orw_ [add_zero (mulTy (litTy 7) hp), add_zero (mulTy (litTy 7) (addTy hn hp)), liftT_bvar_ge hn hp hk h]

theorem instT_tag0_lt {p a k : VExpr} (hp : Tm env Γ p) (ha : Tm env Γ a) (hk : Tm env Γ k)
    (h : Thm env Γ (p <ₒ k)) : Thm env Γ (instT (tagT 7 0 p) a k =ₒ tagT 7 0 p) := by
  simp only [tagT, lit_zero]
  orw_ [add_zero (mulTy (litTy 7) hp), instT_bvar_lt hp ha hk h]

theorem instT_tag0_eq {a k : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (tagT 7 0 k) a k =ₒ liftT k a zero) := by
  simp only [tagT, lit_zero]
  orw_ [add_zero (mulTy (litTy 7) hk), instT_bvar_eq ha hk]

theorem instT_tag0_gt {p a k : VExpr} (hp : Tm env Γ p) (ha : Tm env Γ a) (hk : Tm env Γ k)
    (h : Thm env Γ (k <ₒ p)) : Thm env Γ (instT (tagT 7 0 p) a k =ₒ tagT 7 0 (sub p (lit 1))) := by
  simp only [tagT, lit_zero]
  orw_ [add_zero (mulTy (litTy 7) hp), add_zero (mulTy (litTy 7) (by otype : Tm env Γ (sub p (lit 1)))), instT_bvar_gt hp ha hk h]

theorem tagT_decomp {c : VExpr} (hc : Tm env Γ c) :
    Thm env Γ (c =ₒ add (mul (lit 16) (div 16 c)) (mod 16 c)) :=
  Thm.conjE1 (by otype) (by otype) (div_mod_spec (k := 16) (by decide) hc)

theorem ev_certStep_tagT {T : Tables} {R : Nat → Bool} {t : Nat} (ht : t < 16) {x h : VExpr}
    (hx : Tm env Γ x) (hh : Tm env Γ h) :
    Thm env Γ (ev (certStep T R) [tagT 16 t x, h] =ₒ
      ev (if R t then ruleC T t else num 1) [tagT 16 t x, h]) :=
  ev_certStep_tag ht hx hh

theorem ev_leafStep_tagT {t : Nat} (ht : t < 16) {x h : VExpr}
    (hx : Tm env Γ x) (hh : Tm env Γ h) :
    Thm env Γ (ev leafStep [tagT 16 t x, h] =ₒ ev (leafRule t) [tagT 16 t x, h]) :=
  ev_leafStep_tag ht hx hh

theorem ev_xC_eq {t : Nat} (ht : t < 16) {x H : VExpr} (hx : Tm env Γ x) (hH : Tm env Γ H) :
    Thm env Γ (ev xC [tagT 16 t x, H] =ₒ x) := by
  have hl : Tms env Γ [tagT 16 t x, H] := by otype
  simp only [xC]; orw_ [ev_divC hl, ← div_eq]
  exact div_tag (by decide) hx (litTy t) (lit_lt ht)

theorem ev_fldC_xC {t : Nat} (ht : t < 16) (i : Nat) {x H : VExpr} (hx : Tm env Γ x) (hH : Tm env Γ H) :
    Thm env Γ (ev (fldC i xC) [tagT 16 t x, H] =ₒ fldT i x) := by
  have hl : Tms env Γ [tagT 16 t x, H] := by otype
  orw_ [ev_fldC hl, ev_xC_eq ht hx hH]

theorem ev_restC_xC {t : Nat} (ht : t < 16) (i : Nat) {x H : VExpr} (hx : Tm env Γ x) (hH : Tm env Γ H) :
    Thm env Γ (ev (restC i xC) [tagT 16 t x, H] =ₒ restT i x) := by
  have hl : Tms env Γ [tagT 16 t x, H] := by otype
  orw_ [ev_restC hl, ev_xC_eq ht hx hH]

theorem ev_jC_eq {t : Nat} (ht : t < 16) {x H : VExpr} (hx : Tm env Γ x) (hH : Tm env Γ H) :
    Thm env Γ (ev jC [tagT 16 t x, H] =ₒ fldT 0 x) :=
  ev_fldC_xC ht 0 hx hH

theorem jT_eq_fld0_div {c : VExpr} (hc : Tm env Γ c) :
    Thm env Γ (jT c =ₒ fldT 0 (div 16 c)) := Thm.refl (by otype)

theorem fldT_succ_pair (i : Nat) {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Thm env Γ (fldT (i + 1) (pair a b) =ₒ fldT i b) := by
  simp only [fldT, restT]; orw_ [snd_pair ha hb]

theorem restT_succ_pair (i : Nat) {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Thm env Γ (restT (i + 1) (pair a b) =ₒ restT i b) := by
  simp only [restT]; orw_ [snd_pair ha hb]

theorem ev_nz_zero {p : PR} {l : List VExpr} (hl : Tms env Γ l)
    (h : Thm env Γ (ev (nz p) l =ₒ zero)) : Thm env Γ (ev p l =ₒ zero) := by
  simp only [nz] at h
  exact (andz_zero hl h).1

theorem ev_childJC_eq {p : PR} {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev (childJC p) l =ₒ jT (ev p l)) := by
  simp only [childJC, jT]
  orw_ [ev_fldC hl, ev_divC hl, ← div_eq]

theorem ev_liftP_eq {n e k : PR} {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev (liftP n e k) l =ₒ liftT (ev n l) (ev e l) (ev k l)) := by
  simp only [liftP]; orw_ [ev_comp3 rfl hl]
  rw [ev_take3 bnd_liftC]; exact Thm.refl (by otype)

theorem ev_instP_eq {e a k : PR} {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev (instP e a k) l =ₒ instT (ev e l) (ev a l) (ev k l)) := by
  simp only [instP]; orw_ [ev_comp3 rfl hl]
  rw [ev_take3 bnd_instC]; exact Thm.refl (by otype)

theorem ev_lookP_eq {g i : PR} {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev (comp2 lookC g i) l =ₒ lookT (ev g l) (ev i l)) := by
  orw_ [ev_comp2 rfl hl]
  rw [ev_take2 (bnd_lookC_le (Nat.le_refl 2))]; exact Thm.refl (by otype)

/-! ### Reusable 13-rule induction principle `BDeriv.ind` -/

/-- Congruence helper for a parametric object formula `P : VExpr → VExpr → VExpr → VExpr → VExpr`. -/
theorem pred4_congr (P : VExpr → VExpr → VExpr → VExpr → VExpr)
    (hPty : ∀ {Δ g e1 e2 A}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      env.HasType Δ (P g e1 e2 A) (.sort .zero))
    (hPlift : ∀ g e1 e2 A n k, (P g e1 e2 A).liftN n k =
      P (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (A.liftN n k))
    (hPinst : ∀ g e1 e2 A x k, (P g e1 e2 A).inst x k =
      P (g.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k))
    {Δ : List VExpr} {g g' e1 e1' e2 e2' A A' : VExpr}
    (hg : Tm env Δ g) (hg' : Tm env Δ g')
    (he1 : Tm env Δ e1) (he1' : Tm env Δ e1')
    (he2 : Tm env Δ e2) (he2' : Tm env Δ e2')
    (hA : Tm env Δ A) (hA' : Tm env Δ A')
    (eg : Thm env Δ (g =ₒ g')) (ee1 : Thm env Δ (e1 =ₒ e1'))
    (ee2 : Thm env Δ (e2 =ₒ e2')) (eA : Thm env Δ (A =ₒ A'))
    (hp : Thm env Δ (P g e1 e2 A)) : Thm env Δ (P g' e1' e2' A') := by
  have step1 : Thm env Δ (P g' e1 e2 A) := by
    have hM : env.HasType (nat :: Δ) (P (.bvar 0) e1.lift e2.lift A.lift) (.sort .zero) :=
      hPty (by otype) (weakNat he1) (weakNat he2) (weakNat hA)
    have h1 := Thm.subst hM eg hg hg' (hp.cast (by simp only [hPinst, VExpr.inst, instVar, inst_lift, ite_true, ite_false, Nat.lt_irrefl, VExpr.liftN_zero]))
    exact h1.cast (by simp only [hPinst, VExpr.inst, instVar, inst_lift, ite_true, ite_false, Nat.lt_irrefl, VExpr.liftN_zero])
  have step2 : Thm env Δ (P g' e1' e2 A) := by
    have hM : env.HasType (nat :: Δ) (P g'.lift (.bvar 0) e2.lift A.lift) (.sort .zero) :=
      hPty (weakNat hg') (by otype) (weakNat he2) (weakNat hA)
    have h1 := Thm.subst hM ee1 he1 he1' (step1.cast (by simp only [hPinst, VExpr.inst, instVar, inst_lift, ite_true, ite_false, Nat.lt_irrefl, VExpr.liftN_zero]))
    exact h1.cast (by simp only [hPinst, VExpr.inst, instVar, inst_lift, ite_true, ite_false, Nat.lt_irrefl, VExpr.liftN_zero])
  have step3 : Thm env Δ (P g' e1' e2' A) := by
    have hM : env.HasType (nat :: Δ) (P g'.lift e1'.lift (.bvar 0) A.lift) (.sort .zero) :=
      hPty (weakNat hg') (weakNat he1') (by otype) (weakNat hA)
    have h1 := Thm.subst hM ee2 he2 he2' (step2.cast (by simp only [hPinst, VExpr.inst, instVar, inst_lift, ite_true, ite_false, Nat.lt_irrefl, VExpr.liftN_zero]))
    exact h1.cast (by simp only [hPinst, VExpr.inst, instVar, inst_lift, ite_true, ite_false, Nat.lt_irrefl, VExpr.liftN_zero])
  have hM : env.HasType (nat :: Δ) (P g'.lift e1'.lift e2'.lift (.bvar 0)) (.sort .zero) :=
    hPty (weakNat hg') (weakNat he1') (weakNat he2') (by otype)
  have h1 := Thm.subst hM eA hA hA' (step3.cast (by simp only [hPinst, VExpr.inst, instVar, inst_lift, ite_true, ite_false, Nat.lt_irrefl, VExpr.liftN_zero]))
  exact h1.cast (by simp only [hPinst, VExpr.inst, instVar, inst_lift, ite_true, ite_false, Nat.lt_irrefl, VExpr.liftN_zero])

private theorem bderiv_ind_getChild {T : Tables} (P : VExpr → VExpr → VExpr → VExpr → VExpr)
    {Δ : List VExpr} {t : Nat} (htpos : 0 < t) {c x : VExpr}
    (hcT : Tm env Δ c) (hxT : Tm env Δ x) (hc_eq : Thm env Δ (c =ₒ tagT 16 t x))
    (useIH : ∀ {ch g' e1' e2' A' : VExpr}, Tm env Δ ch → Tm env Δ g' → Tm env Δ e1' →
      Tm env Δ e2' → Tm env Δ A' →
      Thm env Δ (ch <ₒ c) →
      Thm env Δ (certT T (fun _ => true) ch =ₒ zero) →
      Thm env Δ (leafT ch =ₒ zero) →
      Thm env Δ (jT ch =ₒ judgT g' e1' e2' A') →
      Thm env Δ (BDeriv T g' e1' e2' A') ∧ Thm env Δ (P g' e1' e2' A'))
    {p : PR} {ch g' e1' e2' A' : VExpr}
    (hch : Tm env Δ ch) (hg' : Tm env Δ g') (he1' : Tm env Δ e1') (he2' : Tm env Δ e2') (hA' : Tm env Δ A')
    (hpc : Thm env Δ (ev p [tagT 16 t x, hist (certStep T (fun _ => true)) (tagT 16 t x)] =ₒ ch))
    (hpl : Thm env Δ (ev p [tagT 16 t x, hist leafStep (tagT 16 t x)] =ₒ ch))
    (hle : Thm env Δ (ch ≤ₒ x))
    (hhc : Thm env Δ (ev (histAt p) [tagT 16 t x, hist (certStep T (fun _ => true)) (tagT 16 t x)] =ₒ zero))
    (hhl : Thm env Δ (ev (histAt p) [tagT 16 t x, hist leafStep (tagT 16 t x)] =ₒ zero))
    (hcj : Thm env Δ (ev (childJC p) [tagT 16 t x, hist (certStep T (fun _ => true)) (tagT 16 t x)] =ₒ judgT g' e1' e2' A')) :
    Thm env Δ (BDeriv T g' e1' e2' A') ∧ Thm env Δ (P g' e1' e2' A') := by
  have hcc : Thm env Δ (certT T (fun _ => true) ch =ₒ zero) := by
    have h := histAt_cert_field htpos hxT hch hpc hle
    orw_ [← h, hhc]
  have hll : Thm env Δ (leafT ch =ₒ zero) := by
    have h := histAt_leaf_field htpos hxT hch hpl hle
    orw_ [← h, hhl]
  have hjj : Thm env Δ (jT ch =ₒ judgT g' e1' e2' A') := by
    have hl : Tms env Δ [tagT 16 t x, hist (certStep T (fun _ => true)) (tagT 16 t x)] := by otype
    orw_ [ev_childJC_eq hl, hpc] at hcj; exact hcj
  obtain ⟨t', rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  have hlt : Thm env Δ (ch <ₒ c) := by
    orw_ [hc_eq]
    exact lt_of_le_of_lt hch hxT (by otype) hle (lt_tag (by decide) hxT (litTy t'))
  exact useIH hch hg' he1' he2' hA' hlt hcc hll hjj

private theorem bderiv_ind_sortDF {T : Tables} (P : VExpr → VExpr → VExpr → VExpr → VExpr)
    (hPty : ∀ {Δ g e1 e2 A}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      env.HasType Δ (P g e1 e2 A) (.sort .zero))
    (hPlift : ∀ g e1 e2 A n k, (P g e1 e2 A).liftN n k =
      P (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (A.liftN n k))
    (hPinst : ∀ g e1 e2 A x k, (P g e1 e2 A).inst x k =
      P (g.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k))
    (hsort : ∀ {Δ g l1 l2}, Tm env Δ g → Tm env Δ l1 → Tm env Δ l2 →
      Thm env Δ (levT l1 =ₒ lit 1) → Thm env Δ (levT l2 =ₒ lit 1) →
      Thm env Δ (P g (tagT 7 1 l1) (tagT 7 1 l2) (tagT 7 1 (tagT 4 1 l1))))
    {Δ : List VExpr} {x g e1 e2 A : VExpr}
    (hxT : Tm env Δ x) (hgT : Tm env Δ g) (he1T : Tm env Δ e1) (he2T : Tm env Δ e2) (hAT : Tm env Δ A)
    (hcert_tag : Thm env Δ (ev (ruleC T 3) [tagT 16 3 x, hist (certStep T (fun _ => true)) (tagT 16 3 x)] =ₒ zero))
    (hleaf_tag : Thm env Δ (ev (leafRule 3) [tagT 16 3 x, hist leafStep (tagT 16 3 x)] =ₒ zero))
    (hJC : Thm env Δ (ev jC [tagT 16 3 x, hist (certStep T (fun _ => true)) (tagT 16 3 x)] =ₒ judgT g e1 e2 A))
    (hJ0 : Thm env Δ (ev (fldC 0 jC) [tagT 16 3 x, hist (certStep T (fun _ => true)) (tagT 16 3 x)] =ₒ g)) :
    Thm env Δ (P g e1 e2 A) := by
  have hlC : Tms env Δ [tagT 16 3 x, hist (certStep T (fun _ => true)) (tagT 16 3 x)] := by otype
  have hlL : Tms env Δ [tagT 16 3 x, hist leafStep (tagT 16 3 x)] := by otype
  have hF : ∀ i, Thm env Δ (ev (fldC i xC) [tagT 16 3 x, hist (certStep T (fun _ => true)) (tagT 16 3 x)] =ₒ fldT i x) :=
    fun i => ev_fldC_xC (by decide) i hxT (by otype)
  have hFL : ∀ i, Thm env Δ (ev (fldC i xC) [tagT 16 3 x, hist leafStep (tagT 16 3 x)] =ₒ fldT i x) :=
    fun i => ev_fldC_xC (by decide) i hxT (by otype)
  have hR : ∀ i, Thm env Δ (ev (restC i xC) [tagT 16 3 x, hist (certStep T (fun _ => true)) (tagT 16 3 x)] =ₒ restT i x) :=
    fun i => ev_restC_xC (by decide) i hxT (by otype)
  simp only [ruleC, sortDFC] at hcert_tag; simp only [leafRule] at hleaf_tag
  obtain ⟨h1, h234⟩ := andz_zero hlC hcert_tag
  obtain ⟨_, h34⟩ := andz_zero hlC h234
  obtain ⟨_, h4⟩ := andz_zero hlC h34
  have hj_eq := eqz_zero hlC h1
  orw_ [hJC, ev_judgC hlC, hJ0, ev_tagC hlC, ev_tagC hlC, ev_tagC hlC, ev_tagC hlC, hF 1, hR 2] at hj_eq
  obtain ⟨_, he1_eq, he2_eq, hA_eq⟩ := judgT_inj hgT he1T he2T hAT hgT (by otype) (by otype) (by otype) hj_eq
  have hlev_eq := eqz_zero hlC h4
  orw_ [ev_levAt hlC, ev_levAt hlC, hF 1, hR 2] at hlev_eq
  have hlev1 := eqz_zero hlL (ev_nz_zero hlL hleaf_tag)
  orw_ [ev_levAt hlL, hFL 1] at hlev1
  have hlev2 : Thm env Δ (levT (restT 2 x) =ₒ lit 1) := by orw_ [← hlev_eq, hlev1]
  have hp := hsort hgT (by otype : Tm env Δ (fldT 1 x)) (by otype : Tm env Δ (restT 2 x)) hlev1 hlev2
  exact pred4_congr P hPty hPlift hPinst hgT hgT (by otype) he1T (by otype) he2T (by otype) hAT
    (Thm.refl hgT) (Thm.symm he1T (by otype) he1_eq) (Thm.symm he2T (by otype) he2_eq) (Thm.symm hAT (by otype) hA_eq) hp

private theorem bderiv_ind_appDF {T : Tables} (P : VExpr → VExpr → VExpr → VExpr → VExpr)
    (hPty : ∀ {Δ g e1 e2 A}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      env.HasType Δ (P g e1 e2 A) (.sort .zero))
    (hPlift : ∀ g e1 e2 A n k, (P g e1 e2 A).liftN n k =
      P (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (A.liftN n k))
    (hPinst : ∀ g e1 e2 A x k, (P g e1 e2 A).inst x k =
      P (g.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k))
    (happ : ∀ {Δ g D B f1 f2 a1 a2}, Tm env Δ g → Tm env Δ D → Tm env Δ B →
      Tm env Δ f1 → Tm env Δ f2 → Tm env Δ a1 → Tm env Δ a2 →
      Thm env Δ (BDeriv T g f1 f2 (tagT 7 5 (pair D B))) →
      Thm env Δ (BDeriv T g a1 a2 D) →
      Thm env Δ (P g f1 f2 (tagT 7 5 (pair D B))) →
      Thm env Δ (P g a1 a2 D) →
      Thm env Δ (P g (tagT 7 3 (pair f1 a1)) (tagT 7 3 (pair f2 a2)) (instT B a1 zero)))
    {Δ : List VExpr} {c x g e1 e2 A : VExpr}
    (hcT : Tm env Δ c) (hxT : Tm env Δ x) (hgT : Tm env Δ g) (he1T : Tm env Δ e1) (he2T : Tm env Δ e2) (hAT : Tm env Δ A)
    (hc_eq : Thm env Δ (c =ₒ tagT 16 5 x))
    (hcert_tag : Thm env Δ (ev (ruleC T 5) [tagT 16 5 x, hist (certStep T (fun _ => true)) (tagT 16 5 x)] =ₒ zero))
    (hleaf_tag : Thm env Δ (ev (leafRule 5) [tagT 16 5 x, hist leafStep (tagT 16 5 x)] =ₒ zero))
    (hJC : Thm env Δ (ev jC [tagT 16 5 x, hist (certStep T (fun _ => true)) (tagT 16 5 x)] =ₒ judgT g e1 e2 A))
    (hJ0 : Thm env Δ (ev (fldC 0 jC) [tagT 16 5 x, hist (certStep T (fun _ => true)) (tagT 16 5 x)] =ₒ g))
    (useIH : ∀ {ch g' e1' e2' A' : VExpr}, Tm env Δ ch → Tm env Δ g' → Tm env Δ e1' →
      Tm env Δ e2' → Tm env Δ A' → Thm env Δ (ch <ₒ c) →
      Thm env Δ (certT T (fun _ => true) ch =ₒ zero) → Thm env Δ (leafT ch =ₒ zero) →
      Thm env Δ (jT ch =ₒ judgT g' e1' e2' A') →
      Thm env Δ (BDeriv T g' e1' e2' A') ∧ Thm env Δ (P g' e1' e2' A')) :
    Thm env Δ (P g e1 e2 A) := by
  have hlC : Tms env Δ [tagT 16 5 x, hist (certStep T (fun _ => true)) (tagT 16 5 x)] := by otype
  have hlL : Tms env Δ [tagT 16 5 x, hist leafStep (tagT 16 5 x)] := by otype
  have hF : ∀ i, Thm env Δ (ev (fldC i xC) [tagT 16 5 x, hist (certStep T (fun _ => true)) (tagT 16 5 x)] =ₒ fldT i x) :=
    fun i => ev_fldC_xC (by decide) i hxT (by otype)
  have hFL : ∀ i, Thm env Δ (ev (fldC i xC) [tagT 16 5 x, hist leafStep (tagT 16 5 x)] =ₒ fldT i x) :=
    fun i => ev_fldC_xC (by decide) i hxT (by otype)
  have hR : ∀ i, Thm env Δ (ev (restC i xC) [tagT 16 5 x, hist (certStep T (fun _ => true)) (tagT 16 5 x)] =ₒ restT i x) :=
    fun i => ev_restC_xC (by decide) i hxT (by otype)
  have hRL : ∀ i, Thm env Δ (ev (restC i xC) [tagT 16 5 x, hist leafStep (tagT 16 5 x)] =ₒ restT i x) :=
    fun i => ev_restC_xC (by decide) i hxT (by otype)
  simp only [ruleC, appDFC] at hcert_tag; simp only [leafRule] at hleaf_tag
  obtain ⟨h1, h234⟩ := andz_zero hlC hcert_tag
  obtain ⟨h2, h34⟩ := andz_zero hlC h234
  obtain ⟨h3, h45⟩ := andz_zero hlC h34
  obtain ⟨h4, h5⟩ := andz_zero hlC h45
  obtain ⟨hl1, hl2⟩ := andz_zero hlL hleaf_tag
  have hj_eq := eqz_zero hlC h1
  orw_ [hJC, ev_judgC hlC, hJ0, ev_tagC hlC, ev_tagC hlC, ev_cpair hlC, ev_cpair hlC,
    ev_instP_eq hlC, hF 2, hF 3, hF 4, hF 5, hF 6] at hj_eq
  obtain ⟨_, he1_eq, he2_eq, hA_eq⟩ := judgT_inj hgT he1T he2T hAT hgT (by otype) (by otype) (by otype) hj_eq
  have hcj1 := eqz_zero hlC h2
  orw_ [ev_judgC hlC, hJ0, ev_tagC hlC, ev_cpair hlC, hF 1, hF 2, hF 3, hF 4] at hcj1
  have hcj2 := eqz_zero hlC h3
  orw_ [ev_judgC hlC, hJ0, hF 1, hF 5, hF 6] at hcj2
  obtain ⟨hd1, hp1⟩ := bderiv_ind_getChild P (by decide) hcT hxT hc_eq useIH
    (by otype : Tm env Δ (fldT 7 x)) hgT (by otype) (by otype) (by otype)
    (hF 7) (hFL 7) (fldT_le 7 hxT) h4 hl1 hcj1
  obtain ⟨hd2, hp2⟩ := bderiv_ind_getChild P (by decide) hcT hxT hc_eq useIH
    (by otype : Tm env Δ (restT 8 x)) hgT (by otype) (by otype) (by otype)
    (hR 8) (hRL 8) (restT_le 8 hxT) h5 hl2 hcj2
  have hp := happ hgT (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hd1 hd2 hp1 hp2
  exact pred4_congr P hPty hPlift hPinst hgT hgT (by otype) he1T (by otype) he2T (by otype) hAT
    (Thm.refl hgT) (Thm.symm he1T (by otype) he1_eq) (Thm.symm he2T (by otype) he2_eq) (Thm.symm hAT (by otype) hA_eq) hp

private theorem bderiv_ind_lamDF {T : Tables} (P : VExpr → VExpr → VExpr → VExpr → VExpr)
    (hPty : ∀ {Δ g e1 e2 A}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      env.HasType Δ (P g e1 e2 A) (.sort .zero))
    (hPlift : ∀ g e1 e2 A n k, (P g e1 e2 A).liftN n k =
      P (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (A.liftN n k))
    (hPinst : ∀ g e1 e2 A x k, (P g e1 e2 A).inst x k =
      P (g.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k))
    (hlam : ∀ {Δ g u D1 D2 b1 b2 B}, Tm env Δ g → Tm env Δ u →
      Tm env Δ D1 → Tm env Δ D2 → Tm env Δ b1 → Tm env Δ b2 → Tm env Δ B →
      Thm env Δ (BDeriv T g D1 D2 (tagT 7 1 u)) →
      Thm env Δ (BDeriv T (S (pair D1 g)) b1 b2 B) →
      Thm env Δ (P g D1 D2 (tagT 7 1 u)) →
      Thm env Δ (P (S (pair D1 g)) b1 b2 B) →
      Thm env Δ (P g (tagT 7 4 (pair D1 b1)) (tagT 7 4 (pair D2 b2)) (tagT 7 5 (pair D1 B))))
    {Δ : List VExpr} {c x g e1 e2 A : VExpr}
    (hcT : Tm env Δ c) (hxT : Tm env Δ x) (hgT : Tm env Δ g) (he1T : Tm env Δ e1) (he2T : Tm env Δ e2) (hAT : Tm env Δ A)
    (hc_eq : Thm env Δ (c =ₒ tagT 16 6 x))
    (hcert_tag : Thm env Δ (ev (ruleC T 6) [tagT 16 6 x, hist (certStep T (fun _ => true)) (tagT 16 6 x)] =ₒ zero))
    (hleaf_tag : Thm env Δ (ev (leafRule 6) [tagT 16 6 x, hist leafStep (tagT 16 6 x)] =ₒ zero))
    (hJC : Thm env Δ (ev jC [tagT 16 6 x, hist (certStep T (fun _ => true)) (tagT 16 6 x)] =ₒ judgT g e1 e2 A))
    (hJ0 : Thm env Δ (ev (fldC 0 jC) [tagT 16 6 x, hist (certStep T (fun _ => true)) (tagT 16 6 x)] =ₒ g))
    (useIH : ∀ {ch g' e1' e2' A' : VExpr}, Tm env Δ ch → Tm env Δ g' → Tm env Δ e1' →
      Tm env Δ e2' → Tm env Δ A' → Thm env Δ (ch <ₒ c) →
      Thm env Δ (certT T (fun _ => true) ch =ₒ zero) → Thm env Δ (leafT ch =ₒ zero) →
      Thm env Δ (jT ch =ₒ judgT g' e1' e2' A') →
      Thm env Δ (BDeriv T g' e1' e2' A') ∧ Thm env Δ (P g' e1' e2' A')) :
    Thm env Δ (P g e1 e2 A) := by
  have hlC : Tms env Δ [tagT 16 6 x, hist (certStep T (fun _ => true)) (tagT 16 6 x)] := by otype
  have hlL : Tms env Δ [tagT 16 6 x, hist leafStep (tagT 16 6 x)] := by otype
  have hF : ∀ i, Thm env Δ (ev (fldC i xC) [tagT 16 6 x, hist (certStep T (fun _ => true)) (tagT 16 6 x)] =ₒ fldT i x) :=
    fun i => ev_fldC_xC (by decide) i hxT (by otype)
  have hFL : ∀ i, Thm env Δ (ev (fldC i xC) [tagT 16 6 x, hist leafStep (tagT 16 6 x)] =ₒ fldT i x) :=
    fun i => ev_fldC_xC (by decide) i hxT (by otype)
  have hR : ∀ i, Thm env Δ (ev (restC i xC) [tagT 16 6 x, hist (certStep T (fun _ => true)) (tagT 16 6 x)] =ₒ restT i x) :=
    fun i => ev_restC_xC (by decide) i hxT (by otype)
  have hRL : ∀ i, Thm env Δ (ev (restC i xC) [tagT 16 6 x, hist leafStep (tagT 16 6 x)] =ₒ restT i x) :=
    fun i => ev_restC_xC (by decide) i hxT (by otype)
  simp only [ruleC, lamDFC] at hcert_tag; simp only [leafRule] at hleaf_tag
  obtain ⟨h1, h234⟩ := andz_zero hlC hcert_tag
  obtain ⟨h2, h34⟩ := andz_zero hlC h234
  obtain ⟨h3, h45⟩ := andz_zero hlC h34
  obtain ⟨h4, h5⟩ := andz_zero hlC h45
  obtain ⟨hl1, hl2⟩ := andz_zero hlL hleaf_tag
  have hj_eq := eqz_zero hlC h1
  orw_ [hJC, ev_judgC hlC, hJ0, ev_tagC hlC, ev_tagC hlC, ev_tagC hlC, ev_cpair hlC, ev_cpair hlC, ev_cpair hlC,
    hF 2, hF 3, hF 4, hF 5, hF 6] at hj_eq
  obtain ⟨_, he1_eq, he2_eq, hA_eq⟩ := judgT_inj hgT he1T he2T hAT hgT (by otype) (by otype) (by otype) hj_eq
  have hcj1 := eqz_zero hlC h2
  orw_ [ev_judgC hlC, hJ0, ev_tagC hlC, hF 1, hF 2, hF 3] at hcj1
  have hcj2 := eqz_zero hlC h3
  orw_ [ev_judgC hlC, ev_cpair hlC, hJ0, hF 2, hF 4, hF 5, hF 6] at hcj2
  obtain ⟨hd1, hp1⟩ := bderiv_ind_getChild P (by decide) hcT hxT hc_eq useIH
    (by otype : Tm env Δ (fldT 7 x)) hgT (by otype) (by otype) (by otype)
    (hF 7) (hFL 7) (fldT_le 7 hxT) h4 hl1 hcj1
  obtain ⟨hd2, hp2⟩ := bderiv_ind_getChild P (by decide) hcT hxT hc_eq useIH
    (by otype : Tm env Δ (restT 8 x)) (by otype) (by otype) (by otype) (by otype)
    (hR 8) (hRL 8) (restT_le 8 hxT) h5 hl2 hcj2
  have hp := hlam hgT (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hd1 hd2 hp1 hp2
  exact pred4_congr P hPty hPlift hPinst hgT hgT (by otype) he1T (by otype) he2T (by otype) hAT
    (Thm.refl hgT) (Thm.symm he1T (by otype) he1_eq) (Thm.symm he2T (by otype) he2_eq) (Thm.symm hAT (by otype) hA_eq) hp

private theorem bderiv_ind_forallEDF {T : Tables} (P : VExpr → VExpr → VExpr → VExpr → VExpr)
    (hPty : ∀ {Δ g e1 e2 A}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      env.HasType Δ (P g e1 e2 A) (.sort .zero))
    (hPlift : ∀ g e1 e2 A n k, (P g e1 e2 A).liftN n k =
      P (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (A.liftN n k))
    (hPinst : ∀ g e1 e2 A x k, (P g e1 e2 A).inst x k =
      P (g.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k))
    (hforallE : ∀ {Δ g u v D1 D2 B1 B2}, Tm env Δ g → Tm env Δ u → Tm env Δ v →
      Tm env Δ D1 → Tm env Δ D2 → Tm env Δ B1 → Tm env Δ B2 →
      Thm env Δ (le1T u =ₒ zero) → Thm env Δ (le1T v =ₒ zero) →
      Thm env Δ (BDeriv T g D1 D2 (tagT 7 1 u)) →
      Thm env Δ (BDeriv T (S (pair D1 g)) B1 B2 (tagT 7 1 v)) →
      Thm env Δ (P g D1 D2 (tagT 7 1 u)) →
      Thm env Δ (P (S (pair D1 g)) B1 B2 (tagT 7 1 v)) →
      Thm env Δ (P g (tagT 7 5 (pair D1 B1)) (tagT 7 5 (pair D2 B2)) (tagT 7 1 (tagT 4 3 (pair u v)))))
    {Δ : List VExpr} {c x g e1 e2 A : VExpr}
    (hcT : Tm env Δ c) (hxT : Tm env Δ x) (hgT : Tm env Δ g) (he1T : Tm env Δ e1) (he2T : Tm env Δ e2) (hAT : Tm env Δ A)
    (hc_eq : Thm env Δ (c =ₒ tagT 16 7 x))
    (hcert_tag : Thm env Δ (ev (ruleC T 7) [tagT 16 7 x, hist (certStep T (fun _ => true)) (tagT 16 7 x)] =ₒ zero))
    (hleaf_tag : Thm env Δ (ev (leafRule 7) [tagT 16 7 x, hist leafStep (tagT 16 7 x)] =ₒ zero))
    (hJC : Thm env Δ (ev jC [tagT 16 7 x, hist (certStep T (fun _ => true)) (tagT 16 7 x)] =ₒ judgT g e1 e2 A))
    (hJ0 : Thm env Δ (ev (fldC 0 jC) [tagT 16 7 x, hist (certStep T (fun _ => true)) (tagT 16 7 x)] =ₒ g))
    (useIH : ∀ {ch g' e1' e2' A' : VExpr}, Tm env Δ ch → Tm env Δ g' → Tm env Δ e1' →
      Tm env Δ e2' → Tm env Δ A' → Thm env Δ (ch <ₒ c) →
      Thm env Δ (certT T (fun _ => true) ch =ₒ zero) → Thm env Δ (leafT ch =ₒ zero) →
      Thm env Δ (jT ch =ₒ judgT g' e1' e2' A') →
      Thm env Δ (BDeriv T g' e1' e2' A') ∧ Thm env Δ (P g' e1' e2' A')) :
    Thm env Δ (P g e1 e2 A) := by
  have hlC : Tms env Δ [tagT 16 7 x, hist (certStep T (fun _ => true)) (tagT 16 7 x)] := by otype
  have hlL : Tms env Δ [tagT 16 7 x, hist leafStep (tagT 16 7 x)] := by otype
  have hF : ∀ i, Thm env Δ (ev (fldC i xC) [tagT 16 7 x, hist (certStep T (fun _ => true)) (tagT 16 7 x)] =ₒ fldT i x) :=
    fun i => ev_fldC_xC (by decide) i hxT (by otype)
  have hFL : ∀ i, Thm env Δ (ev (fldC i xC) [tagT 16 7 x, hist leafStep (tagT 16 7 x)] =ₒ fldT i x) :=
    fun i => ev_fldC_xC (by decide) i hxT (by otype)
  have hR : ∀ i, Thm env Δ (ev (restC i xC) [tagT 16 7 x, hist (certStep T (fun _ => true)) (tagT 16 7 x)] =ₒ restT i x) :=
    fun i => ev_restC_xC (by decide) i hxT (by otype)
  have hRL : ∀ i, Thm env Δ (ev (restC i xC) [tagT 16 7 x, hist leafStep (tagT 16 7 x)] =ₒ restT i x) :=
    fun i => ev_restC_xC (by decide) i hxT (by otype)
  simp only [ruleC, forallEDFC] at hcert_tag; simp only [leafRule] at hleaf_tag
  obtain ⟨h1, h234⟩ := andz_zero hlC hcert_tag
  obtain ⟨h2, h34⟩ := andz_zero hlC h234
  obtain ⟨h3, h45⟩ := andz_zero hlC h34
  obtain ⟨h4, h5⟩ := andz_zero hlC h45
  obtain ⟨hlu, hlc⟩ := andz_zero hlL hleaf_tag
  obtain ⟨hu1, hv1⟩ := andz_zero hlL hlu
  obtain ⟨hl1, hl2⟩ := andz_zero hlL hlc
  orw_ [ev_le1C hlL, hFL 1] at hu1
  orw_ [ev_le1C hlL, hFL 2] at hv1
  have hj_eq := eqz_zero hlC h1
  orw_ [hJC, ev_judgC hlC, hJ0, ev_tagC hlC, ev_tagC hlC, ev_tagC hlC, ev_tagC hlC,
    ev_cpair hlC, ev_cpair hlC, ev_cpair hlC, hF 1, hF 2, hF 3, hF 4, hF 5, hF 6] at hj_eq
  obtain ⟨_, he1_eq, he2_eq, hA_eq⟩ := judgT_inj hgT he1T he2T hAT hgT (by otype) (by otype) (by otype) hj_eq
  have hcj1 := eqz_zero hlC h2
  orw_ [ev_judgC hlC, hJ0, ev_tagC hlC, hF 1, hF 3, hF 4] at hcj1
  have hcj2 := eqz_zero hlC h3
  orw_ [ev_judgC hlC, ev_cpair hlC, hJ0, ev_tagC hlC, hF 2, hF 3, hF 5, hF 6] at hcj2
  obtain ⟨hd1, hp1⟩ := bderiv_ind_getChild P (by decide) hcT hxT hc_eq useIH
    (by otype : Tm env Δ (fldT 7 x)) hgT (by otype) (by otype) (by otype)
    (hF 7) (hFL 7) (fldT_le 7 hxT) h4 hl1 hcj1
  obtain ⟨hd2, hp2⟩ := bderiv_ind_getChild P (by decide) hcT hxT hc_eq useIH
    (by otype : Tm env Δ (restT 8 x)) (by otype) (by otype) (by otype) (by otype)
    (hR 8) (hRL 8) (restT_le 8 hxT) h5 hl2 hcj2
  have hp := hforallE hgT (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hu1 hv1 hd1 hd2 hp1 hp2
  exact pred4_congr P hPty hPlift hPinst hgT hgT (by otype) he1T (by otype) he2T (by otype) hAT
    (Thm.refl hgT) (Thm.symm he1T (by otype) he1_eq) (Thm.symm he2T (by otype) he2_eq) (Thm.symm hAT (by otype) hA_eq) hp

private theorem bderiv_ind_defeqDF {T : Tables} (P : VExpr → VExpr → VExpr → VExpr → VExpr)
    (hPty : ∀ {Δ g e1 e2 A}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      env.HasType Δ (P g e1 e2 A) (.sort .zero))
    (hPlift : ∀ g e1 e2 A n k, (P g e1 e2 A).liftN n k =
      P (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (A.liftN n k))
    (hPinst : ∀ g e1 e2 A x k, (P g e1 e2 A).inst x k =
      P (g.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k))
    (hdefeq : ∀ {Δ g u A1 A2 e1 e2}, Tm env Δ g → Tm env Δ u →
      Tm env Δ A1 → Tm env Δ A2 → Tm env Δ e1 → Tm env Δ e2 →
      Thm env Δ (BDeriv T g A1 A2 (tagT 7 1 u)) →
      Thm env Δ (BDeriv T g e1 e2 A1) →
      Thm env Δ (P g A1 A2 (tagT 7 1 u)) →
      Thm env Δ (P g e1 e2 A1) →
      Thm env Δ (P g e1 e2 A2))
    {Δ : List VExpr} {c x g e1 e2 A : VExpr}
    (hcT : Tm env Δ c) (hxT : Tm env Δ x) (hgT : Tm env Δ g) (he1T : Tm env Δ e1) (he2T : Tm env Δ e2) (hAT : Tm env Δ A)
    (hc_eq : Thm env Δ (c =ₒ tagT 16 8 x))
    (hcert_tag : Thm env Δ (ev (ruleC T 8) [tagT 16 8 x, hist (certStep T (fun _ => true)) (tagT 16 8 x)] =ₒ zero))
    (hleaf_tag : Thm env Δ (ev (leafRule 8) [tagT 16 8 x, hist leafStep (tagT 16 8 x)] =ₒ zero))
    (hJ0 : Thm env Δ (ev (fldC 0 jC) [tagT 16 8 x, hist (certStep T (fun _ => true)) (tagT 16 8 x)] =ₒ g))
    (hJ1 : Thm env Δ (ev (fldC 1 jC) [tagT 16 8 x, hist (certStep T (fun _ => true)) (tagT 16 8 x)] =ₒ e1))
    (hJ2 : Thm env Δ (ev (fldC 2 jC) [tagT 16 8 x, hist (certStep T (fun _ => true)) (tagT 16 8 x)] =ₒ e2))
    (hJ3 : Thm env Δ (ev (restC 3 jC) [tagT 16 8 x, hist (certStep T (fun _ => true)) (tagT 16 8 x)] =ₒ A))
    (useIH : ∀ {ch g' e1' e2' A' : VExpr}, Tm env Δ ch → Tm env Δ g' → Tm env Δ e1' →
      Tm env Δ e2' → Tm env Δ A' → Thm env Δ (ch <ₒ c) →
      Thm env Δ (certT T (fun _ => true) ch =ₒ zero) → Thm env Δ (leafT ch =ₒ zero) →
      Thm env Δ (jT ch =ₒ judgT g' e1' e2' A') →
      Thm env Δ (BDeriv T g' e1' e2' A') ∧ Thm env Δ (P g' e1' e2' A')) :
    Thm env Δ (P g e1 e2 A) := by
  have hlC : Tms env Δ [tagT 16 8 x, hist (certStep T (fun _ => true)) (tagT 16 8 x)] := by otype
  have hlL : Tms env Δ [tagT 16 8 x, hist leafStep (tagT 16 8 x)] := by otype
  have hF : ∀ i, Thm env Δ (ev (fldC i xC) [tagT 16 8 x, hist (certStep T (fun _ => true)) (tagT 16 8 x)] =ₒ fldT i x) :=
    fun i => ev_fldC_xC (by decide) i hxT (by otype)
  have hFL : ∀ i, Thm env Δ (ev (fldC i xC) [tagT 16 8 x, hist leafStep (tagT 16 8 x)] =ₒ fldT i x) :=
    fun i => ev_fldC_xC (by decide) i hxT (by otype)
  have hR : ∀ i, Thm env Δ (ev (restC i xC) [tagT 16 8 x, hist (certStep T (fun _ => true)) (tagT 16 8 x)] =ₒ restT i x) :=
    fun i => ev_restC_xC (by decide) i hxT (by otype)
  have hRL : ∀ i, Thm env Δ (ev (restC i xC) [tagT 16 8 x, hist leafStep (tagT 16 8 x)] =ₒ restT i x) :=
    fun i => ev_restC_xC (by decide) i hxT (by otype)
  simp only [ruleC, defeqDFC] at hcert_tag; simp only [leafRule] at hleaf_tag
  obtain ⟨h1, h234⟩ := andz_zero hlC hcert_tag
  obtain ⟨h2, h34⟩ := andz_zero hlC h234
  obtain ⟨h3, h45⟩ := andz_zero hlC h34
  obtain ⟨h4, h5⟩ := andz_zero hlC h45
  obtain ⟨hl1, hl2⟩ := andz_zero hlL hleaf_tag
  have hA_eq := eqz_zero hlC h1; orw_ [hJ3, hF 3] at hA_eq
  have hcj1 := eqz_zero hlC h2
  orw_ [ev_judgC hlC, hJ0, ev_tagC hlC, hF 1, hF 2, hF 3] at hcj1
  have hcj2 := eqz_zero hlC h3
  orw_ [ev_judgC hlC, hJ0, hJ1, hJ2, hF 2] at hcj2
  obtain ⟨hd1, hp1⟩ := bderiv_ind_getChild P (by decide) hcT hxT hc_eq useIH
    (by otype : Tm env Δ (fldT 4 x)) hgT (by otype) (by otype) (by otype)
    (hF 4) (hFL 4) (fldT_le 4 hxT) h4 hl1 hcj1
  obtain ⟨hd2, hp2⟩ := bderiv_ind_getChild P (by decide) hcT hxT hc_eq useIH
    (by otype : Tm env Δ (restT 5 x)) hgT he1T he2T (by otype)
    (hR 5) (hRL 5) (restT_le 5 hxT) h5 hl2 hcj2
  have hp := hdefeq hgT (by otype) (by otype) (by otype) he1T he2T hd1 hd2 hp1 hp2
  exact pred4_congr P hPty hPlift hPinst hgT hgT he1T he1T he2T he2T (by otype) hAT
    (Thm.refl hgT) (Thm.refl he1T) (Thm.refl he2T) (Thm.symm hAT (by otype) hA_eq) hp

private theorem bderiv_ind_beta {T : Tables} (P : VExpr → VExpr → VExpr → VExpr → VExpr)
    (hPty : ∀ {Δ g e1 e2 A}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      env.HasType Δ (P g e1 e2 A) (.sort .zero))
    (hPlift : ∀ g e1 e2 A n k, (P g e1 e2 A).liftN n k =
      P (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (A.liftN n k))
    (hPinst : ∀ g e1 e2 A x k, (P g e1 e2 A).inst x k =
      P (g.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k))
    (hbeta : ∀ {Δ g D b B a}, Tm env Δ g → Tm env Δ D → Tm env Δ b → Tm env Δ B → Tm env Δ a →
      Thm env Δ (BDeriv T (S (pair D g)) b b B) →
      Thm env Δ (BDeriv T g a a D) →
      Thm env Δ (P (S (pair D g)) b b B) →
      Thm env Δ (P g a a D) →
      Thm env Δ (P g (tagT 7 3 (pair (tagT 7 4 (pair D b)) a)) (instT b a zero) (instT B a zero)))
    {Δ : List VExpr} {c x g e1 e2 A : VExpr}
    (hcT : Tm env Δ c) (hxT : Tm env Δ x) (hgT : Tm env Δ g) (he1T : Tm env Δ e1) (he2T : Tm env Δ e2) (hAT : Tm env Δ A)
    (hc_eq : Thm env Δ (c =ₒ tagT 16 9 x))
    (hcert_tag : Thm env Δ (ev (ruleC T 9) [tagT 16 9 x, hist (certStep T (fun _ => true)) (tagT 16 9 x)] =ₒ zero))
    (hleaf_tag : Thm env Δ (ev (leafRule 9) [tagT 16 9 x, hist leafStep (tagT 16 9 x)] =ₒ zero))
    (hJC : Thm env Δ (ev jC [tagT 16 9 x, hist (certStep T (fun _ => true)) (tagT 16 9 x)] =ₒ judgT g e1 e2 A))
    (hJ0 : Thm env Δ (ev (fldC 0 jC) [tagT 16 9 x, hist (certStep T (fun _ => true)) (tagT 16 9 x)] =ₒ g))
    (useIH : ∀ {ch g' e1' e2' A' : VExpr}, Tm env Δ ch → Tm env Δ g' → Tm env Δ e1' →
      Tm env Δ e2' → Tm env Δ A' → Thm env Δ (ch <ₒ c) →
      Thm env Δ (certT T (fun _ => true) ch =ₒ zero) → Thm env Δ (leafT ch =ₒ zero) →
      Thm env Δ (jT ch =ₒ judgT g' e1' e2' A') →
      Thm env Δ (BDeriv T g' e1' e2' A') ∧ Thm env Δ (P g' e1' e2' A')) :
    Thm env Δ (P g e1 e2 A) := by
  have hlC : Tms env Δ [tagT 16 9 x, hist (certStep T (fun _ => true)) (tagT 16 9 x)] := by otype
  have hlL : Tms env Δ [tagT 16 9 x, hist leafStep (tagT 16 9 x)] := by otype
  have hF : ∀ i, Thm env Δ (ev (fldC i xC) [tagT 16 9 x, hist (certStep T (fun _ => true)) (tagT 16 9 x)] =ₒ fldT i x) :=
    fun i => ev_fldC_xC (by decide) i hxT (by otype)
  have hFL : ∀ i, Thm env Δ (ev (fldC i xC) [tagT 16 9 x, hist leafStep (tagT 16 9 x)] =ₒ fldT i x) :=
    fun i => ev_fldC_xC (by decide) i hxT (by otype)
  have hR : ∀ i, Thm env Δ (ev (restC i xC) [tagT 16 9 x, hist (certStep T (fun _ => true)) (tagT 16 9 x)] =ₒ restT i x) :=
    fun i => ev_restC_xC (by decide) i hxT (by otype)
  have hRL : ∀ i, Thm env Δ (ev (restC i xC) [tagT 16 9 x, hist leafStep (tagT 16 9 x)] =ₒ restT i x) :=
    fun i => ev_restC_xC (by decide) i hxT (by otype)
  simp only [ruleC, betaC] at hcert_tag; simp only [leafRule] at hleaf_tag
  obtain ⟨h1, h234⟩ := andz_zero hlC hcert_tag
  obtain ⟨h2, h34⟩ := andz_zero hlC h234
  obtain ⟨h3, h45⟩ := andz_zero hlC h34
  obtain ⟨h4, h5⟩ := andz_zero hlC h45
  obtain ⟨hl1, hl2⟩ := andz_zero hlL hleaf_tag
  have hj_eq := eqz_zero hlC h1
  orw_ [hJC, ev_judgC hlC, hJ0, ev_tagC hlC, ev_cpair hlC, ev_tagC hlC, ev_cpair hlC,
    ev_instP_eq hlC, ev_instP_eq hlC, hF 1, hF 2, hF 3, hF 4] at hj_eq
  obtain ⟨_, he1_eq, he2_eq, hA_eq⟩ := judgT_inj hgT he1T he2T hAT hgT (by otype) (by otype) (by otype) hj_eq
  have hcj1 := eqz_zero hlC h2
  orw_ [ev_judgC hlC, ev_cpair hlC, hJ0, hF 1, hF 2, hF 3] at hcj1
  have hcj2 := eqz_zero hlC h3
  orw_ [ev_judgC hlC, hJ0, hF 1, hF 4] at hcj2
  obtain ⟨hd1, hp1⟩ := bderiv_ind_getChild P (by decide) hcT hxT hc_eq useIH
    (by otype : Tm env Δ (fldT 5 x)) (by otype) (by otype) (by otype) (by otype)
    (hF 5) (hFL 5) (fldT_le 5 hxT) h4 hl1 hcj1
  obtain ⟨hd2, hp2⟩ := bderiv_ind_getChild P (by decide) hcT hxT hc_eq useIH
    (by otype : Tm env Δ (restT 6 x)) hgT (by otype) (by otype) (by otype)
    (hR 6) (hRL 6) (restT_le 6 hxT) h5 hl2 hcj2
  have hp := hbeta hgT (by otype) (by otype) (by otype) (by otype) hd1 hd2 hp1 hp2
  exact pred4_congr P hPty hPlift hPinst hgT hgT (by otype) he1T (by otype) he2T (by otype) hAT
    (Thm.refl hgT) (Thm.symm he1T (by otype) he1_eq) (Thm.symm he2T (by otype) he2_eq) (Thm.symm hAT (by otype) hA_eq) hp

private theorem bderiv_ind_eta {T : Tables} (P : VExpr → VExpr → VExpr → VExpr → VExpr)
    (hPty : ∀ {Δ g e1 e2 A}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      env.HasType Δ (P g e1 e2 A) (.sort .zero))
    (hPlift : ∀ g e1 e2 A n k, (P g e1 e2 A).liftN n k =
      P (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (A.liftN n k))
    (hPinst : ∀ g e1 e2 A x k, (P g e1 e2 A).inst x k =
      P (g.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k))
    (heta : ∀ {Δ g e D B}, Tm env Δ g → Tm env Δ e → Tm env Δ D → Tm env Δ B →
      Thm env Δ (BDeriv T g e e (tagT 7 5 (pair D B))) →
      Thm env Δ (P g e e (tagT 7 5 (pair D B))) →
      Thm env Δ (P g (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))) e (tagT 7 5 (pair D B))))
    {Δ : List VExpr} {c x g e1 e2 A : VExpr}
    (hcT : Tm env Δ c) (hxT : Tm env Δ x) (hgT : Tm env Δ g) (he1T : Tm env Δ e1) (he2T : Tm env Δ e2) (hAT : Tm env Δ A)
    (hc_eq : Thm env Δ (c =ₒ tagT 16 10 x))
    (hcert_tag : Thm env Δ (ev (ruleC T 10) [tagT 16 10 x, hist (certStep T (fun _ => true)) (tagT 16 10 x)] =ₒ zero))
    (hleaf_tag : Thm env Δ (ev (leafRule 10) [tagT 16 10 x, hist leafStep (tagT 16 10 x)] =ₒ zero))
    (hJC : Thm env Δ (ev jC [tagT 16 10 x, hist (certStep T (fun _ => true)) (tagT 16 10 x)] =ₒ judgT g e1 e2 A))
    (hJ0 : Thm env Δ (ev (fldC 0 jC) [tagT 16 10 x, hist (certStep T (fun _ => true)) (tagT 16 10 x)] =ₒ g))
    (useIH : ∀ {ch g' e1' e2' A' : VExpr}, Tm env Δ ch → Tm env Δ g' → Tm env Δ e1' →
      Tm env Δ e2' → Tm env Δ A' → Thm env Δ (ch <ₒ c) →
      Thm env Δ (certT T (fun _ => true) ch =ₒ zero) → Thm env Δ (leafT ch =ₒ zero) →
      Thm env Δ (jT ch =ₒ judgT g' e1' e2' A') →
      Thm env Δ (BDeriv T g' e1' e2' A') ∧ Thm env Δ (P g' e1' e2' A')) :
    Thm env Δ (P g e1 e2 A) := by
  have hlC : Tms env Δ [tagT 16 10 x, hist (certStep T (fun _ => true)) (tagT 16 10 x)] := by otype
  have hF : ∀ i, Thm env Δ (ev (fldC i xC) [tagT 16 10 x, hist (certStep T (fun _ => true)) (tagT 16 10 x)] =ₒ fldT i x) :=
    fun i => ev_fldC_xC (by decide) i hxT (by otype)
  have hR : ∀ i, Thm env Δ (ev (restC i xC) [tagT 16 10 x, hist (certStep T (fun _ => true)) (tagT 16 10 x)] =ₒ restT i x) :=
    fun i => ev_restC_xC (by decide) i hxT (by otype)
  have hRL : ∀ i, Thm env Δ (ev (restC i xC) [tagT 16 10 x, hist leafStep (tagT 16 10 x)] =ₒ restT i x) :=
    fun i => ev_restC_xC (by decide) i hxT (by otype)
  simp only [ruleC, etaC] at hcert_tag; simp only [leafRule] at hleaf_tag
  obtain ⟨h1, h23⟩ := andz_zero hlC hcert_tag
  obtain ⟨h2, h3⟩ := andz_zero hlC h23
  have hj_eq := eqz_zero hlC h1
  orw_ [hJC, ev_judgC hlC, hJ0, ev_tagC hlC, ev_tagC hlC, ev_cpair hlC, ev_cpair hlC,
    ev_tagC hlC, ev_cpair hlC, ev_liftP_eq hlC, hF 1, hF 2, hF 3] at hj_eq
  obtain ⟨_, he1_eq, he2_eq, hA_eq⟩ := judgT_inj hgT he1T he2T hAT hgT (by otype) (by otype) (by otype) hj_eq
  have hcj1 := eqz_zero hlC h2
  orw_ [ev_judgC hlC, hJ0, ev_tagC hlC, ev_cpair hlC, hF 1, hF 2, hF 3] at hcj1
  obtain ⟨hd1, hp1⟩ := bderiv_ind_getChild P (by decide) hcT hxT hc_eq useIH
    (by otype : Tm env Δ (restT 4 x)) hgT (by otype) (by otype) (by otype)
    (hR 4) (hRL 4) (restT_le 4 hxT) h3 hleaf_tag hcj1
  have hp := heta hgT (by otype) (by otype) (by otype) hd1 hp1
  exact pred4_congr P hPty hPlift hPinst hgT hgT (by otype) he1T (by otype) he2T (by otype) hAT
    (Thm.refl hgT) (Thm.symm he1T (by otype) he1_eq) (Thm.symm he2T (by otype) he2_eq) (Thm.symm hAT (by otype) hA_eq) hp

private theorem bderiv_ind_proofIrrel {T : Tables} (P : VExpr → VExpr → VExpr → VExpr → VExpr)
    (hPty : ∀ {Δ g e1 e2 A}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      env.HasType Δ (P g e1 e2 A) (.sort .zero))
    (hPlift : ∀ g e1 e2 A n k, (P g e1 e2 A).liftN n k =
      P (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (A.liftN n k))
    (hPinst : ∀ g e1 e2 A x k, (P g e1 e2 A).inst x k =
      P (g.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k))
    (hproofIrrel : ∀ {Δ g p h1 h2}, Tm env Δ g → Tm env Δ p → Tm env Δ h1 → Tm env Δ h2 →
      Thm env Δ (BDeriv T g p p (lit 1)) →
      Thm env Δ (BDeriv T g h1 h1 p) →
      Thm env Δ (BDeriv T g h2 h2 p) →
      Thm env Δ (P g p p (lit 1)) →
      Thm env Δ (P g h1 h1 p) →
      Thm env Δ (P g h2 h2 p) →
      Thm env Δ (P g h1 h2 p))
    {Δ : List VExpr} {c x g e1 e2 A : VExpr}
    (hcT : Tm env Δ c) (hxT : Tm env Δ x) (hgT : Tm env Δ g) (he1T : Tm env Δ e1) (he2T : Tm env Δ e2) (hAT : Tm env Δ A)
    (hc_eq : Thm env Δ (c =ₒ tagT 16 11 x))
    (hcert_tag : Thm env Δ (ev (ruleC T 11) [tagT 16 11 x, hist (certStep T (fun _ => true)) (tagT 16 11 x)] =ₒ zero))
    (hleaf_tag : Thm env Δ (ev (leafRule 11) [tagT 16 11 x, hist leafStep (tagT 16 11 x)] =ₒ zero))
    (hJC : Thm env Δ (ev jC [tagT 16 11 x, hist (certStep T (fun _ => true)) (tagT 16 11 x)] =ₒ judgT g e1 e2 A))
    (hJ0 : Thm env Δ (ev (fldC 0 jC) [tagT 16 11 x, hist (certStep T (fun _ => true)) (tagT 16 11 x)] =ₒ g))
    (useIH : ∀ {ch g' e1' e2' A' : VExpr}, Tm env Δ ch → Tm env Δ g' → Tm env Δ e1' →
      Tm env Δ e2' → Tm env Δ A' → Thm env Δ (ch <ₒ c) →
      Thm env Δ (certT T (fun _ => true) ch =ₒ zero) → Thm env Δ (leafT ch =ₒ zero) →
      Thm env Δ (jT ch =ₒ judgT g' e1' e2' A') →
      Thm env Δ (BDeriv T g' e1' e2' A') ∧ Thm env Δ (P g' e1' e2' A')) :
    Thm env Δ (P g e1 e2 A) := by
  have hlC : Tms env Δ [tagT 16 11 x, hist (certStep T (fun _ => true)) (tagT 16 11 x)] := by otype
  have hlL : Tms env Δ [tagT 16 11 x, hist leafStep (tagT 16 11 x)] := by otype
  have hF : ∀ i, Thm env Δ (ev (fldC i xC) [tagT 16 11 x, hist (certStep T (fun _ => true)) (tagT 16 11 x)] =ₒ fldT i x) :=
    fun i => ev_fldC_xC (by decide) i hxT (by otype)
  have hFL : ∀ i, Thm env Δ (ev (fldC i xC) [tagT 16 11 x, hist leafStep (tagT 16 11 x)] =ₒ fldT i x) :=
    fun i => ev_fldC_xC (by decide) i hxT (by otype)
  have hR : ∀ i, Thm env Δ (ev (restC i xC) [tagT 16 11 x, hist (certStep T (fun _ => true)) (tagT 16 11 x)] =ₒ restT i x) :=
    fun i => ev_restC_xC (by decide) i hxT (by otype)
  have hRL : ∀ i, Thm env Δ (ev (restC i xC) [tagT 16 11 x, hist leafStep (tagT 16 11 x)] =ₒ restT i x) :=
    fun i => ev_restC_xC (by decide) i hxT (by otype)
  simp only [ruleC, proofIrrelC] at hcert_tag; simp only [leafRule] at hleaf_tag
  obtain ⟨h1, h234⟩ := andz_zero hlC hcert_tag
  obtain ⟨h2, h34⟩ := andz_zero hlC h234
  obtain ⟨h3, h45⟩ := andz_zero hlC h34
  obtain ⟨h4, h56⟩ := andz_zero hlC h45
  obtain ⟨h5, h67⟩ := andz_zero hlC h56
  obtain ⟨h6, h7⟩ := andz_zero hlC h67
  obtain ⟨hl12, hl3⟩ := andz_zero hlL hleaf_tag
  obtain ⟨hl1, hl2⟩ := andz_zero hlL hl12
  have hj_eq := eqz_zero hlC h1
  orw_ [hJC, ev_judgC hlC, hJ0, hF 1, hF 2, hF 3] at hj_eq
  obtain ⟨_, he1_eq, he2_eq, hA_eq⟩ := judgT_inj hgT he1T he2T hAT hgT (by otype) (by otype) (by otype) hj_eq
  have hcj1 := eqz_zero hlC h2; orw_ [ev_judgC hlC, hJ0, hF 1] at hcj1
  have hcj2 := eqz_zero hlC h3; orw_ [ev_judgC hlC, hJ0, hF 1, hF 2] at hcj2
  have hcj3 := eqz_zero hlC h4; orw_ [ev_judgC hlC, hJ0, hF 1, hF 3] at hcj3
  obtain ⟨hd1, hp1⟩ := bderiv_ind_getChild P (by decide) hcT hxT hc_eq useIH
    (by otype : Tm env Δ (fldT 4 x)) hgT (by otype) (by otype) (litTy 1)
    (hF 4) (hFL 4) (fldT_le 4 hxT) h5 hl1 hcj1
  obtain ⟨hd2, hp2⟩ := bderiv_ind_getChild P (by decide) hcT hxT hc_eq useIH
    (by otype : Tm env Δ (fldT 5 x)) hgT (by otype) (by otype) (by otype)
    (hF 5) (hFL 5) (fldT_le 5 hxT) h6 hl2 hcj2
  obtain ⟨hd3, hp3⟩ := bderiv_ind_getChild P (by decide) hcT hxT hc_eq useIH
    (by otype : Tm env Δ (restT 6 x)) hgT (by otype) (by otype) (by otype)
    (hR 6) (hRL 6) (restT_le 6 hxT) h7 hl3 hcj3
  have hp := hproofIrrel hgT (by otype) (by otype) (by otype) hd1 hd2 hd3 hp1 hp2 hp3
  exact pred4_congr P hPty hPlift hPinst hgT hgT (by otype) he1T (by otype) he2T (by otype) hAT
    (Thm.refl hgT) (Thm.symm he1T (by otype) he1_eq) (Thm.symm he2T (by otype) he2_eq) (Thm.symm hAT (by otype) hA_eq) hp

private theorem bderiv_ind_prep {T : Tables} {Δ : List VExpr} {t : Nat} (ht : t < 16)
    {c x g e1 e2 A : VExpr}
    (hcT : Tm env Δ c) (hxT : Tm env Δ x) (hgT : Tm env Δ g) (he1T : Tm env Δ e1) (he2T : Tm env Δ e2) (hAT : Tm env Δ A)
    (hx : div 16 c = x)
    (htag' : Thm env Δ (mod 16 c =ₒ lit t))
    (hcert' : Thm env Δ (certT T (fun _ => true) c =ₒ zero))
    (hleaf' : Thm env Δ (leafT c =ₒ zero))
    (hj' : Thm env Δ (jT c =ₒ judgT g e1 e2 A)) :
    Thm env Δ (c =ₒ tagT 16 t x) ∧
    Thm env Δ (ev (ruleC T t) [tagT 16 t x, hist (certStep T (fun _ => true)) (tagT 16 t x)] =ₒ zero) ∧
    Thm env Δ (ev (leafRule t) [tagT 16 t x, hist leafStep (tagT 16 t x)] =ₒ zero) ∧
    Thm env Δ (ev jC [tagT 16 t x, hist (certStep T (fun _ => true)) (tagT 16 t x)] =ₒ judgT g e1 e2 A) ∧
    Thm env Δ (ev (fldC 0 jC) [tagT 16 t x, hist (certStep T (fun _ => true)) (tagT 16 t x)] =ₒ g) ∧
    Thm env Δ (ev (fldC 1 jC) [tagT 16 t x, hist (certStep T (fun _ => true)) (tagT 16 t x)] =ₒ e1) ∧
    Thm env Δ (ev (fldC 2 jC) [tagT 16 t x, hist (certStep T (fun _ => true)) (tagT 16 t x)] =ₒ e2) ∧
    Thm env Δ (ev (restC 3 jC) [tagT 16 t x, hist (certStep T (fun _ => true)) (tagT 16 t x)] =ₒ A) := by
  have hc_eq : Thm env Δ (c =ₒ tagT 16 t x) := by
    subst hx; have h := tagT_decomp hcT; orw_ [htag'] at h; exact h
  have hcert_tag : Thm env Δ (ev (ruleC T t) [tagT 16 t x, hist (certStep T (fun _ => true)) (tagT 16 t x)] =ₒ zero) := by
    have h := hcert'; orw_ [hc_eq, certT_eq (by otype)] at h
    have hst := ev_certStep_tagT (T := T) (R := fun _ => true) ht hxT (by otype : Tm env Δ (hist (certStep T (fun _ => true)) (tagT 16 t x)))
    rw [ite_eq_left rfl] at hst
    orw_ [hst] at h; exact h
  have hleaf_tag : Thm env Δ (ev (leafRule t) [tagT 16 t x, hist leafStep (tagT 16 t x)] =ₒ zero) := by
    have h := hleaf'; orw_ [hc_eq, leafT_eq (by otype)] at h
    have hst := ev_leafStep_tagT ht hxT (by otype : Tm env Δ (hist leafStep (tagT 16 t x)))
    orw_ [hst] at h; exact h
  have hj_x : Thm env Δ (fldT 0 x =ₒ judgT g e1 e2 A) := by
    have h := hj'; rw [← hx]; exact h
  have hlC : Tms env Δ [tagT 16 t x, hist (certStep T (fun _ => true)) (tagT 16 t x)] := by otype
  have hJC : Thm env Δ (ev jC [tagT 16 t x, hist (certStep T (fun _ => true)) (tagT 16 t x)] =ₒ judgT g e1 e2 A) := by
    orw_ [ev_jC_eq ht hxT (by otype), hj_x]
  have ⟨j0, j1, j2, j3⟩ := tuple4 hgT he1T he2T hAT (x := judgT g e1 e2 A) rfl
  refine ⟨hc_eq, hcert_tag, hleaf_tag, hJC, ?_, ?_, ?_, ?_⟩
  · orw_ [ev_fldC hlC, hJC, j0]
  · orw_ [ev_fldC hlC, hJC, j1]
  · orw_ [ev_fldC hlC, hJC, j2]
  · orw_ [ev_restC hlC, hJC, j3]

private theorem bderiv_ind_tag {T : Tables} (P : VExpr → VExpr → VExpr → VExpr → VExpr)
    (hPty : ∀ {Δ g e1 e2 A}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      env.HasType Δ (P g e1 e2 A) (.sort .zero))
    (hPlift : ∀ g e1 e2 A n k, (P g e1 e2 A).liftN n k =
      P (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (A.liftN n k))
    (hPinst : ∀ g e1 e2 A x k, (P g e1 e2 A).inst x k =
      P (g.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k))
    (hbvar : ∀ {Δ g i A}, Tm env Δ g → Tm env Δ i → Tm env Δ A →
      Thm env Δ (lookT g i =ₒ S A) →
      Thm env Δ (P g (tagT 7 0 i) (tagT 7 0 i) A))
    (hsymm : ∀ {Δ g e1 e2 A}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      Thm env Δ (BDeriv T g e2 e1 A) → Thm env Δ (P g e2 e1 A) →
      Thm env Δ (P g e1 e2 A))
    (htrans : ∀ {Δ g e1 m e2 A}, Tm env Δ g → Tm env Δ e1 → Tm env Δ m → Tm env Δ e2 → Tm env Δ A →
      Thm env Δ (BDeriv T g e1 m A) → Thm env Δ (BDeriv T g m e2 A) →
      Thm env Δ (P g e1 m A) → Thm env Δ (P g m e2 A) →
      Thm env Δ (P g e1 e2 A))
    (hsort : ∀ {Δ g l1 l2}, Tm env Δ g → Tm env Δ l1 → Tm env Δ l2 →
      Thm env Δ (levT l1 =ₒ lit 1) → Thm env Δ (levT l2 =ₒ lit 1) →
      Thm env Δ (P g (tagT 7 1 l1) (tagT 7 1 l2) (tagT 7 1 (tagT 4 1 l1))))
    (hconst : ∀ {Δ c g e1 e2 A}, Tm env Δ c → Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      Thm env Δ (mod 16 c =ₒ lit 4) → Thm env Δ (certT T (fun _ => true) c =ₒ zero) →
      Thm env Δ (leafT c =ₒ zero) → Thm env Δ (jT c =ₒ judgT g e1 e2 A) →
      Thm env Δ (P g e1 e2 A))
    (happ : ∀ {Δ g D B f1 f2 a1 a2}, Tm env Δ g → Tm env Δ D → Tm env Δ B →
      Tm env Δ f1 → Tm env Δ f2 → Tm env Δ a1 → Tm env Δ a2 →
      Thm env Δ (BDeriv T g f1 f2 (tagT 7 5 (pair D B))) →
      Thm env Δ (BDeriv T g a1 a2 D) →
      Thm env Δ (P g f1 f2 (tagT 7 5 (pair D B))) →
      Thm env Δ (P g a1 a2 D) →
      Thm env Δ (P g (tagT 7 3 (pair f1 a1)) (tagT 7 3 (pair f2 a2)) (instT B a1 zero)))
    (hlam : ∀ {Δ g u D1 D2 b1 b2 B}, Tm env Δ g → Tm env Δ u →
      Tm env Δ D1 → Tm env Δ D2 → Tm env Δ b1 → Tm env Δ b2 → Tm env Δ B →
      Thm env Δ (BDeriv T g D1 D2 (tagT 7 1 u)) →
      Thm env Δ (BDeriv T (S (pair D1 g)) b1 b2 B) →
      Thm env Δ (P g D1 D2 (tagT 7 1 u)) →
      Thm env Δ (P (S (pair D1 g)) b1 b2 B) →
      Thm env Δ (P g (tagT 7 4 (pair D1 b1)) (tagT 7 4 (pair D2 b2)) (tagT 7 5 (pair D1 B))))
    (hforallE : ∀ {Δ g u v D1 D2 B1 B2}, Tm env Δ g → Tm env Δ u → Tm env Δ v →
      Tm env Δ D1 → Tm env Δ D2 → Tm env Δ B1 → Tm env Δ B2 →
      Thm env Δ (le1T u =ₒ zero) → Thm env Δ (le1T v =ₒ zero) →
      Thm env Δ (BDeriv T g D1 D2 (tagT 7 1 u)) →
      Thm env Δ (BDeriv T (S (pair D1 g)) B1 B2 (tagT 7 1 v)) →
      Thm env Δ (P g D1 D2 (tagT 7 1 u)) →
      Thm env Δ (P (S (pair D1 g)) B1 B2 (tagT 7 1 v)) →
      Thm env Δ (P g (tagT 7 5 (pair D1 B1)) (tagT 7 5 (pair D2 B2)) (tagT 7 1 (tagT 4 3 (pair u v)))))
    (hdefeq : ∀ {Δ g u A1 A2 e1 e2}, Tm env Δ g → Tm env Δ u →
      Tm env Δ A1 → Tm env Δ A2 → Tm env Δ e1 → Tm env Δ e2 →
      Thm env Δ (BDeriv T g A1 A2 (tagT 7 1 u)) →
      Thm env Δ (BDeriv T g e1 e2 A1) →
      Thm env Δ (P g A1 A2 (tagT 7 1 u)) →
      Thm env Δ (P g e1 e2 A1) →
      Thm env Δ (P g e1 e2 A2))
    (hbeta : ∀ {Δ g D b B a}, Tm env Δ g → Tm env Δ D → Tm env Δ b → Tm env Δ B → Tm env Δ a →
      Thm env Δ (BDeriv T (S (pair D g)) b b B) →
      Thm env Δ (BDeriv T g a a D) →
      Thm env Δ (P (S (pair D g)) b b B) →
      Thm env Δ (P g a a D) →
      Thm env Δ (P g (tagT 7 3 (pair (tagT 7 4 (pair D b)) a)) (instT b a zero) (instT B a zero)))
    (heta : ∀ {Δ g e D B}, Tm env Δ g → Tm env Δ e → Tm env Δ D → Tm env Δ B →
      Thm env Δ (BDeriv T g e e (tagT 7 5 (pair D B))) →
      Thm env Δ (P g e e (tagT 7 5 (pair D B))) →
      Thm env Δ (P g (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))) e (tagT 7 5 (pair D B))))
    (hproofIrrel : ∀ {Δ g p h1 h2}, Tm env Δ g → Tm env Δ p → Tm env Δ h1 → Tm env Δ h2 →
      Thm env Δ (BDeriv T g p p (lit 1)) →
      Thm env Δ (BDeriv T g h1 h1 p) →
      Thm env Δ (BDeriv T g h2 h2 p) →
      Thm env Δ (P g p p (lit 1)) →
      Thm env Δ (P g h1 h1 p) →
      Thm env Δ (P g h2 h2 p) →
      Thm env Δ (P g h1 h2 p))
    (hextra : ∀ {Δ c g e1 e2 A}, Tm env Δ c → Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      Thm env Δ (mod 16 c =ₒ lit 12) → Thm env Δ (certT T (fun _ => true) c =ₒ zero) →
      Thm env Δ (leafT c =ₒ zero) → Thm env Δ (jT c =ₒ judgT g e1 e2 A) →
      Thm env Δ (P g e1 e2 A))
    {Δ : List VExpr} {t : Nat} (ht : t < 16) {c g e1 e2 A : VExpr}
    (hcT : Tm env Δ c) (hgT : Tm env Δ g) (he1T : Tm env Δ e1) (he2T : Tm env Δ e2) (hAT : Tm env Δ A)
    (htag' : Thm env Δ (mod 16 c =ₒ lit t))
    (hcert' : Thm env Δ (certT T (fun _ => true) c =ₒ zero))
    (hleaf' : Thm env Δ (leafT c =ₒ zero))
    (hj' : Thm env Δ (jT c =ₒ judgT g e1 e2 A))
    (useIH : ∀ {ch g' e1' e2' A' : VExpr}, Tm env Δ ch → Tm env Δ g' → Tm env Δ e1' →
      Tm env Δ e2' → Tm env Δ A' →
      Thm env Δ (ch <ₒ c) →
      Thm env Δ (certT T (fun _ => true) ch =ₒ zero) →
      Thm env Δ (leafT ch =ₒ zero) →
      Thm env Δ (jT ch =ₒ judgT g' e1' e2' A') →
      Thm env Δ (BDeriv T g' e1' e2' A') ∧ Thm env Δ (P g' e1' e2' A')) :
    Thm env Δ (P g e1 e2 A) := by
  generalize hx : div 16 c = x
  have hxT : Tm env Δ x := by subst hx; otype
  match t, ht with
  | 0, _ => -- bvar
    obtain ⟨_, hcert_tag, _, _, hJ0, hJ1, hJ2, hJ3⟩ := bderiv_ind_prep (by decide) hcT hxT hgT he1T he2T hAT hx htag' hcert' hleaf' hj'
    have hlC : Tms env Δ [tagT 16 0 x, hist (certStep T (fun _ => true)) (tagT 16 0 x)] := by otype
    have hR1 := ev_restC_xC (t := 0) (by decide) 1 hxT (by otype : Tm env Δ (hist (certStep T (fun _ => true)) (tagT 16 0 x)))
    simp only [ruleC, bvarC] at hcert_tag
    obtain ⟨h1, h23⟩ := andz_zero hlC hcert_tag
    obtain ⟨h2, h3⟩ := andz_zero hlC h23
    have he1_eq := eqz_zero hlC h1
    have he2_eq := eqz_zero hlC h2
    have hlk_eq := eqz_zero hlC h3
    have htg := ev_tagC (k := 7) (t := 0) (f := restC 1 xC) hlC
    rw [lit_zero] at htg
    have hR1_tag : Thm env Δ (add (mul (lit 7) (ev (restC 1 xC) [tagT 16 0 x, hist (certStep T (fun _ => true)) (tagT 16 0 x)])) zero =ₒ
        tagT 7 0 (restT 1 x)) :=
      add_congr (by otype) Obj.zeroTy (by otype) Obj.zeroTy
        (mul_congr (litTy 7) (by otype) (litTy 7) (by otype) (Thm.refl (litTy 7)) hR1)
        (Thm.refl Obj.zeroTy)
    have htg' := Thm.trans (by otype) (by otype) (by otype) htg hR1_tag
    have he1_eq' : Thm env Δ (e1 =ₒ tagT 7 0 (restT 1 x)) :=
      Thm.trans he1T (by otype) (by otype) (Thm.symm (by otype) he1T hJ1)
        (Thm.trans (by otype) (by otype) (by otype) he1_eq htg')
    have he2_eq' : Thm env Δ (e2 =ₒ tagT 7 0 (restT 1 x)) :=
      Thm.trans he2T (by otype) (by otype) (Thm.symm (by otype) he2T hJ2)
        (Thm.trans (by otype) (by otype) (by otype) he2_eq htg')
    have hlp := ev_lookP_eq (g := fldC 0 jC) (i := restC 1 xC) hlC
    rw [ev_succ] at hlk_eq
    have hlk_c1 : Thm env Δ (lookT (ev (fldC 0 jC) [tagT 16 0 x, hist (certStep T (fun _ => true)) (tagT 16 0 x)])
        (ev (restC 1 xC) [tagT 16 0 x, hist (certStep T (fun _ => true)) (tagT 16 0 x)]) =ₒ
        lookT g (ev (restC 1 xC) [tagT 16 0 x, hist (certStep T (fun _ => true)) (tagT 16 0 x)])) := by
      have h := Thm.congr (f := lookT (.bvar 0) (ev (restC 1 xC) [tagT 16 0 x, hist (certStep T (fun _ => true)) (tagT 16 0 x)]).lift)
        (by otype) (by otype) hgT hJ0
      simp only [VExpr_lift_nr, obj_simp] at h; exact h
    have hlk_c2 : Thm env Δ (lookT g (ev (restC 1 xC) [tagT 16 0 x, hist (certStep T (fun _ => true)) (tagT 16 0 x)]) =ₒ
        lookT g (restT 1 x)) := by
      have h := Thm.congr (f := lookT g.lift (.bvar 0)) (by otype) (by otype) (by otype) hR1
      simp only [VExpr_lift_nr, obj_simp] at h; exact h
    have hlk_lhs := Thm.trans (by otype) (by otype) (by otype) hlp
      (Thm.trans (by otype) (by otype) (by otype) hlk_c1 hlk_c2)
    have hlk_rhs : Thm env Δ (S (ev (restC 3 jC) [tagT 16 0 x, hist (certStep T (fun _ => true)) (tagT 16 0 x)]) =ₒ S A) := by
      have h := Thm.congr (f := S (.bvar 0)) (STy (by otype)) (by otype) hAT hJ3
      simp only [obj_simp] at h; exact h
    have hlk_eq' : Thm env Δ (lookT g (restT 1 x) =ₒ S A) :=
      Thm.trans (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) hlk_lhs)
        (Thm.trans (by otype) (by otype) (by otype) hlk_eq hlk_rhs)
    have hp := hbvar hgT (by otype : Tm env Δ (restT 1 x)) hAT hlk_eq'
    exact pred4_congr P hPty hPlift hPinst hgT hgT (by otype) he1T (by otype) he2T hAT hAT
      (Thm.refl hgT) (Thm.symm he1T (by otype) he1_eq') (Thm.symm he2T (by otype) he2_eq') (Thm.refl hAT) hp
  | 1, _ => -- symm
    obtain ⟨hc_eq, hcert_tag, hleaf_tag, _, hJ0, hJ1, hJ2, hJ3⟩ := bderiv_ind_prep (by decide) hcT hxT hgT he1T he2T hAT hx htag' hcert' hleaf' hj'
    have hlC : Tms env Δ [tagT 16 1 x, hist (certStep T (fun _ => true)) (tagT 16 1 x)] := by otype
    have hR1 := ev_restC_xC (t := 1) (by decide) 1 hxT (by otype : Tm env Δ (hist (certStep T (fun _ => true)) (tagT 16 1 x)))
    have hRL1 := ev_restC_xC (t := 1) (by decide) 1 hxT (by otype : Tm env Δ (hist leafStep (tagT 16 1 x)))
    simp only [ruleC, symmC] at hcert_tag; simp only [leafRule] at hleaf_tag
    obtain ⟨h1, h2⟩ := andz_zero hlC hcert_tag
    have hcj := eqz_zero hlC h1
    orw_ [ev_judgC hlC, hJ0, hJ2, hJ1, hJ3] at hcj
    obtain ⟨hd1, hp1⟩ := bderiv_ind_getChild P (by decide) hcT hxT hc_eq useIH
      (by otype : Tm env Δ (restT 1 x)) hgT he2T he1T hAT hR1 hRL1 (restT_le 1 hxT) h2 hleaf_tag hcj
    exact hsymm hgT he1T he2T hAT hd1 hp1
  | 2, _ => -- trans
    obtain ⟨hc_eq, hcert_tag, hleaf_tag, _, hJ0, hJ1, hJ2, hJ3⟩ := bderiv_ind_prep (by decide) hcT hxT hgT he1T he2T hAT hx htag' hcert' hleaf' hj'
    have hlC : Tms env Δ [tagT 16 2 x, hist (certStep T (fun _ => true)) (tagT 16 2 x)] := by otype
    have hlL : Tms env Δ [tagT 16 2 x, hist leafStep (tagT 16 2 x)] := by otype
    have hF : ∀ i, Thm env Δ (ev (fldC i xC) [tagT 16 2 x, hist (certStep T (fun _ => true)) (tagT 16 2 x)] =ₒ fldT i x) :=
      fun i => ev_fldC_xC (by decide) i hxT (by otype)
    have hFL : ∀ i, Thm env Δ (ev (fldC i xC) [tagT 16 2 x, hist leafStep (tagT 16 2 x)] =ₒ fldT i x) :=
      fun i => ev_fldC_xC (by decide) i hxT (by otype)
    have hR3 := ev_restC_xC (t := 2) (by decide) 3 hxT (by otype : Tm env Δ (hist (certStep T (fun _ => true)) (tagT 16 2 x)))
    have hRL3 := ev_restC_xC (t := 2) (by decide) 3 hxT (by otype : Tm env Δ (hist leafStep (tagT 16 2 x)))
    simp only [ruleC, transC] at hcert_tag; simp only [leafRule] at hleaf_tag
    obtain ⟨h1, h23⟩ := andz_zero hlC hcert_tag
    obtain ⟨h2, h34⟩ := andz_zero hlC h23
    obtain ⟨h3, h4⟩ := andz_zero hlC h34
    obtain ⟨hl1, hl2⟩ := andz_zero hlL hleaf_tag
    have hcj1 := eqz_zero hlC h1; orw_ [ev_judgC hlC, hJ0, hJ1, hF 1, hJ3] at hcj1
    have hcj2 := eqz_zero hlC h2; orw_ [ev_judgC hlC, hJ0, hF 1, hJ2, hJ3] at hcj2
    obtain ⟨hd1, hp1⟩ := bderiv_ind_getChild P (by decide) hcT hxT hc_eq useIH
      (by otype : Tm env Δ (fldT 2 x)) hgT he1T (by otype) hAT (hF 2) (hFL 2) (fldT_le 2 hxT) h3 hl1 hcj1
    obtain ⟨hd2, hp2⟩ := bderiv_ind_getChild P (by decide) hcT hxT hc_eq useIH
      (by otype : Tm env Δ (restT 3 x)) hgT (by otype) he2T hAT hR3 hRL3 (restT_le 3 hxT) h4 hl2 hcj2
    exact htrans hgT he1T (by otype) he2T hAT hd1 hd2 hp1 hp2
  | 3, _ => -- sortDF
    obtain ⟨_, hcert_tag, hleaf_tag, hJC, hJ0, _, _, _⟩ := bderiv_ind_prep (by decide) hcT hxT hgT he1T he2T hAT hx htag' hcert' hleaf' hj'
    exact bderiv_ind_sortDF P hPty hPlift hPinst hsort hxT hgT he1T he2T hAT hcert_tag hleaf_tag hJC hJ0
  | 4, _ => -- constDF
    exact hconst hcT hgT he1T he2T hAT htag' hcert' hleaf' hj'
  | 5, _ => -- appDF
    obtain ⟨hc_eq, hcert_tag, hleaf_tag, hJC, hJ0, _, _, _⟩ := bderiv_ind_prep (by decide) hcT hxT hgT he1T he2T hAT hx htag' hcert' hleaf' hj'
    exact bderiv_ind_appDF P hPty hPlift hPinst happ hcT hxT hgT he1T he2T hAT hc_eq hcert_tag hleaf_tag hJC hJ0 useIH
  | 6, _ => -- lamDF
    obtain ⟨hc_eq, hcert_tag, hleaf_tag, hJC, hJ0, _, _, _⟩ := bderiv_ind_prep (by decide) hcT hxT hgT he1T he2T hAT hx htag' hcert' hleaf' hj'
    exact bderiv_ind_lamDF P hPty hPlift hPinst hlam hcT hxT hgT he1T he2T hAT hc_eq hcert_tag hleaf_tag hJC hJ0 useIH
  | 7, _ => -- forallEDF
    obtain ⟨hc_eq, hcert_tag, hleaf_tag, hJC, hJ0, _, _, _⟩ := bderiv_ind_prep (by decide) hcT hxT hgT he1T he2T hAT hx htag' hcert' hleaf' hj'
    exact bderiv_ind_forallEDF P hPty hPlift hPinst hforallE hcT hxT hgT he1T he2T hAT hc_eq hcert_tag hleaf_tag hJC hJ0 useIH
  | 8, _ => -- defeqDF
    obtain ⟨hc_eq, hcert_tag, hleaf_tag, _, hJ0, hJ1, hJ2, hJ3⟩ := bderiv_ind_prep (by decide) hcT hxT hgT he1T he2T hAT hx htag' hcert' hleaf' hj'
    exact bderiv_ind_defeqDF P hPty hPlift hPinst hdefeq hcT hxT hgT he1T he2T hAT hc_eq hcert_tag hleaf_tag hJ0 hJ1 hJ2 hJ3 useIH
  | 9, _ => -- beta
    obtain ⟨hc_eq, hcert_tag, hleaf_tag, hJC, hJ0, _, _, _⟩ := bderiv_ind_prep (by decide) hcT hxT hgT he1T he2T hAT hx htag' hcert' hleaf' hj'
    exact bderiv_ind_beta P hPty hPlift hPinst hbeta hcT hxT hgT he1T he2T hAT hc_eq hcert_tag hleaf_tag hJC hJ0 useIH
  | 10, _ => -- eta
    obtain ⟨hc_eq, hcert_tag, hleaf_tag, hJC, hJ0, _, _, _⟩ := bderiv_ind_prep (by decide) hcT hxT hgT he1T he2T hAT hx htag' hcert' hleaf' hj'
    exact bderiv_ind_eta P hPty hPlift hPinst heta hcT hxT hgT he1T he2T hAT hc_eq hcert_tag hleaf_tag hJC hJ0 useIH
  | 11, _ => -- proofIrrel
    obtain ⟨hc_eq, hcert_tag, hleaf_tag, hJC, hJ0, _, _, _⟩ := bderiv_ind_prep (by decide) hcT hxT hgT he1T he2T hAT hx htag' hcert' hleaf' hj'
    exact bderiv_ind_proofIrrel P hPty hPlift hPinst hproofIrrel hcT hxT hgT he1T he2T hAT hc_eq hcert_tag hleaf_tag hJC hJ0 useIH
  | 12, _ => -- extra
    exact hextra hcT hgT he1T he2T hAT htag' hcert' hleaf' hj'
  | 13, _ =>
    obtain ⟨_, _, hleaf_tag, _, _, _, _, _⟩ := bderiv_ind_prep (by decide) hcT hxT hgT he1T he2T hAT hx htag' hcert' hleaf' hj'
    simp only [leafRule] at hleaf_tag; rw [ev_num] at hleaf_tag
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hleaf_tag) (hPty hgT he1T he2T hAT)
  | 14, _ =>
    obtain ⟨_, _, hleaf_tag, _, _, _, _, _⟩ := bderiv_ind_prep (by decide) hcT hxT hgT he1T he2T hAT hx htag' hcert' hleaf' hj'
    simp only [leafRule] at hleaf_tag; rw [ev_num] at hleaf_tag
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hleaf_tag) (hPty hgT he1T he2T hAT)
  | 15, _ =>
    obtain ⟨_, _, hleaf_tag, _, _, _, _, _⟩ := bderiv_ind_prep (by decide) hcT hxT hgT he1T he2T hAT hx htag' hcert' hleaf' hj'
    simp only [leafRule] at hleaf_tag; rw [ev_num] at hleaf_tag
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hleaf_tag) (hPty hgT he1T he2T hAT)
  | _ + 16, ht => exact absurd ht (by omega)

set_option maxHeartbeats 1200000 in
/-- Master 13-rule induction principle on bounded certificates `BDeriv T g e1 e2 A` inside `env`.
Unpacks tags `0..12` once and for all, eliminates tags `13..15` via `leafT`, and passes each rule
its `BDeriv` premises and `P` induction hypotheses in an arbitrary context `Δ`. -/
theorem BDeriv.ind {T : Tables} (P : VExpr → VExpr → VExpr → VExpr → VExpr)
    (hPty : ∀ {Δ g e1 e2 A}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      env.HasType Δ (P g e1 e2 A) (.sort .zero))
    (hPlift : ∀ g e1 e2 A n k, (P g e1 e2 A).liftN n k =
      P (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (A.liftN n k))
    (hPinst : ∀ g e1 e2 A x k, (P g e1 e2 A).inst x k =
      P (g.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k))
    (hbvar : ∀ {Δ g i A}, Tm env Δ g → Tm env Δ i → Tm env Δ A →
      Thm env Δ (lookT g i =ₒ S A) → Thm env Δ (P g (tagT 7 0 i) (tagT 7 0 i) A))
    (hsymm : ∀ {Δ g e1 e2 A}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      Thm env Δ (BDeriv T g e2 e1 A) → Thm env Δ (P g e2 e1 A) → Thm env Δ (P g e1 e2 A))
    (htrans : ∀ {Δ g e1 m e2 A}, Tm env Δ g → Tm env Δ e1 → Tm env Δ m → Tm env Δ e2 → Tm env Δ A →
      Thm env Δ (BDeriv T g e1 m A) → Thm env Δ (BDeriv T g m e2 A) →
      Thm env Δ (P g e1 m A) → Thm env Δ (P g m e2 A) → Thm env Δ (P g e1 e2 A))
    (hsort : ∀ {Δ g l1 l2}, Tm env Δ g → Tm env Δ l1 → Tm env Δ l2 →
      Thm env Δ (levT l1 =ₒ lit 1) → Thm env Δ (levT l2 =ₒ lit 1) →
      Thm env Δ (P g (tagT 7 1 l1) (tagT 7 1 l2) (tagT 7 1 (tagT 4 1 l1))))
    (hconst : ∀ {Δ c g e1 e2 A}, Tm env Δ c → Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      Thm env Δ (mod 16 c =ₒ lit 4) →
      Thm env Δ (certT T (fun _ => true) c =ₒ zero) → Thm env Δ (leafT c =ₒ zero) →
      Thm env Δ (jT c =ₒ judgT g e1 e2 A) → Thm env Δ (P g e1 e2 A))
    (happ : ∀ {Δ g D B f1 f2 a1 a2}, Tm env Δ g → Tm env Δ D → Tm env Δ B →
      Tm env Δ f1 → Tm env Δ f2 → Tm env Δ a1 → Tm env Δ a2 →
      Thm env Δ (BDeriv T g f1 f2 (tagT 7 5 (pair D B))) → Thm env Δ (BDeriv T g a1 a2 D) →
      Thm env Δ (P g f1 f2 (tagT 7 5 (pair D B))) → Thm env Δ (P g a1 a2 D) →
      Thm env Δ (P g (tagT 7 3 (pair f1 a1)) (tagT 7 3 (pair f2 a2)) (instT B a1 zero)))
    (hlam : ∀ {Δ g u D1 D2 b1 b2 B}, Tm env Δ g → Tm env Δ u → Tm env Δ D1 → Tm env Δ D2 →
      Tm env Δ b1 → Tm env Δ b2 → Tm env Δ B →
      Thm env Δ (BDeriv T g D1 D2 (tagT 7 1 u)) → Thm env Δ (BDeriv T (S (pair D1 g)) b1 b2 B) →
      Thm env Δ (P g D1 D2 (tagT 7 1 u)) → Thm env Δ (P (S (pair D1 g)) b1 b2 B) →
      Thm env Δ (P g (tagT 7 4 (pair D1 b1)) (tagT 7 4 (pair D2 b2)) (tagT 7 5 (pair D1 B))))
    (hforallE : ∀ {Δ g u v D1 D2 B1 B2}, Tm env Δ g → Tm env Δ u → Tm env Δ v →
      Tm env Δ D1 → Tm env Δ D2 → Tm env Δ B1 → Tm env Δ B2 →
      Thm env Δ (le1T u =ₒ zero) → Thm env Δ (le1T v =ₒ zero) →
      Thm env Δ (BDeriv T g D1 D2 (tagT 7 1 u)) →
      Thm env Δ (BDeriv T (S (pair D1 g)) B1 B2 (tagT 7 1 v)) →
      Thm env Δ (P g D1 D2 (tagT 7 1 u)) →
      Thm env Δ (P (S (pair D1 g)) B1 B2 (tagT 7 1 v)) →
      Thm env Δ (P g (tagT 7 5 (pair D1 B1)) (tagT 7 5 (pair D2 B2)) (tagT 7 1 (tagT 4 3 (pair u v)))))
    (hdefeq : ∀ {Δ g u A1 A2 e1 e2}, Tm env Δ g → Tm env Δ u → Tm env Δ A1 → Tm env Δ A2 →
      Tm env Δ e1 → Tm env Δ e2 →
      Thm env Δ (BDeriv T g A1 A2 (tagT 7 1 u)) → Thm env Δ (BDeriv T g e1 e2 A1) →
      Thm env Δ (P g A1 A2 (tagT 7 1 u)) → Thm env Δ (P g e1 e2 A1) → Thm env Δ (P g e1 e2 A2))
    (hbeta : ∀ {Δ g D b B a}, Tm env Δ g → Tm env Δ D → Tm env Δ b → Tm env Δ B → Tm env Δ a →
      Thm env Δ (BDeriv T (S (pair D g)) b b B) → Thm env Δ (BDeriv T g a a D) →
      Thm env Δ (P (S (pair D g)) b b B) → Thm env Δ (P g a a D) →
      Thm env Δ (P g (tagT 7 3 (pair (tagT 7 4 (pair D b)) a)) (instT b a zero) (instT B a zero)))
    (heta : ∀ {Δ g e D B}, Tm env Δ g → Tm env Δ e → Tm env Δ D → Tm env Δ B →
      Thm env Δ (BDeriv T g e e (tagT 7 5 (pair D B))) →
      Thm env Δ (P g e e (tagT 7 5 (pair D B))) →
      Thm env Δ (P g (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))) e (tagT 7 5 (pair D B))))
    (hproofIrrel : ∀ {Δ g p h1 h2}, Tm env Δ g → Tm env Δ p → Tm env Δ h1 → Tm env Δ h2 →
      Thm env Δ (BDeriv T g p p (lit 1)) → Thm env Δ (BDeriv T g h1 h1 p) → Thm env Δ (BDeriv T g h2 h2 p) →
      Thm env Δ (P g p p (lit 1)) → Thm env Δ (P g h1 h1 p) → Thm env Δ (P g h2 h2 p) →
      Thm env Δ (P g h1 h2 p))
    (hextra : ∀ {Δ c g e1 e2 A}, Tm env Δ c → Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      Thm env Δ (mod 16 c =ₒ lit 12) →
      Thm env Δ (certT T (fun _ => true) c =ₒ zero) → Thm env Δ (leafT c =ₒ zero) →
      Thm env Δ (jT c =ₒ judgT g e1 e2 A) → Thm env Δ (P g e1 e2 A))
    {g e1 e2 A : VExpr} (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hd : Thm env Γ (BDeriv T g e1 e2 A)) : Thm env Γ (P g e1 e2 A) := by
  let Q : VExpr := all (all (all (all
    (imp (certT T (fun _ => true) (.bvar 4) =ₒ zero)
      (imp (leafT (.bvar 4) =ₒ zero)
        (imp (jT (.bvar 4) =ₒ judgT (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
          (P (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))))))))
  have hQ_ty : env.HasType [nat] Q (.sort .zero) := by
    refine allTy (allTy (allTy (allTy (impTy (by otype) (impTy (by otype) (impTy (by otype) ?_))))))
    exact hPty (by otype) (by otype) (by otype) (by otype)
  have hQ_all : Thm env [] (all Q) := by
    refine Thm.sind hQ_ty (Thm.lamI (belowTy hQ_ty) ?_)
    have ih0 : Thm env [below Q, nat] (below Q).lift := Thm.hyp (env := env) .zero
    have hQ_lift : Q.lift = all (all (all (all
        (imp (certT T (fun _ => true) (.bvar 5) =ₒ zero)
          (imp (leafT (.bvar 5) =ₒ zero)
            (imp (jT (.bvar 5) =ₒ judgT (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
              (P (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)))))))) := by
      simp only [Q, VExpr_lift_nr, hPlift, obj_simp]
    rw [hQ_lift]
    refine Thm.allI (Thm.allI (Thm.allI (Thm.allI
      (Thm.introH (by otype) fun hcert => ?_))))
    have hL1 : (imp (leafT (.bvar 5) =ₒ zero)
        (imp (jT (.bvar 5) =ₒ judgT (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
          (P (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)))).lift =
        imp (leafT (.bvar 6) =ₒ zero)
          (imp (jT (.bvar 6) =ₒ judgT (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1))
            (P (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1))) := by
      simp only [VExpr_lift_nr, hPlift, obj_simp]
    rw [hL1]
    refine Thm.introH (by otype) fun hleaf => ?_
    have hL2 : (imp (jT (.bvar 6) =ₒ judgT (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1))
          (P (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1))).lift =
        imp (jT (.bvar 7) =ₒ judgT (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2))
          (P (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2)) := by
      simp only [VExpr_lift_nr, hPlift, obj_simp]
    rw [hL2]
    refine Thm.introH (by otype) fun hj => ?_
    -- Current context Δ0 has 9 items:
    -- 0: hj, 1: hleaf, 2: hcert, 3: A, 4: e2, 5: e1, 6: g, 7: below Q, 8: c
    let Δ0 : List VExpr :=
      [jT (.bvar 7) =ₒ judgT (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2),
       leafT (.bvar 6) =ₒ zero,
       certT T (fun _ => true) (.bvar 5) =ₒ zero,
       nat, nat, nat, nat, below Q, nat]
    have hP0eq : (P (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2)).lift =
        P (.bvar 6) (.bvar 5) (.bvar 4) (.bvar 3) := by
      simp only [hPlift, obj_simp]
    rw [hP0eq]
    have hcT0 : Tm env Δ0 (.bvar 8) := by otype
    have hgT0 : Tm env Δ0 (.bvar 6) := by otype
    have he1T0 : Tm env Δ0 (.bvar 5) := by otype
    have he2T0 : Tm env Δ0 (.bvar 4) := by otype
    have hAT0 : Tm env Δ0 (.bvar 3) := by otype
    have hcert0 : Thm env Δ0 (certT T (fun _ => true) (.bvar 8) =ₒ zero) := by
      have h := (hcert.weak (A := leafT (.bvar 6) =ₒ zero)).weak
        (A := jT (.bvar 7) =ₒ judgT (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2))
      have heq : (((certT T (fun _ => true) (.bvar 5) =ₒ zero).lift).lift).lift =
          (certT T (fun _ => true) (.bvar 8) =ₒ zero) := by
        simp only [VExpr_lift_nr, obj_simp]
      exact heq ▸ h
    have hleaf0 : Thm env Δ0 (leafT (.bvar 8) =ₒ zero) := by
      have h := hleaf.weak (A := jT (.bvar 7) =ₒ judgT (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2))
      have heq : ((leafT (.bvar 6) =ₒ zero).lift).lift = (leafT (.bvar 8) =ₒ zero) := by
        simp only [VExpr_lift_nr, obj_simp]
      exact heq ▸ h
    have hj0 : Thm env Δ0 (jT (.bvar 8) =ₒ judgT (.bvar 6) (.bvar 5) (.bvar 4) (.bvar 3)) := by
      have heq : (jT (.bvar 7) =ₒ judgT (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2)).lift =
          (jT (.bvar 8) =ₒ judgT (.bvar 6) (.bvar 5) (.bvar 4) (.bvar 3)) := by
        simp only [VExpr_lift_nr, obj_simp]
      exact heq ▸ hj
    have ih0' : Thm env Δ0 (all (imp (.bvar 0 <ₒ .bvar 9) Q)) := by
      have h := Thm.weakL [jT (.bvar 7) =ₒ judgT (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2),
        leafT (.bvar 6) =ₒ zero, certT T (fun _ => true) (.bvar 5) =ₒ zero, nat, nat, nat, nat] ih0
      have heq : (below Q).lift.liftN 7 0 = all (imp (.bvar 0 <ₒ .bvar 9) Q) := by
        simp only [below, Q, VExpr_lift_nr, hPlift, obj_simp]
      exact heq ▸ h
    have hmod_lt : Thm env Δ0 (mod 16 (.bvar 8) <ₒ lit 16) :=
      Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 16) (by decide) hcT0)
    refine Bimodal.cases_lt_lit 16 (by otype : Tm env Δ0 (mod 16 (.bvar 8)))
      (hPty hgT0 he1T0 he2T0 hAT0) hmod_lt fun t ht => ?_
    refine Thm.introH (by otype) fun htag => ?_
    let Δ := (mod 16 (.bvar 8) =ₒ lit t) :: Δ0
    have hPeq : (P (.bvar 6) (.bvar 5) (.bvar 4) (.bvar 3)).lift = P (.bvar 7) (.bvar 6) (.bvar 5) (.bvar 4) := by
      simp only [VExpr_lift_nr, hPlift, obj_simp]
    rw [hPeq]
    have hcT : Tm env Δ (.bvar 9) := by otype
    have hgT : Tm env Δ (.bvar 7) := by otype
    have he1T : Tm env Δ (.bvar 6) := by otype
    have he2T : Tm env Δ (.bvar 5) := by otype
    have hAT : Tm env Δ (.bvar 4) := by otype
    have htag' : Thm env Δ (mod 16 (.bvar 9) =ₒ lit t) := by
      have heq : (mod 16 (.bvar 8) =ₒ lit t).lift = (mod 16 (.bvar 9) =ₒ lit t) := by
        simp only [VExpr_lift_nr, obj_simp]
      exact heq ▸ htag
    have hcert' : Thm env Δ (certT T (fun _ => true) (.bvar 9) =ₒ zero) := by
      have heq : (certT T (fun _ => true) (.bvar 8) =ₒ zero).lift =
          (certT T (fun _ => true) (.bvar 9) =ₒ zero) := by
        simp only [VExpr_lift_nr, obj_simp]
      exact heq ▸ hcert0.weak (A := mod 16 (.bvar 8) =ₒ lit t)
    have hleaf' : Thm env Δ (leafT (.bvar 9) =ₒ zero) := by
      have heq : (leafT (.bvar 8) =ₒ zero).lift = (leafT (.bvar 9) =ₒ zero) := by
        simp only [VExpr_lift_nr, obj_simp]
      exact heq ▸ hleaf0.weak (A := mod 16 (.bvar 8) =ₒ lit t)
    have hj' : Thm env Δ (jT (.bvar 9) =ₒ judgT (.bvar 7) (.bvar 6) (.bvar 5) (.bvar 4)) := by
      have heq : (jT (.bvar 8) =ₒ judgT (.bvar 6) (.bvar 5) (.bvar 4) (.bvar 3)).lift =
          (jT (.bvar 9) =ₒ judgT (.bvar 7) (.bvar 6) (.bvar 5) (.bvar 4)) := by
        simp only [VExpr_lift_nr, obj_simp]
      exact heq ▸ hj0.weak (A := mod 16 (.bvar 8) =ₒ lit t)
    have ih : Thm env Δ (all (imp (.bvar 0 <ₒ .bvar 10) Q)) := by
      have heq : (all (imp (.bvar 0 <ₒ .bvar 9) Q)).lift = all (imp (.bvar 0 <ₒ .bvar 10) Q) := by
        simp only [Q, VExpr_lift_nr, hPlift, obj_simp]
      exact heq ▸ ih0'.weak (A := mod 16 (.bvar 8) =ₒ lit t)
    -- Helper to invoke strong IH on any child certificate `ch < .bvar 9`.
    have useIH : ∀ {ch g' e1' e2' A' : VExpr}, Tm env Δ ch → Tm env Δ g' → Tm env Δ e1' →
        Tm env Δ e2' → Tm env Δ A' →
        Thm env Δ (ch <ₒ .bvar 9) →
        Thm env Δ (certT T (fun _ => true) ch =ₒ zero) →
        Thm env Δ (leafT ch =ₒ zero) →
        Thm env Δ (jT ch =ₒ judgT g' e1' e2' A') →
        Thm env Δ (BDeriv T g' e1' e2' A') ∧ Thm env Δ (P g' e1' e2' A') := by
      intro ch g' e1' e2' A' hch hg' he1' he2' hA' hlt hcc hll hjj
      refine ⟨BDeriv.intro hg' he1' he2' hA' hch hcc hll hjj, ?_⟩
      have s1 := Thm.allE ih hch
      simp only [Q, hPinst, obj_simp] at s1
      have s2 := Thm.allE (s1.mp hlt) hg'
      simp only [hPinst, obj_simp] at s2
      have s3 := Thm.allE s2 he1'
      simp only [hPinst, obj_simp] at s3
      have s4 := Thm.allE s3 he2'
      simp only [hPinst, obj_simp] at s4
      have s5 := Thm.allE s4 hA'
      simp only [hPinst, obj_simp] at s5
      exact ((s5.mp hcc).mp hll).mp hjj
    exact bderiv_ind_tag P hPty hPlift hPinst hbvar hsymm htrans hsort hconst happ hlam hforallE hdefeq hbeta heta hproofIrrel hextra ht hcT hgT he1T he2T hAT htag' hcert' hleaf' hj' useIH
  -- Unpack `hd : BDeriv T g e1 e2 A` and instantiate `hQ_all`.
  refine BDeriv.elim1 hg he1 he2 hA (hPty hg he1 he2 hA) hd fun Δ c hcT hcc hll hjj wkT _ _ => ?_
  rw [hPlift]
  have h := hQ_all.weak0 (Γ := Δ)
  have s0 := Thm.allE h hcT; simp only [Q, hPinst, obj_simp] at s0
  have s1 := Thm.allE s0 (wkT hg); simp only [hPinst, obj_simp] at s1
  have s2 := Thm.allE s1 (wkT he1); simp only [hPinst, obj_simp] at s2
  have s3 := Thm.allE s2 (wkT he2); simp only [hPinst, obj_simp] at s3
  have s4 := Thm.allE s3 (wkT hA); simp only [hPinst, obj_simp] at s4; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at s4
  exact ((s4.mp hcc).mp hll).mp hjj

/-! ### Tag 4 (`constDF`) and Tag 12 (`extra`) eliminators & recontextualization -/

/-- Eliminate `ev (constDFC tbl) [tagT 16 4 x, H] =ₒ zero` by case-splitting on `(nm, ci) ∈ tbl`. -/
theorem constDFC_elim (tbl : List (Name × VConstant)) :
    ∀ {Δ : List VExpr} {x H Q : VExpr},
      Tm env Δ x → Tm env Δ H → env.HasType Δ Q (.sort .zero) →
      Thm env Δ (ev (constDFC tbl) [tagT 16 4 x, H] =ₒ zero) →
      (∀ (nm : Name) (ci : VConstant), (nm, ci) ∈ tbl →
        ∀ (Δ' : List VExpr) (k : Nat),
          Thm env Δ' (fldT 1 (x.liftN k 0) =ₒ numT (encName nm)) →
          Thm env Δ' (ev (constEntryC ci) [tagT 16 4 (x.liftN k 0), H.liftN k 0] =ₒ zero) →
          (∀ {X : VExpr}, Tm env Δ X → Tm env Δ' (X.liftN k 0)) →
          (∀ {P : VExpr}, env.HasType Δ P (.sort .zero) → env.HasType Δ' (P.liftN k 0) (.sort .zero)) →
          (∀ {P : VExpr}, Thm env Δ P → Thm env Δ' (P.liftN k 0)) →
          Thm env Δ' (Q.liftN k 0)) →
      Thm env Δ Q := by
  induction tbl with
  | nil =>
    intro Δ x H Q _ _ hQ h0 _
    simp only [constDFC] at h0; rw [ev_num] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) hQ
  | cons entry rest ih =>
    obtain ⟨nm, ci⟩ := entry
    intro Δ x H Q hx hH hQ h0 hk
    let cond := ev (eqz (fldC 1 xC) (numC (encName nm))) [tagT 16 4 x, H]
    refine cases_zero_succ (Γ := Δ) (by otype : Tm env Δ cond) hQ ?_ ?_
    · ointro_c hz
      let Δ1 := (cond =ₒ zero) :: Δ
      have wkT : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ1 (X.liftN 1 0) := fun hX => weakNat hX
      have wkTy : ∀ {P : VExpr}, env.HasType Δ P (.sort .zero) → env.HasType Δ1 (P.liftN 1 0) (.sort .zero) :=
        fun hP => weakProp hP
      have wkP : ∀ {P : VExpr}, Thm env Δ P → Thm env Δ1 (P.liftN 1 0) := fun hP => hP.weak (A := cond =ₒ zero)
      have hx1 : Tm env Δ1 (x.liftN 1 0) := wkT hx
      have hH1 : Tm env Δ1 (H.liftN 1 0) := wkT hH
      have hl1 : Tms env Δ1 [tagT 16 4 (x.liftN 1 0), H.liftN 1 0] := by otype
      have hz' : Thm env Δ1 (ev (eqz (fldC 1 xC) (numC (encName nm))) [tagT 16 4 (x.liftN 1 0), H.liftN 1 0] =ₒ zero) := by
        simpa only [Δ1, cond, VExpr_lift_nr, obj_simp] using hz
      have hfld : Thm env Δ1 (fldT 1 (x.liftN 1 0) =ₒ numT (encName nm)) := by
        have h1 := eqz_zero hl1 hz'
        rw [ev_numC_ctx] at h1
        orw_ [ev_fldC_xC (by decide) 1 hx1 hH1] at h1; exact h1
      have h01 : Thm env Δ1 (ev (constDFC ((nm, ci) :: rest)) [tagT 16 4 (x.liftN 1 0), H.liftN 1 0] =ₒ zero) := by
        have h := wkP h0; simpa only [obj_simp] using h
      simp only [constDFC] at h01
      orw_ [ev_ifz_zero rfl hl1 hz'] at h01
      simpa only [VExpr_lift_nr] using hk nm ci (.head _) Δ1 1 hfld h01 wkT wkTy wkP
    · ointro_c; ointro_c hs
      let Δ2 := (cond.lift =ₒ S (.bvar 0)) :: nat :: Δ
      have wkT2 : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ2 (X.liftN 2 0) := fun hX => by
        have h := weakNat (B := cond.lift =ₒ S (.bvar 0)) (weakNat (B := nat) hX)
        simpa only [VExpr.lift, VExpr.liftN_liftN] using h
      have wkTy2 : ∀ {P : VExpr}, env.HasType Δ P (.sort .zero) → env.HasType Δ2 (P.liftN 2 0) (.sort .zero) := fun hP => by
        have h := weakProp (B := cond.lift =ₒ S (.bvar 0)) (weakProp (B := nat) hP)
        simpa only [VExpr.lift, VExpr.liftN_liftN] using h
      have wkP2 : ∀ {P : VExpr}, Thm env Δ P → Thm env Δ2 (P.liftN 2 0) := fun hP => by
        have h := (hP.weak (A := nat)).weak (A := cond.lift =ₒ S (.bvar 0))
        simpa only [VExpr.lift, VExpr.liftN_liftN] using h
      have hx2 : Tm env Δ2 (x.liftN 2 0) := wkT2 hx
      have hH2 : Tm env Δ2 (H.liftN 2 0) := wkT2 hH
      have hl2 : Tms env Δ2 [tagT 16 4 (x.liftN 2 0), H.liftN 2 0] := by otype
      have hs' : Thm env Δ2 (ev (eqz (fldC 1 xC) (numC (encName nm))) [tagT 16 4 (x.liftN 2 0), H.liftN 2 0] =ₒ S (.bvar 1)) := by
        have _h := hs; simp only [Δ2, cond, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
      have h02 : Thm env Δ2 (ev (constDFC ((nm, ci) :: rest)) [tagT 16 4 (x.liftN 2 0), H.liftN 2 0] =ₒ zero) := by
        have h := wkP2 h0; simp only [VExpr_lift_nr, obj_simp] at h; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at h; exact h
      simp only [constDFC] at h02
      orw_ [ev_ifz_succ rfl hl2 (by otype) hs'] at h02
      simp only [VExpr.liftN_liftN, Nat.reduceAdd] at h02
      have hres := ih hx2 hH2 (wkTy2 hQ) h02 fun nm' ci' hmem Δ' k hfld' hent' wkT' wkTy' wkP' => by
        simp only [VExpr.liftN_liftN] at hfld' hent' ⊢
        exact hk nm' ci' (.tail _ hmem) Δ' (2 + k) hfld' hent'
          (fun hX => by rw [← VExpr.liftN_liftN]; exact wkT' (wkT2 hX))
          (fun hP => by rw [← VExpr.liftN_liftN]; exact wkTy' (wkTy2 hP))
          (fun hP => by rw [← VExpr.liftN_liftN]; exact wkP' (wkP2 hP))
      simpa only [VExpr_lift_nr, VExpr.liftN_liftN] using hres

/-- Eliminate `ev (extraC rules) [tagT 16 12 x, H] =ₒ zero` by case-splitting on `d ∈ rules`. -/
theorem extraC_elim (rules : List VDefEq) :
    ∀ {Δ : List VExpr} {x H Q : VExpr},
      Tm env Δ x → Tm env Δ H → env.HasType Δ Q (.sort .zero) →
      Thm env Δ (ev (extraC rules) [tagT 16 12 x, H] =ₒ zero) →
      (∀ (d : VDefEq), d ∈ rules →
        ∀ (Δ' : List VExpr) (k : Nat),
          Thm env Δ' (fldT 1 (x.liftN k 0) =ₒ numT (encDefEq d)) →
          Thm env Δ' (ev (extraEntryC d) [tagT 16 12 (x.liftN k 0), H.liftN k 0] =ₒ zero) →
          (∀ {X : VExpr}, Tm env Δ X → Tm env Δ' (X.liftN k 0)) →
          (∀ {P : VExpr}, env.HasType Δ P (.sort .zero) → env.HasType Δ' (P.liftN k 0) (.sort .zero)) →
          (∀ {P : VExpr}, Thm env Δ P → Thm env Δ' (P.liftN k 0)) →
          Thm env Δ' (Q.liftN k 0)) →
      Thm env Δ Q := by
  induction rules with
  | nil =>
    intro Δ x H Q _ _ hQ h0 _
    simp only [extraC] at h0; rw [ev_num] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) hQ
  | cons d rest ih =>
    intro Δ x H Q hx hH hQ h0 hk
    let cond := ev (eqz (fldC 1 xC) (numC (encDefEq d))) [tagT 16 12 x, H]
    refine cases_zero_succ (Γ := Δ) (by otype : Tm env Δ cond) hQ ?_ ?_
    · ointro_c hz
      let Δ1 := (cond =ₒ zero) :: Δ
      have wkT : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ1 (X.liftN 1 0) := fun hX => weakNat hX
      have wkTy : ∀ {P : VExpr}, env.HasType Δ P (.sort .zero) → env.HasType Δ1 (P.liftN 1 0) (.sort .zero) :=
        fun hP => weakProp hP
      have wkP : ∀ {P : VExpr}, Thm env Δ P → Thm env Δ1 (P.liftN 1 0) := fun hP => hP.weak (A := cond =ₒ zero)
      have hx1 : Tm env Δ1 (x.liftN 1 0) := wkT hx
      have hH1 : Tm env Δ1 (H.liftN 1 0) := wkT hH
      have hl1 : Tms env Δ1 [tagT 16 12 (x.liftN 1 0), H.liftN 1 0] := by otype
      have hz' : Thm env Δ1 (ev (eqz (fldC 1 xC) (numC (encDefEq d))) [tagT 16 12 (x.liftN 1 0), H.liftN 1 0] =ₒ zero) := by
        simpa only [Δ1, cond, VExpr_lift_nr, obj_simp] using hz
      have hfld : Thm env Δ1 (fldT 1 (x.liftN 1 0) =ₒ numT (encDefEq d)) := by
        have h1 := eqz_zero hl1 hz'
        rw [ev_numC_ctx] at h1
        orw_ [ev_fldC_xC (by decide) 1 hx1 hH1] at h1; exact h1
      have h01 : Thm env Δ1 (ev (extraC (d :: rest)) [tagT 16 12 (x.liftN 1 0), H.liftN 1 0] =ₒ zero) := by
        have h := wkP h0; simpa only [obj_simp] using h
      simp only [extraC] at h01
      orw_ [ev_ifz_zero rfl hl1 hz'] at h01
      simpa only [VExpr_lift_nr] using hk d (.head _) Δ1 1 hfld h01 wkT wkTy wkP
    · ointro_c; ointro_c hs
      let Δ2 := (cond.lift =ₒ S (.bvar 0)) :: nat :: Δ
      have wkT2 : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ2 (X.liftN 2 0) := fun hX => by
        have h := weakNat (B := cond.lift =ₒ S (.bvar 0)) (weakNat (B := nat) hX)
        simpa only [VExpr.lift, VExpr.liftN_liftN] using h
      have wkTy2 : ∀ {P : VExpr}, env.HasType Δ P (.sort .zero) → env.HasType Δ2 (P.liftN 2 0) (.sort .zero) := fun hP => by
        have h := weakProp (B := cond.lift =ₒ S (.bvar 0)) (weakProp (B := nat) hP)
        simpa only [VExpr.lift, VExpr.liftN_liftN] using h
      have wkP2 : ∀ {P : VExpr}, Thm env Δ P → Thm env Δ2 (P.liftN 2 0) := fun hP => by
        have h := (hP.weak (A := nat)).weak (A := cond.lift =ₒ S (.bvar 0))
        simpa only [VExpr.lift, VExpr.liftN_liftN] using h
      have hx2 : Tm env Δ2 (x.liftN 2 0) := wkT2 hx
      have hH2 : Tm env Δ2 (H.liftN 2 0) := wkT2 hH
      have hl2 : Tms env Δ2 [tagT 16 12 (x.liftN 2 0), H.liftN 2 0] := by otype
      have hs' : Thm env Δ2 (ev (eqz (fldC 1 xC) (numC (encDefEq d))) [tagT 16 12 (x.liftN 2 0), H.liftN 2 0] =ₒ S (.bvar 1)) := by
        have _h := hs; simp only [Δ2, cond, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
      have h02 : Thm env Δ2 (ev (extraC (d :: rest)) [tagT 16 12 (x.liftN 2 0), H.liftN 2 0] =ₒ zero) := by
        have h := wkP2 h0; simp only [VExpr_lift_nr, obj_simp] at h; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at h; exact h
      simp only [extraC] at h02
      orw_ [ev_ifz_succ rfl hl2 (by otype) hs'] at h02
      simp only [VExpr.liftN_liftN, Nat.reduceAdd] at h02
      have hres := ih hx2 hH2 (wkTy2 hQ) h02 fun d' hmem Δ' k hfld' hent' wkT' wkTy' wkP' => by
        simp only [VExpr.liftN_liftN] at hfld' hent' ⊢
        exact hk d' (.tail _ hmem) Δ' (2 + k) hfld' hent'
          (fun hX => by rw [← VExpr.liftN_liftN]; exact wkT' (wkT2 hX))
          (fun hP => by rw [← VExpr.liftN_liftN]; exact wkTy' (wkTy2 hP))
          (fun hP => by rw [← VExpr.liftN_liftN]; exact wkP' (wkP2 hP))
      simpa only [VExpr_lift_nr, VExpr.liftN_liftN] using hres

/-- Helper: `tmplE L e` depends only on `ev L l`. -/
theorem ev_tmplE_congr {L : PR} {l l' : List VExpr} (hl : Tms env Γ l) (hl' : Tms env Γ l')
    (hL : Thm env Γ (ev L l' =ₒ ev L l)) :
    ∀ (e : VExpr), Thm env Γ (ev (tmplE L e) l' =ₒ ev (tmplE L e) l) := by
  have hLvl : ∀ (u : VLevel), Thm env Γ (ev (tmplL L u) l' =ₒ ev (tmplL L u) l) := by
    intro u; induction u with
    | zero => simp only [tmplL, ev_num]; exact Thm.refl (by otype)
    | succ u ihu => simp only [tmplL]; orw_ [ev_tagC hl', ev_tagC hl, ihu]
    | max u v ihu ihv => simp only [tmplL]; orw_ [ev_tagC hl', ev_tagC hl, ev_cpair hl', ev_cpair hl, ihu, ihv]
    | imax u v ihu ihv => simp only [tmplL]; orw_ [ev_tagC hl', ev_tagC hl, ev_cpair hl', ev_cpair hl, ihu, ihv]
    | param i => simp only [tmplL]; orw_ [ev_nthC hl', ev_nthC hl, hL]; rw [ev_numC_ctx, ev_numC_ctx]; exact Thm.refl (by otype)
  have hLvls : ∀ (us : List VLevel), Thm env Γ (ev (tmplLs L us) l' =ₒ ev (tmplLs L us) l) := by
    intro us; induction us with
    | nil => simp only [tmplLs, ev_num]; exact Thm.refl (by otype)
    | cons u us ihus => simp only [tmplLs, ev_succ]; orw_ [ev_cpair hl', ev_cpair hl, hLvl u, ihus]
  intro e; induction e with
  | bvar i => simp only [tmplE]; rw [ev_numC_ctx, ev_numC_ctx]; exact Thm.refl (by otype)
  | sort u => simp only [tmplE]; orw_ [ev_tagC hl', ev_tagC hl, hLvl u]
  | const c us => simp only [tmplE]; orw_ [ev_tagC hl', ev_tagC hl, ev_cpair hl', ev_cpair hl, hLvls us]; rw [ev_numC_ctx, ev_numC_ctx]; exact Thm.refl (by otype)
  | app f a ihf iha => simp only [tmplE]; orw_ [ev_tagC hl', ev_tagC hl, ev_cpair hl', ev_cpair hl, ihf, iha]
  | lam A b ihA ihb => simp only [tmplE]; orw_ [ev_tagC hl', ev_tagC hl, ev_cpair hl', ev_cpair hl, ihA, ihb]
  | forallE A b ihA ihb => simp only [tmplE]; orw_ [ev_tagC hl', ev_tagC hl, ev_cpair hl', ev_cpair hl, ihA, ihb]
  | proj s i e ihe => simp only [tmplE]; orw_ [ev_tagC hl', ev_tagC hl, ev_cpair hl', ev_cpair hl, ev_cpair hl', ev_cpair hl, ihe]; rw [ev_numC_ctx, ev_numC_ctx, ev_numC_ctx, ev_numC_ctx]; exact Thm.refl (by otype)

/-- Helper: `push p q` depends only on `ev p l` when `bnd q ≤ 1`. -/
theorem ev_push_congr {p q : PR} (hq : bnd q ≤ 1) {l l' : List VExpr} (hl : Tms env Γ l) (hl' : Tms env Γ l')
    (hp : Thm env Γ (ev p l' =ₒ ev p l)) :
    Thm env Γ (ev (push p q) l' =ₒ ev (push p q) l) := by
  orw_ [ev_push rfl hl', ev_push rfl hl]
  rw [ev_take 1 hq (ev p l' :: l'), ev_take 1 hq (ev p l :: l)]
  simp only [List.take_succ_cons, List.take_zero]
  orw_ [hp]

/-- Helper: `ev (lenAt p) l' = ev (lenAt p) l` when `ev p l' = ev p l`. -/
theorem ev_lenAt_congr {p : PR} {l l' : List VExpr} (hl : Tms env Γ l) (hl' : Tms env Γ l')
    (hp : Thm env Γ (ev p l' =ₒ ev p l)) :
    Thm env Γ (ev (lenAt p) l' =ₒ ev (lenAt p) l) :=
  ev_push_congr (by unfold covC lenStep; obnd) hl hl' hp

theorem ev_allAt_congr {p : PR} {l l' : List VExpr} (hl : Tms env Γ l) (hl' : Tms env Γ l')
    (hp : Thm env Γ (ev p l' =ₒ ev p l)) :
    Thm env Γ (ev (allAt p) l' =ₒ ev (allAt p) l) :=
  ev_push_congr (by unfold covC allStep; obnd) hl hl' hp

theorem ev_le1At_congr {p : PR} {l l' : List VExpr} (hl : Tms env Γ l) (hl' : Tms env Γ l')
    (hp : Thm env Γ (ev p l' =ₒ ev p l)) :
    Thm env Γ (ev (le1At p) l' =ₒ ev (le1At p) l) :=
  ev_push_congr (by unfold covC le1Step; obnd) hl hl' hp

theorem ev_eqvAt_congr {p1 p2 : PR} {l l' : List VExpr} (hl : Tms env Γ l) (hl' : Tms env Γ l')
    (h1 : Thm env Γ (ev p1 l' =ₒ ev p1 l)) (h2 : Thm env Γ (ev p2 l' =ₒ ev p2 l)) :
    Thm env Γ (ev (eqvAt p1 p2) l' =ₒ ev (eqvAt p1 p2) l) := by
  refine ev_push_congr (by unfold covC eqvStep; obnd) hl hl' ?_
  orw_ [ev_cpair hl', ev_cpair hl, h1, h2]

/-- Helper: `ev (constDFC tbl) [tagT 16 4 x, H] = 0 → ev (constDFC tbl) [tagT 16 4 x', H'] = 0`
whenever `x'` agrees with `x` on `snd` and on `(e1, e2, A)` in its judgment. -/
theorem ev_constDFC_recontext (tbl : List (Name × VConstant)) :
    ∀ {Δ : List VExpr} {x x' H H' g g' e1 e2 A : VExpr},
      Tm env Δ x → Tm env Δ x' → Tm env Δ H → Tm env Δ H' →
      Tm env Δ g → Tm env Δ g' → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      Thm env Δ (fldT 0 x =ₒ judgT g e1 e2 A) →
      Thm env Δ (fldT 0 x' =ₒ judgT g' e1 e2 A) →
      Thm env Δ (snd x' =ₒ snd x) →
      Thm env Δ (ev (constDFC tbl) [tagT 16 4 x, H] =ₒ zero) →
      Thm env Δ (ev (constDFC tbl) [tagT 16 4 x', H'] =ₒ zero) := by
  induction tbl with
  | nil => intro Δ x x' H H' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0; simp only [constDFC] at h0 ⊢; exact h0
  | cons entry rest ih =>
    obtain ⟨nm, ci⟩ := entry
    intro Δ x x' H H' g g' e1 e2 A hx hx' hH hH' hg hg' he1 he2 hA hj hj' hsnd h0
    have hl : Tms env Δ [tagT 16 4 x, H] := by otype
    have hl' : Tms env Δ [tagT 16 4 x', H'] := by otype
    have hF : ∀ i, Thm env Δ (ev (fldC (i + 1) xC) [tagT 16 4 x', H'] =ₒ ev (fldC (i + 1) xC) [tagT 16 4 x, H]) := by
      intro i
      orw_ [ev_fldC_xC (by decide) (i + 1) hx' hH', ev_fldC_xC (by decide) (i + 1) hx hH]
      have e1 : Thm env Δ (x =ₒ pair (fst x) (snd x)) := Thm.symm (by otype) hx (Obj.pair_fst_snd hx)
      have e2 : Thm env Δ (x' =ₒ pair (fst x') (snd x')) := Thm.symm (by otype) hx' (Obj.pair_fst_snd hx')
      orw_ [e1, e2, fldT_succ_pair i (by otype) (by otype), fldT_succ_pair i (by otype) (by otype), hsnd]
    have hR : ∀ i, Thm env Δ (ev (restC (i + 1) xC) [tagT 16 4 x', H'] =ₒ ev (restC (i + 1) xC) [tagT 16 4 x, H]) := by
      intro i
      orw_ [ev_restC_xC (by decide) (i + 1) hx' hH', ev_restC_xC (by decide) (i + 1) hx hH]
      have e1 : Thm env Δ (x =ₒ pair (fst x) (snd x)) := Thm.symm (by otype) hx (Obj.pair_fst_snd hx)
      have e2 : Thm env Δ (x' =ₒ pair (fst x') (snd x')) := Thm.symm (by otype) hx' (Obj.pair_fst_snd hx')
      orw_ [e1, e2, restT_succ_pair i (by otype) (by otype), restT_succ_pair i (by otype) (by otype), hsnd]
    have hcond : Thm env Δ (ev (eqz (fldC 1 xC) (numC (encName nm))) [tagT 16 4 x', H'] =ₒ
        ev (eqz (fldC 1 xC) (numC (encName nm))) [tagT 16 4 x, H]) := by
      orw_ [ev_eqz rfl hl', ev_eqz rfl hl, hF 0]; rw [ev_numC_ctx, ev_numC_ctx]; exact Thm.refl (by otype)
    let cond := ev (eqz (fldC 1 xC) (numC (encName nm))) [tagT 16 4 x, H]
    refine cases_zero_succ (Γ := Δ) (by otype : Tm env Δ cond) (by otype) ?_ ?_
    · ointro_c hz
      have hz1 : Thm env ((cond =ₒ zero) :: Δ) (ev (eqz (fldC 1 xC) (numC (encName nm))) [tagT 16 4 x.lift, H.lift] =ₒ zero) := by
        simpa only [cond, VExpr_lift_nr, obj_simp] using hz
      have hcond1 := hcond.weak (A := cond =ₒ zero); onorm_c at hcond1
      have hz1' : Thm env ((cond =ₒ zero) :: Δ) (ev (eqz (fldC 1 xC) (numC (encName nm))) [tagT 16 4 x'.lift, H'.lift] =ₒ zero) := by
        orw_ [hcond1, hz1]
      have h01 := h0.weak (A := cond =ₒ zero); onorm_c at h01
      simp only [constDFC] at h01 ⊢
      have hl1 : Tms env ((cond =ₒ zero) :: Δ) [tagT 16 4 x.lift, H.lift] := by otype
      have hl1' : Tms env ((cond =ₒ zero) :: Δ) [tagT 16 4 x'.lift, H'.lift] := by otype
      orw_ [ev_ifz_zero rfl hl1 hz1] at h01
      orw_ [ev_ifz_zero rfl hl1' hz1']
      simp only [constEntryC, constHdC] at h01 ⊢
      obtain ⟨c1, c23⟩ := andz_zero hl1 h01
      obtain ⟨c2, c34⟩ := andz_zero hl1 c23
      obtain ⟨c3, c45⟩ := andz_zero hl1 c34
      obtain ⟨c4, c56⟩ := andz_zero hl1 c45
      obtain ⟨c5, c6⟩ := andz_zero hl1 c56
      have hF1 : ∀ i, Thm env ((cond =ₒ zero) :: Δ)
          (ev (fldC (i + 1) xC) [tagT 16 4 x'.lift, H'.lift] =ₒ ev (fldC (i + 1) xC) [tagT 16 4 x.lift, H.lift]) := fun i => by
        have h := (hF i).weak (A := cond =ₒ zero); onorm_c at h; exact h
      have hR1 : ∀ i, Thm env ((cond =ₒ zero) :: Δ)
          (ev (restC (i + 1) xC) [tagT 16 4 x'.lift, H'.lift] =ₒ ev (restC (i + 1) xC) [tagT 16 4 x.lift, H.lift]) := fun i => by
        have h := (hR i).weak (A := cond =ₒ zero); onorm_c at h; exact h
      refine ev_andz_zero rfl hl1' ?_ (ev_andz_zero rfl hl1' ?_ (ev_andz_zero rfl hl1' ?_
        (ev_andz_zero rfl hl1' ?_ (ev_andz_zero rfl hl1' ?_ ?_))))
      · refine ev_eqz_of_eq hl1' ?_; rw [ev_numC_ctx]
        have h := eqz_zero hl1 c1; rw [ev_numC_ctx] at h; orw_ [hF1 1, h]
      · refine ev_eqz_of_eq hl1' ?_; rw [ev_numC_ctx]
        have h := eqz_zero hl1 c2; rw [ev_numC_ctx] at h
        orw_ [ev_lenAt_congr hl1 hl1' (hF1 2), h]
      · orw_ [ev_allAt_congr hl1 hl1' (hF1 2), c3]
      · orw_ [ev_allAt_congr hl1 hl1' (hR1 3), c4]
      · orw_ [ev_eqvAt_congr hl1 hl1' (hF1 2) (hR1 3), c5]
      · refine ev_eqz_of_eq hl1' ?_
        have h6 := eqz_zero hl1 c6
        have hj1 := hj.weak (A := cond =ₒ zero); onorm_c at hj1
        have hj1' := hj'.weak (A := cond =ₒ zero); onorm_c at hj1'
        have hJC1 : Thm env ((cond =ₒ zero) :: Δ) (ev jC [tagT 16 4 x.lift, H.lift] =ₒ judgT g.lift e1.lift e2.lift A.lift) := by
          orw_ [ev_jC_eq (by decide) (weakNat hx) (weakNat hH), hj1]
        have hJC1' : Thm env ((cond =ₒ zero) :: Δ) (ev jC [tagT 16 4 x'.lift, H'.lift] =ₒ judgT g'.lift e1.lift e2.lift A.lift) := by
          orw_ [ev_jC_eq (by decide) (weakNat hx') (weakNat hH'), hj1']
        obtain ⟨j0, _, _, _⟩ := tuple4 (weakNat hg) (weakNat he1) (weakNat he2) (weakNat hA)
          (x := judgT g.lift e1.lift e2.lift A.lift) rfl
        obtain ⟨j0', _, _, _⟩ := tuple4 (weakNat hg') (weakNat he1) (weakNat he2) (weakNat hA)
          (x := judgT g'.lift e1.lift e2.lift A.lift) rfl
        orw_ [hJC1, ev_judgC hl1, ev_fldC hl1, hJC1, j0] at h6
        obtain ⟨_, ee1, ee2, eA⟩ := judgT_inj (weakNat hg) (weakNat he1) (weakNat he2) (weakNat hA)
          (weakNat hg) (by otype) (by otype) (by otype) h6
        orw_ [hJC1', ev_judgC hl1', ev_fldC hl1', hJC1', j0',
          ev_tagC hl1', ev_tagC hl1', ev_cpair hl1', ev_cpair hl1',
          hF1 0, hF1 2, hR1 3, ev_tmplE_congr hl1 hl1' (hF1 2) ci.type,
          ee1, ee2, eA, ev_tagC hl1, ev_tagC hl1, ev_cpair hl1, ev_cpair hl1]
    · ointro_c; ointro_c hs
      let Δ2 := (cond.lift =ₒ S (.bvar 0)) :: nat :: Δ
      have wkT2 : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ2 (X.liftN 2 0) := fun hX => by
        have h := weakNat (B := cond.lift =ₒ S (.bvar 0)) (weakNat (B := nat) hX)
        simpa only [VExpr.lift, VExpr.liftN_liftN] using h
      have wkP2 : ∀ {P : VExpr}, Thm env Δ P → Thm env Δ2 (P.liftN 2 0) := fun hP => by
        have h := (hP.weak (A := nat)).weak (A := cond.lift =ₒ S (.bvar 0))
        simpa only [VExpr.lift, VExpr.liftN_liftN] using h
      have hs2 : Thm env Δ2
          (ev (eqz (fldC 1 xC) (numC (encName nm))) [tagT 16 4 (x.liftN 2 0), H.liftN 2 0] =ₒ S (.bvar 1)) := by
        have _h := hs; simp only [Δ2, cond, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
      have hcond2 : Thm env Δ2
          (ev (eqz (fldC 1 xC) (numC (encName nm))) [tagT 16 4 (x'.liftN 2 0), H'.liftN 2 0] =ₒ
           ev (eqz (fldC 1 xC) (numC (encName nm))) [tagT 16 4 (x.liftN 2 0), H.liftN 2 0]) := by
        have _h := wkP2 hcond; simp only [VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
      have hx2 := wkT2 hx; have hx'2 := wkT2 hx'; have hH2 := wkT2 hH; have hH'2 := wkT2 hH'
      have hl2 : Tms env Δ2 [tagT 16 4 (x.liftN 2 0), H.liftN 2 0] := by otype
      have hl2' : Tms env Δ2 [tagT 16 4 (x'.liftN 2 0), H'.liftN 2 0] := by otype
      have hs2' : Thm env Δ2
          (ev (eqz (fldC 1 xC) (numC (encName nm))) [tagT 16 4 (x'.liftN 2 0), H'.liftN 2 0] =ₒ S (.bvar 1)) :=
        Thm.trans (evTy hl2') (evTy hl2) (by otype) hcond2 hs2
      have h02 : Thm env Δ2 (ev (constDFC ((nm, ci) :: rest)) [tagT 16 4 (x.liftN 2 0), H.liftN 2 0] =ₒ zero) := by
        have _h := wkP2 h0; simp only [VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
      simp only [constDFC] at h02
      have h02' : Thm env Δ2 (ev (constDFC rest) [tagT 16 4 (x.liftN 2 0), H.liftN 2 0] =ₒ zero) :=
        Thm.trans (evTy hl2) (evTy hl2) Obj.zeroTy
          (Thm.symm (evTy hl2) (evTy hl2) (ev_ifz_succ rfl hl2 (by otype) hs2)) h02
      have hj2 := wkP2 hj; simp only [VExpr_lift_nr, obj_simp] at hj2; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hj2
      have hj2' := wkP2 hj'; simp only [VExpr_lift_nr, obj_simp] at hj2'; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hj2'
      have hsnd2 := wkP2 hsnd; simp only [VExpr_lift_nr, obj_simp] at hsnd2; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hsnd2
      have hres := ih hx2 hx'2 hH2 hH'2
        (wkT2 hg) (wkT2 hg') (wkT2 he1) (wkT2 he2) (wkT2 hA) hj2 hj2' hsnd2 h02'
      have hgoal : Thm env Δ2 (ev (ifz (eqz (fldC 1 xC) (numC (encName nm))) (constEntryC ci) (constDFC rest))
          [tagT 16 4 (x'.liftN 2 0), H'.liftN 2 0] =ₒ zero) :=
        Thm.trans (evTy hl2') (evTy hl2') Obj.zeroTy (ev_ifz_succ rfl hl2' (by otype) hs2') hres
      have _h := hgoal; simp only [Δ2, constDFC, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h

/-- Recontextualize any tag-4 (`constDF`) certificate `c` from `g` to `g'`. -/
theorem recontext_const_deriv {T : Tables} {c g g' e1 e2 A : VExpr}
    (hc : Tm env Γ c) (hg : Tm env Γ g) (hg' : Tm env Γ g')
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (htag : Thm env Γ (mod 16 c =ₒ lit 4))
    (hcert : Thm env Γ (certT T (fun _ => true) c =ₒ zero))
    (hleaf : Thm env Γ (leafT c =ₒ zero))
    (hj : Thm env Γ (jT c =ₒ judgT g e1 e2 A)) :
    Thm env Γ (BDeriv T g' e1 e2 A) := by
  generalize hx : div 16 c = x
  have hxT : Tm env Γ x := by subst hx; otype
  have hc_eq : Thm env Γ (c =ₒ tagT 16 4 x) := by
    subst hx; have h := tagT_decomp hc; orw_ [htag] at h; exact h
  have hcert_tag : Thm env Γ (ev (constDFC T.consts) [tagT 16 4 x, hist (certStep T (fun _ => true)) (tagT 16 4 x)] =ₒ zero) := by
    have h := hcert; orw_ [hc_eq, certT_eq (by otype)] at h
    have hst := ev_certStep_tagT (T := T) (R := fun _ => true) (t := 4) (by decide) hxT
      (by otype : Tm env Γ (hist (certStep T (fun _ => true)) (tagT 16 4 x)))
    rw [ite_eq_left rfl] at hst; orw_ [hst] at h; exact h
  have hleaf_tag : Thm env Γ (ev (le1At (fldC 3 xC)) [tagT 16 4 x, hist leafStep (tagT 16 4 x)] =ₒ zero) := by
    have h := hleaf; orw_ [hc_eq, leafT_eq (by otype)] at h
    have hst := ev_leafStep_tagT (t := 4) (by decide) hxT
      (by otype : Tm env Γ (hist leafStep (tagT 16 4 x)))
    orw_ [hst] at h; exact h
  have hj_x : Thm env Γ (fldT 0 x =ₒ judgT g e1 e2 A) := by rw [← hx]; exact hj
  generalize hx' : pair (judgT g' e1 e2 A) (snd x) = x'
  have hx'T : Tm env Γ x' := by subst hx'; otype
  have hsnd : Thm env Γ (snd x' =ₒ snd x) := by subst hx'; exact snd_pair (by otype) (by otype)
  have hj_x' : Thm env Γ (fldT 0 x' =ₒ judgT g' e1 e2 A) := by
    subst hx'; simp only [fldT, restT]; exact fst_pair (by otype) (by otype)
  refine BDeriv.intro hg' he1 he2 hA (by otype : Tm env Γ (tagT 16 4 x')) ?_ ?_ ?_
  · orw_ [certT_eq (by otype)]
    have hst := ev_certStep_tagT (T := T) (R := fun _ => true) (t := 4) (by decide) hx'T
      (by otype : Tm env Γ (hist (certStep T (fun _ => true)) (tagT 16 4 x')))
    rw [ite_eq_left rfl] at hst; orw_ [hst]; simp only [ruleC]
    exact ev_constDFC_recontext T.consts hxT hx'T (by otype) (by otype) hg hg' he1 he2 hA hj_x hj_x' hsnd hcert_tag
  · orw_ [leafT_eq (by otype)]
    have hst := ev_leafStep_tagT (t := 4) (by decide) hx'T
      (by otype : Tm env Γ (hist leafStep (tagT 16 4 x')))
    orw_ [hst]; simp only [leafRule]
    have hlL : Tms env Γ [tagT 16 4 x, hist leafStep (tagT 16 4 x)] := by otype
    have hlL' : Tms env Γ [tagT 16 4 x', hist leafStep (tagT 16 4 x')] := by otype
    have hF3 : Thm env Γ (ev (fldC 3 xC) [tagT 16 4 x', hist leafStep (tagT 16 4 x')] =ₒ
        ev (fldC 3 xC) [tagT 16 4 x, hist leafStep (tagT 16 4 x)]) := by
      orw_ [ev_fldC_xC (by decide) 3 hx'T (by otype), ev_fldC_xC (by decide) 3 hxT (by otype)]
      have e1 : Thm env Γ (x =ₒ pair (fst x) (snd x)) := Thm.symm (by otype) hxT (Obj.pair_fst_snd hxT)
      have e2 : Thm env Γ (x' =ₒ pair (fst x') (snd x')) := Thm.symm (by otype) hx'T (Obj.pair_fst_snd hx'T)
      orw_ [e1, e2, fldT_succ_pair 2 (by otype) (by otype), fldT_succ_pair 2 (by otype) (by otype), hsnd]
    orw_ [ev_le1At_congr hlL hlL' hF3, hleaf_tag]
  · subst hx'; exact jT_tag_pair (by decide) (by otype) (by otype)

/-- Tag-4 `liftT` invariance for tables whose constant types are closed (`ClosedN 0`). -/
theorem recontext_const_lift {T : Tables} (hcl : ∀ p ∈ T.consts, p.2.type.ClosedN 0)
    {c g g' e1 e2 A n k : VExpr}
    (hc : Tm env Γ c) (hg : Tm env Γ g) (hg' : Tm env Γ g')
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hn : Tm env Γ n) (hk : Tm env Γ k)
    (htag : Thm env Γ (mod 16 c =ₒ lit 4))
    (hcert : Thm env Γ (certT T (fun _ => true) c =ₒ zero))
    (hleaf : Thm env Γ (leafT c =ₒ zero))
    (hj : Thm env Γ (jT c =ₒ judgT g e1 e2 A)) :
    Thm env Γ (BDeriv T g' (liftT n e1 k) (liftT n e2 k) (liftT n A k)) := by
  have hd' := recontext_const_deriv hc hg hg' he1 he2 hA htag hcert hleaf hj
  generalize hx : div 16 c = x
  have hxT : Tm env Γ x := by subst hx; otype
  have hc_eq : Thm env Γ (c =ₒ tagT 16 4 x) := by
    subst hx; have h := tagT_decomp hc; orw_ [htag] at h; exact h
  have hcert_tag : Thm env Γ (ev (constDFC T.consts) [tagT 16 4 x, hist (certStep T (fun _ => true)) (tagT 16 4 x)] =ₒ zero) := by
    have h := hcert; orw_ [hc_eq, certT_eq (by otype)] at h
    have hst := ev_certStep_tagT (T := T) (R := fun _ => true) (t := 4) (by decide) hxT
      (by otype : Tm env Γ (hist (certStep T (fun _ => true)) (tagT 16 4 x)))
    rw [ite_eq_left rfl] at hst; orw_ [hst] at h; exact h
  have hj_x : Thm env Γ (fldT 0 x =ₒ judgT g e1 e2 A) := by rw [← hx]; exact hj
  refine constDFC_elim T.consts hxT (by otype) (by otype) hcert_tag fun nm ci hmem Δ' m _ hent wkT _ wkP => ?_
  have hx' := wkT hxT
  have hH' := wkT (by otype : Tm env Γ (hist (certStep T (fun _ => true)) (tagT 16 4 x)))
  have hl' : Tms env Δ' [tagT 16 4 (x.liftN m 0), (hist (certStep T (fun _ => true)) (tagT 16 4 x)).liftN m 0] := by otype
  simp only [constEntryC, constHdC] at hent
  obtain ⟨_, c23⟩ := andz_zero hl' hent
  obtain ⟨_, c34⟩ := andz_zero hl' c23
  obtain ⟨_, c45⟩ := andz_zero hl' c34
  obtain ⟨_, c56⟩ := andz_zero hl' c45
  obtain ⟨_, c6⟩ := andz_zero hl' c56
  have h6 := eqz_zero hl' c6
  have hj1 := wkP hj_x; simp only [obj_simp] at hj1
  have hg1 := wkT hg; have he11 := wkT he1; have he21 := wkT he2; have hA1 := wkT hA
  have hJC : Thm env Δ' (ev jC [tagT 16 4 (x.liftN m 0), (hist (certStep T (fun _ => true)) (tagT 16 4 x)).liftN m 0] =ₒ
      judgT (g.liftN m 0) (e1.liftN m 0) (e2.liftN m 0) (A.liftN m 0)) := by
    have he := ev_jC_eq (t := 4) (by decide) hx' hH'
    exact Thm.trans (evTy hl') (by otype) (by otype) he hj1
  obtain ⟨j0, _, _, _⟩ := tuple4 (wkT hg) (wkT he1) (wkT he2) (wkT hA)
    (x := judgT (g.liftN m 0) (e1.liftN m 0) (e2.liftN m 0) (A.liftN m 0)) rfl
  have hJC_n := hJC; simp only [tagT, hist, obj_simp] at hJC_n
  have hevJ := ev_judgC hl' (p := fldC 0 jC) (q := tagC 7 2 ((fldC 1 xC).cpair (fldC 3 xC)))
    (r := tagC 7 2 ((fldC 1 xC).cpair (restC 4 xC))) (s := tmplE (fldC 3 xC) ci.type)
  simp only [tagT, hist, obj_simp] at hevJ
  have hevF := ev_fldC hl' (i := 0) (p := jC); simp only [tagT, hist, obj_simp] at hevF
  have hevT1 := ev_tagC (k := 7) (t := 2) (f := (fldC 1 xC).cpair (fldC 3 xC)) hl'; simp only [tagT, hist, obj_simp] at hevT1
  have hevT2 := ev_tagC (k := 7) (t := 2) (f := (fldC 1 xC).cpair (restC 4 xC)) hl'; simp only [tagT, hist, obj_simp] at hevT2
  simp only [tagT, hist, obj_simp] at h6
  orw_ [hJC_n, hevJ, hevF, hJC_n, j0, hevT1, hevT2] at h6
  obtain ⟨_, ee1, ee2, eA⟩ := judgT_inj (wkT hg) (wkT he1) (wkT he2) (wkT hA)
    (wkT hg) (by otype) (by otype) (by otype) h6
  have hn1 := wkT hn; have hk1 := wkT hk
  have hle1 : Thm env Δ' (liftT (n.liftN m 0) (e1.liftN m 0) (k.liftN m 0) =ₒ e1.liftN m 0) := by
    orw_ [ee1, liftT_const]
  have hle2 : Thm env Δ' (liftT (n.liftN m 0) (e2.liftN m 0) (k.liftN m 0) =ₒ e2.liftN m 0) := by
    orw_ [ee2, liftT_const]
  have hlA : Thm env Δ' (liftT (n.liftN m 0) (A.liftN m 0) (k.liftN m 0) =ₒ A.liftN m 0) := by
    have ht := liftT_tmplE (L := fldC 3 xC) hl' ci.type 0 (hcl (nm, ci) hmem) hn1 hk1 (zero_le hk1)
    simp only [tagT, hist, obj_simp] at ht
    orw_ [eA, ht]
  have hd1 := wkP hd'; simp only [VExpr_lift_nr, obj_simp] at hd1
  rw [BDeriv_liftN, liftT_liftN, liftT_liftN, liftT_liftN]
  exact BDeriv.congr (wkT hg') (wkT hg') (wkT he1) (by otype) (wkT he2) (by otype) (wkT hA) (by otype)
    (Thm.refl (wkT hg')) (Thm.symm (by otype) (wkT he1) hle1)
    (Thm.symm (by otype) (wkT he2) hle2) (Thm.symm (by otype) (wkT hA) hlA) hd1

/-- Tag-4 `instT` invariance for tables whose constant types are closed (`ClosedN 0`). -/
theorem recontext_const_inst {T : Tables} (hcl : ∀ p ∈ T.consts, p.2.type.ClosedN 0)
    {c g g' e1 e2 A a k : VExpr}
    (hc : Tm env Γ c) (hg : Tm env Γ g) (hg' : Tm env Γ g')
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (ha : Tm env Γ a) (hk : Tm env Γ k)
    (htag : Thm env Γ (mod 16 c =ₒ lit 4))
    (hcert : Thm env Γ (certT T (fun _ => true) c =ₒ zero))
    (hleaf : Thm env Γ (leafT c =ₒ zero))
    (hj : Thm env Γ (jT c =ₒ judgT g e1 e2 A)) :
    Thm env Γ (BDeriv T g' (instT e1 a k) (instT e2 a k) (instT A a k)) := by
  have hd' := recontext_const_deriv hc hg hg' he1 he2 hA htag hcert hleaf hj
  generalize hx : div 16 c = x
  have hxT : Tm env Γ x := by subst hx; otype
  have hc_eq : Thm env Γ (c =ₒ tagT 16 4 x) := by
    subst hx; have h := tagT_decomp hc; orw_ [htag] at h; exact h
  have hcert_tag : Thm env Γ (ev (constDFC T.consts) [tagT 16 4 x, hist (certStep T (fun _ => true)) (tagT 16 4 x)] =ₒ zero) := by
    have h := hcert; orw_ [hc_eq, certT_eq (by otype)] at h
    have hst := ev_certStep_tagT (T := T) (R := fun _ => true) (t := 4) (by decide) hxT
      (by otype : Tm env Γ (hist (certStep T (fun _ => true)) (tagT 16 4 x)))
    rw [ite_eq_left rfl] at hst; orw_ [hst] at h; exact h
  have hj_x : Thm env Γ (fldT 0 x =ₒ judgT g e1 e2 A) := by rw [← hx]; exact hj
  refine constDFC_elim T.consts hxT (by otype) (by otype) hcert_tag fun nm ci hmem Δ' m _ hent wkT _ wkP => ?_
  have hx' := wkT hxT
  have hH' := wkT (by otype : Tm env Γ (hist (certStep T (fun _ => true)) (tagT 16 4 x)))
  have hl' : Tms env Δ' [tagT 16 4 (x.liftN m 0), (hist (certStep T (fun _ => true)) (tagT 16 4 x)).liftN m 0] := by otype
  simp only [constEntryC, constHdC] at hent
  obtain ⟨_, c23⟩ := andz_zero hl' hent
  obtain ⟨_, c34⟩ := andz_zero hl' c23
  obtain ⟨_, c45⟩ := andz_zero hl' c34
  obtain ⟨_, c56⟩ := andz_zero hl' c45
  obtain ⟨_, c6⟩ := andz_zero hl' c56
  have h6 := eqz_zero hl' c6
  have hj1 := wkP hj_x; simp only [obj_simp] at hj1
  have hg1 := wkT hg; have he11 := wkT he1; have he21 := wkT he2; have hA1 := wkT hA
  have hJC : Thm env Δ' (ev jC [tagT 16 4 (x.liftN m 0), (hist (certStep T (fun _ => true)) (tagT 16 4 x)).liftN m 0] =ₒ
      judgT (g.liftN m 0) (e1.liftN m 0) (e2.liftN m 0) (A.liftN m 0)) := by
    have he := ev_jC_eq (t := 4) (by decide) hx' hH'
    exact Thm.trans (evTy hl') (by otype) (by otype) he hj1
  obtain ⟨j0, _, _, _⟩ := tuple4 (wkT hg) (wkT he1) (wkT he2) (wkT hA)
    (x := judgT (g.liftN m 0) (e1.liftN m 0) (e2.liftN m 0) (A.liftN m 0)) rfl
  have hJC_n := hJC; simp only [tagT, hist, obj_simp] at hJC_n
  have hevJ := ev_judgC hl' (p := fldC 0 jC) (q := tagC 7 2 ((fldC 1 xC).cpair (fldC 3 xC)))
    (r := tagC 7 2 ((fldC 1 xC).cpair (restC 4 xC))) (s := tmplE (fldC 3 xC) ci.type)
  simp only [tagT, hist, obj_simp] at hevJ
  have hevF := ev_fldC hl' (i := 0) (p := jC); simp only [tagT, hist, obj_simp] at hevF
  have hevT1 := ev_tagC (k := 7) (t := 2) (f := (fldC 1 xC).cpair (fldC 3 xC)) hl'; simp only [tagT, hist, obj_simp] at hevT1
  have hevT2 := ev_tagC (k := 7) (t := 2) (f := (fldC 1 xC).cpair (restC 4 xC)) hl'; simp only [tagT, hist, obj_simp] at hevT2
  simp only [tagT, hist, obj_simp] at h6
  orw_ [hJC_n, hevJ, hevF, hJC_n, j0, hevT1, hevT2] at h6
  obtain ⟨_, ee1, ee2, eA⟩ := judgT_inj (wkT hg) (wkT he1) (wkT he2) (wkT hA)
    (wkT hg) (by otype) (by otype) (by otype) h6
  have ha1 := wkT ha; have hk1 := wkT hk
  have hie1 : Thm env Δ' (instT (e1.liftN m 0) (a.liftN m 0) (k.liftN m 0) =ₒ e1.liftN m 0) := by
    orw_ [ee1, instT_const]
  have hie2 : Thm env Δ' (instT (e2.liftN m 0) (a.liftN m 0) (k.liftN m 0) =ₒ e2.liftN m 0) := by
    orw_ [ee2, instT_const]
  have hiA : Thm env Δ' (instT (A.liftN m 0) (a.liftN m 0) (k.liftN m 0) =ₒ A.liftN m 0) := by
    have ht := instT_tmplE (L := fldC 3 xC) hl' ci.type 0 (hcl (nm, ci) hmem) ha1 hk1 (zero_le hk1)
    simp only [tagT, hist, obj_simp] at ht
    orw_ [eA, ht]
  have hd1 := wkP hd'; simp only [VExpr_lift_nr, obj_simp] at hd1
  rw [BDeriv_liftN, instT_liftN, instT_liftN, instT_liftN]
  exact BDeriv.congr (wkT hg') (wkT hg') (wkT he1) (by otype) (wkT he2) (by otype) (wkT hA) (by otype)
    (Thm.refl (wkT hg')) (Thm.symm (by otype) (wkT he1) hie1)
    (Thm.symm (by otype) (wkT he2) hie2) (Thm.symm (by otype) (wkT hA) hiA) hd1

/-- Helper: `ev (extraC rules) [tagT 16 12 x, H] = 0 → ev (extraC rules) [tagT 16 12 x', H'] = 0`. -/
theorem ev_extraC_recontext (rules : List VDefEq) :
    ∀ {Δ : List VExpr} {x x' H H' g g' e1 e2 A : VExpr},
      Tm env Δ x → Tm env Δ x' → Tm env Δ H → Tm env Δ H' →
      Tm env Δ g → Tm env Δ g' → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      Thm env Δ (fldT 0 x =ₒ judgT g e1 e2 A) →
      Thm env Δ (fldT 0 x' =ₒ judgT g' e1 e2 A) →
      Thm env Δ (snd x' =ₒ snd x) →
      Thm env Δ (ev (extraC rules) [tagT 16 12 x, H] =ₒ zero) →
      Thm env Δ (ev (extraC rules) [tagT 16 12 x', H'] =ₒ zero) := by
  induction rules with
  | nil => intro Δ x x' H H' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0; simp only [extraC] at h0 ⊢; exact h0
  | cons d rest ih =>
    intro Δ x x' H H' g g' e1 e2 A hx hx' hH hH' hg hg' he1 he2 hA hj hj' hsnd h0
    have hl : Tms env Δ [tagT 16 12 x, H] := by otype
    have hl' : Tms env Δ [tagT 16 12 x', H'] := by otype
    have hF1 : Thm env Δ (ev (fldC 1 xC) [tagT 16 12 x', H'] =ₒ ev (fldC 1 xC) [tagT 16 12 x, H]) := by
      orw_ [ev_fldC_xC (by decide) 1 hx' hH', ev_fldC_xC (by decide) 1 hx hH]
      have e1 : Thm env Δ (x =ₒ pair (fst x) (snd x)) := Thm.symm (by otype) hx (Obj.pair_fst_snd hx)
      have e2 : Thm env Δ (x' =ₒ pair (fst x') (snd x')) := Thm.symm (by otype) hx' (Obj.pair_fst_snd hx')
      orw_ [e1, e2, fldT_succ_pair 0 (by otype) (by otype), fldT_succ_pair 0 (by otype) (by otype), hsnd]
    have hR2 : Thm env Δ (ev (restC 2 xC) [tagT 16 12 x', H'] =ₒ ev (restC 2 xC) [tagT 16 12 x, H]) := by
      orw_ [ev_restC_xC (by decide) 2 hx' hH', ev_restC_xC (by decide) 2 hx hH]
      have e1 : Thm env Δ (x =ₒ pair (fst x) (snd x)) := Thm.symm (by otype) hx (Obj.pair_fst_snd hx)
      have e2 : Thm env Δ (x' =ₒ pair (fst x') (snd x')) := Thm.symm (by otype) hx' (Obj.pair_fst_snd hx')
      orw_ [e1, e2, restT_succ_pair 1 (by otype) (by otype), restT_succ_pair 1 (by otype) (by otype), hsnd]
    have hcond : Thm env Δ (ev (eqz (fldC 1 xC) (numC (encDefEq d))) [tagT 16 12 x', H'] =ₒ
        ev (eqz (fldC 1 xC) (numC (encDefEq d))) [tagT 16 12 x, H]) := by
      orw_ [ev_eqz rfl hl', ev_eqz rfl hl, hF1]; rw [ev_numC_ctx, ev_numC_ctx]; exact Thm.refl (by otype)
    let cond := ev (eqz (fldC 1 xC) (numC (encDefEq d))) [tagT 16 12 x, H]
    refine cases_zero_succ (Γ := Δ) (by otype : Tm env Δ cond) (by otype) ?_ ?_
    · ointro_c hz
      have hz1 : Thm env ((cond =ₒ zero) :: Δ) (ev (eqz (fldC 1 xC) (numC (encDefEq d))) [tagT 16 12 x.lift, H.lift] =ₒ zero) := by
        simpa only [cond, VExpr_lift_nr, obj_simp] using hz
      have hcond1 := hcond.weak (A := cond =ₒ zero); onorm_c at hcond1
      have hz1' : Thm env ((cond =ₒ zero) :: Δ) (ev (eqz (fldC 1 xC) (numC (encDefEq d))) [tagT 16 12 x'.lift, H'.lift] =ₒ zero) := by
        orw_ [hcond1, hz1]
      have h01 := h0.weak (A := cond =ₒ zero); onorm_c at h01
      simp only [extraC] at h01 ⊢
      have hl1 : Tms env ((cond =ₒ zero) :: Δ) [tagT 16 12 x.lift, H.lift] := by otype
      have hl1' : Tms env ((cond =ₒ zero) :: Δ) [tagT 16 12 x'.lift, H'.lift] := by otype
      orw_ [ev_ifz_zero rfl hl1 hz1] at h01
      orw_ [ev_ifz_zero rfl hl1' hz1']
      simp only [extraEntryC] at h01 ⊢
      obtain ⟨c1, c23⟩ := andz_zero hl1 h01
      obtain ⟨c2, c3⟩ := andz_zero hl1 c23
      have hR2w := hR2.weak (A := cond =ₒ zero); onorm_c at hR2w
      refine ev_andz_zero rfl hl1' ?_ (ev_andz_zero rfl hl1' ?_ ?_)
      · refine ev_eqz_of_eq hl1' ?_; rw [ev_numC_ctx]
        have h := eqz_zero hl1 c1; rw [ev_numC_ctx] at h
        orw_ [ev_lenAt_congr hl1 hl1' hR2w, h]
      · orw_ [ev_allAt_congr hl1 hl1' hR2w, c2]
      · refine ev_eqz_of_eq hl1' ?_
        have h3 := eqz_zero hl1 c3
        have hj1 := hj.weak (A := cond =ₒ zero); onorm_c at hj1
        have hj1' := hj'.weak (A := cond =ₒ zero); onorm_c at hj1'
        have hJC1 : Thm env ((cond =ₒ zero) :: Δ) (ev jC [tagT 16 12 x.lift, H.lift] =ₒ judgT g.lift e1.lift e2.lift A.lift) := by
          orw_ [ev_jC_eq (by decide) (weakNat hx) (weakNat hH), hj1]
        have hJC1' : Thm env ((cond =ₒ zero) :: Δ) (ev jC [tagT 16 12 x'.lift, H'.lift] =ₒ judgT g'.lift e1.lift e2.lift A.lift) := by
          orw_ [ev_jC_eq (by decide) (weakNat hx') (weakNat hH'), hj1']
        obtain ⟨j0, _, _, _⟩ := tuple4 (weakNat hg) (weakNat he1) (weakNat he2) (weakNat hA)
          (x := judgT g.lift e1.lift e2.lift A.lift) rfl
        obtain ⟨j0', _, _, _⟩ := tuple4 (weakNat hg') (weakNat he1) (weakNat he2) (weakNat hA)
          (x := judgT g'.lift e1.lift e2.lift A.lift) rfl
        orw_ [hJC1, ev_judgC hl1, ev_fldC hl1, hJC1, j0] at h3
        obtain ⟨_, ee1, ee2, eA⟩ := judgT_inj (weakNat hg) (weakNat he1) (weakNat he2) (weakNat hA)
          (weakNat hg) (by otype) (by otype) (by otype) h3
        orw_ [hJC1', ev_judgC hl1', ev_fldC hl1', hJC1', j0',
          ev_tmplE_congr hl1 hl1' hR2w d.lhs, ev_tmplE_congr hl1 hl1' hR2w d.rhs,
          ev_tmplE_congr hl1 hl1' hR2w d.type, ee1, ee2, eA]
    · ointro_c; ointro_c hs
      let Δ2 := (cond.lift =ₒ S (.bvar 0)) :: nat :: Δ
      have wkT2 : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ2 (X.liftN 2 0) := fun hX => by
        have h := weakNat (B := cond.lift =ₒ S (.bvar 0)) (weakNat (B := nat) hX)
        simpa only [VExpr.lift, VExpr.liftN_liftN] using h
      have wkP2 : ∀ {P : VExpr}, Thm env Δ P → Thm env Δ2 (P.liftN 2 0) := fun hP => by
        have h := (hP.weak (A := nat)).weak (A := cond.lift =ₒ S (.bvar 0))
        simpa only [VExpr.lift, VExpr.liftN_liftN] using h
      have hs2 : Thm env Δ2
          (ev (eqz (fldC 1 xC) (numC (encDefEq d))) [tagT 16 12 (x.liftN 2 0), H.liftN 2 0] =ₒ S (.bvar 1)) := by
        have _h := hs; simp only [Δ2, cond, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
      have hcond2 : Thm env Δ2
          (ev (eqz (fldC 1 xC) (numC (encDefEq d))) [tagT 16 12 (x'.liftN 2 0), H'.liftN 2 0] =ₒ
           ev (eqz (fldC 1 xC) (numC (encDefEq d))) [tagT 16 12 (x.liftN 2 0), H.liftN 2 0]) := by
        have _h := wkP2 hcond; simp only [VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
      have hx2 := wkT2 hx; have hx'2 := wkT2 hx'; have hH2 := wkT2 hH; have hH'2 := wkT2 hH'
      have hl2 : Tms env Δ2 [tagT 16 12 (x.liftN 2 0), H.liftN 2 0] := by otype
      have hl2' : Tms env Δ2 [tagT 16 12 (x'.liftN 2 0), H'.liftN 2 0] := by otype
      have hs2' : Thm env Δ2
          (ev (eqz (fldC 1 xC) (numC (encDefEq d))) [tagT 16 12 (x'.liftN 2 0), H'.liftN 2 0] =ₒ S (.bvar 1)) :=
        Thm.trans (evTy hl2') (evTy hl2) (by otype) hcond2 hs2
      have h02 : Thm env Δ2 (ev (extraC (d :: rest)) [tagT 16 12 (x.liftN 2 0), H.liftN 2 0] =ₒ zero) := by
        have _h := wkP2 h0; simp only [VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
      simp only [extraC] at h02
      have h02' : Thm env Δ2 (ev (extraC rest) [tagT 16 12 (x.liftN 2 0), H.liftN 2 0] =ₒ zero) :=
        Thm.trans (evTy hl2) (evTy hl2) Obj.zeroTy
          (Thm.symm (evTy hl2) (evTy hl2) (ev_ifz_succ rfl hl2 (by otype) hs2)) h02
      have hj2 := wkP2 hj; simp only [VExpr_lift_nr, obj_simp] at hj2; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hj2
      have hj2' := wkP2 hj'; simp only [VExpr_lift_nr, obj_simp] at hj2'; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hj2'
      have hsnd2 := wkP2 hsnd; simp only [VExpr_lift_nr, obj_simp] at hsnd2; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hsnd2
      have hres := ih hx2 hx'2 hH2 hH'2
        (wkT2 hg) (wkT2 hg') (wkT2 he1) (wkT2 he2) (wkT2 hA) hj2 hj2' hsnd2 h02'
      have hgoal : Thm env Δ2 (ev (ifz (eqz (fldC 1 xC) (numC (encDefEq d))) (extraEntryC d) (extraC rest))
          [tagT 16 12 (x'.liftN 2 0), H'.liftN 2 0] =ₒ zero) :=
        Thm.trans (evTy hl2') (evTy hl2') Obj.zeroTy (ev_ifz_succ rfl hl2' (by otype) hs2') hres
      have _h := hgoal; simp only [Δ2, extraC, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h

/-- Recontextualize any tag-12 (`extra`) certificate `c` from `g` to `g'`. -/
theorem recontext_extra_deriv {T : Tables} {c g g' e1 e2 A : VExpr}
    (hc : Tm env Γ c) (hg : Tm env Γ g) (hg' : Tm env Γ g')
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (htag : Thm env Γ (mod 16 c =ₒ lit 12))
    (hcert : Thm env Γ (certT T (fun _ => true) c =ₒ zero))
    (hleaf : Thm env Γ (leafT c =ₒ zero))
    (hj : Thm env Γ (jT c =ₒ judgT g e1 e2 A)) :
    Thm env Γ (BDeriv T g' e1 e2 A) := by
  generalize hx : div 16 c = x
  have hxT : Tm env Γ x := by subst hx; otype
  have hc_eq : Thm env Γ (c =ₒ tagT 16 12 x) := by
    subst hx; have h := tagT_decomp hc; orw_ [htag] at h; exact h
  have hcert_tag : Thm env Γ (ev (extraC T.rules) [tagT 16 12 x, hist (certStep T (fun _ => true)) (tagT 16 12 x)] =ₒ zero) := by
    have h := hcert; orw_ [hc_eq, certT_eq (by otype)] at h
    have hst := ev_certStep_tagT (T := T) (R := fun _ => true) (t := 12) (by decide) hxT
      (by otype : Tm env Γ (hist (certStep T (fun _ => true)) (tagT 16 12 x)))
    rw [ite_eq_left rfl] at hst; orw_ [hst] at h; exact h
  have hleaf_tag : Thm env Γ (ev (le1At (restC 2 xC)) [tagT 16 12 x, hist leafStep (tagT 16 12 x)] =ₒ zero) := by
    have h := hleaf; orw_ [hc_eq, leafT_eq (by otype)] at h
    have hst := ev_leafStep_tagT (t := 12) (by decide) hxT
      (by otype : Tm env Γ (hist leafStep (tagT 16 12 x)))
    orw_ [hst] at h; exact h
  have hj_x : Thm env Γ (fldT 0 x =ₒ judgT g e1 e2 A) := by rw [← hx]; exact hj
  generalize hx' : pair (judgT g' e1 e2 A) (snd x) = x'
  have hx'T : Tm env Γ x' := by subst hx'; otype
  have hsnd : Thm env Γ (snd x' =ₒ snd x) := by subst hx'; exact snd_pair (by otype) (by otype)
  have hj_x' : Thm env Γ (fldT 0 x' =ₒ judgT g' e1 e2 A) := by
    subst hx'; simp only [fldT, restT]; exact fst_pair (by otype) (by otype)
  refine BDeriv.intro hg' he1 he2 hA (by otype : Tm env Γ (tagT 16 12 x')) ?_ ?_ ?_
  · orw_ [certT_eq (by otype)]
    have hst := ev_certStep_tagT (T := T) (R := fun _ => true) (t := 12) (by decide) hx'T
      (by otype : Tm env Γ (hist (certStep T (fun _ => true)) (tagT 16 12 x')))
    rw [ite_eq_left rfl] at hst; orw_ [hst]; simp only [ruleC]
    exact ev_extraC_recontext T.rules hxT hx'T (by otype) (by otype) hg hg' he1 he2 hA hj_x hj_x' hsnd hcert_tag
  · orw_ [leafT_eq (by otype)]
    have hst := ev_leafStep_tagT (t := 12) (by decide) hx'T
      (by otype : Tm env Γ (hist leafStep (tagT 16 12 x')))
    orw_ [hst]; simp only [leafRule]
    have hlL : Tms env Γ [tagT 16 12 x, hist leafStep (tagT 16 12 x)] := by otype
    have hlL' : Tms env Γ [tagT 16 12 x', hist leafStep (tagT 16 12 x')] := by otype
    have hR2 : Thm env Γ (ev (restC 2 xC) [tagT 16 12 x', hist leafStep (tagT 16 12 x')] =ₒ
        ev (restC 2 xC) [tagT 16 12 x, hist leafStep (tagT 16 12 x)]) := by
      orw_ [ev_restC_xC (by decide) 2 hx'T (by otype), ev_restC_xC (by decide) 2 hxT (by otype)]
      have e1 : Thm env Γ (x =ₒ pair (fst x) (snd x)) := Thm.symm (by otype) hxT (Obj.pair_fst_snd hxT)
      have e2 : Thm env Γ (x' =ₒ pair (fst x') (snd x')) := Thm.symm (by otype) hx'T (Obj.pair_fst_snd hx'T)
      orw_ [e1, e2, restT_succ_pair 1 (by otype) (by otype), restT_succ_pair 1 (by otype) (by otype), hsnd]
    orw_ [ev_le1At_congr hlL hlL' hR2, hleaf_tag]
  · subst hx'; exact jT_tag_pair (by decide) (by otype) (by otype)

/-- Tag-12 `liftT` invariance for tables whose extra rules are closed (`ClosedN 0`). -/
theorem recontext_extra_lift {T : Tables}
    (hcl : ∀ d ∈ T.rules, d.lhs.ClosedN 0 ∧ d.rhs.ClosedN 0 ∧ d.type.ClosedN 0)
    {c g g' e1 e2 A n k : VExpr}
    (hc : Tm env Γ c) (hg : Tm env Γ g) (hg' : Tm env Γ g')
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hn : Tm env Γ n) (hk : Tm env Γ k)
    (htag : Thm env Γ (mod 16 c =ₒ lit 12))
    (hcert : Thm env Γ (certT T (fun _ => true) c =ₒ zero))
    (hleaf : Thm env Γ (leafT c =ₒ zero))
    (hj : Thm env Γ (jT c =ₒ judgT g e1 e2 A)) :
    Thm env Γ (BDeriv T g' (liftT n e1 k) (liftT n e2 k) (liftT n A k)) := by
  have hd' := recontext_extra_deriv hc hg hg' he1 he2 hA htag hcert hleaf hj
  generalize hx : div 16 c = x
  have hxT : Tm env Γ x := by subst hx; otype
  have hc_eq : Thm env Γ (c =ₒ tagT 16 12 x) := by
    subst hx; have h := tagT_decomp hc; orw_ [htag] at h; exact h
  have hcert_tag : Thm env Γ (ev (extraC T.rules) [tagT 16 12 x, hist (certStep T (fun _ => true)) (tagT 16 12 x)] =ₒ zero) := by
    have h := hcert; orw_ [hc_eq, certT_eq (by otype)] at h
    have hst := ev_certStep_tagT (T := T) (R := fun _ => true) (t := 12) (by decide) hxT
      (by otype : Tm env Γ (hist (certStep T (fun _ => true)) (tagT 16 12 x)))
    rw [ite_eq_left rfl] at hst; orw_ [hst] at h; exact h
  have hj_x : Thm env Γ (fldT 0 x =ₒ judgT g e1 e2 A) := by rw [← hx]; exact hj
  refine extraC_elim T.rules hxT (by otype) (by otype) hcert_tag fun d hmem Δ' m _ hent wkT _ wkP => ?_
  have hx' := wkT hxT
  have hH' := wkT (by otype : Tm env Γ (hist (certStep T (fun _ => true)) (tagT 16 12 x)))
  have hl' : Tms env Δ' [tagT 16 12 (x.liftN m 0), (hist (certStep T (fun _ => true)) (tagT 16 12 x)).liftN m 0] := by otype
  simp only [extraEntryC] at hent
  obtain ⟨_, c23⟩ := andz_zero hl' hent
  obtain ⟨_, c3⟩ := andz_zero hl' c23
  have h3 := eqz_zero hl' c3
  have hj1 := wkP hj_x; simp only [obj_simp] at hj1
  have hg1 := wkT hg; have he11 := wkT he1; have he21 := wkT he2; have hA1 := wkT hA
  have hJC : Thm env Δ' (ev jC [tagT 16 12 (x.liftN m 0), (hist (certStep T (fun _ => true)) (tagT 16 12 x)).liftN m 0] =ₒ
      judgT (g.liftN m 0) (e1.liftN m 0) (e2.liftN m 0) (A.liftN m 0)) := by
    have he := ev_jC_eq (t := 12) (by decide) hx' hH'
    exact Thm.trans (evTy hl') (by otype) (by otype) he hj1
  obtain ⟨j0, _, _, _⟩ := tuple4 (wkT hg) (wkT he1) (wkT he2) (wkT hA)
    (x := judgT (g.liftN m 0) (e1.liftN m 0) (e2.liftN m 0) (A.liftN m 0)) rfl
  have hJC_n := hJC; simp only [tagT, hist, obj_simp] at hJC_n
  have hevJ := ev_judgC hl' (p := fldC 0 jC) (q := tmplE (restC 2 xC) d.lhs)
    (r := tmplE (restC 2 xC) d.rhs) (s := tmplE (restC 2 xC) d.type)
  simp only [tagT, hist, obj_simp] at hevJ
  have hevF := ev_fldC hl' (i := 0) (p := jC); simp only [tagT, hist, obj_simp] at hevF
  simp only [tagT, hist, obj_simp] at h3
  orw_ [hJC_n, hevJ, hevF, hJC_n, j0] at h3
  obtain ⟨_, ee1, ee2, eA⟩ := judgT_inj (wkT hg) (wkT he1) (wkT he2) (wkT hA)
    (wkT hg) (by otype) (by otype) (by otype) h3
  have ⟨hlhs, hrhs, hty⟩ := hcl d hmem
  have hn1 := wkT hn; have hk1 := wkT hk
  have hle1 : Thm env Δ' (liftT (n.liftN m 0) (e1.liftN m 0) (k.liftN m 0) =ₒ e1.liftN m 0) := by
    have ht := liftT_tmplE (L := restC 2 xC) hl' d.lhs 0 hlhs hn1 hk1 (zero_le hk1); simp only [tagT, hist, obj_simp] at ht; orw_ [ee1, ht]
  have hle2 : Thm env Δ' (liftT (n.liftN m 0) (e2.liftN m 0) (k.liftN m 0) =ₒ e2.liftN m 0) := by
    have ht := liftT_tmplE (L := restC 2 xC) hl' d.rhs 0 hrhs hn1 hk1 (zero_le hk1); simp only [tagT, hist, obj_simp] at ht; orw_ [ee2, ht]
  have hlA : Thm env Δ' (liftT (n.liftN m 0) (A.liftN m 0) (k.liftN m 0) =ₒ A.liftN m 0) := by
    have ht := liftT_tmplE (L := restC 2 xC) hl' d.type 0 hty hn1 hk1 (zero_le hk1); simp only [tagT, hist, obj_simp] at ht; orw_ [eA, ht]
  have hd1 := wkP hd'; simp only [VExpr_lift_nr, obj_simp] at hd1
  rw [BDeriv_liftN, liftT_liftN, liftT_liftN, liftT_liftN]
  exact BDeriv.congr (wkT hg') (wkT hg') (wkT he1) (by otype) (wkT he2) (by otype) (wkT hA) (by otype)
    (Thm.refl (wkT hg')) (Thm.symm (by otype) (wkT he1) hle1)
    (Thm.symm (by otype) (wkT he2) hle2) (Thm.symm (by otype) (wkT hA) hlA) hd1

/-- Tag-12 `instT` invariance for tables whose extra rules are closed (`ClosedN 0`). -/
theorem recontext_extra_inst {T : Tables}
    (hcl : ∀ d ∈ T.rules, d.lhs.ClosedN 0 ∧ d.rhs.ClosedN 0 ∧ d.type.ClosedN 0)
    {c g g' e1 e2 A a k : VExpr}
    (hc : Tm env Γ c) (hg : Tm env Γ g) (hg' : Tm env Γ g')
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (ha : Tm env Γ a) (hk : Tm env Γ k)
    (htag : Thm env Γ (mod 16 c =ₒ lit 12))
    (hcert : Thm env Γ (certT T (fun _ => true) c =ₒ zero))
    (hleaf : Thm env Γ (leafT c =ₒ zero))
    (hj : Thm env Γ (jT c =ₒ judgT g e1 e2 A)) :
    Thm env Γ (BDeriv T g' (instT e1 a k) (instT e2 a k) (instT A a k)) := by
  have hd' := recontext_extra_deriv hc hg hg' he1 he2 hA htag hcert hleaf hj
  generalize hx : div 16 c = x
  have hxT : Tm env Γ x := by subst hx; otype
  have hc_eq : Thm env Γ (c =ₒ tagT 16 12 x) := by
    subst hx; have h := tagT_decomp hc; orw_ [htag] at h; exact h
  have hcert_tag : Thm env Γ (ev (extraC T.rules) [tagT 16 12 x, hist (certStep T (fun _ => true)) (tagT 16 12 x)] =ₒ zero) := by
    have h := hcert; orw_ [hc_eq, certT_eq (by otype)] at h
    have hst := ev_certStep_tagT (T := T) (R := fun _ => true) (t := 12) (by decide) hxT
      (by otype : Tm env Γ (hist (certStep T (fun _ => true)) (tagT 16 12 x)))
    rw [ite_eq_left rfl] at hst; orw_ [hst] at h; exact h
  have hj_x : Thm env Γ (fldT 0 x =ₒ judgT g e1 e2 A) := by rw [← hx]; exact hj
  refine extraC_elim T.rules hxT (by otype) (by otype) hcert_tag fun d hmem Δ' m _ hent wkT _ wkP => ?_
  have hx' := wkT hxT
  have hH' := wkT (by otype : Tm env Γ (hist (certStep T (fun _ => true)) (tagT 16 12 x)))
  have hl' : Tms env Δ' [tagT 16 12 (x.liftN m 0), (hist (certStep T (fun _ => true)) (tagT 16 12 x)).liftN m 0] := by otype
  simp only [extraEntryC] at hent
  obtain ⟨_, c23⟩ := andz_zero hl' hent
  obtain ⟨_, c3⟩ := andz_zero hl' c23
  have h3 := eqz_zero hl' c3
  have hj1 := wkP hj_x; simp only [obj_simp] at hj1
  have hg1 := wkT hg; have he11 := wkT he1; have he21 := wkT he2; have hA1 := wkT hA
  have hJC : Thm env Δ' (ev jC [tagT 16 12 (x.liftN m 0), (hist (certStep T (fun _ => true)) (tagT 16 12 x)).liftN m 0] =ₒ
      judgT (g.liftN m 0) (e1.liftN m 0) (e2.liftN m 0) (A.liftN m 0)) := by
    have he := ev_jC_eq (t := 12) (by decide) hx' hH'
    exact Thm.trans (evTy hl') (by otype) (by otype) he hj1
  obtain ⟨j0, _, _, _⟩ := tuple4 (wkT hg) (wkT he1) (wkT he2) (wkT hA)
    (x := judgT (g.liftN m 0) (e1.liftN m 0) (e2.liftN m 0) (A.liftN m 0)) rfl
  have hJC_n := hJC; simp only [tagT, hist, obj_simp] at hJC_n
  have hevJ := ev_judgC hl' (p := fldC 0 jC) (q := tmplE (restC 2 xC) d.lhs)
    (r := tmplE (restC 2 xC) d.rhs) (s := tmplE (restC 2 xC) d.type)
  simp only [tagT, hist, obj_simp] at hevJ
  have hevF := ev_fldC hl' (i := 0) (p := jC); simp only [tagT, hist, obj_simp] at hevF
  simp only [tagT, hist, obj_simp] at h3
  orw_ [hJC_n, hevJ, hevF, hJC_n, j0] at h3
  obtain ⟨_, ee1, ee2, eA⟩ := judgT_inj (wkT hg) (wkT he1) (wkT he2) (wkT hA)
    (wkT hg) (by otype) (by otype) (by otype) h3
  have ⟨hlhs, hrhs, hty⟩ := hcl d hmem
  have ha1 := wkT ha; have hk1 := wkT hk
  have hie1 : Thm env Δ' (instT (e1.liftN m 0) (a.liftN m 0) (k.liftN m 0) =ₒ e1.liftN m 0) := by
    have ht := instT_tmplE (L := restC 2 xC) hl' d.lhs 0 hlhs ha1 hk1 (zero_le hk1); simp only [tagT, hist, obj_simp] at ht; orw_ [ee1, ht]
  have hie2 : Thm env Δ' (instT (e2.liftN m 0) (a.liftN m 0) (k.liftN m 0) =ₒ e2.liftN m 0) := by
    have ht := instT_tmplE (L := restC 2 xC) hl' d.rhs 0 hrhs ha1 hk1 (zero_le hk1); simp only [tagT, hist, obj_simp] at ht; orw_ [ee2, ht]
  have hiA : Thm env Δ' (instT (A.liftN m 0) (a.liftN m 0) (k.liftN m 0) =ₒ A.liftN m 0) := by
    have ht := instT_tmplE (L := restC 2 xC) hl' d.type 0 hty ha1 hk1 (zero_le hk1); simp only [tagT, hist, obj_simp] at ht; orw_ [eA, ht]
  have hd1 := wkP hd'; simp only [VExpr_lift_nr, obj_simp] at hd1
  rw [BDeriv_liftN, instT_liftN, instT_liftN, instT_liftN]
  exact BDeriv.congr (wkT hg') (wkT hg') (wkT he1) (by otype) (wkT he2) (by otype) (wkT hA) (by otype)
    (Thm.refl (wkT hg')) (Thm.symm (by otype) (wkT he1) hie1)
    (Thm.symm (by otype) (wkT he2) hie2) (Thm.symm (by otype) (wkT hA) hiA) hd1

/-- Closedness of `natT` and `clT` tables. -/
theorem natT_consts_closed : ∀ p ∈ natT.consts, p.2.type.ClosedN 0 := by
  intro p hp
  simp only [natT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · simp [recTy, motiveTy, zeroTy, succTy, nat, zero, succ, VExpr.ClosedN]
  · simp [nat, VExpr.ClosedN]
  · simp [nat, VExpr.ClosedN]
  · trivial

theorem clT_consts_closed : ∀ p ∈ clT.consts, p.2.type.ClosedN 0 := by
  intro p hp
  simp only [clT, List.mem_cons] at hp
  rcases hp with rfl | h
  · simp [dneS, imp, neg, falseS, VExpr.lift, VExpr.liftN, liftVar, VExpr.ClosedN]
  · exact natT_consts_closed p h

theorem natT_rules_closed : ∀ d ∈ natT.rules, d.lhs.ClosedN 0 ∧ d.rhs.ClosedN 0 ∧ d.type.ClosedN 0 := by
  intro d hd
  simp only [natT, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp [iotaSucc, VExpr.lams, VExpr.foralls, VExpr.appN, recC, motiveTy, zeroTy, succTy,
        nat, zero, succ, VExpr.ClosedN]
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp [iotaZero, VExpr.lams, VExpr.foralls, VExpr.appN, recC, motiveTy, zeroTy, succTy,
        nat, zero, succ, VExpr.ClosedN]

theorem clT_rules_closed : ∀ d ∈ clT.rules, d.lhs.ClosedN 0 ∧ d.rhs.ClosedN 0 ∧ d.type.ClosedN 0 :=
  natT_rules_closed

/-- Transfer any tag-12 (`extra`) certificate from `clT` to `natT` (since `clT.rules = natT.rules`). -/
theorem BDeriv.of_extra_cl_to_nat {c g g' e1 e2 A : VExpr}
    (hc : Tm env Γ c) (hg : Tm env Γ g) (hg' : Tm env Γ g')
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (htag : Thm env Γ (mod 16 c =ₒ lit 12))
    (hcert : Thm env Γ (certT clT (fun _ => true) c =ₒ zero))
    (hleaf : Thm env Γ (leafT c =ₒ zero))
    (hj : Thm env Γ (jT c =ₒ judgT g e1 e2 A)) :
    Thm env Γ (BDeriv natT g' e1 e2 A) := by
  generalize hx : div 16 c = x
  have hxT : Tm env Γ x := by subst hx; otype
  have hc_eq : Thm env Γ (c =ₒ tagT 16 12 x) := by
    subst hx; have h := tagT_decomp hc; orw_ [htag] at h; exact h
  have hcert_tag : Thm env Γ (ev (extraC natT.rules) [tagT 16 12 x, hist (certStep clT (fun _ => true)) (tagT 16 12 x)] =ₒ zero) := by
    have h := hcert; orw_ [hc_eq, certT_eq (by otype)] at h
    have hst := ev_certStep_tagT (T := clT) (R := fun _ => true) (t := 12) (by decide) hxT
      (by otype : Tm env Γ (hist (certStep clT (fun _ => true)) (tagT 16 12 x)))
    rw [ite_eq_left rfl] at hst; orw_ [hst] at h; exact h
  have hcert_nat : Thm env Γ (certT natT (fun _ => true) c =ₒ zero) := by
    orw_ [hc_eq, certT_eq (by otype)]
    have hst := ev_certStep_tagT (T := natT) (R := fun _ => true) (t := 12) (by decide) hxT
      (by otype : Tm env Γ (hist (certStep natT (fun _ => true)) (tagT 16 12 x)))
    rw [ite_eq_left rfl] at hst; orw_ [hst]; simp only [ruleC]
    exact ev_extraC_recontext natT.rules hxT hxT (by otype) (by otype) hg hg he1 he2 hA
      (by rw [← hx]; exact hj) (by rw [← hx]; exact hj) (Thm.refl (by otype)) hcert_tag
  exact recontext_extra_deriv hc hg hg' he1 he2 hA htag hcert_nat hleaf hj

/-! ### Structural rules: `BDeriv.weak1`, `BDeriv.weak0`, `BDeriv.of_closed`, `BDeriv.inst1`, `BDeriv.inst0` -/

private noncomputable def weak1P (T : Tables) (g e1 e2 A : VExpr) : VExpr :=
  ∀ₒ D, ∀ₒ k, BDeriv T (insCtxT D g.lift.lift k)
    (liftT (lit 1) e1.lift.lift k) (liftT (lit 1) e2.lift.lift k) (liftT (lit 1) A.lift.lift k)

@[obj_simp] private theorem weak1P_liftN (T : Tables) (g e1 e2 A : VExpr) (n j : Nat) :
    (weak1P T g e1 e2 A).liftN n j =
      weak1P T (g.liftN n j) (e1.liftN n j) (e2.liftN n j) (A.liftN n j) := by
  simp only [weak1P, all_liftN_nr, BDeriv_liftN, insCtxT_liftN, liftT_liftN, lit_liftN,
    VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ,
    show 1 < j + 1 + 1 by omega, ite_true]

@[obj_simp] private theorem weak1P_inst (T : Tables) (g e1 e2 A x : VExpr) (j : Nat) :
    (weak1P T g e1 e2 A).inst x j =
      weak1P T (g.inst x j) (e1.inst x j) (e2.inst x j) (A.inst x j) := by
  simp only [weak1P, all_inst_nr, BDeriv_inst, insCtxT_inst, liftT_inst, lit_inst,
    VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ,
    show 1 < j + 1 + 1 by omega, ite_true]

private theorem weak1_specP {T : Tables} {Δ : List VExpr} {g e1 e2 A : VExpr}
    (D k : VExpr) (hD : Tm env Δ D) (hk : Tm env Δ k) (hp : Thm env Δ (weak1P T g e1 e2 A)) :
    Thm env Δ (BDeriv T (insCtxT D g k) (liftT (lit 1) e1 k) (liftT (lit 1) e2 k) (liftT (lit 1) A k)) := by
  have s1 := Thm.allE hp hD; simp only [VExpr_lift_nr, obj_simp] at s1
  have s2 := Thm.allE s1 hk; simp only [obj_simp] at s2
  exact s2

private theorem weak1_bvar {T : Tables} {Δ : List VExpr} {g i A : VExpr}
    (hg : Tm env Δ g) (hi : Tm env Δ i) (hA : Tm env Δ A)
    (hlk : Thm env Δ (lookT g i =ₒ S A)) :
    Thm env Δ (weak1P T g (tagT 7 0 i) (tagT 7 0 i) A) := by
  ointro_c; ointro_c; simp only [VExpr_lift_nr, obj_simp]
  let Δ2 := nat :: nat :: Δ
  have wkT : ∀ {X : VExpr}, Tm env Δ X → Tm env Δ2 X.lift.lift := fun hX => weakNat (weakNat hX)
  have hlk2 := (hlk.weak (A := nat)).weak (A := nat); onorm_c at hlk2
  refine Thm.disjE (by otype) (by otype) (by otype)
    (lt_or_ge (Γ := Δ2) (wkT hi) (by otype : Tm env Δ2 (.bvar 0))) ?_ ?_
  · let Δ3 := (i.lift.lift <ₒ .bvar 0) :: Δ2
    have hg3 : Tm env Δ3 g.lift.lift.lift := weakNat (B := i.lift.lift <ₒ .bvar 0) (wkT hg)
    have hi3 : Tm env Δ3 i.lift.lift.lift := weakNat (B := i.lift.lift <ₒ .bvar 0) (wkT hi)
    have hA3 : Tm env Δ3 A.lift.lift.lift := weakNat (B := i.lift.lift <ₒ .bvar 0) (wkT hA)
    have hlt : Thm env Δ3 (i.lift.lift.lift <ₒ .bvar 1) := by
      have h := Thm.hyp (env := env) (Γ := Δ3) .zero
      simp only [Δ3, VExpr_lift_nr, obj_simp] at h ⊢; exact h
    have hlk3 := hlk2.weak (A := i.lift.lift <ₒ .bvar 0)
    simp only [VExpr_lift_nr, obj_simp] at hlk3
    have hgx : Tm env Δ3 (insCtxT (.bvar 2) g.lift.lift.lift (.bvar 1)) := by otype
    have hAx : Tm env Δ3 (liftT (lit 1) A.lift.lift.lift (.bvar 1)) := by otype
    have hix : Tm env Δ3 (tagT 7 0 i.lift.lift.lift) := by otype
    have hlx : Tm env Δ3 (liftT (lit 1) (tagT 7 0 i.lift.lift.lift) (.bvar 1)) := by otype
    have hlk' := lookT_insCtxT_lt (by otype : Tm env Δ3 (.bvar 2)) hg3 (by otype) hi3 hA3 hlk3 hlt
    have hb := BDeriv.bvar (T := T) hgx hi3 hAx hlk'
    have hl := liftT_tag0_lt (litTy 1) hi3 (by otype) hlt
    have hres := BDeriv.congr hgx hgx hix hlx hix hlx hAx hAx
      (Thm.refl hgx) (Thm.symm hlx hix hl) (Thm.symm hlx hix hl) (Thm.refl hAx) hb
    simp only [Δ3, VExpr_lift_nr, obj_simp] at hres ⊢; exact hres
  · let Δ3 := (.bvar 0 ≤ₒ i.lift.lift) :: Δ2
    have hg3 : Tm env Δ3 g.lift.lift.lift := weakNat (B := .bvar 0 ≤ₒ i.lift.lift) (wkT hg)
    have hi3 : Tm env Δ3 i.lift.lift.lift := weakNat (B := .bvar 0 ≤ₒ i.lift.lift) (wkT hi)
    have hA3 : Tm env Δ3 A.lift.lift.lift := weakNat (B := .bvar 0 ≤ₒ i.lift.lift) (wkT hA)
    have hle : Thm env Δ3 (.bvar 1 ≤ₒ i.lift.lift.lift) := by
      have h := Thm.hyp (env := env) (Γ := Δ3) .zero
      simp only [Δ3, VExpr_lift_nr, obj_simp] at h ⊢; exact h
    have hlk3 := hlk2.weak (A := .bvar 0 ≤ₒ i.lift.lift)
    simp only [VExpr_lift_nr, obj_simp] at hlk3
    have hgx : Tm env Δ3 (insCtxT (.bvar 2) g.lift.lift.lift (.bvar 1)) := by otype
    have hAx : Tm env Δ3 (liftT (lit 1) A.lift.lift.lift (.bvar 1)) := by otype
    have hix : Tm env Δ3 (tagT 7 0 (S i.lift.lift.lift)) := by otype
    have hlx : Tm env Δ3 (liftT (lit 1) (tagT 7 0 i.lift.lift.lift) (.bvar 1)) := by otype
    have hlk' := lookT_insCtxT_ge (by otype : Tm env Δ3 (.bvar 2)) hg3 (by otype) hi3 hA3 hlk3 hle
    have hb := BDeriv.bvar (T := T) hgx (STy hi3) hAx hlk'
    have hl1 := liftT_tag0_ge (litTy 1) hi3 (by otype : Tm env Δ3 (.bvar 1)) hle
    have hl : Thm env Δ3
        (liftT (lit 1) (tagT 7 0 i.lift.lift.lift) (.bvar 1) =ₒ tagT 7 0 (S i.lift.lift.lift)) := by
      simp only [tagT, lit_zero] at hl1 ⊢
      orw_ [hl1, add_one_eq_succ hi3]
    have hres := BDeriv.congr hgx hgx hix hlx hix hlx hAx hAx
      (Thm.refl hgx) (Thm.symm hlx hix hl) (Thm.symm hlx hix hl) (Thm.refl hAx) hb
    simp only [Δ3, VExpr_lift_nr, obj_simp] at hres ⊢; exact hres

private theorem weak1_appDF {T : Tables} {Δ : List VExpr} {g D B f1 f2 a1 a2 : VExpr}
    (hg : Tm env Δ g) (hD : Tm env Δ D) (hB : Tm env Δ B)
    (hf1 : Tm env Δ f1) (hf2 : Tm env Δ f2) (ha1 : Tm env Δ a1) (ha2 : Tm env Δ a2)
    (ih1 : Thm env Δ (weak1P T g f1 f2 (tagT 7 5 (pair D B))))
    (ih2 : Thm env Δ (weak1P T g a1 a2 D)) :
    Thm env Δ (weak1P T g (tagT 7 3 (pair f1 a1)) (tagT 7 3 (pair f2 a2)) (instT B a1 zero)) := by
  ointro_c; ointro_c; simp only [VExpr_lift_nr, obj_simp]
  have ih1w := (ih1.weak (A := nat)).weak (A := nat); simp only [VExpr_lift_nr, obj_simp] at ih1w
  have ih2w := (ih2.weak (A := nat)).weak (A := nat); simp only [VExpr_lift_nr, obj_simp] at ih2w
  have d1 := weak1_specP (.bvar 1) (.bvar 0) (by otype) (by otype) ih1w
  have d2 := weak1_specP (.bvar 1) (.bvar 0) (by otype) (by otype) ih2w
  have hfor := liftT_forallE (litTy 1) (weakNat (weakNat hD)) (weakNat (weakNat hB)) (by otype : Tm env (nat :: nat :: Δ) (.bvar 0))
  have d1' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) hfor d1
  have da := BDeriv.appDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) d1' d2
  have hcomm := liftT_instT (weakNat (weakNat hB)) (weakNat (weakNat ha1)) Obj.zeroTy
    (by otype : Tm env (nat :: nat :: Δ) (.bvar 0)) (zero_le (by otype))
  orw_ [sub_zero (by otype : Tm env (nat :: nat :: Δ) (.bvar 0))] at hcomm
  exact BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype))
    (Thm.symm (by otype) (by otype) (liftT_app (litTy 1) (weakNat (weakNat hf1)) (weakNat (weakNat ha1)) (by otype)))
    (Thm.symm (by otype) (by otype) (liftT_app (litTy 1) (weakNat (weakNat hf2)) (weakNat (weakNat ha2)) (by otype)))
    (Thm.symm (by otype) (by otype) hcomm) da

private theorem weak1_lamDF {T : Tables} {Δ : List VExpr} {g u D1 D2 b1 b2 B : VExpr}
    (hg : Tm env Δ g) (hu : Tm env Δ u) (hD1 : Tm env Δ D1) (hD2 : Tm env Δ D2)
    (hb1 : Tm env Δ b1) (hb2 : Tm env Δ b2) (hB : Tm env Δ B)
    (ih1 : Thm env Δ (weak1P T g D1 D2 (tagT 7 1 u)))
    (ih2 : Thm env Δ (weak1P T (S (pair D1 g)) b1 b2 B)) :
    Thm env Δ (weak1P T g (tagT 7 4 (pair D1 b1)) (tagT 7 4 (pair D2 b2)) (tagT 7 5 (pair D1 B))) := by
  ointro_c; ointro_c; simp only [VExpr_lift_nr, obj_simp]
  have ih1w := (ih1.weak (A := nat)).weak (A := nat); simp only [VExpr_lift_nr, obj_simp] at ih1w
  have ih2w := (ih2.weak (A := nat)).weak (A := nat); simp only [VExpr_lift_nr, obj_simp] at ih2w
  have d1 := weak1_specP (.bvar 1) (.bvar 0) (by otype) (by otype) ih1w
  have d2 := weak1_specP (.bvar 1) (S (.bvar 0)) (by otype) (by otype) ih2w
  have hs := liftT_sort (litTy 1) (weakNat (weakNat hu)) (by otype : Tm env (nat :: nat :: Δ) (.bvar 0))
  have d1' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) hs d1
  have hins := insCtxT_cons_succ (by otype : Tm env (nat :: nat :: Δ) (.bvar 1))
    (weakNat (weakNat hD1)) (weakNat (weakNat hg)) (by otype : Tm env (nat :: nat :: Δ) (.bvar 0))
  have d2' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hins (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) d2
  have dl := BDeriv.lamDF (by otype) (weakNat (weakNat hu)) (by otype) (by otype) (by otype) (by otype) (by otype) d1' d2'
  exact BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype))
    (Thm.symm (by otype) (by otype) (liftT_lam (litTy 1) (weakNat (weakNat hD1)) (weakNat (weakNat hb1)) (by otype)))
    (Thm.symm (by otype) (by otype) (liftT_lam (litTy 1) (weakNat (weakNat hD2)) (weakNat (weakNat hb2)) (by otype)))
    (Thm.symm (by otype) (by otype) (liftT_forallE (litTy 1) (weakNat (weakNat hD1)) (weakNat (weakNat hB)) (by otype))) dl

private theorem weak1_forallEDF {T : Tables} {Δ : List VExpr} {g u v D1 D2 B1 B2 : VExpr}
    (hg : Tm env Δ g) (hu : Tm env Δ u) (hv : Tm env Δ v)
    (hD1 : Tm env Δ D1) (hD2 : Tm env Δ D2) (hB1 : Tm env Δ B1) (hB2 : Tm env Δ B2)
    (hlu : Thm env Δ (le1T u =ₒ zero)) (hlv : Thm env Δ (le1T v =ₒ zero))
    (ih1 : Thm env Δ (weak1P T g D1 D2 (tagT 7 1 u)))
    (ih2 : Thm env Δ (weak1P T (S (pair D1 g)) B1 B2 (tagT 7 1 v))) :
    Thm env Δ (weak1P T g (tagT 7 5 (pair D1 B1)) (tagT 7 5 (pair D2 B2)) (tagT 7 1 (tagT 4 3 (pair u v)))) := by
  ointro_c; ointro_c; simp only [VExpr_lift_nr, obj_simp]
  have ih1w := (ih1.weak (A := nat)).weak (A := nat); simp only [VExpr_lift_nr, obj_simp] at ih1w
  have ih2w := (ih2.weak (A := nat)).weak (A := nat); simp only [VExpr_lift_nr, obj_simp] at ih2w
  have hluw := (hlu.weak (A := nat)).weak (A := nat); onorm_c at hluw
  have hlvw := (hlv.weak (A := nat)).weak (A := nat); onorm_c at hlvw
  have d1 := weak1_specP (.bvar 1) (.bvar 0) (by otype) (by otype) ih1w
  have d2 := weak1_specP (.bvar 1) (S (.bvar 0)) (by otype) (by otype) ih2w
  have hs1 := liftT_sort (litTy 1) (weakNat (weakNat hu)) (by otype : Tm env (nat :: nat :: Δ) (.bvar 0))
  have hs2 := liftT_sort (litTy 1) (weakNat (weakNat hv)) (STy (by otype : Tm env (nat :: nat :: Δ) (.bvar 0)))
  have d1' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) hs1 d1
  have hins := insCtxT_cons_succ (by otype : Tm env (nat :: nat :: Δ) (.bvar 1))
    (weakNat (weakNat hD1)) (weakNat (weakNat hg)) (by otype : Tm env (nat :: nat :: Δ) (.bvar 0))
  have d2' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hins (Thm.refl (by otype)) (Thm.refl (by otype)) hs2 d2
  have df := BDeriv.forallEDF (by otype) (weakNat (weakNat hu)) (weakNat (weakNat hv))
    (by otype) (by otype) (by otype) (by otype) hluw hlvw d1' d2'
  exact BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype))
    (Thm.symm (by otype) (by otype) (liftT_forallE (litTy 1) (weakNat (weakNat hD1)) (weakNat (weakNat hB1)) (by otype)))
    (Thm.symm (by otype) (by otype) (liftT_forallE (litTy 1) (weakNat (weakNat hD2)) (weakNat (weakNat hB2)) (by otype)))
    (Thm.symm (by otype) (by otype) (liftT_sort (litTy 1) (by otype) (by otype))) df

private theorem weak1_beta {T : Tables} {Δ : List VExpr} {g D b B a : VExpr}
    (hg : Tm env Δ g) (hD : Tm env Δ D) (hb : Tm env Δ b) (hB : Tm env Δ B) (ha : Tm env Δ a)
    (ih1 : Thm env Δ (weak1P T (S (pair D g)) b b B))
    (ih2 : Thm env Δ (weak1P T g a a D)) :
    Thm env Δ (weak1P T g (tagT 7 3 (pair (tagT 7 4 (pair D b)) a)) (instT b a zero) (instT B a zero)) := by
  ointro_c; ointro_c; simp only [VExpr_lift_nr, obj_simp]
  have ih1w := (ih1.weak (A := nat)).weak (A := nat); simp only [VExpr_lift_nr, obj_simp] at ih1w
  have ih2w := (ih2.weak (A := nat)).weak (A := nat); simp only [VExpr_lift_nr, obj_simp] at ih2w
  have d1 := weak1_specP (.bvar 1) (S (.bvar 0)) (by otype) (by otype) ih1w
  have d2 := weak1_specP (.bvar 1) (.bvar 0) (by otype) (by otype) ih2w
  have hins := insCtxT_cons_succ (by otype : Tm env (nat :: nat :: Δ) (.bvar 1))
    (weakNat (weakNat hD)) (weakNat (weakNat hg)) (by otype : Tm env (nat :: nat :: Δ) (.bvar 0))
  have d1' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hins (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) d1
  have db := BDeriv.beta (by otype) (by otype) (by otype) (by otype) (by otype) d1' d2
  have hlhs : Thm env (nat :: nat :: Δ)
      (liftT (lit 1) (tagT 7 3 (pair (tagT 7 4 (pair D.lift.lift b.lift.lift)) a.lift.lift)) (.bvar 0) =ₒ
        tagT 7 3 (pair (tagT 7 4 (pair (liftT (lit 1) D.lift.lift (.bvar 0)) (liftT (lit 1) b.lift.lift (S (.bvar 0)))))
          (liftT (lit 1) a.lift.lift (.bvar 0)))) := by
    orw_ [liftT_app, liftT_lam]
  have hcb := liftT_instT (weakNat (weakNat hb)) (weakNat (weakNat ha)) Obj.zeroTy
    (by otype : Tm env (nat :: nat :: Δ) (.bvar 0)) (zero_le (by otype))
  orw_ [sub_zero (by otype : Tm env (nat :: nat :: Δ) (.bvar 0))] at hcb
  have hcB := liftT_instT (weakNat (weakNat hB)) (weakNat (weakNat ha)) Obj.zeroTy
    (by otype : Tm env (nat :: nat :: Δ) (.bvar 0)) (zero_le (by otype))
  orw_ [sub_zero (by otype : Tm env (nat :: nat :: Δ) (.bvar 0))] at hcB
  exact BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype)) (Thm.symm (by otype) (by otype) hlhs)
    (Thm.symm (by otype) (by otype) hcb) (Thm.symm (by otype) (by otype) hcB) db

private theorem weak1_eta {T : Tables} {Δ : List VExpr} {g e D B : VExpr}
    (hg : Tm env Δ g) (he : Tm env Δ e) (hD : Tm env Δ D) (hB : Tm env Δ B)
    (ih : Thm env Δ (weak1P T g e e (tagT 7 5 (pair D B)))) :
    Thm env Δ (weak1P T g (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))) e (tagT 7 5 (pair D B))) := by
  ointro_c; ointro_c; simp only [VExpr_lift_nr, obj_simp]
  have ihw := (ih.weak (A := nat)).weak (A := nat); simp only [VExpr_lift_nr, obj_simp] at ihw
  have d1 := weak1_specP (.bvar 1) (.bvar 0) (by otype) (by otype) ihw
  have hfor := liftT_forallE (litTy 1) (weakNat (weakNat hD)) (weakNat (weakNat hB))
    (by otype : Tm env (nat :: nat :: Δ) (.bvar 0))
  have d1' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) hfor d1
  have de := BDeriv.eta (by otype) (by otype) (by otype) (by otype) d1'
  have h0le : Thm env (nat :: nat :: Δ) (zero <ₒ S (.bvar 0)) := lt_succ_of_le Obj.zeroTy (by otype) (zero_le (by otype))
  have hcomm := liftT_liftT_comm (litTy 1) (weakNat (weakNat he)) Obj.zeroTy
    (by otype : Tm env (nat :: nat :: Δ) (.bvar 0)) (zero_le (by otype))
  have hl0 : Thm env (nat :: nat :: Δ) (liftT (lit 1) zero (S (.bvar 0)) =ₒ zero) := by
    have h0 := liftT_bvar_lt (litTy 1) Obj.zeroTy (STy (by otype : Tm env (nat :: nat :: Δ) (.bvar 0))) h0le
    orw_ [mul_zero (litTy 7)] at h0
    exact h0
  have hlhs : Thm env (nat :: nat :: Δ)
      (liftT (lit 1) (tagT 7 4 (pair D.lift.lift (tagT 7 3 (pair (liftT (lit 1) e.lift.lift zero) zero)))) (.bvar 0) =ₒ
        tagT 7 4 (pair (liftT (lit 1) D.lift.lift (.bvar 0))
          (tagT 7 3 (pair (liftT (lit 1) (liftT (lit 1) e.lift.lift (.bvar 0)) zero) zero)))) := by
    orw_ [liftT_lam, liftT_app, hl0, ← hcomm]
  exact BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.refl (by otype)) (Thm.symm (by otype) (by otype) hlhs) (Thm.refl (by otype))
    (Thm.symm (by otype) (by otype) hfor) de

set_option maxHeartbeats 800000 in
/-- Single-variable weakening admissibility inside `env`:
`BDeriv T g e1 e2 A → BDeriv T (insCtxT D g k) (liftT 1 e1 k) (liftT 1 e2 k) (liftT 1 A k)`. -/
theorem BDeriv.weak1 {T : Tables}
    (hclC : ∀ p ∈ T.consts, p.2.type.ClosedN 0)
    (hclR : ∀ d ∈ T.rules, d.lhs.ClosedN 0 ∧ d.rhs.ClosedN 0 ∧ d.type.ClosedN 0)
    {g e1 e2 A D k : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hD : Tm env Γ D) (hk : Tm env Γ k)
    (hd : Thm env Γ (BDeriv T g e1 e2 A)) :
    Thm env Γ (BDeriv T (insCtxT D g k) (liftT (lit 1) e1 k) (liftT (lit 1) e2 k) (liftT (lit 1) A k)) := by
  have hPty : ∀ {Δ g e1 e2 A}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ A →
      env.HasType Δ (weak1P T g e1 e2 A) (.sort .zero) := fun hg he1 he2 hA => by
    refine allTy (allTy (BDerivTy (by otype) (by otype) (by otype) (by otype)))
  have hP := BDeriv.ind (weak1P T) hPty (weak1P_liftN T) (weak1P_inst T)
    -- 0: bvar
    (fun hg hi hA hlk => weak1_bvar hg hi hA hlk)
    -- 1: symm
    (fun {Δ g e1 e2 A} hg he1 he2 hA _ ih => by
      ointro_c; ointro_c; simp only [VExpr_lift_nr, obj_simp]
      have ih2 := (ih.weak (A := nat)).weak (A := nat); simp only [VExpr_lift_nr, obj_simp] at ih2
      exact BDeriv.symm (by otype) (by otype) (by otype) (by otype) (weak1_specP (.bvar 1) (.bvar 0) (by otype) (by otype) ih2))
    -- 2: trans
    (fun {Δ g e1 m e2 A} hg he1 hm he2 hA _ _ ih1 ih2 => by
      ointro_c; ointro_c; simp only [VExpr_lift_nr, obj_simp]
      have ih1w := (ih1.weak (A := nat)).weak (A := nat); simp only [VExpr_lift_nr, obj_simp] at ih1w
      have ih2w := (ih2.weak (A := nat)).weak (A := nat); simp only [VExpr_lift_nr, obj_simp] at ih2w
      exact BDeriv.trans (by otype) (by otype) (by otype) (by otype) (by otype)
        (weak1_specP (.bvar 1) (.bvar 0) (by otype) (by otype) ih1w)
        (weak1_specP (.bvar 1) (.bvar 0) (by otype) (by otype) ih2w))
    -- 3: sortDF
    (fun {Δ g l1 l2} hg hl1 hl2 he1 he2 => by
      ointro_c; ointro_c; simp only [VExpr_lift_nr, obj_simp]
      have he1w := (he1.weak (A := nat)).weak (A := nat); onorm_c at he1w
      have he2w := (he2.weak (A := nat)).weak (A := nat); onorm_c at he2w
      have hgx : Tm env (nat :: nat :: Δ) (insCtxT (.bvar 1) g.lift.lift (.bvar 0)) := by otype
      have hs := BDeriv.sortDF (T := T) hgx (weakNat (weakNat hl1)) (weakNat (weakNat hl2)) he1w he2w
      exact BDeriv.congr hgx hgx (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        (Thm.refl hgx) (Thm.symm (by otype) (by otype) (liftT_sort (litTy 1) (weakNat (weakNat hl1)) (by otype)))
        (Thm.symm (by otype) (by otype) (liftT_sort (litTy 1) (weakNat (weakNat hl2)) (by otype)))
        (Thm.symm (by otype) (by otype) (liftT_sort (litTy 1) (by otype) (by otype))) hs)
    -- 4: constDF
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj => by
      ointro_c; ointro_c; simp only [VExpr_lift_nr, obj_simp]
      have htagw := (htag.weak (A := nat)).weak (A := nat)
      have hcertw := (hcert.weak (A := nat)).weak (A := nat)
      have hleafw := (hleaf.weak (A := nat)).weak (A := nat)
      have hjw := (hj.weak (A := nat)).weak (A := nat)
      simp only [VExpr_lift_nr, obj_simp] at htagw hcertw hleafw hjw
      exact recontext_const_lift hclC (weakNat (weakNat hc)) (weakNat (weakNat hg)) (by otype)
        (weakNat (weakNat he1)) (weakNat (weakNat he2)) (weakNat (weakNat hA)) (litTy 1) (by otype)
        htagw hcertw hleafw hjw)
    -- 5: appDF
    (fun hg hD hB hf1 hf2 ha1 ha2 _ _ ih1 ih2 => weak1_appDF hg hD hB hf1 hf2 ha1 ha2 ih1 ih2)
    -- 6: lamDF
    (fun hg hu hD1 hD2 hb1 hb2 hB _ _ ih1 ih2 => weak1_lamDF hg hu hD1 hD2 hb1 hb2 hB ih1 ih2)
    -- 7: forallEDF
    (fun hg hu hv hD1 hD2 hB1 hB2 hlu hlv _ _ ih1 ih2 => weak1_forallEDF hg hu hv hD1 hD2 hB1 hB2 hlu hlv ih1 ih2)
    -- 8: defeqDF
    (fun {Δ g u A1 A2 e1 e2} hg hu hA1 hA2 he1 he2 _ _ ih1 ih2 => by
      ointro_c; ointro_c; simp only [VExpr_lift_nr, obj_simp]
      have ih1w := (ih1.weak (A := nat)).weak (A := nat); simp only [VExpr_lift_nr, obj_simp] at ih1w
      have ih2w := (ih2.weak (A := nat)).weak (A := nat); simp only [VExpr_lift_nr, obj_simp] at ih2w
      have d1 := weak1_specP (.bvar 1) (.bvar 0) (by otype) (by otype) ih1w
      have d2 := weak1_specP (.bvar 1) (.bvar 0) (by otype) (by otype) ih2w
      have hs := liftT_sort (litTy 1) (weakNat (weakNat hu)) (by otype : Tm env (nat :: nat :: Δ) (.bvar 0))
      have d1' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) hs d1
      exact BDeriv.defeqDF (by otype) (weakNat (weakNat hu)) (by otype) (by otype) (by otype) (by otype) d1' d2)
    -- 9: beta
    (fun hg hD hb hB ha _ _ ih1 ih2 => weak1_beta hg hD hb hB ha ih1 ih2)
    -- 10: eta
    (fun hg he hD hB _ ih => weak1_eta hg he hD hB ih)
    -- 11: proofIrrel
    (fun {Δ g p h1 h2} hg hp hh1 hh2 _ _ _ ih1 ih2 ih3 => by
      ointro_c; ointro_c; simp only [VExpr_lift_nr, obj_simp]
      have ih1w := (ih1.weak (A := nat)).weak (A := nat); simp only [VExpr_lift_nr, obj_simp] at ih1w
      have ih2w := (ih2.weak (A := nat)).weak (A := nat); simp only [VExpr_lift_nr, obj_simp] at ih2w
      have ih3w := (ih3.weak (A := nat)).weak (A := nat); simp only [VExpr_lift_nr, obj_simp] at ih3w
      have d1 := weak1_specP (.bvar 1) (.bvar 0) (by otype) (by otype) ih1w
      have d2 := weak1_specP (.bvar 1) (.bvar 0) (by otype) (by otype) ih2w
      have d3 := weak1_specP (.bvar 1) (.bvar 0) (by otype) (by otype) ih3w
      have h1eq : Thm env (nat :: nat :: Δ) (tagT 7 1 zero =ₒ lit 1) := by
        simp only [tagT]
        orw_ [mul_zero (litTy 7), zero_add (litTy 1)]
      have hl1 : Thm env (nat :: nat :: Δ) (liftT (lit 1) (lit 1) (.bvar 0) =ₒ lit 1) := by
        have hs := liftT_sort (litTy 1) Obj.zeroTy (by otype : Tm env (nat :: nat :: Δ) (.bvar 0))
        orw_ [h1eq] at hs
        exact hs
      have d1' := BDeriv.congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        (Thm.refl (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) hl1 d1
      exact BDeriv.proofIrrel (by otype) (by otype) (by otype) (by otype) d1' d2 d3)
    -- 12: extra
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj => by
      ointro_c; ointro_c; simp only [VExpr_lift_nr, obj_simp]
      have htagw := (htag.weak (A := nat)).weak (A := nat)
      have hcertw := (hcert.weak (A := nat)).weak (A := nat)
      have hleafw := (hleaf.weak (A := nat)).weak (A := nat)
      have hjw := (hj.weak (A := nat)).weak (A := nat)
      simp only [VExpr_lift_nr, obj_simp] at htagw hcertw hleafw hjw
      exact recontext_extra_lift hclR (weakNat (weakNat hc)) (weakNat (weakNat hg)) (by otype)
        (weakNat (weakNat he1)) (weakNat (weakNat he2)) (weakNat (weakNat hA)) (litTy 1) (by otype)
        htagw hcertw hleafw hjw)
    hg he1 he2 hA hd
  exact weak1_specP D k hD hk hP

/-- Weakening a closed derivation from empty context `zero` to any context `g`,
assuming `e1, e2, A` are invariant under `liftT 1 _ zero`. -/
theorem BDeriv.weak0 {T : Tables}
    (hclC : ∀ p ∈ T.consts, p.2.type.ClosedN 0)
    (hclR : ∀ d ∈ T.rules, d.lhs.ClosedN 0 ∧ d.rhs.ClosedN 0 ∧ d.type.ClosedN 0)
    {g e1 e2 A : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hle1 : Thm env Γ (liftT (lit 1) e1 zero =ₒ e1))
    (hle2 : Thm env Γ (liftT (lit 1) e2 zero =ₒ e2))
    (hlA : Thm env Γ (liftT (lit 1) A zero =ₒ A))
    (hd : Thm env Γ (BDeriv T zero e1 e2 A)) :
    Thm env Γ (BDeriv T g e1 e2 A) := by
  have hgen : Thm env Γ (∀ₒ g', BDeriv T g' e1.lift e2.lift A.lift) := by
    refine Thm.sind (by otype : env.HasType (nat :: Γ) (BDeriv T (.bvar 0) e1.lift e2.lift A.lift) (.sort .zero))
      (Thm.lamI (belowTy (by otype)) ?_)
    let Δ := below (BDeriv T (.bvar 0) e1.lift e2.lift A.lift) :: nat :: Γ
    have ih : Thm env Δ (below (BDeriv T (.bvar 0) e1.lift e2.lift A.lift)).lift := Thm.hyp (env := env) .zero
    have wkT2 : ∀ {X : VExpr}, Tm env Γ X → Tm env Δ (X.liftN 2 0) := fun hX => by
      have h := weakNat (B := below (BDeriv T (.bvar 0) e1.lift e2.lift A.lift)) (weakNat (B := nat) hX)
      simpa only [VExpr.lift, VExpr.liftN_liftN] using h
    have wkP2 : ∀ {P : VExpr}, Thm env Γ P → Thm env Δ (P.liftN 2 0) := fun hP => by
      have h := (hP.weak (A := nat)).weak (A := below (BDeriv T (.bvar 0) e1.lift e2.lift A.lift))
      simpa only [VExpr.lift, VExpr.liftN_liftN] using h
    have hgoal_eq : (BDeriv T (.bvar 0) e1.lift e2.lift A.lift).lift =
        BDeriv T (.bvar 1) (e1.liftN 2 0) (e2.liftN 2 0) (A.liftN 2 0) := by
      simp only [VExpr_lift_nr, obj_simp]; try simp only [VExpr.liftN_liftN, Nat.reduceAdd]
    rw [hgoal_eq]
    have he1_2 := wkT2 he1; have he2_2 := wkT2 he2; have hA_2 := wkT2 hA
    refine cases_zero_succ (Γ := Δ) (by otype : Tm env Δ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hz
      have hdw := (wkP2 hd).weak (A := .bvar 1 =ₒ zero)
      simp only [VExpr_lift_nr, obj_simp] at hdw ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hdw ⊢
      have he1_3 : Tm env ((.bvar 1 =ₒ zero) :: Δ) (e1.liftN 3 0) := by
        simpa only [VExpr.lift, VExpr.liftN_liftN] using weakNat (B := .bvar 1 =ₒ zero) he1_2
      have he2_3 : Tm env ((.bvar 1 =ₒ zero) :: Δ) (e2.liftN 3 0) := by
        simpa only [VExpr.lift, VExpr.liftN_liftN] using weakNat (B := .bvar 1 =ₒ zero) he2_2
      have hA_3 : Tm env ((.bvar 1 =ₒ zero) :: Δ) (A.liftN 3 0) := by
        simpa only [VExpr.lift, VExpr.liftN_liftN] using weakNat (B := .bvar 1 =ₒ zero) hA_2
      exact BDeriv.congr Obj.zeroTy (by otype) he1_3 he1_3 he2_3 he2_3 hA_3 hA_3
        (Thm.symm (by otype) Obj.zeroTy hz) (Thm.refl he1_3) (Thm.refl he2_3) (Thm.refl hA_3) hdw
    · ointro_c; ointro_c hs
      let Δ2 := (.bvar 2 =ₒ S (.bvar 0)) :: nat :: Δ
      have hlt : Thm env Δ2 (snd (.bvar 1) <ₒ .bvar 3) := by
        orw_ [hs]
        have h := lt_succ_pair_right (by otype : Tm env Δ2 (fst (.bvar 1))) (by otype : Tm env Δ2 (snd (.bvar 1)))
        orw_ [Obj.pair_fst_snd (by otype : Tm env Δ2 (.bvar 1))] at h
        exact h
      have ihw : Thm env Δ2
          (all (imp (.bvar 0 <ₒ .bvar 4) (BDeriv T (.bvar 0) (e1.liftN 5 0) (e2.liftN 5 0) (A.liftN 5 0)))) := by
        have h := (ih.weak (A := nat)).weak (A := .bvar 2 =ₒ S (.bvar 0))
        simp only [below, VExpr_lift_nr, obj_simp] at h
        try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at h
        exact h
      have hsub := Thm.allE ihw (by otype : Tm env Δ2 (snd (.bvar 1)))
      simp only [VExpr_lift_nr, obj_simp] at hsub; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hsub
      have hprev := hsub.mp hlt
      have he1_4 : Tm env Δ2 (e1.liftN 4 0) := by
        simpa only [Δ2, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := .bvar 2 =ₒ S (.bvar 0)) (weakNat (B := nat) he1_2)
      have he2_4 : Tm env Δ2 (e2.liftN 4 0) := by
        simpa only [Δ2, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := .bvar 2 =ₒ S (.bvar 0)) (weakNat (B := nat) he2_2)
      have hA_4 : Tm env Δ2 (A.liftN 4 0) := by
        simpa only [Δ2, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := .bvar 2 =ₒ S (.bvar 0)) (weakNat (B := nat) hA_2)
      have hwk := BDeriv.weak1 hclC hclR (by otype) he1_4 he2_4 hA_4
        (by otype : Tm env Δ2 (fst (.bvar 1))) Obj.zeroTy hprev
      have hle1w := Thm.weakL [(.bvar 2 =ₒ S (.bvar 0)), nat] (wkP2 hle1)
      simp only [List.length_cons, List.length_nil, VExpr_lift_nr, obj_simp] at hle1w; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hle1w
      have hle2w := Thm.weakL [(.bvar 2 =ₒ S (.bvar 0)), nat] (wkP2 hle2)
      simp only [List.length_cons, List.length_nil, VExpr_lift_nr, obj_simp] at hle2w; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hle2w
      have hlAw := Thm.weakL [(.bvar 2 =ₒ S (.bvar 0)), nat] (wkP2 hlA)
      simp only [List.length_cons, List.length_nil, VExpr_lift_nr, obj_simp] at hlAw; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hlAw
      have hg_eq : Thm env Δ2 (insCtxT (fst (.bvar 1)) (snd (.bvar 1)) zero =ₒ .bvar 3) := by
        orw_ [insCtxT_zero, Obj.pair_fst_snd, ← hs]
      have hres := BDeriv.congr (by otype) (by otype) (by otype) he1_4 (by otype) he2_4 (by otype) hA_4
        hg_eq hle1w hle2w hlAw hwk
      have _h := hres; simp only [Δ2, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have h1 := Thm.allE hgen hg; onorm_c at h1; exact h1

/-- Lift any closed external `BDefEq natEnv [] e1 e2 A` directly into `BDeriv natT g` inside `env`! -/
theorem BDeriv.of_closed {e1 e2 A : VExpr}
    (h1cl : e1.ClosedN 0) (h2cl : e2.ClosedN 0) (hAcl : A.ClosedN 0)
    (h : BDefEq natEnv [] e1 e2 A) {g : VExpr} (hg : Tm env Γ g) :
    Thm env Γ (BDeriv natT g (numT (encExpr e1)) (numT (encExpr e2)) (numT (encExpr A))) := by
  have hc_congr : ∀ c : Cert, c.check natT.env 0 natT.deciders = c.check natEnv 0 natT.deciders :=
    Cert.check_congr (fun n => (natEnv_tables.consts n).symm) (fun n => (natEnv_tables.inducts n).symm) 0 _
  obtain ⟨c, hk, hb, hj⟩ := Cert.check_bcomplete (Tables.deciders_spec natEnv_tables) h
  have hcert_num : certNum natT (fun _ => true) (encCert c) = 0 := by
    simp only [certNum, decCert_enc, Cert.usesOnly_all, Bool.true_and, hc_congr, hk, ite_true]
  have hleaf_num : leafNum (encCert c) = 0 :=
    leafNum_eq_zero.2 (by rw [decCert_enc]; exact hb)
  have hj_num : fld 0 (encCert c / 16) = pair 0 (pair (encExpr e1) (pair (encExpr e2) (encExpr A))) := by
    rw [j_enc, hj]; rfl
  have hcert : Thm env Γ (certT natT (fun _ => true) (numT (encCert c)) =ₒ zero) := by
    have h0 := ev_lits (env := env) (Γ := Γ) (certC natT (fun _ => true)) [encCert c]
    rw [certC_computes (T := natT) (fun _ => true), show ([encCert c] : List Nat).getD 0 0 = encCert c from rfl, hcert_num] at h0
    simp only [List.map_cons, List.map_nil, lit_zero] at h0
    have h1 : Thm env Γ (ev (certC natT (fun _ => true)) [numT (encCert c)] =ₒ zero) := by
      orw_ [numT_lit, h0]
    exact h1
  have hleaf : Thm env Γ (leafT (numT (encCert c)) =ₒ zero) := by
    have h0 := ev_lits (env := env) (Γ := Γ) leafC [encCert c]
    rw [leafC_computes, show ([encCert c] : List Nat).getD 0 0 = encCert c from rfl, hleaf_num] at h0
    simp only [List.map_cons, List.map_nil, lit_zero] at h0
    have h1 : Thm env Γ (ev leafC [numT (encCert c)] =ₒ zero) := by
      orw_ [numT_lit, h0]
    exact h1
  have hj_obj : Thm env Γ (jT (numT (encCert c)) =ₒ
      judgT zero (numT (encExpr e1)) (numT (encExpr e2)) (numT (encExpr A))) := by
    have hL := ev_lits (env := env) (Γ := Γ) jC [encCert c]
    have hR := ev_lits (env := env) (Γ := Γ) (judgC (var 0) (var 1) (var 2) (var 3))
      [0, encExpr e1, encExpr e2, encExpr A]
    simp only [eval_jC, eval_judgC, eval_var, List.getD_cons_zero, List.getD_cons_succ,
      List.map_cons, List.map_nil] at hL hR
    rw [hj_num] at hL
    have hL' : Thm env Γ (jT (numT (encCert c)) =ₒ lit (pair 0 (pair (encExpr e1) (pair (encExpr e2) (encExpr A))))) := by
      have h1 : Thm env Γ (ev jC [numT (encCert c)] =ₒ jT (numT (encCert c))) := by
        simp only [jC, xC, jT]
        orw_ [ev_fldC (by otype), ev_divC (by otype), ← div_eq]
      orw_ [← h1, numT_lit, hL]
    have hR' : Thm env Γ (judgT zero (numT (encExpr e1)) (numT (encExpr e2)) (numT (encExpr A)) =ₒ
        lit (pair 0 (pair (encExpr e1) (pair (encExpr e2) (encExpr A))))) := by
      have h1 : Thm env Γ (ev (judgC (var 0) (var 1) (var 2) (var 3))
          [zero, lit (encExpr e1), lit (encExpr e2), lit (encExpr A)] =ₒ
          judgT zero (numT (encExpr e1)) (numT (encExpr e2)) (numT (encExpr A))) := by
        have h2 := ev_judgC (env := env) (Γ := Γ) (p := var 0) (q := var 1) (r := var 2) (s := var 3)
          (l := [zero, lit (encExpr e1), lit (encExpr e2), lit (encExpr A)]) (by otype)
        simp only [obj_simp] at h2
        orw_ [h2, ← numT_lit (encExpr e1), ← numT_lit (encExpr e2), ← numT_lit (encExpr A)]
      simp only [lit_zero] at hR
      orw_ [← h1, hR]
    orw_ [hL', ← hR']
  have hd0 : Thm env Γ (BDeriv natT zero (numT (encExpr e1)) (numT (encExpr e2)) (numT (encExpr A))) :=
    BDeriv.intro Obj.zeroTy (by otype) (by otype) (by otype) (by otype) hcert hleaf hj_obj
  have hlift_cl : ∀ {e : VExpr}, e.ClosedN 0 →
      Thm env Γ (liftT (lit 1) (numT (encExpr e)) zero =ₒ numT (encExpr e)) := fun {e} hcl => by
    have h0 := ev_lits (env := env) (Γ := Γ) liftC [1, encExpr e, 0]
    rw [liftC_computes, show ([1, encExpr e, 0] : List Nat).getD 0 0 = 1 from rfl,
      show ([1, encExpr e, 0] : List Nat).getD 1 0 = encExpr e from rfl,
      show ([1, encExpr e, 0] : List Nat).getD 2 0 = 0 from rfl, liftNum, decExpr_enc,
      hcl.liftN_eq (Nat.zero_le _)] at h0
    simp only [List.map_cons, List.map_nil, lit_zero] at h0
    orw_ [numT_lit (encExpr e), h0]
  exact BDeriv.weak0 natT_consts_closed natT_rules_closed hg (by otype) (by otype) (by otype)
    (hlift_cl h1cl) (hlift_cl h2cl) (hlift_cl hAcl) hd0


end
