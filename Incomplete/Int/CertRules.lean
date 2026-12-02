import Incomplete.Int.Bimodal

/-!
# Internalized `BDefEq` certificate calculus (`BDeriv`)

This module builds a reusable object-level interface to bounded derivation certificates
(`certT T (fun _ => true) c = 0 ∧ leafT c = 0`) inside any `ObjEnv env` (in particular
`bounded natEnv`):

- `BDeriv T g e1 e2 A` is the object proposition asserting the existence of a bounded `T`-certificate
  whose judgment is `g ⊢ e1 ≡ e2 : A`;
- Eliminators `BDeriv.elim1`, `BDeriv.elim2`, `BDeriv.elim3` cleanly unpack 1, 2, or 3 derivations;
- Certificate-level constructors + `BDeriv` introduction rules for ALL inductive `BDefEq` rules:
  `bvar` (0), `symm` (1), `trans` (2), `sortDF` (3), `appDF` (5), `lamDF` (6), `forallEDF` (7),
  `defeqDF` (8), `beta` (9), `eta` (10), `proofIrrel` (11);
- Context-change lemmas for context-independent leaves: `recontext_sort` (3), `recontext_const` (4),
  `recontext_extra` (12).

This calculus is the shared foundation for internalized metatheorems on `Cert` inside `natEnv`.
-/

namespace Incomplete
open Lean4Lean Obj PR

namespace CertRules

/-! ### `BDeriv` predicate, eliminators, and helpers -/

/-- Object-level bounded derivability in tables `T`: there exists a certificate `c` passing both
`certT T (fun _ => true)` and `leafT` with judgment `g ⊢ e1 ≡ e2 : A`. -/
noncomputable def BDeriv (T : Tables) (g e1 e2 A : VExpr) : VExpr :=
  ∃ₒ c, certT T (fun _ => true) c =ₒ zero ∧ₒ (leafT c =ₒ zero ∧ₒ jT c =ₒ judgT g.lift e1.lift e2.lift A.lift)

@[obj_simp] theorem BDeriv_liftN {T : Tables} {g e1 e2 A : VExpr} {n k : Nat} :
    (BDeriv T g e1 e2 A).liftN n k =
      BDeriv T (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (A.liftN n k) := by
  simp only [BDeriv, obj_simp, VExpr.lift, ← VExpr.lift_liftN', Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem BDeriv_inst {T : Tables} {g e1 e2 A e : VExpr} {k : Nat} :
    (BDeriv T g e1 e2 A).inst e k =
      BDeriv T (g.inst e k) (e1.inst e k) (e2.inst e k) (A.inst e k) := by
  simp only [BDeriv, obj_simp, VExpr.lift, Nat.zero_lt_succ, ite_true]

/-- Lookup in a numbered context list: `lookT g i = ev lookC [g, i]`. -/
abbrev lookT (g i : VExpr) : VExpr := ev lookC [g, i]

/-- Level evaluation on a numbered level: `levT l = ev levC [l]`. -/
abbrev levT (l : VExpr) : VExpr := ev levC [l]

/-- Level bound `≤ 1` check on a numbered level: `le1T l = ev (le1C (var 0)) [l]`. -/
abbrev le1T (l : VExpr) : VExpr := ev (le1C (var 0)) [l]

section
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr} {T : Tables}

theorem BDerivTy {g e1 e2 A : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) :
    env.HasType Γ (BDeriv T g e1 e2 A) (.sort .zero) := by
  unfold BDeriv; otype

end

macro_rules
  | `(tactic| otype_rules) => `(tactic| ((with_reducible refine BDerivTy ?_ ?_ ?_ ?_) <;> otype))

section
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr} {T : Tables}

/-- Introduce `BDeriv T g e1 e2 A` from an explicit certificate witness `c`. -/
theorem BDeriv.intro {g e1 e2 A c : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) (hc : Tm env Γ c)
    (hcert : Thm env Γ (certT T (fun _ => true) c =ₒ zero))
    (hleaf : Thm env Γ (leafT c =ₒ zero))
    (hj : Thm env Γ (jT c =ₒ judgT g e1 e2 A)) :
    Thm env Γ (BDeriv T g e1 e2 A) := by
  unfold BDeriv
  refine Thm.exI (by otype) hc ?_
  onorm
  exact Thm.conjI (by otype) (by otype) hcert (Thm.conjI (by otype) (by otype) hleaf hj)

/-- Rewrite the components of `BDeriv` by object equalities. -/
theorem BDeriv.congr {g g' e1 e1' e2 e2' A A' : VExpr}
    (hg : Tm env Γ g) (hg' : Tm env Γ g')
    (he1 : Tm env Γ e1) (he1' : Tm env Γ e1')
    (he2 : Tm env Γ e2) (he2' : Tm env Γ e2')
    (hA : Tm env Γ A) (hA' : Tm env Γ A')
    (eg : Thm env Γ (g =ₒ g')) (ee1 : Thm env Γ (e1 =ₒ e1'))
    (ee2 : Thm env Γ (e2 =ₒ e2')) (eA : Thm env Γ (A =ₒ A'))
    (h : Thm env Γ (BDeriv T g e1 e2 A)) :
    Thm env Γ (BDeriv T g' e1' e2' A') := by
  orw [← eg, ← ee1, ← ee2, ← eA]
  exact h

private theorem certT_liftN_eq (T : Tables) (R : Nat → Bool) (c : VExpr) (n k : Nat) :
    (certT T R c).liftN n k = certT T R (c.liftN n k) := by simp only [obj_simp]

private theorem leafT_liftN_eq (c : VExpr) (n k : Nat) :
    (leafT c).liftN n k = leafT (c.liftN n k) := by simp only [obj_simp]

private theorem jT_liftN_eq (c : VExpr) (n k : Nat) :
    (jT c).liftN n k = jT (c.liftN n k) := by simp only [obj_simp]

private theorem judgT_liftN_eq (g e1 e2 A : VExpr) (n k : Nat) :
    (judgT g e1 e2 A).liftN n k = judgT (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (A.liftN n k) := by
  simp only [obj_simp]

/-- Unpack one `BDeriv` premise into an explicit certificate `c` in an extended context `Δ`. -/
theorem BDeriv.elim1 {g e1 e2 A Q : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hQ : env.HasType Γ Q (.sort .zero))
    (h : Thm env Γ (BDeriv T g e1 e2 A))
    (k : ∀ (Δ : List VExpr) (c : VExpr),
      Tm env Δ c →
      Thm env Δ (certT T (fun _ => true) c =ₒ zero) →
      Thm env Δ (leafT c =ₒ zero) →
      Thm env Δ (jT c =ₒ judgT (g.liftN 2 0) (e1.liftN 2 0) (e2.liftN 2 0) (A.liftN 2 0)) →
      (∀ {X : VExpr}, Tm env Γ X → Tm env Δ (X.liftN 2 0)) →
      (∀ {P : VExpr}, env.HasType Γ P (.sort .zero) → env.HasType Δ (P.liftN 2 0) (.sort .zero)) →
      (∀ {P : VExpr}, Thm env Γ P → Thm env Δ (P.liftN 2 0)) →
      Thm env Δ (Q.liftN 2 0)) :
    Thm env Γ Q := by
  unfold BDeriv at h
  refine Thm.exEHT (by otype) hQ h fun hcT hb => ?_
  let B₀ := certT T (fun _ => true) (.bvar 0) =ₒ zero ∧ₒ
      (leafT (.bvar 0) =ₒ zero ∧ₒ jT (.bvar 0) =ₒ judgT g.lift e1.lift e2.lift A.lift)
  let Δ := B₀ :: nat :: Γ
  have hL : ∀ {X : VExpr}, X.lift.lift = X.liftN 2 0 := fun {X} => by
    simp only [VExpr.lift, VExpr.liftN_liftN]
  have hQeq : Q.lift.lift = Q.liftN 2 0 := hL
  rw [hQeq]
  have hwkT : ∀ {X : VExpr}, Tm env Γ X → Tm env Δ (X.liftN 2 0) := fun hX => by
    rw [← hL]; exact weakNat (B := B₀) (weakNat (B := nat) hX)
  have hwkTy : ∀ {P : VExpr}, env.HasType Γ P (.sort .zero) → env.HasType Δ (P.liftN 2 0) (.sort .zero) := fun hP => by
    rw [← hL]; exact weakTy (B := B₀) (weakTy (B := nat) hP)
  have hwkP : ∀ {P : VExpr}, Thm env Γ P → Thm env Δ (P.liftN 2 0) := fun hP => by
    rw [← hL]; exact (hP.weak (A := nat)).weak (A := B₀)
  have hg' := hwkT hg; have he1' := hwkT he1; have he2' := hwkT he2; have hA' := hwkT hA
  have hb' : Thm env Δ (certT T (fun _ => true) (.bvar 1) =ₒ zero ∧ₒ
      (leafT (.bvar 1) =ₒ zero ∧ₒ
        jT (.bvar 1) =ₒ judgT (g.liftN 2 0) (e1.liftN 2 0) (e2.liftN 2 0) (A.liftN 2 0))) := by
    change Thm env Δ (B₀.liftN 1 0) at hb
    dsimp only [B₀] at hb
    rw [conj_liftN, EqN_liftN, certT_liftN_eq, zero_liftN, conj_liftN, EqN_liftN, leafT_liftN_eq,
      zero_liftN, EqN_liftN, jT_liftN_eq, judgT_liftN_eq] at hb
    simpa only [VExpr.lift, VExpr.liftN_liftN, VExpr.liftN, liftVar, Nat.lt_irrefl, ite_false,
      Nat.add_zero] using hb
  have hcert := Thm.conjE1 (by otype) (by otype) hb'
  have hlj := Thm.conjE2 (by otype) (by otype) hb'
  have hleaf := Thm.conjE1 (by otype) (by otype) hlj
  have hj := Thm.conjE2 (by otype) (by otype) hlj
  exact k Δ (.bvar 1) hcT hcert hleaf hj hwkT hwkTy hwkP

/-- Unpack two `BDeriv` premises into certificates `c₁, c₂` in an extended context `Δ`. -/
theorem BDeriv.elim2 {g1 e11 e12 A1 g2 e21 e22 A2 Q : VExpr}
    (hg1 : Tm env Γ g1) (he11 : Tm env Γ e11) (he12 : Tm env Γ e12) (hA1 : Tm env Γ A1)
    (hg2 : Tm env Γ g2) (he21 : Tm env Γ e21) (he22 : Tm env Γ e22) (hA2 : Tm env Γ A2)
    (hQ : env.HasType Γ Q (.sort .zero))
    (h1 : Thm env Γ (BDeriv T g1 e11 e12 A1)) (h2 : Thm env Γ (BDeriv T g2 e21 e22 A2))
    (k : ∀ (Δ : List VExpr) (c₁ c₂ : VExpr),
      Tm env Δ c₁ → Tm env Δ c₂ →
      Thm env Δ (certT T (fun _ => true) c₁ =ₒ zero) →
      Thm env Δ (leafT c₁ =ₒ zero) →
      Thm env Δ (jT c₁ =ₒ judgT (g1.liftN 4 0) (e11.liftN 4 0) (e12.liftN 4 0) (A1.liftN 4 0)) →
      Thm env Δ (certT T (fun _ => true) c₂ =ₒ zero) →
      Thm env Δ (leafT c₂ =ₒ zero) →
      Thm env Δ (jT c₂ =ₒ judgT (g2.liftN 4 0) (e21.liftN 4 0) (e22.liftN 4 0) (A2.liftN 4 0)) →
      (∀ {X : VExpr}, Tm env Γ X → Tm env Δ (X.liftN 4 0)) →
      (∀ {P : VExpr}, env.HasType Γ P (.sort .zero) → env.HasType Δ (P.liftN 4 0) (.sort .zero)) →
      (∀ {P : VExpr}, Thm env Γ P → Thm env Δ (P.liftN 4 0)) →
      Thm env Δ (Q.liftN 4 0)) :
    Thm env Γ Q := by
  refine BDeriv.elim1 hg1 he11 he12 hA1 hQ h1 fun Δ₁ c₁ hc1T hc1 hl1 hj1 wk1T wk1Ty wk1P => ?_
  have h2' : Thm env Δ₁ (BDeriv T (g2.liftN 2 0) (e21.liftN 2 0) (e22.liftN 2 0) (A2.liftN 2 0)) := by
    have hp := wk1P h2; rwa [BDeriv_liftN] at hp
  refine BDeriv.elim1 (wk1T hg2) (wk1T he21) (wk1T he22) (wk1T hA2) (wk1Ty hQ) h2'
    fun Δ₂ c₂ hc2T hc2 hl2 hj2 wk2T wk2Ty wk2P => ?_
  have h22 : ∀ {X : VExpr}, (X.liftN 2 0).liftN 2 0 = X.liftN 4 0 := fun {X} => by
    simp only [VExpr.liftN_liftN]
  have hc1' : Thm env Δ₂ (certT T (fun _ => true) (c₁.liftN 2 0) =ₒ zero) := by
    have hp := wk2P hc1; rwa [EqN_liftN, certT_liftN_eq, zero_liftN] at hp
  have hl1' : Thm env Δ₂ (leafT (c₁.liftN 2 0) =ₒ zero) := by
    have hp := wk2P hl1; rwa [EqN_liftN, leafT_liftN_eq, zero_liftN] at hp
  have hj1' : Thm env Δ₂ (jT (c₁.liftN 2 0) =ₒ judgT (g1.liftN 4 0) (e11.liftN 4 0) (e12.liftN 4 0) (A1.liftN 4 0)) := by
    have hp := wk2P hj1; rw [EqN_liftN, jT_liftN_eq, judgT_liftN_eq, h22, h22, h22, h22] at hp; exact hp
  have hj2' : Thm env Δ₂ (jT c₂ =ₒ judgT (g2.liftN 4 0) (e21.liftN 4 0) (e22.liftN 4 0) (A2.liftN 4 0)) := by
    rwa [h22, h22, h22, h22] at hj2
  rw [h22]
  exact k Δ₂ (c₁.liftN 2 0) c₂ (wk2T hc1T) hc2T hc1' hl1' hj1' hc2 hl2 hj2'
    (fun hX => by rw [← h22]; exact wk2T (wk1T hX))
    (fun hP => by rw [← h22]; exact wk2Ty (wk1Ty hP))
    (fun hP => by rw [← h22]; exact wk2P (wk1P hP))

/-- Unpack three `BDeriv` premises into certificates `c₁, c₂, c₃` in an extended context `Δ`. -/
theorem BDeriv.elim3 {g1 e11 e12 A1 g2 e21 e22 A2 g3 e31 e32 A3 Q : VExpr}
    (hg1 : Tm env Γ g1) (he11 : Tm env Γ e11) (he12 : Tm env Γ e12) (hA1 : Tm env Γ A1)
    (hg2 : Tm env Γ g2) (he21 : Tm env Γ e21) (he22 : Tm env Γ e22) (hA2 : Tm env Γ A2)
    (hg3 : Tm env Γ g3) (he31 : Tm env Γ e31) (he32 : Tm env Γ e32) (hA3 : Tm env Γ A3)
    (hQ : env.HasType Γ Q (.sort .zero))
    (h1 : Thm env Γ (BDeriv T g1 e11 e12 A1)) (h2 : Thm env Γ (BDeriv T g2 e21 e22 A2))
    (h3 : Thm env Γ (BDeriv T g3 e31 e32 A3))
    (k : ∀ (Δ : List VExpr) (c₁ c₂ c₃ : VExpr),
      Tm env Δ c₁ → Tm env Δ c₂ → Tm env Δ c₃ →
      Thm env Δ (certT T (fun _ => true) c₁ =ₒ zero) →
      Thm env Δ (leafT c₁ =ₒ zero) →
      Thm env Δ (jT c₁ =ₒ judgT (g1.liftN 6 0) (e11.liftN 6 0) (e12.liftN 6 0) (A1.liftN 6 0)) →
      Thm env Δ (certT T (fun _ => true) c₂ =ₒ zero) →
      Thm env Δ (leafT c₂ =ₒ zero) →
      Thm env Δ (jT c₂ =ₒ judgT (g2.liftN 6 0) (e21.liftN 6 0) (e22.liftN 6 0) (A2.liftN 6 0)) →
      Thm env Δ (certT T (fun _ => true) c₃ =ₒ zero) →
      Thm env Δ (leafT c₃ =ₒ zero) →
      Thm env Δ (jT c₃ =ₒ judgT (g3.liftN 6 0) (e31.liftN 6 0) (e32.liftN 6 0) (A3.liftN 6 0)) →
      (∀ {X : VExpr}, Tm env Γ X → Tm env Δ (X.liftN 6 0)) →
      (∀ {P : VExpr}, env.HasType Γ P (.sort .zero) → env.HasType Δ (P.liftN 6 0) (.sort .zero)) →
      (∀ {P : VExpr}, Thm env Γ P → Thm env Δ (P.liftN 6 0)) →
      Thm env Δ (Q.liftN 6 0)) :
    Thm env Γ Q := by
  refine BDeriv.elim2 hg1 he11 he12 hA1 hg2 he21 he22 hA2 hQ h1 h2
    fun Δ₁ c₁ c₂ hc1T hc2T hc1 hl1 hj1 hc2 hl2 hj2 wk1T wk1Ty wk1P => ?_
  have h3' : Thm env Δ₁ (BDeriv T (g3.liftN 4 0) (e31.liftN 4 0) (e32.liftN 4 0) (A3.liftN 4 0)) := by
    have hp := wk1P h3; rwa [BDeriv_liftN] at hp
  refine BDeriv.elim1 (wk1T hg3) (wk1T he31) (wk1T he32) (wk1T hA3) (wk1Ty hQ) h3'
    fun Δ₂ c₃ hc3T hc3 hl3 hj3 wk2T wk2Ty wk2P => ?_
  have h42 : ∀ {X : VExpr}, (X.liftN 4 0).liftN 2 0 = X.liftN 6 0 := fun {X} => by
    simp only [VExpr.liftN_liftN]
  have hc1' : Thm env Δ₂ (certT T (fun _ => true) (c₁.liftN 2 0) =ₒ zero) := by
    have hp := wk2P hc1; rwa [EqN_liftN, certT_liftN_eq, zero_liftN] at hp
  have hl1' : Thm env Δ₂ (leafT (c₁.liftN 2 0) =ₒ zero) := by
    have hp := wk2P hl1; rwa [EqN_liftN, leafT_liftN_eq, zero_liftN] at hp
  have hj1' : Thm env Δ₂ (jT (c₁.liftN 2 0) =ₒ judgT (g1.liftN 6 0) (e11.liftN 6 0) (e12.liftN 6 0) (A1.liftN 6 0)) := by
    have hp := wk2P hj1; rw [EqN_liftN, jT_liftN_eq, judgT_liftN_eq, h42, h42, h42, h42] at hp; exact hp
  have hc2' : Thm env Δ₂ (certT T (fun _ => true) (c₂.liftN 2 0) =ₒ zero) := by
    have hp := wk2P hc2; rwa [EqN_liftN, certT_liftN_eq, zero_liftN] at hp
  have hl2' : Thm env Δ₂ (leafT (c₂.liftN 2 0) =ₒ zero) := by
    have hp := wk2P hl2; rwa [EqN_liftN, leafT_liftN_eq, zero_liftN] at hp
  have hj2' : Thm env Δ₂ (jT (c₂.liftN 2 0) =ₒ judgT (g2.liftN 6 0) (e21.liftN 6 0) (e22.liftN 6 0) (A2.liftN 6 0)) := by
    have hp := wk2P hj2; rw [EqN_liftN, jT_liftN_eq, judgT_liftN_eq, h42, h42, h42, h42] at hp; exact hp
  have hj3' : Thm env Δ₂ (jT c₃ =ₒ judgT (g3.liftN 6 0) (e31.liftN 6 0) (e32.liftN 6 0) (A3.liftN 6 0)) := by
    rwa [h42, h42, h42, h42] at hj3
  rw [h42]
  exact k Δ₂ (c₁.liftN 2 0) (c₂.liftN 2 0) c₃ (wk2T hc1T) (wk2T hc2T) hc3T
    hc1' hl1' hj1' hc2' hl2' hj2' hc3 hl3 hj3'
    (fun hX => by rw [← h42]; exact wk2T (wk1T hX))
    (fun hP => by rw [← h42]; exact wk2Ty (wk1Ty hP))
    (fun hP => by rw [← h42]; exact wk2P (wk1P hP))

/-! ### Shared helpers for certificate verification -/

/-- Helper for `histAt` at a field `p` of payload `x` in `tagT 16 t x` (`t ≥ 1`). -/
theorem histAt_cert_field {t : Nat} (ht : 0 < t) {p : PR} {x c : VExpr}
    (hx : Tm env Γ x) (hc : Tm env Γ c)
    (hp : Thm env Γ (ev p [tagT 16 t x, hist (certStep T (fun _ => true)) (tagT 16 t x)] =ₒ c))
    (hle : Thm env Γ (c ≤ₒ x)) :
    Thm env Γ (ev (histAt p) [tagT 16 t x, hist (certStep T (fun _ => true)) (tagT 16 t x)] =ₒ
      certT T (fun _ => true) c) := by
  obtain ⟨t', rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  have hlt : Thm env Γ (c <ₒ tagT 16 (t' + 1) x) :=
    lt_of_le_of_lt hc hx (by otype) hle (lt_tag (by decide) hx (litTy t'))
  exact histAt_cert (T := T) (R := fun _ => true) (by otype) hp hc hlt

/-- Helper for `histAt` in `leafStep` at a field `p` of payload `x` in `tagT 16 t x` (`t ≥ 1`). -/
theorem histAt_leaf_field {t : Nat} (ht : 0 < t) {p : PR} {x c : VExpr}
    (hx : Tm env Γ x) (hc : Tm env Γ c)
    (hp : Thm env Γ (ev p [tagT 16 t x, hist leafStep (tagT 16 t x)] =ₒ c))
    (hle : Thm env Γ (c ≤ₒ x)) :
    Thm env Γ (ev (histAt p) [tagT 16 t x, hist leafStep (tagT 16 t x)] =ₒ leafT c) := by
  obtain ⟨t', rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  have hlt : Thm env Γ (c <ₒ tagT 16 (t' + 1) x) :=
    lt_of_le_of_lt hc hx (by otype) hle (lt_tag (by decide) hx (litTy t'))
  orw [ev_histAt (by otype) (by otype), hp]
  exact nth_hist_lt bnd_leafStep hc (by otype) hlt

/-! ### Tuple projections -/

theorem tuple2 {a b x : VExpr} (h0 : Tm env Γ a) (h1 : Tm env Γ b) (hx : x = pair a b) :
    Thm env Γ (fldT 0 x =ₒ a) ∧ Thm env Γ (restT 1 x =ₒ b) := by
  subst hx; exact ⟨fldT_pair_zero h0 h1, restT_pair_succ h0 h1 0⟩

theorem tuple3 {a b c x : VExpr} (h0 : Tm env Γ a) (h1 : Tm env Γ b) (h2 : Tm env Γ c)
    (hx : x = pair a (pair b c)) :
    Thm env Γ (fldT 0 x =ₒ a) ∧ Thm env Γ (fldT 1 x =ₒ b) ∧ Thm env Γ (restT 2 x =ₒ c) := by
  subst hx
  refine ⟨fldT_pair_zero h0 (by otype), ?_, ?_⟩
  · orw [fldT_pair_succ h0 (by otype), fldT_pair_zero h1 h2]
  · orw [restT_pair_succ h0 (by otype), restT_pair_succ h1 h2]

theorem tuple4 {a b c d x : VExpr} (h0 : Tm env Γ a) (h1 : Tm env Γ b) (h2 : Tm env Γ c)
    (h3 : Tm env Γ d) (hx : x = pair a (pair b (pair c d))) :
    Thm env Γ (fldT 0 x =ₒ a) ∧ Thm env Γ (fldT 1 x =ₒ b) ∧
    Thm env Γ (fldT 2 x =ₒ c) ∧ Thm env Γ (restT 3 x =ₒ d) := by
  subst hx
  refine ⟨fldT_pair_zero h0 (by otype), ?_, ?_, ?_⟩
  · orw [fldT_pair_succ h0 (by otype), fldT_pair_zero h1 (by otype)]
  · orw [fldT_pair_succ h0 (by otype), fldT_pair_succ h1 (by otype), fldT_pair_zero h2 h3]
  · orw [restT_pair_succ h0 (by otype), restT_pair_succ h1 (by otype), restT_pair_succ h2 h3]

theorem tuple5 {a b c d e x : VExpr} (h0 : Tm env Γ a) (h1 : Tm env Γ b) (h2 : Tm env Γ c)
    (h3 : Tm env Γ d) (h4 : Tm env Γ e) (hx : x = pair a (pair b (pair c (pair d e)))) :
    Thm env Γ (fldT 0 x =ₒ a) ∧ Thm env Γ (fldT 1 x =ₒ b) ∧
    Thm env Γ (fldT 2 x =ₒ c) ∧ Thm env Γ (fldT 3 x =ₒ d) ∧ Thm env Γ (restT 4 x =ₒ e) := by
  subst hx
  refine ⟨fldT_pair_zero h0 (by otype), ?_, ?_, ?_, ?_⟩
  · orw [fldT_pair_succ h0 (by otype), fldT_pair_zero h1 (by otype)]
  · orw [fldT_pair_succ h0 (by otype), fldT_pair_succ h1 (by otype), fldT_pair_zero h2 (by otype)]
  · orw [fldT_pair_succ h0 (by otype), fldT_pair_succ h1 (by otype), fldT_pair_succ h2 (by otype),
      fldT_pair_zero h3 h4]
  · orw [restT_pair_succ h0 (by otype), restT_pair_succ h1 (by otype), restT_pair_succ h2 (by otype),
      restT_pair_succ h3 h4]

theorem tuple6 {a b c d e f x : VExpr} (h0 : Tm env Γ a) (h1 : Tm env Γ b) (h2 : Tm env Γ c)
    (h3 : Tm env Γ d) (h4 : Tm env Γ e) (h5 : Tm env Γ f)
    (hx : x = pair a (pair b (pair c (pair d (pair e f))))) :
    Thm env Γ (fldT 0 x =ₒ a) ∧ Thm env Γ (fldT 1 x =ₒ b) ∧
    Thm env Γ (fldT 2 x =ₒ c) ∧ Thm env Γ (fldT 3 x =ₒ d) ∧
    Thm env Γ (fldT 4 x =ₒ e) ∧ Thm env Γ (restT 5 x =ₒ f) := by
  subst hx
  refine ⟨fldT_pair_zero h0 (by otype), ?_, ?_, ?_, ?_, ?_⟩
  · orw [fldT_pair_succ h0 (by otype), fldT_pair_zero h1 (by otype)]
  · orw [fldT_pair_succ h0 (by otype), fldT_pair_succ h1 (by otype), fldT_pair_zero h2 (by otype)]
  · orw [fldT_pair_succ h0 (by otype), fldT_pair_succ h1 (by otype), fldT_pair_succ h2 (by otype),
      fldT_pair_zero h3 (by otype)]
  · orw [fldT_pair_succ h0 (by otype), fldT_pair_succ h1 (by otype), fldT_pair_succ h2 (by otype),
      fldT_pair_succ h3 (by otype), fldT_pair_zero h4 h5]
  · orw [restT_pair_succ h0 (by otype), restT_pair_succ h1 (by otype), restT_pair_succ h2 (by otype),
      restT_pair_succ h3 (by otype), restT_pair_succ h4 h5]

theorem tuple7 {a b c d e f g x : VExpr} (h0 : Tm env Γ a) (h1 : Tm env Γ b) (h2 : Tm env Γ c)
    (h3 : Tm env Γ d) (h4 : Tm env Γ e) (h5 : Tm env Γ f) (h6 : Tm env Γ g)
    (hx : x = pair a (pair b (pair c (pair d (pair e (pair f g)))))) :
    Thm env Γ (fldT 0 x =ₒ a) ∧ Thm env Γ (fldT 1 x =ₒ b) ∧
    Thm env Γ (fldT 2 x =ₒ c) ∧ Thm env Γ (fldT 3 x =ₒ d) ∧
    Thm env Γ (fldT 4 x =ₒ e) ∧ Thm env Γ (fldT 5 x =ₒ f) ∧ Thm env Γ (restT 6 x =ₒ g) := by
  subst hx
  refine ⟨fldT_pair_zero h0 (by otype), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · orw [fldT_pair_succ h0 (by otype), fldT_pair_zero h1 (by otype)]
  · orw [fldT_pair_succ h0 (by otype), fldT_pair_succ h1 (by otype), fldT_pair_zero h2 (by otype)]
  · orw [fldT_pair_succ h0 (by otype), fldT_pair_succ h1 (by otype), fldT_pair_succ h2 (by otype),
      fldT_pair_zero h3 (by otype)]
  · orw [fldT_pair_succ h0 (by otype), fldT_pair_succ h1 (by otype), fldT_pair_succ h2 (by otype),
      fldT_pair_succ h3 (by otype), fldT_pair_zero h4 (by otype)]
  · orw [fldT_pair_succ h0 (by otype), fldT_pair_succ h1 (by otype), fldT_pair_succ h2 (by otype),
      fldT_pair_succ h3 (by otype), fldT_pair_succ h4 (by otype), fldT_pair_zero h5 h6]
  · orw [restT_pair_succ h0 (by otype), restT_pair_succ h1 (by otype), restT_pair_succ h2 (by otype),
      restT_pair_succ h3 (by otype), restT_pair_succ h4 (by otype), restT_pair_succ h5 h6]

/-- Generic `jT (tagT 16 t (pair j rest)) =ₒ j`. -/
theorem jT_tag_pair {t : Nat} (ht : t < 16) {j rest : VExpr} (hj : Tm env Γ j) (hr : Tm env Γ rest) :
    Thm env Γ (jT (tagT 16 t (pair j rest)) =ₒ j) := by
  simp only [jT]
  orw [div_tag (by decide) (by otype : Tm env Γ (pair j rest)) (litTy t) (lit_lt ht), fldT_pair_zero hj hr]

/-- Helper for `ev (levAt p) l =ₒ levT (ev p l)`. -/
theorem ev_levAt {p : PR} {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev (levAt p) l =ₒ levT (ev p l)) := by
  simp only [levAt, levT]
  orw [ev_push rfl hl]
  rw [ev_take 1 (by unfold levC; have := bnd_levStep; obnd)]
  simp only [List.take_succ_cons, List.take_zero]
  orefl

/-- Helper for `ev (le1C p) l =ₒ le1T (ev p l)`. -/
theorem ev_le1C {p : PR} {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev (le1C p) l =ₒ le1T (ev p l)) := by
  have hp : Tm env Γ (ev p l) := evTy (f := p) hl
  have hl1 : Tms env Γ [ev p l] := .cons hp .nil
  have h1 : Thm env Γ (ev (levAt p) l =ₒ levT (ev p l)) := ev_levAt hl
  have h2 : Thm env Γ (ev (levAt (var 0)) [ev p l] =ₒ levT (ev p l)) := by
    have h := ev_levAt (p := var 0) hl1
    rw [ev_var] at h; exact h
  simp only [le1T, le1C, andz, notz]
  orw [ev_ifz' hl, ev_ifz' hl, ev_ifz' hl,
    ev_ifz' hl1, ev_ifz' hl1, ev_ifz' hl1,
    ev_leq rfl hl, ev_leq rfl hl1, h1, h2]

/-- Helper: `notz x =ₒ zero` when `x =ₒ S m`. -/
theorem ev_notz_succ {p : PR} {l : List VExpr} {m : VExpr} (hl : Tms env Γ l) (hm : Tm env Γ m)
    (h : Thm env Γ (ev p l =ₒ S m)) :
    Thm env Γ (ev (notz p) l =ₒ zero) := by
  unfold notz
  orw [ev_ifz_succ rfl hl hm h]

/-! ### Tag 0: `bvar` -/

def bvarT (g i A : VExpr) : VExpr :=
  tagT 16 0 (pair (judgT g (tagT 7 0 i) (tagT 7 0 i) A) i)

theorem BDeriv.bvar {g i A : VExpr} (hg : Tm env Γ g) (hi : Tm env Γ i) (hA : Tm env Γ A)
    (hlook : Thm env Γ (lookT g i =ₒ S A)) :
    Thm env Γ (BDeriv T g (tagT 7 0 i) (tagT 7 0 i) A) := by
  generalize hti : tagT 7 0 i = ti
  have htiT : Tm env Γ ti := by subst hti; otype
  generalize hx : pair (judgT g ti ti A) i = x
  have hxT : Tm env Γ x := by subst hx; otype
  obtain ⟨x0, x1⟩ := tuple2 (by otype) hi hx.symm
  obtain ⟨j0, j1, j2, j3⟩ := tuple4 (x := judgT g ti ti A) hg htiT htiT hA rfl
  refine BDeriv.intro hg htiT htiT hA (by otype : Tm env Γ (tagT 16 0 x)) ?_ ?_ ?_
  · generalize hn : tagT 16 0 x = n
    have hnT : Tm env Γ n := by subst hn; otype
    generalize hH : hist (certStep T (fun _ => true)) n = H
    have hHT : Tm env Γ H := by subst hH; otype
    have hl : Tms env Γ [n, H] := by otype
    have hX : Thm env Γ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw [ev_divC hl, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 0) (lit_lt (by decide))
    have hJ : Thm env Γ (ev jC [n, H] =ₒ judgT g ti ti A) := by
      show Thm env Γ (ev (fldC 0 xC) [n, H] =ₒ _); orw [ev_fldC (i := 0) (p := xC) hl, hX, x0]
    have hJ0 : Thm env Γ (ev (fldC 0 jC) [n, H] =ₒ g) := by
      orw [ev_fldC (i := 0) (p := jC) hl, hJ, j0]
    have hJ1 : Thm env Γ (ev (fldC 1 jC) [n, H] =ₒ ti) := by
      orw [ev_fldC (i := 1) (p := jC) hl, hJ, j1]
    have hJ2 : Thm env Γ (ev (fldC 2 jC) [n, H] =ₒ ti) := by
      orw [ev_fldC (i := 2) (p := jC) hl, hJ, j2]
    have hJ3 : Thm env Γ (ev (restC 3 jC) [n, H] =ₒ A) := by
      orw [ev_restC (i := 3) (p := jC) hl, hJ, j3]
    have hR1 : Thm env Γ (ev (restC 1 xC) [n, H] =ₒ i) := by
      orw [ev_restC (i := 1) (p := xC) hl, hX, x1]
    orw [certT_eq hnT]; rw [hH]
    have hstep := ev_certStep_tag (T := T) (R := fun _ => true) (t := 0) (by decide) hxT hHT
    rw [ite_eq_left rfl, show add (mul (lit 16) x) (lit 0) = n from hn] at hstep
    orw [hstep]; unfold ruleC bvarC
    refine ev_andz_zero rfl hl ?_ (ev_andz_zero rfl hl ?_ ?_)
    · refine ev_eqz_of_eq hl ?_; orw [hJ1, ev_tagC hl, hR1]; rw [← hti]; orefl
    · refine ev_eqz_of_eq hl ?_; orw [hJ2, ev_tagC hl, hR1]; rw [← hti]; orefl
    · refine ev_eqz_of_eq hl ?_
      orw [ev_comp2 rfl hl]
      rw [ev_take 2 (bnd_lookC_le (by decide))]
      simp only [List.take_succ_cons, List.take_zero]
      orw [hJ0, hR1, hlook, hJ3]
  · generalize hn : tagT 16 0 x = n
    have hnT : Tm env Γ n := by subst hn; otype
    generalize hH : hist leafStep n = H
    have hHT : Tm env Γ H := by subst hH; otype
    orw [leafT_eq hnT]; rw [hH]
    have hstep := ev_leafStep_tag (t := 0) (by decide) hxT hHT
    rw [show add (mul (lit 16) x) (lit 0) = n from hn] at hstep
    orw [hstep]
  · subst hx; exact jT_tag_pair (by decide) (by otype) hi

/-! ### Tag 1: `symm` -/

theorem BDeriv.symm {g e1 e2 A : VExpr} (hg : Tm env Γ g) (he1 : Tm env Γ e1)
    (he2 : Tm env Γ e2) (hA : Tm env Γ A) (h : Thm env Γ (BDeriv T g e2 e1 A)) :
    Thm env Γ (BDeriv T g e1 e2 A) := by
  refine BDeriv.elim1 hg he2 he1 hA (by otype) h fun Δ c hcT hcert hleaf hj wkT _ _ => ?_
  rw [BDeriv_liftN]
  generalize hgg : g.liftN 2 0 = g' at hj ⊢
  generalize he1g : e1.liftN 2 0 = e1' at hj ⊢
  generalize he2g : e2.liftN 2 0 = e2' at hj ⊢
  generalize hAg : A.liftN 2 0 = A' at hj ⊢
  have hg' : Tm env Δ g' := by subst hgg; exact wkT hg
  have he1' : Tm env Δ e1' := by subst he1g; exact wkT he1
  have he2' : Tm env Δ e2' := by subst he2g; exact wkT he2
  have hA' : Tm env Δ A' := by subst hAg; exact wkT hA
  generalize hx : pair (judgT g' e1' e2' A') c = x
  have hxT : Tm env Δ x := by subst hx; otype
  obtain ⟨x0, x1⟩ := tuple2 (by otype) hcT hx.symm
  have ⟨j0, j1, j2, j3⟩ := tuple4 (x := judgT g' e1' e2' A') hg' he1' he2' hA' rfl
  refine BDeriv.intro hg' he1' he2' hA' (by otype : Tm env Δ (tagT 16 1 x)) ?_ ?_ ?_
  · generalize hn : tagT 16 1 x = n
    have hnT : Tm env Δ n := by subst hn; otype
    generalize hH : hist (certStep T (fun _ => true)) n = H
    have hHT : Tm env Δ H := by subst hH; otype
    have hl : Tms env Δ [n, H] := by otype
    have hX : Thm env Δ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw [ev_divC hl, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 1) (lit_lt (by decide))
    have hJ : Thm env Δ (ev jC [n, H] =ₒ judgT g' e1' e2' A') := by
      show Thm env Δ (ev (fldC 0 xC) [n, H] =ₒ _); orw [ev_fldC hl, hX, x0]
    have hR1 : Thm env Δ (ev (restC 1 xC) [n, H] =ₒ c) := by orw [ev_restC hl, hX, x1]
    orw [certT_eq hnT]; rw [hH]
    have hstep := ev_certStep_tag (T := T) (R := fun _ => true) (t := 1) (by decide) hxT hHT
    rw [ite_eq_left rfl, show add (mul (lit 16) x) (lit 1) = n from hn] at hstep
    orw [hstep]; unfold ruleC symmC
    refine ev_andz_zero rfl hl ?_ ?_
    · refine ev_eqz_of_eq hl ?_
      orw [ev_childJC hl, hR1, hj, ev_judgC hl, ev_fldC hl, ev_fldC hl, ev_fldC hl, ev_restC hl,
        hJ, j0, j1, j2, j3]
    · rw [← hH, ← hn]
      orw [histAt_cert_field (by decide) hxT hcT (by rw [hn, hH]; exact hR1)
        (by orw [← x1]; exact restT_le 1 hxT), hcert]
  · generalize hn : tagT 16 1 x = n
    have hnT : Tm env Δ n := by subst hn; otype
    generalize hH : hist leafStep n = H
    have hHT : Tm env Δ H := by subst hH; otype
    have hl : Tms env Δ [n, H] := by otype
    have hX : Thm env Δ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw [ev_divC hl, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 1) (lit_lt (by decide))
    have hR1 : Thm env Δ (ev (restC 1 xC) [n, H] =ₒ c) := by orw [ev_restC hl, hX, x1]
    orw [leafT_eq hnT]; rw [hH]
    have hstep := ev_leafStep_tag (t := 1) (by decide) hxT hHT
    rw [show add (mul (lit 16) x) (lit 1) = n from hn] at hstep
    orw [hstep]; simp only [leafRule]
    rw [← hH, ← hn]
    orw [histAt_leaf_field (by decide) hxT hcT (by rw [hn, hH]; exact hR1)
      (by orw [← x1]; exact restT_le 1 hxT), hleaf]
  · subst hx; exact jT_tag_pair (by decide) (by otype) hcT

/-! ### Tag 2: `trans` -/

theorem BDeriv.trans {g e1 m e2 A : VExpr} (hg : Tm env Γ g) (he1 : Tm env Γ e1)
    (hm : Tm env Γ m) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (h1 : Thm env Γ (BDeriv T g e1 m A)) (h2 : Thm env Γ (BDeriv T g m e2 A)) :
    Thm env Γ (BDeriv T g e1 e2 A) := by
  refine BDeriv.elim2 hg he1 hm hA hg hm he2 hA (by otype) h1 h2
    fun Δ c1 c2 hc1T hc2T hc1 hl1 hj1 hc2 hl2 hj2 wkT _ _ => ?_
  rw [BDeriv_liftN]
  generalize hgg : g.liftN 4 0 = g' at hj1 hj2 ⊢
  generalize he1g : e1.liftN 4 0 = e1' at hj1 ⊢
  generalize hmg : m.liftN 4 0 = m' at hj1 hj2
  generalize he2g : e2.liftN 4 0 = e2' at hj2 ⊢
  generalize hAg : A.liftN 4 0 = A' at hj1 hj2 ⊢
  have hg' : Tm env Δ g' := by subst hgg; exact wkT hg
  have he1' : Tm env Δ e1' := by subst he1g; exact wkT he1
  have hm' : Tm env Δ m' := by subst hmg; exact wkT hm
  have he2' : Tm env Δ e2' := by subst he2g; exact wkT he2
  have hA' : Tm env Δ A' := by subst hAg; exact wkT hA
  generalize hx : pair (judgT g' e1' e2' A') (pair m' (pair c1 c2)) = x
  have hxT : Tm env Δ x := by subst hx; otype
  obtain ⟨x0, x1, x2, x3⟩ := tuple4 (by otype) hm' hc1T hc2T hx.symm
  have ⟨j0, j1, j2, j3⟩ := tuple4 (x := judgT g' e1' e2' A') hg' he1' he2' hA' rfl
  refine BDeriv.intro hg' he1' he2' hA' (by otype : Tm env Δ (tagT 16 2 x)) ?_ ?_ ?_
  · generalize hn : tagT 16 2 x = n
    have hnT : Tm env Δ n := by subst hn; otype
    generalize hH : hist (certStep T (fun _ => true)) n = H
    have hHT : Tm env Δ H := by subst hH; otype
    have hl : Tms env Δ [n, H] := by otype
    have hX : Thm env Δ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw [ev_divC hl, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 2) (lit_lt (by decide))
    have hJ : Thm env Δ (ev jC [n, H] =ₒ judgT g' e1' e2' A') := by
      show Thm env Δ (ev (fldC 0 xC) [n, H] =ₒ _); orw [ev_fldC hl, hX, x0]
    have hF1 : Thm env Δ (ev (fldC 1 xC) [n, H] =ₒ m') := by orw [ev_fldC hl, hX, x1]
    have hF2 : Thm env Δ (ev (fldC 2 xC) [n, H] =ₒ c1) := by orw [ev_fldC hl, hX, x2]
    have hR3 : Thm env Δ (ev (restC 3 xC) [n, H] =ₒ c2) := by orw [ev_restC hl, hX, x3]
    orw [certT_eq hnT]; rw [hH]
    have hstep := ev_certStep_tag (T := T) (R := fun _ => true) (t := 2) (by decide) hxT hHT
    rw [ite_eq_left rfl, show add (mul (lit 16) x) (lit 2) = n from hn] at hstep
    orw [hstep]; unfold ruleC transC
    refine ev_andz_zero rfl hl ?_ (ev_andz_zero rfl hl ?_ (ev_andz_zero rfl hl ?_ ?_))
    · refine ev_eqz_of_eq hl ?_
      orw [ev_childJC hl, hF2, hj1, ev_judgC hl, hF1, ev_fldC hl, ev_fldC hl, ev_restC hl, hJ, j0, j1, j3]
    · refine ev_eqz_of_eq hl ?_
      orw [ev_childJC hl, hR3, hj2, ev_judgC hl, hF1, ev_fldC hl, ev_fldC hl, ev_restC hl, hJ, j0, j2, j3]
    · rw [← hH, ← hn]
      orw [histAt_cert_field (by decide) hxT hc1T (by rw [hn, hH]; exact hF2)
        (by orw [← x2]; exact fldT_le 2 hxT), hc1]
    · rw [← hH, ← hn]
      orw [histAt_cert_field (by decide) hxT hc2T (by rw [hn, hH]; exact hR3)
        (by orw [← x3]; exact restT_le 3 hxT), hc2]
  · generalize hn : tagT 16 2 x = n
    have hnT : Tm env Δ n := by subst hn; otype
    generalize hH : hist leafStep n = H
    have hHT : Tm env Δ H := by subst hH; otype
    have hl : Tms env Δ [n, H] := by otype
    have hX : Thm env Δ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw [ev_divC hl, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 2) (lit_lt (by decide))
    have hF2 : Thm env Δ (ev (fldC 2 xC) [n, H] =ₒ c1) := by orw [ev_fldC hl, hX, x2]
    have hR3 : Thm env Δ (ev (restC 3 xC) [n, H] =ₒ c2) := by orw [ev_restC hl, hX, x3]
    orw [leafT_eq hnT]; rw [hH]
    have hstep := ev_leafStep_tag (t := 2) (by decide) hxT hHT
    rw [show add (mul (lit 16) x) (lit 2) = n from hn] at hstep
    orw [hstep]; simp only [leafRule]
    refine ev_andz_zero rfl hl ?_ ?_
    · rw [← hH, ← hn]
      orw [histAt_leaf_field (by decide) hxT hc1T (by rw [hn, hH]; exact hF2)
        (by orw [← x2]; exact fldT_le 2 hxT), hl1]
    · rw [← hH, ← hn]
      orw [histAt_leaf_field (by decide) hxT hc2T (by rw [hn, hH]; exact hR3)
        (by orw [← x3]; exact restT_le 3 hxT), hl2]
  · subst hx; exact jT_tag_pair (by decide) (by otype) (by otype)

/-! ### Tag 3: `sortDF` -/

theorem BDeriv.sortDF {g l l' : VExpr} (hg : Tm env Γ g) (hl : Tm env Γ l) (hl' : Tm env Γ l')
    (he1 : Thm env Γ (levT l =ₒ lit 1)) (he2 : Thm env Γ (levT l' =ₒ lit 1)) :
    Thm env Γ (BDeriv T g (tagT 7 1 l) (tagT 7 1 l') (tagT 7 1 (tagT 4 1 l))) := by
  generalize hx : pair (judgT g (tagT 7 1 l) (tagT 7 1 l') (tagT 7 1 (tagT 4 1 l))) (pair l l') = x
  have hxT : Tm env Γ x := by subst hx; otype
  obtain ⟨x0, x1, x2⟩ := tuple3 (by otype) hl hl' hx.symm
  have ⟨j0, _, _, _⟩ := tuple4 (x := judgT g (tagT 7 1 l) (tagT 7 1 l') (tagT 7 1 (tagT 4 1 l)))
    hg (by otype) (by otype) (by otype) rfl
  refine BDeriv.intro hg (by otype) (by otype) (by otype) (by otype : Tm env Γ (tagT 16 3 x)) ?_ ?_ ?_
  · generalize hn : tagT 16 3 x = n
    have hnT : Tm env Γ n := by subst hn; otype
    generalize hH : hist (certStep T (fun _ => true)) n = H
    have hHT : Tm env Γ H := by subst hH; otype
    have hL : Tms env Γ [n, H] := by otype
    have hX : Thm env Γ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw [ev_divC hL, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 3) (lit_lt (by decide))
    have hJ : Thm env Γ (ev jC [n, H] =ₒ judgT g (tagT 7 1 l) (tagT 7 1 l') (tagT 7 1 (tagT 4 1 l))) := by
      show Thm env Γ (ev (fldC 0 xC) [n, H] =ₒ _); orw [ev_fldC hL, hX, x0]
    have hF1 : Thm env Γ (ev (fldC 1 xC) [n, H] =ₒ l) := by orw [ev_fldC hL, hX, x1]
    have hR2 : Thm env Γ (ev (restC 2 xC) [n, H] =ₒ l') := by orw [ev_restC hL, hX, x2]
    have hlv1 : Thm env Γ (ev (levAt (fldC 1 xC)) [n, H] =ₒ lit 1) := by
      orw [ev_levAt hL, hF1, he1]
    have hlv2 : Thm env Γ (ev (levAt (restC 2 xC)) [n, H] =ₒ lit 1) := by
      orw [ev_levAt hL, hR2, he2]
    orw [certT_eq hnT]; rw [hH]
    have hstep := ev_certStep_tag (T := T) (R := fun _ => true) (t := 3) (by decide) hxT hHT
    rw [ite_eq_left rfl, show add (mul (lit 16) x) (lit 3) = n from hn] at hstep
    orw [hstep]; unfold ruleC sortDFC
    refine ev_andz_zero rfl hL ?_ (ev_andz_zero rfl hL ?_ (ev_andz_zero rfl hL ?_ ?_))
    · refine ev_eqz_of_eq hL ?_
      orw [hJ, ev_judgC hL, ev_fldC hL, hJ, j0, ev_tagC hL, ev_tagC hL, ev_tagC hL, ev_tagC hL, hF1, hR2]
    · exact ev_notz_succ hL Obj.zeroTy hlv1
    · exact ev_notz_succ hL Obj.zeroTy hlv2
    · refine ev_eqz_of_eq hL ?_; orw [hlv1, hlv2]
  · generalize hn : tagT 16 3 x = n
    have hnT : Tm env Γ n := by subst hn; otype
    generalize hH : hist leafStep n = H
    have hHT : Tm env Γ H := by subst hH; otype
    have hL : Tms env Γ [n, H] := by otype
    have hX : Thm env Γ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw [ev_divC hL, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 3) (lit_lt (by decide))
    have hF1 : Thm env Γ (ev (fldC 1 xC) [n, H] =ₒ l) := by orw [ev_fldC hL, hX, x1]
    orw [leafT_eq hnT]; rw [hH]
    have hstep := ev_leafStep_tag (t := 3) (by decide) hxT hHT
    rw [show add (mul (lit 16) x) (lit 3) = n from hn] at hstep
    orw [hstep]; simp only [leafRule, nz]
    refine ev_andz_zero rfl hL ?_ (by rw [ev_num]; orefl)
    refine ev_eqz_of_eq hL ?_
    rw [ev_num]
    orw [ev_levAt hL, hF1, he1]
  · subst hx; exact jT_tag_pair (by decide) (by otype) (by otype)

/-! ### Tag 5: `appDF` -/

theorem BDeriv.appDF {g A B f f' a a' : VExpr}
    (hg : Tm env Γ g) (hA : Tm env Γ A) (hB : Tm env Γ B)
    (hf : Tm env Γ f) (hf' : Tm env Γ f') (ha : Tm env Γ a) (ha' : Tm env Γ a')
    (h1 : Thm env Γ (BDeriv T g f f' (tagT 7 5 (pair A B))))
    (h2 : Thm env Γ (BDeriv T g a a' A)) :
    Thm env Γ (BDeriv T g (tagT 7 3 (pair f a)) (tagT 7 3 (pair f' a')) (instT B a zero)) := by
  refine BDeriv.elim2 hg hf hf' (by otype) hg ha ha' hA (by otype) h1 h2
    fun Δ c1 c2 hc1T hc2T hc1 hl1 hj1 hc2 hl2 hj2 wkT _ _ => ?_
  rw [BDeriv_liftN]
  have hL4_5 : (tagT 7 5 (pair A B)).liftN 4 0 = tagT 7 5 (pair (A.liftN 4 0) (B.liftN 4 0)) := by
    simp only [obj_simp]
  have hL4_3a : (tagT 7 3 (pair f a)).liftN 4 0 = tagT 7 3 (pair (f.liftN 4 0) (a.liftN 4 0)) := by
    simp only [obj_simp]
  have hL4_3b : (tagT 7 3 (pair f' a')).liftN 4 0 = tagT 7 3 (pair (f'.liftN 4 0) (a'.liftN 4 0)) := by
    simp only [obj_simp]
  have hL4_i : (instT B a zero).liftN 4 0 = instT (B.liftN 4 0) (a.liftN 4 0) zero := by
    simp only [obj_simp]
  rw [hL4_5] at hj1
  rw [hL4_3a, hL4_3b, hL4_i]
  have hg' := wkT hg; have hA' := wkT hA; have hB' := wkT hB
  have hf'1 := wkT hf; have hf'2 := wkT hf'; have ha'1 := wkT ha; have ha'2 := wkT ha'
  exact BDeriv.intro hg' (by otype) (by otype) (by otype)
    (by otype : Tm env Δ (appT (g.liftN 4 0) (A.liftN 4 0) (B.liftN 4 0) (f.liftN 4 0) (f'.liftN 4 0) (a.liftN 4 0) (a'.liftN 4 0) c1 c2))
    (certT_appT hg' hA' hB' hf'1 hf'2 ha'1 ha'2 hc1T hc2T rfl hc1 hc2 hj1 hj2)
    (leafT_appT hg' hA' hB' hf'1 hf'2 ha'1 ha'2 hc1T hc2T hl1 hl2)
    (jT_appT hg' hA' hB' hf'1 hf'2 ha'1 ha'2 hc1T hc2T)

/-! ### Tag 6: `lamDF` -/

def lamT (g u A A' b b' B c1 c2 : VExpr) : VExpr :=
  tagT 16 6 (pair (judgT g (tagT 7 4 (pair A b)) (tagT 7 4 (pair A' b')) (tagT 7 5 (pair A B)))
    (pair u (pair A (pair A' (pair b (pair b' (pair B (pair c1 c2))))))))

theorem certT_lamT {g u A A' b b' B c1 c2 : VExpr}
    (hg : Tm env Γ g) (hu : Tm env Γ u) (hA : Tm env Γ A) (hA' : Tm env Γ A')
    (hb : Tm env Γ b) (hb' : Tm env Γ b') (hB : Tm env Γ B)
    (hc1T : Tm env Γ c1) (hc2T : Tm env Γ c2)
    (hc1 : Thm env Γ (certT T (fun _ => true) c1 =ₒ zero))
    (hc2 : Thm env Γ (certT T (fun _ => true) c2 =ₒ zero))
    (hj1 : Thm env Γ (jT c1 =ₒ judgT g A A' (tagT 7 1 u)))
    (hj2 : Thm env Γ (jT c2 =ₒ judgT (S (pair A g)) b b' B)) :
    Thm env Γ (certT T (fun _ => true) (lamT g u A A' b b' B c1 c2) =ₒ zero) := by
  unfold lamT
  generalize hx : pair (judgT g (tagT 7 4 (pair A b)) (tagT 7 4 (pair A' b')) (tagT 7 5 (pair A B)))
    (pair u (pair A (pair A' (pair b (pair b' (pair B (pair c1 c2))))))) = x
  have hxT : Tm env Γ x := by subst hx; otype
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8⟩ := tuple9 (by otype) hu hA hA' hb hb' hB hc1T hc2T hx.symm
  have ⟨j0, _, _, _⟩ := tuple4 (x := judgT g (tagT 7 4 (pair A b)) (tagT 7 4 (pair A' b')) (tagT 7 5 (pair A B)))
    hg (by otype) (by otype) (by otype) rfl
  generalize hn : tagT 16 6 x = n
  have hnT : Tm env Γ n := by subst hn; otype
  generalize hH : hist (certStep T (fun _ => true)) n = H
  have hHT : Tm env Γ H := by subst hH; otype
  have hl : Tms env Γ [n, H] := by otype
  have hX : Thm env Γ (ev xC [n, H] =ₒ x) := by
    simp only [xC]; orw [ev_divC hl, ← div_eq]; rw [← hn]
    exact div_tag (by decide) hxT (litTy 6) (lit_lt (by decide))
  have hF : ∀ i, Thm env Γ (ev (fldC i xC) [n, H] =ₒ fldT i x) := fun i => by orw [ev_fldC hl, hX]
  have hR8 : Thm env Γ (ev (restC 8 xC) [n, H] =ₒ restT 8 x) := by orw [ev_restC hl, hX]
  have hJ : Thm env Γ (ev jC [n, H] =ₒ judgT g (tagT 7 4 (pair A b)) (tagT 7 4 (pair A' b')) (tagT 7 5 (pair A B))) := by
    show Thm env Γ (ev (fldC 0 xC) [n, H] =ₒ _); orw [hF 0, x0]
  have hg0 : Thm env Γ (ev (fldC 0 jC) [n, H] =ₒ g) := by orw [ev_fldC hl, hJ, j0]
  orw [certT_eq hnT]; rw [hH]
  have hstep := ev_certStep_tag (T := T) (R := fun _ => true) (t := 6) (by decide) hxT hHT
  rw [ite_eq_left rfl, show add (mul (lit 16) x) (lit 6) = n from hn] at hstep
  orw [hstep]; unfold ruleC lamDFC
  refine ev_andz_zero rfl hl ?_ (ev_andz_zero rfl hl ?_ (ev_andz_zero rfl hl ?_
    (ev_andz_zero rfl hl ?_ ?_)))
  · refine ev_eqz_of_eq hl ?_
    orw [hJ, ev_judgC hl, hg0, ev_tagC hl, ev_tagC hl, ev_tagC hl, ev_cpair hl, ev_cpair hl, ev_cpair hl,
      hF 2, hF 3, hF 4, hF 5, hF 6, x2, x3, x4, x5, x6]
  · refine ev_eqz_of_eq hl ?_
    orw [ev_childJC hl, hF 7, x7, hj1, ev_judgC hl, hg0, ev_tagC hl, hF 1, hF 2, hF 3, x1, x2, x3]
  · refine ev_eqz_of_eq hl ?_
    orw [ev_childJC hl, hR8, x8, hj2, ev_judgC hl, ev_cpair hl, hg0,
      hF 2, hF 4, hF 5, hF 6, x2, x4, x5, x6]
  · rw [← hH, ← hn]
    orw [histAt_cert_field (by decide) hxT hc1T (by rw [hn, hH]; orw [hF 7, x7])
      (by orw [← x7]; exact fldT_le 7 hxT), hc1]
  · rw [← hH, ← hn]
    orw [histAt_cert_field (by decide) hxT hc2T (by rw [hn, hH]; orw [hR8, x8])
      (by orw [← x8]; exact restT_le 8 hxT), hc2]

theorem leafT_lamT {g u A A' b b' B c1 c2 : VExpr}
    (hg : Tm env Γ g) (hu : Tm env Γ u) (hA : Tm env Γ A) (hA' : Tm env Γ A')
    (hb : Tm env Γ b) (hb' : Tm env Γ b') (hB : Tm env Γ B)
    (hc1T : Tm env Γ c1) (hc2T : Tm env Γ c2)
    (hl1 : Thm env Γ (leafT c1 =ₒ zero))
    (hl2 : Thm env Γ (leafT c2 =ₒ zero)) :
    Thm env Γ (leafT (lamT g u A A' b b' B c1 c2) =ₒ zero) := by
  unfold lamT
  generalize hx : pair (judgT g (tagT 7 4 (pair A b)) (tagT 7 4 (pair A' b')) (tagT 7 5 (pair A B)))
    (pair u (pair A (pair A' (pair b (pair b' (pair B (pair c1 c2))))))) = x
  have hxT : Tm env Γ x := by subst hx; otype
  obtain ⟨_, _, _, _, _, _, _, x7, x8⟩ := tuple9 (by otype) hu hA hA' hb hb' hB hc1T hc2T hx.symm
  generalize hn : tagT 16 6 x = n
  have hnT : Tm env Γ n := by subst hn; otype
  generalize hH : hist leafStep n = H
  have hHT : Tm env Γ H := by subst hH; otype
  have hl : Tms env Γ [n, H] := by otype
  have hX : Thm env Γ (ev xC [n, H] =ₒ x) := by
    simp only [xC]; orw [ev_divC hl, ← div_eq]; rw [← hn]
    exact div_tag (by decide) hxT (litTy 6) (lit_lt (by decide))
  have hF7 : Thm env Γ (ev (fldC 7 xC) [n, H] =ₒ c1) := by orw [ev_fldC hl, hX, x7]
  have hR8 : Thm env Γ (ev (restC 8 xC) [n, H] =ₒ c2) := by orw [ev_restC hl, hX, x8]
  orw [leafT_eq hnT]; rw [hH]
  have hstep := ev_leafStep_tag (t := 6) (by decide) hxT hHT
  rw [show add (mul (lit 16) x) (lit 6) = n from hn] at hstep
  orw [hstep]; simp only [leafRule]
  refine ev_andz_zero rfl hl ?_ ?_
  · rw [← hH, ← hn]
    orw [histAt_leaf_field (by decide) hxT hc1T (by rw [hn, hH]; exact hF7)
      (by orw [← x7]; exact fldT_le 7 hxT), hl1]
  · rw [← hH, ← hn]
    orw [histAt_leaf_field (by decide) hxT hc2T (by rw [hn, hH]; exact hR8)
      (by orw [← x8]; exact restT_le 8 hxT), hl2]

theorem BDeriv.lamDF {g u A A' b b' B : VExpr}
    (hg : Tm env Γ g) (hu : Tm env Γ u) (hA : Tm env Γ A) (hA' : Tm env Γ A')
    (hb : Tm env Γ b) (hb' : Tm env Γ b') (hB : Tm env Γ B)
    (h1 : Thm env Γ (BDeriv T g A A' (tagT 7 1 u)))
    (h2 : Thm env Γ (BDeriv T (S (pair A g)) b b' B)) :
    Thm env Γ (BDeriv T g (tagT 7 4 (pair A b)) (tagT 7 4 (pair A' b')) (tagT 7 5 (pair A B))) := by
  refine BDeriv.elim2 hg hA hA' (by otype) (by otype) hb hb' hB (by otype) h1 h2
    fun Δ c1 c2 hc1T hc2T hc1 hl1 hj1 hc2 hl2 hj2 wkT _ _ => ?_
  rw [BDeriv_liftN]
  have h1s : (tagT 7 1 u).liftN 4 0 = tagT 7 1 (u.liftN 4 0) := by simp only [obj_simp]
  have h2g : (S (pair A g)).liftN 4 0 = S (pair (A.liftN 4 0) (g.liftN 4 0)) := by simp only [obj_simp]
  have h4a : (tagT 7 4 (pair A b)).liftN 4 0 = tagT 7 4 (pair (A.liftN 4 0) (b.liftN 4 0)) := by simp only [obj_simp]
  have h4b : (tagT 7 4 (pair A' b')).liftN 4 0 = tagT 7 4 (pair (A'.liftN 4 0) (b'.liftN 4 0)) := by simp only [obj_simp]
  have h5 : (tagT 7 5 (pair A B)).liftN 4 0 = tagT 7 5 (pair (A.liftN 4 0) (B.liftN 4 0)) := by simp only [obj_simp]
  rw [h1s] at hj1; rw [h2g] at hj2; rw [h4a, h4b, h5]
  have hg₁ := wkT hg; have hu₁ := wkT hu; have hA₁ := wkT hA; have hA₂ := wkT hA'
  have hb₁ := wkT hb; have hb₂ := wkT hb'; have hB₁ := wkT hB
  exact BDeriv.intro hg₁ (by otype) (by otype) (by otype)
    (by unfold lamT; otype : Tm env Δ (lamT _ _ _ _ _ _ _ c1 c2))
    (certT_lamT hg₁ hu₁ hA₁ hA₂ hb₁ hb₂ hB₁ hc1T hc2T hc1 hc2 hj1 hj2)
    (leafT_lamT hg₁ hu₁ hA₁ hA₂ hb₁ hb₂ hB₁ hc1T hc2T hl1 hl2)
    (jT_tag_pair (by decide) (by otype) (by otype))

/-! ### Tag 7: `forallEDF` -/

def forallET (g u v A A' b b' c1 c2 : VExpr) : VExpr :=
  tagT 16 7 (pair (judgT g (tagT 7 5 (pair A b)) (tagT 7 5 (pair A' b'))
      (tagT 7 1 (tagT 4 3 (pair u v))))
    (pair u (pair v (pair A (pair A' (pair b (pair b' (pair c1 c2))))))))

theorem certT_forallET {g u v A A' b b' c1 c2 : VExpr}
    (hg : Tm env Γ g) (hu : Tm env Γ u) (hv : Tm env Γ v)
    (hA : Tm env Γ A) (hA' : Tm env Γ A') (hb : Tm env Γ b) (hb' : Tm env Γ b')
    (hc1T : Tm env Γ c1) (hc2T : Tm env Γ c2)
    (hc1 : Thm env Γ (certT T (fun _ => true) c1 =ₒ zero))
    (hc2 : Thm env Γ (certT T (fun _ => true) c2 =ₒ zero))
    (hj1 : Thm env Γ (jT c1 =ₒ judgT g A A' (tagT 7 1 u)))
    (hj2 : Thm env Γ (jT c2 =ₒ judgT (S (pair A g)) b b' (tagT 7 1 v))) :
    Thm env Γ (certT T (fun _ => true) (forallET g u v A A' b b' c1 c2) =ₒ zero) := by
  unfold forallET
  generalize hx : pair (judgT g (tagT 7 5 (pair A b)) (tagT 7 5 (pair A' b'))
      (tagT 7 1 (tagT 4 3 (pair u v))))
    (pair u (pair v (pair A (pair A' (pair b (pair b' (pair c1 c2))))))) = x
  have hxT : Tm env Γ x := by subst hx; otype
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8⟩ := tuple9 (by otype) hu hv hA hA' hb hb' hc1T hc2T hx.symm
  have ⟨j0, _, _, _⟩ := tuple4 (x := judgT g (tagT 7 5 (pair A b)) (tagT 7 5 (pair A' b'))
      (tagT 7 1 (tagT 4 3 (pair u v)))) hg (by otype) (by otype) (by otype) rfl
  generalize hn : tagT 16 7 x = n
  have hnT : Tm env Γ n := by subst hn; otype
  generalize hH : hist (certStep T (fun _ => true)) n = H
  have hHT : Tm env Γ H := by subst hH; otype
  have hl : Tms env Γ [n, H] := by otype
  have hX : Thm env Γ (ev xC [n, H] =ₒ x) := by
    simp only [xC]; orw [ev_divC hl, ← div_eq]; rw [← hn]
    exact div_tag (by decide) hxT (litTy 7) (lit_lt (by decide))
  have hF : ∀ i, Thm env Γ (ev (fldC i xC) [n, H] =ₒ fldT i x) := fun i => by orw [ev_fldC hl, hX]
  have hR8 : Thm env Γ (ev (restC 8 xC) [n, H] =ₒ restT 8 x) := by orw [ev_restC hl, hX]
  have hJ : Thm env Γ (ev jC [n, H] =ₒ judgT g (tagT 7 5 (pair A b)) (tagT 7 5 (pair A' b'))
      (tagT 7 1 (tagT 4 3 (pair u v)))) := by
    show Thm env Γ (ev (fldC 0 xC) [n, H] =ₒ _); orw [hF 0, x0]
  have hg0 : Thm env Γ (ev (fldC 0 jC) [n, H] =ₒ g) := by orw [ev_fldC hl, hJ, j0]
  orw [certT_eq hnT]; rw [hH]
  have hstep := ev_certStep_tag (T := T) (R := fun _ => true) (t := 7) (by decide) hxT hHT
  rw [ite_eq_left rfl, show add (mul (lit 16) x) (lit 7) = n from hn] at hstep
  orw [hstep]; unfold ruleC forallEDFC
  refine ev_andz_zero rfl hl ?_ (ev_andz_zero rfl hl ?_ (ev_andz_zero rfl hl ?_
    (ev_andz_zero rfl hl ?_ ?_)))
  · refine ev_eqz_of_eq hl ?_
    orw [hJ, ev_judgC hl, hg0, ev_tagC hl, ev_tagC hl, ev_tagC hl, ev_tagC hl,
      ev_cpair hl, ev_cpair hl, ev_cpair hl, hF 1, hF 2, hF 3, hF 4, hF 5, hF 6, x1, x2, x3, x4, x5, x6]
  · refine ev_eqz_of_eq hl ?_
    orw [ev_childJC hl, hF 7, x7, hj1, ev_judgC hl, hg0, ev_tagC hl, hF 1, hF 3, hF 4, x1, x3, x4]
  · refine ev_eqz_of_eq hl ?_
    orw [ev_childJC hl, hR8, x8, hj2, ev_judgC hl, ev_cpair hl, hg0, ev_tagC hl,
      hF 2, hF 3, hF 5, hF 6, x2, x3, x5, x6]
  · rw [← hH, ← hn]
    orw [histAt_cert_field (by decide) hxT hc1T (by rw [hn, hH]; orw [hF 7, x7])
      (by orw [← x7]; exact fldT_le 7 hxT), hc1]
  · rw [← hH, ← hn]
    orw [histAt_cert_field (by decide) hxT hc2T (by rw [hn, hH]; orw [hR8, x8])
      (by orw [← x8]; exact restT_le 8 hxT), hc2]

theorem leafT_forallET {g u v A A' b b' c1 c2 : VExpr}
    (hg : Tm env Γ g) (hu : Tm env Γ u) (hv : Tm env Γ v)
    (hA : Tm env Γ A) (hA' : Tm env Γ A') (hb : Tm env Γ b) (hb' : Tm env Γ b')
    (hc1T : Tm env Γ c1) (hc2T : Tm env Γ c2)
    (hle1u : Thm env Γ (le1T u =ₒ zero)) (hle1v : Thm env Γ (le1T v =ₒ zero))
    (hl1 : Thm env Γ (leafT c1 =ₒ zero))
    (hl2 : Thm env Γ (leafT c2 =ₒ zero)) :
    Thm env Γ (leafT (forallET g u v A A' b b' c1 c2) =ₒ zero) := by
  unfold forallET
  generalize hx : pair (judgT g (tagT 7 5 (pair A b)) (tagT 7 5 (pair A' b'))
      (tagT 7 1 (tagT 4 3 (pair u v))))
    (pair u (pair v (pair A (pair A' (pair b (pair b' (pair c1 c2))))))) = x
  have hxT : Tm env Γ x := by subst hx; otype
  obtain ⟨_, x1, x2, _, _, _, _, x7, x8⟩ := tuple9 (by otype) hu hv hA hA' hb hb' hc1T hc2T hx.symm
  generalize hn : tagT 16 7 x = n
  have hnT : Tm env Γ n := by subst hn; otype
  generalize hH : hist leafStep n = H
  have hHT : Tm env Γ H := by subst hH; otype
  have hl : Tms env Γ [n, H] := by otype
  have hX : Thm env Γ (ev xC [n, H] =ₒ x) := by
    simp only [xC]; orw [ev_divC hl, ← div_eq]; rw [← hn]
    exact div_tag (by decide) hxT (litTy 7) (lit_lt (by decide))
  have hF1 : Thm env Γ (ev (fldC 1 xC) [n, H] =ₒ u) := by orw [ev_fldC hl, hX, x1]
  have hF2 : Thm env Γ (ev (fldC 2 xC) [n, H] =ₒ v) := by orw [ev_fldC hl, hX, x2]
  have hF7 : Thm env Γ (ev (fldC 7 xC) [n, H] =ₒ c1) := by orw [ev_fldC hl, hX, x7]
  have hR8 : Thm env Γ (ev (restC 8 xC) [n, H] =ₒ c2) := by orw [ev_restC hl, hX, x8]
  orw [leafT_eq hnT]; rw [hH]
  have hstep := ev_leafStep_tag (t := 7) (by decide) hxT hHT
  rw [show add (mul (lit 16) x) (lit 7) = n from hn] at hstep
  orw [hstep]; simp only [leafRule]
  refine ev_andz_zero rfl hl (ev_andz_zero rfl hl ?_ ?_) (ev_andz_zero rfl hl ?_ ?_)
  · orw [ev_le1C hl, hF1, hle1u]
  · orw [ev_le1C hl, hF2, hle1v]
  · rw [← hH, ← hn]
    orw [histAt_leaf_field (by decide) hxT hc1T (by rw [hn, hH]; exact hF7)
      (by orw [← x7]; exact fldT_le 7 hxT), hl1]
  · rw [← hH, ← hn]
    orw [histAt_leaf_field (by decide) hxT hc2T (by rw [hn, hH]; exact hR8)
      (by orw [← x8]; exact restT_le 8 hxT), hl2]

theorem BDeriv.forallEDF {g u v A A' b b' : VExpr}
    (hg : Tm env Γ g) (hu : Tm env Γ u) (hv : Tm env Γ v)
    (hA : Tm env Γ A) (hA' : Tm env Γ A') (hb : Tm env Γ b) (hb' : Tm env Γ b')
    (hle1u : Thm env Γ (le1T u =ₒ zero)) (hle1v : Thm env Γ (le1T v =ₒ zero))
    (h1 : Thm env Γ (BDeriv T g A A' (tagT 7 1 u)))
    (h2 : Thm env Γ (BDeriv T (S (pair A g)) b b' (tagT 7 1 v))) :
    Thm env Γ (BDeriv T g (tagT 7 5 (pair A b)) (tagT 7 5 (pair A' b'))
      (tagT 7 1 (tagT 4 3 (pair u v)))) := by
  refine BDeriv.elim2 hg hA hA' (by otype) (by otype) hb hb' (by otype) (by otype) h1 h2
    fun Δ c1 c2 hc1T hc2T hc1 hl1 hj1 hc2 hl2 hj2 wkT _ wkP => ?_
  rw [BDeriv_liftN]
  have h1s : (tagT 7 1 u).liftN 4 0 = tagT 7 1 (u.liftN 4 0) := by simp only [obj_simp]
  have h2s : (tagT 7 1 v).liftN 4 0 = tagT 7 1 (v.liftN 4 0) := by simp only [obj_simp]
  have h2g : (S (pair A g)).liftN 4 0 = S (pair (A.liftN 4 0) (g.liftN 4 0)) := by simp only [obj_simp]
  have h5a : (tagT 7 5 (pair A b)).liftN 4 0 = tagT 7 5 (pair (A.liftN 4 0) (b.liftN 4 0)) := by simp only [obj_simp]
  have h5b : (tagT 7 5 (pair A' b')).liftN 4 0 = tagT 7 5 (pair (A'.liftN 4 0) (b'.liftN 4 0)) := by simp only [obj_simp]
  have him : (tagT 7 1 (tagT 4 3 (pair u v))).liftN 4 0 =
      tagT 7 1 (tagT 4 3 (pair (u.liftN 4 0) (v.liftN 4 0))) := by simp only [obj_simp]
  rw [h1s] at hj1; rw [h2g, h2s] at hj2; rw [h5a, h5b, him]
  have hle1u' : Thm env Δ (le1T (u.liftN 4 0) =ₒ zero) := by
    have hp := wkP hle1u; simpa only [le1T, obj_simp] using hp
  have hle1v' : Thm env Δ (le1T (v.liftN 4 0) =ₒ zero) := by
    have hp := wkP hle1v; simpa only [le1T, obj_simp] using hp
  have hg₁ := wkT hg; have hu₁ := wkT hu; have hv₁ := wkT hv
  have hA₁ := wkT hA; have hA₂ := wkT hA'; have hb₁ := wkT hb; have hb₂ := wkT hb'
  exact BDeriv.intro hg₁ (by otype) (by otype) (by otype)
    (by unfold forallET; otype : Tm env Δ (forallET _ _ _ _ _ _ _ c1 c2))
    (certT_forallET hg₁ hu₁ hv₁ hA₁ hA₂ hb₁ hb₂ hc1T hc2T hc1 hc2 hj1 hj2)
    (leafT_forallET hg₁ hu₁ hv₁ hA₁ hA₂ hb₁ hb₂ hc1T hc2T hle1u' hle1v' hl1 hl2)
    (jT_tag_pair (by decide) (by otype) (by otype))

/-! ### Tag 8: `defeqDF` -/

theorem BDeriv.defeqDF {g u A B e1 e2 : VExpr}
    (hg : Tm env Γ g) (hu : Tm env Γ u) (hA : Tm env Γ A) (hB : Tm env Γ B)
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2)
    (h1 : Thm env Γ (BDeriv T g A B (tagT 7 1 u)))
    (h2 : Thm env Γ (BDeriv T g e1 e2 A)) :
    Thm env Γ (BDeriv T g e1 e2 B) := by
  refine BDeriv.elim2 hg hA hB (by otype) hg he1 he2 hA (by otype) h1 h2
    fun Δ c1 c2 hc1T hc2T hc1 hl1 hj1 hc2 hl2 hj2 wkT _ _ => ?_
  rw [BDeriv_liftN]
  have h1s : (tagT 7 1 u).liftN 4 0 = tagT 7 1 (u.liftN 4 0) := by simp only [obj_simp]
  rw [h1s] at hj1
  generalize hgg : g.liftN 4 0 = g₁ at hj1 hj2 ⊢
  generalize hug : u.liftN 4 0 = u₁ at hj1
  generalize hAg : A.liftN 4 0 = A₁ at hj1 hj2
  generalize hBg : B.liftN 4 0 = B₁ at hj1 ⊢
  generalize he1g : e1.liftN 4 0 = e₁ at hj2 ⊢
  generalize he2g : e2.liftN 4 0 = e₂ at hj2 ⊢
  have hg₁ : Tm env Δ g₁ := by subst hgg; exact wkT hg
  have hu₁ : Tm env Δ u₁ := by subst hug; exact wkT hu
  have hA₁ : Tm env Δ A₁ := by subst hAg; exact wkT hA
  have hB₁ : Tm env Δ B₁ := by subst hBg; exact wkT hB
  have he₁ : Tm env Δ e₁ := by subst he1g; exact wkT he1
  have he₂ : Tm env Δ e₂ := by subst he2g; exact wkT he2
  generalize hx : pair (judgT g₁ e₁ e₂ B₁) (pair u₁ (pair A₁ (pair B₁ (pair c1 c2)))) = x
  have hxT : Tm env Δ x := by subst hx; otype
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := tuple6 (by otype) hu₁ hA₁ hB₁ hc1T hc2T hx.symm
  have ⟨j0, j1, j2, j3⟩ := tuple4 (x := judgT g₁ e₁ e₂ B₁) hg₁ he₁ he₂ hB₁ rfl
  refine BDeriv.intro hg₁ he₁ he₂ hB₁ (by otype : Tm env Δ (tagT 16 8 x)) ?_ ?_ ?_
  · generalize hn : tagT 16 8 x = n
    have hnT : Tm env Δ n := by subst hn; otype
    generalize hH : hist (certStep T (fun _ => true)) n = H
    have hHT : Tm env Δ H := by subst hH; otype
    have hl : Tms env Δ [n, H] := by otype
    have hX : Thm env Δ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw [ev_divC hl, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 8) (lit_lt (by decide))
    have hF : ∀ i, Thm env Δ (ev (fldC i xC) [n, H] =ₒ fldT i x) := fun i => by orw [ev_fldC hl, hX]
    have hR5 : Thm env Δ (ev (restC 5 xC) [n, H] =ₒ restT 5 x) := by orw [ev_restC hl, hX]
    have hJ : Thm env Δ (ev jC [n, H] =ₒ judgT g₁ e₁ e₂ B₁) := by
      show Thm env Δ (ev (fldC 0 xC) [n, H] =ₒ _); orw [hF 0, x0]
    have hg0 : Thm env Δ (ev (fldC 0 jC) [n, H] =ₒ g₁) := by orw [ev_fldC hl, hJ, j0]
    have hj1e : Thm env Δ (ev (fldC 1 jC) [n, H] =ₒ e₁) := by orw [ev_fldC hl, hJ, j1]
    have hj2e : Thm env Δ (ev (fldC 2 jC) [n, H] =ₒ e₂) := by orw [ev_fldC hl, hJ, j2]
    have hj3e : Thm env Δ (ev (restC 3 jC) [n, H] =ₒ B₁) := by orw [ev_restC hl, hJ, j3]
    orw [certT_eq hnT]; rw [hH]
    have hstep := ev_certStep_tag (T := T) (R := fun _ => true) (t := 8) (by decide) hxT hHT
    rw [ite_eq_left rfl, show add (mul (lit 16) x) (lit 8) = n from hn] at hstep
    orw [hstep]; unfold ruleC defeqDFC
    refine ev_andz_zero rfl hl ?_ (ev_andz_zero rfl hl ?_ (ev_andz_zero rfl hl ?_
      (ev_andz_zero rfl hl ?_ ?_)))
    · refine ev_eqz_of_eq hl ?_; orw [hj3e, hF 3, x3]
    · refine ev_eqz_of_eq hl ?_
      orw [ev_childJC hl, hF 4, x4, hj1, ev_judgC hl, hg0, ev_tagC hl,
        hF 1, hF 2, hF 3, x1, x2, x3]
    · refine ev_eqz_of_eq hl ?_
      orw [ev_childJC hl, hR5, x5, hj2, ev_judgC hl, hg0, hj1e, hj2e, hF 2, x2]
    · rw [← hH, ← hn]
      orw [histAt_cert_field (by decide) hxT hc1T (by rw [hn, hH]; orw [hF 4, x4])
        (by orw [← x4]; exact fldT_le 4 hxT), hc1]
    · rw [← hH, ← hn]
      orw [histAt_cert_field (by decide) hxT hc2T (by rw [hn, hH]; orw [hR5, x5])
        (by orw [← x5]; exact restT_le 5 hxT), hc2]
  · generalize hn : tagT 16 8 x = n
    have hnT : Tm env Δ n := by subst hn; otype
    generalize hH : hist leafStep n = H
    have hHT : Tm env Δ H := by subst hH; otype
    have hl : Tms env Δ [n, H] := by otype
    have hX : Thm env Δ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw [ev_divC hl, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 8) (lit_lt (by decide))
    have hF4 : Thm env Δ (ev (fldC 4 xC) [n, H] =ₒ c1) := by orw [ev_fldC hl, hX, x4]
    have hR5 : Thm env Δ (ev (restC 5 xC) [n, H] =ₒ c2) := by orw [ev_restC hl, hX, x5]
    orw [leafT_eq hnT]; rw [hH]
    have hstep := ev_leafStep_tag (t := 8) (by decide) hxT hHT
    rw [show add (mul (lit 16) x) (lit 8) = n from hn] at hstep
    orw [hstep]; simp only [leafRule]
    refine ev_andz_zero rfl hl ?_ ?_
    · rw [← hH, ← hn]
      orw [histAt_leaf_field (by decide) hxT hc1T (by rw [hn, hH]; exact hF4)
        (by orw [← x4]; exact fldT_le 4 hxT), hl1]
    · rw [← hH, ← hn]
      orw [histAt_leaf_field (by decide) hxT hc2T (by rw [hn, hH]; exact hR5)
        (by orw [← x5]; exact restT_le 5 hxT), hl2]
  · subst hx; exact jT_tag_pair (by decide) (by otype) (by otype)

/-! ### Tag 9: `beta` -/

theorem BDeriv.beta {g A e B e' : VExpr}
    (hg : Tm env Γ g) (hA : Tm env Γ A) (he : Tm env Γ e) (hB : Tm env Γ B) (he' : Tm env Γ e')
    (h1 : Thm env Γ (BDeriv T (S (pair A g)) e e B))
    (h2 : Thm env Γ (BDeriv T g e' e' A)) :
    Thm env Γ (BDeriv T g (tagT 7 3 (pair (tagT 7 4 (pair A e)) e')) (instT e e' zero) (instT B e' zero)) := by
  refine BDeriv.elim2 (by otype) he he hB hg he' he' hA (by otype) h1 h2
    fun Δ c1 c2 hc1T hc2T hc1 hl1 hj1 hc2 hl2 hj2 wkT _ _ => ?_
  rw [BDeriv_liftN]
  have h1g : (S (pair A g)).liftN 4 0 = S (pair (A.liftN 4 0) (g.liftN 4 0)) := by simp only [obj_simp]
  have h3l : (tagT 7 3 (pair (tagT 7 4 (pair A e)) e')).liftN 4 0 =
      tagT 7 3 (pair (tagT 7 4 (pair (A.liftN 4 0) (e.liftN 4 0))) (e'.liftN 4 0)) := by simp only [obj_simp]
  have hie : (instT e e' zero).liftN 4 0 = instT (e.liftN 4 0) (e'.liftN 4 0) zero := by simp only [obj_simp]
  have hiB : (instT B e' zero).liftN 4 0 = instT (B.liftN 4 0) (e'.liftN 4 0) zero := by simp only [obj_simp]
  rw [h1g] at hj1; rw [h3l, hie, hiB]
  generalize hgg : g.liftN 4 0 = g₁ at hj1 hj2 ⊢
  generalize hAg : A.liftN 4 0 = A₁ at hj1 hj2 ⊢
  generalize heg : e.liftN 4 0 = e₁ at hj1 ⊢
  generalize hBg : B.liftN 4 0 = B₁ at hj1 ⊢
  generalize he'g : e'.liftN 4 0 = e₂ at hj2 ⊢
  have hg₁ : Tm env Δ g₁ := by subst hgg; exact wkT hg
  have hA₁ : Tm env Δ A₁ := by subst hAg; exact wkT hA
  have he₁ : Tm env Δ e₁ := by subst heg; exact wkT he
  have hB₁ : Tm env Δ B₁ := by subst hBg; exact wkT hB
  have he₂ : Tm env Δ e₂ := by subst he'g; exact wkT he'
  generalize hx : pair (judgT g₁ (tagT 7 3 (pair (tagT 7 4 (pair A₁ e₁)) e₂)) (instT e₁ e₂ zero) (instT B₁ e₂ zero))
    (pair A₁ (pair e₁ (pair B₁ (pair e₂ (pair c1 c2))))) = x
  have hxT : Tm env Δ x := by subst hx; otype
  obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := tuple7 (by otype) hA₁ he₁ hB₁ he₂ hc1T hc2T hx.symm
  have ⟨j0, _, _, _⟩ := tuple4 (x := judgT g₁ (tagT 7 3 (pair (tagT 7 4 (pair A₁ e₁)) e₂)) (instT e₁ e₂ zero) (instT B₁ e₂ zero))
    hg₁ (by otype) (by otype) (by otype) rfl
  refine BDeriv.intro hg₁ (by otype) (by otype) (by otype) (by otype : Tm env Δ (tagT 16 9 x)) ?_ ?_ ?_
  · generalize hn : tagT 16 9 x = n
    have hnT : Tm env Δ n := by subst hn; otype
    generalize hH : hist (certStep T (fun _ => true)) n = H
    have hHT : Tm env Δ H := by subst hH; otype
    have hl : Tms env Δ [n, H] := by otype
    have hX : Thm env Δ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw [ev_divC hl, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 9) (lit_lt (by decide))
    have hF : ∀ i, Thm env Δ (ev (fldC i xC) [n, H] =ₒ fldT i x) := fun i => by orw [ev_fldC hl, hX]
    have hR6 : Thm env Δ (ev (restC 6 xC) [n, H] =ₒ restT 6 x) := by orw [ev_restC hl, hX]
    have hJ : Thm env Δ (ev jC [n, H] =ₒ
        judgT g₁ (tagT 7 3 (pair (tagT 7 4 (pair A₁ e₁)) e₂)) (instT e₁ e₂ zero) (instT B₁ e₂ zero)) := by
      show Thm env Δ (ev (fldC 0 xC) [n, H] =ₒ _); orw [hF 0, x0]
    have hg0 : Thm env Δ (ev (fldC 0 jC) [n, H] =ₒ g₁) := by orw [ev_fldC hl, hJ, j0]
    orw [certT_eq hnT]; rw [hH]
    have hstep := ev_certStep_tag (T := T) (R := fun _ => true) (t := 9) (by decide) hxT hHT
    rw [ite_eq_left rfl, show add (mul (lit 16) x) (lit 9) = n from hn] at hstep
    orw [hstep]; unfold ruleC betaC
    refine ev_andz_zero rfl hl ?_ (ev_andz_zero rfl hl ?_ (ev_andz_zero rfl hl ?_
      (ev_andz_zero rfl hl ?_ ?_)))
    · refine ev_eqz_of_eq hl ?_
      orw [hJ, ev_judgC hl, hg0, ev_tagC hl, ev_cpair hl, ev_tagC hl, ev_cpair hl,
        ev_instP hl, ev_instP hl, hF 1, hF 2, hF 3, hF 4, x1, x2, x3, x4]
    · refine ev_eqz_of_eq hl ?_
      orw [ev_childJC hl, hF 5, x5, hj1, ev_judgC hl, ev_cpair hl, hg0,
        hF 1, hF 2, hF 3, x1, x2, x3]
    · refine ev_eqz_of_eq hl ?_
      orw [ev_childJC hl, hR6, x6, hj2, ev_judgC hl, hg0, hF 1, hF 4, x1, x4]
    · rw [← hH, ← hn]
      orw [histAt_cert_field (by decide) hxT hc1T (by rw [hn, hH]; orw [hF 5, x5])
        (by orw [← x5]; exact fldT_le 5 hxT), hc1]
    · rw [← hH, ← hn]
      orw [histAt_cert_field (by decide) hxT hc2T (by rw [hn, hH]; orw [hR6, x6])
        (by orw [← x6]; exact restT_le 6 hxT), hc2]
  · generalize hn : tagT 16 9 x = n
    have hnT : Tm env Δ n := by subst hn; otype
    generalize hH : hist leafStep n = H
    have hHT : Tm env Δ H := by subst hH; otype
    have hl : Tms env Δ [n, H] := by otype
    have hX : Thm env Δ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw [ev_divC hl, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 9) (lit_lt (by decide))
    have hF5 : Thm env Δ (ev (fldC 5 xC) [n, H] =ₒ c1) := by orw [ev_fldC hl, hX, x5]
    have hR6 : Thm env Δ (ev (restC 6 xC) [n, H] =ₒ c2) := by orw [ev_restC hl, hX, x6]
    orw [leafT_eq hnT]; rw [hH]
    have hstep := ev_leafStep_tag (t := 9) (by decide) hxT hHT
    rw [show add (mul (lit 16) x) (lit 9) = n from hn] at hstep
    orw [hstep]; simp only [leafRule]
    refine ev_andz_zero rfl hl ?_ ?_
    · rw [← hH, ← hn]
      orw [histAt_leaf_field (by decide) hxT hc1T (by rw [hn, hH]; exact hF5)
        (by orw [← x5]; exact fldT_le 5 hxT), hl1]
    · rw [← hH, ← hn]
      orw [histAt_leaf_field (by decide) hxT hc2T (by rw [hn, hH]; exact hR6)
        (by orw [← x6]; exact restT_le 6 hxT), hl2]
  · subst hx; exact jT_tag_pair (by decide) (by otype) (by otype)

/-! ### Tag 10: `eta` -/

theorem BDeriv.eta {g e A B : VExpr}
    (hg : Tm env Γ g) (he : Tm env Γ e) (hA : Tm env Γ A) (hB : Tm env Γ B)
    (h : Thm env Γ (BDeriv T g e e (tagT 7 5 (pair A B)))) :
    Thm env Γ (BDeriv T g (tagT 7 4 (pair A (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))) e
      (tagT 7 5 (pair A B))) := by
  refine BDeriv.elim1 hg he he (by otype) (by otype) h fun Δ c hcT hcert hleaf hj wkT _ _ => ?_
  rw [BDeriv_liftN]
  have h5 : (tagT 7 5 (pair A B)).liftN 2 0 = tagT 7 5 (pair (A.liftN 2 0) (B.liftN 2 0)) := by simp only [obj_simp]
  have h4 : (tagT 7 4 (pair A (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))).liftN 2 0 =
      tagT 7 4 (pair (A.liftN 2 0) (tagT 7 3 (pair (liftT (lit 1) (e.liftN 2 0) zero) zero))) := by
    simp only [obj_simp]
  rw [h5] at hj ⊢; rw [h4]
  generalize hgg : g.liftN 2 0 = g₁ at hj ⊢
  generalize heg : e.liftN 2 0 = e₁ at hj ⊢
  generalize hAg : A.liftN 2 0 = A₁ at hj ⊢
  generalize hBg : B.liftN 2 0 = B₁ at hj ⊢
  have hg₁ : Tm env Δ g₁ := by subst hgg; exact wkT hg
  have he₁ : Tm env Δ e₁ := by subst heg; exact wkT he
  have hA₁ : Tm env Δ A₁ := by subst hAg; exact wkT hA
  have hB₁ : Tm env Δ B₁ := by subst hBg; exact wkT hB
  generalize hx : pair (judgT g₁ (tagT 7 4 (pair A₁ (tagT 7 3 (pair (liftT (lit 1) e₁ zero) zero)))) e₁
      (tagT 7 5 (pair A₁ B₁)))
    (pair e₁ (pair A₁ (pair B₁ c))) = x
  have hxT : Tm env Δ x := by subst hx; otype
  obtain ⟨x0, x1, x2, x3, x4⟩ := tuple5 (by otype) he₁ hA₁ hB₁ hcT hx.symm
  have ⟨j0, _, _, _⟩ := tuple4 (x := judgT g₁ (tagT 7 4 (pair A₁ (tagT 7 3 (pair (liftT (lit 1) e₁ zero) zero)))) e₁
      (tagT 7 5 (pair A₁ B₁))) hg₁ (by otype) he₁ (by otype) rfl
  refine BDeriv.intro hg₁ (by otype) he₁ (by otype) (by otype : Tm env Δ (tagT 16 10 x)) ?_ ?_ ?_
  · generalize hn : tagT 16 10 x = n
    have hnT : Tm env Δ n := by subst hn; otype
    generalize hH : hist (certStep T (fun _ => true)) n = H
    have hHT : Tm env Δ H := by subst hH; otype
    have hl : Tms env Δ [n, H] := by otype
    have hX : Thm env Δ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw [ev_divC hl, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 10) (lit_lt (by decide))
    have hF : ∀ i, Thm env Δ (ev (fldC i xC) [n, H] =ₒ fldT i x) := fun i => by orw [ev_fldC hl, hX]
    have hR4 : Thm env Δ (ev (restC 4 xC) [n, H] =ₒ restT 4 x) := by orw [ev_restC hl, hX]
    have hJ : Thm env Δ (ev jC [n, H] =ₒ
        judgT g₁ (tagT 7 4 (pair A₁ (tagT 7 3 (pair (liftT (lit 1) e₁ zero) zero)))) e₁ (tagT 7 5 (pair A₁ B₁))) := by
      show Thm env Δ (ev (fldC 0 xC) [n, H] =ₒ _); orw [hF 0, x0]
    have hg0 : Thm env Δ (ev (fldC 0 jC) [n, H] =ₒ g₁) := by orw [ev_fldC hl, hJ, j0]
    have hliftP : Thm env Δ (ev (liftP (num 1) (fldC 1 xC) (num 0)) [n, H] =ₒ liftT (lit 1) e₁ zero) := by
      simp only [liftP]; orw [ev_comp3 rfl hl]
      rw [ev_take3 bnd_liftC]
      orw [hF 1, x1]
    orw [certT_eq hnT]; rw [hH]
    have hstep := ev_certStep_tag (T := T) (R := fun _ => true) (t := 10) (by decide) hxT hHT
    rw [ite_eq_left rfl, show add (mul (lit 16) x) (lit 10) = n from hn] at hstep
    orw [hstep]; unfold ruleC etaC
    refine ev_andz_zero rfl hl ?_ (ev_andz_zero rfl hl ?_ ?_)
    · refine ev_eqz_of_eq hl ?_
      orw [hJ, ev_judgC hl, hg0, ev_tagC hl, ev_tagC hl, ev_cpair hl, ev_cpair hl, ev_tagC hl, ev_cpair hl,
        hliftP, hF 1, hF 2, hF 3, x1, x2, x3]
    · refine ev_eqz_of_eq hl ?_
      orw [ev_childJC hl, hR4, x4, hj, ev_judgC hl, hg0, ev_tagC hl, ev_cpair hl, hF 1, hF 2, hF 3, x1, x2, x3]
    · rw [← hH, ← hn]
      orw [histAt_cert_field (by decide) hxT hcT (by rw [hn, hH]; orw [hR4, x4])
        (by orw [← x4]; exact restT_le 4 hxT), hcert]
  · generalize hn : tagT 16 10 x = n
    have hnT : Tm env Δ n := by subst hn; otype
    generalize hH : hist leafStep n = H
    have hHT : Tm env Δ H := by subst hH; otype
    have hl : Tms env Δ [n, H] := by otype
    have hX : Thm env Δ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw [ev_divC hl, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 10) (lit_lt (by decide))
    have hR4 : Thm env Δ (ev (restC 4 xC) [n, H] =ₒ c) := by orw [ev_restC hl, hX, x4]
    orw [leafT_eq hnT]; rw [hH]
    have hstep := ev_leafStep_tag (t := 10) (by decide) hxT hHT
    rw [show add (mul (lit 16) x) (lit 10) = n from hn] at hstep
    orw [hstep]; simp only [leafRule]
    rw [← hH, ← hn]
    orw [histAt_leaf_field (by decide) hxT hcT (by rw [hn, hH]; exact hR4)
      (by orw [← x4]; exact restT_le 4 hxT), hleaf]
  · subst hx; exact jT_tag_pair (by decide) (by otype) (by otype)

/-! ### Tag 11: `proofIrrel` -/

theorem BDeriv.proofIrrel {g p h h' : VExpr}
    (hg : Tm env Γ g) (hp : Tm env Γ p) (hh : Tm env Γ h) (hh' : Tm env Γ h')
    (h1 : Thm env Γ (BDeriv T g p p (lit 1)))
    (h2 : Thm env Γ (BDeriv T g h h p))
    (h3 : Thm env Γ (BDeriv T g h' h' p)) :
    Thm env Γ (BDeriv T g h h' p) := by
  refine BDeriv.elim3 hg hp hp (litTy 1) hg hh hh hp hg hh' hh' hp (by otype) h1 h2 h3
    fun Δ c1 c2 c3 hc1T hc2T hc3T hc1 hl1 hj1 hc2 hl2 hj2 hc3 hl3 hj3 wkT _ _ => ?_
  rw [BDeriv_liftN]
  have h1l : (lit 1).liftN 6 0 = lit 1 := by simp only [obj_simp]
  rw [h1l] at hj1
  generalize hgg : g.liftN 6 0 = g₁ at hj1 hj2 hj3 ⊢
  generalize hpg : p.liftN 6 0 = p₁ at hj1 hj2 hj3 ⊢
  generalize hhg : h.liftN 6 0 = h₁ at hj2 ⊢
  generalize hh'g : h'.liftN 6 0 = h₂ at hj3 ⊢
  have hg₁ : Tm env Δ g₁ := by subst hgg; exact wkT hg
  have hp₁ : Tm env Δ p₁ := by subst hpg; exact wkT hp
  have hh₁ : Tm env Δ h₁ := by subst hhg; exact wkT hh
  have hh₂ : Tm env Δ h₂ := by subst hh'g; exact wkT hh'
  generalize hx : pair (judgT g₁ h₁ h₂ p₁) (pair p₁ (pair h₁ (pair h₂ (pair c1 (pair c2 c3))))) = x
  have hxT : Tm env Δ x := by subst hx; otype
  obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := tuple7 (by otype) hp₁ hh₁ hh₂ hc1T hc2T hc3T hx.symm
  have ⟨j0, _, _, _⟩ := tuple4 (x := judgT g₁ h₁ h₂ p₁) hg₁ hh₁ hh₂ hp₁ rfl
  refine BDeriv.intro hg₁ hh₁ hh₂ hp₁ (by otype : Tm env Δ (tagT 16 11 x)) ?_ ?_ ?_
  · generalize hn : tagT 16 11 x = n
    have hnT : Tm env Δ n := by subst hn; otype
    generalize hH : hist (certStep T (fun _ => true)) n = H
    have hHT : Tm env Δ H := by subst hH; otype
    have hl : Tms env Δ [n, H] := by otype
    have hX : Thm env Δ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw [ev_divC hl, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 11) (lit_lt (by decide))
    have hF : ∀ i, Thm env Δ (ev (fldC i xC) [n, H] =ₒ fldT i x) := fun i => by orw [ev_fldC hl, hX]
    have hR6 : Thm env Δ (ev (restC 6 xC) [n, H] =ₒ restT 6 x) := by orw [ev_restC hl, hX]
    have hJ : Thm env Δ (ev jC [n, H] =ₒ judgT g₁ h₁ h₂ p₁) := by
      show Thm env Δ (ev (fldC 0 xC) [n, H] =ₒ _); orw [hF 0, x0]
    have hg0 : Thm env Δ (ev (fldC 0 jC) [n, H] =ₒ g₁) := by orw [ev_fldC hl, hJ, j0]
    orw [certT_eq hnT]; rw [hH]
    have hstep := ev_certStep_tag (T := T) (R := fun _ => true) (t := 11) (by decide) hxT hHT
    rw [ite_eq_left rfl, show add (mul (lit 16) x) (lit 11) = n from hn] at hstep
    orw [hstep]; unfold ruleC proofIrrelC
    refine ev_andz_zero rfl hl ?_ (ev_andz_zero rfl hl ?_ (ev_andz_zero rfl hl ?_
      (ev_andz_zero rfl hl ?_ (ev_andz_zero rfl hl ?_ (ev_andz_zero rfl hl ?_ ?_)))))
    · refine ev_eqz_of_eq hl ?_; orw [hJ, ev_judgC hl, hg0, hF 1, hF 2, hF 3, x1, x2, x3]
    · refine ev_eqz_of_eq hl ?_; orw [ev_childJC hl, hF 4, x4, hj1, ev_judgC hl, hg0, hF 1, x1]
    · refine ev_eqz_of_eq hl ?_; orw [ev_childJC hl, hF 5, x5, hj2, ev_judgC hl, hg0, hF 1, hF 2, x1, x2]
    · refine ev_eqz_of_eq hl ?_; orw [ev_childJC hl, hR6, x6, hj3, ev_judgC hl, hg0, hF 1, hF 3, x1, x3]
    · rw [← hH, ← hn]
      orw [histAt_cert_field (by decide) hxT hc1T (by rw [hn, hH]; orw [hF 4, x4])
        (by orw [← x4]; exact fldT_le 4 hxT), hc1]
    · rw [← hH, ← hn]
      orw [histAt_cert_field (by decide) hxT hc2T (by rw [hn, hH]; orw [hF 5, x5])
        (by orw [← x5]; exact fldT_le 5 hxT), hc2]
    · rw [← hH, ← hn]
      orw [histAt_cert_field (by decide) hxT hc3T (by rw [hn, hH]; orw [hR6, x6])
        (by orw [← x6]; exact restT_le 6 hxT), hc3]
  · generalize hn : tagT 16 11 x = n
    have hnT : Tm env Δ n := by subst hn; otype
    generalize hH : hist leafStep n = H
    have hHT : Tm env Δ H := by subst hH; otype
    have hl : Tms env Δ [n, H] := by otype
    have hX : Thm env Δ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw [ev_divC hl, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 11) (lit_lt (by decide))
    have hF4 : Thm env Δ (ev (fldC 4 xC) [n, H] =ₒ c1) := by orw [ev_fldC hl, hX, x4]
    have hF5 : Thm env Δ (ev (fldC 5 xC) [n, H] =ₒ c2) := by orw [ev_fldC hl, hX, x5]
    have hR6 : Thm env Δ (ev (restC 6 xC) [n, H] =ₒ c3) := by orw [ev_restC hl, hX, x6]
    orw [leafT_eq hnT]; rw [hH]
    have hstep := ev_leafStep_tag (t := 11) (by decide) hxT hHT
    rw [show add (mul (lit 16) x) (lit 11) = n from hn] at hstep
    orw [hstep]; simp only [leafRule]
    refine ev_andz_zero rfl hl (ev_andz_zero rfl hl ?_ ?_) ?_
    · rw [← hH, ← hn]
      orw [histAt_leaf_field (by decide) hxT hc1T (by rw [hn, hH]; exact hF4)
        (by orw [← x4]; exact fldT_le 4 hxT), hl1]
    · rw [← hH, ← hn]
      orw [histAt_leaf_field (by decide) hxT hc2T (by rw [hn, hH]; exact hF5)
        (by orw [← x5]; exact fldT_le 5 hxT), hl2]
    · rw [← hH, ← hn]
      orw [histAt_leaf_field (by decide) hxT hc3T (by rw [hn, hH]; exact hR6)
        (by orw [← x6]; exact restT_le 6 hxT), hl3]
  · subst hx; exact jT_tag_pair (by decide) (by otype) (by otype)

end

end CertRules
end Incomplete
