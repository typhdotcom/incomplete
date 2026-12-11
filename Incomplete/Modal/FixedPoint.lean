module

public import Incomplete.Modal.Letterless

/-!
# The de Jongh–Sambin fixed point theorem

A variable `p` is modalized in `A` when it occurs only under `□`. Then `A` has a fixed point
`fixedPoint p A` without `p` and with no letter that `A` lacks: `GL ⊢ H ↔ A[H/p]`
(`isFixedPoint_fixedPoint`). Any fixed point `H` is the only solution: `GL ⊢ □(C ↔ A[C/p]) →
(C ↔ A[C/p]) → (C ↔ H)` for every `C` (`IsFixedPoint.unique`), so any two solutions are equivalent
(`GL_solution_unique`).

Both are proved in Kripke models and transferred by `GL_iff`. The value of `A` at a world reads
`p` only at the worlds above it, so a solution is determined by recursion along the relation
(`Kripke.setV_unique`). The fixed point is built by induction on the boxes of `A` that are under
no other box: with `H_D` a fixed point of `A` with `□D` replaced by `⊤`, replace each such `□D`
in `A` by `□D[H_D/p]`.

A system `n ↔ sys n`, `n` in `ps`, in which every variable of `ps` is modalized in every
equation, is solved one variable at a time (`IsSolution.solve`), and its solution is unique
(`IsSolution.unique_var`, `Kripke.val_unique`).
-/

@[expose] public section

namespace Incomplete

deriving instance DecidableEq for Modal

namespace Modal

/-- `p` occurs in the formula. -/
def Occurs (p : Nat) : Modal → Prop
  | var n => n = p
  | bot => False
  | imp A B => Occurs p A ∨ Occurs p B
  | box A => Occurs p A

/-- `p` occurs only under `□`. -/
def Modalized (p : Nat) : Modal → Prop
  | var n => n ≠ p
  | bot => True
  | imp A B => Modalized p A ∧ Modalized p B
  | box _ => True

/-- `A[H/p]`. -/
def subst (p : Nat) (H : Modal) : Modal → Modal
  | var n => if n = p then H else var n
  | bot => bot
  | imp A B => imp (subst p H A) (subst p H B)
  | box A => box (subst p H A)

/-- `□D` occurs in the formula under no other box. -/
def TopIn (D : Modal) : Modal → Prop
  | var _ => False
  | bot => False
  | imp A B => TopIn D A ∨ TopIn D B
  | box E => E = D

/-- The number of boxes under no other box. -/
def tb : Modal → Nat
  | var _ => 0
  | bot => 0
  | imp A B => tb A + tb B
  | box _ => 1

/-- Replace each `□D` under no other box by `⊤`. -/
def rep (D : Modal) : Modal → Modal
  | var n => var n
  | bot => bot
  | imp A B => imp (rep D A) (rep D B)
  | box E => if E = D then top else box E

/-- Replace each `□D` under no other box by `□D[h D/p]`. -/
def plug (p : Nat) (h : Modal → Modal) : Modal → Modal
  | var n => var n
  | bot => bot
  | imp A B => imp (plug p h A) (plug p h B)
  | box D => box (subst p (h D) D)

/-- The fixed point of `A` in `p`, for `A` with at most `k` boxes under no other box. -/
def fixF (p : Nat) : Nat → Modal → Modal
  | 0, A => A
  | k + 1, A => plug p (fun D => fixF p k (rep D A)) A

/-- The fixed point of `A` in `p`. -/
def fixedPoint (p : Nat) (A : Modal) : Modal := fixF p (tb A) A

/-- `H` does not contain `p` and `GL ⊢ H ↔ A[H/p]`. -/
def IsFixedPoint (p : Nat) (A H : Modal) : Prop := ¬Occurs p H ∧ GL (iff H (subst p H A))

variable {p n : Nat} {A D H : Modal}

theorem tb_rep_le (D : Modal) : ∀ A : Modal, tb (rep D A) ≤ tb A
  | var _ => Nat.le_refl _
  | bot => Nat.le_refl _
  | imp A B => Nat.add_le_add (tb_rep_le D A) (tb_rep_le D B)
  | box E => by
    by_cases h : E = D
    · simp [rep, h, top, neg, tb]
    · simp [rep, h]

theorem tb_rep_lt : ∀ {A : Modal}, TopIn D A → tb (rep D A) < tb A
  | imp A B, h => by
    have hA := tb_rep_le D A
    have hB := tb_rep_le D B
    rcases h with h | h
    · have := tb_rep_lt h; simp only [rep, tb]; omega
    · have := tb_rep_lt h; simp only [rep, tb]; omega
  | box E, h => by
    have : E = D := h
    simp [rep, this, top, neg, tb]

theorem modalized_rep : ∀ {A : Modal}, Modalized p A → Modalized p (rep D A)
  | var _, h => h
  | bot, _ => trivial
  | imp _ _, h => ⟨modalized_rep h.1, modalized_rep h.2⟩
  | box E, _ => by
    by_cases h : E = D
    · simp [rep, h, top, neg, Modalized]
    · simp [rep, h, Modalized]

theorem not_occurs_of_tb : ∀ {A : Modal}, Modalized p A → tb A = 0 → ¬Occurs p A
  | var _, h, _ => h
  | bot, _, _ => id
  | imp _ _, h, h0 => by
    simp only [tb, Nat.add_eq_zero_iff] at h0
    exact fun h' => h'.elim (not_occurs_of_tb h.1 h0.1) (not_occurs_of_tb h.2 h0.2)
  | box _, _, h0 => by simp [tb] at h0

theorem occurs_subst : ∀ {A : Modal}, Occurs n (subst p H A) → Occurs n A ∨ Occurs n H
  | var m, h => by
    by_cases hm : m = p
    · simp only [subst, hm, ite_true] at h; exact Or.inr h
    · simp only [subst, hm, ite_false] at h; exact Or.inl h
  | bot, h => h.elim
  | imp _ _, h => by
    rcases h with h | h
    · exact (occurs_subst h).imp_left Or.inl
    · exact (occurs_subst h).imp_left Or.inr
  | box A, h => occurs_subst (A := A) h

theorem not_occurs_subst (hH : ¬Occurs p H) : ∀ A : Modal, ¬Occurs p (subst p H A)
  | var m => by
    by_cases hm : m = p
    · simpa only [subst, hm, ite_true] using hH
    · simp [subst, hm, Occurs]
  | bot => id
  | imp A B => fun h => h.elim (not_occurs_subst hH A) (not_occurs_subst hH B)
  | box A => not_occurs_subst hH A

theorem subst_var_self : ∀ A : Modal, subst p (var p) A = A
  | var m => by by_cases hm : m = p <;> simp [subst, hm]
  | bot => rfl
  | imp A B => by rw [subst, subst_var_self A, subst_var_self B]
  | box A => by rw [subst, subst_var_self A]

theorem occurs_rep : ∀ {A : Modal}, Occurs n (rep D A) → Occurs n A
  | var _, h => h
  | bot, h => h
  | imp _ _, h => h.imp occurs_rep occurs_rep
  | box E, h => by
    by_cases hE : E = D
    · simp [rep, hE, top, neg, Occurs] at h
    · simpa [rep, hE] using h

theorem occurs_plug {h : Modal → Modal} :
    ∀ {X : Modal}, Occurs n (plug p h X) → Occurs n X ∨ ∃ D, TopIn D X ∧ Occurs n (h D)
  | var _, hn => Or.inl hn
  | bot, hn => Or.inl hn
  | imp _ _, hn => by
    rcases hn with hn | hn
    · exact (occurs_plug hn).imp Or.inl fun ⟨D, hD, hn⟩ => ⟨D, Or.inl hD, hn⟩
    · exact (occurs_plug hn).imp Or.inr fun ⟨D, hD, hn⟩ => ⟨D, Or.inr hD, hn⟩
  | box D, hn => (occurs_subst (A := D) hn).imp_right fun hn => ⟨D, rfl, hn⟩

theorem not_occurs_plug {h : Modal → Modal} :
    ∀ {X : Modal}, Modalized p X → (∀ D, TopIn D X → ¬Occurs p (h D)) → ¬Occurs p (plug p h X)
  | var _, hX, _ => hX
  | bot, _, _ => id
  | imp _ _, hX, hh => fun hn =>
    hn.elim (not_occurs_plug hX.1 fun D hD => hh D (Or.inl hD))
      (not_occurs_plug hX.2 fun D hD => hh D (Or.inr hD))
  | box D, _, hh => not_occurs_subst (hh D rfl) D

/-- The fixed point has no letter that `A` lacks. -/
theorem occurs_fixF : ∀ (k : Nat) {A : Modal}, Occurs n (fixF p k A) → Occurs n A
  | 0, _, h => h
  | k + 1, _, h => by
    rcases occurs_plug h with h | ⟨D, _, h⟩
    · exact h
    · exact occurs_rep (occurs_fixF k h)

theorem occurs_fixedPoint (h : Occurs n (fixedPoint p A)) : Occurs n A := occurs_fixF _ h

namespace Kripke

variable {α : Type} (M : Kripke α)

/-- `M` with `p` true exactly on `g`. -/
def setV (p : Nat) (g : α → Prop) : Kripke α := ⟨M.R, fun w n => if n = p then g w else M.V w n⟩

theorem forces_iff {w : α} {X Y : Modal} :
    M.Forces w (iff X Y) ↔ (M.Forces w X ↔ M.Forces w Y) := by
  show (((M.Forces w X → M.Forces w Y) → (M.Forces w Y → M.Forces w X) → False) → False) ↔ _
  exact ⟨fun h => ⟨fun x => Classical.byContradiction fun ny => h fun xy _ => ny (xy x),
      fun y => Classical.byContradiction fun nx => h fun _ yx => nx (yx y)⟩,
    fun h k => k h.1 h.2⟩

theorem forces_setV_free {g : α → Prop} {A : Modal} (h : ¬Occurs p A) (w : α) :
    (M.setV p g).Forces w A ↔ M.Forces w A := by
  induction A generalizing w with
  | var n => have : n ≠ p := h; simp [Forces, setV, this]
  | bot => exact Iff.rfl
  | imp A B ihA ihB =>
    exact imp_congr (ihA (fun h' => h (Or.inl h')) w) (ihB (fun h' => h (Or.inr h')) w)
  | box A ih => exact forall_congr' fun v => imp_congr Iff.rfl (ih h v)

/-- Valuations of `p` that agree on a set closed under `R` force the same formulas there. -/
theorem forces_setV_congr {g g' : α → Prop} {S : α → Prop} (hS : ∀ a b, S a → M.R a b → S b)
    (h : ∀ v, S v → (g v ↔ g' v)) (A : Modal) {w : α} (hw : S w) :
    (M.setV p g).Forces w A ↔ (M.setV p g').Forces w A := by
  induction A generalizing w with
  | var n =>
    by_cases hn : n = p
    · simpa [Forces, setV, hn] using h w hw
    · simp [Forces, setV, hn]
  | bot => exact Iff.rfl
  | imp A B ihA ihB => exact imp_congr (ihA hw) (ihB hw)
  | box A ih => exact forall_congr' fun v => imp_congr_right fun hv => ih (hS w v hw hv)

/-- A formula in which `p` is modalized reads `p` only above the world. -/
theorem forces_setV_modalized {g g' : α → Prop} {S : α → Prop}
    (hS : ∀ a b, S a → M.R a b → S b) (h : ∀ v, S v → (g v ↔ g' v)) {A : Modal}
    (hA : Modalized p A) {w : α} (hw : ∀ v, M.R w v → S v) :
    (M.setV p g).Forces w A ↔ (M.setV p g').Forces w A := by
  induction A with
  | var n => have : n ≠ p := hA; simp [Forces, setV, this]
  | bot => exact Iff.rfl
  | imp A B ihA ihB => exact imp_congr (ihA hA.1) (ihB hA.2)
  | box A _ =>
    exact forall_congr' fun v => imp_congr_right fun hv => M.forces_setV_congr hS h A (hw v hv)

theorem forces_subst (A : Modal) (w : α) :
    M.Forces w (subst p H A) ↔ (M.setV p fun v => M.Forces v H).Forces w A := by
  induction A generalizing w with
  | var n => by_cases hn : n = p <;> simp [subst, Forces, setV, hn]
  | bot => exact Iff.rfl
  | imp A B ihA ihB => exact imp_congr (ihA w) (ihB w)
  | box A ih => exact forall_congr' fun v => imp_congr_right fun _ => ih v

theorem forces_rep {w : α} (h : M.Forces w (box D)) (A : Modal) :
    M.Forces w (rep D A) ↔ M.Forces w A := by
  induction A with
  | var n => exact Iff.rfl
  | bot => exact Iff.rfl
  | imp A B ihA ihB => exact imp_congr ihA ihB
  | box E =>
    by_cases hE : E = D
    · subst hE
      simp only [rep, ite_true]
      exact ⟨fun _ => h, fun _ => id⟩
    · simp only [rep, hE, ite_false]

/-- A property that holds somewhere holds at a world with no successor where it holds. -/
theorem exists_last {R : α → α → Prop} (wf : WellFounded fun a b => R b a) {P : α → Prop} {v : α}
    (h : P v) : ∃ v, P v ∧ ∀ u, R v u → ¬P u :=
  Classical.byContradiction fun hn => by
    have : ∀ v, ¬P v := fun v => by
      induction v using wf.induction with
      | _ v ih => exact fun hv => hn ⟨v, hv, ih⟩
    exact this v h

variable (trans : ∀ {a b c}, M.R a b → M.R b c → M.R a c) (wf : WellFounded fun a b => M.R b a)

include trans wf in
/-- **Uniqueness, in a model.** Two valuations of `p` that solve `p ↔ A` on a set closed under
`R` agree there. -/
theorem setV_unique (hA : Modalized p A) {g g' : α → Prop} {S : α → Prop}
    (hS : ∀ a b, S a → M.R a b → S b) (hg : ∀ v, S v → (g v ↔ (M.setV p g).Forces v A))
    (hg' : ∀ v, S v → (g' v ↔ (M.setV p g').Forces v A)) : ∀ v, S v → (g v ↔ g' v) := by
  intro v
  induction v using wf.induction with
  | _ v ih =>
    intro hv
    rw [hg v hv, hg' v hv]
    exact M.forces_setV_modalized (S := fun u => M.R v u) (fun a b ha hab => trans ha hab)
      (fun u hu => ih u hu (hS v u hv hu)) hA (fun u hu => hu)

include trans wf in
/-- Above `w`, let `g` solve `p ↔ A` and `g'` solve it with `□D` replaced by `⊤`. Then `□D` has
the same value at `w` under both. -/
theorem box_transfer (hA : Modalized p A) {g g' : α → Prop} {w : α}
    (hg' : ∀ v, M.R w v → (g' v ↔ (M.setV p g').Forces v (rep D A)))
    (hg : ∀ v, M.R w v → (g v ↔ (M.setV p g).Forces v A)) :
    (∀ v, M.R w v → (M.setV p g').Forces v D) ↔ (∀ v, M.R w v → (M.setV p g).Forces v D) := by
  have key : ∀ S : α → Prop, (∀ a b, S a → M.R a b → S b) → (∀ v, S v → M.R w v) →
      (∀ v, S v → (M.setV p g).Forces v (box D)) → ∀ v, S v → (g v ↔ g' v) := by
    intro S hS hSw hbox
    refine M.setV_unique trans wf (modalized_rep hA) hS (fun v hv => ?_)
      (fun v hv => hg' v (hSw v hv))
    rw [hg v (hSw v hv)]
    exact ((M.setV p g).forces_rep (hbox v hv) A).symm
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have ⟨v0, hv0⟩ : ∃ v, M.R w v ∧ ¬(M.setV p g).Forces v D :=
      Classical.byContradiction fun he =>
        hn fun v hv => Classical.byContradiction fun hD => he ⟨v, hv, hD⟩
    obtain ⟨v, ⟨hwv, hv⟩, hmin⟩ :=
      exists_last wf (P := fun v => M.R w v ∧ ¬(M.setV p g).Forces v D) hv0
    have hbox : ∀ u, M.R v u → (M.setV p g).Forces u D := fun u hu =>
      Classical.byContradiction fun hD => hmin u hu ⟨trans hwv hu, hD⟩
    have hS : ∀ a b, (a = v ∨ M.R v a) → M.R a b → (b = v ∨ M.R v b) := fun a b ha hab =>
      ha.elim (fun e => Or.inr (e ▸ hab)) fun ha => Or.inr (trans ha hab)
    have hag := key (fun u => u = v ∨ M.R v u) hS
      (fun u hu => hu.elim (fun e => e ▸ hwv) fun hu => trans hwv hu)
      (fun u hu x hx => hu.elim (fun e => hbox x (e ▸ hx)) fun hu => hbox x (trans hu hx))
    exact hv ((M.forces_setV_congr hS hag D (Or.inl rfl)).2 (h v hwv))
  · intro h v hwv
    have hag := key (fun u => M.R w u) (fun a b ha hab => trans ha hab) (fun u hu => hu)
      (fun u hu x hx => h x (trans hu hx))
    exact (M.forces_setV_congr (S := fun u => M.R w u) (fun a b ha hab => trans ha hab) hag D
      hwv).1 (h v hwv)

theorem forces_plug {h : Modal → Modal} {g : α → Prop} {w : α} {X : Modal} (hX : Modalized p X)
    (hbox : ∀ D, TopIn D X →
      ((∀ v, M.R w v → (M.setV p fun u => M.Forces u (h D)).Forces v D) ↔
        ∀ v, M.R w v → (M.setV p g).Forces v D)) :
    M.Forces w (plug p h X) ↔ (M.setV p g).Forces w X := by
  induction X with
  | var n => have : n ≠ p := hX; simp [plug, Forces, setV, this]
  | bot => exact Iff.rfl
  | imp A B ihA ihB =>
    exact imp_congr (ihA hX.1 fun D hD => hbox D (Or.inl hD))
      (ihB hX.2 fun D hD => hbox D (Or.inr hD))
  | box D _ =>
    refine Iff.trans ?_ (hbox D rfl)
    exact forall_congr' fun v => imp_congr_right fun _ => M.forces_subst D v

end Kripke

/-- `fixF p k A` does not contain `p`, and in every transitive conversely well-founded model its
truth set solves `p ↔ A`. -/
theorem fixF_spec (p : Nat) : ∀ (k : Nat) (A : Modal), Modalized p A → tb A ≤ k →
    ¬Occurs p (fixF p k A) ∧ ∀ {α : Type} (M : Kripke α),
      (∀ {a b c}, M.R a b → M.R b c → M.R a c) → (WellFounded fun a b => M.R b a) →
      ∀ w, M.Forces w (fixF p k A) ↔ (M.setV p fun v => M.Forces v (fixF p k A)).Forces w A
  | 0, A, hA, hk => by
    have hfree : ¬Occurs p A := not_occurs_of_tb hA (Nat.le_zero.1 hk)
    exact ⟨hfree, fun M _ _ w => (M.forces_setV_free hfree w).symm⟩
  | k + 1, A, hA, hk => by
    have ih := fun D (hD : TopIn D A) =>
      fixF_spec p k (rep D A) (modalized_rep hA) (by have := tb_rep_lt hD; omega)
    refine ⟨not_occurs_plug hA fun D hD => (ih D hD).1, fun M trans wf w => ?_⟩
    induction w using wf.induction with
    | _ w ihw =>
      show M.Forces w (plug p (fun D => fixF p k (rep D A)) A) ↔ _
      refine M.forces_plug hA fun D hD => ?_
      exact M.box_transfer trans wf hA (fun v _ => (ih D hD).2 M trans wf v) fun v hv => ihw v hv

/-- **De Jongh–Sambin, existence.** If `p` is modalized in `A`, then `fixedPoint p A` does not
contain `p` and `GL ⊢ fixedPoint p A ↔ A[fixedPoint p A/p]`. -/
theorem isFixedPoint_fixedPoint (hA : Modalized p A) : IsFixedPoint p A (fixedPoint p A) := by
  obtain ⟨hfree, hfix⟩ := fixF_spec p (tb A) A hA (Nat.le_refl _)
  refine ⟨hfree, GL_iff.2 fun n M w => ?_⟩
  refine (M.toKripke.forces_iff).2 ?_
  exact (hfix M.toKripke M.trans M.wf w).trans (M.toKripke.forces_subst A w).symm

/-- The fixed point equation, split into implications. -/
theorem IsFixedPoint.split (hH : IsFixedPoint p A H) :
    GL (imp H (subst p H A)) ∧ GL (imp (subst p H A) H) :=
  ⟨GL_iff.2 fun _ M w => ((M.toKripke.forces_iff).1 (M.GL_sound hH.2 w)).1,
    GL_iff.2 fun _ M w => ((M.toKripke.forces_iff).1 (M.GL_sound hH.2 w)).2⟩

/-- A formula that solves `p ↔ A` at a world and above it has the fixed point's value there. -/
theorem Kripke.forces_unique {α : Type} (M : Kripke α)
    (trans : ∀ {a b c}, M.R a b → M.R b c → M.R a c) (wf : WellFounded fun a b => M.R b a)
    (hA : Modalized p A) (hH : IsFixedPoint p A H) {C : Modal} {w : α}
    (h : ∀ v, v = w ∨ M.R w v → (M.Forces v C ↔ M.Forces v (subst p C A))) :
    M.Forces w C ↔ M.Forces w H := by
  have hfix : ∀ v, M.Forces v H ↔ (M.setV p fun u => M.Forces u H).Forces v A := fun v =>
    ((M.forces_iff).1 (M.GL_sound trans wf hH.2 v)).trans (M.forces_subst A v)
  exact M.setV_unique trans wf hA (S := fun v => v = w ∨ M.R w v)
    (g := fun v => M.Forces v C) (g' := fun v => M.Forces v H)
    (fun a b ha hab => ha.elim (fun e => Or.inr (e ▸ hab)) fun ha => Or.inr (trans ha hab))
    (fun v hv => (h v hv).trans (M.forces_subst A v)) (fun v _ => hfix v) w (Or.inl rfl)

/-- **De Jongh–Sambin, uniqueness.** A fixed point `H` of `A` is equivalent to every solution:
`GL ⊢ □(C ↔ A[C/p]) → (C ↔ A[C/p]) → (C ↔ H)`. -/
theorem IsFixedPoint.unique (hH : IsFixedPoint p A H) (hA : Modalized p A) (C : Modal) :
    GL (imp (box (iff C (subst p C A))) (imp (iff C (subst p C A)) (iff C H))) :=
  GL_iff.2 fun _ M w h1 h2 => (M.toKripke.forces_iff).2 <|
    M.toKripke.forces_unique M.trans M.wf hA hH fun v hv => by
      rcases hv with rfl | hv
      · exact (M.toKripke.forces_iff).1 h2
      · exact (M.toKripke.forces_iff).1 (h1 v hv)

/-- The solution `p` itself, with the equivalences split into implications. -/
theorem IsFixedPoint.unique_var (hH : IsFixedPoint p A H) (hA : Modalized p A) :
    GL (imp (box (imp (var p) A)) (imp (box (imp A (var p))) (imp (imp (var p) A)
      (imp (imp A (var p)) (imp (var p) H))))) ∧
    GL (imp (box (imp (var p) A)) (imp (box (imp A (var p))) (imp (imp (var p) A)
      (imp (imp A (var p)) (imp H (var p)))))) := by
  have key : ∀ (n : Nat) (M : FinModel n) (w : Fin n), M.Forces w (box (imp (var p) A)) →
      M.Forces w (box (imp A (var p))) → M.Forces w (imp (var p) A) →
      M.Forces w (imp A (var p)) → (M.Forces w (var p) ↔ M.Forces w H) := by
    intro n M w b1 b2 h1 h2
    refine M.toKripke.forces_unique M.trans M.wf hA hH fun v hv => ?_
    rw [subst_var_self]
    rcases hv with rfl | hv
    · exact ⟨h1, h2⟩
    · exact ⟨b1 v hv, b2 v hv⟩
  exact ⟨GL_iff.2 fun n M w b1 b2 h1 h2 => (key n M w b1 b2 h1 h2).1,
    GL_iff.2 fun n M w b1 b2 h1 h2 => (key n M w b1 b2 h1 h2).2⟩

/-- **Any two solutions are equivalent** (Bernardi, de Jongh, Sambin). -/
theorem GL_solution_unique (hA : Modalized p A) (C C' : Modal) :
    GL (imp (box (iff C (subst p C A))) (imp (iff C (subst p C A))
      (imp (box (iff C' (subst p C' A))) (imp (iff C' (subst p C' A)) (iff C C'))))) :=
  GL_iff.2 fun _ M w h1 h2 h1' h2' => by
    have hH := isFixedPoint_fixedPoint hA
    have e := M.GL_sound (hH.unique hA C) w h1 h2
    have e' := M.GL_sound (hH.unique hA C') w h1' h2'
    exact (M.toKripke.forces_iff).2
      (((M.toKripke.forces_iff).1 e).trans ((M.toKripke.forces_iff).1 e').symm)

/-! ### Systems of equations -/

/-- Simultaneous substitution of `s n` for each variable `n`. -/
def bind (s : Nat → Modal) : Modal → Modal
  | var n => s n
  | bot => bot
  | imp A B => imp (bind s A) (bind s B)
  | box A => box (bind s A)

/-- `X₁ → … → Xₖ → G`. -/
def impL : List Modal → Modal → Modal
  | [], G => G
  | X :: L, G => imp X (impL L G)

/-- The equations `n ↔ sys n` for `n` in `ps`, each as two implications. -/
def eqs (ps : List Nat) (sys : Nat → Modal) : List Modal :=
  ps.flatMap fun m => [imp (var m) (sys m), imp (sys m) (var m)]

/-- The solution of the system `n ↔ sys n`, `n` in `ps`: solve the first equation for its
variable, substitute into the rest, solve those, and substitute back. -/
def solve : List Nat → (Nat → Modal) → Nat → Modal
  | [], _ => var
  | p :: ps, sys => fun n =>
    if n = p then
      bind (solve ps fun m => subst p (fixedPoint p (sys p)) (sys m)) (fixedPoint p (sys p))
    else solve ps (fun m => subst p (fixedPoint p (sys p)) (sys m)) n

/-- `s` is the identity off `ps`, contains no variable of `ps`, and `GL ⊢ s n ↔ (sys n)[s]` for
`n` in `ps`. -/
structure IsSolution (ps : List Nat) (sys s : Nat → Modal) : Prop where
  off : ∀ n, n ∉ ps → s n = var n
  free : ∀ n ∈ ps, ∀ q ∈ ps, ¬Occurs q (s n)
  eq : ∀ n ∈ ps, GL (iff (s n) (bind s (sys n)))

theorem bind_var : ∀ A : Modal, bind var A = A
  | var _ => rfl
  | bot => rfl
  | imp A B => by rw [bind, bind_var A, bind_var B]
  | box A => by rw [bind, bind_var A]

theorem bind_subst (s : Nat → Modal) : ∀ A : Modal,
    bind s (subst p H A) = bind (fun n => if n = p then bind s H else s n) A
  | var m => by by_cases hm : m = p <;> simp [subst, bind, hm]
  | bot => rfl
  | imp A B => by rw [subst, bind, bind, bind_subst s A, bind_subst s B]
  | box A => by rw [subst, bind, bind, bind_subst s A]

theorem occurs_bind {s : Nat → Modal} :
    ∀ {A : Modal}, Occurs n (bind s A) → ∃ m, Occurs m A ∧ Occurs n (s m)
  | var m, h => ⟨m, rfl, h⟩
  | bot, h => h.elim
  | imp _ _, h => by
    rcases h with h | h
    · obtain ⟨m, hm, h⟩ := occurs_bind h; exact ⟨m, Or.inl hm, h⟩
    · obtain ⟨m, hm, h⟩ := occurs_bind h; exact ⟨m, Or.inr hm, h⟩
  | box A, h => occurs_bind (A := A) h

/-- `GL` is closed under substitution. -/
theorem GL_bind (s : Nat → Modal) {A : Modal} (h : GL A) : GL (bind s A) := by
  induction h with
  | k1 A B => exact .k1 _ _
  | s A B C => exact .s _ _ _
  | efq A => exact .efq _
  | dne A h => exact .dne _ h
  | k A B => exact .k _ _
  | loeb A => exact .loeb _
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec _ ih => exact .nec ih

theorem GL_of_iff {X Y : Modal} (h : GL (iff X Y)) : GL (imp X Y) ∧ GL (imp Y X) :=
  ⟨GL_iff.2 fun _ M w => ((M.toKripke.forces_iff).1 (M.GL_sound h w)).1,
    GL_iff.2 fun _ M w => ((M.toKripke.forces_iff).1 (M.GL_sound h w)).2⟩

theorem modalized_subst {q : Nat} (hH : Modalized q H) :
    ∀ {A : Modal}, Modalized q A → Modalized q (subst p H A)
  | var m, h => by
    by_cases hm : m = p
    · simpa only [subst, hm, ite_true] using hH
    · simpa only [subst, hm, ite_false] using h
  | bot, _ => trivial
  | imp _ _, h => ⟨modalized_subst hH h.1, modalized_subst hH h.2⟩
  | box _, _ => trivial

theorem modalized_plug {q : Nat} {h : Modal → Modal} :
    ∀ {X : Modal}, Modalized q X → Modalized q (plug p h X)
  | var _, hX => hX
  | bot, _ => trivial
  | imp _ _, hX => ⟨modalized_plug hX.1, modalized_plug hX.2⟩
  | box _, _ => trivial

theorem modalized_fixedPoint {q : Nat} (h : Modalized q A) : Modalized q (fixedPoint p A) := by
  unfold fixedPoint
  cases tb A with
  | zero => exact h
  | succ k => exact modalized_plug h

/-- **Simultaneous fixed points, existence.** If every variable of `ps` is modalized in every
equation, `solve ps sys` solves the system. -/
theorem isSolution_solve : ∀ (ps : List Nat) (sys : Nat → Modal), ps.Nodup →
    (∀ q ∈ ps, ∀ n ∈ ps, Modalized q (sys n)) →
    (∀ n, n ∉ ps → solve ps sys n = var n) ∧
    (∀ n ∈ ps, ∀ q, Occurs q (solve ps sys n) → q ∉ ps ∧ ∃ m ∈ ps, Occurs q (sys m)) ∧
    ∀ n ∈ ps, GL (iff (solve ps sys n) (bind (solve ps sys) (sys n)))
  | [], _, _, _ => ⟨fun _ _ => rfl, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | p :: ps, sys, hnd, hmod => by
    have hp : p ∉ ps := (List.nodup_cons.1 hnd).1
    have hH := isFixedPoint_fixedPoint (hmod p (.head _) p (.head _))
    generalize hHdef : fixedPoint p (sys p) = H at hH
    have hocc : ∀ q, Occurs q H → Occurs q (sys p) := fun q h =>
      occurs_fixedPoint (by rw [hHdef]; exact h)
    obtain ⟨ih1, ih2, ih3⟩ := isSolution_solve ps (fun m => subst p H (sys m))
      (List.nodup_cons.1 hnd).2 fun q hq n hn =>
        modalized_subst (hHdef ▸ modalized_fixedPoint (hmod q (.tail _ hq) p (.head _)))
          (hmod q (.tail _ hq) n (.tail _ hn))
    generalize hs' : solve ps (fun m => subst p H (sys m)) = s' at ih1 ih2 ih3
    have hs : solve (p :: ps) sys = fun n => if n = p then bind s' H else s' n := by
      funext n; simp only [solve, hHdef, hs']
    have hb : ∀ X, bind s' (subst p H X) = bind (solve (p :: ps) sys) X := fun X => by
      rw [bind_subst, hs]
    have b' : ∀ n ∈ ps, ∀ q, Occurs q (s' n) →
        q ∉ p :: ps ∧ ∃ m ∈ p :: ps, Occurs q (sys m) := by
      intro n hn q h
      obtain ⟨hq, m, hm, ho⟩ := ih2 n hn q h
      have hqp : q ≠ p := fun e => not_occurs_subst hH.1 (sys m) (e ▸ ho)
      refine ⟨fun hmem => (List.mem_cons.1 hmem).elim hqp hq, ?_⟩
      rcases occurs_subst ho with ho | ho
      · exact ⟨m, .tail _ hm, ho⟩
      · exact ⟨p, .head _, hocc q ho⟩
    refine ⟨fun n hn => ?_, fun n hn q h => ?_, fun n hn => ?_⟩
    · have hnp : n ≠ p := fun e => hn (e ▸ .head _)
      rw [hs]; simp only [hnp, ite_false]
      exact ih1 n fun h => hn (.tail _ h)
    · rw [hs] at h
      by_cases hnp : n = p
      · simp only [hnp, ite_true] at h
        obtain ⟨m, hm, h⟩ := occurs_bind h
        by_cases hmps : m ∈ ps
        · exact b' m hmps q h
        · rw [ih1 m hmps] at h
          have hqm : m = q := h
          have hqp : q ≠ p := fun e => hH.1 (e ▸ hqm ▸ hm)
          exact ⟨fun hmem => (List.mem_cons.1 hmem).elim hqp fun h' => hmps (hqm ▸ h'),
            p, .head _, hocc q (hqm ▸ hm)⟩
      · simp only [hnp, ite_false] at h
        exact b' n ((List.mem_cons.1 hn).resolve_left hnp) q h
    · by_cases hnp : n = p
      · have : GL (iff (bind s' H) (bind s' (subst p H (sys p)))) := GL_bind s' hH.2
        rw [hnp, ← hb]
        simpa only [hs, ite_true] using this
      · have := ih3 n ((List.mem_cons.1 hn).resolve_left hnp)
        rw [← hb]
        simpa only [hs, hnp, ite_false] using this

theorem IsSolution.solve {ps : List Nat} {sys : Nat → Modal} (hnd : ps.Nodup)
    (hmod : ∀ q ∈ ps, ∀ n ∈ ps, Modalized q (sys n)) : IsSolution ps sys (solve ps sys) :=
  have ⟨h1, h2, h3⟩ := isSolution_solve ps sys hnd hmod
  ⟨h1, fun n hn q hq h => (h2 n hn q h).1 hq, h3⟩

namespace Kripke

variable {α : Type} (M : Kripke α)

theorem forces_bind (s : Nat → Modal) (A : Modal) (w : α) :
    M.Forces w (bind s A) ↔ (Kripke.mk M.R fun v n => M.Forces v (s n)).Forces w A := by
  induction A generalizing w with
  | var n => exact Iff.rfl
  | bot => exact Iff.rfl
  | imp A B ihA ihB => exact imp_congr (ihA w) (ihB w)
  | box A ih => exact forall_congr' fun v => imp_congr_right fun _ => ih v

theorem forces_impL {w : α} {G : Modal} :
    ∀ {L : List Modal}, M.Forces w (impL L G) ↔ ((∀ X ∈ L, M.Forces w X) → M.Forces w G)
  | [] => ⟨fun h _ => h, fun h => h fun _ hX => nomatch hX⟩
  | X :: L => by
    show (M.Forces w X → M.Forces w (impL L G)) ↔ _
    rw [forces_impL (L := L)]
    exact ⟨fun h hall => h (hall X (.head _)) fun Y hY => hall Y (.tail _ hY),
      fun h hX hall => h fun Y hY => (List.mem_cons.1 hY).elim (fun e => e ▸ hX) (hall Y)⟩

theorem forces_congr_val {V V' : α → Nat → Prop} {S : α → Prop}
    (hS : ∀ a b, S a → M.R a b → S b) (h : ∀ v, S v → ∀ n, V v n ↔ V' v n) (A : Modal) {w : α}
    (hw : S w) : (Kripke.mk M.R V).Forces w A ↔ (Kripke.mk M.R V').Forces w A := by
  induction A generalizing w with
  | var n => exact h w hw n
  | bot => exact Iff.rfl
  | imp A B ihA ihB => exact imp_congr (ihA hw) (ihB hw)
  | box A ih => exact forall_congr' fun v => imp_congr_right fun hv => ih (hS w v hw hv)

theorem forces_congr_modalized {ps : List Nat} {V V' : α → Nat → Prop} {S : α → Prop}
    (hS : ∀ a b, S a → M.R a b → S b) (h : ∀ v, S v → ∀ n, V v n ↔ V' v n)
    (hoff : ∀ n, n ∉ ps → ∀ v, V v n ↔ V' v n) {A : Modal} (hA : ∀ q ∈ ps, Modalized q A)
    {w : α} (hw : ∀ v, M.R w v → S v) :
    (Kripke.mk M.R V).Forces w A ↔ (Kripke.mk M.R V').Forces w A := by
  induction A with
  | var n => exact hoff n (fun hn => hA n hn rfl) w
  | bot => exact Iff.rfl
  | imp A B ihA ihB =>
    exact imp_congr (ihA fun q hq => (hA q hq).1) (ihB fun q hq => (hA q hq).2)
  | box A _ =>
    exact forall_congr' fun v => imp_congr_right fun hv => M.forces_congr_val hS h A (hw v hv)

variable (trans : ∀ {a b c}, M.R a b → M.R b c → M.R a c) (wf : WellFounded fun a b => M.R b a)

include trans wf in
/-- **Uniqueness for systems, in a model.** Two valuations that agree off `ps` and solve the
system on a set closed under `R` agree there. -/
theorem val_unique {ps : List Nat} {sys : Nat → Modal}
    (hmod : ∀ q ∈ ps, ∀ n ∈ ps, Modalized q (sys n)) {V V' : α → Nat → Prop}
    (hoff : ∀ n, n ∉ ps → ∀ v, V v n ↔ V' v n) {S : α → Prop}
    (hS : ∀ a b, S a → M.R a b → S b)
    (hV : ∀ v, S v → ∀ n ∈ ps, (V v n ↔ (Kripke.mk M.R V).Forces v (sys n)))
    (hV' : ∀ v, S v → ∀ n ∈ ps, (V' v n ↔ (Kripke.mk M.R V').Forces v (sys n))) :
    ∀ v, S v → ∀ n, V v n ↔ V' v n := by
  intro v
  induction v using wf.induction with
  | _ v ih =>
    intro hv n
    by_cases hn : n ∈ ps
    · rw [hV v hv n hn, hV' v hv n hn]
      exact M.forces_congr_modalized (S := fun u => M.R v u) (fun a b ha hab => trans ha hab)
        (fun u hu => ih u hu (hS v u hv hu)) hoff (fun q hq => hmod q hq n hn) (fun u hu => hu)
    · exact hoff n hn v

include trans wf in
/-- Formulas `C n` that solve the system at a world and above it have the solution's values
there. -/
theorem forces_unique_sys {ps : List Nat} {sys s : Nat → Modal}
    (hmod : ∀ q ∈ ps, ∀ n ∈ ps, Modalized q (sys n)) (hs : IsSolution ps sys s)
    {C : Nat → Modal} (hC : ∀ n, n ∉ ps → C n = var n) {w : α}
    (h : ∀ v, v = w ∨ M.R w v → ∀ m ∈ ps, (M.Forces v (C m) ↔ M.Forces v (bind C (sys m))))
    (n : Nat) : M.Forces w (C n) ↔ M.Forces w (s n) :=
  M.val_unique trans wf hmod (V := fun v m => M.Forces v (C m))
    (V' := fun v m => M.Forces v (s m)) (fun m hm v => by rw [hC m hm, hs.off m hm])
    (S := fun v => v = w ∨ M.R w v)
    (fun a b ha hab => ha.elim (fun e => Or.inr (e ▸ hab)) fun ha => Or.inr (trans ha hab))
    (fun v hv m hm => (h v hv m hm).trans (M.forces_bind C (sys m) v))
    (fun v _ m hm => ((M.forces_iff).1 (M.GL_sound trans wf (hs.eq m hm) v)).trans
      (M.forces_bind s (sys m) v)) w (Or.inl rfl) n

end Kripke

/-- **Simultaneous fixed points, uniqueness.** From the equations `n ↔ sys n`, `n` in `ps`, and
their boxes, `GL` proves `n ↔ s n`. With `GL_bind`, the same holds of any formulas in place of
the variables. -/
theorem IsSolution.unique_var {ps : List Nat} {sys s : Nat → Modal} (hs : IsSolution ps sys s)
    (hmod : ∀ q ∈ ps, ∀ n ∈ ps, Modalized q (sys n)) (n : Nat) :
    GL (impL ((eqs ps sys).map box ++ eqs ps sys) (imp (var n) (s n))) ∧
    GL (impL ((eqs ps sys).map box ++ eqs ps sys) (imp (s n) (var n))) := by
  have key : ∀ (k : Nat) (M : FinModel k) (w : Fin k),
      (∀ X ∈ (eqs ps sys).map box ++ eqs ps sys, M.Forces w X) →
      (M.Forces w (var n) ↔ M.Forces w (s n)) := by
    intro k M w hall
    refine M.toKripke.forces_unique_sys M.trans M.wf hmod hs (C := var) (fun _ _ => rfl)
      (fun v hv m hm => ?_) n
    rw [bind_var]
    have h1 : imp (var m) (sys m) ∈ eqs ps sys :=
      List.mem_flatMap.2 ⟨m, hm, .head _⟩
    have h2 : imp (sys m) (var m) ∈ eqs ps sys :=
      List.mem_flatMap.2 ⟨m, hm, .tail _ (.head _)⟩
    rcases hv with rfl | hv
    · exact ⟨hall _ (List.mem_append.2 (Or.inr h1)), hall _ (List.mem_append.2 (Or.inr h2))⟩
    · exact ⟨hall _ (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨_, h1, rfl⟩))) v hv,
        hall _ (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨_, h2, rfl⟩))) v hv⟩
  exact ⟨GL_iff.2 fun k M w => (M.toKripke.forces_impL).2 fun hall => (key k M w hall).1,
    GL_iff.2 fun k M w => (M.toKripke.forces_impL).2 fun hall => (key k M w hall).2⟩

/-! ### The Gödel and Henkin sentences -/

/-- `¬□⊥` is the fixed point of `¬□p`. -/
theorem isFixedPoint_godel : IsFixedPoint 0 (neg (box (var 0))) (neg (box bot)) :=
  ⟨by simp [Occurs, neg], (GL_iff_dec (by simp [subst, Modal.iff, Modal.and, neg, Letterless])).2
    (by decide)⟩

/-- `⊤` is the fixed point of `□p`: Löb's theorem. -/
theorem isFixedPoint_henkin : IsFixedPoint 0 (box (var 0)) top :=
  ⟨by simp [Occurs, top, neg], (GL_iff_dec (by simp [subst, Modal.iff, Modal.and, top, neg,
    Letterless])).2 (by decide)⟩

end Modal
end Incomplete
