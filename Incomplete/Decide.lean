module

public import Lean4Lean.Theory.Typing.Basic
import all Lean.Level

/-!
# Deciding the projection conditions

`VInductDecl.ProjAllowed` asks whether levels are never zero or always zero and whether a type
skips a variable. A level's being zero depends only on which of its parameters are, and
monotonically, so two evaluations decide the first two; `VExpr.Skips'` decides the third.
-/

@[expose] public section

namespace Incomplete
open Lean4Lean

/-- Whether `l` is nonzero where `p` says which parameters are. -/
def nzAt (p : Nat → Bool) : VLevel → Bool
  | .zero => false
  | .succ _ => true
  | .max l₁ l₂ => nzAt p l₁ || nzAt p l₂
  | .imax _ l₂ => nzAt p l₂
  | .param i => p i

theorem max_ne_zero (x y : Nat) : Nat.max x y ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  show max x y ≠ 0 ↔ _
  rw [Nat.max_def]
  constructor
  · intro h; split at h
    · exact .inr h
    · exact .inl h
  · rintro (h | h) <;> split
    · exact fun e => h (Nat.le_zero.1 (e ▸ ‹x ≤ y›))
    · exact h
    · exact h
    · exact fun e => ‹¬x ≤ y› (e ▸ Nat.zero_le _)

theorem imax_ne_zero (x y : Nat) : Lean.Nat.imax x y ≠ 0 ↔ y ≠ 0 := by
  unfold Lean.Nat.imax; split
  · exact ⟨fun h => (h rfl).elim, fun h => (h ‹_›).elim⟩
  · exact ⟨fun _ => ‹_›, fun h => (max_ne_zero x y).2 (.inr h)⟩

theorem eval_ne_zero_iff (ns : List Nat) (l : VLevel) :
    l.eval ns ≠ 0 ↔ nzAt (fun i => List.getOr ns i 0 != 0) l = true := by
  induction l with
  | zero => simp [VLevel.eval, nzAt]
  | succ => simp [VLevel.eval, nzAt]
  | max a b iha ihb =>
    simp only [VLevel.eval, nzAt, Bool.or_eq_true, ← iha, ← ihb]
    exact max_ne_zero _ _
  | imax a b _ ihb =>
    simp only [VLevel.eval, nzAt, ← ihb]
    exact imax_ne_zero _ _
  | param i => simp [VLevel.eval, nzAt]

theorem nzAt_mono {p q : Nat → Bool} (h : ∀ i, p i = true → q i = true) :
    ∀ l, nzAt p l = true → nzAt q l = true
  | .zero => id
  | .succ _ => id
  | .max a b => by
    simp only [nzAt, Bool.or_eq_true]
    exact Or.imp (nzAt_mono h a) (nzAt_mono h b)
  | .imax _ b => nzAt_mono h b
  | .param i => h i

theorem isNeverZero_iff {l : VLevel} : l.IsNeverZero ↔ nzAt (fun _ => false) l = true := by
  refine ⟨fun h => ?_, fun h ns => (eval_ne_zero_iff ns l).2 (nzAt_mono (by simp) l h)⟩
  simpa using (eval_ne_zero_iff [] l).1 (h [])

theorem getOr_replicate_lt {α : Type _} {a d : α} :
    ∀ {M i}, i < M → List.getOr (List.replicate M a) i d = a
  | _ + 1, 0, _ => rfl
  | M + 1, i + 1, h => getOr_replicate_lt (M := M) (i := i) (Nat.lt_of_succ_lt_succ h)

theorem exists_eval_ne_zero : ∀ {l : VLevel}, nzAt (fun _ => true) l = true →
    ∃ N, ∀ M, N ≤ M → l.eval (List.replicate M 1) ≠ 0
  | .succ _, _ => ⟨0, fun _ _ => by simp [VLevel.eval]⟩
  | .max a b, h => by
    simp only [nzAt, Bool.or_eq_true] at h
    obtain h | h := h
    · obtain ⟨N, hN⟩ := exists_eval_ne_zero h
      exact ⟨N, fun M hM => (max_ne_zero _ _).2 (.inl (hN M hM))⟩
    · obtain ⟨N, hN⟩ := exists_eval_ne_zero h
      exact ⟨N, fun M hM => (max_ne_zero _ _).2 (.inr (hN M hM))⟩
  | .imax a b, h => by
    obtain ⟨N, hN⟩ := exists_eval_ne_zero (l := b) h
    exact ⟨N, fun M hM => (imax_ne_zero _ _).2 (hN M hM)⟩
  | .param i, _ => ⟨i + 1, fun M hM => by
    simp [VLevel.eval, getOr_replicate_lt hM]⟩

theorem equiv_zero_iff {l : VLevel} : l ≈ .zero ↔ nzAt (fun _ => true) l = false := by
  rw [VLevel.equiv_def]
  constructor
  · intro h
    cases hn : nzAt (fun _ => true) l with
    | false => rfl
    | true =>
      obtain ⟨N, hN⟩ := exists_eval_ne_zero hn
      exact absurd (h _) (hN N (Nat.le_refl _))
  · intro h ns
    refine Decidable.byContradiction fun hne => ?_
    have := nzAt_mono (q := fun _ => true) (by simp) l ((eval_ne_zero_iff ns l).1 hne)
    simp [h] at this

instance (l : VLevel) : Decidable l.IsNeverZero := decidable_of_iff _ isNeverZero_iff.symm

instance decEquivZero (l : VLevel) : Decidable (l ≈ .zero) := decidable_of_iff _ equiv_zero_iff.symm

instance decSkips' (n : Nat) : ∀ (e : VExpr) (k : Nat), Decidable (e.Skips' n k)
  | .bvar _, _ => inferInstanceAs (Decidable (_ → _))
  | .sort _, _ => isTrue trivial
  | .const _ _, _ => isTrue trivial
  | .app f a, k => @instDecidableAnd _ _ (decSkips' n f k) (decSkips' n a k)
  | .lam t b, k => @instDecidableAnd _ _ (decSkips' n t k) (decSkips' n b (k + 1))
  | .forallE t b, k => @instDecidableAnd _ _ (decSkips' n t k) (decSkips' n b (k + 1))
  | .proj _ _ e, k => decSkips' n e k

instance (e : VExpr) (n k : Nat) : Decidable (e.Skips n k) :=
  decidable_of_iff _ VExpr.skips_iff.symm

instance decForallSome {α : Type _} (o : Option α) (p : α → Prop) [DecidablePred p] :
    Decidable (∀ a, o = some a → p a) :=
  match o with
  | none => isTrue (by simp)
  | some a => decidable_of_iff (p a) (by simp)

instance (c : VConstructor) (k j : Nat) : Decidable (c.Unused k j) :=
  decidable_of_iff (∀ i, i < k + 1 → j < i → ∀ f, List.getOpt c.fields i = some f → f.type.Skips 1 (i - 1 - j))
    ⟨fun h i f hj hk hf => h i (Nat.lt_succ_of_le hk) hj f hf,
      fun h i hk hj f hf => h i f hj (Nat.le_of_lt_succ hk) hf⟩

instance (d : VInductDecl) (c : VConstructor) (ls : List VLevel) (k : Nat) :
    Decidable (d.ProjAllowed c ls k) := by
  unfold VInductDecl.ProjAllowed; infer_instance

end Incomplete
