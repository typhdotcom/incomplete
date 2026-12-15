module

public import Incomplete.Int.CheckerTransfer

/-!
# Mixed stacks of bounded provability checkers

Words run from the payload outward. In either ambient theory, uniform implication
between nonempty words is the product order on depth and innermost checker (i ≤ c).
The empty word is isolated. Letterless excluded middle and classical
consistency suffice to test this order. The positive implications are internal
proofs in bounded natEnv.
-/

@[expose] public section

namespace Incomplete.CheckerStack
open Lean4Lean Obj PR

local notation "E" => bounded natEnv
local notation "F" => bounded clEnv
local notation "N" => BProvable natEnv
local notation "C" => BProvable clEnv

/-- The constructive and classical bounded checkers. -/
inductive Kind where
  | i | c
  deriving DecidableEq, Repr

open Kind

noncomputable section

def Kind.code : Kind → PR
  | i => bchkT natT
  | c => bchkT clT

def box (b : Kind) (P : VExpr) : VExpr := ProvC b.code P

/-- Innermost first, so `stack [.c, .i] P` is `BProvN (BProv P)`. -/
def stack : List Kind → VExpr → VExpr
  | [], P => P
  | b :: w, P => stack w (box b P)

/-- Classical-to-constructive transfer at a single sentence. -/
def transfer (P : VExpr) : VExpr := imp (BProv P) (BProvN P)

private theorem boxTy (b : Kind) (P : VExpr) : (E).HasType [] (box b P) (.sort .zero) :=
  ProvTy (env := E) b.code P

private theorem stackTy (w : List Kind) {P : VExpr} (hP : (E).HasType [] P (.sort .zero)) :
    (E).HasType [] (stack w P) (.sort .zero) := by
  induction w generalizing P with
  | nil => exact hP
  | cons b w ih => exact ih (boxTy b P)

private theorem weaken {P : VExpr} (h : N P) : C P := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, Friedman.bdefeq_mono natEnv_le_clEnv he⟩

private theorem iter_map {P Q : VExpr} (n : Nat) (hQ : (E).HasType [] Q (.sort .zero))
    (h : N (imp P Q)) : N (imp (iterBProvN n P) (iterBProvN n Q)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact bprovN_imp_of_nat (iterBProvNTy n hQ) ih

private theorem iter_succ_right (n : Nat) (P : VExpr) :
    iterBProvN (n + 1) P = iterBProvN n (BProvN P) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg BProvN ih

/-- A single transfer proof normalizes every mixed word above that payload. -/
theorem normalize_of_transfer (w : List Kind) {P : VExpr} (hP : (E).HasType [] P (.sort .zero))
    (h : N (transfer P)) : N (iff (stack w P) (iterBProvN w.length P)) := by
  induction w generalizing P with
  | nil => exact SRec.iff_refl (env := E) hP
  | cons b w ih =>
    have step := ih (boxTy b P) (bprov_cl_imp_nat_provC b.code P)
    have f : N (imp (box b P) (BProvN P)) := by
      cases b with
      | i => exact Thm.introH (env := E) (boxTy i P) id
      | c => exact h
    have g : N (imp (BProvN P) (box b P)) := by
      cases b with
      | i => exact Thm.introH (env := E) (boxTy i P) id
      | c => exact bprovN_imp_bprov P
    have tb := iterBProvNTy w.length (boxTy b P)
    have ti := iterBProvNTy w.length (boxTy i P)
    have eqv := Thm.iffI (env := E) tb ti
      (iter_map w.length (boxTy i P) f) (iter_map w.length (boxTy b P) g)
    have both := SRec.iff_trans (env := E) (stackTy w (boxTy b P)) tb ti step eqv
    rw [stack, List.length_cons, iter_succ_right]
    exact both

/-- Transfer is also necessary for all mixed words to normalize on a fixed payload.
The singleton classical word already tests the converse. -/
theorem normalize_iff {P : VExpr} (hp : (E).HasType [] P (.sort .zero)) :
    (∀ w, N (iff (stack w P) (iterBProvN w.length P))) ↔ N (transfer P) :=
  ⟨fun h => Thm.iffE1 (env := E) (boxTy c P) (boxTy i P) (h [c]),
    fun h w => normalize_of_transfer w hp h⟩

/-- Above any checking code, only the number of outer boxes matters. -/
theorem normalize (w : List Kind) (T : PR) (P : VExpr) :
    N (iff (stack w (ProvC T P)) (iterBProvN w.length (ProvC T P))) :=
  normalize_of_transfer w (ProvTy (env := E) T P) (bprov_cl_imp_nat_provC T P)

/-- The mixed consistency ruler includes the innermost box as well. -/
theorem normalize_false (w : List Kind) :
    N (iff (stack w falseS) (iterBProvN w.length falseS)) :=
  normalize_of_transfer w (falseTy (env := E)) bprov_cl_imp_nat_false

theorem stack_intro (w : List Kind) {P : VExpr} (h : N P) : N (stack w P) := by
  induction w generalizing P with
  | nil => exact h
  | cons b w ih =>
    cases b with
    | i => exact ih (Thm.nec bchkNat_isChecker h)
    | c => exact ih (bprov_of_cl (weaken h))

theorem stack_reflect (w : List Kind) {P : VExpr} (h : C (stack w P)) : C P := by
  induction w generalizing P with
  | nil => exact h
  | cons b w ih =>
    have hb := ih (P := box b P) h
    cases b with
    | i => exact weaken (bprovN_cl_sound_ext hb)
    | c => exact bprov_cl_sound_ext hb

/-- External theoremhood of a nonempty stack reads only its innermost checker. -/
theorem provable_iff (w : List Kind) (b : Kind) (P : VExpr) :
    (N (stack (b :: w) P) ↔ BProvable (match b with | i => natEnv | c => clEnv) P) ∧
    (C (stack (b :: w) P) ↔ BProvable (match b with | i => natEnv | c => clEnv) P) := by
  cases b with
  | i =>
    have f : C (stack (i :: w) P) → N P := fun h =>
      bprovN_cl_sound_ext (stack_reflect w (P := BProvN P) h)
    have g : N P → N (stack (i :: w) P) := fun h => stack_intro w (Thm.nec bchkNat_isChecker h)
    exact ⟨⟨fun h => f (weaken h), g⟩, ⟨f, fun h => weaken (g h)⟩⟩
  | c =>
    have f := stack_reflect (c :: w) (P := P)
    have g : C P → N (stack (c :: w) P) := fun h => stack_intro w (bprov_of_cl h)
    exact ⟨⟨fun h => f (weaken h), g⟩, ⟨f, fun h => weaken (g h)⟩⟩

/-- The letterless excluded middle that separates the two innermost checkers. -/
def lemBot : VExpr := disj (BProvN falseS) (neg (BProvN falseS))

private theorem lemBotTy : (E).HasType [] lemBot (.sort .zero) :=
  disjTy (boxTy i falseS) (negTy (boxTy i falseS))

/-- Separation persists even with unrelated outer words of arbitrary depths. -/
theorem separate (u v : List Kind) :
    N (stack (c :: u) lemBot) ∧ ¬ C (stack (i :: v) lemBot) :=
  ⟨stack_intro u bhole_lem_boxBot.1,
    fun h => bhole_lem_boxBot.2 ((provable_iff v i lemBot).2.mp h)⟩

/-- The uniform implication test, computed on words alone. -/
def fits : List Kind → List Kind → Bool
  | [], [] => true
  | a :: u, b :: v => decide (u.length ≤ v.length) && (a == i || b == c)
  | _, _ => false

/-- Both theories are tested on the same closed propositions of bounded natEnv. -/
def Entails (env : VEnv) (u v : List Kind) : Prop :=
  ∀ P, (E).HasType [] P (.sort .zero) → BProvable env (imp (stack u P) (stack v P))

private theorem deepen (b : Kind) (P : VExpr) {m n : Nat} (h : m ≤ n) :
    N (imp (iterBProvN m (box b P)) (iterBProvN n (box b P))) := by
  induction h with
  | refl => exact Thm.introH (env := E) (iterBProvNTy m (boxTy b P)) id
  | @step n _ ih =>
    have hb : N (imp (box b P) (BProvN (box b P))) := by
      cases b with
      | i => exact prov_prov bchkNat_isChecker P
      | c => exact bprov_imp_bprovN_bprov P
    rw [iter_succ_right]
    exact imp_trans (env := E) (iterBProvNTy m (boxTy b P)) (iterBProvNTy n (boxTy i _))
      ih (iter_map n (boxTy i _) hb)

/-- Every successful comparison yields an internal constructive implication. -/
theorem entails_of_fits {u v : List Kind} (h : fits u v = true) : Entails natEnv u v := by
  intro P hp
  match u, v with
  | [], [] => exact Thm.introH (env := E) hp id
  | [], _ :: _ | _ :: _, [] => contradiction
  | a :: u, b :: v =>
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    have ab : N (imp (box a P) (box b P)) := by
      rcases h.2 with rfl | rfl
      · cases b with
        | i => exact Thm.introH (env := E) (boxTy i P) id
        | c => exact bprovN_imp_bprov P
      · cases a with
        | i => exact bprovN_imp_bprov P
        | c => exact Thm.introH (env := E) (boxTy c P) id
    have tu := stackTy u (boxTy a P)
    have tv := stackTy v (boxTy b P)
    have ta := iterBProvNTy u.length (boxTy a P)
    have tb := iterBProvNTy v.length (boxTy b P)
    have x := Thm.iffE1 (env := E) tu ta (normalize u a.code P)
    have y := Thm.iffE2 (env := E) tv tb (normalize v b.code P)
    have z := imp_trans (env := E) ta tb (iter_map u.length (boxTy b P) ab) (deepen b P h.1)
    exact imp_trans (env := E) tu tv (imp_trans (env := E) tu tb x z) y

/-! ### Two closed tests for necessity, even in the classical theory -/

private theorem levels {A B : Modal} (a : A.Letterless) (b : B.Letterless)
    (h : C (imp (A.breal fun _ => falseS) (B.breal fun _ => falseS))) (k : Nat) :
    Modal.lvl k A = true → Modal.lvl k B = true := by
  apply Modal.lvl_imp_eq_true.mp
  refine (bprovable_iff_lvl (A := .imp A B) ⟨a, b⟩ (fun _ => falseS)).mp ?_ k
  rw [Modal.breal, Modal.real_imp (env := E) (fun _ => falseTy (env := E))]
  exact h

private theorem real_ruler (n : Nat) :
    (Modal.boxBot n).breal (fun _ => falseS) = iterBProv n falseS := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg BProv ih

/-- Classical consistency separates the empty word from every positive word. -/
def con : VExpr := neg (BProv falseS)

private def boxes : Nat → Modal → Modal
  | 0, A => A
  | n + 1, A => .box (boxes n A)

private theorem boxes_real (n : Nat) (A : Modal) :
    (boxes n A).breal (fun _ => falseS) = stack (List.replicate n c) (A.breal fun _ => falseS) := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    have step (k : Nat) : boxes (k + 1) A = boxes k (.box A) := by
      induction k with
      | zero => rfl
      | succ k hk => exact congrArg Modal.box hk
    rw [step, ih, List.replicate_succ, stack]
    rfl

private theorem stack_map (w : List Kind) {P Q : VExpr} (hq : (E).HasType [] Q (.sort .zero))
    (h : N (imp P Q)) : N (imp (stack w P) (stack w Q)) := by
  induction w generalizing P Q with
  | nil => exact h
  | cons b w ih =>
    cases b with
    | i => exact ih (boxTy i Q) (bprovN_imp_of_nat hq h)
    | c => exact ih (boxTy c Q) (bprov_imp_of_nat hq h)

/-- For any mixed word w and proposition P, the classical ruler at depth |w|
implies w(P), which in turn implies the all-classical word on P. -/
theorem bounds (w : List Kind) {P : VExpr} (hp : (E).HasType [] P (.sort .zero)) :
    N (imp (iterBProv w.length falseS) (stack w P)) ∧
    N (imp (stack w P) (stack (List.replicate w.length c) P)) := by
  have tf := falseTy (env := E) (Γ := [])
  have ti := iterBProvNTy w.length tf
  have tc := iterBProvTy w.length tf
  have a := Thm.iffE1 (env := E) tc ti (bcon_iterated_lock w.length)
  have b := Thm.iffE2 (env := E) (stackTy w tf) ti (normalize_false w)
  constructor
  · exact imp_trans (env := E) tc (stackTy w hp)
      (imp_trans (env := E) tc (stackTy w tf) a b) (stack_map w hp (imp_efq hp))
  · exact entails_of_fits (by cases w <;> simp [fits, List.replicate_succ]) P hp

/-- At classical level n, consistency fails under n boxes. At every positive
level it holds unboxed. This detects depth and isolates the empty word. -/
theorem consistency_test {u v : List Kind} (h : C (imp (stack u con) (stack v con))) :
    u.length ≤ v.length ∧ (u = [] → v = []) := by
  let A := Modal.imp (.box .bot) .bot
  have a : A.Letterless := ⟨trivial, trivial⟩
  have ae : A.breal (fun _ => falseS) = con := rfl
  have tag (n : Nat) : (boxes n A).Letterless := by
    induction n with
    | zero => exact a
    | succ n ih => exact ih
  have miss (n : Nat) : Modal.lvl n (boxes n A) ≠ true := by
    induction n with
    | zero => decide
    | succ n ih => exact fun x => ih (Modal.lvl_box_eq_true.mp x n (Nat.lt_succ_self _))
  have t := negTy (boxTy c falseS)
  have tu := Friedman.bdefeq_mono natEnv_le_clEnv (stackTy u t)
  have tv := Friedman.bdefeq_mono natEnv_le_clEnv (stackTy (List.replicate v.length c) t)
  have hi := imp_trans (env := F) tu tv h (weaken (bounds v t).2)
  have reject {B : Modal} (hb : B.Letterless)
      (p : C (imp (B.breal fun _ => falseS) (stack u con))) : Modal.lvl v.length B ≠ true := by
    have tb := Modal.realTy (T := bchkT clT) (env := F) (fun _ => falseTy (env := F)) B
    exact fun x => miss _ (levels hb (tag v.length)
      (by rw [boxes_real, ae]; exact imp_trans (env := F) tb tv p hi) v.length x)
  constructor
  · have d := reject (Modal.boxBot_letterless u.length)
      (by rw [real_ruler]; exact weaken (bounds u t).1)
    simpa [Modal.lvl_boxBot] using d
  · intro hu
    have d := reject a (by rw [ae, hu, stack]; exact weaken (Thm.introH (env := E) t id))
    cases v with
    | nil => rfl
    | cons b w =>
      apply False.elim (d _)
      exact Modal.lvl_imp_eq_true.mpr fun x => Modal.lvl_box_eq_true.mp x 0 (Nat.zero_lt_succ _)

/-- Just two classical instances suffice for the uniform constructive theorem. -/
theorem fits_of_tests {u v : List Kind} (depth : C (imp (stack u con) (stack v con)))
    (inner : C (imp (stack u lemBot) (stack v lemBot))) : fits u v = true := by
  obtain ⟨d, e⟩ := consistency_test depth
  match u, v with
  | [], v => rw [e rfl]; rfl
  | a :: u, [] => simp at d
  | a :: u, b :: v =>
    simp only [List.length_cons, Nat.succ_le_succ_iff] at d
    cases a <;> cases b <;> simp [fits, d]
    exact (separate u v).2 (Thm.mp (env := F) inner (weaken (separate u v).1))

theorem entails_iff (u v : List Kind) : Entails natEnv u v ↔ fits u v = true :=
  ⟨fun h => fits_of_tests (weaken (h con (negTy (boxTy c falseS)))) (weaken (h lemBot lemBotTy)),
    entails_of_fits⟩

theorem classical_entails_iff (u v : List Kind) : Entails clEnv u v ↔ fits u v = true :=
  ⟨fun h => fits_of_tests (h con (negTy (boxTy c falseS))) (h lemBot lemBotTy),
    fun h P hp => weaken (entails_of_fits h P hp)⟩

/-- A finite basis for uniform implication in either theory. -/
theorem two_tests (u v : List Kind) :
    Entails natEnv u v ↔ C (imp (stack u con) (stack v con)) ∧
      C (imp (stack u lemBot) (stack v lemBot)) :=
  ⟨fun h => ⟨weaken (h con (negTy (boxTy c falseS))), weaken (h lemBot lemBotTy)⟩,
    fun ⟨d, b⟩ => entails_of_fits (fits_of_tests d b)⟩

/-- Uniform equivalence is exactly equality of depth and innermost checker.
The two outer words may differ at every position. -/
theorem equivalent_iff (u v : List Kind) :
    (∀ P, (E).HasType [] P (.sort .zero) → N (iff (stack u P) (stack v P))) ↔
      u.length = v.length ∧ u.head? = v.head? := by
  have test : (fits u v = true ∧ fits v u = true) ↔
      u.length = v.length ∧ u.head? = v.head? := by
    match u, v with
    | [], [] | [], _ :: _ | _ :: _, [] => simp [fits]
    | a :: u, b :: v =>
      cases a <;> cases b <;> simp [fits] <;> omega
  rw [← test, ← entails_iff, ← entails_iff]
  exact ⟨fun h => ⟨fun P t => Thm.iffE1 (env := E) (stackTy u t) (stackTy v t) (h P t),
      fun P t => Thm.iffE2 (env := E) (stackTy u t) (stackTy v t) (h P t)⟩,
    fun ⟨f, g⟩ P t => Thm.iffI (env := E) (stackTy u t) (stackTy v t) (f P t) (g P t)⟩

/-! ### Transfer -/

/-- The second transfer is a constructive theorem for every quoted payload. -/
theorem transfer_twice (P : VExpr) : N (transfer (transfer P)) :=
  bprov_cl_imp_nat_checker_imp (bchkT clT) (bchkT natT) P P

/-- Any word above a transfer reduces to the all-constructive word. -/
theorem normalize_transfer (w : List Kind) (P : VExpr) :
    N (iff (stack w (transfer P)) (iterBProvN w.length (transfer P))) :=
  normalize_of_transfer w (impTy (boxTy c P) (boxTy i P)) (transfer_twice P)

private theorem outer (w : List Kind) (b : Kind) (P : VExpr) :
    ∃ k R, stack (b :: w) P = ProvC k R := by
  induction w generalizing b P with
  | nil => exact ⟨b.code, P, rfl⟩
  | cons a w ih => exact ih a (box b P)

/-- The implication itself transfers pointwise between nonempty stacks, even
on unrelated payloads. The implication need not be a theorem of either theory. -/
theorem transfer_imp (a b : Kind) (u v : List Kind) (P Q : VExpr) :
    N (transfer (imp (stack (a :: u) P) (stack (b :: v) Q))) := by
  obtain ⟨S, X, hx⟩ := outer u a P
  obtain ⟨T, Y, hy⟩ := outer v b Q
  rw [hx, hy]
  exact bprov_cl_imp_nat_checker_imp S T X Y

theorem imp_conservative (a b : Kind) (u v : List Kind) (P Q : VExpr) :
    C (imp (stack (a :: u) P) (stack (b :: v) Q)) ↔
    N (imp (stack (a :: u) P) (stack (b :: v) Q)) :=
  ⟨fun h => bprovN_sound_ext (Thm.mp (env := E) (transfer_imp a b u v P Q) (bprov_of_cl h)),
    weaken⟩

/-- Consistency measures just the depth order, with the empty word isolated.
Löb gives C(con) → C(⊥). Conservation for checker implications then lets
the constructive theory transfer the innermost box on con. -/
theorem consistency_iff (u v : List Kind) :
    N (imp (stack u con) (stack v con)) ↔ u.length ≤ v.length ∧ (u = [] → v = []) := by
  refine ⟨fun h => consistency_test (weaken h), ?_⟩
  rintro ⟨d, e⟩
  have t := negTy (boxTy c falseS)
  match u, v with
  | [], v => rw [e rfl]; exact Thm.introH (env := E) t id
  | _ :: _, [] => simp at d
  | a :: u, b :: v =>
    have step : N (imp (box a con) (BProvN con)) := by
      cases a with
      | i => exact Thm.introH (env := E) (boxTy i con) id
      | c =>
        apply (imp_conservative c i [] [] con con).mp
        have loeb : C (imp (BProv con) (BProv falseS)) :=
          loeb_int bchk_isChecker (closedN_of_ty (falseTy (env := F)))
        have bot := bprovN_imp_of_nat t (imp_efq t)
        have up := imp_trans (env := E) (boxTy c falseS) (boxTy i con) bprov_cl_imp_nat_false bot
        exact imp_trans (env := F) (ProvTy (bchkT clT) con) (ProvTy (bchkT natT) con) loeb (weaken up)
    have ok : fits (i :: u) (b :: v) = true := by simpa [fits] using d
    exact imp_trans (env := E) (stackTy u (boxTy a con)) (stackTy v (boxTy b con))
      (stack_map u (boxTy i con) step) (entails_of_fits ok con t)

/-- Neither instance in `two_tests` suffices alone, even if its proof
is constructive and only classical uniform implication is requested. -/
theorem tests_irredundant :
    (N (imp (stack [c] con) (stack [i] con)) ∧ ¬ Entails clEnv [c] [i]) ∧
    (N (imp (stack [c, c] lemBot) (stack [c] lemBot)) ∧ ¬ Entails clEnv [c, c] [c]) := by
  refine ⟨⟨(consistency_iff _ _).mpr (by simp), by rw [classical_entails_iff]; decide⟩,
    ⟨?_, by rw [classical_entails_iff]; decide⟩⟩
  exact (imp_k1 (env := E) (boxTy c lemBot) (boxTy c (BProv lemBot))).mp bhole_lem_boxBot.1

/-- At a classical theorem, transfer is equivalent to constructive provability. -/
theorem transfer_of_classical {P : VExpr} (h : C P) : N (iff (transfer P) (BProvN P)) := by
  have tc := boxTy c P
  have ti : (E).HasType [] (BProvN P) (.sort .zero) := boxTy i P
  have tt : (E).HasType [] (transfer P) (.sort .zero) := impTy tc ti
  refine Thm.iffI (env := E) tt ti ?_ (imp_k1 ti tc)
  refine Thm.introH tt fun f => ?_
  rw [(closedN_of_ty tt).lift_eq] at f
  rw [(closedN_of_ty ti).lift_eq]
  exact f.mp (Thm.weak0 (env := E) (bprov_of_cl h))

/-- At letterless excluded middle the first transfer is the second consistency
rung. The reverse implication uses disjunction introduction under a box. -/
theorem transfer_lemBot : N (iff (transfer lemBot) (BProvN (BProvN falseS))) := by
  have tp : (E).HasType [] (BProvN falseS) (.sort .zero) := boxTy i falseS
  have tn := negTy tp
  have t2 := boxTy i (BProvN falseS)
  have pin : N (imp (BProvN falseS) lemBot) := by
    refine Thm.introH (env := E) tp fun x => ?_
    exact (Thm.disjI1 (env := E) (weakTy tp) (weakTy tn) x).cast
      (by simp only [VExpr.lift, lemBot, BProvN, obj_simp])
  have ti := boxTy i lemBot
  exact SRec.iff_trans (env := E) (impTy (boxTy c lemBot) ti) ti t2
    (transfer_of_classical (bprov_cl_sound_ext (weaken bhole_lem_boxBot.1)))
    (Thm.iffI (env := E) ti t2 blem_imp_box2Bot (bprovN_imp_of_nat lemBotTy pin))

/-- One transfer can fail even classically. Two always suffice. -/
theorem transfer_sharp :
    (¬ C (transfer lemBot)) ∧ ∀ P, N (transfer (transfer P)) :=
  ⟨fun h => (separate [] []).2 (Thm.mp (env := F) h (weaken bhole_lem_boxBot.1)), transfer_twice⟩

end
end Incomplete.CheckerStack
