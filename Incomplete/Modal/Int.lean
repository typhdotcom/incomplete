import Incomplete.Modal.Basic

/-!
# Intuitionistic and bimodal provability logics

`IModal` is the full intuitionistic modal language (`var`, `⊥`, `∧`, `∨`, `→`, `□`), where
conjunction and disjunction are primitive rather than classically abbreviated. `IModal.iGL` is
intuitionistic Gödel–Löb logic: full intuitionistic propositional logic plus K, Löb, modus ponens,
and necessitation. Transitivity (`4`: `□A → □□A`) is derived internally (`iGL.four`).

`HMA` is a Heyting modal algebra validating K and Löb, proved sound for `iGL` (`HMA.sound`).
Three finite algebras separate `iGL` from both classical `GL` and constructive provability in
`natEnv`:

- `chain3` (`Fin 3`): `¬iGL (¬¬□⊥ → □⊥)` (letterless Markov fails in `iGL`);
- `chain4` (`Fin 4`): `¬iGL (□¬¬□⊥ → □□⊥)` (letterless formalized Markov's rule fails in `iGL`,
  whereas it holds in `natEnv` via Friedman's A-translation);
- `leivantHMA` (`Fin 4 → Bool`, a 4-world transitive irreflexive Kripke frame):
  `¬iGL (□(p ∨ q) → □(□p ∨ □q))` (Leivant's principle fails in `iGL` and in classical `GL`).

`BiModal` extends `IModal` with two provability modalities `boxI` (`□ᵢ`, constructive provability
in `natEnv`) and `boxC` (`□_c`, classical provability in `clEnv`).
-/

namespace Incomplete

/-- Full intuitionistic modal formulas: variables, `⊥`, `∧`, `∨`, `→`, and `□`. -/
inductive IModal where
  | var (n : Nat)
  | bot
  | and (A B : IModal)
  | or (A B : IModal)
  | imp (A B : IModal)
  | box (A : IModal)
  deriving DecidableEq

/-- Embed the `{var, ⊥, →, □}` syntax `Modal` into `IModal`. -/
def Modal.toIModal : Modal → IModal
  | .var n => .var n
  | .bot => .bot
  | .imp A B => .imp A.toIModal B.toIModal
  | .box A => .box A.toIModal

namespace IModal

/-- `¬A`. -/
def neg (A : IModal) : IModal := imp A bot
/-- `⊤`. -/
def top : IModal := neg bot
/-- `A ↔ B`. -/
def iff (A B : IModal) : IModal := and (imp A B) (imp B A)

/-- `□ⁿ⊥`. -/
def boxBot : Nat → IModal
  | 0 => bot
  | n + 1 => box (boxBot n)

/-- A formula without propositional variables. -/
def Letterless : IModal → Prop
  | var _ => False
  | bot => True
  | and A B | or A B | imp A B => Letterless A ∧ Letterless B
  | box A => Letterless A

/-- Derivability in full intuitionistic Gödel–Löb logic `iGL`. -/
inductive iGL : IModal → Prop
  | k1 (A B : IModal) : iGL (imp A (imp B A))
  | s (A B C : IModal) : iGL (imp (imp A (imp B C)) (imp (imp A B) (imp A C)))
  | efq (A : IModal) : iGL (imp bot A)
  | andI (A B : IModal) : iGL (imp A (imp B (and A B)))
  | andE1 (A B : IModal) : iGL (imp (and A B) A)
  | andE2 (A B : IModal) : iGL (imp (and A B) B)
  | orI1 (A B : IModal) : iGL (imp A (or A B))
  | orI2 (A B : IModal) : iGL (imp B (or A B))
  | orE (A B C : IModal) : iGL (imp (imp A C) (imp (imp B C) (imp (or A B) C)))
  | k (A B : IModal) : iGL (imp (box (imp A B)) (imp (box A) (box B)))
  | loeb (A : IModal) : iGL (imp (box (imp (box A) A)) (box A))
  | mp {A B : IModal} : iGL (imp A B) → iGL A → iGL B
  | nec {A : IModal} : iGL A → iGL (box A)

/-- Every theorem of `Modal.iGL` embeds into `IModal.iGL`. -/
theorem of_modal {A : Modal} (h : Modal.iGL A) : iGL A.toIModal := by
  induction h with
  | k1 A B => exact .k1 _ _
  | s A B C => exact .s _ _ _
  | efq A => exact .efq _
  | dne _ h => exact absurd h (by decide)
  | k A B => exact .k _ _
  | loeb A => exact .loeb _
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec _ ih => exact .nec ih

/-! ### Hilbert combinators and transitivity (`4`) in `iGL` -/

namespace iGL

theorem id (A : IModal) : iGL (imp A A) :=
  mp (mp (s A (imp A A) A) (k1 A (imp A A))) (k1 A A)

theorem b (A B C : IModal) : iGL (imp (imp B C) (imp (imp A B) (imp A C))) :=
  mp (mp (s (imp B C) (imp A (imp B C)) (imp (imp A B) (imp A C)))
    (mp (k1 (imp (imp A (imp B C)) (imp (imp A B) (imp A C))) (imp B C)) (s A B C)))
    (k1 (imp B C) A)

theorem trans {A B C : IModal} (h1 : iGL (imp A B)) (h2 : iGL (imp B C)) : iGL (imp A C) :=
  mp (mp (b A B C) h2) h1

theorem c (A B C : IModal) : iGL (imp (imp A (imp B C)) (imp B (imp A C))) :=
  trans (s A B C)
    (mp (mp (s (imp (imp A B) (imp A C)) (imp B (imp A B)) (imp B (imp A C)))
      (b B (imp A B) (imp A C)))
      (mp (k1 (imp B (imp A B)) (imp (imp A B) (imp A C))) (k1 B A)))

theorem boxImp {A B : IModal} (h : iGL (imp A B)) : iGL (imp (box A) (box B)) :=
  mp (k A B) (nec h)

/-- **Transitivity (`4`)** is derivable in full `iGL` from K, Löb, necessitation, and `∧`. -/
theorem four (A : IModal) : iGL (imp (box A) (box (box A))) := by
  let B := and A (box A)
  have h1 : iGL (imp (box B) (box A)) := boxImp (andE1 A (box A))
  have h1' : iGL (imp (imp (box A) B) (imp (box B) B)) :=
    mp (mp (c (imp (box A) B) (imp (box B) (box A)) (imp (box B) B)) (b (box B) (box A) B)) h1
  have h2 : iGL (imp A (imp (box B) B)) := trans (andI A (box A)) h1'
  have h3 : iGL (imp (box A) (box (imp (box B) B))) := boxImp h2
  have h4 : iGL (imp (box A) (box B)) := trans h3 (loeb B)
  exact trans h4 (boxImp (andE2 A (box A)))

end iGL

/-! ### Heyting modal algebras and countermodels -/

/-- A Heyting modal algebra validating K and Löb. -/
structure HMA (α : Type) where
  top : α
  bot : α
  inf : α → α → α
  sup : α → α → α
  himp : α → α → α
  hbox : α → α
  k1 : ∀ a b, himp a (himp b a) = top
  s : ∀ a b c, himp (himp a (himp b c)) (himp (himp a b) (himp a c)) = top
  efq : ∀ a, himp bot a = top
  andI : ∀ a b, himp a (himp b (inf a b)) = top
  andE1 : ∀ a b, himp (inf a b) a = top
  andE2 : ∀ a b, himp (inf a b) b = top
  orI1 : ∀ a b, himp a (sup a b) = top
  orI2 : ∀ a b, himp b (sup a b) = top
  orE : ∀ a b c, himp (himp a c) (himp (himp b c) (himp (sup a b) c)) = top
  k : ∀ a b, himp (hbox (himp a b)) (himp (hbox a) (hbox b)) = top
  loeb : ∀ a, himp (hbox (himp (hbox a) a)) (hbox a) = top
  mp : ∀ a b, himp a b = top → a = top → b = top
  nec : hbox top = top

/-- Evaluate an `IModal` formula in a Heyting modal algebra under valuation `v`. -/
def HMA.eval {α : Type} (M : HMA α) (v : Nat → α) : IModal → α
  | .var n => v n
  | .bot => M.bot
  | .and A B => M.inf (M.eval v A) (M.eval v B)
  | .or A B => M.sup (M.eval v A) (M.eval v B)
  | .imp A B => M.himp (M.eval v A) (M.eval v B)
  | .box A => M.hbox (M.eval v A)

/-- Soundness of `iGL` for Heyting modal algebras. -/
theorem HMA.sound {α : Type} (M : HMA α) (v : Nat → α) {A : IModal} (h : iGL A) :
    M.eval v A = M.top := by
  induction h with
  | k1 A B => exact M.k1 _ _
  | s A B C => exact M.s _ _ _
  | efq A => exact M.efq _
  | andI A B => exact M.andI _ _
  | andE1 A B => exact M.andE1 _ _
  | andE2 A B => exact M.andE2 _ _
  | orI1 A B => exact M.orI1 _ _
  | orI2 A B => exact M.orI2 _ _
  | orE A B C => exact M.orE _ _ _
  | k A B => exact M.k _ _
  | loeb A => exact M.loeb _
  | mp _ _ ih1 ih2 => exact M.mp _ _ ih1 ih2
  | nec _ ih => show M.hbox _ = M.top; rw [ih]; exact M.nec

/-- The three-element chain `0 < 1 < 2` with `□a = min (a + 1) 2`. -/
def chain3 : HMA (Fin 3) where
  top := 2
  bot := 0
  inf a b := if a ≤ b then a else b
  sup a b := if a ≤ b then b else a
  himp a b := if a ≤ b then 2 else b
  hbox a := if a = 0 then 1 else 2
  k1 := by decide
  s := by decide
  efq := by decide
  andI := by decide
  andE1 := by decide
  andE2 := by decide
  orI1 := by decide
  orI2 := by decide
  orE := by decide
  k := by decide
  loeb := by decide
  mp := by decide
  nec := rfl

/-- The four-element chain `0 < 1 < 2 < 3` with `□a = min (a + 1) 3`. -/
def chain4 : HMA (Fin 4) where
  top := 3
  bot := 0
  inf a b := if a ≤ b then a else b
  sup a b := if a ≤ b then b else a
  himp a b := if a ≤ b then 3 else b
  hbox a := match a with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | _ => 3
  k1 := by decide
  s := by decide
  efq := by decide
  andI := by decide
  andE1 := by decide
  andE2 := by decide
  orI1 := by decide
  orI2 := by decide
  orE := by decide
  k := by decide
  loeb := by decide
  mp := by decide
  nec := rfl

/-- `¬¬□⊥ → □⊥` is not provable in `iGL` (refuted by `chain3`). -/
theorem not_iGL_dne_boxBot : ¬iGL (imp (neg (neg (box bot))) (box bot)) :=
  fun h => absurd (chain3.sound (fun _ => 0) h) (by decide)

/-- **Formalized Markov's rule** `□¬¬□⊥ → □□⊥` is not provable in `iGL` (refuted by `chain4`). -/
theorem not_iGL_markov_boxBot : ¬iGL (imp (box (neg (neg (box bot)))) (box (box bot))) :=
  fun h => absurd (chain4.sound (fun _ => 0) h) (by decide)

/-! ### Finite Kripke frame algebra refuting Leivant's principle in `iGL` -/

/-- A 4-world transitive irreflexive classical Kripke frame (`0 → 1 → {2, 3}`, `0 → {2, 3}`),
encoded as its 16-element Boolean modal algebra `BitVec` (`Fin 16`, bit `i` = truth at world `i`). -/
private def k4Box (x : Fin 16) : Fin 16 :=
  let b1 := (x.val / 2) % 2 == 1
  let b2 := (x.val / 4) % 2 == 1
  let b3 := (x.val / 8) % 2 == 1
  let w0 := if b1 && b2 && b3 then 1 else 0
  let w1 := if b2 && b3 then 2 else 0
  ⟨(w0 + w1 + 4 + 8) % 16, Nat.mod_lt _ (by decide)⟩

private def k4Inf (a b : Fin 16) : Fin 16 := ⟨(a.val &&& b.val) % 16, Nat.mod_lt _ (by decide)⟩

private def k4Sup (a b : Fin 16) : Fin 16 := ⟨(a.val ||| b.val) % 16, Nat.mod_lt _ (by decide)⟩

private def k4Himp (a b : Fin 16) : Fin 16 := ⟨((15 - a.val) ||| b.val) % 16, Nat.mod_lt _ (by decide)⟩

/-- The 16-element Boolean modal algebra of the 4-world frame `0 → 1 → {2, 3}`, `0 → {2, 3}`. -/
def leivantHMA : HMA (Fin 16) where
  top := 15
  bot := 0
  inf := k4Inf
  sup := k4Sup
  himp := k4Himp
  hbox := k4Box
  k1 := by decide
  s := by decide
  efq := by decide
  andI := by decide
  andE1 := by decide
  andE2 := by decide
  orI1 := by decide
  orI2 := by decide
  orE := by decide
  k := by decide
  loeb := by decide
  mp := by decide
  nec := rfl

/-- **Leivant's principle** `□(p ∨ q) → □(□p ∨ □q)` is not provable in `iGL` (and fails in
classical `GL`): at `p = {1, 2}` (bits 2+4=6) and `q = {3}` (bit 8), every successor of `0`
satisfies `p ∨ q`, while `1` sees `3` (where `¬p`) and `2` (where `¬q`). -/
theorem not_iGL_leivant : ¬iGL (imp (box (or (var 0) (var 1))) (box (or (box (var 0)) (box (var 1))))) :=
  fun h => absurd (leivantHMA.sound (fun | 0 => 6 | 1 => 8 | _ => 0) h) (by decide)

end IModal

/-- Bimodal intuitionistic-classical provability formulas, with `boxI` for constructive
provability (`natEnv`) and `boxC` for classical provability (`clEnv`). -/
inductive BiModal where
  | var (n : Nat)
  | bot
  | and (A B : BiModal)
  | or (A B : BiModal)
  | imp (A B : BiModal)
  | boxI (A : BiModal)
  | boxC (A : BiModal)
  deriving DecidableEq

namespace BiModal

def neg (A : BiModal) : BiModal := imp A bot
def top : BiModal := neg bot
def iff (A B : BiModal) : BiModal := and (imp A B) (imp B A)

def Letterless : BiModal → Prop
  | var _ => False
  | bot => True
  | and A B | or A B | imp A B => Letterless A ∧ Letterless B
  | boxI A | boxC A => Letterless A

/-- Embed `IModal` into `BiModal` using `boxI`. -/
def ofIModal : IModal → BiModal
  | .var n => .var n
  | .bot => .bot
  | .and A B => .and (ofIModal A) (ofIModal B)
  | .or A B => .or (ofIModal A) (ofIModal B)
  | .imp A B => .imp (ofIModal A) (ofIModal B)
  | .box A => .boxI (ofIModal A)

/-- Embed `Modal` into `BiModal` using `boxC`. -/
def ofModalC : Modal → BiModal
  | .var n => .var n
  | .bot => .bot
  | .imp A B => .imp (ofModalC A) (ofModalC B)
  | .box A => .boxC (ofModalC A)

end BiModal

end Incomplete
