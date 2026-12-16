import Incomplete.ClEnv
import Incomplete.Obj.BChecker
import Incomplete.Modal.Letterless
import Incomplete.UnivPR

open Incomplete Incomplete.Obj Lean4Lean

/-- The bounded constructive theory can consistently assume that its checker
accepts a proof of falsehood while ruling out each numeral as a witness. -/
theorem Headline.omega :
    let checker := bchkT natT
    let claim := ProvC checker falseS
    let proves := Thm (bounded natEnv) [claim]
    ¬proves falseS ∧ proves claim ∧
    ∀ k : Nat, proves (neg (prf checker (numT (encExpr falseS)) (lit k) =ₒ zero)) := by
  sorry

/-- In either theory, a uniform implication between nonempty stacks
is determined by depth and the first checker applied to the sentence.
False denotes the constructive checker and true the classical one. -/
theorem Headline.stack_order (a b : Bool) (u v : List Bool) :
    let wrap := fun P c => ProvC (bchkT (if c then clT else natT)) P
    let test := fun env => ∀ P, BDefEq natEnv [] P P (.sort .zero) →
      BProvable env (imp ((a :: u).foldl wrap P) ((b :: v).foldl wrap P))
    let order := u.length ≤ v.length ∧ (a = true → b = true)
    (test natEnv ↔ order) ∧ (test clEnv ↔ order) := by
  sorry

/-- The bounded classical theory decides provability for letterless
modal formulas by evaluating the levels up to their box depth. -/
theorem Headline.finite_test (A : Modal) (h : A.Letterless) (σ : Nat → VExpr) :
    BProvable clEnv (A.realC (bchkT clT) σ) ↔
      (List.range (A.bd + 1)).all (fun n => Modal.lvl n A) = true := by
  sorry

/-- Beyond a fixed threshold, each complexity bound holds but is
undecidable for all sufficiently large numbers. -/
theorem Headline.complexity :
    ∃ c, ∀ L, c ≤ L → ∃ N, ∀ n, N ≤ n →
      L < K n ∧ ¬BProvable clEnv (notHalts cplxM (PR.pair L n)) ∧
      ¬BProvable clEnv (halts cplxM (PR.pair L n)) := by
  sorry
