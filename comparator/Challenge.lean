import Incomplete.ClEnv
import Incomplete.Obj.BChecker
import Incomplete.Modal.Int
import Incomplete.UnivPR

open Incomplete Incomplete.Obj Lean4Lean

/-- Every consistent, well-formed extension of `natEnv` admits checking tables `T`
whose consistency sentence `Con T` holds iff the theory is consistent and is unprovable. -/
theorem Headline.second_incompleteness (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env)
    (hC : Consistent env) :
    ∃ T, TablesFor env T ∧ env.HasType 0 [] (Con T) (.sort .zero) ∧
      (¬(conM T).Halts 0 ↔ Consistent env) ∧ ¬Provable env (Con T) := by
  sorry

/-- Solovay's arithmetical completeness for GL: a modal formula is a theorem of GL
iff the bounded classical fragment `clEnv` proves every realization of it. -/
theorem Headline.solovay_gl (A : Modal) :
    Modal.GL A ↔ ∀ σ : Nat → VExpr, (∀ n, BDefEq clEnv [] (σ n) (σ n) (.sort .zero)) →
      BProvable clEnv (A.realC (bchkT clT) σ) := by
  sorry

/-- Beyond a fixed threshold, each Kolmogorov complexity bound holds but is
undecidable in `clEnv` for all sufficiently large numbers. -/
theorem Headline.complexity :
    ∃ c, ∀ L, c ≤ L → ∃ N, ∀ n, N ≤ n →
      L < K n ∧ ¬BProvable clEnv (notHalts cplxM (PR.pair L n)) ∧
      ¬BProvable clEnv (halts cplxM (PR.pair L n)) := by
  sorry

/-- Own-checker incomparability (`PL_nat ∥ PL_cl`): neither the constructive nor the
classical bounded provability logic contains the other. -/
theorem Headline.own_checker_incomparability :
    let real : PR → (Nat → VExpr) → IModal → VExpr := fun T σ =>
      IModal.rec (fun n => σ n) falseS
        (fun _ _ rA rB => conj rA rB)
        (fun _ _ rA rB => disj rA rB)
        (fun _ _ rA rB => imp rA rB)
        (fun _ rA => ProvC T rA)
    let validNat (A : IModal) : Prop :=
      ∀ σ : Nat → VExpr, (∀ n, BDefEq natEnv [] (σ n) (σ n) (.sort .zero)) →
        BProvable natEnv (real (bchkT natT) σ A)
    let validCl (A : IModal) : Prop :=
      ∀ σ : Nat → VExpr, (∀ n, BDefEq clEnv [] (σ n) (σ n) (.sort .zero)) →
        BProvable clEnv (real (bchkT clT) σ A)
    (∃ A : IModal, validNat A ∧ ¬validCl A) ∧
    (∃ A : IModal, validCl A ∧ ¬validNat A) := by
  sorry

/-- In either theory, a uniform implication between nonempty checker stacks
is determined by depth and the innermost checker applied to the sentence.
False denotes the constructive checker and true the classical one. -/
theorem Headline.stack_order (a b : Bool) (u v : List Bool) :
    let wrap := fun P c => ProvC (bchkT (if c then clT else natT)) P
    let test := fun env => ∀ P, BDefEq natEnv [] P P (.sort .zero) →
      BProvable env (imp ((a :: u).foldl wrap P) ((b :: v).foldl wrap P))
    let order := u.length ≤ v.length ∧ (a = true → b = true)
    (test natEnv ↔ order) ∧ (test clEnv ↔ order) := by
  sorry
