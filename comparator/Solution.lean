import Incomplete.Int.Omega
import Incomplete.Int.CheckerStack
import Incomplete.Chaitin

open Incomplete Incomplete.Obj Lean4Lean

theorem Headline.omega :
    let checker := bchkT natT
    let claim := ProvC checker falseS
    let proves := Thm (bounded natEnv) [claim]
    ¬proves falseS ∧ proves claim ∧
    ∀ k : Nat, proves (neg (prf checker (numT (encExpr falseS)) (lit k) =ₒ zero)) :=
  bomega_inconsistent

theorem Headline.stack_order (a b : Bool) (u v : List Bool) :
    let wrap := fun P c => ProvC (bchkT (if c then clT else natT)) P
    let test := fun env => ∀ P, BDefEq natEnv [] P P (.sort .zero) →
      BProvable env (imp ((a :: u).foldl wrap P) ((b :: v).foldl wrap P))
    let order := u.length ≤ v.length ∧ (a = true → b = true)
    (test natEnv ↔ order) ∧ (test clEnv ↔ order) := by
  let kind := fun c : Bool => if c then CheckerStack.Kind.c else CheckerStack.Kind.i
  have bridge (w : List Bool) (P : VExpr) :
      w.foldl (fun Q c => ProvC (bchkT (if c then clT else natT)) Q) P =
      CheckerStack.stack (w.map kind) P := by
    induction w generalizing P with
    | nil => rfl
    | cons c w ih =>
      cases c <;> exact ih _
  dsimp only
  simp only [bridge]
  refine ⟨(CheckerStack.entails_iff _ _).trans ?_,
    (CheckerStack.classical_entails_iff _ _).trans ?_⟩ <;>
    cases a <;> cases b <;> simp [CheckerStack.fits, kind]

theorem Headline.finite_test (A : Modal) (h : A.Letterless) (σ : Nat → VExpr) :
    BProvable clEnv (A.realC (bchkT clT) σ) ↔
      (List.range (A.bd + 1)).all (fun n => Modal.lvl n A) = true :=
  bprovable_iff_dec h σ

theorem Headline.complexity :
    ∃ c, ∀ L, c ≤ L → ∃ N, ∀ n, N ≤ n →
      L < K n ∧ ¬BProvable clEnv (notHalts cplxM (PR.pair L n)) ∧
      ¬BProvable clEnv (halts cplxM (PR.pair L n)) :=
  chaitin_cofinite
