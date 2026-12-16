import Incomplete.Obj.Second
import Incomplete.BProvLogic
import Incomplete.Chaitin
import Incomplete.Int.ElimDNE
import Incomplete.Int.CheckerStack

open Incomplete Incomplete.Obj Lean4Lean

theorem Headline.second_incompleteness (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env)
    (hC : Consistent env) :
    ∃ T, TablesFor env T ∧ env.HasType 0 [] (Con T) (.sort .zero) ∧
      (¬(conM T).Halts 0 ↔ Consistent env) ∧ ¬Provable env (Con T) :=
  Incomplete.second_incompleteness env hwf hext hC

theorem Headline.solovay_gl (A : Modal) :
    Modal.GL A ↔ ∀ σ : Nat → VExpr, (∀ n, BDefEq clEnv [] (σ n) (σ n) (.sort .zero)) →
      BProvable clEnv (A.realC (bchkT clT) σ) :=
  GL_iff_bprovable

theorem Headline.complexity :
    ∃ c, ∀ L, c ≤ L → ∃ N, ∀ n, N ≤ n →
      L < K n ∧ ¬BProvable clEnv (notHalts cplxM (PR.pair L n)) ∧
      ¬BProvable clEnv (halts cplxM (PR.pair L n)) :=
  chaitin_cofinite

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
  have hreal (T : PR) (σ : Nat → VExpr) (A : IModal) :
      IModal.rec (motive := fun _ => VExpr) (fun n => σ n) falseS
        (fun _ _ rA rB => conj rA rB)
        (fun _ _ rA rB => disj rA rB)
        (fun _ _ rA rB => imp rA rB)
        (fun _ rA => ProvC T rA) A = A.realC T σ := by
    induction A with
    | var n => rfl
    | bot => rfl
    | and A B ihA ihB => simp [IModal.realC, ihA, ihB]
    | or A B ihA ihB => simp [IModal.realC, ihA, ihB]
    | imp A B ihA ihB => simp [IModal.realC, ihA, ihB]
    | box A ihA => simp [IModal.realC, ihA]
  dsimp only
  simp only [hreal]
  exact Incomplete.own_checker_incomparability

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
