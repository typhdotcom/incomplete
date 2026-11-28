import Incomplete.Modal.FixedPoint
import Incomplete.Obj.GL

/-!
# Fixed points, arithmetically

In a well-formed extension of `natEnv` that proves `dneS`, a closed proposition `S` that the
theory proves equivalent to `A` realized with `p` as `S` is provably equivalent to the realization
of any fixed point of `A` (`fixedPoint_arith`): how `S` was built does not matter. That
realization is itself such an `S` (`fixedPoint_arith_exists`). So every
sentence equivalent to its own unprovability is equivalent to consistency (`godel_iff_con`).
-/

namespace Incomplete
open Lean4Lean Obj

theorem Modal.real_congr {T : Tables} {σ σ' : Nat → VExpr} :
    ∀ {A : Modal}, (∀ n, Modal.Occurs n A → σ n = σ' n) → A.real T σ = A.real T σ'
  | .var n, h => h n rfl
  | .bot, _ => rfl
  | .imp A B, h => by
    rw [Modal.real, Modal.real, real_congr fun n hn => h n (Or.inl hn),
      real_congr fun n hn => h n (Or.inr hn)]
  | .box A, h => by rw [Modal.real, Modal.real, real_congr (A := A) h]

theorem Modal.real_subst {T : Tables} {σ : Nat → VExpr} {p : Nat} {H : Modal} :
    ∀ A : Modal, (Modal.subst p H A).real T σ =
      A.real T fun n => if n = p then H.real T σ else σ n
  | .var n => by by_cases hn : n = p <;> simp [Modal.subst, Modal.real, hn]
  | .bot => rfl
  | .imp A B => by rw [Modal.subst, Modal.real, Modal.real, real_subst A, real_subst B]
  | .box A => by rw [Modal.subst, Modal.real, Modal.real, real_subst A]

/-- **The modal fixed point is an arithmetical one.** The realization `S` of a fixed point of `A`
has `S ↔ A[S/p]` provable. -/
theorem fixedPoint_arith_exists (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (hdne : Provable env dneS) {σ : Nat → VExpr}
    (hσ : ∀ n, env.HasType 0 [] (σ n) (.sort .zero)) {p : Nat} {A H : Modal}
    (hH : Modal.IsFixedPoint p A H) :
    Provable env (H.real T σ ↔ₒ A.real T fun n => if n = p then H.real T σ else σ n) := by
  have : ObjEnv env := .full (hasNat_natEnv.mono hext) hwf.ordered
  have tyH := Modal.realTy' (env := env) (T := T) hσ H
  have tyA := Modal.realTy' (env := env) (T := T) hσ (Modal.subst p H A)
  have g1 := GL_sound env hwf hext hT hdne hσ hH.split.1
  have g2 := GL_sound env hwf hext hT hdne hσ hH.split.2
  rw [← Modal.real_subst]
  have t1 : Thm env [] (Obj.imp (H.real T σ) ((Modal.subst p H A).real T σ)) := by
    rw [imp_eq_forallE (closedN_of_ty (env := env) tyA)]; exact g1
  have t2 : Thm env [] (Obj.imp ((Modal.subst p H A).real T σ) (H.real T σ)) := by
    rw [imp_eq_forallE (closedN_of_ty (env := env) tyH)]; exact g2
  exact (Thm.iffI (env := env) tyH tyA t1 t2).provable

/-- **The arithmetical fixed point is the modal one.** If `p` is modalized in `A` and `H` is a
fixed point of `A`, then a closed proposition `S` with `S ↔ A[S/p]` provable has `S ↔ H`
provable. -/
theorem fixedPoint_arith (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (hdne : Provable env dneS) {σ : Nat → VExpr}
    (hσ : ∀ n, env.HasType 0 [] (σ n) (.sort .zero)) {p : Nat} {A H : Modal}
    (hA : Modal.Modalized p A) (hH : Modal.IsFixedPoint p A H) {S : VExpr}
    (hS : env.HasType 0 [] S (.sort .zero))
    (h : Provable env (S ↔ₒ A.real T fun n => if n = p then S else σ n)) :
    Provable env (S ↔ₒ H.real T σ) := by
  have : ObjEnv env := .full (hasNat_natEnv.mono hext) hwf.ordered
  generalize hσ'def : (fun n => if n = p then S else σ n) = σ' at h
  have hp : σ' p = S := by rw [← hσ'def]; simp
  have hσ' : ∀ n, env.HasType 0 [] (σ' n) (.sort .zero) := fun n => by
    by_cases hn : n = p
    · rw [hn, hp]; exact hS
    · rw [← hσ'def]; simpa [hn] using hσ n
  have tyA := Modal.realTy' (env := env) (T := T) hσ' A
  have tyH := Modal.realTy' (env := env) (T := T) hσ H
  have hHeq : H.real T σ' = H.real T σ := Modal.real_congr fun n hn => by
    have hnp : n ≠ p := fun e => hH.1 (by rw [← e]; exact hn)
    rw [← hσ'def]; simp [hnp]
  have mp : ∀ {X Y : Modal}, Provable env ((Modal.imp X Y).real T σ') →
      Provable env (X.real T σ') → Provable env (Y.real T σ') := by
    intro X Y h1 h2
    have h1' : Thm env [] (Obj.imp (X.real T σ') (Y.real T σ')) := by
      rw [imp_eq_forallE (closedN_of_ty (env := env) (Modal.realTy' (env := env) (T := T) hσ' Y))]; exact h1
    exact (h1'.mp h2).provable
  have nec : ∀ {X : Modal}, Provable env (X.real T σ') →
      Provable env ((Modal.box X).real T σ') :=
    fun h => prov_of_provable this.hasNat this.ordered hT h
  have hpa : Provable env ((Modal.imp (.var p) A).real T σ') := by
    have := Thm.iffE1 (env := env) hS tyA h
    rw [imp_eq_forallE (closedN_of_ty (env := env) tyA)] at this
    simpa only [Modal.real, hp] using this.provable
  have hap : Provable env ((Modal.imp A (.var p)).real T σ') := by
    have := Thm.iffE2 (env := env) hS tyA h
    rw [imp_eq_forallE (closedN_of_ty (env := env) hS)] at this
    simpa only [Modal.real, hp] using this.provable
  obtain ⟨g1, g2⟩ := hH.unique_var hA
  have r1 := mp (mp (mp (mp (GL_sound env hwf hext hT hdne hσ' g1) (nec hpa)) (nec hap)) hpa) hap
  have r2 := mp (mp (mp (mp (GL_sound env hwf hext hT hdne hσ' g2) (nec hpa)) (nec hap)) hpa) hap
  simp only [Modal.real, hp, hHeq] at r1 r2
  have t1 : Thm env [] (Obj.imp S (H.real T σ)) := by
    rw [imp_eq_forallE (closedN_of_ty (env := env) tyH)]; exact r1
  have t2 : Thm env [] (Obj.imp (H.real T σ) S) := by
    rw [imp_eq_forallE (closedN_of_ty (env := env) hS)]; exact r2
  exact (Thm.iffI (env := env) hS tyH t1 t2).provable

/-- **Every Gödel sentence is consistency.** A closed proposition provably equivalent to its own
unprovability is provably equivalent to `¬Prov ⊥`. -/
theorem godel_iff_con (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (hdne : Provable env dneS) {S : VExpr}
    (hS : env.HasType 0 [] S (.sort .zero)) (h : Provable env (S ↔ₒ ¬ₒ (Prov T S))) :
    Provable env (S ↔ₒ ¬ₒ (Prov T ⊥ₒ)) := by
  have : ObjEnv env := .full (hasNat_natEnv.mono hext) hwf.ordered
  have hF : (falseS : VExpr).ClosedN := closedN_of_ty (env := env) falseTy
  have e : ∀ X : VExpr, (¬ₒ X) = .forallE X falseS := fun X => imp_eq_forallE hF
  have := fixedPoint_arith env hwf hext hT hdne (σ := fun _ => falseS) (fun _ => falseTy (env := env))
    (p := 0) (A := .neg (.box (.var 0))) (H := .neg (.box .bot)) ⟨trivial, trivial⟩ Modal.isFixedPoint_godel
    hS (by simpa only [Modal.neg, Modal.real, e, ↓reduceIte] using h)
  simpa only [Modal.neg, Modal.real, e] using this

end Incomplete
