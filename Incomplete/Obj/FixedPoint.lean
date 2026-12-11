module

public import Incomplete.Modal.FixedPoint
public import Incomplete.Obj.GL

/-!
# Fixed points, arithmetically

In a well-formed extension of `natEnv` that proves `dneS`, a closed proposition `S` that the
theory proves equivalent to `A` realized with `p` as `S` is provably equivalent to the realization
of any fixed point of `A` (`fixedPoint_arith`): how `S` was built does not matter. That
realization is itself such an `S` (`fixedPoint_arith_exists`). The same for systems of equations:
`solution_arith`, `solution_arith_exists`. So every
sentence equivalent to its own unprovability is equivalent to consistency (`godel_iff_con`).
-/

@[expose] public section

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

theorem Modal.real_bind {T : Tables} {σ : Nat → VExpr} {s : Nat → Modal} :
    ∀ A : Modal, (Modal.bind s A).real T σ = A.real T fun n => (s n).real T σ
  | .var _ => rfl
  | .bot => rfl
  | .imp A B => by rw [Modal.bind, Modal.real, Modal.real, real_bind A, real_bind B]
  | .box A => by rw [Modal.bind, Modal.real, Modal.real, real_bind A]

/-- Modus ponens on realizations. -/
theorem Modal.real_mp (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    {σ : Nat → VExpr} (hσ : ∀ n, env.HasType 0 [] (σ n) (.sort .zero)) {X Y : Modal}
    (h1 : Provable env ((Modal.imp X Y).real T σ)) (h2 : Provable env (X.real T σ)) :
    Provable env (Y.real T σ) := by
  have : ObjEnv env := .full (hasNat_natEnv.mono hext) hwf.ordered
  have h1' : Thm env [] (Obj.imp (X.real T σ) (Y.real T σ)) := by
    rw [imp_eq_forallE (closedN_of_ty (env := env) (Modal.realTy' (env := env) (T := T) hσ Y))]
    exact h1
  exact (h1'.mp h2).provable

theorem Modal.real_impL_mp (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    {σ : Nat → VExpr} (hσ : ∀ n, env.HasType 0 [] (σ n) (.sort .zero)) :
    ∀ {L : List Modal} {G : Modal}, Provable env ((Modal.impL L G).real T σ) →
      (∀ X ∈ L, Provable env (X.real T σ)) → Provable env (G.real T σ)
  | [], _, h, _ => h
  | X :: L, _, h, hall =>
    real_impL_mp env hwf hext hσ (L := L) (Modal.real_mp env hwf hext hσ h (hall X (.head _)))
      fun Y hY => hall Y (.tail _ hY)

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
  have mp := fun {X Y : Modal} => Modal.real_mp env hwf hext (T := T) hσ' (X := X) (Y := Y)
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

/-- **Systems: the modal solution is an arithmetical one.** The realizations `S n` of a solution
have `S n ↔ (sys n)[S]` provable. -/
theorem solution_arith_exists (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (hdne : Provable env dneS) {σ : Nat → VExpr}
    (hσ : ∀ n, env.HasType 0 [] (σ n) (.sort .zero)) {ps : List Nat} {sys s : Nat → Modal}
    (hs : Modal.IsSolution ps sys s) {n : Nat} (hn : n ∈ ps) :
    Provable env ((s n).real T σ ↔ₒ (sys n).real T fun k => (s k).real T σ) := by
  have : ObjEnv env := .full (hasNat_natEnv.mono hext) hwf.ordered
  have tyS := Modal.realTy' (env := env) (T := T) hσ (s n)
  have tyA := Modal.realTy' (env := env) (T := T) hσ (Modal.bind s (sys n))
  obtain ⟨g1, g2⟩ := Modal.GL_of_iff (hs.eq n hn)
  have r1 := GL_sound env hwf hext hT hdne hσ g1
  have r2 := GL_sound env hwf hext hT hdne hσ g2
  rw [← Modal.real_bind]
  have t1 : Thm env [] (Obj.imp ((s n).real T σ) ((Modal.bind s (sys n)).real T σ)) := by
    rw [imp_eq_forallE (closedN_of_ty (env := env) tyA)]; exact r1
  have t2 : Thm env [] (Obj.imp ((Modal.bind s (sys n)).real T σ) ((s n).real T σ)) := by
    rw [imp_eq_forallE (closedN_of_ty (env := env) tyS)]; exact r2
  exact (Thm.iffI (env := env) tyS tyA t1 t2).provable

/-- **Systems: the arithmetical solution is the modal one.** If every variable of `ps` is
modalized in every equation and `s` solves the system, closed propositions `S n` with
`S n ↔ (sys n)[S]` provable for `n` in `ps` have `S n ↔ s n` provable. -/
theorem solution_arith (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (hdne : Provable env dneS) {σ : Nat → VExpr}
    (hσ : ∀ n, env.HasType 0 [] (σ n) (.sort .zero)) {ps : List Nat} {sys s : Nat → Modal}
    (hmod : ∀ q ∈ ps, ∀ n ∈ ps, Modal.Modalized q (sys n)) (hs : Modal.IsSolution ps sys s)
    {S : Nat → VExpr} (hS : ∀ n, env.HasType 0 [] (S n) (.sort .zero))
    (h : ∀ m ∈ ps, Provable env (S m ↔ₒ (sys m).real T fun k => if k ∈ ps then S k else σ k))
    {n : Nat} (hn : n ∈ ps) : Provable env (S n ↔ₒ (s n).real T σ) := by
  have : ObjEnv env := .full (hasNat_natEnv.mono hext) hwf.ordered
  generalize hσ'def : (fun k => if k ∈ ps then S k else σ k) = σ' at h
  have hin : ∀ k ∈ ps, σ' k = S k := fun k hk => by rw [← hσ'def]; simp [hk]
  have hout : ∀ k, k ∉ ps → σ' k = σ k := fun k hk => by rw [← hσ'def]; simp [hk]
  have hσ' : ∀ k, env.HasType 0 [] (σ' k) (.sort .zero) := fun k => by
    by_cases hk : k ∈ ps
    · rw [hin k hk]; exact hS k
    · rw [hout k hk]; exact hσ k
  have tyS := Modal.realTy' (env := env) (T := T) hσ (s n)
  have hHeq : (s n).real T σ' = (s n).real T σ :=
    Modal.real_congr fun q hq => hout q fun hqps => hs.free n hn q hqps hq
  have hE : ∀ X ∈ Modal.eqs ps sys, Provable env (X.real T σ') := by
    intro X hX
    obtain ⟨m, hm, hX⟩ := List.mem_flatMap.1 hX
    have tyA := Modal.realTy' (env := env) (T := T) hσ' (sys m)
    rcases List.mem_cons.1 hX with rfl | hX
    · have := Thm.iffE1 (env := env) (hS m) tyA (h m hm)
      rw [imp_eq_forallE (closedN_of_ty (env := env) tyA)] at this
      simpa only [Modal.real, hin m hm] using this.provable
    · obtain rfl := List.mem_singleton.1 hX
      have := Thm.iffE2 (env := env) (hS m) tyA (h m hm)
      rw [imp_eq_forallE (closedN_of_ty (env := env) (hS m))] at this
      simpa only [Modal.real, hin m hm] using this.provable
  have hall : ∀ X ∈ (Modal.eqs ps sys).map Modal.box ++ Modal.eqs ps sys,
      Provable env (X.real T σ') := by
    intro X hX
    rcases List.mem_append.1 hX with hX | hX
    · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hX
      exact prov_of_provable this.hasNat this.ordered hT (hE Y hY)
    · exact hE X hX
  obtain ⟨g1, g2⟩ := hs.unique_var hmod n
  have r1 := Modal.real_impL_mp env hwf hext hσ' (GL_sound env hwf hext hT hdne hσ' g1) hall
  have r2 := Modal.real_impL_mp env hwf hext hσ' (GL_sound env hwf hext hT hdne hσ' g2) hall
  simp only [Modal.real, hin n hn, hHeq] at r1 r2
  have t1 : Thm env [] (Obj.imp (S n) ((s n).real T σ)) := by
    rw [imp_eq_forallE (closedN_of_ty (env := env) tyS)]; exact r1
  have t2 : Thm env [] (Obj.imp ((s n).real T σ) (S n)) := by
    rw [imp_eq_forallE (closedN_of_ty (env := env) (hS n))]; exact r2
  exact (Thm.iffI (env := env) (hS n) tyS t1 t2).provable

end Incomplete
