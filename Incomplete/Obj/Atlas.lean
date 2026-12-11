module

public import Incomplete.Obj.Solovay

/-!
# The Solovay sentences of a finite model

`solovay_atlas`: for a finite transitive irreflexive model `M` on `n + 1` worlds, closed
propositions `S 0, …, S (n + 1)` of a well-formed extension of `natEnv` proving `dneS`, with
`S (w + 1)` for the world `w` and `S 0` for a root below them, and a realization `σ`, such that

- the theory refutes any two of them together, and proves whatever all of them imply;
- `S (w + 1)` implies the realization of `B` when `w` forces `B`, and its negation otherwise;
- `S a` implies that `¬S b` is unprovable, when `a` sees `b`;
- none is refuted, if the theory is `halts`-sound.
-/

@[expose] public section

namespace Incomplete
open Lean4Lean Obj

/-- **The Solovay sentences of a finite model.** -/
theorem solovay_atlas (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hTab : TablesFor env T) (hdne : Provable env dneS) {n : Nat} (M : Modal.FinModel (n + 1)) :
    ∃ (S : Nat → VExpr) (σ : Nat → VExpr),
      (∀ a, env.HasType 0 [] (S a) (.sort .zero)) ∧
      (∀ p, env.HasType 0 [] (σ p) (.sort .zero)) ∧
      (∀ a b, a ≠ b → Provable env (.forallE (S a) (.forallE (S b) falseS))) ∧
      (∀ X, env.HasType 0 [] X (.sort .zero) →
        (∀ a, a ≤ n + 1 → Provable env (.forallE (S a) X)) → Provable env X) ∧
      (∀ (B : Modal) (w : Fin (n + 1)),
        (M.Forces w B → Provable env (.forallE (S (w.val + 1)) (B.real T σ))) ∧
        (¬M.Forces w B →
          Provable env (.forallE (S (w.val + 1)) (.forallE (B.real T σ) falseS)))) ∧
      (∀ a b, M.solR a b = true →
        Provable env (.forallE (S a) (.forallE (Prov T (.forallE (S b) falseS)) falseS))) ∧
      (HaltsSound env → ∀ a, a ≤ n + 1 → ¬Provable env (.forallE (S a) falseS)) := by
  have E : ObjEnv env := .full (hasNat_natEnv.mono hext) hwf.ordered
  have hTb : IsChecker env (chkT T) := IsChecker.full hTab
  have hF : (falseS : VExpr).ClosedN := closedN_of_ty (env := env) falseTy
  have fe : ∀ X Y : VExpr, env.HasType 0 [] Y (.sort .zero) → Obj.imp X Y = .forallE X Y :=
    fun X Y hY => imp_eq_forallE (closedN_of_ty (env := env) hY)
  have ne : ∀ X : VExpr, Obj.neg X = .forallE X falseS := fun X => imp_eq_forallE hF
  generalize hK : M.solFrame = K
  generalize hd : (hM (chkT T) K).code = d
  generalize hf : hM (chkT T) K = f at hd
  have hq : ∀ {Γ : List VExpr} (b : Nat) {r k : VExpr}, Tm env Γ r → Tm env Γ k →
      Thm env Γ (ev (qC (chkT T) b) [r, k, lit d] =ₒ Qt f d (chkT T) b k) :=
    fun {_} b {_ _} hr hk => by subst hf; exact hM_test hTb.bnd hd.symm b hr hk
  have hs : ∀ {Γ : List VExpr} {k : VExpr}, Tm env Γ k →
      Thm env Γ (hT f d (S k) =ₒ ev (nextC K (qC (chkT T))) [hT f d k, k, lit d]) :=
    fun {_ _} hk => by subst hf; exact hM_succ hk
  have h0 : ∀ {Γ : List VExpr}, Thm env Γ (hT f d zero =ₒ zero) := by
    intro Γ; subst hf; exact hM_zero
  have sTy : ∀ a, env.HasType 0 [] (Ss f d a) (.sort .zero) := fun a => SsTy (env := env) a
  have nsTy : ∀ a, env.HasType 0 [] (Obj.neg (Ss f d a)) (.sort .zero) :=
    fun a => negTy (env := env) (sTy a)
  have hσ : ∀ p, env.HasType 0 [] (solσ f d M p) (.sort .zero) := fun p => solσTy (env := env) p
  -- no two together
  have disj : ∀ a b, a ≠ b → Thm env [] (Obj.imp (Ss f d a) (Obj.neg (Ss f d b))) :=
    fun a b hab => cl_intro (sTy a) (nsTy b) (cl_neg (sTy b)
      (Ss_disj hab (cl_weak (sTy a) (cl_hyp (Γ := []) (sTy a))) (cl_hyp (sTy b))))
  -- one of them
  have hPa : Thm env [] (Pa f d 0) := by
    unfold Pa
    exact Thm.exI (by otype) (litTy 0) (by simpa only [obj_simp] using h0 (Γ := []))
  have hall : Thm env [] (bigOr ((0 :: K.succL 0).map (Ss f d))) :=
    (reach_lim hq hs hdne 0 (Nat.zero_le _)).mp hPa
  have hKN : K.N = n + 1 := by rw [← hK]; rfl
  have hKR : K.R = M.solR := by rw [← hK]; rfl
  refine ⟨Ss f d, solσ f d M, sTy, hσ, fun a b hab => ?_, fun X hX hXa => ?_, fun B w => ?_,
    fun a b hab => ?_, fun hS a ha => ?_⟩
  · have := disj a b hab
    rw [fe _ _ (nsTy b), ne] at this
    exact this.provable
  · have hps : Props env [] ((0 :: K.succL 0).map (Ss f d)) := props_map fun _ => sTy _
    refine ((bigOr_cl_elim hps hX fun p hp => ?_).mp hall).provable
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    have haN : a ≤ n + 1 := by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact Nat.zero_le _
      · exact hKN ▸ (K.le ((K.mem_succL).1 ha)).2
    rw [fe _ _ hX]
    exact hXa a haN
  · subst hK
    have htr := truth (M := M) hq hs h0 hTb hdne B w
    have hBT := Modal.realTy (env := env) (T := chkT T) hσ B
    rw [Modal.real_eq]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := htr.1 h
      rw [fe _ _ hBT] at this
      exact this.provable
    · have := htr.2 h
      rw [fe _ _ (negTy (env := env) hBT), ne] at this
      exact this.provable
  · have hp : env.HasType 0 [] (ProvC (chkT T) (Obj.neg (Ss f d b))) (.sort .zero) :=
      ProvTy (env := env) (chkT T) _
    have : Thm env [] (Obj.imp (Ss f d a) (Obj.neg (ProvC (chkT T) (Obj.neg (Ss f d b))))) :=
      cl_intro (sTy a) (negTy (env := env) hp) (cl_neg hp
        (Ss_not_prov hq hs (hKR ▸ hab) (cl_weak (sTy a) (cl_hyp (Γ := []) (sTy a)))
          (cl_hyp hp)))
    rw [fe _ _ (negTy (env := env) hp), ne, ne] at this
    exact this.provable
  · intro hr
    have hr' : Thm env [] (Obj.neg (Ss f d a)) := by rw [ne]; exact hr
    have hsound : ∀ (P : VExpr) (k : Nat),
        chkNumFor T (fun _ => true) (encExpr P) k = 0 → Thm env [] P :=
      fun P k hk => (chkNum_eq_zero hTab P).1 ⟨k, hk⟩
    have root : Thm env [] (Obj.neg (Ss f d 0)) → False := fun h => by
      subst hf
      exact no_refuted (fun ρ => eval_chkT ρ) hsound hS hd.symm 0 0 (hN_zero d) h
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · exact root hr'
    · have hp1 : Thm env [] (ProvC (chkT T) (Obj.neg (Ss f d a))) := Thm.nec hTb hr'
      refine root (cl_neg (sTy 0) (Ss_not_prov hq hs (i := 0) (j := a)
        (hKR ▸ M.solR_zero hpos ha) (cl_hyp (sTy 0)) (cl_weak (ProvTy (chkT T) _) hp1)))

end Incomplete
