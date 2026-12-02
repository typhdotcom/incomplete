import Incomplete.Modal.Int
import Incomplete.BProvLogic
import Incomplete.Obj.Solovay

/-!
# Constructive and bimodal provability in `natEnv` and `clEnv`

`BProvN P` internalizes bounded provability of `natEnv` (`BProvable natEnv`) via `bchkT natT`,
alongside `BProv P` (`bchkT clT`) for `clEnv`. Using `IsChecker.bounded natEnv_tables`, this
module establishes unconditionally for `BProvable natEnv`:

- `bloeb_nat`: Löb's theorem for `BProvN`;
- `bprov_false_ctx_consistent`: the context `[BProvN ⊥]` is consistent in `bounded natEnv`;
- `IModal.iGL_bsound` (and `IModal.iGL_sound` for full `VEnv`): arithmetical soundness of full
  intuitionistic `iGL` (with primitive `∧` and `∨` realized by `Obj.conj` and `Obj.disj`);
- `bnot_internal_dp_of_dp`: on the 2-blind-world Solovay frame (`0 → {1, 2}`), any proof of
  `BProvN (¬S₁ ∨ ¬S₂) → BProvN (¬S₁) ∨ BProvN (¬S₂)` forces `BProvable natEnv (¬S₁ ∨ ¬S₂)` by
  Löb's theorem, while neither `¬S₁` nor `¬S₂` is provable (`bhaltsSound` + `no_refuted`).
  Combined with the Disjunction Property (`Gluing.lean`), this unconditionally refutes raw
  internalized DP `□(A ∨ B) → □A ∨ □B` in `BProvable natEnv`.
-/

namespace Incomplete
open Lean4Lean Obj

instance : ObjEnv (bounded natEnv) := .bounded hasNat_natEnv natEnv_ordered

/-- Bounded provability in `natEnv`, internalized via `bchkT natT`. -/
noncomputable def BProvN (P : VExpr) : VExpr := ProvC (bchkT natT) P

theorem bchkNat_isChecker : IsChecker (bounded natEnv) (bchkT natT) := .bounded natEnv_tables

theorem bchkNat_sound (P : VExpr) (k : Nat) (h : bchkNum natT (encExpr P) k = 0) :
    Thm (bounded natEnv) [] P :=
  bchkNum_sound natEnv_tables h

/-- **Löb's theorem**, unconditionally, for bounded provability in `natEnv`. -/
theorem bloeb_nat {P : VExpr} (hP : BDefEq natEnv [] P P (.sort .zero))
    (h : BProvable natEnv (.forallE (BProvN P) P)) : BProvable natEnv P := by
  have hPc : P.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hP).1
  have hL : Thm (bounded natEnv) [] (imp (BProvN P) P) := by
    show Thm (bounded natEnv) [] (.forallE _ (P.liftN 1 0))
    rw [hPc.liftN_eq (Nat.zero_le _)]
    exact h
  exact loeb_core (env := bounded natEnv) bchkNat_isChecker hPc hP
    (fun hk => fn_loebM_code (bnd_bchkT natT) hPc hk) hL

/-- Unconditionally, the context `[BProvN ⊥]` is consistent in `bounded natEnv`. -/
theorem bprov_false_ctx_consistent : ¬Thm (bounded natEnv) [BProvN falseS] falseS := by
  intro h
  have hi : Thm (bounded natEnv) [] (imp (BProvN falseS) falseS) :=
    Thm.intro (ProvTy (env := bounded natEnv) (bchkT natT) falseS) h
  exact bconsistent (bloeb_nat (falseTy (env := bounded natEnv)) hi)

/-! ### Realizations and arithmetical soundness of full `iGL` -/

namespace IModal

/-- Realization of `IModal` with `□` read as `ProvC T`, `∧` as `Obj.conj`, `∨` as `Obj.disj`. -/
noncomputable def realC (T : PR) (σ : Nat → VExpr) : IModal → VExpr
  | var n => σ n
  | bot => falseS
  | and A B => conj (realC T σ A) (realC T σ B)
  | or A B => disj (realC T σ A) (realC T σ B)
  | imp A B => Obj.imp (realC T σ A) (realC T σ B)
  | box A => ProvC T (realC T σ A)

/-- Realization of `IModal` in `BProvable natEnv` (`□` as `BProvN`). -/
noncomputable def brealN (σ : Nat → VExpr) (A : IModal) : VExpr := A.realC (bchkT natT) σ

/-- Realization of `IModal` in full `VEnv` (`□` as `Prov T`). -/
noncomputable def real (T : Tables) (σ : Nat → VExpr) (A : IModal) : VExpr := A.realC (chkT T) σ

section
variable {env : Typing} [E : ObjEnv env] {T : PR} {σ : Nat → VExpr}

theorem realTy (hσ : ∀ n, env.HasType [] (σ n) (.sort .zero)) :
    ∀ A : IModal, env.HasType [] (A.realC T σ) (.sort .zero)
  | var n => hσ n
  | bot => falseTy
  | and A B => conjTy (realTy hσ A) (realTy hσ B)
  | or A B => disjTy (realTy hσ A) (realTy hσ B)
  | imp A B => impTy (realTy hσ A) (realTy hσ B)
  | box _ => ProvTy T _

theorem imp_andI {X Y : VExpr} (hX : env.HasType [] X (.sort .zero))
    (hY : env.HasType [] Y (.sort .zero)) : Thm env [] (Obj.imp X (Obj.imp Y (conj X Y))) := by
  have hXc := closedN_of_ty hX
  have hYc := closedN_of_ty hY
  have hXYc := closedN_of_ty (conjTy hX hY)
  refine Thm.intro hX ?_
  rw [(closedN_of_ty (impTy hY (conjTy hX hY))).lift_eq]
  refine Thm.intro (closedTy hY) ?_
  rw [hXYc.lift_eq]
  exact Thm.conjI (closedTy hX) (closedTy hY)
    (Thm.hyp (lookup_closed hXc (i := 1) rfl))
    (Thm.hyp (lookup_closed hYc (i := 0) rfl))

theorem imp_andE1 {X Y : VExpr} (hX : env.HasType [] X (.sort .zero))
    (hY : env.HasType [] Y (.sort .zero)) : Thm env [] (Obj.imp (conj X Y) X) := by
  refine Thm.intro (conjTy hX hY) ?_
  rw [(closedN_of_ty hX).lift_eq]
  exact Thm.conjE1 (closedTy hX) (closedTy hY)
    (Thm.hyp (lookup_closed (closedN_of_ty (conjTy hX hY)) (i := 0) rfl))

theorem imp_andE2 {X Y : VExpr} (hX : env.HasType [] X (.sort .zero))
    (hY : env.HasType [] Y (.sort .zero)) : Thm env [] (Obj.imp (conj X Y) Y) := by
  refine Thm.intro (conjTy hX hY) ?_
  rw [(closedN_of_ty hY).lift_eq]
  exact Thm.conjE2 (closedTy hX) (closedTy hY)
    (Thm.hyp (lookup_closed (closedN_of_ty (conjTy hX hY)) (i := 0) rfl))

theorem imp_orI1 {X Y : VExpr} (hX : env.HasType [] X (.sort .zero))
    (hY : env.HasType [] Y (.sort .zero)) : Thm env [] (Obj.imp X (disj X Y)) := by
  refine Thm.intro hX ?_
  rw [(closedN_of_ty (disjTy hX hY)).lift_eq]
  exact Thm.disjI1 (closedTy hX) (closedTy hY)
    (Thm.hyp (lookup_closed (closedN_of_ty hX) (i := 0) rfl))

theorem imp_orI2 {X Y : VExpr} (hX : env.HasType [] X (.sort .zero))
    (hY : env.HasType [] Y (.sort .zero)) : Thm env [] (Obj.imp Y (disj X Y)) := by
  refine Thm.intro hY ?_
  rw [(closedN_of_ty (disjTy hX hY)).lift_eq]
  exact Thm.disjI2 (closedTy hX) (closedTy hY)
    (Thm.hyp (lookup_closed (closedN_of_ty hY) (i := 0) rfl))

theorem imp_orE {X Y Z : VExpr} (hX : env.HasType [] X (.sort .zero))
    (hY : env.HasType [] Y (.sort .zero)) (hZ : env.HasType [] Z (.sort .zero)) :
    Thm env [] (Obj.imp (Obj.imp X Z) (Obj.imp (Obj.imp Y Z) (Obj.imp (disj X Y) Z))) := by
  have hXc := closedN_of_ty hX
  have hYc := closedN_of_ty hY
  have hZc := closedN_of_ty hZ
  have hXZc := closedN_of_ty (impTy hX hZ)
  have hYZc := closedN_of_ty (impTy hY hZ)
  have hXYc := closedN_of_ty (disjTy hX hY)
  refine Thm.intro (impTy hX hZ) ?_
  rw [(closedN_of_ty (impTy (impTy hY hZ) (impTy (disjTy hX hY) hZ))).lift_eq]
  refine Thm.intro (closedTy (impTy hY hZ)) ?_
  rw [(closedN_of_ty (impTy (disjTy hX hY) hZ)).lift_eq]
  refine Thm.intro (closedTy (disjTy hX hY)) ?_
  rw [hZc.lift_eq]
  refine Thm.disjE (closedTy hX) (closedTy hY) (closedTy hZ)
    (Thm.hyp (lookup_closed hXYc (i := 0) rfl)) ?_ ?_
  · rw [hZc.lift_eq]
    exact (Thm.hyp (lookup_closed hXZc (i := 3) rfl)).mp
      (Thm.hyp (lookup_closed hXc (i := 0) rfl))
  · rw [hZc.lift_eq]
    exact (Thm.hyp (lookup_closed hYZc (i := 2) rfl)).mp
      (Thm.hyp (lookup_closed hYc (i := 0) rfl))

/-- **Internal soundness of full `iGL`** for any `ObjEnv` and checker `T`. -/
theorem iGL_sound_core (hT : IsChecker env T) (hσ : ∀ n, env.HasType [] (σ n) (.sort .zero))
    {A : IModal} (h : iGL A) : Thm env [] (A.realC T σ) := by
  have ty := realTy (T := T) hσ
  induction h with
  | k1 A B => exact imp_k1 (ty A) (ty B)
  | s A B C => exact imp_s (ty A) (ty B) (ty C)
  | efq A => exact imp_efq (ty A)
  | andI A B => exact imp_andI (ty A) (ty B)
  | andE1 A B => exact imp_andE1 (ty A) (ty B)
  | andE2 A B => exact imp_andE2 (ty A) (ty B)
  | orI1 A B => exact imp_orI1 (ty A) (ty B)
  | orI2 A B => exact imp_orI2 (ty A) (ty B)
  | orE A B C => exact imp_orE (ty A) (ty B) (ty C)
  | k A B => exact prov_mp hT.mpT (closedN_of_ty (ty B))
  | loeb A => exact loeb_int hT (closedN_of_ty (ty A))
  | mp _ _ ih1 ih2 => exact ih1.mp ih2
  | nec _ ih => exact Thm.nec hT ih

end

/-- **Unconditional arithmetical soundness of full `iGL`** in `BProvable natEnv`. -/
theorem iGL_bsound {σ : Nat → VExpr}
    (hσ : ∀ n, BDefEq natEnv [] (σ n) (σ n) (.sort .zero))
    {A : IModal} (h : iGL A) : BProvable natEnv (A.brealN σ) :=
  iGL_sound_core (env := bounded natEnv) bchkNat_isChecker hσ h

/-- **Arithmetical soundness of full `iGL`** in any well-formed extension of `natEnv`. -/
theorem iGL_sound (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) {σ : Nat → VExpr}
    (hσ : ∀ n, env.HasType 0 [] (σ n) (.sort .zero))
    {A : IModal} (h : iGL A) : Provable env (A.real T σ) := by
  have : ObjEnv env := .full (hasNat_natEnv.mono hext) hwf.ordered
  exact (iGL_sound_core (env := env) (IsChecker.full hT) hσ h).provable

end IModal

namespace BiModal

/-- Bimodal realization in `(BProvable natEnv, BProvable clEnv)`: `□ᵢ` is `BProvN`, `□_c` is
`BProv`. -/
noncomputable def breal (σ : Nat → VExpr) : BiModal → VExpr
  | var n => σ n
  | bot => falseS
  | and A B => conj (breal σ A) (breal σ B)
  | or A B => disj (breal σ A) (breal σ B)
  | imp A B => Obj.imp (breal σ A) (breal σ B)
  | boxI A => BProvN (breal σ A)
  | boxC A => BProv (breal σ A)

theorem brealTy {σ : Nat → VExpr} (hσ : ∀ n, BDefEq natEnv [] (σ n) (σ n) (.sort .zero)) :
    ∀ A : BiModal, BDefEq natEnv [] (A.breal σ) (A.breal σ) (.sort .zero)
  | var n => hσ n
  | bot => falseTy (env := bounded natEnv)
  | and A B => conjTy (env := bounded natEnv) (brealTy hσ A) (brealTy hσ B)
  | or A B => disjTy (env := bounded natEnv) (brealTy hσ A) (brealTy hσ B)
  | imp A B => impTy (env := bounded natEnv) (brealTy hσ A) (brealTy hσ B)
  | boxI _ => ProvTy (env := bounded natEnv) (bchkT natT) _
  | boxC _ => ProvTy (env := bounded natEnv) (bchkT clT) _

theorem breal_ofIModal (σ : Nat → VExpr) : ∀ A : IModal, (ofIModal A).breal σ = A.brealN σ
  | .var _ | .bot => rfl
  | .and A B => by simp [ofIModal, breal, IModal.brealN, IModal.realC, breal_ofIModal σ A, breal_ofIModal σ B]
  | .or A B => by simp [ofIModal, breal, IModal.brealN, IModal.realC, breal_ofIModal σ A, breal_ofIModal σ B]
  | .imp A B => by simp [ofIModal, breal, IModal.brealN, IModal.realC, breal_ofIModal σ A, breal_ofIModal σ B]
  | .box A => by simp [ofIModal, breal, IModal.brealN, IModal.realC, BProvN, breal_ofIModal σ A]

end BiModal

/-! ### Solovay refutation of raw internalized Disjunction Property `□(A ∨ B) → □A ∨ □B` -/

namespace Int

/-- The 3-world Solovay frame: root `0` sees two blind worlds `1` and `2`. -/
private def blind2Frame : SFrame where
  N := 2
  R a b := decide (a = 0 ∧ (b = 1 ∨ b = 2))
  trans {a b c} hab hbc := by
    simp only [decide_eq_true_eq] at hab hbc
    rcases hab.2 with rfl | rfl <;> omega
  irrefl a := by simp; omega
  le {a b} h := by simp only [decide_eq_true_eq] at h; omega

/-- On `blind2Frame`, a blind world `b ∈ {1, 2}` satisfies `Pa b → Ss b` constructively. -/
private theorem blind2_Pa_imp_Ss {env : Typing} [ObjEnv env] {T f : PR} {d : Nat}
    (hq : ∀ {Γ : List VExpr} (c : Nat) {r k : VExpr}, Tm env Γ r → Tm env Γ k →
      Thm env Γ (ev (qC T c) [r, k, lit d] =ₒ Qt f d T c k))
    (hs : ∀ {Γ : List VExpr} {k : VExpr}, Tm env Γ k →
      Thm env Γ (hT f d (S k) =ₒ ev (nextC blind2Frame (qC T)) [hT f d k, k, lit d]))
    {b : Nat} (hb1 : b = 1 ∨ b = 2) :
    Thm env [] (imp (Pa f d b) (Ss f d b)) := by
  have hStay : Thm env [] (Stay f d b) := by
    unfold Stay
    ointro; ointro hk
    have hst := step (K := blind2Frame) hq hs (a := b) (by rcases hb1 with rfl | rfl <;> decide)
      (k := .bvar 1) (by otype) hk
    have hsucc : blind2Frame.succL b = [] := by rcases hb1 with rfl | rfl <;> decide
    rw [hsucc] at hst
    refine bigOr_elim (by otype) (props_cons (by otype) (props_map fun _ => by otype)) hst fun p hp kp => ?_
    rcases List.mem_cons.1 hp with rfl | hp
    · onorm at kp ⊢; exact kp
    · cases hp
  ointro hPa
  exact Thm.conjI (by otype) (by otype) hPa (hStay.weak0)

/-- On `blind2Frame`, from `ProvC T (¬S_b)` (`b ∈ {1, 2}`), `natEnv` proves `¬S₁ ∨ ¬S₂`
constructively (no `dneS`): at step `m := pair p 0` (where `p` certifies `¬S_b`), the walk is in
`{0, 1, 2}`; at `1` or `2` blindness yields `S₁` or `S₂` directly, and at `0` `Qt b m = 0` forces
`h(m+1) ∈ {1, 2}` by `step` and `step_ne`. -/
private theorem blind2_prov_neg_imp_disj {env : Typing} [ObjEnv env] {T f : PR} {d : Nat}
    (hq : ∀ {Γ : List VExpr} (c : Nat) {r k : VExpr}, Tm env Γ r → Tm env Γ k →
      Thm env Γ (ev (qC T c) [r, k, lit d] =ₒ Qt f d T c k))
    (hs : ∀ {Γ : List VExpr} {k : VExpr}, Tm env Γ k →
      Thm env Γ (hT f d (S k) =ₒ ev (nextC blind2Frame (qC T)) [hT f d k, k, lit d]))
    (h0 : ∀ {Γ : List VExpr}, Thm env Γ (hT f d zero =ₒ zero))
    {b : Nat} (hb1 : b = 1 ∨ b = 2) :
    Thm env [] (imp (ProvC T (neg (Ss f d b))) (disj (neg (Ss f d 1)) (neg (Ss f d 2)))) := by
  have hPa1 : Thm env [] (imp (Pa f d 1) (Ss f d 1)) := blind2_Pa_imp_Ss hq hs (.inl rfl)
  have hPa2 : Thm env [] (imp (Pa f d 2) (Ss f d 2)) := blind2_Pa_imp_Ss hq hs (.inr rfl)
  have hS1_nS2 : Thm env [] (imp (Ss f d 1) (neg (Ss f d 2))) :=
    cl_intro (SsTy 1) (negTy (SsTy 2)) (cl_neg (SsTy 2)
      (Ss_disj (by decide : 1 ≠ 2) (cl_weak (SsTy 1) (cl_hyp (SsTy 1))) (cl_hyp (SsTy 2))))
  have hS2_nS1 : Thm env [] (imp (Ss f d 2) (neg (Ss f d 1))) :=
    cl_intro (SsTy 2) (negTy (SsTy 1)) (cl_neg (SsTy 1)
      (Ss_disj (by decide : 2 ≠ 1) (cl_weak (SsTy 2) (cl_hyp (SsTy 2))) (cl_hyp (SsTy 1))))
  have goalOf : ∀ {Γ : List VExpr} {c : Nat} {m : VExpr}, (c = 1 ∨ c = 2) → Tm env Γ m →
      Thm env Γ (hT f d m =ₒ lit c) → Thm env Γ (disj (neg (Ss f d 1)) (neg (Ss f d 2))) := by
    intro Γ c m hc hm heq
    rcases hc with rfl | rfl
    · oright
      have hpa : Thm env Γ (Pa f d 1) := by
        unfold Pa; exact Thm.exI (by otype) hm (by simpa only [obj_simp] using heq)
      exact hS1_nS2.weak0.mp (hPa1.weak0.mp hpa)
    · oleft
      have hpa : Thm env Γ (Pa f d 2) := by
        unfold Pa; exact Thm.exI (by otype) hm (by simpa only [obj_simp] using heq)
      exact hS2_nS1.weak0.mp (hPa2.weak0.mp hpa)
  ointro hp
  unfold ProvC at hp
  refine Thm.exEHT (by otype) (by otype) hp fun hkT hk => ?_
  onorm at hk ⊢
  have hpm : Tm env [prf T (numT (encExpr ¬ₒ (Ss f d b))) (.bvar 0) =ₒ zero, nat,
      ProvC T ¬ₒ (Ss f d b)] (pair (.bvar 1) zero) := by otype
  have hrng := range (K := blind2Frame) hq hs h0 (k := pair (.bvar 1) zero) hpm
  refine bigOr_elim (by otype) (props_map fun _ => by otype) hrng fun p hp kp => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  onorm at kp ⊢
  have ha2 : a ≤ 2 := (blind2Frame.mem_worlds).1 ha
  match a with
  | 0 =>
    have hst := step (K := blind2Frame) hq hs (Nat.zero_le _) (k := pair (.bvar 2) zero) (by otype) kp
    refine bigOr_elim (by otype) (props_cons (by otype) (props_map fun _ => by otype)) hst fun p' hp' kp' => ?_
    rcases List.mem_cons.1 hp' with rfl | hp'
    · onorm at kp' ⊢
      oexfalso
      have hqt : Thm env [hT f d (S (pair (.bvar 2) zero)) =ₒ lit 0,
          hT f d (pair (.bvar 1) zero) =ₒ lit 0,
          prf T (numT (encExpr ¬ₒ (Ss f d b))) (.bvar 0) =ₒ zero, nat, ProvC T ¬ₒ (Ss f d b)]
          (Qt f d T b (pair (.bvar 3) zero) =ₒ zero) := by
        unfold Qt; orw [fst_pair]
        exact (hk.weak.weak).cast (by simp only [obj_simp])
      have hmem : b ∈ blind2Frame.succL 0 :=
        (blind2Frame.mem_succL).2 (by rcases hb1 with rfl | rfl <;> decide)
      have hne := step_ne (K := blind2Frame) hq hs (Nat.zero_le _) hmem
        (k := pair (.bvar 3) zero) (by otype) ((kp.weak).cast (by simp only [obj_simp])) hqt
      exact hne.mp (kp'.cast (by simp only [obj_simp]))
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp'
      onorm at kp' ⊢
      have hc12 : c = 1 ∨ c = 2 := by
        have := (blind2Frame.mem_succL).1 hc
        simp only [blind2Frame, decide_eq_true_eq] at this
        exact this.2
      have hce : Thm env _ (hT f d (S (pair (.bvar 3) zero)) =ₒ lit c) :=
        Thm.conjE1 (by otype) (by otype) kp'
      exact goalOf hc12 (by otype) hce
  | 1 => exact goalOf (.inl rfl) (by otype) kp
  | 2 => exact goalOf (.inr rfl) (by otype) kp
  | _ + 3 => omega

/-- Abstract form of the Solovay refutation of `□(A ∨ B) → □A ∨ □B`, parameterized over the
checker `T` and walk code `f` so neither is unfolded during typechecking. -/
private theorem not_internal_dp_core {env : Typing} [ObjEnv env] {T : PR} {F : Nat → Nat → Nat}
    (hTc : IsChecker env T) (hF : PR.Computes2 T F)
    (hsound : ∀ (P : VExpr) (k : Nat), F (encExpr P) k = 0 → Thm env [] P)
    (hS : ∀ f n, Thm env [] (halts f n) → f.Halts n)
    (hDP : ∀ A B, env.HasType [] A (.sort .zero) → env.HasType [] B (.sort .zero) →
      Thm env [] (disj A B) → Thm env [] A ∨ Thm env [] B) :
    ∃ A B : VExpr,
      env.HasType [] A (.sort .zero) ∧ env.HasType [] B (.sort .zero) ∧
      ¬Thm env [] (imp (ProvC T (disj A B)) (disj (ProvC T A) (ProvC T B))) := by
  refine ⟨neg (Ss (hM T blind2Frame) (hM T blind2Frame).code 1),
    neg (Ss (hM T blind2Frame) (hM T blind2Frame).code 2),
    negTy (SsTy 1), negTy (SsTy 2), fun hImp => ?_⟩
  generalize hd : (hM T blind2Frame).code = d at hImp
  have hq : ∀ {Γ : List VExpr} (c : Nat) {r k : VExpr}, Tm env Γ r → Tm env Γ k →
      Thm env Γ (ev (qC T c) [r, k, lit d] =ₒ Qt (hM T blind2Frame) d T c k) :=
    fun {_} c {_ _} hr hk => hM_test hTc.bnd hd.symm c hr hk
  have hs : ∀ {Γ : List VExpr} {k : VExpr}, Tm env Γ k →
      Thm env Γ (hT (hM T blind2Frame) d (S k) =ₒ
        ev (nextC blind2Frame (qC T)) [hT (hM T blind2Frame) d k, k, lit d]) :=
    fun hk => hM_succ hk
  have h0 : ∀ {Γ : List VExpr}, Thm env Γ (hT (hM T blind2Frame) d zero =ₒ zero) := hM_zero
  have hA : env.HasType [] (neg (Ss (hM T blind2Frame) d 1)) (.sort .zero) := negTy (SsTy 1)
  have hB : env.HasType [] (neg (Ss (hM T blind2Frame) d 2)) (.sort .zero) := negTy (SsTy 2)
  have h1 := blind2_prov_neg_imp_disj hq hs h0 (.inl rfl)
  have h2 := blind2_prov_neg_imp_disj hq hs h0 (.inr rfl)
  have h3 := ((IModal.imp_orE (ProvTy T _) (ProvTy T _) (disjTy hA hB)).mp h1).mp h2
  have hL := imp_trans (ProvTy T _) (disjTy hA hB) hImp h3
  have hdisjC : (disj (neg (Ss (hM T blind2Frame) d 1)) (neg (Ss (hM T blind2Frame) d 2))).ClosedN :=
    closedN_of_ty (disjTy hA hB)
  have hAB : Thm env [] (disj (neg (Ss (hM T blind2Frame) d 1)) (neg (Ss (hM T blind2Frame) d 2))) :=
    loeb_core hTc hdisjC (disjTy hA hB) (fun hk => fn_loebM_code hTc.bnd hdisjC hk) hL
  rcases hDP _ _ hA hB hAB with hpA | hpB
  · have hp1 : Thm env [] _ := Thm.nec hTc hpA
    have hn0 : Thm env [] (neg (Ss (hM T blind2Frame) d 0)) :=
      cl_neg (SsTy 0) (Ss_not_prov hq hs (i := 0) (j := 1)
        (by decide : blind2Frame.R 0 1 = true) (cl_hyp (SsTy 0)) (cl_weak (ProvTy T _) hp1))
    exact no_refuted hF hsound hS hd.symm 0 0 (hN_zero d) hn0
  · have hp2 : Thm env [] _ := Thm.nec hTc hpB
    have hn0 : Thm env [] (neg (Ss (hM T blind2Frame) d 0)) :=
      cl_neg (SsTy 0) (Ss_not_prov hq hs (i := 0) (j := 2)
        (by decide : blind2Frame.R 0 2 = true) (cl_hyp (SsTy 0)) (cl_weak (ProvTy T _) hp2))
    exact no_refuted hF hsound hS hd.symm 0 0 (hN_zero d) hn0

/-- **Refutation of raw internalized Disjunction Property `□(A ∨ B) → □A ∨ □B`** in `BProvable
natEnv`, given the external Disjunction Property of `BProvable natEnv` (discharged
unconditionally in `Gluing.lean`). -/
theorem bnot_internal_dp_of_dp
    (hDP : ∀ A B, BDefEq natEnv [] A A (.sort .zero) → BDefEq natEnv [] B B (.sort .zero) →
      BProvable natEnv (disj A B) → BProvable natEnv A ∨ BProvable natEnv B) :
    ∃ A B : VExpr,
      BDefEq natEnv [] A A (.sort .zero) ∧ BDefEq natEnv [] B B (.sort .zero) ∧
      ¬BProvable natEnv (imp (BProvN (disj A B)) (disj (BProvN A) (BProvN B))) :=
  not_internal_dp_core (env := bounded natEnv) bchkNat_isChecker (bchkT_computes natT)
    bchkNat_sound (fun _ _ h => bhaltsSound h) hDP

end Int

end Incomplete
