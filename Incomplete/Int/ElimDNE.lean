import Incomplete.Int.ElimDNEMain
import Incomplete.Int.Bimodal

/-!
# Internalized Friedman `elimDNE` Compiler and Constructive–Classical Bimodal Separation

Closed extraction and unconditional syntactic & bimodal headline theorems:
- `bprov_cl_imp_nat_false`: `BProvable natEnv (BProv ⊥ →ₒ BProvN ⊥)`
- `bprov_cl_imp_nat_provC`: `BProvable natEnv (BProv (ProvC T P) →ₒ BProvN (ProvC T P))`
- `bcon_nat_iff_cl`: `BProvable natEnv (BProv ⊥ ↔ₒ BProvN ⊥)`
- `bcon_iterated_lock`: `∀ n, BProvable natEnv (iterBProv n ⊥ ↔ₒ iterBProvN n ⊥)`
- `bmarkov_formalized`: `∀ P, BProvable natEnv (BProvN (¬ₒ ¬ₒ BProvN P) →ₒ BProvN (BProvN P))`
- `strict_modal_separation`: `iGL ⊊ PL(natEnv) ⊊ PL(clEnv)`
- `bimodal_ignition_realization`: ruler-locked bimodal ignition and three-zone stratification.
-/

namespace Incomplete.ElimDNE
open Lean4Lean
open Obj hiding tlL
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct
open FriedmanObj FriedmanEr FriedmanCtx FriedmanTyOK FriedmanSound


/-! ### Section 4: Closed Extraction & Internalized Syntactic Headline Theorems -/

section ClosedExtraction

private theorem constLevelsWF_liftN : ∀ (e : VExpr) (n k : Nat), ConstLevelsWF e → ConstLevelsWF (e.liftN n k)
  | .bvar _, _, _, _ => trivial
  | .sort _, _, _, h => h
  | .const _ _, _, _, h => h
  | .app f a, n, k, ⟨hf, ha⟩ => ⟨constLevelsWF_liftN f n k hf, constLevelsWF_liftN a n k ha⟩
  | .lam D b, n, k, ⟨hD, hb⟩ => ⟨constLevelsWF_liftN D n k hD, constLevelsWF_liftN b n (k + 1) hb⟩
  | .forallE D B, n, k, ⟨hD, hB⟩ => ⟨constLevelsWF_liftN D n k hD, constLevelsWF_liftN B n (k + 1) hB⟩
  | .proj _ _ e, n, k, he => constLevelsWF_liftN e n k he

private theorem constLevelsWF_inst : ∀ (e a : VExpr) (k : Nat),
    ConstLevelsWF e → ConstLevelsWF a → ConstLevelsWF (e.inst a k)
  | .bvar i, a, k, _, ha => by
    simp only [VExpr.inst, instVar]
    split
    · trivial
    · split
      · exact constLevelsWF_liftN a k 0 ha
      · trivial
  | .sort _, _, _, h, _ => h
  | .const _ _, _, _, h, _ => h
  | .app f x, a, k, ⟨hf, hx⟩, ha => ⟨constLevelsWF_inst f a k hf ha, constLevelsWF_inst x a k hx ha⟩
  | .lam D b, a, k, ⟨hD, hb⟩, ha => ⟨constLevelsWF_inst D a k hD ha, constLevelsWF_inst b a (k + 1) hb ha⟩
  | .forallE D B, a, k, ⟨hD, hB⟩, ha => ⟨constLevelsWF_inst D a k hD ha, constLevelsWF_inst B a (k + 1) hB ha⟩
  | .proj _ _ e, a, k, he, ha => constLevelsWF_inst e a k he ha

private theorem constLevelsWF_of_bdefeq {Γ : List VExpr} {e₁ e₂ T : VExpr}
    (h : BDefEq natEnv Γ e₁ e₂ T) :
    (∀ U ∈ Γ, ConstLevelsWF U) → ConstLevelsWF e₁ ∧ ConstLevelsWF e₂ ∧ ConstLevelsWF T := by
  induction h with
  | @bvar Γ i A h =>
    intro hΓ
    have hA : ConstLevelsWF A := by
      induction h with
      | zero => exact constLevelsWF_liftN _ 1 0 (hΓ _ (List.Mem.head _))
      | succ _ ih => exact constLevelsWF_liftN _ 1 0 (ih fun U hU => hΓ U (List.Mem.tail _ hU))
    exact ⟨trivial, trivial, hA⟩
  | symm _ ih => intro hΓ; obtain ⟨h1, h2, hT⟩ := ih hΓ; exact ⟨h2, h1, hT⟩
  | trans _ _ ih1 ih2 => intro hΓ; obtain ⟨h1, _, hT⟩ := ih1 hΓ; obtain ⟨_, h3, _⟩ := ih2 hΓ; exact ⟨h1, h3, hT⟩
  | sortDF h1 h2 _ _ => intro _; exact ⟨h1, h2, h1⟩
  | @constDF c ci ls₁ ls₂ Γ hc hwf₁ hwf₂ hlen heq _ =>
    intro _
    have hwf_ls : ∀ (ls : List VLevel), ls.length = ci.uvars → (∀ l ∈ ls, l.WF 0) →
        ConstLevelsWF (.const c ls) := fun ls hl hwf => by
      simp only [natEnv, envI, envR, envS, envZ, envN, withConst, VEnv.addDefEq, VEnv.empty] at hc
      split at hc
      · rename_i hrec; cases hc
        cases ls with
        | nil => cases hl
        | cons l ls' =>
          cases ls' with
          | nil => exact .inr (.inr (.inr (.inr ⟨hrec.symm, l, rfl, hwf l (.head _)⟩)))
          | cons _ _ => cases hl
      · split at hc
        · rename_i hsucc; cases hc; exact .inr (.inr (.inl hsucc.symm))
        · split at hc
          · rename_i hzero; cases hc; exact .inr (.inl hzero.symm)
          · split at hc
            · rename_i hnat; cases hc; exact .inl hnat.symm
            · cases hc
    have hwf_ty : ConstLevelsWF (ci.type.instL ls₁) := by
      simp only [natEnv, envI, envR, envS, envZ, envN, withConst, VEnv.addDefEq, VEnv.empty] at hc
      split at hc
      · cases hc
        cases ls₁ with
        | nil => cases hlen
        | cons l ls' =>
          cases ls' with
          | nil =>
            have hl : l.WF 0 := hwf₁ l (.head _)
            simp [recTy, motiveTy, zeroTy, succTy, nat, Incomplete.zero, Incomplete.succ,
              VExpr.instL, VLevel.inst, ConstLevelsWF, hl]
          | cons _ _ => cases hlen
      · split at hc
        · cases hc; simp [nat, VExpr.instL, ConstLevelsWF]
        · split at hc
          · cases hc; simp [nat, VExpr.instL, ConstLevelsWF]
          · split at hc
            · cases hc; simp [VExpr.instL, VLevel.inst, ConstLevelsWF, VLevel.WF]
            · cases hc
    exact ⟨hwf_ls ls₁ hlen hwf₁, hwf_ls ls₂ (by have := heq.length_eq; omega) hwf₂, hwf_ty⟩
  | appDF _ _ ihf iha =>
    intro hΓ
    obtain ⟨hf1, hf2, _, hB⟩ := ihf hΓ
    obtain ⟨ha1, ha2, _⟩ := iha hΓ
    exact ⟨⟨hf1, ha1⟩, ⟨hf2, ha2⟩, constLevelsWF_inst _ _ 0 hB ha1⟩
  | lamDF _ _ ihD ihb =>
    intro hΓ
    obtain ⟨hD1, hD2, _⟩ := ihD hΓ
    obtain ⟨hb1, hb2, hB⟩ := ihb fun U hU => by cases hU with | head => exact hD1 | tail _ ht => exact hΓ U ht
    exact ⟨⟨hD1, hb1⟩, ⟨hD2, hb2⟩, ⟨hD1, hB⟩⟩
  | forallEDF _ _ hu hv _ _ ihD ihB =>
    intro hΓ
    obtain ⟨hD1, hD2, _⟩ := ihD hΓ
    obtain ⟨hB1, hB2, _⟩ := ihB fun U hU => by cases hU with | head => exact hD1 | tail _ ht => exact hΓ U ht
    exact ⟨⟨hD1, hB1⟩, ⟨hD2, hB2⟩, ⟨hu, hv⟩⟩
  | defeqDF _ _ ihT ihe =>
    intro hΓ
    obtain ⟨_, hB, _⟩ := ihT hΓ
    obtain ⟨he1, he2, _⟩ := ihe hΓ
    exact ⟨he1, he2, hB⟩
  | beta _ _ ihb iha =>
    intro hΓ
    obtain ⟨ha1, _, hA⟩ := iha hΓ
    obtain ⟨hb1, _, hB⟩ := ihb fun U hU => by cases hU with | head => exact hA | tail _ ht => exact hΓ U ht
    exact ⟨⟨⟨hA, hb1⟩, ha1⟩, constLevelsWF_inst _ _ 0 hb1 ha1, constLevelsWF_inst _ _ 0 hB ha1⟩
  | eta _ ih =>
    intro hΓ
    obtain ⟨he1, _, hA, hB⟩ := ih hΓ
    exact ⟨⟨hA, ⟨constLevelsWF_liftN _ 1 0 he1, trivial⟩⟩, he1, ⟨hA, hB⟩⟩
  | proofIrrel _ _ _ ihp ih1 ih2 =>
    intro hΓ
    obtain ⟨hp1, _, _⟩ := ihp hΓ
    obtain ⟨h1, _, _⟩ := ih1 hΓ
    obtain ⟨h2, _, _⟩ := ih2 hΓ
    exact ⟨h1, h2, hp1⟩
  | @extra df ls Γ hd hwf hlen _ =>
    intro _
    simp only [natEnv, envI, envR, envS, envZ, envN, withConst, VEnv.addDefEq, VEnv.empty] at hd
    rcases hd with rfl | rfl | hd
    · cases ls with
      | nil => cases hlen
      | cons l ls' =>
        cases ls' with
        | nil =>
          have hl : l.WF 0 := hwf l (.head _)
          refine ⟨?_, ?_, ?_⟩ <;>
            simp [iotaSucc, VExpr.lams, VExpr.foralls, VExpr.appN, recC, motiveTy, zeroTy, succTy,
              nat, Incomplete.zero, Incomplete.succ, VExpr.instL, VLevel.inst, ConstLevelsWF, hl]
        | cons _ _ => cases hlen
    · cases ls with
      | nil => cases hlen
      | cons l ls' =>
        cases ls' with
        | nil =>
          have hl : l.WF 0 := hwf l (.head _)
          refine ⟨?_, ?_, ?_⟩ <;>
            simp [iotaZero, VExpr.lams, VExpr.foralls, VExpr.appN, recC, motiveTy, zeroTy, succTy,
              nat, Incomplete.zero, Incomplete.succ, VExpr.instL, VLevel.inst, ConstLevelsWF, hl]
        | cons _ _ => cases hlen
    · exact False.elim hd

private theorem bdefeq_append' {Δ Γ₁ : List VExpr} {e₁ e₂ A : VExpr}
    (h : BDefEq natEnv Γ₁ e₁ e₂ A) :
    BDefEq natEnv (Δ ++ Γ₁) (e₁.liftN Δ.length 0) (e₂.liftN Δ.length 0) (A.liftN Δ.length 0) := by
  induction Δ with
  | nil => simpa only [List.nil_append, List.length_nil, VExpr.liftN_zero] using h
  | cons B Δ ih =>
    simpa only [List.cons_append, List.length_cons, VExpr.lift, VExpr.liftN_liftN, Nat.add_comm] using
      ih.weak natEnv_ordered (B := B)

private theorem bdefeq_insert_after_nat {e₁ e₂ A : VExpr}
    (h1 : e₁.ClosedN 1) (h2 : e₂.ClosedN 1) (hA : A.ClosedN 1)
    (H : BDefEq natEnv [nat] e₁ e₂ A) : ∀ Δ, BDefEq natEnv (nat :: Δ) e₁ e₂ A
  | [] => H
  | X :: Δ => by
    have ih := bdefeq_insert_after_nat h1 h2 hA H Δ
    have h' := ih.weakN natEnv_ordered (Ctx.LiftN.succ (A := nat) (Ctx.LiftN.one (A := X)))
    simpa only [nat_liftN, h1.liftN_eq (Nat.le_refl 1), h2.liftN_eq (Nat.le_refl 1), hA.liftN_eq (Nat.le_refl 1)] using h'

private theorem bdefeq_pi_prop' {Δ : List VExpr} {D₁ D₂ B₁ B₂ : VExpr} {u : VLevel}
    (hD : BDefEq natEnv Δ D₁ D₂ (.sort u)) (hu : u.WF 0) (hu1 : u.eval [] ≤ 1)
    (hB : BDefEq natEnv (D₁ :: Δ) B₁ B₂ (.sort .zero)) :
    BDefEq natEnv Δ (.forallE D₁ B₁) (.forallE D₂ B₂) (.sort .zero) := by
  have h1 := BDefEq.forallEDF hD hB hu trivial hu1 (by decide)
  exact .defeqDF (.sortDF (l := .imax u .zero) (l' := .zero) ⟨hu, trivial⟩ trivial (funext fun _ => rfl) (by simp [VLevel.eval, Lean.Nat.imax])) h1

private theorem liftN_one_inst_self' (a : VExpr) :
    ∀ (e : VExpr) (k : Nat), (e.liftN 1 k).inst a k = e
  | .bvar i, k => by
    simp only [VExpr.liftN, liftVar, VExpr.inst, instVar]
    by_cases h : i < k
    · simp [h]
    · have h1 : ¬(1 + i < k) := by omega
      have h2 : 1 + i ≠ k := by omega
      simp [h, h1, h2]
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f x, k => by simp only [VExpr.liftN, VExpr.inst, liftN_one_inst_self' a f k, liftN_one_inst_self' a x k]
  | .lam D B, k => by simp only [VExpr.liftN, VExpr.inst, liftN_one_inst_self' a D k, liftN_one_inst_self' a B (k + 1)]
  | .forallE D B, k => by simp only [VExpr.liftN, VExpr.inst, liftN_one_inst_self' a D k, liftN_one_inst_self' a B (k + 1)]
  | .proj _ _ e, k => by simp only [VExpr.liftN, VExpr.inst, liftN_one_inst_self' a e k]

private theorem closedN_succ_inst_bvar' (n : Nat) :
    ∀ (e : VExpr) (k : Nat), e.ClosedN (k + 1) → e.inst (.bvar n) k = e.liftN n k
  | .bvar i, k, h => by
    simp only [VExpr.ClosedN] at h
    simp only [VExpr.inst, instVar, VExpr.liftN, liftVar]
    by_cases hlt : i < k
    · simp [hlt]
    · have heq : i = k := by omega
      subst heq
      simp [Nat.lt_irrefl, Nat.add_comm]
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f x, k, ⟨hf, hx⟩ => by
    simp only [VExpr.inst, VExpr.liftN, closedN_succ_inst_bvar' n f k hf, closedN_succ_inst_bvar' n x k hx]
  | .lam D B, k, ⟨hD, hB⟩ => by
    simp only [VExpr.inst, VExpr.liftN, closedN_succ_inst_bvar' n D k hD, closedN_succ_inst_bvar' n B (k + 1) hB]
  | .forallE D B, k, ⟨hD, hB⟩ => by
    simp only [VExpr.inst, VExpr.liftN, closedN_succ_inst_bvar' n D k hD, closedN_succ_inst_bvar' n B (k + 1) hB]
  | .proj _ _ e, k, he => by
    simp only [VExpr.inst, VExpr.liftN, closedN_succ_inst_bvar' n e k he]

/-- Closed `natEnv` extractor for `falseS`: `natEnv ⊢ El ⊥ (er ⊥ [] ⊥) → ⊥`. -/
theorem er_falseS_imp :
    Thm (bounded natEnv) [] (imp (Friedman.El falseS (Friedman.er falseS [] falseS)) falseS) := by
  have hA : BDefEq natEnv [] falseS falseS (.sort .zero) := falseTy (env := bounded natEnv)
  have hAc : falseS.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have hbot_ty : BDefEq natEnv [] (Friedman.er falseS [] falseS) (Friedman.er falseS [] falseS) (.sort .zero) := by
    rw [Friedman.er_falseS]
    exact bdefeq_pi_prop' (.sortDF trivial trivial rfl rfl) trivial (by decide) (Friedman.El_ty hA (.bvar .zero))
  have hbot_cl : (Friedman.er falseS [] falseS).ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hbot_ty).1
  have hEl_ty : BDefEq natEnv [] (Friedman.El falseS (Friedman.er falseS [] falseS))
      (Friedman.El falseS (Friedman.er falseS [] falseS)) (.sort .zero) := Friedman.El_ty hA hbot_ty
  have hEl_cl : (Friedman.El falseS (Friedman.er falseS [] falseS)).ClosedN :=
    (Typing.HasType.closedN (env := bounded natEnv) hEl_ty).1
  refine Thm.introH (env := bounded natEnv) hEl_ty fun h => ?_
  rw [VExpr.lift, hEl_cl.liftN_eq (Nat.zero_le _)] at h
  rw [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)]
  have hElA : Thm (bounded natEnv) [Friedman.El falseS (Friedman.er falseS [] falseS)] (Friedman.El falseS falseS) := by
    have hA1 : BDefEq natEnv [Friedman.El falseS (Friedman.er falseS [] falseS)] falseS falseS (.sort .zero) := by
      simpa only [VExpr.lift, VExpr.liftN, hAc.liftN_eq (Nat.zero_le _)] using hA.weak natEnv_ordered
    have hbot1 : BDefEq natEnv [Friedman.El falseS (Friedman.er falseS [] falseS)]
        (Friedman.er falseS [] falseS) (Friedman.er falseS [] falseS) (.sort .zero) := by
      simpa only [VExpr.lift, VExpr.liftN, hbot_cl.liftN_eq (Nat.zero_le _)] using hbot_ty.weak natEnv_ordered
    refine Friedman.El_bind hA hbot1 hA1 h ?_
    have hb : Thm (bounded natEnv) [Friedman.er falseS [] falseS, Friedman.El falseS (Friedman.er falseS [] falseS)]
        (Friedman.er falseS [] falseS) := by
      have hh := Thm.hyp (env := bounded natEnv)
        (Γ := [Friedman.er falseS [] falseS, Friedman.El falseS (Friedman.er falseS [] falseS)]) .zero
      rwa [VExpr.lift, hbot_cl.liftN_eq (Nat.zero_le _)] at hh
    have hA2 : BDefEq natEnv [Friedman.er falseS [] falseS, Friedman.El falseS (Friedman.er falseS [] falseS)]
        falseS falseS (.sort .zero) := by
      simpa only [VExpr.lift, VExpr.liftN, hAc.liftN_eq (Nat.zero_le _)] using hA1.weak natEnv_ordered
    rw [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)]
    exact Friedman.El_intro hA hA2 (Friedman.er_falseS_elim hA hb)
  exact Friedman.El_elim_A hA hElA

/-- Closed `natEnv` extractor for `A := ∃ₒ k, a =ₒ b`:
`natEnv ⊢ El A (er A [] A) → A`. -/
theorem er_ex_eqN_imp {a b : VExpr}
    (ha : BDefEq natEnv [nat] a a nat) (hb : BDefEq natEnv [nat] b b nat)
    (haf : Friedman.flevel [1] a = 1) (hae : Friedman.er (ex (a =ₒ b)) [1] a = a)
    (hbf : Friedman.flevel [1] b = 1) (hbe : Friedman.er (ex (a =ₒ b)) [1] b = b) :
    Thm (bounded natEnv) []
      (imp (Friedman.El (ex (a =ₒ b)) (Friedman.er (ex (a =ₒ b)) [] (ex (a =ₒ b)))) (ex (a =ₒ b))) := by
  let A := ex (a =ₒ b)
  have hQ_ty : BDefEq natEnv [nat] (a =ₒ b) (a =ₒ b) (.sort .zero) := EqNTy (env := bounded natEnv) ha hb
  have hA : BDefEq natEnv [] A A (.sort .zero) := exTy (env := bounded natEnv) hQ_ty
  have hAc : A.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have hQcl : (a =ₒ b).ClosedN 1 := hQ_ty.toIsDefEq.closedN natEnv_ordered ⟨trivial, trivial⟩
  have hA_er_eq : Friedman.er A [] A =
      .forallE (.sort .zero)
        (Friedman.El A (.forallE
          (Friedman.El A (.forallE nat (Friedman.El A (.forallE (Friedman.El A (Friedman.er A [1, 1] (a.liftN 1 1 =ₒ b.liftN 1 1))) (Friedman.El A (.bvar 2))))))
          (Friedman.El A (.bvar 1)))) := by
    simp only [A, ex, all, imp, EqN_liftN, Friedman.er, Friedman.flevel, nat, VLevel.eval]
    rfl
  have hA_er_ty : BDefEq natEnv [] (Friedman.er A [] A) (Friedman.er A [] A) (.sort .zero) := by
    have h1 := Friedman.er_sound hA (Friedman.bdefeq_mono natEnv_le_clEnv hA) Friedman.FLevelOK.nil (by
      have ⟨_, ht⟩ := Friedman.bdefeq_flevel (Friedman.bdefeq_mono natEnv_le_clEnv hA) Friedman.FLevelOK.nil
      simp only [Friedman.flevel, VLevel.eval] at ht; omega)
    simpa only [Friedman.erCtx, Friedman.er] using h1
  have hEl_ty : BDefEq natEnv [] (Friedman.El A (Friedman.er A [] A)) (Friedman.El A (Friedman.er A [] A)) (.sort .zero) :=
    Friedman.El_ty hA hA_er_ty
  have hEl_cl : (Friedman.El A (Friedman.er A [] A)).ClosedN :=
    (Typing.HasType.closedN (env := bounded natEnv) hEl_ty).1
  have hQ_er_ty : BDefEq natEnv [nat] (Friedman.er A [1] (a =ₒ b)) (Friedman.er A [1] (a =ₒ b)) (.sort .zero) := by
    have h1 := Friedman.er_sound hA (Friedman.bdefeq_mono natEnv_le_clEnv hQ_ty)
      (Friedman.FLevelOK.nil.cons (by simp [Friedman.flevel, nat])) (by
      have ⟨_, ht⟩ := Friedman.bdefeq_flevel (Friedman.bdefeq_mono natEnv_le_clEnv hQ_ty)
        (Friedman.FLevelOK.nil.cons (by simp [Friedman.flevel, nat]))
      simp only [Friedman.flevel, VLevel.eval] at ht; omega)
    simpa [Friedman.erCtx, Friedman.er, Friedman.flevel, nat] using h1
  have hQ_lift_er : Friedman.er A [1, 1] (a.liftN 1 1 =ₒ b.liftN 1 1) = (Friedman.er A [1] (a =ₒ b)).liftN 1 1 := by
    simpa [EqN_liftN] using Friedman.er_liftN hAc 1 (a =ₒ b) [1] [] [1] rfl
  have hQ_inst_A : ((Friedman.er A [1] (a =ₒ b)).liftN 1 1).inst A 1 = Friedman.er A [1] (a =ₒ b) :=
    liftN_one_inst_self' A (Friedman.er A [1] (a =ₒ b)) 1
  have hA_ty_2 : BDefEq natEnv [Friedman.El A (Friedman.er A [1] (a =ₒ b)), nat] A A (.sort .zero) := by
    simpa only [List.append_nil, VExpr.liftN, hAc.liftN_eq (Nat.zero_le _)] using
      bdefeq_append' (Δ := [Friedman.El A (Friedman.er A [1] (a =ₒ b)), nat]) hA
  have hInner_ty := bdefeq_pi_prop' (Friedman.El_ty hA hQ_er_ty) trivial (by decide) (Friedman.El_ty hA hA_ty_2)
  have hStep_ty := bdefeq_pi_prop' hasNat_natEnv.bnatT trivial (by decide) (Friedman.El_ty hA hInner_ty)
  have hStep : Thm (bounded natEnv) []
      (Friedman.El A (.forallE nat (Friedman.El A (.forallE (Friedman.El A (Friedman.er A [1] (a =ₒ b))) (Friedman.El A A))))) := by
    refine Friedman.El_lam hA hasNat_natEnv.bnatT trivial (by decide) hInner_ty ?_
    refine Friedman.El_lam hA (Friedman.El_ty hA hQ_er_ty) trivial (by decide) hA_ty_2 ?_
    let Δ₂ := [Friedman.El A (Friedman.er A [1] (a =ₒ b)), nat]
    have hq_el : Thm (bounded natEnv) Δ₂ (Friedman.El A (Friedman.er A [1] (a =ₒ b)).lift) := by
      have hh := Thm.hyp (env := bounded natEnv) (Γ := Δ₂) .zero
      simpa only [Friedman.El_lift hAc] using hh
    refine Friedman.El_bind hA (hQ_er_ty.weak natEnv_ordered) hA_ty_2 hq_el ?_
    let Δ₃ := (Friedman.er A [1] (a =ₒ b)).lift :: Δ₂
    have ha3 : BDefEq natEnv Δ₃ a.lift.lift a.lift.lift nat :=
      (ha.weak natEnv_ordered).weak natEnv_ordered
    have hb3 : BDefEq natEnv Δ₃ b.lift.lift b.lift.lift nat :=
      (hb.weak natEnv_ordered).weak natEnv_ordered
    have hq3 : Thm (bounded natEnv) Δ₃ (Friedman.er A [0, 0, 1] (a.lift.lift =ₒ b.lift.lift)) := by
      have hh := Thm.hyp (env := bounded natEnv) (Γ := Δ₃) .zero
      have hlift : (Friedman.er A [1] (a =ₒ b)).lift.lift = Friedman.er A [0, 0, 1] (a.lift.lift =ₒ b.lift.lift) := by
        rw [← Friedman.er_lift hAc (k := 0), ← Friedman.er_lift hAc (k := 0)]
        simp only [EqN_liftN, VExpr.lift]
      exact hlift ▸ hh
    have heq_el : Thm (bounded natEnv) Δ₃ (Friedman.El A (a.lift.lift =ₒ b.lift.lift)) :=
      Friedman.er_eqN_elim hA ha3 hb3 (by simp [Friedman.flevel_lift, haf])
        (by rw [Friedman.er_lift hAc, Friedman.er_lift hAc, show A = ex (a =ₒ b) from rfl, hae])
        (by simp [Friedman.flevel_lift, hbf])
        (by rw [Friedman.er_lift hAc, Friedman.er_lift hAc, show A = ex (a =ₒ b) from rfl, hbe]) hq3
    have hA_ty_3 : BDefEq natEnv Δ₃ A A (.sort .zero) := by
      simpa only [List.append_nil, VExpr.liftN, hAc.liftN_eq (Nat.zero_le _)] using bdefeq_append' (Δ := Δ₃) hA
    have hA_lift : A.lift = A := by rw [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)]
    rw [hA_lift]
    refine Friedman.El_bind hA (EqNTy (env := bounded natEnv) ha3 hb3) hA_ty_3 heq_el ?_
    rw [hA_lift]
    let Δ₄ := (a.lift.lift =ₒ b.lift.lift) :: Δ₃
    have hA_ty_4 : BDefEq natEnv Δ₄ A A (.sort .zero) := by
      simpa only [List.append_nil, VExpr.liftN, hAc.liftN_eq (Nat.zero_le _)] using bdefeq_append' (Δ := Δ₄) hA
    refine Friedman.El_intro hA hA_ty_4 ?_
    have hwit : Thm (bounded natEnv) Δ₄ (a.lift.lift.lift =ₒ b.lift.lift.lift) := by
      have hh := Thm.hyp (env := bounded natEnv) (Γ := Δ₄) .zero
      simpa only [EqN_liftN] using hh
    have hQ_inst : (a =ₒ b).inst (.bvar 3) = (a.lift.lift.lift =ₒ b.lift.lift.lift) := by
      rw [closedN_succ_inst_bvar' 3 (a =ₒ b) 0 hQcl]
      simp only [EqN_liftN, VExpr.lift, VExpr.liftN_liftN]
    have h3 : BDefEq natEnv Δ₄ (.bvar 3) (.bvar 3) nat := by
      have h := BDefEq.bvar (env := natEnv) (Γ := Δ₄) (.succ (.succ (.succ .zero)))
      simpa [VExpr.lift, nat_liftN] using h
    have hQ_4 : BDefEq natEnv (nat :: Δ₄) (a =ₒ b) (a =ₒ b) (.sort .zero) :=
      bdefeq_insert_after_nat hQcl hQcl (show (VExpr.sort .zero).ClosedN 1 from trivial) hQ_ty Δ₄
    exact Thm.exI (env := bounded natEnv) hQ_4 h3 (hQ_inst ▸ hwit)
  -- Now introduce the premise `El A (er A [] A)` and extract `A`:
  refine Thm.introH (env := bounded natEnv) hEl_ty fun h => ?_
  let Γ₁ := [Friedman.El A (Friedman.er A [] A)]
  have h' : Thm (bounded natEnv) Γ₁ (Friedman.El A (Friedman.er A [] A)) := by
    rwa [VExpr.lift, hEl_cl.liftN_eq (Nat.zero_le _)] at h
  rw [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)]
  have hA_er_cl : (Friedman.er A [] A).ClosedN :=
    (Typing.HasType.closedN (env := bounded natEnv) hA_er_ty).1
  have hA_er_ty1 : BDefEq natEnv Γ₁ (Friedman.er A [] A) (Friedman.er A [] A) (.sort .zero) := by
    simpa only [VExpr.lift, VExpr.liftN, hA_er_cl.liftN_eq (Nat.zero_le _)] using
      hA_er_ty.weak natEnv_ordered (B := Friedman.El A (Friedman.er A [] A))
  rw [hA_er_eq] at h' hA_er_ty1
  have hA1 : BDefEq natEnv Γ₁ A A (.sort .zero) := by
    simpa only [VExpr.lift, VExpr.liftN, hAc.liftN_eq (Nat.zero_le _)] using hA.weak natEnv_ordered (B := Friedman.El A (Friedman.er A [] A))
  have hStep_ty1 : BDefEq natEnv Γ₁
      (.forallE nat (Friedman.El A (.forallE (Friedman.El A (Friedman.er A [1] (a =ₒ b))) (Friedman.El A A))))
      (.forallE nat (Friedman.El A (.forallE (Friedman.El A (Friedman.er A [1] (a =ₒ b))) (Friedman.El A A))))
      (.sort .zero) := by
    have hcl := (Typing.HasType.closedN (env := bounded natEnv) hStep_ty).1
    simpa only [VExpr.lift, hcl.liftN_eq (Nat.zero_le _), show (VExpr.sort .zero).liftN 1 0 = .sort .zero from rfl] using hStep_ty.weak natEnv_ordered (B := Friedman.El A (Friedman.er A [] A))
  have hBody_A := bdefeq_pi_prop' (Friedman.El_ty hA hStep_ty1) trivial (by decide)
    (Friedman.El_ty hA (by simpa only [VExpr.lift, VExpr.liftN, hAc.liftN_eq (Nat.zero_le _)] using hA1.weak natEnv_ordered))
  have h1 := Friedman.El_app hA hA_er_ty1 hA1 (by
    simpa [hQ_lift_er, Friedman.El_inst hAc, VExpr.inst, instVar, nat_inst, hQ_inst_A,
      hAc.liftN_eq (Nat.zero_le _)] using hBody_A) h'
  simp [hQ_lift_er, Friedman.El_inst hAc, VExpr.inst, instVar, nat_inst, hQ_inst_A,
    hAc.liftN_eq (Nat.zero_le _)] at h1
  have hStep1 : Thm (bounded natEnv) Γ₁
      (Friedman.El A (.forallE nat (Friedman.El A (.forallE (Friedman.El A (Friedman.er A [1] (a =ₒ b))) (Friedman.El A A))))) := by
    have hcl := (Typing.HasType.closedN (env := bounded natEnv) (Friedman.El_ty hA hStep_ty)).1
    have hw := hStep.weak (A := Friedman.El A (Friedman.er A [] A))
    rwa [VExpr.lift, hcl.liftN_eq (Nat.zero_le _)] at hw
  obtain ⟨es, hes⟩ := hStep1
  have h2 := Friedman.El_app hA hBody_A hes (by simpa only [hAc.instN_eq (Nat.zero_le _)] using hA1) h1
  rw [hAc.instN_eq (Nat.zero_le _)] at h2
  exact Friedman.El_elim_A hA h2

set_option maxHeartbeats 400000 in
/-- **Master Internalized Conservativity Theorem (zero `ZFSet`, zero `Classical.choice`)**:
for any closed `natEnv`-proposition `A` with `Friedman.flevel [] A = 1` and a closed `natEnv`
extractor `El A (er A [] A) → A`, `natEnv` proves `BProv A → BProvN A`! -/
theorem bprov_cl_imp_nat_of_extractor {A : VExpr}
    (hA : BDefEq natEnv [] A A (.sort .zero))
    (hflA : Friedman.flevel [] A = 1)
    (hextr : Thm (bounded natEnv) [] (imp (Friedman.El A (Friedman.er A [] A)) A)) :
    BProvable natEnv (imp (BProv A) (BProvN A)) := by
  have hAc : A.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have hWFA : ConstLevelsWF A := (constLevelsWF_of_bdefeq hA (fun _ h => nomatch h)).1
  obtain ⟨ext, hext⟩ := hextr
  have hext_cl : ext.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hext).1
  have himp_ty : BDefEq natEnv [] (imp (Friedman.El A (Friedman.er A [] A)) A)
      (imp (Friedman.El A (Friedman.er A [] A)) A) (.sort .zero) := by
    have hA_er : BDefEq natEnv [] (Friedman.er A [] A) (Friedman.er A [] A) (.sort .zero) := by
      have h1 := Friedman.er_sound hA (Friedman.bdefeq_mono natEnv_le_clEnv hA) Friedman.FLevelOK.nil (by omega)
      simpa only [Friedman.erCtx, Friedman.er] using h1
    exact impTy (env := bounded natEnv) (Friedman.El_ty hA hA_er) hA
  have himp_cl : (imp (Friedman.El A (Friedman.er A [] A)) A).ClosedN 0 :=
    (Typing.HasType.closedN (env := bounded natEnv) himp_ty).1
  show Thm (bounded natEnv) [] (imp (ProvC (bchkT clT) A) (ProvC (bchkT natT) A))
  ointro h
  unfold ProvC at h
  ocases h with hc
  generalize hΔ : [prf (bchkT clT) (numT (encExpr A)) (.bvar 0) =ₒ zero, nat, ProvC (bchkT clT) A] = Δ at hc ⊢
  have hkT : Tm (bounded natEnv) Δ (.bvar 1) := by subst hΔ; otype
  obtain ⟨k, l⟩ := (bprf_iff (T := clT) (by otype) hkT).1 hc
  obtain ⟨hcert, hj⟩ := prfT_inv (by otype) hkT k
  let e := fldT 1 (jT (.bvar 1))
  have heT : Tm (bounded natEnv) Δ e := by otype
  have hd : Thm (bounded natEnv) Δ (BDeriv clT zero e e (numT (encExpr A))) :=
    BDeriv.intro Obj.zeroTy heT heT (by otype) hkT hcert l hj
  -- `S (flevelT e 0) = flevelT A 0 = lit 1`, so `flevelT e 0 = 0`:
  have hfl_rel := (bdefeq_flevel_obj Obj.zeroTy heT heT (by otype) Obj.zeroTy hd CtxSortsOKT_zero FLevelOKT_zero).2
  have hfl_A : Thm (bounded natEnv) Δ (flevelT (numT (encExpr A)) zero =ₒ lit 1) := by
    have h := flevelT_of_expr (env := bounded natEnv) (Γ := Δ) A [] hAc hWFA Obj.zeroTy
    simpa only [consLits, hflA] using h
  have hfl_e0 : Thm (bounded natEnv) Δ (flevelT e zero =ₒ zero) :=
    (succ_inj (by otype) Obj.zeroTy).mp (otrans hfl_rel hfl_A)
  -- Apply Theorem B (`friedman_main_obj`) at empty context `(0, 0)`:
  obtain ⟨_, _, _, hmain⟩ := friedman_main_obj hA Obj.zeroTy Obj.zeroTy heT heT (by otype) hd FCtxWF2T_zero
  have hinh := Thm.conjE1 (by otype) (by otype) (hmain.mp hfl_e0)
  -- Rewrite `fCtxT zero zero = 0` and `ElT (encExpr A) (erT ... A 0) = numT (encExpr (El A (er A [] A)))`:
  have her_A : Thm (bounded natEnv) Δ (erT (encExpr A) (numT (encExpr A)) zero =ₒ numT (encExpr (Friedman.er A [] A))) := by
    have h := erT_of_expr (env := bounded natEnv) (Γ := Δ) hAc A [] hAc hWFA Obj.zeroTy
    simpa only [consLits] using h
  have hty_eq : Thm (bounded natEnv) Δ
      (ElT (encExpr A) (erT (encExpr A) (numT (encExpr A)) zero) =ₒ
        numT (encExpr (Friedman.El A (Friedman.er A [] A)))) := by
    orw_ [her_A, osymm (numT_enc_El hAc (Friedman.er A [] A))]
  have hinh' : Thm (bounded natEnv) Δ (BInhabT zero (numT (encExpr (Friedman.El A (Friedman.er A [] A))))) :=
    BInhabT_congr (by otype) Obj.zeroTy (by otype) (by otype) (fCtxT_zero Obj.zeroTy) hty_eq hinh
  -- Unpack the `natT`-proof of `El A (er A [] A)` and apply the closed extractor `ext`:
  unfold BInhabT at hinh'
  refine Thm.exEHT (by otype) (by otype) hinh' fun he' hd' => ?_
  let Δ1 := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) hd'
  have hd_ext : Thm (bounded natEnv) Δ1
      (BDeriv natT zero (numT (encExpr ext)) (numT (encExpr ext))
        (numT (encExpr (imp (Friedman.El A (Friedman.er A [] A)) A)))) :=
    BDeriv.of_closed hext_cl hext_cl himp_cl hext Obj.zeroTy
  have hfor_eq : Thm (bounded natEnv) Δ1
      (numT (encExpr (imp (Friedman.El A (Friedman.er A [] A)) A)) =ₒ
        tagT 7 5 (pair (numT (encExpr (Friedman.El A (Friedman.er A [] A)))) (numT (encExpr A)))) := by
    unfold Obj.imp
    rw [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)]
    exact numT_enc_forallE (Friedman.El A (Friedman.er A [] A)) A
  have hd_ext' := bcongr_ty hfor_eq hd_ext
  have hd'_n : Thm (bounded natEnv) Δ1
      (BDeriv natT zero (.bvar 1) (.bvar 1) (numT (encExpr (Friedman.El A (Friedman.er A [] A))))) :=
    hd'.cast (by simp only [VExpr_lift_nr, obj_simp])
  have happ := bappDF hd_ext' hd'_n
  have hdA : Thm (bounded natEnv) Δ1
      (BDeriv natT zero (tagT 7 3 (pair (numT (encExpr ext)) (.bvar 1)))
        (tagT 7 3 (pair (numT (encExpr ext)) (.bvar 1))) (numT (encExpr A))) :=
    bcongr_ty (instT_closed_expr (env := bounded natEnv) A 0 hAc (by otype : Tm (bounded natEnv) Δ1 (.bvar 1)) Obj.zeroTy (zero_le Obj.zeroTy)) happ
  -- Unpack the `natT`-certificate for `A` to conclude `ProvC (bchkT natT) A`:
  unfold BDeriv at hdA
  refine Thm.exEHT (by otype) (by otype) hdA fun hc' hpair => ?_
  onorm_c at hc' hpair ⊢
  let Δ2 := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) hpair
  have hcert' : Thm (bounded natEnv) Δ2 (certT natT (fun _ => true) (.bvar 1) =ₒ zero) := oconjE1 hpair
  have hlj' := oconjE2 hpair
  have hleaf' : Thm (bounded natEnv) Δ2 (leafT (.bvar 1) =ₒ zero) := oconjE1 hlj'
  have hj' := oconjE2 hlj'
  have hprf' := prfT_of_cert (T := natT) (by otype) hc' (by otype) hcert' hj'
  have hbprf' := (bprf_iff (T := natT) (by otype) hc').2 ⟨hprf', hleaf'⟩
  exact prov_intro (T := bchkT natT) hc' hbprf'

end ClosedExtraction

end Incomplete.ElimDNE

/-! ### Unconditional Internalized Headline Theorems (`namespace Incomplete`) -/

namespace Incomplete
open Lean4Lean Obj PR ElimDNE

/-- **Internalized equiconsistency (forward direction, zero `ZFSet`, zero `Classical.choice`)**:
`BProvable natEnv (BProv ⊥ →ₒ BProvN ⊥)`. -/
theorem bprov_cl_imp_nat_false : BProvable natEnv (imp (BProv falseS) (BProvN falseS)) :=
  bprov_cl_imp_nat_of_extractor (falseTy (env := bounded natEnv))
    (by simp [falseS, Friedman.flevel, VLevel.eval]) er_falseS_imp

/-- **Internalized $\Sigma_1$-conservativity for any checker `ProvC T P`**
(zero `ZFSet`, zero `Classical.choice`):
`BProvable natEnv (BProv (ProvC T P) →ₒ BProvN (ProvC T P))`. -/
theorem bprov_cl_imp_nat_provC (T : PR) (P : VExpr) :
    BProvable natEnv (imp (BProv (ProvC T P)) (BProvN (ProvC T P))) := by
  have hb0 : BDefEq natEnv [nat] (.bvar 0) (.bvar 0) nat := by
    have h0 := BDefEq.bvar (env := natEnv) (Γ := [nat]) .zero
    simpa [VExpr.lift, nat_liftN] using h0
  have ha : BDefEq natEnv [nat] (prf T (numT (encExpr P)) (.bvar 0))
      (prf T (numT (encExpr P)) (.bvar 0)) nat :=
    evTy (env := bounded natEnv) (.cons (evTy (env := bounded natEnv) .nil) (.cons hb0 .nil))
  have hb : BDefEq natEnv [nat] zero zero nat := hasNat_natEnv.bzeroT
  have hA : BDefEq natEnv [] (ProvC T P) (ProvC T P) (.sort .zero) :=
    ProvTy (env := bounded natEnv) T P
  have hAc : (ProvC T P).ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have hev := Friedman.flevel_er_ev hAc T [numT (encExpr P), .bvar 0] [1] fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Friedman.flevel_er_numT hAc (encExpr P) [1]
    · exact ⟨by simp [Friedman.flevel], by simp [Friedman.er]⟩
  have hflA : Friedman.flevel [] (ProvC T P) = 1 := by
    simp [ProvC, ex, all, imp, Friedman.flevel, VLevel.eval, nat, VExpr.lift, VExpr.liftN, liftVar]
  exact bprov_cl_imp_nat_of_extractor hA hflA
    (er_ex_eqN_imp ha hb hev.1 hev.2 (by simp [zero, Friedman.flevel]) (by simp [zero, Friedman.er, Friedman.flevel]))

/-- **Internalized $\Sigma_1$-conservativity for `BProvN P`** (zero `ZFSet`, zero `Classical.choice`). -/
theorem bprov_cl_imp_nat_bprovN (P : VExpr) :
    BProvable natEnv (imp (BProv (BProvN P)) (BProvN (BProvN P))) :=
  bprov_cl_imp_nat_provC (bchkT natT) P

/-- **Internalized $\Sigma_1$-conservativity for `BProv P`** (zero `ZFSet`, zero `Classical.choice`). -/
theorem bprov_cl_imp_nat_bprov (P : VExpr) :
    BProvable natEnv (imp (BProv (BProv P)) (BProvN (BProv P))) :=
  bprov_cl_imp_nat_provC (bchkT clT) P

/-- **Internalized Equiconsistency (`□_c ⊥ ↔ □ᵢ ⊥`)** inside `BProvable natEnv`
(zero `ZFSet`, zero `Classical.choice`). -/
theorem bcon_nat_iff_cl : BProvable natEnv (iff (BProv falseS) (BProvN falseS)) :=
  Thm.iffI (env := bounded natEnv) (ProvTy (env := bounded natEnv) (bchkT clT) falseS)
    (ProvTy (env := bounded natEnv) (bchkT natT) falseS)
    bprov_cl_imp_nat_false (bprovN_imp_bprov falseS)

/-- Iterated classical bounded provability `□_c^n P`. -/
noncomputable def iterBProv : Nat → VExpr → VExpr
  | 0, P => P
  | n + 1, P => BProv (iterBProv n P)

/-- Iterated constructive bounded provability `□ᵢ^n P`. -/
noncomputable def iterBProvN : Nat → VExpr → VExpr
  | 0, P => P
  | n + 1, P => BProvN (iterBProvN n P)

private theorem iterBProvTy (n : Nat) {P : VExpr} (hP : (bounded natEnv).HasType [] P (.sort .zero)) :
    (bounded natEnv).HasType [] (iterBProv n P) (.sort .zero) := by
  induction n with
  | zero => exact hP
  | succ n _ => exact ProvTy (env := bounded natEnv) (bchkT clT) (iterBProv n P)

private theorem iterBProvNTy (n : Nat) {P : VExpr} (hP : (bounded natEnv).HasType [] P (.sort .zero)) :
    (bounded natEnv).HasType [] (iterBProvN n P) (.sort .zero) := by
  induction n with
  | zero => exact hP
  | succ n _ => exact ProvTy (env := bounded natEnv) (bchkT natT) (iterBProvN n P)

/-- Helper: `BProvN` monotonicity from a `BProvable natEnv` implication. -/
private theorem bprovN_imp_of_nat {A B : VExpr}
    (hB : (bounded natEnv).HasType [] B (.sort .zero))
    (h : BProvable natEnv (imp A B)) : BProvable natEnv (imp (BProvN A) (BProvN B)) := by
  have hB_cl : B.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hB).1
  obtain ⟨c, hc⟩ := bchkNat_isChecker.closed h
  have hbox : Thm (bounded natEnv) [] (BProvN (imp A B)) :=
    prov_intro (env := bounded natEnv) (T := bchkT natT) (by otype : Tm (bounded natEnv) [] (numT c)) hc
  exact (prov_mp (env := bounded natEnv) bchkNat_isChecker.mpT hB_cl).mp hbox

/-- Helper: `BProv` monotonicity from a `BProvable natEnv` implication. -/
private theorem bprov_imp_of_nat {A B : VExpr}
    (hB : (bounded natEnv).HasType [] B (.sort .zero))
    (h : BProvable natEnv (imp A B)) : BProvable natEnv (imp (BProv A) (BProv B)) := by
  have hB_cl : B.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hB).1
  obtain ⟨e, he⟩ := h
  have hmp : Thm (bounded natEnv) [] (imp (BProv (imp A B)) (imp (BProv A) (BProv B))) := bprov_mp_nat hB_cl
  have hbox : Thm (bounded natEnv) [] (BProv (imp A B)) := bprov_of_cl ⟨e, Friedman.bdefeq_mono natEnv_le_clEnv he⟩
  exact hmp.mp hbox

/-- **Iterated Consistency Ruler Lock (`∀ n, natEnv ⊢ □_c^n ⊥ ↔ □ᵢ^n ⊥`)**
(zero `ZFSet`, zero `Classical.choice`). -/
theorem bcon_iterated_lock : ∀ n : Nat, BProvable natEnv (iff (iterBProv n falseS) (iterBProvN n falseS))
  | 0 =>
    have hf : (bounded natEnv).HasType [] falseS (.sort .zero) := falseTy (env := bounded natEnv)
    Thm.iffI (env := bounded natEnv) hf hf (Thm.introH (env := bounded natEnv) hf fun h => h)
      (Thm.introH (env := bounded natEnv) hf fun h => h)
  | n + 1 => by
    have ih : Thm (bounded natEnv) [] (iff (iterBProv n falseS) (iterBProvN n falseS)) := bcon_iterated_lock n
    have hC := iterBProvTy n (falseTy (env := bounded natEnv))
    have hN := iterBProvNTy n (falseTy (env := bounded natEnv))
    have hC_imp_N : BProvable natEnv (imp (iterBProv n falseS) (iterBProvN n falseS)) :=
      Thm.iffE1 (env := bounded natEnv) hC hN ih
    have hN_imp_C : BProvable natEnv (imp (iterBProvN n falseS) (iterBProv n falseS)) :=
      Thm.iffE2 (env := bounded natEnv) hC hN ih
    have hC1 : (bounded natEnv).HasType [] (BProv (iterBProv n falseS)) (.sort .zero) :=
      ProvTy (env := bounded natEnv) (bchkT clT) (iterBProv n falseS)
    have hN1 : (bounded natEnv).HasType [] (BProvN (iterBProvN n falseS)) (.sort .zero) :=
      ProvTy (env := bounded natEnv) (bchkT natT) (iterBProvN n falseS)
    -- Forward: `BProv (iterBProv n ⊥) → BProv (iterBProvN n ⊥) → BProvN (iterBProvN n ⊥)`
    have hfwd : Thm (bounded natEnv) [] (imp (BProv (iterBProv n falseS)) (BProvN (iterBProvN n falseS))) := by
      have h1 : Thm (bounded natEnv) [] (imp (BProv (iterBProv n falseS)) (BProv (iterBProvN n falseS))) :=
        bprov_imp_of_nat hN hC_imp_N
      have h2 : Thm (bounded natEnv) [] (imp (BProv (iterBProvN n falseS)) (BProvN (iterBProvN n falseS))) := by
        cases n with
        | zero => exact bprov_cl_imp_nat_false
        | succ k => exact bprov_cl_imp_nat_bprovN (iterBProvN k falseS)
      exact imp_trans (env := bounded natEnv) hC1 hN1 h1 h2
    -- Backward: `BProvN (iterBProvN n ⊥) → BProvN (iterBProv n ⊥) → BProv (iterBProv n ⊥)`
    have hbwd : Thm (bounded natEnv) [] (imp (BProvN (iterBProvN n falseS)) (BProv (iterBProv n falseS))) :=
      imp_trans (env := bounded natEnv) hN1 hC1
        (bprovN_imp_of_nat hC hN_imp_C) (bprovN_imp_bprov (iterBProv n falseS))
    exact Thm.iffI (env := bounded natEnv) hC1 hN1 hfwd hbwd

/-- **Formalized Boxed Markov's Principle inside `BProvable natEnv`**
(zero `ZFSet`, zero `Classical.choice`):
`BProvable natEnv (BProvN (¬ₒ ¬ₒ BProvN P) →ₒ BProvN (BProvN P))`. -/
theorem bmarkov_formalized (P : VExpr) :
    BProvable natEnv (imp (BProvN (neg (neg (BProvN P)))) (BProvN (BProvN P))) := by
  have h1 : Thm (bounded natEnv) [] (imp (BProvN (neg (neg (BProvN P)))) (BProv (neg (neg (BProvN P))))) :=
    bprovN_imp_bprov (neg (neg (BProvN P)))
  have hcl_dne : BProvable clEnv (imp (neg (neg (BProvN P))) (BProvN P)) :=
    imp_dne (env := bounded clEnv) (ProvTy (env := bounded clEnv) (bchkT natT) P) clEnv_dne
  have hmp : Thm (bounded natEnv) [] (imp (BProv (imp (neg (neg (BProvN P))) (BProvN P)))
      (imp (BProv (neg (neg (BProvN P)))) (BProv (BProvN P)))) :=
    bprov_mp_nat (Prov_closed (bchkT natT) P)
  have hbox : Thm (bounded natEnv) [] (BProv (imp (neg (neg (BProvN P))) (BProvN P))) :=
    bprov_of_cl hcl_dne
  have h2 : Thm (bounded natEnv) [] (imp (BProv (neg (neg (BProvN P)))) (BProv (BProvN P))) :=
    hmp.mp hbox
  have h3 : Thm (bounded natEnv) [] (imp (BProv (BProvN P)) (BProvN (BProvN P))) :=
    bprov_cl_imp_nat_bprovN P
  exact imp_trans (env := bounded natEnv) (ProvTy (env := bounded natEnv) (bchkT natT) _)
    (ProvTy (env := bounded natEnv) (bchkT natT) _)
    (imp_trans (env := bounded natEnv) (ProvTy (env := bounded natEnv) (bchkT natT) _)
      (ProvTy (env := bounded natEnv) (bchkT clT) _) h1 h2) h3

/-! ### Section 5: Strict Modal Separation & Arithmetical Realization of Bimodal Ignition -/

/-- **Strict Double Separation `iGL ⊊ PL(natEnv) ⊊ PL(clEnv)`**:
1. The letterless boxed Markov formula `M_boxed := □(¬¬□⊥) → □□⊥` is unprovable in `iGL`,
   yet its arithmetical realization is provable in `BProvable natEnv` (for every valuation `σ`).
2. The letterless unboxed Markov formula `M_unboxed := ¬¬□⊥ → □⊥` is unprovable in `BProvable natEnv`,
   yet provable in `BProvable clEnv` (for every valuation `σ`). -/
theorem strict_modal_separation :
    let M_boxed : IModal := .imp (.box (.neg (.neg (.box .bot)))) (.box (.box .bot))
    let M_unboxed : IModal := .imp (.neg (.neg (.box .bot))) (.box .bot)
    (¬IModal.iGL M_boxed ∧ ∀ σ, BProvable natEnv (M_boxed.brealN σ)) ∧
    (∀ σ, ¬BProvable natEnv (M_unboxed.brealN σ) ∧ BProvable clEnv (M_unboxed.brealN σ)) := by
  refine ⟨⟨IModal.not_iGL_markov_boxBot, fun σ => ?_⟩, fun σ => ⟨?_, ?_⟩⟩
  · exact bmarkov_formalized falseS
  · exact bnot_dne_boxBot
  · exact imp_dne (env := bounded clEnv) (ProvTy (env := bounded clEnv) (bchkT natT) falseS) clEnv_dne

/-- **Arithmetical Realization of Ruler-Locked Bimodal Ignition & Three-Zone Stratification**
inside the constructive–classical pair `(natEnv, clEnv)` with `□ᵢ := BProvN` and `□_c := BProv`:

Let `X₀ := □ᵢ⊥ ∨ ¬□ᵢ⊥` (letterless LEM) and `X₁ := □_c X₀ → □ᵢ X₀` (transfer at `X₀`):
1. **Zone 1 (Ruler Lock)**: `∀ n, natEnv ⊢ □_c^n ⊥ ↔ □ᵢ^n ⊥` (purely syntactic).
2. **Self-Ignition Fixed Point**: `natEnv ⊢ □ᵢ⊥ ↔ □ᵢ(¬X₀)` and
   `natEnv ⊢ X₀ ↔ (□ᵢ(¬X₀) ∨ ¬□ᵢ(¬X₀))` (purely syntactic).
3. **Zone 2 (Constructive Hole)**: `clEnv ⊢ X₀` and `natEnv ⊢ □_c X₀`, yet
   `natEnv ⊬ X₀` and `natEnv ⊬ □ᵢ X₀`.
4. **Zone 3 (Absolute Blind Spot)**: `natEnv ⊬ X₁` and `clEnv ⊬ X₁`. -/
theorem bimodal_ignition_realization :
    let X₀ : VExpr := disj (BProvN falseS) (neg (BProvN falseS))
    let X₁ : VExpr := imp (BProv X₀) (BProvN X₀)
    (∀ n, BProvable natEnv (iff (iterBProv n falseS) (iterBProvN n falseS))) ∧
    BProvable natEnv (iff (BProvN falseS) (BProvN (neg X₀))) ∧
    (BProvable clEnv X₀ ∧ BProvable natEnv (BProv X₀) ∧ ¬BProvable natEnv X₀ ∧ ¬BProvable natEnv (BProvN X₀)) ∧
    (¬BProvable natEnv X₁ ∧ ¬BProvable clEnv X₁) := by
  intro X₀ X₁
  have hP : (bounded natEnv).HasType [] (BProvN falseS) (.sort .zero) := ProvTy (env := bounded natEnv) (bchkT natT) falseS
  have hNP : (bounded natEnv).HasType [] (neg (BProvN falseS)) (.sort .zero) := negTy (env := bounded natEnv) hP
  have hX₀ : (bounded natEnv).HasType [] X₀ (.sort .zero) := disjTy (env := bounded natEnv) hP hNP
  have hNX₀ : (bounded natEnv).HasType [] (neg X₀) (.sort .zero) := negTy (env := bounded natEnv) hX₀
  have hf : (bounded natEnv).HasType [] falseS (.sort .zero) := falseTy (env := bounded natEnv)
  -- `clEnv ⊢ X₀`:
  have hclX₀ : Thm (bounded clEnv) [] X₀ := bprov_cl_sound_ext (by
    obtain ⟨e, he⟩ := bhole_lem_boxBot.1
    exact ⟨e, Friedman.bdefeq_mono natEnv_le_clEnv he⟩)
  -- Part 2: `natEnv ⊢ □ᵢ⊥ ↔ □ᵢ(¬X₀)`
  have hign : BProvable natEnv (iff (BProvN falseS) (BProvN (neg X₀))) := by
    -- `⊥ → ¬X₀` in `natEnv`, hence `□ᵢ⊥ → □ᵢ(¬X₀)`
    have hbot_imp : BProvable natEnv (imp falseS (neg X₀)) :=
      Thm.introH (env := bounded natEnv) hf fun h =>
        Thm.exfalso (env := bounded natEnv)
          (h.cast (by rw [VExpr.lift, (Typing.HasType.closedN (env := bounded natEnv) hf).1.liftN_eq (Nat.zero_le _)]))
          (weakTy (env := bounded natEnv) hNX₀)
    have hfwd : Thm (bounded natEnv) [] (imp (BProvN falseS) (BProvN (neg X₀))) :=
      bprovN_imp_of_nat hNX₀ hbot_imp
    -- `clEnv ⊢ X₀` gives `clEnv ⊢ ¬X₀ → ⊥`, hence `natEnv ⊢ □_c(¬X₀ → ⊥)`,
    -- so `□ᵢ(¬X₀) → □_c(¬X₀) → □_c ⊥ → □ᵢ ⊥`!
    have hcl_nx : BProvable clEnv (imp (neg X₀) falseS) := by
      have hNX₀_cl : (bounded clEnv).HasType [] (neg X₀) (.sort .zero) := Friedman.bdefeq_mono natEnv_le_clEnv hNX₀
      have hX₀_cl : (bounded clEnv).HasType [] X₀ (.sort .zero) := Friedman.bdefeq_mono natEnv_le_clEnv hX₀
      refine Thm.introH (env := bounded clEnv) hNX₀_cl fun hnx => ?_
      have hnx' : Thm (bounded clEnv) [neg X₀] (neg X₀) :=
        hnx.cast (by rw [VExpr.lift, (Typing.HasType.closedN (env := bounded clEnv) hNX₀_cl).1.liftN_eq (Nat.zero_le _)])
      have hx' : Thm (bounded clEnv) [neg X₀] X₀ :=
        (hclX₀.weak (A := neg X₀)).cast (by rw [VExpr.lift, (Typing.HasType.closedN (env := bounded clEnv) hX₀_cl).1.liftN_eq (Nat.zero_le _)])
      have hres := hnx'.mp hx'
      exact hres.cast (by rw [VExpr.lift, (Typing.HasType.closedN (env := bounded clEnv) (falseTy (env := bounded clEnv))).1.liftN_eq (Nat.zero_le _)])
    have hb1 : Thm (bounded natEnv) [] (imp (BProvN (neg X₀)) (BProv (neg X₀))) := bprovN_imp_bprov (neg X₀)
    have hmp2 : Thm (bounded natEnv) [] (imp (BProv (imp (neg X₀) falseS)) (imp (BProv (neg X₀)) (BProv falseS))) :=
      bprov_mp_nat (Typing.HasType.closedN (env := bounded natEnv) hf).1
    have hbox2 : Thm (bounded natEnv) [] (BProv (imp (neg X₀) falseS)) := bprov_of_cl hcl_nx
    have hb2 : Thm (bounded natEnv) [] (imp (BProv (neg X₀)) (BProv falseS)) := hmp2.mp hbox2
    have hbwd : Thm (bounded natEnv) [] (imp (BProvN (neg X₀)) (BProvN falseS)) :=
      imp_trans (env := bounded natEnv) (ProvTy (env := bounded natEnv) (bchkT natT) _)
        (ProvTy (env := bounded natEnv) (bchkT natT) _)
        (imp_trans (env := bounded natEnv) (ProvTy (env := bounded natEnv) (bchkT natT) _)
          (ProvTy (env := bounded natEnv) (bchkT clT) _) hb1 hb2)
        bprov_cl_imp_nat_false
    exact Thm.iffI (env := bounded natEnv) (ProvTy (env := bounded natEnv) (bchkT natT) falseS)
      (ProvTy (env := bounded natEnv) (bchkT natT) (neg X₀)) hfwd hbwd
  -- Part 4: `clEnv ⊬ X₁` (and hence `natEnv ⊬ X₁`)
  have hnot_cl_X₁ : ¬BProvable clEnv X₁ := fun hX₁ => by
    have hX₁' : Thm (bounded clEnv) [] X₁ := hX₁
    have hbx₀_cl : Thm (bounded clEnv) [] (BProv X₀) := by
      obtain ⟨e, he⟩ := bhole_lem_boxBot.1
      exact ⟨e, Friedman.bdefeq_mono natEnv_le_clEnv he⟩
    have hbnx₀_cl : BProvable clEnv (BProvN X₀) := hX₁'.mp hbx₀_cl
    exact bhole_lem_boxBot.2 (bprovN_cl_sound_ext hbnx₀_cl)
  have hnot_nat_X₁ : ¬BProvable natEnv X₁ := fun h => by
    obtain ⟨e, he⟩ := h
    exact hnot_cl_X₁ ⟨e, Friedman.bdefeq_mono natEnv_le_clEnv he⟩
  refine ⟨bcon_iterated_lock, hign,
    ⟨hclX₀, bhole_lem_boxBot.1, bhole_lem_boxBot.2, fun h => bhole_lem_boxBot.2 (bprovN_sound_ext h)⟩,
    ⟨hnot_nat_X₁, hnot_cl_X₁⟩⟩

end Incomplete
