module

public import Incomplete.Int.Modal
public import Incomplete.ClEnv
import all Lean.Level
import all Init.Prelude
meta import Lean.Elab.Command

/-!
# Constructive Friedman $A$-translation for `BDefEq clEnv → BDefEq natEnv`

For any closed proposition `A : VExpr` in `natEnv` (`BDefEq natEnv [] A A (.sort .zero)`), we build
a purely syntactic (`ZFSet`-free, constructive object-level output) Friedman $A$-translation
eliminating `Classical.dne` from `BDefEq clEnv`:

1. **Syntactic level `flevel γ e`**: a computable function determining the exact universe level of
   every expression in `BDefEq clEnv` (`0` = proof of a `Prop`, `1` = term of a `Type 0`,
   `2` = `Type 0` or `Type 1` function, `3` = `Type 0` as sort), proved invariant under `BDefEq`
   (`bdefeq_flevel`).
2. **Proof-erasing translation `er A γ e`**: maps every `flevel = 0` term to `trueI`, translates
   `∀ x : D, B` into `∀ x : D*, El A B*` when `B : Prop` (with `El A P := (P → A) → A`), replaces
   proof domains `D : Prop` of `Type 0`/`Type 1` products by `trueS`, and leaves `Nat`, `Nat.zero`,
   `Nat.succ`, `Nat.rec.{1}`, `iotaZero.{1}`, `iotaSucc.{1}` untouched.
   Because `er A γ e` never references any proof variable (`γ[i] = 0`) and `trueS` is inhabited by
   `trueI` with `proofIrrel`, `er_sound` translates every `flevel ≥ 1` judgment directly into
   `BDefEq natEnv` without ever touching `dneName`.
3. **Proof translation `friedman_proof`**: inhabits `El A (er A γ T)` in `natEnv` for every
   `BDefEq clEnv Γ e₁ e₂ T` of `Prop` sort, interpreting `dneName` directly (since
   `er A [] falseS = ∀ p : Prop, El A p` is equivalent to `A`) and `Nat.rec.{0}` via `natEnv`'s
   own `Nat.rec.{0}` at the `El A`-wrapped motive.

Instantiating `A` to `ProvC T P` and `falseS` yields unconditionally (purely syntactic, zero
`ZFSet`; ambient Lean proofs inherit `Classical.choice` only transitively through core
`String`/`Char` and encoding machinery, as reported by `#print axioms`):

- `bsigma_conservative_provC`: `BProvable clEnv (ProvC T P) → BProvable natEnv (ProvC T P)`
- `bsigma_conservative_bprovN`: `BProvable clEnv (BProvN P) → BProvable natEnv (BProvN P)`
- `bsigma_conservative_bprov`: `BProvable clEnv (BProv P) → BProvable natEnv (BProv P)`
- `bsigma_conservative_false`: `BProvable clEnv falseS → BProvable natEnv falseS`
- `bmarkov_rule_provC`: `BProvable natEnv (¬ₒ ¬ₒ ProvC T P) → BProvable natEnv (ProvC T P)`
- `bmarkov_rule_bprovN`: `BProvable natEnv (¬ₒ ¬ₒ BProvN P) → BProvable natEnv (BProvN P)`
-/

@[expose] public section

namespace Incomplete
open Lean4Lean
open VExpr Obj

namespace Friedman

/-! ### Helper lemmas for `BDefEq natEnv` -/

private theorem vlevel_eval_wf : ∀ {l : VLevel}, l.WF 0 → ∀ ls, l.eval ls = l.eval []
  | .zero, _, _ => rfl
  | .succ l, h, ls => show l.eval ls + 1 = l.eval [] + 1 from congrArg (· + 1) (vlevel_eval_wf (l := l) h ls)
  | .max l₁ l₂, ⟨h1, h2⟩, ls => by simp [VLevel.eval, vlevel_eval_wf h1 ls, vlevel_eval_wf h2 ls]
  | .imax l₁ l₂, ⟨h1, h2⟩, ls => by simp [VLevel.eval, vlevel_eval_wf h1 ls, vlevel_eval_wf h2 ls]
  | .param _, h, _ => nomatch h

private theorem vlevel_equiv_of_eval {l₁ l₂ : VLevel} (h1 : l₁.WF 0) (h2 : l₂.WF 0)
    (heq : l₁.eval [] = l₂.eval []) : l₁ ≈ l₂ := funext fun ls => by
  rw [vlevel_eval_wf h1 ls, vlevel_eval_wf h2 ls, heq]

private theorem bdefeq_prop_sort_eq {Δ : List VExpr} {l : VLevel} (hl : l.WF 0) (he : l.eval [] = 0) :
    BDefEq natEnv Δ (.sort .zero) (.sort l) (.sort (.succ .zero)) :=
  .sortDF (l := .zero) (l' := l) trivial hl (vlevel_equiv_of_eval (l₁ := .zero) trivial hl he.symm) rfl

private theorem bdefeq_sort_zero_of {Δ : List VExpr} {P₁ P₂ : VExpr} {l : VLevel}
    (hl : l.WF 0) (he : l.eval [] = 0) (h : BDefEq natEnv Δ P₁ P₂ (.sort l)) :
    BDefEq natEnv Δ P₁ P₂ (.sort .zero) :=
  .defeqDF (bdefeq_prop_sort_eq hl he).symm h

private theorem bdefeq_to_sort_zero {Δ : List VExpr} {P₁ P₂ : VExpr} {l : VLevel}
    (hl : l.WF 0) (he : l.eval [] = 0) (h : BDefEq natEnv Δ P₁ P₂ (.sort .zero)) :
    BDefEq natEnv Δ P₁ P₂ (.sort l) :=
  .defeqDF (bdefeq_prop_sort_eq hl he) h

private theorem subst_liftN_eq (n : Nat) : ∀ (e : VExpr) (k : Nat) (σ : Subst),
    (e.liftN n k).subst σ = e.subst (fun i => σ (liftVar n i k) : Subst)
  | .bvar _, _, _ => rfl
  | .sort _, _, _ | .const .., _, _ => rfl
  | .app f a, k, σ => by simp only [VExpr.liftN, VExpr.subst, subst_liftN_eq n f, subst_liftN_eq n a]
  | .lam A b, k, σ | .forallE A b, k, σ => by
    simp only [VExpr.liftN, VExpr.subst, subst_liftN_eq n A, subst_liftN_eq n b]
    congr 1; apply congrArg (b.subst); funext i
    cases i <;> simp [Subst.lift, liftVar_zero, liftVar_succ]
  | .proj _ _ e, k, σ => by simp only [VExpr.liftN, VExpr.subst, subst_liftN_eq n e]

private theorem lift_eq_subst (e : VExpr) : e.lift = e.subst (fun i => .bvar (i + 1) : Subst) := by
  have h := subst_liftN_eq 1 e 0 Subst.id
  rw [VExpr.subst_id] at h
  refine h.trans (congrArg (e.subst) (funext fun i => ?_))
  simp [Subst.id, liftVar, Nat.add_comm]

private theorem subst_lift_comm (e : VExpr) (σ : Subst) :
    e.lift.subst (Subst.lift σ) = (e.subst σ).lift := by
  rw [VExpr.lift, subst_liftN_eq, lift_eq_subst (e.subst σ)]
  have h := VExpr.subst_subst (e := e) (σ := σ) (σ' := (fun i => .bvar (i + 1) : Subst))
  rw [h]
  apply congrArg (e.subst); funext i
  change σ.lift (liftVar 1 i 0) = (σ i).subst (fun j => .bvar (j + 1) : Subst)
  rw [← lift_eq_subst (σ i)]
  simp only [liftVar, Nat.not_lt_zero, ite_false, Nat.add_comm 1 i]; rfl

private theorem subst_inst_eq (e a : VExpr) (σ : Subst) :
    (e.inst a).subst σ = (e.subst (Subst.lift σ)).inst (a.subst σ) := by
  rw [VExpr.inst_eq, VExpr.inst_eq, VExpr.subst_subst, VExpr.subst_subst]
  apply congrArg (e.subst); funext i
  cases i with
  | zero => rfl
  | succ i =>
    change (Subst.id i).subst σ = (σ i).lift.subst (Subst.one (a.subst σ))
    rw [VExpr.lift, subst_liftN_eq]
    have h2 : (fun j => Subst.one (a.subst σ) (liftVar 1 j 0) : Subst) = Subst.id := by
      funext j; simp only [Subst.one, Subst.id, liftVar, Nat.not_lt_zero, ite_false, Nat.add_comm 1 j]; rfl
    rw [h2, VExpr.subst_id]; rfl

private theorem subst_closedN_aux : ∀ {e : VExpr} {k : Nat}, e.ClosedN k →
    ∀ σ : Subst, (∀ i, i < k → σ i = .bvar i) → e.subst σ = e
  | .bvar i, k, hc, σ, hσ => hσ i hc
  | .sort _, _, _, _, _ | .const .., _, _, _, _ => rfl
  | .app f a, k, ⟨hf, ha⟩, σ, hσ => by
    simp only [VExpr.subst, subst_closedN_aux hf σ hσ, subst_closedN_aux ha σ hσ]
  | .lam A b, k, ⟨hA, hb⟩, σ, hσ | .forallE A b, k, ⟨hA, hb⟩, σ, hσ => by
    simp only [VExpr.subst, subst_closedN_aux hA σ hσ]
    congr 1; apply subst_closedN_aux hb (Subst.lift σ)
    intro i hi; cases i with
    | zero => rfl
    | succ i =>
      change (σ i).lift = .bvar (i + 1)
      rw [hσ i (Nat.lt_of_succ_lt_succ hi)]
      simp [VExpr.lift, VExpr.liftN, liftVar, Nat.add_comm]
  | .proj _ _ e, k, he, σ, hσ => by
    have he' : e.ClosedN k := he
    simp only [VExpr.subst, subst_closedN_aux he' σ hσ]

private theorem subst_closedN {e : VExpr} (hc : e.ClosedN) (σ : Subst) : e.subst σ = e :=
  subst_closedN_aux hc σ fun _ h => nomatch h

private theorem bdefeq_subst {Δ Γ : List VExpr} {e₁ e₂ A : VExpr} (H : BDefEq natEnv Γ e₁ e₂ A) :
    ∀ {σ : Subst}, (∀ i T, Lookup Γ i T → BDefEq natEnv Δ (σ i) (σ i) (T.subst σ)) →
      BDefEq natEnv Δ (e₁.subst σ) (e₂.subst σ) (A.subst σ) := by
  induction H generalizing Δ with
  | bvar h => intro σ hσ; exact hσ _ _ h
  | symm _ ih => intro σ hσ; exact (ih hσ).symm
  | trans _ _ ih₁ ih₂ => intro σ hσ; exact (ih₁ hσ).trans (ih₂ hσ)
  | sortDF h1 h2 h3 h4 => intro _ _; exact .sortDF h1 h2 h3 h4
  | constDF h1 h2 h3 h4 h5 h6 =>
    intro σ _
    rw [subst_closedN (natEnv_ordered.closedC h1).instL]
    exact .constDF h1 h2 h3 h4 h5 h6
  | appDF _ _ ih₁ ih₂ =>
    intro σ hσ; rw [subst_inst_eq]; exact .appDF (ih₁ hσ) (ih₂ hσ)
  | lamDF _ _ ih₁ ih₂ =>
    intro σ hσ
    refine .lamDF (ih₁ hσ) (ih₂ fun i T hl => ?_)
    cases hl with
    | zero => simp only [Subst.lift, subst_lift_comm]; exact .bvar .zero
    | succ hl => simp only [Subst.lift, subst_lift_comm]; exact (hσ _ _ hl).weak natEnv_ordered
  | forallEDF _ _ h1 h2 h3 h4 ih₁ ih₂ =>
    intro σ hσ
    refine .forallEDF (ih₁ hσ) (ih₂ fun i T hl => ?_) h1 h2 h3 h4
    cases hl with
    | zero => simp only [Subst.lift, subst_lift_comm]; exact .bvar .zero
    | succ hl => simp only [Subst.lift, subst_lift_comm]; exact (hσ _ _ hl).weak natEnv_ordered
  | defeqDF _ _ ih₁ ih₂ => intro σ hσ; exact .defeqDF (ih₁ hσ) (ih₂ hσ)
  | beta _ _ ih₁ ih₂ =>
    intro σ hσ; rw [subst_inst_eq, subst_inst_eq]
    refine .beta (ih₁ fun i T hl => ?_) (ih₂ hσ)
    cases hl with
    | zero => simp only [Subst.lift, subst_lift_comm]; exact .bvar .zero
    | succ hl => simp only [Subst.lift, subst_lift_comm]; exact (hσ _ _ hl).weak natEnv_ordered
  | eta _ ih =>
    intro σ hσ
    simp only [VExpr.subst]
    rw [subst_lift_comm]
    exact .eta (ih hσ)
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ => intro σ hσ; exact .proofIrrel (ih₁ hσ) (ih₂ hσ) (ih₃ hσ)
  | extra h1 h2 h3 h4 =>
    intro σ _
    have ⟨⟨hA1, _⟩, hA2, hA3⟩ := natEnv_ordered.closed.2 h1
    simp only [subst_closedN hA1.instL, subst_closedN hA2.instL, subst_closedN hA3.instL]
    exact .extra h1 h2 h3 h4

private theorem bdefeq_append {Δ Γ₁ : List VExpr} {e₁ e₂ A : VExpr}
    (H : BDefEq natEnv Γ₁ e₁ e₂ A) : BDefEq natEnv (Γ₁ ++ Δ) e₁ e₂ A := by
  have h := bdefeq_subst H (Δ := Γ₁ ++ Δ) (σ := Subst.id) fun i T hl => by
    rw [VExpr.subst_id]
    refine .bvar ?_
    clear H; induction hl with
    | zero => exact .zero
    | succ _ ih => exact .succ ih
  rwa [VExpr.subst_id, VExpr.subst_id, VExpr.subst_id] at h

private theorem trueS_ty {Δ : List VExpr} : BDefEq natEnv Δ trueS trueS (.sort .zero) := by
  have h0 : BDefEq natEnv [.sort .zero] (.bvar 0) (.bvar 0) (.sort .zero) := .bvar .zero
  have h1 : BDefEq natEnv [.bvar 0, .sort .zero] (.bvar 1) (.bvar 1) (.sort .zero) := .bvar (.succ .zero)
  have h2 : BDefEq natEnv [.sort .zero] (.forallE (.bvar 0) (.bvar 1)) (.forallE (.bvar 0) (.bvar 1))
      (.sort (.imax .zero .zero)) := .forallEDF h0 h1 trivial trivial (by decide) (by decide)
  have h3 : BDefEq natEnv [] trueS trueS (.sort (.imax (.succ .zero) (.imax .zero .zero))) :=
    .forallEDF (.sortDF (l := .zero) (l' := .zero) trivial trivial rfl rfl) h2
      trivial ⟨trivial, trivial⟩ (by decide) (by decide)
  exact bdefeq_append (Δ := Δ) (bdefeq_sort_zero_of (l := .imax (.succ .zero) (.imax .zero .zero))
    ⟨trivial, ⟨trivial, trivial⟩⟩ rfl h3)

private theorem trueI_ty {Δ : List VExpr} : BDefEq natEnv Δ trueI trueI trueS := by
  have h0 : BDefEq natEnv [.sort .zero] (.bvar 0) (.bvar 0) (.sort .zero) := .bvar .zero
  have h1 : BDefEq natEnv [.bvar 0, .sort .zero] (.bvar 0) (.bvar 0) (.bvar 1) := .bvar .zero
  exact bdefeq_append (Δ := Δ) (.lamDF (.sortDF (l := .zero) (l' := .zero) trivial trivial rfl rfl) (.lamDF h0 h1))

private theorem trueS_liftN (n k : Nat) : trueS.liftN n k = trueS := rfl
private theorem trueI_liftN (n k : Nat) : trueI.liftN n k = trueI := rfl
private theorem trueS_inst (e : VExpr) (k : Nat) : trueS.inst e k = trueS := rfl
private theorem trueI_inst (e : VExpr) (k : Nat) : trueI.inst e k = trueI := rfl
private theorem trueS_subst (σ : Subst) : trueS.subst σ = trueS := rfl
private theorem trueI_subst (σ : Subst) : trueI.subst σ = trueI := rfl

private theorem closedN_inst_eq {e a : VExpr} {n k : Nat} (h : e.ClosedN n) (hn : n ≤ k) :
    e.inst a k = e := by
  induction e generalizing n k with
  | bvar i =>
    simp only [VExpr.ClosedN] at h
    simp [VExpr.inst, instVar, show i < k by omega]
  | sort _ => rfl
  | const _ _ => rfl
  | app f b ihf ihb => simp only [VExpr.inst, ihf h.1 hn, ihb h.2 hn]
  | lam D b ihD ihb => simp only [VExpr.inst, ihD h.1 hn, ihb h.2 (Nat.succ_le_succ hn)]
  | forallE D B ihD ihB => simp only [VExpr.inst, ihD h.1 hn, ihB h.2 (Nat.succ_le_succ hn)]
  | proj _ _ e ihe => simp only [VExpr.inst, ihe h hn]

private theorem bdefeq_refl_left {env : VEnv} {Γ : List VExpr} {e₁ e₂ A : VExpr}
    (H : BDefEq env Γ e₁ e₂ A) : BDefEq env Γ e₁ e₁ A := H.trans H.symm

theorem bdefeq_mono {env₁ env₂ : VEnv} (hle : env₁ ≤ env₂) {Γ : List VExpr}
    {e₁ e₂ A : VExpr} (H : BDefEq env₁ Γ e₁ e₂ A) : BDefEq env₂ Γ e₁ e₂ A := by
  induction H with
  | bvar h => exact .bvar h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | sortDF h1 h2 h3 h4 => exact .sortDF h1 h2 h3 h4
  | constDF h1 h2 h3 h4 h5 h6 => exact .constDF (hle.constants h1) h2 h3 h4 h5 h6
  | appDF _ _ ih₁ ih₂ => exact .appDF ih₁ ih₂
  | lamDF _ _ ih₁ ih₂ => exact .lamDF ih₁ ih₂
  | forallEDF _ _ h1 h2 h3 h4 ih₁ ih₂ => exact .forallEDF ih₁ ih₂ h1 h2 h3 h4
  | defeqDF _ _ ih₁ ih₂ => exact .defeqDF ih₁ ih₂
  | beta _ _ ih₁ ih₂ => exact .beta ih₁ ih₂
  | eta _ ih => exact .eta ih
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ => exact .proofIrrel ih₁ ih₂ ih₃
  | extra h1 h2 h3 h4 => exact .extra (hle.defeqs h1) h2 h3 h4

/-! ### Continuation wrapper `El A P = (P → A) → A` -/

/-- Friedman continuation wrapper `El A P := (P → A) → A`. -/
def El (A P : VExpr) : VExpr := imp (imp P A) A

theorem El_liftN {A : VExpr} (hAc : A.ClosedN) (P : VExpr) (n k : Nat) :
    (El A P).liftN n k = El A (P.liftN n k) := by
  simp only [El, imp_liftN, hAc.liftN_eq (Nat.zero_le _)]

theorem El_lift {A : VExpr} (hAc : A.ClosedN) (P : VExpr) :
    (El A P).lift = El A P.lift := El_liftN hAc P 1 0

theorem El_inst {A : VExpr} (hAc : A.ClosedN) (P a : VExpr) (k : Nat) :
    (El A P).inst a k = El A (P.inst a k) := by
  simp only [El, imp_inst, closedN_inst_eq hAc (Nat.zero_le _)]

theorem El_subst {A : VExpr} (hAc : A.ClosedN) (P : VExpr) (σ : Subst) :
    (El A P).subst σ = El A (P.subst σ) := by
  simp only [El, imp, VExpr.subst, hAc.liftN_eq (Nat.zero_le _), subst_closedN hAc]

theorem El_defeq {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {Δ : List VExpr} {P₁ P₂ : VExpr}
    (hP : BDefEq natEnv Δ P₁ P₂ (.sort .zero)) :
    BDefEq natEnv Δ (El A P₁) (El A P₂) (.sort .zero) := by
  have hAc : A.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have hAΔ : ∀ Δ', BDefEq natEnv Δ' A A (.sort .zero) := fun Δ' => bdefeq_append (Δ := Δ') hA
  have h1 : BDefEq natEnv Δ (imp P₁ A) (imp P₂ A) (.sort .zero) := by
    show BDefEq natEnv Δ (.forallE P₁ A.lift) (.forallE P₂ A.lift) (.sort .zero)
    rw [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)]
    exact bdefeq_sort_zero_of (l := .imax .zero .zero) ⟨trivial, trivial⟩ rfl
      (.forallEDF hP (hAΔ _) trivial trivial (by decide) (by decide))
  show BDefEq natEnv Δ (.forallE (imp P₁ A) A.lift) (.forallE (imp P₂ A) A.lift) (.sort .zero)
  rw [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)]
  exact bdefeq_sort_zero_of (l := .imax .zero .zero) ⟨trivial, trivial⟩ rfl
    (.forallEDF h1 (hAΔ _) trivial trivial (by decide) (by decide))

theorem El_ty {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {Δ : List VExpr} {P : VExpr}
    (hP : BDefEq natEnv Δ P P (.sort .zero)) :
    BDefEq natEnv Δ (El A P) (El A P) (.sort .zero) := El_defeq hA hP

theorem El_intro {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {Δ : List VExpr} {P : VExpr}
    (hP : BDefEq natEnv Δ P P (.sort .zero)) (hp : Thm (bounded natEnv) Δ P) :
    Thm (bounded natEnv) Δ (El A P) := by
  have hAΔ : BDefEq natEnv Δ A A (.sort .zero) := bdefeq_append (Δ := Δ) hA
  refine Thm.intro (env := bounded natEnv) (impTy (env := bounded natEnv) hP hAΔ) ?_
  have hk : Thm (bounded natEnv) (imp P A :: Δ) (imp P.lift A.lift) := by
    have h := Thm.hyp (env := bounded natEnv) (Γ := imp P A :: Δ) .zero
    simpa only [imp_liftN, VExpr.lift] using h
  exact Thm.mp (env := bounded natEnv) hk (hp.weak (env := bounded natEnv))

theorem El_bind {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {Δ : List VExpr} {P Q : VExpr}
    (hP : BDefEq natEnv Δ P P (.sort .zero)) (hQ : BDefEq natEnv Δ Q Q (.sort .zero))
    (hp : Thm (bounded natEnv) Δ (El A P))
    (hf : Thm (bounded natEnv) (P :: Δ) (El A Q.lift)) :
    Thm (bounded natEnv) Δ (El A Q) := by
  have hAc : A.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have hAΔ : BDefEq natEnv Δ A A (.sort .zero) := bdefeq_append (Δ := Δ) hA
  refine Thm.intro (env := bounded natEnv) (impTy (env := bounded natEnv) hQ hAΔ) ?_
  have hP1 : BDefEq natEnv (imp Q A :: Δ) P.lift P.lift (.sort .zero) := weakTy (env := bounded natEnv) hP
  have hp1 : Thm (bounded natEnv) (imp Q A :: Δ) (El A P.lift) := by
    have h := hp.weak (env := bounded natEnv) (A := imp Q A)
    rwa [El_lift hAc] at h
  let σswap : Subst := fun j => match j with | 0 => .bvar 0 | k + 1 => .bvar (k + 2)
  have hswap : ∀ e : VExpr, e.lift.subst σswap = e.lift.lift := fun e => by
    rw [VExpr.lift, subst_liftN_eq, lift_eq_subst e.lift, lift_eq_subst e]
    rw [VExpr.subst_subst (σ := (fun i => .bvar (i + 1) : Subst)) (σ' := (fun i => .bvar (i + 1) : Subst))]
    apply congrArg (e.subst); funext j
    change σswap (liftVar 1 j 0) = (VExpr.bvar (j + 1)).subst (fun i => .bvar (i + 1) : Subst)
    simp only [liftVar, Nat.not_lt_zero, ite_false, Nat.add_comm 1 j]
    simp [σswap, VExpr.subst]
  have hkP : Thm (bounded natEnv) (imp Q A :: Δ) (imp P.lift A) := by
    refine Thm.intro (env := bounded natEnv) hP1 ?_
    have hf' : Thm (bounded natEnv) (P.lift :: imp Q A :: Δ) (El A Q.lift.lift) := by
      obtain ⟨ef, hef⟩ := hf
      have hsub := bdefeq_subst hef (Δ := P.lift :: imp Q A :: Δ) (σ := σswap) fun i T hl => by
        cases hl with
        | zero => rw [hswap P]; exact .bvar .zero
        | succ hl =>
          rw [hswap _]
          exact .bvar (.succ (.succ hl))
      have hEl : (El A Q.lift).subst σswap = El A Q.lift.lift := by
        rw [El_subst hAc, hswap Q]
      exact ⟨_, hEl ▸ hsub⟩
    have hq : Thm (bounded natEnv) (P.lift :: imp Q A :: Δ) (imp Q.lift.lift A) := by
      have h := Thm.hyp (env := bounded natEnv) (Γ := P.lift :: imp Q A :: Δ) (.succ .zero)
      simpa only [imp_liftN, VExpr.lift, hAc.liftN_eq (Nat.zero_le _)] using h
    have hres := Thm.mp (env := bounded natEnv) hf' hq
    simpa only [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)] using hres
  have hres := Thm.mp (env := bounded natEnv) hp1 hkP
  simpa only [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)] using hres

theorem El_elim_A {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {Δ : List VExpr}
    (h : Thm (bounded natEnv) Δ (El A A)) : Thm (bounded natEnv) Δ A := by
  have hAΔ : BDefEq natEnv Δ A A (.sort .zero) := bdefeq_append (Δ := Δ) hA
  have hid : Thm (bounded natEnv) Δ (imp A A) := by
    refine Thm.intro (env := bounded natEnv) hAΔ ?_
    exact Thm.hyp (env := bounded natEnv) .zero
  exact Thm.mp (env := bounded natEnv) h hid

theorem El_of_A {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {Δ : List VExpr} {P : VExpr}
    (hP : BDefEq natEnv Δ P P (.sort .zero)) (ha : Thm (bounded natEnv) Δ A) :
    Thm (bounded natEnv) Δ (El A P) := by
  have hAΔ : BDefEq natEnv Δ A A (.sort .zero) := bdefeq_append (Δ := Δ) hA
  refine Thm.intro (env := bounded natEnv) (impTy (env := bounded natEnv) hP hAΔ) ?_
  exact ha.weak (env := bounded natEnv)

theorem El_join {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {Δ : List VExpr} {P : VExpr}
    (hP : BDefEq natEnv Δ P P (.sort .zero)) (h : Thm (bounded natEnv) Δ (El A (El A P))) :
    Thm (bounded natEnv) Δ (El A P) := by
  have hAc : A.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  refine El_bind hA (El_ty hA hP) hP h ?_
  have hh := Thm.hyp (env := bounded natEnv) (Γ := El A P :: Δ) .zero
  simpa only [El_lift hAc] using hh

theorem El_app {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {Δ : List VExpr} {D B a : VExpr}
    (hPi : BDefEq natEnv Δ (.forallE D (El A B)) (.forallE D (El A B)) (.sort .zero))
    (ha : BDefEq natEnv Δ a a D)
    (hBa : BDefEq natEnv Δ (B.inst a) (B.inst a) (.sort .zero))
    (hf : Thm (bounded natEnv) Δ (El A (.forallE D (El A B)))) :
    Thm (bounded natEnv) Δ (El A (B.inst a)) := by
  have hAc : A.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  refine El_bind hA hPi hBa hf ?_
  obtain ⟨g, hg⟩ : Thm (bounded natEnv) (.forallE D (El A B) :: Δ) (.forallE D.lift (El A (B.liftN 1 1))) := by
    have h := Thm.hyp (env := bounded natEnv) (Γ := .forallE D (El A B) :: Δ) .zero
    simpa only [VExpr.lift, VExpr.liftN, El_liftN hAc] using h
  have ha1 : BDefEq natEnv (.forallE D (El A B) :: Δ) a.lift a.lift D.lift := ha.weak natEnv_ordered
  have hga := BDefEq.appDF hg ha1
  have heq : (El A (B.liftN 1 1)).inst a.lift = El A (B.inst a).lift := by
    rw [El_inst hAc]
    congr 1
    exact (VExpr.liftN_inst_hi B a 1 0).symm
  exact ⟨_, heq ▸ hga⟩

theorem El_lam {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {Δ : List VExpr} {D B : VExpr} {u : VLevel}
    (hD : BDefEq natEnv Δ D D (.sort u)) (huw : u.WF 0) (hu : u.eval [] ≤ 1)
    (hB : BDefEq natEnv (D :: Δ) B B (.sort .zero))
    (hb : Thm (bounded natEnv) (D :: Δ) (El A B)) :
    Thm (bounded natEnv) Δ (El A (.forallE D (El A B))) := by
  have hPi : BDefEq natEnv Δ (.forallE D (El A B)) (.forallE D (El A B)) (.sort .zero) :=
    bdefeq_sort_zero_of (l := .imax u .zero) ⟨huw, trivial⟩ (by simp [VLevel.eval, Lean.Nat.imax])
      (.forallEDF hD (El_ty hA hB) huw trivial hu (by decide))
  obtain ⟨eb, heb⟩ := hb
  exact El_intro hA hPi ⟨.lam D eb, .lamDF hD heb⟩

/-! ### Syntactic level `flevel` for `BDefEq clEnv` -/

/-- Exact syntactic universe level of a `clEnv` expression in a level context `γ`:
- `0`: proof of a `Prop`
- `1`: term of a `Type 0` (including `Nat`, propositions `P : Prop`, functions into `Type 0`/`Prop`)
- `2`: small type (`Prop`, `Nat`, `∀ x, Type0`) or `Type 1` function returning a small type
- `3`: `Type 0` (`.sort 1`) or `Nat → Type 0` -/
def flevel (γ : List Nat) : VExpr → Nat
  | .bvar i => γ.getD i 0
  | .sort l => l.eval [] + 2
  | .const c ls =>
    if c == ``Nat then 2
    else if c == ``Nat.zero then 1
    else if c == ``Nat.succ then 1
    else if c == ``Nat.rec then (ls.headD .zero).eval []
    else 0
  | .app f _ => flevel γ f
  | .lam A b => flevel ((flevel γ A - 1) :: γ) b
  | .forallE A B => flevel ((flevel γ A - 1) :: γ) B
  | .proj _ _ e => flevel γ e

theorem flevel_liftN (n : Nat) : ∀ (e : VExpr) (γ₁ γ₂ γm : List Nat),
    γm.length = n → flevel (γ₁ ++ γm ++ γ₂) (e.liftN n γ₁.length) = flevel (γ₁ ++ γ₂) e
  | .bvar i, γ₁, γ₂, γm, hm => by
    simp only [VExpr.liftN, flevel, liftVar]
    split
    · rename_i h
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
      rw [List.append_assoc, List.getElem?_append_left h]
    · rename_i h
      have h2 : γ₁.length ≤ i := Nat.le_of_not_lt h
      simp only [List.getD_eq_getElem?_getD]
      rw [List.append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), List.getElem?_append_right h2]
      congr 2; omega
  | .sort _, _, _, _, _ | .const .., _, _, _, _ => rfl
  | .app f _, γ₁, γ₂, γm, hm => flevel_liftN n f γ₁ γ₂ γm hm
  | .lam A b, γ₁, γ₂, γm, hm | .forallE A b, γ₁, γ₂, γm, hm => by
    simp only [VExpr.liftN, flevel]
    rw [flevel_liftN n A γ₁ γ₂ γm hm]
    exact flevel_liftN n b ((flevel (γ₁ ++ γ₂) A - 1) :: γ₁) γ₂ γm hm
  | .proj _ _ e, γ₁, γ₂, γm, hm => flevel_liftN n e γ₁ γ₂ γm hm

theorem flevel_lift (e : VExpr) (k : Nat) (γ : List Nat) :
    flevel (k :: γ) e.lift = flevel γ e :=
  flevel_liftN 1 e [] γ [k] rfl

theorem flevel_instN : ∀ (e a : VExpr) (γ₁ γ₂ : List Nat) (k : Nat),
    flevel γ₂ a = k →
    flevel (γ₁ ++ γ₂) (e.inst a γ₁.length) = flevel (γ₁ ++ k :: γ₂) e
  | .bvar i, a, γ₁, γ₂, k, ha => by
    simp only [VExpr.inst, instVar]
    split
    · rename_i h
      simp only [flevel, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
    · split
      · rename_i h1 h2
        have hi : i = γ₁.length := by omega
        subst hi
        have hlift := flevel_liftN γ₁.length a [] γ₂ γ₁ rfl
        simp only [List.nil_append, List.length_nil] at hlift
        rw [hlift, ha]
        simp only [flevel, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      · rename_i h1 h2
        simp only [flevel, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : γ₁.length ≤ i - 1),
          List.getElem?_append_right (by omega : γ₁.length ≤ i)]
        have hs : i - γ₁.length = (i - 1 - γ₁.length) + 1 := by omega
        rw [hs, List.getElem?_cons_succ]
  | .sort _, _, _, _, _, _ | .const .., _, _, _, _, _ => rfl
  | .app f _, a, γ₁, γ₂, k, ha => flevel_instN f a γ₁ γ₂ k ha
  | .lam A b, a, γ₁, γ₂, k, ha | .forallE A b, a, γ₁, γ₂, k, ha => by
    simp only [VExpr.inst, flevel]
    rw [flevel_instN A a γ₁ γ₂ k ha]
    exact flevel_instN b a ((flevel (γ₁ ++ k :: γ₂) A - 1) :: γ₁) γ₂ k ha
  | .proj _ _ e, a, γ₁, γ₂, k, ha => flevel_instN e a γ₁ γ₂ k ha

theorem flevel_inst (e a : VExpr) (γ : List Nat) :
    flevel γ (e.inst a) = flevel (flevel γ a :: γ) e :=
  flevel_instN e a [] γ (flevel γ a) rfl

/-- Level-context compatibility for a `clEnv` context `Γ`. -/
def FLevelOK (Γ : List VExpr) (γ : List Nat) : Prop :=
  Γ.length = γ.length ∧ ∀ i T, Lookup Γ i T → γ.getD i 0 + 1 = flevel γ T

theorem FLevelOK.nil : FLevelOK [] [] := ⟨rfl, fun _ _ h => nomatch h⟩

theorem FLevelOK.cons {Γ : List VExpr} {γ : List Nat} {A : VExpr}
    (h : FLevelOK Γ γ) (hA : 1 ≤ flevel γ A) :
    FLevelOK (A :: Γ) ((flevel γ A - 1) :: γ) := by
  refine ⟨by simp [h.1], fun i T hl => ?_⟩
  cases hl with
  | zero =>
    simp only [List.getD_cons_zero, flevel_lift]
    omega
  | succ hl =>
    simp only [List.getD_cons_succ, flevel_lift]
    exact h.2 _ _ hl

private theorem clEnv_const {c : Lean.Name} {ci : VConstant} (h : clEnv.constants c = some ci) :
    (c = dneName ∧ ci = ⟨0, dneS⟩) ∨
    (c = ``Nat.rec ∧ ci = ⟨1, recTy⟩) ∨
    (c = ``Nat.succ ∧ ci = ⟨0, .forallE nat nat⟩) ∨
    (c = ``Nat.zero ∧ ci = ⟨0, nat⟩) ∨
    (c = ``Nat ∧ ci = ⟨0, .sort (.succ .zero)⟩) := by
  simp only [clEnv, withConst] at h
  split at h
  · rename_i hc; cases h; exact .inl ⟨hc.symm, rfl⟩
  · exact .inr (natEnv_const h)

/-- Every `.sort l` occurring in `e` has `l.WF 0` and `l.eval [] ≤ 1`. -/
def SortsOK : VExpr → Prop
  | .bvar _ => True
  | .sort l => l.WF 0 ∧ l.eval [] ≤ 1
  | .const _ _ => True
  | .app f a => SortsOK f ∧ SortsOK a
  | .lam D b => SortsOK D ∧ SortsOK b
  | .forallE D B => SortsOK D ∧ SortsOK B
  | .proj _ _ e => SortsOK e

theorem SortsOK_liftN : ∀ (e : VExpr) (n k : Nat), SortsOK e → SortsOK (e.liftN n k)
  | .bvar _, _, _, _ => trivial
  | .sort _, _, _, h => h
  | .const _ _, _, _, _ => trivial
  | .app f a, n, k, ⟨hf, ha⟩ => ⟨SortsOK_liftN f n k hf, SortsOK_liftN a n k ha⟩
  | .lam D b, n, k, ⟨hD, hb⟩ => ⟨SortsOK_liftN D n k hD, SortsOK_liftN b n (k + 1) hb⟩
  | .forallE D B, n, k, ⟨hD, hB⟩ => ⟨SortsOK_liftN D n k hD, SortsOK_liftN B n (k + 1) hB⟩
  | .proj _ _ e, n, k, he => SortsOK_liftN e n k he

theorem SortsOK_inst : ∀ (e a : VExpr) (k : Nat), SortsOK e → SortsOK a → SortsOK (e.inst a k)
  | .bvar i, a, k, _, ha => by
    simp only [VExpr.inst, instVar]; split
    · trivial
    · split
      · exact SortsOK_liftN a k 0 ha
      · trivial
  | .sort _, _, _, h, _ => h
  | .const _ _, _, _, _, _ => trivial
  | .app f x, a, k, ⟨hf, hx⟩, ha => ⟨SortsOK_inst f a k hf ha, SortsOK_inst x a k hx ha⟩
  | .lam D b, a, k, ⟨hD, hb⟩, ha => ⟨SortsOK_inst D a k hD ha, SortsOK_inst b a (k + 1) hb ha⟩
  | .forallE D B, a, k, ⟨hD, hB⟩, ha => ⟨SortsOK_inst D a k hD ha, SortsOK_inst B a (k + 1) hB ha⟩
  | .proj _ _ e, a, k, he, ha => SortsOK_inst e a k he ha

theorem bdefeq_sorts_ok {Γ : List VExpr} {e₁ e₂ T : VExpr} (H : BDefEq clEnv Γ e₁ e₂ T) :
    (∀ i U, Lookup Γ i U → SortsOK U) → SortsOK e₁ ∧ SortsOK e₂ ∧ SortsOK T := by
  induction H with
  | bvar h => intro hΓ; exact ⟨trivial, trivial, hΓ _ _ h⟩
  | symm _ ih => intro hΓ; obtain ⟨h1, h2, hT⟩ := ih hΓ; exact ⟨h2, h1, hT⟩
  | trans _ _ ih₁ ih₂ =>
    intro hΓ; obtain ⟨h1, _, hT⟩ := ih₁ hΓ; obtain ⟨_, h3, _⟩ := ih₂ hΓ; exact ⟨h1, h3, hT⟩
  | @sortDF l l' _ w w' he hl0 =>
    intro _
    have hl0' : l'.eval [] = 0 := (congrFun he []).symm.trans hl0
    exact ⟨⟨w, by omega⟩, ⟨w', by omega⟩, ⟨w, by simp [VLevel.eval, hl0]⟩⟩
  | @constDF c ci ls _ _ hc w _ hlen _ hle =>
    intro _
    rcases clEnv_const hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨trivial, trivial, ?_⟩
      simp [dneS, imp, neg, falseS, VExpr.instL, VLevel.inst, VExpr.lift, VExpr.liftN, SortsOK, VLevel.eval, VLevel.WF]
    · obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := match ls, hlen with | [l], _ => ⟨l, rfl⟩
      have hlw : l.WF 0 := w l (by simp)
      have hle1 : l.eval [] ≤ 1 := hle l (by simp)
      refine ⟨trivial, trivial, ?_⟩
      simp [recTy, motiveTy, zeroTy, succTy, nat, zero, succ, VExpr.instL, VLevel.inst,
        SortsOK, hlw, hle1]
    · exact ⟨trivial, trivial, by simp [VExpr.instL, nat, SortsOK]⟩
    · exact ⟨trivial, trivial, by simp [VExpr.instL, nat, SortsOK]⟩
    · exact ⟨trivial, trivial, by simp [VExpr.instL, VLevel.inst, SortsOK, VLevel.eval, VLevel.WF]⟩
  | appDF _ _ ih₁ ih₂ =>
    intro hΓ
    obtain ⟨hf, hf', _, hB⟩ := ih₁ hΓ
    obtain ⟨ha, ha', _⟩ := ih₂ hΓ
    exact ⟨⟨hf, ha⟩, ⟨hf', ha'⟩, SortsOK_inst _ _ 0 hB ha⟩
  | lamDF _ _ ih₁ ih₂ =>
    intro hΓ
    obtain ⟨hD, hD', _⟩ := ih₁ hΓ
    obtain ⟨hb, hb', hB⟩ := ih₂ fun i U hl => by
      cases hl with
      | zero => exact SortsOK_liftN _ 1 0 hD
      | succ hl => exact SortsOK_liftN _ 1 0 (hΓ _ _ hl)
    exact ⟨⟨hD, hb⟩, ⟨hD', hb'⟩, ⟨hD, hB⟩⟩
  | @forallEDF _ _ _ u _ _ v _ _ huw hvw hu hv ih₁ ih₂ =>
    intro hΓ
    obtain ⟨hD, hD', _⟩ := ih₁ hΓ
    obtain ⟨hB, hB', _⟩ := ih₂ fun i U hl => by
      cases hl with
      | zero => exact SortsOK_liftN _ 1 0 hD
      | succ hl => exact SortsOK_liftN _ 1 0 (hΓ _ _ hl)
    have himax : (VLevel.imax u v).eval [] ≤ 1 := by
      simp only [VLevel.eval, Lean.Nat.imax]
      split
      · exact Nat.zero_le _
      · exact Nat.max_le.2 ⟨hu, hv⟩
    exact ⟨⟨hD, hB⟩, ⟨hD', hB'⟩, ⟨⟨huw, hvw⟩, himax⟩⟩
  | defeqDF _ _ ih₁ ih₂ =>
    intro hΓ; obtain ⟨_, hB, _⟩ := ih₁ hΓ; obtain ⟨h1, h2, _⟩ := ih₂ hΓ; exact ⟨h1, h2, hB⟩
  | beta _ _ ih₁ ih₂ =>
    intro hΓ
    obtain ⟨ha, _, hD⟩ := ih₂ hΓ
    obtain ⟨he, _, hB⟩ := ih₁ fun i U hl => by
      cases hl with
      | zero => exact SortsOK_liftN _ 1 0 hD
      | succ hl => exact SortsOK_liftN _ 1 0 (hΓ _ _ hl)
    exact ⟨⟨⟨hD, he⟩, ha⟩, SortsOK_inst _ _ 0 he ha, SortsOK_inst _ _ 0 hB ha⟩
  | eta _ ih =>
    intro hΓ; obtain ⟨he, _, hD, hB⟩ := ih hΓ
    exact ⟨⟨hD, SortsOK_liftN _ 1 0 he, trivial⟩, he, ⟨hD, hB⟩⟩
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ =>
    intro hΓ
    obtain ⟨hp, _, _⟩ := ih₁ hΓ
    obtain ⟨h1, _, _⟩ := ih₂ hΓ
    obtain ⟨h2, _, _⟩ := ih₃ hΓ
    exact ⟨h1, h2, hp⟩
  | @extra _ ls _ hd w hlen hle =>
    intro _
    rcases natEnv_defeq hd with rfl | rfl
    · obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := match ls, hlen with | [l], _ => ⟨l, rfl⟩
      have hlw : l.WF 0 := w l (by simp)
      have hle1 : l.eval [] ≤ 1 := hle l (by simp)
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [iotaSucc, VExpr.lams, VExpr.foralls, VExpr.appN, recC, motiveTy, zeroTy, succTy,
          nat, zero, succ, VExpr.instL, VLevel.inst, SortsOK, hlw, hle1]
    · obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := match ls, hlen with | [l], _ => ⟨l, rfl⟩
      have hlw : l.WF 0 := w l (by simp)
      have hle1 : l.eval [] ≤ 1 := hle l (by simp)
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [iotaZero, VExpr.lams, VExpr.foralls, VExpr.appN, recC, motiveTy, zeroTy, succTy,
          nat, zero, succ, VExpr.instL, VLevel.inst, SortsOK, hlw, hle1]

/-- Every `BDefEq clEnv` judgment preserves `flevel`, and `flevel e + 1 = flevel T`. -/
theorem bdefeq_flevel {Γ : List VExpr} {e₁ e₂ T : VExpr} (H : BDefEq clEnv Γ e₁ e₂ T) :
    ∀ {γ : List Nat}, FLevelOK Γ γ →
      flevel γ e₁ = flevel γ e₂ ∧ flevel γ e₁ + 1 = flevel γ T := by
  induction H with
  | bvar h => intro γ hγ; exact ⟨rfl, hγ.2 _ _ h⟩
  | symm _ ih => intro γ hγ; obtain ⟨h1, h2⟩ := ih hγ; exact ⟨h1.symm, h1 ▸ h2⟩
  | trans _ _ ih₁ ih₂ =>
    intro γ hγ
    obtain ⟨h1, ht⟩ := ih₁ hγ
    obtain ⟨h2, _⟩ := ih₂ hγ
    exact ⟨h1.trans h2, ht⟩
  | @sortDF l l' _ _ _ he _ =>
    intro γ _
    have h : l.eval [] = l'.eval [] := congrFun he []
    simp [flevel, VLevel.eval, h]
  | @constDF c ci ls ls' Γ hc _ _ hlen he _ =>
    intro γ _
    rcases clEnv_const hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [flevel, dneName, dneS, imp, neg, falseS, VExpr.instL, VLevel.inst, VLevel.eval,
        VExpr.lift, VExpr.liftN, liftVar, List.getD]
    · obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := match ls, hlen with | [l], _ => ⟨l, rfl⟩
      obtain ⟨l', rfl⟩ : ∃ l', ls' = [l'] := match ls', he with | [l'], _ => ⟨l', rfl⟩
      have hev : l.eval [] = l'.eval [] := by cases he with | cons h _ => exact congrFun h []
      simp [flevel, recTy, motiveTy, zeroTy, succTy, VExpr.instL, VLevel.inst, List.getD, hev]
    · simp [flevel, VExpr.instL, nat]
    · simp [flevel, VExpr.instL, nat]
    · simp [flevel, VExpr.instL, VLevel.inst, VLevel.eval]
  | @appDF _ _ _ A B a _ _ _ ih₁ ih₂ =>
    intro γ hγ
    obtain ⟨hf, hft⟩ := ih₁ hγ
    obtain ⟨_, hat⟩ := ih₂ hγ
    simp only [flevel] at hft ⊢
    rw [flevel_inst, show flevel γ a = flevel γ A - 1 by omega]
    exact ⟨hf, hft⟩
  | @lamDF _ A _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro γ hγ
    obtain ⟨hA, hAt⟩ := ih₁ hγ
    have hA1 : 1 ≤ flevel γ A := by simp only [flevel] at hAt; omega
    obtain ⟨hb, hbt⟩ := ih₂ (hγ.cons hA1)
    simp only [flevel, hA] at hb hbt ⊢
    exact ⟨hb, hbt⟩
  | @forallEDF Γ A A' u b b' v _ _ _ _ hu hv ih₁ ih₂ =>
    intro γ hγ
    obtain ⟨hA, hAt⟩ := ih₁ hγ
    have hA1 : 1 ≤ flevel γ A := by simp only [flevel] at hAt; omega
    obtain ⟨hb, hbt⟩ := ih₂ (hγ.cons hA1)
    simp only [flevel, VLevel.eval] at hbt ⊢
    have hv_eq : v.eval [] = (VLevel.imax u v).eval [] := by
      simp only [VLevel.eval]
      rcases (by omega : v.eval [] = 0 ∨ v.eval [] = 1) with hv0 | hv1
      · simp [hv0, Lean.Nat.imax]
      · simp only [hv1, Lean.Nat.imax, Nat.one_ne_zero, ite_false]; exact (Nat.max_eq_right hu).symm
    rw [← hA]
    simp only [VLevel.eval] at hv_eq
    rw [← hv_eq]
    exact ⟨hb, hbt⟩
  | defeqDF _ _ ih₁ ih₂ =>
    intro γ hγ
    obtain ⟨hAB, _⟩ := ih₁ hγ
    obtain ⟨he, ht⟩ := ih₂ hγ
    exact ⟨he, ht.trans hAB⟩
  | @beta A _ _ _ e' _ _ ih₁ ih₂ =>
    intro γ hγ
    obtain ⟨_, ha⟩ := ih₂ hγ
    have hA1 : 1 ≤ flevel γ A := by omega
    obtain ⟨_, hbt⟩ := ih₁ (hγ.cons hA1)
    simp only [flevel]
    rw [flevel_inst, flevel_inst, show flevel γ e' = flevel γ A - 1 by omega]
    exact ⟨rfl, hbt⟩
  | eta _ ih =>
    intro γ hγ
    obtain ⟨_, hft⟩ := ih hγ
    simp only [flevel, flevel_lift] at hft ⊢
    exact ⟨trivial, hft⟩
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ =>
    intro γ hγ
    obtain ⟨_, hp⟩ := ih₁ hγ
    obtain ⟨_, hh⟩ := ih₂ hγ
    obtain ⟨_, hh'⟩ := ih₃ hγ
    simp only [flevel, VLevel.eval] at hp
    exact ⟨by omega, hh⟩
  | @extra _ ls _ hd _ hlen _ =>
    intro γ _
    rcases natEnv_defeq hd with rfl | rfl
    · obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := match ls, hlen with | [l], _ => ⟨l, rfl⟩
      simp [flevel, iotaSucc, VExpr.lams, VExpr.foralls, VExpr.appN, recC, motiveTy, zeroTy, succTy,
        VExpr.instL, VLevel.inst, List.getD]
    · obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := match ls, hlen with | [l], _ => ⟨l, rfl⟩
      simp [flevel, iotaZero, VExpr.lams, VExpr.foralls, VExpr.appN, recC, motiveTy, zeroTy, succTy,
        VExpr.instL, VLevel.inst, List.getD]

/-! ### Proof-erasing Friedman $A$-translation `er` -/

/-- Proof-erasing Friedman $A$-translation on `VExpr`:
- Any expression with `flevel γ e = 0` (proof of a `Prop`) maps to `trueI`.
- For `∀ x : D, B` with `B : Prop` (`flevel ≤ 1`), wraps `B` in `El A`, and wraps `D` in `El A`
  if `D : Prop` (`flevel ≤ 1`).
- For `∀ x : D, B` with `B : Type` (`flevel ≥ 2`), replaces any `D : Prop` (`flevel ≤ 1`) by `trueS`.
- For `.lam D b` with `flevel ≥ 1`, replaces any `D : Prop` by `trueS`.
- For `.app f a` with `flevel f ≥ 1`, replaces any proof argument `a` (`flevel a = 0`) by `trueI`. -/
def er (A : VExpr) (γ : List Nat) : VExpr → VExpr
  | .bvar i => if γ.getD i 0 = 0 then trueI else .bvar i
  | .sort l => .sort l
  | .const c ls => if flevel γ (.const c ls) = 0 then trueI else .const c ls
  | .app f a =>
    if flevel γ f = 0 then trueI
    else .app (er A γ f) (er A γ a)
  | .lam D b =>
    let k := flevel γ D - 1
    if flevel (k :: γ) b = 0 then trueI
    else if flevel γ D ≤ 1 then .lam trueS (er A (0 :: γ) b)
    else .lam (er A γ D) (er A (k :: γ) b)
  | .forallE D B =>
    let k := flevel γ D - 1
    if flevel (k :: γ) B = 0 then trueI
    else if flevel (k :: γ) B = 1 then
      if flevel γ D ≤ 1 then .forallE (El A (er A γ D)) (El A (er A (0 :: γ) B))
      else .forallE (er A γ D) (El A (er A (k :: γ) B))
    else
      if flevel γ D ≤ 1 then .forallE trueS (er A (0 :: γ) B)
      else .forallE (er A γ D) (er A (k :: γ) B)
  | .proj n i e =>
    if flevel γ e = 0 then trueI
    else .proj n i (er A γ e)

theorem er_eq_trueI_of_zero {A : VExpr} : ∀ {γ : List Nat} {e : VExpr},
    flevel γ e = 0 → er A γ e = trueI
  | γ, .bvar i, h => by simp only [er, flevel] at h ⊢; exact ite_eq_left h
  | _, .sort _, h => by simp [flevel] at h
  | γ, .const c ls, h => by simp [er, h]
  | γ, .app f a, h => by simp only [flevel] at h; simp [er, h]
  | γ, .lam D b, h => by simp only [flevel] at h; simp [er, h]
  | γ, .forallE D B, h => by simp only [flevel] at h; simp [er, h]
  | γ, .proj n i e, h => by simp only [flevel] at h; simp [er, h]

theorem er_liftN {A : VExpr} (hAc : A.ClosedN) (n : Nat) :
    ∀ (e : VExpr) (γ₁ γ₂ γm : List Nat), γm.length = n →
      er A (γ₁ ++ γm ++ γ₂) (e.liftN n γ₁.length) = (er A (γ₁ ++ γ₂) e).liftN n γ₁.length
  | .bvar i, γ₁, γ₂, γm, hm => by
    have hfl := flevel_liftN n (.bvar i) γ₁ γ₂ γm hm
    simp only [VExpr.liftN, er, flevel, liftVar] at hfl ⊢
    split at hfl
    · rename_i h
      simp only [ite_eq_left h, hfl]
      split
      · rfl
      · simp [VExpr.liftN, liftVar, h]
    · rename_i h
      simp only [ite_eq_right h, hfl]
      split
      · rfl
      · simp [VExpr.liftN, liftVar, h]
  | .sort _, _, _, _, _ => rfl
  | .const c ls, γ₁, γ₂, γm, _ => by
    simp only [VExpr.liftN, er]
    change (if flevel [] (.const c ls) = 0 then trueI else .const c ls) =
      (if flevel [] (.const c ls) = 0 then trueI else .const c ls).liftN n γ₁.length
    split <;> rfl
  | .app f a, γ₁, γ₂, γm, hm => by
    simp only [VExpr.liftN, er, flevel_liftN n f γ₁ γ₂ γm hm]
    split
    · rfl
    · simp only [VExpr.liftN, er_liftN hAc n f γ₁ γ₂ γm hm, er_liftN hAc n a γ₁ γ₂ γm hm]
  | .lam D b, γ₁, γ₂, γm, hm => by
    simp only [VExpr.liftN, er, flevel_liftN n D γ₁ γ₂ γm hm]
    have hbl := flevel_liftN n b ((flevel (γ₁ ++ γ₂) D - 1) :: γ₁) γ₂ γm hm
    simp only [List.cons_append, List.length_cons] at hbl
    rw [hbl]
    split
    · rfl
    · split
      · simp only [VExpr.liftN, trueS_liftN]
        have hb := er_liftN hAc n b (0 :: γ₁) γ₂ γm hm
        simpa only [List.cons_append, List.length_cons] using congrArg (VExpr.lam trueS) hb
      · simp only [VExpr.liftN, er_liftN hAc n D γ₁ γ₂ γm hm]
        have hb := er_liftN hAc n b ((flevel (γ₁ ++ γ₂) D - 1) :: γ₁) γ₂ γm hm
        simpa only [List.cons_append, List.length_cons] using congrArg (VExpr.lam _) hb
  | .forallE D B, γ₁, γ₂, γm, hm => by
    simp only [VExpr.liftN, er, flevel_liftN n D γ₁ γ₂ γm hm]
    have hBl := flevel_liftN n B ((flevel (γ₁ ++ γ₂) D - 1) :: γ₁) γ₂ γm hm
    simp only [List.cons_append, List.length_cons] at hBl
    rw [hBl]
    split
    · rfl
    · split
      · split
        · simp only [VExpr.liftN, El_liftN hAc, er_liftN hAc n D γ₁ γ₂ γm hm]
          have hB := er_liftN hAc n B (0 :: γ₁) γ₂ γm hm
          simpa only [List.cons_append, List.length_cons] using congrArg (fun x => VExpr.forallE _ (El A x)) hB
        · simp only [VExpr.liftN, El_liftN hAc, er_liftN hAc n D γ₁ γ₂ γm hm]
          have hB := er_liftN hAc n B ((flevel (γ₁ ++ γ₂) D - 1) :: γ₁) γ₂ γm hm
          simpa only [List.cons_append, List.length_cons] using congrArg (fun x => VExpr.forallE _ (El A x)) hB
      · split
        · simp only [VExpr.liftN, trueS_liftN]
          have hB := er_liftN hAc n B (0 :: γ₁) γ₂ γm hm
          simpa only [List.cons_append, List.length_cons] using congrArg (VExpr.forallE trueS) hB
        · simp only [VExpr.liftN, er_liftN hAc n D γ₁ γ₂ γm hm]
          have hB := er_liftN hAc n B ((flevel (γ₁ ++ γ₂) D - 1) :: γ₁) γ₂ γm hm
          simpa only [List.cons_append, List.length_cons] using congrArg (VExpr.forallE _) hB
  | .proj _ _ e, γ₁, γ₂, γm, hm => by
    simp only [VExpr.liftN, er, flevel_liftN n e γ₁ γ₂ γm hm]
    split
    · rfl
    · simp only [VExpr.liftN, er_liftN hAc n e γ₁ γ₂ γm hm]

theorem er_lift {A : VExpr} (hAc : A.ClosedN) (e : VExpr) (k : Nat) (γ : List Nat) :
    er A (k :: γ) e.lift = (er A γ e).lift := er_liftN hAc 1 e [] γ [k] rfl

/-- Unconditional commutation of `er A` with `instN` for ALL `e, a : VExpr`! -/
theorem er_instN {A : VExpr} (hAc : A.ClosedN) :
    ∀ (e a : VExpr) (γ₁ γ₂ : List Nat) (k : Nat),
      flevel γ₂ a = k →
      er A (γ₁ ++ γ₂) (e.inst a γ₁.length) =
        (er A (γ₁ ++ k :: γ₂) e).inst (er A γ₂ a) γ₁.length
  | .bvar i, a, γ₁, γ₂, k, ha => by
    simp only [VExpr.inst, instVar]
    split
    · rename_i h
      simp only [er, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
      split
      · rfl
      · simp [VExpr.inst, instVar, h]
    · split
      · rename_i h1 h2
        have hi : i = γ₁.length := by omega
        subst hi
        have hget : (γ₁ ++ k :: γ₂).getD γ₁.length 0 = k := by
          simp [List.getD_eq_getElem?_getD]
        simp only [er, hget]
        have hl := er_liftN hAc γ₁.length a [] γ₂ γ₁ rfl
        simp only [List.nil_append, List.length_nil] at hl
        split
        · rename_i hk0
          rw [hl, er_eq_trueI_of_zero (ha.trans hk0), trueI_liftN, trueI_inst]
        · rw [hl]; simp [VExpr.inst, instVar]
      · rename_i h1 h2
        have hget : (γ₁ ++ γ₂).getD (i - 1) 0 = (γ₁ ++ k :: γ₂).getD i 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : γ₁.length ≤ i - 1),
            List.getElem?_append_right (by omega : γ₁.length ≤ i)]
          rw [show i - γ₁.length = (i - 1 - γ₁.length) + 1 by omega, List.getElem?_cons_succ]
        simp only [er, hget]
        split
        · rfl
        · simp [VExpr.inst, instVar, h1, h2]
  | .sort _, _, _, _, _, _ => rfl
  | .const c ls, a, γ₁, γ₂, _, _ => by
    simp only [VExpr.inst, er]
    change (if flevel [] (.const c ls) = 0 then trueI else .const c ls) =
      (if flevel [] (.const c ls) = 0 then trueI else .const c ls).inst (er A γ₂ a) γ₁.length
    split <;> rfl
  | .app f b, a, γ₁, γ₂, k, ha => by
    simp only [VExpr.inst, er, flevel_instN f a γ₁ γ₂ k ha]
    split
    · rfl
    · simp only [VExpr.inst, er_instN hAc f a γ₁ γ₂ k ha, er_instN hAc b a γ₁ γ₂ k ha]
  | .lam D b, a, γ₁, γ₂, k, ha => by
    simp only [VExpr.inst, er, flevel_instN D a γ₁ γ₂ k ha]
    have hbl := flevel_instN b a ((flevel (γ₁ ++ k :: γ₂) D - 1) :: γ₁) γ₂ k ha
    simp only [List.cons_append, List.length_cons] at hbl
    rw [hbl]
    split
    · rfl
    · split
      · simp only [VExpr.inst, trueS_inst]
        have hb := er_instN hAc b a (0 :: γ₁) γ₂ k ha
        simpa only [List.cons_append, List.length_cons] using congrArg (VExpr.lam trueS) hb
      · simp only [VExpr.inst, er_instN hAc D a γ₁ γ₂ k ha]
        have hb := er_instN hAc b a ((flevel (γ₁ ++ k :: γ₂) D - 1) :: γ₁) γ₂ k ha
        simpa only [List.cons_append, List.length_cons] using congrArg (VExpr.lam _) hb
  | .forallE D B, a, γ₁, γ₂, k, ha => by
    simp only [VExpr.inst, er, flevel_instN D a γ₁ γ₂ k ha]
    have hBl := flevel_instN B a ((flevel (γ₁ ++ k :: γ₂) D - 1) :: γ₁) γ₂ k ha
    simp only [List.cons_append, List.length_cons] at hBl
    rw [hBl]
    split
    · rfl
    · split
      · split
        · simp only [VExpr.inst, El_inst hAc, er_instN hAc D a γ₁ γ₂ k ha]
          have hB := er_instN hAc B a (0 :: γ₁) γ₂ k ha
          simpa only [List.cons_append, List.length_cons] using congrArg (fun x => VExpr.forallE _ (El A x)) hB
        · simp only [VExpr.inst, El_inst hAc, er_instN hAc D a γ₁ γ₂ k ha]
          have hB := er_instN hAc B a ((flevel (γ₁ ++ k :: γ₂) D - 1) :: γ₁) γ₂ k ha
          simpa only [List.cons_append, List.length_cons] using congrArg (fun x => VExpr.forallE _ (El A x)) hB
      · split
        · simp only [VExpr.inst, trueS_inst]
          have hB := er_instN hAc B a (0 :: γ₁) γ₂ k ha
          simpa only [List.cons_append, List.length_cons] using congrArg (VExpr.forallE trueS) hB
        · simp only [VExpr.inst, er_instN hAc D a γ₁ γ₂ k ha]
          have hB := er_instN hAc B a ((flevel (γ₁ ++ k :: γ₂) D - 1) :: γ₁) γ₂ k ha
          simpa only [List.cons_append, List.length_cons] using congrArg (VExpr.forallE _) hB
  | .proj _ _ e, a, γ₁, γ₂, k, ha => by
    simp only [VExpr.inst, er, flevel_instN e a γ₁ γ₂ k ha]
    split
    · rfl
    · simp only [VExpr.inst, er_instN hAc e a γ₁ γ₂ k ha]

theorem er_inst {A : VExpr} (hAc : A.ClosedN) (e a : VExpr) (γ : List Nat) :
    er A γ (e.inst a) = (er A (flevel γ a :: γ) e).inst (er A γ a) :=
  er_instN hAc e a [] γ (flevel γ a) rfl

/-- `er A γ e` never references any De Bruijn index `i` where `γ.getD i 0 = 0`, so it is
invariant under any substitution `σ` that acts as the identity on all non-zero-level indices. -/
theorem er_subst_zero {A : VExpr} (hAc : A.ClosedN) :
    ∀ (e : VExpr) (γ : List Nat) (σ : Subst),
      (∀ i, γ.getD i 0 ≠ 0 → σ i = .bvar i) →
      (er A γ e).subst σ = er A γ e
  | .bvar i, γ, σ, hσ => by
    simp only [er]; split
    · rfl
    · rename_i h; exact hσ i h
  | .sort _, _, _, _ => rfl
  | .const c ls, γ, σ, _ => by simp only [er]; split <;> rfl
  | .app f a, γ, σ, hσ => by
    simp only [er]; split
    · rfl
    · simp only [VExpr.subst, er_subst_zero hAc f γ σ hσ, er_subst_zero hAc a γ σ hσ]
  | .lam D b, γ, σ, hσ => by
    have hlift : ∀ k, ∀ i, (k :: γ).getD i 0 ≠ 0 → σ.lift i = .bvar i := fun k i hi => by
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.getD_cons_succ] at hi
        change (σ i).lift = .bvar (i + 1)
        rw [hσ i hi]; simp [VExpr.lift, VExpr.liftN, liftVar, Nat.add_comm]
    simp only [er]; split
    · rfl
    · split
      · simp only [VExpr.subst, trueS_subst, er_subst_zero hAc b (0 :: γ) σ.lift (hlift 0)]
      · simp only [VExpr.subst, er_subst_zero hAc D γ σ hσ, er_subst_zero hAc b _ σ.lift (hlift _)]
  | .forallE D B, γ, σ, hσ => by
    have hlift : ∀ k, ∀ i, (k :: γ).getD i 0 ≠ 0 → σ.lift i = .bvar i := fun k i hi => by
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.getD_cons_succ] at hi
        change (σ i).lift = .bvar (i + 1)
        rw [hσ i hi]; simp [VExpr.lift, VExpr.liftN, liftVar, Nat.add_comm]
    simp only [er]; split
    · rfl
    · split
      · split
        · simp only [VExpr.subst, El_subst hAc, er_subst_zero hAc D γ σ hσ,
            er_subst_zero hAc B (0 :: γ) σ.lift (hlift 0)]
        · simp only [VExpr.subst, El_subst hAc, er_subst_zero hAc D γ σ hσ,
            er_subst_zero hAc B _ σ.lift (hlift _)]
      · split
        · simp only [VExpr.subst, trueS_subst,
            er_subst_zero hAc B (0 :: γ) σ.lift (hlift 0)]
        · simp only [VExpr.subst, er_subst_zero hAc D γ σ hσ,
            er_subst_zero hAc B _ σ.lift (hlift _)]
  | .proj _ _ e, γ, σ, hσ => by
    simp only [er]; split
    · rfl
    · simp only [VExpr.subst, er_subst_zero hAc e γ σ hσ]

/-! ### Context translations `erCtx` (for `flevel ≥ 1`) and `fCtx` (for `flevel = 0`) -/

/-- Context translation for Theorem A (`er_sound`): proof slots (`k = 0`) become `trueS`,
non-proof slots (`k ≥ 1`) become `er A γ T`. -/
def erCtx (A : VExpr) : List Nat → List VExpr → List VExpr
  | [], [] => []
  | k :: γ, T :: Γ => (if k = 0 then trueS else er A γ T) :: erCtx A γ Γ
  | _, _ => []

/-- Context translation for Theorem B (`friedman_proof`): proof slots (`k = 0`) become
`El A (er A γ T)`, non-proof slots (`k ≥ 1`) become `er A γ T`. -/
def fCtx (A : VExpr) : List Nat → List VExpr → List VExpr
  | [], [] => []
  | k :: γ, T :: Γ => (if k = 0 then El A (er A γ T) else er A γ T) :: fCtx A γ Γ
  | _, _ => []

theorem lookup_erCtx {A : VExpr} (hAc : A.ClosedN) :
    ∀ {Γ : List VExpr} {γ : List Nat} {i : Nat} {T : VExpr},
      Γ.length = γ.length → Lookup Γ i T →
      Lookup (erCtx A γ Γ) i (if γ.getD i 0 = 0 then trueS else er A γ T)
  | B :: Γ, k :: γ, 0, _, _, .zero => by
    simp only [erCtx, List.getD_cons_zero]
    split
    · exact Lookup.zero
    · rw [er_lift hAc]; exact .zero
  | B :: Γ, k :: γ, i + 1, _, hlen, .succ hl => by
    have ih := lookup_erCtx hAc (Nat.succ.inj hlen) hl
    simp only [erCtx, List.getD_cons_succ]
    by_cases h0 : γ.getD i 0 = 0
    · rw [ite_eq_left h0] at ih ⊢; exact Lookup.succ ih
    · rw [ite_eq_right h0] at ih ⊢; rw [er_lift hAc]; exact .succ ih

theorem lookup_fCtx {A : VExpr} (hAc : A.ClosedN) :
    ∀ {Γ : List VExpr} {γ : List Nat} {i : Nat} {T : VExpr},
      Γ.length = γ.length → Lookup Γ i T →
      Lookup (fCtx A γ Γ) i (if γ.getD i 0 = 0 then El A (er A γ T) else er A γ T)
  | B :: Γ, k :: γ, 0, _, _, .zero => by
    simp only [fCtx, List.getD_cons_zero]
    split
    · rw [er_lift hAc, ← El_lift hAc]; exact .zero
    · rw [er_lift hAc]; exact .zero
  | B :: Γ, k :: γ, i + 1, _, hlen, .succ hl => by
    have ih := lookup_fCtx hAc (Nat.succ.inj hlen) hl
    simp only [fCtx, List.getD_cons_succ]
    by_cases h0 : γ.getD i 0 = 0
    · rw [ite_eq_left h0] at ih ⊢; rw [er_lift hAc, ← El_lift hAc]; exact .succ ih
    · rw [ite_eq_right h0] at ih ⊢; rw [er_lift hAc]; exact .succ ih

private theorem lookup_erCtx_inv {A : VExpr} (hAc : A.ClosedN) :
    ∀ {Γ' : List VExpr} {γ' : List Nat} {j : Nat} {S' : VExpr},
      Γ'.length = γ'.length → Lookup (erCtx A γ' Γ') j S' →
      ∃ T', Lookup Γ' j T' ∧ S' = (if γ'.getD j 0 = 0 then trueS else er A γ' T')
  | [], [], _, _, _, hl => nomatch hl
  | T0 :: Γ0, k0 :: γ0, 0, _, _, .zero => by
    refine ⟨T0.lift, .zero, ?_⟩
    simp only [List.getD_cons_zero]
    split
    · rfl
    · exact (er_lift hAc T0 k0 γ0).symm
  | T0 :: Γ0, k0 :: γ0, n + 1, _, hlen, .succ hl => by
    obtain ⟨T1, hT1, hS1⟩ := lookup_erCtx_inv hAc (Nat.succ.inj hlen) hl
    refine ⟨T1.lift, .succ hT1, ?_⟩
    rw [hS1]; simp only [List.getD_cons_succ]
    by_cases h0 : γ0.getD n 0 = 0
    · rw [ite_eq_left h0, ite_eq_left h0]; rfl
    · rw [ite_eq_right h0, ite_eq_right h0]; exact (er_lift hAc T1 k0 γ0).symm

/-- Transport any `BDefEq natEnv` between `er`-translated expressions from `erCtx` to `fCtx`
(or to any context that agrees with `erCtx` at all non-zero-level slots). -/
theorem bdefeq_erCtx_to_any {A : VExpr} (hAc : A.ClosedN) {Γ : List VExpr} {γ : List Nat}
    {Δ : List VExpr} {e₁ e₂ T : VExpr} (hlen : Γ.length = γ.length)
    (hΔ : ∀ i T, Lookup Γ i T → γ.getD i 0 ≠ 0 → Lookup Δ i (er A γ T))
    (H : BDefEq natEnv (erCtx A γ Γ) (er A γ e₁) (er A γ e₂) (er A γ T)) :
    BDefEq natEnv Δ (er A γ e₁) (er A γ e₂) (er A γ T) := by
  let σ : Subst := fun i => if γ.getD i 0 = 0 then trueI else .bvar i
  have hσ_eq : ∀ e, (er A γ e).subst σ = er A γ e := fun e =>
    er_subst_zero hAc e γ σ fun i hi => by dsimp only [σ]; exact ite_eq_right hi
  have hsub := bdefeq_subst H (Δ := Δ) (σ := σ) fun i S hl => by
    obtain ⟨T', hT', rfl⟩ := lookup_erCtx_inv hAc hlen hl
    by_cases hk : γ.getD i 0 = 0
    · rw [ite_eq_left hk, trueS_subst]
      dsimp only [σ]; rw [ite_eq_left hk]
      exact trueI_ty
    · rw [ite_eq_right hk, hσ_eq T']
      dsimp only [σ]; rw [ite_eq_right hk]
      exact .bvar (hΔ i T' hT' hk)
  rwa [hσ_eq e₁, hσ_eq e₂, hσ_eq T] at hsub

theorem bdefeq_erCtx_to_fCtx {A : VExpr} (hAc : A.ClosedN) {Γ : List VExpr} {γ : List Nat}
    {e₁ e₂ T : VExpr} (hlen : Γ.length = γ.length)
    (H : BDefEq natEnv (erCtx A γ Γ) (er A γ e₁) (er A γ e₂) (er A γ T)) :
    BDefEq natEnv (fCtx A γ Γ) (er A γ e₁) (er A γ e₂) (er A γ T) :=
  bdefeq_erCtx_to_any hAc hlen (fun i T hT hi => by
    have h := lookup_fCtx hAc hlen hT
    rwa [ite_eq_right hi] at h) H

/-! ### Theorem A: `er_sound` for all `flevel ≥ 1` judgments of `BDefEq clEnv` -/

/-- `er A γ` leaves `recTy.instL [l]` and `iotaZero`/`iotaSucc` at `l.eval [] = 1` unchanged. -/
private theorem er_recTy_one {A : VExpr} {l : VLevel} (hl : l.eval [] = 1) (γ : List Nat) :
    er A γ (recTy.instL [l]) = recTy.instL [l] := by
  simp [er, flevel, recTy, motiveTy, zeroTy, succTy, nat, zero, succ, VExpr.instL, VLevel.inst,
    List.getD, hl]

private theorem er_iotaZero_one {A : VExpr} {l : VLevel} (hl : l.eval [] = 1) (γ : List Nat) :
    er A γ (iotaZero.lhs.instL [l]) = iotaZero.lhs.instL [l] ∧
    er A γ (iotaZero.rhs.instL [l]) = iotaZero.rhs.instL [l] ∧
    er A γ (iotaZero.type.instL [l]) = iotaZero.type.instL [l] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [er, flevel, iotaZero, VExpr.lams, VExpr.foralls, VExpr.appN, recC, motiveTy, zeroTy,
      succTy, nat, zero, succ, VExpr.instL, VLevel.inst, List.getD, hl]

private theorem er_iotaSucc_one {A : VExpr} {l : VLevel} (hl : l.eval [] = 1) (γ : List Nat) :
    er A γ (iotaSucc.lhs.instL [l]) = iotaSucc.lhs.instL [l] ∧
    er A γ (iotaSucc.rhs.instL [l]) = iotaSucc.rhs.instL [l] ∧
    er A γ (iotaSucc.type.instL [l]) = iotaSucc.type.instL [l] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [er, flevel, iotaSucc, VExpr.lams, VExpr.foralls, VExpr.appN, recC, motiveTy, zeroTy,
      succTy, nat, zero, succ, VExpr.instL, VLevel.inst, List.getD, hl]

/-- **Theorem A (`er_sound`)**: every `flevel ≥ 1` judgment of `BDefEq clEnv` translates directly
to `BDefEq natEnv` under `er A` — completely independent of `Classical.dne`. -/
theorem er_sound {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {Γ : List VExpr} {e₁ e₂ T : VExpr} (H : BDefEq clEnv Γ e₁ e₂ T) :
    ∀ {γ : List Nat}, FLevelOK Γ γ → 1 ≤ flevel γ e₁ →
      BDefEq natEnv (erCtx A γ Γ) (er A γ e₁) (er A γ e₂) (er A γ T) := by
  have hAc : A.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  induction H with
  | @bvar _ i _ h =>
    intro γ hγ h1
    simp only [flevel] at h1
    have h0 : ¬γ.getD i 0 = 0 := by omega
    have hlk := lookup_erCtx hAc hγ.1 h
    rw [ite_eq_right h0] at hlk
    simp only [er, ite_eq_right h0]
    exact .bvar hlk
  | symm H ih =>
    intro γ hγ h1
    have ⟨heq, _⟩ := bdefeq_flevel H hγ
    exact (ih hγ (heq ▸ h1)).symm
  | trans H₁ H₂ ih₁ ih₂ =>
    intro γ hγ h1
    have ⟨heq, _⟩ := bdefeq_flevel H₁ hγ
    exact (ih₁ hγ h1).trans (ih₂ hγ (heq ▸ h1))
  | sortDF w w' he hl =>
    intro γ _ _
    exact .sortDF w w' he hl
  | @constDF c ci ls ls' Γ hc w w' hlen he hle =>
    intro γ _ h1
    rcases clEnv_const hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [flevel, dneName] at h1
    · obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := match ls, hlen with | [l], _ => ⟨l, rfl⟩
      obtain ⟨l', rfl⟩ : ∃ l', ls' = [l'] := match ls', he with | [l'], _ => ⟨l', rfl⟩
      have hl1 : l.eval [] = 1 := by
        have hle1 : l.eval [] ≤ 1 := hle l (by simp)
        simp [flevel] at h1
        omega
      have hl1' : l'.eval [] = 1 := by
        cases he with | cons h _ => exact (congrFun h []).symm.trans hl1
      simp only [er, flevel, beq_self_eq_true, ite_true, List.headD_cons, hl1, hl1']
      change BDefEq natEnv (erCtx A γ Γ) (.const ``Nat.rec [l]) (.const ``Nat.rec [l']) (er A γ (recTy.instL [l]))
      rw [er_recTy_one hl1]
      exact .constDF hasNat_natEnv.hRec w w' hlen he hle
    · simp only [er, flevel, nat, VExpr.instL]
      exact .constDF hasNat_natEnv.hSucc w w' hlen he hle
    · simp only [er, flevel, nat, VExpr.instL]
      exact .constDF hasNat_natEnv.hZero w w' hlen he hle
    · simp only [er, flevel, VExpr.instL]
      exact .constDF hasNat_natEnv.hNat w w' hlen he hle
  | @appDF Γ f f' D B a a' H₁ H₂ ih₁ ih₂ =>
    intro γ hγ h1
    simp only [flevel] at h1
    have ⟨_, hft⟩ := bdefeq_flevel H₁ hγ
    have ⟨haeq, hat⟩ := bdefeq_flevel H₂ hγ
    simp only [flevel] at hft
    have hB2 : 2 ≤ flevel ((flevel γ D - 1) :: γ) B := by omega
    have hD1 : 1 ≤ flevel γ D := by omega
    have hf := ih₁ hγ h1
    have hfa : flevel γ a = flevel γ D - 1 := by omega
    rw [er_inst hAc B a γ, hfa]
    simp only [er, ite_eq_right (by omega : ¬flevel γ f = 0),
      ite_eq_right (by omega : ¬flevel γ f' = 0)]
    by_cases hD_le : flevel γ D ≤ 1
    · have ha0 : flevel γ a = 0 := by omega
      have ha0' : flevel γ a' = 0 := by omega
      have hfor : er A γ (.forallE D B) = .forallE trueS (er A (0 :: γ) B) := by
        simp only [er, ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) B = 0),
          ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) B = 1), ite_eq_left hD_le]
      rw [hfor] at hf
      rw [er_eq_trueI_of_zero ha0, er_eq_trueI_of_zero ha0', show flevel γ D - 1 = 0 by omega]
      exact .appDF hf trueI_ty
    · have ha1 : 1 ≤ flevel γ a := by omega
      have hfor : er A γ (.forallE D B) = .forallE (er A γ D) (er A ((flevel γ D - 1) :: γ) B) := by
        simp only [er, ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) B = 0),
          ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) B = 1), ite_eq_right hD_le]
      rw [hfor] at hf
      exact .appDF hf (ih₂ hγ ha1)
  | @lamDF Γ D D' u b b' B H₁ H₂ ih₁ ih₂ =>
    intro γ hγ h1
    have ⟨hDeq, hDt⟩ := bdefeq_flevel H₁ hγ
    have hD1 : 1 ≤ flevel γ D := by simp only [flevel] at hDt; omega
    have ⟨hbeq, hbt⟩ := bdefeq_flevel H₂ (hγ.cons hD1)
    simp only [flevel] at h1
    have hb1 : 1 ≤ flevel ((flevel γ D - 1) :: γ) b := h1
    have hB2 : 2 ≤ flevel ((flevel γ D - 1) :: γ) B := by omega
    have hb := ih₂ (hγ.cons hD1) hb1
    by_cases hD_le : flevel γ D ≤ 1
    · have hk0 : flevel γ D - 1 = 0 := by omega
      have hD'le : flevel γ D' ≤ 1 := by omega
      simp only [er, ← hDeq, ← hbeq, ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) b = 0),
        ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) B = 0),
        ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) B = 1), ite_eq_left hD_le]
      simp only [erCtx, hk0, ite_true] at hb
      exact .lamDF trueS_ty hb
    · have hk_ne : ¬(flevel γ D - 1 = 0) := by omega
      simp only [er, ← hDeq, ← hbeq, ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) b = 0),
        ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) B = 0),
        ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) B = 1), ite_eq_right hD_le]
      simp only [erCtx, ite_eq_right hk_ne] at hb
      exact .lamDF (ih₁ hγ hD1) hb
  | @forallEDF Γ D D' u B B' v H₁ H₂ huw hvw hu hv ih₁ ih₂ =>
    intro γ hγ _
    have ⟨hDeq, hDt⟩ := bdefeq_flevel H₁ hγ
    have hD1 : 1 ≤ flevel γ D := by simp only [flevel] at hDt; omega
    have ⟨hBeq, hBt⟩ := bdefeq_flevel H₂ (hγ.cons hD1)
    have hB1 : 1 ≤ flevel ((flevel γ D - 1) :: γ) B := by simp only [flevel] at hBt; omega
    have hDu : flevel γ D = u.eval [] + 1 := by simp only [flevel] at hDt; omega
    have hBv : flevel ((flevel γ D - 1) :: γ) B = v.eval [] + 1 := by simp only [flevel] at hBt; omega
    have hD := ih₁ hγ hD1
    have hB := ih₂ (hγ.cons hD1) hB1
    simp only [er] at hD hB ⊢
    rcases (by omega : v.eval [] = 0 ∨ v.eval [] = 1) with hv0 | hv1
    · have hB_eq1 : flevel ((flevel γ D - 1) :: γ) B = 1 := by omega
      have hB'_eq1 : flevel ((flevel γ D' - 1) :: γ) B' = 1 := by rw [← hDeq, ← hBeq]; exact hB_eq1
      have hB_ne0 : ¬flevel ((flevel γ D - 1) :: γ) B = 0 := by omega
      have hB'_ne0 : ¬flevel ((flevel γ D' - 1) :: γ) B' = 0 := by omega
      rcases (by omega : u.eval [] = 0 ∨ u.eval [] = 1) with hu0 | hu1
      · have hD_le : flevel γ D ≤ 1 := by omega
        have hD'_le : flevel γ D' ≤ 1 := by omega
        have hk0 : flevel γ D - 1 = 0 := by omega
        simp only [ite_eq_right hB_ne0, ite_eq_right hB'_ne0, ite_eq_left hB_eq1, ite_eq_left hB'_eq1,
          ite_eq_left hD_le, ite_eq_left hD'_le]
        have hD0 : BDefEq natEnv (erCtx A γ Γ) (er A γ D) (er A γ D') (.sort .zero) :=
          bdefeq_sort_zero_of huw hu0 hD
        have hElD : BDefEq natEnv (erCtx A γ Γ) (El A (er A γ D)) (El A (er A γ D')) (.sort u) :=
          bdefeq_to_sort_zero huw hu0 (El_defeq hA hD0)
        simp only [erCtx, hk0, ite_true] at hB
        have hB_tr : BDefEq natEnv (El A (er A γ D) :: erCtx A γ Γ) (er A (0 :: γ) B) (er A (0 :: γ) B') (.sort v) := by
          let σ0 : Subst := fun i => match i with | 0 => trueI | j + 1 => .bvar (j + 1)
          have hsub := bdefeq_subst hB (Δ := El A (er A γ D) :: erCtx A γ Γ) (σ := σ0) fun i S hl => by
            cases hl with
            | zero =>
              rw [VExpr.lift, trueS_liftN, trueS_subst]
              exact trueI_ty
            | succ hl =>
              have hS : ∀ e : VExpr, e.lift.subst σ0 = e.lift := fun e => by
                rw [VExpr.lift, subst_liftN_eq, ← VExpr.lift, lift_eq_subst e]
                apply congrArg (e.subst); funext j
                simp [σ0, liftVar, Nat.add_comm]
              rw [hS]
              exact .bvar (.succ hl)
          have hinv : ∀ e, (er A (0 :: γ) e).subst σ0 = er A (0 :: γ) e := fun e =>
            er_subst_zero hAc e (0 :: γ) σ0 fun i hi => by
              cases i with
              | zero => exact absurd rfl hi
              | succ _ => rfl
          rwa [hinv B, hinv B'] at hsub
        have hElB : BDefEq natEnv (El A (er A γ D) :: erCtx A γ Γ) (El A (er A (0 :: γ) B)) (El A (er A (0 :: γ) B')) (.sort v) :=
          bdefeq_to_sort_zero hvw hv0 (El_defeq hA (bdefeq_sort_zero_of hvw hv0 hB_tr))
        exact .forallEDF hElD hElB huw hvw hu hv
      · have hD_gt : ¬(flevel γ D ≤ 1) := by omega
        have hk_ne : ¬(flevel γ D - 1 = 0) := by omega
        simp only [← hDeq, ← hBeq, ite_eq_right hB_ne0, ite_eq_left hB_eq1, ite_eq_right hD_gt]
        simp only [erCtx, ite_eq_right hk_ne] at hB
        have hElB : BDefEq natEnv (er A γ D :: erCtx A γ Γ)
            (El A (er A ((flevel γ D - 1) :: γ) B)) (El A (er A ((flevel γ D - 1) :: γ) B')) (.sort v) :=
          bdefeq_to_sort_zero hvw hv0 (El_defeq hA (bdefeq_sort_zero_of hvw hv0 hB))
        exact .forallEDF hD hElB huw hvw hu hv
    · have hB_ne0 : ¬flevel ((flevel γ D - 1) :: γ) B = 0 := by omega
      have hB_ne1 : ¬flevel ((flevel γ D - 1) :: γ) B = 1 := by omega
      rcases (by omega : u.eval [] = 0 ∨ u.eval [] = 1) with hu0 | hu1
      · have hD_le : flevel γ D ≤ 1 := by omega
        have hk0 : flevel γ D - 1 = 0 := by omega
        simp only [← hDeq, ← hBeq, ite_eq_right hB_ne0, ite_eq_right hB_ne1, ite_eq_left hD_le]
        simp only [erCtx, hk0, ite_true] at hB
        exact .forallEDF (bdefeq_to_sort_zero huw hu0 trueS_ty) hB huw hvw hu hv
      · have hD_gt : ¬(flevel γ D ≤ 1) := by omega
        have hk_ne : ¬(flevel γ D - 1 = 0) := by omega
        simp only [← hDeq, ← hBeq, ite_eq_right hB_ne0, ite_eq_right hB_ne1, ite_eq_right hD_gt]
        simp only [erCtx, ite_eq_right hk_ne] at hB
        exact .forallEDF hD hB huw hvw hu hv
  | defeqDF H₁ H₂ ih₁ ih₂ =>
    intro γ hγ h1
    have ⟨_, ht⟩ := bdefeq_flevel H₂ hγ
    exact .defeqDF (ih₁ hγ (by omega)) (ih₂ hγ h1)
  | @beta D Γ e B e' H₁ H₂ ih₁ ih₂ =>
    intro γ hγ h1
    have ⟨_, hat⟩ := bdefeq_flevel H₂ hγ
    have hD1 : 1 ≤ flevel γ D := by omega
    have hfa : flevel γ e' = flevel γ D - 1 := by omega
    simp only [flevel] at h1
    have he1 : 1 ≤ flevel ((flevel γ D - 1) :: γ) e := h1
    have he := ih₁ (hγ.cons hD1) he1
    rw [er_inst hAc e e' γ, er_inst hAc B e' γ, hfa]
    by_cases hD_le : flevel γ D ≤ 1
    · have hk0 : flevel γ D - 1 = 0 := by omega
      have ha0 : flevel γ e' = 0 := by omega
      have he0 : ¬flevel (0 :: γ) e = 0 := by rw [← hk0]; omega
      simp only [er, flevel, hk0, ite_eq_right he0, ite_eq_left hD_le, er_eq_trueI_of_zero ha0]
      simp only [erCtx, hk0, ite_true] at he
      exact .beta he trueI_ty
    · have hk_ne : ¬(flevel γ D - 1 = 0) := by omega
      have ha1 : 1 ≤ flevel γ e' := by omega
      simp only [er, flevel, ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) e = 0),
        ite_eq_right hD_le]
      simp only [erCtx, ite_eq_right hk_ne] at he
      exact .beta he (ih₂ hγ ha1)
  | @eta Γ e D B H ih =>
    intro γ hγ h1
    simp only [flevel, flevel_lift] at h1
    have ⟨_, hft⟩ := bdefeq_flevel H hγ
    simp only [flevel] at hft
    have hB2 : 2 ≤ flevel ((flevel γ D - 1) :: γ) B := by omega
    have he := ih hγ h1
    by_cases hD_le : flevel γ D ≤ 1
    · have hk0 : flevel γ D - 1 = 0 := by omega
      have hfor : er A γ (.forallE D B) = .forallE trueS (er A (0 :: γ) B) := by
        simp only [er, ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) B = 0),
          ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) B = 1), ite_eq_left hD_le]
      rw [hfor] at he ⊢
      have hlam : er A γ (.lam D (.app e.lift (.bvar 0))) = .lam trueS (.app (er A γ e).lift trueI) := by
        simp only [er, flevel, flevel_lift, ite_eq_right (by omega : ¬flevel γ e = 0),
          ite_eq_left hD_le, hk0, List.getD_cons_zero, ite_true, er_lift hAc]
      rw [hlam]
      have hpir : BDefEq natEnv (trueS :: erCtx A γ Γ) trueI (.bvar 0) trueS :=
        .proofIrrel trueS_ty trueI_ty (.bvar .zero)
      have happ : BDefEq natEnv (trueS :: erCtx A γ Γ) (.app (er A γ e).lift trueI)
          (.app (er A γ e).lift (.bvar 0)) (er A (0 :: γ) B) := by
        have h := BDefEq.appDF (he.weak natEnv_ordered) hpir
        have hB_eq : ((er A (0 :: γ) B).liftN 1 1).inst trueI = er A (0 :: γ) B := by
          rw [VExpr.inst_eq, subst_liftN_eq]
          exact er_subst_zero hAc B (0 :: γ) _ fun i hi => by
            cases i with
            | zero => exact absurd rfl hi
            | succ i =>
              simp only [liftVar, show ¬(i + 1 < 1) by omega, ite_false, show 1 + (i + 1) = (i + 1) + 1 by omega]
              rfl
        simpa only [VExpr.lift, VExpr.liftN, trueS_liftN, hB_eq] using h
      exact (BDefEq.lamDF trueS_ty happ).trans (.eta he)
    · have hk_ne : ¬(flevel γ D - 1 = 0) := by omega
      have hfor : er A γ (.forallE D B) = .forallE (er A γ D) (er A ((flevel γ D - 1) :: γ) B) := by
        simp only [er, ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) B = 0),
          ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) B = 1), ite_eq_right hD_le]
      rw [hfor] at he ⊢
      have hlam : er A γ (.lam D (.app e.lift (.bvar 0))) = .lam (er A γ D) (.app (er A γ e).lift (.bvar 0)) := by
        simp only [er, flevel, flevel_lift, ite_eq_right (by omega : ¬flevel γ e = 0),
          ite_eq_right hD_le, List.getD_cons_zero, ite_eq_right hk_ne, er_lift hAc]
      rw [hlam]
      exact .eta he
  | proofIrrel H₁ H₂ _ =>
    intro γ hγ h1
    have ⟨_, hp⟩ := bdefeq_flevel H₁ hγ
    have ⟨_, hh⟩ := bdefeq_flevel H₂ hγ
    simp only [flevel, VLevel.eval] at hp
    exact False.elim (by omega)
  | @extra df ls Γ hd w hlen hle =>
    intro γ _ h1
    rcases natEnv_defeq hd with rfl | rfl
    · obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := match ls, hlen with | [l], _ => ⟨l, rfl⟩
      have hl1 : l.eval [] = 1 := by
        have hle1 : l.eval [] ≤ 1 := hle l (by simp)
        simp [flevel, iotaSucc, VExpr.lams, VExpr.appN, recC, VExpr.instL, VLevel.inst] at h1
        omega
      obtain ⟨hL, hR, hT⟩ := er_iotaSucc_one (A := A) hl1 γ
      rw [hL, hR, hT]
      exact .extra hasNat_natEnv.hIotaSucc w hlen hle
    · obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := match ls, hlen with | [l], _ => ⟨l, rfl⟩
      have hl1 : l.eval [] = 1 := by
        have hle1 : l.eval [] ≤ 1 := hle l (by simp)
        simp [flevel, iotaZero, VExpr.lams, VExpr.appN, recC, VExpr.instL, VLevel.inst] at h1
        omega
      obtain ⟨hL, hR, hT⟩ := er_iotaZero_one (A := A) hl1 γ
      rw [hL, hR, hT]
      exact .extra hasNat_natEnv.hIotaZero w hlen hle

/-! ### Inhabiting `dneName`, `Nat.rec.{0}`, `iotaZero.{0}`, `iotaSucc.{0}` under `El A` -/

/-- `er A γ falseS = ∀ p : Prop, El A p`. -/
theorem er_falseS (A : VExpr) (γ : List Nat) :
    er A γ falseS = .forallE (.sort .zero) (El A (.bvar 0)) := by
  simp [er, falseS, flevel, VLevel.eval, List.getD]

/-- `er A [] falseS` implies `A` (instantiate `p := A` and apply `id : A → A`). -/
theorem er_falseS_elim {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {Δ : List VExpr}
    (h : Thm (bounded natEnv) Δ (er A [] falseS)) : Thm (bounded natEnv) Δ A := by
  have hAc : A.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have hAΔ : BDefEq natEnv Δ A A (.sort .zero) := bdefeq_append (Δ := Δ) hA
  rw [er_falseS] at h
  obtain ⟨e, he⟩ := h
  have happ : Thm (bounded natEnv) Δ (El A A) := by
    have h1 := BDefEq.appDF he hAΔ
    have heq : (El A (.bvar 0)).inst A = El A A := by
      simp [El_inst hAc, VExpr.inst, instVar, liftN_zero]
    exact ⟨_, heq ▸ h1⟩
  exact El_elim_A hA happ

/-- `A` implies `er A [] falseS` (for any `p : Prop` and `k : p → A`, return `a : A`). -/
theorem er_falseS_intro {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {Δ : List VExpr}
    (ha : Thm (bounded natEnv) Δ A) : Thm (bounded natEnv) Δ (er A [] falseS) := by
  have hAc : A.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  rw [er_falseS]
  have h1 : Thm (bounded natEnv) (.sort .zero :: Δ) (El A (.bvar 0)) :=
    El_of_A hA (.bvar .zero) (by
      have hw := ha.weak (env := bounded natEnv) (A := .sort .zero)
      rwa [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)] at hw)
  obtain ⟨e, he⟩ := h1
  exact ⟨.lam (.sort .zero) e, .lamDF (.sortDF trivial trivial rfl rfl) he⟩

/-- **Friedman interpretation of `Classical.dne`** inside `natEnv`, for any closed `A : Prop`. -/
theorem dne_friedman {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {Δ : List VExpr} :
    Thm (bounded natEnv) Δ (El A (er A [] dneS)) := by
  have hAc : A.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have hbot_ty : ∀ Δ', BDefEq natEnv Δ' (er A [] falseS) (er A [] falseS) (.sort .zero) := fun Δ' => by
    rw [er_falseS]
    exact bdefeq_sort_zero_of (l := .imax (.succ .zero) .zero) ⟨trivial, trivial⟩ rfl
      (.forallEDF (.sortDF trivial trivial rfl rfl) (El_ty hA (.bvar .zero)) trivial trivial (by decide) (by decide))
  have hbot_cl : (er A [] falseS).ClosedN := by
    rw [er_falseS]
    exact ⟨trivial, ⟨⟨Nat.zero_lt_succ 0, by rw [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)]; exact hAc.mono (Nat.zero_le _)⟩,
      by rw [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)]; exact hAc.mono (Nat.zero_le _)⟩⟩
  have hdne_eq : er A [] dneS =
      .forallE (.sort .zero)
        (El A (.forallE (El A (.forallE (El A (.forallE (El A (.bvar 0)) (El A (er A [] falseS))))
          (El A (er A [] falseS)))) (El A (.bvar 1)))) := by
    rw [er_falseS]
    simp [dneS, imp, neg, falseS, er, flevel, VExpr.lift, VExpr.liftN, liftVar, VLevel.eval, List.getD]
  rw [hdne_eq]
  have hp0 : BDefEq natEnv (.sort .zero :: Δ) (.bvar 0) (.bvar 0) (.sort .zero) := .bvar .zero
  have hP1 : BDefEq natEnv (.sort .zero :: Δ)
      (.forallE (El A (.bvar 0)) (El A (er A [] falseS)))
      (.forallE (El A (.bvar 0)) (El A (er A [] falseS))) (.sort .zero) :=
    bdefeq_sort_zero_of (l := .imax .zero .zero) ⟨trivial, trivial⟩ rfl
      (.forallEDF (El_ty hA hp0) (El_ty hA (hbot_ty _)) trivial trivial (by decide) (by decide))
  have hP2 : BDefEq natEnv (.sort .zero :: Δ)
      (.forallE (El A (.forallE (El A (.bvar 0)) (El A (er A [] falseS)))) (El A (er A [] falseS)))
      (.forallE (El A (.forallE (El A (.bvar 0)) (El A (er A [] falseS)))) (El A (er A [] falseS))) (.sort .zero) :=
    bdefeq_sort_zero_of (l := .imax .zero .zero) ⟨trivial, trivial⟩ rfl
      (.forallEDF (El_ty hA hP1) (El_ty hA (hbot_ty _)) trivial trivial (by decide) (by decide))
  have hBody_ty : BDefEq natEnv (.sort .zero :: Δ)
      (.forallE (El A (.forallE (El A (.forallE (El A (.bvar 0)) (El A (er A [] falseS))))
        (El A (er A [] falseS)))) (El A (.bvar 1)))
      (.forallE (El A (.forallE (El A (.forallE (El A (.bvar 0)) (El A (er A [] falseS))))
        (El A (er A [] falseS)))) (El A (.bvar 1))) (.sort .zero) :=
    bdefeq_sort_zero_of (l := .imax .zero .zero) ⟨trivial, trivial⟩ rfl
      (.forallEDF (El_ty hA hP2) (El_ty hA (.bvar (.succ .zero))) trivial trivial (by decide) (by decide))
  refine El_lam hA (.sortDF trivial trivial rfl rfl) trivial (by decide) hBody_ty ?_
  let Δ₁ := VExpr.sort .zero :: Δ
  let Q1 := VExpr.forallE (El A (.bvar 0)) (El A (er A [] falseS))
  let Q2 := VExpr.forallE (El A Q1) (El A (er A [] falseS))
  refine El_lam hA (El_ty hA hP2) trivial (by decide) (by exact .bvar (.succ .zero)) ?_
  let Δ₂ := El A Q2 :: Δ₁
  have hp1 : BDefEq natEnv Δ₂ (.bvar 1) (.bvar 1) (.sort .zero) := .bvar (.succ .zero)
  have hA2 : BDefEq natEnv Δ₂ A A (.sort .zero) := bdefeq_append (Δ := Δ₂) hA
  refine Thm.intro (env := bounded natEnv) (impTy (env := bounded natEnv) hp1 hA2) ?_
  let Δ₃ := imp (.bvar 1) A :: Δ₂
  have hp2 : BDefEq natEnv Δ₃ (.bvar 2) (.bvar 2) (.sort .zero) := .bvar (.succ (.succ .zero))
  have hQ1_3 : BDefEq natEnv Δ₃ (.forallE (El A (.bvar 2)) (El A (er A [] falseS)))
      (.forallE (El A (.bvar 2)) (El A (er A [] falseS))) (.sort .zero) :=
    bdefeq_sort_zero_of (l := .imax .zero .zero) ⟨trivial, trivial⟩ rfl
      (.forallEDF (El_ty hA hp2) (El_ty hA (hbot_ty _)) trivial trivial (by decide) (by decide))
  have hQ2_3 : BDefEq natEnv Δ₃ (.forallE (El A (.forallE (El A (.bvar 2)) (El A (er A [] falseS))))
      (El A (er A [] falseS)))
      (.forallE (El A (.forallE (El A (.bvar 2)) (El A (er A [] falseS))))
      (El A (er A [] falseS))) (.sort .zero) :=
    bdefeq_sort_zero_of (l := .imax .zero .zero) ⟨trivial, trivial⟩ rfl
      (.forallEDF (El_ty hA hQ1_3) (El_ty hA (hbot_ty _)) trivial trivial (by decide) (by decide))
  have hk1 : Thm (bounded natEnv) Δ₃ (El A (.forallE (El A (.bvar 2)) (El A (er A [] falseS)))) := by
    refine El_lam hA (El_ty hA hp2) trivial (by decide) (hbot_ty _) ?_
    have hep : Thm (bounded natEnv) (El A (.bvar 2) :: Δ₃) (El A (.bvar 3)) := by
      have h := Thm.hyp (env := bounded natEnv) (Γ := El A (.bvar 2) :: Δ₃) .zero
      simpa [El_lift hAc, VExpr.lift, VExpr.liftN, liftVar] using h
    have hk : Thm (bounded natEnv) (El A (.bvar 2) :: Δ₃) (imp (.bvar 3) A) := by
      have h := Thm.hyp (env := bounded natEnv) (Γ := El A (.bvar 2) :: Δ₃) (.succ .zero)
      simpa [imp_liftN, VExpr.lift, VExpr.liftN, liftVar, hAc.liftN_eq (Nat.zero_le _)] using h
    exact El_of_A hA (hbot_ty _) (Thm.mp (env := bounded natEnv) hep hk)
  have hH : Thm (bounded natEnv) Δ₃ (El A (.forallE (El A (.forallE (El A (.bvar 2)) (El A (er A [] falseS))))
      (El A (er A [] falseS)))) := by
    have h := Thm.hyp (env := bounded natEnv) (Γ := Δ₃) (.succ .zero)
    simpa [Q2, Q1, El_lift hAc, El_liftN hAc, VExpr.lift, VExpr.liftN, liftVar, hbot_cl.liftN_eq (Nat.zero_le _)] using h
  obtain ⟨ek1, hek1⟩ := hk1
  have hbot_el : Thm (bounded natEnv) Δ₃ (El A (er A [] falseS)) := by
    have h := El_app hA hQ2_3 hek1 (by simpa only [closedN_inst_eq hbot_cl (Nat.zero_le _)] using hbot_ty Δ₃) hH
    simpa only [closedN_inst_eq hbot_cl (Nat.zero_le _)] using h
  have hElA : Thm (bounded natEnv) Δ₃ (El A A) := by
    refine El_bind hA (hbot_ty Δ₃) (bdefeq_append (Δ := Δ₃) hA) hbot_el ?_
    have hb : Thm (bounded natEnv) (er A [] falseS :: Δ₃) (er A [] falseS) := by
      have h := Thm.hyp (env := bounded natEnv) (Γ := er A [] falseS :: Δ₃) .zero
      rwa [VExpr.lift, hbot_cl.liftN_eq (Nat.zero_le _)] at h
    have hAl : A.lift = A := by rw [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)]
    rw [hAl]
    exact El_intro hA (bdefeq_append (Δ := er A [] falseS :: Δ₃) hA) (er_falseS_elim hA hb)
  have hres := El_elim_A hA hElA
  simpa only [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)] using hres

/-- Helper: `BDefEq natEnv Δ (.forallE D₁ B₁) (.forallE D₂ B₂) (.sort .zero)` for `Prop` codomain. -/
private theorem bdefeq_pi_prop {Δ : List VExpr} {D₁ D₂ B₁ B₂ : VExpr} {u : VLevel}
    (hD : BDefEq natEnv Δ D₁ D₂ (.sort u)) (huw : u.WF 0) (hu : u.eval [] ≤ 1)
    (hB : BDefEq natEnv (D₁ :: Δ) B₁ B₂ (.sort .zero)) :
    BDefEq natEnv Δ (.forallE D₁ B₁) (.forallE D₂ B₂) (.sort .zero) :=
  bdefeq_sort_zero_of (l := .imax u .zero) ⟨huw, trivial⟩ (by simp [VLevel.eval, Lean.Nat.imax])
    (.forallEDF hD hB huw trivial hu (by decide))

/-- Helper: `Nat → .sort l` has type `.sort (.imax 1 (succ l))` when `l.eval [] = 0`. -/
private theorem motiveTy_ty {Δ : List VExpr} {l : VLevel} (hl : l.WF 0) (hl0 : l.eval [] = 0) :
    BDefEq natEnv Δ (.forallE nat (.sort l)) (.forallE nat (.sort l))
      (.sort (.imax (.succ .zero) (.succ l))) :=
  .forallEDF hasNat_natEnv.bnatT (.sortDF hl hl rfl hl0) trivial hl (by decide) (by simp [VLevel.eval, hl0])

private theorem motiveTy_level_le {l : VLevel} (hl0 : l.eval [] = 0) :
    (VLevel.imax (.succ .zero) (.succ l)).eval [] ≤ 1 := by
  simp [VLevel.eval, Lean.Nat.imax, hl0]

/-- **Friedman interpretation of `Nat.rec.{0}`** inside `natEnv`, using `natEnv`'s own `Nat.rec.{0}`
(`Obj.Thm.ind`) at the `El A`-wrapped motive `fun n : Nat => El A (M n)`. -/
theorem rec0_friedman {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {Δ : List VExpr}
    {l : VLevel} (hl : l.WF 0) (hl0 : l.eval [] = 0) :
    Thm (bounded natEnv) Δ (El A (er A [] (recTy.instL [l]))) := by
  have hAc : A.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have hrec_eq : er A [] (recTy.instL [l]) =
      .forallE (.forallE nat (.sort l))
        (El A (.forallE (El A (.app (.bvar 0) zero))
          (El A (.forallE
            (El A (.forallE nat
              (El A (.forallE (El A (.app (.bvar 2) (.bvar 0)))
                (El A (.app (.bvar 3) (.app succ (.bvar 1))))))))
            (El A (.forallE nat (El A (.app (.bvar 3) (.bvar 0))))))))) := by
    simp [er, flevel, recTy, motiveTy, zeroTy, succTy, nat, zero, succ, VExpr.instL, VLevel.inst,
      List.getD, hl0]
  rw [hrec_eq]
  have hmt := motiveTy_ty (Δ := Δ) hl hl0
  let Δ1 := VExpr.forallE nat (.sort l) :: Δ
  have hM1 : BDefEq natEnv Δ1 (.bvar 0) (.bvar 0) (.forallE nat (.sort l)) := by
    have h := BDefEq.bvar (env := natEnv) (Γ := Δ1) .zero
    simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h
  have hM0_1 : BDefEq natEnv Δ1 (.app (.bvar 0) zero) (.app (.bvar 0) zero) (.sort .zero) :=
    bdefeq_sort_zero_of hl hl0 (.appDF hM1 hasNat_natEnv.bzeroT)
  let Δ2 := El A (.app (.bvar 0) zero) :: Δ1
  let stepP2 : VExpr :=
    .forallE nat (El A (.forallE (El A (.app (.bvar 2) (.bvar 0)))
      (El A (.app (.bvar 3) (.app succ (.bvar 1))))))
  have hstepP2_ty : BDefEq natEnv Δ2 stepP2 stepP2 (.sort .zero) := by
    have hMn : BDefEq natEnv (nat :: Δ2) (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort .zero) :=
      bdefeq_sort_zero_of hl hl0 (.appDF (by
        have h := BDefEq.bvar (env := natEnv) (Γ := nat :: Δ2) (.succ (.succ .zero))
        simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h)
        (by simpa [VExpr.lift, nat_liftN] using BDefEq.bvar (env := natEnv) (Γ := nat :: Δ2) .zero))
    have hMsn : BDefEq natEnv (El A (.app (.bvar 2) (.bvar 0)) :: nat :: Δ2)
        (.app (.bvar 3) (.app succ (.bvar 1))) (.app (.bvar 3) (.app succ (.bvar 1))) (.sort .zero) :=
      bdefeq_sort_zero_of hl hl0 (.appDF (by
        have h := BDefEq.bvar (env := natEnv)
          (Γ := El A (.app (.bvar 2) (.bvar 0)) :: nat :: Δ2) (.succ (.succ (.succ .zero)))
        simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h)
        (.appDF hasNat_natEnv.bsuccT
          (by
            have hb := BDefEq.bvar (env := natEnv)
              (Γ := El A (.app (.bvar 2) (.bvar 0)) :: nat :: Δ2) (.succ .zero)
            simpa [VExpr.lift, nat_liftN] using hb)))
    have hinner := bdefeq_pi_prop (El_ty hA hMn) trivial (by decide) (El_ty hA hMsn)
    exact bdefeq_pi_prop hasNat_natEnv.bnatT trivial (by decide) (El_ty hA hinner)
  let Δ3 := El A stepP2 :: Δ2
  have hMn3 : BDefEq natEnv (nat :: Δ3) (.app (.bvar 3) (.bvar 0)) (.app (.bvar 3) (.bvar 0)) (.sort .zero) :=
    bdefeq_sort_zero_of hl hl0 (.appDF (by
      have h := BDefEq.bvar (env := natEnv) (Γ := nat :: Δ3) (.succ (.succ (.succ .zero)))
      simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h)
      (by simpa [VExpr.lift, nat_liftN] using BDefEq.bvar (env := natEnv) (Γ := nat :: Δ3) .zero))
  have hGoal3_ty := bdefeq_pi_prop hasNat_natEnv.bnatT trivial (by decide) (El_ty hA hMn3)
  have hL2_ty := bdefeq_pi_prop (El_ty hA hstepP2_ty) trivial (by decide) (El_ty hA hGoal3_ty)
  have hL1_ty := bdefeq_pi_prop (El_ty hA hM0_1) trivial (by decide) (El_ty hA hL2_ty)
  refine El_lam hA hmt ⟨trivial, hl⟩ (motiveTy_level_le hl0) hL1_ty ?_
  refine El_lam hA (El_ty hA hM0_1) trivial (by decide) hL2_ty ?_
  refine El_lam hA (El_ty hA hstepP2_ty) trivial (by decide) hGoal3_ty ?_
  refine El_lam hA hasNat_natEnv.bnatT trivial (by decide) hMn3 ?_
  let Δ4 := nat :: Δ3
  have hs_hyp : Thm (bounded natEnv) Δ4 (El A stepP2.lift.lift) := by
    have h := Thm.hyp (env := bounded natEnv) (Γ := Δ4) (.succ .zero)
    simpa only [El_lift hAc] using h
  have hstepP4_ty : BDefEq natEnv Δ4 stepP2.lift.lift stepP2.lift.lift (.sort .zero) :=
    (hstepP2_ty.weak natEnv_ordered).weak natEnv_ordered
  refine El_bind hA hstepP4_ty hMn3 hs_hyp ?_
  let Δ5 := stepP2.lift.lift :: Δ4
  have hM5_k : BDefEq natEnv (nat :: Δ5) (.app (.bvar 5) (.bvar 0)) (.app (.bvar 5) (.bvar 0)) (.sort .zero) :=
    bdefeq_sort_zero_of hl hl0 (.appDF (by
      have h := BDefEq.bvar (env := natEnv) (Γ := nat :: Δ5) (.succ (.succ (.succ (.succ (.succ .zero)))))
      simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h)
      (by simpa [VExpr.lift, nat_liftN] using BDefEq.bvar (env := natEnv) (Γ := nat :: Δ5) .zero))
  have hbase : Thm (bounded natEnv) Δ5 (El A (.app (.bvar 4) zero)) := by
    have h := Thm.hyp (env := bounded natEnv) (Γ := Δ5) (.succ (.succ (.succ .zero)))
    simpa [El_lift hAc, VExpr.lift, VExpr.liftN, liftVar, zero_liftN] using h
  have hstep : Thm (bounded natEnv) (nat :: Δ5)
      (imp (El A (.app (.bvar 5) (.bvar 0))) (El A (.app (.bvar 5) (.app succ (.bvar 0))))) := by
    refine Thm.intro (env := bounded natEnv) (El_ty hA hM5_k) ?_
    let Δ6 := El A (.app (.bvar 5) (.bvar 0)) :: nat :: Δ5
    have hM6 : BDefEq natEnv Δ6 (.bvar 6) (.bvar 6) (.forallE nat (.sort l)) := by
      have h := BDefEq.bvar (env := natEnv) (Γ := Δ6) (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
      simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h
    have hM6k : BDefEq natEnv Δ6 (.app (.bvar 6) (.bvar 1)) (.app (.bvar 6) (.bvar 1)) (.sort .zero) :=
      bdefeq_sort_zero_of hl hl0 (.appDF hM6
        (by simpa [VExpr.lift, nat_liftN] using BDefEq.bvar (env := natEnv) (Γ := Δ6) (.succ .zero)))
    have hM6sk : BDefEq natEnv Δ6 (.app (.bvar 6) (.app succ (.bvar 1))) (.app (.bvar 6) (.app succ (.bvar 1))) (.sort .zero) :=
      bdefeq_sort_zero_of hl hl0 (.appDF hM6
        (.appDF hasNat_natEnv.bsuccT
          (by simpa [VExpr.lift, nat_liftN] using BDefEq.bvar (env := natEnv) (Γ := Δ6) (.succ .zero))))
    have hM6sk' : BDefEq natEnv (El A (.app (.bvar 6) (.bvar 1)) :: Δ6)
        (.app (.bvar 7) (.app succ (.bvar 2))) (.app (.bvar 7) (.app succ (.bvar 2))) (.sort .zero) := by
      simpa [VExpr.lift, VExpr.liftN, liftVar, succ_liftN] using hM6sk.weak natEnv_ordered
    have hpi6 := bdefeq_pi_prop (El_ty hA hM6k) trivial (by decide) (El_ty hA hM6sk')
    obtain ⟨es, hes⟩ : Thm (bounded natEnv) Δ6
        (.forallE nat (El A (.forallE (El A (.app (.bvar 7) (.bvar 0))) (El A (.app (.bvar 8) (.app succ (.bvar 1))))))) := by
      have h := Thm.hyp (env := bounded natEnv) (Γ := Δ6) (.succ (.succ .zero))
      simpa [stepP2, El_liftN hAc, VExpr.lift, VExpr.liftN, liftVar, nat_liftN, succ_liftN] using h
    have hsk_el : Thm (bounded natEnv) Δ6
        (El A (.forallE (El A (.app (.bvar 6) (.bvar 1))) (El A (.app (.bvar 7) (.app succ (.bvar 2)))))) := by
      have hb1 : BDefEq natEnv Δ6 (.bvar 1) (.bvar 1) nat := by
        have h := BDefEq.bvar (env := natEnv) (Γ := Δ6) (.succ .zero)
        simpa [VExpr.lift, nat_liftN] using h
      have h1 := BDefEq.appDF hes hb1
      have h1' : BDefEq natEnv Δ6 (.app es (.bvar 1)) (.app es (.bvar 1))
          (El A (.forallE (El A (.app (.bvar 6) (.bvar 1))) (El A (.app (.bvar 7) (.app succ (.bvar 2)))))) := by
        simpa [El_inst hAc, VExpr.inst, instVar, VExpr.liftN, liftVar, succ_inst] using h1
      exact ⟨_, h1'⟩
    have hres := El_app hA hpi6
      (by simpa [El_lift hAc, VExpr.lift, VExpr.liftN, liftVar] using BDefEq.bvar (env := natEnv) (Γ := Δ6) .zero)
      (by simpa [VExpr.inst, instVar, succ_inst] using hM6sk) hsk_el
    simpa [El_lift hAc, VExpr.lift, VExpr.liftN, liftVar, succ_liftN, VExpr.inst, instVar, succ_inst] using hres
  have hall := Thm.ind (env := bounded natEnv) (P := El A (.app (.bvar 5) (.bvar 0)))
    (El_ty hA hM5_k)
    (by simpa [El_inst hAc, VExpr.inst, instVar, zero_inst] using hbase)
    (by simpa [El_liftN hAc, El_inst hAc, imp_liftN, imp_inst, VExpr.liftN, liftVar, VExpr.inst, instVar, S, succ_inst] using hstep)
  have hb1 : BDefEq natEnv Δ5 (.bvar 1) (.bvar 1) nat := by
    have h := BDefEq.bvar (env := natEnv) (Γ := Δ5) (.succ .zero)
    simpa [VExpr.lift, nat_liftN] using h
  have hres := Thm.allE (env := bounded natEnv) hall hb1
  simpa [El_lift hAc, El_inst hAc, VExpr.lift, VExpr.liftN, liftVar, VExpr.inst, instVar] using hres

/-- Inhabit `El A (er A [] (iotaZero.type.instL [l]))` for `l.eval [] = 0`. -/
theorem iotaZero0_friedman {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {Δ : List VExpr}
    {l : VLevel} (hl : l.WF 0) (hl0 : l.eval [] = 0) :
    Thm (bounded natEnv) Δ (El A (er A [] (iotaZero.type.instL [l]))) := by
  have hAc : A.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have heq : er A [] (iotaZero.type.instL [l]) =
      .forallE (.forallE nat (.sort l))
        (El A (.forallE (El A (.app (.bvar 0) zero))
          (El A (.forallE
            (El A (.forallE nat
              (El A (.forallE (El A (.app (.bvar 2) (.bvar 0)))
                (El A (.app (.bvar 3) (.app succ (.bvar 1))))))))
            (El A (.app (.bvar 2) zero)))))) := by
    simp [er, flevel, iotaZero, VExpr.foralls, motiveTy, zeroTy, succTy, nat, zero, succ,
      VExpr.instL, VLevel.inst, List.getD, hl0]
  rw [heq]
  have hmt := motiveTy_ty (Δ := Δ) hl hl0
  let Δ1 := VExpr.forallE nat (.sort l) :: Δ
  have hM1 : BDefEq natEnv Δ1 (.bvar 0) (.bvar 0) (.forallE nat (.sort l)) := by
    have h := BDefEq.bvar (env := natEnv) (Γ := Δ1) .zero
    simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h
  have hM0_1 : BDefEq natEnv Δ1 (.app (.bvar 0) zero) (.app (.bvar 0) zero) (.sort .zero) :=
    bdefeq_sort_zero_of hl hl0 (.appDF hM1 hasNat_natEnv.bzeroT)
  let Δ2 := El A (.app (.bvar 0) zero) :: Δ1
  let stepP2 : VExpr :=
    .forallE nat (El A (.forallE (El A (.app (.bvar 2) (.bvar 0)))
      (El A (.app (.bvar 3) (.app succ (.bvar 1))))))
  have hstepP2_ty : BDefEq natEnv Δ2 stepP2 stepP2 (.sort .zero) := by
    have hMn : BDefEq natEnv (nat :: Δ2) (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort .zero) :=
      bdefeq_sort_zero_of hl hl0 (.appDF (by
        have h := BDefEq.bvar (env := natEnv) (Γ := nat :: Δ2) (.succ (.succ .zero))
        simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h)
        (by simpa [VExpr.lift, nat_liftN] using BDefEq.bvar (env := natEnv) (Γ := nat :: Δ2) .zero))
    have hMsn : BDefEq natEnv (El A (.app (.bvar 2) (.bvar 0)) :: nat :: Δ2)
        (.app (.bvar 3) (.app succ (.bvar 1))) (.app (.bvar 3) (.app succ (.bvar 1))) (.sort .zero) :=
      bdefeq_sort_zero_of hl hl0 (.appDF (by
        have h := BDefEq.bvar (env := natEnv)
          (Γ := El A (.app (.bvar 2) (.bvar 0)) :: nat :: Δ2) (.succ (.succ (.succ .zero)))
        simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h)
        (.appDF hasNat_natEnv.bsuccT
          (by
            have hb := BDefEq.bvar (env := natEnv)
              (Γ := El A (.app (.bvar 2) (.bvar 0)) :: nat :: Δ2) (.succ .zero)
            simpa [VExpr.lift, nat_liftN] using hb)))
    exact bdefeq_pi_prop hasNat_natEnv.bnatT trivial (by decide)
      (El_ty hA (bdefeq_pi_prop (El_ty hA hMn) trivial (by decide) (El_ty hA hMsn)))
  let Δ3 := El A stepP2 :: Δ2
  have hM0_3 : BDefEq natEnv Δ3 (.app (.bvar 2) zero) (.app (.bvar 2) zero) (.sort .zero) :=
    bdefeq_sort_zero_of hl hl0 (.appDF (by
      have h := BDefEq.bvar (env := natEnv) (Γ := Δ3) (.succ (.succ .zero))
      simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h) hasNat_natEnv.bzeroT)
  have hL2_ty := bdefeq_pi_prop (El_ty hA hstepP2_ty) trivial (by decide) (El_ty hA hM0_3)
  have hL1_ty := bdefeq_pi_prop (El_ty hA hM0_1) trivial (by decide) (El_ty hA hL2_ty)
  refine El_lam hA hmt ⟨trivial, hl⟩ (motiveTy_level_le hl0) hL1_ty ?_
  refine El_lam hA (El_ty hA hM0_1) trivial (by decide) hL2_ty ?_
  refine El_lam hA (El_ty hA hstepP2_ty) trivial (by decide) hM0_3 ?_
  have h := Thm.hyp (env := bounded natEnv) (Γ := Δ3) (.succ .zero)
  simpa [El_lift hAc, VExpr.lift, VExpr.liftN, liftVar, zero_liftN] using h

/-- Helper: typing of `er A [] (recTy.instL [l]) : Prop` when `l.eval [] = 0`. -/
private theorem er_recTy0_ty {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {Δ : List VExpr} {l : VLevel} (hl : l.WF 0) (hl0 : l.eval [] = 0) :
    BDefEq natEnv Δ (er A [] (recTy.instL [l])) (er A [] (recTy.instL [l])) (.sort .zero) := by
  have hrec_eq : er A [] (recTy.instL [l]) =
      .forallE (.forallE nat (.sort l))
        (El A (.forallE (El A (.app (.bvar 0) zero))
          (El A (.forallE
            (El A (.forallE nat
              (El A (.forallE (El A (.app (.bvar 2) (.bvar 0)))
                (El A (.app (.bvar 3) (.app succ (.bvar 1))))))))
            (El A (.forallE nat (El A (.app (.bvar 3) (.bvar 0))))))))) := by
    simp [er, flevel, recTy, motiveTy, zeroTy, succTy, nat, zero, succ, VExpr.instL, VLevel.inst,
      List.getD, hl0]
  rw [hrec_eq]
  have hM_ := BDefEq.bvar (env := natEnv) (Γ := [VExpr.forallE nat (.sort l)]) .zero
  simp only [VExpr.lift, VExpr.liftN, nat_liftN] at hM_
  have hM0_ := bdefeq_sort_zero_of hl hl0 (.appDF hM_ hasNat_natEnv.bzeroT)
  let D2 := [El A (.app (.bvar 0) zero), VExpr.forallE nat (.sort l)]
  let sP2 : VExpr := .forallE nat (El A (.forallE (El A (.app (.bvar 2) (.bvar 0)))
    (El A (.app (.bvar 3) (.app succ (.bvar 1))))))
  have hsP2 : BDefEq natEnv D2 sP2 sP2 (.sort .zero) := by
    have hMn_ : BDefEq natEnv (nat :: D2) (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort .zero) :=
      bdefeq_sort_zero_of hl hl0 (.appDF (by
        have h := BDefEq.bvar (env := natEnv) (Γ := nat :: D2) (.succ (.succ .zero))
        simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h)
        (by simpa [VExpr.lift, nat_liftN] using BDefEq.bvar (env := natEnv) (Γ := nat :: D2) .zero))
    have hMsn_ : BDefEq natEnv (El A (.app (.bvar 2) (.bvar 0)) :: nat :: D2)
        (.app (.bvar 3) (.app succ (.bvar 1))) (.app (.bvar 3) (.app succ (.bvar 1))) (.sort .zero) :=
      bdefeq_sort_zero_of hl hl0 (.appDF (by
        have h := BDefEq.bvar (env := natEnv)
          (Γ := El A (.app (.bvar 2) (.bvar 0)) :: nat :: D2) (.succ (.succ (.succ .zero)))
        simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h)
        (.appDF hasNat_natEnv.bsuccT
          (by
            have hb := BDefEq.bvar (env := natEnv)
              (Γ := El A (.app (.bvar 2) (.bvar 0)) :: nat :: D2) (.succ .zero)
            simpa [VExpr.lift, nat_liftN] using hb)))
    exact bdefeq_pi_prop hasNat_natEnv.bnatT trivial (by decide)
      (El_ty hA (bdefeq_pi_prop (El_ty hA hMn_) trivial (by decide) (El_ty hA hMsn_)))
  have hMn3_ : BDefEq natEnv (nat :: El A sP2 :: D2) (.app (.bvar 3) (.bvar 0)) (.app (.bvar 3) (.bvar 0)) (.sort .zero) :=
    bdefeq_sort_zero_of hl hl0 (.appDF (by
      have h := BDefEq.bvar (env := natEnv) (Γ := nat :: El A sP2 :: D2) (.succ (.succ (.succ .zero)))
      simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h)
      (by simpa [VExpr.lift, nat_liftN] using BDefEq.bvar (env := natEnv) (Γ := nat :: El A sP2 :: D2) .zero))
  have hG3_ := bdefeq_pi_prop hasNat_natEnv.bnatT trivial (by decide) (El_ty hA hMn3_)
  have hL2_ := bdefeq_pi_prop (El_ty hA hsP2) trivial (by decide) (El_ty hA hG3_)
  have hL1_ := bdefeq_pi_prop (El_ty hA hM0_) trivial (by decide) (El_ty hA hL2_)
  exact bdefeq_append (Δ := Δ) (bdefeq_pi_prop (motiveTy_ty hl hl0) ⟨trivial, hl⟩ (motiveTy_level_le hl0) (El_ty hA hL1_))

/-- Inhabit `El A (er A [] (iotaSucc.type.instL [l]))` for `l.eval [] = 0`. -/
theorem iotaSucc0_friedman {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {Δ : List VExpr}
    {l : VLevel} (hl : l.WF 0) (hl0 : l.eval [] = 0) :
    Thm (bounded natEnv) Δ (El A (er A [] (iotaSucc.type.instL [l]))) := by
  have hAc : A.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have heq : er A [] (iotaSucc.type.instL [l]) =
      .forallE (.forallE nat (.sort l))
        (El A (.forallE (El A (.app (.bvar 0) zero))
          (El A (.forallE
            (El A (.forallE nat
              (El A (.forallE (El A (.app (.bvar 2) (.bvar 0)))
                (El A (.app (.bvar 3) (.app succ (.bvar 1))))))))
            (El A (.forallE nat (El A (.app (.bvar 3) (.app succ (.bvar 0)))))))))) := by
    simp [er, flevel, iotaSucc, VExpr.foralls, motiveTy, zeroTy, succTy, nat, zero, succ,
      VExpr.instL, VLevel.inst, List.getD, hl0]
  rw [heq]
  have hmt := motiveTy_ty (Δ := Δ) hl hl0
  let Δ1 := VExpr.forallE nat (.sort l) :: Δ
  have hM1 : BDefEq natEnv Δ1 (.bvar 0) (.bvar 0) (.forallE nat (.sort l)) := by
    have h := BDefEq.bvar (env := natEnv) (Γ := Δ1) .zero
    simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h
  have hM0_1 : BDefEq natEnv Δ1 (.app (.bvar 0) zero) (.app (.bvar 0) zero) (.sort .zero) :=
    bdefeq_sort_zero_of hl hl0 (.appDF hM1 hasNat_natEnv.bzeroT)
  let Δ2 := El A (.app (.bvar 0) zero) :: Δ1
  let stepP2 : VExpr :=
    .forallE nat (El A (.forallE (El A (.app (.bvar 2) (.bvar 0)))
      (El A (.app (.bvar 3) (.app succ (.bvar 1))))))
  have hstepP2_ty : BDefEq natEnv Δ2 stepP2 stepP2 (.sort .zero) := by
    have hMn : BDefEq natEnv (nat :: Δ2) (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort .zero) :=
      bdefeq_sort_zero_of hl hl0 (.appDF (by
        have h := BDefEq.bvar (env := natEnv) (Γ := nat :: Δ2) (.succ (.succ .zero))
        simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h)
        (by simpa [VExpr.lift, nat_liftN] using BDefEq.bvar (env := natEnv) (Γ := nat :: Δ2) .zero))
    have hMsn : BDefEq natEnv (El A (.app (.bvar 2) (.bvar 0)) :: nat :: Δ2)
        (.app (.bvar 3) (.app succ (.bvar 1))) (.app (.bvar 3) (.app succ (.bvar 1))) (.sort .zero) :=
      bdefeq_sort_zero_of hl hl0 (.appDF (by
        have h := BDefEq.bvar (env := natEnv)
          (Γ := El A (.app (.bvar 2) (.bvar 0)) :: nat :: Δ2) (.succ (.succ (.succ .zero)))
        simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h)
        (.appDF hasNat_natEnv.bsuccT
          (by
            have hb := BDefEq.bvar (env := natEnv)
              (Γ := El A (.app (.bvar 2) (.bvar 0)) :: nat :: Δ2) (.succ .zero)
            simpa [VExpr.lift, nat_liftN] using hb)))
    exact bdefeq_pi_prop hasNat_natEnv.bnatT trivial (by decide)
      (El_ty hA (bdefeq_pi_prop (El_ty hA hMn) trivial (by decide) (El_ty hA hMsn)))
  let Δ3 := El A stepP2 :: Δ2
  have hMsn3 : BDefEq natEnv (nat :: Δ3) (.app (.bvar 3) (.app succ (.bvar 0)))
      (.app (.bvar 3) (.app succ (.bvar 0))) (.sort .zero) :=
    bdefeq_sort_zero_of hl hl0 (.appDF (by
      have h := BDefEq.bvar (env := natEnv) (Γ := nat :: Δ3) (.succ (.succ (.succ .zero)))
      simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h)
      (.appDF hasNat_natEnv.bsuccT
        (by simpa [VExpr.lift, nat_liftN] using BDefEq.bvar (env := natEnv) (Γ := nat :: Δ3) .zero)))
  have hGoal3_ty := bdefeq_pi_prop hasNat_natEnv.bnatT trivial (by decide) (El_ty hA hMsn3)
  have hL2_ty := bdefeq_pi_prop (El_ty hA hstepP2_ty) trivial (by decide) (El_ty hA hGoal3_ty)
  have hL1_ty := bdefeq_pi_prop (El_ty hA hM0_1) trivial (by decide) (El_ty hA hL2_ty)
  refine El_lam hA hmt ⟨trivial, hl⟩ (motiveTy_level_le hl0) hL1_ty ?_
  refine El_lam hA (El_ty hA hM0_1) trivial (by decide) hL2_ty ?_
  refine El_lam hA (El_ty hA hstepP2_ty) trivial (by decide) hGoal3_ty ?_
  refine El_lam hA hasNat_natEnv.bnatT trivial (by decide) hMsn3 ?_
  let Δ4 := nat :: Δ3
  have hrec := rec0_friedman hA (Δ := Δ4) hl hl0
  have hrec_eq : er A [] (recTy.instL [l]) =
      .forallE (.forallE nat (.sort l))
        (El A (.forallE (El A (.app (.bvar 0) zero))
          (El A (.forallE
            (El A (.forallE nat
              (El A (.forallE (El A (.app (.bvar 2) (.bvar 0)))
                (El A (.app (.bvar 3) (.app succ (.bvar 1))))))))
            (El A (.forallE nat (El A (.app (.bvar 3) (.bvar 0))))))))) := by
    simp [er, flevel, recTy, motiveTy, zeroTy, succTy, nat, zero, succ, VExpr.instL, VLevel.inst,
      List.getD, hl0]
  rw [hrec_eq] at hrec
  have hM4 : BDefEq natEnv Δ4 (.bvar 3) (.bvar 3) (.forallE nat (.sort l)) := by
    have h := BDefEq.bvar (env := natEnv) (Γ := Δ4) (.succ (.succ (.succ .zero)))
    simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h
  have hM0_4 : BDefEq natEnv Δ4 (.app (.bvar 3) zero) (.app (.bvar 3) zero) (.sort .zero) :=
    bdefeq_sort_zero_of hl hl0 (.appDF hM4 hasNat_natEnv.bzeroT)
  have hstepP4_ty : BDefEq natEnv Δ4 stepP2.lift.lift stepP2.lift.lift (.sort .zero) :=
    (hstepP2_ty.weak natEnv_ordered).weak natEnv_ordered
  have hMn4 : BDefEq natEnv (nat :: Δ4) (.app (.bvar 4) (.bvar 0)) (.app (.bvar 4) (.bvar 0)) (.sort .zero) :=
    bdefeq_sort_zero_of hl hl0 (.appDF (by
      have h := BDefEq.bvar (env := natEnv) (Γ := nat :: Δ4) (.succ (.succ (.succ (.succ .zero))))
      simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h)
      (by simpa [VExpr.lift, nat_liftN] using BDefEq.bvar (env := natEnv) (Γ := nat :: Δ4) .zero))
  have hAll4_ty := bdefeq_pi_prop hasNat_natEnv.bnatT trivial (by decide) (El_ty hA hMn4)
  have hS4_ty := bdefeq_pi_prop (El_ty hA hstepP4_ty) trivial (by decide) (El_ty hA (by
    simpa [El_lift hAc, VExpr.lift, VExpr.liftN, liftVar, nat_liftN] using hAll4_ty.weak natEnv_ordered))
  have hZ4_ty := bdefeq_pi_prop (El_ty hA hM0_4) trivial (by decide) (El_ty hA (by
    simpa [El_lift hAc, VExpr.lift, VExpr.liftN, liftVar, nat_liftN] using hS4_ty.weak natEnv_ordered))
  have hPi0_ty : BDefEq natEnv Δ4 (er A [] (recTy.instL [l])) (er A [] (recTy.instL [l])) (.sort .zero) :=
    er_recTy0_ty hA hl hl0
  rw [hrec_eq] at hPi0_ty
  have ha1 := El_app hA hPi0_ty hM4 (by
    simpa [stepP2, El_inst hAc, El_lift hAc, El_liftN hAc, VExpr.inst, instVar, VExpr.lift, VExpr.liftN,
      liftVar, nat_inst, zero_inst, succ_inst, nat_liftN, succ_liftN] using hZ4_ty) hrec
  simp [El_inst hAc, VExpr.inst, instVar, VExpr.liftN, liftVar, nat_inst, zero_inst, succ_inst] at ha1
  have hz4 : BDefEq natEnv Δ4 (.bvar 2) (.bvar 2) (El A (.app (.bvar 3) zero)) := by
    have h := BDefEq.bvar (env := natEnv) (Γ := Δ4) (.succ (.succ .zero))
    simpa [El_lift hAc, VExpr.lift, VExpr.liftN, liftVar, zero_liftN] using h
  have ha2 := El_app hA (by
    simpa [stepP2, El_lift hAc, El_liftN hAc, VExpr.lift, VExpr.liftN, liftVar, nat_liftN, succ_liftN] using hZ4_ty)
    hz4 (by
      simpa [stepP2, El_inst hAc, El_lift hAc, El_liftN hAc, VExpr.inst, instVar, VExpr.lift, VExpr.liftN,
        liftVar, nat_inst, succ_inst, nat_liftN, succ_liftN] using hS4_ty) ha1
  simp [El_inst hAc, VExpr.inst, instVar, nat_inst, succ_inst] at ha2
  have hs4 : BDefEq natEnv Δ4 (.bvar 1) (.bvar 1) (El A stepP2.lift.lift) := by
    have h := BDefEq.bvar (env := natEnv) (Γ := Δ4) (.succ .zero)
    simpa [El_lift hAc] using h
  have ha3 := El_app hA (by
    simpa [stepP2, El_lift hAc, El_liftN hAc, VExpr.lift, VExpr.liftN, liftVar, nat_liftN, succ_liftN] using hS4_ty)
    (by simpa [stepP2, El_lift hAc, El_liftN hAc, VExpr.lift, VExpr.liftN, liftVar, nat_liftN, succ_liftN] using hs4)
    (by simpa [El_inst hAc, VExpr.inst, instVar, VExpr.liftN, liftVar, nat_inst] using hAll4_ty) ha2
  simp [El_inst hAc, VExpr.inst, instVar, nat_inst] at ha3
  have ha4 := El_app hA hAll4_ty
    (.appDF hasNat_natEnv.bsuccT
      (by simpa [VExpr.lift, nat_liftN] using BDefEq.bvar (env := natEnv) (Γ := Δ4) .zero))
    (by simpa [VExpr.inst, instVar] using hMsn3) ha3
  simpa [El_inst hAc, VExpr.inst, instVar] using ha4

/-! ### Theorem B: `TyOK`, `FCtxWF`, and `friedman_main` -/

/-- Context conversion at arbitrary depth `Δ₁` in `BDefEq natEnv`. -/
private theorem bdefeq_ctx_conv {Δ₁ Δ₂ : List VExpr} {X₁ X₂ e₁ e₂ T : VExpr} {u : VLevel}
    (hX : BDefEq natEnv Δ₂ X₁ X₂ (.sort u))
    (H : BDefEq natEnv (Δ₁ ++ X₁ :: Δ₂) e₁ e₂ T) :
    BDefEq natEnv (Δ₁ ++ X₂ :: Δ₂) e₁ e₂ T := by
  have hsub := bdefeq_subst H (Δ := Δ₁ ++ X₂ :: Δ₂) (σ := Subst.id) fun i S hl => by
    rw [VExpr.subst_id]
    have hlk : ∀ (L : List VExpr) (j : Nat) (U : VExpr), Lookup (L ++ X₁ :: Δ₂) j U →
        BDefEq natEnv (L ++ X₂ :: Δ₂) (.bvar j) (.bvar j) U := by
      intro L; induction L with
      | nil =>
        intro j U h; cases h with
        | zero => exact .defeqDF (hX.symm.weak natEnv_ordered) (.bvar .zero)
        | succ h => exact .bvar (.succ h)
      | cons Z L ih =>
        intro j U h; cases h with
        | zero => exact .bvar .zero
        | succ h =>
          simpa [VExpr.lift, VExpr.liftN, liftVar, Nat.add_comm] using (ih _ _ h).weak natEnv_ordered
    exact hlk Δ₁ i S hl
  rwa [VExpr.subst_id, VExpr.subst_id, VExpr.subst_id] at hsub

/-- Lift every entry in a prefix `Γ₁` across one inserted binder at its bottom. -/
def liftCtx : List VExpr → List VExpr
  | [] => []
  | T :: Γ₁ => T.liftN 1 Γ₁.length :: liftCtx Γ₁

theorem liftCtx_length (Γ₁ : List VExpr) : (liftCtx Γ₁).length = Γ₁.length := by
  induction Γ₁ with
  | nil => rfl
  | cons _ _ ih => simp [liftCtx, ih]

private theorem liftCtx_LiftN (Δ₁ Δ₂ : List VExpr) (X : VExpr) :
    Ctx.LiftN 1 Δ₁.length (Δ₁ ++ Δ₂) (liftCtx Δ₁ ++ X :: Δ₂) := by
  induction Δ₁ with
  | nil => exact .one
  | cons Z L ih => exact .succ ih

/-- Weakening at arbitrary depth `Δ₁` in `BDefEq natEnv`. -/
private theorem bdefeq_weak_at {Δ₁ Δ₂ : List VExpr} {X e₁ e₂ T : VExpr}
    (H : BDefEq natEnv (Δ₁ ++ Δ₂) e₁ e₂ T) :
    BDefEq natEnv (liftCtx Δ₁ ++ X :: Δ₂)
      (e₁.liftN 1 Δ₁.length) (e₂.liftN 1 Δ₁.length) (T.liftN 1 Δ₁.length) :=
  H.weakN natEnv_ordered (liftCtx_LiftN Δ₁ Δ₂ X)

/-- Instantiate `a` into every entry of a prefix `Γ₁` (at the bottom of `Γ₁`). -/
def instCtx (a : VExpr) : List VExpr → List VExpr
  | [] => []
  | T :: Γ₁ => T.inst a Γ₁.length :: instCtx a Γ₁

theorem instCtx_length (a : VExpr) (Γ₁ : List VExpr) : (instCtx a Γ₁).length = Γ₁.length := by
  induction Γ₁ with
  | nil => rfl
  | cons _ _ ih => simp [instCtx, ih]

private theorem instCtx_InstN (Δ₁ Δ₂ : List VExpr) (X a : VExpr) :
    Ctx.InstN Δ₂ a X Δ₁.length (Δ₁ ++ X :: Δ₂) (instCtx a Δ₁ ++ Δ₂) := by
  induction Δ₁ with
  | nil => exact .zero
  | cons Z L ih => exact .succ ih

/-- Instantiation at arbitrary depth `Δ₁` in `BDefEq natEnv`. -/
private theorem bdefeq_inst_at {Δ₁ Δ₂ : List VExpr} {X a e₁ e₂ T : VExpr}
    (ha : BDefEq natEnv Δ₂ a a X)
    (H : BDefEq natEnv (Δ₁ ++ X :: Δ₂) e₁ e₂ T) :
    BDefEq natEnv (instCtx a Δ₁ ++ Δ₂)
      (e₁.inst a Δ₁.length) (e₂.inst a Δ₁.length) (T.inst a Δ₁.length) :=
  BDefEq.instN natEnv_ordered ha (instCtx_InstN Δ₁ Δ₂ X a) H

/-- `er A (γ₁ ++ 0 :: γ₂) e` does not mention `bvar γ₁.length`, so instantiating `x` or `trueI`
at depth `γ₁.length` gives the exact same result. -/
theorem er_instN_zero_irrel {A : VExpr} (hAc : A.ClosedN) (x : VExpr) :
    ∀ (e : VExpr) (γ₁ γ₂ : List Nat),
      (er A (γ₁ ++ 0 :: γ₂) e).inst x γ₁.length = (er A (γ₁ ++ 0 :: γ₂) e).inst trueI γ₁.length
  | .bvar i, γ₁, γ₂ => by
    simp only [er]
    split
    · rw [trueI_inst, trueI_inst]
    · rename_i hne
      simp only [VExpr.inst, instVar]
      split
      · rfl
      · split
        · rename_i h1 h2
          exfalso; apply hne
          have hi : i = γ₁.length := by omega
          subst hi; simp [List.getD_eq_getElem?_getD]
        · rfl
  | .sort _, _, _ => rfl
  | .const c ls, γ₁, γ₂ => by
    simp only [er]
    change (if flevel [] (.const c ls) = 0 then trueI else .const c ls).inst x γ₁.length =
      (if flevel [] (.const c ls) = 0 then trueI else .const c ls).inst trueI γ₁.length
    split <;> rfl
  | .app f b, γ₁, γ₂ => by
    simp only [er]; split
    · rw [trueI_inst, trueI_inst]
    · simp only [VExpr.inst, er_instN_zero_irrel hAc x f γ₁ γ₂, er_instN_zero_irrel hAc x b γ₁ γ₂]
  | .lam D b, γ₁, γ₂ => by
    simp only [er]; split
    · rw [trueI_inst, trueI_inst]
    · split
      · simp only [VExpr.inst, trueS_inst]
        have hb := er_instN_zero_irrel hAc x b (0 :: γ₁) γ₂
        simpa only [List.cons_append, List.length_cons] using congrArg (VExpr.lam trueS) hb
      · simp only [VExpr.inst, er_instN_zero_irrel hAc x D γ₁ γ₂]
        have hb := er_instN_zero_irrel hAc x b ((flevel (γ₁ ++ 0 :: γ₂) D - 1) :: γ₁) γ₂
        simpa only [List.cons_append, List.length_cons] using congrArg (VExpr.lam _) hb
  | .forallE D B, γ₁, γ₂ => by
    simp only [er]; split
    · rw [trueI_inst, trueI_inst]
    · split
      · split
        · simp only [VExpr.inst, El_inst hAc, er_instN_zero_irrel hAc x D γ₁ γ₂]
          have hB := er_instN_zero_irrel hAc x B (0 :: γ₁) γ₂
          simpa only [List.cons_append, List.length_cons] using congrArg (fun z => VExpr.forallE _ (El A z)) hB
        · simp only [VExpr.inst, El_inst hAc, er_instN_zero_irrel hAc x D γ₁ γ₂]
          have hB := er_instN_zero_irrel hAc x B ((flevel (γ₁ ++ 0 :: γ₂) D - 1) :: γ₁) γ₂
          simpa only [List.cons_append, List.length_cons] using congrArg (fun z => VExpr.forallE _ (El A z)) hB
      · split
        · simp only [VExpr.inst, trueS_inst]
          have hB := er_instN_zero_irrel hAc x B (0 :: γ₁) γ₂
          simpa only [List.cons_append, List.length_cons] using congrArg (VExpr.forallE trueS) hB
        · simp only [VExpr.inst, er_instN_zero_irrel hAc x D γ₁ γ₂]
          have hB := er_instN_zero_irrel hAc x B ((flevel (γ₁ ++ 0 :: γ₂) D - 1) :: γ₁) γ₂
          simpa only [List.cons_append, List.length_cons] using congrArg (VExpr.forallE _) hB
  | .proj _ _ e, γ₁, γ₂ => by
    simp only [er]; split
    · rw [trueI_inst, trueI_inst]
    · simp only [VExpr.inst, er_instN_zero_irrel hAc x e γ₁ γ₂]

private theorem fCtx_take_append (A : VExpr) :
    ∀ {γ₁ γ₂ : List Nat} {Γ₁ Γ₂ : List VExpr}, Γ₁.length = γ₁.length →
      (fCtx A (γ₁ ++ γ₂) (Γ₁ ++ Γ₂)).take Γ₁.length ++ fCtx A γ₂ Γ₂ = fCtx A (γ₁ ++ γ₂) (Γ₁ ++ Γ₂)
  | [], _, [], _, _ => rfl
  | _ :: γ₁, γ₂, _ :: Γ₁, Γ₂, h => by
    simp only [List.cons_append, fCtx, List.length_cons, List.take_succ_cons,
      fCtx_take_append A (γ₁ := γ₁) (γ₂ := γ₂) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Nat.succ.inj h)]

private theorem fCtx_take_length (A : VExpr) :
    ∀ {γ₁ γ₂ : List Nat} {Γ₁ Γ₂ : List VExpr}, Γ₁.length = γ₁.length →
      ((fCtx A (γ₁ ++ γ₂) (Γ₁ ++ Γ₂)).take Γ₁.length).length = Γ₁.length
  | [], _, [], _, _ => rfl
  | _ :: γ₁, γ₂, _ :: Γ₁, Γ₂, h => by
    simp only [List.cons_append, fCtx, List.length_cons, List.take_succ_cons,
      fCtx_take_length A (γ₁ := γ₁) (γ₂ := γ₂) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Nat.succ.inj h)]

theorem fCtx_liftCtx {A : VExpr} (hAc : A.ClosedN) (X : VExpr) (kx : Nat) :
    ∀ {γ₁ γ₂ : List Nat} {Γ₁ Γ₂ : List VExpr}, Γ₁.length = γ₁.length →
      fCtx A (γ₁ ++ kx :: γ₂) (liftCtx Γ₁ ++ X :: Γ₂) =
        liftCtx (fCtx A (γ₁ ++ γ₂) (Γ₁ ++ Γ₂) |>.take Γ₁.length) ++
          (if kx = 0 then El A (er A γ₂ X) else er A γ₂ X) :: fCtx A γ₂ Γ₂
  | [], γ₂, [], Γ₂, _ => rfl
  | k :: γ₁, γ₂, T :: Γ₁, Γ₂, hlen => by
    have h1 := Nat.succ.inj hlen
    have ih := fCtx_liftCtx hAc X kx (γ₁ := γ₁) (γ₂ := γ₂) (Γ₁ := Γ₁) (Γ₂ := Γ₂) h1
    simp only [liftCtx, List.cons_append, fCtx, List.length_cons, List.take_succ_cons]
    rw [fCtx_take_length A h1, ih]
    congr 1
    have her := er_liftN hAc 1 T γ₁ γ₂ [kx] rfl
    simp only [List.append_assoc, List.singleton_append] at her
    rw [h1, her]
    split
    · exact (El_liftN hAc _ 1 γ₁.length).symm
    · rfl

theorem fCtx_instCtx {A : VExpr} (hAc : A.ClosedN) (D a ea : VExpr) (kd : Nat)
    {γ₂ : List Nat} {Γ₂ : List VExpr}
    (hea : (kd = 0 ∧ flevel γ₂ a = 0) ∨ (kd ≠ 0 ∧ flevel γ₂ a = kd ∧ ea = er A γ₂ a)) :
    ∀ {γ₁ : List Nat} {Γ₁ : List VExpr}, Γ₁.length = γ₁.length →
      fCtx A (γ₁ ++ γ₂) (instCtx a Γ₁ ++ Γ₂) =
        instCtx ea ((fCtx A (γ₁ ++ kd :: γ₂) (Γ₁ ++ D :: Γ₂)).take Γ₁.length) ++ fCtx A γ₂ Γ₂
  | [], [], _ => rfl
  | k :: γ₁, T :: Γ₁, hlen => by
    have h1 := Nat.succ.inj hlen
    have ih := fCtx_instCtx hAc D a ea kd (γ₂ := γ₂) (Γ₂ := Γ₂) hea (γ₁ := γ₁) (Γ₁ := Γ₁) h1
    simp only [instCtx, List.cons_append, fCtx, List.length_cons, List.take_succ_cons]
    rw [fCtx_take_length A (γ₂ := kd :: γ₂) (Γ₂ := D :: Γ₂) h1, ih]
    congr 1
    have her : er A (γ₁ ++ γ₂) (T.inst a Γ₁.length) = (er A (γ₁ ++ kd :: γ₂) T).inst ea Γ₁.length := by
      rw [h1]
      rcases hea with ⟨rfl, ha0⟩ | ⟨_, hak, rfl⟩
      · rw [er_instN hAc T a γ₁ γ₂ 0 ha0, er_eq_trueI_of_zero ha0]
        exact (er_instN_zero_irrel hAc ea T γ₁ γ₂).symm
      · exact er_instN hAc T a γ₁ γ₂ kd hak
    rw [her]
    split
    · exact (El_inst hAc _ ea Γ₁.length).symm
    · rfl

/-- Structural typing invariant on `clEnv` expressions `e` in `(Γ, γ)`:
every `Prop`-codomain `.forallE D B` subexpression of `e` has `er A (k :: γ) B : Prop` in `fCtx`.
Eliminates any need for `forallE`-inversion when typing `El_app` in `friedman_main`. -/
def TyOK (A : VExpr) : List VExpr → List Nat → VExpr → Prop
  | _, _, .bvar _ => True
  | _, _, .sort _ => True
  | _, _, .const _ _ => True
  | Γ, γ, .app f a => TyOK A Γ γ f ∧ TyOK A Γ γ a
  | Γ, γ, .lam D b => TyOK A Γ γ D ∧ TyOK A (D :: Γ) ((flevel γ D - 1) :: γ) b
  | Γ, γ, .forallE D B =>
      let k := flevel γ D - 1
      TyOK A Γ γ D ∧ TyOK A (D :: Γ) (k :: γ) B ∧
      (flevel (k :: γ) B = 1 →
        BDefEq natEnv (fCtx A (k :: γ) (D :: Γ)) (er A (k :: γ) B) (er A (k :: γ) B) (.sort .zero))
  | Γ, γ, .proj _ _ e => TyOK A Γ γ e

theorem TyOK_liftN {A : VExpr} (hAc : A.ClosedN) (X : VExpr) (kx : Nat) :
    ∀ (e : VExpr) (Γ₁ Γ₂ : List VExpr) (γ₁ γ₂ : List Nat),
      Γ₁.length = γ₁.length →
      TyOK A (Γ₁ ++ Γ₂) (γ₁ ++ γ₂) e →
      TyOK A (liftCtx Γ₁ ++ X :: Γ₂) (γ₁ ++ kx :: γ₂) (e.liftN 1 Γ₁.length)
  | .bvar _, _, _, _, _, _, _ => trivial
  | .sort _, _, _, _, _, _, _ => trivial
  | .const _ _, _, _, _, _, _, _ => trivial
  | .app f a, Γ₁, Γ₂, γ₁, γ₂, hlen, ⟨hf, ha⟩ =>
      ⟨TyOK_liftN hAc X kx f Γ₁ Γ₂ γ₁ γ₂ hlen hf, TyOK_liftN hAc X kx a Γ₁ Γ₂ γ₁ γ₂ hlen ha⟩
  | .lam D b, Γ₁, Γ₂, γ₁, γ₂, hlen, ⟨hD, hb⟩ => by
      refine ⟨TyOK_liftN hAc X kx D Γ₁ Γ₂ γ₁ γ₂ hlen hD, ?_⟩
      have hfl := flevel_liftN 1 D γ₁ γ₂ [kx] rfl
      simp only [List.append_assoc, List.singleton_append] at hfl
      rw [hlen, hfl]
      have hb' := TyOK_liftN hAc X kx b (D :: Γ₁) Γ₂ ((flevel (γ₁ ++ γ₂) D - 1) :: γ₁) γ₂
        (by simp [hlen]) hb
      simpa only [liftCtx, List.cons_append, List.length_cons, hlen] using hb'
  | .forallE D B, Γ₁, Γ₂, γ₁, γ₂, hlen, ⟨hD, hB, hBty⟩ => by
      have hflD := flevel_liftN 1 D γ₁ γ₂ [kx] rfl
      simp only [List.append_assoc, List.singleton_append] at hflD
      have hflB := flevel_liftN 1 B ((flevel (γ₁ ++ γ₂) D - 1) :: γ₁) γ₂ [kx] rfl
      simp only [List.cons_append, List.append_assoc, List.nil_append, List.length_cons] at hflB
      refine ⟨TyOK_liftN hAc X kx D Γ₁ Γ₂ γ₁ γ₂ hlen hD, ?_, ?_⟩
      · rw [hlen, hflD]
        have hB' := TyOK_liftN hAc X kx B (D :: Γ₁) Γ₂ ((flevel (γ₁ ++ γ₂) D - 1) :: γ₁) γ₂
          (by simp [hlen]) hB
        simpa only [liftCtx, List.cons_append, List.length_cons, hlen] using hB'
      · intro h1
        rw [hlen, hflD, hflB] at h1
        have hty := hBty h1
        have hsp := fCtx_take_append A (γ₁ := (flevel (γ₁ ++ γ₂) D - 1) :: γ₁) (γ₂ := γ₂)
          (Γ₁ := D :: Γ₁) (Γ₂ := Γ₂) (by simp [hlen])
        have htklen := fCtx_take_length A (γ₁ := (flevel (γ₁ ++ γ₂) D - 1) :: γ₁) (γ₂ := γ₂)
          (Γ₁ := D :: Γ₁) (Γ₂ := Γ₂) (by simp [hlen])
        simp only [List.cons_append, List.length_cons] at hsp htklen
        have hwk := bdefeq_weak_at
          (Δ₁ := (fCtx A ((flevel (γ₁ ++ γ₂) D - 1) :: (γ₁ ++ γ₂)) (D :: (Γ₁ ++ Γ₂))).take (Γ₁.length + 1))
          (Δ₂ := fCtx A γ₂ Γ₂)
          (X := if kx = 0 then El A (er A γ₂ X) else er A γ₂ X)
          (by rwa [hsp])
        rw [htklen] at hwk
        have hfc := fCtx_liftCtx hAc X kx (γ₁ := (flevel (γ₁ ++ γ₂) D - 1) :: γ₁) (γ₂ := γ₂)
          (Γ₁ := D :: Γ₁) (Γ₂ := Γ₂) (by simp [hlen])
        simp only [liftCtx, List.cons_append, List.length_cons] at hfc
        have her := er_liftN hAc 1 B ((flevel (γ₁ ++ γ₂) D - 1) :: γ₁) γ₂ [kx] rfl
        simp only [List.cons_append, List.append_assoc, List.nil_append, List.length_cons] at her
        rw [hlen, hflD]
        have hfc' : fCtx A ((flevel (γ₁ ++ γ₂) D - 1) :: (γ₁ ++ kx :: γ₂))
              (D.liftN 1 γ₁.length :: (liftCtx Γ₁ ++ X :: Γ₂)) =
            liftCtx (List.take (γ₁.length + 1) (fCtx A ((flevel (γ₁ ++ γ₂) D - 1) :: (γ₁ ++ γ₂)) (D :: (Γ₁ ++ Γ₂)))) ++
              (if kx = 0 then El A (er A γ₂ X) else er A γ₂ X) :: fCtx A γ₂ Γ₂ := by
          simpa only [hlen, List.cons_append] using hfc
        rw [hfc']
        simpa only [← her, hlen, VExpr.liftN] using hwk
  | .proj _ _ e, Γ₁, Γ₂, γ₁, γ₂, hlen, he => TyOK_liftN hAc X kx e Γ₁ Γ₂ γ₁ γ₂ hlen he

theorem TyOK_lift {A : VExpr} (hAc : A.ClosedN) {Γ : List VExpr} {γ : List Nat} {X e : VExpr} {kx : Nat}
    (h : TyOK A Γ γ e) : TyOK A (X :: Γ) (kx :: γ) e.lift :=
  TyOK_liftN hAc X kx e [] Γ [] γ rfl h

theorem TyOK_ctx_conv {A : VExpr} {X₁ X₂ : VExpr} {kx : Nat} {u : VLevel} {Γ₂ : List VExpr} {γ₂ : List Nat}
    (hXeq : flevel γ₂ X₁ = flevel γ₂ X₂)
    (hX : BDefEq natEnv (fCtx A γ₂ Γ₂)
      (if kx = 0 then El A (er A γ₂ X₁) else er A γ₂ X₁)
      (if kx = 0 then El A (er A γ₂ X₂) else er A γ₂ X₂) (.sort u)) :
    ∀ (e : VExpr) (Γ₁ : List VExpr) (γ₁ : List Nat),
      Γ₁.length = γ₁.length →
      TyOK A (Γ₁ ++ X₁ :: Γ₂) (γ₁ ++ kx :: γ₂) e →
      TyOK A (Γ₁ ++ X₂ :: Γ₂) (γ₁ ++ kx :: γ₂) e
  | .bvar _, _, _, _, _ => trivial
  | .sort _, _, _, _, _ => trivial
  | .const _ _, _, _, _, _ => trivial
  | .app f a, Γ₁, γ₁, hlen, ⟨hf, ha⟩ =>
      ⟨TyOK_ctx_conv hXeq hX f Γ₁ γ₁ hlen hf, TyOK_ctx_conv hXeq hX a Γ₁ γ₁ hlen ha⟩
  | .lam D b, Γ₁, γ₁, hlen, ⟨hD, hb⟩ =>
      ⟨TyOK_ctx_conv hXeq hX D Γ₁ γ₁ hlen hD,
        TyOK_ctx_conv hXeq hX b (D :: Γ₁) ((flevel (γ₁ ++ kx :: γ₂) D - 1) :: γ₁) (by simp [hlen]) hb⟩
  | .forallE D B, Γ₁, γ₁, hlen, ⟨hD, hB, hBty⟩ => by
      refine ⟨TyOK_ctx_conv hXeq hX D Γ₁ γ₁ hlen hD,
        TyOK_ctx_conv hXeq hX B (D :: Γ₁) ((flevel (γ₁ ++ kx :: γ₂) D - 1) :: γ₁) (by simp [hlen]) hB,
        fun h1 => ?_⟩
      have hty := hBty h1
      have hsplit : ∀ (L : List VExpr) (l : List Nat) (Y : VExpr), L.length = l.length →
          fCtx A (l ++ kx :: γ₂) (L ++ Y :: Γ₂) =
            (fCtx A (l ++ kx :: γ₂) (L ++ X₁ :: Γ₂)).take L.length ++
              (if kx = 0 then El A (er A γ₂ Y) else er A γ₂ Y) :: fCtx A γ₂ Γ₂ := by
        intro L; induction L with
        | nil => intro l Y hl; cases l with | nil => rfl | cons _ _ => cases hl
        | cons Z L ih =>
          intro l Y hl; cases l with
          | nil => cases hl
          | cons k l =>
            simp only [List.cons_append, fCtx, List.length_cons, List.take_succ_cons]
            rw [ih l Y (Nat.succ.inj hl)]
      have hL1 := hsplit (D :: Γ₁) ((flevel (γ₁ ++ kx :: γ₂) D - 1) :: γ₁) X₁ (by simp [hlen])
      have hL2 := hsplit (D :: Γ₁) ((flevel (γ₁ ++ kx :: γ₂) D - 1) :: γ₁) X₂ (by simp [hlen])
      simp only [List.cons_append] at hL1 hL2
      rw [hL1] at hty; rw [hL2]
      exact bdefeq_ctx_conv hX hty
  | .proj _ _ e, Γ₁, γ₁, hlen, he => TyOK_ctx_conv hXeq hX e Γ₁ γ₁ hlen he

private theorem TyOK_liftN_prefix {A : VExpr} (hAc : A.ClosedN) {Γ₂ : List VExpr} {γ₂ : List Nat}
    {a : VExpr} (ha : TyOK A Γ₂ γ₂ a) :
    ∀ (Γ₁ : List VExpr) (γ₁ : List Nat), Γ₁.length = γ₁.length →
      TyOK A (Γ₁ ++ Γ₂) (γ₁ ++ γ₂) (a.liftN Γ₁.length 0)
  | [], [], _ => by simpa [VExpr.liftN_zero] using ha
  | X :: Γ₁, kx :: γ₁, hlen => by
    have ih := TyOK_liftN_prefix hAc ha Γ₁ γ₁ (Nat.succ.inj hlen)
    have h1 := TyOK_lift hAc (X := X) (kx := kx) ih
    simpa only [List.cons_append, List.length_cons, VExpr.lift, VExpr.liftN_liftN, Nat.add_comm 1 Γ₁.length] using h1

theorem TyOK_instN {A : VExpr} (hAc : A.ClosedN) {D a ea : VExpr} {kd : Nat}
    {Γ₂ : List VExpr} {γ₂ : List Nat}
    (ha_ok : TyOK A Γ₂ γ₂ a)
    (hea : (kd = 0 ∧ flevel γ₂ a = 0) ∨ (kd ≠ 0 ∧ flevel γ₂ a = kd ∧ ea = er A γ₂ a))
    (hea_ty : BDefEq natEnv (fCtx A γ₂ Γ₂) ea ea (if kd = 0 then El A (er A γ₂ D) else er A γ₂ D)) :
    ∀ (e : VExpr) (Γ₁ : List VExpr) (γ₁ : List Nat),
      Γ₁.length = γ₁.length →
      TyOK A (Γ₁ ++ D :: Γ₂) (γ₁ ++ kd :: γ₂) e →
      TyOK A (instCtx a Γ₁ ++ Γ₂) (γ₁ ++ γ₂) (e.inst a Γ₁.length)
  | .bvar i, Γ₁, γ₁, hlen, _ => by
    simp only [VExpr.inst, instVar]; split
    · trivial
    · split
      · rw [← instCtx_length a Γ₁]
        exact TyOK_liftN_prefix hAc ha_ok (instCtx a Γ₁) γ₁ (by rw [instCtx_length, hlen])
      · trivial
  | .sort _, _, _, _, _ => trivial
  | .const _ _, _, _, _, _ => trivial
  | .app f b, Γ₁, γ₁, hlen, ⟨hf, hb⟩ =>
      ⟨TyOK_instN hAc ha_ok hea hea_ty f Γ₁ γ₁ hlen hf, TyOK_instN hAc ha_ok hea hea_ty b Γ₁ γ₁ hlen hb⟩
  | .lam T b, Γ₁, γ₁, hlen, ⟨hT, hb⟩ => by
      have ha_fl : flevel γ₂ a = kd := by rcases hea with ⟨rfl, h⟩ | ⟨_, h, _⟩ <;> exact h
      have hflT := flevel_instN T a γ₁ γ₂ kd ha_fl
      refine ⟨TyOK_instN hAc ha_ok hea hea_ty T Γ₁ γ₁ hlen hT, ?_⟩
      rw [hlen, hflT]
      have hb' := TyOK_instN hAc ha_ok hea hea_ty b (T :: Γ₁) ((flevel (γ₁ ++ kd :: γ₂) T - 1) :: γ₁)
        (by simp [hlen]) hb
      simpa only [instCtx, List.cons_append, List.length_cons, hlen] using hb'
  | .forallE T B, Γ₁, γ₁, hlen, ⟨hT, hB, hBty⟩ => by
      have ha_fl : flevel γ₂ a = kd := by rcases hea with ⟨rfl, h⟩ | ⟨_, h, _⟩ <;> exact h
      have hflT := flevel_instN T a γ₁ γ₂ kd ha_fl
      have hflB := flevel_instN B a ((flevel (γ₁ ++ kd :: γ₂) T - 1) :: γ₁) γ₂ kd ha_fl
      simp only [List.cons_append, List.length_cons] at hflB
      refine ⟨TyOK_instN hAc ha_ok hea hea_ty T Γ₁ γ₁ hlen hT, ?_, ?_⟩
      · rw [hlen, hflT]
        have hB' := TyOK_instN hAc ha_ok hea hea_ty B (T :: Γ₁) ((flevel (γ₁ ++ kd :: γ₂) T - 1) :: γ₁)
          (by simp [hlen]) hB
        simpa only [instCtx, List.cons_append, List.length_cons, hlen] using hB'
      · intro h1
        rw [hlen, hflT, hflB] at h1
        have hty := hBty h1
        have hsp := fCtx_take_append A (γ₁ := (flevel (γ₁ ++ kd :: γ₂) T - 1) :: γ₁) (γ₂ := kd :: γ₂)
          (Γ₁ := T :: Γ₁) (Γ₂ := D :: Γ₂) (by simp [hlen])
        have htklen := fCtx_take_length A (γ₁ := (flevel (γ₁ ++ kd :: γ₂) T - 1) :: γ₁) (γ₂ := kd :: γ₂)
          (Γ₁ := T :: Γ₁) (Γ₂ := D :: Γ₂) (by simp [hlen])
        simp only [List.cons_append, List.length_cons] at hsp htklen
        have hsp' : (fCtx A ((flevel (γ₁ ++ kd :: γ₂) T - 1) :: (γ₁ ++ kd :: γ₂)) (T :: (Γ₁ ++ D :: Γ₂))).take (Γ₁.length + 1) ++
              (if kd = 0 then El A (er A γ₂ D) else er A γ₂ D) :: fCtx A γ₂ Γ₂ =
            fCtx A ((flevel (γ₁ ++ kd :: γ₂) T - 1) :: (γ₁ ++ kd :: γ₂)) (T :: (Γ₁ ++ D :: Γ₂)) := by
          simpa only [fCtx] using hsp
        have hinst := bdefeq_inst_at hea_ty (by rw [← hsp'] at hty; exact hty)
        rw [htklen] at hinst
        have hfc := fCtx_instCtx hAc D a ea kd (Γ₂ := Γ₂) hea
          (γ₁ := (flevel (γ₁ ++ kd :: γ₂) T - 1) :: γ₁) (Γ₁ := T :: Γ₁) (by simp [hlen])
        simp only [instCtx, List.cons_append, List.length_cons] at hfc
        have her : er A ((flevel (γ₁ ++ kd :: γ₂) T - 1) :: (γ₁ ++ γ₂)) (B.inst a (Γ₁.length + 1)) =
            (er A ((flevel (γ₁ ++ kd :: γ₂) T - 1) :: (γ₁ ++ kd :: γ₂)) B).inst ea (Γ₁.length + 1) := by
          rw [hlen]
          rcases hea with ⟨rfl, ha0⟩ | ⟨_, hak, rfl⟩
          · have h1 := er_instN hAc B a ((flevel (γ₁ ++ 0 :: γ₂) T - 1) :: γ₁) γ₂ 0 ha0
            simp only [List.cons_append, List.length_cons] at h1
            rw [h1, er_eq_trueI_of_zero ha0]
            have h2 := er_instN_zero_irrel hAc ea B ((flevel (γ₁ ++ 0 :: γ₂) T - 1) :: γ₁) γ₂
            simpa only [List.cons_append, List.length_cons] using h2.symm
          · have h1 := er_instN hAc B a ((flevel (γ₁ ++ kd :: γ₂) T - 1) :: γ₁) γ₂ kd hak
            simpa only [List.cons_append, List.length_cons] using h1
        rw [hlen, hflT]
        rw [← hlen]
        simpa only [← hfc, ← her, VExpr.inst] using hinst
  | .proj _ _ e, Γ₁, γ₁, hlen, he => TyOK_instN hAc ha_ok hea hea_ty e Γ₁ γ₁ hlen he

theorem TyOK_inst {A : VExpr} (hAc : A.ClosedN) {D a ea B : VExpr} {kd : Nat}
    {Γ : List VExpr} {γ : List Nat}
    (ha_ok : TyOK A Γ γ a)
    (hea : (kd = 0 ∧ flevel γ a = 0) ∨ (kd ≠ 0 ∧ flevel γ a = kd ∧ ea = er A γ a))
    (hea_ty : BDefEq natEnv (fCtx A γ Γ) ea ea (if kd = 0 then El A (er A γ D) else er A γ D))
    (hB : TyOK A (D :: Γ) (kd :: γ) B) :
    TyOK A Γ γ (B.inst a) :=
  TyOK_instN hAc ha_ok hea hea_ty B [] [] rfl hB

private theorem TyOK_dneS {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    (Γ : List VExpr) (γ : List Nat) : TyOK A Γ γ dneS := by
  have hbot_ty : ∀ Δ', BDefEq natEnv Δ' (er A [] falseS) (er A [] falseS) (.sort .zero) := fun Δ' => by
    rw [er_falseS]
    exact bdefeq_pi_prop (.sortDF trivial trivial rfl rfl) trivial (by decide) (El_ty hA (.bvar .zero))
  have hbot_eq : ∀ γ', er A γ' falseS = er A [] falseS := fun γ' => by rw [er_falseS, er_falseS]
  unfold dneS imp neg
  simp only [TyOK, flevel, VExpr.lift, VExpr.liftN, liftVar, VLevel.eval, List.getD, fCtx]
  refine ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, trivial, fun _ => ?_⟩, fun _ => ?_⟩,
      ⟨trivial, trivial, fun _ => ?_⟩, fun _ => ?_⟩, trivial, fun _ => ?_⟩, fun _ => ?_⟩
  · exact .bvar .zero
  · rw [show falseS.lift = falseS from rfl, hbot_eq _]; exact hbot_ty _
  · exact .bvar .zero
  · rw [show falseS.lift = falseS from rfl, hbot_eq _]; exact hbot_ty _
  · simp [er, List.getD]; exact .bvar (.succ .zero)
  · have heq : er A (1 :: γ)
        (.forallE (.forallE (.forallE (.bvar 0) falseS) falseS) (.bvar 1)) =
        .forallE (El A (.forallE (El A (.forallE (El A (.bvar 0)) (El A (er A [] falseS))))
          (El A (er A [] falseS)))) (El A (.bvar 1)) := by
      rw [er_falseS]
      simp [er, flevel, falseS, VLevel.eval, List.getD]
    change BDefEq natEnv (.sort .zero :: fCtx A γ Γ)
      (er A (1 :: γ) (.forallE (.forallE (.forallE (.bvar 0) falseS) falseS) (.bvar 1)))
      (er A (1 :: γ) (.forallE (.forallE (.forallE (.bvar 0) falseS) falseS) (.bvar 1))) (.sort .zero)
    rw [heq]
    have hp0 : BDefEq natEnv (.sort .zero :: fCtx A γ Γ) (.bvar 0) (.bvar 0) (.sort .zero) := .bvar .zero
    have hP1 := bdefeq_pi_prop (El_ty hA hp0) trivial (by decide) (El_ty hA (hbot_ty _))
    have hP2 := bdefeq_pi_prop (El_ty hA hP1) trivial (by decide) (El_ty hA (hbot_ty _))
    exact bdefeq_pi_prop (El_ty hA hP2) trivial (by decide) (El_ty hA (.bvar (.succ .zero)))

private theorem TyOK_rec_parts {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {l : VLevel} (hl : l.WF 0) (hl0 : l.eval [] = 0) (Γ : List VExpr) (γ : List Nat) :
    let M := VExpr.forallE nat (.sort l)
    let Z := VExpr.app (.bvar 0) zero
    let S := VExpr.forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app succ (.bvar 1))))
    TyOK A Γ γ M ∧
    TyOK A (M :: Γ) (1 :: γ) Z ∧
    TyOK A (Z :: M :: Γ) (0 :: 1 :: γ) S ∧
    BDefEq natEnv (fCtx A (0 :: 1 :: γ) (Z :: M :: Γ))
      (er A (0 :: 1 :: γ) S) (er A (0 :: 1 :: γ) S) (.sort .zero) := by
  intro M Z S
  have hM_er : er A γ M = .forallE nat (.sort l) := by
    simp [M, er, flevel, nat, hl0]
  have hZ_er : er A (1 :: γ) Z = .app (.bvar 0) zero := by
    simp [Z, er, flevel, zero, List.getD]
  have hS_er : er A (0 :: 1 :: γ) S =
      .forallE nat (El A (.forallE (El A (.app (.bvar 2) (.bvar 0)))
        (El A (.app (.bvar 3) (.app succ (.bvar 1)))))) := by
    simp [S, er, flevel, nat, succ, List.getD]
  have hM2_ty : ∀ Δ', BDefEq natEnv (nat :: El A (.app (.bvar 0) zero) :: .forallE nat (.sort l) :: Δ')
      (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort .zero) := fun Δ' =>
    bdefeq_sort_zero_of hl hl0 (.appDF (by
      have h := BDefEq.bvar (env := natEnv)
        (Γ := nat :: El A (.app (.bvar 0) zero) :: .forallE nat (.sort l) :: Δ') (.succ (.succ .zero))
      simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h)
      (by
        have hb := BDefEq.bvar (env := natEnv)
          (Γ := nat :: El A (.app (.bvar 0) zero) :: .forallE nat (.sort l) :: Δ') .zero
        simpa [VExpr.lift, nat_liftN] using hb))
  have hMsn_ty : ∀ Δ', BDefEq natEnv
      (El A (.app (.bvar 2) (.bvar 0)) :: nat :: El A (.app (.bvar 0) zero) :: .forallE nat (.sort l) :: Δ')
      (.app (.bvar 3) (.app succ (.bvar 1))) (.app (.bvar 3) (.app succ (.bvar 1))) (.sort .zero) := fun Δ' =>
    bdefeq_sort_zero_of hl hl0 (.appDF (by
      have h := BDefEq.bvar (env := natEnv)
        (Γ := El A (.app (.bvar 2) (.bvar 0)) :: nat :: El A (.app (.bvar 0) zero) :: .forallE nat (.sort l) :: Δ')
        (.succ (.succ (.succ .zero)))
      simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h)
      (.appDF hasNat_natEnv.bsuccT
        (by
          have hb := BDefEq.bvar (env := natEnv)
            (Γ := El A (.app (.bvar 2) (.bvar 0)) :: nat :: El A (.app (.bvar 0) zero) :: .forallE nat (.sort l) :: Δ')
            (.succ .zero)
          simpa [VExpr.lift, nat_liftN] using hb)))
  have hinner_ty : ∀ Δ', BDefEq natEnv
      (nat :: El A (.app (.bvar 0) zero) :: .forallE nat (.sort l) :: Δ')
      (.forallE (El A (.app (.bvar 2) (.bvar 0))) (El A (.app (.bvar 3) (.app succ (.bvar 1)))))
      (.forallE (El A (.app (.bvar 2) (.bvar 0))) (El A (.app (.bvar 3) (.app succ (.bvar 1))))) (.sort .zero) := fun Δ' =>
    bdefeq_pi_prop (El_ty hA (hM2_ty Δ')) trivial (by decide) (El_ty hA (hMsn_ty Δ'))
  refine ⟨⟨trivial, trivial, fun h => by simp [flevel, hl0] at h⟩,
    ⟨trivial, trivial⟩, ?_, ?_⟩
  · refine ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, trivial⟩⟩, fun _ => ?_⟩, fun _ => ?_⟩
    · simpa [fCtx, hM_er, hZ_er, flevel, nat, succ, er, List.getD] using hMsn_ty (fCtx A γ Γ)
    · simpa [fCtx, hM_er, hZ_er, flevel, nat, succ, er, List.getD] using hinner_ty (fCtx A γ Γ)
  · rw [hS_er]
    simp only [fCtx, hM_er, hZ_er, ite_true]
    exact bdefeq_pi_prop hasNat_natEnv.bnatT trivial (by decide) (El_ty hA (hinner_ty _))

private theorem TyOK_recTy {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {l : VLevel} (hl : l.WF 0) (hle : l.eval [] ≤ 1) (Γ : List VExpr) (γ : List Nat) :
    TyOK A Γ γ (recTy.instL [l]) := by
  rcases (by omega : l.eval [] = 0 ∨ l.eval [] = 1) with hl0 | hl1
  · obtain ⟨hM, hZ, hS, hSty⟩ := TyOK_rec_parts hA hl hl0 Γ γ
    let sE := VExpr.forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app succ (.bvar 1))))
    have hM_er : er A γ (.forallE nat (.sort l)) = .forallE nat (.sort l) := by
      simp [er, flevel, nat, hl0]
    have hZ_er : er A (1 :: γ) (.app (.bvar 0) zero) = .app (.bvar 0) zero := by
      simp [er, flevel, zero, List.getD]
    have hM0_1 : BDefEq natEnv (.forallE nat (.sort l) :: fCtx A γ Γ)
        (.app (.bvar 0) zero) (.app (.bvar 0) zero) (.sort .zero) :=
      bdefeq_sort_zero_of hl hl0 (.appDF (by
        have h := BDefEq.bvar (env := natEnv) (Γ := .forallE nat (.sort l) :: fCtx A γ Γ) .zero
        simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h) hasNat_natEnv.bzeroT)
    have hMn3 : BDefEq natEnv
        (nat :: fCtx A (0 :: 0 :: 1 :: γ) (sE :: .app (.bvar 0) zero :: .forallE nat (.sort l) :: Γ))
        (.app (.bvar 3) (.bvar 0)) (.app (.bvar 3) (.bvar 0)) (.sort .zero) :=
      bdefeq_sort_zero_of hl hl0 (.appDF (by
        have h := BDefEq.bvar (env := natEnv)
          (Γ := nat :: El A (er A (0 :: 1 :: γ) sE) :: El A (.app (.bvar 0) zero) :: .forallE nat (.sort l) :: fCtx A γ Γ)
          (.succ (.succ (.succ .zero)))
        simpa [fCtx, hM_er, hZ_er, VExpr.lift, VExpr.liftN, nat_liftN] using h)
        (by
          have hb := BDefEq.bvar (env := natEnv)
            (Γ := nat :: fCtx A (0 :: 0 :: 1 :: γ) (sE :: .app (.bvar 0) zero :: .forallE nat (.sort l) :: Γ)) .zero
          simpa [fCtx, hM_er, hZ_er, VExpr.lift, nat_liftN] using hb))
    have hGoal3 := bdefeq_pi_prop hasNat_natEnv.bnatT trivial (by decide) (El_ty hA hMn3)
    have hL2 := bdefeq_pi_prop (El_ty hA hSty) trivial (by decide) (El_ty hA hGoal3)
    have hL1 := bdefeq_pi_prop (El_ty hA hM0_1) trivial (by decide) (El_ty hA hL2)
    have hrec_inst : recTy.instL [l] =
        .forallE (.forallE nat (.sort l))
          (.forallE (.app (.bvar 0) zero)
            (.forallE sE (.forallE nat (.app (.bvar 3) (.bvar 0))))) := by
      simp [recTy, motiveTy, zeroTy, succTy, VExpr.instL, VLevel.inst, sE, nat, zero, succ]
    rw [hrec_inst]
    have hflM : flevel γ (.forallE nat (.sort l)) - 1 = 1 := by simp [flevel, hl0]
    have hflZ : flevel (1 :: γ) (.app (.bvar 0) zero) - 1 = 0 := by simp [flevel, List.getD]
    have hflS : flevel (0 :: 1 :: γ) sE - 1 = 0 := by simp [sE, flevel, nat, List.getD]
    have hflN : flevel (0 :: 0 :: 1 :: γ) nat - 1 = 1 := by simp [flevel, nat]
    refine ⟨hM, ?_, ?_⟩
    · rw [hflM]; refine ⟨hZ, ?_, ?_⟩
      · rw [hflZ]; refine ⟨hS, ?_, ?_⟩
        · rw [hflS]; refine ⟨trivial, ?_, ?_⟩
          · rw [hflN]; exact ⟨trivial, trivial⟩
          · intro _; rw [hflN]; simpa [er, flevel, nat, List.getD, fCtx] using hMn3
        · intro _; rw [hflS]; simpa [er, flevel, nat, List.getD] using hGoal3
      · intro _; simpa [er, flevel, sE, nat, succ, List.getD] using hL2
    · intro _; rw [hflM]; simpa [er, flevel, sE, nat, zero, succ, List.getD, fCtx, hM_er] using hL1
  · simp [recTy, motiveTy, zeroTy, succTy, VExpr.instL, VLevel.inst, List.getD,
      TyOK, flevel, nat, zero, succ, hl1]

private theorem TyOK_iotaZero {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {l : VLevel} (hl : l.WF 0) (hle : l.eval [] ≤ 1) (Γ : List VExpr) (γ : List Nat) :
    TyOK A Γ γ (iotaZero.lhs.instL [l]) ∧
    TyOK A Γ γ (iotaZero.rhs.instL [l]) ∧
    TyOK A Γ γ (iotaZero.type.instL [l]) := by
  rcases (by omega : l.eval [] = 0 ∨ l.eval [] = 1) with hl0 | hl1
  · obtain ⟨hM, hZ, hS, hSty⟩ := TyOK_rec_parts hA hl hl0 Γ γ
    let sE := VExpr.forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app succ (.bvar 1))))
    have hM_er : er A γ (.forallE nat (.sort l)) = .forallE nat (.sort l) := by
      simp [er, flevel, nat, hl0]
    have hZ_er : er A (1 :: γ) (.app (.bvar 0) zero) = .app (.bvar 0) zero := by
      simp [er, flevel, zero, List.getD]
    have hM0_1 : BDefEq natEnv (.forallE nat (.sort l) :: fCtx A γ Γ)
        (.app (.bvar 0) zero) (.app (.bvar 0) zero) (.sort .zero) :=
      bdefeq_sort_zero_of hl hl0 (.appDF (by
        have h := BDefEq.bvar (env := natEnv) (Γ := .forallE nat (.sort l) :: fCtx A γ Γ) .zero
        simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h) hasNat_natEnv.bzeroT)
    have hM0_3 : BDefEq natEnv
        (fCtx A (0 :: 0 :: 1 :: γ) (sE :: .app (.bvar 0) zero :: .forallE nat (.sort l) :: Γ))
        (.app (.bvar 2) zero) (.app (.bvar 2) zero) (.sort .zero) :=
      bdefeq_sort_zero_of hl hl0 (.appDF (by
        have h := BDefEq.bvar (env := natEnv)
          (Γ := El A (er A (0 :: 1 :: γ) sE) :: El A (.app (.bvar 0) zero) :: .forallE nat (.sort l) :: fCtx A γ Γ)
          (.succ (.succ .zero))
        simpa [fCtx, hM_er, hZ_er, VExpr.lift, VExpr.liftN, nat_liftN] using h) hasNat_natEnv.bzeroT)
    have hL2 := bdefeq_pi_prop (El_ty hA hSty) trivial (by decide) (El_ty hA hM0_3)
    have hL1 := bdefeq_pi_prop (El_ty hA hM0_1) trivial (by decide) (El_ty hA hL2)
    have hflM : flevel γ (.forallE nat (.sort l)) - 1 = 1 := by simp [flevel, hl0]
    have hflZ : flevel (1 :: γ) (.app (.bvar 0) zero) - 1 = 0 := by simp [flevel, List.getD]
    have hflS : flevel (0 :: 1 :: γ) sE - 1 = 0 := by simp [sE, flevel, nat, List.getD]
    refine ⟨?_, ?_, ?_⟩
    · have hlhs : iotaZero.lhs.instL [l] =
          .lam (.forallE nat (.sort l)) (.lam (.app (.bvar 0) zero) (.lam sE
            (.app (.app (.app (.app (.const ``Nat.rec [l]) (.bvar 2)) (.bvar 1)) (.bvar 0)) zero))) := by
        simp [iotaZero, VExpr.lams, VExpr.appN, recC, motiveTy, zeroTy, succTy, VExpr.instL,
          VLevel.inst, sE, nat, zero, succ]
      rw [hlhs]
      refine ⟨hM, ?_⟩; rw [hflM]; refine ⟨hZ, ?_⟩; rw [hflZ]; exact ⟨hS, ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩
    · have hrhs : iotaZero.rhs.instL [l] =
          .lam (.forallE nat (.sort l)) (.lam (.app (.bvar 0) zero) (.lam sE (.bvar 1))) := by
        simp [iotaZero, VExpr.lams, motiveTy, zeroTy, succTy, VExpr.instL, VLevel.inst, sE, nat, zero, succ]
      rw [hrhs]
      refine ⟨hM, ?_⟩; rw [hflM]; refine ⟨hZ, ?_⟩; rw [hflZ]; exact ⟨hS, trivial⟩
    · have hty : iotaZero.type.instL [l] =
          .forallE (.forallE nat (.sort l)) (.forallE (.app (.bvar 0) zero) (.forallE sE (.app (.bvar 2) zero))) := by
        simp [iotaZero, VExpr.foralls, motiveTy, zeroTy, succTy, VExpr.instL, VLevel.inst, sE, nat, zero, succ]
      rw [hty]
      refine ⟨hM, ?_, ?_⟩
      · rw [hflM]; refine ⟨hZ, ?_, ?_⟩
        · rw [hflZ]; refine ⟨hS, ?_, ?_⟩
          · rw [hflS]; exact ⟨trivial, trivial⟩
          · intro _; rw [hflS]; simpa [er, flevel, zero, List.getD] using hM0_3
        · intro _; simpa [er, flevel, sE, nat, zero, succ, List.getD] using hL2
      · intro _; rw [hflM]; simpa [er, flevel, sE, nat, zero, succ, List.getD, fCtx, hM_er] using hL1
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp [iotaZero, VExpr.lams, VExpr.foralls, VExpr.appN, recC, motiveTy, zeroTy, succTy,
        VExpr.instL, VLevel.inst, List.getD, TyOK, flevel, nat, zero, succ, hl1]

private theorem TyOK_iotaSucc {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {l : VLevel} (hl : l.WF 0) (hle : l.eval [] ≤ 1) (Γ : List VExpr) (γ : List Nat) :
    TyOK A Γ γ (iotaSucc.lhs.instL [l]) ∧
    TyOK A Γ γ (iotaSucc.rhs.instL [l]) ∧
    TyOK A Γ γ (iotaSucc.type.instL [l]) := by
  rcases (by omega : l.eval [] = 0 ∨ l.eval [] = 1) with hl0 | hl1
  · obtain ⟨hM, hZ, hS, hSty⟩ := TyOK_rec_parts hA hl hl0 Γ γ
    let sE := VExpr.forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app succ (.bvar 1))))
    have hM_er : er A γ (.forallE nat (.sort l)) = .forallE nat (.sort l) := by
      simp [er, flevel, nat, hl0]
    have hZ_er : er A (1 :: γ) (.app (.bvar 0) zero) = .app (.bvar 0) zero := by
      simp [er, flevel, zero, List.getD]
    have hM0_1 : BDefEq natEnv (.forallE nat (.sort l) :: fCtx A γ Γ)
        (.app (.bvar 0) zero) (.app (.bvar 0) zero) (.sort .zero) :=
      bdefeq_sort_zero_of hl hl0 (.appDF (by
        have h := BDefEq.bvar (env := natEnv) (Γ := .forallE nat (.sort l) :: fCtx A γ Γ) .zero
        simpa [VExpr.lift, VExpr.liftN, nat_liftN] using h) hasNat_natEnv.bzeroT)
    have hMsn3 : BDefEq natEnv
        (nat :: fCtx A (0 :: 0 :: 1 :: γ) (sE :: .app (.bvar 0) zero :: .forallE nat (.sort l) :: Γ))
        (.app (.bvar 3) (.app succ (.bvar 0))) (.app (.bvar 3) (.app succ (.bvar 0))) (.sort .zero) :=
      bdefeq_sort_zero_of hl hl0 (.appDF (by
        have h := BDefEq.bvar (env := natEnv)
          (Γ := nat :: El A (er A (0 :: 1 :: γ) sE) :: El A (.app (.bvar 0) zero) :: .forallE nat (.sort l) :: fCtx A γ Γ)
          (.succ (.succ (.succ .zero)))
        simpa [fCtx, hM_er, hZ_er, VExpr.lift, VExpr.liftN, nat_liftN] using h)
        (.appDF hasNat_natEnv.bsuccT
          (by
            have hb := BDefEq.bvar (env := natEnv)
              (Γ := nat :: fCtx A (0 :: 0 :: 1 :: γ) (sE :: .app (.bvar 0) zero :: .forallE nat (.sort l) :: Γ)) .zero
            simpa [fCtx, hM_er, hZ_er, VExpr.lift, nat_liftN] using hb)))
    have hGoal3 := bdefeq_pi_prop hasNat_natEnv.bnatT trivial (by decide) (El_ty hA hMsn3)
    have hL2 := bdefeq_pi_prop (El_ty hA hSty) trivial (by decide) (El_ty hA hGoal3)
    have hL1 := bdefeq_pi_prop (El_ty hA hM0_1) trivial (by decide) (El_ty hA hL2)
    have hflM : flevel γ (.forallE nat (.sort l)) - 1 = 1 := by simp [flevel, hl0]
    have hflZ : flevel (1 :: γ) (.app (.bvar 0) zero) - 1 = 0 := by simp [flevel, List.getD]
    have hflS : flevel (0 :: 1 :: γ) sE - 1 = 0 := by simp [sE, flevel, nat, List.getD]
    have hflN : flevel (0 :: 0 :: 1 :: γ) nat - 1 = 1 := by simp [flevel, nat]
    refine ⟨?_, ?_, ?_⟩
    · have hlhs : iotaSucc.lhs.instL [l] =
          .lam (.forallE nat (.sort l)) (.lam (.app (.bvar 0) zero) (.lam sE (.lam nat
            (.app (.app (.app (.app (.const ``Nat.rec [l]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.app succ (.bvar 0)))))) := by
        simp [iotaSucc, VExpr.lams, VExpr.appN, recC, motiveTy, zeroTy, succTy, VExpr.instL,
          VLevel.inst, sE, nat, zero, succ]
      rw [hlhs]
      refine ⟨hM, ?_⟩; rw [hflM]; refine ⟨hZ, ?_⟩; rw [hflZ]; refine ⟨hS, ?_⟩; rw [hflS]
      exact ⟨trivial, ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial, trivial⟩⟩
    · have hrhs : iotaSucc.rhs.instL [l] =
          .lam (.forallE nat (.sort l)) (.lam (.app (.bvar 0) zero) (.lam sE (.lam nat
            (.app (.app (.bvar 1) (.bvar 0))
              (.app (.app (.app (.app (.const ``Nat.rec [l]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)))))) := by
        simp [iotaSucc, VExpr.lams, VExpr.appN, recC, motiveTy, zeroTy, succTy, VExpr.instL,
          VLevel.inst, sE, nat, zero, succ]
      rw [hrhs]
      refine ⟨hM, ?_⟩; rw [hflM]; refine ⟨hZ, ?_⟩; rw [hflZ]; refine ⟨hS, ?_⟩; rw [hflS]
      exact ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩
    · have hty : iotaSucc.type.instL [l] =
          .forallE (.forallE nat (.sort l)) (.forallE (.app (.bvar 0) zero)
            (.forallE sE (.forallE nat (.app (.bvar 3) (.app succ (.bvar 0)))))) := by
        simp [iotaSucc, VExpr.foralls, motiveTy, zeroTy, succTy, VExpr.instL, VLevel.inst, sE, nat, zero, succ]
      rw [hty]
      refine ⟨hM, ?_, ?_⟩
      · rw [hflM]; refine ⟨hZ, ?_, ?_⟩
        · rw [hflZ]; refine ⟨hS, ?_, ?_⟩
          · rw [hflS]; refine ⟨trivial, ?_, ?_⟩
            · rw [hflN]; exact ⟨trivial, trivial, trivial⟩
            · intro _; rw [hflN]; simpa [er, flevel, nat, succ, List.getD, fCtx] using hMsn3
          · intro _; rw [hflS]; simpa [er, flevel, nat, succ, List.getD] using hGoal3
        · intro _; simpa [er, flevel, sE, nat, succ, List.getD] using hL2
      · intro _; rw [hflM]; simpa [er, flevel, sE, nat, zero, succ, List.getD, fCtx, hM_er] using hL1
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp [iotaSucc, VExpr.lams, VExpr.foralls, VExpr.appN, recC, motiveTy, zeroTy, succTy,
        VExpr.instL, VLevel.inst, List.getD, TyOK, flevel, nat, zero, succ, hl1]

/-- Context well-formedness for Theorem B (`friedman_main`). -/
def FCtxWF (A : VExpr) (Γ : List VExpr) (γ : List Nat) : Prop :=
  FLevelOK Γ γ ∧
  ∀ i T, Lookup Γ i T →
    SortsOK T ∧ TyOK A Γ γ T ∧
    (γ.getD i 0 = 0 → BDefEq natEnv (fCtx A γ Γ) (er A γ T) (er A γ T) (.sort .zero))

theorem FCtxWF.nil (A : VExpr) : FCtxWF A [] [] :=
  ⟨FLevelOK.nil, fun _ _ h => nomatch h⟩

theorem FCtxWF.sorts {A : VExpr} {Γ : List VExpr} {γ : List Nat} (h : FCtxWF A Γ γ) :
    ∀ i T, Lookup Γ i T → SortsOK T := fun i T hl => (h.2 i T hl).1

theorem FCtxWF.cons_prop {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {Γ : List VExpr} {γ : List Nat} {D : VExpr}
    (h : FCtxWF A Γ γ) (hD1 : flevel γ D = 1) (hDs : SortsOK D) (hDok : TyOK A Γ γ D)
    (hDty : BDefEq natEnv (fCtx A γ Γ) (er A γ D) (er A γ D) (.sort .zero)) :
    FCtxWF A (D :: Γ) (0 :: γ) := by
  have hAc : A.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  refine ⟨by simpa [hD1] using h.1.cons (by omega : 1 ≤ flevel γ D), fun i T hl => ?_⟩
  cases hl with
  | zero =>
    simp only [fCtx, List.getD_cons_zero, ite_true, er_lift hAc]
    exact ⟨SortsOK_liftN _ 1 0 hDs, TyOK_lift hAc hDok, fun _ => hDty.weak natEnv_ordered⟩
  | succ hl =>
    simp only [fCtx, List.getD_cons_succ, ite_true, er_lift hAc]
    obtain ⟨hs, hok, h0⟩ := h.2 _ _ hl
    exact ⟨SortsOK_liftN _ 1 0 hs, TyOK_lift hAc hok, fun hz => (h0 hz).weak natEnv_ordered⟩

theorem FCtxWF.cons_type {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {Γ : List VExpr} {γ : List Nat} {D : VExpr}
    (h : FCtxWF A Γ γ) (hD2 : 2 ≤ flevel γ D) (hDs : SortsOK D) (hDok : TyOK A Γ γ D) :
    FCtxWF A (D :: Γ) ((flevel γ D - 1) :: γ) := by
  have hAc : A.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have hk_ne : ¬(flevel γ D - 1 = 0) := by omega
  refine ⟨h.1.cons (by omega), fun i T hl => ?_⟩
  cases hl with
  | zero =>
    simp only [fCtx, List.getD_cons_zero, ite_eq_right hk_ne, er_lift hAc]
    exact ⟨SortsOK_liftN _ 1 0 hDs, TyOK_lift hAc hDok, fun hz => absurd hz hk_ne⟩
  | succ hl =>
    simp only [fCtx, List.getD_cons_succ, ite_eq_right hk_ne, er_lift hAc]
    obtain ⟨hs, hok, h0⟩ := h.2 _ _ hl
    exact ⟨SortsOK_liftN _ 1 0 hs, TyOK_lift hAc hok, fun hz => (h0 hz).weak natEnv_ordered⟩

/-- **Theorem B (`friedman_main`)**: every judgment `BDefEq clEnv Γ e₁ e₂ T` satisfies `TyOK`,
and whenever `flevel γ e₁ = 0` (`T : Prop`), produces both a constructive `natEnv` proof of
`El A (er A γ T)` and `er A γ T : Prop` in `fCtx A γ Γ`. Purely syntactic (`ZFSet`-free). -/
theorem friedman_main {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {Γ : List VExpr} {e₁ e₂ T : VExpr} (H : BDefEq clEnv Γ e₁ e₂ T) :
    ∀ {γ : List Nat}, FCtxWF A Γ γ →
      TyOK A Γ γ e₁ ∧ TyOK A Γ γ e₂ ∧ TyOK A Γ γ T ∧
      (flevel γ e₁ = 0 →
        Thm (bounded natEnv) (fCtx A γ Γ) (El A (er A γ T)) ∧
        BDefEq natEnv (fCtx A γ Γ) (er A γ T) (er A γ T) (.sort .zero)) := by
  have hAc : A.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  induction H with
  | @bvar _ i _ h =>
    intro γ hγ
    refine ⟨trivial, trivial, (hγ.2 _ _ h).2.1, fun h0 => ?_⟩
    simp only [flevel] at h0
    have hlk := lookup_fCtx hAc hγ.1.1 h
    rw [ite_eq_left h0] at hlk
    exact ⟨Thm.hyp (env := bounded natEnv) hlk, (hγ.2 _ _ h).2.2 h0⟩
  | symm H ih =>
    intro γ hγ
    obtain ⟨h1, h2, hT, hprf⟩ := ih hγ
    have ⟨heq, _⟩ := bdefeq_flevel H hγ.1
    exact ⟨h2, h1, hT, fun h0 => hprf (heq.trans h0)⟩
  | trans _ _ ih₁ ih₂ =>
    intro γ hγ
    obtain ⟨h1, _, hT, hprf⟩ := ih₁ hγ
    obtain ⟨_, h3, _, _⟩ := ih₂ hγ
    exact ⟨h1, h3, hT, hprf⟩
  | sortDF _ _ _ _ =>
    intro γ _
    exact ⟨trivial, trivial, trivial, fun h0 => by simp [flevel] at h0⟩
  | @constDF c ci ls ls' Γ hc w _ hlen _ hle =>
    intro γ _
    rcases clEnv_const hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hdne_inst : dneS.instL ls = dneS := by
        simp [dneS, imp, neg, falseS, VExpr.instL, VLevel.inst]
      rw [hdne_inst]
      refine ⟨trivial, trivial, TyOK_dneS hA Γ γ, fun _ => ?_⟩
      have hdne_er : er A γ dneS = er A [] dneS := by
        simp [dneS, imp, neg, falseS, er, flevel, VExpr.lift, VExpr.liftN, liftVar, VLevel.eval, List.getD]
      rw [hdne_er]
      refine ⟨dne_friedman hA, ?_⟩
      have h1 := er_sound hA (dneTy (env := bounded clEnv)) FLevelOK.nil (by
        simp [flevel, dneS, imp, neg, falseS, VExpr.lift, VExpr.liftN, liftVar, VLevel.eval, List.getD])
      simpa only [erCtx, er, List.nil_append] using bdefeq_append (Δ := fCtx A γ Γ) h1
    · obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := match ls, hlen with | [l], _ => ⟨l, rfl⟩
      have hlw : l.WF 0 := w l (by simp)
      have hl1 : l.eval [] ≤ 1 := hle l (by simp)
      refine ⟨trivial, trivial, TyOK_recTy hA hlw hl1 Γ γ, fun h0 => ?_⟩
      have hl0 : l.eval [] = 0 := by simpa [flevel, List.headD_cons] using h0
      have hrec_er : er A γ (recTy.instL [l]) = er A [] (recTy.instL [l]) := by
        simp [recTy, motiveTy, zeroTy, succTy, nat, zero, succ, er, flevel, VExpr.instL, VLevel.inst,
          List.getD, hl0]
      rw [hrec_er]
      exact ⟨rec0_friedman hA hlw hl0, er_recTy0_ty hA hlw hl0⟩
    · refine ⟨trivial, trivial, ?_, fun h0 => by simp [flevel] at h0⟩
      simp [VExpr.instL, nat, TyOK, flevel]
    · refine ⟨trivial, trivial, ?_, fun h0 => by simp [flevel] at h0⟩
      simp [VExpr.instL, nat, TyOK]
    · refine ⟨trivial, trivial, ?_, fun h0 => by simp [flevel] at h0⟩
      simp [VExpr.instL, TyOK]
  | @appDF Γ f f' D B a a' H₁ H₂ ih₁ ih₂ =>
    intro γ hγ
    obtain ⟨hf_ok, hf'_ok, ⟨hD_ok, hB_ok, hB_ty⟩, hf_p⟩ := ih₁ hγ
    obtain ⟨ha_ok, ha'_ok, _, ha_p⟩ := ih₂ hγ
    have ⟨_, hft⟩ := bdefeq_flevel H₁ hγ.1
    have ⟨_, hat⟩ := bdefeq_flevel H₂ hγ.1
    simp only [flevel] at hft
    have hD1 : 1 ≤ flevel γ D := by omega
    have hfa : flevel γ a = flevel γ D - 1 := by omega
    have hea_ex : ∃ ea : VExpr,
        ((flevel γ D - 1 = 0 ∧ flevel γ a = 0) ∨
          (flevel γ D - 1 ≠ 0 ∧ flevel γ a = flevel γ D - 1 ∧ ea = er A γ a)) ∧
        BDefEq natEnv (fCtx A γ Γ) ea ea
          (if flevel γ D - 1 = 0 then El A (er A γ D) else er A γ D) := by
      by_cases hD_le : flevel γ D ≤ 1
      · have hk0 : flevel γ D - 1 = 0 := by omega
        have ha0 : flevel γ a = 0 := by omega
        obtain ⟨⟨ea, hea⟩, _⟩ := ha_p ha0
        have hea' : BDefEq natEnv (fCtx A γ Γ) ea ea (El A (er A γ D)) := hea
        exact ⟨ea, Or.inl ⟨hk0, ha0⟩, by simpa only [hk0, ite_true] using hea'⟩
      · have hk_ne : ¬(flevel γ D - 1 = 0) := by omega
        have ha1 : 1 ≤ flevel γ a := by omega
        have hea := bdefeq_erCtx_to_fCtx hAc hγ.1.1 (er_sound hA H₂ hγ.1 ha1)
        exact ⟨er A γ a, Or.inr ⟨hk_ne, hfa, rfl⟩,
          by simpa only [ite_eq_right hk_ne] using bdefeq_refl_left hea⟩
    obtain ⟨ea, hea_spec, hea_ty⟩ := hea_ex
    have hBa_ok : TyOK A Γ γ (B.inst a) := TyOK_inst hAc ha_ok hea_spec hea_ty hB_ok
    refine ⟨⟨hf_ok, ha_ok⟩, ⟨hf'_ok, ha'_ok⟩, hBa_ok, fun h0 => ?_⟩
    simp only [flevel] at h0
    have hB1 : flevel ((flevel γ D - 1) :: γ) B = 1 := by omega
    obtain ⟨hf_prf, hf_ty⟩ := hf_p h0
    have hB_prop : BDefEq natEnv (fCtx A ((flevel γ D - 1) :: γ) (D :: Γ))
        (er A ((flevel γ D - 1) :: γ) B) (er A ((flevel γ D - 1) :: γ) B) (.sort .zero) := hB_ty hB1
    have hBa_prop : BDefEq natEnv (fCtx A γ Γ)
        (er A γ (B.inst a)) (er A γ (B.inst a)) (.sort .zero) := by
      have hsub := bdefeq_inst_at (Δ₁ := []) (Δ₂ := fCtx A γ Γ) hea_ty hB_prop
      simp only [instCtx, List.nil_append, List.length_nil] at hsub
      have her_eq : er A γ (B.inst a) = (er A ((flevel γ D - 1) :: γ) B).inst ea := by
        rcases hea_spec with ⟨hk0, ha0⟩ | ⟨_, hak, rfl⟩
        · rw [er_inst hAc B a γ, ha0, hk0, er_eq_trueI_of_zero ha0]
          exact (er_instN_zero_irrel hAc ea B [] γ).symm
        · rw [er_inst hAc B a γ, hak]
      rwa [← her_eq] at hsub
    have hfor : er A γ (.forallE D B) =
        .forallE (if flevel γ D - 1 = 0 then El A (er A γ D) else er A γ D)
          (El A (er A ((flevel γ D - 1) :: γ) B)) := by
      simp only [er, ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) B = 0), ite_eq_left hB1]
      by_cases hD_le : flevel γ D ≤ 1
      · have hk0 : flevel γ D - 1 = 0 := by omega
        simp only [ite_eq_left hD_le, hk0, ite_true]
      · have hk_ne : ¬(flevel γ D - 1 = 0) := by omega
        simp only [ite_eq_right hD_le, ite_eq_right hk_ne]
    rw [hfor] at hf_prf hf_ty
    have her_eq : (er A ((flevel γ D - 1) :: γ) B).inst ea = er A γ (B.inst a) := by
      rcases hea_spec with ⟨hk0, ha0⟩ | ⟨_, hak, rfl⟩
      · rw [er_inst hAc B a γ, ha0, hk0, er_eq_trueI_of_zero ha0]
        exact er_instN_zero_irrel hAc ea B [] γ
      · rw [er_inst hAc B a γ, hak]
    have hres := El_app hA hf_ty hea_ty (her_eq ▸ hBa_prop) hf_prf
    exact ⟨her_eq ▸ hres, hBa_prop⟩
  | @lamDF Γ D D' u b b' B H₁ H₂ ih₁ ih₂ =>
    intro γ hγ
    obtain ⟨hD_ok, hD'_ok, _, _⟩ := ih₁ hγ
    have ⟨hDs, _, huw, hule⟩ := bdefeq_sorts_ok H₁ hγ.sorts
    have ⟨hDeq, hDt⟩ := bdefeq_flevel H₁ hγ.1
    have hD1 : 1 ≤ flevel γ D := by simp only [flevel] at hDt; omega
    have hDu : flevel γ D = u.eval [] + 1 := by simp only [flevel] at hDt; omega
    have hD_er : BDefEq natEnv (fCtx A γ Γ) (er A γ D) (er A γ D') (.sort u) := by
      simpa only [er] using bdefeq_erCtx_to_fCtx hAc hγ.1.1 (er_sound hA H₁ hγ.1 hD1)
    have hγ' : FCtxWF A (D :: Γ) ((flevel γ D - 1) :: γ) := by
      by_cases hD_le : flevel γ D ≤ 1
      · have hk0 : flevel γ D - 1 = 0 := by omega
        have hu0 : u.eval [] = 0 := by omega
        rw [hk0]
        exact hγ.cons_prop hA (by omega) hDs hD_ok (bdefeq_sort_zero_of huw hu0 (bdefeq_refl_left hD_er))
      · exact hγ.cons_type hA (by omega) hDs hD_ok
    obtain ⟨hb_ok, hb'_ok, hB_ok, hb_p⟩ := ih₂ hγ'
    have ⟨_, hbt⟩ := bdefeq_flevel H₂ hγ'.1
    have hD'_conv : TyOK A (D' :: Γ) ((flevel γ D' - 1) :: γ) b' := by
      rw [← hDeq]
      by_cases hD_le : flevel γ D ≤ 1
      · have hk0 : flevel γ D - 1 = 0 := by omega
        have hu0 : u.eval [] = 0 := by omega
        rw [hk0] at hb'_ok ⊢
        have hX0 : BDefEq natEnv (fCtx A γ Γ) (if (0 : Nat) = 0 then El A (er A γ D) else er A γ D)
            (if (0 : Nat) = 0 then El A (er A γ D') else er A γ D') (.sort .zero) :=
          El_defeq hA (bdefeq_sort_zero_of huw hu0 hD_er)
        exact TyOK_ctx_conv (Γ₂ := Γ) (γ₂ := γ) (u := .zero) hDeq hX0 b' [] [] rfl hb'_ok
      · have hk_ne : ¬(flevel γ D - 1 = 0) := by omega
        have hX1 : BDefEq natEnv (fCtx A γ Γ)
            (if flevel γ D - 1 = 0 then El A (er A γ D) else er A γ D)
            (if flevel γ D - 1 = 0 then El A (er A γ D') else er A γ D') (.sort u) := by
          simpa only [ite_eq_right hk_ne] using hD_er
        exact TyOK_ctx_conv (Γ₂ := Γ) (γ₂ := γ) (u := u) hDeq hX1 b' [] [] rfl hb'_ok
    have hFor_ty : flevel ((flevel γ D - 1) :: γ) B = 1 →
        BDefEq natEnv (fCtx A ((flevel γ D - 1) :: γ) (D :: Γ))
          (er A ((flevel γ D - 1) :: γ) B) (er A ((flevel γ D - 1) :: γ) B) (.sort .zero) := fun hB1 =>
      (hb_p (by omega)).2
    refine ⟨⟨hD_ok, hb_ok⟩, ⟨hD'_ok, hD'_conv⟩, ⟨hD_ok, hB_ok, hFor_ty⟩, fun h0 => ?_⟩
    simp only [flevel] at h0
    have hB1 : flevel ((flevel γ D - 1) :: γ) B = 1 := by omega
    obtain ⟨hb_prf, hB_prop⟩ := hb_p h0
    by_cases hD_le : flevel γ D ≤ 1
    · have hk0 : flevel γ D - 1 = 0 := by omega
      have hu0 : u.eval [] = 0 := by omega
      have hfor : er A γ (.forallE D B) = .forallE (El A (er A γ D)) (El A (er A (0 :: γ) B)) := by
        simp only [er, ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) B = 0),
          ite_eq_left hB1, ite_eq_left hD_le]
      rw [hfor]
      simp only [fCtx, hk0, ite_true] at hb_prf hB_prop
      have hElD := El_ty hA (bdefeq_sort_zero_of huw hu0 (bdefeq_refl_left hD_er))
      exact ⟨El_lam hA hElD trivial (by decide) hB_prop hb_prf,
        bdefeq_pi_prop hElD trivial (by decide) (El_ty hA hB_prop)⟩
    · have hk_ne : ¬(flevel γ D - 1 = 0) := by omega
      have hfor : er A γ (.forallE D B) = .forallE (er A γ D) (El A (er A ((flevel γ D - 1) :: γ) B)) := by
        simp only [er, ite_eq_right (by omega : ¬flevel ((flevel γ D - 1) :: γ) B = 0),
          ite_eq_left hB1, ite_eq_right hD_le]
      rw [hfor]
      simp only [fCtx, ite_eq_right hk_ne] at hb_prf hB_prop
      exact ⟨El_lam hA (bdefeq_refl_left hD_er) huw hule hB_prop hb_prf,
        bdefeq_pi_prop (bdefeq_refl_left hD_er) huw hule (El_ty hA hB_prop)⟩
  | @forallEDF Γ D D' u B B' v H₁ H₂ huw hvw hu hv ih₁ ih₂ =>
    intro γ hγ
    obtain ⟨hD_ok, hD'_ok, _, _⟩ := ih₁ hγ
    have ⟨hDs, _, _⟩ := bdefeq_sorts_ok H₁ hγ.sorts
    have ⟨hDeq, hDt⟩ := bdefeq_flevel H₁ hγ.1
    have hD1 : 1 ≤ flevel γ D := by simp only [flevel] at hDt; omega
    have hDu : flevel γ D = u.eval [] + 1 := by simp only [flevel] at hDt; omega
    have hD_er : BDefEq natEnv (fCtx A γ Γ) (er A γ D) (er A γ D') (.sort u) := by
      simpa only [er] using bdefeq_erCtx_to_fCtx hAc hγ.1.1 (er_sound hA H₁ hγ.1 hD1)
    have hγ' : FCtxWF A (D :: Γ) ((flevel γ D - 1) :: γ) := by
      by_cases hD_le : flevel γ D ≤ 1
      · have hk0 : flevel γ D - 1 = 0 := by omega
        have hu0 : u.eval [] = 0 := by omega
        rw [hk0]
        exact hγ.cons_prop hA (by omega) hDs hD_ok (bdefeq_sort_zero_of huw hu0 (bdefeq_refl_left hD_er))
      · exact hγ.cons_type hA (by omega) hDs hD_ok
    obtain ⟨hB_ok, hB'_ok, _, _⟩ := ih₂ hγ'
    have ⟨hBeq, hBt⟩ := bdefeq_flevel H₂ hγ'.1
    have hB1 : 1 ≤ flevel ((flevel γ D - 1) :: γ) B := by simp only [flevel] at hBt; omega
    have hBv : flevel ((flevel γ D - 1) :: γ) B = v.eval [] + 1 := by simp only [flevel] at hBt; omega
    have hB_er : BDefEq natEnv (fCtx A ((flevel γ D - 1) :: γ) (D :: Γ))
        (er A ((flevel γ D - 1) :: γ) B) (er A ((flevel γ D - 1) :: γ) B') (.sort v) := by
      simpa only [er] using bdefeq_erCtx_to_fCtx hAc hγ'.1.1 (er_sound hA H₂ hγ'.1 hB1)
    have hX_conv : BDefEq natEnv (fCtx A γ Γ)
        (if flevel γ D - 1 = 0 then El A (er A γ D) else er A γ D)
        (if flevel γ D - 1 = 0 then El A (er A γ D') else er A γ D')
        (.sort (if flevel γ D - 1 = 0 then .zero else u)) := by
      by_cases hD_le : flevel γ D ≤ 1
      · have hk0 : flevel γ D - 1 = 0 := by omega
        have hu0 : u.eval [] = 0 := by omega
        simpa only [hk0, ite_true] using El_defeq hA (bdefeq_sort_zero_of huw hu0 hD_er)
      · have hk_ne : ¬(flevel γ D - 1 = 0) := by omega
        simpa only [ite_eq_right hk_ne] using hD_er
    have hB'_conv : TyOK A (D' :: Γ) ((flevel γ D' - 1) :: γ) B' := by
      rw [← hDeq]
      exact TyOK_ctx_conv (Γ₂ := Γ) (γ₂ := γ) hDeq hX_conv B' [] [] rfl hB'_ok
    have hB_prop : flevel ((flevel γ D - 1) :: γ) B = 1 →
        BDefEq natEnv (fCtx A ((flevel γ D - 1) :: γ) (D :: Γ))
          (er A ((flevel γ D - 1) :: γ) B) (er A ((flevel γ D - 1) :: γ) B) (.sort .zero) := fun h1 =>
      bdefeq_sort_zero_of hvw (by omega) (bdefeq_refl_left hB_er)
    have hB'_prop : flevel ((flevel γ D' - 1) :: γ) B' = 1 →
        BDefEq natEnv (fCtx A ((flevel γ D' - 1) :: γ) (D' :: Γ))
          (er A ((flevel γ D' - 1) :: γ) B') (er A ((flevel γ D' - 1) :: γ) B') (.sort .zero) := fun h1 => by
      rw [← hDeq] at h1 ⊢
      have h1' : flevel ((flevel γ D - 1) :: γ) B = 1 := hBeq.trans h1
      have hB'0 := bdefeq_sort_zero_of hvw (by omega) (hB_er.symm.trans hB_er)
      exact bdefeq_ctx_conv (Δ₁ := []) hX_conv hB'0
    refine ⟨⟨hD_ok, hB_ok, hB_prop⟩, ⟨hD'_ok, hB'_conv, hB'_prop⟩, trivial, fun h0 => ?_⟩
    simp only [flevel] at h0; exact False.elim (by omega)
  | @defeqDF Γ T₁ T₂ u e₁ e₂ H₁ H₂ ih₁ ih₂ =>
    intro γ hγ
    obtain ⟨_, hT₂_ok, _, _⟩ := ih₁ hγ
    obtain ⟨he₁_ok, he₂_ok, _, he_p⟩ := ih₂ hγ
    refine ⟨he₁_ok, he₂_ok, hT₂_ok, fun h0 => ?_⟩
    obtain ⟨he_prf, _⟩ := he_p h0
    have ⟨_, _, huw, _⟩ := bdefeq_sorts_ok H₁ hγ.sorts
    have ⟨_, ht⟩ := bdefeq_flevel H₂ hγ.1
    have hT₁_1 : 1 ≤ flevel γ T₁ := by omega
    have hT_er : BDefEq natEnv (fCtx A γ Γ) (er A γ T₁) (er A γ T₂) (.sort u) := by
      simpa only [er] using bdefeq_erCtx_to_fCtx hAc hγ.1.1 (er_sound hA H₁ hγ.1 hT₁_1)
    have ⟨_, hTu⟩ := bdefeq_flevel H₁ hγ.1
    have hu0 : u.eval [] = 0 := by simp only [flevel] at hTu; omega
    have hT0 : BDefEq natEnv (fCtx A γ Γ) (er A γ T₁) (er A γ T₂) (.sort .zero) :=
      bdefeq_sort_zero_of huw hu0 hT_er
    obtain ⟨ep, hep⟩ := he_prf
    exact ⟨⟨ep, .defeqDF (El_defeq hA hT0) hep⟩, hT0.symm.trans hT0⟩
  | @beta D Γ e B e' H₁ H₂ ih₁ ih₂ =>
    intro γ hγ
    obtain ⟨he'_ok, _, hD_ok, he'_p⟩ := ih₂ hγ
    have ⟨_, _, hDs⟩ := bdefeq_sorts_ok H₂ hγ.sorts
    have ⟨_, hat⟩ := bdefeq_flevel H₂ hγ.1
    have hD1 : 1 ≤ flevel γ D := by omega
    have hfa : flevel γ e' = flevel γ D - 1 := by omega
    have hγ' : FCtxWF A (D :: Γ) ((flevel γ D - 1) :: γ) := by
      by_cases hD_le : flevel γ D ≤ 1
      · have hk0 : flevel γ D - 1 = 0 := by omega
        have ha0 : flevel γ e' = 0 := by omega
        rw [hk0]
        exact hγ.cons_prop hA (by omega) hDs hD_ok (he'_p ha0).2
      · exact hγ.cons_type hA (by omega) hDs hD_ok
    obtain ⟨he_ok, _, hB_ok, he_p⟩ := ih₁ hγ'
    have hea_ex : ∃ ea : VExpr,
        ((flevel γ D - 1 = 0 ∧ flevel γ e' = 0) ∨
          (flevel γ D - 1 ≠ 0 ∧ flevel γ e' = flevel γ D - 1 ∧ ea = er A γ e')) ∧
        BDefEq natEnv (fCtx A γ Γ) ea ea
          (if flevel γ D - 1 = 0 then El A (er A γ D) else er A γ D) := by
      by_cases hD_le : flevel γ D ≤ 1
      · have hk0 : flevel γ D - 1 = 0 := by omega
        have ha0 : flevel γ e' = 0 := by omega
        obtain ⟨⟨ea, hea⟩, _⟩ := he'_p ha0
        have hea' : BDefEq natEnv (fCtx A γ Γ) ea ea (El A (er A γ D)) := hea
        exact ⟨ea, Or.inl ⟨hk0, ha0⟩, by simpa only [hk0, ite_true] using hea'⟩
      · have hk_ne : ¬(flevel γ D - 1 = 0) := by omega
        have ha1 : 1 ≤ flevel γ e' := by omega
        have hea := bdefeq_erCtx_to_fCtx hAc hγ.1.1 (er_sound hA H₂ hγ.1 ha1)
        exact ⟨er A γ e', Or.inr ⟨hk_ne, hfa, rfl⟩,
          by simpa only [ite_eq_right hk_ne] using bdefeq_refl_left hea⟩
    obtain ⟨ea, hea_spec, hea_ty⟩ := hea_ex
    refine ⟨⟨⟨hD_ok, he_ok⟩, he'_ok⟩, TyOK_inst hAc he'_ok hea_spec hea_ty he_ok,
      TyOK_inst hAc he'_ok hea_spec hea_ty hB_ok, fun h0 => ?_⟩
    simp only [flevel] at h0
    obtain ⟨⟨eb, heb⟩, hB_prop⟩ := he_p h0
    have hsub_prf := bdefeq_inst_at (Δ₁ := []) (Δ₂ := fCtx A γ Γ) hea_ty heb
    have hsub_ty := bdefeq_inst_at (Δ₁ := []) (Δ₂ := fCtx A γ Γ) hea_ty hB_prop
    simp only [instCtx, List.nil_append, List.length_nil, El_inst hAc] at hsub_prf hsub_ty
    have her_eq : (er A ((flevel γ D - 1) :: γ) B).inst ea = er A γ (B.inst e') := by
      rcases hea_spec with ⟨hk0, ha0⟩ | ⟨_, hak, rfl⟩
      · rw [er_inst hAc B e' γ, ha0, hk0, er_eq_trueI_of_zero ha0]
        exact er_instN_zero_irrel hAc ea B [] γ
      · rw [er_inst hAc B e' γ, hak]
    rw [her_eq] at hsub_prf hsub_ty
    exact ⟨⟨_, hsub_prf⟩, hsub_ty⟩
  | @eta Γ e D B H ih =>
    intro γ hγ
    obtain ⟨he_ok, _, hFor_ok, he_p⟩ := ih hγ
    have hD_ok : TyOK A Γ γ D := hFor_ok.1
    refine ⟨⟨hD_ok, TyOK_lift hAc he_ok, trivial⟩, he_ok, hFor_ok, fun h0 => ?_⟩
    simp only [flevel, flevel_lift] at h0
    exact he_p h0
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ =>
    intro γ hγ
    obtain ⟨hp_ok, _, _, _⟩ := ih₁ hγ
    obtain ⟨hh_ok, _, _, hh_p⟩ := ih₂ hγ
    obtain ⟨hh'_ok, _, _, _⟩ := ih₃ hγ
    exact ⟨hh_ok, hh'_ok, hp_ok, hh_p⟩
  | @extra df ls Γ hd w hlen hle =>
    intro γ _
    rcases natEnv_defeq hd with rfl | rfl
    · obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := match ls, hlen with | [l], _ => ⟨l, rfl⟩
      have hlw : l.WF 0 := w l (by simp)
      have hl1 : l.eval [] ≤ 1 := hle l (by simp)
      obtain ⟨hL, hR, hT⟩ := TyOK_iotaSucc hA hlw hl1 Γ γ
      refine ⟨hL, hR, hT, fun h0 => ?_⟩
      have hl0 : l.eval [] = 0 := by
        simpa [flevel, iotaSucc, VExpr.lams, VExpr.appN, recC, VExpr.instL, VLevel.inst, List.getD] using h0
      have hty_er : er A γ (iotaSucc.type.instL [l]) = er A [] (iotaSucc.type.instL [l]) := by
        simp [iotaSucc, VExpr.foralls, motiveTy, zeroTy, succTy, nat, zero, succ, er, flevel,
          VExpr.instL, VLevel.inst, List.getD, hl0]
      rw [hty_er]
      refine ⟨iotaSucc0_friedman hA hlw hl0, ?_⟩
      have hM_er : er A [] (.forallE nat (.sort l)) = .forallE nat (.sort l) := by
        simp [er, flevel, nat, hl0]
      have hT0 := (TyOK_iotaSucc hA hlw hl1 [] []).2.2
      have hBody : BDefEq natEnv [.forallE nat (.sort l)]
          (er A [1] (.forallE (zeroTy.instL [l]) (.forallE (succTy.instL [l])
            (.forallE nat (.app (.bvar 3) (.app succ (.bvar 0)))))))
          (er A [1] (.forallE (zeroTy.instL [l]) (.forallE (succTy.instL [l])
            (.forallE nat (.app (.bvar 3) (.app succ (.bvar 0))))))) (.sort .zero) := by
        have h := hT0.2.2 (by
          simp [VExpr.foralls, motiveTy, zeroTy, succTy, VExpr.instL, VLevel.inst,
            List.getD, flevel, nat, zero, succ, hl0])
        simp only [VExpr.foralls, motiveTy, VExpr.instL, VLevel.inst,
          fCtx, flevel, nat_instL, succ_instL] at h
        have hM_er' : er A [] (.forallE nat (.sort l)) = .forallE nat (.sort l) := hM_er
        have hflM : flevel [] (.forallE nat (.sort l)) - 1 = 1 := by simp [flevel, hl0]
        simpa [hflM, hM_er', hl0] using h
      have heq : er A [] (iotaSucc.type.instL [l]) =
          .forallE (.forallE nat (.sort l))
            (El A (er A [1] (.forallE (zeroTy.instL [l]) (.forallE (succTy.instL [l])
              (.forallE nat (.app (.bvar 3) (.app succ (.bvar 0)))))))) := by
        simp [iotaSucc, VExpr.foralls, motiveTy, zeroTy, succTy, VExpr.instL, VLevel.inst,
          List.getD, er, flevel, nat, zero, succ, hl0]
      rw [heq]
      exact bdefeq_append (Δ := fCtx A γ Γ)
        (bdefeq_pi_prop (motiveTy_ty hlw hl0) ⟨trivial, hlw⟩ (motiveTy_level_le hl0) (El_ty hA hBody))
    · obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := match ls, hlen with | [l], _ => ⟨l, rfl⟩
      have hlw : l.WF 0 := w l (by simp)
      have hl1 : l.eval [] ≤ 1 := hle l (by simp)
      obtain ⟨hL, hR, hT⟩ := TyOK_iotaZero hA hlw hl1 Γ γ
      refine ⟨hL, hR, hT, fun h0 => ?_⟩
      have hl0 : l.eval [] = 0 := by
        simpa [flevel, iotaZero, VExpr.lams, VExpr.appN, recC, VExpr.instL, VLevel.inst, List.getD] using h0
      have hty_er : er A γ (iotaZero.type.instL [l]) = er A [] (iotaZero.type.instL [l]) := by
        simp [iotaZero, VExpr.foralls, motiveTy, zeroTy, succTy, nat, zero, succ, er, flevel,
          VExpr.instL, VLevel.inst, List.getD, hl0]
      rw [hty_er]
      refine ⟨iotaZero0_friedman hA hlw hl0, ?_⟩
      have hM_er : er A [] (.forallE nat (.sort l)) = .forallE nat (.sort l) := by
        simp [er, flevel, nat, hl0]
      have hT0 := (TyOK_iotaZero hA hlw hl1 [] []).2.2
      have hBody : BDefEq natEnv [.forallE nat (.sort l)]
          (er A [1] (.forallE (zeroTy.instL [l]) (.forallE (succTy.instL [l]) (.app (.bvar 2) zero))))
          (er A [1] (.forallE (zeroTy.instL [l]) (.forallE (succTy.instL [l]) (.app (.bvar 2) zero))))
          (.sort .zero) := by
        have h := hT0.2.2 (by
          simp [VExpr.foralls, motiveTy, zeroTy, succTy, VExpr.instL, VLevel.inst,
            List.getD, flevel, nat, zero, succ, hl0])
        simp only [VExpr.foralls, motiveTy, VExpr.instL, VLevel.inst,
          fCtx, flevel, nat_instL, zero_instL] at h
        have hflM : flevel [] (.forallE nat (.sort l)) - 1 = 1 := by simp [flevel, hl0]
        simpa [hflM, hM_er, hl0] using h
      have heq : er A [] (iotaZero.type.instL [l]) =
          .forallE (.forallE nat (.sort l))
            (El A (er A [1] (.forallE (zeroTy.instL [l]) (.forallE (succTy.instL [l]) (.app (.bvar 2) zero))))) := by
        simp [iotaZero, VExpr.foralls, motiveTy, zeroTy, succTy, VExpr.instL, VLevel.inst,
          List.getD, er, flevel, nat, zero, succ, hl0]
      rw [heq]
      exact bdefeq_append (Δ := fCtx A γ Γ)
        (bdefeq_pi_prop (motiveTy_ty hlw hl0) ⟨trivial, hlw⟩ (motiveTy_level_le hl0) (El_ty hA hBody))

/-- Closed corollary of Theorem B: any `BProvable clEnv P` (with `P : Prop`) translates to
`Thm (bounded natEnv) [] (El A (er A [] P))` for EVERY closed `A : Prop`! -/
theorem friedman_closed {A P : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    (hP : BDefEq clEnv [] P P (.sort .zero)) (hp : BProvable clEnv P) :
    Thm (bounded natEnv) [] (El A (er A [] P)) := by
  obtain ⟨e, he⟩ := hp
  have ⟨_, ht⟩ := bdefeq_flevel he FLevelOK.nil
  have ⟨_, hpt⟩ := bdefeq_flevel hP FLevelOK.nil
  simp only [flevel, VLevel.eval] at hpt
  exact ((friedman_main hA he (FCtxWF.nil A)).2.2.2 (by omega)).1

/-! ### Extraction of `falseS`, `ProvC` (`BProvN`, `BProv`), and `halts` -/

/-- Pure `PR.tr` terms under level-1 substitutions are preserved verbatim by `er A`. -/
theorem flevel_er_tr_subst {A : VExpr} (hAc : A.ClosedN) :
    ∀ (f : PR) (γ : List Nat) (σ : Subst),
      (∀ i, flevel γ (σ i) = 1 ∧ er A γ (σ i) = σ i) →
      flevel γ (f.tr.subst σ) = 1 ∧ er A γ (f.tr.subst σ) = f.tr.subst σ
  | .zero, γ, _, _ => ⟨by simp [PR.tr, zero, flevel], by simp [PR.tr, zero, er, flevel]⟩
  | .var i, γ, σ, hσ => hσ i
  | .succ f, γ, σ, hσ => by
    have ⟨hf, her⟩ := flevel_er_tr_subst hAc f γ σ hσ
    exact ⟨by simp [PR.tr, succ, flevel], by simp [PR.tr, succ, er, flevel, her]⟩
  | .push h g, γ, σ, hσ => by
    have ⟨hh, herh⟩ := flevel_er_tr_subst hAc h γ σ hσ
    have hσ' : ∀ i, flevel (1 :: γ) (σ.lift i) = 1 ∧ er A (1 :: γ) (σ.lift i) = σ.lift i := fun i => by
      cases i with
      | zero => exact ⟨by simp [Subst.lift, flevel], by simp [Subst.lift, er]⟩
      | succ i =>
        have ⟨h1, h2⟩ := hσ i
        exact ⟨by simp [Subst.lift, flevel_lift, h1], by simp [Subst.lift, er_lift hAc, h2]⟩
    have ⟨hg, herg⟩ := flevel_er_tr_subst hAc g (1 :: γ) σ.lift hσ'
    refine ⟨by simp [PR.tr, VExpr.subst, nat, flevel, hg], ?_⟩
    simp [PR.tr, VExpr.subst, er, flevel, nat, hg, herh, herg]
  | .prec g h, γ, σ, hσ => by
    have hσ1 : ∀ i, flevel γ (σ (i + 1)) = 1 ∧ er A γ (σ (i + 1)) = σ (i + 1) :=
      fun i => hσ (i + 1)
    have ⟨hg, herg⟩ := flevel_er_tr_subst hAc g γ (fun i => σ (i + 1)) hσ1
    have hσ2 : ∀ i, flevel (1 :: 1 :: γ) (σ.lift.lift (liftVar 1 i 2)) = 1 ∧
        er A (1 :: 1 :: γ) (σ.lift.lift (liftVar 1 i 2)) = σ.lift.lift (liftVar 1 i 2) := fun i => by
      cases i with
      | zero => exact ⟨by simp [liftVar, Subst.lift, flevel], by simp [liftVar, Subst.lift, er]⟩
      | succ i =>
        cases i with
        | zero => exact ⟨by simp [liftVar, Subst.lift, flevel, VExpr.lift, VExpr.liftN],
            by simp [liftVar, Subst.lift, er, VExpr.lift, VExpr.liftN]⟩
        | succ i =>
          have ⟨h1, h2⟩ := hσ (i + 1)
          have hl : liftVar 1 (i + 2) 2 = i + 3 := by simp only [liftVar, show ¬(i + 2 < 2) by omega, ite_false]; omega
          simp only [hl, Subst.lift]
          exact ⟨by simp [flevel_lift, h1], by simp [er_lift hAc, h2]⟩
    have ⟨hh, herh⟩ := flevel_er_tr_subst hAc h (1 :: 1 :: γ) (fun i => σ.lift.lift (liftVar 1 i 2)) hσ2
    have h0 := hσ 0
    have hgl : g.tr.lift.subst σ = g.tr.subst (fun i => σ (i + 1)) := by
      rw [VExpr.lift, subst_liftN_eq]
      apply congrArg (g.tr.subst); funext i
      simp [liftVar, Nat.add_comm]
    have hhl : (h.tr.liftN 1 2).subst σ.lift.lift = h.tr.subst (fun i => σ.lift.lift (liftVar 1 i 2)) := by
      rw [subst_liftN_eq]
    refine ⟨by simp [PR.tr, natRec, nat, flevel, VLevel.eval], ?_⟩
    simp [PR.tr, natRec, motive, VExpr.subst, hgl, hhl, er, flevel, nat, VLevel.eval,
      herg, herh, h0.2, hh]

theorem flevel_er_lit {A : VExpr} (γ : List Nat) (n : Nat) :
    flevel γ (lit n) = 1 ∧ er A γ (lit n) = lit n := by
  induction n with
  | zero => exact ⟨by simp [lit, zero, flevel], by simp [lit, zero, er, flevel]⟩
  | succ n ih => exact ⟨by simp [lit, succ, flevel], by simp [lit, succ, er, flevel, ih.2]⟩

theorem flevel_er_ev {A : VExpr} (hAc : A.ClosedN) (f : PR) (l : List VExpr) (γ : List Nat)
    (hl : ∀ x ∈ l, flevel γ x = 1 ∧ er A γ x = x) :
    flevel γ (ev f l) = 1 ∧ er A γ (ev f l) = ev f l :=
  flevel_er_tr_subst hAc f γ (valS l) fun i => by
    simp only [valS, List.getD_eq_getElem?_getD]
    by_cases hi : i < l.length
    · rw [List.getElem?_eq_getElem hi]; exact hl _ (List.getElem_mem hi)
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      exact ⟨by simp [zero, flevel], by simp [zero, er, flevel]⟩

theorem flevel_er_numT {A : VExpr} (hAc : A.ClosedN) (n : Nat) (γ : List Nat) :
    flevel γ (numT n) = 1 ∧ er A γ (numT n) = numT n :=
  flevel_er_ev hAc (PR.numC n) [] γ (fun _ h => nomatch h)

theorem flevel_er_fn {A : VExpr} (hAc : A.ClosedN) (f : PR) (γ : List Nat) :
    flevel γ (fn f) = 1 ∧ er A γ (fn f) = fn f := by
  have hbody := flevel_er_tr_subst hAc f (1 :: 1 :: γ) (litS fun _ => 0).lift.lift fun i => by
    cases i with
    | zero => exact ⟨by simp [Subst.lift, flevel], by simp [Subst.lift, er]⟩
    | succ i =>
      cases i with
      | zero => exact ⟨by simp [Subst.lift, flevel, VExpr.lift, VExpr.liftN, liftVar],
          by simp [Subst.lift, er, VExpr.lift, VExpr.liftN, liftVar]⟩
      | succ i =>
        have h := flevel_er_lit (A := A) (1 :: 1 :: γ) 0
        simpa [Subst.lift, litS, (Inert.lit 0).liftN] using h
  refine ⟨by simp [fn, fnBody, nat, flevel, hbody.1], ?_⟩
  simp [fn, fnBody, nat, er, flevel, hbody.1, hbody.2]

/-- Helper: `(e.liftN 1 k).inst a k = e` for every `e, a, k`. -/
private theorem liftN_one_inst_self (a : VExpr) :
    ∀ (e : VExpr) (k : Nat), (e.liftN 1 k).inst a k = e
  | .bvar i, k => by
    simp only [VExpr.liftN, liftVar, VExpr.inst, instVar]
    by_cases hik : i < k
    · simp [hik]
    · simp [hik, show ¬(1 + i < k) by omega, show ¬(1 + i = k) by omega]
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f x, k => by simp only [VExpr.liftN, VExpr.inst, liftN_one_inst_self a f k, liftN_one_inst_self a x k]
  | .lam D B, k => by simp only [VExpr.liftN, VExpr.inst, liftN_one_inst_self a D k, liftN_one_inst_self a B (k + 1)]
  | .forallE D B, k => by simp only [VExpr.liftN, VExpr.inst, liftN_one_inst_self a D k, liftN_one_inst_self a B (k + 1)]
  | .proj _ _ e, k => by simp only [VExpr.liftN, VExpr.inst, liftN_one_inst_self a e k]

/-- Leibniz equality extraction: if `a, b : Nat` are preserved by `er A`, then
`er A γ (a =ₒ b)` implies `El A (a =ₒ b)` inside `natEnv`! -/
theorem er_eqN_elim {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {Δ : List VExpr} {γ : List Nat} {a b : VExpr}
    (ha : BDefEq natEnv Δ a a nat) (hb : BDefEq natEnv Δ b b nat)
    (_haf : flevel γ a = 1) (hae : er A γ a = a)
    (_hbf : flevel γ b = 1) (hbe : er A γ b = b)
    (h : Thm (bounded natEnv) Δ (er A γ (a =ₒ b))) :
    Thm (bounded natEnv) Δ (El A (a =ₒ b)) := by
  have hAc : A.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have heq_er : er A γ (a =ₒ b) =
      .forallE predTy (El A (.forallE (El A (.app (.bvar 0) a.lift)) (El A (.app (.bvar 1) b.lift.lift)))) := by
    have hb_l : (VExpr.app (.bvar 0) b.lift).lift = .app (.bvar 1) b.lift.lift := rfl
    simp [EqN, predTy, imp, er, flevel, nat, VLevel.eval, er_lift hAc, hae, hbe, hb_l]
  rw [heq_er] at h
  have hb0_nat : BDefEq natEnv (nat :: Δ) (.bvar 0) (.bvar 0) nat := by
    have h := BDefEq.bvar (env := natEnv) (Γ := nat :: Δ) .zero
    simpa [VExpr.lift, nat_liftN] using h
  let M : VExpr := .lam nat (a.lift =ₒ .bvar 0)
  have hM_ty : BDefEq natEnv Δ M M predTy :=
    .lamDF hasNat_natEnv.bnatT (EqNTy (env := bounded natEnv) (ha.weak natEnv_ordered) hb0_nat)
  obtain ⟨e, he⟩ := h
  have h1 := BDefEq.appDF he hM_ty
  have hMa : BDefEq natEnv Δ (.app M a) (a =ₒ a) (.sort .zero) := by
    have hb0 := BDefEq.beta (EqNTy (env := bounded natEnv) (ha.weak natEnv_ordered) hb0_nat) ha
    simpa [M, EqN_inst, VExpr.inst_lift, VExpr.inst, instVar, liftN_zero] using hb0
  have hMb : BDefEq natEnv Δ (.app M b) (a =ₒ b) (.sort .zero) := by
    have hb0 := BDefEq.beta (EqNTy (env := bounded natEnv) (ha.weak natEnv_ordered) hb0_nat) hb
    simpa [M, EqN_inst, VExpr.inst_lift, VExpr.inst, instVar, liftN_zero] using hb0
  have hMb_w : BDefEq natEnv (El A (.app M a) :: Δ) (.app M.lift b.lift) (a.lift =ₒ b.lift) (.sort .zero) := by
    simpa [VExpr.lift, VExpr.liftN, EqN_liftN] using hMb.weak natEnv_ordered
  have hpi_eq : BDefEq natEnv Δ
      (.forallE (El A (.app M a)) (El A (.app M.lift b.lift)))
      (.forallE (El A (a =ₒ a)) (El A (a.lift =ₒ b.lift))) (.sort .zero) :=
    bdefeq_pi_prop (El_defeq hA hMa) trivial (by decide) (El_defeq hA hMb_w)
  have h1' : Thm (bounded natEnv) Δ (El A (.forallE (El A (a =ₒ a)) (El A (a.lift =ₒ b.lift)))) := by
    have hbl : b.lift.lift.inst M 1 = b.lift := by
      have hbl_eq : b.lift.lift = b.lift.liftN 1 1 := VExpr.lift_liftN' (n := 1) b 0
      rw [hbl_eq]
      exact liftN_one_inst_self M b.lift 1
    have hinst : (El A (.forallE (El A (.app (.bvar 0) a.lift)) (El A (.app (.bvar 1) b.lift.lift)))).inst M =
        El A (.forallE (El A (.app M a)) (El A (.app M.lift b.lift))) := by
      simp [El_inst hAc, VExpr.inst, instVar, VExpr.inst_lift, hbl]
    rw [hinst] at h1
    exact ⟨_, .defeqDF (El_defeq hA hpi_eq) h1⟩
  have hrefl : Thm (bounded natEnv) Δ (El A (a =ₒ a)) :=
    El_intro hA (EqNTy (env := bounded natEnv) ha ha) (Thm.refl (env := bounded natEnv) ha)
  obtain ⟨erfl, herfl⟩ := hrefl
  have hab_ty : BDefEq natEnv Δ (a =ₒ b) (a =ₒ b) (.sort .zero) := EqNTy (env := bounded natEnv) ha hb
  have hpi_ty : BDefEq natEnv Δ (.forallE (El A (a =ₒ a)) (El A (a.lift =ₒ b.lift)))
      (.forallE (El A (a =ₒ a)) (El A (a.lift =ₒ b.lift))) (.sort .zero) :=
    bdefeq_pi_prop (El_ty hA (EqNTy (env := bounded natEnv) ha ha)) trivial (by decide)
      (El_ty hA (by simpa [VExpr.lift, VExpr.liftN, EqN_liftN] using hab_ty.weak natEnv_ordered))
  have hres := El_app hA hpi_ty herfl (by simpa [EqN_inst, VExpr.inst_lift] using hab_ty) h1'
  simpa [EqN_inst, VExpr.inst_lift] using hres

/-- Helper: if `e` has at most 1 free variable (`e.ClosedN (k + 1)`), instantiating `bvar n` at `k`
equals lifting by `n` above `k`. -/
private theorem closedN_succ_inst_bvar (n : Nat) :
    ∀ (e : VExpr) (k : Nat), e.ClosedN (k + 1) → e.inst (.bvar n) k = e.liftN n k
  | .bvar i, k, hi => by
    simp only [VExpr.ClosedN] at hi
    simp only [VExpr.inst, instVar, VExpr.liftN, liftVar]
    by_cases hik : i < k
    · simp [hik]
    · have hi_eq : i = k := by omega
      subst hi_eq
      simp [Nat.lt_irrefl, Nat.add_comm]
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f x, k, ⟨hf, hx⟩ => by
    simp only [VExpr.inst, VExpr.liftN, closedN_succ_inst_bvar n f k hf, closedN_succ_inst_bvar n x k hx]
  | .lam D B, k, ⟨hD, hB⟩ => by
    simp only [VExpr.inst, VExpr.liftN, closedN_succ_inst_bvar n D k hD, closedN_succ_inst_bvar n B (k + 1) hB]
  | .forallE D B, k, ⟨hD, hB⟩ => by
    simp only [VExpr.inst, VExpr.liftN, closedN_succ_inst_bvar n D k hD, closedN_succ_inst_bvar n B (k + 1) hB]
  | .proj _ _ e, k, he => by
    simp only [VExpr.inst, VExpr.liftN, closedN_succ_inst_bvar n e k he]

/-- Existential-equality extraction: for `A := ∃ₒ k, a =ₒ b` where `a, b : Nat` (over `k = bvar 0`)
are preserved by `er A`, `El A (er A [] A)` implies `A` in `natEnv`! -/
theorem er_ex_eqN_elim {a b : VExpr}
    (ha : BDefEq natEnv [nat] a a nat) (hb : BDefEq natEnv [nat] b b nat)
    (haf : flevel [1] a = 1) (hae : er (ex (a =ₒ b)) [1] a = a)
    (hbf : flevel [1] b = 1) (hbe : er (ex (a =ₒ b)) [1] b = b)
    (h : Thm (bounded natEnv) [] (El (ex (a =ₒ b)) (er (ex (a =ₒ b)) [] (ex (a =ₒ b))))) :
    Thm (bounded natEnv) [] (ex (a =ₒ b)) := by
  let A := ex (a =ₒ b)
  have hQ_ty : BDefEq natEnv [nat] (a =ₒ b) (a =ₒ b) (.sort .zero) := EqNTy (env := bounded natEnv) ha hb
  have hA : BDefEq natEnv [] A A (.sort .zero) := exTy (env := bounded natEnv) hQ_ty
  have hAc : A.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have hQcl : (a =ₒ b).ClosedN 1 := hQ_ty.toIsDefEq.closedN natEnv_ordered ⟨trivial, trivial⟩
  have hA_er_eq : er A [] A =
      .forallE (.sort .zero)
        (El A (.forallE
          (El A (.forallE nat (El A (.forallE (El A (er A [1, 1] (a.liftN 1 1 =ₒ b.liftN 1 1))) (El A (.bvar 2))))))
          (El A (.bvar 1)))) := by
    simp only [A, ex, all, imp, EqN_liftN, er, flevel, nat, VLevel.eval]
    rfl
  rw [hA_er_eq] at h
  have hA_er_ty : BDefEq natEnv [] (er A [] A) (er A [] A) (.sort .zero) := by
    have h1 := er_sound hA (bdefeq_mono natEnv_le_clEnv hA) FLevelOK.nil (by
      have ⟨_, ht⟩ := bdefeq_flevel (bdefeq_mono natEnv_le_clEnv hA) FLevelOK.nil
      simp only [flevel, VLevel.eval] at ht; omega)
    simpa only [erCtx, er] using h1
  rw [hA_er_eq] at hA_er_ty
  have hQ_er_ty : BDefEq natEnv [nat] (er A [1] (a =ₒ b)) (er A [1] (a =ₒ b)) (.sort .zero) := by
    have h1 := er_sound hA (bdefeq_mono natEnv_le_clEnv hQ_ty)
      (FLevelOK.nil.cons (by simp [flevel, nat])) (by
      have ⟨_, ht⟩ := bdefeq_flevel (bdefeq_mono natEnv_le_clEnv hQ_ty) (FLevelOK.nil.cons (by simp [flevel, nat]))
      simp only [flevel, VLevel.eval] at ht; omega)
    simpa [erCtx, er, flevel, nat] using h1
  have hQ_lift_er : er A [1, 1] (a.liftN 1 1 =ₒ b.liftN 1 1) = (er A [1] (a =ₒ b)).liftN 1 1 := by
    simpa [EqN_liftN] using er_liftN hAc 1 (a =ₒ b) [1] [] [1] rfl
  have hQ_inst_A : ((er A [1] (a =ₒ b)).liftN 1 1).inst A 1 = er A [1] (a =ₒ b) :=
    liftN_one_inst_self A (er A [1] (a =ₒ b)) 1
  have hA_ty_2 : BDefEq natEnv [El A (er A [1] (a =ₒ b)), nat] A A (.sort .zero) :=
    bdefeq_append (Δ := [El A (er A [1] (a =ₒ b)), nat]) hA
  have hInner_ty := bdefeq_pi_prop (El_ty hA hQ_er_ty) trivial (by decide) (El_ty hA hA_ty_2)
  have hStep_ty := bdefeq_pi_prop hasNat_natEnv.bnatT trivial (by decide) (El_ty hA hInner_ty)
  have hStep : Thm (bounded natEnv) []
      (El A (.forallE nat (El A (.forallE (El A (er A [1] (a =ₒ b))) (El A A))))) := by
    refine El_lam hA hasNat_natEnv.bnatT trivial (by decide) hInner_ty ?_
    refine El_lam hA (El_ty hA hQ_er_ty) trivial (by decide) hA_ty_2 ?_
    let Δ₂ := [El A (er A [1] (a =ₒ b)), nat]
    have hq_el : Thm (bounded natEnv) Δ₂ (El A (er A [1] (a =ₒ b)).lift) := by
      have hh := Thm.hyp (env := bounded natEnv) (Γ := Δ₂) .zero
      simpa only [El_lift hAc] using hh
    refine El_bind hA (hQ_er_ty.weak natEnv_ordered) hA_ty_2 hq_el ?_
    let Δ₃ := (er A [1] (a =ₒ b)).lift :: Δ₂
    have ha3 : BDefEq natEnv Δ₃ a.lift.lift a.lift.lift nat :=
      (ha.weak natEnv_ordered).weak natEnv_ordered
    have hb3 : BDefEq natEnv Δ₃ b.lift.lift b.lift.lift nat :=
      (hb.weak natEnv_ordered).weak natEnv_ordered
    have hq3 : Thm (bounded natEnv) Δ₃ (er A [0, 0, 1] (a.lift.lift =ₒ b.lift.lift)) := by
      have hh := Thm.hyp (env := bounded natEnv) (Γ := Δ₃) .zero
      have hlift : (er A [1] (a =ₒ b)).lift.lift = er A [0, 0, 1] (a.lift.lift =ₒ b.lift.lift) := by
        rw [← er_lift hAc (k := 0), ← er_lift hAc (k := 0)]
        simp only [EqN_liftN, VExpr.lift]
      exact hlift ▸ hh
    have heq_el : Thm (bounded natEnv) Δ₃ (El A (a.lift.lift =ₒ b.lift.lift)) :=
      er_eqN_elim hA ha3 hb3 (by simp [flevel_lift, haf])
        (by rw [er_lift hAc, er_lift hAc, show A = ex (a =ₒ b) from rfl, hae])
        (by simp [flevel_lift, hbf])
        (by rw [er_lift hAc, er_lift hAc, show A = ex (a =ₒ b) from rfl, hbe]) hq3
    have hA_ty_3 : BDefEq natEnv Δ₃ A A (.sort .zero) := bdefeq_append (Δ := Δ₃) hA
    have hA_lift : A.lift = A := by rw [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)]
    rw [hA_lift]
    refine El_bind hA (EqNTy (env := bounded natEnv) ha3 hb3) hA_ty_3 heq_el ?_
    rw [hA_lift]
    let Δ₄ := (a.lift.lift =ₒ b.lift.lift) :: Δ₃
    have hA_ty_4 : BDefEq natEnv Δ₄ A A (.sort .zero) := bdefeq_append (Δ := Δ₄) hA
    refine El_intro hA hA_ty_4 ?_
    have hwit : Thm (bounded natEnv) Δ₄ (a.lift.lift.lift =ₒ b.lift.lift.lift) := by
      have hh := Thm.hyp (env := bounded natEnv) (Γ := Δ₄) .zero
      simpa only [EqN_liftN] using hh
    have hQ_inst : (a =ₒ b).inst (.bvar 3) = (a.lift.lift.lift =ₒ b.lift.lift.lift) := by
      rw [closedN_succ_inst_bvar 3 (a =ₒ b) 0 hQcl]
      simp only [EqN_liftN, VExpr.lift, VExpr.liftN_liftN]
    have h3 : BDefEq natEnv Δ₄ (.bvar 3) (.bvar 3) nat := by
      have h := BDefEq.bvar (env := natEnv) (Γ := Δ₄) (.succ (.succ (.succ .zero)))
      simpa [VExpr.lift, nat_liftN] using h
    exact Thm.exI (env := bounded natEnv) (bdefeq_append (Δ := Δ₄) hQ_ty) h3 (hQ_inst ▸ hwit)
  have hBody_A := bdefeq_pi_prop (El_ty hA hStep_ty) trivial (by decide) (El_ty hA (bdefeq_append (Δ := [_]) hA))
  have h1 := El_app hA hA_er_ty hA (by
    simpa [hQ_lift_er, El_inst hAc, VExpr.inst, instVar, nat_inst, hQ_inst_A,
      hAc.liftN_eq (Nat.zero_le _)] using hBody_A) h
  simp [hQ_lift_er, El_inst hAc, VExpr.inst, instVar, nat_inst, hQ_inst_A,
    hAc.liftN_eq (Nat.zero_le _)] at h1
  obtain ⟨es, hes⟩ := hStep
  have h2 := El_app hA hBody_A hes (by simpa only [closedN_inst_eq hAc (Nat.zero_le _)] using hA) h1
  rw [closedN_inst_eq hAc (Nat.zero_le _)] at h2
  exact El_elim_A hA h2

end Friedman

/-! ### Unconditional, Purely Syntactic Headline Theorems -/

open Friedman Obj

/-- **Unconditional $\Sigma_1$-conservativity for any checker `ProvC T P`**:
`BProvable clEnv (ProvC T P) → BProvable natEnv (ProvC T P)`. Purely syntactic, zero `ZFSet`. -/
theorem bsigma_conservative_provC (T : PR) (P : VExpr)
    (h : BProvable clEnv (ProvC T P)) : BProvable natEnv (ProvC T P) := by
  have hb0 : BDefEq natEnv [nat] (.bvar 0) (.bvar 0) nat := by
    have h0 := BDefEq.bvar (env := natEnv) (Γ := [nat]) .zero
    simpa [VExpr.lift, nat_liftN] using h0
  have ha : BDefEq natEnv [nat] (prf T (numT (encExpr P)) (.bvar 0))
      (prf T (numT (encExpr P)) (.bvar 0)) nat :=
    evTy (env := bounded natEnv) (.cons (evTy (env := bounded natEnv) .nil) (.cons hb0 .nil))
  have hb : BDefEq natEnv [nat] zero zero nat := hasNat_natEnv.bzeroT
  have hP : BDefEq clEnv [] (ProvC T P) (ProvC T P) (.sort .zero) :=
    ProvTy (env := bounded clEnv) T P
  have hA : BDefEq natEnv [] (ProvC T P) (ProvC T P) (.sort .zero) :=
    ProvTy (env := bounded natEnv) T P
  have hAc : (ProvC T P).ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have hfr := friedman_closed hA hP h
  have hev := flevel_er_ev hAc T [numT (encExpr P), .bvar 0] [1] fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact flevel_er_numT hAc (encExpr P) [1]
    · exact ⟨by simp [flevel], by simp [er]⟩
  exact er_ex_eqN_elim ha hb hev.1 hev.2 (by simp [zero, flevel]) (by simp [zero, er, flevel]) hfr

/-- **Unconditional $\Sigma_1$-conservativity for `BProvN P`**. -/
theorem bsigma_conservative_bprovN (P : VExpr)
    (h : BProvable clEnv (BProvN P)) : BProvable natEnv (BProvN P) :=
  bsigma_conservative_provC (bchkT natT) P h

/-- **Unconditional $\Sigma_1$-conservativity for `BProv P`**. -/
theorem bsigma_conservative_bprov (P : VExpr)
    (h : BProvable clEnv (BProv P)) : BProvable natEnv (BProv P) :=
  bsigma_conservative_provC (bchkT clT) P h

/-- **Unconditional equiconsistency (`falseS` conservativity)** without `ZFSet`:
`BProvable clEnv falseS → BProvable natEnv falseS`. -/
theorem bsigma_conservative_false (h : BProvable clEnv falseS) : BProvable natEnv falseS := by
  have hA : BDefEq natEnv [] falseS falseS (.sort .zero) := falseTy (env := bounded natEnv)
  have hP : BDefEq clEnv [] falseS falseS (.sort .zero) := falseTy (env := bounded clEnv)
  have hfr := friedman_closed hA hP h
  have hAc : falseS.ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have hbot_ty : BDefEq natEnv [] (er falseS [] falseS) (er falseS [] falseS) (.sort .zero) := by
    rw [er_falseS]
    exact bdefeq_pi_prop (.sortDF trivial trivial rfl rfl) trivial (by decide) (El_ty hA (.bvar .zero))
  have hElA : Thm (bounded natEnv) [] (El falseS falseS) := by
    refine El_bind hA hbot_ty hA hfr ?_
    have hb : Thm (bounded natEnv) [er falseS [] falseS] (er falseS [] falseS) := by
      have hh := Thm.hyp (env := bounded natEnv) (Γ := [er falseS [] falseS]) .zero
      have hbot_cl : (er falseS [] falseS).ClosedN := by
        rw [er_falseS]
        exact ⟨trivial, ⟨⟨Nat.zero_lt_succ 0, by rw [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)]; exact hAc.mono (Nat.zero_le _)⟩,
          by rw [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)]; exact hAc.mono (Nat.zero_le _)⟩⟩
      rwa [VExpr.lift, hbot_cl.liftN_eq (Nat.zero_le _)] at hh
    exact El_intro hA (bdefeq_append (Δ := [_]) hA) (er_falseS_elim hA hb)
  exact El_elim_A hA hElA

/-- **Unconditional Markov's Rule for `ProvC T P`** in `BProvable natEnv`:
`BProvable natEnv (¬ₒ ¬ₒ ProvC T P) → BProvable natEnv (ProvC T P)`. -/
theorem bmarkov_rule_provC (T : PR) (P : VExpr)
    (h : BProvable natEnv (neg (neg (ProvC T P)))) : BProvable natEnv (ProvC T P) := by
  obtain ⟨e, he⟩ := h
  have hcl : Thm (bounded clEnv) [] (neg (neg (ProvC T P))) :=
    ⟨e, Friedman.bdefeq_mono natEnv_le_clEnv he⟩
  have hP : BDefEq clEnv [] (ProvC T P) (ProvC T P) (.sort .zero) := ProvTy (env := bounded clEnv) T P
  have hdne : Thm (bounded clEnv) [] (imp (neg (neg (ProvC T P))) (ProvC T P)) :=
    imp_dne (env := bounded clEnv) (X := ProvC T P) (hX := hP) clEnv_dne
  exact bsigma_conservative_provC T P (Thm.mp (env := bounded clEnv) hdne hcl)

/-- **Unconditional Markov's Rule for `BProvN P`** in `BProvable natEnv`:
`BProvable natEnv (¬ₒ ¬ₒ BProvN P) → BProvable natEnv (BProvN P)`. -/
theorem bmarkov_rule_bprovN (P : VExpr)
    (h : BProvable natEnv (neg (neg (BProvN P)))) : BProvable natEnv (BProvN P) :=
  bmarkov_rule_provC (bchkT natT) P h

run_cmd do
  let env ← Lean.getEnv
  for decl in [``Friedman.er_sound, ``Friedman.friedman_main, ``Friedman.friedman_closed] do
    let some ci := env.find? decl | Lean.throwError m!"missing {decl}"
    for u in ci.getUsedConstantsAsSet do
      if u.toString.startsWith "Classical." then
        Lean.throwError m!"{decl} directly references {u}"

end Incomplete
