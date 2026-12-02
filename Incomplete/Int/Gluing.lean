import Incomplete.Int.Modal

/-!
# Artin gluing (sconing) model of `BDefEq natEnv`

For any context `Δ : List VExpr`, we build the glued set model of `BDefEq natEnv` inside
`ZS = ZFSet.{1}` over `Δ`:

- Every glued value of a type `A` is a pair `gmk t s = kpair (gCode t) s`, combining a syntactic
  term `t` (valid in `Δ`) with its semantic value `s : ZS`.
- A glued proposition `P` is either `empty` (false) or `gProofs Δ P = { gmk e empty | BDefEq Δ e e P }`
  (true, nonempty iff `Thm (bounded natEnv) Δ P`). `gPropU Δ` collects all glued propositions in `V0`.
- `gNat Δ` consists of `{ gmk t (num n) | BDefEq natEnv Δ t (lit n) nat }`.
- `gPi Δ A_syn B_syn X_A X_B` uniformly models `Prop`, `Type 0`, and `Type 1` dependent products:
  because `ZFSet.lam` collapses constant-`empty` functions to `empty`, a `gPi` whose codomain fibers
  are glued propositions automatically reduces to `gProofs Δ (∀ A_syn, B_syn)` (when every fiber is
  nonempty) or `empty` (otherwise).

Parallel substitution congruence (`bdefeq_subst_congr`) is proved first via the symmetric
middle-term relation `MidEq Δ T₁ T₂ t₁ t₂ := ∃ m, BDefEq Δ t₁ m T₁ ∧ BDefEq Δ m t₂ T₂`, which
handles all 13 rules of `BDefEq` including `beta` and `lamDF` at `Type 1` Pi-types without
requiring type validity or `forallE`-injectivity.

Instantiating soundness (`bdefeq_gsound`) at `Δ = []` and `Δ = [BProvN ⊥]` yields unconditionally:

- `bdisj_property`: Disjunction Property for `Obj.disj` in `BProvable natEnv`;
- `bex_property`: Numerical Existence Property for `Obj.ex` in `BProvable natEnv`;
- `bnot_lem`: `¬BProvable natEnv (BProvN ⊥ ∨ₒ ¬ₒ BProvN ⊥)`;
- `bnot_dne_boxBot`: `¬BProvable natEnv (¬ₒ ¬ₒ BProvN ⊥ →ₒ BProvN ⊥)` (refuting letterless Markov);
- `bnot_internal_dp`: `∃ A B, ¬BProvable natEnv (BProvN (A ∨ₒ B) →ₒ BProvN A ∨ₒ BProvN B)`.
-/

namespace Incomplete
open Lean4Lean
open VExpr ZFSet Obj

namespace Gluing

attribute [local instance] Classical.propDecidable

/-! ### Encoding syntactic terms and `kpair` projections -/

noncomputable def gCode (e : VExpr) : ZS := num (encExpr e)

theorem gCode_mem_omega (e : VExpr) : gCode e ∈ omega := num_mem_omega _
theorem gCode_mem_V0 (e : VExpr) : gCode e ∈ V0 := num_mem_V0 _

theorem gCode_inj {e₁ e₂ : VExpr} (h : gCode e₁ = gCode e₂) : e₁ = e₂ := by
  have h1 := num_inj h
  have := congrArg decExpr h1
  simpa [decExpr_enc] using this

noncomputable def gmk (e : VExpr) (s : ZS) : ZS := kpair (gCode e) s

theorem gmk_inj {e₁ e₂ : VExpr} {s₁ s₂ : ZS} (h : gmk e₁ s₁ = gmk e₂ s₂) : e₁ = e₂ ∧ s₁ = s₂ := by
  obtain ⟨h1, h2⟩ := kpair_inj h
  exact ⟨gCode_inj h1, h2⟩

theorem gmk_mem_V0 {e : VExpr} {s : ZS} (hs : s ∈ V0) : gmk e s ∈ V0 :=
  kpair_mem_V0 (gCode_mem_V0 e) hs

noncomputable def kfst (p : ZS) : ZS :=
  if h : ∃ a b, p = kpair a b then h.choose else empty

noncomputable def ksnd (p : ZS) : ZS :=
  if h : ∃ a b, p = kpair a b then h.choose_spec.choose else empty

theorem kfst_kpair (a b : ZS) : kfst (kpair a b) = a := by
  have h : ∃ a' b', kpair a b = kpair a' b' := ⟨a, b, rfl⟩
  rw [kfst, dite_eq_left h]
  exact (kpair_inj h.choose_spec.choose_spec).1.symm

theorem ksnd_kpair (a b : ZS) : ksnd (kpair a b) = b := by
  have h : ∃ a' b', kpair a b = kpair a' b' := ⟨a, b, rfl⟩
  rw [ksnd, dite_eq_left h]
  exact (kpair_inj h.choose_spec.choose_spec).2.symm

noncomputable def gSyn (p : ZS) : VExpr := decExpr (natOf (kfst p))
noncomputable def gSem (p : ZS) : ZS := ksnd p

@[simp] theorem gSyn_gmk (e : VExpr) (s : ZS) : gSyn (gmk e s) = e := by
  simp [gSyn, gmk, kfst_kpair, gCode, natOf_num, decExpr_enc]

@[simp] theorem gSem_gmk (e : VExpr) (s : ZS) : gSem (gmk e s) = s := by
  simp [gSem, gmk, ksnd_kpair]

/-! ### Level, lifting, and substitution helpers -/

theorem vlevel_eval_wf : ∀ {l : VLevel}, l.WF 0 → ∀ ls, l.eval ls = l.eval []
  | .zero, _, _ => rfl
  | .succ l, h, ls => show l.eval ls + 1 = l.eval [] + 1 from congrArg (· + 1) (vlevel_eval_wf (l := l) h ls)
  | .max l₁ l₂, ⟨h1, h2⟩, ls => by simp [VLevel.eval, vlevel_eval_wf h1 ls, vlevel_eval_wf h2 ls]
  | .imax l₁ l₂, ⟨h1, h2⟩, ls => by simp [VLevel.eval, vlevel_eval_wf h1 ls, vlevel_eval_wf h2 ls]
  | .param _, h, _ => nomatch h

theorem vlevel_equiv_of_eval {l₁ l₂ : VLevel} (h1 : l₁.WF 0) (h2 : l₂.WF 0)
    (heq : l₁.eval [] = l₂.eval []) : l₁ ≈ l₂ := funext fun ls => by
  rw [vlevel_eval_wf h1 ls, vlevel_eval_wf h2 ls, heq]

def scons (e : VExpr) (σ : Subst) : Subst
  | 0 => e
  | i + 1 => σ i

@[simp] theorem scons_zero (e : VExpr) (σ : Subst) : scons e σ 0 = e := rfl
@[simp] theorem scons_succ (e : VExpr) (σ : Subst) (i : Nat) : scons e σ (i + 1) = σ i := rfl

theorem subst_liftN_eq (n : Nat) : ∀ (e : VExpr) (k : Nat) (σ : Subst),
    (e.liftN n k).subst σ = e.subst (fun i => σ (liftVar n i k) : Subst)
  | .bvar _, _, _ => rfl
  | .sort _, _, _ | .const .., _, _ => rfl
  | .app f a, k, σ => by simp only [VExpr.liftN, VExpr.subst, subst_liftN_eq n f, subst_liftN_eq n a]
  | .lam A b, k, σ | .forallE A b, k, σ => by
    simp only [VExpr.liftN, VExpr.subst, subst_liftN_eq n A, subst_liftN_eq n b]
    congr 1; apply congrArg (b.subst); funext i
    cases i <;> simp [Subst.lift, liftVar_zero, liftVar_succ]
  | .proj _ _ e, k, σ => by simp only [VExpr.liftN, VExpr.subst, subst_liftN_eq n e]

theorem subst_lift_scons (e a : VExpr) (σ : Subst) :
    e.lift.subst (scons a σ) = e.subst σ := by
  rw [VExpr.lift, subst_liftN_eq]
  apply congrArg (e.subst); funext i; simp [scons, liftVar, Nat.add_comm 1 i]

theorem subst_inst_eq (e a : VExpr) (σ : Subst) :
    (e.inst a).subst σ = e.subst (scons (a.subst σ) σ) := by
  rw [VExpr.inst_eq, VExpr.subst_subst]
  apply congrArg (e.subst); funext i
  cases i <;> rfl

theorem subst_lift_eq (e a : VExpr) (σ : Subst) :
    (e.subst (Subst.lift σ)).inst a = e.subst (scons a σ) := by
  rw [VExpr.inst_eq, VExpr.subst_subst]
  apply congrArg (e.subst); funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Subst.comp, Subst.lift, scons_succ]
    rw [VExpr.lift, subst_liftN_eq]
    have h2 : (fun j => Subst.one a (liftVar 1 j 0) : Subst) = Subst.id := by
      funext j; simp only [Subst.one, Subst.id, liftVar, Nat.not_lt_zero, ite_false, Nat.add_comm 1 j]; rfl
    rw [h2]; exact VExpr.subst_id

theorem lift_eq_subst (e : VExpr) : e.lift = e.subst (fun i => .bvar (i + 1) : Subst) := by
  have h := subst_liftN_eq 1 e 0 Subst.id
  rw [VExpr.subst_id] at h
  refine h.trans (congrArg (e.subst) (funext fun i => ?_))
  simp [Subst.id, liftVar, Nat.add_comm]

theorem subst_lift_comm (e : VExpr) (σ : Subst) :
    e.lift.subst (Subst.lift σ) = (e.subst σ).lift := by
  rw [VExpr.lift, subst_liftN_eq, lift_eq_subst (e.subst σ)]
  have h := VExpr.subst_subst (e := e) (σ := σ) (σ' := (fun i => .bvar (i + 1) : Subst))
  rw [h]
  apply congrArg (e.subst); funext i
  change σ.lift (liftVar 1 i 0) = (σ i).subst (fun j => .bvar (j + 1) : Subst)
  rw [← lift_eq_subst (σ i)]
  simp only [liftVar, Nat.not_lt_zero, ite_false, Nat.add_comm 1 i]; rfl

theorem liftN_liftN_le (e : VExpr) (n m k : Nat) (hk : k ≤ n) :
    (e.liftN n 0).liftN m k = e.liftN (n + m) 0 := by
  suffices ∀ (e : VExpr) (j : Nat), (e.liftN n j).liftN m (j + k) = e.liftN (n + m) j from
    by simpa using this e 0
  intro e; induction e with
  | bvar i =>
    intro j; simp only [VExpr.liftN, liftVar]
    split
    · rename_i hi; rw [ite_eq_left (by omega)]
    · rename_i hi; rw [ite_eq_right (by omega)]; congr 1; omega
  | sort _ => intro _; rfl
  | const _ _ => intro _; rfl
  | app f b ihf ihb => intro j; simp only [VExpr.liftN, ihf, ihb]
  | lam A b ihA ihb =>
    intro j; simp only [VExpr.liftN, ihA, show j + k + 1 = j + 1 + k by omega, ihb]
  | forallE A b ihA ihb =>
    intro j; simp only [VExpr.liftN, ihA, show j + k + 1 = j + 1 + k by omega, ihb]
  | proj _ _ b ih => intro j; simp only [VExpr.liftN, ih]

theorem inst_liftN_succ (e a : VExpr) (n k : Nat) (hk : k ≤ n) :
    (e.liftN (n + 1) 0).inst a k = e.liftN n 0 := by
  suffices ∀ (e : VExpr) (j : Nat), (e.liftN (n + 1) j).inst a (j + k) = e.liftN n j from
    by simpa using this e 0
  intro e
  induction e with
  | bvar i =>
    intro j
    simp only [VExpr.liftN, VExpr.inst, liftVar, instVar]
    split
    · rename_i hi; rw [ite_eq_left (by omega)]
    · rename_i hi
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1; omega
  | sort _ => intro _; rfl
  | const _ _ => intro _; rfl
  | app f b ihf ihb => intro j; simp only [VExpr.liftN, VExpr.inst, ihf, ihb]
  | lam A b ihA ihb =>
    intro j; simp only [VExpr.liftN, VExpr.inst, ihA, show j + k + 1 = j + 1 + k by omega, ihb]
  | forallE A b ihA ihb =>
    intro j; simp only [VExpr.liftN, VExpr.inst, ihA, show j + k + 1 = j + 1 + k by omega, ihb]
  | proj _ _ b ih => intro j; simp only [VExpr.liftN, VExpr.inst, ih]

theorem subst_closedN_aux : ∀ {e : VExpr} {k : Nat}, e.ClosedN k →
    ∀ σ : Subst, (∀ i, i < k → σ i = .bvar i) → e.subst σ = e
  | .bvar i, k, hc, σ, hσ => by
    simp only [VExpr.ClosedN] at hc
    exact hσ i hc
  | .sort _, _, _, _, _ | .const .., _, _, _, _ => rfl
  | .app f a, k, hc, σ, hσ => by
    simp only [VExpr.ClosedN] at hc
    simp only [VExpr.subst, subst_closedN_aux hc.1 σ hσ, subst_closedN_aux hc.2 σ hσ]
  | .lam A b, k, hc, σ, hσ | .forallE A b, k, hc, σ, hσ => by
    simp only [VExpr.ClosedN] at hc
    have hA := subst_closedN_aux hc.1 σ hσ
    have hb := subst_closedN_aux hc.2 (Subst.lift σ) fun i hi => by
      cases i with
      | zero => rfl
      | succ i =>
        simp only [Subst.lift, hσ i (Nat.lt_of_succ_lt_succ hi), VExpr.lift, VExpr.liftN, liftVar]
        simp [Nat.add_comm 1 i]
    simp only [VExpr.subst, hA, hb]
  | .proj _ _ e, k, hc, σ, hσ => by
    simp only [VExpr.ClosedN] at hc
    simp only [VExpr.subst, subst_closedN_aux hc σ hσ]

theorem subst_closedN {e : VExpr} (hc : e.ClosedN) (σ : Subst) : e.subst σ = e :=
  subst_closedN_aux hc σ fun _ h => absurd h (Nat.not_lt_zero _)

theorem lit_closedN : ∀ n : Nat, (lit n).ClosedN
  | 0 => trivial
  | n + 1 => ⟨trivial, lit_closedN n⟩

/-! ### Parallel substitution and middle-term congruence for `BDefEq` -/

/-- Parallel substitution preserves `BDefEq natEnv`. -/
theorem bdefeq_subst {Δ Γ : List VExpr} {e₁ e₂ A : VExpr} (H : BDefEq natEnv Γ e₁ e₂ A) :
    ∀ {σ : Subst}, (∀ i T, Lookup Γ i T → BDefEq natEnv Δ (σ i) (σ i) (T.subst σ)) →
      BDefEq natEnv Δ (e₁.subst σ) (e₂.subst σ) (A.subst σ) := by
  induction H generalizing Δ with
  | bvar h => intro σ hσ; exact hσ _ _ h
  | symm _ ih => intro σ hσ; exact .symm (ih hσ)
  | trans _ _ ih₁ ih₂ => intro σ hσ; exact .trans (ih₁ hσ) (ih₂ hσ)
  | sortDF h1 h2 h3 h4 => intro σ _; exact .sortDF h1 h2 h3 h4
  | constDF h1 h2 h3 h4 h5 h6 =>
    intro σ _
    rw [subst_closedN (natEnv_ordered.closedC h1).instL]
    exact .constDF h1 h2 h3 h4 h5 h6
  | appDF _ _ ih₁ ih₂ =>
    intro σ hσ
    rw [subst_inst_eq, ← subst_lift_eq]
    exact .appDF (ih₁ hσ) (ih₂ hσ)
  | @lamDF Γ A A' u b b' B _ _ ih₁ ih₂ =>
    intro σ hσ
    refine .lamDF (ih₁ hσ) (ih₂ (Δ := A.subst σ :: Δ) (σ := Subst.lift σ) fun i T hl => ?_)
    cases hl with
    | zero => simp only [Subst.lift, subst_lift_comm]; exact .bvar .zero
    | succ hl => simp only [Subst.lift, subst_lift_comm]; exact (hσ _ _ hl).weak natEnv_ordered
  | @forallEDF Γ A A' u b b' v _ _ h1 h2 h3 h4 ih₁ ih₂ =>
    intro σ hσ
    refine .forallEDF (ih₁ hσ) (ih₂ (Δ := A.subst σ :: Δ) (σ := Subst.lift σ) fun i T hl => ?_)
      h1 h2 h3 h4
    cases hl with
    | zero => simp only [Subst.lift, subst_lift_comm]; exact .bvar .zero
    | succ hl => simp only [Subst.lift, subst_lift_comm]; exact (hσ _ _ hl).weak natEnv_ordered
  | defeqDF _ _ ih₁ ih₂ => intro σ hσ; exact .defeqDF (ih₁ hσ) (ih₂ hσ)
  | @beta A Γ e B e' _ _ ih₁ ih₂ =>
    intro σ hσ
    rw [subst_inst_eq, subst_inst_eq, ← subst_lift_eq, ← subst_lift_eq]
    refine .beta (ih₁ (Δ := A.subst σ :: Δ) (σ := Subst.lift σ) fun i T hl => ?_) (ih₂ hσ)
    cases hl with
    | zero => simp only [Subst.lift, subst_lift_comm]; exact .bvar .zero
    | succ hl => simp only [Subst.lift, subst_lift_comm]; exact (hσ _ _ hl).weak natEnv_ordered
  | @eta Γ e A B _ ih =>
    intro σ hσ
    have h := BDefEq.eta (ih hσ)
    simp only [VExpr.subst]
    rwa [subst_lift_comm]
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ => intro σ hσ; exact .proofIrrel (ih₁ hσ) (ih₂ hσ) (ih₃ hσ)
  | extra h1 h2 h3 h4 =>
    intro σ _
    have ⟨⟨hA1, _⟩, hA2, hA3⟩ := natEnv_ordered.closed.2 h1
    rw [subst_closedN hA1.instL, subst_closedN hA2.instL, subst_closedN hA3.instL]
    exact .extra h1 h2 h3 h4

/-- Context conversion at the head of a context. -/
theorem bdefeq_ctx_conv {Δ : List VExpr} {A₁ A₂ e₁ e₂ B : VExpr} {u : VLevel}
    (hA : BDefEq natEnv Δ A₁ A₂ (.sort u)) (H : BDefEq natEnv (A₁ :: Δ) e₁ e₂ B) :
    BDefEq natEnv (A₂ :: Δ) e₁ e₂ B := by
  have h := bdefeq_subst H (Δ := A₂ :: Δ) (σ := Subst.id) fun i T hl => by
    rw [VExpr.subst_id]
    cases hl with
    | zero => exact .defeqDF (hA.weak natEnv_ordered).symm (.bvar .zero)
    | succ hl => exact .bvar (.succ hl)
  rwa [VExpr.subst_id, VExpr.subst_id, VExpr.subst_id] at h

/-- Symmetric middle-term congruence: `t₁ : T₁` and `t₂ : T₂` meet at a common middle term `m`. -/
def MidEq (Δ : List VExpr) (T₁ T₂ t₁ t₂ : VExpr) : Prop :=
  ∃ m, BDefEq natEnv Δ t₁ m T₁ ∧ BDefEq natEnv Δ m t₂ T₂

theorem MidEq.symm {Δ T₁ T₂ t₁ t₂} : MidEq Δ T₁ T₂ t₁ t₂ → MidEq Δ T₂ T₁ t₂ t₁
  | ⟨m, h1, h2⟩ => ⟨m, h2.symm, h1.symm⟩

theorem MidEq.congr_left {Δ T₁ T₂ t₁' t₁ t₂} (ht : BDefEq natEnv Δ t₁' t₁ T₁) :
    MidEq Δ T₁ T₂ t₁ t₂ → MidEq Δ T₁ T₂ t₁' t₂
  | ⟨m, h1, h2⟩ => ⟨m, ht.trans h1, h2⟩

theorem MidEq.congr_right {Δ T₁ T₂ t₁ t₂ t₂'} (ht : BDefEq natEnv Δ t₂ t₂' T₂) :
    MidEq Δ T₁ T₂ t₁ t₂ → MidEq Δ T₁ T₂ t₁ t₂'
  | ⟨m, h1, h2⟩ => ⟨m, h1, h2.trans ht⟩

theorem MidEq.refl_left {Δ T₁ T₂ t₁ t₂} : MidEq Δ T₁ T₂ t₁ t₂ → BDefEq natEnv Δ t₁ t₁ T₁
  | ⟨_, h1, _⟩ => h1.trans h1.symm

theorem MidEq.refl_right {Δ T₁ T₂ t₁ t₂} : MidEq Δ T₁ T₂ t₁ t₂ → BDefEq natEnv Δ t₂ t₂ T₂
  | ⟨_, _, h2⟩ => h2.symm.trans h2

theorem MidEq.eq_defeq {Δ T t₁ t₂} : MidEq Δ T T t₁ t₂ → BDefEq natEnv Δ t₁ t₂ T
  | ⟨_, h1, h2⟩ => h1.trans h2

theorem MidEq.of_defeq {Δ T t₁ t₂} (h : BDefEq natEnv Δ t₁ t₂ T) : MidEq Δ T T t₁ t₂ :=
  ⟨t₂, h, h.symm.trans h⟩

theorem MidEq.weak {Δ B T₁ T₂ t₁ t₂} :
    MidEq Δ T₁ T₂ t₁ t₂ → MidEq (B :: Δ) T₁.lift T₂.lift t₁.lift t₂.lift
  | ⟨m, h1, h2⟩ => ⟨m.lift, h1.weak natEnv_ordered, h2.weak natEnv_ordered⟩

def MSubstEq (Δ Γ : List VExpr) (σ₁ σ₂ : Subst) : Prop :=
  ∀ i T, Lookup Γ i T → MidEq Δ (T.subst σ₁) (T.subst σ₂) (σ₁ i) (σ₂ i)

theorem MSubstEq.symm {Δ Γ σ₁ σ₂} (h : MSubstEq Δ Γ σ₁ σ₂) : MSubstEq Δ Γ σ₂ σ₁ :=
  fun i T hl => (h i T hl).symm

theorem MSubstEq.left_ok {Δ Γ σ₁ σ₂} (h : MSubstEq Δ Γ σ₁ σ₂) :
    ∀ i T, Lookup Γ i T → BDefEq natEnv Δ (σ₁ i) (σ₁ i) (T.subst σ₁) :=
  fun i T hl => (h i T hl).refl_left

theorem MSubstEq.right_ok {Δ Γ σ₁ σ₂} (h : MSubstEq Δ Γ σ₁ σ₂) :
    ∀ i T, Lookup Γ i T → BDefEq natEnv Δ (σ₂ i) (σ₂ i) (T.subst σ₂) :=
  fun i T hl => (h i T hl).refl_right

theorem MSubstEq.refl_left {Δ Γ σ₁ σ₂} (h : MSubstEq Δ Γ σ₁ σ₂) : MSubstEq Δ Γ σ₁ σ₁ :=
  fun i T hl => .of_defeq (h.left_ok i T hl)

theorem MSubstEq.lift {Δ Γ σ₁ σ₂ A} {u : VLevel} (h : MSubstEq Δ Γ σ₁ σ₂)
    (hA : BDefEq natEnv Δ (A.subst σ₁) (A.subst σ₂) (.sort u)) :
    MSubstEq (A.subst σ₁ :: Δ) (A :: Γ) (Subst.lift σ₁) (Subst.lift σ₂) := by
  intro i T hl
  cases hl with
  | zero =>
    simp only [Subst.lift, subst_lift_comm]
    exact ⟨.bvar 0, .bvar .zero, .defeqDF (hA.weak natEnv_ordered) (.bvar .zero)⟩
  | succ hl =>
    simp only [Subst.lift, subst_lift_comm]
    exact (h _ _ hl).weak

theorem MSubstEq.scons {Δ Γ σ₁ σ₂ A a₁ a₂} (h : MSubstEq Δ Γ σ₁ σ₂)
    (ha : MidEq Δ (A.subst σ₁) (A.subst σ₂) a₁ a₂) :
    MSubstEq Δ (A :: Γ) (scons a₁ σ₁) (scons a₂ σ₂) := by
  intro i T hl
  cases hl with
  | zero => simp only [scons_zero, subst_lift_scons]; exact ha
  | succ hl => simp only [scons_succ, subst_lift_scons]; exact h _ _ hl

/-- Parallel substitution congruence for `BDefEq natEnv`, via `MidEq`. -/
theorem bdefeq_subst_congr {Δ Γ : List VExpr} {e₁ e₂ A : VExpr} (H : BDefEq natEnv Γ e₁ e₂ A) :
    ∀ {σ₁ σ₂ : Subst}, MSubstEq Δ Γ σ₁ σ₂ →
      MidEq Δ (A.subst σ₁) (A.subst σ₂) (e₁.subst σ₁) (e₂.subst σ₂) := by
  induction H generalizing Δ with
  | bvar h => intro σ₁ σ₂ hσ; exact hσ _ _ h
  | symm H ih =>
    intro σ₁ σ₂ hσ
    exact ((ih hσ).congr_left (bdefeq_subst H hσ.left_ok).symm).congr_right
      (bdefeq_subst H hσ.right_ok).symm
  | trans H₁ _ _ ih₂ =>
    intro σ₁ σ₂ hσ
    exact (ih₂ hσ).congr_left (bdefeq_subst H₁ hσ.left_ok)
  | sortDF h1 h2 h3 h4 =>
    intro σ₁ σ₂ _
    exact .of_defeq (.sortDF h1 h2 h3 h4)
  | constDF h1 h2 h3 h4 h5 h6 =>
    intro σ₁ σ₂ _
    rw [subst_closedN (natEnv_ordered.closedC h1).instL,
      subst_closedN (natEnv_ordered.closedC h1).instL]
    exact .of_defeq (.constDF h1 h2 h3 h4 h5 h6)
  | @appDF Γ f f' A B a a' H₁ H₂ ih₁ ih₂ =>
    intro σ₁ σ₂ hσ
    obtain ⟨g, hg1, hg2⟩ := ih₁ hσ
    obtain ⟨c, hc1, hc2⟩ := ih₂ hσ
    have hg2' : BDefEq natEnv Δ g (f.subst σ₂) ((VExpr.forallE A B).subst σ₂) :=
      hg2.trans (bdefeq_subst H₁ hσ.right_ok).symm
    have hc2' : BDefEq natEnv Δ c (a.subst σ₂) (A.subst σ₂) :=
      hc2.trans (bdefeq_subst H₂ hσ.right_ok).symm
    have hL : BDefEq natEnv Δ ((VExpr.app f a).subst σ₁) (.app g c) ((B.inst a).subst σ₁) := by
      rw [subst_inst_eq, ← subst_lift_eq]
      exact .appDF hg1 hc1
    have hR0 : BDefEq natEnv Δ ((VExpr.app f a).subst σ₂) (.app g c) ((B.inst a).subst σ₂) := by
      rw [subst_inst_eq, ← subst_lift_eq]
      exact .appDF hg2'.symm hc2'.symm
    have hR : BDefEq natEnv Δ (.app g c) ((VExpr.app f' a').subst σ₂) ((B.inst a).subst σ₂) :=
      hR0.symm.trans (bdefeq_subst (BDefEq.appDF H₁ H₂) hσ.right_ok)
    exact ⟨.app g c, hL, hR⟩
  | @lamDF Γ A A' u b b' B H₁ H₂ ih₁ ih₂ =>
    intro σ₁ σ₂ hσ
    have hAA' : BDefEq natEnv Δ (A.subst σ₁) (A'.subst σ₂) (.sort u) := (ih₁ hσ).eq_defeq
    have hA : BDefEq natEnv Δ (A.subst σ₁) (A.subst σ₂) (.sort u) :=
      hAA'.trans (bdefeq_subst H₁ hσ.right_ok).symm
    obtain ⟨m, hm1, hm2⟩ := ih₂ (hσ.lift hA)
    have hm2' : BDefEq natEnv (A.subst σ₂ :: Δ) m (b'.subst (Subst.lift σ₂))
        (B.subst (Subst.lift σ₂)) := bdefeq_ctx_conv hA hm2
    exact ⟨.lam (A.subst σ₂) m, .lamDF hA hm1, .lamDF (bdefeq_subst H₁ hσ.right_ok) hm2'⟩
  | @forallEDF Γ A A' u b b' v H₁ H₂ h1 h2 h3 h4 ih₁ ih₂ =>
    intro σ₁ σ₂ hσ
    have hAA' : BDefEq natEnv Δ (A.subst σ₁) (A'.subst σ₂) (.sort u) := (ih₁ hσ).eq_defeq
    have hA : BDefEq natEnv Δ (A.subst σ₁) (A.subst σ₂) (.sort u) :=
      hAA'.trans (bdefeq_subst H₁ hσ.right_ok).symm
    have hb : BDefEq natEnv (A.subst σ₁ :: Δ) (b.subst (Subst.lift σ₁))
        (b'.subst (Subst.lift σ₂)) (.sort v) := (ih₂ (hσ.lift hA)).eq_defeq
    exact .of_defeq (.forallEDF hAA' hb h1 h2 h3 h4)
  | @defeqDF Γ A B u e₁ e₂ H₁ H₂ _ ih₂ =>
    intro σ₁ σ₂ hσ
    obtain ⟨m, hm1, hm2⟩ := ih₂ hσ
    exact ⟨m, .defeqDF (bdefeq_subst H₁ hσ.left_ok) hm1, .defeqDF (bdefeq_subst H₁ hσ.right_ok) hm2⟩
  | @beta A Γ e B e' H₁ H₂ ih₁ ih₂ =>
    intro σ₁ σ₂ hσ
    have h' := ih₁ (hσ.scons (ih₂ hσ))
    rw [← subst_inst_eq, ← subst_inst_eq, ← subst_inst_eq, ← subst_inst_eq] at h'
    exact h'.congr_left (bdefeq_subst (BDefEq.beta H₁ H₂) hσ.left_ok)
  | @eta Γ e A B H ih =>
    intro σ₁ σ₂ hσ
    exact (ih hσ).congr_left (bdefeq_subst (BDefEq.eta H) hσ.left_ok)
  | @proofIrrel Γ p h h' H₁ H₂ H₃ ih₁ _ _ =>
    intro σ₁ σ₂ hσ
    have hp : BDefEq natEnv Δ (p.subst σ₁) (p.subst σ₂) (.sort .zero) := (ih₁ hσ).eq_defeq
    have h1 := bdefeq_subst H₂ hσ.left_ok
    have h2 := bdefeq_subst H₃ hσ.right_ok
    exact ⟨h'.subst σ₂, .proofIrrel (bdefeq_subst H₁ hσ.left_ok) h1 (.defeqDF hp.symm h2), h2⟩
  | extra h1 h2 h3 h4 =>
    intro σ₁ σ₂ _
    have ⟨⟨hA1, _⟩, hA2, hA3⟩ := natEnv_ordered.closed.2 h1
    simp only [subst_closedN hA1.instL, subst_closedN hA2.instL, subst_closedN hA3.instL]
    exact .of_defeq (.extra h1 h2 h3 h4)

/-! ### Level-value equivalence (for `Type 1` Pi-domains like `Nat → .sort l`) -/

def EqLWF : VExpr → VExpr → Prop
  | .bvar i, .bvar j => i = j
  | .sort l₁, .sort l₂ => l₁.WF 0 ∧ l₂.WF 0 ∧ l₁.eval [] = l₂.eval []
  | .const c₁ ls₁, .const c₂ ls₂ =>
    c₁ = c₂ ∧ List.Forall₂ (fun l₁ l₂ => l₁.WF 0 ∧ l₂.WF 0 ∧ l₁.eval [] = l₂.eval []) ls₁ ls₂
  | .app f₁ a₁, .app f₂ a₂ => EqLWF f₁ f₂ ∧ EqLWF a₁ a₂
  | .lam A₁ b₁, .lam A₂ b₂ => EqLWF A₁ A₂ ∧ EqLWF b₁ b₂
  | .forallE A₁ B₁, .forallE A₂ B₂ => EqLWF A₁ A₂ ∧ EqLWF B₁ B₂
  | .proj n₁ i₁ e₁, .proj n₂ i₂ e₂ => n₁ = n₂ ∧ i₁ = i₂ ∧ EqLWF e₁ e₂
  | _, _ => False

theorem EqLWF.symm : ∀ {e₁ e₂ : VExpr}, EqLWF e₁ e₂ → EqLWF e₂ e₁
  | .bvar _, .bvar _, h => Eq.symm h
  | .sort _, .sort _, ⟨w1, w2, h⟩ => ⟨w2, w1, Eq.symm h⟩
  | .const _ _, .const _ _, ⟨hc, hl⟩ =>
    ⟨Eq.symm hc, by
      induction hl with
      | nil => exact .nil
      | cons h _ ih => exact .cons ⟨h.2.1, h.1, Eq.symm h.2.2⟩ ih⟩
  | .app _ _, .app _ _, ⟨h1, h2⟩ => ⟨EqLWF.symm h1, EqLWF.symm h2⟩
  | .lam _ _, .lam _ _, ⟨h1, h2⟩ => ⟨EqLWF.symm h1, EqLWF.symm h2⟩
  | .forallE _ _, .forallE _ _, ⟨h1, h2⟩ => ⟨EqLWF.symm h1, EqLWF.symm h2⟩
  | .proj _ _ _, .proj _ _ _, ⟨h1, h2, h3⟩ => ⟨Eq.symm h1, Eq.symm h2, EqLWF.symm h3⟩

theorem EqLWF.trans : ∀ {e₁ e₂ e₃ : VExpr}, EqLWF e₁ e₂ → EqLWF e₂ e₃ → EqLWF e₁ e₃
  | .bvar _, .bvar _, .bvar _, h1, h2 => Eq.trans h1 h2
  | .sort _, .sort _, .sort _, ⟨w1, _, h1⟩, ⟨_, w3, h2⟩ => ⟨w1, w3, Eq.trans h1 h2⟩
  | .const _ _, .const _ _, .const _ ls₃, ⟨hc1, hl1⟩, ⟨hc2, hl2⟩ =>
    ⟨Eq.trans hc1 hc2, by
      induction hl1 generalizing ls₃ with
      | nil => cases hl2; exact .nil
      | cons h _ ih => cases hl2 with | cons h' hs' => exact .cons ⟨h.1, h'.2.1, Eq.trans h.2.2 h'.2.2⟩ (ih (ls₃ := _) hs')⟩
  | .app _ _, .app _ _, .app _ _, ⟨a1, b1⟩, ⟨a2, b2⟩ => ⟨EqLWF.trans a1 a2, EqLWF.trans b1 b2⟩
  | .lam _ _, .lam _ _, .lam _ _, ⟨a1, b1⟩, ⟨a2, b2⟩ => ⟨EqLWF.trans a1 a2, EqLWF.trans b1 b2⟩
  | .forallE _ _, .forallE _ _, .forallE _ _, ⟨a1, b1⟩, ⟨a2, b2⟩ =>
    ⟨EqLWF.trans a1 a2, EqLWF.trans b1 b2⟩
  | .proj _ _ _, .proj _ _ _, .proj _ _ _, ⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩ =>
    ⟨Eq.trans a1 a2, Eq.trans b1 b2, EqLWF.trans c1 c2⟩

/-! ### The glued universe in `ZS` -/

/-- Membership in `S` is invariant under `BDefEq natEnv Δ _ _ A`. -/
def GInv (Δ : List VExpr) (A : VExpr) (S : ZS) : Prop :=
  ∀ t₁ t₂ s, BDefEq natEnv Δ t₁ t₂ A → gmk t₁ s ∈ S → gmk t₂ s ∈ S

/-- Full closure for small types (`Prop`, `Type 0`): all elements are `gmk t s` with
`BDefEq Δ t t A`, and `GInv Δ A S` holds. -/
def GClosed (Δ : List VExpr) (A : VExpr) (S : ZS) : Prop :=
  (∀ p ∈ S, ∃ t s, p = gmk t s ∧ BDefEq natEnv Δ t t A) ∧ GInv Δ A S

theorem GClosed.empty (Δ A) : GClosed Δ A empty :=
  ⟨fun _ h => absurd h (not_mem_empty _), fun _ _ _ _ h => absurd h (not_mem_empty _)⟩

theorem GClosed.defeq {Δ A₁ A₂ S} {u : VLevel} (hA : BDefEq natEnv Δ A₁ A₂ (.sort u))
    (hS : GClosed Δ A₁ S) : GClosed Δ A₂ S :=
  ⟨fun p hp => let ⟨t, s, e, ht⟩ := hS.1 p hp; ⟨t, s, e, .defeqDF hA ht⟩,
   fun t₁ t₂ s ht => hS.2 t₁ t₂ s (.defeqDF hA.symm ht)⟩

theorem GInv.defeq {Δ A₁ A₂ S} {u : VLevel} (hA : BDefEq natEnv Δ A₁ A₂ (.sort u))
    (hS : GInv Δ A₁ S) : GInv Δ A₂ S :=
  fun t₁ t₂ s ht => hS t₁ t₂ s (.defeqDF hA.symm ht)

/-- The set of semantic components `{ gSem p | p ∈ S }`. -/
noncomputable def gSems (S : ZS) : ZS :=
  ofFn fun i : S.Idx => gSem (S.elt i)

theorem mem_gSems {S s : ZS} : s ∈ gSems S ↔ ∃ p ∈ S, s = gSem p := by
  rw [gSems, mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨S.elt i, elt_mem _ _, rfl⟩
  · rintro ⟨p, hp, rfl⟩; obtain ⟨i, rfl⟩ := mem_iff.1 hp; exact ⟨i, rfl⟩

theorem ksnd_mem_V0 {p : ZS} (hp : p ∈ V0) : ksnd p ∈ V0 := by
  by_cases hk : ∃ a b, p = kpair a b
  · obtain ⟨a, b, rfl⟩ := hk
    rw [ksnd_kpair]
    exact V0_trans (V0_trans hp (mem_pair.2 (.inr rfl))) (mem_pair.2 (.inr rfl))
  · rw [ksnd, dite_eq_right hk]; exact empty_mem_V0

theorem gSems_mem_V0 {S : ZS} (hS : S ∈ V0) : gSems S ∈ V0 := by
  obtain ⟨α, f, hf⟩ := small_of_mem hS
  refine mem_V0_of (fun s hs => ?_) ⟨α, fun a => gSem (f a), fun s => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_gSems.1 hs
    exact ksnd_mem_V0 (V0_trans hS hp)
  · rw [mem_gSems]
    constructor
    · rintro ⟨p, hp, rfl⟩; obtain ⟨a, rfl⟩ := (hf p).1 hp; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨f a, (hf _).2 ⟨a, rfl⟩, rfl⟩

/-- Glued proofs of a proposition `P` in `Δ`: `{ gmk e empty | BDefEq natEnv Δ e e P }`. -/
noncomputable def gProofs (Δ : List VExpr) (P : VExpr) : ZS :=
  sep (lam omega fun _ => single empty) fun p =>
    ∃ e, p = gmk e empty ∧ BDefEq natEnv Δ e e P

theorem mem_gProofs {Δ : List VExpr} {P : VExpr} {p : ZS} :
    p ∈ gProofs Δ P ↔ ∃ e, p = gmk e empty ∧ BDefEq natEnv Δ e e P := by
  rw [gProofs, mem_sep, mem_lam]
  constructor
  · exact And.right
  · rintro ⟨e, rfl, he⟩
    exact ⟨⟨gCode e, gCode_mem_omega e, empty, mem_single.2 rfl, rfl⟩, e, rfl, he⟩

theorem gProofs_mem_V0 (Δ : List VExpr) (P : VExpr) : gProofs Δ P ∈ V0 :=
  sep_mem_V0 (lam_mem_V0 omega_mem_V0 fun _ _ => single_mem_V0 empty_mem_V0) _

theorem gProofs_closed (Δ : List VExpr) (P : VExpr) : GClosed Δ P (gProofs Δ P) :=
  ⟨fun p hp => let ⟨e, eq, he⟩ := mem_gProofs.1 hp; ⟨e, empty, eq, he⟩,
   fun t₁ t₂ s ht h1 => by
     obtain ⟨e, eq, _⟩ := mem_gProofs.1 h1
     obtain ⟨_, rfl⟩ := gmk_inj eq
     exact mem_gProofs.2 ⟨t₂, rfl, ht.symm.trans ht⟩⟩

theorem gProofs_congr {Δ : List VExpr} {P₁ P₂ : VExpr} {u : VLevel}
    (h : BDefEq natEnv Δ P₁ P₂ (.sort u)) : gProofs Δ P₁ = gProofs Δ P₂ :=
  ext fun p => by
    simp only [mem_gProofs]
    exact ⟨fun ⟨e, eq, he⟩ => ⟨e, eq, .defeqDF h he⟩,
      fun ⟨e, eq, he⟩ => ⟨e, eq, .defeqDF h.symm he⟩⟩

theorem gProofs_eq_empty_of_not_thm {Δ : List VExpr} {P : VExpr}
    (h : ¬Thm (bounded natEnv) Δ P) : gProofs Δ P = empty :=
  ext fun p => by
    simp only [mem_gProofs, not_mem_empty, iff_false]
    rintro ⟨e, _, he⟩; exact h ⟨e, he⟩

/-- Glued `Prop` universe `gPropU Δ`: `{ gmk P S | BDefEq Δ P P Prop ∧ (S = empty ∨ S = gProofs Δ P) }`. -/
noncomputable def gPropU (Δ : List VExpr) : ZS :=
  ofFn fun a : {p : ULift.{1} VExpr × Bool // BDefEq natEnv Δ p.1.down p.1.down (.sort .zero)} =>
    gmk a.1.1.down (if a.1.2 then gProofs Δ a.1.1.down else empty)

theorem mem_gPropU {Δ : List VExpr} {p : ZS} :
    p ∈ gPropU Δ ↔ ∃ P S, p = gmk P S ∧ BDefEq natEnv Δ P P (.sort .zero) ∧
      (S = empty ∨ S = gProofs Δ P) := by
  rw [gPropU, mem_ofFn]
  constructor
  · rintro ⟨⟨⟨⟨P⟩, b⟩, hP⟩, rfl⟩
    cases b
    · exact ⟨P, empty, rfl, hP, .inl rfl⟩
    · exact ⟨P, gProofs Δ P, rfl, hP, .inr rfl⟩
  · rintro ⟨P, S, rfl, hP, rfl | rfl⟩
    · exact ⟨⟨⟨⟨P⟩, false⟩, hP⟩, rfl⟩
    · exact ⟨⟨⟨⟨P⟩, true⟩, hP⟩, rfl⟩

theorem gPropU_mem_V0 (Δ : List VExpr) : gPropU Δ ∈ V0 := by
  refine mem_V0_of (fun p hp => ?_)
    ⟨{q : VExpr × Bool // BDefEq natEnv Δ q.1 q.1 (.sort .zero)},
     fun a => gmk a.1.1 (if a.1.2 then gProofs Δ a.1.1 else empty), fun p => ?_⟩
  · obtain ⟨P, S, rfl, _, rfl | rfl⟩ := mem_gPropU.1 hp
    · exact gmk_mem_V0 empty_mem_V0
    · exact gmk_mem_V0 (gProofs_mem_V0 Δ P)
  · rw [mem_gPropU]
    constructor
    · rintro ⟨P, S, rfl, hP, rfl | rfl⟩
      · exact ⟨⟨(P, false), hP⟩, rfl⟩
      · exact ⟨⟨(P, true), hP⟩, rfl⟩
    · rintro ⟨⟨⟨P, b⟩, hP⟩, rfl⟩
      cases b
      · exact ⟨P, empty, rfl, hP, .inl rfl⟩
      · exact ⟨P, gProofs Δ P, rfl, hP, .inr rfl⟩

theorem bdefeq_prop_of_zero_level {Δ : List VExpr} {P₁ P₂ : VExpr} {l : VLevel}
    (hl : l.WF 0) (he : l.eval [] = 0) (h : BDefEq natEnv Δ P₁ P₂ (.sort l)) :
    BDefEq natEnv Δ P₁ P₂ (.sort .zero) :=
  .defeqDF (.sortDF hl trivial (vlevel_equiv_of_eval hl trivial he) he) h

theorem gPropU_closed (Δ : List VExpr) : GClosed Δ (.sort .zero) (gPropU Δ) :=
  ⟨fun p hp => let ⟨P, S, eq, hP, _⟩ := mem_gPropU.1 hp; ⟨P, S, eq, hP⟩,
   fun P₁ P₂ S hP h1 => by
     obtain ⟨P', S', eq, _, hS⟩ := mem_gPropU.1 h1
     obtain ⟨rfl, rfl⟩ := gmk_inj eq
     refine mem_gPropU.2 ⟨P₂, S, rfl, hP.symm.trans hP, ?_⟩
     rcases hS with rfl | rfl
     · exact .inl rfl
     · exact .inr (gProofs_congr hP)⟩

theorem gPropU_inv_level (Δ : List VExpr) {l : VLevel} (hl : l.WF 0) (he : l.eval [] = 0) :
    GInv Δ (.sort l) (gPropU Δ) :=
  fun P₁ P₂ S hP h1 => (gPropU_closed Δ).2 P₁ P₂ S (bdefeq_prop_of_zero_level hl he hP) h1

theorem gPropU_elem_closed {Δ : List VExpr} {P : VExpr} {S : ZS} (h : gmk P S ∈ gPropU Δ) :
    GClosed Δ P S := by
  obtain ⟨P', S', eq, _, hS⟩ := mem_gPropU.1 h
  obtain ⟨rfl, rfl⟩ := gmk_inj eq
  rcases hS with rfl | rfl
  · exact GClosed.empty Δ P
  · exact gProofs_closed Δ P

theorem gPropU_elem_mem_V0 {Δ : List VExpr} {P : VExpr} {S : ZS} (h : gmk P S ∈ gPropU Δ) :
    S ∈ V0 := by
  obtain ⟨P', S', eq, _, hS⟩ := mem_gPropU.1 h
  obtain ⟨rfl, rfl⟩ := gmk_inj eq
  rcases hS with rfl | rfl
  · exact empty_mem_V0
  · exact gProofs_mem_V0 Δ P

theorem gPropU_proof_sem_empty {Δ : List VExpr} {P : VExpr} {S : ZS} (h : gmk P S ∈ gPropU Δ)
    {t : VExpr} {s : ZS} (ht : gmk t s ∈ S) : s = empty := by
  obtain ⟨P', S', eq, _, hS⟩ := mem_gPropU.1 h
  obtain ⟨rfl, rfl⟩ := gmk_inj eq
  rcases hS with rfl | rfl
  · exact absurd ht (not_mem_empty _)
  · obtain ⟨e, eq', _⟩ := mem_gProofs.1 ht
    exact (gmk_inj eq').2

theorem gSems_mem_two_of_gPropU {Δ : List VExpr} {P : VExpr} {S : ZS}
    (h : gmk P S ∈ gPropU Δ) : gSems S ∈ two := by
  obtain ⟨P', S', eq, _, hS⟩ := mem_gPropU.1 h
  obtain ⟨rfl, rfl⟩ := gmk_inj eq
  rcases hS with rfl | rfl
  · refine mem_two.2 (.inl (ext fun s => ?_))
    simp [mem_gSems]
  · by_cases hne : ∃ p, p ∈ gProofs Δ P
    · refine mem_two.2 (.inr (ext fun s => ?_))
      rw [mem_gSems, mem_single]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨e, rfl, _⟩ := mem_gProofs.1 hp
        exact gSem_gmk e empty
      · rintro rfl
        obtain ⟨p, hp⟩ := hne
        obtain ⟨e, rfl, _⟩ := mem_gProofs.1 hp
        exact ⟨gmk e empty, hp, (gSem_gmk e empty).symm⟩
    · refine mem_two.2 (.inl (ext fun s => ?_))
      simp only [mem_gSems, not_mem_empty, iff_false]
      rintro ⟨p, hp, _⟩; exact hne ⟨p, hp⟩

/-- Glued `Type 0` universe `gTypeU Δ`: pairs `gmk A S` typed at some level `l` with `l.eval [] = 1`,
with `S ∈ V0` and `GClosed Δ A S`. Accepting any `l` with `l.eval [] = 1` handles both
`sortDF` (`.succ l`) and `forallEDF` (`.imax u v`). -/
noncomputable def gTypeU (Δ : List VExpr) : ZS :=
  sep (lam omega fun _ => V0) fun p =>
    ∃ A S, p = gmk A S ∧
      (∃ l : VLevel, l.WF 0 ∧ l.eval [] = 1 ∧ BDefEq natEnv Δ A A (.sort l)) ∧
      S ∈ V0 ∧ GClosed Δ A S

theorem mem_gTypeU {Δ : List VExpr} {p : ZS} :
    p ∈ gTypeU Δ ↔ ∃ A S, p = gmk A S ∧
      (∃ l : VLevel, l.WF 0 ∧ l.eval [] = 1 ∧ BDefEq natEnv Δ A A (.sort l)) ∧
      S ∈ V0 ∧ GClosed Δ A S := by
  rw [gTypeU, mem_sep, mem_lam]
  constructor
  · exact And.right
  · rintro ⟨A, S, rfl, hA, hSV, hC⟩
    exact ⟨⟨gCode A, gCode_mem_omega A, S, hSV, rfl⟩, A, S, rfl, hA, hSV, hC⟩

theorem gTypeU_inv_level (Δ : List VExpr) {l : VLevel} (hl : l.WF 0) (he : l.eval [] = 1) :
    GInv Δ (.sort l) (gTypeU Δ) := by
  intro A₁ A₂ S hA h1
  obtain ⟨A', S', eq, _, hSV, hC⟩ := mem_gTypeU.1 h1
  obtain ⟨rfl, rfl⟩ := gmk_inj eq
  exact mem_gTypeU.2 ⟨A₂, S, rfl, ⟨l, hl, he, hA.symm.trans hA⟩, hSV, hC.defeq hA⟩

theorem V0_not_mem_V0 : ¬(V0 ∈ V0) := by
  intro hV
  let R : ZS := sep V0 fun x => ¬(x ∈ x)
  have hRV : R ∈ V0 := sep_mem_V0 hV _
  have hmem : R ∈ R ↔ R ∈ V0 ∧ ¬(R ∈ R) := mem_sep
  by_cases h : R ∈ R
  · exact (hmem.1 h).2 h
  · exact h (hmem.2 ⟨hRV, h⟩)

theorem gTypeU_not_mem_V0 (Δ : List VExpr) : ¬(gTypeU Δ ∈ V0) := by
  intro hG
  have hU : gSems (sUnion (gSems (gTypeU Δ))) ∈ V0 :=
    gSems_mem_V0 (sUnion_mem_V0 (gSems_mem_V0 hG))
  refine V0_not_mem_V0 (sub_mem_V0 hU fun x hx => ?_)
  let Sx : ZS := sep (lam omega fun _ => single x) fun p =>
    ∃ t, p = gmk t x ∧ BDefEq natEnv Δ t zero nat
  have hSx_mem : ∀ p, p ∈ Sx ↔ ∃ t, p = gmk t x ∧ BDefEq natEnv Δ t zero nat := fun p => by
    rw [mem_sep, mem_lam]
    exact ⟨And.right, fun ⟨t, eq, ht⟩ =>
      ⟨⟨gCode t, gCode_mem_omega t, x, mem_single.2 rfl, eq⟩, t, eq, ht⟩⟩
  have hSx_V0 : Sx ∈ V0 :=
    sep_mem_V0 (lam_mem_V0 omega_mem_V0 fun _ _ => single_mem_V0 hx) _
  have hSx_C : GClosed Δ nat Sx :=
    ⟨fun p hp => let ⟨t, eq, ht⟩ := (hSx_mem p).1 hp; ⟨t, x, eq, ht.trans ht.symm⟩,
     fun t₁ t₂ s ht h1 => by
       obtain ⟨t', eq, h0⟩ := (hSx_mem _).1 h1
       obtain ⟨rfl, rfl⟩ := gmk_inj eq
       exact (hSx_mem _).2 ⟨t₂, rfl, ht.symm.trans h0⟩⟩
  have hnatT : BDefEq natEnv Δ nat nat (.sort (.succ .zero)) := hasNat_natEnv.bnatT
  have hzeroT : BDefEq natEnv Δ zero zero nat := hasNat_natEnv.bzeroT
  have h1 : gmk nat Sx ∈ gTypeU Δ :=
    mem_gTypeU.2 ⟨nat, Sx, rfl, ⟨.succ .zero, trivial, rfl, hnatT⟩, hSx_V0, hSx_C⟩
  have h2 : Sx ∈ gSems (gTypeU Δ) := mem_gSems.2 ⟨gmk nat Sx, h1, (gSem_gmk _ _).symm⟩
  have h3 : gmk zero x ∈ sUnion (gSems (gTypeU Δ)) :=
    mem_sUnion.2 ⟨Sx, h2, (hSx_mem _).2 ⟨zero, rfl, hzeroT⟩⟩
  exact mem_gSems.2 ⟨gmk zero x, h3, (gSem_gmk _ _).symm⟩

noncomputable def guniv (Δ : List VExpr) : Nat → ZS
  | 0 => gPropU Δ
  | 1 => gTypeU Δ
  | _ => empty

theorem guniv_mem_V0 {Δ : List VExpr} {u : Nat} {A : VExpr} {S : ZS} (hu : u ≤ 1)
    (h : gmk A S ∈ guniv Δ u) : S ∈ V0 := by
  match u, hu with
  | 0, _ => exact gPropU_elem_mem_V0 h
  | 1, _ =>
    obtain ⟨A', S', eq, _, hSV, _⟩ := mem_gTypeU.1 h
    obtain ⟨rfl, rfl⟩ := gmk_inj eq
    exact hSV

theorem guniv_elem_closed {Δ : List VExpr} {u : Nat} {A : VExpr} {S : ZS} (hu : u ≤ 1)
    (h : gmk A S ∈ guniv Δ u) : GClosed Δ A S := by
  match u, hu with
  | 0, _ => exact gPropU_elem_closed h
  | 1, _ =>
    obtain ⟨A', S', eq, _, _, hC⟩ := mem_gTypeU.1 h
    obtain ⟨rfl, rfl⟩ := gmk_inj eq
    exact hC

theorem guniv_inv_level (Δ : List VExpr) {l : VLevel} (hl : l.WF 0) (hle : l.eval [] ≤ 1) :
    GInv Δ (.sort l) (guniv Δ (l.eval [])) := by
  match he : l.eval [], hle with
  | 0, _ => exact gPropU_inv_level Δ hl he
  | 1, _ => exact gTypeU_inv_level Δ hl he

/-- Glued `Nat`: `{ gmk t (num n) | BDefEq natEnv Δ t (lit n) nat }`. -/
noncomputable def gNat (Δ : List VExpr) : ZS :=
  sep (lam omega fun _ => omega) fun p =>
    ∃ t n, p = gmk t (num n) ∧ BDefEq natEnv Δ t (lit n) nat

theorem mem_gNat {Δ : List VExpr} {p : ZS} :
    p ∈ gNat Δ ↔ ∃ t n, p = gmk t (num n) ∧ BDefEq natEnv Δ t (lit n) nat := by
  rw [gNat, mem_sep, mem_lam]
  constructor
  · exact And.right
  · rintro ⟨t, n, rfl, ht⟩
    exact ⟨⟨gCode t, gCode_mem_omega t, num n, num_mem_omega n, rfl⟩, t, n, rfl, ht⟩

theorem gNat_mem_V0 (Δ : List VExpr) : gNat Δ ∈ V0 :=
  sep_mem_V0 (lam_mem_V0 omega_mem_V0 fun _ _ => omega_mem_V0) _

theorem gNat_closed (Δ : List VExpr) : GClosed Δ nat (gNat Δ) :=
  ⟨fun p hp => let ⟨t, n, eq, ht⟩ := mem_gNat.1 hp; ⟨t, num n, eq, ht.trans ht.symm⟩,
   fun t₁ t₂ s ht h1 => by
     obtain ⟨t', n, eq, hn⟩ := mem_gNat.1 h1
     obtain ⟨rfl, rfl⟩ := gmk_inj eq
     exact mem_gNat.2 ⟨t₂, n, rfl, ht.symm.trans hn⟩⟩

/-- Syntactic typing predicate for `gPi`: exact `BDefEq` on small products, allowing level-equivalent
`Pi'` on `Type 1` products. -/
def gPiTyOK (Δ : List VExpr) (Pi : VExpr) (X_A : ZS) (X_B : ZS → ZS) (f : VExpr) : Prop :=
  if X_A ∈ V0 ∧ ∀ p ∈ X_A, X_B p ∈ V0 then BDefEq natEnv Δ f f Pi
  else BDefEq natEnv Δ f f Pi ∨ ∃ Pi', EqLWF Pi Pi' ∧ BDefEq natEnv Δ f f Pi'

/-- Every element of `S` is a glued pair `gmk t s`, so `gmk (gSyn p) (gSem p) = p`. -/
def GDomOK (S : ZS) : Prop :=
  ∀ p ∈ S, gmk (gSyn p) (gSem p) = p

theorem GClosed.domOK {Δ A S} (h : GClosed Δ A S) : GDomOK S := fun p hp =>
  let ⟨_, _, e, _⟩ := h.1 p hp; by simp [e]

/-- Glued dependent product `gPi Δ A_syn B_syn X_A X_B`.
Includes domain-pairness `GDomOK X_A` and fiber invariance
`∀ p ∈ X_A, GInv Δ (B_syn.inst (gSyn p)) (X_B p)` so every `gPi`
is automatically `GInv`, `appDF` inherits `GInv`, and `eta` reduces cleanly. -/
noncomputable def gPi (Δ : List VExpr) (A_syn B_syn : VExpr) (X_A : ZS) (X_B : ZS → ZS) : ZS :=
  sep (lam omega fun _ => pi X_A fun p => gSems (X_B p)) fun q =>
    ∃ f F, q = gmk f F ∧
      gPiTyOK Δ (.forallE A_syn B_syn) X_A X_B f ∧
      F ∈ pi X_A (fun p => gSems (X_B p)) ∧
      (∀ p ∈ X_A, BDefEq natEnv Δ (gSyn p) (gSyn p) A_syn →
        gmk (.app f (gSyn p)) (app F p) ∈ X_B p) ∧
      (∀ a₁ a₂ s, BDefEq natEnv Δ a₁ a₂ A_syn → gmk a₁ s ∈ X_A → gmk a₂ s ∈ X_A →
        app F (gmk a₁ s) = app F (gmk a₂ s)) ∧
      (GDomOK X_A ∧ ∀ p ∈ X_A, GInv Δ (B_syn.inst (gSyn p)) (X_B p))

theorem mem_gPi {Δ : List VExpr} {A_syn B_syn : VExpr} {X_A : ZS} {X_B : ZS → ZS} {q : ZS} :
    q ∈ gPi Δ A_syn B_syn X_A X_B ↔
      ∃ f F, q = gmk f F ∧
        gPiTyOK Δ (.forallE A_syn B_syn) X_A X_B f ∧
        F ∈ pi X_A (fun p => gSems (X_B p)) ∧
        (∀ p ∈ X_A, BDefEq natEnv Δ (gSyn p) (gSyn p) A_syn →
          gmk (.app f (gSyn p)) (app F p) ∈ X_B p) ∧
        (∀ a₁ a₂ s, BDefEq natEnv Δ a₁ a₂ A_syn → gmk a₁ s ∈ X_A → gmk a₂ s ∈ X_A →
          app F (gmk a₁ s) = app F (gmk a₂ s)) ∧
        (GDomOK X_A ∧ ∀ p ∈ X_A, GInv Δ (B_syn.inst (gSyn p)) (X_B p)) := by
  rw [gPi, mem_sep, mem_lam]
  constructor
  · exact And.right
  · rintro ⟨f, F, rfl, hf, hF, happ, hinv, hfib⟩
    exact ⟨⟨gCode f, gCode_mem_omega f, F, hF, rfl⟩, f, F, rfl, hf, hF, happ, hinv, hfib⟩

theorem gPi_domOK {Δ A_syn B_syn X_A X_B} : GDomOK (gPi Δ A_syn B_syn X_A X_B) := fun p hp =>
  let ⟨_, _, e, _⟩ := mem_gPi.1 hp; by simp [e]

theorem gPiTyOK_of_defeq {Δ : List VExpr} {Pi : VExpr} {X_A : ZS} {X_B : ZS → ZS} {f : VExpr}
    (hf : BDefEq natEnv Δ f f Pi) : gPiTyOK Δ Pi X_A X_B f := by
  unfold gPiTyOK
  split
  · exact hf
  · exact .inl hf

theorem gPiTyOK_small {Δ : List VExpr} {Pi : VExpr} {X_A : ZS} {X_B : ZS → ZS} {f : VExpr}
    (hA : X_A ∈ V0) (hB : ∀ p ∈ X_A, X_B p ∈ V0) :
    gPiTyOK Δ Pi X_A X_B f ↔ BDefEq natEnv Δ f f Pi := by
  unfold gPiTyOK
  rw [ite_eq_left ⟨hA, hB⟩]

theorem gPi_mem_V0 {Δ : List VExpr} {A_syn B_syn : VExpr} {X_A : ZS} {X_B : ZS → ZS}
    (hA : X_A ∈ V0) (hB : ∀ p ∈ X_A, X_B p ∈ V0) : gPi Δ A_syn B_syn X_A X_B ∈ V0 :=
  sep_mem_V0 (lam_mem_V0 omega_mem_V0 fun _ _ => pi_mem_V0 hA fun p hp => gSems_mem_V0 (hB p hp)) _

/-- Every `gPi` is automatically invariant under `BDefEq`. -/
theorem gPi_inv {Δ : List VExpr} {A_syn B_syn : VExpr} {X_A : ZS} {X_B : ZS → ZS} :
    GInv Δ (.forallE A_syn B_syn) (gPi Δ A_syn B_syn X_A X_B) := by
  intro f₁ f₂ F hf h1
  obtain ⟨f', F', eq, _, hF, happ, hinv, hfib⟩ := mem_gPi.1 h1
  obtain ⟨rfl, rfl⟩ := gmk_inj eq
  refine mem_gPi.2 ⟨f₂, F, rfl, gPiTyOK_of_defeq (hf.symm.trans hf), hF, fun p hp ha => ?_, hinv, hfib⟩
  have hba : BDefEq natEnv Δ (.app f₁ (gSyn p)) (.app f₂ (gSyn p)) (B_syn.inst (gSyn p)) :=
    .appDF hf ha
  exact hfib.2 p hp _ _ _ hba (happ p hp ha)

theorem gPi_closed_small {Δ : List VExpr} {A_syn B_syn : VExpr} {X_A : ZS} {X_B : ZS → ZS}
    (hAV : X_A ∈ V0) (hBV : ∀ p ∈ X_A, X_B p ∈ V0) :
    GClosed Δ (.forallE A_syn B_syn) (gPi Δ A_syn B_syn X_A X_B) :=
  ⟨fun _ hq => let ⟨f, F, eq, hf, _⟩ := mem_gPi.1 hq; ⟨f, F, eq, (gPiTyOK_small hAV hBV).1 hf⟩,
   gPi_inv⟩

theorem gPi_congr_small {Δ : List VExpr} {A₁ B₁ A₂ B₂ : VExpr} {u v w : VLevel}
    {X_A₁ X_A₂ : ZS} {X_B₁ X_B₂ : ZS → ZS}
    (hAV : X_A₁ ∈ V0) (hBV : ∀ p ∈ X_A₁, X_B₁ p ∈ V0)
    (hCA : GClosed Δ A₁ X_A₁)
    (hPi : BDefEq natEnv Δ (.forallE A₁ B₁) (.forallE A₂ B₂) (.sort u))
    (hA : BDefEq natEnv Δ A₁ A₂ (.sort v))
    (hB : BDefEq natEnv (A₁ :: Δ) B₁ B₂ (.sort w))
    (hXA : X_A₁ = X_A₂) (hXB : ∀ p ∈ X_A₁, X_B₁ p = X_B₂ p) :
    gPi Δ A₁ B₁ X_A₁ X_B₁ = gPi Δ A₂ B₂ X_A₂ X_B₂ := by
  subst hXA
  have hBV2 : ∀ p ∈ X_A₁, X_B₂ p ∈ V0 := fun p hp => hXB p hp ▸ hBV p hp
  have hBinst : ∀ p ∈ X_A₁, BDefEq natEnv Δ (B₁.inst (gSyn p)) (B₂.inst (gSyn p)) (.sort w) := by
    intro p hp
    obtain ⟨a, s, rfl, ha⟩ := hCA.1 p hp
    rw [gSyn_gmk]
    exact BDefEq.instN natEnv_ordered ha .zero hB
  refine ext fun q => ?_
  simp only [mem_gPi, gPiTyOK_small hAV hBV, gPiTyOK_small hAV hBV2]
  have hpi : pi X_A₁ (fun p => gSems (X_B₁ p)) = pi X_A₁ (fun p => gSems (X_B₂ p)) :=
    pi_congr fun p hp => by rw [hXB p hp]
  constructor
  · rintro ⟨f, F, rfl, hf, hF, happ, hinv, hfib⟩
    exact ⟨f, F, rfl, .defeqDF hPi hf, hpi ▸ hF,
      fun p hp ha => hXB p hp ▸ happ p hp (.defeqDF hA.symm ha),
      fun a₁ a₂ s ha => hinv a₁ a₂ s (.defeqDF hA.symm ha),
      hfib.1, fun p hp => (hXB p hp) ▸ (hfib.2 p hp).defeq (hBinst p hp)⟩
  · rintro ⟨f, F, rfl, hf, hF, happ, hinv, hfib⟩
    exact ⟨f, F, rfl, .defeqDF hPi.symm hf, hpi.symm ▸ hF,
      fun p hp ha => (hXB p hp).symm ▸ happ p hp (.defeqDF hA ha),
      fun a₁ a₂ s ha => hinv a₁ a₂ s (.defeqDF hA ha),
      hfib.1, fun p hp => (hXB p hp).symm ▸ (hfib.2 p hp).defeq (hBinst p hp).symm⟩

/-- Impredicativity of `gPi`: when every fiber `X_B p` is a glued proposition, `gPi` is either
`empty` or `gProofs Δ (.forallE A_syn B_syn)`. -/
theorem gPi_mem_gPropU {Δ : List VExpr} {A_syn B_syn : VExpr} {X_A : ZS} {X_B : ZS → ZS}
    (hPi : BDefEq natEnv Δ (.forallE A_syn B_syn) (.forallE A_syn B_syn) (.sort .zero))
    (hAV : X_A ∈ V0) (hDom : GDomOK X_A)
    (hBP : ∀ p ∈ X_A, gmk (B_syn.inst (gSyn p)) (X_B p) ∈ gPropU Δ) :
    gmk (.forallE A_syn B_syn) (gPi Δ A_syn B_syn X_A X_B) ∈ gPropU Δ := by
  have hBV : ∀ p ∈ X_A, X_B p ∈ V0 := fun p hp => gPropU_elem_mem_V0 (hBP p hp)
  have htwo : ∀ p ∈ X_A, gSems (X_B p) ∈ two := fun p hp => gSems_mem_two_of_gPropU (hBP p hp)
  have hpi_two : pi X_A (fun p => gSems (X_B p)) ∈ two := pi_mem_two htwo
  refine mem_gPropU.2 ⟨.forallE A_syn B_syn, _, rfl, hPi, ?_⟩
  rcases mem_two.1 hpi_two with hpe | hpt
  · left
    refine ext fun q => ?_
    simp only [mem_gPi, not_mem_empty, iff_false]
    rintro ⟨_, F, _, _, hF, _, _, _⟩
    rw [hpe] at hF; exact not_mem_empty _ hF
  · right
    refine ext fun q => ?_
    rw [mem_gPi, mem_gProofs]
    simp only [gPiTyOK_small hAV hBV]
    constructor
    · rintro ⟨f, F, rfl, hf, hF, _, _, _⟩
      rw [hpt, mem_single] at hF; subst hF
      exact ⟨f, rfl, hf⟩
    · rintro ⟨f, rfl, hf⟩
      have happ_empty : ∀ x, app empty x = empty := fun x => ext fun y => by simp [mem_app]
      refine ⟨f, empty, rfl, hf, hpt ▸ mem_single.2 rfl, fun p hp ha => ?_,
        fun _ _ _ _ _ _ => by rw [happ_empty, happ_empty],
        hDom, fun p hp => (gPropU_elem_closed (hBP p hp)).2⟩
      have hBp := hBP p hp
      obtain ⟨P', S', eq, _, hS⟩ := mem_gPropU.1 hBp
      obtain ⟨rfl, hS_eq⟩ := gmk_inj eq
      have hem : empty ∈ gSems (X_B p) :=
        pi_eq_single_empty (hpt ▸ mem_single.2 rfl) p hp
      rcases hS with rfl | rfl
      · rw [hS_eq] at hem
        obtain ⟨r, hr, _⟩ := mem_gSems.1 hem
        exact absurd hr (not_mem_empty r)
      · rw [hS_eq, happ_empty]
        exact mem_gProofs.2 ⟨.app f (gSyn p), rfl, .appDF hf ha⟩

/-! ### Glued constants (`Nat.succ` and `Nat.rec`) -/

noncomputable def gSuccV (Δ : List VExpr) : ZS :=
  lam (gNat Δ) fun p => single (gSem p)

theorem app_gSuccV {Δ : List VExpr} {p : ZS} (hp : p ∈ gNat Δ) :
    app (gSuccV Δ) p = single (gSem p) := app_lam hp

theorem gSuccV_mem (Δ : List VExpr) :
    gmk succ (gSuccV Δ) ∈ gPi Δ nat nat (gNat Δ) (fun _ => gNat Δ) := by
  have hsuccT : BDefEq natEnv Δ succ succ (.forallE nat nat) := hasNat_natEnv.bsuccT
  refine mem_gPi.2 ⟨succ, gSuccV Δ, rfl, gPiTyOK_of_defeq hsuccT, lam_mem_pi fun p hp => ?_,
    fun p hp _ => ?_, fun a₁ a₂ s _ h1 h2 => ?_, (gNat_closed Δ).domOK, fun _ _ => (gNat_closed Δ).2⟩
  · obtain ⟨t, n, rfl, ht⟩ := mem_gNat.1 hp
    rw [gSem_gmk]
    exact mem_gSems.2 ⟨gmk (.app succ t) (num (n + 1)),
      mem_gNat.2 ⟨.app succ t, n + 1, rfl, .appDF hsuccT ht⟩, (gSem_gmk _ _).symm⟩
  · obtain ⟨t, n, rfl, ht⟩ := mem_gNat.1 hp
    rw [app_gSuccV hp, gSyn_gmk, gSem_gmk]
    exact mem_gNat.2 ⟨.app succ t, n + 1, rfl, .appDF hsuccT ht⟩
  · rw [app_gSuccV h1, app_gSuccV h2, gSem_gmk, gSem_gmk]

def vlevelOf (u : Nat) : VLevel := if u = 0 then .zero else .succ .zero

theorem vlevelOf_wf (u : Nat) : (vlevelOf u).WF 0 := by
  unfold vlevelOf; split <;> trivial

theorem vlevelOf_eval {u : Nat} (hu : u ≤ 1) : (vlevelOf u).eval [] = u := by
  match u, hu with
  | 0, _ => rfl
  | 1, _ => rfl

/-- Choose a witness level `l'` matching `M_syn : Nat → .sort l'` at `u`. -/
noncomputable def pickRecLevel (Δ : List VExpr) (u : Nat) (M_syn : VExpr) : VLevel :=
  if h : ∃ l : VLevel, l.WF 0 ∧ l.eval [] = u ∧
      BDefEq natEnv Δ M_syn M_syn (.forallE nat (.sort l)) then h.choose
  else vlevelOf u

theorem pickRecLevel_spec {Δ : List VExpr} {u : Nat} {M_syn : VExpr}
    (h : ∃ l : VLevel, l.WF 0 ∧ l.eval [] = u ∧
      BDefEq natEnv Δ M_syn M_syn (.forallE nat (.sort l))) :
    (pickRecLevel Δ u M_syn).WF 0 ∧ (pickRecLevel Δ u M_syn).eval [] = u ∧
      BDefEq natEnv Δ M_syn M_syn (.forallE nat (.sort (pickRecLevel Δ u M_syn))) := by
  rw [pickRecLevel, dite_eq_left h]; exact h.choose_spec

def recApp (l : VLevel) (M_syn z_syn s_syn n_syn : VExpr) : VExpr :=
  .app (.app (.app (.app (.const ``Nat.rec [l]) M_syn) z_syn) s_syn) n_syn

/-- Glued primitive recursion on standard numerals `k`. -/
noncomputable def gRecN (Δ : List VExpr) (u : Nat) (M_syn z_syn s_syn : VExpr) (z s : ZS) : Nat → ZS
  | 0 => z
  | k + 1 =>
    let l := pickRecLevel Δ u M_syn
    app (app s (gmk (lit k) (num k)))
      (gmk (recApp l M_syn z_syn s_syn (lit k)) (gRecN Δ u M_syn z_syn s_syn z s k))

/-- Glued motive space `Nat → guniv Δ u`. -/
noncomputable def gMotivePi (Δ : List VExpr) (u : Nat) : ZS :=
  gPi Δ nat (.sort (vlevelOf u)) (gNat Δ) (fun _ => guniv Δ u)

/-- Syntactic step type for motive `M_syn`: `∀ n : Nat, M_syn n → M_syn (succ n)`. -/
def stepTy (M_syn : VExpr) : VExpr :=
  .forallE nat (.forallE (.app M_syn.lift (.bvar 0)) (.app M_syn.lift.lift (.app succ (.bvar 1))))

/-- Glued step space `∀ n : Nat, M n → M (succ n)`. -/
noncomputable def gStepPi (Δ : List VExpr) (M : ZS) : ZS :=
  gPi Δ nat (.forallE (.app (gSyn M).lift (.bvar 0)) (.app (gSyn M).lift.lift (.app succ (.bvar 1))))
    (gNat Δ) fun n =>
    gPi Δ (.app (gSyn M) (gSyn n)) (.app (gSyn M).lift (.app succ (gSyn n).lift))
      (app (gSem M) n) fun _ =>
      app (gSem M) (gmk (.app succ (gSyn n)) (app (gSuccV Δ) n))

/-- Glued `Nat.rec.{u}` value. -/
noncomputable def gRecV (Δ : List VExpr) (u : Nat) : ZS :=
  lam (gMotivePi Δ u) fun M =>
  lam (app (gSem M) (gmk zero (num 0))) fun z =>
  lam (gStepPi Δ M) fun s =>
  lam (gNat Δ) fun n =>
    gRecN Δ u (gSyn M) (gSyn z) (gSyn s) (gSem z) (gSem s) (natOf (gSem n))

/-! ### Glued interpretation `ginterp` -/

noncomputable def gconst (Δ : List VExpr) (c : Lean.Name) (ls : List Nat) : ZS :=
  if c = ``Nat then gNat Δ
  else if c = ``Nat.zero then num 0
  else if c = ``Nat.succ then gSuccV Δ
  else if c = ``Nat.rec then gRecV Δ (ls.headD 0)
  else empty

noncomputable def ginterp (Δ : List VExpr) : VExpr → Subst → (Nat → ZS) → ZS
  | .bvar i, _, ρ => ρ i
  | .sort l, _, _ => guniv Δ (l.eval [])
  | .const c ls, _, _ => gconst Δ c (ls.map (VLevel.eval []))
  | .app f a, σ, ρ => app (ginterp Δ f σ ρ) (gmk (a.subst σ) (ginterp Δ a σ ρ))
  | .lam A b, σ, ρ =>
    lam (ginterp Δ A σ ρ) fun p => ginterp Δ b (scons (gSyn p) σ) (zcons (gSem p) ρ)
  | .forallE A B, σ, ρ =>
    gPi Δ (A.subst σ) (B.subst (Subst.lift σ)) (ginterp Δ A σ ρ) fun p =>
      ginterp Δ B (scons (gSyn p) σ) (zcons (gSem p) ρ)
  | .proj .., _, _ => empty

section
variable {Δ : List VExpr}

theorem ginterp_liftN (n : Nat) : ∀ (e : VExpr) (k : Nat) (σ : Subst) (ρ : Nat → ZS),
    ginterp Δ (e.liftN n k) σ ρ =
      ginterp Δ e (fun i => σ (liftVar n i k)) (fun i => ρ (liftVar n i k))
  | .bvar _, _, _, _ | .sort _, _, _, _ | .const .., _, _, _ | .proj .., _, _, _ => rfl
  | .app f a, k, σ, ρ => by
    simp only [VExpr.liftN, ginterp, ginterp_liftN n f, ginterp_liftN n a, subst_liftN_eq]
  | .lam A b, k, σ, ρ => by
    simp only [VExpr.liftN, ginterp, ginterp_liftN n A, ginterp_liftN n b]
    congr 1; funext p; congr 1
    · funext i; cases i <;> simp [scons, liftVar_zero, liftVar_succ]
    · funext i; cases i <;> simp [zcons, liftVar_zero, liftVar_succ]
  | .forallE A B, k, σ, ρ => by
    simp only [VExpr.liftN, ginterp, ginterp_liftN n A, ginterp_liftN n B]
    have h1 : (A.liftN n k).subst σ = A.subst (fun i => σ (liftVar n i k)) := subst_liftN_eq n A k σ
    have h2 : (B.liftN n (k + 1)).subst (Subst.lift σ) =
        B.subst (Subst.lift (fun i => σ (liftVar n i k))) := by
      rw [subst_liftN_eq]
      apply congrArg (B.subst); funext i
      cases i <;> simp [Subst.lift, liftVar_zero, liftVar_succ]
    rw [h1, h2]
    congr 1; funext p; congr 1
    · funext i; cases i <;> simp [scons, liftVar_zero, liftVar_succ]
    · funext i; cases i <;> simp [zcons, liftVar_zero, liftVar_succ]

theorem ginterp_lift (e a : VExpr) (x : ZS) (σ : Subst) (ρ : Nat → ZS) :
    ginterp Δ e.lift (scons a σ) (zcons x ρ) = ginterp Δ e σ ρ := by
  rw [VExpr.lift, ginterp_liftN]
  congr 1
  · funext i; simp [scons, liftVar, Nat.add_comm 1 i]
  · funext i; simp [zcons, liftVar, Nat.add_comm 1 i]

theorem ginterp_subst : ∀ (e : VExpr) (τ σ : Subst) (ρ : Nat → ZS),
    ginterp Δ (e.subst τ) σ ρ =
      ginterp Δ e (fun i => (τ i).subst σ) (fun i => ginterp Δ (τ i) σ ρ)
  | .bvar _, _, _, _ | .sort _, _, _, _ | .const .., _, _, _ | .proj .., _, _, _ => rfl
  | .app f a, τ, σ, ρ => by
    simp only [VExpr.subst, ginterp, ginterp_subst f, ginterp_subst a, VExpr.subst_subst]
    rfl
  | .lam A b, τ, σ, ρ => by
    simp only [VExpr.subst, ginterp, ginterp_subst A, ginterp_subst b]
    congr 1; funext p; congr 1
    · funext i; cases i with
      | zero => rfl
      | succ i => exact subst_lift_scons _ _ _
    · funext i; cases i with
      | zero => rfl
      | succ i => exact ginterp_lift _ _ _ _ _
  | .forallE A B, τ, σ, ρ => by
    simp only [VExpr.subst, ginterp, ginterp_subst A, ginterp_subst B]
    have h1 : (A.subst τ).subst σ = A.subst (fun i => (τ i).subst σ) := VExpr.subst_subst
    have h2 : (B.subst (Subst.lift τ)).subst (Subst.lift σ) =
        B.subst (Subst.lift (fun i => (τ i).subst σ)) := by
      rw [VExpr.subst_subst]
      apply congrArg (B.subst); funext i
      cases i with
      | zero => rfl
      | succ i => exact subst_lift_comm (τ i) σ
    rw [h1, h2]
    congr 1; funext p; congr 1
    · funext i; cases i with
      | zero => rfl
      | succ i => exact subst_lift_scons _ _ _
    · funext i; cases i with
      | zero => rfl
      | succ i => exact ginterp_lift _ _ _ _ _

theorem ginterp_inst (e a : VExpr) (σ : Subst) (ρ : Nat → ZS) :
    ginterp Δ (e.inst a) σ ρ =
      ginterp Δ e (scons (a.subst σ) σ) (zcons (ginterp Δ a σ ρ) ρ) := by
  rw [VExpr.inst_eq, ginterp_subst]
  congr 1
  · funext i; cases i <;> rfl
  · funext i; cases i <;> rfl

@[simp] theorem ginterp_nat {σ ρ} : ginterp Δ nat σ ρ = gNat Δ := by simp [ginterp, nat, gconst]
@[simp] theorem ginterp_zero {σ ρ} : ginterp Δ zero σ ρ = num 0 := by simp [ginterp, zero, gconst]
@[simp] theorem ginterp_succ {σ ρ} : ginterp Δ succ σ ρ = gSuccV Δ := by simp [ginterp, succ, gconst]

theorem ginterp_lit {σ ρ} : ∀ n, ginterp Δ (lit n) σ ρ = num n
  | 0 => ginterp_zero
  | n + 1 => by
    simp only [lit, ginterp, ginterp_succ, ginterp_lit n]
    have hmem : gmk ((lit n).subst σ) (num n) ∈ gNat Δ := by
      rw [subst_closedN (lit_closedN n)]
      exact mem_gNat.2 ⟨lit n, n, rfl, hasNat_natEnv.blitT n⟩
    rw [app_gSuccV hmem, gSem_gmk]; rfl

end

/-! ### `Nat.rec`, `iotaZero`, and `iotaSucc` in the glued model -/

theorem gMotivePi_eq {Δ : List VExpr} {l : VLevel} (hl : l.WF 0) (hle : l.eval [] ≤ 1) :
    gPi Δ nat (.sort l) (gNat Δ) (fun _ => guniv Δ (l.eval [])) =
      gMotivePi Δ (l.eval []) := by
  unfold gMotivePi
  match hu : l.eval [], hle with
  | 0, _ =>
    have heq : l ≈ .zero := vlevel_equiv_of_eval hl trivial hu
    have hsort : BDefEq natEnv (nat :: Δ) (.sort l) (.sort .zero) (.sort (.succ l)) :=
      .sortDF hl trivial heq hu
    have hpi : BDefEq natEnv Δ (.forallE nat (.sort l)) (.forallE nat (.sort .zero))
        (.sort (.imax (.succ .zero) (.succ l))) :=
      .forallEDF hasNat_natEnv.bnatT hsort trivial hl (by decide) (by simp [VLevel.eval, hu])
    exact gPi_congr_small (gNat_mem_V0 Δ) (fun _ _ => gPropU_mem_V0 Δ) (gNat_closed Δ) hpi
      hasNat_natEnv.bnatT hsort rfl (fun _ _ => rfl)
  | 1, _ =>
    have hnotV0 : ¬(gNat Δ ∈ V0 ∧ ∀ p ∈ gNat Δ, gTypeU Δ ∈ V0) := fun ⟨_, h⟩ =>
      gTypeU_not_mem_V0 Δ (h (gmk zero (num 0)) (mem_gNat.2 ⟨zero, 0, rfl, hasNat_natEnv.bzeroT⟩))
    refine ext fun q => ?_
    simp only [mem_gPi, gPiTyOK, guniv, hnotV0, ite_false]
    have heqL : EqLWF (.forallE nat (.sort l)) (.forallE nat (.sort (vlevelOf 1))) :=
      ⟨⟨rfl, .nil⟩, hl, vlevelOf_wf 1, by simp [hu, vlevelOf, VLevel.eval]⟩
    have hinv1 : ∀ p ∈ gNat Δ, GInv Δ ((VExpr.sort l).inst (gSyn p)) (gTypeU Δ) :=
      fun _ _ => gTypeU_inv_level Δ hl hu
    have hinv2 : ∀ p ∈ gNat Δ, GInv Δ ((VExpr.sort (vlevelOf 1)).inst (gSyn p)) (gTypeU Δ) :=
      fun _ _ => gTypeU_inv_level Δ (vlevelOf_wf 1) (vlevelOf_eval (by decide))
    constructor
    · rintro ⟨f, F, rfl, hf | ⟨Pi', hPi', hf⟩, hF, happ, hinv, _⟩
      · exact ⟨f, F, rfl, .inr ⟨_, heqL.symm, hf⟩, hF, happ, hinv, (gNat_closed Δ).domOK, hinv2⟩
      · exact ⟨f, F, rfl, .inr ⟨_, heqL.symm.trans hPi', hf⟩, hF, happ, hinv, (gNat_closed Δ).domOK, hinv2⟩
    · rintro ⟨f, F, rfl, hf | ⟨Pi', hPi', hf⟩, hF, happ, hinv, _⟩
      · exact ⟨f, F, rfl, .inr ⟨_, heqL, hf⟩, hF, happ, hinv, (gNat_closed Δ).domOK, hinv1⟩
      · exact ⟨f, F, rfl, .inr ⟨_, heqL.trans hPi', hf⟩, hF, happ, hinv, (gNat_closed Δ).domOK, hinv1⟩

theorem gMotivePi_has_level {Δ : List VExpr} {u : Nat} (hu : u ≤ 1) {M : ZS}
    (hM : M ∈ gMotivePi Δ u) :
    ∃ l : VLevel, l.WF 0 ∧ l.eval [] = u ∧
      BDefEq natEnv Δ (gSyn M) (gSyn M) (.forallE nat (.sort l)) := by
  obtain ⟨f, F, rfl, hty, _, _, _, _⟩ := mem_gPi.1 hM
  rw [gSyn_gmk]
  match u, hu with
  | 0, _ =>
    change gPiTyOK Δ (.forallE nat (.sort .zero)) (gNat Δ) (fun _ => gPropU Δ) f at hty
    rw [gPiTyOK_small (gNat_mem_V0 Δ) (fun _ _ => gPropU_mem_V0 Δ)] at hty
    exact ⟨.zero, trivial, rfl, hty⟩
  | 1, _ =>
    have hnotV0 : ¬(gNat Δ ∈ V0 ∧ ∀ p ∈ gNat Δ, gTypeU Δ ∈ V0) := fun ⟨_, h⟩ =>
      gTypeU_not_mem_V0 Δ (h (gmk zero (num 0)) (mem_gNat.2 ⟨zero, 0, rfl, hasNat_natEnv.bzeroT⟩))
    simp only [gPiTyOK, guniv, hnotV0, ite_false] at hty
    rcases hty with hf | ⟨Pi', hEq, hf⟩
    · exact ⟨.succ .zero, trivial, rfl, hf⟩
    · match Pi', hEq with
      | .forallE A' (.sort l'), ⟨hAn, _, hw', hev⟩ =>
        have hA : A' = nat := by
          cases A' with
          | const c ls =>
            simp only [nat, EqLWF] at hAn
            obtain ⟨rfl, hls⟩ := hAn
            cases hls; rfl
          | _ => simp [nat, EqLWF] at hAn
        subst hA
        exact ⟨l', hw', hev.symm, hf⟩

theorem gMotive_app {Δ : List VExpr} {u : Nat} {M n : ZS}
    (hM : M ∈ gMotivePi Δ u) (hn : n ∈ gNat Δ) :
    gmk (.app (gSyn M) (gSyn n)) (app (gSem M) n) ∈ guniv Δ u := by
  obtain ⟨f, F, rfl, _, _, happ, _, _⟩ := mem_gPi.1 hM
  obtain ⟨t, k, rfl, ht⟩ := mem_gNat.1 hn
  rw [gSyn_gmk, gSem_gmk]
  exact happ (gmk t (num k)) hn (by rw [gSyn_gmk]; exact ht.trans ht.symm)

theorem gMotive_app_V0 {Δ : List VExpr} {u : Nat} (hu : u ≤ 1) {M n : ZS}
    (hM : M ∈ gMotivePi Δ u) (hn : n ∈ gNat Δ) : app (gSem M) n ∈ V0 :=
  guniv_mem_V0 hu (gMotive_app hM hn)

theorem gMotive_app_closed {Δ : List VExpr} {u : Nat} (hu : u ≤ 1) {M n : ZS}
    (hM : M ∈ gMotivePi Δ u) (hn : n ∈ gNat Δ) :
    GClosed Δ (.app (gSyn M) (gSyn n)) (app (gSem M) n) :=
  guniv_elem_closed hu (gMotive_app hM hn)

theorem gMotive_app_congr {Δ : List VExpr} {u : Nat} {M : ZS} (hM : M ∈ gMotivePi Δ u)
    {t₁ t₂ : VExpr} {k : Nat} (h1 : gmk t₁ (num k) ∈ gNat Δ) (h2 : gmk t₂ (num k) ∈ gNat Δ) :
    app (gSem M) (gmk t₁ (num k)) = app (gSem M) (gmk t₂ (num k)) := by
  obtain ⟨f, F, rfl, _, _, _, hinv, _⟩ := mem_gPi.1 hM
  obtain ⟨_, k₁, e1, ht1⟩ := mem_gNat.1 h1
  obtain ⟨_, k₂, e2, ht2⟩ := mem_gNat.1 h2
  obtain ⟨rfl, hk1⟩ := gmk_inj e1
  obtain ⟨rfl, hk2⟩ := gmk_inj e2
  have hkk1 : k = k₁ := num_inj hk1
  have hkk2 : k = k₂ := num_inj hk2
  subst hkk1; subst hkk2
  rw [gSem_gmk]
  exact hinv t₁ t₂ (num k) (ht1.trans ht2.symm) h1 h2

theorem gStepPi_fib_V0 {Δ : List VExpr} {u : Nat} (hu : u ≤ 1) {M n : ZS}
    (hM : M ∈ gMotivePi Δ u) (hn : n ∈ gNat Δ) :
    gPi Δ (.app (gSyn M) (gSyn n)) (.app (gSyn M).lift (.app succ (gSyn n).lift))
      (app (gSem M) n)
      (fun _ => app (gSem M) (gmk (.app succ (gSyn n)) (app (gSuccV Δ) n))) ∈ V0 := by
  obtain ⟨t, k, rfl, ht⟩ := mem_gNat.1 hn
  refine gPi_mem_V0 (gMotive_app_V0 hu hM hn) fun _ _ => ?_
  have hsn : gmk (.app succ t) (num (k + 1)) ∈ gNat Δ :=
    mem_gNat.2 ⟨.app succ t, k + 1, rfl, .appDF hasNat_natEnv.bsuccT ht⟩
  have hnum : single (num k : ZS) = num (k + 1) := rfl
  simpa [gSyn_gmk, app_gSuccV hn, gSem_gmk, hnum] using gMotive_app_V0 hu hM hsn

theorem gStepPi_small {Δ : List VExpr} {u : Nat} (hu : u ≤ 1) {M : ZS} (hM : M ∈ gMotivePi Δ u) :
    gStepPi Δ M ∈ V0 :=
  gPi_mem_V0 (gNat_mem_V0 Δ) fun _ hn => gStepPi_fib_V0 hu hM hn

theorem gStepPi_syn_ty {Δ : List VExpr} {u : Nat} (hu : u ≤ 1) {M s : ZS}
    (hM : M ∈ gMotivePi Δ u) (hs : s ∈ gStepPi Δ M) :
    BDefEq natEnv Δ (gSyn s) (gSyn s) (stepTy (gSyn M)) := by
  obtain ⟨f, F, rfl, hty, _, _, _, _⟩ := mem_gPi.1 hs
  rw [gSyn_gmk]
  exact (gPiTyOK_small (gNat_mem_V0 Δ) (fun _ hn => gStepPi_fib_V0 hu hM hn)).1 hty

theorem brec_const {Δ : List VExpr} {l : VLevel} (hl : l.WF 0) (hle : l.eval [] ≤ 1) :
    BDefEq natEnv Δ (.const ``Nat.rec [l]) (.const ``Nat.rec [l]) (recTy.instL [l]) :=
  .constDF hasNat_natEnv.hRec (by simp [hl]) (by simp [hl]) rfl (forall₂_rfl [l]) (by simp [hle])

theorem brec_const_eq {Δ : List VExpr} {l₁ l₂ : VLevel} (h1 : l₁.WF 0) (h2 : l₂.WF 0)
    (heq : l₁.eval [] = l₂.eval []) (hle : l₁.eval [] ≤ 1) :
    BDefEq natEnv Δ (.const ``Nat.rec [l₁]) (.const ``Nat.rec [l₂]) (recTy.instL [l₁]) :=
  .constDF hasNat_natEnv.hRec (by simp [h1]) (by simp [h2]) rfl
    (.cons (vlevel_equiv_of_eval h1 h2 heq) .nil) (by simp [hle])

theorem brecApp_congr {Δ : List VExpr} {l₁ l₂ : VLevel}
    (hrec : BDefEq natEnv Δ (.const ``Nat.rec [l₁]) (.const ``Nat.rec [l₂]) (recTy.instL [l₁]))
    {M₁ M₂ z₁ z₂ s₁ s₂ n₁ n₂ : VExpr}
    (hM : BDefEq natEnv Δ M₁ M₂ (.forallE nat (.sort l₁)))
    (hz : BDefEq natEnv Δ z₁ z₂ (.app M₁ zero))
    (hs : BDefEq natEnv Δ s₁ s₂ (stepTy M₁))
    (hn : BDefEq natEnv Δ n₁ n₂ nat) :
    BDefEq natEnv Δ (recApp l₁ M₁ z₁ s₁ n₁) (recApp l₂ M₂ z₂ s₂ n₂) (.app M₁ n₁) := by
  have h1 := BDefEq.appDF hrec hM
  have he1 : ((VExpr.forallE zeroTy (.forallE succTy (.forallE nat (.app (.bvar 3) (.bvar 0))))).instL [l₁]).inst M₁ =
      .forallE (.app M₁ zero) (.forallE (stepTy M₁).lift
        (.forallE nat (.app M₁.lift.lift.lift (.bvar 0)))) := by
    simp only [zeroTy, succTy, stepTy, VExpr.instL, VExpr.inst,
      VExpr.lift, VExpr.liftN, liftVar, instVar]
    simp [VExpr.liftN_liftN, liftN_liftN_le M₁ 1 1 1 (Nat.le_refl _), liftN_liftN_le M₁ 2 1 2 (Nat.le_refl _)]
  rw [he1] at h1
  have h2 := BDefEq.appDF h1 hz
  have he2 : (VExpr.forallE (stepTy M₁).lift (.forallE nat (.app M₁.lift.lift.lift (.bvar 0)))).inst z₁ =
      .forallE (stepTy M₁) (.forallE nat (.app M₁.lift.lift (.bvar 0))) := by
    simp only [VExpr.inst, VExpr.inst_lift, nat_inst]
    congr 1; congr 1; congr 1
    rw [VExpr.lift, VExpr.lift, VExpr.lift, VExpr.liftN_liftN, VExpr.liftN_liftN, VExpr.liftN_liftN]
    exact inst_liftN_succ M₁ z₁ 2 2 (Nat.le_refl _)
  rw [he2] at h2
  have h3 := BDefEq.appDF h2 hs
  have he3 : (VExpr.forallE nat (.app M₁.lift.lift (.bvar 0))).inst s₁ =
      .forallE nat (.app M₁.lift (.bvar 0)) := by
    simp only [VExpr.inst, nat_inst]
    congr 1; congr 1
    rw [VExpr.lift, VExpr.lift, VExpr.liftN_liftN]
    exact inst_liftN_succ M₁ s₁ 1 1 (Nat.le_refl _)
  rw [he3] at h3
  have h4 := BDefEq.appDF h3 hn
  simpa [recApp, VExpr.inst, VExpr.inst_lift] using h4

theorem brecApp_ty {Δ : List VExpr} {l : VLevel} (hl : l.WF 0) (hle : l.eval [] ≤ 1)
    {M_syn z_syn s_syn n_syn : VExpr}
    (hM : BDefEq natEnv Δ M_syn M_syn (.forallE nat (.sort l)))
    (hz : BDefEq natEnv Δ z_syn z_syn (.app M_syn zero))
    (hs : BDefEq natEnv Δ s_syn s_syn (stepTy M_syn))
    (hn : BDefEq natEnv Δ n_syn n_syn nat) :
    BDefEq natEnv Δ (recApp l M_syn z_syn s_syn n_syn) (recApp l M_syn z_syn s_syn n_syn)
      (.app M_syn n_syn) :=
  brecApp_congr (brec_const hl hle) hM hz hs hn

theorem bdefeq_append {Δ Γ₁ : List VExpr} {e₁ e₂ A : VExpr}
    (H : BDefEq natEnv Γ₁ e₁ e₂ A) : BDefEq natEnv (Γ₁ ++ Δ) e₁ e₂ A := by
  have h := bdefeq_subst H (Δ := Γ₁ ++ Δ) (σ := Subst.id) fun i T hl => by
    rw [VExpr.subst_id]
    refine .bvar ?_
    clear H; induction hl with
    | zero => exact .zero
    | succ _ ih => exact .succ ih
  rwa [VExpr.subst_id, VExpr.subst_id, VExpr.subst_id] at h

theorem succTy_inst_M_z (M_syn z_syn : VExpr) : (succTy.inst M_syn 1).inst z_syn = stepTy M_syn := by
  simp only [succTy, stepTy, VExpr.inst, nat_inst, succ_inst, instVar, VExpr.lift, VExpr.liftN_liftN]
  congr 1; congr 1
  · congr 1; exact inst_liftN_succ M_syn z_syn 1 1 (Nat.le_refl _)
  · congr 1; exact inst_liftN_succ M_syn z_syn 2 2 (Nat.le_refl _)

theorem hsuccT2_ty {l : VLevel} (hl : l.WF 0) (hle : l.eval [] ≤ 1) :
    BDefEq natEnv [zeroTy, motiveTy.instL [l]] succTy succTy
      (.sort (.imax (.succ .zero) (.imax l l))) := by
  have hmt : motiveTy.instL [l] = .forallE nat (.sort l) := by
    simp [motiveTy, nat, VExpr.instL, VLevel.inst, List.getD]
  have hMn : BDefEq natEnv [nat, zeroTy, motiveTy.instL [l]] (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 2) (.bvar 0)) (.sort l) := by
    have h0 : BDefEq natEnv [nat, zeroTy, motiveTy.instL [l]] (.bvar 2) (.bvar 2) (.forallE nat (.sort l)) := by
      have := BDefEq.bvar (env := natEnv) (Γ := [nat, zeroTy, motiveTy.instL [l]]) (.succ (.succ .zero))
      simpa [hmt, VExpr.lift, VExpr.liftN, nat_liftN] using this
    exact BDefEq.appDF h0 (.bvar .zero)
  have hMsn : BDefEq natEnv [.app (.bvar 2) (.bvar 0), nat, zeroTy, motiveTy.instL [l]]
      (.app (.bvar 3) (.app succ (.bvar 1))) (.app (.bvar 3) (.app succ (.bvar 1))) (.sort l) := by
    have h0 : BDefEq natEnv [.app (.bvar 2) (.bvar 0), nat, zeroTy, motiveTy.instL [l]]
        (.bvar 3) (.bvar 3) (.forallE nat (.sort l)) := by
      have := BDefEq.bvar (env := natEnv)
        (Γ := [.app (.bvar 2) (.bvar 0), nat, zeroTy, motiveTy.instL [l]]) (.succ (.succ (.succ .zero)))
      simpa [hmt, VExpr.lift, VExpr.liftN, nat_liftN] using this
    exact BDefEq.appDF h0 (.appDF hasNat_natEnv.bsuccT (.bvar (.succ .zero)))
  exact .forallEDF hasNat_natEnv.bnatT (.forallEDF hMn hMsn hl hl hle hle)
    trivial (by simp [VLevel.WF, hl]) (by decide) (by
      simp only [VLevel.eval]; rcases (by omega : l.eval [] = 0 ∨ l.eval [] = 1) with h | h <;> simp [h, Lean.Nat.imax])

theorem hzeroT1_ty {l : VLevel} :
    BDefEq natEnv [motiveTy.instL [l]] zeroTy zeroTy (.sort l) := by
  have hmt : motiveTy.instL [l] = .forallE nat (.sort l) := by
    simp [motiveTy, nat, VExpr.instL, VLevel.inst, List.getD]
  have h0 : BDefEq natEnv [motiveTy.instL [l]] (.bvar 0) (.bvar 0) (.forallE nat (.sort l)) := by
    have := BDefEq.bvar (env := natEnv) (Γ := [motiveTy.instL [l]]) .zero
    simpa [hmt, VExpr.lift, VExpr.liftN, nat_liftN] using this
  exact BDefEq.appDF h0 hasNat_natEnv.bzeroT

/-- Helper: reduce `(iotaZero.lhs M z s) ≡ z : M 0` and `(recApp l M z s zero) ≡ z : M 0`. -/
theorem biotaZero_apps {Δ : List VExpr} {l : VLevel} (hl : l.WF 0) (hle : l.eval [] ≤ 1)
    {M_syn z_syn s_syn : VExpr}
    (hM : BDefEq natEnv Δ M_syn M_syn (.forallE nat (.sort l)))
    (hz : BDefEq natEnv Δ z_syn z_syn (.app M_syn zero))
    (hs : BDefEq natEnv Δ s_syn s_syn (stepTy M_syn)) :
    BDefEq natEnv Δ (.app (.app (.app (iotaZero.lhs.instL [l]) M_syn) z_syn) s_syn) z_syn
      (.app M_syn zero) ∧
    BDefEq natEnv Δ (recApp l M_syn z_syn s_syn zero) z_syn (.app M_syn zero) := by
  let mt := motiveTy.instL [l]
  have hmt : mt = .forallE nat (.sort l) := by simp [mt, motiveTy, nat, VExpr.instL, VLevel.inst, List.getD]
  let bzL : VExpr := .appN (.const ``Nat.rec [l]) [.bvar 2, .bvar 1, .bvar 0, zero]
  have E : BDefEq natEnv Δ (.lam mt (.lam zeroTy (.lam succTy bzL)))
      (.lam mt (.lam zeroTy (.lam succTy (.bvar 1))))
      (.forallE mt (.forallE zeroTy (.forallE succTy (.app (.bvar 2) zero)))) :=
    BDefEq.extra hasNat_natEnv.hIotaZero (by simp [hl]) rfl (by simp [hle])
  have tL3 : BDefEq natEnv [succTy, zeroTy, mt] bzL bzL (.app (.bvar 2) zero) := by
    have hM3 : BDefEq natEnv [succTy, zeroTy, mt] (.bvar 2) (.bvar 2) (.forallE nat (.sort l)) := by
      have := BDefEq.bvar (env := natEnv) (Γ := [succTy, zeroTy, mt]) (.succ (.succ .zero))
      simpa [hmt, VExpr.lift, VExpr.liftN, nat_liftN] using this
    have hz3 : BDefEq natEnv [succTy, zeroTy, mt] (.bvar 1) (.bvar 1) (.app (.bvar 2) zero) := by
      have := BDefEq.bvar (env := natEnv) (Γ := [succTy, zeroTy, mt]) (.succ .zero)
      simpa [zeroTy, VExpr.lift, VExpr.liftN, zero_liftN, liftVar] using this
    have hs3 : BDefEq natEnv [succTy, zeroTy, mt] (.bvar 0) (.bvar 0) (stepTy (.bvar 2)) := by
      have := BDefEq.bvar (env := natEnv) (Γ := [succTy, zeroTy, mt]) .zero
      simpa [stepTy, succTy, VExpr.lift, VExpr.liftN, nat_liftN, succ_liftN, liftVar] using this
    simpa [recApp, bzL, VExpr.appN] using brecApp_ty hl hle hM3 hz3 hs3 hasNat_natEnv.bzeroT
  have tR3 : BDefEq natEnv [succTy, zeroTy, mt] (.bvar 1) (.bvar 1) (.app (.bvar 2) zero) := by
    have := BDefEq.bvar (env := natEnv) (Γ := [succTy, zeroTy, mt]) (.succ .zero)
    simpa [zeroTy, VExpr.lift, VExpr.liftN, zero_liftN, liftVar] using this
  have hsuccT2 := hsuccT2_ty hl hle
  have hzeroT1 := hzeroT1_ty (l := l)
  have hL1 := bdefeq_append (Δ := Δ) (.lamDF hzeroT1 (.lamDF hsuccT2 tL3))
  have hL2 := bdefeq_append (Δ := Δ) (.lamDF hsuccT2 tL3)
  have hL3 := bdefeq_append (Δ := Δ) tL3
  have hR1 := bdefeq_append (Δ := Δ) (.lamDF hzeroT1 (.lamDF hsuccT2 tR3))
  have hR2 := bdefeq_append (Δ := Δ) (.lamDF hsuccT2 tR3)
  have hR3 := bdefeq_append (Δ := Δ) tR3
  have hM' : BDefEq natEnv Δ M_syn M_syn mt := hmt.symm ▸ hM
  have ez : zeroTy.inst M_syn = .app M_syn zero := by simp [zeroTy, VExpr.inst, zero_inst]
  have hz' : BDefEq natEnv Δ z_syn z_syn (zeroTy.inst M_syn) := ez ▸ hz
  have hs' : BDefEq natEnv Δ s_syn s_syn ((succTy.inst M_syn 1).inst z_syn) :=
    (succTy_inst_M_z M_syn z_syn).symm ▸ hs
  have W1 : Ctx.InstN Δ M_syn mt 1 ([zeroTy, mt] ++ Δ) (zeroTy.inst M_syn :: Δ) := .succ .zero
  have W2 : Ctx.InstN Δ M_syn mt 2 ([succTy, zeroTy, mt] ++ Δ)
      ([succTy.inst M_syn 1, zeroTy.inst M_syn] ++ Δ) := .succ (.succ .zero)
  have W2' : Ctx.InstN Δ z_syn (zeroTy.inst M_syn) 1
      ([succTy.inst M_syn 1, zeroTy.inst M_syn] ++ Δ)
      ((succTy.inst M_syn 1).inst z_syn :: Δ) := .succ .zero
  have l1 := bbeta_step (E.trans E.symm) hL1 hM'
  have l2 := bbeta_step l1 (BDefEq.instN natEnv_ordered hM' W1 hL2) hz'
  have l3 := bbeta_step l2 (BDefEq.instN natEnv_ordered hz' W2' (BDefEq.instN natEnv_ordered hM' W2 hL3)) hs'
  have r1 := bbeta_step (E.symm.trans E) hR1 hM'
  have r2 := bbeta_step r1 (BDefEq.instN natEnv_ordered hM' W1 hR2) hz'
  have r3 := bbeta_step r2 (BDefEq.instN natEnv_ordered hz' W2' (BDefEq.instN natEnv_ordered hM' W2 hR3)) hs'
  have e3 := BDefEq.appDF (BDefEq.appDF (BDefEq.appDF E hM') hz') hs'
  have hMl : (M_syn.liftN 2 0).inst z_syn 1 = M_syn.lift := inst_liftN_succ M_syn z_syn 1 1 (Nat.le_refl _)
  have h1 : BDefEq natEnv Δ (.app (.app (.app (iotaZero.lhs.instL [l]) M_syn) z_syn) s_syn) z_syn
      (.app M_syn zero) := by
    have ht := e3.trans r3
    simpa [iotaZero, VExpr.lams, VExpr.instL, VLevel.inst, List.getD, VExpr.appN, recC, VExpr.inst, instVar,
      nat, zero, succ, hMl, VExpr.inst_lift, mt, bzL, zeroTy, succTy] using ht
  have h2 : BDefEq natEnv Δ (recApp l M_syn z_syn s_syn zero) z_syn (.app M_syn zero) := by
    have ht := l3.symm.trans (e3.trans r3)
    simpa [bzL, VExpr.appN, VExpr.inst, instVar, zero_inst, hMl, VExpr.inst_lift, recApp] using ht
  exact ⟨h1, h2⟩

/-- Helper: reduce `(iotaSucc.lhs M z s n) ≡ recApp l M z s (succ n) ≡ s n (recApp l M z s n)`. -/
theorem biotaSucc_apps {Δ : List VExpr} {l : VLevel} (hl : l.WF 0) (hle : l.eval [] ≤ 1)
    {M_syn z_syn s_syn n_syn : VExpr}
    (hM : BDefEq natEnv Δ M_syn M_syn (.forallE nat (.sort l)))
    (hz : BDefEq natEnv Δ z_syn z_syn (.app M_syn zero))
    (hs : BDefEq natEnv Δ s_syn s_syn (stepTy M_syn))
    (hn : BDefEq natEnv Δ n_syn n_syn nat) :
    BDefEq natEnv Δ (.app (.app (.app (.app (iotaSucc.lhs.instL [l]) M_syn) z_syn) s_syn) n_syn)
      (recApp l M_syn z_syn s_syn (.app succ n_syn)) (.app M_syn (.app succ n_syn)) ∧
    BDefEq natEnv Δ (recApp l M_syn z_syn s_syn (.app succ n_syn))
      (.app (.app s_syn n_syn) (recApp l M_syn z_syn s_syn n_syn))
      (.app M_syn (.app succ n_syn)) := by
  let mt := motiveTy.instL [l]
  have hmt : mt = .forallE nat (.sort l) := by simp [mt, motiveTy, nat, VExpr.instL, VLevel.inst, List.getD]
  let bsL : VExpr := .appN (.const ``Nat.rec [l]) [.bvar 3, .bvar 2, .bvar 1, .app succ (.bvar 0)]
  let bsR : VExpr := .appN (.bvar 1) [.bvar 0, .appN (.const ``Nat.rec [l]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]]
  have E : BDefEq natEnv Δ (.lam mt (.lam zeroTy (.lam succTy (.lam nat bsL))))
      (.lam mt (.lam zeroTy (.lam succTy (.lam nat bsR))))
      (.forallE mt (.forallE zeroTy (.forallE succTy (.forallE nat (.app (.bvar 3) (.app succ (.bvar 0))))))) :=
    BDefEq.extra hasNat_natEnv.hIotaSucc (by simp [hl]) rfl (by simp [hle])
  have hM4 : BDefEq natEnv [nat, succTy, zeroTy, mt] (.bvar 3) (.bvar 3) (.forallE nat (.sort l)) := by
    have := BDefEq.bvar (env := natEnv) (Γ := [nat, succTy, zeroTy, mt]) (.succ (.succ (.succ .zero)))
    simpa [hmt, VExpr.lift, VExpr.liftN, nat_liftN] using this
  have hz4 : BDefEq natEnv [nat, succTy, zeroTy, mt] (.bvar 2) (.bvar 2) (.app (.bvar 3) zero) := by
    have := BDefEq.bvar (env := natEnv) (Γ := [nat, succTy, zeroTy, mt]) (.succ (.succ .zero))
    simpa [zeroTy, VExpr.lift, VExpr.liftN, zero_liftN, liftVar] using this
  have hs4 : BDefEq natEnv [nat, succTy, zeroTy, mt] (.bvar 1) (.bvar 1) (stepTy (.bvar 3)) := by
    have := BDefEq.bvar (env := natEnv) (Γ := [nat, succTy, zeroTy, mt]) (.succ .zero)
    simpa [stepTy, succTy, VExpr.lift, VExpr.liftN, nat_liftN, succ_liftN, liftVar] using this
  have tL4 : BDefEq natEnv [nat, succTy, zeroTy, mt] bsL bsL (.app (.bvar 3) (.app succ (.bvar 0))) := by
    simpa [recApp, bsL, VExpr.appN] using
      brecApp_ty hl hle hM4 hz4 hs4 (.appDF hasNat_natEnv.bsuccT (.bvar .zero))
  have tR4 : BDefEq natEnv [nat, succTy, zeroTy, mt] bsR bsR (.app (.bvar 3) (.app succ (.bvar 0))) := by
    have hr := brecApp_ty hl hle hM4 hz4 hs4 (.bvar .zero)
    have hsn := BDefEq.appDF hs4 (.bvar .zero)
    have he : (VExpr.forallE (.app (VExpr.bvar 3).lift (.bvar 0))
        (.app (VExpr.bvar 3).lift.lift (.app succ (.bvar 1)))).inst (.bvar 0) =
        .forallE (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4) (.app succ (.bvar 1))) := by
      simp [VExpr.inst, VExpr.lift, VExpr.liftN, liftVar, instVar, succ_inst]
    rw [he] at hsn
    have ha := BDefEq.appDF hsn hr
    simpa [recApp, bsR, VExpr.appN, VExpr.inst, instVar, succ_inst] using ha
  have hsuccT2 := hsuccT2_ty hl hle
  have hzeroT1 := hzeroT1_ty (l := l)
  have hL1 := bdefeq_append (Δ := Δ) (.lamDF hzeroT1 (.lamDF hsuccT2 (.lamDF hasNat_natEnv.bnatT tL4)))
  have hL2 := bdefeq_append (Δ := Δ) (.lamDF hsuccT2 (.lamDF hasNat_natEnv.bnatT tL4))
  have hL3 := bdefeq_append (Δ := Δ) (.lamDF hasNat_natEnv.bnatT tL4)
  have hL4 := bdefeq_append (Δ := Δ) tL4
  have hR1 := bdefeq_append (Δ := Δ) (.lamDF hzeroT1 (.lamDF hsuccT2 (.lamDF hasNat_natEnv.bnatT tR4)))
  have hR2 := bdefeq_append (Δ := Δ) (.lamDF hsuccT2 (.lamDF hasNat_natEnv.bnatT tR4))
  have hR3 := bdefeq_append (Δ := Δ) (.lamDF hasNat_natEnv.bnatT tR4)
  have hR4 := bdefeq_append (Δ := Δ) tR4
  have hM' : BDefEq natEnv Δ M_syn M_syn mt := hmt.symm ▸ hM
  have ez : zeroTy.inst M_syn = .app M_syn zero := by simp [zeroTy, VExpr.inst, zero_inst]
  have hz' : BDefEq natEnv Δ z_syn z_syn (zeroTy.inst M_syn) := ez ▸ hz
  have hs' : BDefEq natEnv Δ s_syn s_syn ((succTy.inst M_syn 1).inst z_syn) :=
    (succTy_inst_M_z M_syn z_syn).symm ▸ hs
  have W1 : Ctx.InstN Δ M_syn mt 1 ([zeroTy, mt] ++ Δ) (zeroTy.inst M_syn :: Δ) := .succ .zero
  have W2 : Ctx.InstN Δ M_syn mt 2 ([succTy, zeroTy, mt] ++ Δ)
      ([succTy.inst M_syn 1, zeroTy.inst M_syn] ++ Δ) := .succ (.succ .zero)
  have W2' : Ctx.InstN Δ z_syn (zeroTy.inst M_syn) 1
      ([succTy.inst M_syn 1, zeroTy.inst M_syn] ++ Δ)
      ((succTy.inst M_syn 1).inst z_syn :: Δ) := .succ .zero
  have W3 : Ctx.InstN Δ M_syn mt 3 ([nat, succTy, zeroTy, mt] ++ Δ)
      ([nat, succTy.inst M_syn 1, zeroTy.inst M_syn] ++ Δ) := .succ (.succ (.succ .zero))
  have W3' : Ctx.InstN Δ z_syn (zeroTy.inst M_syn) 2
      ([nat, succTy.inst M_syn 1, zeroTy.inst M_syn] ++ Δ)
      ([nat, (succTy.inst M_syn 1).inst z_syn] ++ Δ) := .succ (.succ .zero)
  have W3'' : Ctx.InstN Δ s_syn ((succTy.inst M_syn 1).inst z_syn) 1
      ([nat, (succTy.inst M_syn 1).inst z_syn] ++ Δ) (nat :: Δ) := .succ .zero
  have l1 := bbeta_step (E.trans E.symm) hL1 hM'
  have l2 := bbeta_step l1 (BDefEq.instN natEnv_ordered hM' W1 hL2) hz'
  have l3 := bbeta_step l2 (BDefEq.instN natEnv_ordered hz' W2' (BDefEq.instN natEnv_ordered hM' W2 hL3)) hs'
  have l4 := bbeta_step l3 (BDefEq.instN natEnv_ordered hs' W3''
    (BDefEq.instN natEnv_ordered hz' W3' (BDefEq.instN natEnv_ordered hM' W3 hL4))) hn
  have r1 := bbeta_step (E.symm.trans E) hR1 hM'
  have r2 := bbeta_step r1 (BDefEq.instN natEnv_ordered hM' W1 hR2) hz'
  have r3 := bbeta_step r2 (BDefEq.instN natEnv_ordered hz' W2' (BDefEq.instN natEnv_ordered hM' W2 hR3)) hs'
  have r4 := bbeta_step r3 (BDefEq.instN natEnv_ordered hs' W3''
    (BDefEq.instN natEnv_ordered hz' W3' (BDefEq.instN natEnv_ordered hM' W3 hR4))) hn
  have e4 := BDefEq.appDF (BDefEq.appDF (BDefEq.appDF (BDefEq.appDF E hM') hz') hs') hn
  have hinst3 : ∀ (e a b c : VExpr), (((e.liftN 3 0).inst a 2).inst b 1).inst c 0 = e := fun e a b c => by
    rw [inst_liftN_succ e a 2 2 (Nat.le_refl _), inst_liftN_succ e b 1 1 (Nat.le_refl _)]; exact VExpr.inst_lift e c
  have hinst2 : ∀ (e b c : VExpr), ((e.liftN 2 0).inst b 1).inst c 0 = e := fun e b c => by
    rw [inst_liftN_succ e b 1 1 (Nat.le_refl _)]; exact VExpr.inst_lift e c
  have h1 : BDefEq natEnv Δ (.app (.app (.app (.app (iotaSucc.lhs.instL [l]) M_syn) z_syn) s_syn) n_syn)
      (recApp l M_syn z_syn s_syn (.app succ n_syn)) (.app M_syn (.app succ n_syn)) := by
    simpa [iotaSucc, VExpr.lams, VExpr.instL, VLevel.inst, List.getD, VExpr.appN, recC, VExpr.inst, instVar,
      nat, zero, succ, recApp, hinst3, hinst2, VExpr.inst_lift, mt, bsL, zeroTy, succTy] using l4
  have h2 : BDefEq natEnv Δ (recApp l M_syn z_syn s_syn (.app succ n_syn))
      (.app (.app s_syn n_syn) (recApp l M_syn z_syn s_syn n_syn)) (.app M_syn (.app succ n_syn)) := by
    have ht := l4.symm.trans (e4.trans r4)
    simpa [bsL, bsR, VExpr.appN, VExpr.inst, instVar, succ_inst, recApp, hinst3, hinst2,
      VExpr.inst_lift] using ht
  exact ⟨h1, h2⟩

theorem gRecN_mem {Δ : List VExpr} {u : Nat} (hu : u ≤ 1) {M z s : ZS}
    (hM : M ∈ gMotivePi Δ u)
    (hz : z ∈ app (gSem M) (gmk zero (num 0)))
    (hs : s ∈ gStepPi Δ M) :
    ∀ k : Nat,
      gmk (recApp (pickRecLevel Δ u (gSyn M)) (gSyn M) (gSyn z) (gSyn s) (lit k))
        (gRecN Δ u (gSyn M) (gSyn z) (gSyn s) (gSem z) (gSem s) k) ∈
        app (gSem M) (gmk (lit k) (num k)) := by
  have ⟨hlw, hle, hMty⟩ := pickRecLevel_spec (gMotivePi_has_level hu hM)
  have h0m : gmk zero (num 0) ∈ gNat Δ := mem_gNat.2 ⟨zero, 0, rfl, hasNat_natEnv.bzeroT⟩
  obtain ⟨z_syn, z_sem, hz_eq, hz_ty⟩ := (gMotive_app_closed hu hM h0m).1 z hz
  have hz_syn_eq : gSyn z = z_syn := by rw [hz_eq, gSyn_gmk]
  have hzty : BDefEq natEnv Δ (gSyn z) (gSyn z) (.app (gSyn M) zero) := by
    simpa [hz_syn_eq, gSyn_gmk] using hz_ty
  have hsty : BDefEq natEnv Δ (gSyn s) (gSyn s) (stepTy (gSyn M)) := gStepPi_syn_ty hu hM hs
  intro k
  induction k with
  | zero =>
    simp only [gRecN, lit]
    have hiz := (biotaZero_apps hlw (hle.symm ▸ hu) hMty hzty hsty).2
    have hcl := gMotive_app_closed hu hM h0m
    rw [gSyn_gmk] at hcl
    refine hcl.2 (gSyn z) _ (gSem z) hiz.symm ?_
    simpa [hz_eq, gSyn_gmk, gSem_gmk] using hz
  | succ k ih =>
    simp only [gRecN, lit]
    have hkm : gmk (lit k) (num k) ∈ gNat Δ := mem_gNat.2 ⟨lit k, k, rfl, hasNat_natEnv.blitT k⟩
    have hskm : gmk (.app succ (lit k)) (num (k + 1)) ∈ gNat Δ :=
      mem_gNat.2 ⟨.app succ (lit k), k + 1, rfl, hasNat_natEnv.blitT (k + 1)⟩
    obtain ⟨s_syn, s_sem, hs_eq, _, _, hs_app, _, _⟩ := mem_gPi.1 hs
    have hs_syn_eq : gSyn s = s_syn := by rw [hs_eq, gSyn_gmk]
    have hs_sem_eq : gSem s = s_sem := by rw [hs_eq, gSem_gmk]
    have hsk := hs_app (gmk (lit k) (num k)) hkm (by rw [gSyn_gmk]; exact hasNat_natEnv.blitT k)
    rw [gSyn_gmk, app_gSuccV hkm, gSem_gmk] at hsk
    obtain ⟨f', F', hfeq, _, _, hf_app, _, _⟩ := mem_gPi.1 hsk
    obtain ⟨rfl, rfl⟩ := gmk_inj hfeq
    have hrk_ty : BDefEq natEnv Δ (recApp (pickRecLevel Δ u (gSyn M)) (gSyn M) (gSyn z) (gSyn s) (lit k))
        (recApp (pickRecLevel Δ u (gSyn M)) (gSyn M) (gSyn z) (gSyn s) (lit k)) (.app (gSyn M) (lit k)) :=
      brecApp_ty hlw (hle.symm ▸ hu) hMty hzty hsty (hasNat_natEnv.blitT k)
    have hstep := hf_app _ ih (by rw [gSyn_gmk]; exact hrk_ty)
    simp only [gSyn_gmk] at hstep
    rw [hs_syn_eq, hs_sem_eq] at hstep ⊢
    have his := (biotaSucc_apps hlw (hle.symm ▸ hu) hMty hzty hsty (hasNat_natEnv.blitT k)).2
    rw [hs_syn_eq] at his
    have hcl := gMotive_app_closed hu hM hskm
    rw [gSyn_gmk] at hcl
    have hnum : single (num k : ZS) = num (k + 1) := rfl
    exact hcl.2 _ _ _ his.symm (by simpa [recApp, hs_syn_eq, hs_sem_eq, hnum] using hstep)

theorem gRecN_congr {Δ : List VExpr} {u : Nat} (hu : u ≤ 1)
    {M₁ M₂ z₁ z₂ s₁ s₂ : VExpr} {MS zS sS : ZS}
    (hM1 : gmk M₁ MS ∈ gMotivePi Δ u) (hM2 : gmk M₂ MS ∈ gMotivePi Δ u)
    (hMeq : ∃ l : VLevel, l.WF 0 ∧ l.eval [] = u ∧ BDefEq natEnv Δ M₁ M₂ (.forallE nat (.sort l)))
    (hz1 : gmk z₁ zS ∈ app MS (gmk zero (num 0))) (hz2 : gmk z₂ zS ∈ app MS (gmk zero (num 0)))
    (hzeq : BDefEq natEnv Δ z₁ z₂ (.app M₁ zero))
    (hs1 : gmk s₁ sS ∈ gStepPi Δ (gmk M₁ MS)) (hs2 : gmk s₂ sS ∈ gStepPi Δ (gmk M₂ MS))
    (hseq : BDefEq natEnv Δ s₁ s₂ (stepTy M₁)) :
    ∀ k : Nat, gRecN Δ u M₁ z₁ s₁ zS sS k = gRecN Δ u M₂ z₂ s₂ zS sS k := by
  have ⟨hlw1, hle1, hMty1⟩ := pickRecLevel_spec (gMotivePi_has_level hu hM1)
  have ⟨hlw2, hle2, hMty2⟩ := pickRecLevel_spec (gMotivePi_has_level hu hM2)
  rw [gSyn_gmk] at hlw1 hle1 hMty1 hlw2 hle2 hMty2
  obtain ⟨l₀, hl₀w, hl₀e, hM12⟩ := hMeq
  have h0m : gmk zero (num 0) ∈ gNat Δ := mem_gNat.2 ⟨zero, 0, rfl, hasNat_natEnv.bzeroT⟩
  have hzty1 : BDefEq natEnv Δ z₁ z₁ (.app M₁ zero) := hzeq.trans hzeq.symm
  have hsty1 : BDefEq natEnv Δ s₁ s₁ (stepTy M₁) := hseq.trans hseq.symm
  have hzty2 : BDefEq natEnv Δ z₂ z₂ (.app M₂ zero) := by
    have hcl := (gMotive_app_closed hu hM2 h0m).1 (gmk z₂ zS) (by simpa [gSem_gmk] using hz2)
    obtain ⟨_, _, eq, ht⟩ := hcl; obtain ⟨rfl, _⟩ := gmk_inj eq; simpa [gSyn_gmk] using ht
  have hsty2 : BDefEq natEnv Δ s₂ s₂ (stepTy M₂) := by
    simpa [gSyn_gmk] using gStepPi_syn_ty hu hM2 hs2
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [gRecN, ih]
    have hkm : gmk (lit k) (num k) ∈ gNat Δ := mem_gNat.2 ⟨lit k, k, rfl, hasNat_natEnv.blitT k⟩
    obtain ⟨_, _, hseq', _, _, hs_app, _, _⟩ := mem_gPi.1 hs1
    obtain ⟨rfl, rfl⟩ := gmk_inj hseq'
    have hsk := hs_app (gmk (lit k) (num k)) hkm (by rw [gSyn_gmk]; exact hasNat_natEnv.blitT k)
    rw [gSyn_gmk, app_gSuccV hkm, gSem_gmk] at hsk
    obtain ⟨_, _, hfeq, _, _, _, hf_inv, _⟩ := mem_gPi.1 hsk
    obtain ⟨rfl, rfl⟩ := gmk_inj hfeq
    have hr1_mem := gRecN_mem hu hM1 (by simpa [gSem_gmk] using hz1) hs1 k
    have hr2_mem := gRecN_mem hu hM2 (by simpa [gSem_gmk] using hz2) hs2 k
    simp only [gSyn_gmk, gSem_gmk] at hr1_mem hr2_mem
    rw [ih] at hr1_mem
    have hrc1 := brec_const_eq (Δ := Δ) hlw1 hl₀w (hle1.trans hl₀e.symm) (hle1.symm ▸ hu)
    have hrc0 := brec_const_eq (Δ := Δ) hl₀w hlw2 (hl₀e.trans hle2.symm) (hl₀e.symm ▸ hu)
    have hM2_l0 : BDefEq natEnv Δ M₂ M₂ (.forallE nat (.sort l₀)) := hM12.symm.trans hM12
    have ha1 := brecApp_congr (brec_const (Δ := Δ) hl₀w (hl₀e.symm ▸ hu)) hM12 hzeq hseq (hasNat_natEnv.blitT k)
    have haL := brecApp_congr hrc1 hMty1 hzty1 hsty1 (hasNat_natEnv.blitT k)
    have haR0 := brecApp_congr hrc0 hM2_l0 hzty2 hsty2 (hasNat_natEnv.blitT k)
    have hM12k : BDefEq natEnv Δ (.app M₁ (lit k)) (.app M₂ (lit k)) (.sort l₀) :=
      .appDF hM12 (hasNat_natEnv.blitT k)
    rw [gSyn_gmk] at hf_inv
    exact hf_inv _ _ _ (haL.trans (ha1.trans (.defeqDF hM12k.symm haR0))) hr1_mem hr2_mem

theorem gStepPi_congr {Δ : List VExpr} {u : Nat} (hu : u ≤ 1) {M₁ M₂ : VExpr} {MS : ZS} {l : VLevel}
    (hM1 : gmk M₁ MS ∈ gMotivePi Δ u) (_hM2 : gmk M₂ MS ∈ gMotivePi Δ u)
    (hl : l.WF 0) (hle : l.eval [] ≤ 1) (hMeq : BDefEq natEnv Δ M₁ M₂ (.forallE nat (.sort l))) :
    gStepPi Δ (gmk M₁ MS) = gStepPi Δ (gmk M₂ MS) := by
  have hMn : BDefEq natEnv (nat :: Δ) (.app M₁.lift (.bvar 0)) (.app M₂.lift (.bvar 0)) (.sort l) :=
    .appDF (hMeq.weak natEnv_ordered) (.bvar .zero)
  have hMsn : BDefEq natEnv (.app M₁.lift (.bvar 0) :: nat :: Δ)
      (.app M₁.lift.lift (.app succ (.bvar 1))) (.app M₂.lift.lift (.app succ (.bvar 1))) (.sort l) :=
    .appDF ((hMeq.weak natEnv_ordered).weak natEnv_ordered) (.appDF hasNat_natEnv.bsuccT (.bvar (.succ .zero)))
  have hbodyEq : BDefEq natEnv (nat :: Δ)
      (.forallE (.app M₁.lift (.bvar 0)) (.app M₁.lift.lift (.app succ (.bvar 1))))
      (.forallE (.app M₂.lift (.bvar 0)) (.app M₂.lift.lift (.app succ (.bvar 1)))) (.sort (.imax l l)) :=
    .forallEDF hMn hMsn hl hl hle hle
  have hstepEq : BDefEq natEnv Δ (stepTy M₁) (stepTy M₂)
      (.sort (.imax (.succ .zero) (.imax l l))) :=
    .forallEDF hasNat_natEnv.bnatT hbodyEq trivial (by simp [VLevel.WF, hl]) (by decide) (by
      simp only [VLevel.eval]; rcases (by omega : l.eval [] = 0 ∨ l.eval [] = 1) with h | h <;> simp [h, Lean.Nat.imax])
  unfold gStepPi
  simp only [gSyn_gmk, gSem_gmk]
  refine gPi_congr_small (gNat_mem_V0 Δ) (fun _ hn => by simpa [gSem_gmk] using gStepPi_fib_V0 hu hM1 hn) (gNat_closed Δ)
    hstepEq hasNat_natEnv.bnatT hbodyEq rfl fun n hn => ?_
  obtain ⟨t, k, rfl, ht⟩ := mem_gNat.1 hn
  have hMt : BDefEq natEnv Δ (.app M₁ t) (.app M₂ t) (.sort l) := .appDF hMeq (ht.trans ht.symm)
  have hMst : BDefEq natEnv (.app M₁ t :: Δ) (.app M₁.lift (.app succ t.lift))
      (.app M₂.lift (.app succ t.lift)) (.sort l) :=
    .appDF (hMeq.weak natEnv_ordered) (.appDF hasNat_natEnv.bsuccT ((ht.trans ht.symm).weak natEnv_ordered))
  have hpiEq : BDefEq natEnv Δ
      (.forallE (.app M₁ t) (.app M₁.lift (.app succ t.lift)))
      (.forallE (.app M₂ t) (.app M₂.lift (.app succ t.lift))) (.sort (.imax l l)) :=
    .forallEDF hMt hMst hl hl hle hle
  have hsn : gmk (.app succ t) (num (k + 1)) ∈ gNat Δ :=
    mem_gNat.2 ⟨.app succ t, k + 1, rfl, .appDF hasNat_natEnv.bsuccT ht⟩
  have hnum : single (num k : ZS) = num (k + 1) := rfl
  simpa [gSyn_gmk, gSem_gmk, app_gSuccV hn, hnum] using
    gPi_congr_small (by simpa [gSem_gmk] using gMotive_app_V0 hu hM1 hn)
      (fun _ _ => by simpa [gSem_gmk] using gMotive_app_V0 hu hM1 hsn)
      (by simpa [gSyn_gmk, gSem_gmk] using gMotive_app_closed hu hM1 hn)
      hpiEq hMt hMst rfl (fun _ _ => rfl)

theorem gPi_congr_fib {Δ A_syn B_syn X_A} {X_B₁ X_B₂ : ZS → ZS}
    (h : ∀ p ∈ X_A, X_B₁ p = X_B₂ p) :
    gPi Δ A_syn B_syn X_A X_B₁ = gPi Δ A_syn B_syn X_A X_B₂ := by
  have hpi : pi X_A (fun p => gSems (X_B₁ p)) = pi X_A (fun p => gSems (X_B₂ p)) :=
    pi_congr fun p hp => by rw [h p hp]
  have hty : ∀ f, gPiTyOK Δ (.forallE A_syn B_syn) X_A X_B₁ f ↔ gPiTyOK Δ (.forallE A_syn B_syn) X_A X_B₂ f := by
    intro f; unfold gPiTyOK
    have heq : (X_A ∈ V0 ∧ ∀ p ∈ X_A, X_B₁ p ∈ V0) ↔ (X_A ∈ V0 ∧ ∀ p ∈ X_A, X_B₂ p ∈ V0) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h1, fun p hp => h p hp ▸ h2 p hp⟩,
       fun ⟨h1, h2⟩ => ⟨h1, fun p hp => (h p hp).symm ▸ h2 p hp⟩⟩
    by_cases hc : X_A ∈ V0 ∧ ∀ p ∈ X_A, X_B₁ p ∈ V0
    · rw [ite_eq_left hc, ite_eq_left (heq.1 hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h2 => hc (heq.2 h2))]
  refine ext fun q => ?_
  simp only [mem_gPi, hpi, hty]
  constructor
  · rintro ⟨f, F, rfl, hf, hF, happ, hinv, hdom, hfib⟩
    exact ⟨f, F, rfl, hf, hF, fun p hp ha => h p hp ▸ happ p hp ha, hinv, hdom, fun p hp => h p hp ▸ hfib p hp⟩
  · rintro ⟨f, F, rfl, hf, hF, happ, hinv, hdom, hfib⟩
    exact ⟨f, F, rfl, hf, hF, fun p hp ha => (h p hp).symm ▸ happ p hp ha, hinv, hdom, fun p hp => (h p hp).symm ▸ hfib p hp⟩

theorem ginterp_stepPi (Δ : List VExpr) (M z : ZS) (σ : Subst) :
    gPi Δ nat
      ((VExpr.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app succ (.bvar 1)))).subst
        (Subst.lift (scons (gSyn z) (scons (gSyn M) σ)))) (gNat Δ)
      (fun p => gPi Δ
        ((VExpr.app (.bvar 2) (.bvar 0)).subst (scons (gSyn p) (scons (gSyn z) (scons (gSyn M) σ))))
        ((VExpr.app (.bvar 3) (.app succ (.bvar 1))).subst
          (Subst.lift (scons (gSyn p) (scons (gSyn z) (scons (gSyn M) σ)))))
        (app (gSem M) (gmk ((VExpr.bvar 0).subst (scons (gSyn p) (scons (gSyn z) (scons (gSyn M) σ)))) (gSem p)))
        (fun q => app (gSem M)
          (gmk ((VExpr.app succ (.bvar 1)).subst (scons (gSyn q) (scons (gSyn p) (scons (gSyn z) (scons (gSyn M) σ)))))
            (app (gSuccV Δ) (gmk ((VExpr.bvar 1).subst (scons (gSyn q) (scons (gSyn p) (scons (gSyn z) (scons (gSyn M) σ))))) (gSem p)))))) =
      gStepPi Δ M := by
  unfold gStepPi
  have ha : (VExpr.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app succ (.bvar 1)))).subst
      (Subst.lift (scons (gSyn z) (scons (gSyn M) σ))) =
      .forallE (.app (gSyn M).lift (.bvar 0)) (.app (gSyn M).lift.lift (.app succ (.bvar 1))) := by
    simp [succ, VExpr.subst, Subst.lift, VExpr.lift, VExpr.liftN, liftVar, VExpr.liftN_liftN]
  rw [ha]
  refine gPi_congr_fib fun p hp => ?_
  have hp_eq : gmk (gSyn p) (gSem p) = p := (gNat_closed Δ).domOK p hp
  have hb : (VExpr.app (.bvar 2) (.bvar 0)).subst (scons (gSyn p) (scons (gSyn z) (scons (gSyn M) σ))) =
      .app (gSyn M) (gSyn p) := by simp [VExpr.subst]
  have hc : (VExpr.app (.bvar 3) (.app succ (.bvar 1))).subst
      (Subst.lift (scons (gSyn p) (scons (gSyn z) (scons (gSyn M) σ)))) =
      .app (gSyn M).lift (.app succ (gSyn p).lift) := by
    simp [succ, VExpr.subst, Subst.lift, VExpr.lift]
  have hd : (VExpr.bvar 0).subst (scons (gSyn p) (scons (gSyn z) (scons (gSyn M) σ))) = gSyn p := rfl
  rw [hb, hc, hd, hp_eq]
  refine congrArg (gPi Δ _ _ (app (gSem M) p)) (funext fun q => ?_)
  have he : (VExpr.bvar 1).subst (scons (gSyn q) (scons (gSyn p) (scons (gSyn z) (scons (gSyn M) σ)))) = gSyn p := rfl
  rw [he, hp_eq]
  simp [succ, VExpr.subst]

theorem nat_instL (ls : List VLevel) : nat.instL ls = nat := rfl
theorem zero_instL (ls : List VLevel) : zero.instL ls = zero := rfl
theorem succ_instL (ls : List VLevel) : succ.instL ls = succ := rfl

theorem ginterp_recTy {Δ : List VExpr} {l : VLevel} (hl : l.WF 0) (hle : l.eval [] ≤ 1)
    (σ : Subst) (ρ : Nat → ZS) :
    ginterp Δ (recTy.instL [l]) σ ρ =
      gPi Δ (.forallE nat (.sort l))
        (.forallE zeroTy (.forallE succTy (.forallE nat (.app (.bvar 3) (.bvar 0)))))
        (gMotivePi Δ (l.eval [])) fun M =>
      gPi Δ (.app (gSyn M) zero)
        (.forallE (stepTy (gSyn M)).lift (.forallE nat (.app (gSyn M).lift.lift.lift (.bvar 0))))
        (app (gSem M) (gmk zero (num 0))) fun _ =>
      gPi Δ (stepTy (gSyn M)) (.forallE nat (.app (gSyn M).lift.lift (.bvar 0)))
        (gStepPi Δ M) fun _ =>
      gPi Δ nat (.app (gSyn M).lift (.bvar 0)) (gNat Δ) fun n =>
        app (gSem M) n := by
  simp only [recTy, motiveTy, zeroTy, succTy, VExpr.instL, VLevel.inst, List.getD, List.getElem?_cons_zero,
    Option.getD_some, nat_instL, zero_instL, succ_instL, ginterp, ginterp_nat, ginterp_zero,
    ginterp_succ, zcons_zero, zcons_succ]
  rw [show (VExpr.forallE nat (.sort l)).subst σ = .forallE nat (.sort l) by simp [nat, VExpr.subst]]
  rw [show (VExpr.forallE (.app (.bvar 0) zero)
      (.forallE (.forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app succ (.bvar 1)))))
        (.forallE nat (.app (.bvar 3) (.bvar 0))))).subst (Subst.lift σ) =
      .forallE (.app (.bvar 0) zero)
        (.forallE (.forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app succ (.bvar 1)))))
          (.forallE nat (.app (.bvar 3) (.bvar 0)))) by
    simp [nat, zero, succ, VExpr.subst, Subst.lift, VExpr.lift, VExpr.liftN, liftVar]]
  rw [show nat.subst σ = nat from rfl, show (VExpr.sort l).subst (Subst.lift σ) = .sort l from rfl,
    gMotivePi_eq hl hle]
  congr 1; funext M
  have h1 : (VExpr.app (.bvar 0) zero).subst (scons (gSyn M) σ) = .app (gSyn M) zero := by
    simp [zero, VExpr.subst]
  have h2 : (VExpr.forallE (.forallE nat (.forallE (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app succ (.bvar 1)))))
      (.forallE nat (.app (.bvar 3) (.bvar 0)))).subst (Subst.lift (scons (gSyn M) σ)) =
      .forallE (stepTy (gSyn M)).lift (.forallE nat (.app (gSyn M).lift.lift.lift (.bvar 0))) := by
    simp [stepTy, nat, succ, VExpr.subst, Subst.lift, VExpr.lift, VExpr.liftN, liftVar, VExpr.liftN_liftN,
      liftN_liftN_le (gSyn M) 1 1 1 (Nat.le_refl _), liftN_liftN_le (gSyn M) 2 1 2 (Nat.le_refl _)]
  rw [h1, h2, show zero.subst (scons (gSyn M) σ) = zero from rfl]
  congr 1; funext z
  have h3 : (VExpr.forallE nat (.forallE (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app succ (.bvar 1))))).subst (scons (gSyn z) (scons (gSyn M) σ)) =
      stepTy (gSyn M) := by
    simp [stepTy, nat, succ, VExpr.subst, Subst.lift, VExpr.lift, VExpr.liftN, liftVar, VExpr.liftN_liftN]
  have h4 : (VExpr.forallE nat (.app (.bvar 3) (.bvar 0))).subst
      (Subst.lift (scons (gSyn z) (scons (gSyn M) σ))) =
      .forallE nat (.app (gSyn M).lift.lift (.bvar 0)) := by
    simp [nat, VExpr.subst, Subst.lift, VExpr.lift, VExpr.liftN_liftN]
  rw [h3, h4, show nat.subst _ = nat from rfl, ginterp_stepPi]
  congr 1; funext s
  have h5 : (VExpr.app (.bvar 3) (.bvar 0)).subst
      (Subst.lift (scons (gSyn s) (scons (gSyn z) (scons (gSyn M) σ)))) =
      .app (gSyn M).lift (.bvar 0) := by
    simp [VExpr.subst, Subst.lift, VExpr.lift, VExpr.liftN, liftVar]
  rw [show nat.subst _ = nat from rfl, h5]
  exact gPi_congr_fib fun n hn => by
    change app (gSem M) (gmk (gSyn n) (gSem n)) = app (gSem M) n
    rw [(gNat_closed Δ).domOK n hn]

/-- Factored inner membership lemma for `gRecV` at any level `l'` with `l'.eval [] = u`. -/
theorem gRecV_mem_at {Δ : List VExpr} {u : Nat} (hu : u ≤ 1) {l' : VLevel}
    (hlw' : l'.WF 0) (hle' : l'.eval [] = u) {M : ZS}
    (hM : M ∈ gMotivePi Δ u) (hMty : BDefEq natEnv Δ (gSyn M) (gSyn M) (.forallE nat (.sort l'))) :
    gmk (.app (.const ``Nat.rec [l']) (gSyn M))
      (lam (app (gSem M) (gmk zero (num 0))) fun z =>
        lam (gStepPi Δ M) fun s => lam (gNat Δ) fun n =>
          gRecN Δ u (gSyn M) (gSyn z) (gSyn s) (gSem z) (gSem s) (natOf (gSem n))) ∈
      gPi Δ (.app (gSyn M) zero)
        (.forallE (stepTy (gSyn M)).lift (.forallE nat (.app (gSyn M).lift.lift.lift (.bvar 0))))
        (app (gSem M) (gmk zero (num 0))) fun z =>
      gPi Δ (stepTy (gSyn M)) (.forallE nat (.app (gSyn M).lift.lift (.bvar 0)))
        (gStepPi Δ M) fun s =>
      gPi Δ nat (.app (gSyn M).lift (.bvar 0)) (gNat Δ) fun n => app (gSem M) n := by
  have h0m : gmk zero (num 0) ∈ gNat Δ := mem_gNat.2 ⟨zero, 0, rfl, hasNat_natEnv.bzeroT⟩
  have hrec' := brec_const (Δ := Δ) hlw' (hle'.symm ▸ hu)
  have h1 := BDefEq.appDF hrec' hMty
  have he1 : ((VExpr.forallE zeroTy (.forallE succTy (.forallE nat (.app (.bvar 3) (.bvar 0))))).instL [l']).inst (gSyn M) =
      .forallE (.app (gSyn M) zero) (.forallE (stepTy (gSyn M)).lift
        (.forallE nat (.app (gSyn M).lift.lift.lift (.bvar 0)))) := by
    simp only [zeroTy, succTy, stepTy, VExpr.instL, VExpr.inst,
      VExpr.lift, VExpr.liftN, liftVar, instVar]
    simp [VExpr.liftN_liftN, liftN_liftN_le (gSyn M) 1 1 1 (Nat.le_refl _), liftN_liftN_le (gSyn M) 2 1 2 (Nat.le_refl _)]
  rw [he1] at h1
  have hStep : ∀ {z : ZS} (hz : z ∈ app (gSem M) (gmk zero (num 0))),
      gmk (.app (.app (.const ``Nat.rec [l']) (gSyn M)) (gSyn z))
        (lam (gStepPi Δ M) fun s => lam (gNat Δ) fun n =>
          gRecN Δ u (gSyn M) (gSyn z) (gSyn s) (gSem z) (gSem s) (natOf (gSem n))) ∈
        gPi Δ (stepTy (gSyn M)) (.forallE nat (.app (gSyn M).lift.lift (.bvar 0)))
          (gStepPi Δ M) fun s =>
        gPi Δ nat (.app (gSyn M).lift (.bvar 0)) (gNat Δ) fun n => app (gSem M) n := by
    intro z hz
    obtain ⟨z_syn, z_sem, hz_eq, hz_ty⟩ := (gMotive_app_closed hu hM h0m).1 z hz
    have hzty : BDefEq natEnv Δ (gSyn z) (gSyn z) (.app (gSyn M) zero) := by
      simpa [hz_eq, gSyn_gmk] using hz_ty
    have h2 := BDefEq.appDF h1 hzty
    have he2 : (VExpr.forallE (stepTy (gSyn M)).lift (.forallE nat (.app (gSyn M).lift.lift.lift (.bvar 0)))).inst (gSyn z) =
        .forallE (stepTy (gSyn M)) (.forallE nat (.app (gSyn M).lift.lift (.bvar 0))) := by
      simp only [VExpr.inst, VExpr.inst_lift, nat_inst]
      congr 1; congr 1; congr 1
      rw [VExpr.lift, VExpr.lift, VExpr.lift, VExpr.liftN_liftN, VExpr.liftN_liftN, VExpr.liftN_liftN]
      exact inst_liftN_succ (gSyn M) (gSyn z) 2 2 (Nat.le_refl _)
    rw [he2] at h2
    have hInner : ∀ {s : ZS} (hs : s ∈ gStepPi Δ M),
        gmk (.app (.app (.app (.const ``Nat.rec [l']) (gSyn M)) (gSyn z)) (gSyn s))
          (lam (gNat Δ) fun n =>
            gRecN Δ u (gSyn M) (gSyn z) (gSyn s) (gSem z) (gSem s) (natOf (gSem n))) ∈
          gPi Δ nat (.app (gSyn M).lift (.bvar 0)) (gNat Δ) fun n => app (gSem M) n := by
      intro s hs
      have ⟨hlw2, hle2, hMty2⟩ := pickRecLevel_spec (gMotivePi_has_level hu hM)
      have hsty := gStepPi_syn_ty hu hM hs
      have h3 := BDefEq.appDF h2 hsty
      have he3 : (VExpr.forallE nat (.app (gSyn M).lift.lift (.bvar 0))).inst (gSyn s) =
          .forallE nat (.app (gSyn M).lift (.bvar 0)) := by
        simp only [VExpr.inst, nat_inst]
        congr 1; congr 1
        rw [VExpr.lift, VExpr.lift, VExpr.liftN_liftN]
        exact inst_liftN_succ (gSyn M) (gSyn s) 1 1 (Nat.le_refl _)
      rw [he3] at h3
      refine mem_gPi.2 ⟨_, _, rfl, gPiTyOK_of_defeq h3, lam_mem_pi fun n hn => ?_, fun n hn _ => ?_,
        fun _ _ _ _ ha1 ha2 => by rw [app_lam ha1, app_lam ha2, gSem_gmk, gSem_gmk],
        (gNat_closed Δ).domOK, fun n hn => by
          have hcl := gMotive_app_closed hu hM hn
          simpa [VExpr.inst, VExpr.inst_lift] using hcl.2⟩
      · obtain ⟨t, k, rfl, ht⟩ := mem_gNat.1 hn
        rw [gSem_gmk, natOf_num]
        have hkm : gmk (lit k) (num k) ∈ gNat Δ := mem_gNat.2 ⟨lit k, k, rfl, hasNat_natEnv.blitT k⟩
        have hm := gRecN_mem hu hM hz hs k
        rw [← gMotive_app_congr hM hn hkm] at hm
        exact mem_gSems.2 ⟨_, hm, (gSem_gmk _ _).symm⟩
      · obtain ⟨t, k, rfl, ht⟩ := mem_gNat.1 hn
        rw [app_lam hn, gSyn_gmk, gSem_gmk, natOf_num]
        have hkm : gmk (lit k) (num k) ∈ gNat Δ := mem_gNat.2 ⟨lit k, k, rfl, hasNat_natEnv.blitT k⟩
        have hm := gRecN_mem hu hM hz hs k
        rw [← gMotive_app_congr hM hn hkm] at hm
        have hrc := brec_const_eq (Δ := Δ) hlw2 hlw' (hle2.trans hle'.symm) (hle2.symm ▸ hu)
        have ha1 := brecApp_congr hrc hMty2 hzty hsty (hasNat_natEnv.blitT k)
        have ha2 := brecApp_congr hrec' hMty hzty hsty ht.symm
        have hcl := gMotive_app_closed hu hM hn
        rw [gSyn_gmk] at hcl
        have hMt : BDefEq natEnv Δ (.app (gSyn M) (lit k)) (.app (gSyn M) t) (.sort l') :=
          .appDF hMty ht.symm
        exact hcl.2 _ _ _ (.defeqDF hMt (ha1.trans ha2)) hm
    refine mem_gPi.2 ⟨_, _, rfl, gPiTyOK_of_defeq h2,
      lam_mem_pi fun s hs => mem_gSems.2 ⟨_, hInner hs, (gSem_gmk _ _).symm⟩,
      fun s hs _ => by rw [app_lam hs]; exact hInner hs,
      fun s₁ s₂ sS hseq h1s h2s => by
        rw [app_lam h1s, app_lam h2s]
        obtain ⟨M_syn, M_sem, hMeq', _, _, _, _, _⟩ := mem_gPi.1 hM
        subst hMeq'
        refine lam_congr fun n _ => ?_
        simp only [gSyn_gmk, gSem_gmk]
        exact gRecN_congr hu hM hM
          ⟨l', hlw', hle', by simpa [gSyn_gmk] using hMty⟩
          (by simpa [gSem_gmk, hz_eq, gSyn_gmk] using hz)
          (by simpa [gSem_gmk, hz_eq, gSyn_gmk] using hz)
          (by simpa [gSyn_gmk, hz_eq] using hzty)
          (by simpa [gSyn_gmk] using h1s) (by simpa [gSyn_gmk] using h2s)
          (by simpa [gSyn_gmk] using hseq) _,
      gPi_domOK, fun s _ => by
        have he3 : (VExpr.forallE nat (.app (gSyn M).lift.lift (.bvar 0))).inst (gSyn s) =
            .forallE nat (.app (gSyn M).lift (.bvar 0)) := by
          simp only [VExpr.inst, nat_inst]
          congr 1; congr 1
          rw [VExpr.lift, VExpr.lift, VExpr.liftN_liftN]
          exact inst_liftN_succ (gSyn M) (gSyn s) 1 1 (Nat.le_refl _)
        rw [he3]; exact gPi_inv⟩
  refine mem_gPi.2 ⟨_, _, rfl, gPiTyOK_of_defeq h1,
    lam_mem_pi fun z hz => mem_gSems.2 ⟨_, hStep hz, (gSem_gmk _ _).symm⟩,
    fun z hz _ => by rw [app_lam hz]; exact hStep hz,
    fun z₁ z₂ zS hzeq h1z h2z => by
      rw [app_lam h1z, app_lam h2z]
      obtain ⟨M_syn, M_sem, hMeq', _, _, _, _, _⟩ := mem_gPi.1 hM
      subst hMeq'
      refine lam_congr fun s hs => lam_congr fun n _ => ?_
      obtain ⟨s_syn, s_sem, hseq', _, _, _, _, _⟩ := mem_gPi.1 hs
      simp only [gSyn_gmk, gSem_gmk]
      have hsty := gStepPi_syn_ty hu hM hs
      exact gRecN_congr hu hM hM
        ⟨l', hlw', hle', by simpa [gSyn_gmk] using hMty⟩
        (by simpa [gSem_gmk] using h1z) (by simpa [gSem_gmk] using h2z)
        (by simpa [gSyn_gmk] using hzeq)
        (by simpa [hseq'] using hs) (by simpa [hseq'] using hs)
        (by simpa [hseq', gSyn_gmk] using hsty) _,
    (gMotive_app_closed hu hM h0m).domOK, fun z _ => by
      have he2 : (VExpr.forallE (stepTy (gSyn M)).lift (.forallE nat (.app (gSyn M).lift.lift.lift (.bvar 0)))).inst (gSyn z) =
          .forallE (stepTy (gSyn M)) (.forallE nat (.app (gSyn M).lift.lift (.bvar 0))) := by
        simp only [VExpr.inst, VExpr.inst_lift, nat_inst]
        congr 1; congr 1; congr 1
        rw [VExpr.lift, VExpr.lift, VExpr.lift, VExpr.liftN_liftN, VExpr.liftN_liftN, VExpr.liftN_liftN]
        exact inst_liftN_succ (gSyn M) (gSyn z) 2 2 (Nat.le_refl _)
      rw [he2]; exact gPi_inv⟩

theorem gRecV_mem {Δ : List VExpr} {l : VLevel} (hl : l.WF 0) (hle : l.eval [] ≤ 1)
    {σ : Subst} {ρ : Nat → ZS} :
    gmk (.const ``Nat.rec [l]) (gRecV Δ (l.eval [])) ∈ ginterp Δ (recTy.instL [l]) σ ρ := by
  let u := l.eval []
  have hu : u ≤ 1 := hle
  have h0m : gmk zero (num 0) ∈ gNat Δ := mem_gNat.2 ⟨zero, 0, rfl, hasNat_natEnv.bzeroT⟩
  rw [ginterp_recTy hl hle σ ρ]
  refine mem_gPi.2 ⟨_, gRecV Δ u, rfl, gPiTyOK_of_defeq (brec_const hl hle),
    lam_mem_pi fun M hM => ?_,
    fun M hM hMty => by rw [gRecV, app_lam hM]; exact gRecV_mem_at hu hl rfl hM hMty,
    fun M₁ M₂ MS hMeq h1M h2M => by
      rw [gRecV, app_lam h1M, app_lam h2M]
      simp only [gSyn_gmk, gSem_gmk]
      refine lam_congr fun z hz => ?_
      have hst := gStepPi_congr hu h1M h2M hl hle hMeq
      rw [hst]
      refine lam_congr fun s hs => lam_congr fun n _ => ?_
      obtain ⟨z_syn, z_sem, hzeq', hzty⟩ := (gMotive_app_closed hu h1M h0m).1 z (by simpa [gSem_gmk] using hz)
      obtain ⟨s_syn, s_sem, hseq', _, _, _, _, _⟩ := mem_gPi.1 (hst ▸ hs)
      have hsty := gStepPi_syn_ty hu h1M (hst ▸ hs)
      simp only [hzeq', hseq', gSyn_gmk, gSem_gmk] at hzty hsty ⊢
      exact gRecN_congr hu h1M h2M ⟨l, hl, rfl, hMeq⟩
        (hzeq' ▸ hz) (hzeq' ▸ hz) hzty
        (hseq' ▸ hst ▸ hs) (hseq' ▸ hs) hsty _,
    gPi_domOK, fun M _ => by
      have he1 : (VExpr.forallE zeroTy (.forallE succTy (.forallE nat (.app (.bvar 3) (.bvar 0))))).inst (gSyn M) =
          .forallE (.app (gSyn M) zero) (.forallE (stepTy (gSyn M)).lift
            (.forallE nat (.app (gSyn M).lift.lift.lift (.bvar 0)))) := by
        simp only [zeroTy, succTy, stepTy, VExpr.inst, nat_inst, zero_inst, succ_inst,
          VExpr.lift, VExpr.liftN, liftVar, instVar]
        simp [VExpr.liftN_liftN, liftN_liftN_le (gSyn M) 1 1 1 (Nat.le_refl _), liftN_liftN_le (gSyn M) 2 1 2 (Nat.le_refl _)]
      rw [he1]; exact gPi_inv⟩
  have ⟨hlw', hle', hMty'⟩ := pickRecLevel_spec (gMotivePi_has_level hu hM)
  exact mem_gSems.2 ⟨_, gRecV_mem_at hu hlw' hle' hM hMty', (gSem_gmk _ _).symm⟩

theorem gRecV_app {Δ : List VExpr} {u : Nat} {M z s n : ZS}
    (hM : M ∈ gMotivePi Δ u) (hz : z ∈ app (gSem M) (gmk zero (num 0)))
    (hs : s ∈ gStepPi Δ M) (hn : n ∈ gNat Δ) :
    app (app (app (app (gRecV Δ u) M) z) s) n =
      gRecN Δ u (gSyn M) (gSyn z) (gSyn s) (gSem z) (gSem s) (natOf (gSem n)) := by
  rw [gRecV, app_lam hM, app_lam hz, app_lam hs, app_lam hn]

theorem iotaZero_gsound {Δ : List VExpr} {l : VLevel} (hl : l.WF 0) (hle : l.eval [] ≤ 1)
    (σ₁ σ₂ : Subst) (ρ : Nat → ZS) :
    ginterp Δ (iotaZero.lhs.instL [l]) σ₁ ρ = ginterp Δ (iotaZero.rhs.instL [l]) σ₂ ρ ∧
      gmk ((iotaZero.lhs.instL [l]).subst σ₁) (ginterp Δ (iotaZero.lhs.instL [l]) σ₁ ρ) ∈
        ginterp Δ (iotaZero.type.instL [l]) σ₁ ρ := by
  let u := l.eval []
  have hu : u ≤ 1 := hle
  have hcl_lhs : (iotaZero.lhs.instL [l]).ClosedN :=
    (natEnv_ordered.closed.2 hasNat_natEnv.hIotaZero).1.1.instL
  have h0m : gmk zero (num 0) ∈ gNat Δ := mem_gNat.2 ⟨zero, 0, rfl, hasNat_natEnv.bzeroT⟩
  have hR_eq : ∀ σ, ginterp Δ (iotaZero.rhs.instL [l]) σ ρ =
      lam (gMotivePi Δ u) fun M => lam (app (gSem M) (gmk zero (num 0))) fun z =>
        lam (gStepPi Δ M) fun _ => gSem z := fun σ => by
    simp only [iotaZero, VExpr.lams, VExpr.instL, VLevel.inst, List.getD, List.getElem?_cons_zero,
      Option.getD_some, nat_instL, zero_instL, succ_instL, motiveTy, zeroTy, succTy, ginterp,
      ginterp_nat, ginterp_zero, ginterp_succ, scons_zero, scons_succ, zcons_zero, zcons_succ]
    rw [show nat.subst σ = nat from rfl, show (VExpr.sort l).subst (Subst.lift σ) = .sort l from rfl,
      gMotivePi_eq hl hle]
    refine lam_congr fun M _ => ?_
    rw [show zero.subst _ = zero from rfl]
    refine lam_congr fun z _ => ?_
    rw [show nat.subst _ = nat from rfl, ginterp_stepPi]
  have hL_eq : ginterp Δ (iotaZero.lhs.instL [l]) σ₁ ρ =
      lam (gMotivePi Δ u) fun M => lam (app (gSem M) (gmk zero (num 0))) fun z =>
        lam (gStepPi Δ M) fun _ => gSem z := by
    simp only [iotaZero, VExpr.lams, VExpr.appN, VExpr.instL, VLevel.inst, List.getD, List.getElem?_cons_zero,
      Option.getD_some, nat_instL, zero_instL, succ_instL, recC, motiveTy, zeroTy, succTy,
      ginterp, ginterp_nat, ginterp_zero, ginterp_succ, gconst,
      ite_eq_right (show ¬(``Nat.rec : Lean.Name) = ``Nat by decide),
      ite_eq_right (show ¬(``Nat.rec : Lean.Name) = ``Nat.zero by decide),
      ite_eq_right (show ¬(``Nat.rec : Lean.Name) = ``Nat.succ by decide), ite_true,
      List.map_cons, List.map_nil, List.headD_cons, scons_zero, scons_succ, zcons_zero, zcons_succ]
    rw [show nat.subst σ₁ = nat from rfl, show (VExpr.sort l).subst (Subst.lift σ₁) = .sort l from rfl,
      gMotivePi_eq hl hle]
    refine lam_congr fun M hM => ?_
    rw [show zero.subst _ = zero from rfl]
    refine lam_congr fun z hz => ?_
    rw [show nat.subst _ = nat from rfl, ginterp_stepPi]
    refine lam_congr fun s hs => ?_
    obtain ⟨M_syn, M_sem, rfl, _, _, _, _, _⟩ := mem_gPi.1 hM
    obtain ⟨z_syn, z_sem, rfl, _⟩ := (gMotive_app_closed hu hM h0m).1 z hz
    obtain ⟨s_syn, s_sem, rfl, _, _, _, _, _⟩ := mem_gPi.1 hs
    simp only [gSyn_gmk, gSem_gmk, VExpr.subst, scons_zero, scons_succ, zero_subst]
    rw [gRecV_app hM hz hs h0m]; simp [natOf_num, gRecN]
  refine ⟨hL_eq.trans (hR_eq σ₂).symm, ?_⟩
  have hEx : BDefEq natEnv Δ (iotaZero.lhs.instL [l]) (iotaZero.rhs.instL [l]) (iotaZero.type.instL [l]) :=
    .extra hasNat_natEnv.hIotaZero (by simp [hl]) rfl (by simp [hle])
  rw [subst_closedN hcl_lhs, hL_eq]
  have hT_eq : ginterp Δ (iotaZero.type.instL [l]) σ₁ ρ =
      gPi Δ (.forallE nat (.sort l)) (.forallE zeroTy (.forallE succTy (.app (.bvar 2) zero)))
        (gMotivePi Δ u) fun M =>
      gPi Δ (.app (gSyn M) zero) (.forallE (stepTy (gSyn M)).lift (.app (gSyn M).lift.lift zero))
        (app (gSem M) (gmk zero (num 0))) fun z =>
      gPi Δ (stepTy (gSyn M)) (.app (gSyn M).lift zero)
        (gStepPi Δ M) fun _ => app (gSem M) (gmk zero (num 0)) := by
    simp only [iotaZero, VExpr.foralls, VExpr.instL, VLevel.inst, List.getD, List.getElem?_cons_zero,
      Option.getD_some, nat_instL, zero_instL, succ_instL, motiveTy, zeroTy, succTy, ginterp,
      ginterp_nat, ginterp_zero, ginterp_succ, scons_zero, scons_succ, zcons_zero, zcons_succ]
    rw [show (VExpr.forallE nat (.sort l)).subst σ₁ = .forallE nat (.sort l) by simp [nat, VExpr.subst]]
    rw [show (VExpr.forallE (.app (.bvar 0) zero)
        (.forallE (.forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app succ (.bvar 1)))))
          (.app (.bvar 2) zero))).subst (Subst.lift σ₁) =
        .forallE (.app (.bvar 0) zero)
          (.forallE (.forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app succ (.bvar 1)))))
            (.app (.bvar 2) zero)) by simp [nat, zero, succ, VExpr.subst, Subst.lift, VExpr.lift, VExpr.liftN, liftVar]]
    rw [show nat.subst σ₁ = nat from rfl, show (VExpr.sort l).subst (Subst.lift σ₁) = .sort l from rfl,
      gMotivePi_eq hl hle]
    congr 1; funext M
    rw [show (VExpr.app (.bvar 0) zero).subst (scons (gSyn M) σ₁) = .app (gSyn M) zero by simp [zero, VExpr.subst],
      show (VExpr.forallE (.forallE nat (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 3) (.app succ (.bvar 1))))) (.app (.bvar 2) zero)).subst (Subst.lift (scons (gSyn M) σ₁)) =
        .forallE (stepTy (gSyn M)).lift (.app (gSyn M).lift.lift zero) by
        simp [stepTy, nat, zero, succ, VExpr.subst, Subst.lift, VExpr.lift, VExpr.liftN, liftVar, VExpr.liftN_liftN,
          liftN_liftN_le (gSyn M) 1 1 1 (Nat.le_refl _), liftN_liftN_le (gSyn M) 2 1 2 (Nat.le_refl _)],
      show zero.subst _ = zero from rfl]
    congr 1; funext z
    rw [show (VExpr.forallE nat (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 3) (.app succ (.bvar 1))))).subst (scons (gSyn z) (scons (gSyn M) σ₁)) = stepTy (gSyn M) by
        simp [stepTy, nat, succ, VExpr.subst, Subst.lift, VExpr.lift, VExpr.liftN, liftVar, VExpr.liftN_liftN],
      show (VExpr.app (.bvar 2) zero).subst (Subst.lift (scons (gSyn z) (scons (gSyn M) σ₁))) = .app (gSyn M).lift zero by
        simp [zero, VExpr.subst, Subst.lift, VExpr.lift, VExpr.liftN, liftVar],
      show nat.subst _ = nat from rfl, ginterp_stepPi]
    exact congrArg (gPi Δ _ _ _) (funext fun _ => by rw [show zero.subst _ = zero from rfl])
  rw [hT_eq]
  have hIzL : ∀ {M : ZS} {l' : VLevel} (hlw' : l'.WF 0) (hle' : l'.eval [] = u),
      M ∈ gMotivePi Δ u → BDefEq natEnv Δ (gSyn M) (gSyn M) (.forallE nat (.sort l')) →
      gmk (.app (iotaZero.lhs.instL [l']) (gSyn M))
        (lam (app (gSem M) (gmk zero (num 0))) fun z => lam (gStepPi Δ M) fun _ => gSem z) ∈
        gPi Δ (.app (gSyn M) zero) (.forallE (stepTy (gSyn M)).lift (.app (gSyn M).lift.lift zero))
          (app (gSem M) (gmk zero (num 0))) fun z =>
        gPi Δ (stepTy (gSyn M)) (.app (gSyn M).lift zero)
          (gStepPi Δ M) fun _ => app (gSem M) (gmk zero (num 0)) := by
    intro M l' hlw' hle' hM hMty
    have hEx' : BDefEq natEnv Δ (iotaZero.lhs.instL [l']) (iotaZero.rhs.instL [l']) (iotaZero.type.instL [l']) :=
      .extra hasNat_natEnv.hIotaZero (by simp [hlw']) rfl (by simp [hle', hu])
    have h1 := BDefEq.appDF (hEx'.trans hEx'.symm) hMty
    simp only [VExpr.foralls] at h1
    have he1 : ((VExpr.forallE zeroTy (.forallE succTy (.app (.bvar 2) zero))).instL [l']).inst (gSyn M) =
        .forallE (.app (gSyn M) zero) (.forallE (stepTy (gSyn M)).lift (.app (gSyn M).lift.lift zero)) := by
      simp only [zeroTy, succTy, stepTy, VExpr.instL, VExpr.inst, nat_inst, zero_inst, succ_inst,
        VExpr.lift, VExpr.liftN, liftVar, instVar]
      simp [VExpr.liftN_liftN, liftN_liftN_le (gSyn M) 1 1 1 (Nat.le_refl _), liftN_liftN_le (gSyn M) 2 1 2 (Nat.le_refl _)]
    rw [he1] at h1
    have hInner : ∀ {z : ZS} (hz : z ∈ app (gSem M) (gmk zero (num 0))),
        gmk (.app (.app (iotaZero.lhs.instL [l']) (gSyn M)) (gSyn z))
          (lam (gStepPi Δ M) fun _ => gSem z) ∈
          gPi Δ (stepTy (gSyn M)) (.app (gSyn M).lift zero)
            (gStepPi Δ M) fun _ => app (gSem M) (gmk zero (num 0)) := by
      intro z hz
      obtain ⟨z_syn, z_sem, hz_eq, hz_ty⟩ := (gMotive_app_closed hu hM h0m).1 z hz
      have hzty : BDefEq natEnv Δ (gSyn z) (gSyn z) (.app (gSyn M) zero) := by
        simpa [hz_eq, gSyn_gmk] using hz_ty
      have h2 := BDefEq.appDF h1 hzty
      have he2 : (VExpr.forallE (stepTy (gSyn M)).lift (.app (gSyn M).lift.lift zero)).inst (gSyn z) =
          .forallE (stepTy (gSyn M)) (.app (gSyn M).lift zero) := by
        simp only [VExpr.inst, VExpr.inst_lift, zero_inst]
        congr 1; congr 1
        rw [VExpr.lift, VExpr.lift, VExpr.liftN_liftN]
        exact inst_liftN_succ (gSyn M) (gSyn z) 1 1 (Nat.le_refl _)
      rw [he2] at h2
      refine mem_gPi.2 ⟨_, _, rfl, gPiTyOK_of_defeq h2, lam_mem_pi fun _ _ => mem_gSems.2 ⟨z, hz, rfl⟩,
        fun s hs _ => by
          rw [app_lam hs]
          have hsty := gStepPi_syn_ty hu hM hs
          have h4 := (biotaZero_apps hlw' (hle'.symm ▸ hu) hMty hzty hsty).1
          have hcl := gMotive_app_closed hu hM h0m
          rw [gSyn_gmk] at hcl
          exact hcl.2 (gSyn z) _ (gSem z) h4.symm (by simpa [hz_eq, gSyn_gmk, gSem_gmk] using hz),
        fun _ _ _ _ hs1 hs2 => by rw [app_lam hs1, app_lam hs2],
        gPi_domOK, fun _ _ => by
          have hcl := gMotive_app_closed hu hM h0m
          simpa [VExpr.inst, VExpr.inst_lift, zero_inst, gSyn_gmk] using hcl.2⟩
    refine mem_gPi.2 ⟨_, _, rfl, gPiTyOK_of_defeq h1,
      lam_mem_pi fun z hz => mem_gSems.2 ⟨_, hInner hz, (gSem_gmk _ _).symm⟩,
      fun z hz _ => by rw [app_lam hz]; exact hInner hz,
      fun _ _ _ _ hz1 hz2 => by rw [app_lam hz1, app_lam hz2, gSem_gmk, gSem_gmk],
      (gMotive_app_closed hu hM h0m).domOK, fun z _ => by
        have he2 : (VExpr.forallE (stepTy (gSyn M)).lift (.app (gSyn M).lift.lift zero)).inst (gSyn z) =
            .forallE (stepTy (gSyn M)) (.app (gSyn M).lift zero) := by
          simp only [VExpr.inst, VExpr.inst_lift, zero_inst]
          congr 1; congr 1
          rw [VExpr.lift, VExpr.lift, VExpr.liftN_liftN]
          exact inst_liftN_succ (gSyn M) (gSyn z) 1 1 (Nat.le_refl _)
        rw [he2]; exact gPi_inv⟩
  refine mem_gPi.2 ⟨_, _, rfl, gPiTyOK_of_defeq (hEx.trans hEx.symm),
    lam_mem_pi fun M hM => ?_,
    fun M hM hMty => by rw [app_lam hM]; exact hIzL hl rfl hM hMty,
    fun M₁ M₂ MS hMeq h1M h2M => by
      rw [app_lam h1M, app_lam h2M, gSem_gmk, gSem_gmk]
      exact lam_congr fun z _ => by rw [gStepPi_congr hu h1M h2M hl hle hMeq],
    gPi_domOK, fun M _ => by
      have he1 : (VExpr.forallE zeroTy (.forallE succTy (.app (.bvar 2) zero))).inst (gSyn M) =
          .forallE (.app (gSyn M) zero) (.forallE (stepTy (gSyn M)).lift (.app (gSyn M).lift.lift zero)) := by
        simp only [zeroTy, succTy, stepTy, VExpr.inst, nat_inst, zero_inst, succ_inst,
          VExpr.lift, VExpr.liftN, liftVar, instVar]
        simp [VExpr.liftN_liftN, liftN_liftN_le (gSyn M) 1 1 1 (Nat.le_refl _), liftN_liftN_le (gSyn M) 2 1 2 (Nat.le_refl _)]
      rw [he1]; exact gPi_inv⟩
  have ⟨hlw', hle', hMty'⟩ := pickRecLevel_spec (gMotivePi_has_level hu hM)
  exact mem_gSems.2 ⟨_, hIzL hlw' hle' hM hMty', (gSem_gmk _ _).symm⟩

theorem iotaSucc_gsound {Δ : List VExpr} {l : VLevel} (hl : l.WF 0) (hle : l.eval [] ≤ 1)
    (σ₁ σ₂ : Subst) (ρ : Nat → ZS) :
    ginterp Δ (iotaSucc.lhs.instL [l]) σ₁ ρ = ginterp Δ (iotaSucc.rhs.instL [l]) σ₂ ρ ∧
      gmk ((iotaSucc.lhs.instL [l]).subst σ₁) (ginterp Δ (iotaSucc.lhs.instL [l]) σ₁ ρ) ∈
        ginterp Δ (iotaSucc.type.instL [l]) σ₁ ρ := by
  let u := l.eval []
  have hu : u ≤ 1 := hle
  have hcl_lhs : (iotaSucc.lhs.instL [l]).ClosedN :=
    (natEnv_ordered.closed.2 hasNat_natEnv.hIotaSucc).1.1.instL
  have h0m : gmk zero (num 0) ∈ gNat Δ := mem_gNat.2 ⟨zero, 0, rfl, hasNat_natEnv.bzeroT⟩
  have hLHS_eq : ginterp Δ (iotaSucc.lhs.instL [l]) σ₁ ρ =
      lam (gMotivePi Δ u) fun M => lam (app (gSem M) (gmk zero (num 0))) fun z =>
        lam (gStepPi Δ M) fun s => lam (gNat Δ) fun n =>
          gRecN Δ u (gSyn M) (gSyn z) (gSyn s) (gSem z) (gSem s) (natOf (gSem n) + 1) := by
    simp only [iotaSucc, VExpr.lams, VExpr.appN, VExpr.instL, VLevel.inst, List.getD, List.getElem?_cons_zero,
      Option.getD_some, nat_instL, zero_instL, succ_instL, recC, motiveTy, zeroTy, succTy,
      ginterp, ginterp_nat, ginterp_zero, ginterp_succ, gconst,
      ite_eq_right (show ¬(``Nat.rec : Lean.Name) = ``Nat by decide),
      ite_eq_right (show ¬(``Nat.rec : Lean.Name) = ``Nat.zero by decide),
      ite_eq_right (show ¬(``Nat.rec : Lean.Name) = ``Nat.succ by decide), ite_true,
      List.map_cons, List.map_nil, List.headD_cons, scons_zero, scons_succ, zcons_zero, zcons_succ]
    rw [show nat.subst σ₁ = nat from rfl, show (VExpr.sort l).subst (Subst.lift σ₁) = .sort l from rfl,
      gMotivePi_eq hl hle]
    refine lam_congr fun M hM => ?_
    rw [show zero.subst _ = zero from rfl]
    refine lam_congr fun z hz => ?_
    rw [show nat.subst _ = nat from rfl, ginterp_stepPi]
    refine lam_congr fun s hs => lam_congr fun n hn => ?_
    obtain ⟨M_syn, M_sem, rfl, _, _, _, _, _⟩ := mem_gPi.1 hM
    obtain ⟨z_syn, z_sem, rfl, _⟩ := (gMotive_app_closed hu hM h0m).1 z hz
    obtain ⟨s_syn, s_sem, rfl, _, _, _, _, _⟩ := mem_gPi.1 hs
    obtain ⟨t, k, rfl, ht⟩ := mem_gNat.1 hn
    have hsn : gmk (.app succ t) (num (k + 1)) ∈ gNat Δ :=
      mem_gNat.2 ⟨.app succ t, k + 1, rfl, .appDF hasNat_natEnv.bsuccT ht⟩
    have hnum : single (num k : ZS) = num (k + 1) := rfl
    simp only [gSyn_gmk, gSem_gmk, VExpr.subst, scons_zero, scons_succ, succ_subst, app_gSuccV hn, hnum]
    rw [gRecV_app hM hz hs hsn, gSyn_gmk, gSyn_gmk, gSyn_gmk, gSem_gmk, gSem_gmk, gSem_gmk,
      natOf_num, natOf_num]
  have hRHS_eq : ginterp Δ (iotaSucc.rhs.instL [l]) σ₂ ρ =
      lam (gMotivePi Δ u) fun M => lam (app (gSem M) (gmk zero (num 0))) fun z =>
        lam (gStepPi Δ M) fun s => lam (gNat Δ) fun n =>
          gRecN Δ u (gSyn M) (gSyn z) (gSyn s) (gSem z) (gSem s) (natOf (gSem n) + 1) := by
    simp only [iotaSucc, VExpr.lams, VExpr.appN, VExpr.instL, VLevel.inst, List.getD, List.getElem?_cons_zero,
      Option.getD_some, nat_instL, zero_instL, succ_instL, recC, motiveTy, zeroTy, succTy,
      ginterp, ginterp_nat, ginterp_zero, ginterp_succ, gconst,
      ite_eq_right (show ¬(``Nat.rec : Lean.Name) = ``Nat by decide),
      ite_eq_right (show ¬(``Nat.rec : Lean.Name) = ``Nat.zero by decide),
      ite_eq_right (show ¬(``Nat.rec : Lean.Name) = ``Nat.succ by decide), ite_true,
      List.map_cons, List.map_nil, List.headD_cons, scons_zero, scons_succ, zcons_zero, zcons_succ]
    rw [show nat.subst σ₂ = nat from rfl, show (VExpr.sort l).subst (Subst.lift σ₂) = .sort l from rfl,
      gMotivePi_eq hl hle]
    refine lam_congr fun M hM => ?_
    rw [show zero.subst _ = zero from rfl]
    refine lam_congr fun z hz => ?_
    rw [show nat.subst _ = nat from rfl, ginterp_stepPi]
    refine lam_congr fun s hs => lam_congr fun n hn => ?_
    obtain ⟨M_syn, M_sem, rfl, _, _, _, _, _⟩ := mem_gPi.1 hM
    obtain ⟨z_syn, z_sem, rfl, hz_ty⟩ := (gMotive_app_closed hu hM h0m).1 z hz
    obtain ⟨s_syn, s_sem, rfl, _, _, hs_app, hs_inv, _⟩ := mem_gPi.1 hs
    obtain ⟨t, k, rfl, ht⟩ := mem_gNat.1 hn
    have hkm : gmk (lit k) (num k) ∈ gNat Δ := mem_gNat.2 ⟨lit k, k, rfl, hasNat_natEnv.blitT k⟩
    simp only [gSyn_gmk, gSem_gmk, VExpr.subst, scons_zero, scons_succ]
    rw [gRecV_app hM hz hs hn, gSyn_gmk, gSyn_gmk, gSyn_gmk, gSem_gmk, gSem_gmk, gSem_gmk, natOf_num]
    simp only [gRecN]
    rw [hs_inv t (lit k) (num k) ht hn hkm]
    have hsk := hs_app (gmk (lit k) (num k)) hkm (by rw [gSyn_gmk]; exact hasNat_natEnv.blitT k)
    rw [gSyn_gmk, app_gSuccV hkm, gSem_gmk] at hsk
    obtain ⟨_, _, hfeq, _, _, _, hf_inv, _⟩ := mem_gPi.1 hsk
    obtain ⟨rfl, rfl⟩ := gmk_inj hfeq
    have ⟨hlw', hle', hMty'⟩ := pickRecLevel_spec (gMotivePi_has_level hu hM)
    rw [gSyn_gmk] at hlw' hle' hMty'
    have hzty : BDefEq natEnv Δ z_syn z_syn (.app M_syn zero) := by simpa [gSyn_gmk] using hz_ty
    have hsty : BDefEq natEnv Δ s_syn s_syn (stepTy M_syn) := by simpa [gSyn_gmk] using gStepPi_syn_ty hu hM hs
    have hrk_mem := gRecN_mem hu hM hz hs k
    simp only [gSyn_gmk, gSem_gmk] at hrk_mem
    have hrc := brec_const_eq (Δ := Δ) hlw' hl hle' (hle'.symm ▸ hu)
    have ha1 := brecApp_congr hrc hMty' hzty hsty ht.symm
    have hrt_mem : gmk (recApp l M_syn z_syn s_syn t) (gRecN Δ u M_syn z_syn s_syn z_sem s_sem k) ∈
        app M_sem (gmk (lit k) (num k)) := by
      have hcl := gMotive_app_closed hu hM hkm
      simp only [gSyn_gmk, gSem_gmk] at hcl
      exact hcl.2 _ _ _ ha1 hrk_mem
    rw [gSyn_gmk] at hf_inv
    exact hf_inv _ _ _ ha1.symm hrt_mem hrk_mem
  refine ⟨hLHS_eq.trans hRHS_eq.symm, ?_⟩
  have hEx : BDefEq natEnv Δ (iotaSucc.lhs.instL [l]) (iotaSucc.rhs.instL [l]) (iotaSucc.type.instL [l]) :=
    .extra hasNat_natEnv.hIotaSucc (by simp [hl]) rfl (by simp [hle])
  rw [subst_closedN hcl_lhs, hLHS_eq]
  have hT_eq : ginterp Δ (iotaSucc.type.instL [l]) σ₁ ρ =
      gPi Δ (.forallE nat (.sort l))
        (.forallE zeroTy (.forallE succTy (.forallE nat (.app (.bvar 3) (.app succ (.bvar 0))))))
        (gMotivePi Δ u) fun M =>
      gPi Δ (.app (gSyn M) zero)
        (.forallE (stepTy (gSyn M)).lift (.forallE nat (.app (gSyn M).lift.lift.lift (.app succ (.bvar 0)))))
        (app (gSem M) (gmk zero (num 0))) fun z =>
      gPi Δ (stepTy (gSyn M)) (.forallE nat (.app (gSyn M).lift.lift (.app succ (.bvar 0))))
        (gStepPi Δ M) fun s =>
      gPi Δ nat (.app (gSyn M).lift (.app succ (.bvar 0))) (gNat Δ) fun n =>
        app (gSem M) (gmk (.app succ (gSyn n)) (app (gSuccV Δ) n)) := by
    simp only [iotaSucc, VExpr.foralls, VExpr.instL, VLevel.inst, List.getD, List.getElem?_cons_zero,
      Option.getD_some, nat_instL, zero_instL, succ_instL, motiveTy, zeroTy, succTy, ginterp,
      ginterp_nat, ginterp_zero, ginterp_succ, scons_zero, scons_succ, zcons_zero, zcons_succ]
    rw [show (VExpr.forallE nat (.sort l)).subst σ₁ = .forallE nat (.sort l) by simp [nat, VExpr.subst]]
    rw [show (VExpr.forallE (.app (.bvar 0) zero)
        (.forallE (.forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app succ (.bvar 1)))))
          (.forallE nat (.app (.bvar 3) (.app succ (.bvar 0)))))).subst (Subst.lift σ₁) =
        .forallE (.app (.bvar 0) zero)
          (.forallE (.forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app succ (.bvar 1)))))
            (.forallE nat (.app (.bvar 3) (.app succ (.bvar 0))))) by
        simp [nat, zero, succ, VExpr.subst, Subst.lift, VExpr.lift, VExpr.liftN, liftVar]]
    rw [show nat.subst σ₁ = nat from rfl, show (VExpr.sort l).subst (Subst.lift σ₁) = .sort l from rfl,
      gMotivePi_eq hl hle]
    congr 1; funext M
    rw [show (VExpr.app (.bvar 0) zero).subst (scons (gSyn M) σ₁) = .app (gSyn M) zero by simp [zero, VExpr.subst],
      show (VExpr.forallE (.forallE nat (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 3) (.app succ (.bvar 1)))))
        (.forallE nat (.app (.bvar 3) (.app succ (.bvar 0))))).subst (Subst.lift (scons (gSyn M) σ₁)) =
        .forallE (stepTy (gSyn M)).lift (.forallE nat (.app (gSyn M).lift.lift.lift (.app succ (.bvar 0)))) by
        simp [stepTy, nat, succ, VExpr.subst, Subst.lift, VExpr.lift, VExpr.liftN, liftVar, VExpr.liftN_liftN,
          liftN_liftN_le (gSyn M) 1 1 1 (Nat.le_refl _), liftN_liftN_le (gSyn M) 2 1 2 (Nat.le_refl _)],
      show zero.subst _ = zero from rfl]
    congr 1; funext z
    rw [show (VExpr.forallE nat (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 3) (.app succ (.bvar 1))))).subst (scons (gSyn z) (scons (gSyn M) σ₁)) = stepTy (gSyn M) by
        simp [stepTy, nat, succ, VExpr.subst, Subst.lift, VExpr.lift, VExpr.liftN, liftVar, VExpr.liftN_liftN],
      show (VExpr.forallE nat (.app (.bvar 3) (.app succ (.bvar 0)))).subst
        (Subst.lift (scons (gSyn z) (scons (gSyn M) σ₁))) =
        .forallE nat (.app (gSyn M).lift.lift (.app succ (.bvar 0))) by
        simp [nat, succ, VExpr.subst, Subst.lift, VExpr.lift, VExpr.liftN, liftVar, VExpr.liftN_liftN],
      show nat.subst _ = nat from rfl, ginterp_stepPi]
    congr 1; funext s
    rw [show nat.subst _ = nat from rfl,
      show (VExpr.app (.bvar 3) (.app succ (.bvar 0))).subst
        (Subst.lift (scons (gSyn s) (scons (gSyn z) (scons (gSyn M) σ₁)))) =
        .app (gSyn M).lift (.app succ (.bvar 0)) by
        simp [succ, VExpr.subst, Subst.lift, VExpr.lift]]
    refine gPi_congr_fib fun n hn => ?_
    change app (gSem M) (gmk (.app succ (gSyn n)) (app (gSuccV Δ) (gmk (gSyn n) (gSem n)))) = _
    rw [(gNat_closed Δ).domOK n hn]
  rw [hT_eq]
  have hIsL : ∀ {M : ZS} {l' : VLevel} (hlw' : l'.WF 0) (hle' : l'.eval [] = u),
      M ∈ gMotivePi Δ u → BDefEq natEnv Δ (gSyn M) (gSyn M) (.forallE nat (.sort l')) →
      gmk (.app (iotaSucc.lhs.instL [l']) (gSyn M))
        (lam (app (gSem M) (gmk zero (num 0))) fun z => lam (gStepPi Δ M) fun s =>
          lam (gNat Δ) fun n => gRecN Δ u (gSyn M) (gSyn z) (gSyn s) (gSem z) (gSem s) (natOf (gSem n) + 1)) ∈
        gPi Δ (.app (gSyn M) zero)
          (.forallE (stepTy (gSyn M)).lift (.forallE nat (.app (gSyn M).lift.lift.lift (.app succ (.bvar 0)))))
          (app (gSem M) (gmk zero (num 0))) fun z =>
        gPi Δ (stepTy (gSyn M)) (.forallE nat (.app (gSyn M).lift.lift (.app succ (.bvar 0))))
          (gStepPi Δ M) fun s =>
        gPi Δ nat (.app (gSyn M).lift (.app succ (.bvar 0))) (gNat Δ) fun n =>
          app (gSem M) (gmk (.app succ (gSyn n)) (app (gSuccV Δ) n)) := by
    intro M l' hlw' hle' hM hMty
    have hEx' : BDefEq natEnv Δ (iotaSucc.lhs.instL [l']) (iotaSucc.rhs.instL [l']) (iotaSucc.type.instL [l']) :=
      .extra hasNat_natEnv.hIotaSucc (by simp [hlw']) rfl (by simp [hle', hu])
    have h1 := BDefEq.appDF (hEx'.trans hEx'.symm) hMty
    simp only [VExpr.foralls] at h1
    have he1 : ((VExpr.forallE zeroTy (.forallE succTy (.forallE nat (.app (.bvar 3) (.app succ (.bvar 0)))))).instL [l']).inst (gSyn M) =
        .forallE (.app (gSyn M) zero) (.forallE (stepTy (gSyn M)).lift
          (.forallE nat (.app (gSyn M).lift.lift.lift (.app succ (.bvar 0))))) := by
      simp only [zeroTy, succTy, stepTy, VExpr.instL, VExpr.inst, nat_inst, zero_inst, succ_inst,
        VExpr.lift, VExpr.liftN, liftVar, instVar]
      simp [VExpr.liftN_liftN, liftN_liftN_le (gSyn M) 1 1 1 (Nat.le_refl _), liftN_liftN_le (gSyn M) 2 1 2 (Nat.le_refl _)]
    rw [he1] at h1
    have hstep_mem : ∀ {z : ZS} (hz : z ∈ app (gSem M) (gmk zero (num 0))),
        gmk (.app (.app (iotaSucc.lhs.instL [l']) (gSyn M)) (gSyn z))
          (lam (gStepPi Δ M) fun s => lam (gNat Δ) fun n =>
            gRecN Δ u (gSyn M) (gSyn z) (gSyn s) (gSem z) (gSem s) (natOf (gSem n) + 1)) ∈
          gPi Δ (stepTy (gSyn M)) (.forallE nat (.app (gSyn M).lift.lift (.app succ (.bvar 0))))
            (gStepPi Δ M) fun s =>
          gPi Δ nat (.app (gSyn M).lift (.app succ (.bvar 0))) (gNat Δ) fun n =>
            app (gSem M) (gmk (.app succ (gSyn n)) (app (gSuccV Δ) n)) := by
      intro z hz
      obtain ⟨z_syn, z_sem, hz_eq, hz_ty⟩ := (gMotive_app_closed hu hM h0m).1 z hz
      have hzty : BDefEq natEnv Δ (gSyn z) (gSyn z) (.app (gSyn M) zero) := by
        simpa [hz_eq, gSyn_gmk] using hz_ty
      have h2 := BDefEq.appDF h1 hzty
      have he2 : (VExpr.forallE (stepTy (gSyn M)).lift
          (.forallE nat (.app (gSyn M).lift.lift.lift (.app succ (.bvar 0))))).inst (gSyn z) =
          .forallE (stepTy (gSyn M)) (.forallE nat (.app (gSyn M).lift.lift (.app succ (.bvar 0)))) := by
        simp only [VExpr.inst, VExpr.inst_lift, nat_inst, succ_inst]
        congr 1; congr 1; congr 1
        rw [VExpr.lift, VExpr.lift, VExpr.lift, VExpr.liftN_liftN, VExpr.liftN_liftN, VExpr.liftN_liftN]
        exact inst_liftN_succ (gSyn M) (gSyn z) 2 2 (Nat.le_refl _)
      rw [he2] at h2
      have hnat_mem : ∀ {s : ZS} (hs : s ∈ gStepPi Δ M),
          gmk (.app (.app (.app (iotaSucc.lhs.instL [l']) (gSyn M)) (gSyn z)) (gSyn s))
            (lam (gNat Δ) fun n =>
              gRecN Δ u (gSyn M) (gSyn z) (gSyn s) (gSem z) (gSem s) (natOf (gSem n) + 1)) ∈
            gPi Δ nat (.app (gSyn M).lift (.app succ (.bvar 0))) (gNat Δ) fun n =>
              app (gSem M) (gmk (.app succ (gSyn n)) (app (gSuccV Δ) n)) := by
        intro s hs
        have hsty := gStepPi_syn_ty hu hM hs
        have h3 := BDefEq.appDF h2 hsty
        have he3 : (VExpr.forallE nat (.app (gSyn M).lift.lift (.app succ (.bvar 0)))).inst (gSyn s) =
            .forallE nat (.app (gSyn M).lift (.app succ (.bvar 0))) := by
          simp only [VExpr.inst, nat_inst, succ_inst]
          congr 1; congr 1
          rw [VExpr.lift, VExpr.lift, VExpr.liftN_liftN]
          exact inst_liftN_succ (gSyn M) (gSyn s) 1 1 (Nat.le_refl _)
        rw [he3] at h3
        refine mem_gPi.2 ⟨_, _, rfl, gPiTyOK_of_defeq h3, lam_mem_pi fun n hn => ?_, fun n hn _ => ?_,
          fun _ _ _ _ ha1 ha2 => by rw [app_lam ha1, app_lam ha2, gSem_gmk, gSem_gmk],
          (gNat_closed Δ).domOK, fun n hn => by
            obtain ⟨t, k, rfl, ht⟩ := mem_gNat.1 hn
            have hsn : gmk (.app succ t) (num (k + 1)) ∈ gNat Δ :=
              mem_gNat.2 ⟨.app succ t, k + 1, rfl, .appDF hasNat_natEnv.bsuccT ht⟩
            have hnum : single (num k : ZS) = num (k + 1) := rfl
            have hcl := gMotive_app_closed hu hM hsn
            simpa [VExpr.inst, VExpr.inst_lift, succ_inst, gSyn_gmk, gSem_gmk, app_gSuccV hn, hnum] using hcl.2⟩
        · obtain ⟨t, k, rfl, ht⟩ := mem_gNat.1 hn
          have hsn : gmk (.app succ t) (num (k + 1)) ∈ gNat Δ :=
            mem_gNat.2 ⟨.app succ t, k + 1, rfl, .appDF hasNat_natEnv.bsuccT ht⟩
          have hskm : gmk (lit (k + 1)) (num (k + 1)) ∈ gNat Δ :=
            mem_gNat.2 ⟨lit (k + 1), k + 1, rfl, hasNat_natEnv.blitT (k + 1)⟩
          have hnum : single (num k : ZS) = num (k + 1) := rfl
          rw [gSem_gmk, natOf_num, gSyn_gmk, app_gSuccV hn, gSem_gmk, hnum]
          have hm := gRecN_mem hu hM hz hs (k + 1)
          rw [← gMotive_app_congr hM hsn hskm] at hm
          exact mem_gSems.2 ⟨_, hm, (gSem_gmk _ _).symm⟩
        · obtain ⟨t, k, rfl, ht⟩ := mem_gNat.1 hn
          have hsn : gmk (.app succ t) (num (k + 1)) ∈ gNat Δ :=
            mem_gNat.2 ⟨.app succ t, k + 1, rfl, .appDF hasNat_natEnv.bsuccT ht⟩
          have hskm : gmk (lit (k + 1)) (num (k + 1)) ∈ gNat Δ :=
            mem_gNat.2 ⟨lit (k + 1), k + 1, rfl, hasNat_natEnv.blitT (k + 1)⟩
          have hnum : single (num k : ZS) = num (k + 1) := rfl
          rw [app_lam hn, gSyn_gmk, app_gSuccV hn, gSem_gmk, natOf_num, hnum]
          have hm := gRecN_mem hu hM hz hs (k + 1)
          rw [← gMotive_app_congr hM hsn hskm] at hm
          have hbeta_eq := (biotaSucc_apps hlw' (hle'.symm ▸ hu) hMty hzty hsty (ht.trans ht.symm)).1
          have ⟨hlw2, hle2, hMty2⟩ := pickRecLevel_spec (gMotivePi_has_level hu hM)
          have hrc := brec_const_eq (Δ := Δ) hlw2 hlw' (hle2.trans hle'.symm) (hle2.symm ▸ hu)
          have ha1 := brecApp_congr hrc hMty2 hzty hsty (hasNat_natEnv.blitT (k + 1))
          have ha2 := brecApp_congr (brec_const hlw' (hle'.symm ▸ hu)) hMty hzty hsty
            (.appDF hasNat_natEnv.bsuccT ht.symm)
          have hMt : BDefEq natEnv Δ (.app (gSyn M) (lit (k + 1))) (.app (gSyn M) (.app succ t)) (.sort l') :=
            .appDF hMty (.appDF hasNat_natEnv.bsuccT ht.symm)
          have hcl := gMotive_app_closed hu hM hsn
          rw [gSyn_gmk] at hcl
          exact hcl.2 _ _ _ ((BDefEq.defeqDF hMt (ha1.trans ha2)).trans hbeta_eq.symm) hm
      refine mem_gPi.2 ⟨_, _, rfl, gPiTyOK_of_defeq h2,
        lam_mem_pi fun s hs => mem_gSems.2 ⟨_, hnat_mem hs, (gSem_gmk _ _).symm⟩,
        fun s hs _ => by rw [app_lam hs]; exact hnat_mem hs,
        fun s₁ s₂ sS hseq hs1 hs2 => by
          rw [app_lam hs1, app_lam hs2]
          obtain ⟨M_syn, M_sem, hMeq', _, _, _, _, _⟩ := mem_gPi.1 hM
          subst hMeq'
          refine lam_congr fun n _ => ?_
          simp only [gSyn_gmk, gSem_gmk]
          exact gRecN_congr hu hM hM
            ⟨l', hlw', hle', by simpa [gSyn_gmk] using hMty⟩
            (by simpa [gSem_gmk, hz_eq, gSyn_gmk] using hz)
            (by simpa [gSem_gmk, hz_eq, gSyn_gmk] using hz)
            (by simpa [gSyn_gmk, hz_eq] using hzty)
            (by simpa [gSyn_gmk] using hs1) (by simpa [gSyn_gmk] using hs2)
            (by simpa [gSyn_gmk] using hseq) _,
        gPi_domOK, fun s _ => by
          have he3 : (VExpr.forallE nat (.app (gSyn M).lift.lift (.app succ (.bvar 0)))).inst (gSyn s) =
              .forallE nat (.app (gSyn M).lift (.app succ (.bvar 0))) := by
            simp only [VExpr.inst, nat_inst, succ_inst]
            congr 1; congr 1
            rw [VExpr.lift, VExpr.lift, VExpr.liftN_liftN]
            exact inst_liftN_succ (gSyn M) (gSyn s) 1 1 (Nat.le_refl _)
          rw [he3]; exact gPi_inv⟩
    refine mem_gPi.2 ⟨_, _, rfl, gPiTyOK_of_defeq h1,
      lam_mem_pi fun z hz => mem_gSems.2 ⟨_, hstep_mem hz, (gSem_gmk _ _).symm⟩,
      fun z hz _ => by rw [app_lam hz]; exact hstep_mem hz,
      fun z₁ z₂ zS hzeq hz1 hz2 => by
        rw [app_lam hz1, app_lam hz2]
        obtain ⟨M_syn, M_sem, hMeq', _, _, _, _, _⟩ := mem_gPi.1 hM
        subst hMeq'
        refine lam_congr fun s hs => lam_congr fun n _ => ?_
        obtain ⟨s_syn, s_sem, hseq', _, _, _, _, _⟩ := mem_gPi.1 hs
        simp only [gSyn_gmk, gSem_gmk]
        have hsty := gStepPi_syn_ty hu hM hs
        exact gRecN_congr hu hM hM
          ⟨l', hlw', hle', by simpa [gSyn_gmk] using hMty⟩
          (by simpa [gSem_gmk] using hz1) (by simpa [gSem_gmk] using hz2)
          (by simpa [gSyn_gmk] using hzeq)
          (by simpa [hseq'] using hs) (by simpa [hseq'] using hs)
          (by simpa [hseq', gSyn_gmk] using hsty) _,
      (gMotive_app_closed hu hM h0m).domOK, fun z _ => by
        have he2 : (VExpr.forallE (stepTy (gSyn M)).lift
            (.forallE nat (.app (gSyn M).lift.lift.lift (.app succ (.bvar 0))))).inst (gSyn z) =
            .forallE (stepTy (gSyn M)) (.forallE nat (.app (gSyn M).lift.lift (.app succ (.bvar 0)))) := by
          simp only [VExpr.inst, VExpr.inst_lift, nat_inst, succ_inst]
          congr 1; congr 1; congr 1
          rw [VExpr.lift, VExpr.lift, VExpr.lift, VExpr.liftN_liftN, VExpr.liftN_liftN, VExpr.liftN_liftN]
          exact inst_liftN_succ (gSyn M) (gSyn z) 2 2 (Nat.le_refl _)
        rw [he2]; exact gPi_inv⟩
  refine mem_gPi.2 ⟨_, _, rfl, gPiTyOK_of_defeq (hEx.trans hEx.symm),
    lam_mem_pi fun M hM => ?_,
    fun M hM hMty => by rw [app_lam hM]; exact hIsL hl rfl hM hMty,
    fun M₁ M₂ MS hMeq h1M h2M => by
      rw [app_lam h1M, app_lam h2M, gSem_gmk, gSem_gmk]
      refine lam_congr fun z hz => ?_
      have hst := gStepPi_congr hu h1M h2M hl hle hMeq
      rw [hst]
      refine lam_congr fun s hs => lam_congr fun n _ => ?_
      obtain ⟨z_syn, z_sem, hzeq', hzty⟩ := (gMotive_app_closed hu h1M h0m).1 z (by simpa [gSem_gmk] using hz)
      obtain ⟨s_syn, s_sem, hseq', _, _, _, _, _⟩ := mem_gPi.1 (hst ▸ hs)
      have hsty := gStepPi_syn_ty hu h1M (hst ▸ hs)
      simp only [hzeq', hseq', gSyn_gmk, gSem_gmk] at hzty hsty ⊢
      exact gRecN_congr hu h1M h2M ⟨l, hl, rfl, hMeq⟩
        (hzeq' ▸ hz) (hzeq' ▸ hz) hzty
        (hseq' ▸ hst ▸ hs) (hseq' ▸ hs) hsty _,
    gPi_domOK, fun M _ => by
      have he1 : (VExpr.forallE zeroTy (.forallE succTy (.forallE nat (.app (.bvar 3) (.app succ (.bvar 0)))))).inst (gSyn M) =
          .forallE (.app (gSyn M) zero) (.forallE (stepTy (gSyn M)).lift
            (.forallE nat (.app (gSyn M).lift.lift.lift (.app succ (.bvar 0))))) := by
        simp only [zeroTy, succTy, stepTy, VExpr.inst, nat_inst, zero_inst, succ_inst,
          VExpr.lift, VExpr.liftN, liftVar, instVar]
        simp [VExpr.liftN_liftN, liftN_liftN_le (gSyn M) 1 1 1 (Nat.le_refl _), liftN_liftN_le (gSyn M) 2 1 2 (Nat.le_refl _)]
      rw [he1]; exact gPi_inv⟩
  have ⟨hlw', hle', hMty'⟩ := pickRecLevel_spec (gMotivePi_has_level hu hM)
  exact mem_gSems.2 ⟨_, hIsL hlw' hle' hM hMty', (gSem_gmk _ _).symm⟩

/-! ### Soundness of `BDefEq natEnv` in the Artin gluing model -/

/-- Glued satisfaction of a context `Γ` over base context `Δ`. -/
def GSat (Δ Γ : List VExpr) (σ₁ σ₂ : Subst) (ρ : Nat → ZS) : Prop :=
  MSubstEq Δ Γ σ₁ σ₂ ∧
  ∀ i T, Lookup Γ i T →
    gmk (σ₁ i) (ρ i) ∈ ginterp Δ T σ₁ ρ ∧
    gmk (σ₂ i) (ρ i) ∈ ginterp Δ T σ₂ ρ ∧
    GInv Δ (T.subst σ₁) (ginterp Δ T σ₁ ρ) ∧
    GInv Δ (T.subst σ₂) (ginterp Δ T σ₂ ρ)

theorem GSat.nil (Δ : List VExpr) (σ₁ σ₂ : Subst) (ρ : Nat → ZS) : GSat Δ [] σ₁ σ₂ ρ :=
  ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

theorem GSat.symm {Δ Γ σ₁ σ₂ ρ} (h : GSat Δ Γ σ₁ σ₂ ρ) : GSat Δ Γ σ₂ σ₁ ρ :=
  ⟨h.1.symm, fun i T hl => let ⟨a, b, c, d⟩ := h.2 i T hl; ⟨b, a, d, c⟩⟩

theorem GSat.refl_left {Δ Γ σ₁ σ₂ ρ} (h : GSat Δ Γ σ₁ σ₂ ρ) : GSat Δ Γ σ₁ σ₁ ρ :=
  ⟨h.1.refl_left, fun i T hl => let ⟨a, _, c, _⟩ := h.2 i T hl; ⟨a, a, c, c⟩⟩

theorem GSat.cons {Δ Γ σ₁ σ₂ ρ A a₁ a₂ s} (h : GSat Δ Γ σ₁ σ₂ ρ)
    (ha : MidEq Δ (A.subst σ₁) (A.subst σ₂) a₁ a₂)
    (hm1 : gmk a₁ s ∈ ginterp Δ A σ₁ ρ) (hm2 : gmk a₂ s ∈ ginterp Δ A σ₂ ρ)
    (hi1 : GInv Δ (A.subst σ₁) (ginterp Δ A σ₁ ρ)) (hi2 : GInv Δ (A.subst σ₂) (ginterp Δ A σ₂ ρ)) :
    GSat Δ (A :: Γ) (scons a₁ σ₁) (scons a₂ σ₂) (zcons s ρ) := by
  refine ⟨h.1.scons ha, fun i T hl => ?_⟩
  cases hl with
  | zero =>
    simp only [scons_zero, zcons_zero, subst_lift_scons, ginterp_lift]
    exact ⟨hm1, hm2, hi1, hi2⟩
  | succ hl =>
    simp only [scons_succ, zcons_succ, subst_lift_scons, ginterp_lift]
    exact h.2 _ _ hl

/-- **Soundness of `BDefEq natEnv` in the Artin gluing model over any context `Δ`.** -/
theorem bdefeq_gsound {Δ Γ : List VExpr} {e₁ e₂ A : VExpr} (H : BDefEq natEnv Γ e₁ e₂ A) :
    ∀ {σ₁ σ₂ ρ}, GSat Δ Γ σ₁ σ₂ ρ →
      ginterp Δ e₁ σ₁ ρ = ginterp Δ e₂ σ₂ ρ ∧
      gmk (e₁.subst σ₁) (ginterp Δ e₁ σ₁ ρ) ∈ ginterp Δ A σ₁ ρ ∧
      GInv Δ (A.subst σ₁) (ginterp Δ A σ₁ ρ) := by
  induction H with
  | bvar h =>
    intro σ₁ σ₂ ρ hsat
    obtain ⟨m1, _, i1, _⟩ := hsat.2 _ _ h
    exact ⟨rfl, m1, i1⟩
  | symm H ih =>
    intro σ₁ σ₂ ρ hsat
    obtain ⟨heq, -, -⟩ := ih hsat.symm
    obtain ⟨heq1, hm1, hi1⟩ := ih hsat.refl_left
    have hsub := bdefeq_subst H hsat.1.left_ok
    exact ⟨heq.symm, hi1 _ _ _ hsub (heq1 ▸ hm1), hi1⟩
  | trans H₁ _ ih₁ ih₂ =>
    intro σ₁ σ₂ ρ hsat
    obtain ⟨heq1, hm1, hi1⟩ := ih₁ hsat.refl_left
    obtain ⟨heq2, -, -⟩ := ih₂ hsat
    exact ⟨heq1.trans heq2, hm1, hi1⟩
  | @sortDF l l' Γ w w' he hl =>
    intro σ₁ σ₂ ρ _
    have hl' : l'.eval [] = 0 := (congrFun he []).symm.trans hl
    have hsort0 : BDefEq natEnv Δ (.sort .zero) (.sort l) (.sort (.succ .zero)) :=
      .sortDF (l := .zero) (l' := l) trivial w (vlevel_equiv_of_eval (l₁ := .zero) trivial w hl.symm) rfl
    simp only [ginterp, VExpr.subst, hl, hl', VLevel.eval, guniv]
    exact ⟨trivial, mem_gTypeU.2 ⟨.sort l, gPropU Δ, rfl, ⟨.succ l, w, by simp [VLevel.eval, hl],
      .sortDF w w rfl hl⟩, gPropU_mem_V0 Δ, (gPropU_closed Δ).defeq hsort0⟩,
      gTypeU_inv_level Δ w (by simp [VLevel.eval, hl])⟩
  | @constDF c ci ls ls' Γ hc w w' hlen he hle =>
    intro σ₁ σ₂ ρ _
    simp only [ginterp, VExpr.subst, map_eval_eq he]
    rw [subst_closedN (natEnv_ordered.closedC hc).instL]
    refine ⟨trivial, ?_, ?_⟩
    · rcases natEnv_const hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨l, hl⟩ : ∃ l, ls = [l] := match ls, hlen with | [l], _ => ⟨l, rfl⟩
        subst hl
        have hw : l.WF 0 := w l (by simp)
        have hlb : l.eval [] ≤ 1 := hle l (by simp)
        have hrec_eval : gconst Δ ``Nat.rec (ls'.map (VLevel.eval [])) = gRecV Δ (l.eval []) := by
          rw [← map_eval_eq he]; simp [gconst]
        rw [hrec_eval]
        exact gRecV_mem hw hlb
      · cases ls with
        | nil =>
          simp only [gconst, ite_eq_right (show ¬(``Nat.succ : Lean.Name) = ``Nat by decide),
            ite_eq_right (show ¬(``Nat.succ : Lean.Name) = ``Nat.zero by decide), ite_true,
            VExpr.instL, ginterp, VExpr.subst, nat]
          exact gSuccV_mem Δ
        | cons _ _ => exact absurd hlen (by simp)
      · cases ls with
        | nil =>
          simp only [gconst, ite_eq_right (show ¬(``Nat.zero : Lean.Name) = ``Nat by decide),
            ite_true]
          exact mem_gNat.2 ⟨zero, 0, rfl, hasNat_natEnv.bzeroT⟩
        | cons _ _ => exact absurd hlen (by simp)
      · cases ls with
        | nil =>
          simp only [gconst, ite_true, VExpr.instL, ginterp, guniv]
          exact mem_gTypeU.2 ⟨nat, gNat Δ, rfl, ⟨.succ .zero, trivial, rfl, hasNat_natEnv.bnatT⟩,
            gNat_mem_V0 Δ, gNat_closed Δ⟩
        | cons _ _ => exact absurd hlen (by simp)
    · rcases natEnv_const hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨l, hl⟩ : ∃ l, ls = [l] := match ls, hlen with | [l], _ => ⟨l, rfl⟩
        subst hl
        rw [ginterp_recTy (w l (by simp)) (hle l (by simp)) σ₁ ρ]
        exact gPi_inv
      · simp only [VExpr.instL, ginterp, VExpr.subst, nat]; exact gPi_inv
      · exact (gNat_closed Δ).2
      · simp only [VExpr.instL, ginterp, guniv]
        exact gTypeU_inv_level Δ trivial rfl
  | @appDF Γ f f' A B a a' H₁ H₂ ih₁ ih₂ =>
    intro σ₁ σ₂ ρ hsat
    obtain ⟨ef, mf1, -⟩ := ih₁ hsat
    obtain ⟨-, mf2, -⟩ := ih₁ hsat.symm
    obtain ⟨ef22, -, -⟩ := ih₁ hsat.symm.refl_left
    obtain ⟨ea, ma1, ia1⟩ := ih₂ hsat
    obtain ⟨-, ma2, ia2⟩ := ih₂ hsat.symm
    obtain ⟨ea22, -, -⟩ := ih₂ hsat.symm.refl_left
    have ma2' : gmk (a'.subst σ₂) (ginterp Δ a' σ₂ ρ) ∈ ginterp Δ A σ₂ ρ :=
      ia2 _ _ _ (bdefeq_subst H₂ hsat.1.right_ok) (ea22 ▸ ma2)
    simp only [ginterp] at mf1 mf2 ⊢
    obtain ⟨_, _, hfeq1, _, _, hf_app1, hf_inv1, hf_fib1⟩ := mem_gPi.1 mf1
    obtain ⟨rfl, rfl⟩ := gmk_inj hfeq1
    obtain ⟨_, _, hfeq2, _, _, _, hf_inv2, _⟩ := mem_gPi.1 mf2
    obtain ⟨rfl, rfl⟩ := gmk_inj hfeq2
    obtain ⟨c, hc1, hc2⟩ := bdefeq_subst_congr H₂ hsat.1
    have hcm1 : gmk c (ginterp Δ a σ₁ ρ) ∈ ginterp Δ A σ₁ ρ := ia1 _ _ _ hc1 ma1
    have hcm2 : gmk c (ginterp Δ a σ₁ ρ) ∈ ginterp Δ A σ₂ ρ := ia2 _ _ _ hc2.symm (ea ▸ ma2')
    have heq_app : app (ginterp Δ f σ₁ ρ) (gmk (a.subst σ₁) (ginterp Δ a σ₁ ρ)) =
        app (ginterp Δ f' σ₂ ρ) (gmk (a'.subst σ₂) (ginterp Δ a' σ₂ ρ)) :=
      calc app (ginterp Δ f σ₁ ρ) (gmk (a.subst σ₁) (ginterp Δ a σ₁ ρ))
          = app (ginterp Δ f σ₁ ρ) (gmk c (ginterp Δ a σ₁ ρ)) := hf_inv1 _ _ _ hc1 ma1 hcm1
        _ = app (ginterp Δ f σ₂ ρ) (gmk c (ginterp Δ a σ₁ ρ)) := by rw [ef, ef22]
        _ = app (ginterp Δ f σ₂ ρ) (gmk (a'.subst σ₂) (ginterp Δ a σ₁ ρ)) := hf_inv2 _ _ _ hc2 hcm2 (ea ▸ ma2')
        _ = app (ginterp Δ f' σ₂ ρ) (gmk (a'.subst σ₂) (ginterp Δ a' σ₂ ρ)) := by rw [ef22, ea]
    have ha1_ty : BDefEq natEnv Δ (a.subst σ₁) (a.subst σ₁) (A.subst σ₁) :=
      (bdefeq_subst H₂ hsat.1.left_ok).trans (bdefeq_subst H₂ hsat.1.left_ok).symm
    have hm_app : gmk ((VExpr.app f a).subst σ₁)
        (app (ginterp Δ f σ₁ ρ) (gmk (a.subst σ₁) (ginterp Δ a σ₁ ρ))) ∈
        ginterp Δ (B.inst a) σ₁ ρ := by
      rw [ginterp_inst]
      have h := hf_app1 (gmk (a.subst σ₁) (ginterp Δ a σ₁ ρ)) ma1 (by rw [gSyn_gmk]; exact ha1_ty)
      simpa [VExpr.subst, gSyn_gmk, gSem_gmk] using h
    have hi_app : GInv Δ ((B.inst a).subst σ₁) (ginterp Δ (B.inst a) σ₁ ρ) := by
      rw [ginterp_inst, subst_inst_eq, ← subst_lift_eq]
      simpa [gSyn_gmk, gSem_gmk] using hf_fib1.2 (gmk (a.subst σ₁) (ginterp Δ a σ₁ ρ)) ma1
    exact ⟨heq_app, hm_app, hi_app⟩
  | @lamDF Γ A A' u b b' B H₁ H₂ ih₁ ih₂ =>
    intro σ₁ σ₂ ρ hsat
    obtain ⟨eA12, mA1, -⟩ := ih₁ hsat
    obtain ⟨eA22, mA2, -⟩ := ih₁ hsat.symm.refl_left
    have hXA_eq : ginterp Δ A σ₁ ρ = ginterp Δ A σ₂ ρ := eA12.trans eA22.symm
    have hA12 : BDefEq natEnv Δ (A.subst σ₁) (A.subst σ₂) (.sort u) :=
      (bdefeq_subst_congr H₁ hsat.1).eq_defeq.trans (bdefeq_subst H₁ hsat.1.right_ok).symm
    have hu : u.eval [] ≤ 1 := by
      apply Classical.byContradiction; intro h
      have hem : guniv Δ (u.eval []) = empty := by
        cases hu' : u.eval [] with
        | zero => omega
        | succ k => cases k with | zero => omega | succ _ => rfl
      simp only [ginterp, hem] at mA1
      exact not_mem_empty _ mA1
    have hCA1 : GClosed Δ (A.subst σ₁) (ginterp Δ A σ₁ ρ) := guniv_elem_closed hu mA1
    have hCA2 : GClosed Δ (A.subst σ₂) (ginterp Δ A σ₂ ρ) := guniv_elem_closed hu mA2
    have hlam_eq : ginterp Δ (.lam A b) σ₁ ρ = ginterp Δ (.lam A' b') σ₂ ρ := by
      simp only [ginterp, ← eA12]
      refine lam_congr fun p hp => ?_
      obtain ⟨a, s, rfl, ha1⟩ := hCA1.1 p hp
      have ha2 : BDefEq natEnv Δ a a (A.subst σ₂) := .defeqDF hA12 ha1
      have hsat' : GSat Δ (A :: Γ) (scons a σ₁) (scons a σ₂) (zcons s ρ) :=
        hsat.cons ⟨a, ha1, ha2⟩ hp (hXA_eq ▸ hp) hCA1.2 hCA2.2
      simpa [gSyn_gmk, gSem_gmk] using (ih₂ hsat').1
    have hlam_ty : BDefEq natEnv Δ ((VExpr.lam A b).subst σ₁) ((VExpr.lam A b).subst σ₁)
        ((VExpr.forallE A B).subst σ₁) := by
      have h := bdefeq_subst (BDefEq.lamDF H₁ H₂) hsat.1.left_ok
      exact h.trans h.symm
    have hbody_at : ∀ p ∈ ginterp Δ A σ₁ ρ,
        gmk (b.subst (scons (gSyn p) σ₁)) (ginterp Δ b (scons (gSyn p) σ₁) (zcons (gSem p) ρ)) ∈
          ginterp Δ B (scons (gSyn p) σ₁) (zcons (gSem p) ρ) ∧
        GInv Δ (B.subst (scons (gSyn p) σ₁)) (ginterp Δ B (scons (gSyn p) σ₁) (zcons (gSem p) ρ)) := by
      intro p hp
      obtain ⟨a, s, rfl, ha1⟩ := hCA1.1 p hp
      have hsat' := hsat.refl_left.cons (.of_defeq ha1) hp hp hCA1.2 hCA1.2
      obtain ⟨-, hmb, hib⟩ := ih₂ hsat'
      simpa [gSyn_gmk, gSem_gmk] using And.intro hmb hib
    have hlam_mem : gmk ((VExpr.lam A b).subst σ₁) (ginterp Δ (.lam A b) σ₁ ρ) ∈
        ginterp Δ (.forallE A B) σ₁ ρ := by
      simp only [ginterp, VExpr.subst]
      refine mem_gPi.2 ⟨_, _, rfl, gPiTyOK_of_defeq hlam_ty,
        lam_mem_pi fun p hp => mem_gSems.2 ⟨_, (hbody_at p hp).1, (gSem_gmk _ _).symm⟩,
        fun p hp _ => ?_, fun a₁ a₂ s ha h1 h2 => ?_, hCA1.domOK, fun p hp => ?_⟩
      · obtain ⟨a, s, rfl, ha1⟩ := hCA1.1 p hp
        rw [app_lam hp, gSyn_gmk, gSem_gmk]
        obtain ⟨hmb, hib⟩ := hbody_at (gmk a s) hp
        simp only [gSyn_gmk, gSem_gmk] at hmb hib
        have hsub2 : BDefEq natEnv (A.subst σ₁ :: Δ) (b.subst (Subst.lift σ₁))
            (b.subst (Subst.lift σ₁)) (B.subst (Subst.lift σ₁)) := by
          have h := bdefeq_subst H₂ (Δ := A.subst σ₁ :: Δ) (σ := Subst.lift σ₁) fun i T hl => by
            cases hl with
            | zero => simp only [Subst.lift, subst_lift_comm]; exact .bvar .zero
            | succ hl => simp only [Subst.lift, subst_lift_comm]; exact (hsat.1.left_ok _ _ hl).weak natEnv_ordered
          exact h.trans h.symm
        have hbeta : BDefEq natEnv Δ (.app (.lam (A.subst σ₁) (b.subst (Subst.lift σ₁))) a)
            (b.subst (scons a σ₁)) (B.subst (scons a σ₁)) := by
          simpa [subst_lift_eq] using BDefEq.beta hsub2 ha1
        exact hib _ _ _ hbeta.symm hmb
      · rw [app_lam h1, app_lam h2, gSyn_gmk, gSyn_gmk, gSem_gmk, gSem_gmk]
        have hsat' := hsat.refl_left.cons (.of_defeq ha) h1 h2 hCA1.2 hCA1.2
        have h1' := (ih₂ hsat').1
        have h2' := (ih₂ (hsat.refl_left.cons (.of_defeq (ha.symm.trans ha)) h2 h2 hCA1.2 hCA1.2)).1
        exact h1'.trans h2'.symm
      · rw [subst_lift_eq]; exact (hbody_at p hp).2
    exact ⟨hlam_eq, hlam_mem, gPi_inv⟩
  | @forallEDF Γ A A' u b b' v H₁ H₂ huw hvw hu hv ih₁ ih₂ =>
    intro σ₁ σ₂ ρ hsat
    obtain ⟨eA12, mA1, -⟩ := ih₁ hsat
    obtain ⟨eA22, mA2, -⟩ := ih₁ hsat.symm.refl_left
    have hXA_eq : ginterp Δ A σ₁ ρ = ginterp Δ A σ₂ ρ := eA12.trans eA22.symm
    have hAA' : BDefEq natEnv Δ (A.subst σ₁) (A'.subst σ₂) (.sort u) :=
      (bdefeq_subst_congr H₁ hsat.1).eq_defeq
    have hA12 : BDefEq natEnv Δ (A.subst σ₁) (A.subst σ₂) (.sort u) :=
      hAA'.trans (bdefeq_subst H₁ hsat.1.right_ok).symm
    have hCA1 : GClosed Δ (A.subst σ₁) (ginterp Δ A σ₁ ρ) := guniv_elem_closed hu mA1
    have hCA2 : GClosed Δ (A.subst σ₂) (ginterp Δ A σ₂ ρ) := guniv_elem_closed hu mA2
    have hAV : ginterp Δ A σ₁ ρ ∈ V0 := guniv_mem_V0 hu mA1
    have hBV : ∀ p ∈ ginterp Δ A σ₁ ρ,
        ginterp Δ b (scons (gSyn p) σ₁) (zcons (gSem p) ρ) ∈ V0 := by
      intro p hp
      obtain ⟨a, s, rfl, ha1⟩ := hCA1.1 p hp
      have hsat' := hsat.refl_left.cons (.of_defeq ha1) hp hp hCA1.2 hCA1.2
      simpa [gSyn_gmk, gSem_gmk] using guniv_mem_V0 hv (ih₂ hsat').2.1
    have hPi12 : BDefEq natEnv Δ ((VExpr.forallE A b).subst σ₁) ((VExpr.forallE A' b').subst σ₂)
        (.sort (.imax u v)) :=
      (bdefeq_subst_congr (BDefEq.forallEDF H₁ H₂ huw hvw hu hv) hsat.1).eq_defeq
    have hb12 : BDefEq natEnv (A.subst σ₁ :: Δ) (b.subst (Subst.lift σ₁))
        (b'.subst (Subst.lift σ₂)) (.sort v) :=
      (bdefeq_subst_congr H₂ (hsat.1.lift hA12)).eq_defeq
    have hXB_eq : ∀ p ∈ ginterp Δ A σ₁ ρ,
        ginterp Δ b (scons (gSyn p) σ₁) (zcons (gSem p) ρ) =
        ginterp Δ b' (scons (gSyn p) σ₂) (zcons (gSem p) ρ) := by
      intro p hp
      obtain ⟨a, s, rfl, ha1⟩ := hCA1.1 p hp
      have ha2 : BDefEq natEnv Δ a a (A.subst σ₂) := .defeqDF hA12 ha1
      have hsat' := hsat.cons ⟨a, ha1, ha2⟩ hp (hXA_eq ▸ hp) hCA1.2 hCA2.2
      simpa [gSyn_gmk, gSem_gmk] using (ih₂ hsat').1
    have hfor_eq : ginterp Δ (.forallE A b) σ₁ ρ = ginterp Δ (.forallE A' b') σ₂ ρ := by
      simp only [ginterp]
      exact gPi_congr_small hAV hBV hCA1 hPi12 hAA' hb12 eA12 hXB_eq
    have hfor_ty : BDefEq natEnv Δ ((VExpr.forallE A b).subst σ₁) ((VExpr.forallE A b).subst σ₁)
        (.sort (.imax u v)) := by
      have h := bdefeq_subst (BDefEq.forallEDF H₁ H₂ huw hvw hu hv) hsat.1.left_ok
      exact h.trans h.symm
    have himax_le : (VLevel.imax u v).eval [] ≤ 1 := by
      simp only [VLevel.eval]
      rcases (by omega : v.eval [] = 0 ∨ v.eval [] = 1) with hv0 | hv1
      · simp [hv0, Lean.Nat.imax]
      · simp [hv1, Lean.Nat.imax]; exact Nat.max_le.2 ⟨hu, Nat.le_refl _⟩
    have hfor_mem : gmk ((VExpr.forallE A b).subst σ₁) (ginterp Δ (.forallE A b) σ₁ ρ) ∈
        ginterp Δ (.sort (.imax u v)) σ₁ ρ := by
      simp only [ginterp, VExpr.subst]
      rcases (by omega : v.eval [] = 0 ∨ v.eval [] = 1) with hv0 | hv1
      · have hi0 : (VLevel.imax u v).eval [] = 0 := by simp [VLevel.eval, hv0, Lean.Nat.imax]
        rw [hi0, guniv]
        have hPi0 : BDefEq natEnv Δ (.forallE (A.subst σ₁) (b.subst (Subst.lift σ₁)))
            (.forallE (A.subst σ₁) (b.subst (Subst.lift σ₁))) (.sort .zero) :=
          bdefeq_prop_of_zero_level (l := .imax u v) ⟨huw, hvw⟩ hi0 hfor_ty
        refine gPi_mem_gPropU hPi0 hAV hCA1.domOK fun p hp => ?_
        obtain ⟨a, s, rfl, ha1⟩ := hCA1.1 p hp
        have hsat' := hsat.refl_left.cons (.of_defeq ha1) hp hp hCA1.2 hCA1.2
        have hmb := (ih₂ hsat').2.1
        simp only [ginterp, hv0, guniv] at hmb
        simpa [gSyn_gmk, gSem_gmk, subst_lift_eq] using hmb
      · have hi1 : (VLevel.imax u v).eval [] = 1 := by
          simp only [VLevel.eval, hv1, Lean.Nat.imax, Nat.one_ne_zero, ite_false]
          exact Nat.max_eq_right hu
        rw [hi1, guniv]
        exact mem_gTypeU.2 ⟨_, _, rfl, ⟨.imax u v, ⟨huw, hvw⟩, hi1, hfor_ty⟩,
          gPi_mem_V0 hAV hBV, gPi_closed_small hAV hBV⟩
    exact ⟨hfor_eq, hfor_mem, guniv_inv_level Δ ⟨huw, hvw⟩ himax_le⟩
  | @defeqDF Γ A B u e₁ e₂ H₁ H₂ ih₁ ih₂ =>
    intro σ₁ σ₂ ρ hsat
    obtain ⟨eAB, -, -⟩ := ih₁ hsat.refl_left
    obtain ⟨ee, hm, hi⟩ := ih₂ hsat
    exact ⟨ee, eAB ▸ hm, eAB ▸ hi.defeq (bdefeq_subst H₁ hsat.1.left_ok)⟩
  | @beta A Γ e B e' H₁ H₂ ih₁ ih₂ =>
    intro σ₁ σ₂ ρ hsat
    obtain ⟨ee', hm'1, hi'1⟩ := ih₂ hsat
    obtain ⟨-, hm'2, hi'2⟩ := ih₂ hsat.symm
    have hsat' := hsat.cons (bdefeq_subst_congr H₂ hsat.1) hm'1 (ee' ▸ hm'2) hi'1 hi'2
    obtain ⟨heq, hme, hie⟩ := ih₁ hsat'
    have hbeta_eq : ginterp Δ (.app (.lam A e) e') σ₁ ρ = ginterp Δ (e.inst e') σ₂ ρ := by
      simp only [ginterp]
      rw [app_lam hm'1, gSyn_gmk, gSem_gmk, ginterp_inst, ← ee']
      exact heq
    have hbeta_sub := bdefeq_subst (BDefEq.beta H₁ H₂) hsat.1.left_ok
    have hme' : gmk ((e.inst e').subst σ₁) (ginterp Δ (.app (.lam A e) e') σ₁ ρ) ∈
        ginterp Δ (B.inst e') σ₁ ρ := by
      rw [ginterp_inst, subst_inst_eq]
      simp only [ginterp]
      rw [app_lam hm'1, gSyn_gmk, gSem_gmk]
      exact hme
    have hie' : GInv Δ ((B.inst e').subst σ₁) (ginterp Δ (B.inst e') σ₁ ρ) := by
      rw [ginterp_inst, subst_inst_eq]; exact hie
    exact ⟨hbeta_eq, hie' _ _ _ hbeta_sub.symm hme', hie'⟩
  | @eta Γ e A B H ih =>
    intro σ₁ σ₂ ρ hsat
    obtain ⟨heq, hm1, hi1⟩ := ih hsat
    simp only [ginterp] at hm1 ⊢
    obtain ⟨_, _, hfeq, _, hF, _, _, hfib⟩ := mem_gPi.1 hm1
    obtain ⟨rfl, rfl⟩ := gmk_inj hfeq
    have heta_eq : lam (ginterp Δ A σ₁ ρ)
        (fun p => app (ginterp Δ e.lift (scons (gSyn p) σ₁) (zcons (gSem p) ρ))
          (gmk (gSyn p) (gSem p))) = ginterp Δ e σ₁ ρ := by
      have h1 : lam (ginterp Δ A σ₁ ρ)
          (fun p => app (ginterp Δ e.lift (scons (gSyn p) σ₁) (zcons (gSem p) ρ))
            (gmk (gSyn p) (gSem p))) = lam (ginterp Δ A σ₁ ρ) (app (ginterp Δ e σ₁ ρ)) := by
        refine lam_congr fun p hp => ?_
        rw [ginterp_lift, hfib.1 p hp]
      exact h1.trans (lam_app_of_mem_pi hF)
    have heta_sub := bdefeq_subst (BDefEq.eta H) hsat.1.left_ok
    exact ⟨heta_eq.trans heq, hi1 _ _ _ heta_sub.symm (heta_eq.symm ▸ hm1), hi1⟩
  | @proofIrrel Γ p h h' H₁ H₂ H₃ ih₁ ih₂ ih₃ =>
    intro σ₁ σ₂ ρ hsat
    obtain ⟨-, mp1, -⟩ := ih₁ hsat.refl_left
    obtain ⟨-, mp2, -⟩ := ih₁ hsat.symm
    obtain ⟨-, mh1, hip1⟩ := ih₂ hsat.refl_left
    obtain ⟨-, mh2, -⟩ := ih₃ hsat.symm
    simp only [ginterp, VLevel.eval, guniv] at mp1 mp2
    have h1 := gPropU_proof_sem_empty mp1 mh1
    have h2 := gPropU_proof_sem_empty mp2 mh2
    exact ⟨h1.trans h2.symm, mh1, hip1⟩
  | @extra df ls Γ hd w hlen hle =>
    intro σ₁ σ₂ ρ _
    rcases natEnv_defeq hd with rfl | rfl
    · obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := match ls, hlen with | [l], _ => ⟨l, rfl⟩
      have hw := w l (by simp)
      have hlb := hle l (by simp)
      obtain ⟨heq, hmem⟩ := iotaSucc_gsound (Δ := Δ) hw hlb σ₁ σ₂ ρ
      refine ⟨heq, hmem, ?_⟩
      have hcl : (iotaSucc.type.instL [l]).ClosedN :=
        (natEnv_ordered.closed.2 hasNat_natEnv.hIotaSucc).2.2.instL
      rw [subst_closedN hcl]
      simp only [iotaSucc, VExpr.foralls, VExpr.instL, ginterp]
      exact gPi_inv
    · obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := match ls, hlen with | [l], _ => ⟨l, rfl⟩
      have hw := w l (by simp)
      have hlb := hle l (by simp)
      obtain ⟨heq, hmem⟩ := iotaZero_gsound (Δ := Δ) hw hlb σ₁ σ₂ ρ
      refine ⟨heq, hmem, ?_⟩
      have hcl : (iotaZero.type.instL [l]).ClosedN :=
        (natEnv_ordered.closed.2 hasNat_natEnv.hIotaZero).2.2.instL
      rw [subst_closedN hcl]
      simp only [iotaZero, VExpr.foralls, VExpr.instL, ginterp]
      exact gPi_inv

/-! ### Consequence helpers for closed formulas in the glued model -/

noncomputable def ρ0 : Nat → ZS := fun _ => empty

theorem bdefeq_gsound_closed {Δ : List VExpr} {e A : VExpr} (H : BDefEq natEnv [] e e A) :
    gmk e (ginterp Δ e Subst.id ρ0) ∈ ginterp Δ A Subst.id ρ0 := by
  have hm := (bdefeq_gsound (Δ := Δ) H (GSat.nil Δ Subst.id Subst.id ρ0)).2.1
  rwa [VExpr.subst_id] at hm

theorem ginterp_closed_prop {Δ : List VExpr} {P : VExpr} (hP : BDefEq natEnv [] P P (.sort .zero)) :
    gmk P (ginterp Δ P Subst.id ρ0) ∈ gPropU Δ := by
  have hm := bdefeq_gsound_closed (Δ := Δ) hP
  simpa [ginterp, VLevel.eval, guniv] using hm

theorem ginterp_falseS (Δ : List VExpr) (σ : Subst) (ρ : Nat → ZS) :
    ginterp Δ falseS σ ρ = empty := by
  refine ext fun q => ?_
  simp only [not_mem_empty, iff_false]
  intro hq
  simp only [falseS, ginterp, VLevel.eval, guniv] at hq
  obtain ⟨f, F, rfl, _, _, happ, _, _⟩ := mem_gPi.1 hq
  have hbot : gmk falseS empty ∈ gPropU Δ :=
    mem_gPropU.2 ⟨falseS, empty, rfl, falseTy (env := bounded natEnv), .inl rfl⟩
  have h1 := happ (gmk falseS empty) hbot (by
    rw [gSyn_gmk]; exact falseTy (env := bounded natEnv))
  simp only [gSem_gmk, zcons_zero] at h1
  exact not_mem_empty _ h1

theorem ginterp_imp_id (Δ : List VExpr) (A B : VExpr) :
    ginterp Δ (imp A B) Subst.id ρ0 =
      gPi Δ A B.lift (ginterp Δ A Subst.id ρ0) (fun _ => ginterp Δ B Subst.id ρ0) := by
  simp only [imp, ginterp, VExpr.subst_id, subst_lift_comm, ginterp_lift]

/-- Helper: a glued function `gmk f empty` into a glued proposition `R_sem` (with `R_sem = empty`
or `gProofs Δ R_syn`) inhabits `gPi Δ A_syn R_syn.lift X_A (fun _ => R_sem)` whenever `f : A → R`,
`X_A` is `GClosed`, and every `p ∈ X_A` forces `R_sem = gProofs Δ R_syn`. -/
theorem gmk_empty_mem_gPi_prop {Δ : List VExpr} {A_syn R_syn f : VExpr} {X_A R_sem : ZS}
    (hf : BDefEq natEnv Δ f f (imp A_syn R_syn))
    (hCA : GClosed Δ A_syn X_A)
    (hR_closed : GClosed Δ R_syn R_sem)
    (hR_true : ∀ p ∈ X_A, R_sem = gProofs Δ R_syn) :
    gmk f empty ∈ gPi Δ A_syn R_syn.lift X_A (fun _ => R_sem) := by
  have happ_empty : ∀ x, app empty x = empty := fun x => ext fun y => by simp [mem_app]
  have hmem_pi : empty ∈ pi X_A (fun _ => gSems R_sem) := by
    have hpi : pi X_A (fun _ => gSems R_sem) = single empty := by
      refine ext fun g => ?_
      rw [mem_single]
      constructor
      · intro hg
        have hdom : ∀ p ∈ X_A, app g p = empty := by
          intro p hp
          have ha := app_mem_pi hg hp
          rw [hR_true p hp, mem_gSems] at ha
          obtain ⟨q, hq, heq⟩ := ha
          obtain ⟨_, rfl, _⟩ := mem_gProofs.1 hq
          rw [heq, gSem_gmk]
        have hle := lam_app_of_mem_pi hg
        rw [← hle]
        refine ext fun z => ?_
        simp only [mem_lam, not_mem_empty, iff_false]
        rintro ⟨p, hp, y, hy, rfl⟩
        rw [hdom p hp] at hy
        exact not_mem_empty _ hy
      · rintro rfl
        have hsub : lam X_A (fun _ => empty) = empty := by
          refine ext fun z => ?_
          simp only [mem_lam, not_mem_empty, iff_false]
          rintro ⟨_, _, _, hy, _⟩; exact hy
        have hm : lam X_A (fun _ => empty) ∈ pi X_A (fun _ => gSems R_sem) := by
          refine lam_mem_pi fun p hp => ?_
          obtain ⟨t, s, rfl, ht⟩ := hCA.1 p hp
          rw [hR_true (gmk t s) hp]
          exact mem_gSems.2 ⟨gmk (.app f t) empty,
            mem_gProofs.2 ⟨.app f t, rfl, by
              have h1 := BDefEq.appDF hf ht
              simpa only [VExpr.inst_lift] using h1⟩,
            (gSem_gmk _ _).symm⟩
        rwa [hsub] at hm
    rw [hpi]; exact mem_single.2 rfl
  refine mem_gPi.2 ⟨f, empty, rfl, gPiTyOK_of_defeq hf, hmem_pi, fun p hp ha => ?_,
    fun _ _ _ _ _ _ => by rw [happ_empty, happ_empty], hCA.domOK, fun p _ => by
      simpa only [VExpr.inst_lift] using hR_closed.2⟩
  rw [hR_true p hp, happ_empty]
  have h1 := BDefEq.appDF hf ha
  exact mem_gProofs.2 ⟨.app f (gSyn p), rfl, by simpa only [VExpr.inst_lift] using h1⟩

/-- Helper: `BProvN falseS = ∃ k, prf (bchkT natT) (numT ⌜⊥⌝) k =ₒ zero` is never witnessed
at any standard numeral `k` in any consistent context `Δ` of `bounded natEnv`. -/
theorem not_thm_prf_falseS {Δ : List VExpr} (hcons : ¬Thm (bounded natEnv) Δ falseS) (k : Nat) :
    ¬Thm (bounded natEnv) Δ (prf (bchkT natT) (numT (encExpr falseS)) (lit k) =ₒ zero) := by
  intro h
  have h1 : Thm (bounded natEnv) Δ (prf (bchkT natT) (lit (encExpr falseS)) (lit k) =ₒ zero) :=
    prf_congr (env := bounded natEnv) (by otype) (by otype) (by otype)
      (numT_lit (env := bounded natEnv) (encExpr falseS)) h
  have h2 : Thm (bounded natEnv) Δ
      (prf (bchkT natT) (lit (encExpr falseS)) (lit k) =ₒ lit (bchkNum natT (encExpr falseS) k)) := by
    have hev := ev_lits (env := bounded natEnv) (Γ := Δ) (bchkT natT) [encExpr falseS, k]
    have hcomp : (bchkT natT).eval (fun i => [encExpr falseS, k].getD i 0) =
        bchkNum natT (encExpr falseS) k :=
      bchkT_computes natT (fun i => [encExpr falseS, k].getD i 0)
    simpa only [List.map, hcomp] using hev
  have h3 : Thm (bounded natEnv) Δ (lit (bchkNum natT (encExpr falseS) k) =ₒ zero) :=
    Thm.trans (by otype) (by otype) (by otype)
      (Thm.symm (by otype) (by otype) h2) h1
  cases hv : bchkNum natT (encExpr falseS) k with
  | zero =>
    exact bconsistent (bchkNat_sound falseS k hv)
  | succ m =>
    rw [hv] at h3
    exact hcons (Thm.mp (Obj.succ_ne_zero (env := bounded natEnv) (Γ := Δ) (n := lit m) (by otype)) h3)

/-- **Glued existential witness extraction**: if no standard numeral `n` witnesses `P.inst (lit n)`
in `Δ`, then `ginterp Δ (ex P) Subst.id ρ0 = empty`. This immediately yields both the Numerical
Existence Property (`bex_property`, at `Δ = []`) and the refutation of letterless Markov's
Principle (`bnot_dne_boxBot`, at `Δ = [BProvN ⊥]`). -/
theorem ginterp_ex_elim {Δ : List VExpr} {P : VExpr}
    (hP : BDefEq natEnv [nat] P P (.sort .zero))
    (hno : ∀ n : Nat, ¬Thm (bounded natEnv) Δ (P.inst (lit n))) :
    ginterp Δ (ex P) Subst.id ρ0 = empty := by
  let R_syn : VExpr := ex P
  have hR0 : BDefEq natEnv [] R_syn R_syn (.sort .zero) := exTy (env := bounded natEnv) hP
  have hRΔ : BDefEq natEnv Δ R_syn R_syn (.sort .zero) := bdefeq_append (Δ := Δ) hR0
  have hpR : gmk R_syn empty ∈ gPropU Δ :=
    mem_gPropU.2 ⟨R_syn, empty, rfl, hRΔ, .inl rfl⟩
  -- Build syntactic `fEx : ∀ x : Nat, P → (ex P).lift` in `Δ`
  obtain ⟨fEx, hfEx⟩ : Thm (bounded natEnv) Δ (.forallE nat (imp P R_syn.lift)) := by
    refine Thm.weak0 (env := bounded natEnv) (Thm.allI (env := bounded natEnv)
      (Thm.intro (env := bounded natEnv) hP ?_))
    have hP2 : BDefEq natEnv [nat, P, nat] (P.liftN 2 1) (P.liftN 2 1) (.sort .zero) := by
      have h := bdefeq_subst hP (Δ := [nat, P, nat])
        (σ := scons (.bvar 0) (fun i => .bvar (i + 3))) fun i T hl => by
        cases hl with
        | zero => exact .bvar .zero
        | succ hl => nomatch hl
      have heq : P.subst (scons (.bvar 0) (fun i => .bvar (i + 3))) = P.liftN 2 1 := by
        have h1 := subst_liftN_eq 2 P 1 Subst.id
        rw [VExpr.subst_id] at h1
        rw [h1]; apply congrArg (P.subst); funext i
        cases i with
        | zero => rfl
        | succ i =>
          change VExpr.bvar (i + 3) = VExpr.bvar (liftVar 2 (i + 1) 1)
          simp only [liftVar, show ¬(i + 1 < 1) by omega, ite_false]
          congr 1; omega
      rwa [heq] at h
    have hinst : (P.liftN 2 1).inst (.bvar 1) = P.lift := by
      have h := subst_liftN_eq 2 P 1 (Subst.one (.bvar 1))
      rw [← VExpr.inst_eq] at h
      rw [h, lift_eq_subst]
      apply congrArg (P.subst); funext i
      cases i with
      | zero => rfl
      | succ i =>
        simp only [liftVar, show ¬(i + 1 < 1) by omega, ite_false, show 2 + (i + 1) = (i + 2) + 1 by omega]
        rfl
    have h1 : Thm (bounded natEnv) [P, nat] (ex (P.liftN 2 1)) :=
      Thm.exI (env := bounded natEnv) hP2 (BDefEq.bvar (env := natEnv) (.succ .zero))
        (by rw [hinst]; exact Thm.hyp (env := bounded natEnv) .zero)
    have hR2 : ex (P.liftN 2 1) = R_syn.lift.lift := by
      simp only [R_syn, ex_liftN, VExpr.lift]
      rw [liftN'_liftN' (n1 := 1) (n2 := 1) (k1 := 1) (k2 := 1) (Nat.le_refl _) (by omega)]
    rwa [hR2] at h1
  -- For every `n = gmk t (num k) ∈ gNat Δ`, `ginterp Δ P (scons t id) (zcons (num k) ρ0) = empty`
  have hP_empty : ∀ n ∈ gNat Δ,
      ginterp Δ P (scons (gSyn n) Subst.id) (zcons (gSem n) ρ0) = empty := by
    intro n hn
    obtain ⟨t, k, rfl, ht⟩ := mem_gNat.1 hn
    simp only [gSyn_gmk, gSem_gmk]
    have hkm : gmk (lit k) (num k) ∈ gNat Δ := mem_gNat.2 ⟨lit k, k, rfl, hasNat_natEnv.blitT k⟩
    have hsat : GSat Δ [nat] (scons t Subst.id) (scons (lit k) Subst.id) (zcons (num k) ρ0) :=
      (GSat.nil Δ Subst.id Subst.id ρ0).cons (.of_defeq ht) hn hkm
        (gNat_closed Δ).2 (gNat_closed Δ).2
    have hPm := (bdefeq_gsound (Δ := Δ) hP hsat).2.1
    simp only [ginterp, VLevel.eval, guniv] at hPm
    have hPsub : P.subst (scons t Subst.id) = P.inst t := by
      rw [VExpr.inst_eq]; apply congrArg (P.subst); funext i; cases i <;> rfl
    have hPsubk : P.subst (scons (lit k) Subst.id) = P.inst (lit k) := by
      rw [VExpr.inst_eq]; apply congrArg (P.subst); funext i; cases i <;> rfl
    have hPeq : BDefEq natEnv Δ (P.inst t) (P.inst (lit k)) (.sort .zero) := by
      have h := (bdefeq_subst_congr hP hsat.1).eq_defeq
      rwa [hPsub, hPsubk] at h
    rw [hPsub] at hPm
    have hPC : GClosed Δ (P.inst t) (ginterp Δ P (scons t Subst.id) (zcons (num k) ρ0)) :=
      gPropU_elem_closed hPm
    refine ext fun u => ?_
    simp only [not_mem_empty, iff_false]
    intro hu
    obtain ⟨e_u, _, _, he_u⟩ := hPC.1 u hu
    exact hno k ⟨e_u, .defeqDF hPeq he_u⟩
  -- Build glued `gmk fEx empty` inhabiting the outer `∀ x : Nat, P → R_syn`
  have happ_empty : ∀ x, app empty x = empty := fun x => ext fun y => by simp [mem_app]
  have hfEx_at : ∀ n ∈ gNat Δ,
      gmk (.app fEx (gSyn n)) empty ∈
        gPi Δ (P.inst (gSyn n)) R_syn.lift
          (ginterp Δ P (scons (gSyn n) Subst.id) (zcons (gSem n) ρ0)) (fun _ => empty) := by
    intro n hn
    obtain ⟨t, k, rfl, ht⟩ := mem_gNat.1 hn
    have hf_n : BDefEq natEnv Δ (.app fEx t) (.app fEx t) (imp (P.inst t) R_syn) := by
      have ha := BDefEq.appDF hfEx (ht.trans ht.symm)
      have he : (imp P R_syn.lift).inst t = imp (P.inst t) R_syn := by
        simp only [imp_inst, VExpr.inst_lift]
      rwa [he] at ha
    rw [hP_empty _ hn, gSyn_gmk]
    exact gmk_empty_mem_gPi_prop hf_n (GClosed.empty Δ _) (GClosed.empty Δ _)
      fun _ h => absurd h (not_mem_empty _)
  have hfEx_mem : gmk fEx empty ∈
      gPi Δ nat (imp P R_syn.lift) (gNat Δ) fun n =>
        gPi Δ (P.inst (gSyn n)) R_syn.lift
          (ginterp Δ P (scons (gSyn n) Subst.id) (zcons (gSem n) ρ0)) (fun _ => empty) := by
    have hpi_eq : pi (gNat Δ) (fun n => gSems (gPi Δ (P.inst (gSyn n)) R_syn.lift
        (ginterp Δ P (scons (gSyn n) Subst.id) (zcons (gSem n) ρ0)) (fun _ => empty))) = single empty := by
      refine ext fun g => ?_
      rw [mem_single]
      constructor
      · intro hg
        have hdom : ∀ n ∈ gNat Δ, app g n = empty := by
          intro n hn
          have ha := app_mem_pi hg hn
          rw [mem_gSems] at ha
          obtain ⟨q, hq, heq⟩ := ha
          obtain ⟨_, F, rfl, _, hF, _, _, _⟩ := mem_gPi.1 hq
          rw [heq, gSem_gmk]
          rw [hP_empty n hn] at hF
          have hle := lam_app_of_mem_pi hF
          rw [← hle]
          refine ext fun z => ?_
          simp only [mem_lam, not_mem_empty, iff_false]
          rintro ⟨_, hne, _⟩; exact hne
        have hle := lam_app_of_mem_pi hg
        rw [← hle]
        refine ext fun z => ?_
        simp only [mem_lam, not_mem_empty, iff_false]
        rintro ⟨n, hn, y, hy, rfl⟩
        rw [hdom n hn] at hy; exact not_mem_empty _ hy
      · rintro rfl
        have hsub : lam (gNat Δ) (fun _ => empty) = empty := by
          refine ext fun z => ?_
          simp only [mem_lam, not_mem_empty, iff_false]
          rintro ⟨_, _, _, hy, _⟩; exact hy
        have hm : lam (gNat Δ) (fun _ => empty) ∈
            pi (gNat Δ) (fun n => gSems (gPi Δ (P.inst (gSyn n)) R_syn.lift
              (ginterp Δ P (scons (gSyn n) Subst.id) (zcons (gSem n) ρ0)) (fun _ => empty))) :=
          lam_mem_pi fun n hn => mem_gSems.2 ⟨_, hfEx_at n hn, (gSem_gmk _ _).symm⟩
        rwa [hsub] at hm
    refine mem_gPi.2 ⟨fEx, empty, rfl, gPiTyOK_of_defeq hfEx, hpi_eq ▸ mem_single.2 rfl,
      fun n hn _ => by rw [happ_empty]; exact hfEx_at n hn,
      fun _ _ _ _ _ _ => by rw [happ_empty, happ_empty],
      (gNat_closed Δ).domOK, fun n _ => by
        have he : (imp P R_syn.lift).inst (gSyn n) = imp (P.inst (gSyn n)) R_syn := by
          simp only [imp_inst, VExpr.inst_lift]
        rw [he]; exact gPi_inv⟩
  -- Apply any `q ∈ ginterp Δ (ex P) Subst.id ρ0` to `gmk R_syn empty` and `gmk fEx empty`
  refine ext fun q => ?_
  simp only [not_mem_empty, iff_false]
  intro hq
  simp only [ex, imp, all, ginterp, VLevel.eval, guniv] at hq
  obtain ⟨f, F, rfl, _, _, happ0, _, _⟩ := mem_gPi.1 hq
  have hm1 := happ0 (gmk R_syn empty) hpR (by rw [gSyn_gmk]; exact hRΔ)
  -- Normalize the syntactic types in `hm1`
  have hm1' : gmk (.app f R_syn) (app F (gmk R_syn empty)) ∈
      gPi Δ (.forallE nat (imp P R_syn.lift)) R_syn.lift
        (gPi Δ nat (imp P R_syn.lift) (gNat Δ) fun n =>
          gPi Δ (P.inst (gSyn n)) R_syn.lift
            (ginterp Δ P (scons (gSyn n) Subst.id) (zcons (gSem n) ρ0)) (fun _ => empty))
        (fun _ => empty) := by
    have hPsub1 : (P.liftN 1 1).subst (Subst.lift (scons R_syn Subst.id)) = P := by
      rw [subst_liftN_eq]
      have h : (fun i => (scons R_syn Subst.id).lift (liftVar 1 i 1) : Subst) = Subst.id := by
        funext i; cases i with
        | zero => rfl
        | succ i =>
          simp only [liftVar, show ¬(i + 1 < 1) by omega, ite_false, show 1 + (i + 1) = (i + 1) + 1 by omega]
          change (VExpr.bvar i).lift = VExpr.bvar (i + 1)
          simp [VExpr.lift, VExpr.liftN, liftVar, Nat.add_comm]
      rw [h]; exact VExpr.subst_id
    have hPsub2 : ∀ n : ZS, (P.liftN 1 1).subst (scons (gSyn n) (scons R_syn Subst.id)) = P.inst (gSyn n) := by
      intro n
      rw [subst_liftN_eq, VExpr.inst_eq]
      apply congrArg (P.subst); funext i
      cases i with
      | zero => rfl
      | succ i =>
        simp only [liftVar, show ¬(i + 1 < 1) by omega, ite_false, show 1 + (i + 1) = (i + 1) + 1 by omega]
        rfl
    have hPinterp : ∀ n : ZS,
        ginterp Δ (P.liftN 1 1) (scons (gSyn n) (scons R_syn Subst.id)) (zcons (gSem n) (zcons empty ρ0)) =
        ginterp Δ P (scons (gSyn n) Subst.id) (zcons (gSem n) ρ0) := by
      intro n
      rw [ginterp_liftN]
      have hs : (fun i => scons (gSyn n) (scons R_syn Subst.id) (liftVar 1 i 1) : Subst) = scons (gSyn n) Subst.id := by
        funext i; cases i with
        | zero => rfl
        | succ i =>
          simp only [liftVar, show ¬(i + 1 < 1) by omega, ite_false, show 1 + (i + 1) = (i + 1) + 1 by omega,
            scons_succ]
      have hr : (fun i => zcons (gSem n) (zcons empty ρ0) (liftVar 1 i 1)) = zcons (gSem n) ρ0 := by
        funext i; cases i with
        | zero => rfl
        | succ i =>
          simp only [liftVar, show ¬(i + 1 < 1) by omega, ite_false, show 1 + (i + 1) = (i + 1) + 1 by omega,
            zcons_succ]
      rw [hs, hr]
    have hR1 : (VExpr.bvar 0).lift.subst (Subst.lift (scons R_syn Subst.id)) = R_syn.lift := rfl
    have hR2 : (VExpr.bvar 1).lift.subst (Subst.lift (Subst.lift (scons R_syn Subst.id))) = R_syn.lift.lift := rfl
    have hR3 : ∀ n : ZS, (VExpr.bvar 1).lift.subst (Subst.lift (scons (gSyn n) (scons R_syn Subst.id))) = R_syn.lift := fun _ => rfl
    have hR5 : ∀ n q : ZS, ginterp Δ (VExpr.bvar 1).lift (scons (gSyn q) (scons (gSyn n) (scons R_syn Subst.id)))
        (zcons (gSem q) (zcons (gSem n) (zcons empty ρ0))) = empty := fun n q => by
      simp [ginterp, VExpr.lift, VExpr.liftN, liftVar]
    simpa only [gSyn_gmk, gSem_gmk, VExpr.subst, ginterp, ginterp_nat, nat_subst, hPsub1, hPsub2,
      hPinterp, hR1, hR2, hR3, hR5, ginterp_lift, zcons_zero, imp] using hm1
  obtain ⟨_, _, hfeq1, _, _, happ1, _, _⟩ := mem_gPi.1 hm1'
  obtain ⟨rfl, rfl⟩ := gmk_inj hfeq1
  exact not_mem_empty _ (happ1 (gmk fEx empty) hfEx_mem (by rw [gSyn_gmk]; exact hfEx))

end Gluing

/-! ### Unconditional constructive metatheorems for `BProvable natEnv` -/

section Headlines
open Gluing
attribute [local instance] Classical.propDecidable

/-- **Disjunction Property (DP)**, unconditionally, for `BProvable natEnv`. -/
theorem bdisj_property {A B : VExpr}
    (hA : BDefEq natEnv [] A A (.sort .zero)) (hB : BDefEq natEnv [] B B (.sort .zero))
    (h : BProvable natEnv (disj A B)) :
    BProvable natEnv A ∨ BProvable natEnv B := by
  obtain ⟨e, he⟩ := h
  have hm := bdefeq_gsound_closed (Δ := []) he
  let R_syn : VExpr := disj A B
  let R_sem : ZS := if BProvable natEnv A ∨ BProvable natEnv B then gProofs [] R_syn else empty
  have hR_ty : BDefEq natEnv [] R_syn R_syn (.sort .zero) := disjTy (env := bounded natEnv) hA hB
  have hR_closed : GClosed [] R_syn R_sem := by
    dsimp only [R_sem]; by_cases hdp : BProvable natEnv A ∨ BProvable natEnv B
    · rw [ite_eq_left hdp]; exact gProofs_closed [] R_syn
    · rw [ite_eq_right hdp]; exact GClosed.empty [] R_syn
  have hpR : gmk R_syn R_sem ∈ gPropU [] :=
    mem_gPropU.2 ⟨R_syn, R_sem, rfl, hR_ty, by
      dsimp only [R_sem]; by_cases hdp : BProvable natEnv A ∨ BProvable natEnv B
      · right; rw [ite_eq_left hdp]
      · left; rw [ite_eq_right hdp]⟩
  have hCA : GClosed [] A (ginterp [] A Subst.id ρ0) :=
    gPropU_elem_closed (ginterp_closed_prop hA)
  have hCB : GClosed [] B (ginterp [] B Subst.id ρ0) :=
    gPropU_elem_closed (ginterp_closed_prop hB)
  -- Apply `hm` to `pR`
  simp only [disj, imp, ginterp, VLevel.eval, guniv] at hm
  obtain ⟨_, _, hfeq, _, _, happ0, _, _⟩ := mem_gPi.1 hm
  obtain ⟨rfl, rfl⟩ := gmk_inj hfeq
  have hm1 := happ0 (gmk R_syn R_sem) hpR (by rw [gSyn_gmk]; exact hR_ty)
  -- Build glued `inl : A → disj A B` and `inr : B → disj A B`
  obtain ⟨fA, hfA⟩ : Thm (bounded natEnv) [] (imp A R_syn) := by
    refine Thm.intro (env := bounded natEnv) hA ?_
    have hdisj := Thm.disjI1 (env := bounded natEnv) (Γ := [A])
      (weakTy (env := bounded natEnv) hA) (weakTy (env := bounded natEnv) hB)
      (Thm.hyp (env := bounded natEnv) .zero)
    simpa only [R_syn, disj_liftN, VExpr.lift] using hdisj
  obtain ⟨fB, hfB⟩ : Thm (bounded natEnv) [] (imp B R_syn) := by
    refine Thm.intro (env := bounded natEnv) hB ?_
    have hdisj := Thm.disjI2 (env := bounded natEnv) (Γ := [B])
      (weakTy (env := bounded natEnv) hA) (weakTy (env := bounded natEnv) hB)
      (Thm.hyp (env := bounded natEnv) .zero)
    simpa only [R_syn, disj_liftN, VExpr.lift] using hdisj
  have hfA_mem : gmk fA empty ∈ gPi [] A R_syn.lift (ginterp [] A Subst.id ρ0) (fun _ => R_sem) :=
    gmk_empty_mem_gPi_prop hfA hCA hR_closed fun p hp => by
      obtain ⟨t, _, _, ht⟩ := hCA.1 p hp
      have hdp : BProvable natEnv A ∨ BProvable natEnv B := .inl ⟨t, ht⟩
      dsimp only [R_sem]; rw [ite_eq_left hdp]
  have hfB_mem : gmk fB empty ∈ gPi [] B R_syn.lift (ginterp [] B Subst.id ρ0) (fun _ => R_sem) :=
    gmk_empty_mem_gPi_prop hfB hCB hR_closed fun p hp => by
      obtain ⟨t, _, _, ht⟩ := hCB.1 p hp
      have hdp : BProvable natEnv A ∨ BProvable natEnv B := .inr ⟨t, ht⟩
      dsimp only [R_sem]; rw [ite_eq_left hdp]
  -- Normalize the syntactic types in `hm1` and apply to `fA` and `fB`
  have hsubA : (VExpr.forallE A.lift (VExpr.bvar 0).lift).subst (scons R_syn Subst.id) = imp A R_syn := by
    rw [imp, VExpr.subst, subst_lift_scons, VExpr.subst_id]
    congr 1
  have hsubB : (VExpr.forallE B.lift (VExpr.bvar 0).lift).subst (scons R_syn Subst.id) = imp B R_syn := by
    rw [imp, VExpr.subst, subst_lift_scons, VExpr.subst_id]
    congr 1
  have hsubA' : (VExpr.bvar 0).lift.subst (Subst.lift (scons R_syn Subst.id)) = R_syn.lift := rfl
  have hm1' : gmk (.app e R_syn) (app (ginterp [] e Subst.id ρ0) (gmk R_syn R_sem)) ∈
      gPi [] (imp A R_syn) (imp (imp B R_syn) R_syn).lift
        (gPi [] A R_syn.lift (ginterp [] A Subst.id ρ0) (fun _ => R_sem)) (fun _ =>
      gPi [] (imp B R_syn) R_syn.lift
        (gPi [] B R_syn.lift (ginterp [] B Subst.id ρ0) (fun _ => R_sem)) (fun _ => R_sem)) := by
    have hbody1 : (VExpr.forallE (VExpr.forallE B.lift (VExpr.bvar 0).lift) (VExpr.bvar 0).lift).lift.subst
        (Subst.lift (scons R_syn Subst.id)) = (imp (imp B R_syn) R_syn).lift := by
      rw [subst_lift_comm]; congr 1
      rw [imp, VExpr.subst, hsubB]; rfl
    have hbody2 : ∀ q : ZS,
        (VExpr.forallE B.lift (VExpr.bvar 0).lift).lift.subst (scons (gSyn q) (scons R_syn Subst.id)) =
        imp B R_syn := fun q => by
      rw [subst_lift_scons]; exact hsubB
    have hbody3 : ∀ q : ZS,
        (VExpr.bvar 0).lift.lift.subst (Subst.lift (scons (gSyn q) (scons R_syn Subst.id))) =
        R_syn.lift := fun q => by
      rw [subst_lift_comm, subst_lift_scons]; rfl
    have hA_eq : A.lift.subst (scons R_syn Subst.id) = A := by
      rw [subst_lift_scons, VExpr.subst_id]
    have hB_eq : ∀ q : ZS, B.lift.lift.subst (scons (gSyn q) (scons R_syn Subst.id)) = B := fun q => by
      rw [subst_lift_scons, subst_lift_scons, VExpr.subst_id]
    simpa only [gSyn_gmk, gSem_gmk, VExpr.subst, ginterp, subst_lift_scons, ginterp_lift, hsubA, hsubA',
      hbody1, hbody2, hbody3, hA_eq, hB_eq, zcons_zero, scons_zero, VExpr.subst_id, imp] using hm1
  obtain ⟨_, _, hfeq1, _, _, happ1, _, _⟩ := mem_gPi.1 hm1'
  obtain ⟨rfl, rfl⟩ := gmk_inj hfeq1
  have hm2 := happ1 (gmk fA empty) hfA_mem (by rw [gSyn_gmk]; exact hfA)
  obtain ⟨_, _, hfeq2, _, _, happ2, _, _⟩ := mem_gPi.1 hm2
  obtain ⟨rfl, rfl⟩ := gmk_inj hfeq2
  have hm3 := happ2 (gmk fB empty) hfB_mem (by rw [gSyn_gmk]; exact hfB)
  apply Classical.byContradiction; intro hnot
  dsimp only [R_sem] at hm3
  rw [ite_eq_right hnot] at hm3
  exact not_mem_empty _ hm3

/-- **Numerical Existence Property (NEP)**, unconditionally, for `BProvable natEnv`. -/
theorem bex_property {P : VExpr} (hP : BDefEq natEnv [nat] P P (.sort .zero))
    (h : BProvable natEnv (ex P)) :
    ∃ n : Nat, BProvable natEnv (P.inst (lit n)) := by
  apply Classical.byContradiction; intro hno
  have hno' : ∀ n : Nat, ¬Thm (bounded natEnv) [] (P.inst (lit n)) := fun n hn => hno ⟨n, hn⟩
  obtain ⟨e, he⟩ := h
  have hm := bdefeq_gsound_closed (Δ := []) he
  rw [ginterp_ex_elim hP hno'] at hm
  exact not_mem_empty _ hm

/-- **Unconditional refutation of Law of Excluded Middle** in `BProvable natEnv`,
at the Gödel/provability sentence `BProvN ⊥`. -/
theorem bnot_lem : ¬BProvable natEnv (disj (BProvN falseS) (neg (BProvN falseS))) := by
  intro h
  have hP : BDefEq natEnv [] (BProvN falseS) (BProvN falseS) (.sort .zero) :=
    ProvTy (env := bounded natEnv) (bchkT natT) falseS
  have hN : BDefEq natEnv [] (neg (BProvN falseS)) (neg (BProvN falseS)) (.sort .zero) :=
    negTy (env := bounded natEnv) hP
  rcases bdisj_property hP hN h with hp | hn
  · have hbody : BDefEq natEnv [nat] (prf (bchkT natT) (numT (encExpr falseS)) (.bvar 0) =ₒ zero)
        (prf (bchkT natT) (numT (encExpr falseS)) (.bvar 0) =ₒ zero) (.sort .zero) :=
      show (bounded natEnv).HasType [nat] _ (.sort .zero) by otype
    obtain ⟨k, hk⟩ := bex_property hbody hp
    have hk' : Thm (bounded natEnv) [] (prf (bchkT natT) (numT (encExpr falseS)) (lit k) =ₒ zero) := by
      have heq : (prf (bchkT natT) (numT (encExpr falseS)) (.bvar 0) =ₒ zero).inst (lit k) =
          (prf (bchkT natT) (numT (encExpr falseS)) (lit k) =ₒ zero) := by
        simp only [obj_simp]
      rwa [heq] at hk
    exact not_thm_prf_falseS bconsistent k hk'
  · exact bconsistent (bloeb_nat (falseTy (env := bounded natEnv)) hn)

/-- **Unconditional refutation of letterless Markov's Principle** (`¬¬□⊥ → □⊥`) in `BProvable natEnv`,
via the Artin gluing model over the consistent context `Δ = [BProvN ⊥]`. -/
theorem bnot_dne_boxBot :
    ¬BProvable natEnv (imp (neg (neg (BProvN falseS))) (BProvN falseS)) := by
  intro ⟨e, he⟩
  let Δ : List VExpr := [BProvN falseS]
  let P : VExpr := prf (bchkT natT) (numT (encExpr falseS)) (.bvar 0) =ₒ zero
  have hP : BDefEq natEnv [nat] P P (.sort .zero) :=
    show (bounded natEnv).HasType [nat] P (.sort .zero) by otype
  have hBox : BDefEq natEnv [] (BProvN falseS) (BProvN falseS) (.sort .zero) :=
    ProvTy (env := bounded natEnv) (bchkT natT) falseS
  -- Step 1: `ginterp Δ (BProvN falseS) Subst.id ρ0 = empty`
  have hBox_empty : ginterp Δ (BProvN falseS) Subst.id ρ0 = empty :=
    ginterp_ex_elim hP fun k hk => by
      have heq : P.inst (lit k) = (prf (bchkT natT) (numT (encExpr falseS)) (lit k) =ₒ zero) := by
        simp only [P, obj_simp]
      rw [heq] at hk
      exact not_thm_prf_falseS bprov_false_ctx_consistent k hk
  -- Step 2: `ginterp Δ (neg (BProvN falseS)) Subst.id ρ0 = empty`
  have hNeg_empty : ginterp Δ (neg (BProvN falseS)) Subst.id ρ0 = empty := by
    refine ext fun q => ?_
    simp only [not_mem_empty, iff_false]
    intro hq
    have hNeg_ty : BDefEq natEnv [] (neg (BProvN falseS)) (neg (BProvN falseS)) (.sort .zero) :=
      negTy (env := bounded natEnv) hBox
    obtain ⟨f, _, _, hf⟩ := (gPropU_elem_closed (ginterp_closed_prop (Δ := Δ) hNeg_ty)).1 q hq
    have hbot : Thm (bounded natEnv) Δ falseS :=
      Thm.mp (env := bounded natEnv) ⟨f, hf⟩ (by
        have hx := Thm.hyp (env := bounded natEnv) (Γ := Δ) .zero
        have hcl : (BProvN falseS).ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hBox).1
        rw [VExpr.lift, hcl.liftN_eq (Nat.zero_le _)] at hx
        exact hx)
    exact bprov_false_ctx_consistent hbot
  -- Step 3: `ginterp Δ (neg (neg (BProvN falseS))) Subst.id ρ0` is nonempty
  have hDne_nonempty : ∃ d, d ∈ ginterp Δ (neg (neg (BProvN falseS))) Subst.id ρ0 := by
    have hNeg_ty : BDefEq natEnv [] (neg (BProvN falseS)) (neg (BProvN falseS)) (.sort .zero) :=
      negTy (env := bounded natEnv) hBox
    obtain ⟨p, hp⟩ : Thm (bounded natEnv) Δ (neg (neg (BProvN falseS))) := by
      refine Thm.intro (env := bounded natEnv) (bdefeq_append (Δ := Δ) hNeg_ty) ?_
      have h0 : Thm (bounded natEnv) (neg (BProvN falseS) :: Δ) (neg (BProvN falseS)) := by
        have hx := Thm.hyp (env := bounded natEnv) (Γ := neg (BProvN falseS) :: Δ) .zero
        have hcl : (neg (BProvN falseS)).ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hNeg_ty).1
        rw [VExpr.lift, hcl.liftN_eq (Nat.zero_le _)] at hx
        exact hx
      have h1 : Thm (bounded natEnv) (neg (BProvN falseS) :: Δ) (BProvN falseS) := by
        have hx := Thm.hyp (env := bounded natEnv) (Γ := neg (BProvN falseS) :: Δ) (.succ .zero)
        have hcl : (BProvN falseS).ClosedN := (Typing.HasType.closedN (env := bounded natEnv) hBox).1
        rw [VExpr.lift, VExpr.lift, VExpr.liftN_liftN, hcl.liftN_eq (Nat.zero_le _)] at hx
        exact hx
      exact Thm.mp (env := bounded natEnv) h0 h1
    refine ⟨gmk p empty, ?_⟩
    rw [neg, ginterp_imp_id, hNeg_empty, ginterp_falseS]
    exact gmk_empty_mem_gPi_prop hp (GClosed.empty Δ _) (GClosed.empty Δ _)
      fun _ h => absurd h (not_mem_empty _)
  -- Step 4: apply `e : ¬¬□⊥ → □⊥` to `d ∈ ginterp Δ (¬¬□⊥)` to inhabit `empty`
  have hm := bdefeq_gsound_closed (Δ := Δ) he
  rw [ginterp_imp_id, hBox_empty] at hm
  obtain ⟨_, _, hfeq, _, _, happ, _, _⟩ := mem_gPi.1 hm
  obtain ⟨rfl, rfl⟩ := gmk_inj hfeq
  obtain ⟨d, hd⟩ := hDne_nonempty
  have hDne_ty : BDefEq natEnv [] (neg (neg (BProvN falseS))) (neg (neg (BProvN falseS))) (.sort .zero) :=
    negTy (env := bounded natEnv) (negTy (env := bounded natEnv) hBox)
  obtain ⟨t, s, rfl, ht⟩ := (gPropU_elem_closed (ginterp_closed_prop (Δ := Δ) hDne_ty)).1 d hd
  exact not_mem_empty _ (happ (gmk t s) hd (by rw [gSyn_gmk]; exact ht))

/-- **Unconditional refutation of raw internalized Disjunction Property `□(A ∨ B) → □A ∨ □B`**
in `BProvable natEnv`. -/
theorem bnot_internal_dp :
    ∃ A B : VExpr,
      BDefEq natEnv [] A A (.sort .zero) ∧ BDefEq natEnv [] B B (.sort .zero) ∧
      ¬BProvable natEnv (imp (BProvN (disj A B)) (disj (BProvN A) (BProvN B))) :=
  Int.bnot_internal_dp_of_dp fun _ _ hA hB h => bdisj_property hA hB h

end Headlines

end Incomplete
