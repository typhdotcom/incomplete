module
import all Init.Prelude
import all Lean.Level

public import Incomplete.Int.EvalClose
public import Incomplete.Int.Friedman

/-!
# 1-track Kleene realizability (`Ev`, `rzNat`, `kr`, `rz`) and `lem_extractor_c`

Defines the external 1-track call-by-name Kleene realizability translation over `bounded natEnv`:

- `Ev P e := ∃ v, EvalT e v ∧ P v`: evaluation-closed realizability predicate;
- `truePred := λ _ : Nat, trueS` (`Nat → Prop`);
- `rzNat : Nat → Nat → Prop`: impredicative inductive realizability predicate for `Nat`
  (`rzNat 0 zeroCode`, `Ev (rzNat n) k → rzNat (S n) (appT succCode k)`), with canonical numeral
  realizer `Ev_litT : ∀ n, Ev (rzNat n) (litT n)` and exact inversion `rzNat_inv`;
- `kr γ σ e` and `rz γ σ e`: 1-slot realizability translation (`Prop ↦ predTy`, `Nat ↦ Nat`,
  `Nat.rec.{1} ↦ Nat.rec.{.param 0}` instantiated at `krLevel γ M` on motive application,
  proofs `flevel = 0 ↦ trueI`), which is the syntactic identity on all `PR.tr` / `ev` / `numT`
  terms (`flevel_kr_ev`, `flevel_kr_numT`);
- `lem_extractor_c`: closed theorem in `bounded natEnv` extracting `LemEvalProp e'` from any
  realizer `e` of `X₀ := BProvN ⊥ ∨ ¬BProvN ⊥`, where `e' = app3 e zeroCode const0 const1`.
-/

@[expose] public section

namespace Incomplete.Realize
open Lean4Lean
open Obj hiding appT appT_liftN appT_inst lt_of_le_of_lt
open VExpr Typing PR EvalPR EvalLaws EvalClose Friedman

/-! ### `relTy`, `Ev`, `truePred`, and impredicative `rzNat` -/

/-- `Nat → Nat → Prop`. -/
def relTy : VExpr := .forallE nat predTy

/-- Evaluation-closed realizability predicate `Ev P e := ∃ v, EvalT e v ∧ P v`. -/
def Ev (P e : VExpr) : VExpr :=
  ex (conj (EvalT e.lift (.bvar 0)) (.app P.lift (.bvar 0)))

/-- Constant-true realizability predicate `λ _ : Nat, trueS : Nat → Prop`. -/
def truePred : VExpr := .lam nat trueS

/-- The inductive step premise of `rzNat` in a context with `R : relTy` at index `0`. -/
def rzNatStep : VExpr :=
  all (all (imp
    (ex (conj (EvalT (.bvar 1) (.bvar 0)) (app2 (.bvar 3) (.bvar 2) (.bvar 0))))
    (app2 (.bvar 2) (S (.bvar 1)) (appT (numT succCode) (.bvar 0)))))

/-- Impredicative inductive realizability predicate `rzNat : Nat → Nat → Prop`. -/
def rzNat : VExpr :=
  .lam nat (.lam nat (.forallE relTy
    (imp (app2 (.bvar 0) zero (numT zeroCode))
      (imp rzNatStep (app2 (.bvar 0) (.bvar 2) (.bvar 1))))))

section Simp
variable {n k : Nat} {P e x : VExpr}

private theorem liftN_add_k (e : VExpr) (n1 n2 k : Nat) :
    (e.liftN n1 k).liftN n2 k = e.liftN (n1 + n2) k :=
  VExpr.liftN'_liftN' (Nat.le_refl k) (Nat.le_add_left k n1)

private theorem liftN_instN_drop (e x : VExpr) {n j : Nat} (hj : j ≤ n) :
    (e.liftN (n + 1) 0).inst x j = e.liftN n 0 := by
  have h : (e.liftN n 0).liftN 1 j = e.liftN (n + 1) 0 :=
    VExpr.liftN'_liftN' (Nat.zero_le j) (by omega)
  rw [← h, VExpr.inst_liftN]

private theorem closedN_inst_ge {e x : VExpr} {m j : Nat} (hc : e.ClosedN m) (hm : m ≤ j) :
    e.inst x j = e := by
  induction e generalizing m j with
  | bvar i => simp only [VExpr.ClosedN] at hc; simp [VExpr.inst, instVar, show i < j by omega]
  | sort _ | const _ _ => rfl
  | app f a ihf iha => simp [VExpr.inst, ihf hc.1 hm, iha hc.2 hm]
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp [VExpr.inst, ihA hc.1 hm, ihb hc.2 (Nat.succ_le_succ hm)]
  | proj _ _ e ihe => simp [VExpr.inst, ihe hc hm]

@[obj_simp] theorem relTy_liftN : relTy.liftN n k = relTy := rfl
@[obj_simp] theorem relTy_inst : relTy.inst x k = relTy := rfl

@[obj_simp] theorem Ev_liftN : (Ev P e).liftN n k = Ev (P.liftN n k) (e.liftN n k) := by
  simp only [Ev, obj_simp, VExpr.lift, ← VExpr.lift_liftN', Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem Ev_inst : (Ev P e).inst x k = Ev (P.inst x k) (e.inst x k) := by
  simp only [Ev, obj_simp, VExpr.lift, Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem trueS_liftN : trueS.liftN n k = trueS := rfl
@[obj_simp] theorem trueS_inst : trueS.inst x k = trueS := rfl
@[obj_simp] theorem trueI_liftN : trueI.liftN n k = trueI := rfl
@[obj_simp] theorem trueI_inst : trueI.inst x k = trueI := rfl

@[obj_simp] theorem truePred_liftN : truePred.liftN n k = truePred := rfl
@[obj_simp] theorem truePred_inst : truePred.inst x k = truePred := rfl

theorem rzNatStep_liftN_ge1 {n k : Nat} (hk : 1 ≤ k) : rzNatStep.liftN n k = rzNatStep := by
  unfold rzNatStep
  have h1 : 0 < k + 1 + 1 + 1 := by omega
  have h2 : 1 < k + 1 + 1 + 1 := by omega
  have h3 : 2 < k + 1 + 1 + 1 := by omega
  have h4 : 3 < k + 1 + 1 + 1 := by omega
  have h5 : 0 < k + 1 + 1 := by omega
  have h6 : 1 < k + 1 + 1 := by omega
  have h7 : 2 < k + 1 + 1 := by omega
  simp only [obj_simp, h1, h2, h3, h4, h5, h6, h7, ite_true]

theorem rzNatStep_inst_ge1 {x : VExpr} {k : Nat} (hk : 1 ≤ k) : rzNatStep.inst x k = rzNatStep := by
  unfold rzNatStep
  have h1 : 0 < k + 1 + 1 + 1 := by omega
  have h2 : 1 < k + 1 + 1 + 1 := by omega
  have h3 : 2 < k + 1 + 1 + 1 := by omega
  have h4 : 3 < k + 1 + 1 + 1 := by omega
  have h5 : 0 < k + 1 + 1 := by omega
  have h6 : 1 < k + 1 + 1 := by omega
  have h7 : 2 < k + 1 + 1 := by omega
  simp only [obj_simp, h1, h2, h3, h4, h5, h6, h7, ite_true]

@[obj_simp] theorem rzNat_liftN : rzNat.liftN n k = rzNat := by
  unfold rzNat
  have h1 : 0 < k + 1 + 1 + 1 := by omega
  have h2 : 1 < k + 1 + 1 + 1 := by omega
  have h3 : 2 < k + 1 + 1 + 1 := by omega
  simp only [obj_simp, rzNatStep_liftN_ge1 (by omega : 1 ≤ k + 1 + 1 + 1), h1, h2, h3, ite_true]

@[obj_simp] theorem rzNat_inst : rzNat.inst x k = rzNat := by
  unfold rzNat
  have h1 : 0 < k + 1 + 1 + 1 := by omega
  have h2 : 1 < k + 1 + 1 + 1 := by omega
  have h3 : 2 < k + 1 + 1 + 1 := by omega
  simp only [obj_simp, rzNatStep_inst_ge1 (by omega : 1 ≤ k + 1 + 1 + 1), h1, h2, h3, ite_true]

end Simp

/-! ### Typing lemmas for `trueS`, `trueI`, `truePred`, `relTy`, `Ev`, `rzNat` -/

section Typing
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem trueSTy : env.HasType Γ trueS (.sort .zero) := by
  change env.HasType Γ (.forallE (.sort .zero) (imp (.bvar 0) (.bvar 0))) (.sort .zero)
  exact Obj.forallE_prop propTy (impTy (HasType.bvar .zero) (HasType.bvar .zero))

theorem trueITy : env.HasType Γ trueI trueS := by
  change env.HasType Γ (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0)))
    (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1)))
  exact .lam propTy (.lam (HasType.bvar .zero) (HasType.bvar .zero))

theorem Thm.trueIntro : Thm env Γ trueS := ⟨trueI, trueITy⟩

theorem truePredTy : env.HasType Γ truePred predTy :=
  .lam natTy trueSTy

theorem relTyTy :
    env.HasType Γ relTy (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))) :=
  .forallE natTy predTyTy

theorem app2RelTy {R a b : VExpr} (hR : env.HasType Γ R relTy) (ha : Tm env Γ a) (hb : Tm env Γ b) :
    env.HasType Γ (app2 R a b) (.sort .zero) :=
  .app' (.app' hR ha rfl) hb rfl

theorem EvTy {P e : VExpr} (hP : env.HasType Γ P predTy) (he : Tm env Γ e) :
    env.HasType Γ (Ev P e) (.sort .zero) := by
  unfold Ev
  refine exTy (conjTy (EvalTTy (weakNat he) (.bvar .zero)) (.app' (weakTy hP) (.bvar .zero) rfl))

theorem rzNatStepTy : env.HasType (relTy :: Γ) rzNatStep (.sort .zero) := by
  unfold rzNatStep
  refine allTy (allTy (impTy ?_ ?_))
  · refine exTy (conjTy (EvalTTy (.bvar (.succ .zero)) (.bvar .zero)) ?_)
    exact app2RelTy (.bvar (by olookup)) (.bvar (.succ (.succ .zero))) (.bvar .zero)
  · exact app2RelTy (.bvar (by olookup)) (STy (.bvar (.succ .zero))) (by otype)

theorem rzNatTy : env.HasType Γ rzNat relTy := by
  unfold rzNat
  refine .lam natTy (.lam natTy ?_)
  refine Obj.forallE_prop relTyTy (impTy ?_ (impTy rzNatStepTy ?_))
  · exact app2RelTy (.bvar (by olookup)) Obj.zeroTy (by otype)
  · exact app2RelTy (.bvar (by olookup)) (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero))

theorem rzNatAppTy {n : VExpr} (hn : Tm env Γ n) : env.HasType Γ (.app rzNat n) predTy :=
  .app' rzNatTy hn rfl

theorem rzNatApp2Ty {n v : VExpr} (hn : Tm env Γ n) (hv : Tm env Γ v) :
    env.HasType Γ (app2 rzNat n v) (.sort .zero) :=
  app2RelTy rzNatTy hn hv

end Typing

macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact trueSTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact truePredTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact relTyTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact rzNatTy)
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine EvTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine rzNatAppTy ?_); otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine rzNatApp2Ty ?_ ?_) <;> otype))

/-! ### Higher-order quantifiers (`predTy`, `relTy`) and basic `Ev` / `rzNat` lemmas -/

section EvLaws
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem Thm.predAllI {P : VExpr} (h : Thm env (predTy :: Γ) P) :
    Thm env Γ (.forallE predTy P) :=
  let ⟨_, hp⟩ := h; ⟨_, .lam predTyTy hp⟩

theorem Thm.predAllE {P Q : VExpr} (h : Thm env Γ (.forallE predTy P))
    (hQ : env.HasType Γ Q predTy) : Thm env Γ (P.inst Q) :=
  let ⟨_, hp⟩ := h; ⟨_, .app hp hQ⟩

theorem Thm.relAllI {P : VExpr} (h : Thm env (relTy :: Γ) P) :
    Thm env Γ (.forallE relTy P) :=
  let ⟨_, hp⟩ := h; ⟨_, .lam relTyTy hp⟩

theorem Thm.relAllE {P R : VExpr} (h : Thm env Γ (.forallE relTy P))
    (hR : env.HasType Γ R relTy) : Thm env Γ (P.inst R) :=
  let ⟨_, hp⟩ := h; ⟨_, .app hp hR⟩

theorem Thm.app_lam_nat {B a : VExpr} (hB : env.HasType (nat :: Γ) B (.sort .zero))
    (ha : Tm env Γ a) :
    Thm env Γ (.app (.lam nat B) a) ↔ Thm env Γ (B.inst a) := by
  have hb : env.IsDefEq Γ (.app (.lam nat B) a) (B.inst a) (.sort .zero) := .beta hB ha
  exact ⟨fun ⟨p, hp⟩ => ⟨p, hb.defeq hp⟩, fun ⟨p, hp⟩ => ⟨p, hb.symm.defeq hp⟩⟩

theorem Thm.app2_lam_nat {B a b : VExpr} (hB : env.HasType (nat :: nat :: Γ) B (.sort .zero))
    (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Thm env Γ (app2 (.lam nat (.lam nat B)) a b) ↔ Thm env Γ ((B.inst a 1).inst b 0) := by
  have h1 : env.IsDefEq Γ (.app (.lam nat (.lam nat B)) a) ((VExpr.lam nat B).inst a) predTy :=
    .beta (.lam natTy hB) ha
  have h2 : env.IsDefEq Γ (.app ((VExpr.lam nat B).inst a) b) ((B.inst a 1).inst b 0) (.sort .zero) :=
    .beta (hB.instN (.succ .zero) ha) hb
  have h12 : env.IsDefEq Γ (app2 (.lam nat (.lam nat B)) a b) ((B.inst a 1).inst b 0) (.sort .zero) :=
    (IsDefEq.appDF h1 hb).trans h2
  exact ⟨fun ⟨p, hp⟩ => ⟨p, h12.defeq hp⟩, fun ⟨p, hp⟩ => ⟨p, h12.symm.defeq hp⟩⟩

private theorem forallE_prop_defeq {u : VLevel} {A₁ A₂ B₁ B₂ : VExpr}
    (hA : env.IsDefEq Γ A₁ A₂ (.sort u)) (hB : env.IsDefEq (A₁ :: Γ) B₁ B₂ (.sort .zero))
    (hu' : u.WF 0 := by decide) (hu : u.eval [] ≤ 1 := by decide) :
    env.IsDefEq Γ (.forallE A₁ B₁) (.forallE A₂ B₂) (.sort .zero) :=
  (IsDefEq.sortDF (l := .imax u .zero) (l' := .zero) ⟨hu', trivial⟩ trivial
    (VLevel.equiv_def.2 fun _ => by simp [VLevel.eval, Lean.Nat.imax])
    (by simp [VLevel.eval, Lean.Nat.imax])).defeqDF
    (.forallEDF hA hB hu' trivial hu (by decide))

private theorem imp_defeq {P₁ P₂ Q₁ Q₂ : VExpr}
    (hP : env.IsDefEq Γ P₁ P₂ (.sort .zero)) (hQ : env.IsDefEq Γ Q₁ Q₂ (.sort .zero)) :
    env.IsDefEq Γ (imp P₁ Q₁) (imp P₂ Q₂) (.sort .zero) :=
  forallE_prop_defeq hP hQ.weak

private theorem conj_defeq {P₁ P₂ Q₁ Q₂ : VExpr}
    (hP : env.IsDefEq Γ P₁ P₂ (.sort .zero)) (hQ : env.IsDefEq Γ Q₁ Q₂ (.sort .zero)) :
    env.IsDefEq Γ (conj P₁ Q₁) (conj P₂ Q₂) (.sort .zero) :=
  forallE_prop_defeq propTy
    (imp_defeq (imp_defeq hP.weak (imp_defeq hQ.weak (HasType.bvar .zero))) (HasType.bvar .zero))

private theorem ex_defeq {P₁ P₂ : VExpr} (hP : env.IsDefEq (nat :: Γ) P₁ P₂ (.sort .zero)) :
    env.IsDefEq Γ (ex P₁) (ex P₂) (.sort .zero) :=
  forallE_prop_defeq propTy
    (imp_defeq (forallE_prop_defeq natTy (imp_defeq (hP.weakN (.succ .one)) (HasType.bvar (.succ .zero))))
      (HasType.bvar .zero))

/-- Congruence of `Ev P e` under definitional equality of `P`. -/
theorem Ev_defeq {P₁ P₂ e : VExpr} (hP : env.IsDefEq Γ P₁ P₂ predTy) (he : Tm env Γ e) :
    env.IsDefEq Γ (Ev P₁ e) (Ev P₂ e) (.sort .zero) :=
  ex_defeq (conj_defeq (EvalTTy (weakNat he) (HasType.bvar .zero)) (IsDefEq.appDF hP.weak (HasType.bvar .zero)))

theorem Ev.intro {P e v : VExpr} (hP : env.HasType Γ P predTy) (he : Tm env Γ e) (hv : Tm env Γ v)
    (hev : Thm env Γ (EvalT e v)) (hPv : Thm env Γ (.app P v)) :
    Thm env Γ (Ev P e) := by
  unfold Ev
  refine Thm.exI (conjTy (EvalTTy (weakNat he) (.bvar .zero)) (.app' (weakTy hP) (.bvar .zero) rfl)) hv ?_
  exact (Thm.conjI (EvalTTy he hv) (.app' hP hv rfl) hev hPv).cast (by simp only [VExpr.lift, obj_simp])

theorem Ev.elim {P e Q : VExpr} (hP : env.HasType Γ P predTy) (he : Tm env Γ e)
    (hQ : env.HasType Γ Q (.sort .zero)) (h : Thm env Γ (Ev P e))
    (k : Thm env (conj (EvalT e.lift (.bvar 0)) (.app P.lift (.bvar 0)) :: nat :: Γ) Q.lift.lift) :
    Thm env Γ Q :=
  Thm.exEHT (conjTy (EvalTTy (weakNat he) (.bvar .zero)) (.app' (weakTy hP) (.bvar .zero) rfl))
    hQ h fun _ _ => k

theorem Ev_congr {P e₁ e₂ : VExpr} (hP : env.HasType Γ P predTy) (he₁ : Tm env Γ e₁) (he₂ : Tm env Γ e₂)
    (heq : Thm env Γ (e₁ =ₒ e₂)) (h : Thm env Γ (Ev P e₁)) : Thm env Γ (Ev P e₂) := by
  refine Ev.elim hP he₁ (EvTy hP he₂) h ?_
  let Δ := conj (EvalT e₁.lift (.bvar 0)) (.app P.lift (.bvar 0)) :: nat :: Γ
  have hp : Thm env Δ (conj (EvalT e₁.lift.lift (.bvar 1)) (.app P.lift.lift (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ) .zero).cast (by simp only [VExpr.lift, obj_simp])
  have hvT : Tm env Δ (.bvar 1) := by otype
  have hP' : env.HasType Δ P.lift.lift predTy := weakTy (weakTy hP)
  have he1' : Tm env Δ e₁.lift.lift := weakNat (weakNat he₁)
  have he2' : Tm env Δ e₂.lift.lift := weakNat (weakNat he₂)
  have hev := Thm.conjE1 (EvalTTy he1' hvT) (.app' hP' hvT rfl) hp
  have hPv := Thm.conjE2 (EvalTTy he1' hvT) (.app' hP' hvT rfl) hp
  have heq' : Thm env Δ (e₁.lift.lift =ₒ e₂.lift.lift) := heq.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
  have hev2 := EvalT.congr he1' he2' hvT hvT heq' (Thm.refl hvT) hev
  exact (Ev.intro hP' he2' hvT hev2 hPv).cast (by simp only [VExpr.lift, obj_simp])

theorem Ev_app_left {P f vf a : VExpr} (hP : env.HasType Γ P predTy)
    (hf : Tm env Γ f) (hvf : Tm env Γ vf) (ha : Tm env Γ a)
    (hevf : Thm env Γ (EvalT f vf)) (h : Thm env Γ (Ev P (appT vf a))) :
    Thm env Γ (Ev P (appT f a)) := by
  refine Ev.elim hP (by otype) (EvTy hP (by otype)) h ?_
  let Δ := conj (EvalT (appT vf a).lift (.bvar 0)) (.app P.lift (.bvar 0)) :: nat :: Γ
  have hp : Thm env Δ (conj (EvalT (appT vf.lift.lift a.lift.lift) (.bvar 1)) (.app P.lift.lift (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ) .zero).cast (by simp only [VExpr.lift, obj_simp])
  have hvT : Tm env Δ (.bvar 1) := by otype
  have hP' : env.HasType Δ P.lift.lift predTy := weakTy (weakTy hP)
  have hf' : Tm env Δ f.lift.lift := weakNat (weakNat hf)
  have hvf' : Tm env Δ vf.lift.lift := weakNat (weakNat hvf)
  have ha' : Tm env Δ a.lift.lift := weakNat (weakNat ha)
  have hev := Thm.conjE1 (EvalTTy (by otype) hvT) (.app' hP' hvT rfl) hp
  have hPv := Thm.conjE2 (EvalTTy (by otype) hvT) (.app' hP' hvT rfl) hp
  have hevf' : Thm env Δ (EvalT f.lift.lift vf.lift.lift) :=
    hevf.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
  have hev2 := EvalT_app_left hf' hvf' ha' hvT hevf' hev
  exact (Ev.intro hP' (by otype) hvT hev2 hPv).cast (by simp only [VExpr.lift, obj_simp])

theorem Ev_beta_bw {P D b a : VExpr} (hP : env.HasType Γ P predTy)
    (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a)
    (h : Thm env Γ (Ev P (instT b a zero))) :
    Thm env Γ (Ev P (appT (lamT D b) a)) := by
  refine Ev.elim hP (by otype) (EvTy hP (by otype)) h ?_
  let Δ := conj (EvalT (instT b a zero).lift (.bvar 0)) (.app P.lift (.bvar 0)) :: nat :: Γ
  have hp : Thm env Δ (conj (EvalT (instT b.lift.lift a.lift.lift zero) (.bvar 1)) (.app P.lift.lift (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ) .zero).cast (by simp only [VExpr.lift, obj_simp])
  have hvT : Tm env Δ (.bvar 1) := by otype
  have hP' : env.HasType Δ P.lift.lift predTy := weakTy (weakTy hP)
  have hD' : Tm env Δ D.lift.lift := weakNat (weakNat hD)
  have hb' : Tm env Δ b.lift.lift := weakNat (weakNat hb)
  have ha' : Tm env Δ a.lift.lift := weakNat (weakNat ha)
  have hev := Thm.conjE1 (EvalTTy (by otype) hvT) (.app' hP' hvT rfl) hp
  have hPv := Thm.conjE2 (EvalTTy (by otype) hvT) (.app' hP' hvT rfl) hp
  have hev2 := EvalT_beta_bw hD' hb' ha' hvT hev
  exact (Ev.intro hP' (by otype) hvT hev2 hPv).cast (by simp only [VExpr.lift, obj_simp])

theorem Ev_truePred_of_eval {e v : VExpr} (he : Tm env Γ e) (hv : Tm env Γ v)
    (hev : Thm env Γ (EvalT e v)) : Thm env Γ (Ev truePred e) := by
  refine Ev.intro truePredTy he hv hev ?_
  exact (Thm.app_lam_nat trueSTy hv).2 Thm.trueIntro

/-- Unfold `app2 rzNat n v` by two β-steps. -/
theorem rzNat_beta {n v : VExpr} (hn : Tm env Γ n) (hv : Tm env Γ v) :
    env.IsDefEq Γ (app2 rzNat n v)
      (.forallE relTy
        (imp (app2 (.bvar 0) zero (numT zeroCode))
          (imp rzNatStep (app2 (.bvar 0) n.lift v.lift))))
      (.sort .zero) := by
  let body := VExpr.forallE relTy
    (imp (app2 (.bvar 0) zero (numT zeroCode))
      (imp rzNatStep (app2 (.bvar 0) (.bvar 2) (.bvar 1))))
  have hbodyT : env.HasType (nat :: nat :: Γ) body (.sort .zero) := by
    refine Obj.forallE_prop relTyTy (impTy ?_ (impTy rzNatStepTy ?_))
    · exact app2RelTy (.bvar (by olookup)) Obj.zeroTy (by otype)
    · exact app2RelTy (.bvar (by olookup)) (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero))
  have hb1 : env.IsDefEq Γ (.app rzNat n) ((VExpr.lam nat body).inst n) predTy :=
    .beta (.lam natTy hbodyT) hn
  have hb2 : env.IsDefEq Γ (.app ((VExpr.lam nat body).inst n) v) ((body.inst n 1).inst v 0) (.sort .zero) :=
    .beta (hbodyT.instN (.succ .zero) hn) hv
  have h12 : env.IsDefEq Γ (app2 rzNat n v) ((body.inst n 1).inst v 0) (.sort .zero) :=
    (IsDefEq.appDF hb1 hv).trans hb2
  have heq : (body.inst n 1).inst v 0 =
      .forallE relTy
        (imp (app2 (.bvar 0) zero (numT zeroCode))
          (imp rzNatStep (app2 (.bvar 0) n.lift v.lift))) := by
    dsimp only [body]
    simp only [VExpr.lift, obj_simp, rzNatStep_inst_ge1 (by decide : 1 ≤ 2),
      rzNatStep_inst_ge1 (by decide : 1 ≤ 1)]
  exact heq ▸ h12

/-- `rzNat 0 ⌜0⌝`. -/
theorem rzNat_zero_intro : Thm env Γ (app2 rzNat zero (numT zeroCode)) := by
  have hb := rzNat_beta (env := env) (Γ := Γ) Obj.zeroTy (by otype : Tm env Γ (numT zeroCode))
  have h : Thm env Γ (.forallE relTy
      (imp (app2 (.bvar 0) zero (numT zeroCode))
        (imp rzNatStep (app2 (.bvar 0) zero.lift (numT zeroCode).lift)))) := by
    refine Thm.relAllI ?_
    have h0T : env.HasType (relTy :: Γ) (app2 (.bvar 0) zero (numT zeroCode)) (.sort .zero) :=
      app2RelTy (.bvar (by olookup)) Obj.zeroTy (by otype)
    refine Thm.introH h0T fun h0 => ?_
    rw [VExpr.lift, imp_liftN]
    refine Thm.introH (weakTy rzNatStepTy) fun _ => ?_
    exact h0.weak.cast (by simp only [VExpr.lift, obj_simp])
  exact let ⟨p, hp⟩ := h; ⟨p, hb.symm.defeq hp⟩

/-- `Ev (rzNat n) k → rzNat (S n) (appT ⌜S⌝ k)`. -/
theorem rzNat_succ_intro {n k : VExpr} (hn : Tm env Γ n) (hk : Tm env Γ k)
    (hev : Thm env Γ (Ev (.app rzNat n) k)) :
    Thm env Γ (app2 rzNat (S n) (appT (numT succCode) k)) := by
  have hb := rzNat_beta (env := env) (Γ := Γ) (STy hn) (by otype : Tm env Γ (appT (numT succCode) k))
  have h : Thm env Γ (.forallE relTy
      (imp (app2 (.bvar 0) zero (numT zeroCode))
        (imp rzNatStep (app2 (.bvar 0) (S n).lift (appT (numT succCode) k).lift)))) := by
    refine Thm.relAllI ?_
    have h0T : env.HasType (relTy :: Γ) (app2 (.bvar 0) zero (numT zeroCode)) (.sort .zero) :=
      app2RelTy (.bvar (by olookup)) Obj.zeroTy (by otype)
    refine Thm.introH h0T fun h0 => ?_
    rw [VExpr.lift, imp_liftN]
    refine Thm.introH (weakTy rzNatStepTy) fun hs => ?_
    let Δ := (rzNatStep.lift :: app2 (.bvar 0) zero (numT zeroCode) :: relTy :: Γ)
    have hR : env.HasType Δ (.bvar 2) relTy := .bvar (by olookup)
    have h0' : Thm env Δ (app2 (.bvar 2) zero (numT zeroCode)) :=
      h0.weak.cast (by simp only [VExpr.lift, obj_simp])
    have hs' : Thm env Δ (all (all (imp
        (ex (conj (EvalT (.bvar 1) (.bvar 0)) (app2 (.bvar 5) (.bvar 2) (.bvar 0))))
        (app2 (.bvar 4) (S (.bvar 1)) (appT (numT succCode) (.bvar 0)))))) :=
      hs.cast (by simp only [VExpr.lift, rzNatStep, obj_simp])
    have hn' : Tm env Δ n.lift.lift.lift := weakNat (weakNat (weakNat hn))
    have hk' : Tm env Δ k.lift.lift.lift := weakNat (weakNat (weakNat hk))
    have hev' : Thm env Δ (Ev (.app rzNat n.lift.lift.lift) k.lift.lift.lift) :=
      hev.weak.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
    have hstep1 : Thm env Δ (all (imp
        (ex (conj (EvalT (.bvar 1) (.bvar 0)) (app2 (.bvar 4) n.lift.lift.lift.lift.lift (.bvar 0))))
        (app2 (.bvar 3) (S n.lift.lift.lift.lift) (appT (numT succCode) (.bvar 0))))) :=
      (Thm.allE hs' hn').cast (by simp only [VExpr.lift, obj_simp])
    have hstep : Thm env Δ (imp
        (ex (conj (EvalT k.lift.lift.lift.lift (.bvar 0)) (app2 (.bvar 3) n.lift.lift.lift.lift (.bvar 0))))
        (app2 (.bvar 2) (S n.lift.lift.lift) (appT (numT succCode) k.lift.lift.lift))) :=
      (Thm.allE hstep1 hk').cast (by simp only [VExpr.lift, obj_simp])
    have hexR : Thm env Δ (ex (conj (EvalT k.lift.lift.lift.lift (.bvar 0))
        (app2 (.bvar 3) n.lift.lift.lift.lift (.bvar 0)))) := by
      have hQ : env.HasType Δ (ex (conj (EvalT k.lift.lift.lift.lift (.bvar 0))
          (app2 (.bvar 3) n.lift.lift.lift.lift (.bvar 0)))) (.sort .zero) := by
        refine exTy (conjTy (EvalTTy (weakNat hk') (.bvar .zero)) ?_)
        exact app2RelTy (weakTy hR) (weakNat hn') (.bvar .zero)
      refine Ev.elim (rzNatAppTy hn') hk' hQ hev' ?_
      let Δ2 := conj (EvalT k.lift.lift.lift.lift (.bvar 0)) ((VExpr.app rzNat n.lift.lift.lift).lift.app (.bvar 0)) :: nat :: Δ
      have hp : Thm env Δ2 (conj (EvalT k.lift.lift.lift.lift.lift (.bvar 1))
          (app2 rzNat n.lift.lift.lift.lift.lift (.bvar 1))) :=
        (Thm.hyp (env := env) (Γ := Δ2) .zero).cast (by simp only [VExpr.lift, obj_simp]; rfl)
      have hv2 : Tm env Δ2 (.bvar 1) := by otype
      have hn2 : Tm env Δ2 n.lift.lift.lift.lift.lift := weakNat (weakNat hn')
      have hk2 : Tm env Δ2 k.lift.lift.lift.lift.lift := weakNat (weakNat hk')
      have hev2 := Thm.conjE1 (EvalTTy hk2 hv2) (rzNatApp2Ty hn2 hv2) hp
      have hrz2 := Thm.conjE2 (EvalTTy hk2 hv2) (rzNatApp2Ty hn2 hv2) hp
      have hR2 : env.HasType Δ2 (.bvar 4) relTy := .bvar (by olookup)
      have hbeta2 := rzNat_beta hn2 hv2
      have hrz2' : Thm env Δ2 (.forallE relTy
          (imp (app2 (.bvar 0) zero (numT zeroCode))
            (imp rzNatStep (app2 (.bvar 0) n.lift.lift.lift.lift.lift.lift (VExpr.bvar 1).lift)))) :=
        let ⟨p, hp⟩ := hrz2; ⟨p, hbeta2.defeq hp⟩
      have hinstR' : Thm env Δ2 (imp (app2 (.bvar 4) zero (numT zeroCode))
          (imp (rzNatStep.inst (.bvar 4)) (app2 (.bvar 4) n.lift.lift.lift.lift.lift (.bvar 1)))) :=
        (Thm.relAllE hrz2' hR2).cast (by simp only [VExpr.lift, obj_simp])
      have h0_2 : Thm env Δ2 (app2 (.bvar 4) zero (numT zeroCode)) :=
        h0'.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
      have hs_2 : Thm env Δ2 (rzNatStep.inst (.bvar 4)) := by
        have h : Thm env Δ2 (all (all (imp
            (ex (conj (EvalT (.bvar 1) (.bvar 0)) (app2 (.bvar 7) (.bvar 2) (.bvar 0))))
            (app2 (.bvar 6) (S (.bvar 1)) (appT (numT succCode) (.bvar 0)))))) :=
          hs'.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
        exact h.cast (by unfold rzNatStep; simp only [obj_simp])
      have hRnw : Thm env Δ2 (app2 (.bvar 4) n.lift.lift.lift.lift.lift (.bvar 1)) :=
        Thm.mp (Thm.mp hinstR' h0_2) hs_2
      have hbodyTy : env.HasType (nat :: Δ2)
          (conj (EvalT k.lift.lift.lift.lift.lift.lift (.bvar 0))
            (app2 (.bvar 5) n.lift.lift.lift.lift.lift.lift (.bvar 0))) (.sort .zero) :=
        conjTy (EvalTTy (weakNat hk2) (.bvar .zero)) (app2RelTy (weakTy hR2) (weakNat hn2) (.bvar .zero))
      have hconj := Thm.conjI (EvalTTy hk2 hv2) (app2RelTy hR2 hn2 hv2) hev2 hRnw
      have hex := Thm.exI hbodyTy hv2 (hconj.cast (by simp only [obj_simp]))
      exact hex.cast (by simp only [obj_simp])
    exact (Thm.mp hstep hexR).cast (by simp only [VExpr.lift, obj_simp])
  exact let ⟨p, hp⟩ := h; ⟨p, hb.symm.defeq hp⟩

/-- Canonical numeral realizability: `∀ n, Ev (rzNat n) (litT n)`. -/
theorem Ev_litT {n : VExpr} (hn : Tm env Γ n) : Thm env Γ (Ev (.app rzNat n) (litT n)) := by
  have hall : Thm env Γ (∀ₒ m, Ev (.app rzNat m) (litT m)) := by
    oind
    · have hlit0 : Thm env Γ (litT zero =ₒ numT zeroCode) := by
        have h := litT_zero (env := env) (Γ := Γ)
        have heq : encExpr zero = zeroCode := rfl
        rw [heq] at h
        exact h
      have hev0 : Thm env Γ (EvalT (litT zero) (numT zeroCode)) :=
        EvalT.congr (by otype) (by otype) (by otype) (by otype)
          (Thm.symm (by otype) (by otype) hlit0) (Thm.refl (by otype : Tm env Γ (numT zeroCode))) EvalT_zero
      exact (Ev.intro (rzNatAppTy Obj.zeroTy) (by otype) (by otype) hev0 rzNat_zero_intro).cast
        (by simp only [obj_simp])
    · refine Thm.introH (EvTy (rzNatAppTy (.bvar .zero)) (by otype)) fun hih => ?_
      let Δ := Ev (.app rzNat (.bvar 0)) (litT (.bvar 0)) :: nat :: Γ
      have hih' : Thm env Δ (Ev (.app rzNat (.bvar 1)) (litT (.bvar 1))) :=
        hih.cast (by simp only [VExpr.lift, obj_simp])
      have hm : Tm env Δ (.bvar 1) := by otype
      have hlitS : Thm env Δ (litT (S (.bvar 1)) =ₒ appT (numT succCode) (litT (.bvar 1))) := by
        have h := litT_succ (env := env) (Γ := Δ) hm
        exact h.cast (by unfold appT succCode Incomplete.succ; rfl)
      have hevS : Thm env Δ (EvalT (litT (S (.bvar 1))) (appT (numT succCode) (litT (.bvar 1)))) :=
        EvalT.congr (by otype) (by otype) (by otype) (by otype)
          (Thm.symm (by otype) (by otype) hlitS)
          (Thm.refl (by otype : Tm env Δ (appT (numT succCode) (litT (.bvar 1)))))
          (EvalT_succ_app (by otype))
      have hrzS : Thm env Δ (app2 rzNat (S (.bvar 1)) (appT (numT succCode) (litT (.bvar 1)))) :=
        rzNat_succ_intro hm (by otype) hih'
      exact (Ev.intro (rzNatAppTy (STy hm)) (by otype) (by otype) hevS hrzS).cast
        (by simp only [VExpr.lift, obj_simp])
  exact (Thm.allE hall hn).cast (by simp only [obj_simp])

/-- Closed body of the inversion predicate for `rzNat` (in context `[nat (v), nat (n)]`). -/
private def rzNatInvBody : VExpr :=
  disj (conj (.bvar 1 =ₒ zero) (.bvar 0 =ₒ numT zeroCode))
    (ex (ex (conj (.bvar 3 =ₒ S (.bvar 1))
      (conj (.bvar 2 =ₒ appT (numT succCode) (.bvar 0))
        (Ev (.app rzNat (.bvar 1)) (.bvar 0))))))

/-- Closed relation `λ n v, rzNat n v ∧ rzNatInvBody` used to prove `rzNat_inv`. -/
private def rzNatInvRel : VExpr :=
  .lam nat (.lam nat (conj (app2 rzNat (.bvar 1) (.bvar 0)) rzNatInvBody))

private theorem rzNatInvBody_liftN_ge2 {n k : Nat} (hk : 2 ≤ k) :
    rzNatInvBody.liftN n k = rzNatInvBody := by
  unfold rzNatInvBody
  have h1 : 0 < k := by omega
  have h2 : 1 < k := by omega
  have h3 : 0 < k + 1 + 1 := by omega
  have h4 : 1 < k + 1 + 1 := by omega
  have h5 : 2 < k + 1 + 1 := by omega
  have h6 : 3 < k + 1 + 1 := by omega
  simp only [obj_simp, h1, h2, h3, h4, h5, h6, ite_true]

private theorem rzNatInvBody_inst_ge2 {x : VExpr} {k : Nat} (hk : 2 ≤ k) :
    rzNatInvBody.inst x k = rzNatInvBody := by
  unfold rzNatInvBody
  have h1 : 0 < k := by omega
  have h2 : 1 < k := by omega
  have h3 : 0 < k + 1 + 1 := by omega
  have h4 : 1 < k + 1 + 1 := by omega
  have h5 : 2 < k + 1 + 1 := by omega
  have h6 : 3 < k + 1 + 1 := by omega
  simp only [obj_simp, h1, h2, h3, h4, h5, h6, ite_true]

private theorem rzNatInvRel_liftN {n k : Nat} : rzNatInvRel.liftN n k = rzNatInvRel := by
  unfold rzNatInvRel
  have h0 : 0 < k + 1 + 1 := by omega
  have h1 : 1 < k + 1 + 1 := by omega
  simp only [obj_simp, h0, h1, ite_true, rzNatInvBody_liftN_ge2 (by omega : 2 ≤ k + 1 + 1)]

private theorem rzNatInvRel_inst {x : VExpr} {k : Nat} : rzNatInvRel.inst x k = rzNatInvRel := by
  unfold rzNatInvRel
  have h0 : 0 < k + 1 + 1 := by omega
  have h1 : 1 < k + 1 + 1 := by omega
  simp only [obj_simp, h0, h1, ite_true, rzNatInvBody_inst_ge2 (by omega : 2 ≤ k + 1 + 1)]

private theorem rzNatInvBodyTy : env.HasType (nat :: nat :: Γ) rzNatInvBody (.sort .zero) := by
  unfold rzNatInvBody; otype

private theorem rzNatInvRelTy : env.HasType Γ rzNatInvRel relTy :=
  .lam natTy (.lam natTy (conjTy (rzNatApp2Ty (.bvar (.succ .zero)) (.bvar .zero)) rzNatInvBodyTy))

private theorem rzNatInvRel_unfold {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Thm env Γ (app2 rzNatInvRel a b) ↔
      Thm env Γ (conj (app2 rzNat a b)
        (disj (conj (a =ₒ zero) (b =ₒ numT zeroCode))
          (ex (ex (conj (a.lift.lift =ₒ S (.bvar 1))
            (conj (b.lift.lift =ₒ appT (numT succCode) (.bvar 0))
              (Ev (.app rzNat (.bvar 1)) (.bvar 0)))))))) := by
  have hB : env.HasType (nat :: nat :: Γ) (conj (app2 rzNat (.bvar 1) (.bvar 0)) rzNatInvBody) (.sort .zero) :=
    conjTy (rzNatApp2Ty (.bvar (.succ .zero)) (.bvar .zero)) rzNatInvBodyTy
  have h1 := Thm.app2_lam_nat hB ha hb
  have heq : ((conj (app2 rzNat (.bvar 1) (.bvar 0)) rzNatInvBody).inst a 1).inst b 0 =
      conj (app2 rzNat a b)
        (disj (conj (a =ₒ zero) (b =ₒ numT zeroCode))
          (ex (ex (conj (a.lift.lift =ₒ S (.bvar 1))
            (conj (b.lift.lift =ₒ appT (numT succCode) (.bvar 0))
              (Ev (.app rzNat (.bvar 1)) (.bvar 0))))))) := by
    unfold rzNatInvBody
    simp only [VExpr.lift, obj_simp]
  rw [← heq]; exact h1

/-- Exact inversion of `rzNat n v`: either `n = 0 ∧ v = ⌜0⌝` or
`∃ m k, n = S m ∧ v = app ⌜S⌝ k ∧ Ev (rzNat m) k`. -/
theorem rzNat_inv {n v : VExpr} (hn : Tm env Γ n) (hv : Tm env Γ v)
    (h : Thm env Γ (app2 rzNat n v)) :
    Thm env Γ ((n =ₒ zero ∧ₒ v =ₒ numT zeroCode) ∨ₒ
      (∃ₒ m, ∃ₒ k, n.lift.lift =ₒ S m ∧ₒ v.lift.lift =ₒ appT (numT succCode) k ∧ₒ Ev (.app rzNat m) k)) := by
  have hbeta := rzNat_beta hn hv
  have h' : Thm env Γ (.forallE relTy
      (imp (app2 (.bvar 0) zero (numT zeroCode))
        (imp rzNatStep (app2 (.bvar 0) n.lift v.lift)))) :=
    let ⟨p, hp⟩ := h; ⟨p, hbeta.defeq hp⟩
  have hR_app : Thm env Γ (imp (app2 rzNatInvRel zero (numT zeroCode))
      (imp (rzNatStep.inst rzNatInvRel) (app2 rzNatInvRel n v))) :=
    (Thm.relAllE h' rzNatInvRelTy).cast (by simp only [VExpr.lift, obj_simp, rzNatInvRel_liftN])
  have h0 : Thm env Γ (app2 rzNatInvRel zero (numT zeroCode)) := by
    rw [rzNatInvRel_unfold Obj.zeroTy (by otype)]
    have hL : Thm env Γ (zero =ₒ zero ∧ₒ numT zeroCode =ₒ numT zeroCode) :=
      Thm.conjI (by otype) (by otype) (Thm.refl Obj.zeroTy) (Thm.refl (by otype : Tm env Γ (numT zeroCode)))
    exact Thm.conjI (rzNatApp2Ty Obj.zeroTy (by otype)) (by otype) rzNat_zero_intro
      (Thm.disjI1 (by otype) (by otype) hL)
  have hs : Thm env Γ (rzNatStep.inst rzNatInvRel) := by
    have hstep_eq : rzNatStep.inst rzNatInvRel =
        all (all (imp
          (ex (conj (EvalT (.bvar 1) (.bvar 0)) (app2 rzNatInvRel (.bvar 2) (.bvar 0))))
          (app2 rzNatInvRel (S (.bvar 1)) (appT (numT succCode) (.bvar 0))))) := by
      unfold rzNatStep
      simp only [obj_simp, rzNatInvRel_liftN, Nat.zero_lt_succ, ite_true, show 1 < 2 by decide,
        show 1 < 3 by decide, show 2 < 3 by decide, show ¬(3 < 3) by decide,
        show ¬(2 < 2) by decide]
    rw [hstep_eq]
    refine Thm.allI (Thm.allI ?_)
    have hExTy : env.HasType (nat :: nat :: Γ)
        (ex (conj (EvalT (.bvar 1) (.bvar 0)) (app2 rzNatInvRel (.bvar 2) (.bvar 0)))) (.sort .zero) :=
      exTy (conjTy (EvalTTy (.bvar (.succ .zero)) (.bvar .zero))
        (app2RelTy rzNatInvRelTy (.bvar (.succ (.succ .zero))) (.bvar .zero)))
    refine Thm.introH hExTy fun hex => ?_
    let Δ := ex (conj (EvalT (.bvar 1) (.bvar 0)) (app2 rzNatInvRel (.bvar 2) (.bvar 0))) :: nat :: nat :: Γ
    have hm : Tm env Δ (.bvar 2) := by otype
    have hk : Tm env Δ (.bvar 1) := by otype
    have hEv : Thm env Δ (Ev (.app rzNat (.bvar 2)) (.bvar 1)) := by
      have hex' : Thm env Δ (ex (conj (EvalT (.bvar 2) (.bvar 0)) (app2 rzNatInvRel (.bvar 3) (.bvar 0)))) :=
        hex.cast (by simp only [VExpr.lift, obj_simp, rzNatInvRel_liftN])
      have hExBodyTy : env.HasType (nat :: Δ)
          (conj (EvalT (.bvar 2) (.bvar 0)) (app2 rzNatInvRel (.bvar 3) (.bvar 0))) (.sort .zero) :=
        conjTy (EvalTTy (.bvar (.succ (.succ .zero))) (.bvar .zero))
          (app2RelTy rzNatInvRelTy (.bvar (.succ (.succ (.succ .zero)))) (.bvar .zero))
      refine Thm.exEHT hExBodyTy (EvTy (rzNatAppTy hm) hk) hex' fun hwT hp => ?_
      let Δ2 := conj (EvalT (.bvar 2) (.bvar 0)) (app2 rzNatInvRel (.bvar 3) (.bvar 0)) :: nat :: Δ
      have hp' : Thm env Δ2 (conj (EvalT (.bvar 3) (.bvar 1)) (app2 rzNatInvRel (.bvar 4) (.bvar 1))) :=
        hp.cast (by simp only [VExpr.lift, obj_simp, rzNatInvRel_liftN])
      have hm2 : Tm env Δ2 (.bvar 4) := by otype
      have hk2 : Tm env Δ2 (.bvar 3) := by otype
      have hev2 := Thm.conjE1 (EvalTTy hk2 hwT) (app2RelTy rzNatInvRelTy hm2 hwT) hp'
      have hRmw := Thm.conjE2 (EvalTTy hk2 hwT) (app2RelTy rzNatInvRelTy hm2 hwT) hp'
      have hrz_mw : Thm env Δ2 (app2 rzNat (.bvar 4) (.bvar 1)) :=
        Thm.conjE1 (rzNatApp2Ty hm2 hwT) (by otype) ((rzNatInvRel_unfold hm2 hwT).1 hRmw)
      exact (Ev.intro (rzNatAppTy hm2) hk2 hwT hev2 hrz_mw).cast (by simp only [VExpr.lift, obj_simp])
    have hrzS : Thm env Δ (app2 rzNat (S (.bvar 2)) (appT (numT succCode) (.bvar 1))) :=
      rzNat_succ_intro hm hk hEv
    have hgoal : Thm env Δ (app2 rzNatInvRel (S (.bvar 2)) (appT (numT succCode) (.bvar 1))) := by
      rw [rzNatInvRel_unfold (STy hm) (by otype)]
      have hR_ex2 : Thm env Δ (∃ₒ k, S (.bvar 3) =ₒ S (.bvar 3) ∧ₒ
          appT (numT succCode) (.bvar 2) =ₒ appT (numT succCode) k ∧ₒ
          Ev (.app rzNat (.bvar 3)) k) :=
        Thm.exI (by otype) hk
          ((Thm.conjI (by otype) (by otype) (Thm.refl (STy hm))
            (Thm.conjI (by otype) (EvTy (rzNatAppTy hm) hk)
              (Thm.refl (by otype : Tm env Δ (appT (numT succCode) (.bvar 1)))) hEv)).cast
            (by simp only [obj_simp]))
      have hR_ex : Thm env Δ (∃ₒ m, ∃ₒ k, S (.bvar 4) =ₒ S m ∧ₒ
          appT (numT succCode) (.bvar 3) =ₒ appT (numT succCode) k ∧ₒ
          Ev (.app rzNat m) k) :=
        Thm.exI (by otype) hm (hR_ex2.cast (by simp only [obj_simp]))
      exact Thm.conjI (rzNatApp2Ty (STy hm) (by otype)) (by otype) hrzS
        (Thm.disjI2 (by otype) (by otype) (hR_ex.cast (by simp only [VExpr.lift, obj_simp])))
    exact hgoal.cast (by simp only [VExpr.lift, obj_simp, rzNatInvRel_liftN])
  have hRnv : Thm env Γ (app2 rzNatInvRel n v) := Thm.mp (Thm.mp hR_app h0) hs
  exact Thm.conjE2 (rzNatApp2Ty hn hv) (by otype) ((rzNatInvRel_unfold hn hv).1 hRnv)

end EvLaws

/-! ### 1-slot realizability translation `kr` and `rz` -/

/-- Classifies types `A` in `BDefEq natEnv` that contain a `Type 0`-level sort or large motive
binder (`Nat → Type 0`, `recTy.{1}`, `iotaZero.{1}.type`, etc.). -/
def isLarge (γ : List Nat) : VExpr → Bool
  | .sort l => l.eval [] ≥ 1
  | .forallE D B =>
    let k := flevel γ D - 1
    if flevel (k :: γ) B ≤ 1 then false
    else isLarge γ D || isLarge (k :: γ) B
  | _ => false

/-- Exact syntactic target `VLevel` of `kr γ σ e` when `e` has type `.sort u` (`u.eval [] = 1`)
or `∀ ..., .sort u`. -/
def krLevel (γ : List Nat) : VExpr → VLevel
  | .bvar _ => .param 0
  | .sort _ => .imax (.succ .zero) (.succ .zero)
  | .const _ _ => .succ .zero
  | .app f _ => krLevel γ f
  | .lam D b => krLevel ((flevel γ D - 1) :: γ) b
  | .forallE D B =>
    .imax (if flevel γ D ≤ 1 then .zero else krLevel γ D)
          (krLevel ((flevel γ D - 1) :: γ) B)
  | .proj _ _ e => krLevel γ e

/-- Lift every expression in a list by `n` above cutoff `k`. -/
def liftList (n k : Nat) (l : List VExpr) : List VExpr := l.map (·.liftN n k)

/-- Simultaneous 1-slot Kleene realizability translation `(kr γ σ e, rz γ σ e)`.
Defined as a single structural recursion on `VExpr` (avoiding `mutual` `WellFounded.fix`
overhead in kernel reduction). -/
def krRz (γ : List Nat) (σ : List VExpr) : VExpr → VExpr × VExpr
  | .bvar i =>
    (if γ.getD i 0 = 0 then trueI else .bvar i, σ.getD i truePred)
  | .sort l =>
    (if l.eval [] = 0 then predTy else .sort (.param 0), .lam predTy truePred)
  | .const c ls =>
    (if flevel γ (.const c ls) = 0 then trueI
     else if c == ``Nat.rec then .const ``Nat.rec [.param 0]
     else .const c ls,
     if c == ``Nat then rzNat else truePred)
  | .app f a =>
    let pf := krRz γ σ f
    let pa := krRz γ σ a
    (if flevel γ f = 0 then trueI
     else if flevel γ a = 2 then .app (pf.1.instL [krLevel γ a]) pa.1
     else .app pf.1 pa.1,
     .app pf.2 pa.1)
  | .lam D b =>
    let k := flevel γ D - 1
    let pD := krRz γ σ D
    let pb := krRz (k :: γ) (truePred :: liftList 1 0 σ) b
    (if flevel (k :: γ) b = 0 then trueI
     else .lam (if flevel γ D ≤ 1 then trueS else pD.1) pb.1,
     .lam (if flevel γ D ≤ 1 then trueS else pD.1) pb.2)
  | .forallE D B =>
    let k := flevel γ D - 1
    let fb := flevel (k :: γ) B
    let pD := krRz γ σ D
    let pB := krRz (k :: γ) (truePred :: liftList 1 0 σ) B
    let pB0 := krRz (0 :: γ) (truePred :: liftList 1 0 σ) B
    let pB1 := krRz (1 :: γ) (truePred :: liftList 1 0 σ) B
    let krF :=
      if fb = 0 then trueI
      else if fb = 1 then
        if flevel γ D ≤ 1 then
          .lam nat (all (imp (Ev pD.1.lift.lift (.bvar 0))
            (Ev (pB0.1.inst trueI 0).lift.lift (appT (.bvar 1) (.bvar 0)))))
        else
          .lam nat (.forallE pD.1.lift
            (all (imp (Ev (.app pD.2.lift.lift.lift (.bvar 1)) (.bvar 0))
              (Ev ((pB1.1.liftN 1 1).liftN 1 0) (appT (.bvar 2) (.bvar 0))))))
      else
        .forallE (if flevel γ D ≤ 1 then trueS else pD.1) pB.1
    let rzF :=
      if flevel γ D ≤ 1 then
        .lam (.forallE trueS pB0.1)
          (.lam nat (all (imp (Ev pD.1.lift.lift.lift (.bvar 0))
            (Ev (.app (pB0.2.inst trueI 0).lift.lift.lift (.app (.bvar 2) trueI))
                (appT (.bvar 1) (.bvar 0))))))
      else
        .lam (.forallE pD.1 pB1.1)
          (.lam nat (.forallE pD.1.lift.lift
            (all (imp (Ev (.app pD.2.lift.lift.lift.lift (.bvar 1)) (.bvar 0))
              (Ev (.app ((pB1.2.liftN 2 1).liftN 1 0) (.app (.bvar 3) (.bvar 1)))
                  (appT (.bvar 2) (.bvar 0)))))))
    (krF, rzF)
  | .proj _ _ _ => (trueI, truePred)

/-- 1-slot Kleene realizability translation `kr γ σ e`. -/
def kr (γ : List Nat) (σ : List VExpr) (e : VExpr) : VExpr := (krRz γ σ e).1

/-- Type realizability relation `rz γ σ A : kr A → Nat → Prop`. -/
def rz (γ : List Nat) (σ : List VExpr) (e : VExpr) : VExpr := (krRz γ σ e).2

theorem kr_bvar (γ σ i) : kr γ σ (.bvar i) = if γ.getD i 0 = 0 then trueI else .bvar i := rfl
theorem rz_bvar (γ σ i) : rz γ σ (.bvar i) = σ.getD i truePred := rfl
theorem kr_sort (γ σ l) : kr γ σ (.sort l) = if l.eval [] = 0 then predTy else .sort (.param 0) := rfl
theorem rz_sort (γ σ l) : rz γ σ (.sort l) = .lam predTy truePred := rfl
theorem kr_const (γ σ c ls) : kr γ σ (.const c ls) =
    if flevel γ (.const c ls) = 0 then trueI
    else if c == ``Nat.rec then .const ``Nat.rec [.param 0]
    else .const c ls := rfl
theorem rz_const (γ σ c ls) : rz γ σ (.const c ls) = if c == ``Nat then rzNat else truePred := rfl
theorem kr_app (γ σ f a) : kr γ σ (.app f a) =
    if flevel γ f = 0 then trueI
    else if flevel γ a = 2 then .app ((kr γ σ f).instL [krLevel γ a]) (kr γ σ a)
    else .app (kr γ σ f) (kr γ σ a) := rfl
theorem rz_app (γ σ f a) : rz γ σ (.app f a) = .app (rz γ σ f) (kr γ σ a) := rfl
theorem kr_lam (γ σ D b) : kr γ σ (.lam D b) =
    let k := flevel γ D - 1
    if flevel (k :: γ) b = 0 then trueI
    else .lam (if flevel γ D ≤ 1 then trueS else kr γ σ D)
              (kr (k :: γ) (truePred :: liftList 1 0 σ) b) := rfl
theorem rz_lam (γ σ D b) : rz γ σ (.lam D b) =
    let k := flevel γ D - 1
    .lam (if flevel γ D ≤ 1 then trueS else kr γ σ D)
         (rz (k :: γ) (truePred :: liftList 1 0 σ) b) := rfl
theorem kr_forallE (γ σ D B) : kr γ σ (.forallE D B) =
    let k := flevel γ D - 1
    let fb := flevel (k :: γ) B
    if fb = 0 then trueI
    else if fb = 1 then
      if flevel γ D ≤ 1 then
        .lam nat (all (imp (Ev (kr γ σ D).lift.lift (.bvar 0))
          (Ev ((kr (0 :: γ) (truePred :: liftList 1 0 σ) B).inst trueI 0).lift.lift
              (appT (.bvar 1) (.bvar 0)))))
      else
        .lam nat (.forallE (kr γ σ D).lift
          (all (imp (Ev (.app (rz γ σ D).lift.lift.lift (.bvar 1)) (.bvar 0))
            (Ev (((kr (1 :: γ) (truePred :: liftList 1 0 σ) B).liftN 1 1).liftN 1 0)
                (appT (.bvar 2) (.bvar 0))))))
    else
      .forallE (if flevel γ D ≤ 1 then trueS else kr γ σ D)
               (kr (k :: γ) (truePred :: liftList 1 0 σ) B) := rfl
theorem rz_forallE (γ σ D B) : rz γ σ (.forallE D B) =
    if flevel γ D ≤ 1 then
      .lam (.forallE trueS (kr (0 :: γ) (truePred :: liftList 1 0 σ) B))
        (.lam nat (all (imp (Ev (kr γ σ D).lift.lift.lift (.bvar 0))
          (Ev (.app ((rz (0 :: γ) (truePred :: liftList 1 0 σ) B).inst trueI 0).lift.lift.lift
                    (.app (.bvar 2) trueI))
              (appT (.bvar 1) (.bvar 0))))))
    else
      .lam (.forallE (kr γ σ D) (kr (1 :: γ) (truePred :: liftList 1 0 σ) B))
        (.lam nat (.forallE (kr γ σ D).lift.lift
          (all (imp (Ev (.app (rz γ σ D).lift.lift.lift.lift (.bvar 1)) (.bvar 0))
            (Ev (.app (((rz (1 :: γ) (truePred :: liftList 1 0 σ) B).liftN 2 1).liftN 1 0)
                      (.app (.bvar 3) (.bvar 1)))
                (appT (.bvar 2) (.bvar 0))))))) := rfl

/-! ### Closedness invariance for `flevel`, `krLevel`, `kr`, `rz` -/

theorem flevel_take_eq {e : VExpr} : ∀ {n : Nat}, e.ClosedN n →
    ∀ {γ₁ γ₂ : List Nat}, γ₁.take n = γ₂.take n → flevel γ₁ e = flevel γ₂ e := by
  induction e with
  | bvar i =>
    intro n hi γ₁ γ₂ h
    simp only [VExpr.ClosedN] at hi
    have hget : ∀ γ : List Nat, (γ.take n).getD i 0 = γ.getD i 0 := fun γ => by
      simp [List.getD_eq_getElem?_getD, hi]
    simp only [flevel, ← hget γ₁, ← hget γ₂, h]
  | sort _ => intro _ _ _ _ _; rfl
  | const _ _ => intro _ _ _ _ _; rfl
  | app f _ ihf _ => intro n ⟨hf, _⟩ γ₁ γ₂ h; exact ihf hf h
  | lam D b ihD ihb | forallE D b ihD ihb =>
    intro n ⟨hD, hb⟩ γ₁ γ₂ h
    simp only [flevel, ihD hD h]
    exact ihb hb (by simp [List.take_succ_cons, h])
  | proj _ _ _ ihe => intro n he γ₁ γ₂ h; exact ihe he h

theorem krLevel_take_eq {e : VExpr} : ∀ {n : Nat}, e.ClosedN n →
    ∀ {γ₁ γ₂ : List Nat}, γ₁.take n = γ₂.take n → krLevel γ₁ e = krLevel γ₂ e := by
  induction e with
  | bvar _ => intro _ _ _ _ _; rfl
  | sort _ => intro _ _ _ _ _; rfl
  | const _ _ => intro _ _ _ _ _; rfl
  | app f _ ihf _ => intro n ⟨hf, _⟩ γ₁ γ₂ h; exact ihf hf h
  | lam D b _ ihb =>
    intro n ⟨hD, hb⟩ γ₁ γ₂ h
    simp only [krLevel, flevel_take_eq hD h]
    exact ihb hb (by simp [List.take_succ_cons, h])
  | forallE D B ihD ihB =>
    intro n ⟨hD, hB⟩ γ₁ γ₂ h
    simp only [krLevel, flevel_take_eq hD h, ihD hD h]
    congr 1; exact ihB hB (by simp [List.take_succ_cons, h])
  | proj _ _ _ ihe => intro n he γ₁ γ₂ h; exact ihe he h

theorem kr_rz_take_eq {e : VExpr} : ∀ {n : Nat}, e.ClosedN n →
    ∀ {γ₁ γ₂ : List Nat} {σ₁ σ₂ : List VExpr},
      γ₁.take n = γ₂.take n → σ₁.take n = σ₂.take n →
      kr γ₁ σ₁ e = kr γ₂ σ₂ e ∧ rz γ₁ σ₁ e = rz γ₂ σ₂ e := by
  induction e with
  | bvar i =>
    intro n hi γ₁ γ₂ σ₁ σ₂ hγ hσ
    simp only [VExpr.ClosedN] at hi
    have hg : ∀ γ : List Nat, (γ.take n).getD i 0 = γ.getD i 0 := fun γ => by
      simp [List.getD_eq_getElem?_getD, hi]
    have hs : ∀ σ : List VExpr, (σ.take n).getD i truePred = σ.getD i truePred := fun σ => by
      simp [List.getD_eq_getElem?_getD, hi]
    exact ⟨by simp only [kr_bvar, ← hg γ₁, ← hg γ₂, hγ], by simp only [rz_bvar, ← hs σ₁, ← hs σ₂, hσ]⟩
  | sort _ => intro _ _ _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  | const _ _ => intro _ _ _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  | proj _ _ _ => intro _ _ _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  | app f a ihf iha =>
    intro n ⟨hf, ha⟩ γ₁ γ₂ σ₁ σ₂ hγ hσ
    have ⟨hfk, hfr⟩ := ihf hf hγ hσ
    have ⟨hak, _⟩ := iha ha hγ hσ
    exact ⟨by rw [kr_app, kr_app, flevel_take_eq hf hγ, flevel_take_eq ha hγ, krLevel_take_eq ha hγ, hfk, hak],
           by rw [rz_app, rz_app, hfr, hak]⟩
  | lam D b ihD ihb =>
    intro n ⟨hD, hb⟩ γ₁ γ₂ σ₁ σ₂ hγ hσ
    have ⟨hDk, _⟩ := ihD hD hγ hσ
    have hflD := flevel_take_eq hD hγ
    have hγ' : ((flevel γ₁ D - 1) :: γ₁).take (n + 1) = ((flevel γ₂ D - 1) :: γ₂).take (n + 1) := by
      simp [List.take_succ_cons, hflD, hγ]
    have hσ' : (truePred :: liftList 1 0 σ₁).take (n + 1) = (truePred :: liftList 1 0 σ₂).take (n + 1) := by
      simp [List.take_succ_cons, liftList, ← List.map_take, hσ]
    have ⟨hbk, hbr⟩ := ihb hb hγ' hσ'
    have hflb := flevel_take_eq hb hγ'
    exact ⟨by rw [kr_lam, kr_lam]; dsimp only; rw [hflb, hbk, hflD, hDk],
           by rw [rz_lam, rz_lam]; dsimp only; rw [hbr, hflD, hDk]⟩
  | forallE D B ihD ihB =>
    intro n ⟨hD, hB⟩ γ₁ γ₂ σ₁ σ₂ hγ hσ
    have ⟨hDk, hDr⟩ := ihD hD hγ hσ
    have hflD := flevel_take_eq hD hγ
    have hγ' : ∀ k, (k :: γ₁).take (n + 1) = (k :: γ₂).take (n + 1) := fun k => by
      simp [List.take_succ_cons, hγ]
    have hσ' : (truePred :: liftList 1 0 σ₁).take (n + 1) = (truePred :: liftList 1 0 σ₂).take (n + 1) := by
      simp [List.take_succ_cons, liftList, ← List.map_take, hσ]
    have hγD : ((flevel γ₁ D - 1) :: γ₁).take (n + 1) = ((flevel γ₂ D - 1) :: γ₂).take (n + 1) := by
      simp [List.take_succ_cons, hflD, hγ]
    have ⟨hBk, _⟩ := ihB hB hγD hσ'
    have hflB := flevel_take_eq hB hγD
    have ⟨hBk0, hBr0⟩ := ihB hB (hγ' 0) hσ'
    have ⟨hBk1, hBr1⟩ := ihB hB (hγ' 1) hσ'
    exact ⟨by rw [kr_forallE, kr_forallE]; dsimp only; rw [hflB, hBk, hflD, hDk, hDr, hBk0, hBk1],
           by rw [rz_forallE, rz_forallE]; rw [hflD, hDk, hDr, hBk0, hBr0, hBk1, hBr1]⟩

theorem kr_closed {e : VExpr} (he : e.ClosedN) (γ : List Nat) (σ : List VExpr) :
    kr γ σ e = kr [] [] e := (kr_rz_take_eq he (γ₁ := γ) (γ₂ := []) (σ₁ := σ) (σ₂ := []) rfl rfl).1

theorem flevel_closed {e : VExpr} (he : e.ClosedN) (γ : List Nat) :
    flevel γ e = flevel [] e := flevel_take_eq he (γ₁ := γ) (γ₂ := []) rfl

/-! ### `kr` is the identity on all `PR.tr` / `ev` / `numT` terms -/

/-- Pure `Nat`/PR expressions are preserved identically by `kr` (for any `σ`). -/
inductive PureNat : List Nat → VExpr → Prop where
  | bvar {γ : List Nat} {i : Nat} : γ.getD i 0 = 1 → PureNat γ (.bvar i)
  | zero {γ : List Nat} : PureNat γ Incomplete.zero
  | succ {γ : List Nat} {a : VExpr} : PureNat γ a → PureNat γ (.app Incomplete.succ a)
  | letNat {γ : List Nat} {g h : VExpr} : PureNat (1 :: γ) g → PureNat γ h →
      PureNat γ (.app (.lam nat g) h)
  | natRec {γ : List Nat} {z s n : VExpr} : PureNat γ z → PureNat (1 :: 1 :: γ) s → PureNat γ n →
      PureNat γ (natRec nat z (.lam nat (.lam nat s)) n)

theorem PureNat.flevel_and_kr {γ : List Nat} {e : VExpr} (h : PureNat γ e) :
    flevel γ e = 1 ∧ ∀ σ, kr γ σ e = e := by
  induction h with
  | @bvar γ₀ i hi =>
    refine ⟨hi, fun _ => ?_⟩
    rw [kr_bvar, hi]; rfl
  | zero =>
    refine ⟨rfl, fun _ => rfl⟩
  | @succ γ₀ a _ ih =>
    refine ⟨rfl, fun σ => ?_⟩
    rw [kr_app]
    have hfs : flevel γ₀ Incomplete.succ = 1 := rfl
    rw [hfs, ih.1]
    simp only [Nat.reduceEqDiff, ite_false]
    rw [ih.2 σ]; rfl
  | @letNat γ₀ g h _ _ ihg ihh =>
    refine ⟨by simp only [flevel, nat]; exact ihg.1, fun σ => ?_⟩
    rw [kr_app]
    have hfn : flevel γ₀ nat = 2 := rfl
    have hfl : flevel γ₀ (.lam nat g) = 1 := by simp only [flevel, hfn]; exact ihg.1
    rw [hfl, ihh.1]
    simp only [Nat.reduceEqDiff, ite_false]
    rw [kr_lam]; dsimp only
    rw [hfn, ihg.1]
    simp only [Nat.reduceSub, Nat.reduceEqDiff, show ¬(2 ≤ 1) by decide, ite_false]
    rw [ihg.2, ihh.2]; rfl
  | @natRec γ₀ z s n _ _ _ ihz ihs ihn =>
    refine ⟨rfl, fun σ => ?_⟩
    have hfn : flevel γ₀ nat = 2 := rfl
    have hfR : flevel γ₀ (.const ``Nat.rec [.succ .zero]) = 1 := rfl
    have hfM : flevel γ₀ (motive nat) = 2 := rfl
    have hkM : kr γ₀ σ (motive nat) = motive nat := by
      unfold motive; rw [kr_lam]; dsimp only; rw [hfn]
      have h1 : flevel (1 :: γ₀) nat = 2 := rfl
      rw [h1]; simp only [Nat.reduceSub, Nat.reduceEqDiff, show ¬(2 ≤ 1) by decide, ite_false]
      rfl
    have hklM : krLevel γ₀ (motive nat) = .succ .zero := rfl
    have hkR : (kr γ₀ σ (.const ``Nat.rec [.succ .zero])).instL [.succ .zero] =
        .const ``Nat.rec [.succ .zero] := rfl
    have hfs : flevel γ₀ (.lam nat (.lam nat s)) = 1 := by
      simp only [flevel, hfn]; exact ihs.1
    have hks : kr γ₀ σ (.lam nat (.lam nat s)) = .lam nat (.lam nat s) := by
      rw [kr_lam]; dsimp only; rw [hfn]
      have h1 : flevel (1 :: γ₀) (.lam nat s) = 1 := by simp only [flevel, nat]; exact ihs.1
      rw [h1]; simp only [Nat.reduceSub, Nat.reduceEqDiff, show ¬(2 ≤ 1) by decide, ite_false]
      rw [kr_lam]; dsimp only; rw [show flevel (1 :: γ₀) nat = 2 from rfl, ihs.1]
      simp only [Nat.reduceSub, Nat.reduceEqDiff, show ¬(2 ≤ 1) by decide, ite_false]
      rw [ihs.2]; rfl
    unfold Incomplete.natRec; simp only [VExpr.appN]
    rw [kr_app]
    have hf3 : flevel γ₀ (.app (.app (.app (.const ``Nat.rec [.succ .zero]) (motive nat)) z) (.lam nat (.lam nat s))) = 1 := rfl
    rw [hf3, ihn.1]; simp only [Nat.reduceEqDiff, ite_false]
    rw [kr_app]
    have hf2 : flevel γ₀ (.app (.app (.const ``Nat.rec [.succ .zero]) (motive nat)) z) = 1 := rfl
    rw [hf2, hfs]; simp only [Nat.reduceEqDiff, ite_false]
    rw [kr_app]
    have hf1 : flevel γ₀ (.app (.const ``Nat.rec [.succ .zero]) (motive nat)) = 1 := rfl
    rw [hf1, ihz.1]; simp only [Nat.reduceEqDiff, ite_false]
    rw [kr_app, hfR, hfM]; simp only [Nat.reduceEqDiff, ite_false, ite_true]
    rw [hklM, hkR, hkM, ihz.2, hks, ihn.2]

theorem PureNat.liftN {e : VExpr} : ∀ {γ₁ γ₂ γm : List Nat},
    PureNat (γ₁ ++ γ₂) e → PureNat (γ₁ ++ γm ++ γ₂) (e.liftN γm.length γ₁.length) := by
  intro γ₁ γ₂ γm h
  generalize hγ : γ₁ ++ γ₂ = γ at h
  induction h generalizing γ₁ γ₂ γm with
  | @bvar _ i hi =>
    subst hγ
    simp only [VExpr.liftN, liftVar]
    split
    · rename_i hlt
      refine .bvar ?_
      rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left hlt]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using hi
    · rename_i hge
      have h2 : γ₁.length ≤ i := Nat.le_of_not_lt hge
      refine .bvar ?_
      rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega)]
      have hsub : γm.length + i - γ₁.length - γm.length = i - γ₁.length := by omega
      rw [hsub]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right h2] using hi
  | zero => exact .zero
  | succ _ ih => exact .succ (ih hγ)
  | letNat _ _ ihg ihh =>
    subst hγ
    exact .letNat (ihg (γ₁ := 1 :: γ₁) rfl) (ihh rfl)
  | @natRec _ z s n _ _ _ ihz ihs ihn =>
    subst hγ
    have heq : (Incomplete.natRec nat z (VExpr.lam nat (VExpr.lam nat s)) n).liftN γm.length γ₁.length =
        Incomplete.natRec nat (z.liftN γm.length γ₁.length)
          (VExpr.lam nat (VExpr.lam nat (s.liftN γm.length (γ₁.length + 1 + 1))))
          (n.liftN γm.length γ₁.length) := rfl
    rw [heq]
    exact .natRec (ihz rfl) (ihs (γ₁ := 1 :: 1 :: γ₁) rfl) (ihn rfl)

theorem pureNat_tr_subst : ∀ (f : PR) (γ : List Nat) (σ : Subst),
    (∀ i, PureNat γ (σ i)) → PureNat γ (f.tr.subst σ)
  | .zero, _, _, _ => .zero
  | .var i, _, _, hσ => hσ i
  | .succ f, γ, σ, hσ => .succ (pureNat_tr_subst f γ σ hσ)
  | .push h g, γ, σ, hσ => by
    refine .letNat (pureNat_tr_subst g (1 :: γ) σ.lift fun i => ?_) (pureNat_tr_subst h γ σ hσ)
    cases i with
    | zero => exact .bvar rfl
    | succ i => exact (hσ i).liftN (γ₁ := []) (γm := [1])
  | .prec g h, γ, σ, hσ => by
    have hgl : g.tr.lift.subst σ = g.tr.subst (fun i => σ (i + 1)) := by
      rw [VExpr.lift, liftN_subst_eq]
      apply congrArg (g.tr.subst); funext i
      simp [shiftS, liftVar, Nat.add_comm]
    have hhl : (h.tr.liftN 1 2).subst σ.lift.lift = h.tr.subst (shiftS σ.lift.lift 1 2) :=
      liftN_subst_eq h.tr 2 σ.lift.lift
    simp only [PR.tr, natRec, motive, VExpr.appN, VExpr.subst, nat_subst, hgl, hhl]
    refine .natRec (pureNat_tr_subst g γ (fun i => σ (i + 1)) fun i => hσ (i + 1))
      (pureNat_tr_subst h (1 :: 1 :: γ) (shiftS σ.lift.lift 1 2) fun i => ?_)
      (hσ 0)
    match i with
    | 0 => exact .bvar rfl
    | 1 => exact .bvar rfl
    | i + 2 =>
      have hl : liftVar 1 (i + 2) 2 = i + 3 := by
        simp only [liftVar, show ¬(i + 2 < 2) by omega, ite_false]; omega
      simp only [shiftS, hl, Subst.lift]
      have h1 := (hσ (i + 1)).liftN (γ₁ := []) (γm := [1])
      exact h1.liftN (γ₁ := []) (γm := [1])

theorem pureNat_ev (f : PR) (l : List VExpr) (γ : List Nat) (hl : ∀ x ∈ l, PureNat γ x) :
    PureNat γ (ev f l) :=
  pureNat_tr_subst f γ (valS l) fun i => by
    simp only [valS, List.getD_eq_getElem?_getD]
    by_cases hi : i < l.length
    · rw [List.getElem?_eq_getElem hi]; exact hl _ (List.getElem_mem hi)
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]; exact .zero

theorem pureNat_numT (n : Nat) (γ : List Nat) : PureNat γ (numT n) :=
  pureNat_ev (PR.numC n) [] γ (fun _ h => nomatch h)

theorem flevel_kr_ev (f : PR) (l : List VExpr) (γ : List Nat) (hl : ∀ x ∈ l, PureNat γ x) :
    flevel γ (ev f l) = 1 ∧ ∀ σ, kr γ σ (ev f l) = ev f l :=
  (pureNat_ev f l γ hl).flevel_and_kr

theorem flevel_kr_numT (n : Nat) (γ : List Nat) :
    flevel γ (numT n) = 1 ∧ ∀ σ, kr γ σ (numT n) = numT n :=
  (pureNat_numT n γ).flevel_and_kr

/-! ### Closed realizer codes and `X₀ := BProvN ⊥ ∨ ¬BProvN ⊥` -/

/-- The letterless LEM sentence `BProvN ⊥ ∨ ¬BProvN ⊥`. -/
noncomputable def X₀ : VExpr := disj (BProvN falseS) (neg (BProvN falseS))

/-- Constant-`0` realizer code `λ _ : Nat, ⌜0⌝`. -/
def const0 : VExpr := lamT (numT (encExpr nat)) (numT zeroCode)

/-- Constant-`1` realizer code `λ _ : Nat, ⌜1⌝`. -/
def const1 : VExpr := lamT (numT (encExpr nat)) (numT oneCode)

/-- Two-argument projection realizer code `λ _ : Nat, λ x : Nat, x` (`id2 a b ⇓ b`). -/
def id2 : VExpr := lamT (numT (encExpr nat)) (lamT (numT (encExpr nat)) (numT (encExpr (.bvar 0))))

section ClosedCodeLemmas
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

@[obj_simp] theorem const0_liftN {n k : Nat} : const0.liftN n k = const0 := by
  simp only [const0, obj_simp]
@[obj_simp] theorem const0_inst {x : VExpr} {k : Nat} : const0.inst x k = const0 := by
  simp only [const0, obj_simp]
@[obj_simp] theorem const1_liftN {n k : Nat} : const1.liftN n k = const1 := by
  simp only [const1, obj_simp]
@[obj_simp] theorem const1_inst {x : VExpr} {k : Nat} : const1.inst x k = const1 := by
  simp only [const1, obj_simp]
@[obj_simp] theorem id2_liftN {n k : Nat} : id2.liftN n k = id2 := by
  simp only [id2, obj_simp]
@[obj_simp] theorem id2_inst {x : VExpr} {k : Nat} : id2.inst x k = id2 := by
  simp only [id2, obj_simp]

theorem const0Ty : Tm env Γ const0 := by unfold const0; otype
theorem const1Ty : Tm env Γ const1 := by unfold const1; otype
theorem id2Ty : Tm env Γ id2 := by unfold id2; otype

theorem instT_numT_closed {e : VExpr} (he : e.ClosedN) {a k : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (numT (encExpr e)) a k =ₒ numT (encExpr e)) :=
  FriedmanObj.instT_closed_expr e 0 he ha hk (zero_le hk)

theorem EvalT_const0_app {a : VExpr} (ha : Tm env Γ a) :
    Thm env Γ (EvalT (appT const0 a) (numT zeroCode)) := by
  have hinst : Thm env Γ (instT (numT zeroCode) a zero =ₒ numT zeroCode) :=
    instT_numT_closed (e := Incomplete.zero) trivial ha Obj.zeroTy
  have hev := EvalT.congr (by otype) (by otype) (by otype) (by otype)
    (Thm.symm (by otype) (by otype) hinst) (Thm.refl (by otype : Tm env Γ (numT zeroCode))) EvalT_zero
  exact EvalT_beta_bw (by otype) (by otype) ha (by otype) hev

theorem EvalT_const1_app {a : VExpr} (ha : Tm env Γ a) :
    Thm env Γ (EvalT (appT const1 a) (numT oneCode)) := by
  have hinst : Thm env Γ (instT (numT oneCode) a zero =ₒ numT oneCode) :=
    instT_numT_closed (e := .app Incomplete.succ Incomplete.zero) ⟨trivial, trivial⟩ ha Obj.zeroTy
  have hev := EvalT.congr (by otype) (by otype) (by otype) (by otype)
    (Thm.symm (by otype) (by otype) hinst) (Thm.refl (by otype : Tm env Γ (numT oneCode))) EvalT_one
  exact EvalT_beta_bw (by otype) (by otype) ha (by otype) hev

theorem EvalT_id2_app1 {a : VExpr} (ha : Tm env Γ a) :
    Thm env Γ (EvalT (appT id2 a) (lamT (numT (encExpr nat)) (numT (encExpr (.bvar 0))))) := by
  have hcl : (VExpr.lam nat (.bvar 0)).ClosedN := ⟨trivial, Nat.zero_lt_succ 0⟩
  have hlam : Thm env Γ (lamT (numT (encExpr nat)) (numT (encExpr (.bvar 0))) =ₒ
      numT (encExpr (.lam nat (.bvar 0)))) :=
    Thm.symm (by otype) (by otype) (numT_lam nat (.bvar 0))
  have hinst : Thm env Γ (instT (lamT (numT (encExpr nat)) (numT (encExpr (.bvar 0)))) a zero =ₒ
      lamT (numT (encExpr nat)) (numT (encExpr (.bvar 0)))) := by
    have h0 := instT_numT_closed (e := .lam nat (.bvar 0)) hcl ha Obj.zeroTy
    orw [hlam, h0]
  have hev := EvalT.congr (by otype) (by otype) (by otype) (by otype)
    (Thm.symm (by otype) (by otype) hinst)
    (Thm.refl (by otype : Tm env Γ (lamT (numT (encExpr nat)) (numT (encExpr (.bvar 0))))))
    (EvalT_lam (by otype) (by otype))
  exact EvalT_beta_bw (by otype) (by otype) ha (by otype) hev

theorem EvalT_id1_app {b v : VExpr} (hb : Tm env Γ b) (hv : Tm env Γ v)
    (hev : Thm env Γ (EvalT b v)) :
    Thm env Γ (EvalT (appT (lamT (numT (encExpr nat)) (numT (encExpr (.bvar 0)))) b) v) := by
  have hinst : Thm env Γ (instT (numT (encExpr (.bvar 0))) b zero =ₒ b) := by
    have h0 := instT_bvar_eq (env := env) (Γ := Γ) hb Obj.zeroTy
    have hnum : Thm env Γ (numT (encExpr (.bvar 0)) =ₒ Obj.mul (lit 7) zero) := by
      have h := numT_bvar (env := env) (Γ := Γ) 0
      orw [h, numT_lit 0]
    have hlift0 : Thm env Γ (liftT zero b zero =ₒ b) := ExprPR.liftT_zero_n hb Obj.zeroTy
    orw [hnum, h0, hlift0]
  have hev' := EvalT.congr hb (by otype : Tm env Γ (instT (numT (encExpr (.bvar 0))) b zero)) hv hv
    (Thm.symm (by otype : Tm env Γ (instT (numT (encExpr (.bvar 0))) b zero)) hb hinst) (Thm.refl hv) hev
  exact EvalT_beta_bw (by otype) (by otype) hb hv hev'

theorem instT_litT {n a k : VExpr} (hn : Tm env Γ n) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (litT n) a k =ₒ litT n) := by
  have hall : Thm env Γ (∀ₒ m, instT (litT m) a.lift k.lift =ₒ litT m) := by
    oind
    · have h0 := litT_zero (env := env) (Γ := Γ)
      have h1 := instT_numT_closed (e := Incomplete.zero) trivial ha hk
      have hres : Thm env Γ (instT (litT zero) a k =ₒ litT zero) := by orw [h0, h1]
      exact hres.cast (by simp only [obj_simp])
    · refine Thm.introH (by otype) fun hih => ?_
      let Δ := (instT (litT (.bvar 0)) a.lift k.lift =ₒ litT (.bvar 0)) :: nat :: Γ
      have hih' : Thm env Δ (instT (litT (.bvar 1)) a.lift.lift k.lift.lift =ₒ litT (.bvar 1)) :=
        hih.cast (by simp only [VExpr.lift, obj_simp])
      have hm : Tm env Δ (.bvar 1) := by otype
      have ha' : Tm env Δ a.lift.lift := weakNat (weakNat ha)
      have hk' : Tm env Δ k.lift.lift := weakNat (weakNat hk)
      have hS : Thm env Δ (litT (S (.bvar 1)) =ₒ appT (numT succCode) (litT (.bvar 1))) :=
        (litT_succ (env := env) (Γ := Δ) hm).cast (by unfold appT succCode Incomplete.succ; rfl)
      have hsucc : Thm env Δ (instT (numT succCode) a.lift.lift k.lift.lift =ₒ numT succCode) :=
        instT_numT_closed (e := Incomplete.succ) trivial ha' hk'
      have happ := instT_app (by otype : Tm env Δ (numT succCode)) (by otype : Tm env Δ (litT (.bvar 1))) ha' hk'
      have hres : Thm env Δ (instT (litT (S (.bvar 1))) a.lift.lift k.lift.lift =ₒ litT (S (.bvar 1))) := by
        orw [hS]; unfold appT tagT; orw [happ, hsucc, hih']
      exact hres.cast (by simp only [VExpr.lift, obj_simp])
  exact (Thm.allE hall hn).cast (by simp only [obj_simp])

end ClosedCodeLemmas

/-! ### Generic `kr` extraction lemmas (`falseS`, `EqN`, `ex (EqN t zero)`, `imp`, `disj`) -/

section Extractor
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

/-- Simplifying `kr [] [] falseS`. -/
theorem kr_falseS_eq :
    kr [] [] falseS =
      .lam nat (.forallE predTy
        (all (imp (Ev (.app (.lam predTy truePred) (.bvar 1)) (.bvar 0))
          (Ev (.bvar 1) (appT (.bvar 2) (.bvar 0)))))) := by
  unfold falseS
  rw [kr_forallE]; dsimp only
  have hflP : flevel [] (.sort .zero) = 2 := rfl
  have hflB : flevel [1] (.bvar 0) = 1 := rfl
  rw [hflP]; simp only [Nat.reduceSub, hflB, Nat.reduceEqDiff, show ¬(2 ≤ 1) by decide, ite_false, ite_true]
  rw [kr_sort, rz_sort, kr_bvar]
  simp only [VLevel.eval, List.getD_cons_zero, Nat.reduceEqDiff, ite_true, ite_false,
    VExpr.lift, predTy_liftN, lam_liftN', truePred_liftN, bvar_liftN', Nat.reduceLT, Nat.reduceAdd]

theorem kr_falseS_ty : env.HasType Γ (kr [] [] falseS) predTy := by
  rw [kr_falseS_eq]
  refine .lam natTy (Obj.forallE_prop predTyTy (allTy (impTy ?_ ?_)))
  · exact EvTy (.app' (.lam predTyTy truePredTy) (.bvar (by olookup)) rfl) (.bvar .zero)
  · exact EvTy (.bvar (by olookup)) (by otype)

theorem kr_falseS_liftN {n k : Nat} : (kr [] [] falseS).liftN n k = kr [] [] falseS := by
  rw [kr_falseS_eq]
  simp only [lam_liftN', forallE_liftN', all_liftN, imp_liftN, Ev_liftN, app_liftN', appT_liftN,
    bvar_liftN', nat_liftN, predTy_liftN, truePred_liftN,
    show 0 < k + 1 + 1 + 1 by omega, show 1 < k + 1 + 1 + 1 by omega,
    show 2 < k + 1 + 1 + 1 by omega, ite_true]

/-- `Ev (kr [] [] falseS) e → falseS`. -/
theorem Ev_kr_falseS_elim {e : VExpr} (he : Tm env Γ e)
    (h : Thm env Γ (Ev (kr [] [] falseS) e)) : Thm env Γ falseS := by
  refine Ev.elim kr_falseS_ty he falseTy h ?_
  let Δ := conj (EvalT e.lift (.bvar 0)) (.app (kr [] [] falseS).lift (.bvar 0)) :: nat :: Γ
  have hp : Thm env Δ (conj (EvalT e.lift.lift (.bvar 1)) (.app (kr [] [] falseS) (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ) .zero).cast (by simp only [VExpr.lift, obj_simp, kr_falseS_liftN])
  have hvT : Tm env Δ (.bvar 1) := by otype
  have hkrv : Thm env Δ (.app (.lam nat (.forallE predTy
      (all (imp (Ev (.app (.lam predTy truePred) (.bvar 1)) (.bvar 0))
        (Ev (.bvar 1) (appT (.bvar 2) (.bvar 0))))))) (.bvar 1)) :=
    (Thm.conjE2 (EvalTTy (weakNat (weakNat he)) hvT) (.app' kr_falseS_ty hvT rfl) hp).cast (by rw [kr_falseS_eq])
  have hBodyTy : env.HasType (nat :: Δ)
      (.forallE predTy (all (imp (Ev (.app (.lam predTy truePred) (.bvar 1)) (.bvar 0))
        (Ev (.bvar 1) (appT (.bvar 2) (.bvar 0)))))) (.sort .zero) := by
    refine Obj.forallE_prop predTyTy (allTy (impTy ?_ ?_))
    · exact EvTy (.app' (.lam predTyTy truePredTy) (.bvar (by olookup)) rfl) (.bvar .zero)
    · exact EvTy (.bvar (by olookup)) (by otype)
  have hkrv1 : Thm env Δ (.forallE predTy (all (imp (Ev (.app (.lam predTy truePred) (.bvar 1)) (.bvar 0))
      (Ev (.bvar 1) (appT (.bvar 3) (.bvar 0)))))) :=
    ((Thm.app_lam_nat hBodyTy hvT).1 hkrv).cast (by simp only [obj_simp])
  have hkrv2 : Thm env Δ (all (imp (Ev (.app (.lam predTy truePred) (.lam nat falseS)) (.bvar 0))
      (Ev (.lam nat falseS) (appT (.bvar 2) (.bvar 0))))) :=
    (Thm.predAllE hkrv1 (.lam natTy falseTy)).cast (by simp only [obj_simp])
  have hkrv4 : Thm env Δ (imp (Ev (.app (.lam predTy truePred) (.lam nat falseS)) (numT zeroCode))
      (Ev (.lam nat falseS) (appT (.bvar 1) (numT zeroCode)))) :=
    (Thm.allE hkrv2 (by otype : Tm env Δ (numT zeroCode))).cast (by simp only [obj_simp])
  have harg : Thm env Δ (Ev (.app (.lam predTy truePred) (.lam nat falseS)) (numT zeroCode)) := by
    have hbeta : env.IsDefEq Δ (.app (.lam predTy truePred) (.lam nat falseS)) truePred predTy :=
      .beta truePredTy (.lam natTy falseTy)
    have ht := Ev_truePred_of_eval (env := env) (Γ := Δ) (by otype) (by otype) EvalT_zero
    exact let ⟨p, hp⟩ := ht; ⟨p, (Ev_defeq hbeta (by otype)).symm.defeq hp⟩
  have hevF := Thm.mp hkrv4 harg
  refine (Ev.elim (.lam natTy falseTy) (by otype) falseTy hevF ?_).cast (by simp only [obj_simp])
  let Δ2 := conj (EvalT (appT (.bvar 1) (numT zeroCode)).lift (.bvar 0))
      (.app (VExpr.lam nat falseS).lift (.bvar 0)) :: nat :: Δ
  have hp2 : Thm env Δ2 (conj (EvalT (appT (.bvar 3) (numT zeroCode)) (.bvar 1))
      (.app (.lam nat falseS) (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ2) .zero).cast (by simp only [VExpr.lift, obj_simp])
  have hF := Thm.conjE2 (EvalTTy (by otype) (by otype)) (.app' (.lam natTy falseTy) (by otype) rfl) hp2
  exact ((Thm.app_lam_nat falseTy (by otype : Tm env Δ2 (.bvar 1))).1 hF).cast (by simp only [obj_simp])

theorem rz_predTy_eq (γ : List Nat) (σ : List VExpr) :
    rz γ σ predTy =
      .lam relTy (.lam nat (.forallE nat
        (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (Ev (.app (.lam predTy truePred) (.app (.bvar 3) (.bvar 1)))
              (appT (.bvar 2) (.bvar 0))))))) := by
  unfold predTy relTy
  rw [rz_forallE]
  have hfn : flevel γ nat = 2 := rfl
  rw [hfn]; simp only [show ¬(2 ≤ 1) by decide, ite_false]
  have hkn : kr γ σ nat = nat := by unfold nat; rw [kr_const]; rfl
  have hrn : rz γ σ nat = rzNat := by unfold nat; rw [rz_const]; rfl
  have hkp : kr (1 :: γ) (truePred :: liftList 1 0 σ) (.sort .zero) = predTy := by rw [kr_sort]; rfl
  have hrp : rz (1 :: γ) (truePred :: liftList 1 0 σ) (.sort .zero) = .lam predTy truePred := by rw [rz_sort]
  rw [hkn, hrn, hkp, hrp]
  simp only [VExpr.lift, nat_liftN, rzNat_liftN, lam_liftN', predTy_liftN, truePred_liftN]
  rfl

theorem rz_predTy_liftN {γ : List Nat} {σ : List VExpr} {n k : Nat} :
    (rz γ σ predTy).liftN n k = rz γ σ predTy := by
  rw [rz_predTy_eq]
  have h1 : 1 < k + 1 + 1 + 1 + 1 := by omega
  have h2 : 2 < k + 1 + 1 + 1 + 1 := by omega
  have h3 : 3 < k + 1 + 1 + 1 + 1 := by omega
  simp only [obj_simp, Nat.zero_lt_succ, ite_true, h1, h2, h3]

theorem rz_predTy_inst {γ : List Nat} {σ : List VExpr} {x : VExpr} {k : Nat} :
    (rz γ σ predTy).inst x k = rz γ σ predTy := by
  rw [rz_predTy_eq]
  have h1 : 1 < k + 1 + 1 + 1 + 1 := by omega
  have h2 : 2 < k + 1 + 1 + 1 + 1 := by omega
  have h3 : 3 < k + 1 + 1 + 1 + 1 := by omega
  simp only [obj_simp, Nat.zero_lt_succ, ite_true, h1, h2, h3]

theorem rz_predTyTy {γ : List Nat} {σ : List VExpr} :
    env.HasType Γ (rz γ σ predTy) (.forallE relTy predTy) := by
  rw [rz_predTy_eq]
  refine .lam relTyTy (.lam natTy (Obj.forallE_prop natTy (allTy (impTy ?_ ?_))))
  · exact EvTy (rzNatAppTy (.bvar (.succ .zero))) (.bvar .zero)
  · exact EvTy (.app' (.lam predTyTy truePredTy)
      (.app' (.bvar (by olookup : Lookup _ 3 relTy)) (.bvar (.succ .zero)) rfl) rfl) (by otype)

private theorem kr_predTy_eq (γ : List Nat) (σ : List VExpr) : kr γ σ predTy = relTy := by
  unfold predTy relTy; rw [kr_forallE]; dsimp only
  have hfn : flevel γ nat = 2 := rfl
  have hfp : flevel (1 :: γ) (.sort .zero) = 2 := rfl
  rw [hfn]; simp only [Nat.reduceSub, hfp, Nat.reduceEqDiff, show ¬(2 ≤ 1) by decide, ite_false]
  have h1 : kr γ σ nat = nat := by unfold nat; rw [kr_const]; rfl
  have h2 : kr (1 :: γ) (truePred :: liftList 1 0 σ) (.sort .zero) = predTy := by rw [kr_sort]; rfl
  rw [h1, h2]

private theorem kr_EqN_body {γ : List Nat} {σ : List VExpr} {a b : VExpr}
    (ha : PureNat γ a) (hb : PureNat γ b) :
    kr (1 :: γ) (truePred :: liftList 1 0 σ)
      (.forallE (.app (.bvar 0) a.lift) (VExpr.app (.bvar 0) b.lift).lift) =
      .lam nat (all (imp (Ev (.app (.bvar 2) a.lift.lift.lift) (.bvar 0))
        (Ev (.app (.bvar 2) ((b.lift.lift.inst trueI 0).lift.lift)) (appT (.bvar 1) (.bvar 0))))) := by
  have hal : PureNat (1 :: γ) a.lift := ha.liftN (γ₁ := []) (γm := [1])
  have hbl : PureNat (1 :: γ) b.lift := hb.liftN (γ₁ := []) (γm := [1])
  have hfal : flevel (1 :: γ) a.lift = 1 := hal.flevel_and_kr.1
  have hkal : ∀ σ', kr (1 :: γ) σ' a.lift = a.lift := hal.flevel_and_kr.2
  have hbl2 : PureNat (0 :: 1 :: γ) b.lift.lift := hbl.liftN (γ₁ := []) (γm := [0])
  have hfbl2 : flevel (0 :: 1 :: γ) b.lift.lift = 1 := hbl2.flevel_and_kr.1
  have hkbl2 : ∀ σ', kr (0 :: 1 :: γ) σ' b.lift.lift = b.lift.lift := hbl2.flevel_and_kr.2
  rw [kr_forallE]; dsimp only
  have hfl1 : flevel (1 :: γ) (.app (.bvar 0) a.lift) = 1 := rfl
  have hfl2 : flevel (0 :: 1 :: γ) (VExpr.app (.bvar 0) b.lift).lift = 1 := rfl
  rw [hfl1]; simp only [Nat.sub_self, hfl2, Nat.reduceEqDiff, ite_false, ite_true, Nat.le_refl]
  have hka' : kr (1 :: γ) (truePred :: liftList 1 0 σ) (.app (.bvar 0) a.lift) = .app (.bvar 0) a.lift := by
    rw [kr_app]; simp only [flevel, List.getD_cons_zero, hfal, Nat.reduceEqDiff, ite_false]
    rw [kr_bvar, hkal]; rfl
  have hkb' : kr (0 :: 1 :: γ) (truePred :: liftList 1 0 (truePred :: liftList 1 0 σ)) (VExpr.app (.bvar 0) b.lift).lift =
      .app (.bvar 1) b.lift.lift := by
    have hblift : (VExpr.app (.bvar 0) b.lift).lift = .app (.bvar 1) b.lift.lift := rfl
    rw [hblift, kr_app]; simp only [flevel, List.getD_cons_succ, List.getD_cons_zero, hfbl2, Nat.reduceEqDiff, ite_false]
    rw [kr_bvar, hkbl2]; rfl
  rw [hka', hkb']
  simp only [VExpr.lift, app_liftN', app_inst', bvar_liftN', bvar_inst',
    Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_false]

private theorem kr_EqN_lift (a b : VExpr) :
    ((VExpr.lam nat (all (imp (Ev (.app (.bvar 2) a.lift.lift.lift) (.bvar 0))
        (Ev (.app (.bvar 2) ((b.lift.lift.inst trueI 0).lift.lift)) (appT (.bvar 1) (.bvar 0)))))).liftN 1 1).liftN 1 0 =
      .lam nat (all (imp (Ev (.app (.bvar 3) (a.liftN 5 0)) (.bvar 0))
        (Ev (.app (.bvar 3) (b.liftN 5 0)) (appT (.bvar 1) (.bvar 0))))) := by
  simp only [VExpr.lift, lam_liftN', all_liftN, imp_liftN, Ev_liftN, app_liftN', appT_liftN,
    bvar_liftN', nat_liftN]
  simp only [Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false]
  have ha5' : ((((a.liftN 1 0).liftN 1 0).liftN 1 0).liftN 1 3).liftN 1 2 = a.liftN 5 0 := by
    rw [VExpr.liftN_liftN, VExpr.liftN_liftN]
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 3) (by omega : 3 ≤ 0 + 3)]
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 2) (by omega : 2 ≤ 0 + 4)]
  have hb5' : ((((((b.liftN 1 0).liftN 1 0).inst trueI 0).liftN 1 0).liftN 1 0).liftN 1 3).liftN 1 2 = b.liftN 5 0 := by
    rw [VExpr.inst_lift, VExpr.liftN_liftN, VExpr.liftN_liftN]
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 3) (by omega : 3 ≤ 0 + 3)]
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 2) (by omega : 2 ≤ 0 + 4)]
  rw [ha5', hb5']

/-- Helper: `kr` on `EqN a b` when `a, b` are `PureNat`. -/
theorem kr_EqN_eq {γ : List Nat} {σ : List VExpr} {a b : VExpr}
    (ha : PureNat γ a) (hb : PureNat γ b) :
    kr γ σ (EqN a b) =
      .lam nat (.forallE relTy
        (all (imp (Ev (.app (rz γ σ predTy) (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp (Ev (.app (.bvar 3) (a.liftN 5 0)) (.bvar 0))
                (Ev (.app (.bvar 3) (b.liftN 5 0)) (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0)))))) := by
  have hfp : flevel γ predTy = 2 := rfl
  have hrz3 : (rz γ σ predTy).lift.lift.lift = rz γ σ predTy := by
    simp only [VExpr.lift, rz_predTy_liftN]
  have hrel : relTy.lift = relTy := rfl
  have hEqDef : EqN a b = .forallE predTy (.forallE (.app (.bvar 0) a.lift) (VExpr.app (.bvar 0) b.lift).lift) := rfl
  rw [hEqDef]
  rw [kr_forallE]; dsimp only
  have hflB : flevel (1 :: γ) (.forallE (.app (.bvar 0) a.lift) (VExpr.app (.bvar 0) b.lift).lift) = 1 := rfl
  rw [hfp]; simp only [Nat.reduceSub, hflB, Nat.reduceEqDiff, show ¬(2 ≤ 1) by decide, ite_false, ite_true]
  rw [kr_predTy_eq, hrel, hrz3, kr_EqN_body ha hb, kr_EqN_lift]

private theorem weakN_nat {n : Nat} {Δ : List VExpr} {a : VExpr}
    (ha : Tm env Γ a) (W : Ctx.LiftN n 0 Γ Δ) : Tm env Δ (a.liftN n 0) := by
  have h := ha.weakN W
  rwa [nat_liftN] at h

theorem kr_EqN_ty {γ : List Nat} {σ : List VExpr} {a b : VExpr}
    (ha : PureNat γ a) (hb : PureNat γ b) (haT : Tm env Γ a) (hbT : Tm env Γ b) :
    env.HasType Γ (kr γ σ (EqN a b)) predTy := by
  rw [kr_EqN_eq ha hb]
  refine .lam natTy (Obj.forallE_prop relTyTy (allTy (impTy ?_ ?_)))
  · exact EvTy (.app' rz_predTyTy (.bvar (by olookup : Lookup _ 1 relTy)) rfl) (.bvar .zero)
  · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
    · exact EvTy (.app' (.bvar (by olookup : Lookup _ 3 relTy)) (weakN_nat haT (.zero [_, _, _, _, _] rfl)) rfl) (.bvar .zero)
    · exact EvTy (.app' (.bvar (by olookup : Lookup _ 3 relTy)) (weakN_nat hbT (.zero [_, _, _, _, _] rfl)) rfl) (by otype)

/-- `Ev (kr (EqN a b)) e → a =ₒ b` for `PureNat` terms `a, b`. -/
theorem Ev_kr_EqN_elim {γ : List Nat} {σ : List VExpr} {a b e : VExpr}
    (ha : PureNat γ a) (hb : PureNat γ b)
    (haT : Tm env Γ a) (hbT : Tm env Γ b) (heT : Tm env Γ e)
    (h : Thm env Γ (Ev (kr γ σ (EqN a b)) e)) : Thm env Γ (a =ₒ b) := by
  refine Ev.elim (kr_EqN_ty ha hb haT hbT) heT (EqNTy haT hbT) h ?_
  let Δ := conj (EvalT e.lift (.bvar 0)) (.app (kr γ σ (EqN a b)).lift (.bvar 0)) :: nat :: Γ
  have hPkr : env.HasType Δ (kr γ σ (EqN a b)).lift.lift predTy := weakTy (weakTy (kr_EqN_ty ha hb haT hbT))
  have hvT : Tm env Δ (.bvar 1) := by otype
  have ha' : Tm env Δ a.lift.lift := weakNat (weakNat haT)
  have hb' : Tm env Δ b.lift.lift := weakNat (weakNat hbT)
  have hp : Thm env Δ (conj (EvalT e.lift.lift (.bvar 1)) (.app (kr γ σ (EqN a b)).lift.lift (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ) .zero).cast (by simp only [VExpr.lift, obj_simp])
  have hkrv := Thm.conjE2 (EvalTTy (weakNat (weakNat heT)) hvT) (.app' hPkr hvT rfl) hp
  refine (?_ : Thm env Δ (EqN a.lift.lift b.lift.lift)).cast (by simp only [VExpr.lift, obj_simp])
  unfold EqN
  refine Thm.predAllI ?_
  refine Thm.introH (predAppTy ha') fun hPa => ?_
  let Δ2 := (.app (.bvar 0) a.lift.lift.lift) :: predTy :: Δ
  have hkrv2 : Thm env Δ2 (.app (kr γ σ (EqN a b)).lift.lift.lift.lift (.bvar 3)) :=
    hkrv.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
  have hPa2 : Thm env Δ2 (.app (.bvar 1) a.lift.lift.lift.lift) :=
    hPa.cast (by simp only [VExpr.lift, obj_simp])
  have hb2 : Tm env Δ2 b.lift.lift.lift.lift := weakNat (weakNat hb')
  have hv2 : Tm env Δ2 (.bvar 3) := by otype
  have hP2 : env.HasType Δ2 (.bvar 1) predTy := .bvar (by olookup)
  let M : VExpr := .lam nat (.lam nat (.app (.bvar 3) (.bvar 1)))
  have hMT : env.HasType Δ2 M relTy :=
    .lam natTy (.lam natTy (.app' (weakTy (weakTy hP2)) (.bvar (.succ .zero)) rfl))
  have ha9_eq : (((((a.liftN 5 0).liftN 1 5).liftN 1 5).liftN 1 5).liftN 1 5) = a.liftN 9 0 := by
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 5) (by omega : 5 ≤ 0 + 5)]
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 5) (by omega : 5 ≤ 0 + 6)]
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 5) (by omega : 5 ≤ 0 + 7)]
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 5) (by omega : 5 ≤ 0 + 8)]
  have hb9_eq : (((((b.liftN 5 0).liftN 1 5).liftN 1 5).liftN 1 5).liftN 1 5) = b.liftN 9 0 := by
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 5) (by omega : 5 ≤ 0 + 5)]
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 5) (by omega : 5 ≤ 0 + 6)]
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 5) (by omega : 5 ≤ 0 + 7)]
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 5) (by omega : 5 ≤ 0 + 8)]
  have hkrv2' : Thm env Δ2 (.app
      (.lam nat (.forallE relTy
        (all (imp (Ev (.app (rz γ σ predTy) (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp (Ev (.app (.bvar 3) (a.liftN 9 0)) (.bvar 0))
                (Ev (.app (.bvar 3) (b.liftN 9 0)) (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0))))))) (.bvar 3)) :=
    hkrv2.cast (by
      rw [kr_EqN_eq ha hb]
      simp only [VExpr.lift, lam_liftN', forallE_liftN', all_liftN, imp_liftN, Ev_liftN,
        app_liftN', appT_liftN, bvar_liftN', relTy_liftN, nat_liftN, rz_predTy_liftN]
      simp only [Nat.reduceLT, Nat.reduceAdd, ite_true, ha9_eq, hb9_eq])
  have hBodyEqT : env.HasType (nat :: Δ2)
      (.forallE relTy
        (all (imp (Ev (.app (rz γ σ predTy) (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp (Ev (.app (.bvar 3) (a.liftN 9 0)) (.bvar 0))
                (Ev (.app (.bvar 3) (b.liftN 9 0)) (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0)))))) (.sort .zero) := by
    refine Obj.forallE_prop relTyTy (allTy (impTy ?_ ?_))
    · exact EvTy (.app' rz_predTyTy (.bvar (by olookup : Lookup _ 1 relTy)) rfl) (.bvar .zero)
    · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
      · exact EvTy (.app' (.bvar (by olookup : Lookup _ 3 relTy)) (weakN_nat haT (.zero [_, _, _, _, _, _, _, _, _] rfl)) rfl) (.bvar .zero)
      · exact EvTy (.app' (.bvar (by olookup : Lookup _ 3 relTy)) (weakN_nat hbT (.zero [_, _, _, _, _, _, _, _, _] rfl)) rfl) (by otype)
  have ha8_eq : (a.liftN 9 0).inst (.bvar 3) 4 = a.liftN 8 0 := liftN_instN_drop a (.bvar 3) (by decide)
  have hb8_eq : (b.liftN 9 0).inst (.bvar 3) 4 = b.liftN 8 0 := liftN_instN_drop b (.bvar 3) (by decide)
  have h1 : Thm env Δ2 (.forallE relTy
      (all (imp (Ev (.app (rz γ σ predTy) (.bvar 1)) (.bvar 0))
        (Ev (.lam nat (all (imp (Ev (.app (.bvar 3) (a.liftN 8 0)) (.bvar 0))
              (Ev (.app (.bvar 3) (b.liftN 8 0)) (appT (.bvar 1) (.bvar 0))))))
            (appT (.bvar 5) (.bvar 0)))))) :=
    ((Thm.app_lam_nat hBodyEqT hv2).1 hkrv2').cast (by
      simp only [forallE_inst', all_inst, imp_inst, Ev_inst, app_inst', lam_inst', appT_inst,
        bvar_inst', relTy_inst, nat_inst, rz_predTy_inst]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceAdd, ite_true, ite_false, ha8_eq, hb8_eq, bvar_liftN'])
  have ha7_eq : (a.liftN 8 0).inst M 3 = a.liftN 7 0 := liftN_instN_drop a M (by decide)
  have hb7_eq : (b.liftN 8 0).inst M 3 = b.liftN 7 0 := liftN_instN_drop b M (by decide)
  have h2 : Thm env Δ2 (all (imp (Ev (.app (rz γ σ predTy) (M.liftN 1 0)) (.bvar 0))
      (Ev (.lam nat (all (imp (Ev (.app (M.liftN 3 0) (a.liftN 7 0)) (.bvar 0))
            (Ev (.app (M.liftN 3 0) (b.liftN 7 0)) (appT (.bvar 1) (.bvar 0))))))
          (appT (.bvar 4) (.bvar 0))))) :=
    (Thm.relAllE h1 hMT).cast (by
      simp only [all_inst, imp_inst, Ev_inst, app_inst', lam_inst', appT_inst, bvar_inst',
        nat_inst, rz_predTy_inst]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd,
        ite_true, ite_false, ha7_eq, hb7_eq])
  have ha6_eq : (a.liftN 7 0).inst const0 2 = a.liftN 6 0 := liftN_instN_drop a const0 (by decide)
  have hb6_eq : (b.liftN 7 0).inst const0 2 = b.liftN 6 0 := liftN_instN_drop b const0 (by decide)
  have hM_i : (M.liftN 3 0).inst const0 2 = M.liftN 2 0 := liftN_instN_drop M const0 (by decide)
  have h4 : Thm env Δ2 (imp (Ev (.app (rz γ σ predTy) M) const0)
      (Ev (.lam nat (all (imp (Ev (.app (M.liftN 2 0) (a.liftN 6 0)) (.bvar 0))
            (Ev (.app (M.liftN 2 0) (b.liftN 6 0)) (appT (.bvar 1) (.bvar 0))))))
          (appT (.bvar 3) const0))) :=
    (Thm.allE h2 const0Ty).cast (by
      simp only [imp_inst, Ev_inst, app_inst', lam_inst', all_inst, appT_inst, bvar_inst',
        nat_inst, rz_predTy_inst, inst_lift]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
        Nat.reduceAdd, ite_true, ite_false, ha6_eq, hb6_eq, hM_i, liftN_zero])
  have hcM : Thm env Δ2 (Ev (.app (rz γ σ predTy) M) const0) := by
    refine Ev.intro (.app' rz_predTyTy hMT rfl) const0Ty const0Ty (EvalT_lam (by otype) (by otype)) ?_
    rw [rz_predTy_eq]
    have hRBody2 : env.HasType (nat :: relTy :: Δ2)
        (.forallE nat
          (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
            (Ev (.app (.lam predTy truePred) (.app (.bvar 3) (.bvar 1)))
                (appT (.bvar 2) (.bvar 0)))))) (.sort .zero) := by
      refine Obj.forallE_prop natTy (allTy (impTy ?_ ?_))
      · exact EvTy (rzNatAppTy (.bvar (.succ .zero))) (.bvar .zero)
      · exact EvTy (.app' (.lam predTyTy truePredTy)
          (.app' (.bvar (by olookup : Lookup _ 3 relTy)) (.bvar (.succ .zero)) rfl) rfl) (by otype)
    have hRBody1 : env.HasType (relTy :: Δ2)
        (.lam nat (.forallE nat
          (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
            (Ev (.app (.lam predTy truePred) (.app (.bvar 3) (.bvar 1)))
                (appT (.bvar 2) (.bvar 0))))))) predTy := .lam natTy hRBody2
    have hbeta1 : env.IsDefEq Δ2
        (.app (.lam relTy (.lam nat (.forallE nat
          (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
            (Ev (.app (.lam predTy truePred) (.app (.bvar 3) (.bvar 1)))
                (appT (.bvar 2) (.bvar 0)))))))) M)
        ((VExpr.lam nat (.forallE nat
          (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
            (Ev (.app (.lam predTy truePred) (.app (.bvar 3) (.bvar 1)))
                (appT (.bvar 2) (.bvar 0))))))).inst M) predTy := .beta hRBody1 hMT
    have hbeta2 : env.IsDefEq Δ2
        (.app ((VExpr.lam nat (.forallE nat
          (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
            (Ev (.app (.lam predTy truePred) (.app (.bvar 3) (.bvar 1)))
                (appT (.bvar 2) (.bvar 0))))))).inst M) const0)
        (((VExpr.forallE nat
          (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
            (Ev (.app (.lam predTy truePred) (.app (.bvar 3) (.bvar 1)))
                (appT (.bvar 2) (.bvar 0)))))).inst M 1).inst const0 0) (.sort .zero) :=
      .beta (hRBody2.instN (.succ .zero) hMT) const0Ty
    have h12 := (IsDefEq.appDF hbeta1 const0Ty).trans hbeta2
    have h12_eq : (((VExpr.forallE nat
        (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (Ev (.app (.lam predTy truePred) (.app (.bvar 3) (.bvar 1)))
              (appT (.bvar 2) (.bvar 0)))))).inst M 1).inst const0 0) =
        all (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (Ev (.app (.lam predTy truePred) (.app (M.liftN 2 0) (.bvar 1))) (appT const0 (.bvar 0))))) := by
      unfold all
      simp only [forallE_inst', imp_inst, Ev_inst, app_inst', lam_inst', appT_inst, bvar_inst',
        nat_inst, predTy_inst, truePred_inst, rzNat_inst]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false, hM_i]
      simp only [bvar_inst', const0_liftN, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false]
    rw [h12_eq] at h12
    refine let ⟨p, hp⟩ := (?_ : Thm env Δ2 _); ⟨p, h12.symm.defeq hp⟩
    refine Thm.allI (Thm.allI (Thm.introH (EvTy (rzNatAppTy (.bvar (.succ .zero))) (.bvar .zero)) fun _ => ?_))
    let Δ3 := Ev (.app rzNat (.bvar 1)) (.bvar 0) :: nat :: nat :: Δ2
    have hM3 : env.HasType Δ3 (M.liftN 3 0) relTy := hMT.weakN (.zero [_, _, _] rfl)
    have hbetaP : env.IsDefEq Δ3 (.app (.lam predTy truePred) (.app (M.liftN 3 0) (.bvar 2))) truePred predTy :=
      .beta truePredTy (.app' hM3 (.bvar (.succ (.succ .zero))) rfl)
    have ht := Ev_truePred_of_eval (env := env) (Γ := Δ3)
      (appTTy const0Ty (by otype : Tm env Δ3 (.bvar 1))) (by otype : Tm env Δ3 (numT zeroCode))
      (EvalT_const0_app (by otype : Tm env Δ3 (.bvar 1)))
    have hres : Thm env Δ3 (Ev (.app (.lam predTy truePred) (.app (M.liftN 3 0) (.bvar 2))) (appT const0 (.bvar 1))) :=
      let ⟨p, hp⟩ := ht; ⟨p, (Ev_defeq hbetaP (appTTy const0Ty (by otype : Tm env Δ3 (.bvar 1)))).symm.defeq hp⟩
    exact hres.cast (by
      simp only [VExpr.lift, Ev_liftN, app_liftN', lam_liftN', appT_liftN, bvar_liftN',
        predTy_liftN, truePred_liftN, const0_liftN, Nat.reduceLT, Nat.reduceAdd, ite_false]
      rw [liftN_add_k])
  have h5 := Thm.mp h4 hcM
  have hPred2Ty : env.HasType Δ2
      (.lam nat (all (imp (Ev (.app (M.liftN 2 0) (a.liftN 6 0)) (.bvar 0))
        (Ev (.app (M.liftN 2 0) (b.liftN 6 0)) (appT (.bvar 1) (.bvar 0)))))) predTy := by
    refine .lam natTy (allTy (impTy ?_ ?_))
    · exact EvTy (.app' (hMT.weakN (.zero [_, _] rfl)) (weakN_nat haT (.zero [_, _, _, _, _, _] rfl)) rfl) (.bvar .zero)
    · exact EvTy (.app' (hMT.weakN (.zero [_, _] rfl)) (weakN_nat hbT (.zero [_, _, _, _, _, _] rfl)) rfl) (by otype)
  refine (Ev.elim hPred2Ty (appTTy hv2 const0Ty) (.app' hP2 hb2 rfl) h5 ?_).cast (by simp only [VExpr.lift, obj_simp])
  let Δ4 := conj (EvalT (appT (.bvar 3) const0).lift (.bvar 0))
      (.app (VExpr.lam nat (all (imp (Ev (.app (M.liftN 2 0) (a.liftN 6 0)) (.bvar 0))
        (Ev (.app (M.liftN 2 0) (b.liftN 6 0)) (appT (.bvar 1) (.bvar 0)))))).lift (.bvar 0)) :: nat :: Δ2
  have hM4_eq : ((M.liftN 2 0).liftN 1 2).liftN 1 2 = M.liftN 4 0 := by
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 2) (by omega : 2 ≤ 0 + 2)]
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 2) (by omega : 2 ≤ 0 + 3)]
  have ha8_4 : ((a.liftN 6 0).liftN 1 2).liftN 1 2 = a.liftN 8 0 := by
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 2) (by omega : 2 ≤ 0 + 6)]
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 2) (by omega : 2 ≤ 0 + 7)]
  have hb8_4 : ((b.liftN 6 0).liftN 1 2).liftN 1 2 = b.liftN 8 0 := by
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 2) (by omega : 2 ≤ 0 + 6)]
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 2) (by omega : 2 ≤ 0 + 7)]
  have hp4 : Thm env Δ4 (conj (EvalT (appT (.bvar 5) const0) (.bvar 1))
      (.app (.lam nat (all (imp (Ev (.app (M.liftN 4 0) (a.liftN 8 0)) (.bvar 0))
        (Ev (.app (M.liftN 4 0) (b.liftN 8 0)) (appT (.bvar 1) (.bvar 0)))))) (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ4) .zero).cast (by
      simp only [VExpr.lift, conj_liftN, EvalT_liftN, app_liftN', lam_liftN', all_liftN,
        imp_liftN, Ev_liftN, appT_liftN, bvar_liftN', nat_liftN, const0_liftN]
      simp only [Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false, hM4_eq, ha8_4, hb8_4])
  have hv4 : Tm env Δ4 (.bvar 1) := by otype
  have ha4 : Tm env Δ4 (a.liftN 6 0) := weakN_nat haT (.zero [_, _, _, _, _, _] rfl)
  have hb4 : Tm env Δ4 (b.liftN 6 0) := weakN_nat hbT (.zero [_, _, _, _, _, _] rfl)
  have hP4 : env.HasType Δ4 (.bvar 3) predTy := .bvar (by olookup)
  have h4BodyTy : env.HasType (nat :: Δ4)
      (all (imp (Ev (.app (M.liftN 4 0) (a.liftN 8 0)) (.bvar 0))
        (Ev (.app (M.liftN 4 0) (b.liftN 8 0)) (appT (.bvar 1) (.bvar 0))))) (.sort .zero) := by
    refine allTy (impTy ?_ ?_)
    · exact EvTy (.app' (hMT.weakN (.zero [_, _, _, _] rfl)) (weakN_nat haT (.zero [_, _, _, _, _, _, _, _] rfl)) rfl) (.bvar .zero)
    · exact EvTy (.app' (hMT.weakN (.zero [_, _, _, _] rfl)) (weakN_nat hbT (.zero [_, _, _, _, _, _, _, _] rfl)) rfl) (by otype)
  have h4b := Thm.conjE2 (EvalTTy (appTTy (by otype : Tm env Δ4 (.bvar 5)) const0Ty) hv4)
      (.app' (.lam natTy h4BodyTy) hv4 rfl) hp4
  have hM4i1 : (M.liftN 4 0).inst (.bvar 1) 1 = M.liftN 3 0 := liftN_instN_drop M (.bvar 1) (by decide)
  have ha8i1 : (a.liftN 8 0).inst (.bvar 1) 1 = a.liftN 7 0 := liftN_instN_drop a (.bvar 1) (by decide)
  have hb8i1 : (b.liftN 8 0).inst (.bvar 1) 1 = b.liftN 7 0 := liftN_instN_drop b (.bvar 1) (by decide)
  have h4c : Thm env Δ4 (all (imp (Ev (.app (M.liftN 3 0) (a.liftN 7 0)) (.bvar 0))
      (Ev (.app (M.liftN 3 0) (b.liftN 7 0)) (appT (.bvar 2) (.bvar 0))))) :=
    ((Thm.app_lam_nat h4BodyTy hv4).1 h4b).cast (by
      simp only [all_inst, imp_inst, Ev_inst, app_inst', appT_inst, bvar_inst', bvar_liftN']
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceAdd, ite_true, ite_false, hM4i1, ha8i1, hb8i1])
  have hM3i0 : (M.liftN 3 0).inst (numT zeroCode) 0 = M.liftN 2 0 := liftN_instN_drop M (numT zeroCode) (by decide)
  have ha7i0 : (a.liftN 7 0).inst (numT zeroCode) 0 = a.liftN 6 0 := liftN_instN_drop a (numT zeroCode) (by decide)
  have hb7i0 : (b.liftN 7 0).inst (numT zeroCode) 0 = b.liftN 6 0 := liftN_instN_drop b (numT zeroCode) (by decide)
  have h4e : Thm env Δ4 (imp (Ev (.app (M.liftN 2 0) (a.liftN 6 0)) (numT zeroCode))
      (Ev (.app (M.liftN 2 0) (b.liftN 6 0)) (appT (.bvar 1) (numT zeroCode)))) :=
    (Thm.allE h4c (by otype : Tm env Δ4 (numT zeroCode))).cast (by
      simp only [imp_inst, Ev_inst, app_inst', appT_inst, bvar_inst', Nat.reduceLT,
        Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, hM3i0, ha7i0, hb7i0, liftN_zero])
  have hPa4 : Thm env Δ4 (.app (.bvar 3) (a.liftN 6 0)) :=
    hPa2.weak.weak.cast (by
      simp only [VExpr.lift, app_liftN', bvar_liftN', Nat.reduceLT, Nat.reduceAdd, ite_false]
      simp only [liftN_add_k])
  have hM2_eq : M.liftN 2 0 = .lam nat (.lam nat (.app (.bvar 5) (.bvar 1))) := by
    dsimp only [M]; simp only [lam_liftN', app_liftN', bvar_liftN', nat_liftN, Nat.reduceLT,
      Nat.reduceAdd, ite_true, ite_false]
  have hM4a : env.IsDefEq Δ4 (.app (M.liftN 2 0) (a.liftN 6 0))
      (.lam nat (.app (.bvar 4) (a.liftN 7 0))) predTy := by
    rw [hM2_eq]
    have hbt : env.IsDefEq Δ4 (.app (.lam nat (.lam nat (.app (.bvar 5) (.bvar 1)))) (a.liftN 6 0))
        ((VExpr.lam nat (.app (.bvar 5) (.bvar 1))).inst (a.liftN 6 0)) predTy :=
      .beta (.lam natTy (.app' (weakTy (weakTy hP4)) (.bvar (.succ .zero)) rfl)) ha4
    have heq : (VExpr.lam nat (.app (.bvar 5) (.bvar 1))).inst (a.liftN 6 0) =
        .lam nat (.app (.bvar 4) (a.liftN 7 0)) := by
      simp only [lam_inst', app_inst', bvar_inst', nat_inst, Nat.reduceAdd, Nat.reduceLT,
        Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false]
      rw [liftN_add_k]
    exact heq ▸ hbt
  have hM4b : env.IsDefEq Δ4 (.app (M.liftN 2 0) (b.liftN 6 0))
      (.lam nat (.app (.bvar 4) (b.liftN 7 0))) predTy := by
    rw [hM2_eq]
    have hbt : env.IsDefEq Δ4 (.app (.lam nat (.lam nat (.app (.bvar 5) (.bvar 1)))) (b.liftN 6 0))
        ((VExpr.lam nat (.app (.bvar 5) (.bvar 1))).inst (b.liftN 6 0)) predTy :=
      .beta (.lam natTy (.app' (weakTy (weakTy hP4)) (.bvar (.succ .zero)) rfl)) hb4
    have heq : (VExpr.lam nat (.app (.bvar 5) (.bvar 1))).inst (b.liftN 6 0) =
        .lam nat (.app (.bvar 4) (b.liftN 7 0)) := by
      simp only [lam_inst', app_inst', bvar_inst', nat_inst, Nat.reduceAdd, Nat.reduceLT,
        Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false]
      rw [liftN_add_k]
    exact heq ▸ hbt
  have hargA : Thm env Δ4 (Ev (.app (M.liftN 2 0) (a.liftN 6 0)) (numT zeroCode)) := by
    have ha4_7 : Tm env (nat :: Δ4) (a.liftN 7 0) := weakN_nat haT (.zero [_, _, _, _, _, _, _] rfl)
    have hP4_1 : env.HasType (nat :: Δ4) (.bvar 4) predTy := .bvar (by olookup)
    have h1 : Thm env Δ4 (Ev (.lam nat (.app (.bvar 4) (a.liftN 7 0))) (numT zeroCode)) := by
      refine Ev.intro (.lam natTy (.app' hP4_1 ha4_7 rfl))
        (by otype) (by otype) EvalT_zero ?_
      exact (Thm.app_lam_nat (.app' hP4_1 ha4_7 rfl)
        (by otype : Tm env Δ4 (numT zeroCode))).2 (hPa4.cast (by
          simp only [app_inst', bvar_inst', Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_false, ha7i0]))
    exact let ⟨p, hp⟩ := h1; ⟨p, (Ev_defeq hM4a (by otype)).symm.defeq hp⟩
  have hresB1 := Thm.mp h4e hargA
  have hresB2 : Thm env Δ4 (Ev (.lam nat (.app (.bvar 4) (b.liftN 7 0)))
      (appT (.bvar 1) (numT zeroCode))) :=
    let ⟨p, hp⟩ := hresB1; ⟨p, (Ev_defeq hM4b (by otype)).defeq hp⟩
  have hb4_7 : Tm env (nat :: Δ4) (b.liftN 7 0) := weakN_nat hbT (.zero [_, _, _, _, _, _, _] rfl)
  have hP4_1 : env.HasType (nat :: Δ4) (.bvar 4) predTy := .bvar (by olookup)
  refine (Ev.elim (.lam natTy (.app' hP4_1 hb4_7 rfl))
      (by otype) (.app' hP4 hb4 rfl) hresB2 ?_).cast (by
        simp only [VExpr.lift, app_liftN', bvar_liftN', Nat.reduceLT, Nat.reduceAdd, ite_false]
        simp only [liftN_add_k])
  let Δ5 := conj (EvalT (appT (.bvar 1) (numT zeroCode)).lift (.bvar 0))
      (.app (VExpr.lam nat (.app (.bvar 4) (b.liftN 7 0))).lift (.bvar 0)) :: nat :: Δ4
  have hb9_5 : ((b.liftN 7 0).liftN 1 1).liftN 1 1 = b.liftN 9 0 := by
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 1) (by omega : 1 ≤ 0 + 7)]
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 1) (by omega : 1 ≤ 0 + 8)]
  have hp5 : Thm env Δ5 (conj (EvalT (appT (.bvar 3) (numT zeroCode)) (.bvar 1))
      (.app (.lam nat (.app (.bvar 6) (b.liftN 9 0))) (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ5) .zero).cast (by
      simp only [VExpr.lift, conj_liftN, EvalT_liftN, app_liftN', lam_liftN', appT_liftN,
        bvar_liftN', nat_liftN, numT_liftN]
      simp only [Nat.reduceLT, Nat.reduceAdd, ite_false, hb9_5])
  have hP5 : env.HasType Δ5 (.bvar 5) predTy := .bvar (by olookup)
  have hP5_1 : env.HasType (nat :: Δ5) (.bvar 6) predTy := .bvar (by olookup)
  have hb5_9 : Tm env (nat :: Δ5) (b.liftN 9 0) := weakN_nat hbT (.zero [_, _, _, _, _, _, _, _, _] rfl)
  have hB5 := Thm.conjE2 (EvalTTy (by otype) (by otype))
    (.app' (.lam natTy (.app' hP5_1 hb5_9 rfl)) (by otype) rfl) hp5
  have hb9i0 : (b.liftN 9 0).inst (.bvar 1) 0 = b.liftN 8 0 := by
    have : b.liftN 9 0 = (b.liftN 8 0).liftN 1 0 := (VExpr.liftN_liftN b 8 1).symm
    rw [this, VExpr.inst_lift]
  exact ((Thm.app_lam_nat (.app' hP5_1 hb5_9 rfl)
    (by otype : Tm env Δ5 (.bvar 1))).1 hB5).cast (by
      simp only [VExpr.lift, app_inst', app_liftN', bvar_inst', bvar_liftN', Nat.reduceLT,
        Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_false, hb9i0]
      simp only [liftN_add_k])

/-- `a =ₒ b → Ev (kr (EqN a b)) id2` for `PureNat` terms `a, b`. -/
theorem Ev_kr_EqN_intro {γ : List Nat} {σ : List VExpr} {a b : VExpr}
    (ha : PureNat γ a) (hb : PureNat γ b)
    (haT : Tm env Γ a) (hbT : Tm env Γ b)
    (heq : Thm env Γ (a =ₒ b)) : Thm env Γ (Ev (kr γ σ (EqN a b)) id2) := by
  refine Ev.intro (kr_EqN_ty ha hb haT hbT) id2Ty id2Ty (EvalT_lam (by otype) (by otype)) ?_
  rw [kr_EqN_eq ha hb]
  have hBodyEqT : env.HasType (nat :: Γ)
      (.forallE relTy
        (all (imp (Ev (.app (rz γ σ predTy) (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp (Ev (.app (.bvar 3) (a.liftN 5 0)) (.bvar 0))
                (Ev (.app (.bvar 3) (b.liftN 5 0)) (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0)))))) (.sort .zero) := by
    refine Obj.forallE_prop relTyTy (allTy (impTy ?_ ?_))
    · exact EvTy (.app' rz_predTyTy (.bvar (by olookup : Lookup _ 1 relTy)) rfl) (.bvar .zero)
    · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
      · exact EvTy (.app' (.bvar (by olookup : Lookup _ 3 relTy)) (weakN_nat haT (.zero [_, _, _, _, _] rfl)) rfl) (.bvar .zero)
      · exact EvTy (.app' (.bvar (by olookup : Lookup _ 3 relTy)) (weakN_nat hbT (.zero [_, _, _, _, _] rfl)) rfl) (by otype)
  refine (Thm.app_lam_nat hBodyEqT id2Ty).2 ?_
  have ha4_eq : (a.liftN 5 0).inst id2 4 = a.liftN 4 0 := liftN_instN_drop a id2 (by decide)
  have hb4_eq : (b.liftN 5 0).inst id2 4 = b.liftN 4 0 := liftN_instN_drop b id2 (by decide)
  refine (?_ : Thm env Γ (.forallE relTy
      (all (imp (Ev (.app (rz γ σ predTy) (.bvar 1)) (.bvar 0))
        (Ev (.lam nat (all (imp (Ev (.app (.bvar 3) (a.liftN 4 0)) (.bvar 0))
              (Ev (.app (.bvar 3) (b.liftN 4 0)) (appT (.bvar 1) (.bvar 0))))))
            (appT id2 (.bvar 0))))))).cast (by
      simp only [forallE_inst', all_inst, imp_inst, Ev_inst, app_inst', lam_inst', appT_inst,
        bvar_inst', relTy_inst, nat_inst, rz_predTy_inst, id2_liftN]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceAdd, ite_true, ite_false, ha4_eq, hb4_eq])
  refine Thm.relAllI (Thm.allI ?_)
  refine Thm.introH (EvTy (.app' rz_predTyTy (.bvar (by olookup)) rfl) (.bvar .zero)) fun _ => ?_
  let Δ := Ev (.app (rz γ σ predTy) (.bvar 1)) (.bvar 0) :: nat :: relTy :: Γ
  have hM : env.HasType Δ (.bvar 2) relTy := .bvar (by olookup)
  have hPredT : env.HasType Δ
      (.lam nat (all (imp (Ev (.app (.bvar 4) (a.liftN 5 0)) (.bvar 0))
        (Ev (.app (.bvar 4) (b.liftN 5 0)) (appT (.bvar 1) (.bvar 0)))))) predTy := by
    refine .lam natTy (allTy (impTy ?_ ?_))
    · exact EvTy (.app' (weakTy (weakTy hM)) (weakN_nat haT (.zero [_, _, _, _, _] rfl)) rfl) (.bvar .zero)
    · exact EvTy (.app' (weakTy (weakTy hM)) (weakN_nat hbT (.zero [_, _, _, _, _] rfl)) rfl) (by otype)
  have hid1 : Tm env Δ (lamT (numT (encExpr nat)) (numT (encExpr (.bvar 0)))) := by otype
  have ha5_l : (a.liftN 4 0).liftN 1 2 = a.liftN 5 0 :=
    VExpr.liftN'_liftN' (by omega : 0 ≤ 2) (by omega : 2 ≤ 0 + 4)
  have hb5_l : (b.liftN 4 0).liftN 1 2 = b.liftN 5 0 :=
    VExpr.liftN'_liftN' (by omega : 0 ≤ 2) (by omega : 2 ≤ 0 + 4)
  refine (Ev.intro hPredT (appTTy id2Ty (by otype : Tm env Δ (.bvar 1))) hid1
      (EvalT_id2_app1 (by otype : Tm env Δ (.bvar 1))) ?_).cast (by
    simp only [VExpr.lift, Ev_liftN, lam_liftN', all_liftN, imp_liftN, app_liftN', appT_liftN,
      bvar_liftN', nat_liftN, id2_liftN]
    simp only [Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false, ha5_l, hb5_l])
  have hBody2T : env.HasType (nat :: Δ)
      (all (imp (Ev (.app (.bvar 4) (a.liftN 5 0)) (.bvar 0))
        (Ev (.app (.bvar 4) (b.liftN 5 0)) (appT (.bvar 1) (.bvar 0))))) (.sort .zero) := by
    refine allTy (impTy ?_ ?_)
    · exact EvTy (.app' (weakTy (weakTy hM)) (weakN_nat haT (.zero [_, _, _, _, _] rfl)) rfl) (.bvar .zero)
    · exact EvTy (.app' (weakTy (weakTy hM)) (weakN_nat hbT (.zero [_, _, _, _, _] rfl)) rfl) (by otype)
  refine (Thm.app_lam_nat hBody2T hid1).2 ?_
  have ha4_i : (a.liftN 5 0).inst (lamT (numT (encExpr nat)) (numT (encExpr (.bvar 0)))) 1 = a.liftN 4 0 :=
    liftN_instN_drop a _ (by decide)
  have hb4_i : (b.liftN 5 0).inst (lamT (numT (encExpr nat)) (numT (encExpr (.bvar 0)))) 1 = b.liftN 4 0 :=
    liftN_instN_drop b _ (by decide)
  refine (?_ : Thm env Δ (all (imp (Ev (.app (.bvar 3) (a.liftN 4 0)) (.bvar 0))
      (Ev (.app (.bvar 3) (b.liftN 4 0))
        (appT (lamT (numT (encExpr nat)) (numT (encExpr (.bvar 0)))) (.bvar 0)))))).cast (by
      simp only [all_inst, imp_inst, Ev_inst, app_inst', appT_inst, bvar_inst', lamT_liftN, numT_liftN]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false, ha4_i, hb4_i])
  refine Thm.allI ?_
  refine Thm.introH (EvTy (.app' (weakTy hM) (weakN_nat haT (.zero [_, _, _, _] rfl)) rfl) (.bvar .zero)) fun hEa => ?_
  let Δ2 := Ev (.app (.bvar 3) (a.liftN 4 0)) (.bvar 0) :: nat :: Δ
  have hM2 : env.HasType Δ2 (.bvar 4) relTy := .bvar (by olookup)
  have ha2 : Tm env Δ2 (a.liftN 5 0) := weakN_nat haT (.zero [_, _, _, _, _] rfl)
  have hb2 : Tm env Δ2 (b.liftN 5 0) := weakN_nat hbT (.zero [_, _, _, _, _] rfl)
  have hch : Tm env Δ2 (.bvar 1) := by otype
  have hEa' : Thm env Δ2 (Ev (.app (.bvar 4) (a.liftN 5 0)) (.bvar 1)) :=
    hEa.cast (by
      simp only [VExpr.lift, Ev_liftN, app_liftN', bvar_liftN', Nat.reduceLT, Nat.reduceAdd, ite_false]
      rw [liftN_add_k])
  have heq2 : Thm env Δ2 (a.liftN 5 0 =ₒ b.liftN 5 0) :=
    heq.weak.weak.weak.weak.weak.cast (by
      simp only [VExpr.lift, EqN_liftN]
      simp only [liftN_add_k])
  have hSubTy : env.HasType (nat :: Δ2) (Ev (.app (.bvar 5) (.bvar 0)) (.bvar 2)) (.sort .zero) :=
    EvTy (.app' (weakTy hM2) (.bvar .zero) rfl) (.bvar (.succ (.succ .zero)))
  have hEb : Thm env Δ2 (Ev (.app (.bvar 4) (b.liftN 5 0)) (.bvar 1)) :=
    (Thm.subst (M := Ev (.app (.bvar 5) (.bvar 0)) (.bvar 2)) hSubTy heq2 ha2 hb2
      (hEa'.cast (by simp only [Ev_inst, app_inst', bvar_inst', Nat.reduceLT, Nat.reduceEqDiff,
        Nat.reduceSub, ite_true, ite_false, liftN_zero]))).cast (by
      simp only [Ev_inst, app_inst', bvar_inst', Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
        ite_true, ite_false, liftN_zero])
  refine (Ev.elim (.app' hM2 hb2 rfl) hch
      (EvTy (.app' hM2 hb2 rfl)
        (by otype : Tm env Δ2 (appT (lamT (numT (encExpr nat)) (numT (encExpr (.bvar 0)))) (.bvar 1))))
      hEb ?_).cast (by
        simp only [VExpr.lift, Ev_liftN, app_liftN', appT_liftN, lamT_liftN, numT_liftN,
          bvar_liftN', Nat.reduceLT, Nat.reduceAdd, ite_false]
        rw [liftN_add_k])
  let Δ3 := conj (EvalT (VExpr.bvar 1).lift (.bvar 0))
      (.app (VExpr.app (.bvar 4) (b.liftN 5 0)).lift (.bvar 0)) :: nat :: Δ2
  have hp3 : Thm env Δ3 (conj (EvalT (.bvar 3) (.bvar 1))
      (.app (.app (.bvar 6) (b.liftN 7 0)) (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ3) .zero).cast (by
      simp only [VExpr.lift, conj_liftN, EvalT_liftN, app_liftN', bvar_liftN', Nat.reduceLT,
        Nat.reduceAdd, ite_false]
      simp only [liftN_add_k])
  have hM3 : env.HasType Δ3 (.bvar 6) relTy := weakTy (weakTy hM2)
  have hb3 : Tm env Δ3 (b.liftN 7 0) := weakN_nat hbT (.zero [_, _, _, _, _, _, _] rfl)
  have hv3 : Tm env Δ3 (.bvar 1) := by otype
  have hch3 : Tm env Δ3 (.bvar 3) := by otype
  have hev3 := Thm.conjE1 (EvalTTy hch3 hv3) (.app' (.app' hM3 hb3 rfl) hv3 rfl) hp3
  have hMb3 := Thm.conjE2 (EvalTTy hch3 hv3) (.app' (.app' hM3 hb3 rfl) hv3 rfl) hp3
  exact (Ev.intro (.app' hM3 hb3 rfl)
      (by otype : Tm env Δ3 (appT (lamT (numT (encExpr nat)) (numT (encExpr (.bvar 0)))) (.bvar 3)))
      hv3 (EvalT_id1_app hch3 hv3 hev3) hMb3).cast (by
    simp only [VExpr.lift, Ev_liftN, app_liftN', appT_liftN, lamT_liftN, numT_liftN,
      bvar_liftN', Nat.reduceLT, Nat.reduceAdd, ite_false]
    simp only [liftN_add_k])

private theorem liftN_ge_comm : ∀ (e : VExpr) (n m k j : Nat), k ≤ j →
    (e.liftN n k).liftN m (j + n) = (e.liftN m j).liftN n k
  | .bvar i, n, m, k, j, h => by
    simp only [VExpr.liftN, liftVar]
    by_cases h1 : i < k
    · have h2 : i < j := by omega
      have h3 : i < j + n := by omega
      simp [h1, h2, h3]
    · by_cases h2 : i < j
      · have h3 : n + i < j + n := by omega
        simp [h1, h2, h3]
      · have h3 : ¬(n + i < j + n) := by omega
        have h4 : ¬(m + i < k) := by omega
        simp [h1, h2, h3, h4]; omega
  | .sort _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _ => rfl
  | .app f a, n, m, k, j, h => by
    simp only [VExpr.liftN, liftN_ge_comm f n m k j h, liftN_ge_comm a n m k j h]
  | .lam D b, n, m, k, j, h => by
    simp only [VExpr.liftN, liftN_ge_comm D n m k j h]
    congr 1
    have h1 : j + n + 1 = j + 1 + n := by omega
    rw [h1]; exact liftN_ge_comm b n m (k + 1) (j + 1) (by omega)
  | .forallE D B, n, m, k, j, h => by
    simp only [VExpr.liftN, liftN_ge_comm D n m k j h]
    congr 1
    have h1 : j + n + 1 = j + 1 + n := by omega
    rw [h1]; exact liftN_ge_comm B n m (k + 1) (j + 1) (by omega)
  | .proj _ _ e, n, m, k, j, h => by
    simp only [VExpr.liftN, liftN_ge_comm e n m k j h]

theorem PureNat.closedN {γ : List Nat} {e : VExpr} (h : PureNat γ e) : e.ClosedN γ.length := by
  induction h with
  | @bvar γ i hget =>
    refine Nat.lt_of_not_ge fun hge => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hget
    exact Nat.zero_ne_one hget
  | zero => trivial
  | succ _ ih => exact ⟨trivial, ih⟩
  | letNat _ _ ihg ihh => exact ⟨⟨trivial, ihg⟩, ihh⟩
  | natRec _ _ _ ihz ihs ihn => exact ⟨⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, ihz⟩, ⟨trivial, ⟨trivial, ihs⟩⟩⟩, ihn⟩

theorem kr_EqN_liftN_ge {t : VExpr} (ht : PureNat [1] t) {n k : Nat} (hk : 1 ≤ k) :
    (kr [1] [truePred] (EqN t zero)).liftN n k = kr [1] [truePred] (EqN t zero) := by
  have htCl : t.ClosedN 1 := ht.closedN
  have ht5 : (t.liftN 5 0).ClosedN 6 := htCl.liftN
  have h05 : (zero.liftN 5 0).ClosedN 6 := (show zero.ClosedN 1 from trivial).liftN
  rw [kr_EqN_eq ht .zero]
  have hlt1 : 1 < k + 1 + 1 + 1 := by omega
  have hlt2 : 0 < k + 1 + 1 + 1 := by omega
  have hlt4 : 2 < k + 1 + 1 + 1 := by omega
  have hlt5 : 3 < k + 1 + 1 + 1 + 1 + 1 := by omega
  have hlt6 : 0 < k + 1 + 1 + 1 + 1 + 1 := by omega
  have hlt7 : 1 < k + 1 + 1 + 1 + 1 + 1 := by omega
  simp only [lam_liftN', forallE_liftN', all_liftN, imp_liftN, Ev_liftN, app_liftN', appT_liftN,
    bvar_liftN', nat_liftN, relTy_liftN, rz_predTy_liftN, hlt1, hlt2, hlt4, hlt5, hlt6, hlt7,
    ite_true]
  rw [ht5.liftN_eq (by omega), h05.liftN_eq (by omega)]

/-- Generic unfolding of `kr [] [] (ex (EqN t zero))` for any `PureNat [1] t`. -/
theorem kr_ex_EqN_eq {t : VExpr} (ht : PureNat [1] t) :
    kr [] [] (ex (EqN t zero)) =
      .lam nat (.forallE predTy
        (all (imp (Ev (.app (.lam predTy truePred) (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev (.lam nat (.forallE nat
                  (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
                    (Ev (.lam nat (all (imp
                          (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                          (Ev (.bvar 8) (appT (.bvar 1) (.bvar 0))))))
                        (appT (.bvar 2) (.bvar 0)))))))
                    (.bvar 0))
                (Ev (.bvar 3) (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0)))))) := by
  have htCl : t.ClosedN 1 := ht.closedN
  have hflEq : flevel [1, 1] (EqN t zero) = 1 := rfl
  have ht11 : t.liftN 1 1 = t := htCl.liftN_eq (Nat.le_refl 1)
  have h11 : (EqN t zero).liftN 1 1 = EqN t zero := by simp only [EqN_liftN, zero_liftN, ht11]
  have hkr1 : kr [1, 1] [truePred, truePred] (EqN t zero) = kr [1] [truePred] (EqN t zero) := by
    have ht' : PureNat [1, 1] t := by
      have h : PureNat ([1] ++ [1]) (t.liftN 1 1) := ht.liftN (γ₁ := [1]) (γ₂ := []) (γm := [1])
      rwa [ht11] at h
    rw [kr_EqN_eq ht' .zero, kr_EqN_eq ht .zero, rz_predTy_eq, rz_predTy_eq]
  have hEq3_step : ∀ k, 4 ≤ k → ((kr [1] [truePred] (EqN t zero)).liftN 3 0).liftN 1 k =
      (kr [1] [truePred] (EqN t zero)).liftN 3 0 := by
    intro k hk
    have hcomm := liftN_ge_comm (kr [1] [truePred] (EqN t zero)) 3 1 0 (k - 3) (Nat.zero_le _)
    have hsub : k - 3 + 3 = k := by omega
    rw [hsub] at hcomm
    rw [hcomm, kr_EqN_liftN_ge ht (by omega)]
  have hEq3_l : (((kr [1] [truePred] (EqN t zero)).liftN 3 0).liftN 1 5).liftN 1 5 =
      (kr [1] [truePred] (EqN t zero)).liftN 3 0 := by
    rw [hEq3_step 5 (by decide), hEq3_step 5 (by decide)]
  have hExDef : ex (EqN t zero) =
      .forallE (.sort .zero) (.forallE (.forallE nat (.forallE ((EqN t zero).liftN 1 1) (VExpr.bvar 1).lift)) (VExpr.bvar 0).lift) := rfl
  rw [hExDef, h11]
  have hstep3 : kr [1, 1] [truePred, truePred] (.forallE (EqN t zero) (VExpr.bvar 1).lift) =
      .lam nat (all (imp (Ev ((kr [1] [truePred] (EqN t zero)).liftN 2 0) (.bvar 0))
        (Ev (.bvar 3) (appT (.bvar 1) (.bvar 0))))) := by
    rw [kr_forallE]; dsimp only; simp only [hflEq, Nat.sub_self, Nat.le_refl, ite_true]
    have hflB : flevel [0, 1, 1] (VExpr.bvar 1).lift = 1 := rfl
    rw [hflB]; simp only [Nat.reduceEqDiff, ite_false, ite_true, hkr1]
    have hkrB : kr [0, 1, 1] (truePred :: liftList 1 0 [truePred, truePred]) (VExpr.bvar 1).lift = .bvar 2 := by
      have hbv : (VExpr.bvar 1).lift = .bvar 2 := rfl
      rw [hbv, kr_bvar]; rfl
    rw [hkrB]
    simp only [VExpr.lift, bvar_inst', bvar_liftN', Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      Nat.reduceAdd, ite_false, VExpr.liftN_liftN]
  have hstep2 : kr [1] [truePred] (.forallE nat (.forallE (EqN t zero) (VExpr.bvar 1).lift)) =
      .lam nat (.forallE nat (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
        (Ev (.lam nat (all (imp (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
              (Ev (.bvar 5) (appT (.bvar 1) (.bvar 0)))))) (appT (.bvar 2) (.bvar 0)))))) := by
    rw [kr_forallE]; dsimp only
    have hfln : flevel [1] nat = 2 := rfl
    have hflb : flevel [1, 1] (.forallE (EqN t zero) (VExpr.bvar 1).lift) = 1 := by
      simp only [flevel, hflEq]; rfl
    rw [hfln]; simp only [Nat.reduceSub, hflb, Nat.reduceEqDiff, show ¬(2 ≤ 1) by decide, ite_false, ite_true]
    have hkrn : kr [1] [truePred] nat = nat := by unfold nat; rw [kr_const]; rfl
    have hrzn : rz [1] [truePred] nat = rzNat := by unfold nat; rw [rz_const]; rfl
    rw [hkrn, hrzn, liftList, List.map_cons, List.map_nil, truePred_liftN, hstep3]
    simp only [VExpr.lift, nat_liftN, rzNat_liftN, lam_liftN', all_liftN, imp_liftN, Ev_liftN,
      appT_liftN, bvar_liftN']
    simp only [Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false]
    have h23 : (((kr [1] [truePred] (EqN t zero)).liftN 2 0).liftN 1 3).liftN 1 2 =
        (kr [1] [truePred] (EqN t zero)).liftN 3 0 := by
      have hcomm := liftN_ge_comm (kr [1] [truePred] (EqN t zero)) 2 1 0 1 (Nat.zero_le _)
      rw [hcomm, kr_EqN_liftN_ge ht (Nat.le_refl 1)]
      exact VExpr.liftN'_liftN' (by omega : 0 ≤ 2) (by omega : 2 ≤ 0 + 2)
    rw [h23]
  have hstep1 : kr [1] [truePred]
      (.forallE (.forallE nat (.forallE (EqN t zero) (VExpr.bvar 1).lift)) (VExpr.bvar 0).lift) =
      .lam nat (all (imp (Ev (.lam nat (.forallE nat (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                (Ev (.bvar 7) (appT (.bvar 1) (.bvar 0)))))) (appT (.bvar 2) (.bvar 0))))))) (.bvar 0))
        (Ev (.bvar 2) (appT (.bvar 1) (.bvar 0))))) := by
    rw [kr_forallE]; dsimp only
    have hflD : flevel [1] (.forallE nat (.forallE (EqN t zero) (VExpr.bvar 1).lift)) = 1 := by
      simp only [flevel, nat]; rfl
    have hflB : flevel [0, 1] (VExpr.bvar 0).lift = 1 := rfl
    rw [hflD]; simp only [Nat.sub_self, hflB, Nat.le_refl, Nat.reduceEqDiff, ite_true, ite_false]
    rw [hstep2]
    have hkrB : kr [0, 1] (truePred :: liftList 1 0 [truePred]) (VExpr.bvar 0).lift = .bvar 1 := by
      have hbv : (VExpr.bvar 0).lift = .bvar 1 := rfl
      rw [hbv, kr_bvar]; rfl
    rw [hkrB]
    simp only [VExpr.lift, lam_liftN', forallE_liftN', all_liftN, imp_liftN, Ev_liftN,
      app_liftN', appT_liftN, bvar_liftN', bvar_inst', nat_liftN, rzNat_liftN]
    simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false, hEq3_l]
    simp only [bvar_liftN', Nat.reduceLT, Nat.reduceAdd, ite_false]
  rw [kr_forallE]; dsimp only
  have hflP : flevel [] (.sort .zero) = 2 := rfl
  have hflBody : flevel [1] (.forallE (.forallE nat (.forallE (EqN t zero) (VExpr.bvar 1).lift)) (VExpr.bvar 0).lift) = 1 := by
    simp only [flevel, nat]; rfl
  rw [hflP]; simp only [Nat.reduceSub, hflBody, Nat.reduceEqDiff, show ¬(2 ≤ 1) by decide, ite_false, ite_true]
  have hkrP : kr [] [] (.sort .zero) = predTy := by rw [kr_sort]; rfl
  have hrzP : rz [] [] (.sort .zero) = .lam predTy truePred := by rw [rz_sort]
  rw [hkrP, hrzP, liftList, List.map_nil, hstep1]
  have hEq3_l2 : (((kr [1] [truePred] (EqN t zero)).liftN 3 0).liftN 1 8).liftN 1 7 =
      (kr [1] [truePred] (EqN t zero)).liftN 3 0 := by
    rw [hEq3_step 8 (by decide), hEq3_step 7 (by decide)]
  simp only [VExpr.lift, lam_liftN', forallE_liftN', all_liftN, imp_liftN, Ev_liftN,
    app_liftN', appT_liftN, bvar_liftN', nat_liftN, predTy_liftN, truePred_liftN, rzNat_liftN]
  simp only [Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false, hEq3_l2]

private theorem inst_liftN_ge : ∀ (e x : VExpr) (n k j : Nat), k ≤ j →
    (e.liftN n k).inst x (j + n) = (e.inst x j).liftN n k
  | .bvar i, x, n, k, j, h => by
    simp only [VExpr.liftN, liftVar, VExpr.inst, instVar]
    by_cases h1 : i < k
    · have h2 : i < j := by omega
      have h3 : i < j + n := by omega
      simp [h1, h2, h3, VExpr.liftN, liftVar]
    · by_cases h2 : i < j
      · have h3 : n + i < j + n := by omega
        simp [h1, h2, h3, VExpr.liftN, liftVar]
      · by_cases h3 : i = j
        · subst h3
          have h5 : n + i = i + n := by omega
          simp only [h1, h2, h5, Nat.lt_irrefl, ite_false, ite_true]
          have hcomm : (x.liftN i 0).liftN n k = x.liftN (i + n) 0 :=
            VExpr.liftN'_liftN' (Nat.zero_le k) (by omega)
          exact hcomm.symm
        · have h4 : ¬(n + i < j + n) := by omega
          have h5 : n + i ≠ j + n := by omega
          have h6 : ¬(i - 1 < k) := by omega
          simp only [h1, h2, h3, h4, h5, h6, ite_false, VExpr.liftN, liftVar]
          congr 1; omega
  | .sort _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _ => rfl
  | .app f a, x, n, k, j, h => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_ge f x n k j h, inst_liftN_ge a x n k j h]
  | .lam D b, x, n, k, j, h => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_ge D x n k j h]
    congr 1
    have h1 : j + n + 1 = j + 1 + n := by omega
    rw [h1]; exact inst_liftN_ge b x n (k + 1) (j + 1) (by omega)
  | .forallE D B, x, n, k, j, h => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_ge D x n k j h]
    congr 1
    have h1 : j + n + 1 = j + 1 + n := by omega
    rw [h1]; exact inst_liftN_ge B x n (k + 1) (j + 1) (by omega)
  | .proj _ _ e, x, n, k, j, h => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_ge e x n k j h]

private theorem closedN1_inst_bvar_aux : ∀ (e : VExpr) (m n : Nat),
    e.ClosedN (m + 1) → e.inst (.bvar n) m = e.liftN n m
  | .bvar i, m, n, hi => by
    simp only [VExpr.ClosedN] at hi
    simp only [VExpr.inst, instVar, VExpr.liftN, liftVar]
    by_cases h1 : i < m
    · simp [h1]
    · have him : i = m := by omega
      subst him
      simp only [h1, ite_false, ite_true]
      have h0 : ¬(n < 0) := Nat.not_lt_zero n
      simp only [h0, ite_false]; congr 1; omega
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .app f a, m, n, ⟨hf, ha⟩ => by
    simp only [VExpr.inst, VExpr.liftN, closedN1_inst_bvar_aux f m n hf, closedN1_inst_bvar_aux a m n ha]
  | .lam D b, m, n, ⟨hD, hb⟩ => by
    simp only [VExpr.inst, VExpr.liftN, closedN1_inst_bvar_aux D m n hD, closedN1_inst_bvar_aux b (m + 1) n hb]
  | .forallE D B, m, n, ⟨hD, hB⟩ => by
    simp only [VExpr.inst, VExpr.liftN, closedN1_inst_bvar_aux D m n hD, closedN1_inst_bvar_aux B (m + 1) n hB]
  | .proj _ _ e, m, n, he => by
    simp only [VExpr.inst, VExpr.liftN, closedN1_inst_bvar_aux e m n he]

private theorem closedN1_inst_bvar {e : VExpr} (hc : e.ClosedN 1) (n : Nat) :
    e.inst (.bvar n) 0 = e.liftN n 0 :=
  closedN1_inst_bvar_aux e 0 n hc

private theorem pureNat_liftN_zero {t : VExpr} (ht : PureNat [1] t) (n : Nat) :
    PureNat (List.replicate n 1 ++ [1]) (t.liftN n 0) := by
  have h := ht.liftN (γ₁ := []) (γ₂ := [1]) (γm := List.replicate n 1)
  simpa only [List.nil_append, List.length_nil, List.length_replicate] using h

theorem kr_EqN_inst_ge {t x : VExpr} (ht : PureNat [1] t) {k : Nat} (hk : 1 ≤ k) :
    (kr [1] [truePred] (EqN t zero)).inst x k = kr [1] [truePred] (EqN t zero) := by
  have htCl : t.ClosedN 1 := ht.closedN
  have ht5 : (t.liftN 5 0).ClosedN 6 := htCl.liftN
  have h05 : (zero.liftN 5 0).ClosedN 6 := (show zero.ClosedN 1 from trivial).liftN
  rw [kr_EqN_eq ht .zero]
  have hlt1 : 1 < k + 1 + 1 + 1 := by omega
  have hlt2 : 0 < k + 1 + 1 + 1 := by omega
  have hlt4 : 2 < k + 1 + 1 + 1 := by omega
  have hlt5 : 3 < k + 1 + 1 + 1 + 1 + 1 := by omega
  have hlt6 : 0 < k + 1 + 1 + 1 + 1 + 1 := by omega
  have hlt7 : 1 < k + 1 + 1 + 1 + 1 + 1 := by omega
  simp only [lam_inst', forallE_inst', all_inst, imp_inst, Ev_inst, app_inst', appT_inst,
    bvar_inst', nat_inst, relTy_inst, rz_predTy_inst]
  simp only [hlt1, hlt2, hlt4, hlt5, hlt6, hlt7, ite_true]
  rw [closedN_inst_ge ht5 (by omega), closedN_inst_ge h05 (by omega)]

theorem kr_EqN_liftN_zero {t : VExpr} (ht : PureNat [1] t) (n : Nat) :
    (kr [1] [truePred] (EqN t zero)).liftN n 0 =
      kr (List.replicate n 1 ++ [1]) [] (EqN (t.liftN n 0) zero) := by
  have ht' : PureNat (List.replicate n 1 ++ [1]) (t.liftN n 0) := pureNat_liftN_zero ht n
  rw [kr_EqN_eq ht .zero, kr_EqN_eq ht' .zero]
  simp only [lam_liftN', forallE_liftN', all_liftN, imp_liftN, Ev_liftN, app_liftN', appT_liftN,
    bvar_liftN', nat_liftN, relTy_liftN, rz_predTy_liftN]
  simp only [Nat.reduceLT, Nat.reduceAdd, ite_true]
  have hr : rz [1] [truePred] predTy = rz (List.replicate n 1 ++ [1]) [] predTy := by
    rw [rz_predTy_eq, rz_predTy_eq]
  have ht5 : (t.liftN 5 0).liftN n 5 = (t.liftN n 0).liftN 5 0 := by
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 5) (by omega : 5 ≤ 0 + 5), VExpr.liftN_liftN, Nat.add_comm]
  have h05 : (zero.liftN 5 0).liftN n 5 = zero.liftN 5 0 := by
    simp only [zero_liftN]
  rw [hr, ht5, h05]

theorem kr_ex_EqN_ty {t : VExpr} (ht : PureNat [1] t) (htT : ∀ Δ, Tm env (nat :: Δ) t) :
    env.HasType Γ (kr [] [] (ex (EqN t zero))) predTy := by
  rw [kr_ex_EqN_eq ht]
  refine .lam natTy (Obj.forallE_prop predTyTy (allTy (impTy ?_ ?_)))
  · exact EvTy (.app' (.lam predTyTy truePredTy) (.bvar (by olookup : Lookup _ 1 predTy)) rfl) (.bvar .zero)
  · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
    · refine EvTy (.lam natTy (Obj.forallE_prop natTy (allTy (impTy ?_ ?_)))) (.bvar .zero)
      · exact EvTy (rzNatAppTy (.bvar (.succ .zero))) (.bvar .zero)
      · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
        · rw [kr_EqN_liftN_zero ht 3]
          exact EvTy (kr_EqN_ty (pureNat_liftN_zero ht 3) .zero
            (weakN_nat (htT _) (.zero [nat, nat, nat] rfl)) Obj.zeroTy) (.bvar .zero)
        · exact EvTy (.bvar (by olookup : Lookup _ 8 predTy)) (by otype)
    · exact EvTy (.bvar (by olookup : Lookup _ 3 predTy)) (by otype)

theorem kr_ex_EqN_liftN {t : VExpr} (ht : PureNat [1] t) {n k : Nat} :
    (kr [] [] (ex (EqN t zero))).liftN n k = kr [] [] (ex (EqN t zero)) := by
  rw [kr_ex_EqN_eq ht]
  have hK : ((kr [1] [truePred] (EqN t zero)).liftN 3 0).liftN n (k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) =
      (kr [1] [truePred] (EqN t zero)).liftN 3 0 := by
    have hc := liftN_ge_comm (kr [1] [truePred] (EqN t zero)) 3 n 0 (k + 7) (Nat.zero_le _)
    have heq : k + 7 + 3 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [heq] at hc
    rw [hc, kr_EqN_liftN_ge ht (by omega)]
  have h0_3 : 0 < k + 1 + 1 + 1 := by omega
  have h1_3 : 1 < k + 1 + 1 + 1 := by omega
  have h2_3 : 2 < k + 1 + 1 + 1 := by omega
  have h0_5 : 0 < k + 1 + 1 + 1 + 1 + 1 := by omega
  have h1_5 : 1 < k + 1 + 1 + 1 + 1 + 1 := by omega
  have h3_5 : 3 < k + 1 + 1 + 1 + 1 + 1 := by omega
  have h0_8 : 0 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h1_8 : 1 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h2_8 : 2 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h0_10 : 0 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h1_10 : 1 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h8_10 : 8 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  simp only [lam_liftN', forallE_liftN', all_liftN, imp_liftN, Ev_liftN, app_liftN', appT_liftN,
    bvar_liftN', nat_liftN, predTy_liftN, truePred_liftN, rzNat_liftN]
  simp only [h0_3, h1_3, h2_3, h0_5, h1_5, h3_5, h0_8, h1_8, h2_8, h0_10, h1_10, h8_10, ite_true, hK]

theorem kr_ex_EqN_inst {t x : VExpr} (ht : PureNat [1] t) {k : Nat} :
    (kr [] [] (ex (EqN t zero))).inst x k = kr [] [] (ex (EqN t zero)) := by
  rw [kr_ex_EqN_eq ht]
  have hK : ((kr [1] [truePred] (EqN t zero)).liftN 3 0).inst x (k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) =
      (kr [1] [truePred] (EqN t zero)).liftN 3 0 := by
    have hc := inst_liftN_ge (kr [1] [truePred] (EqN t zero)) x 3 0 (k + 7) (Nat.zero_le _)
    have heq : k + 7 + 3 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [heq] at hc
    rw [hc, kr_EqN_inst_ge ht (by omega)]
  have h0_3 : 0 < k + 1 + 1 + 1 := by omega
  have h1_3 : 1 < k + 1 + 1 + 1 := by omega
  have h2_3 : 2 < k + 1 + 1 + 1 := by omega
  have h0_5 : 0 < k + 1 + 1 + 1 + 1 + 1 := by omega
  have h1_5 : 1 < k + 1 + 1 + 1 + 1 + 1 := by omega
  have h3_5 : 3 < k + 1 + 1 + 1 + 1 + 1 := by omega
  have h0_8 : 0 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h1_8 : 1 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h2_8 : 2 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h0_10 : 0 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h1_10 : 1 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h8_10 : 8 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  simp only [lam_inst', forallE_inst', all_inst, imp_inst, Ev_inst, app_inst', appT_inst,
    bvar_inst', nat_inst, predTy_inst, truePred_inst, rzNat_inst]
  simp only [h0_3, h1_3, h2_3, h0_5, h1_5, h3_5, h0_8, h1_8, h2_8, h0_10, h1_10, h8_10, ite_true, hK]

/-- Two-argument constant-`0` realizer code `λ _ : Nat, λ _ : Nat, ⌜0⌝`. -/
def const0_2 : VExpr := lamT (numT (encExpr nat)) const0

@[obj_simp] theorem const0_2_liftN {n k : Nat} : const0_2.liftN n k = const0_2 := by
  simp only [const0_2, obj_simp]
@[obj_simp] theorem const0_2_inst {x : VExpr} {k : Nat} : const0_2.inst x k = const0_2 := by
  simp only [const0_2, obj_simp]
theorem const0_2Ty : Tm env Γ const0_2 := by unfold const0_2 const0; otype

theorem EvalT_const0_2_app {a : VExpr} (ha : Tm env Γ a) :
    Thm env Γ (EvalT (appT const0_2 a) const0) := by
  have hcl : (VExpr.lam nat Incomplete.zero).ClosedN := ⟨trivial, trivial⟩
  have hlam : Thm env Γ (const0 =ₒ numT (encExpr (.lam nat Incomplete.zero))) :=
    Thm.symm (by otype) const0Ty (numT_lam nat Incomplete.zero)
  have hinst : Thm env Γ (instT const0 a zero =ₒ const0) := by
    have h0 := instT_numT_closed (e := .lam nat Incomplete.zero) hcl ha Obj.zeroTy
    unfold const0 at hlam ⊢
    orw [hlam, h0]
  have hinstT : Tm env Γ (instT const0 a zero) := by unfold const0; otype
  have hev := EvalT.congr const0Ty hinstT const0Ty const0Ty
    (Thm.symm hinstT const0Ty hinst) (Thm.refl const0Ty)
    (EvalT_lam (by otype) (by otype))
  exact EvalT_beta_bw (by otype) const0Ty ha const0Ty hev

/-- Inner body of the witness realizer for `∃ x, t(x) = 0`: `λ c_h, c_h (lit x) id2`. -/
def exWitnessBody (x : VExpr) : VExpr :=
  lamT (numT (encExpr nat)) (appT (appT (numT (encExpr (.bvar 0))) (litT x)) id2)

/-- Witness realizer for `∃ x, t(x) = 0`: `λ c_P, λ c_h, c_h (lit x) id2`. -/
def exWitnessT (x : VExpr) : VExpr :=
  lamT (numT (encExpr nat)) (exWitnessBody x)

@[obj_simp] theorem exWitnessBody_liftN {x : VExpr} {n k : Nat} :
    (exWitnessBody x).liftN n k = exWitnessBody (x.liftN n k) := by
  simp only [exWitnessBody, obj_simp]
@[obj_simp] theorem exWitnessBody_inst {x y : VExpr} {k : Nat} :
    (exWitnessBody x).inst y k = exWitnessBody (x.inst y k) := by
  simp only [exWitnessBody, obj_simp]
@[obj_simp] theorem exWitnessT_liftN {x : VExpr} {n k : Nat} :
    (exWitnessT x).liftN n k = exWitnessT (x.liftN n k) := by
  simp only [exWitnessT, obj_simp]
@[obj_simp] theorem exWitnessT_inst {x y : VExpr} {k : Nat} :
    (exWitnessT x).inst y k = exWitnessT (x.inst y k) := by
  simp only [exWitnessT, obj_simp]
theorem exWitnessBodyTy {x : VExpr} (hx : Tm env Γ x) : Tm env Γ (exWitnessBody x) := by
  unfold exWitnessBody id2; otype
theorem exWitnessTTy {x : VExpr} (hx : Tm env Γ x) : Tm env Γ (exWitnessT x) := by
  unfold exWitnessT; exact lamTTy (by otype) (exWitnessBodyTy hx)

private theorem instT_id2 {a k : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT id2 a k =ₒ id2) := by
  have hcl : (VExpr.lam nat (.lam nat (.bvar 0))).ClosedN := ⟨trivial, trivial, Nat.zero_lt_succ 1⟩
  have hinner : Thm env Γ (lamT (numT (encExpr nat)) (numT (encExpr (.bvar 0))) =ₒ
      numT (encExpr (.lam nat (.bvar 0)))) :=
    Thm.symm (by otype) (by otype) (numT_lam nat (.bvar 0))
  have hid : Thm env Γ (id2 =ₒ numT (encExpr (.lam nat (.lam nat (.bvar 0))))) := by
    have h1 := numT_lam (env := env) (Γ := Γ) nat (.lam nat (.bvar 0))
    have h2 : Thm env Γ (id2 =ₒ lamT (numT (encExpr nat)) (numT (encExpr (.lam nat (.bvar 0))))) := by
      unfold id2; orw [hinner]
    unfold id2 at h2 ⊢
    orw [h2, h1]
  have h0 := instT_numT_closed (e := .lam nat (.lam nat (.bvar 0))) hcl ha hk
  unfold id2 at hid ⊢
  orw [hid, h0]

theorem EvalT_exWitnessT_app1 {x a : VExpr} (hx : Tm env Γ x) (ha : Tm env Γ a) :
    Thm env Γ (EvalT (appT (exWitnessT x) a) (exWitnessBody x)) := by
  have hbodyT : Tm env Γ (appT (appT (numT (encExpr (.bvar 0))) (litT x)) id2) :=
    appTTy (appTTy (by otype) (by otype)) id2Ty
  have h1 : Thm env Γ (instT (exWitnessBody x) a zero =ₒ
      lamT (instT (numT (encExpr nat)) a zero)
        (instT (appT (appT (numT (encExpr (.bvar 0))) (litT x)) id2) a (S zero))) :=
    instT_lam (by otype) hbodyT ha Obj.zeroTy
  have hnat : Thm env Γ (instT (numT (encExpr nat)) a zero =ₒ numT (encExpr nat)) :=
    instT_numT_closed (e := nat) trivial ha Obj.zeroTy
  have happ1 : Thm env Γ (instT (appT (appT (numT (encExpr (.bvar 0))) (litT x)) id2) a (S zero) =ₒ
      appT (instT (appT (numT (encExpr (.bvar 0))) (litT x)) a (S zero)) (instT id2 a (S zero))) :=
    instT_app (appTTy (by otype) (by otype)) id2Ty ha (STy Obj.zeroTy)
  have happ2 : Thm env Γ (instT (appT (numT (encExpr (.bvar 0))) (litT x)) a (S zero) =ₒ
      appT (instT (numT (encExpr (.bvar 0))) a (S zero)) (instT (litT x) a (S zero))) :=
    instT_app (by otype) (by otype) ha (STy Obj.zeroTy)
  have hbv0 : Thm env Γ (instT (numT (encExpr (.bvar 0))) a (S zero) =ₒ numT (encExpr (.bvar 0))) := by
    have hnum : Thm env Γ (numT (encExpr (.bvar 0)) =ₒ Obj.mul (lit 7) zero) := by
      have h := numT_bvar (env := env) (Γ := Γ) 0; orw [h, numT_lit 0]
    have hlt := instT_bvar_lt (env := env) (Γ := Γ) Obj.zeroTy ha (STy Obj.zeroTy) (zero_lt_succ Obj.zeroTy)
    orw [hnum, hlt]
  have hlit : Thm env Γ (instT (litT x) a (S zero) =ₒ litT x) :=
    instT_litT hx ha (STy Obj.zeroTy)
  have hid : Thm env Γ (instT id2 a (S zero) =ₒ id2) := instT_id2 ha (STy Obj.zeroTy)
  have hinst : Thm env Γ (instT (exWitnessBody x) a zero =ₒ exWitnessBody x) := by
    unfold exWitnessBody at h1 ⊢
    unfold id2 at h1 happ1 hid ⊢
    orw [h1, hnat, happ1, happ2, hbv0, hlit, hid]
  have hinstT : Tm env Γ (instT (exWitnessBody x) a zero) := by unfold exWitnessBody id2; otype
  have hev := EvalT.congr (exWitnessBodyTy hx) hinstT
    (exWitnessBodyTy hx) (exWitnessBodyTy hx)
    (Thm.symm hinstT (exWitnessBodyTy hx) hinst)
    (Thm.refl (exWitnessBodyTy hx)) (EvalT_lam (by otype) hbodyT)
  exact EvalT_beta_bw (by otype) (exWitnessBodyTy hx) ha (exWitnessBodyTy hx) hev

theorem Ev_exWitnessBody_app {P x b : VExpr}
    (hP : env.HasType Γ P predTy) (hx : Tm env Γ x) (hb : Tm env Γ b)
    (h : Thm env Γ (Ev P (appT (appT b (litT x)) id2))) :
    Thm env Γ (Ev P (appT (exWitnessBody x) b)) := by
  have happ1 : Thm env Γ (instT (appT (appT (numT (encExpr (.bvar 0))) (litT x)) id2) b zero =ₒ
      appT (instT (appT (numT (encExpr (.bvar 0))) (litT x)) b zero) (instT id2 b zero)) :=
    instT_app (appTTy (by otype) (by otype)) id2Ty hb Obj.zeroTy
  have happ2 : Thm env Γ (instT (appT (numT (encExpr (.bvar 0))) (litT x)) b zero =ₒ
      appT (instT (numT (encExpr (.bvar 0))) b zero) (instT (litT x) b zero)) :=
    instT_app (by otype) (by otype) hb Obj.zeroTy
  have hbv0 : Thm env Γ (instT (numT (encExpr (.bvar 0))) b zero =ₒ b) := by
    have hnum : Thm env Γ (numT (encExpr (.bvar 0)) =ₒ Obj.mul (lit 7) zero) := by
      have h := numT_bvar (env := env) (Γ := Γ) 0; orw [h, numT_lit 0]
    have heq := instT_bvar_eq (env := env) (Γ := Γ) hb Obj.zeroTy
    have hl0 := ExprPR.liftT_zero_n hb Obj.zeroTy
    orw [hnum, heq, hl0]
  have hlit : Thm env Γ (instT (litT x) b zero =ₒ litT x) := instT_litT hx hb Obj.zeroTy
  have hid : Thm env Γ (instT id2 b zero =ₒ id2) := instT_id2 hb Obj.zeroTy
  have hinst : Thm env Γ (instT (appT (appT (numT (encExpr (.bvar 0))) (litT x)) id2) b zero =ₒ
      appT (appT b (litT x)) id2) := by
    unfold id2 at happ1 hid ⊢
    orw [happ1, happ2, hbv0, hlit, hid]
  have hbodyT : Tm env Γ (appT (appT (numT (encExpr (.bvar 0))) (litT x)) id2) :=
    appTTy (appTTy (by otype) (by otype)) id2Ty
  have hinstT : Tm env Γ (instT (appT (appT (numT (encExpr (.bvar 0))) (litT x)) id2) b zero) := by
    unfold id2; otype
  have h1 := Ev_congr hP (appTTy (appTTy hb (by otype)) id2Ty) hinstT
    (Thm.symm hinstT (appTTy (appTTy hb (by otype)) id2Ty) hinst) h
  exact Ev_beta_bw hP (by otype) hbodyT hb h1

/-- `Ev (kr (∃ x, t(x) = 0)) e → ∃ x, t(x) = 0` for any `PureNat [1] t`. -/
theorem Ev_kr_ex_EqN_elim {t e : VExpr}
    (ht : PureNat [1] t) (htT : ∀ Δ, Tm env (nat :: Δ) t) (heT : Tm env Γ e)
    (h : Thm env Γ (Ev (kr [] [] (ex (EqN t zero))) e)) : Thm env Γ (ex (EqN t zero)) := by
  have htCl : t.ClosedN 1 := ht.closedN
  have hexTy : ∀ Δ, env.HasType Δ (ex (EqN t zero)) (.sort .zero) := fun Δ =>
    exTy (EqNTy (htT Δ) Obj.zeroTy)
  have hex_liftN : ∀ n k, (ex (EqN t zero)).liftN n k = ex (EqN t zero) := fun n k => by
    have ht1 : t.liftN n (k + 1) = t := htCl.liftN_eq (by omega)
    simp only [ex_liftN, EqN_liftN, zero_liftN, ht1]
  have hex_inst : ∀ x k, (ex (EqN t zero)).inst x k = ex (EqN t zero) := fun x k => by
    have ht1 : t.inst x (k + 1) = t := closedN_inst_ge htCl (by omega)
    simp only [ex_inst, EqN_inst, zero_inst, ht1]
  refine Ev.elim (kr_ex_EqN_ty ht htT) heT (hexTy Γ) h ?_
  let Δ := conj (EvalT e.lift (.bvar 0)) (.app (kr [] [] (ex (EqN t zero))).lift (.bvar 0)) :: nat :: Γ
  have hv1 : Tm env Δ (.bvar 1) := by otype
  have hp : Thm env Δ (conj (EvalT e.lift.lift (.bvar 1)) (.app (kr [] [] (ex (EqN t zero))) (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ) .zero).cast (by simp only [VExpr.lift, conj_liftN, EvalT_liftN,
      app_liftN', bvar_liftN', kr_ex_EqN_liftN ht, Nat.reduceLT, Nat.reduceAdd, ite_false])
  have hkrv := Thm.conjE2 (EvalTTy (weakNat (weakNat heT)) hv1)
    (.app' (kr_ex_EqN_ty ht htT) hv1 rfl) hp
  let P : VExpr := .lam nat (ex (EqN t zero))
  have hPT : env.HasType Δ P predTy := .lam natTy (hexTy (nat :: Δ))
  have hP_liftN : ∀ n k, P.liftN n k = P := fun n k => by
    simp only [P, lam_liftN', nat_liftN, hex_liftN]
  have hP_inst : ∀ x k, P.inst x k = P := fun x k => by
    simp only [P, lam_inst', nat_inst, hex_inst]
  have hK_inst : ∀ x k, 4 ≤ k → ((kr [1] [truePred] (EqN t zero)).liftN 3 0).inst x k =
      (kr [1] [truePred] (EqN t zero)).liftN 3 0 := fun x k hk => by
    have hc := inst_liftN_ge (kr [1] [truePred] (EqN t zero)) x 3 0 (k - 3) (Nat.zero_le _)
    have heq : k - 3 + 3 = k := by omega
    rw [heq] at hc; rw [hc, kr_EqN_inst_ge ht (by omega)]
  have hkrv' : Thm env Δ (.app (.lam nat (.forallE predTy
        (all (imp (Ev (.app (.lam predTy truePred) (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev (.lam nat (.forallE nat
                  (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
                    (Ev (.lam nat (all (imp
                          (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                          (Ev (.bvar 8) (appT (.bvar 1) (.bvar 0))))))
                        (appT (.bvar 2) (.bvar 0)))))))
                    (.bvar 0))
                (Ev (.bvar 3) (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0))))))) (.bvar 1)) :=
    hkrv.cast (by rw [kr_ex_EqN_eq ht])
  have hExBodyT : env.HasType (nat :: Δ) (.forallE predTy
        (all (imp (Ev (.app (.lam predTy truePred) (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev (.lam nat (.forallE nat
                  (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
                    (Ev (.lam nat (all (imp
                          (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                          (Ev (.bvar 8) (appT (.bvar 1) (.bvar 0))))))
                        (appT (.bvar 2) (.bvar 0)))))))
                    (.bvar 0))
                (Ev (.bvar 3) (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0)))))) (.sort .zero) := by
    have hty := kr_ex_EqN_ty (Γ := Δ) ht htT
    rw [kr_ex_EqN_eq ht] at hty
    refine Obj.forallE_prop predTyTy (allTy (impTy ?_ ?_))
    · exact EvTy (.app' (.lam predTyTy truePredTy) (.bvar (by olookup : Lookup _ 1 predTy)) rfl) (.bvar .zero)
    · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
      · refine EvTy (.lam natTy (Obj.forallE_prop natTy (allTy (impTy ?_ ?_)))) (.bvar .zero)
        · exact EvTy (rzNatAppTy (.bvar (.succ .zero))) (.bvar .zero)
        · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
          · rw [kr_EqN_liftN_zero ht 3]
            exact EvTy (kr_EqN_ty (pureNat_liftN_zero ht 3) .zero (weakN_nat (htT _) (.zero [nat, nat, nat] rfl)) Obj.zeroTy) (.bvar .zero)
          · exact EvTy (.bvar (by olookup : Lookup _ 8 predTy)) (by otype)
      · exact EvTy (.bvar (by olookup : Lookup _ 3 predTy)) (by otype)
  have h1 : Thm env Δ (.forallE predTy
        (all (imp (Ev (.app (.lam predTy truePred) (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev (.lam nat (.forallE nat
                  (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
                    (Ev (.lam nat (all (imp
                          (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                          (Ev (.bvar 8) (appT (.bvar 1) (.bvar 0))))))
                        (appT (.bvar 2) (.bvar 0)))))))
                    (.bvar 0))
                (Ev (.bvar 3) (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 3) (.bvar 0)))))) :=
    ((Thm.app_lam_nat hExBodyT hv1).1 hkrv').cast (by
      simp only [forallE_inst', all_inst, imp_inst, Ev_inst, app_inst', lam_inst', appT_inst,
        bvar_inst', predTy_inst, truePred_inst, nat_inst, rzNat_inst]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceAdd, ite_true, ite_false, bvar_liftN',
        hK_inst _ 9 (by decide)])
  have h2 : Thm env Δ (all (imp (Ev (.app (.lam predTy truePred) P) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev (.lam nat (.forallE nat
                  (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
                    (Ev (.lam nat (all (imp
                          (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                          (Ev P (appT (.bvar 1) (.bvar 0))))))
                        (appT (.bvar 2) (.bvar 0)))))))
                    (.bvar 0))
                (Ev P (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0))))) :=
    (Thm.predAllE h1 hPT).cast (by
      simp only [all_inst, imp_inst, Ev_inst, app_inst', lam_inst', forallE_inst', appT_inst,
        bvar_inst', predTy_inst, truePred_inst, nat_inst, rzNat_inst]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false,
        hP_liftN, hK_inst _ 8 (by decide)])
  have h3 : Thm env Δ (imp (Ev (.app (.lam predTy truePred) P) (numT zeroCode))
          (Ev (.lam nat (all (imp
                (Ev (.lam nat (.forallE nat
                  (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
                    (Ev (.lam nat (all (imp
                          (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                          (Ev P (appT (.bvar 1) (.bvar 0))))))
                        (appT (.bvar 2) (.bvar 0)))))))
                    (.bvar 0))
                (Ev P (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 1) (numT zeroCode)))) :=
    (Thm.allE h2 (by otype : Tm env Δ (numT zeroCode))).cast (by
      simp only [imp_inst, Ev_inst, app_inst', lam_inst', forallE_inst', all_inst, appT_inst,
        bvar_inst', predTy_inst, truePred_inst, nat_inst, rzNat_inst, hP_inst]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false,
        liftN_zero, hK_inst _ 7 (by decide)])
  have hbetaP : env.IsDefEq Δ (.app (.lam predTy truePred) P) truePred predTy :=
    .beta truePredTy hPT
  have hcP : Thm env Δ (Ev (.app (.lam predTy truePred) P) (numT zeroCode)) :=
    let ⟨p, hp⟩ := Ev_truePred_of_eval (env := env) (Γ := Δ) (by otype) (by otype) EvalT_zero
    ⟨p, (Ev_defeq hbetaP (by otype)).symm.defeq hp⟩
  have h4 := Thm.mp h3 hcP
  have hHfnTy : ∀ Δ', env.HasType Δ' (.lam nat (.forallE nat
      (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
        (Ev (.lam nat (all (imp
              (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
              (Ev P (appT (.bvar 1) (.bvar 0))))))
            (appT (.bvar 2) (.bvar 0))))))) predTy := fun Δ' => by
    refine .lam natTy (Obj.forallE_prop natTy (allTy (impTy ?_ ?_)))
    · exact EvTy (rzNatAppTy (.bvar (.succ .zero))) (.bvar .zero)
    · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
      · rw [kr_EqN_liftN_zero ht 3]
        exact EvTy (kr_EqN_ty (pureNat_liftN_zero ht 3) .zero (weakN_nat (htT _) (.zero [nat, nat, nat] rfl)) Obj.zeroTy) (.bvar .zero)
      · exact EvTy (.lam natTy (hexTy _)) (by otype)
  have hP2Ty : ∀ Δ', env.HasType Δ' (.lam nat (all (imp
      (Ev (.lam nat (.forallE nat
        (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                (Ev P (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0)))))))
          (.bvar 0))
      (Ev P (appT (.bvar 1) (.bvar 0)))))) predTy := fun Δ' =>
    .lam natTy (allTy (impTy (EvTy (hHfnTy _) (.bvar .zero)) (EvTy (.lam natTy (hexTy _)) (by otype))))
  refine (Ev.elim (hP2Ty Δ) (by otype) (hexTy Δ) h4 ?_).cast (by simp only [VExpr.lift, hex_liftN])
  let Δ2 := conj (EvalT (appT (.bvar 1) (numT zeroCode)).lift (.bvar 0))
      (.app (VExpr.lam nat (all (imp
        (Ev (.lam nat (.forallE nat
          (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
            (Ev (.lam nat (all (imp
                  (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                  (Ev P (appT (.bvar 1) (.bvar 0))))))
                (appT (.bvar 2) (.bvar 0)))))))
            (.bvar 0))
        (Ev P (appT (.bvar 1) (.bvar 0)))))).lift (.bvar 0)) :: nat :: Δ
  have hK_lift : ∀ n k, 4 ≤ k → ((kr [1] [truePred] (EqN t zero)).liftN 3 0).liftN n k =
      (kr [1] [truePred] (EqN t zero)).liftN 3 0 := fun n k hk => by
    have hc := liftN_ge_comm (kr [1] [truePred] (EqN t zero)) 3 n 0 (k - 3) (Nat.zero_le _)
    have heq : k - 3 + 3 = k := by omega
    rw [heq] at hc; rw [hc, kr_EqN_liftN_ge ht (by omega)]
  have hp2 : Thm env Δ2 (conj (EvalT (appT (.bvar 3) (numT zeroCode)) (.bvar 1))
      (.app (.lam nat (all (imp
        (Ev (.lam nat (.forallE nat
          (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
            (Ev (.lam nat (all (imp
                  (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                  (Ev P (appT (.bvar 1) (.bvar 0))))))
                (appT (.bvar 2) (.bvar 0)))))))
            (.bvar 0))
        (Ev P (appT (.bvar 1) (.bvar 0)))))) (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ2) .zero).cast (by
      simp only [VExpr.lift, conj_liftN, EvalT_liftN, app_liftN', lam_liftN', forallE_liftN',
        all_liftN, imp_liftN, Ev_liftN, appT_liftN, bvar_liftN', nat_liftN, numT_liftN,
        rzNat_liftN, hP_liftN]
      simp only [Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false, hK_lift _ 7 (by decide)])
  have h4b := Thm.conjE2 (EvalTTy (by otype) (by otype)) (.app' (hP2Ty Δ2) (by otype) rfl) hp2
  have hP2BodyT : env.HasType (nat :: Δ2) (all (imp
      (Ev (.lam nat (.forallE nat
        (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                (Ev P (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0)))))))
          (.bvar 0))
      (Ev P (appT (.bvar 1) (.bvar 0))))) (.sort .zero) :=
    allTy (impTy (EvTy (hHfnTy _) (.bvar .zero)) (EvTy (.lam natTy (hexTy _)) (by otype)))
  have h4c : Thm env Δ2 (all (imp
      (Ev (.lam nat (.forallE nat
        (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                (Ev P (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0)))))))
          (.bvar 0))
      (Ev P (appT (.bvar 2) (.bvar 0))))) :=
    ((Thm.app_lam_nat hP2BodyT (by otype : Tm env Δ2 (.bvar 1))).1 h4b).cast (by
      simp only [all_inst, imp_inst, Ev_inst, lam_inst', forallE_inst', app_inst', appT_inst,
        bvar_inst', nat_inst, rzNat_inst, hP_inst]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceAdd, ite_true, ite_false, bvar_liftN',
        hK_inst _ 6 (by decide)])
  have h4d : Thm env Δ2 (imp
      (Ev (.lam nat (.forallE nat
        (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                (Ev P (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0)))))))
          const0_2)
      (Ev P (appT (.bvar 1) const0_2))) :=
    (Thm.allE h4c const0_2Ty).cast (by
      simp only [imp_inst, Ev_inst, lam_inst', forallE_inst', all_inst, app_inst', appT_inst,
        bvar_inst', nat_inst, rzNat_inst, hP_inst]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false,
        liftN_zero, hK_inst _ 5 (by decide)])
  have hcH : Thm env Δ2 (Ev (.lam nat (.forallE nat
      (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
        (Ev (.lam nat (all (imp
              (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
              (Ev P (appT (.bvar 1) (.bvar 0))))))
            (appT (.bvar 2) (.bvar 0))))))) const0_2) := by
    refine Ev.intro (hHfnTy Δ2) const0_2Ty const0_2Ty (EvalT_lam (by otype) const0Ty) ?_
    have hHBodyT : env.HasType (nat :: Δ2) (.forallE nat
        (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                (Ev P (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0)))))) (.sort .zero) := by
      refine Obj.forallE_prop natTy (allTy (impTy ?_ ?_))
      · exact EvTy (rzNatAppTy (.bvar (.succ .zero))) (.bvar .zero)
      · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
        · rw [kr_EqN_liftN_zero ht 3]
          exact EvTy (kr_EqN_ty (pureNat_liftN_zero ht 3) .zero (weakN_nat (htT _) (.zero [nat, nat, nat] rfl)) Obj.zeroTy) (.bvar .zero)
        · exact EvTy (.lam natTy (hexTy _)) (by otype)
    refine (Thm.app_lam_nat hHBodyT const0_2Ty).2 ?_
    refine (?_ : Thm env Δ2 (all (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
        (Ev (.lam nat (all (imp
              (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
              (Ev P (appT (.bvar 1) (.bvar 0))))))
            (appT const0_2 (.bvar 0))))))).cast (by
        unfold all
        simp only [forallE_inst', imp_inst, Ev_inst, app_inst', lam_inst', appT_inst, bvar_inst',
          nat_inst, rzNat_inst, hP_inst]
        simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false,
          const0_2_liftN, hK_inst _ 4 (by decide)])
    refine Thm.allI (Thm.allI (Thm.introH (EvTy (rzNatAppTy (.bvar (.succ .zero))) (.bvar .zero)) fun _ => ?_))
    let Δ3 := Ev (.app rzNat (.bvar 1)) (.bvar 0) :: nat :: nat :: Δ2
    have hK_3 : ((kr [1] [truePred] (EqN t zero)).liftN 3 0).liftN 1 2 =
        (kr [1] [truePred] (EqN t zero)).liftN 4 0 := by
      rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 2) (by omega : 2 ≤ 0 + 3)]
    have hK_4 : ((kr [1] [truePred] (EqN t zero)).liftN 4 0).inst const0 1 =
        (kr [1] [truePred] (EqN t zero)).liftN 3 0 := liftN_instN_drop _ const0 (by decide)
    have hInnerPTy' : env.HasType Δ3 (.lam nat (all (imp
        (Ev ((kr [1] [truePred] (EqN t zero)).liftN 4 0) (.bvar 0))
        (Ev P (appT (.bvar 1) (.bvar 0)))))) predTy := by
      refine .lam natTy (allTy (impTy ?_ ?_))
      · rw [kr_EqN_liftN_zero ht 4]
        exact EvTy (kr_EqN_ty (pureNat_liftN_zero ht 4) .zero (weakN_nat (htT _) (.zero [nat, nat, _, nat] rfl)) Obj.zeroTy) (.bvar .zero)
      · exact EvTy (.lam natTy (hexTy _)) (by otype)
    refine (Ev.intro hInnerPTy' (appTTy const0_2Ty (by otype : Tm env Δ3 (.bvar 1))) const0Ty
        (EvalT_const0_2_app (by otype : Tm env Δ3 (.bvar 1))) ?_).cast (by
      simp only [VExpr.lift, Ev_liftN, lam_liftN', all_liftN, imp_liftN, appT_liftN, bvar_liftN',
        nat_liftN, const0_2_liftN, hP_liftN]
      simp only [Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false, hK_3])
    have hInnerBodyT : env.HasType (nat :: Δ3) (all (imp
        (Ev ((kr [1] [truePred] (EqN t zero)).liftN 4 0) (.bvar 0))
        (Ev P (appT (.bvar 1) (.bvar 0))))) (.sort .zero) := by
      refine allTy (impTy ?_ ?_)
      · rw [kr_EqN_liftN_zero ht 4]
        exact EvTy (kr_EqN_ty (pureNat_liftN_zero ht 4) .zero (weakN_nat (htT _) (.zero [nat, nat, _, nat] rfl)) Obj.zeroTy) (.bvar .zero)
      · exact EvTy (.lam natTy (hexTy _)) (by otype)
    refine (Thm.app_lam_nat hInnerBodyT const0Ty).2 ?_
    refine (?_ : Thm env Δ3 (all (imp
        (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
        (Ev P (appT const0 (.bvar 0)))))).cast (by
      simp only [all_inst, imp_inst, Ev_inst, appT_inst, bvar_inst', hP_inst]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false,
        const0_liftN, hK_4])
    refine Thm.allI ?_
    have hK3T : env.HasType (nat :: Δ3) ((kr [1] [truePred] (EqN t zero)).liftN 3 0) predTy := by
      rw [kr_EqN_liftN_zero ht 3]
      exact kr_EqN_ty (pureNat_liftN_zero ht 3) .zero (weakN_nat (htT _) (.zero [nat, _, nat] rfl)) Obj.zeroTy
    refine Thm.introH (EvTy hK3T (.bvar .zero)) fun hEqEv => ?_
    let Δ4 := Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0) :: nat :: Δ3
    have ht4 : PureNat (List.replicate 4 1 ++ [1]) (t.liftN 4 0) := pureNat_liftN_zero ht 4
    have ht4T : Tm env Δ4 (t.liftN 4 0) := weakN_nat (htT _) (.zero [_, nat, _, nat] rfl)
    have hEqEv' : Thm env Δ4 (Ev (kr (List.replicate 4 1 ++ [1]) [] (EqN (t.liftN 4 0) zero)) (.bvar 1)) :=
      hEqEv.cast (by
        rw [← kr_EqN_liftN_zero ht 4]
        simp only [VExpr.lift, Ev_liftN, bvar_liftN', Nat.reduceLT, Nat.reduceAdd, ite_false]
        rw [VExpr.liftN_liftN])
    have hteq : Thm env Δ4 (t.liftN 4 0 =ₒ zero) :=
      Ev_kr_EqN_elim ht4 .zero ht4T Obj.zeroTy (by otype) hEqEv'
    have hex_res : Thm env Δ4 (ex (EqN t zero)) := by
      refine Thm.exI (EqNTy (htT Δ4) Obj.zeroTy) (by otype : Tm env Δ4 (.bvar 4)) ?_
      exact hteq.cast (by simp only [EqN_inst, zero_inst, closedN1_inst_bvar htCl 4])
    refine (Ev.intro (.lam natTy (hexTy (nat :: Δ4)))
        (appTTy const0Ty (by otype : Tm env Δ4 (.bvar 1)))
        (by otype : Tm env Δ4 (numT zeroCode))
        (EvalT_const0_app (by otype : Tm env Δ4 (.bvar 1))) ?_).cast (by
      dsimp only [P]
      simp only [VExpr.lift, Ev_liftN, appT_liftN, bvar_liftN', const0_liftN, lam_liftN',
        nat_liftN, hex_liftN, Nat.reduceLT, Nat.reduceAdd, ite_false])
    exact (Thm.app_lam_nat (hexTy (nat :: Δ4)) (by otype : Tm env Δ4 (numT zeroCode))).2
      (hex_res.cast (by simp only [hex_inst]))
  have h5 := Thm.mp h4d hcH
  refine (Ev.elim (.lam natTy (hexTy (nat :: Δ2))) (appTTy (by otype : Tm env Δ2 (.bvar 1)) const0_2Ty)
      (hexTy Δ2) h5 ?_).cast (by simp only [VExpr.lift, hex_liftN])
  let Δ5 := conj (EvalT (appT (.bvar 1) const0_2).lift (.bvar 0)) (.app P.lift (.bvar 0)) :: nat :: Δ2
  have hp5 : Thm env Δ5 (conj (EvalT (appT (.bvar 3) const0_2) (.bvar 1)) (.app P (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ5) .zero).cast (by
      simp only [VExpr.lift, conj_liftN, EvalT_liftN, app_liftN', appT_liftN, bvar_liftN',
        const0_2_liftN, hP_liftN, Nat.reduceLT, Nat.reduceAdd, ite_false])
  have hPv := Thm.conjE2 (EvalTTy (appTTy (by otype : Tm env Δ5 (.bvar 3)) const0_2Ty) (by otype))
    (.app' (.lam natTy (hexTy (nat :: Δ5))) (by otype) rfl) hp5
  exact ((Thm.app_lam_nat (hexTy (nat :: Δ5)) (by otype : Tm env Δ5 (.bvar 1))).1 hPv).cast
    (by simp only [VExpr.lift, hex_inst, hex_liftN])

private theorem litT_liftN' {x : VExpr} {n k : Nat} : (litT x).liftN n k = litT (x.liftN n k) := by
  simp only [litT, obj_simp]

private theorem Ev_kr_ex_EqN_intro_step {t : VExpr}
    (ht : PureNat [1] t) (htT : ∀ Δ, Tm env (nat :: Δ) t)
    (hx3 : Tm env Γ (.bvar 6)) (hch3 : Tm env Γ (.bvar 1))
    (hP3 : env.HasType Γ (.bvar 4) predTy)
    (htx3 : Thm env Γ (t.liftN 6 0 =ₒ zero))
    (ht6T : Tm env Γ (t.liftN 6 0))
    (hch' : Thm env Γ (Ev (.lam nat (.forallE nat
        (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                (Ev (.bvar 9) (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0))))))) (.bvar 1))) :
    Thm env Γ (Ev (.bvar 4) (appT (appT (.bvar 1) (litT (.bvar 6))) id2)) := by
  have hK_inst : ∀ x k, 4 ≤ k → ((kr [1] [truePred] (EqN t zero)).liftN 3 0).inst x k =
      (kr [1] [truePred] (EqN t zero)).liftN 3 0 := fun x k hk => by
    have hc := inst_liftN_ge (kr [1] [truePred] (EqN t zero)) x 3 0 (k - 3) (Nat.zero_le _)
    have heq : k - 3 + 3 = k := by omega
    rw [heq] at hc; rw [hc, kr_EqN_inst_ge ht (by omega)]
  have hK_lift : ∀ n k, 4 ≤ k → ((kr [1] [truePred] (EqN t zero)).liftN 3 0).liftN n k =
      (kr [1] [truePred] (EqN t zero)).liftN 3 0 := fun n k hk => by
    have hc := liftN_ge_comm (kr [1] [truePred] (EqN t zero)) 3 n 0 (k - 3) (Nat.zero_le _)
    have heq : k - 3 + 3 = k := by omega
    rw [heq] at hc; rw [hc, kr_EqN_liftN_ge ht (by omega)]
  have hHfn3Ty : env.HasType Γ (.lam nat (.forallE nat
        (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                (Ev (.bvar 9) (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0))))))) predTy := by
    refine .lam natTy (Obj.forallE_prop natTy (allTy (impTy ?_ ?_)))
    · exact EvTy (rzNatAppTy (.bvar (.succ .zero))) (.bvar .zero)
    · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
      · rw [kr_EqN_liftN_zero ht 3]
        exact EvTy (kr_EqN_ty (pureNat_liftN_zero ht 3) .zero (weakN_nat (htT _) (.zero [nat, nat, nat] rfl)) Obj.zeroTy) (.bvar .zero)
      · exact EvTy (hP3.weakN (.zero [nat, nat, nat, nat, nat] rfl)) (by otype)
  refine Ev.elim hHfn3Ty hch3 (EvTy hP3 (appTTy (appTTy hch3 (by otype)) id2Ty)) hch' ?_
  let Δ4 := conj (EvalT (VExpr.bvar 1).lift (.bvar 0))
      (.app (VExpr.lam nat (.forallE nat
        (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                (Ev (.bvar 9) (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0))))))).lift (.bvar 0)) :: nat :: Γ
  have hP4 : env.HasType Δ4 (.bvar 6) predTy := hP3.weakN (.zero [_, nat] rfl)
  have hx4 : Tm env Δ4 (.bvar 8) := weakNat (weakNat hx3)
  have hch4 : Tm env Δ4 (.bvar 3) := weakNat (weakNat hch3)
  have hp4 : Thm env Δ4 (conj (EvalT (.bvar 3) (.bvar 1))
      (.app (.lam nat (.forallE nat
        (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                (Ev (.bvar 11) (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0))))))) (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ4) .zero).cast (by
      simp only [VExpr.lift, conj_liftN, EvalT_liftN, app_liftN', lam_liftN', forallE_liftN',
        all_liftN, imp_liftN, Ev_liftN, appT_liftN, bvar_liftN', nat_liftN, rzNat_liftN]
      simp only [Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false, hK_lift _ 5 (by decide)])
  have hHfn4BodyT : env.HasType (nat :: Δ4) (.forallE nat
        (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                (Ev (.bvar 11) (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0)))))) (.sort .zero) := by
    refine Obj.forallE_prop natTy (allTy (impTy ?_ ?_))
    · exact EvTy (rzNatAppTy (.bvar (.succ .zero))) (.bvar .zero)
    · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
      · rw [kr_EqN_liftN_zero ht 3]
        exact EvTy (kr_EqN_ty (pureNat_liftN_zero ht 3) .zero (weakN_nat (htT _) (.zero [nat, nat, nat] rfl)) Obj.zeroTy) (.bvar .zero)
      · exact EvTy (hP4.weakN (.zero [nat, nat, nat, nat, nat] rfl)) (by otype)
  have hev_ch := Thm.conjE1 (EvalTTy hch4 (by otype : Tm env Δ4 (.bvar 1)))
    (.app' (.lam natTy hHfn4BodyT) (by otype) rfl) hp4
  have h4a := Thm.conjE2 (EvalTTy hch4 (by otype : Tm env Δ4 (.bvar 1)))
    (.app' (.lam natTy hHfn4BodyT) (by otype) rfl) hp4
  have h4b : Thm env Δ4 (all (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
        (Ev (.lam nat (all (imp
              (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
              (Ev (.bvar 10) (appT (.bvar 1) (.bvar 0))))))
            (appT (.bvar 3) (.bvar 0)))))) :=
    ((Thm.app_lam_nat hHfn4BodyT (by otype : Tm env Δ4 (.bvar 1))).1 h4a).cast (by
      unfold all
      simp only [forallE_inst', imp_inst, Ev_inst, app_inst', lam_inst', appT_inst, bvar_inst',
        nat_inst, rzNat_inst]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false,
        bvar_liftN', hK_inst _ 4 (by decide)])
  have hK_inst8 : ((kr [1] [truePred] (EqN t zero)).liftN 3 0).inst (.bvar 8) 3 =
      (kr [1] [truePred] (EqN t zero)).liftN 11 0 := by
    have h1 := inst_liftN_ge (kr [1] [truePred] (EqN t zero)) (.bvar 8) 3 0 0 (Nat.zero_le _)
    have h0 : (0 + 3 : Nat) = 3 := rfl
    rw [h0] at h1
    have hinst : (kr [1] [truePred] (EqN t zero)).inst (.bvar 8) 0 =
        (kr [1] [truePred] (EqN t zero)).liftN 8 0 := by
      rw [kr_EqN_eq ht .zero]
      simp only [lam_inst', forallE_inst', all_inst, imp_inst, Ev_inst, app_inst', appT_inst,
        bvar_inst', nat_inst, relTy_inst, rz_predTy_inst,
        lam_liftN', forallE_liftN', all_liftN, imp_liftN, Ev_liftN, app_liftN', appT_liftN,
        bvar_liftN', nat_liftN, relTy_liftN, rz_predTy_liftN]
      simp only [Nat.reduceLT, Nat.reduceAdd, ite_true]
      have ht5 : (t.liftN 5 0).inst (.bvar 8) 5 = (t.liftN 5 0).liftN 8 5 := by
        have ha := inst_liftN_ge t (.bvar 8) 5 0 0 (Nat.zero_le _)
        have hb := liftN_ge_comm t 5 8 0 0 (Nat.zero_le _)
        rw [show (0 + 5 : Nat) = 5 from rfl] at ha hb
        rw [ha, hb, closedN1_inst_bvar ht.closedN 8]
      have h05 : (zero.liftN 5 0).inst (.bvar 8) 5 = (zero.liftN 5 0).liftN 8 5 := by
        simp only [zero_liftN, zero_inst]
      rw [ht5, h05]
    rw [h1, hinst, VExpr.liftN_liftN]
  have h4c : Thm env Δ4 (all (imp (Ev (.app rzNat (.bvar 9)) (.bvar 0))
        (Ev (.lam nat (all (imp
              (Ev ((kr [1] [truePred] (EqN t zero)).liftN 11 0) (.bvar 0))
              (Ev (.bvar 9) (appT (.bvar 1) (.bvar 0))))))
            (appT (.bvar 2) (.bvar 0))))) :=
    (Thm.allE h4b hx4).cast (by
      simp only [all_inst, imp_inst, Ev_inst, app_inst', lam_inst', appT_inst, bvar_inst',
        nat_inst, rzNat_inst]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false,
        bvar_liftN', hK_inst8])
  have hK_drop : ((kr [1] [truePred] (EqN t zero)).liftN 11 0).inst (litT (.bvar 8)) 2 =
      (kr [1] [truePred] (EqN t zero)).liftN 10 0 := liftN_instN_drop _ (litT (.bvar 8)) (by decide)
  have h4d : Thm env Δ4 (imp (Ev (.app rzNat (.bvar 8)) (litT (.bvar 8)))
        (Ev (.lam nat (all (imp
              (Ev ((kr [1] [truePred] (EqN t zero)).liftN 10 0) (.bvar 0))
              (Ev (.bvar 8) (appT (.bvar 1) (.bvar 0))))))
            (appT (.bvar 1) (litT (.bvar 8))))) :=
    (Thm.allE h4c (by otype : Tm env Δ4 (litT (.bvar 8)))).cast (by
      simp only [imp_inst, Ev_inst, app_inst', lam_inst', all_inst, appT_inst, bvar_inst',
        nat_inst, rzNat_inst]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false,
        liftN_zero, hK_drop])
  have h4e : Thm env Δ4 (Ev (.lam nat (all (imp
        (Ev ((kr [1] [truePred] (EqN t zero)).liftN 10 0) (.bvar 0))
        (Ev (.bvar 8) (appT (.bvar 1) (.bvar 0))))))
      (appT (.bvar 1) (litT (.bvar 8)))) :=
    Thm.mp h4d (Ev_litT hx4)
  have hInner4Ty : env.HasType Δ4 (.lam nat (all (imp
        (Ev ((kr [1] [truePred] (EqN t zero)).liftN 10 0) (.bvar 0))
        (Ev (.bvar 8) (appT (.bvar 1) (.bvar 0)))))) predTy := by
    refine .lam natTy (allTy (impTy ?_ ?_))
    · rw [kr_EqN_liftN_zero ht 10]
      have ht10T : Tm env (nat :: nat :: Δ4) (t.liftN 10 0) := by
        have h : Tm env (nat :: nat :: Δ4) ((t.liftN 6 0).liftN 4 0) :=
          weakN_nat ht6T (.zero [nat, nat, _, nat] rfl)
        rwa [VExpr.liftN_liftN] at h
      exact EvTy (kr_EqN_ty (pureNat_liftN_zero ht 10) .zero ht10T Obj.zeroTy) (.bvar .zero)
    · exact EvTy (hP4.weakN (.zero [nat, nat] rfl)) (by otype)
  have h4f : Thm env Δ4 (Ev (.lam nat (all (imp
        (Ev ((kr [1] [truePred] (EqN t zero)).liftN 10 0) (.bvar 0))
        (Ev (.bvar 8) (appT (.bvar 1) (.bvar 0))))))
      (appT (.bvar 3) (litT (.bvar 8)))) :=
    Ev_app_left hInner4Ty hch4 (by otype : Tm env Δ4 (.bvar 1))
      (by otype : Tm env Δ4 (litT (.bvar 8))) hev_ch h4e
  refine (Ev.elim hInner4Ty (appTTy hch4 (by otype : Tm env Δ4 (litT (.bvar 8))))
      (EvTy hP4 (appTTy (appTTy hch4 (by otype : Tm env Δ4 (litT (.bvar 8)))) id2Ty)) h4f ?_).cast (by
    simp only [VExpr.lift, Ev_liftN, appT_liftN, litT_liftN', id2_liftN, bvar_liftN',
      Nat.reduceLT, Nat.reduceAdd, ite_false])
  let Δ5 := conj (EvalT (appT (.bvar 3) (litT (.bvar 8))).lift (.bvar 0))
      (.app (VExpr.lam nat (all (imp
        (Ev ((kr [1] [truePred] (EqN t zero)).liftN 10 0) (.bvar 0))
        (Ev (.bvar 8) (appT (.bvar 1) (.bvar 0)))))).lift (.bvar 0)) :: nat :: Δ4
  have hP5 : env.HasType Δ5 (.bvar 8) predTy := hP4.weakN (.zero [_, nat] rfl)
  have hx5 : Tm env Δ5 (.bvar 10) := weakNat (weakNat hx4)
  have hch5 : Tm env Δ5 (.bvar 5) := weakNat (weakNat hch4)
  have hK_12 : (((kr [1] [truePred] (EqN t zero)).liftN 10 0).liftN 1 2).liftN 1 2 =
      (kr [1] [truePred] (EqN t zero)).liftN 12 0 := by
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 2) (by omega : 2 ≤ 0 + 10)]
    rw [VExpr.liftN'_liftN' (by omega : 0 ≤ 2) (by omega : 2 ≤ 0 + 11)]
  have hp5 : Thm env Δ5 (conj (EvalT (appT (.bvar 5) (litT (.bvar 10))) (.bvar 1))
      (.app (.lam nat (all (imp
        (Ev ((kr [1] [truePred] (EqN t zero)).liftN 12 0) (.bvar 0))
        (Ev (.bvar 10) (appT (.bvar 1) (.bvar 0)))))) (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ5) .zero).cast (by
      simp only [VExpr.lift, conj_liftN, EvalT_liftN, app_liftN', lam_liftN', all_liftN,
        imp_liftN, Ev_liftN, appT_liftN, litT_liftN', bvar_liftN', nat_liftN]
      simp only [Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false, hK_12])
  have hInner5BodyT : env.HasType (nat :: Δ5) (all (imp
        (Ev ((kr [1] [truePred] (EqN t zero)).liftN 12 0) (.bvar 0))
        (Ev (.bvar 10) (appT (.bvar 1) (.bvar 0))))) (.sort .zero) := by
    refine allTy (impTy ?_ ?_)
    · rw [kr_EqN_liftN_zero ht 12]
      have ht12T : Tm env (nat :: nat :: Δ5) (t.liftN 12 0) := by
        have h : Tm env (nat :: nat :: Δ5) ((t.liftN 6 0).liftN 6 0) :=
          weakN_nat ht6T (.zero [nat, nat, _, nat, _, nat] rfl)
        rwa [VExpr.liftN_liftN] at h
      exact EvTy (kr_EqN_ty (pureNat_liftN_zero ht 12) .zero ht12T Obj.zeroTy) (.bvar .zero)
    · exact EvTy (hP5.weakN (.zero [nat, nat] rfl)) (by otype)
  have hev5 := Thm.conjE1 (EvalTTy (appTTy hch5 (by otype : Tm env Δ5 (litT (.bvar 10)))) (by otype))
    (.app' (.lam natTy hInner5BodyT) (by otype) rfl) hp5
  have h5a := Thm.conjE2 (EvalTTy (appTTy hch5 (by otype : Tm env Δ5 (litT (.bvar 10)))) (by otype))
    (.app' (.lam natTy hInner5BodyT) (by otype) rfl) hp5
  have hK_11 : ((kr [1] [truePred] (EqN t zero)).liftN 12 0).inst (.bvar 1) 1 =
      (kr [1] [truePred] (EqN t zero)).liftN 11 0 := liftN_instN_drop _ (.bvar 1) (by decide)
  have h5b : Thm env Δ5 (all (imp
        (Ev ((kr [1] [truePred] (EqN t zero)).liftN 11 0) (.bvar 0))
        (Ev (.bvar 9) (appT (.bvar 2) (.bvar 0))))) :=
    ((Thm.app_lam_nat hInner5BodyT (by otype : Tm env Δ5 (.bvar 1))).1 h5a).cast (by
      simp only [all_inst, imp_inst, Ev_inst, appT_inst, bvar_inst']
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false,
        bvar_liftN', hK_11])
  have hK_10 : ((kr [1] [truePred] (EqN t zero)).liftN 11 0).inst id2 0 =
      (kr [1] [truePred] (EqN t zero)).liftN 10 0 := liftN_instN_drop _ id2 (by decide)
  have h5c : Thm env Δ5 (imp (Ev ((kr [1] [truePred] (EqN t zero)).liftN 10 0) id2)
        (Ev (.bvar 8) (appT (.bvar 1) id2))) :=
    (Thm.allE h5b id2Ty).cast (by
      simp only [imp_inst, Ev_inst, appT_inst, bvar_inst']
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
        liftN_zero, hK_10])
  have htx5 : Thm env Δ5 (t.liftN 10 0 =ₒ zero) :=
    htx3.weak.weak.weak.weak.cast (by
      simp only [VExpr.lift, EqN_liftN, zero_liftN]
      simp only [liftN_add_k])
  have ht10T : Tm env Δ5 (t.liftN 10 0) := by
    have h : Tm env Δ5 ((t.liftN 6 0).liftN 4 0) :=
      weakN_nat ht6T (.zero [_, nat, _, nat] rfl)
    rwa [VExpr.liftN_liftN] at h
  have hid2Ev : Thm env Δ5 (Ev ((kr [1] [truePred] (EqN t zero)).liftN 10 0) id2) := by
    rw [kr_EqN_liftN_zero ht 10]
    exact Ev_kr_EqN_intro (pureNat_liftN_zero ht 10) .zero ht10T Obj.zeroTy htx5
  have h5d : Thm env Δ5 (Ev (.bvar 8) (appT (.bvar 1) id2)) := Thm.mp h5c hid2Ev
  exact (Ev_app_left hP5 (appTTy hch5 (by otype : Tm env Δ5 (litT (.bvar 10))))
      (by otype : Tm env Δ5 (.bvar 1)) id2Ty hev5 h5d).cast (by
    simp only [VExpr.lift, Ev_liftN, appT_liftN, litT_liftN', id2_liftN, bvar_liftN',
      Nat.reduceLT, Nat.reduceAdd, ite_false])

/-- `∃ x, t(x) = 0 → ∃ r, Ev (kr (∃ x, t(x) = 0)) r` for any `PureNat [1] t`. -/
theorem Ev_kr_ex_EqN_intro {t : VExpr}
    (ht : PureNat [1] t) (htT : ∀ Δ, Tm env (nat :: Δ) t)
    (h : Thm env Γ (ex (EqN t zero))) :
    Thm env Γ (ex (Ev (kr [] [] (ex (EqN t zero))) (.bvar 0))) := by
  have hexEvTy : ∀ Δ, env.HasType Δ (ex (Ev (kr [] [] (ex (EqN t zero))) (.bvar 0))) (.sort .zero) :=
    fun Δ => exTy (EvTy (kr_ex_EqN_ty ht htT) (.bvar .zero))
  have hexEv_liftN : ∀ n k, (ex (Ev (kr [] [] (ex (EqN t zero))) (.bvar 0))).liftN n k =
      ex (Ev (kr [] [] (ex (EqN t zero))) (.bvar 0)) := fun n k => by
    simp only [ex_liftN, Ev_liftN, bvar_liftN', kr_ex_EqN_liftN ht, Nat.zero_lt_succ, ite_true]
  refine Thm.exE (hexEvTy Γ) h (Thm.introH (EqNTy (htT Γ) Obj.zeroTy) fun htx_raw => ?_)
  let Δ := EqN t zero :: nat :: Γ
  have hx : Tm env Δ (.bvar 1) := by otype
  have htx : Thm env Δ (t.lift =ₒ zero) :=
    htx_raw.cast (by simp only [VExpr.lift, EqN_liftN, zero_liftN])
  refine (Thm.exI (EvTy (kr_ex_EqN_ty ht htT) (.bvar .zero)) (exWitnessTTy hx) ?_).cast
    (by simp only [VExpr.lift, hexEv_liftN])
  refine (?_ : Thm env Δ (Ev (kr [] [] (ex (EqN t zero))) (exWitnessT (.bvar 1)))).cast
    (by simp only [Ev_inst, kr_ex_EqN_inst ht, bvar_inst', Nat.reduceLT, ite_false, ite_true, liftN_zero])
  refine Ev.intro (kr_ex_EqN_ty ht htT) (exWitnessTTy hx) (exWitnessTTy hx)
    (EvalT_lam (by otype) (exWitnessBodyTy hx)) ?_
  rw [kr_ex_EqN_eq ht]
  have hK_inst : ∀ x k, 4 ≤ k → ((kr [1] [truePred] (EqN t zero)).liftN 3 0).inst x k =
      (kr [1] [truePred] (EqN t zero)).liftN 3 0 := fun x k hk => by
    have hc := inst_liftN_ge (kr [1] [truePred] (EqN t zero)) x 3 0 (k - 3) (Nat.zero_le _)
    have heq : k - 3 + 3 = k := by omega
    rw [heq] at hc; rw [hc, kr_EqN_inst_ge ht (by omega)]
  have hK_lift : ∀ n k, 4 ≤ k → ((kr [1] [truePred] (EqN t zero)).liftN 3 0).liftN n k =
      (kr [1] [truePred] (EqN t zero)).liftN 3 0 := fun n k hk => by
    have hc := liftN_ge_comm (kr [1] [truePred] (EqN t zero)) 3 n 0 (k - 3) (Nat.zero_le _)
    have heq : k - 3 + 3 = k := by omega
    rw [heq] at hc; rw [hc, kr_EqN_liftN_ge ht (by omega)]
  have hExBodyT : env.HasType (nat :: Δ) (.forallE predTy
        (all (imp (Ev (.app (.lam predTy truePred) (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev (.lam nat (.forallE nat
                  (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
                    (Ev (.lam nat (all (imp
                          (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                          (Ev (.bvar 8) (appT (.bvar 1) (.bvar 0))))))
                        (appT (.bvar 2) (.bvar 0)))))))
                    (.bvar 0))
                (Ev (.bvar 3) (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0)))))) (.sort .zero) := by
    refine Obj.forallE_prop predTyTy (allTy (impTy ?_ ?_))
    · exact EvTy (.app' (.lam predTyTy truePredTy) (.bvar (by olookup : Lookup _ 1 predTy)) rfl) (.bvar .zero)
    · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
      · refine EvTy (.lam natTy (Obj.forallE_prop natTy (allTy (impTy ?_ ?_)))) (.bvar .zero)
        · exact EvTy (rzNatAppTy (.bvar (.succ .zero))) (.bvar .zero)
        · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
          · rw [kr_EqN_liftN_zero ht 3]
            exact EvTy (kr_EqN_ty (pureNat_liftN_zero ht 3) .zero (weakN_nat (htT _) (.zero [nat, nat, nat] rfl)) Obj.zeroTy) (.bvar .zero)
          · exact EvTy (.bvar (by olookup : Lookup _ 8 predTy)) (by otype)
      · exact EvTy (.bvar (by olookup : Lookup _ 3 predTy)) (by otype)
  refine (Thm.app_lam_nat hExBodyT (exWitnessTTy hx)).2 ?_
  refine (?_ : Thm env Δ (.forallE predTy
        (all (imp (Ev (.app (.lam predTy truePred) (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev (.lam nat (.forallE nat
                  (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
                    (Ev (.lam nat (all (imp
                          (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                          (Ev (.bvar 8) (appT (.bvar 1) (.bvar 0))))))
                        (appT (.bvar 2) (.bvar 0)))))))
                    (.bvar 0))
                (Ev (.bvar 3) (appT (.bvar 1) (.bvar 0))))))
              (appT (exWitnessT (.bvar 3)) (.bvar 0))))))).cast (by
      simp only [forallE_inst', all_inst, imp_inst, Ev_inst, app_inst', lam_inst', appT_inst,
        bvar_inst', predTy_inst, truePred_inst, nat_inst, rzNat_inst]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceAdd, ite_true, ite_false,
        exWitnessT_liftN, bvar_liftN', hK_inst _ 9 (by decide)])
  refine Thm.predAllI (Thm.allI ?_)
  refine Thm.introH (EvTy (.app' (.lam predTyTy truePredTy) (.bvar (by olookup : Lookup _ 1 predTy)) rfl) (.bvar .zero)) fun _ => ?_
  let Δ2 := Ev (.app (.lam predTy truePred) (.bvar 1)) (.bvar 0) :: nat :: predTy :: Δ
  have hx2 : Tm env Δ2 (.bvar 4) := by otype
  have hMidTy : env.HasType Δ2 (.lam nat (all (imp
        (Ev (.lam nat (.forallE nat
          (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
            (Ev (.lam nat (all (imp
                  (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                  (Ev (.bvar 9) (appT (.bvar 1) (.bvar 0))))))
                (appT (.bvar 2) (.bvar 0)))))))
            (.bvar 0))
        (Ev (.bvar 4) (appT (.bvar 1) (.bvar 0)))))) predTy := by
    refine .lam natTy (allTy (impTy ?_ ?_))
    · refine EvTy (.lam natTy (Obj.forallE_prop natTy (allTy (impTy ?_ ?_)))) (.bvar .zero)
      · exact EvTy (rzNatAppTy (.bvar (.succ .zero))) (.bvar .zero)
      · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
        · rw [kr_EqN_liftN_zero ht 3]
          exact EvTy (kr_EqN_ty (pureNat_liftN_zero ht 3) .zero (weakN_nat (htT _) (.zero [nat, nat, nat] rfl)) Obj.zeroTy) (.bvar .zero)
        · exact EvTy (.bvar (by olookup : Lookup _ 9 predTy)) (by otype)
    · exact EvTy (.bvar (by olookup : Lookup _ 4 predTy)) (by otype)
  refine (Ev.intro hMidTy (appTTy (exWitnessTTy hx2) (by otype : Tm env Δ2 (.bvar 1)))
      (exWitnessBodyTy hx2) (EvalT_exWitnessT_app1 hx2 (by otype : Tm env Δ2 (.bvar 1))) ?_).cast (by
    simp only [VExpr.lift, Ev_liftN, lam_liftN', all_liftN, imp_liftN, forallE_liftN', app_liftN',
      appT_liftN, bvar_liftN', nat_liftN, rzNat_liftN, exWitnessT_liftN]
    simp only [Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false, hK_lift _ 7 (by decide)])
  have hMidBodyT : env.HasType (nat :: Δ2) (all (imp
        (Ev (.lam nat (.forallE nat
          (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
            (Ev (.lam nat (all (imp
                  (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                  (Ev (.bvar 9) (appT (.bvar 1) (.bvar 0))))))
                (appT (.bvar 2) (.bvar 0)))))))
            (.bvar 0))
        (Ev (.bvar 4) (appT (.bvar 1) (.bvar 0))))) (.sort .zero) := by
    refine allTy (impTy ?_ ?_)
    · refine EvTy (.lam natTy (Obj.forallE_prop natTy (allTy (impTy ?_ ?_)))) (.bvar .zero)
      · exact EvTy (rzNatAppTy (.bvar (.succ .zero))) (.bvar .zero)
      · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
        · rw [kr_EqN_liftN_zero ht 3]
          exact EvTy (kr_EqN_ty (pureNat_liftN_zero ht 3) .zero (weakN_nat (htT _) (.zero [nat, nat, nat] rfl)) Obj.zeroTy) (.bvar .zero)
        · exact EvTy (.bvar (by olookup : Lookup _ 9 predTy)) (by otype)
    · exact EvTy (.bvar (by olookup : Lookup _ 4 predTy)) (by otype)
  refine (Thm.app_lam_nat hMidBodyT (exWitnessBodyTy hx2)).2 ?_
  refine (?_ : Thm env Δ2 (all (imp
        (Ev (.lam nat (.forallE nat
          (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
            (Ev (.lam nat (all (imp
                  (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                  (Ev (.bvar 8) (appT (.bvar 1) (.bvar 0))))))
                (appT (.bvar 2) (.bvar 0)))))))
            (.bvar 0))
        (Ev (.bvar 3) (appT (exWitnessBody (.bvar 5)) (.bvar 0)))))).cast (by
      simp only [all_inst, imp_inst, Ev_inst, lam_inst', forallE_inst', app_inst', appT_inst,
        bvar_inst', nat_inst, rzNat_inst]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false,
        exWitnessBody_liftN, bvar_liftN', hK_inst _ 6 (by decide)])
  refine Thm.allI ?_
  have hHfn2Ty : env.HasType (nat :: Δ2) (.lam nat (.forallE nat
        (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                (Ev (.bvar 8) (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0))))))) predTy := by
    refine .lam natTy (Obj.forallE_prop natTy (allTy (impTy ?_ ?_)))
    · exact EvTy (rzNatAppTy (.bvar (.succ .zero))) (.bvar .zero)
    · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
      · rw [kr_EqN_liftN_zero ht 3]
        exact EvTy (kr_EqN_ty (pureNat_liftN_zero ht 3) .zero (weakN_nat (htT _) (.zero [nat, nat, nat] rfl)) Obj.zeroTy) (.bvar .zero)
      · exact EvTy (.bvar (by olookup : Lookup _ 8 predTy)) (by otype)
  refine Thm.introH (EvTy hHfn2Ty (.bvar .zero)) fun hch => ?_
  let Δ3 := Ev (.lam nat (.forallE nat
        (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                (Ev (.bvar 8) (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0))))))) (.bvar 0) :: nat :: Δ2
  have hx3 : Tm env Δ3 (.bvar 6) := by otype
  have hch3 : Tm env Δ3 (.bvar 1) := by otype
  have hP3 : env.HasType Δ3 (.bvar 4) predTy := .bvar (by olookup)
  refine (Ev_exWitnessBody_app hP3 hx3 hch3 ?_).cast (by
    simp only [VExpr.lift, Ev_liftN, appT_liftN, exWitnessBody_liftN, bvar_liftN',
      Nat.reduceLT, Nat.reduceAdd, ite_false])
  have hch' : Thm env Δ3 (Ev (.lam nat (.forallE nat
        (all (imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev ((kr [1] [truePred] (EqN t zero)).liftN 3 0) (.bvar 0))
                (Ev (.bvar 9) (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0))))))) (.bvar 1)) :=
    hch.cast (by
      simp only [VExpr.lift, Ev_liftN, lam_liftN', forallE_liftN', all_liftN, imp_liftN,
        app_liftN', appT_liftN, bvar_liftN', nat_liftN, rzNat_liftN]
      simp only [Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false, hK_lift _ 5 (by decide)])
  have htx3 : Thm env Δ3 (t.liftN 6 0 =ₒ zero) :=
    htx.weak.weak.weak.weak.weak.cast (by
      simp only [VExpr.lift, EqN_liftN, zero_liftN]
      simp only [liftN_add_k])
  have ht6T : Tm env Δ3 (t.liftN 6 0) := weakN_nat (htT Γ) (.zero [_, nat, _, nat, predTy, _] rfl)
  exact Ev_kr_ex_EqN_intro_step ht htT hx3 hch3 hP3 htx3 ht6T hch'

private theorem pureNat_bchk_falseS :
    PureNat [1] (prf (bchkT natT) (numT (encExpr falseS)) (.bvar 0)) := by
  refine pureNat_ev (bchkT natT) [numT (encExpr falseS), .bvar 0] [1] ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact pureNat_numT _ _
  · exact .bvar rfl

private theorem tm_bchk_falseS (Δ : List VExpr) :
    Tm env (nat :: Δ) (prf (bchkT natT) (numT (encExpr falseS)) (.bvar 0)) := by
  unfold prf; otype

theorem kr_BProvN_falseS_ty : env.HasType Γ (kr [] [] (BProvN falseS)) predTy := by
  unfold BProvN ProvC
  exact kr_ex_EqN_ty pureNat_bchk_falseS tm_bchk_falseS

theorem kr_BProvN_falseS_liftN {n k : Nat} :
    (kr [] [] (BProvN falseS)).liftN n k = kr [] [] (BProvN falseS) := by
  unfold BProvN ProvC
  exact kr_ex_EqN_liftN pureNat_bchk_falseS

theorem kr_BProvN_falseS_inst {x : VExpr} {k : Nat} :
    (kr [] [] (BProvN falseS)).inst x k = kr [] [] (BProvN falseS) := by
  unfold BProvN ProvC
  exact kr_ex_EqN_inst pureNat_bchk_falseS

theorem Ev_kr_BProvN_falseS_elim {e : VExpr} (heT : Tm env Γ e)
    (h : Thm env Γ (Ev (kr [] [] (BProvN falseS)) e)) : Thm env Γ (BProvN falseS) := by
  unfold BProvN ProvC at h ⊢
  exact Ev_kr_ex_EqN_elim pureNat_bchk_falseS tm_bchk_falseS heT h

theorem Ev_kr_BProvN_falseS_intro (h : Thm env Γ (BProvN falseS)) :
    Thm env Γ (ex (Ev (kr [] [] (BProvN falseS)) (.bvar 0))) := by
  unfold BProvN ProvC at h ⊢
  exact Ev_kr_ex_EqN_intro pureNat_bchk_falseS tm_bchk_falseS h

/-- `kr` on closed implication `imp P Q` when `flevel [] P = 1` and `flevel [] Q = 1`. -/
theorem kr_imp_eq {P Q : VExpr}
    (hQc : Q.ClosedN)
    (hP1 : flevel [] P = 1) (hQ1 : flevel [] Q = 1)
    (hPl : ∀ n k, (kr [] [] P).liftN n k = kr [] [] P)
    (hQl : ∀ n k, (kr [] [] Q).liftN n k = kr [] [] Q)
    (hQi : ∀ x k, (kr [] [] Q).inst x k = kr [] [] Q) :
    kr [] [] (imp P Q) =
      .lam nat (all (imp (Ev (kr [] [] P) (.bvar 0))
        (Ev (kr [] [] Q) (appT (.bvar 1) (.bvar 0))))) := by
  have hImp : imp P Q = .forallE P Q := by
    unfold imp; rw [show Q.lift = Q from hQc.liftN_eq (Nat.zero_le _)]
  rw [hImp, kr_forallE]; dsimp only
  have hQ1' : flevel [0] Q = 1 := by rw [flevel_closed hQc, hQ1]
  rw [hP1]; simp only [Nat.sub_self, hQ1', Nat.le_refl, Nat.reduceEqDiff, ite_true, ite_false]
  rw [liftList, List.map_nil, kr_closed hQc [0] [truePred]]
  simp only [VExpr.lift, hPl, hQl, hQi]

theorem kr_imp_ty {P Q : VExpr}
    (hQc : Q.ClosedN) (hP1 : flevel [] P = 1) (hQ1 : flevel [] Q = 1)
    (hPl : ∀ n k, (kr [] [] P).liftN n k = kr [] [] P)
    (hQl : ∀ n k, (kr [] [] Q).liftN n k = kr [] [] Q)
    (hQi : ∀ x k, (kr [] [] Q).inst x k = kr [] [] Q)
    (hPT : ∀ Δ, env.HasType Δ (kr [] [] P) predTy)
    (hQT : ∀ Δ, env.HasType Δ (kr [] [] Q) predTy) :
    env.HasType Γ (kr [] [] (imp P Q)) predTy := by
  rw [kr_imp_eq hQc hP1 hQ1 hPl hQl hQi]
  exact .lam natTy (allTy (impTy (EvTy (hPT _) (.bvar .zero)) (EvTy (hQT _) (by otype))))

theorem kr_imp_liftN {P Q : VExpr}
    (hQc : Q.ClosedN) (hP1 : flevel [] P = 1) (hQ1 : flevel [] Q = 1)
    (hPl : ∀ n k, (kr [] [] P).liftN n k = kr [] [] P)
    (hQl : ∀ n k, (kr [] [] Q).liftN n k = kr [] [] Q)
    (hQi : ∀ x k, (kr [] [] Q).inst x k = kr [] [] Q) {n k : Nat} :
    (kr [] [] (imp P Q)).liftN n k = kr [] [] (imp P Q) := by
  rw [kr_imp_eq hQc hP1 hQ1 hPl hQl hQi]
  have h0 : 0 < k + 1 + 1 := by omega
  have h1 : 1 < k + 1 + 1 := by omega
  simp only [lam_liftN', all_liftN, imp_liftN, Ev_liftN, appT_liftN, bvar_liftN', nat_liftN, hPl, hQl]
  simp only [h0, h1, ite_true]

theorem kr_imp_inst {P Q x : VExpr}
    (hQc : Q.ClosedN) (hP1 : flevel [] P = 1) (hQ1 : flevel [] Q = 1)
    (hPl : ∀ n k, (kr [] [] P).liftN n k = kr [] [] P)
    (hQl : ∀ n k, (kr [] [] Q).liftN n k = kr [] [] Q)
    (hQi : ∀ x k, (kr [] [] Q).inst x k = kr [] [] Q)
    (hPi : ∀ x k, (kr [] [] P).inst x k = kr [] [] P) {k : Nat} :
    (kr [] [] (imp P Q)).inst x k = kr [] [] (imp P Q) := by
  rw [kr_imp_eq hQc hP1 hQ1 hPl hQl hQi]
  have h0 : 0 < k + 1 + 1 := by omega
  have h1 : 1 < k + 1 + 1 := by omega
  simp only [lam_inst', all_inst, imp_inst, Ev_inst, appT_inst, bvar_inst', nat_inst, hPi, hQi]
  simp only [h0, h1, ite_true]

/-- Modus ponens under `Ev` for closed implications `imp P Q`. -/
theorem Ev_kr_imp_elim {P Q e r : VExpr}
    (hQc : Q.ClosedN) (hP1 : flevel [] P = 1) (hQ1 : flevel [] Q = 1)
    (hPl : ∀ n k, (kr [] [] P).liftN n k = kr [] [] P)
    (hQl : ∀ n k, (kr [] [] Q).liftN n k = kr [] [] Q)
    (hQi : ∀ x k, (kr [] [] Q).inst x k = kr [] [] Q)
    (hPi : ∀ x k, (kr [] [] P).inst x k = kr [] [] P)
    (hPT : ∀ Δ, env.HasType Δ (kr [] [] P) predTy)
    (hQT : ∀ Δ, env.HasType Δ (kr [] [] Q) predTy)
    (heT : Tm env Γ e) (hrT : Tm env Γ r)
    (he : Thm env Γ (Ev (kr [] [] (imp P Q)) e))
    (hr : Thm env Γ (Ev (kr [] [] P) r)) :
    Thm env Γ (Ev (kr [] [] Q) (appT e r)) := by
  refine Ev.elim (kr_imp_ty hQc hP1 hQ1 hPl hQl hQi hPT hQT) heT
      (EvTy (hQT Γ) (appTTy heT hrT)) he ?_
  let Δ := conj (EvalT e.lift (.bvar 0)) (.app (kr [] [] (imp P Q)).lift (.bvar 0)) :: nat :: Γ
  have hv : Tm env Δ (.bvar 1) := by otype
  have he' : Tm env Δ e.lift.lift := weakNat (weakNat heT)
  have hr' : Tm env Δ r.lift.lift := weakNat (weakNat hrT)
  have hp : Thm env Δ (conj (EvalT e.lift.lift (.bvar 1)) (.app (kr [] [] (imp P Q)) (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ) .zero).cast (by
      simp only [VExpr.lift, conj_liftN, EvalT_liftN, app_liftN', bvar_liftN',
        kr_imp_liftN hQc hP1 hQ1 hPl hQl hQi, Nat.reduceLT, Nat.reduceAdd, ite_false])
  have hev := Thm.conjE1 (EvalTTy he' hv) (.app' (kr_imp_ty hQc hP1 hQ1 hPl hQl hQi hPT hQT) hv rfl) hp
  have hkrv := Thm.conjE2 (EvalTTy he' hv) (.app' (kr_imp_ty hQc hP1 hQ1 hPl hQl hQi hPT hQT) hv rfl) hp
  have hkrv' : Thm env Δ (.app (.lam nat (all (imp (Ev (kr [] [] P) (.bvar 0))
      (Ev (kr [] [] Q) (appT (.bvar 1) (.bvar 0)))))) (.bvar 1)) :=
    hkrv.cast (by rw [kr_imp_eq hQc hP1 hQ1 hPl hQl hQi])
  have hBodyT : env.HasType (nat :: Δ) (all (imp (Ev (kr [] [] P) (.bvar 0))
      (Ev (kr [] [] Q) (appT (.bvar 1) (.bvar 0))))) (.sort .zero) :=
    allTy (impTy (EvTy (hPT _) (.bvar .zero)) (EvTy (hQT _) (by otype)))
  have h1 : Thm env Δ (all (imp (Ev (kr [] [] P) (.bvar 0))
      (Ev (kr [] [] Q) (appT (.bvar 2) (.bvar 0))))) :=
    ((Thm.app_lam_nat hBodyT hv).1 hkrv').cast (by
      simp only [all_inst, imp_inst, Ev_inst, appT_inst, bvar_inst', hPi, hQi]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceAdd, ite_true, ite_false, bvar_liftN'])
  have h2 : Thm env Δ (imp (Ev (kr [] [] P) r.lift.lift) (Ev (kr [] [] Q) (appT (.bvar 1) r.lift.lift))) :=
    (Thm.allE h1 hr').cast (by
      simp only [imp_inst, Ev_inst, appT_inst, bvar_inst', hPi, hQi]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, liftN_zero])
  have hr2 : Thm env Δ (Ev (kr [] [] P) r.lift.lift) :=
    hr.weak.weak.cast (by simp only [VExpr.lift, Ev_liftN, hPl])
  have h3 := Thm.mp h2 hr2
  exact (Ev_app_left (hQT Δ) he' hv hr' hev h3).cast (by simp only [VExpr.lift, Ev_liftN, appT_liftN, hQl])

/-- Soundness of realizability for `¬BProvN ⊥`. -/
theorem Ev_kr_neg_BProvN_falseS_elim {e : VExpr} (heT : Tm env Γ e)
    (h : Thm env Γ (Ev (kr [] [] (neg (BProvN falseS))) e)) :
    Thm env Γ (neg (BProvN falseS)) := by
  have hFc : falseS.ClosedN := ⟨trivial, Nat.zero_lt_succ 0⟩
  have hB1 : flevel [] (BProvN falseS) = 1 := rfl
  have hF1 : flevel [] falseS = 1 := rfl
  have hFl : ∀ n k, (kr [] [] falseS).liftN n k = kr [] [] falseS := fun _ _ => kr_falseS_liftN
  have hFi : ∀ x k, (kr [] [] falseS).inst x k = kr [] [] falseS := fun x k => by
    rw [kr_falseS_eq]
    have h0 : 0 < k + 1 + 1 + 1 := by omega
    have h1 : 1 < k + 1 + 1 + 1 := by omega
    have h2 : 2 < k + 1 + 1 + 1 := by omega
    simp only [lam_inst', forallE_inst', all_inst, imp_inst, Ev_inst, app_inst', appT_inst,
      bvar_inst', nat_inst, predTy_inst, truePred_inst]
    simp only [h0, h1, h2, ite_true]
  refine Thm.introH (by unfold BProvN ProvC prf; otype) fun hb => ?_
  let Δ := BProvN falseS :: Γ
  have hb' : Thm env Δ (BProvN falseS) := hb.cast (by simp only [VExpr.lift, BProvN_liftN])
  have hex : Thm env Δ (ex (Ev (kr [] [] (BProvN falseS)) (.bvar 0))) := Ev_kr_BProvN_falseS_intro hb'
  refine (Thm.exE falseTy hex ?_).cast (by simp only [VExpr.lift, falseS_liftN])
  refine Thm.introH (EvTy kr_BProvN_falseS_ty (.bvar .zero)) fun hr => ?_
  let Δ2 := Ev (kr [] [] (BProvN falseS)) (.bvar 0) :: nat :: Δ
  have he2 : Thm env Δ2 (Ev (kr [] [] (neg (BProvN falseS))) e.lift.lift.lift) :=
    h.weak.weak.weak.cast (by
      unfold neg
      simp only [VExpr.lift, Ev_liftN,
        kr_imp_liftN hFc hB1 hF1 (fun _ _ => kr_BProvN_falseS_liftN) hFl hFi])
  have hr2 : Thm env Δ2 (Ev (kr [] [] (BProvN falseS)) (.bvar 1)) :=
    hr.cast (by simp only [VExpr.lift, Ev_liftN, kr_BProvN_falseS_liftN, bvar_liftN',
      Nat.reduceLT, Nat.reduceAdd, ite_false])
  have hFev : Thm env Δ2 (Ev (kr [] [] falseS) (appT e.lift.lift.lift (.bvar 1))) :=
    Ev_kr_imp_elim hFc hB1 hF1 (fun _ _ => kr_BProvN_falseS_liftN) hFl hFi
      (fun _ _ => kr_BProvN_falseS_inst) (fun _ => kr_BProvN_falseS_ty) (fun _ => kr_falseS_ty)
      (weakNat (weakNat (weakNat heT))) (by otype) he2 hr2
  exact (Ev_kr_falseS_elim (by otype) hFev).cast (by simp only [VExpr.lift, falseS_liftN])

/-- `kr` on closed disjunction `disj P Q` when `flevel [] P = 1` and `flevel [] Q = 1`. -/
theorem kr_disj_eq {P Q : VExpr}
    (hPc : P.ClosedN) (hQc : Q.ClosedN)
    (hP1 : flevel [] P = 1) (hQ1 : flevel [] Q = 1)
    (hPl : ∀ n k, (kr [] [] P).liftN n k = kr [] [] P)
    (hQl : ∀ n k, (kr [] [] Q).liftN n k = kr [] [] Q)
    (hQi : ∀ x k, (kr [] [] Q).inst x k = kr [] [] Q) :
    kr [] [] (disj P Q) =
      .lam nat (.forallE predTy
        (all (imp (Ev (.app (.lam predTy truePred) (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev (.lam nat (all (imp (Ev (kr [] [] P) (.bvar 0))
                  (Ev (.bvar 5) (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
                (Ev (.lam nat (all (imp
                      (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0))
                        (Ev (.bvar 7) (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
                      (Ev (.bvar 5) (appT (.bvar 1) (.bvar 0))))))
                    (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0)))))) := by
  have hP0 : P.lift = P := hPc.liftN_eq (Nat.zero_le _)
  have hQ0 : Q.lift = Q := hQc.liftN_eq (Nat.zero_le _)
  have hDisjDef : disj P Q =
      .forallE (.sort .zero) (.forallE (.forallE P (.bvar 1)) (.forallE (.forallE Q (.bvar 2)) (.bvar 2))) := by
    unfold disj imp
    simp only [VExpr.lift, forallE_liftN', bvar_liftN',
      hPc.liftN_eq (Nat.zero_le _), hQc.liftN_eq (Nat.zero_le _), Nat.reduceLT, Nat.reduceAdd, ite_false]
  rw [hDisjDef]
  have hstepP : kr [1] [truePred] (.forallE P (.bvar 1)) =
      .lam nat (all (imp (Ev (kr [] [] P) (.bvar 0)) (Ev (.bvar 2) (appT (.bvar 1) (.bvar 0))))) := by
    rw [kr_forallE]; dsimp only
    have hfP : flevel [1] P = 1 := by rw [flevel_closed hPc, hP1]
    have hfB : flevel [0, 1] (.bvar 1) = 1 := rfl
    rw [hfP]; simp only [Nat.sub_self, hfB, Nat.le_refl, Nat.reduceEqDiff, ite_true, ite_false]
    rw [kr_closed hPc [1] [truePred], kr_bvar]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.reduceEqDiff, ite_false,
      VExpr.lift, hPl, bvar_inst', bvar_liftN', Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd]
  have hstepQ : kr [0, 1] [truePred, truePred] (.forallE Q (.bvar 2)) =
      .lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev (.bvar 3) (appT (.bvar 1) (.bvar 0))))) := by
    rw [kr_forallE]; dsimp only
    have hfQ : flevel [0, 1] Q = 1 := by rw [flevel_closed hQc, hQ1]
    have hfB : flevel [0, 0, 1] (.bvar 2) = 1 := rfl
    rw [hfQ]; simp only [Nat.sub_self, hfB, Nat.le_refl, Nat.reduceEqDiff, ite_true, ite_false]
    rw [kr_closed hQc [0, 1] [truePred, truePred], kr_bvar]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.reduceEqDiff, ite_false,
      VExpr.lift, hQl, bvar_inst', bvar_liftN', Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd]
  have hstepR : kr [0, 1] [truePred, truePred] (.forallE (.forallE Q (.bvar 2)) (.bvar 2)) =
      .lam nat (all (imp
        (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev (.bvar 5) (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
        (Ev (.bvar 3) (appT (.bvar 1) (.bvar 0))))) := by
    rw [kr_forallE]; dsimp only
    have hfD : flevel [0, 1] (.forallE Q (.bvar 2)) = 1 := by simp only [flevel]; rfl
    have hfB : flevel [0, 0, 1] (.bvar 2) = 1 := rfl
    rw [hfD]; simp only [Nat.sub_self, hfB, Nat.le_refl, Nat.reduceEqDiff, ite_true, ite_false]
    rw [hstepQ, kr_bvar]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.reduceEqDiff, ite_false]
    simp only [VExpr.lift, lam_liftN', all_liftN, imp_liftN, Ev_liftN, appT_liftN, bvar_liftN',
      bvar_inst', nat_liftN, hQl]
    simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false]
    simp only [bvar_liftN', Nat.reduceLT, Nat.reduceAdd, ite_false]
  have hstepBody : kr [1] [truePred] (.forallE (.forallE P (.bvar 1)) (.forallE (.forallE Q (.bvar 2)) (.bvar 2))) =
      .lam nat (all (imp
        (Ev (.lam nat (all (imp (Ev (kr [] [] P) (.bvar 0)) (Ev (.bvar 4) (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
        (Ev (.lam nat (all (imp
              (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev (.bvar 6) (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
              (Ev (.bvar 4) (appT (.bvar 1) (.bvar 0)))))) (appT (.bvar 1) (.bvar 0))))) := by
    rw [kr_forallE]; dsimp only
    have hfD : flevel [1] (.forallE P (.bvar 1)) = 1 := by simp only [flevel]; rfl
    have hfB : flevel [0, 1] (.forallE (.forallE Q (.bvar 2)) (.bvar 2)) = 1 := by simp only [flevel]; rfl
    rw [hfD]; simp only [Nat.sub_self, hfB, Nat.le_refl, Nat.reduceEqDiff, ite_true, ite_false]
    rw [liftList, List.map_cons, List.map_nil, truePred_liftN, hstepP, hstepR]
    simp only [VExpr.lift, lam_liftN', all_liftN, imp_liftN, Ev_liftN, appT_liftN, bvar_liftN',
      nat_liftN, lam_inst', all_inst, imp_inst, Ev_inst, appT_inst, bvar_inst', nat_inst, hPl, hQl, hQi]
    simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false]
    simp only [bvar_liftN', Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false]
  rw [kr_forallE]; dsimp only
  have hfS : flevel [] (.sort .zero) = 2 := rfl
  have hfBody : flevel [1] (.forallE (.forallE P (.bvar 1)) (.forallE (.forallE Q (.bvar 2)) (.bvar 2))) = 1 := by
    simp only [flevel]; rfl
  rw [hfS]; simp only [Nat.reduceSub, hfBody, Nat.reduceEqDiff, show ¬(2 ≤ 1) by decide, ite_false, ite_true]
  have hkrS : kr [] [] (.sort .zero) = predTy := by rw [kr_sort]; rfl
  have hrzS : rz [] [] (.sort .zero) = .lam predTy truePred := by rw [rz_sort]
  rw [hkrS, hrzS, liftList, List.map_nil, hstepBody]
  simp only [VExpr.lift, lam_liftN', all_liftN, imp_liftN, Ev_liftN, appT_liftN, bvar_liftN',
    nat_liftN, predTy_liftN, truePred_liftN, hPl, hQl]
  simp only [Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false]

theorem kr_disj_ty {P Q : VExpr}
    (hPc : P.ClosedN) (hQc : Q.ClosedN) (hP1 : flevel [] P = 1) (hQ1 : flevel [] Q = 1)
    (hPl : ∀ n k, (kr [] [] P).liftN n k = kr [] [] P)
    (hQl : ∀ n k, (kr [] [] Q).liftN n k = kr [] [] Q)
    (hQi : ∀ x k, (kr [] [] Q).inst x k = kr [] [] Q)
    (hPT : ∀ Δ, env.HasType Δ (kr [] [] P) predTy)
    (hQT : ∀ Δ, env.HasType Δ (kr [] [] Q) predTy) :
    env.HasType Γ (kr [] [] (disj P Q)) predTy := by
  rw [kr_disj_eq hPc hQc hP1 hQ1 hPl hQl hQi]
  refine .lam natTy (Obj.forallE_prop predTyTy (allTy (impTy ?_ ?_)))
  · exact EvTy (.app' (.lam predTyTy truePredTy) (.bvar (by olookup : Lookup _ 1 predTy)) rfl) (.bvar .zero)
  · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
    · exact EvTy (.lam natTy (allTy (impTy (EvTy (hPT _) (.bvar .zero))
        (EvTy (.bvar (by olookup : Lookup _ 5 predTy)) (by otype))))) (.bvar .zero)
    · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
      · exact EvTy (.lam natTy (allTy (impTy (EvTy (hQT _) (.bvar .zero))
          (EvTy (.bvar (by olookup : Lookup _ 7 predTy)) (by otype))))) (.bvar .zero)
      · exact EvTy (.bvar (by olookup : Lookup _ 5 predTy)) (by otype)

theorem kr_disj_liftN {P Q : VExpr}
    (hPc : P.ClosedN) (hQc : Q.ClosedN) (hP1 : flevel [] P = 1) (hQ1 : flevel [] Q = 1)
    (hPl : ∀ n k, (kr [] [] P).liftN n k = kr [] [] P)
    (hQl : ∀ n k, (kr [] [] Q).liftN n k = kr [] [] Q)
    (hQi : ∀ x k, (kr [] [] Q).inst x k = kr [] [] Q) {n k : Nat} :
    (kr [] [] (disj P Q)).liftN n k = kr [] [] (disj P Q) := by
  rw [kr_disj_eq hPc hQc hP1 hQ1 hPl hQl hQi]
  have h0_3 : 0 < k + 1 + 1 + 1 := by omega
  have h1_3 : 1 < k + 1 + 1 + 1 := by omega
  have h2_3 : 2 < k + 1 + 1 + 1 := by omega
  have h0_5 : 0 < k + 1 + 1 + 1 + 1 + 1 := by omega
  have h1_5 : 1 < k + 1 + 1 + 1 + 1 + 1 := by omega
  have h0_7 : 0 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h1_7 : 1 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h5_7 : 5 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h0_9 : 0 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h1_9 : 1 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h7_9 : 7 < k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  simp only [lam_liftN', forallE_liftN', all_liftN, imp_liftN, Ev_liftN, app_liftN', appT_liftN,
    bvar_liftN', nat_liftN, predTy_liftN, truePred_liftN, hPl, hQl]
  simp only [h0_3, h1_3, h2_3, h0_5, h1_5, h0_7, h1_7, h5_7, h0_9, h1_9, h7_9, ite_true]

/-- Realizability elimination for closed disjunction `disj P Q` evaluated at value branches `f, g`. -/
theorem Ev_kr_disj_elim {P Q R e f g : VExpr}
    (hPc : P.ClosedN) (hQc : Q.ClosedN) (hP1 : flevel [] P = 1) (hQ1 : flevel [] Q = 1)
    (hPl : ∀ n k, (kr [] [] P).liftN n k = kr [] [] P)
    (hQl : ∀ n k, (kr [] [] Q).liftN n k = kr [] [] Q)
    (hPi : ∀ x k, (kr [] [] P).inst x k = kr [] [] P)
    (hQi : ∀ x k, (kr [] [] Q).inst x k = kr [] [] Q)
    (hPT : ∀ Δ, env.HasType Δ (kr [] [] P) predTy)
    (hQT : ∀ Δ, env.HasType Δ (kr [] [] Q) predTy)
    (hRT : ∀ Δ, env.HasType Δ R predTy)
    (hRl : ∀ n k, R.liftN n k = R) (hRi : ∀ x k, R.inst x k = R)
    (heT : Tm env Γ e) (hfT : Tm env Γ f) (hgT : Tm env Γ g)
    (hfl : ∀ n k, f.liftN n k = f)
    (hgl : ∀ n k, g.liftN n k = g)
    (hfVal : ∀ Δ, Thm env Δ (EvalT f f)) (hgVal : ∀ Δ, Thm env Δ (EvalT g g))
    (he : Thm env Γ (Ev (kr [] [] (disj P Q)) e))
    (hf : ∀ Δ, Thm env Δ (all (imp (Ev (kr [] [] P) (.bvar 0)) (Ev R (appT f (.bvar 0))))))
    (hg : ∀ Δ, Thm env Δ (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev R (appT g (.bvar 0)))))) :
    Thm env Γ (Ev R (appT (appT (appT e (numT zeroCode)) f) g)) := by
  have hQ3Ty : ∀ Δ, env.HasType Δ (.lam nat (all (imp
      (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
      (Ev R (appT (.bvar 1) (.bvar 0)))))) predTy := fun Δ =>
    .lam natTy (allTy (impTy
      (EvTy (.lam natTy (allTy (impTy (EvTy (hQT _) (.bvar .zero)) (EvTy (hRT _) (by otype))))) (.bvar .zero))
      (EvTy (hRT _) (by otype))))
  have hP2Ty : ∀ Δ, env.HasType Δ (.lam nat (all (imp
      (Ev (.lam nat (all (imp (Ev (kr [] [] P) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
      (Ev (.lam nat (all (imp
            (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
            (Ev R (appT (.bvar 1) (.bvar 0))))))
          (appT (.bvar 1) (.bvar 0)))))) predTy := fun Δ =>
    .lam natTy (allTy (impTy
      (EvTy (.lam natTy (allTy (impTy (EvTy (hPT _) (.bvar .zero)) (EvTy (hRT _) (by otype))))) (.bvar .zero))
      (EvTy (hQ3Ty _) (by otype))))
  refine Ev.elim (kr_disj_ty hPc hQc hP1 hQ1 hPl hQl hQi hPT hQT) heT
      (EvTy (hRT Γ) (appTTy (appTTy (appTTy heT (by otype : Tm env Γ (numT zeroCode))) hfT) hgT)) he ?_
  let Δ := conj (EvalT e.lift (.bvar 0)) (.app (kr [] [] (disj P Q)).lift (.bvar 0)) :: nat :: Γ
  have hv1 : Tm env Δ (.bvar 1) := by otype
  have he1 : Tm env Δ e.lift.lift := weakNat (weakNat heT)
  have hf1 : Tm env Δ f := by
    have h : Tm env Δ f.lift.lift := weakNat (weakNat hfT)
    simpa only [VExpr.lift, hfl] using h
  have hg1 : Tm env Δ g := by
    have h : Tm env Δ g.lift.lift := weakNat (weakNat hgT)
    simpa only [VExpr.lift, hgl] using h
  have hp1 : Thm env Δ (conj (EvalT e.lift.lift (.bvar 1)) (.app (kr [] [] (disj P Q)) (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ) .zero).cast (by
      simp only [VExpr.lift, conj_liftN, EvalT_liftN, app_liftN', bvar_liftN',
        kr_disj_liftN hPc hQc hP1 hQ1 hPl hQl hQi, Nat.reduceLT, Nat.reduceAdd, ite_false])
  have hev1 := Thm.conjE1 (EvalTTy he1 hv1) (.app' (kr_disj_ty hPc hQc hP1 hQ1 hPl hQl hQi hPT hQT) hv1 rfl) hp1
  have hkrv1 := Thm.conjE2 (EvalTTy he1 hv1) (.app' (kr_disj_ty hPc hQc hP1 hQ1 hPl hQl hQi hPT hQT) hv1 rfl) hp1
  have hDisjBodyT : env.HasType (nat :: Δ) (.forallE predTy
        (all (imp (Ev (.app (.lam predTy truePred) (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev (.lam nat (all (imp (Ev (kr [] [] P) (.bvar 0))
                  (Ev (.bvar 5) (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
                (Ev (.lam nat (all (imp
                      (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0))
                        (Ev (.bvar 7) (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
                      (Ev (.bvar 5) (appT (.bvar 1) (.bvar 0))))))
                    (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0)))))) (.sort .zero) := by
    refine Obj.forallE_prop predTyTy (allTy (impTy ?_ ?_))
    · exact EvTy (.app' (.lam predTyTy truePredTy) (.bvar (by olookup : Lookup _ 1 predTy)) rfl) (.bvar .zero)
    · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
      · exact EvTy (.lam natTy (allTy (impTy (EvTy (hPT _) (.bvar .zero))
          (EvTy (.bvar (by olookup : Lookup _ 5 predTy)) (by otype))))) (.bvar .zero)
      · refine EvTy (.lam natTy (allTy (impTy ?_ ?_))) (by otype)
        · exact EvTy (.lam natTy (allTy (impTy (EvTy (hQT _) (.bvar .zero))
            (EvTy (.bvar (by olookup : Lookup _ 7 predTy)) (by otype))))) (.bvar .zero)
        · exact EvTy (.bvar (by olookup : Lookup _ 5 predTy)) (by otype)
  have hkrv1' : Thm env Δ (.app (.lam nat (.forallE predTy
        (all (imp (Ev (.app (.lam predTy truePred) (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev (.lam nat (all (imp (Ev (kr [] [] P) (.bvar 0))
                  (Ev (.bvar 5) (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
                (Ev (.lam nat (all (imp
                      (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0))
                        (Ev (.bvar 7) (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
                      (Ev (.bvar 5) (appT (.bvar 1) (.bvar 0))))))
                    (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0))))))) (.bvar 1)) :=
    hkrv1.cast (by rw [kr_disj_eq hPc hQc hP1 hQ1 hPl hQl hQi])
  have h1a : Thm env Δ (.forallE predTy
        (all (imp (Ev (.app (.lam predTy truePred) (.bvar 1)) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev (.lam nat (all (imp (Ev (kr [] [] P) (.bvar 0))
                  (Ev (.bvar 5) (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
                (Ev (.lam nat (all (imp
                      (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0))
                        (Ev (.bvar 7) (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
                      (Ev (.bvar 5) (appT (.bvar 1) (.bvar 0))))))
                    (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 3) (.bvar 0)))))) :=
    ((Thm.app_lam_nat hDisjBodyT hv1).1 hkrv1').cast (by
      simp only [forallE_inst', all_inst, imp_inst, Ev_inst, app_inst', lam_inst', appT_inst,
        bvar_inst', predTy_inst, truePred_inst, nat_inst, hPi, hQi]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceAdd, ite_true, ite_false, bvar_liftN'])
  have h1b : Thm env Δ (all (imp (Ev (.app (.lam predTy truePred) R) (.bvar 0))
          (Ev (.lam nat (all (imp
                (Ev (.lam nat (all (imp (Ev (kr [] [] P) (.bvar 0))
                  (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
                (Ev (.lam nat (all (imp
                      (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0))
                        (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
                      (Ev R (appT (.bvar 1) (.bvar 0))))))
                    (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 2) (.bvar 0))))) :=
    (Thm.predAllE h1a (hRT Δ)).cast (by
      simp only [all_inst, imp_inst, Ev_inst, app_inst', lam_inst', appT_inst, bvar_inst',
        predTy_inst, truePred_inst, nat_inst, hPi, hQi]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false, hRl])
  have h1c : Thm env Δ (imp (Ev (.app (.lam predTy truePred) R) (numT zeroCode))
          (Ev (.lam nat (all (imp
                (Ev (.lam nat (all (imp (Ev (kr [] [] P) (.bvar 0))
                  (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
                (Ev (.lam nat (all (imp
                      (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0))
                        (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
                      (Ev R (appT (.bvar 1) (.bvar 0))))))
                    (appT (.bvar 1) (.bvar 0))))))
              (appT (.bvar 1) (numT zeroCode)))) :=
    (Thm.allE h1b (by otype : Tm env Δ (numT zeroCode))).cast (by
      simp only [imp_inst, Ev_inst, app_inst', lam_inst', all_inst, appT_inst, bvar_inst',
        predTy_inst, truePred_inst, nat_inst, hPi, hQi, hRi]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false, liftN_zero])
  have hbetaR : env.IsDefEq Δ (.app (.lam predTy truePred) R) truePred predTy := .beta truePredTy (hRT Δ)
  have hcR : Thm env Δ (Ev (.app (.lam predTy truePred) R) (numT zeroCode)) :=
    let ⟨p, hp⟩ := Ev_truePred_of_eval (env := env) (Γ := Δ) (by otype) (by otype) EvalT_zero
    ⟨p, (Ev_defeq hbetaR (by otype)).symm.defeq hp⟩
  have h1d := Thm.mp h1c hcR
  have h1e := Ev_app_left (hP2Ty Δ) he1 hv1 (by otype : Tm env Δ (numT zeroCode)) hev1 h1d
  refine (Ev.elim (hP2Ty Δ) (appTTy he1 (by otype : Tm env Δ (numT zeroCode)))
      (EvTy (hRT Δ) (appTTy (appTTy (appTTy he1 (by otype : Tm env Δ (numT zeroCode))) hf1) hg1)) h1e ?_).cast (by
    simp only [VExpr.lift, Ev_liftN, appT_liftN, numT_liftN, hRl, hfl, hgl])
  let Δ2 := conj (EvalT (appT e.lift.lift (numT zeroCode)).lift (.bvar 0))
      (.app (VExpr.lam nat (all (imp
        (Ev (.lam nat (all (imp (Ev (kr [] [] P) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
        (Ev (.lam nat (all (imp
              (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
              (Ev R (appT (.bvar 1) (.bvar 0))))))
            (appT (.bvar 1) (.bvar 0)))))).lift (.bvar 0)) :: nat :: Δ
  have hv2 : Tm env Δ2 (.bvar 1) := by otype
  have he2 : Tm env Δ2 (e.liftN 4 0) := weakN_nat heT (.zero [_, _, _, _] rfl)
  have hf2 : Tm env Δ2 f := by
    have h : Tm env Δ2 f.lift.lift := weakNat (weakNat hf1)
    simpa only [VExpr.lift, hfl] using h
  have hg2 : Tm env Δ2 g := by
    have h : Tm env Δ2 g.lift.lift := weakNat (weakNat hg1)
    simpa only [VExpr.lift, hgl] using h
  have hp2 : Thm env Δ2 (conj (EvalT (appT (e.liftN 4 0) (numT zeroCode)) (.bvar 1))
      (.app (.lam nat (all (imp
        (Ev (.lam nat (all (imp (Ev (kr [] [] P) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
        (Ev (.lam nat (all (imp
              (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
              (Ev R (appT (.bvar 1) (.bvar 0))))))
            (appT (.bvar 1) (.bvar 0)))))) (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ2) .zero).cast (by
      simp only [VExpr.lift, conj_liftN, EvalT_liftN, app_liftN', lam_liftN', all_liftN,
        imp_liftN, Ev_liftN, appT_liftN, bvar_liftN', nat_liftN, numT_liftN, hPl, hQl, hRl]
      simp only [Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false]
      simp only [liftN_add_k])
  have hev2 := Thm.conjE1 (EvalTTy (appTTy he2 (by otype : Tm env Δ2 (numT zeroCode))) hv2) (.app' (hP2Ty Δ2) hv2 rfl) hp2
  have h2a := Thm.conjE2 (EvalTTy (appTTy he2 (by otype : Tm env Δ2 (numT zeroCode))) hv2) (.app' (hP2Ty Δ2) hv2 rfl) hp2
  have hP2BodyT : env.HasType (nat :: Δ2) (all (imp
      (Ev (.lam nat (all (imp (Ev (kr [] [] P) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
      (Ev (.lam nat (all (imp
            (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
            (Ev R (appT (.bvar 1) (.bvar 0))))))
          (appT (.bvar 1) (.bvar 0))))) (.sort .zero) :=
    allTy (impTy
      (EvTy (.lam natTy (allTy (impTy (EvTy (hPT _) (.bvar .zero)) (EvTy (hRT _) (by otype))))) (.bvar .zero))
      (EvTy (hQ3Ty _) (by otype)))
  have h2b : Thm env Δ2 (all (imp
      (Ev (.lam nat (all (imp (Ev (kr [] [] P) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
      (Ev (.lam nat (all (imp
            (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
            (Ev R (appT (.bvar 1) (.bvar 0))))))
          (appT (.bvar 2) (.bvar 0))))) :=
    ((Thm.app_lam_nat hP2BodyT hv2).1 h2a).cast (by
      simp only [all_inst, imp_inst, Ev_inst, lam_inst', appT_inst, bvar_inst', nat_inst, hPi, hQi, hRi]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceAdd, ite_true, ite_false, bvar_liftN'])
  have h2c : Thm env Δ2 (imp
      (Ev (.lam nat (all (imp (Ev (kr [] [] P) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) f)
      (Ev (.lam nat (all (imp
            (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
            (Ev R (appT (.bvar 1) (.bvar 0))))))
          (appT (.bvar 1) f))) :=
    (Thm.allE h2b hf2).cast (by
      simp only [imp_inst, Ev_inst, lam_inst', all_inst, appT_inst, bvar_inst', nat_inst, hPi, hQi, hRi]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false, liftN_zero])
  have hfEv : Thm env Δ2 (Ev (.lam nat (all (imp (Ev (kr [] [] P) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) f) := by
    have hPfT : env.HasType Δ2 (.lam nat (all (imp (Ev (kr [] [] P) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) predTy :=
      .lam natTy (allTy (impTy (EvTy (hPT _) (.bvar .zero)) (EvTy (hRT _) (by otype))))
    refine Ev.intro hPfT hf2 hf2 (hfVal Δ2) ?_
    have hPfBodyT : env.HasType (nat :: Δ2) (all (imp (Ev (kr [] [] P) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0))))) (.sort .zero) :=
      allTy (impTy (EvTy (hPT _) (.bvar .zero)) (EvTy (hRT _) (by otype)))
    exact (Thm.app_lam_nat hPfBodyT hf2).2 ((hf Δ2).cast (by
      simp only [all_inst, imp_inst, Ev_inst, appT_inst, bvar_inst', hPi, hRi, hfl]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false]))
  have h2d := Thm.mp h2c hfEv
  have h2e := Ev_app_left (hQ3Ty Δ2) (appTTy he2 (by otype : Tm env Δ2 (numT zeroCode))) hv2 hf2 hev2 h2d
  refine (Ev.elim (hQ3Ty Δ2) (appTTy (appTTy he2 (by otype : Tm env Δ2 (numT zeroCode))) hf2)
      (EvTy (hRT Δ2) (appTTy (appTTy (appTTy he2 (by otype : Tm env Δ2 (numT zeroCode))) hf2) hg2)) h2e ?_).cast (by
    simp only [VExpr.lift, Ev_liftN, appT_liftN, numT_liftN, hRl, hfl, hgl]
    simp only [liftN_add_k])
  let Δ3 := conj (EvalT (appT (appT (e.liftN 4 0) (numT zeroCode)) f).lift (.bvar 0))
      (.app (VExpr.lam nat (all (imp
        (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
        (Ev R (appT (.bvar 1) (.bvar 0)))))).lift (.bvar 0)) :: nat :: Δ2
  have hv3 : Tm env Δ3 (.bvar 1) := by otype
  have he3 : Tm env Δ3 (e.liftN 6 0) := weakN_nat heT (.zero [_, _, _, _, _, _] rfl)
  have hf3 : Tm env Δ3 f := by
    have h : Tm env Δ3 f.lift.lift := weakNat (weakNat hf2)
    simpa only [VExpr.lift, hfl] using h
  have hg3 : Tm env Δ3 g := by
    have h : Tm env Δ3 g.lift.lift := weakNat (weakNat hg2)
    simpa only [VExpr.lift, hgl] using h
  have hp3 : Thm env Δ3 (conj (EvalT (appT (appT (e.liftN 6 0) (numT zeroCode)) f) (.bvar 1))
      (.app (.lam nat (all (imp
        (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
        (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 1))) :=
    (Thm.hyp (env := env) (Γ := Δ3) .zero).cast (by
      simp only [VExpr.lift, conj_liftN, EvalT_liftN, app_liftN', lam_liftN', all_liftN,
        imp_liftN, Ev_liftN, appT_liftN, bvar_liftN', nat_liftN, numT_liftN, hQl, hRl, hfl]
      simp only [Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false]
      simp only [liftN_add_k])
  have hev3 := Thm.conjE1 (EvalTTy (appTTy (appTTy he3 (by otype : Tm env Δ3 (numT zeroCode))) hf3) hv3)
    (.app' (hQ3Ty Δ3) hv3 rfl) hp3
  have h3a := Thm.conjE2 (EvalTTy (appTTy (appTTy he3 (by otype : Tm env Δ3 (numT zeroCode))) hf3) hv3)
    (.app' (hQ3Ty Δ3) hv3 rfl) hp3
  have hQ3BodyT : env.HasType (nat :: Δ3) (all (imp
      (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
      (Ev R (appT (.bvar 1) (.bvar 0))))) (.sort .zero) :=
    allTy (impTy
      (EvTy (.lam natTy (allTy (impTy (EvTy (hQT _) (.bvar .zero)) (EvTy (hRT _) (by otype))))) (.bvar .zero))
      (EvTy (hRT _) (by otype)))
  have h3b : Thm env Δ3 (all (imp
      (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) (.bvar 0))
      (Ev R (appT (.bvar 2) (.bvar 0))))) :=
    ((Thm.app_lam_nat hQ3BodyT hv3).1 h3a).cast (by
      simp only [all_inst, imp_inst, Ev_inst, lam_inst', appT_inst, bvar_inst', nat_inst, hQi, hRi]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceAdd, ite_true, ite_false, bvar_liftN'])
  have h3c : Thm env Δ3 (imp
      (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) g)
      (Ev R (appT (.bvar 1) g))) :=
    (Thm.allE h3b hg3).cast (by
      simp only [imp_inst, Ev_inst, lam_inst', all_inst, appT_inst, bvar_inst', nat_inst, hQi, hRi]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false, liftN_zero])
  have hgEv : Thm env Δ3 (Ev (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) g) := by
    have hQgT : env.HasType Δ3 (.lam nat (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0)))))) predTy :=
      .lam natTy (allTy (impTy (EvTy (hQT _) (.bvar .zero)) (EvTy (hRT _) (by otype))))
    refine Ev.intro hQgT hg3 hg3 (hgVal Δ3) ?_
    have hQgBodyT : env.HasType (nat :: Δ3) (all (imp (Ev (kr [] [] Q) (.bvar 0)) (Ev R (appT (.bvar 1) (.bvar 0))))) (.sort .zero) :=
      allTy (impTy (EvTy (hQT _) (.bvar .zero)) (EvTy (hRT _) (by otype)))
    exact (Thm.app_lam_nat hQgBodyT hg3).2 ((hg Δ3).cast (by
      simp only [all_inst, imp_inst, Ev_inst, appT_inst, bvar_inst', hQi, hRi, hgl]
      simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false]))
  have h3d := Thm.mp h3c hgEv
  exact (Ev_app_left (hRT Δ3) (appTTy (appTTy he3 (by otype : Tm env Δ3 (numT zeroCode))) hf3) hv3 hg3 hev3 h3d).cast (by
    simp only [VExpr.lift, Ev_liftN, appT_liftN, numT_liftN, hRl, hfl, hgl]
    simp only [liftN_add_k])

private theorem BProvN_falseS_ty : env.HasType Γ (BProvN falseS) (.sort .zero) := by
  unfold BProvN ProvC
  exact exTy (EqNTy (tm_bchk_falseS Γ) Obj.zeroTy)

private theorem neg_BProvN_falseS_ty : env.HasType Γ (neg (BProvN falseS)) (.sort .zero) :=
  impTy BProvN_falseS_ty falseTy

/-- Closed target predicate for `lem_extractor_c`. -/
private noncomputable def lemResPred : VExpr :=
  .lam nat (disj (conj (EqN (.bvar 0) (numT zeroCode)) (BProvN falseS))
                 (conj (EqN (.bvar 0) (numT oneCode)) (neg (BProvN falseS))))

private theorem lemResPred_liftN {n k : Nat} : lemResPred.liftN n k = lemResPred := by
  unfold lemResPred
  simp only [lam_liftN', disj_liftN, conj_liftN, EqN_liftN, bvar_liftN', numT_liftN,
    BProvN_liftN, neg_liftN, nat_liftN, Nat.zero_lt_succ, ite_true]

private theorem lemResPred_inst {x : VExpr} {k : Nat} : lemResPred.inst x k = lemResPred := by
  unfold lemResPred
  simp only [lam_inst', disj_inst, conj_inst, EqN_inst, bvar_inst', numT_inst,
    BProvN_inst, neg_inst, nat_inst, Nat.zero_lt_succ, ite_true]

private theorem lemResPredTy : env.HasType Γ lemResPred predTy :=
  .lam natTy (disjTy (conjTy (EqNTy (.bvar .zero) (by otype)) BProvN_falseS_ty)
                     (conjTy (EqNTy (.bvar .zero) (by otype)) neg_BProvN_falseS_ty))

/-- Closed extraction theorem: any realizer `e` of `X₀ := BProvN ⊥ ∨ ¬BProvN ⊥`
applied to `⌜0⌝`, `const0`, `const1` satisfies `LemEvalProp`. -/
theorem lem_extractor_c :
    Thm (bounded natEnv) []
      (∀ₒ e, ∀ₒ e', e' =ₒ appT (appT (appT e (numT zeroCode)) const0) const1 →ₒ
        Ev (kr [] [] X₀) e →ₒ LemEvalProp e') := by
  have hBc : (BProvN falseS).ClosedN := Prov_closed (bchkT natT) falseS
  have hFc : falseS.ClosedN := ⟨trivial, Nat.zero_lt_succ 0⟩
  have hNBc : (neg (BProvN falseS)).ClosedN := ⟨hBc, hFc.liftN⟩
  have hB1 : flevel [] (BProvN falseS) = 1 := rfl
  have hF1 : flevel [] falseS = 1 := rfl
  have hNB1 : flevel [] (neg (BProvN falseS)) = 1 := rfl
  have hFl : ∀ n k, (kr [] [] falseS).liftN n k = kr [] [] falseS := fun _ _ => kr_falseS_liftN
  have hFi : ∀ x k, (kr [] [] falseS).inst x k = kr [] [] falseS := fun x k => by
    rw [kr_falseS_eq]
    have h0 : 0 < k + 1 + 1 + 1 := by omega
    have h1 : 1 < k + 1 + 1 + 1 := by omega
    have h2 : 2 < k + 1 + 1 + 1 := by omega
    simp only [lam_inst', forallE_inst', all_inst, imp_inst, Ev_inst, app_inst', appT_inst,
      bvar_inst', nat_inst, predTy_inst, truePred_inst]
    simp only [h0, h1, h2, ite_true]
  have hBl : ∀ n k, (kr [] [] (BProvN falseS)).liftN n k = kr [] [] (BProvN falseS) :=
    fun _ _ => kr_BProvN_falseS_liftN
  have hBi : ∀ x k, (kr [] [] (BProvN falseS)).inst x k = kr [] [] (BProvN falseS) :=
    fun _ _ => kr_BProvN_falseS_inst
  have hNBl : ∀ n k, (kr [] [] (neg (BProvN falseS))).liftN n k = kr [] [] (neg (BProvN falseS)) :=
    fun _ _ => kr_imp_liftN hFc hB1 hF1 hBl hFl hFi
  have hNBi : ∀ x k, (kr [] [] (neg (BProvN falseS))).inst x k = kr [] [] (neg (BProvN falseS)) :=
    fun _ _ => kr_imp_inst hFc hB1 hF1 hBl hFl hFi hBi
  have hNBT : ∀ Δ, (bounded natEnv).HasType Δ (kr [] [] (neg (BProvN falseS))) predTy :=
    fun _ => kr_imp_ty hFc hB1 hF1 hBl hFl hFi (fun _ => kr_BProvN_falseS_ty) (fun _ => kr_falseS_ty)
  have hX0T : ∀ Δ, (bounded natEnv).HasType Δ (kr [] [] X₀) predTy :=
    fun _ => kr_disj_ty hBc hNBc hB1 hNB1 hBl hNBl hNBi (fun _ => kr_BProvN_falseS_ty) hNBT
  have hX0l : ∀ n k, (kr [] [] X₀).liftN n k = kr [] [] X₀ :=
    fun _ _ => kr_disj_liftN hBc hNBc hB1 hNB1 hBl hNBl hNBi
  refine Thm.allI (Thm.allI ?_)
  refine Thm.introH (EqNTy (by otype) (appTTy (appTTy (appTTy (by otype : Tm (bounded natEnv) _ (.bvar 1))
      (by otype : Tm (bounded natEnv) _ (numT zeroCode))) const0Ty) const1Ty)) fun heq => ?_
  refine (?_ : Thm (bounded natEnv) _ (imp (Ev (kr [] [] X₀) (.bvar 2)) (LemEvalProp (.bvar 1)))).cast (by
    simp only [VExpr.lift, imp_liftN, Ev_liftN, hX0l, LemEvalProp_liftN, bvar_liftN',
      Nat.reduceLT, Nat.reduceAdd, ite_false])
  refine Thm.introH (EvTy (hX0T _) (by otype : Tm (bounded natEnv) _ (.bvar 2))) fun hEvX => ?_
  let Δ := Ev (kr [] [] X₀) (.bvar 2) ::
    ((.bvar 0) =ₒ appT (appT (appT (.bvar 1) (numT zeroCode)) const0) const1) :: nat :: nat :: []
  have heT : Tm (bounded natEnv) Δ (.bvar 3) := by otype
  have he'T : Tm (bounded natEnv) Δ (.bvar 2) := by otype
  have heq' : Thm (bounded natEnv) Δ ((.bvar 2) =ₒ appT (appT (appT (.bvar 3) (numT zeroCode)) const0) const1) :=
    heq.weak.cast (by simp only [VExpr.lift, EqN_liftN, appT_liftN, numT_liftN, const0_liftN,
      const1_liftN, bvar_liftN', Nat.reduceLT, Nat.reduceAdd, ite_false])
  have hEvX' : Thm (bounded natEnv) Δ (Ev (kr [] [] X₀) (.bvar 3)) :=
    hEvX.cast (by simp only [VExpr.lift, Ev_liftN, hX0l, bvar_liftN', Nat.reduceLT, Nat.reduceAdd, ite_false])
  have hEvRes : Thm (bounded natEnv) Δ (Ev lemResPred (appT (appT (appT (.bvar 3) (numT zeroCode)) const0) const1)) := by
    refine Ev_kr_disj_elim hBc hNBc hB1 hNB1 hBl hNBl hBi hNBi
      (fun _ => kr_BProvN_falseS_ty) hNBT (fun _ => lemResPredTy)
      (fun _ _ => lemResPred_liftN) (fun _ _ => lemResPred_inst)
      heT const0Ty const1Ty (fun _ _ => const0_liftN) (fun _ _ => const1_liftN)
      (fun _ => EvalT_lam (by otype) (by otype)) (fun _ => EvalT_lam (by otype) (by otype))
      hEvX' (fun Δ' => ?_) (fun Δ' => ?_)
    · refine Thm.allI (Thm.introH (EvTy kr_BProvN_falseS_ty (.bvar .zero)) fun ha => ?_)
      let Δa := Ev (kr [] [] (BProvN falseS)) (.bvar 0) :: nat :: Δ'
      have ha' : Thm (bounded natEnv) Δa (Ev (kr [] [] (BProvN falseS)) (.bvar 1)) :=
        ha.cast (by simp only [VExpr.lift, Ev_liftN, hBl, bvar_liftN', Nat.reduceLT, Nat.reduceAdd, ite_false])
      have hB : Thm (bounded natEnv) Δa (BProvN falseS) := Ev_kr_BProvN_falseS_elim (by otype) ha'
      refine (Ev.intro lemResPredTy (appTTy const0Ty (by otype : Tm (bounded natEnv) Δa (.bvar 1)))
          (by otype : Tm (bounded natEnv) Δa (numT zeroCode))
          (EvalT_const0_app (by otype : Tm (bounded natEnv) Δa (.bvar 1))) ?_).cast (by
        simp only [VExpr.lift, Ev_liftN, lemResPred_liftN, appT_liftN, const0_liftN, bvar_liftN',
          Nat.reduceLT, Nat.reduceAdd, ite_false])
      have hBodyT : (bounded natEnv).HasType (nat :: Δa)
          (disj (conj (EqN (.bvar 0) (numT zeroCode)) (BProvN falseS))
                (conj (EqN (.bvar 0) (numT oneCode)) (neg (BProvN falseS)))) (.sort .zero) :=
        disjTy (conjTy (EqNTy (.bvar .zero) (by otype)) BProvN_falseS_ty)
               (conjTy (EqNTy (.bvar .zero) (by otype)) neg_BProvN_falseS_ty)
      refine (Thm.app_lam_nat hBodyT (by otype : Tm (bounded natEnv) Δa (numT zeroCode))).2 ?_
      have hleft : Thm (bounded natEnv) Δa (conj (EqN (numT zeroCode) (numT zeroCode)) (BProvN falseS)) :=
        Thm.conjI (by otype) BProvN_falseS_ty (Thm.refl (by otype)) hB
      exact (Thm.disjI1 (conjTy (EqNTy (by otype) (by otype)) BProvN_falseS_ty)
          (conjTy (EqNTy (by otype : Tm (bounded natEnv) Δa (numT zeroCode)) (by otype : Tm (bounded natEnv) Δa (numT oneCode)))
            neg_BProvN_falseS_ty) hleft).cast (by
        simp only [disj_inst, conj_inst, EqN_inst, bvar_inst', numT_inst, BProvN_inst, neg_inst,
          Nat.reduceLT, ite_false, ite_true, liftN_zero])
    · refine Thm.allI (Thm.introH (EvTy (hNBT _) (.bvar .zero)) fun hb => ?_)
      let Δb := Ev (kr [] [] (neg (BProvN falseS))) (.bvar 0) :: nat :: Δ'
      have hb' : Thm (bounded natEnv) Δb (Ev (kr [] [] (neg (BProvN falseS))) (.bvar 1)) :=
        hb.cast (by simp only [VExpr.lift, Ev_liftN, hNBl, bvar_liftN', Nat.reduceLT, Nat.reduceAdd, ite_false])
      have hNB : Thm (bounded natEnv) Δb (neg (BProvN falseS)) := Ev_kr_neg_BProvN_falseS_elim (by otype) hb'
      refine (Ev.intro lemResPredTy (appTTy const1Ty (by otype : Tm (bounded natEnv) Δb (.bvar 1)))
          (by otype : Tm (bounded natEnv) Δb (numT oneCode))
          (EvalT_const1_app (by otype : Tm (bounded natEnv) Δb (.bvar 1))) ?_).cast (by
        simp only [VExpr.lift, Ev_liftN, lemResPred_liftN, appT_liftN, const1_liftN, bvar_liftN',
          Nat.reduceLT, Nat.reduceAdd, ite_false])
      have hBodyT : (bounded natEnv).HasType (nat :: Δb)
          (disj (conj (EqN (.bvar 0) (numT zeroCode)) (BProvN falseS))
                (conj (EqN (.bvar 0) (numT oneCode)) (neg (BProvN falseS)))) (.sort .zero) :=
        disjTy (conjTy (EqNTy (.bvar .zero) (by otype)) BProvN_falseS_ty)
               (conjTy (EqNTy (.bvar .zero) (by otype)) neg_BProvN_falseS_ty)
      refine (Thm.app_lam_nat hBodyT (by otype : Tm (bounded natEnv) Δb (numT oneCode))).2 ?_
      have hright : Thm (bounded natEnv) Δb (conj (EqN (numT oneCode) (numT oneCode)) (neg (BProvN falseS))) :=
        Thm.conjI (by otype) neg_BProvN_falseS_ty (Thm.refl (by otype)) hNB
      exact (Thm.disjI2 (conjTy (EqNTy (by otype : Tm (bounded natEnv) Δb (numT oneCode)) (by otype : Tm (bounded natEnv) Δb (numT zeroCode)))
            BProvN_falseS_ty)
          (conjTy (EqNTy (by otype) (by otype)) neg_BProvN_falseS_ty) hright).cast (by
        simp only [disj_inst, conj_inst, EqN_inst, bvar_inst', numT_inst, BProvN_inst, neg_inst,
          Nat.reduceLT, ite_false, ite_true, liftN_zero])
  have hEvRes' : Thm (bounded natEnv) Δ (Ev lemResPred (.bvar 2)) :=
    Ev_congr lemResPredTy (appTTy (appTTy (appTTy heT (by otype : Tm (bounded natEnv) Δ (numT zeroCode))) const0Ty) const1Ty) he'T
      (Thm.symm he'T (appTTy (appTTy (appTTy heT (by otype : Tm (bounded natEnv) Δ (numT zeroCode))) const0Ty) const1Ty) heq') hEvRes
  have hLemTy : (bounded natEnv).HasType Δ (LemEvalProp (.bvar 2)) (.sort .zero) :=
    disjTy (conjTy (EvalTTy he'T (by otype)) BProvN_falseS_ty)
           (conjTy (EvalTTy he'T (by otype)) neg_BProvN_falseS_ty)
  refine (Ev.elim lemResPredTy he'T hLemTy hEvRes' ?_).cast (by
    simp only [VExpr.lift, LemEvalProp_liftN, bvar_liftN', Nat.reduceLT, Nat.reduceAdd, ite_false])
  let Δ2 := conj (EvalT (VExpr.bvar 2).lift (.bvar 0)) (.app lemResPred.lift (.bvar 0)) :: nat :: Δ
  have hv2 : Tm (bounded natEnv) Δ2 (.bvar 1) := by otype
  have he'2 : Tm (bounded natEnv) Δ2 (.bvar 4) := by otype
  have hp2 : Thm (bounded natEnv) Δ2 (conj (EvalT (.bvar 4) (.bvar 1)) (.app lemResPred (.bvar 1))) :=
    (Thm.hyp (env := bounded natEnv) (Γ := Δ2) .zero).cast (by
      simp only [VExpr.lift, conj_liftN, EvalT_liftN, app_liftN', lemResPred_liftN, bvar_liftN',
        Nat.reduceLT, Nat.reduceAdd, ite_false])
  have hev2 := Thm.conjE1 (EvalTTy he'2 hv2) (.app' lemResPredTy hv2 rfl) hp2
  have hR2 := Thm.conjE2 (EvalTTy he'2 hv2) (.app' lemResPredTy hv2 rfl) hp2
  have hBody2T : (bounded natEnv).HasType (nat :: Δ2)
      (disj (conj (EqN (.bvar 0) (numT zeroCode)) (BProvN falseS))
            (conj (EqN (.bvar 0) (numT oneCode)) (neg (BProvN falseS)))) (.sort .zero) :=
    disjTy (conjTy (EqNTy (.bvar .zero) (by otype)) BProvN_falseS_ty)
           (conjTy (EqNTy (.bvar .zero) (by otype)) neg_BProvN_falseS_ty)
  have hdisj : Thm (bounded natEnv) Δ2
      (disj (conj (EqN (.bvar 1) (numT zeroCode)) (BProvN falseS))
            (conj (EqN (.bvar 1) (numT oneCode)) (neg (BProvN falseS)))) :=
    ((Thm.app_lam_nat hBody2T hv2).1 hR2).cast (by
      simp only [disj_inst, conj_inst, EqN_inst, bvar_inst', numT_inst, BProvN_inst, neg_inst,
        Nat.reduceLT, ite_false, ite_true, liftN_zero])
  have hLem2Ty : (bounded natEnv).HasType Δ2 (LemEvalProp (.bvar 4)) (.sort .zero) :=
    disjTy (conjTy (EvalTTy he'2 (by otype)) BProvN_falseS_ty)
           (conjTy (EvalTTy he'2 (by otype)) neg_BProvN_falseS_ty)
  refine (Thm.disjE (conjTy (EqNTy hv2 (by otype)) BProvN_falseS_ty)
      (conjTy (EqNTy hv2 (by otype)) neg_BProvN_falseS_ty) hLem2Ty hdisj ?_ ?_).cast (by
    simp only [VExpr.lift, LemEvalProp_liftN, bvar_liftN', Nat.reduceLT, Nat.reduceAdd, ite_false])
  · let Δ3 := conj (EqN (.bvar 1) (numT zeroCode)) (BProvN falseS) :: Δ2
    have hl' : Thm (bounded natEnv) Δ3 (conj (EqN (.bvar 2) (numT zeroCode)) (BProvN falseS)) :=
      (Thm.hyp (env := bounded natEnv) (Γ := Δ3) .zero).cast (by
        simp only [VExpr.lift, conj_liftN, EqN_liftN, bvar_liftN', numT_liftN,
          BProvN_liftN, Nat.reduceLT, Nat.reduceAdd, ite_false])
    have hv0 := Thm.conjE1 (by otype) BProvN_falseS_ty hl'
    have hB := Thm.conjE2 (by otype) BProvN_falseS_ty hl'
    have hev3 : Thm (bounded natEnv) Δ3 (EvalT (.bvar 5) (.bvar 2)) :=
      hev2.weak.cast (by simp only [VExpr.lift, EvalT_liftN, bvar_liftN', Nat.reduceLT, Nat.reduceAdd, ite_false])
    have hev0 := EvalT.congr (by otype) (by otype) (by otype) (by otype)
      (Thm.refl (by otype : Tm (bounded natEnv) Δ3 (.bvar 5))) hv0 hev3
    have hc := Thm.conjI (EvalTTy (by otype) (by otype)) BProvN_falseS_ty hev0 hB
    exact (Thm.disjI1 (conjTy (EvalTTy (by otype : Tm (bounded natEnv) Δ3 (.bvar 5)) (by otype : Tm (bounded natEnv) Δ3 (numT zeroCode))) BProvN_falseS_ty)
        (conjTy (EvalTTy (by otype : Tm (bounded natEnv) Δ3 (.bvar 5)) (by otype : Tm (bounded natEnv) Δ3 (numT oneCode))) neg_BProvN_falseS_ty) hc).cast (by
      unfold LemEvalProp; simp only [VExpr.lift, disj_liftN, conj_liftN, EvalT_liftN, bvar_liftN',
        numT_liftN, BProvN_liftN, neg_liftN, Nat.reduceLT, Nat.reduceAdd, ite_false])
  · let Δ3 := conj (EqN (.bvar 1) (numT oneCode)) (neg (BProvN falseS)) :: Δ2
    have hr' : Thm (bounded natEnv) Δ3 (conj (EqN (.bvar 2) (numT oneCode)) (neg (BProvN falseS))) :=
      (Thm.hyp (env := bounded natEnv) (Γ := Δ3) .zero).cast (by
        simp only [VExpr.lift, conj_liftN, EqN_liftN, bvar_liftN', numT_liftN,
          BProvN_liftN, neg_liftN, Nat.reduceLT, Nat.reduceAdd, ite_false])
    have hv1 := Thm.conjE1 (by otype) neg_BProvN_falseS_ty hr'
    have hNB := Thm.conjE2 (by otype) neg_BProvN_falseS_ty hr'
    have hev3 : Thm (bounded natEnv) Δ3 (EvalT (.bvar 5) (.bvar 2)) :=
      hev2.weak.cast (by simp only [VExpr.lift, EvalT_liftN, bvar_liftN', Nat.reduceLT, Nat.reduceAdd, ite_false])
    have hev1 := EvalT.congr (by otype) (by otype) (by otype) (by otype)
      (Thm.refl (by otype : Tm (bounded natEnv) Δ3 (.bvar 5))) hv1 hev3
    have hc := Thm.conjI (EvalTTy (by otype) (by otype)) neg_BProvN_falseS_ty hev1 hNB
    exact (Thm.disjI2 (conjTy (EvalTTy (by otype : Tm (bounded natEnv) Δ3 (.bvar 5)) (by otype : Tm (bounded natEnv) Δ3 (numT zeroCode))) BProvN_falseS_ty)
        (conjTy (EvalTTy (by otype : Tm (bounded natEnv) Δ3 (.bvar 5)) (by otype : Tm (bounded natEnv) Δ3 (numT oneCode))) neg_BProvN_falseS_ty) hc).cast (by
      unfold LemEvalProp; simp only [VExpr.lift, disj_liftN, conj_liftN, EvalT_liftN, bvar_liftN',
        numT_liftN, BProvN_liftN, neg_liftN, Nat.reduceLT, Nat.reduceAdd, ite_false])

end Extractor

end Incomplete.Realize
