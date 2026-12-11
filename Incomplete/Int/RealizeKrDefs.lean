module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.RealizeTarget
public import Incomplete.Int.RealizeCompat

/-!
# Type-Level Realizability Soundness Definitions (`RealizeKrDefs`)

Foundation for Theorem A (`kr_sound_obj`, pure `BDeriv` soundness of `krT`, `rzT`, `krLevelT`):

1. **Source & substitution invariants**:
   - `CtxFLevel1NoLargeSortT` and `bdefeq_flevel1_NoLargeSortT_nat`: every `flevel 1` type in
     `BDeriv natT` satisfies `NoLargeSortT T = 0`.
   - `liftT_add_zero`, `parSubT_liftListT`, and `AppCompatAll_liftN`: multi-step lifting for
     parallel substitutions and `AppCompatAll`.
2. **Weakening-ready target relations & `domT` / `rzFamTyT`**:
   - `CtxExtRel m Δ Δ'` and `LiftStRel m st st'` with reflexive, single-step, and transitive laws.
   - `domT D st` (uniform small domain translation for Case 1 and Case 2).
   - `rzFamTyT A st K` (type of `rzT e st` for Case-3 large type families), with `sortE`/`piE`
     unfolding, `motiveTyT` evaluation, `lift1_ext`, `inst_zero_small`, and `DomWellTyped` +
     `BDeriv_rzFamTyT_defeq`.
3. **Spine applicators & `ValidTypeSpine`**:
   - `appsKrLeftT`, `appsKrRightT`, `swapSpineT`, `reflLeftSpineT`.
   - `ValidTypeSpine Δ A1 A2 st1 st2 sp` with `zero`, `cons`, `tail`, `swap`, `refl_left`,
     and `instSpine` / `appsKr` typing lemmas.
-/

@[expose] public section

namespace Incomplete.RealizeObj
noncomputable section
open Lean4Lean
open Obj hiding tlL appT appT_liftN appT_inst
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct
  FriedmanObj FriedmanCtx FriedmanSound Realize

attribute [local irreducible] krRzT flevelT nthLvlT nthExprT nthBvarT instL1T
  extSt liftListT instListT isLargeT
  krPiPropSmallT krPiPropLargeT rzPiSmallT rzPiLargeT
  krT rzT krLevelT packSt stγ stK stR stV stSh
  NoLargeSortT isLargeFamT okTyT lsPosT HygieneT
  parSubT extSubN extSubT Case4HeadT Case4BaseT
  appsLeftT appsRightT instSpineLeftT instSpineRightT lenListT

/-! ### Local Helpers -/

section Helpers
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

private theorem osymm {a b : VExpr} (h : Thm env Γ (a =ₒ b))
    (ha : Tm env Γ a := by otype) (hb : Tm env Γ b := by otype) :
    Thm env Γ (b =ₒ a) := Thm.symm ha hb h

private theorem otrans {a b c : VExpr}
    (h1 : Thm env Γ (a =ₒ b)) (h2 : Thm env Γ (b =ₒ c))
    (ha : Tm env Γ a := by otype) (hb : Tm env Γ b := by otype) (hc : Tm env Γ c := by otype) :
    Thm env Γ (a =ₒ c) := Thm.trans ha hb hc h1 h2

private theorem pairTy {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Tm env Γ (pair a b) := by otype

private theorem numTTy (n : Nat) : Tm env Γ (numT n) := by otype

private theorem app0_fn2_ty' {f a : VExpr}
    (hf : env.HasType Γ f fn2Ty) (ha : Tm env Γ a) :
    Tm env Γ (.app (.app f a) zero) :=
  .app' (.app' (show env.HasType Γ f (.forallE nat (.forallE nat nat)) from hf) ha rfl) Obj.zeroTy rfl

private theorem app_fn2_ty' {f a b : VExpr}
    (hf : env.HasType Γ f fn2Ty) (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Tm env Γ (.app (.app f a) b) :=
  .app' (.app' (show env.HasType Γ f (.forallE nat (.forallE nat nat)) from hf) ha rfl) hb rfl

private theorem levT_eq_one_or_two {u : VExpr} (hu : Tm env Γ u)
    (hle1 : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (levT u =ₒ lit 1 ∨ₒ levT u =ₒ lit 2) :=
  (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp hle1

private theorem lit_le {a b : Nat} (h : a ≤ b) : Thm env Γ (lit a ≤ₒ lit b) := by
  show Thm env Γ (sub (lit a) (lit b) =ₒ zero)
  orw_ [lit_sub a b]; rw [Nat.sub_eq_zero_of_le h]; exact Thm.refl Obj.zeroTy

private theorem levT_ge1_of_le1 {u : VExpr} (hu : Tm env Γ u)
    (hle1 : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (lit 1 ≤ₒ levT u) :=
  Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two hu hle1)
    (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact le_refl (litTy 1))
    (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact lit_le (by decide : 1 ≤ 2))

private theorem flevelT_sort_eq_succ {u γ : VExpr}
    (hu : Tm env Γ u) (hγ : Tm env Γ γ) (hle1 : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (flevelT (tagT 7 1 u) γ =ₒ S (levT u)) :=
  Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two hu hle1)
    (fun h1 => by
      onorm_c at h1 ⊢
      orw_ [flevelT_sort (by otype) (by otype), h1, lit_sub 1 1, zero_add (litTy 2)]
      exact Thm.refl (litTy 2))
    (fun h2 => by
      onorm_c at h2 ⊢
      orw_ [flevelT_sort (by otype) (by otype), h2, lit_sub 2 1, add_lit 1 2]
      exact Thm.refl (litTy 3))

private theorem flevelT_inst_zero {B a γ : VExpr}
    (hB : Tm env Γ B) (ha : Tm env Γ a) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (instT B a zero) γ =ₒ flevelT B (S (pair (flevelT a γ) γ))) :=
  FriedmanObj.flevelT_inst_zero hB ha hγ

theorem expr_decomp_bvar {e : VExpr} (he : Tm env Γ e) (hm : Thm env Γ (mod 7 e =ₒ zero)) :
    Thm env Γ (e =ₒ bvarE (div 7 e)) := by
  have h := Thm.conjE1 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
  unfold bvarE tagT; rw [lit_zero]; orw_ [hm, add_zero] at h; orw_ [add_zero]; exact h

theorem expr_decomp_sort {e : VExpr} (he : Tm env Γ e) (hm : Thm env Γ (mod 7 e =ₒ lit 1)) :
    Thm env Γ (e =ₒ sortE (div 7 e)) := by
  have h := Thm.conjE1 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
  unfold sortE tagT; orw_ [hm] at h; exact h

theorem expr_decomp_const {e : VExpr} (he : Tm env Γ e) (hm : Thm env Γ (mod 7 e =ₒ lit 2)) :
    Thm env Γ (e =ₒ constE (fst (div 7 e)) (snd (div 7 e))) := by
  have h := Thm.conjE1 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
  unfold constE tagT; orw_ [hm, ← Obj.pair_fst_snd (by otype : Tm env Γ (div 7 e))] at h; exact h

theorem expr_decomp_app {e : VExpr} (he : Tm env Γ e) (hm : Thm env Γ (mod 7 e =ₒ lit 3)) :
    Thm env Γ (e =ₒ appE (fst (div 7 e)) (snd (div 7 e))) := by
  have h := Thm.conjE1 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
  unfold appE tagT; orw_ [hm, ← Obj.pair_fst_snd (by otype : Tm env Γ (div 7 e))] at h; exact h

theorem expr_decomp_lam {e : VExpr} (he : Tm env Γ e) (hm : Thm env Γ (mod 7 e =ₒ lit 4)) :
    Thm env Γ (e =ₒ lamE (fst (div 7 e)) (snd (div 7 e))) := by
  have h := Thm.conjE1 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
  unfold lamE tagT; orw_ [hm, ← Obj.pair_fst_snd (by otype : Tm env Γ (div 7 e))] at h; exact h

theorem expr_decomp_pi {e : VExpr} (he : Tm env Γ e) (hm : Thm env Γ (mod 7 e =ₒ lit 5)) :
    Thm env Γ (e =ₒ piE (fst (div 7 e)) (snd (div 7 e))) := by
  have h := Thm.conjE1 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
  unfold piE tagT; orw_ [hm, ← Obj.pair_fst_snd (by otype : Tm env Γ (div 7 e))] at h; exact h

theorem expr_decomp_proj {e : VExpr} (he : Tm env Γ e) (hm : Thm env Γ (mod 7 e =ₒ lit 6)) :
    Thm env Γ (e =ₒ projE (fst (div 7 e)) (fst (snd (div 7 e))) (snd (snd (div 7 e)))) := by
  have h := Thm.conjE1 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
  unfold projE tagT
  orw_ [hm, ← Obj.pair_fst_snd (by otype : Tm env Γ (div 7 e)),
    ← Obj.pair_fst_snd (by otype : Tm env Γ (snd (div 7 e)))] at h
  exact h

private theorem zero_lt_sub1_of_ge2 {x : VExpr} (hx : Tm env Γ x)
    (hle : Thm env Γ (lit 2 ≤ₒ x)) : Thm env Γ (zero <ₒ sub x (lit 1)) := by
  refine cases_zero_succ hx (by otype) ?_ ?_
  · ointro_c hz; olift_c hle; orw_ [hz] at hle
    change Thm env _ (sub (lit 2) zero =ₒ zero) at hle
    orw_ [sub_zero (litTy 2)] at hle
    exact Thm.exfalso ((succ_ne_zero (litTy 1)).mp hle) (by otype)
  · ointro_c; ointro_c hS; olift_c hle; olift_c hle
    orw_ [hS, sub_one_succ (by otype)]
    orw_ [hS] at hle
    exact le_of_succ_le_succ (litTy 1) (by otype) hle

private theorem add_eq_zero_both' {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (h : Thm env Γ (add a b =ₒ zero)) : Thm env Γ (a =ₒ zero) ∧ Thm env Γ (b =ₒ zero) := by
  have ha0 : Thm env Γ (a =ₒ zero) := by
    refine cases_zero_succ ha (by otype) (by ointro_c hz; exact hz) ?_
    ointro_c; ointro_c hS; olift_c h; orw_ [hS, succ_add] at h
    exact Thm.exfalso ((succ_ne_zero (by otype)).mp h) (by otype)
  have hb0 : Thm env Γ (b =ₒ zero) := by orw_ [ha0, zero_add hb] at h; exact h
  exact ⟨ha0, hb0⟩

private theorem add_succ_left' {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Thm env Γ (add (S a) b =ₒ S (add a b)) := succ_add ha hb

private theorem liftT_add_zero_c :
    Thm env [] (∀ₒ m2, ∀ₒ m1, ∀ₒ e, liftT m2 (liftT m1 e zero) zero =ₒ liftT (add m2 m1) e zero) := by
  refine Thm.ind (Γ := [])
    (P := ∀ₒ m1, ∀ₒ e, liftT (.bvar 2) (liftT m1 e zero) zero =ₒ liftT (add (.bvar 2) m1) e zero)
    (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; orw_ [liftT_zero_n, zero_add]
  · ointro_c ih; ointro_c; ointro_c; olift_c ih
    have s := Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0))
    onorm_c at s
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) s
    have h00 : Thm env Γc (zero ≤ₒ zero) := le_refl Obj.zeroTy
    have hab1 := liftT_liftT_absorb (by otype : Tm env Γc (.bvar 3))
      (by otype : Tm env Γc (liftT (.bvar 1) (.bvar 0) zero)) Obj.zeroTy Obj.zeroTy h00 (zero_le (by otype))
    have hab2 := liftT_liftT_absorb (by otype : Tm env Γc (add (.bvar 3) (.bvar 1)))
      (by otype : Tm env Γc (.bvar 0)) Obj.zeroTy Obj.zeroTy h00 (zero_le (by otype))
    orw_ [← hab1, s, hab2, succ_add]

theorem liftT_add_zero {m2 m1 e : VExpr} (hm2 : Tm env Γ m2) (hm1 : Tm env Γ m1) (he : Tm env Γ e) :
    Thm env Γ (liftT m2 (liftT m1 e zero) zero =ₒ liftT (add m2 m1) e zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (liftT_add_zero_c (env := env)).weak0 hm2) hm1) he
  onorm_c at s; exact s

private theorem liftT_lit1_add_zero {m e : VExpr} (hm : Tm env Γ m) (he : Tm env Γ e) :
    Thm env Γ (liftT (lit 1) (liftT m e zero) zero =ₒ liftT (S m) e zero) :=
  liftT_liftT_absorb hm he Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))

end Helpers

/-! ### Part 1: `CtxFLevel1NoLargeSortT`, `bdefeq_flevel1_NoLargeSortT_nat`, `parSubT_liftListT`, `AppCompatAll_liftN` -/

/-- Context invariant: every `flevel 1` (`Prop`) binding in `g` has `NoLargeSortT U = 0`. -/
def CtxFLevel1NoLargeSortT (g γ : VExpr) : VExpr :=
  ∀ₒ i, ∀ₒ U, lookT g.lift.lift i =ₒ S U →ₒ flevelT U γ.lift.lift =ₒ lit 1 →ₒ
    NoLargeSortT U =ₒ zero

section FLevel1NoLargeSort
variable {m k : Nat} {g γ x : VExpr}

@[obj_simp] theorem CtxFLevel1NoLargeSortT_liftN :
    (CtxFLevel1NoLargeSortT g γ).liftN m k = CtxFLevel1NoLargeSortT (g.liftN m k) (γ.liftN m k) := by
  simp only [CtxFLevel1NoLargeSortT, all_liftN_nr, imp_liftN, EqN_liftN, lookT_liftN, S_liftN_nr,
    flevelT_liftN, lit_liftN, NoLargeSortT_liftN, zero_liftN, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] theorem CtxFLevel1NoLargeSortT_inst :
    (CtxFLevel1NoLargeSortT g γ).inst x k = CtxFLevel1NoLargeSortT (g.inst x k) (γ.inst x k) := by
  simp only [CtxFLevel1NoLargeSortT, all_inst_nr, imp_inst, EqN_inst, lookT_inst, S_inst_nr,
    flevelT_inst, lit_inst, NoLargeSortT_inst, zero_inst, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

section Proofs
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem CtxFLevel1NoLargeSortTTy (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    env.HasType Γ (CtxFLevel1NoLargeSortT g γ) (.sort .zero) := by
  unfold CtxFLevel1NoLargeSortT; otype

end Proofs
end FLevel1NoLargeSort

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine CtxFLevel1NoLargeSortTTy ?_ ?_) <;> otype))

section FLevel1NoLargeSortLaws
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

theorem CtxFLevel1NoLargeSortT_zero {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (CtxFLevel1NoLargeSortT zero γ) := by
  unfold CtxFLevel1NoLargeSortT; ointro_c; ointro_c; ointro_c hlk; ointro_c _hf
  olift_c hlk; orw_ [lookT_zero (by otype)] at hlk
  exact Thm.exfalso ((succ_ne_zero (by otype : Tm env _ (.bvar 2))).mp (osymm hlk)) (by otype)

theorem CtxFLevel1NoLargeSortT_cons {g γ D : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) (hD : Tm env Γ D)
    (hok : Thm env Γ (CtxFLevel1NoLargeSortT g γ))
    (hD1 : Thm env Γ (flevelT D γ =ₒ lit 1 →ₒ NoLargeSortT D =ₒ zero)) :
    Thm env Γ (CtxFLevel1NoLargeSortT (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))) := by
  unfold CtxFLevel1NoLargeSortT; ointro_c; ointro_c; ointro_c hlk; ointro_c hf1
  refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
  · ointro_c hi0; olift_c hlk; olift_c hf1; olift_c hD1
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hi0
    have hD5 : Tm env Γc D.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat hD))))
    have hg5 : Tm env Γc g.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat hg))))
    have hγ5 : Tm env Γc γ.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat hγ))))
    orw_ [hi0, lookT_cons_zero hD5 hg5] at hlk
    have hUeq := (succ_inj (by otype) (by otype)).mp hlk
    orw_ [← hUeq, flevelT_lift1_zero hD5 (by otype) hγ5] at hf1
    orw_ [← hUeq, NoLargeSortT_liftT (litTy 1) hD5 Obj.zeroTy]
    exact hD1.mp hf1
  · ointro_c; ointro_c hiS; olift_c hlk; olift_c hf1; olift_c hok
    orw_ [hiS] at hlk
    refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
    · ointro_c hv0; olift_c hlk
      have hz := lookT_cons_succ_zero (by otype : Tm env _ D.lift.lift.lift.lift.lift.lift.lift)
        (by otype : Tm env _ g.lift.lift.lift.lift.lift.lift.lift) (by otype) hv0
      exact Thm.exfalso ((succ_ne_zero (by otype : Tm env _ (.bvar 5))).mp (otrans (osymm hlk) hz)) (by otype)
    · ointro_c; ointro_c hvS; olift_c hlk; olift_c hf1; olift_c hok
      have hS := lookT_cons_succ_succ (by otype : Tm env _ D.lift.lift.lift.lift.lift.lift.lift.lift)
        (by otype : Tm env _ g.lift.lift.lift.lift.lift.lift.lift.lift) (by otype) (by otype) hvS
      have hUeq := (succ_inj (by otype) (by otype)).mp (otrans (osymm hlk) hS)
      orw_ [hUeq, flevelT_lift1_zero (by otype) (by otype) (by otype)] at hf1
      have s := Thm.allE (Thm.allE hok (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 1))
      onorm_c at s
      orw_ [hUeq, NoLargeSortT_liftT (litTy 1) (by otype) Obj.zeroTy]
      exact (s.mp hvS).mp hf1

private theorem NoLargeSortT_rec_parts' :
    Thm env Γ (NoLargeSortT (numT (encExpr nat)) =ₒ zero) ∧
    Thm env Γ (NoLargeSortT (numT (encExpr zeroTy)) =ₒ zero) ∧
    Thm env Γ (NoLargeSortT (numT (encExpr succTy)) =ₒ zero) := by
  have hnat0 : Thm env Γ (NoLargeSortT (numT (encExpr nat)) =ₒ zero) := by
    unfold nat; orw_ [numT_enc_const ``Nat []]; exact NoLargeSortT_const (by otype) (by otype)
  have hzt0 : Thm env Γ (NoLargeSortT (numT (encExpr zeroTy)) =ₒ zero) := by
    unfold zeroTy; orw_ [numT_enc_app (.bvar 0) Incomplete.zero]; exact NoLargeSortT_app (by otype) (by otype)
  have hst0 : Thm env Γ (NoLargeSortT (numT (encExpr succTy)) =ₒ zero) := by
    unfold succTy
    ohave h1 : (NoLargeSortT (numT (encExpr (.app (.bvar 2) (.bvar 0)))) =ₒ zero) := by
      orw_ [numT_enc_app (.bvar 2) (.bvar 0)]; exact NoLargeSortT_app (by otype) (by otype)
    ohave h2 : (NoLargeSortT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))) =ₒ zero) := by
      orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1))]; exact NoLargeSortT_app (by otype) (by otype)
    have hp1 := NoLargeSortT_pi (by otype : Tm env Γ (numT (encExpr nat)))
      (by otype : Tm env Γ (numT (encExpr (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))))))
    have hp2 := NoLargeSortT_pi (by otype : Tm env Γ (numT (encExpr (.app (.bvar 2) (.bvar 0)))))
      (by otype : Tm env Γ (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))))
    unfold piE tagT at hp1 hp2
    orw_ [numT_enc_forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))),
      hp1, hnat0, zero_add, numT_enc_forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))),
      hp2, h1, h2, zero_add]
  exact ⟨hnat0, hzt0, hst0⟩

private theorem NoLargeSortT_motiveTyT_u1' {u : VExpr} (hu : Tm env Γ u)
    (hu1 : Thm env Γ (levT u =ₒ lit 1)) :
    Thm env Γ (NoLargeSortT (motiveTyT u) =ₒ zero) := by
  unfold motiveTyT
  have hnat0 := (NoLargeSortT_rec_parts' (env := env) (Γ := Γ)).1
  have hp := NoLargeSortT_pi (by otype : Tm env Γ (numT (encExpr nat))) (by otype : Tm env Γ (tagT 7 1 u))
  have hs := NoLargeSortT_sort hu
  unfold piE at hp; unfold sortE at hs
  orw_ [hp, hnat0, zero_add, hs, hu1, eqzT_eq_zero_of_eq (litTy 1) (litTy 1) (Thm.refl (litTy 1))]

private theorem flevelT_motiveTyT_u2' {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (flevelT (motiveTyT u) γ =ₒ lit 3) := by
  unfold motiveTyT
  orw_ [flevelT_forallE, flevelT_sort hu (by otype), hu2, lit_sub 2 1, add_lit 1 2]

private theorem flevelT_recTyT_u2 {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (flevelT (recTyT u) γ =ₒ lit 2) := by
  unfold recTyT
  orw_ [flevelT_forallE, flevelT_forallE, flevelT_forallE, flevelT_forallE,
    flevelT_motiveTyT_u2' hu hγ hu2, lit_sub 3 1,
    numT_enc_app (.bvar 3) (.bvar 0), flevelT_app, numT_enc_bvar_mul 3, flevelT_bvar0, numT_lit 3]
  rw [show lit 3 = S (S (S zero)) from rfl]
  orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons]

private theorem flevelT_iotaZeroTyT_u2 {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (flevelT (iotaZeroTyT u) γ =ₒ lit 2) := by
  unfold iotaZeroTyT
  orw_ [flevelT_forallE, flevelT_forallE, flevelT_forallE,
    flevelT_motiveTyT_u2' hu hγ hu2, lit_sub 3 1,
    numT_enc_app (.bvar 2) Incomplete.zero, flevelT_app, numT_enc_bvar_mul 2, flevelT_bvar0, numT_lit 2]
  rw [show lit 2 = S (S zero) from rfl]
  orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons]

private theorem flevelT_iotaSuccTyT_u2 {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (flevelT (iotaSuccTyT u) γ =ₒ lit 2) := by
  unfold iotaSuccTyT
  orw_ [flevelT_forallE, flevelT_forallE, flevelT_forallE, flevelT_forallE,
    flevelT_motiveTyT_u2' hu hγ hu2, lit_sub 3 1,
    numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0)), flevelT_app, numT_enc_bvar_mul 3, flevelT_bvar0, numT_lit 3]
  rw [show lit 3 = S (S (S zero)) from rfl]
  orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons]

private def fl1NoLargeP (g _e1 _e2 T : VExpr) : VExpr :=
  CtxSortsOKT g →ₒ ∀ₒ γ, FLevelOKT g.lift γ →ₒ CtxFLevel1NoLargeSortT g.lift γ →ₒ
    flevelT T.lift γ =ₒ lit 1 →ₒ NoLargeSortT T.lift =ₒ zero

private theorem fl1NoLargeP_liftN {g e1 e2 T : VExpr} {m k : Nat} :
    (fl1NoLargeP g e1 e2 T).liftN m k = fl1NoLargeP (g.liftN m k) (e1.liftN m k) (e2.liftN m k) (T.liftN m k) := by
  simp only [fl1NoLargeP, imp_liftN, all_liftN_nr, EqN_liftN, CtxSortsOKT_liftN,
    FLevelOKT_liftN, CtxFLevel1NoLargeSortT_liftN, flevelT_liftN, lit_liftN,
    NoLargeSortT_liftN, zero_liftN, VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar,
    Nat.zero_lt_succ, ite_true]

private theorem fl1NoLargeP_inst {g e1 e2 T x : VExpr} {k : Nat} :
    (fl1NoLargeP g e1 e2 T).inst x k = fl1NoLargeP (g.inst x k) (e1.inst x k) (e2.inst x k) (T.inst x k) := by
  simp only [fl1NoLargeP, imp_inst, all_inst_nr, EqN_inst, CtxSortsOKT_inst,
    FLevelOKT_inst, CtxFLevel1NoLargeSortT_inst, flevelT_inst, lit_inst,
    NoLargeSortT_inst, zero_inst, VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar,
    Nat.zero_lt_succ, ite_true]

/-- Every `flevel 1` (`Prop`) type derived in `BDeriv natT` satisfies `NoLargeSortT T = 0`. -/
theorem bdefeq_flevel1_NoLargeSortT_nat {g e1 e2 T γ : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hT : Tm env Γ T) (hγ : Tm env Γ γ)
    (hd : Thm env Γ (BDeriv natT g e1 e2 T))
    (hcs : Thm env Γ (CtxSortsOKT g))
    (hfl : Thm env Γ (FLevelOKT g γ))
    (h1ns : Thm env Γ (CtxFLevel1NoLargeSortT g γ))
    (hf1 : Thm env Γ (flevelT T γ =ₒ lit 1)) :
    Thm env Γ (NoLargeSortT T =ₒ zero) := by
  have hPty : ∀ {Δ g e1 e2 T}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ T →
      env.HasType Δ (fl1NoLargeP g e1 e2 T) (.sort .zero) := fun _ _ _ _ => by unfold fl1NoLargeP; otype
  have hP := BDeriv.ind fl1NoLargeP hPty (fun _ _ _ _ _ _ => fl1NoLargeP_liftN) (fun _ _ _ _ _ _ => fl1NoLargeP_inst)
    -- 0: bvar
    (fun {Δ g i A} _ hi _ hlk => by
      unfold fl1NoLargeP; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c h1ns; ointro_c hf1
      olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c h1ns
      have s := Thm.allE (Thm.allE h1ns (by otype : Tm env _ i.lift.lift.lift.lift.lift))
        (by otype : Tm env _ A.lift.lift.lift.lift.lift)
      onorm_c at s; exact (s.mp hlk).mp hf1)
    -- 1: symm
    (fun _ _ _ _ _ ih => ih)
    -- 2: trans
    (fun _ _ _ _ _ _ _ ih1 _ => ih1)
    -- 3: sortDF
    (fun {Δ _ l1 _} _ hl1 _ h1 _ => by
      unfold fl1NoLargeP; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _h1ns; ointro_c hf1
      olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1
      ohave hlv : (levT (tagT 4 1 l1.lift.lift.lift.lift.lift) =ₒ lit 2) := by
        orw_ [levT_succ (by otype), h1, ifzT_eq_succ (litTy 1) Obj.zeroTy Obj.zeroTy (STy (litTy 1)) (Thm.refl (litTy 1))]
        exact Thm.refl (litTy 2)
      orw_ [flevelT_sort (by otype) (by otype), hlv, lit_sub 2 1, add_lit 1 2] at hf1
      exact Thm.exfalso ((lit_ne (i := 3) (j := 1) (by decide)).mp hf1) (by otype))
    -- 4: constDF
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_constDF_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k l1 _ hl1 _ hle1 _ _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [fl1NoLargeP_liftN]; unfold fl1NoLargeP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _h1ns; ointro_c hf1
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
          orw_ [hA'] at hf1; orw_ [hA']
          refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle1)
            (fun hu1 => by
              onorm_c at hu1 ⊢
              let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hu1
              obtain ⟨hnat0, hzt0, hst0⟩ := NoLargeSortT_rec_parts' (env := env) (Γ := Γc)
              have hb0 : Thm env Γc (NoLargeSortT (numT (encExpr (.app (.bvar 3) (.bvar 0)))) =ₒ zero) := by
                orw_ [numT_enc_app (.bvar 3) (.bvar 0)]; exact NoLargeSortT_app (by otype) (by otype)
              unfold recTyT
              have hp1 := NoLargeSortT_pi (by otype : Tm env Γc (motiveTyT l1.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γc (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))))))
              have hp2 := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr zeroTy))) (by otype : Tm env Γc (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))))
              have hp3 := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr succTy))) (by otype : Tm env Γc (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))
              have hp4 := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr nat))) (by otype : Tm env Γc (numT (encExpr (.app (.bvar 3) (.bvar 0)))))
              unfold piE at hp1 hp2 hp3 hp4
              orw_ [hp1, NoLargeSortT_motiveTyT_u1' (by otype) hu1, zero_add,
                hp2, hzt0, zero_add, hp3, hst0, zero_add, hp4, hnat0, zero_add, hb0])
            (fun hu2 => by
              olift_c hf1; onorm_c at hu2 ⊢
              orw_ [flevelT_recTyT_u2 (by otype) (by otype) hu2] at hf1
              exact Thm.exfalso ((lit_ne (i := 2) (j := 1) (by decide)).mp hf1) (by otype)))
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [fl1NoLargeP_liftN]; unfold fl1NoLargeP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _h1ns; ointro_c hf1
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; orw_ [hA']
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf1
          have hnat0 := (NoLargeSortT_rec_parts' (env := env) (Γ := Γc)).1
          have hp := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr nat))) (by otype : Tm env Γc (numT (encExpr nat)))
          unfold piE tagT at hp; orw_ [numT_enc_forallE nat nat, hp, hnat0, zero_add Obj.zeroTy])
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [fl1NoLargeP_liftN]; unfold fl1NoLargeP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _h1ns; ointro_c hf1
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; orw_ [hA']
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf1
          exact (NoLargeSortT_rec_parts' (env := env) (Γ := Γc)).1)
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [fl1NoLargeP_liftN]; unfold fl1NoLargeP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _h1ns; ointro_c hf1
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; orw_ [hA'] at hf1
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf1
          have hflN : Thm env Γc (flevelT (numT (encExpr (.sort (.succ .zero)))) (.bvar 3) =ₒ lit 3) := by
            have h1 : encLevel (.succ .zero) = 1 := rfl
            have h1t : Thm env Γc (tagT 4 1 zero =ₒ lit 1) := by unfold tagT; orw_ [mul_zero, zero_add]
            have hlv : Thm env Γc (levT (numT (encLevel (.succ .zero))) =ₒ lit 2) := by
              rw [h1]; orw_ [numT_lit 1, ← h1t, levT_succ Obj.zeroTy, levT_zero]
              rw [lit_eq_succ (j := 0)]; exact ifzT_succ Obj.zeroTy Obj.zeroTy (litTy 2)
            orw_ [numT_enc_sort (.succ .zero), flevelT_sort (by otype) (by otype), hlv, lit_sub 2 1, add_lit 1 2]
          orw_ [hflN] at hf1
          exact Thm.exfalso ((lit_ne (i := 3) (j := 1) (by decide)).mp hf1) (by otype)))
    -- 5: appDF
    (fun {Δ g D B f1 f2 a1 a2} _ _ _ _ _ _ _ _ hda ihf _iha => by
      unfold fl1NoLargeP at ihf ⊢
      ointro_c hcs; ointro_c; ointro_c hfl; ointro_c h1ns; ointro_c hf1
      olift_c ihf; olift_c hcs; olift_c hfl; olift_c h1ns; olift_c hda
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf1
      have ha_ns := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hda)
      have ha_ty := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 3)) hda hcs hfl).2
      ohave ha_sub : (flevelT a1.lift.lift.lift.lift.lift (.bvar 3) =ₒ sub (flevelT D.lift.lift.lift.lift.lift (.bvar 3)) (lit 1)) := by
        orw_ [← ha_ty, sub_one_succ (by otype)]
      orw_ [flevelT_inst_zero (by otype) (by otype) (by otype), ha_sub] at hf1
      have hfl_pi : Thm env Γc (flevelT (tagT 7 5 (pair D.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift)) (.bvar 3) =ₒ lit 1) := by
        orw_ [flevelT_forallE, hf1]
      have sf := Thm.allE (ihf.mp hcs) (by otype : Tm env Γc (.bvar 3)); onorm_c at sf
      have hpi_ns := ((sf.mp hfl).mp h1ns).mp hfl_pi
      have hp := NoLargeSortT_pi (by otype : Tm env Γc D.lift.lift.lift.lift.lift) (by otype : Tm env Γc B.lift.lift.lift.lift.lift)
      unfold piE at hp; orw_ [hp] at hpi_ns
      have hBns := (add_eq_zero_both' (by otype) (by otype) hpi_ns).2
      exact NoLargeSortT_instT (by otype) (by otype) Obj.zeroTy hBns ha_ns)
    -- 6: lamDF
    (fun {Δ g u D1 D2 b1 b2 B} _ _ _ _ _ _ _ hdD _ _ ihb => by
      unfold fl1NoLargeP at ihb ⊢
      ointro_c hcs; ointro_c; ointro_c hfl; ointro_c h1ns; ointro_c hf1
      olift_c ihb; olift_c hcs; olift_c hfl; olift_c h1ns; olift_c hdD
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf1
      have hDns := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hdD)
      have hDs := Thm.conjE1 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdD hcs)
      have hDfl := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 3)) hdD hcs hfl).2
      have hus := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdD hcs))
      orw_ [sortsOKT_sort (by otype)] at hus
      orw_ [flevelT_sort_eq_succ (by otype) (by otype) hus] at hDfl
      have hDge1 : Thm env Γc (lit 1 ≤ₒ flevelT D1.lift.lift.lift.lift.lift (.bvar 3)) := by
        orw_ [(succ_inj (by otype) (by otype)).mp hDfl]; exact levT_ge1_of_le1 (by otype) hus
      orw_ [flevelT_forallE] at hf1
      have hD1 : Thm env Γc (flevelT D1.lift.lift.lift.lift.lift (.bvar 3) =ₒ lit 1 →ₒ NoLargeSortT D1.lift.lift.lift.lift.lift =ₒ zero) := by
        ointro_c _hf1; exact hDns.weak.cast (by simp only [VExpr.lift, obj_simp])
      have sb := Thm.allE (ihb.mp (CtxSortsOKT_cons (by otype) (by otype) hcs hDs))
        (by otype : Tm env Γc (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift (.bvar 3)) (lit 1)) (.bvar 3))))
      onorm_c at sb
      have hBns := ((sb.mp (FLevelOKT_cons (by otype) (by otype) (by otype) hfl hDge1)).mp
        (CtxFLevel1NoLargeSortT_cons (by otype) (by otype) (by otype) h1ns hD1)).mp hf1
      have hp := NoLargeSortT_pi (by otype : Tm env Γc D1.lift.lift.lift.lift.lift) (by otype : Tm env Γc B.lift.lift.lift.lift.lift)
      unfold piE at hp; orw_ [hp, hDns, hBns, add_zero Obj.zeroTy])
    -- 7: forallEDF
    (fun {Δ _ u v _ _ _ _} _ hu hv _ _ _ _ hlu hlv _ _ _ _ => by
      unfold fl1NoLargeP; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _h1ns; ointro_c hf1
      olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu
      olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv
      have him_le1 := le1T_imax_of_le1 (by otype : Tm env _ u.lift.lift.lift.lift.lift) (by otype : Tm env _ v.lift.lift.lift.lift.lift) hlu hlv
      refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) him_le1)
        (fun h1 => by
          olift_c hf1; onorm_c at h1 ⊢
          orw_ [flevelT_sort (by otype) (by otype), h1, lit_sub 1 1, zero_add (litTy 2)] at hf1
          exact Thm.exfalso ((lit_ne (i := 2) (j := 1) (by decide)).mp hf1) (by otype))
        (fun h2 => by
          olift_c hf1; onorm_c at h2 ⊢
          orw_ [flevelT_sort (by otype) (by otype), h2, lit_sub 2 1, add_lit 1 2] at hf1
          exact Thm.exfalso ((lit_ne (i := 3) (j := 1) (by decide)).mp hf1) (by otype)))
    -- 8: defeqDF
    (fun {Δ g u A1 A2 _ _} _ _ _ _ _ _ hdA _ _ _ => by
      unfold fl1NoLargeP; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _h1ns; ointro_c _hf1
      olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA
      exact Thm.conjE2 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hdA))
    -- 9: beta
    (fun {Δ g D b B a} _ _ _ _ _ _ hda ihb iha => by
      unfold fl1NoLargeP at ihb iha ⊢
      ointro_c hcs; ointro_c; ointro_c hfl; ointro_c h1ns; ointro_c hf1
      olift_c ihb; olift_c iha; olift_c hcs; olift_c hfl; olift_c h1ns; olift_c hda
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf1
      have ha_ns := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hda)
      have ha_ty := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 3)) hda hcs hfl).2
      have hDs := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hda hcs))
      have hDge1 : Thm env Γc (lit 1 ≤ₒ flevelT D.lift.lift.lift.lift.lift (.bvar 3)) := by
        orw_ [← ha_ty]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
      have ha_sub : Thm env Γc (flevelT a.lift.lift.lift.lift.lift (.bvar 3) =ₒ sub (flevelT D.lift.lift.lift.lift.lift (.bvar 3)) (lit 1)) := by
        orw_ [← ha_ty, sub_one_succ (by otype)]
      orw_ [flevelT_inst_zero (by otype) (by otype) (by otype), ha_sub] at hf1
      have sa := Thm.allE (iha.mp hcs) (by otype : Tm env Γc (.bvar 3)); onorm_c at sa
      have hD1 := (sa.mp hfl).mp h1ns
      have sb := Thm.allE (ihb.mp (CtxSortsOKT_cons (by otype) (by otype) hcs hDs))
        (by otype : Tm env Γc (S (pair (sub (flevelT D.lift.lift.lift.lift.lift (.bvar 3)) (lit 1)) (.bvar 3))))
      onorm_c at sb
      have hBns := ((sb.mp (FLevelOKT_cons (by otype) (by otype) (by otype) hfl hDge1)).mp
        (CtxFLevel1NoLargeSortT_cons (by otype) (by otype) (by otype) h1ns hD1)).mp hf1
      exact NoLargeSortT_instT (by otype) (by otype) Obj.zeroTy hBns ha_ns)
    -- 10: eta
    (fun _ _ _ _ _ ihe => ihe)
    -- 11: proofIrrel
    (fun _ _ _ _ _ _ _ _ ih1 _ => ih1)
    -- 12: extra
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_extra_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k u hu hle1 _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [fl1NoLargeP_liftN]; unfold fl1NoLargeP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _h1ns; ointro_c hf1
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
          orw_ [hA'] at hf1; orw_ [hA']
          refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle1)
            (fun hu1 => by
              onorm_c at hu1 ⊢
              let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hu1
              obtain ⟨hnat0, hzt0, hst0⟩ := NoLargeSortT_rec_parts' (env := env) (Γ := Γc)
              have hb0 : Thm env Γc (NoLargeSortT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) =ₒ zero) := by
                orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0))]; exact NoLargeSortT_app (by otype) (by otype)
              unfold iotaSuccTyT
              have hp1 := NoLargeSortT_pi (by otype : Tm env Γc (motiveTyT u.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γc (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))))))))
              have hp2 := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr zeroTy))) (by otype : Tm env Γc (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))))))
              have hp3 := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr succTy))) (by otype : Tm env Γc (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))))
              have hp4 := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr nat))) (by otype : Tm env Γc (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))
              unfold piE at hp1 hp2 hp3 hp4
              orw_ [hp1, NoLargeSortT_motiveTyT_u1' (by otype) hu1, zero_add,
                hp2, hzt0, zero_add, hp3, hst0, zero_add, hp4, hnat0, zero_add, hb0])
            (fun hu2 => by
              olift_c hf1; onorm_c at hu2 ⊢
              orw_ [flevelT_iotaSuccTyT_u2 (by otype) (by otype) hu2] at hf1
              exact Thm.exfalso ((lit_ne (i := 2) (j := 1) (by decide)).mp hf1) (by otype)))
        (fun Δ' k u hu hle1 _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [fl1NoLargeP_liftN]; unfold fl1NoLargeP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _h1ns; ointro_c hf1
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
          orw_ [hA'] at hf1; orw_ [hA']
          refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle1)
            (fun hu1 => by
              onorm_c at hu1 ⊢
              let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hu1
              obtain ⟨_, hzt0, hst0⟩ := NoLargeSortT_rec_parts' (env := env) (Γ := Γc)
              have hb0 : Thm env Γc (NoLargeSortT (numT (encExpr (.app (.bvar 2) Incomplete.zero))) =ₒ zero) := by
                orw_ [numT_enc_app (.bvar 2) Incomplete.zero]; exact NoLargeSortT_app (by otype) (by otype)
              unfold iotaZeroTyT
              have hp1 := NoLargeSortT_pi (by otype : Tm env Γc (motiveTyT u.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γc (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))))))
              have hp2 := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr zeroTy))) (by otype : Tm env Γc (tagT 7 5 (pair (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))))
              have hp3 := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr succTy))) (by otype : Tm env Γc (numT (encExpr (.app (.bvar 2) Incomplete.zero))))
              unfold piE at hp1 hp2 hp3
              orw_ [hp1, NoLargeSortT_motiveTyT_u1' (by otype) hu1, zero_add,
                hp2, hzt0, zero_add, hp3, hst0, zero_add, hb0])
            (fun hu2 => by
              olift_c hf1; onorm_c at hu2 ⊢
              orw_ [flevelT_iotaZeroTyT_u2 (by otype) (by otype) hu2] at hf1
              exact Thm.exfalso ((lit_ne (i := 2) (j := 1) (by decide)).mp hf1) (by otype))))
    hg he1 he2 hT hd
  have s := Thm.allE (hP.mp hcs) hγ; onorm_c at s
  exact ((s.mp hfl).mp h1ns).mp hf1

end FLevel1NoLargeSortLaws

/-! #### Multi-step lifting for `nthBvarT`, `parSubT`, and `AppCompatAll` -/

section MultiLift
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 600000

private theorem nthBvarT_liftListT_zero_c :
    Thm env [] (∀ₒ θ, ∀ₒ i, ∀ₒ m, ∀ₒ sh,
      nthBvarT i (liftListT m zero θ) (add m sh) =ₒ liftT m (nthBvarT i θ sh) zero) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c
  -- ctx: 0:sh, 1:m, 2:i, 3:ih, 4:θ
  refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
  · ointro_c hθ0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hθ0
    orw_ [hθ0, liftListT_zero, nthBvarT_empty, nthBvarT_empty,
      liftT_bvarE_ge (by otype) (by otype) Obj.zeroTy (zero_le (by otype))]
    have h1 := add_comm (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (add (.bvar 2) (.bvar 1)))
    have h2 := add_assoc (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) (by otype : Tm env Γc (.bvar 3))
    have h3 := add_comm (by otype : Tm env Γc (.bvar 1)) (by otype : Tm env Γc (.bvar 3))
    orw_ [h1, h2, h3]
  · ointro_c; ointro_c hθS; olift_c ih
    -- ctx: 0:hθS, 1:p, 2:sh, 3:m, 4:i, 5:ih, 6:θ
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hθS
    have hlt : Thm env Γc (snd (.bvar 1) <ₒ .bvar 6) := by
      orw_ [hθS]; exact lt_succ_of_le (by otype) (by otype) (Obj.snd_le (by otype))
    orw_ [hθS, ← Obj.pair_fst_snd (by otype : Tm env Γc (.bvar 1)), liftListT_cons]
    refine cases_zero_succ (by otype : Tm env Γc (.bvar 4)) (by otype) ?_ ?_
    · ointro_c hi0; orw_ [hi0, nthBvarT_zero_cons, nthBvarT_zero_cons]
    · ointro_c; ointro_c hiS; olift_c ih; dsimp only [Γc] at hlt; olift_c hlt; olift_c hlt
      let Γc2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hiS
      have s0 := Thm.allE ih (by otype : Tm env Γc2 (snd (.bvar 3))); onorm_c at s0
      have s1 := Thm.allE (Thm.allE (Thm.allE (s0.mp hlt) (by otype : Tm env Γc2 (.bvar 1)))
        (by otype : Tm env Γc2 (.bvar 5))) (by otype : Tm env Γc2 (.bvar 4))
      onorm_c at s1
      orw_ [hiS,
        nthBvarT_succ_cons (by otype : Tm env Γc2 (.bvar 1)) (by otype : Tm env Γc2 (liftT (.bvar 5) (fst (.bvar 3)) zero))
          (by otype : Tm env Γc2 (liftListT (.bvar 5) zero (snd (.bvar 3)))) (by otype : Tm env Γc2 (add (.bvar 5) (.bvar 4))),
        nthBvarT_succ_cons (by otype : Tm env Γc2 (.bvar 1)) (by otype : Tm env Γc2 (fst (.bvar 3)))
          (by otype : Tm env Γc2 (snd (.bvar 3))) (by otype : Tm env Γc2 (.bvar 4)),
        s1]

theorem nthBvarT_liftListT_zero {i m θ sh : VExpr}
    (hi : Tm env Γ i) (hm : Tm env Γ m) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) :
    Thm env Γ (nthBvarT i (liftListT m zero θ) (add m sh) =ₒ liftT m (nthBvarT i θ sh) zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (nthBvarT_liftListT_zero_c (env := env)).weak0 hθ) hi) hm) hsh
  onorm_c at s; exact s

private theorem liftListT_zero_n_c :
    Thm env [] (∀ₒ σ, liftListT zero zero σ =ₒ σ) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih
  refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, liftListT_zero]
  · ointro_c; ointro_c hS; olift_c ih
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
    have hlt : Thm env Γc (snd (.bvar 1) <ₒ .bvar 3) := by
      orw_ [hS]; exact lt_succ_of_le (by otype) (by otype) (Obj.snd_le (by otype))
    have s := Thm.allE ih (by otype : Tm env Γc (snd (.bvar 1))); onorm_c at s
    orw_ [hS, ← Obj.pair_fst_snd (by otype : Tm env Γc (.bvar 1)), liftListT_cons, liftT_zero_n, s.mp hlt]

theorem liftListT_zero_n {σ : VExpr} (hσ : Tm env Γ σ) :
    Thm env Γ (liftListT zero zero σ =ₒ σ) := by
  have s := Thm.allE (liftListT_zero_n_c (env := env)).weak0 hσ; onorm_c at s; exact s

private theorem liftListT_add_zero_c :
    Thm env [] (∀ₒ σ, ∀ₒ m2, ∀ₒ m1, liftListT m2 zero (liftListT m1 zero σ) =ₒ liftListT (add m2 m1) zero σ) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c
  refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, liftListT_zero, liftListT_zero, liftListT_zero]
  · ointro_c; ointro_c hS; olift_c ih
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
    have hlt : Thm env Γc (snd (.bvar 1) <ₒ .bvar 5) := by
      orw_ [hS]; exact lt_succ_of_le (by otype) (by otype) (Obj.snd_le (by otype))
    have s0 := Thm.allE ih (by otype : Tm env Γc (snd (.bvar 1))); onorm_c at s0
    have s := Thm.allE (Thm.allE (s0.mp hlt) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))
    onorm_c at s
    orw_ [hS, ← Obj.pair_fst_snd (by otype : Tm env Γc (.bvar 1)), liftListT_cons, liftListT_cons, liftListT_cons,
      liftT_add_zero, s]

theorem liftListT_add_zero {m2 m1 σ : VExpr} (hm2 : Tm env Γ m2) (hm1 : Tm env Γ m1) (hσ : Tm env Γ σ) :
    Thm env Γ (liftListT m2 zero (liftListT m1 zero σ) =ₒ liftListT (add m2 m1) zero σ) := by
  have s := Thm.allE (Thm.allE (Thm.allE (liftListT_add_zero_c (env := env)).weak0 hσ) hm2) hm1
  onorm_c at s; exact s

theorem parSubT_liftListT_one {θ sh e : VExpr}
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (he : Tm env Γ e) :
    Thm env Γ (parSubT (liftListT (lit 1) zero θ) (S sh) e =ₒ liftT (lit 1) (parSubT θ sh e) zero) := by
  have h1 := parSubT_ext_lift1_zero hθ hsh he
  unfold extSubT at h1
  have h2 := parSubT_cons_lift1_zero (bvarETy Obj.zeroTy) (by otype : Tm env Γ (liftListT (lit 1) zero θ)) (STy hsh) he
  exact otrans (osymm h2) h1

private theorem parSubT_liftListT_c :
    Thm env [] (∀ₒ m, ∀ₒ θ, ∀ₒ sh, ∀ₒ e,
      parSubT (liftListT m zero θ) (add m sh) e =ₒ liftT m (parSubT θ sh e) zero) := by
  refine Thm.ind (Γ := [])
    (P := ∀ₒ θ, ∀ₒ sh, ∀ₒ e,
      parSubT (liftListT (.bvar 3) zero θ) (add (.bvar 3) sh) e =ₒ liftT (.bvar 3) (parSubT θ sh e) zero)
    (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c
    orw_ [liftListT_zero_n, zero_add, liftT_zero_n]
  · ointro_c ih; ointro_c; ointro_c; ointro_c; olift_c ih
    have s := Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 2)))
      (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0))
    onorm_c at s
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) s
    have h1 : Thm env Γc (S (.bvar 4) =ₒ add (lit 1) (.bvar 4)) :=
      osymm (add_one_eq_succ (by otype : Tm env Γc (.bvar 4)))
    orw_ [succ_add, h1, ← liftListT_add_zero (litTy 1) (by otype) (by otype),
      parSubT_liftListT_one (by otype) (by otype) (by otype), s, ← h1, liftT_lit1_add_zero]

theorem parSubT_liftListT {m θ sh e : VExpr}
    (hm : Tm env Γ m) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (he : Tm env Γ e) :
    Thm env Γ (parSubT (liftListT m zero θ) (add m sh) e =ₒ liftT m (parSubT θ sh e) zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (parSubT_liftListT_c (env := env)).weak0 hm) hθ) hsh) he
  onorm_c at s; exact s

private theorem AppCompatAll_liftT_c :
    Thm env [] (∀ₒ m, ∀ₒ a, AppCompatAll a →ₒ AppCompatAll (liftT m a zero)) := by
  refine Thm.ind (Γ := [])
    (P := ∀ₒ a, AppCompatAll a →ₒ AppCompatAll (liftT (.bvar 1) a zero))
    (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c ha; orw_ [liftT_zero_n]; exact ha
  · ointro_c ih; ointro_c; ointro_c ha; olift_c ih
    have s := Thm.allE ih (by otype : Tm env _ (.bvar 1)); onorm_c at s
    orw_ [← liftT_lit1_add_zero (by otype) (by otype)]
    exact AppCompatAll_lift1 (by otype) (s.mp ha)

theorem AppCompatAll_liftT {m a : VExpr} (hm : Tm env Γ m) (ha : Tm env Γ a)
    (hac : Thm env Γ (AppCompatAll a)) :
    Thm env Γ (AppCompatAll (liftT m a zero)) := by
  have s := Thm.allE (Thm.allE (AppCompatAll_liftT_c (env := env)).weak0 hm) ha
  onorm_c at s; exact s.mp hac

end MultiLift

/-! ### Part 2: `CtxExtRel`, `LiftStRel`, `domT`, and `rzFamTyT` -/

/-- `CtxExtRel m Δ Δ'`: every `BDeriv natT Δ` judgment weakens to `Δ'` by `liftT m _ 0`. -/
def CtxExtRel (m Δ Δ' : VExpr) : VExpr :=
  ∀ₒ t1, ∀ₒ t2, ∀ₒ T,
    BDeriv natT Δ.lift.lift.lift t1 t2 T →ₒ
    BDeriv natT Δ'.lift.lift.lift (liftT m.lift.lift.lift t1 zero)
      (liftT m.lift.lift.lift t2 zero) (liftT m.lift.lift.lift T zero)

/-- `LiftStRel m st st'`: `st'` lifts `st` by `m` binders (`krT`, `rzT`, `krLevelT`, `flevelT`, `isLargeT`). -/
def LiftStRel (m st st' : VExpr) : VExpr :=
  ∀ₒ e,
    krT (liftT m.lift e zero) st'.lift =ₒ liftT m.lift (krT e st.lift) zero ∧ₒ
    rzT (liftT m.lift e zero) st'.lift =ₒ liftT m.lift (rzT e st.lift) zero ∧ₒ
    krLevelT (liftT m.lift e zero) st'.lift =ₒ krLevelT e st.lift ∧ₒ
    flevelT (liftT m.lift e zero) (stγ st'.lift) =ₒ flevelT e (stγ st.lift) ∧ₒ
    isLargeT (liftT m.lift e zero) (stγ st'.lift) =ₒ isLargeT e (stγ st.lift)

/-- Uniform small domain translation: `trueST` for `flevel = 1` (`Prop`), `krT D st` for `flevel ≥ 2`. -/
def domT (D st : VExpr) : VExpr :=
  ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (krT D st)

def rzFamTyBody : VExpr :=
  -- ctx: 0:p=(pair st K), 1:A, 2:f
  let st := fst (.bvar 0)
  let K := snd (.bvar 0)
  let D := fst (div 7 (.bvar 1))
  let B := snd (div 7 (.bvar 1))
  disp7 (mod 7 (.bvar 1))
    zero
    (piE K predTyCode)
    zero zero zero
    (piE (domT D st) (.app (.app (.bvar 2) B) (pair (extSt D st) (appE (liftT (lit 1) K zero) (bvarE zero)))))
    zero

def rzFamTyStep : VExpr := .lam fn2Ty (.lam nat (.lam nat rzFamTyBody))

/-- Target type of `rzT e st` for a Case-3 large type family `e : A` with `krT e st = K`. -/
def rzFamTyT (A st K : VExpr) : VExpr := srecFn rzFamTyStep A (pair st K)

section RelDomRzSimpTy
variable {m k : Nat} {mm Δ Δ' st st' D A K x : VExpr}

@[obj_simp] theorem CtxExtRel_liftN :
    (CtxExtRel mm Δ Δ').liftN m k = CtxExtRel (mm.liftN m k) (Δ.liftN m k) (Δ'.liftN m k) := by
  simp only [CtxExtRel, all_liftN_nr, imp_liftN, BDeriv_liftN, liftT_liftN, zero_liftN,
    VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] theorem CtxExtRel_inst :
    (CtxExtRel mm Δ Δ').inst x k = CtxExtRel (mm.inst x k) (Δ.inst x k) (Δ'.inst x k) := by
  simp only [CtxExtRel, all_inst_nr, imp_inst, BDeriv_inst, liftT_inst, zero_inst,
    VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] theorem LiftStRel_liftN :
    (LiftStRel mm st st').liftN m k = LiftStRel (mm.liftN m k) (st.liftN m k) (st'.liftN m k) := by
  simp only [LiftStRel, all_liftN_nr, conj_liftN, EqN_liftN, krT_liftN, rzT_liftN, krLevelT_liftN,
    flevelT_liftN, isLargeT_liftN, stγ_liftN, liftT_liftN, zero_liftN, VExpr_lift_nr,
    liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem LiftStRel_inst :
    (LiftStRel mm st st').inst x k = LiftStRel (mm.inst x k) (st.inst x k) (st'.inst x k) := by
  simp only [LiftStRel, all_inst_nr, conj_inst, EqN_inst, krT_inst, rzT_inst, krLevelT_inst,
    flevelT_inst, isLargeT_inst, stγ_inst, liftT_inst, zero_inst, VExpr_lift_nr,
    inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem domT_liftN :
    (domT D st).liftN m k = domT (D.liftN m k) (st.liftN m k) := by
  simp only [domT, obj_simp]

@[obj_simp] theorem domT_inst :
    (domT D st).inst x k = domT (D.inst x k) (st.inst x k) := by
  simp only [domT, obj_simp]

private theorem inert_rzFamTyStep : Inert rzFamTyStep :=
  inert_of_lift1_eq (by
    simp only [rzFamTyStep, rzFamTyBody, div, mod, fst, snd, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN,
      disp7_liftN, piE_liftN, predTyCode_liftN, domT_liftN, extSt_liftN, appE_liftN,
      liftT_liftN, lit_liftN, bvarE_liftN, zero_liftN, app2_liftN, fn_liftN,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem rzFamTyT_liftN :
    (rzFamTyT A st K).liftN m k = rzFamTyT (A.liftN m k) (st.liftN m k) (K.liftN m k) := by
  simp only [rzFamTyT, srecFn_liftN inert_rzFamTyStep, pair_liftN_nr]

@[obj_simp] theorem rzFamTyT_inst :
    (rzFamTyT A st K).inst x k = rzFamTyT (A.inst x k) (st.inst x k) (K.inst x k) := by
  simp only [rzFamTyT, srecFn_inst inert_rzFamTyStep, pair_inst_nr]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem CtxExtRelTy (hm : Tm env Γ mm) (hΔ : Tm env Γ Δ) (hΔ' : Tm env Γ Δ') :
    env.HasType Γ (CtxExtRel mm Δ Δ') (.sort .zero) := by unfold CtxExtRel; otype

theorem LiftStRelTy (hm : Tm env Γ mm) (hst : Tm env Γ st) (hst' : Tm env Γ st') :
    env.HasType Γ (LiftStRel mm st st') (.sort .zero) := by unfold LiftStRel; otype

theorem domTTy (hD : Tm env Γ D) (hst : Tm env Γ st) : Tm env Γ (domT D st) := by unfold domT; otype

private theorem rzFamTyBody_ty :
    env.HasType (nat :: nat :: fn2Ty :: Γ) rzFamTyBody nat := by
  unfold rzFamTyBody
  refine disp7Ty (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy ?_ Obj.zeroTy
  refine piETy (domTTy (by otype) (by otype)) ?_
  have hf : env.HasType (nat :: nat :: fn2Ty :: Γ) (.bvar 2) fn2Ty := by
    simpa only [inert_fn2Ty.liftN] using HasType.bvar (Γ := nat :: nat :: fn2Ty :: Γ) (.succ (.succ .zero))
  exact app_fn2_ty' hf (by otype) (by otype)

private theorem rzFamTyStep_ty : env.HasType [] rzFamTyStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT rzFamTyBody_ty))

theorem rzFamTyTTy (hA : Tm env Γ A) (hst : Tm env Γ st) (hK : Tm env Γ K) :
    Tm env Γ (rzFamTyT A st K) :=
  srecFn_ty rzFamTyStep_ty hA (pairTy hst hK)

end Ty
end RelDomRzSimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine CtxExtRelTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine LiftStRelTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine domTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine rzFamTyTTy ?_ ?_ ?_) <;> otype))

section RelDomRzLaws
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

/-! #### `CtxExtRel` and `LiftStRel` combinators -/

theorem CtxExtRel_apply {m Δ Δ' t1 t2 T : VExpr}
    (_hm : Tm env Γ m) (_hΔ : Tm env Γ Δ) (_hΔ' : Tm env Γ Δ')
    (ht1 : Tm env Γ t1) (ht2 : Tm env Γ t2) (hT : Tm env Γ T)
    (hrel : Thm env Γ (CtxExtRel m Δ Δ'))
    (hd : Thm env Γ (BDeriv natT Δ t1 t2 T)) :
    Thm env Γ (BDeriv natT Δ' (liftT m t1 zero) (liftT m t2 zero) (liftT m T zero)) := by
  unfold CtxExtRel at hrel
  have s := Thm.allE (Thm.allE (Thm.allE hrel ht1) ht2) hT; onorm_c at s
  exact s.mp hd

theorem CtxExtRel_zero {Δ : VExpr} (hΔ : Tm env Γ Δ) :
    Thm env Γ (CtxExtRel zero Δ Δ) := by
  unfold CtxExtRel; ointro_c; ointro_c; ointro_c; ointro_c hd
  orw_ [liftT_zero_n, liftT_zero_n, liftT_zero_n]; exact hd

theorem CtxExtRel_cons {X Δ : VExpr} (hX : Tm env Γ X) (hΔ : Tm env Γ Δ) :
    Thm env Γ (CtxExtRel (lit 1) Δ (S (pair X Δ))) := by
  unfold CtxExtRel; ointro_c; ointro_c; ointro_c; ointro_c hd
  exact bweak1_cons X.lift.lift.lift.lift (by otype) (by otype) (by otype) (by otype) (by otype) hd

theorem CtxExtRel_trans {m1 m2 Δ0 Δ1 Δ2 : VExpr}
    (hm1 : Tm env Γ m1) (hm2 : Tm env Γ m2)
    (hΔ0 : Tm env Γ Δ0) (hΔ1 : Tm env Γ Δ1) (hΔ2 : Tm env Γ Δ2)
    (h1 : Thm env Γ (CtxExtRel m1 Δ0 Δ1)) (h2 : Thm env Γ (CtxExtRel m2 Δ1 Δ2)) :
    Thm env Γ (CtxExtRel (add m2 m1) Δ0 Δ2) := by
  unfold CtxExtRel; ointro_c; ointro_c; ointro_c; ointro_c hd
  olift_c h1; olift_c h1; olift_c h1; olift_c h1
  olift_c h2; olift_c h2; olift_c h2; olift_c h2
  have d1 := CtxExtRel_apply (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) h1 hd
  have d2 := CtxExtRel_apply (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) h2 d1
  orw_ [liftT_add_zero, liftT_add_zero, liftT_add_zero] at d2
  exact d2

theorem LiftStRel_kr {m st st' e : VExpr}
    (hm : Tm env Γ m) (hst : Tm env Γ st) (hst' : Tm env Γ st') (he : Tm env Γ e)
    (hrel : Thm env Γ (LiftStRel m st st')) :
    Thm env Γ (krT (liftT m e zero) st' =ₒ liftT m (krT e st) zero) := by
  unfold LiftStRel at hrel
  have s := Thm.allE hrel he; onorm_c at s
  exact Thm.conjE1 (by otype) (by otype) s

theorem LiftStRel_rz {m st st' e : VExpr}
    (hm : Tm env Γ m) (hst : Tm env Γ st) (hst' : Tm env Γ st') (he : Tm env Γ e)
    (hrel : Thm env Γ (LiftStRel m st st')) :
    Thm env Γ (rzT (liftT m e zero) st' =ₒ liftT m (rzT e st) zero) := by
  unfold LiftStRel at hrel
  have s := Thm.allE hrel he; onorm_c at s
  exact Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s)

theorem LiftStRel_lvl {m st st' e : VExpr}
    (hm : Tm env Γ m) (hst : Tm env Γ st) (hst' : Tm env Γ st') (he : Tm env Γ e)
    (hrel : Thm env Γ (LiftStRel m st st')) :
    Thm env Γ (krLevelT (liftT m e zero) st' =ₒ krLevelT e st) := by
  unfold LiftStRel at hrel
  have s := Thm.allE hrel he; onorm_c at s
  exact Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s))

theorem LiftStRel_flevel {m st st' e : VExpr}
    (hm : Tm env Γ m) (hst : Tm env Γ st) (hst' : Tm env Γ st') (he : Tm env Γ e)
    (hrel : Thm env Γ (LiftStRel m st st')) :
    Thm env Γ (flevelT (liftT m e zero) (stγ st') =ₒ flevelT e (stγ st)) := by
  unfold LiftStRel at hrel
  have s := Thm.allE hrel he; onorm_c at s
  exact Thm.conjE1 (by otype) (by otype)
    (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s)))

theorem LiftStRel_isLarge {m st st' e : VExpr}
    (hm : Tm env Γ m) (hst : Tm env Γ st) (hst' : Tm env Γ st') (he : Tm env Γ e)
    (hrel : Thm env Γ (LiftStRel m st st')) :
    Thm env Γ (isLargeT (liftT m e zero) (stγ st') =ₒ isLargeT e (stγ st)) := by
  unfold LiftStRel at hrel
  have s := Thm.allE hrel he; onorm_c at s
  exact Thm.conjE2 (by otype) (by otype)
    (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s)))

theorem LiftStRel_zero {st : VExpr} (hst : Tm env Γ st) :
    Thm env Γ (LiftStRel zero st st) := by
  unfold LiftStRel; ointro_c
  refine Thm.conjI (by otype) (by otype) (by orw_ [liftT_zero_n, liftT_zero_n])
    (Thm.conjI (by otype) (by otype) (by orw_ [liftT_zero_n, liftT_zero_n])
      (Thm.conjI (by otype) (by otype) (by orw_ [liftT_zero_n])
        (Thm.conjI (by otype) (by otype) (by orw_ [liftT_zero_n]) (by orw_ [liftT_zero_n]))))

theorem LiftStRel_ext {D st : VExpr} (hD : Tm env Γ D) (hst : Tm env Γ st) :
    Thm env Γ (LiftStRel (lit 1) st (extSt D st)) := by
  unfold LiftStRel; ointro_c; onorm_c
  have hγe : Thm env (nat :: Γ) (stγ (extSt D.lift st.lift) =ₒ S (pair (sub (flevelT D.lift (stγ st.lift)) (lit 1)) (stγ st.lift))) := by
    unfold extSt; orw_ [stγ_pack]
  have hlg : Thm env (nat :: Γ) (isLargeT (liftT (lit 1) (.bvar 0) zero) (stγ (extSt D.lift st.lift)) =ₒ isLargeT (.bvar 0) (stγ st.lift)) := by
    have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_lift1_c (env := env)).weak0 (by otype : Tm env (nat :: Γ) (.bvar 0)))
      (by otype : Tm env (nat :: Γ) (sub (flevelT D.lift (stγ st.lift)) (lit 1)))) Obj.zeroTy) (by otype : Tm env (nat :: Γ) (stγ st.lift))
    onorm_c at s; orw_ [insLvlT_zero] at s
    orw_ [hγe, s]
  exact Thm.conjI (by otype) (by otype) (krT_lift1_ext (by otype) (by otype) (by otype))
    (Thm.conjI (by otype) (by otype) (rzT_lift1_ext (by otype) (by otype) (by otype))
      (Thm.conjI (by otype) (by otype) (krLevelT_lift1_ext (by otype) (by otype) (by otype))
        (Thm.conjI (by otype) (by otype) (by orw_ [hγe, flevelT_lift1_zero (by otype) (by otype) (by otype)]) hlg)))

theorem LiftStRel_trans {m1 m2 st0 st1 st2 : VExpr}
    (hm1 : Tm env Γ m1) (hm2 : Tm env Γ m2)
    (hst0 : Tm env Γ st0) (hst1 : Tm env Γ st1) (hst2 : Tm env Γ st2)
    (h1 : Thm env Γ (LiftStRel m1 st0 st1)) (h2 : Thm env Γ (LiftStRel m2 st1 st2)) :
    Thm env Γ (LiftStRel (add m2 m1) st0 st2) := by
  unfold LiftStRel; ointro_c; olift_c h1; olift_c h2
  refine Thm.conjI (by otype) (by otype) ?_
    (Thm.conjI (by otype) (by otype) ?_
      (Thm.conjI (by otype) (by otype) ?_
        (Thm.conjI (by otype) (by otype) ?_ ?_)))
  · orw_ [← liftT_add_zero (by otype) (by otype) (by otype),
      LiftStRel_kr (by otype) (by otype) (by otype) (by otype) h2,
      LiftStRel_kr (by otype) (by otype) (by otype) (by otype) h1,
      liftT_add_zero (by otype) (by otype) (by otype)]
  · orw_ [← liftT_add_zero (by otype) (by otype) (by otype),
      LiftStRel_rz (by otype) (by otype) (by otype) (by otype) h2,
      LiftStRel_rz (by otype) (by otype) (by otype) (by otype) h1,
      liftT_add_zero (by otype) (by otype) (by otype)]
  · orw_ [← liftT_add_zero (by otype) (by otype) (by otype),
      LiftStRel_lvl (by otype) (by otype) (by otype) (by otype) h2,
      LiftStRel_lvl (by otype) (by otype) (by otype) (by otype) h1]
  · orw_ [← liftT_add_zero (by otype) (by otype) (by otype),
      LiftStRel_flevel (by otype) (by otype) (by otype) (by otype) h2,
      LiftStRel_flevel (by otype) (by otype) (by otype) (by otype) h1]
  · orw_ [← liftT_add_zero (by otype) (by otype) (by otype),
      LiftStRel_isLarge (by otype) (by otype) (by otype) (by otype) h2,
      LiftStRel_isLarge (by otype) (by otype) (by otype) (by otype) h1]

/-! #### `domT` laws -/

theorem domT_of_flevel1 {D st : VExpr} (hD : Tm env Γ D) (hst : Tm env Γ st)
    (hf1 : Thm env Γ (flevelT D (stγ st) =ₒ lit 1)) :
    Thm env Γ (domT D st =ₒ trueST) := by
  unfold domT; orw_ [hf1, lit_sub 1 1, ifzT_zero]

theorem domT_of_flevel_ge2 {D st : VExpr} (hD : Tm env Γ D) (hst : Tm env Γ st)
    (hf2 : Thm env Γ (lit 2 ≤ₒ flevelT D (stγ st))) :
    Thm env Γ (domT D st =ₒ krT D st) := by
  unfold domT
  exact ifzT_of_pos (by otype) trueSTTy (by otype) (zero_lt_sub1_of_ge2 (by otype) hf2)

theorem LiftStRel_domT {m st st' D : VExpr}
    (hm : Tm env Γ m) (hst : Tm env Γ st) (hst' : Tm env Γ st') (hD : Tm env Γ D)
    (hrel : Thm env Γ (LiftStRel m st st')) :
    Thm env Γ (domT (liftT m D zero) st' =ₒ liftT m (domT D st) zero) := by
  unfold domT
  orw_ [LiftStRel_flevel hm hst hst' hD hrel, LiftStRel_kr hm hst hst' hD hrel]
  refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT D (stγ st)) (lit 1))) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, liftT_trueST (by otype) Obj.zeroTy]
  · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ, ifzT_succ]

theorem domT_lift1_ext {D0 D st : VExpr} (hD0 : Tm env Γ D0) (hD : Tm env Γ D) (hst : Tm env Γ st) :
    Thm env Γ (domT (liftT (lit 1) D zero) (extSt D0 st) =ₒ liftT (lit 1) (domT D st) zero) :=
  LiftStRel_domT (litTy 1) hst (extStTy hD0 hst) hD (LiftStRel_ext hD0 hst)

theorem domT_inst_zero_small {D B a st : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hfl : Thm env Γ (flevelT a (stγ st) =ₒ sub (flevelT D (stγ st)) (lit 1)))
    (hle1 : Thm env Γ (sub (flevelT a (stγ st)) (lit 1) =ₒ zero))
    (hsm : Thm env Γ (isLargeT a (stγ st) =ₒ zero))
    (hac : Thm env Γ (AppCompatAll a))
    (hwf : Thm env Γ (∀ₒ v, instL1T (krT a st).lift v =ₒ (krT a st).lift)) :
    Thm env Γ (domT (instT B a zero) st =ₒ instT (domT B (extSt D st)) (krT a st) zero) := by
  unfold domT
  have hγe : Thm env Γ (stγ (extSt D st) =ₒ S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st))) := by
    unfold extSt; orw_ [stγ_pack]
  have hflB : Thm env Γ (flevelT (instT B a zero) (stγ st) =ₒ flevelT B (stγ (extSt D st))) := by
    orw_ [flevelT_inst_zero hB ha (by otype), hfl, hγe]
  orw_ [hflB, krT_inst_zero_small hB hD ha hst hfl hle1 hsm hac hwf]
  refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT B (stγ (extSt D st))) (lit 1))) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, instT_trueST (by otype) Obj.zeroTy]
  · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ, ifzT_succ]

/-! #### `rzFamTyT` unfolding and substitution laws -/

private theorem rzFamTyBody_inst_red {f A p : VExpr} :
    ((rzFamTyBody.inst f 2).inst A 1).inst p 0 =
    disp7 (mod 7 A)
      zero
      (piE (snd p) predTyCode)
      zero zero zero
      (piE (domT (fst (div 7 A)) (fst p))
        (.app (.app f (snd (div 7 A))) (pair (extSt (fst (div 7 A)) (fst p)) (appE (liftT (lit 1) (snd p) zero) (bvarE zero)))))
      zero := by
  simp only [rzFamTyBody, obj_simp, pair_inst_nr, VExpr.inst, instVar,
    Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, inst_lift]

private theorem rzFamTyT_unfold {A st K : VExpr}
    (hA : Tm env Γ A) (hst : Tm env Γ st) (hK : Tm env Γ K) :
    Thm env Γ (rzFamTyT A st K =ₒ
      disp7 (mod 7 A)
        zero
        (piE K predTyCode)
        zero zero zero
        (piE (domT (fst (div 7 A)) st)
          (rzFamTyT (snd (div 7 A)) (extSt (fst (div 7 A)) st) (appE (liftT (lit 1) K zero) (bvarE zero))))
        zero) := by
  have hext : ∀ {Δ : List VExpr} {f g e p : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ p →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ p', .app (.app f.lift.lift e') p' =ₒ .app (.app g.lift.lift e') p') →
      Thm env Δ (.app (.app (.app rzFamTyStep f) e) p =ₒ .app (.app (.app rzFamTyStep g) e) p) := by
    intro Δ f g e p hf hg he hp hagree
    have bf := beta_srecFn rzFamTyBody_ty hf he hp
    have bg := beta_srecFn rzFamTyBody_ty hg he hp
    rw [rzFamTyBody_inst_red] at bf bg
    have hsf := srecStep_app_ty rzFamTyStep_ty hf he hp
    have hsg := srecStep_app_ty rzFamTyStep_ty hg he hp
    have mkft : Tm env Δ (piE (domT (fst (div 7 e)) (fst p))
        (.app (.app f (snd (div 7 e))) (pair (extSt (fst (div 7 e)) (fst p))
          (appE (liftT (lit 1) (snd p) zero) (bvarE zero))))) :=
      piETy (by otype) (app_fn2_ty' hf (by otype) (by otype))
    have mkgt : Tm env Δ (piE (domT (fst (div 7 e)) (fst p))
        (.app (.app g (snd (div 7 e))) (pair (extSt (fst (div 7 e)) (fst p))
          (appE (liftT (lit 1) (snd p) zero) (bvarE zero))))) :=
      piETy (by otype) (app_fn2_ty' hg (by otype) (by otype))
    have hmod : Tm env Δ (mod 7 e) := by otype
    have hpi : Tm env Δ (piE (snd p) predTyCode) := by otype
    have hdf := disp7Ty hmod Obj.zeroTy hpi Obj.zeroTy Obj.zeroTy Obj.zeroTy mkft Obj.zeroTy
    have hdg := disp7Ty hmod Obj.zeroTy hpi Obj.zeroTy Obj.zeroTy Obj.zeroTy mkgt Obj.zeroTy
    have hlt7 : Thm env Δ (mod 7 e <ₒ lit 7) :=
      Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
    have hmid : Thm env Δ (
      disp7 (mod 7 e) zero (piE (snd p) predTyCode) zero zero zero
        (piE (domT (fst (div 7 e)) (fst p))
          (.app (.app f (snd (div 7 e))) (pair (extSt (fst (div 7 e)) (fst p))
            (appE (liftT (lit 1) (snd p) zero) (bvarE zero))))) zero =ₒ
      disp7 (mod 7 e) zero (piE (snd p) predTyCode) zero zero zero
        (piE (domT (fst (div 7 e)) (fst p))
          (.app (.app g (snd (div 7 e))) (pair (extSt (fst (div 7 e)) (fst p))
            (appE (liftT (lit 1) (snd p) zero) (bvarE zero))))) zero) := by
      refine Bimodal.cases_lt_lit 7 hmod (EqNTy hdf hdg) hlt7 fun t ht => ?_
      ointro_c hm; olift_c hagree
      have hm' : Thm env ((mod 7 e =ₒ lit t) :: Δ) (mod 7 e.lift =ₒ lit t) := hm.cast (by simp only [VExpr.lift, obj_simp])
      have hfp1 : env.HasType ((mod 7 e =ₒ lit t) :: Δ) f.lift fn2Ty := by unfold VExpr.lift; simpa only [inert_fn2Ty.liftN] using hf.weak (B := mod 7 e =ₒ lit t)
      have hgp1 : env.HasType ((mod 7 e =ₒ lit t) :: Δ) g.lift fn2Ty := by unfold VExpr.lift; simpa only [inert_fn2Ty.liftN] using hg.weak (B := mod 7 e =ₒ lit t)
      have hmod1 : Tm env ((mod 7 e =ₒ lit t) :: Δ) (app2 (fn (modC 7 (var 0))) zero (VExpr.liftN 1 e 0)) := by otype
      have hpi1 : Tm env ((mod 7 e =ₒ lit t) :: Δ) (piE (snd p.lift) predTyCode) := by otype
      have mkft1 : Tm env ((mod 7 e =ₒ lit t) :: Δ) (piE (domT (fst (div 7 e.lift)) (fst p.lift))
          (.app (.app f.lift (snd (div 7 e.lift))) (pair (extSt (fst (div 7 e.lift)) (fst p.lift))
            (appE (liftT (lit 1) (snd p.lift) zero) (bvarE zero))))) :=
        piETy (by otype) (app_fn2_ty' hfp1 (by otype) (by otype))
      have mkgt1 : Tm env ((mod 7 e =ₒ lit t) :: Δ) (piE (domT (fst (div 7 e.lift)) (fst p.lift))
          (.app (.app g.lift (snd (div 7 e.lift))) (pair (extSt (fst (div 7 e.lift)) (fst p.lift))
            (appE (liftT (lit 1) (snd p.lift) zero) (bvarE zero))))) :=
        piETy (by otype) (app_fn2_ty' hgp1 (by otype) (by otype))
      have hdf1 := disp7Ty hmod1 Obj.zeroTy hpi1 Obj.zeroTy Obj.zeroTy Obj.zeroTy mkft1 Obj.zeroTy
      have hdg1 := disp7Ty hmod1 Obj.zeroTy hpi1 Obj.zeroTy Obj.zeroTy Obj.zeroTy mkgt1 Obj.zeroTy
      match t, ht with
      | 0, _ =>
        exact (otrans (disp7_0 hmod1 Obj.zeroTy hpi1 Obj.zeroTy Obj.zeroTy Obj.zeroTy mkft1 Obj.zeroTy hm)
          (osymm (disp7_0 hmod1 Obj.zeroTy hpi1 Obj.zeroTy Obj.zeroTy Obj.zeroTy mkgt1 Obj.zeroTy hm) hdg1 Obj.zeroTy)
          hdf1 Obj.zeroTy hdg1).cast (by simp only [VExpr.lift, obj_simp])
      | 1, _ =>
        exact (otrans (disp7_1 hmod1 Obj.zeroTy hpi1 Obj.zeroTy Obj.zeroTy Obj.zeroTy mkft1 Obj.zeroTy hm)
          (osymm (disp7_1 hmod1 Obj.zeroTy hpi1 Obj.zeroTy Obj.zeroTy Obj.zeroTy mkgt1 Obj.zeroTy hm) hdg1 hpi1)
          hdf1 hpi1 hdg1).cast (by simp only [VExpr.lift, obj_simp])
      | 2, _ =>
        exact (otrans (disp7_2 hmod1 Obj.zeroTy hpi1 Obj.zeroTy Obj.zeroTy Obj.zeroTy mkft1 Obj.zeroTy hm)
          (osymm (disp7_2 hmod1 Obj.zeroTy hpi1 Obj.zeroTy Obj.zeroTy Obj.zeroTy mkgt1 Obj.zeroTy hm) hdg1 Obj.zeroTy)
          hdf1 Obj.zeroTy hdg1).cast (by simp only [VExpr.lift, obj_simp])
      | 3, _ =>
        exact (otrans (disp7_3 hmod1 Obj.zeroTy hpi1 Obj.zeroTy Obj.zeroTy Obj.zeroTy mkft1 Obj.zeroTy hm)
          (osymm (disp7_3 hmod1 Obj.zeroTy hpi1 Obj.zeroTy Obj.zeroTy Obj.zeroTy mkgt1 Obj.zeroTy hm) hdg1 Obj.zeroTy)
          hdf1 Obj.zeroTy hdg1).cast (by simp only [VExpr.lift, obj_simp])
      | 4, _ =>
        exact (otrans (disp7_4 hmod1 Obj.zeroTy hpi1 Obj.zeroTy Obj.zeroTy Obj.zeroTy mkft1 Obj.zeroTy hm)
          (osymm (disp7_4 hmod1 Obj.zeroTy hpi1 Obj.zeroTy Obj.zeroTy Obj.zeroTy mkgt1 Obj.zeroTy hm) hdg1 Obj.zeroTy)
          hdf1 Obj.zeroTy hdg1).cast (by simp only [VExpr.lift, obj_simp])
      | 5, _ =>
        have hlt := lt_of_le_of_lt (by otype : Tm env ((mod 7 e =ₒ lit 5) :: Δ) (snd (div 7 e.lift)))
          (by otype : Tm env ((mod 7 e =ₒ lit 5) :: Δ) (div 7 e.lift)) (by otype : Tm env ((mod 7 e =ₒ lit 5) :: Δ) e.lift) (Obj.snd_le (by otype))
          (tag7_sub_lt (by decide) (by decide) (by otype : Tm env ((mod 7 e =ₒ lit 5) :: Δ) e.lift) hm')
        have s := Thm.allE hagree (by otype : Tm env ((mod 7 e =ₒ lit 5) :: Δ) (snd (div 7 e.lift))); onorm_c at s
        have hfe := Thm.allE (s.mp hlt) (by otype : Tm env ((mod 7 e =ₒ lit 5) :: Δ) (pair (extSt (fst (div 7 e.lift)) (fst p.lift))
          (appE (liftT (lit 1) (snd p.lift) zero) (bvarE zero))))
        onorm_c at hfe
        have hcon := Thm.congr (f := piE (domT (fst (div 7 e.lift.lift)) (fst p.lift.lift)) (.bvar 0))
          (by otype) (app_fn2_ty' hfp1 (by otype) (by otype)) (app_fn2_ty' hgp1 (by otype) (by otype)) hfe
        onorm_c at hcon
        exact (otrans (disp7_5 hmod1 Obj.zeroTy hpi1 Obj.zeroTy Obj.zeroTy Obj.zeroTy mkft1 Obj.zeroTy hm)
          (otrans hcon (osymm (disp7_5 hmod1 Obj.zeroTy hpi1 Obj.zeroTy Obj.zeroTy Obj.zeroTy mkgt1 Obj.zeroTy hm) hdg1 mkgt1) mkft1 mkgt1 hdg1)
          hdf1 mkft1 hdg1).cast (by simp only [VExpr.lift, obj_simp])
      | 6, _ =>
        exact (otrans (disp7_6 hmod1 Obj.zeroTy hpi1 Obj.zeroTy Obj.zeroTy Obj.zeroTy mkft1 Obj.zeroTy hm)
          (osymm (disp7_6 hmod1 Obj.zeroTy hpi1 Obj.zeroTy Obj.zeroTy Obj.zeroTy mkgt1 Obj.zeroTy hm) hdg1 Obj.zeroTy)
          hdf1 Obj.zeroTy hdg1).cast (by simp only [VExpr.lift, obj_simp])
    exact otrans bf (otrans hmid (osymm bg hsg hdg) hdf hdg hsg) hsf hdf hsg
  have hu := srecFn_unfold inert_rzFamTyStep rzFamTyStep_ty hext hA (pairTy hst hK)
  have hb := beta_srecFn rzFamTyBody_ty (srecFnLam_ty rzFamTyStep_ty) hA (pairTy hst hK)
  rw [rzFamTyBody_inst_red] at hb
  have hsl := srecStep_app_ty rzFamTyStep_ty (srecFnLam_ty rzFamTyStep_ty) hA (pairTy hst hK)
  have hrec := srecLam_app inert_rzFamTyStep rzFamTyStep_ty (by otype : Tm env Γ (snd (div 7 A)))
    (by otype : Tm env Γ (pair (extSt (fst (div 7 A)) (fst (pair st K)))
      (appE (liftT (lit 1) (snd (pair st K)) zero) (bvarE zero))))
  have hdl : Tm env Γ (disp7 (mod 7 A) zero (piE (snd (pair st K)) predTyCode) zero zero zero
      (piE (domT (fst (div 7 A)) (fst (pair st K)))
        (.app (.app (srecFnLam rzFamTyStep) (snd (div 7 A)))
          (pair (extSt (fst (div 7 A)) (fst (pair st K)))
            (appE (liftT (lit 1) (snd (pair st K)) zero) (bvarE zero))))) zero) :=
    disp7Ty (by otype : Tm env Γ (mod 7 A)) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy
      (piETy (by otype) (app_fn2_ty' (srecFnLam_ty rzFamTyStep_ty) (by otype) (by otype))) Obj.zeroTy
  have hdl2 : Tm env Γ (disp7 (mod 7 A) zero (piE (snd (pair st K)) predTyCode) zero zero zero
      (piE (domT (fst (div 7 A)) (fst (pair st K)))
        (srecFn rzFamTyStep (snd (div 7 A))
          (pair (extSt (fst (div 7 A)) (fst (pair st K)))
            (appE (liftT (lit 1) (snd (pair st K)) zero) (bvarE zero))))) zero) :=
    disp7Ty (by otype : Tm env Γ (mod 7 A)) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy
      (piETy (by otype) (srecFn_ty rzFamTyStep_ty (by otype) (by otype))) Obj.zeroTy
  have h1 := otrans hu hb (srecFn_ty rzFamTyStep_ty hA (pairTy hst hK)) hsl hdl
  have hcon := Thm.congr (f := disp7 (mod 7 A.lift) zero (piE (snd (pair st.lift K.lift)) predTyCode) zero zero zero
      (piE (domT (fst (div 7 A.lift)) (fst (pair st.lift K.lift))) (.bvar 0)) zero)
    (by otype) (app_fn2_ty' (srecFnLam_ty rzFamTyStep_ty) (by otype) (by otype))
    (srecFn_ty rzFamTyStep_ty (by otype) (by otype)) hrec
  onorm_c at hcon
  have h2 := otrans h1 hcon (srecFn_ty rzFamTyStep_ty hA (pairTy hst hK)) hdl hdl2
  rw [show srecFn rzFamTyStep A (pair st K) = rzFamTyT A st K by unfold rzFamTyT; rfl,
    show srecFn rzFamTyStep (snd (div 7 A)) (pair (extSt (fst (div 7 A)) (fst (pair st K)))
      (appE (liftT (lit 1) (snd (pair st K)) zero) (bvarE zero))) =
      rzFamTyT (snd (div 7 A)) (extSt (fst (div 7 A)) (fst (pair st K)))
        (appE (liftT (lit 1) (snd (pair st K)) zero) (bvarE zero)) by unfold rzFamTyT; rfl] at h2
  orw_ [fst_pair hst hK, snd_pair hst hK] at h2
  exact h2

theorem rzFamTyT_sort {u st K : VExpr} (hu : Tm env Γ u) (hst : Tm env Γ st) (hK : Tm env Γ K) :
    Thm env Γ (rzFamTyT (sortE u) st K =ₒ piE K predTyCode) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) hu (litTy 1) (lit_lt (by decide))
  have h1 := rzFamTyT_unfold (sortETy hu) hst hK
  unfold sortE at h1 ⊢
  orw_ [h1, disp7_1 (heq := hm)]

theorem rzFamTyT_pi {D B st K : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hst : Tm env Γ st) (hK : Tm env Γ K) :
    Thm env Γ (rzFamTyT (piE D B) st K =ₒ
      piE (domT D st) (rzFamTyT B (extSt D st) (appE (liftT (lit 1) K zero) (bvarE zero)))) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (pairTy hD hB) (litTy 5) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (pairTy hD hB) (litTy 5) (lit_lt (by decide))
  have h1 := rzFamTyT_unfold (piETy hD hB) hst hK
  unfold piE at h1 ⊢
  orw_ [h1, disp7_5 (heq := hm), hd, fst_pair hD hB, snd_pair hD hB]

theorem rzFamTyT_motiveTyT {u st K : VExpr} (hu : Tm env Γ u) (hst : Tm env Γ st) (hK : Tm env Γ K) :
    Thm env Γ (rzFamTyT (motiveTyT u) st K =ₒ
      piE natCode (piE (appE (liftT (lit 1) K zero) (bvarE zero)) predTyCode)) := by
  have hflN : Thm env Γ (flevelT (numT (encExpr nat)) (stγ st) =ₒ lit 2) := by
    have h := flevelT_of_expr nat [] (by simp [nat, VExpr.ClosedN]) (by simp [nat, ConstLevelsWF]) (by otype : Tm env Γ (stγ st))
    simpa [consLits, Friedman.flevel, nat] using h
  have hkrN : Thm env Γ (krT (numT (encExpr nat)) st =ₒ natCode) := by
    have hc : Thm env Γ (numT (encExpr nat) =ₒ constE (numT (encName ``Nat)) (numT (encList encLevel []))) := by
      unfold nat; exact numT_enc_const ``Nat []
    have hne : Thm env Γ (zero <ₒ eqzT (numT (encName ``Nat)) (numT (encName ``Nat.rec))) :=
      eqzT_pos_of_ne (numTTy _) (numTTy _) (Bimodal.numT_ne (by decide : encName ``Nat ≠ encName ``Nat.rec))
    unfold natCode; orw_ [hc, krT_const, ← hc, hflN]
    rw [show lit 2 = S (lit 1) from rfl]
    orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]
  have hdomN : Thm env Γ (domT (numT (encExpr nat)) st =ₒ natCode) := by
    orw_ [domT_of_flevel_ge2 (by otype) hst (by orw_ [hflN]; exact le_refl (litTy 2)), hkrN]
  have hp := rzFamTyT_pi (by otype : Tm env Γ (numT (encExpr nat))) (sortETy hu) hst hK
  have hs := rzFamTyT_sort hu (extStTy (by otype : Tm env Γ (numT (encExpr nat))) hst)
    (by otype : Tm env Γ (appE (liftT (lit 1) K zero) (bvarE zero)))
  unfold motiveTyT piE; unfold piE sortE at hp hs
  orw_ [hp, hdomN, hs]

set_option maxHeartbeats 2400000 in
private theorem instT_rzFamTyT_ge_c :
    Thm env [] (∀ₒ A, ∀ₒ γ, ∀ₒ σk, ∀ₒ σr, ∀ₒ σv, ∀ₒ sh, ∀ₒ K, ∀ₒ t, ∀ₒ k,
      isLargeFamT A =ₒ zero →ₒ k ≤ₒ sh →ₒ (∀ₒ v, instL1T t v =ₒ t) →ₒ
      instT (rzFamTyT A (packSt γ σk σr σv (S sh)) K) t k =ₒ
        rzFamTyT A (packSt γ (instListT t k σk) (instListT t k σr) σv sh) (instT K t k)) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c
  ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
  ointro_c hlf; ointro_c hle; ointro_c hwf
  -- ctx: 0:hwf, 1:hle, 2:hlf, 3:k, 4:t, 5:K, 6:sh, 7:σv, 8:σr, 9:σk, 10:γ, 11:ih, 12:A
  ohave hlt : (mod 7 (.bvar 12) <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype))
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 12))) (by otype) hlt fun tg htg => ?_
  ointro_c htag; olift_c ih; olift_c hlf; olift_c hle; olift_c hwf
  -- ctx: 0:htag, 1:hwf, 2:hle, 3:hlf, 4:k, 5:t, 6:K, 7:sh, 8:σv, 9:σr, 10:σk, 11:γ, 12:ih, 13:A
  match tg, htg with
  | 0, _ =>
    have heq := expr_decomp_bvar (by otype : Tm env _ (.bvar 13)) htag
    orw_ [heq, bvarE_eq_mul7 (by otype), isLargeFamT_bvar_mul (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 1, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_sort (by otype : Tm env Γc (.bvar 13)) htag
    have h1 := rzFamTyT_sort (by otype : Tm env Γc (div 7 (.bvar 13))) (by otype : Tm env Γc (packSt (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8) (S (.bvar 7)))) (by otype : Tm env Γc (.bvar 6))
    have h2 := rzFamTyT_sort (by otype : Tm env Γc (div 7 (.bvar 13))) (by otype : Tm env Γc (packSt (.bvar 11) (instListT (.bvar 5) (.bvar 4) (.bvar 10)) (instListT (.bvar 5) (.bvar 4) (.bvar 9)) (.bvar 8) (.bvar 7))) (by otype : Tm env Γc (instT (.bvar 6) (.bvar 5) (.bvar 4)))
    have hp := instT_closed_expr predTy 0 (by simp [predTy, nat, VExpr.ClosedN]) (by otype : Tm env Γc (.bvar 5)) (STy (by otype : Tm env Γc (.bvar 4))) (zero_le (STy (by otype)))
    unfold predTyCode sortE piE tagT at h1 h2
    orw_ [heq]; unfold sortE tagT; orw_ [h1, h2, instT_forallE (by otype) (by otype) (by otype) (by otype), hp]
  | 2, _ =>
    have heq := expr_decomp_const (by otype : Tm env _ (.bvar 13)) htag
    orw_ [heq] at hlf; unfold constE at hlf; orw_ [isLargeFamT_const_p (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 3, _ =>
    have heq := expr_decomp_app (by otype : Tm env _ (.bvar 13)) htag
    orw_ [heq, isLargeFamT_app (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 4, _ =>
    have heq := expr_decomp_lam (by otype : Tm env _ (.bvar 13)) htag
    orw_ [heq, isLargeFamT_lam (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 5, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have hA_t : Tm env Γc (.bvar 13) := by otype
    have hγ_t : Tm env Γc (.bvar 11) := by otype
    have hσk_t : Tm env Γc (.bvar 10) := by otype
    have hσr_t : Tm env Γc (.bvar 9) := by otype
    have hσv_t : Tm env Γc (.bvar 8) := by otype
    have hsh_t : Tm env Γc (.bvar 7) := by otype
    have hK_t : Tm env Γc (.bvar 6) := by otype
    have ht_t : Tm env Γc (.bvar 5) := by otype
    have hk_t : Tm env Γc (.bvar 4) := by otype
    have hdiv_t : Tm env Γc (div 7 (.bvar 13)) := by otype
    have hD_t : Tm env Γc (fst (div 7 (.bvar 13))) := by otype
    have hB_t : Tm env Γc (snd (div 7 (.bvar 13))) := by otype
    have hst1_t : Tm env Γc (packSt (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8) (S (.bvar 7))) :=
      packStTy hγ_t hσk_t hσr_t hσv_t (STy hsh_t)
    have hσki_t : Tm env Γc (instListT (.bvar 5) (.bvar 4) (.bvar 10)) := instListTTy ht_t hk_t hσk_t
    have hσri_t : Tm env Γc (instListT (.bvar 5) (.bvar 4) (.bvar 9)) := instListTTy ht_t hk_t hσr_t
    have hst2_t : Tm env Γc (packSt (.bvar 11) (instListT (.bvar 5) (.bvar 4) (.bvar 10)) (instListT (.bvar 5) (.bvar 4) (.bvar 9)) (.bvar 8) (.bvar 7)) :=
      packStTy hγ_t hσki_t hσri_t hσv_t hsh_t
    have hKi_t : Tm env Γc (instT (.bvar 6) (.bvar 5) (.bvar 4)) := by otype
    have hK1_t : Tm env Γc (liftT (lit 1) (.bvar 6) zero) := by otype
    have hdiv := tag7_sub_lt (by decide) (by decide) hA_t htag
    have hBlt := lt_of_le_of_lt hB_t hdiv_t hA_t (Obj.snd_le hdiv_t) hdiv
    have heq := expr_decomp_pi hA_t htag
    orw_ [heq, isLargeFamT_pi hD_t hB_t] at hlf
    have hlfB := (add_eq_zero_both' (NoLargeSortTTy hD_t) (isLargeFamTTy hB_t) hlf).2
    have hDkr : Thm env Γc (instT (krT (fst (div 7 (.bvar 13))) (packSt (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8) (S (.bvar 7)))) (.bvar 5) (.bvar 4) =ₒ
        krT (fst (div 7 (.bvar 13))) (packSt (.bvar 11) (instListT (.bvar 5) (.bvar 4) (.bvar 10)) (instListT (.bvar 5) (.bvar 4) (.bvar 9)) (.bvar 8) (.bvar 7))) := by
      have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
        (instT_krRzT_ge_c (env := env)).weak0 hD_t) hγ_t) hσk_t) hσr_t) hσv_t) hsh_t) ht_t) hk_t
      onorm_c at s; exact Thm.conjE1 (by otype) (by otype) ((s.mp hle).mp hwf)
    have hdom : Thm env Γc (instT (domT (fst (div 7 (.bvar 13))) (packSt (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8) (S (.bvar 7)))) (.bvar 5) (.bvar 4) =ₒ
        domT (fst (div 7 (.bvar 13))) (packSt (.bvar 11) (instListT (.bvar 5) (.bvar 4) (.bvar 10)) (instListT (.bvar 5) (.bvar 4) (.bvar 9)) (.bvar 8) (.bvar 7))) := by
      unfold domT; orw_ [stγ_pack hγ_t hσk_t hσr_t hσv_t (STy hsh_t), stγ_pack hγ_t hσki_t hσri_t hσv_t hsh_t]
      refine cases_zero_succ (subTy (flevelTTy hD_t hγ_t) (litTy 1)) (by otype) ?_ ?_
      · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, instT_trueST (by otype) (by otype)]
      · ointro_c; ointro_c hS
        orw_ [hS, ifzT_succ, ifzT_succ]
        exact (hDkr.weak (A := nat)).weak.cast (by simp only [VExpr.lift, obj_simp])
    have hK' : Thm env Γc (instT (appE (liftT (lit 1) (.bvar 6) zero) (bvarE zero)) (.bvar 5) (S (.bvar 4)) =ₒ
        appE (liftT (lit 1) (instT (.bvar 6) (.bvar 5) (.bvar 4)) zero) (bvarE zero)) := by
      unfold appE tagT
      orw_ [instT_app hK1_t (bvarETy Obj.zeroTy) ht_t (STy hk_t),
        instT_liftT_lo hK_t ht_t Obj.zeroTy hk_t (zero_le hk_t),
        instT_bvarE_lt Obj.zeroTy ht_t (STy hk_t) (zero_lt_succ hk_t)]
    have hcommk := instListT_liftListT_lo hσk_t ht_t Obj.zeroTy hk_t (zero_le hk_t)
    have hcommr := instListT_liftListT_lo hσr_t ht_t Obj.zeroTy hk_t (zero_le hk_t)
    have htp := instT_closed_expr truePred 0 (by simp [truePred, nat, trueS, VExpr.ClosedN]) ht_t (STy hk_t) (zero_le (STy hk_t))
    have s0 := Thm.allE ih hB_t; onorm_c at s0
    have s1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (s0.mp hBlt)
      (STy (pairTy (subTy (flevelTTy hD_t hγ_t) (litTy 1)) hγ_t)))
      (STy (pairTy (bvarETy Obj.zeroTy) (liftListTTy (litTy 1) Obj.zeroTy hσk_t))))
      (STy (pairTy truePredCodeTy (liftListTTy (litTy 1) Obj.zeroTy hσr_t))))
      (STy (pairTy param0CodeTy hσv_t)))
      (STy hsh_t))
      (appETy hK1_t (bvarETy Obj.zeroTy)))
      ht_t) (STy hk_t)
    onorm_c at s1
    have hihB := ((s1.mp hlfB).mp (succ_le_succ hk_t hsh_t hle)).mp hwf
    orw_ [instListT_cons ht_t (STy hk_t) (bvarETy Obj.zeroTy) (liftListTTy (litTy 1) Obj.zeroTy hσk_t),
      instListT_cons ht_t (STy hk_t) truePredCodeTy (liftListTTy (litTy 1) Obj.zeroTy hσr_t),
      instT_bvarE_lt Obj.zeroTy ht_t (STy hk_t) (zero_lt_succ hk_t),
      hcommk, hcommr, hK'] at hihB
    unfold truePredCode at hihB; orw_ [htp] at hihB
    have hp1 := rzFamTyT_pi hD_t hB_t hst1_t hK_t
    have hp2 := rzFamTyT_pi hD_t hB_t hst2_t hKi_t
    have hext1 := extSt_pack hD_t hγ_t hσk_t hσr_t hσv_t (STy hsh_t)
    have hext2 := extSt_pack hD_t hγ_t hσki_t hσri_t hσv_t hsh_t
    have hif := instT_forallE (domTTy hD_t hst1_t)
      (rzFamTyTTy hB_t (extStTy hD_t hst1_t) (appETy hK1_t (bvarETy Obj.zeroTy)))
      ht_t hk_t
    unfold piE tagT at hp1 hp2
    orw_ [heq]; unfold piE tagT
    orw_ [hp1, hp2]; orw_ [hif]; orw_ [hdom, hext1, hext2]; unfold truePredCode; orw_ [hihB]
  | 6, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_proj (by otype : Tm env Γc (.bvar 13)) htag
    orw_ [heq, isLargeFamT_proj (by otype : Tm env Γc (fst (div 7 (.bvar 13))))
      (by otype : Tm env Γc (fst (snd (div 7 (.bvar 13))))) (by otype : Tm env Γc (snd (snd (div 7 (.bvar 13)))))] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)

set_option maxHeartbeats 2400000 in
private theorem rzFamTyT_inst_src_c :
    Thm env [] (∀ₒ A, ∀ₒ a, ∀ₒ j, ∀ₒ γ, ∀ₒ σk, ∀ₒ σr, ∀ₒ σv, ∀ₒ sh, ∀ₒ K,
      isLargeFamT A =ₒ zero →ₒ
      j ≤ₒ lenListT σk →ₒ j ≤ₒ lenListT σr →ₒ j ≤ₒ lenListT σv →ₒ
      isLargeT (liftT j a zero) γ =ₒ zero →ₒ AppCompatAll a →ₒ
      rzFamTyT (instT A a j) (packSt γ σk σr σv sh) K =ₒ
      rzFamTyT A (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh) K) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c
  ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
  ointro_c hlf; ointro_c hlek; ointro_c hler; ointro_c hlev; ointro_c hsm; ointro_c hac
  -- ctx: 0:hac, 1:hsm, 2:hlev, 3:hler, 4:hlek, 5:hlf, 6:K, 7:sh, 8:σv, 9:σr, 10:σk, 11:γ, 12:j, 13:a, 14:ih, 15:A
  ohave hlt : (mod 7 (.bvar 15) <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype))
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 15))) (by otype) hlt fun tg htg => ?_
  ointro_c htag; olift_c ih; olift_c hlf; olift_c hlek; olift_c hler; olift_c hlev; olift_c hsm; olift_c hac
  -- ctx: 0:htag, 1:hac, 2:hsm, 3:hlev, 4:hler, 5:hlek, 6:hlf, 7:K, 8:sh, 9:σv, 10:σr, 11:σk, 12:γ, 13:j, 14:a, 15:ih, 16:A
  match tg, htg with
  | 0, _ =>
    have heq := expr_decomp_bvar (by otype : Tm env _ (.bvar 16)) htag
    orw_ [heq, bvarE_eq_mul7 (by otype), isLargeFamT_bvar_mul (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 1, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_sort (by otype : Tm env Γc (.bvar 16)) htag
    have h1 := rzFamTyT_sort (by otype : Tm env Γc (div 7 (.bvar 16))) (by otype : Tm env Γc (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8))) (by otype : Tm env Γc (.bvar 7))
    have h2 := rzFamTyT_sort (by otype : Tm env Γc (div 7 (.bvar 16)))
      (by otype : Tm env Γc (packSt (insLvlT (flevelT (liftT (.bvar 13) (.bvar 14) zero) (.bvar 12)) (.bvar 13) (.bvar 12))
        (insExprT (.bvar 13) (krT (liftT (.bvar 13) (.bvar 14) zero) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8))) (.bvar 11))
        (insExprT (.bvar 13) (rzT (liftT (.bvar 13) (.bvar 14) zero) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8))) (.bvar 10))
        (insExprT (.bvar 13) (krLevelT (liftT (.bvar 13) (.bvar 14) zero) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8))) (.bvar 9))
        (.bvar 8))) (by otype : Tm env Γc (.bvar 7))
    unfold sortE tagT at h1 h2
    orw_ [heq]; unfold sortE tagT; orw_ [instT_sort, h1, h2]
  | 2, _ =>
    have heq := expr_decomp_const (by otype : Tm env _ (.bvar 16)) htag
    orw_ [heq] at hlf; unfold constE at hlf; orw_ [isLargeFamT_const_p (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 3, _ =>
    have heq := expr_decomp_app (by otype : Tm env _ (.bvar 16)) htag
    orw_ [heq, isLargeFamT_app (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 4, _ =>
    have heq := expr_decomp_lam (by otype : Tm env _ (.bvar 16)) htag
    orw_ [heq, isLargeFamT_lam (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 5, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have hA_t : Tm env Γc (.bvar 16) := by otype
    have ha_t : Tm env Γc (.bvar 14) := by otype
    have hj_t : Tm env Γc (.bvar 13) := by otype
    have hγ_t : Tm env Γc (.bvar 12) := by otype
    have hσk_t : Tm env Γc (.bvar 11) := by otype
    have hσr_t : Tm env Γc (.bvar 10) := by otype
    have hσv_t : Tm env Γc (.bvar 9) := by otype
    have hsh_t : Tm env Γc (.bvar 8) := by otype
    have hK_t : Tm env Γc (.bvar 7) := by otype
    have hdiv_t : Tm env Γc (div 7 (.bvar 16)) := by otype
    have hD_t : Tm env Γc (fst (div 7 (.bvar 16))) := by otype
    have hB_t : Tm env Γc (snd (div 7 (.bvar 16))) := by otype
    have hdiv := tag7_sub_lt (by decide) (by decide) hA_t htag
    have hBlt := lt_of_le_of_lt hB_t hdiv_t hA_t (Obj.snd_le hdiv_t) hdiv
    have heq := expr_decomp_pi hA_t htag
    orw_ [heq, isLargeFamT_pi hD_t hB_t] at hlf
    have hlfB := (add_eq_zero_both' (NoLargeSortTTy hD_t) (isLargeFamTTy hB_t) hlf).2
    let st0 := packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8)
    have hst0_t : Tm env Γc st0 := packStTy hγ_t hσk_t hσr_t hσv_t hsh_t
    have hlja_t : Tm env Γc (liftT (.bvar 13) (.bvar 14) zero) := by otype
    have hK1_t : Tm env Γc (liftT (lit 1) (.bvar 7) zero) := by otype
    have hDi_t : Tm env Γc (instT (fst (div 7 (.bvar 16))) (.bvar 14) (.bvar 13)) := by otype
    have hBi_t : Tm env Γc (instT (snd (div 7 (.bvar 16))) (.bvar 14) (S (.bvar 13))) := by otype
    have hfl_lja_t : Tm env Γc (flevelT (liftT (.bvar 13) (.bvar 14) zero) (.bvar 12)) := flevelTTy hlja_t hγ_t
    have hkr_lja_t : Tm env Γc (krT (liftT (.bvar 13) (.bvar 14) zero) st0) := krTTy hlja_t hst0_t
    have hrz_lja_t : Tm env Γc (rzT (liftT (.bvar 13) (.bvar 14) zero) st0) := rzTTy hlja_t hst0_t
    have hvl_lja_t : Tm env Γc (krLevelT (liftT (.bvar 13) (.bvar 14) zero) st0) := krLevelTTy hlja_t hst0_t
    let γi := insLvlT (flevelT (liftT (.bvar 13) (.bvar 14) zero) (.bvar 12)) (.bvar 13) (.bvar 12)
    let σki := insExprT (.bvar 13) (krT (liftT (.bvar 13) (.bvar 14) zero) st0) (.bvar 11)
    let σri := insExprT (.bvar 13) (rzT (liftT (.bvar 13) (.bvar 14) zero) st0) (.bvar 10)
    let σvi := insExprT (.bvar 13) (krLevelT (liftT (.bvar 13) (.bvar 14) zero) st0) (.bvar 9)
    let sti := packSt γi σki σri σvi (.bvar 8)
    have hγi_t : Tm env Γc γi := insLvlTTy hfl_lja_t hj_t hγ_t
    have hσki_t : Tm env Γc σki := insExprTTy hj_t hkr_lja_t hσk_t
    have hσri_t : Tm env Γc σri := insExprTTy hj_t hrz_lja_t hσr_t
    have hσvi_t : Tm env Γc σvi := insExprTTy hj_t hvl_lja_t hσv_t
    have hsti_t : Tm env Γc sti := packStTy hγi_t hσki_t hσri_t hσvi_t hsh_t
    have hDfl : Thm env Γc (flevelT (instT (fst (div 7 (.bvar 16))) (.bvar 14) (.bvar 13)) (.bvar 12) =ₒ
        flevelT (fst (div 7 (.bvar 16))) γi) := by
      have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (flevelT_inst_ins_c (env := env)).weak0
        hD_t) ha_t) hj_t) hγ_t
      onorm_c at s; exact s
    have hDkr : Thm env Γc (krT (instT (fst (div 7 (.bvar 16))) (.bvar 14) (.bvar 13)) st0 =ₒ
        krT (fst (div 7 (.bvar 16))) sti) := by
      have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
        (krRzT_inst_c (env := env)).weak0 hD_t) ha_t) hj_t) hγ_t) hσk_t) hσr_t) hσv_t) hsh_t
      onorm_c at s
      have hr := ((((s.mp hlek).mp hler).mp hlev).mp hsm).mp hac
      unfold krT; orw_ [hr]
    have hdom : Thm env Γc (domT (instT (fst (div 7 (.bvar 16))) (.bvar 14) (.bvar 13)) st0 =ₒ
        domT (fst (div 7 (.bvar 16))) sti) := by
      unfold domT; dsimp only [st0, sti]; orw_ [stγ_pack hγ_t hσk_t hσr_t hσv_t hsh_t, stγ_pack hγi_t hσki_t hσri_t hσvi_t hsh_t, hDfl, hDkr]
    let L := sub (flevelT (fst (div 7 (.bvar 16))) γi) (lit 1)
    have hL_t : Tm env Γc L := subTy (flevelTTy hD_t hγi_t) (litTy 1)
    have hlt1a : Thm env Γc (liftT (lit 1) (liftT (.bvar 13) (.bvar 14) zero) zero =ₒ liftT (S (.bvar 13)) (.bvar 14) zero) :=
      liftT_lit1_add_zero hj_t ha_t
    have hsm1 : Thm env Γc (isLargeT (liftT (S (.bvar 13)) (.bvar 14) zero) (S (pair L (.bvar 12))) =ₒ zero) := by
      have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_lift1_c (env := env)).weak0
        hlja_t) hL_t) Obj.zeroTy) hγ_t
      onorm_c at s; orw_ [insLvlT_zero hL_t hγ_t] at s
      orw_ [← hlt1a, s, hsm]
    have hlk1_t : Tm env Γc (liftListT (lit 1) zero (.bvar 11)) := liftListTTy (litTy 1) Obj.zeroTy hσk_t
    have hlr1_t : Tm env Γc (liftListT (lit 1) zero (.bvar 10)) := liftListTTy (litTy 1) Obj.zeroTy hσr_t
    have hlek1 : Thm env Γc (S (.bvar 13) ≤ₒ lenListT (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 11))))) := by
      orw_ [lenListT_cons (bvarETy Obj.zeroTy) hlk1_t, lenListT_liftListT (litTy 1) Obj.zeroTy hσk_t]
      exact succ_le_succ hj_t (lenListTTy hσk_t) hlek
    have hler1 : Thm env Γc (S (.bvar 13) ≤ₒ lenListT (S (pair truePredCode (liftListT (lit 1) zero (.bvar 10))))) := by
      orw_ [lenListT_cons truePredCodeTy hlr1_t, lenListT_liftListT (litTy 1) Obj.zeroTy hσr_t]
      exact succ_le_succ hj_t (lenListTTy hσr_t) hler
    have hlev1 : Thm env Γc (S (.bvar 13) ≤ₒ lenListT (S (pair param0Code (.bvar 9)))) := by
      orw_ [lenListT_cons param0CodeTy hσv_t]
      exact succ_le_succ hj_t (lenListTTy hσv_t) hlev
    have hfl1 : Thm env Γc (flevelT (liftT (S (.bvar 13)) (.bvar 14) zero) (S (pair L (.bvar 12))) =ₒ
        flevelT (liftT (.bvar 13) (.bvar 14) zero) (.bvar 12)) := by
      orw_ [← hlt1a, flevelT_lift1_zero hlja_t hL_t hγ_t]
    have hext1 := extSt_pack hDi_t hγ_t hσk_t hσr_t hσv_t hsh_t
    have hext1' : Thm env Γc (extSt (instT (fst (div 7 (.bvar 16))) (.bvar 14) (.bvar 13)) st0 =ₒ
        packSt (S (pair L (.bvar 12))) (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 11))))
          (S (pair truePredCode (liftListT (lit 1) zero (.bvar 10)))) (S (pair param0Code (.bvar 9))) (S (.bvar 8))) := by
      dsimp only [L, st0]; orw_ [hext1, hDfl]
    have hkr1 : Thm env Γc (krT (liftT (S (.bvar 13)) (.bvar 14) zero)
        (packSt (S (pair L (.bvar 12))) (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 11))))
          (S (pair truePredCode (liftListT (lit 1) zero (.bvar 10)))) (S (pair param0Code (.bvar 9))) (S (.bvar 8))) =ₒ
        liftT (lit 1) (krT (liftT (.bvar 13) (.bvar 14) zero) st0) zero) := by
      orw_ [← hlt1a, ← hext1', krT_lift1_ext hlja_t hDi_t hst0_t]
    have hrz1 : Thm env Γc (rzT (liftT (S (.bvar 13)) (.bvar 14) zero)
        (packSt (S (pair L (.bvar 12))) (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 11))))
          (S (pair truePredCode (liftListT (lit 1) zero (.bvar 10)))) (S (pair param0Code (.bvar 9))) (S (.bvar 8))) =ₒ
        liftT (lit 1) (rzT (liftT (.bvar 13) (.bvar 14) zero) st0) zero) := by
      orw_ [← hlt1a, ← hext1', rzT_lift1_ext hlja_t hDi_t hst0_t]
    have hvl1 : Thm env Γc (krLevelT (liftT (S (.bvar 13)) (.bvar 14) zero)
        (packSt (S (pair L (.bvar 12))) (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 11))))
          (S (pair truePredCode (liftListT (lit 1) zero (.bvar 10)))) (S (pair param0Code (.bvar 9))) (S (.bvar 8))) =ₒ
        krLevelT (liftT (.bvar 13) (.bvar 14) zero) st0) := by
      orw_ [← hlt1a, ← hext1', krLevelT_lift1_ext hlja_t hDi_t hst0_t]
    have s0 := Thm.allE ih hB_t; onorm_c at s0
    have s1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (s0.mp hBlt)
      ha_t) (STy hj_t))
      (STy (pairTy hL_t hγ_t)))
      (STy (pairTy (bvarETy Obj.zeroTy) hlk1_t)))
      (STy (pairTy truePredCodeTy hlr1_t)))
      (STy (pairTy param0CodeTy hσv_t)))
      (STy hsh_t))
      (appETy hK1_t (bvarETy Obj.zeroTy))
    onorm_c at s1
    have hihB := (((((s1.mp hlfB).mp hlek1).mp hler1).mp hlev1).mp hsm1).mp hac
    have hli1 := liftListT_insExprT (litTy 1) Obj.zeroTy hj_t hkr_lja_t hσk_t
    have hli2 := liftListT_insExprT (litTy 1) Obj.zeroTy hj_t hrz_lja_t hσr_t
    have hkr_lja1_t : Tm env Γc (liftT (lit 1) (krT (liftT (.bvar 13) (.bvar 14) zero) st0) zero) := by otype
    have hrz_lja1_t : Tm env Γc (liftT (lit 1) (rzT (liftT (.bvar 13) (.bvar 14) zero) st0) zero) := by otype
    orw_ [hfl1, hkr1, hrz1, hvl1] at hihB
    orw_ [insLvlT_succ_cons hfl_lja_t hj_t hL_t hγ_t,
      insExprT_succ_cons hj_t hkr_lja1_t (bvarETy Obj.zeroTy) hlk1_t,
      insExprT_succ_cons hj_t hrz_lja1_t truePredCodeTy hlr1_t,
      insExprT_succ_cons hj_t hvl_lja_t param0CodeTy hσv_t,
      ← hli1, ← hli2] at hihB
    have hp1 := rzFamTyT_pi hDi_t hBi_t hst0_t hK_t
    have hp2 := rzFamTyT_pi hD_t hB_t hsti_t hK_t
    have hext2 := extSt_pack hD_t hγi_t hσki_t hσri_t hσvi_t hsh_t
    have hif := instT_forallE hD_t hB_t ha_t hj_t
    unfold piE tagT at hp1 hp2
    orw_ [heq]; unfold piE tagT
    orw_ [hif]; orw_ [hp1, hp2]; orw_ [hdom, hext1, hext2, hDfl, hihB]
  | 6, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_proj (by otype : Tm env Γc (.bvar 16)) htag
    orw_ [heq, isLargeFamT_proj (by otype : Tm env Γc (fst (div 7 (.bvar 16))))
      (by otype : Tm env Γc (fst (snd (div 7 (.bvar 16))))) (by otype : Tm env Γc (snd (snd (div 7 (.bvar 16)))))] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)

theorem rzFamTyT_inst_zero_small {B D a st K : VExpr}
    (hB : Tm env Γ B) (hD : Tm env Γ D) (ha : Tm env Γ a) (hst : Tm env Γ st) (hK : Tm env Γ K)
    (hlf : Thm env Γ (isLargeFamT B =ₒ zero))
    (hfl : Thm env Γ (flevelT a (stγ st) =ₒ sub (flevelT D (stγ st)) (lit 1)))
    (hle1 : Thm env Γ (sub (flevelT a (stγ st)) (lit 1) =ₒ zero))
    (hsm : Thm env Γ (isLargeT a (stγ st) =ₒ zero))
    (hac : Thm env Γ (AppCompatAll a))
    (hwf : Thm env Γ (∀ₒ v, instL1T (krT a st).lift v =ₒ (krT a st).lift)) :
    Thm env Γ (rzFamTyT (instT B a zero) st (instT K (krT a st) zero) =ₒ
      instT (rzFamTyT B (extSt D st) K) (krT a st) zero) := by
  have hst_eq := packSt_eta hst
  have h1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
    (rzFamTyT_inst_src_c (env := env)).weak0 hB) ha) Obj.zeroTy)
    (by otype : Tm env Γ (stγ st))) (by otype : Tm env Γ (stK st)))
    (by otype : Tm env Γ (stR st))) (by otype : Tm env Γ (stV st)))
    (by otype : Tm env Γ (stSh st))) (by otype : Tm env Γ (instT K (krT a st) zero))
  onorm_c at h1
  have hsm' : Thm env Γ (isLargeT (liftT zero a zero) (stγ st) =ₒ zero) := by
    orw_ [liftT_zero_n ha Obj.zeroTy]; exact hsm
  have hs := (((((h1.mp hlf).mp (zero_le (by otype))).mp (zero_le (by otype))).mp (zero_le (by otype))).mp hsm').mp hac
  orw_ [liftT_zero_n ha Obj.zeroTy, ← hst_eq, insLvlT_zero, insExprT_zero, insExprT_zero, insExprT_zero] at hs
  have hr := rzT_eq_truePred_of_flevel_le1 ha hst hle1
  have hv := krLevelT_eq_param0_of_flevel_le1 ha hst hle1
  have h2 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
    (instT_rzFamTyT_ge_c (env := env)).weak0 hB)
    (by otype : Tm env Γ (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))))
    (by otype : Tm env Γ (S (pair (bvarE zero) (liftListT (lit 1) zero (stK st))))))
    (by otype : Tm env Γ (S (pair truePredCode (liftListT (lit 1) zero (stR st))))))
    (by otype : Tm env Γ (S (pair param0Code (stV st)))))
    (by otype : Tm env Γ (stSh st))) hK) (by otype : Tm env Γ (krT a st))) Obj.zeroTy
  onorm_c at h2; onorm_c at hwf
  have hg := ((h2.mp hlf).mp (zero_le (by otype))).mp hwf
  have htp := instT_closed_expr truePred 0 (by simp [truePred, nat, trueS, VExpr.ClosedN]) (by otype : Tm env Γ (krT a st)) Obj.zeroTy (zero_le Obj.zeroTy)
  orw_ [instListT_cons, instListT_cons, instT_bvarE_eq (by otype) Obj.zeroTy, liftT_zero_n (by otype) Obj.zeroTy,
    instListT_liftListT_self (by otype) Obj.zeroTy (by otype),
    instListT_liftListT_self (by otype) Obj.zeroTy (by otype)] at hg
  unfold truePredCode at hg hr; orw_ [htp] at hg
  have hext : Thm env Γ (extSt D st =ₒ
      packSt (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (stK st))))
        (S (pair (numT (encExpr truePred)) (liftListT (lit 1) zero (stR st))))
        (S (pair param0Code (stV st))) (S (stSh st))) := by
    unfold extSt truePredCode; orefl
  orw_ [hext, hg, ← hfl, ← hr, ← hv, hs]

end RelDomRzLaws

/-! ### Part 3: Spine Applicators, `ValidTypeSpine`, and `DomWellTyped` -/

def appsKrLeftBody : VExpr :=
  -- ctx: 0:p=(pair e st), 1:sp, 2:f
  let e := fst (.bvar 0)
  let st := snd (.bvar 0)
  let hd := fst (sub (.bvar 1) (lit 1))
  let tl := snd (sub (.bvar 1) (lit 1))
  ifzT (.bvar 1) e (.app (.app (.bvar 2) tl) (pair (appE e (krT (fst hd) st)) st))

def appsKrLeftStep : VExpr := .lam fn2Ty (.lam nat (.lam nat appsKrLeftBody))

/-- Left spine application of translated arguments `krT a1 st` along `sp`. -/
def appsKrLeftT (e sp st : VExpr) : VExpr := srecFn appsKrLeftStep sp (pair e st)

def appsKrRightBody : VExpr :=
  let e := fst (.bvar 0)
  let st := snd (.bvar 0)
  let hd := fst (sub (.bvar 1) (lit 1))
  let tl := snd (sub (.bvar 1) (lit 1))
  ifzT (.bvar 1) e (.app (.app (.bvar 2) tl) (pair (appE e (krT (snd hd) st)) st))

def appsKrRightStep : VExpr := .lam fn2Ty (.lam nat (.lam nat appsKrRightBody))

/-- Right spine application of translated arguments `krT a2 st` along `sp`. -/
def appsKrRightT (e sp st : VExpr) : VExpr := srecFn appsKrRightStep sp (pair e st)

def swapSpineBody : VExpr :=
  let hd := fst (sub (.bvar 1) (lit 1))
  let tl := snd (sub (.bvar 1) (lit 1))
  ifzT (.bvar 1) zero (S (pair (pair (snd hd) (fst hd)) (.app (.app (.bvar 2) tl) zero)))

def swapSpineStep : VExpr := .lam fn2Ty (.lam nat (.lam nat swapSpineBody))

/-- Swap every argument pair `(a1, a2) ↦ (a2, a1)` in a spine `sp`. -/
def swapSpineT (sp : VExpr) : VExpr := srecFn swapSpineStep sp zero

def reflLeftSpineBody : VExpr :=
  let hd := fst (sub (.bvar 1) (lit 1))
  let tl := snd (sub (.bvar 1) (lit 1))
  ifzT (.bvar 1) zero (S (pair (pair (fst hd) (fst hd)) (.app (.app (.bvar 2) tl) zero)))

def reflLeftSpineStep : VExpr := .lam fn2Ty (.lam nat (.lam nat reflLeftSpineBody))

/-- Duplicate left component `(a1, a2) ↦ (a1, a1)` in every pair of a spine `sp`. -/
def reflLeftSpineT (sp : VExpr) : VExpr := srecFn reflLeftSpineStep sp zero

section SpineSimpTy
variable {m k : Nat} {e sp st x : VExpr}

private theorem inert_appsKrLeftStep : Inert appsKrLeftStep :=
  inert_of_lift1_eq (by
    simp only [appsKrLeftStep, appsKrLeftBody, fst, snd, Obj.pair, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN,
      ifzT_liftN, lit_liftN, zero_liftN, appE_liftN, krT_liftN, app2_liftN, fn_liftN,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem inert_appsKrRightStep : Inert appsKrRightStep :=
  inert_of_lift1_eq (by
    simp only [appsKrRightStep, appsKrRightBody, fst, snd, Obj.pair, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN,
      ifzT_liftN, lit_liftN, zero_liftN, appE_liftN, krT_liftN, app2_liftN, fn_liftN,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem inert_swapSpineStep : Inert swapSpineStep :=
  inert_of_lift1_eq (by
    simp only [swapSpineStep, swapSpineBody, fst, snd, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN,
      ifzT_liftN, lit_liftN, zero_liftN, S_liftN_nr, app2_liftN, fn_liftN,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem inert_reflLeftSpineStep : Inert reflLeftSpineStep :=
  inert_of_lift1_eq (by
    simp only [reflLeftSpineStep, reflLeftSpineBody, fst, snd, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN,
      ifzT_liftN, lit_liftN, zero_liftN, S_liftN_nr, app2_liftN, fn_liftN,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem appsKrLeftT_liftN :
    (appsKrLeftT e sp st).liftN m k = appsKrLeftT (e.liftN m k) (sp.liftN m k) (st.liftN m k) := by
  simp only [appsKrLeftT, srecFn_liftN inert_appsKrLeftStep, pair_liftN_nr]

@[obj_simp] theorem appsKrLeftT_inst :
    (appsKrLeftT e sp st).inst x k = appsKrLeftT (e.inst x k) (sp.inst x k) (st.inst x k) := by
  simp only [appsKrLeftT, srecFn_inst inert_appsKrLeftStep, pair_inst_nr]

@[obj_simp] theorem appsKrRightT_liftN :
    (appsKrRightT e sp st).liftN m k = appsKrRightT (e.liftN m k) (sp.liftN m k) (st.liftN m k) := by
  simp only [appsKrRightT, srecFn_liftN inert_appsKrRightStep, pair_liftN_nr]

@[obj_simp] theorem appsKrRightT_inst :
    (appsKrRightT e sp st).inst x k = appsKrRightT (e.inst x k) (sp.inst x k) (st.inst x k) := by
  simp only [appsKrRightT, srecFn_inst inert_appsKrRightStep, pair_inst_nr]

@[obj_simp] theorem swapSpineT_liftN : (swapSpineT sp).liftN m k = swapSpineT (sp.liftN m k) := by
  simp only [swapSpineT, srecFn_liftN inert_swapSpineStep, zero_liftN]

@[obj_simp] theorem swapSpineT_inst : (swapSpineT sp).inst x k = swapSpineT (sp.inst x k) := by
  simp only [swapSpineT, srecFn_inst inert_swapSpineStep, zero_inst]

@[obj_simp] theorem reflLeftSpineT_liftN : (reflLeftSpineT sp).liftN m k = reflLeftSpineT (sp.liftN m k) := by
  simp only [reflLeftSpineT, srecFn_liftN inert_reflLeftSpineStep, zero_liftN]

@[obj_simp] theorem reflLeftSpineT_inst : (reflLeftSpineT sp).inst x k = reflLeftSpineT (sp.inst x k) := by
  simp only [reflLeftSpineT, srecFn_inst inert_reflLeftSpineStep, zero_inst]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

private theorem appsKrLeftBody_ty : env.HasType (nat :: nat :: fn2Ty :: Γ) appsKrLeftBody nat := by
  unfold appsKrLeftBody
  refine ifzTTy (by otype) (by otype) ?_
  have hf : env.HasType (nat :: nat :: fn2Ty :: Γ) (.bvar 2) fn2Ty := by
    simpa only [inert_fn2Ty.liftN] using HasType.bvar (Γ := nat :: nat :: fn2Ty :: Γ) (.succ (.succ .zero))
  exact app_fn2_ty' hf (by otype) (by otype)

private theorem appsKrLeftStep_ty : env.HasType [] appsKrLeftStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT appsKrLeftBody_ty))

theorem appsKrLeftTTy (he : Tm env Γ e) (hsp : Tm env Γ sp) (hst : Tm env Γ st) :
    Tm env Γ (appsKrLeftT e sp st) := srecFn_ty appsKrLeftStep_ty hsp (pairTy he hst)

private theorem appsKrRightBody_ty : env.HasType (nat :: nat :: fn2Ty :: Γ) appsKrRightBody nat := by
  unfold appsKrRightBody
  refine ifzTTy (by otype) (by otype) ?_
  have hf : env.HasType (nat :: nat :: fn2Ty :: Γ) (.bvar 2) fn2Ty := by
    simpa only [inert_fn2Ty.liftN] using HasType.bvar (Γ := nat :: nat :: fn2Ty :: Γ) (.succ (.succ .zero))
  exact app_fn2_ty' hf (by otype) (by otype)

private theorem appsKrRightStep_ty : env.HasType [] appsKrRightStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT appsKrRightBody_ty))

theorem appsKrRightTTy (he : Tm env Γ e) (hsp : Tm env Γ sp) (hst : Tm env Γ st) :
    Tm env Γ (appsKrRightT e sp st) := srecFn_ty appsKrRightStep_ty hsp (pairTy he hst)

private theorem swapSpineBody_ty : env.HasType (nat :: nat :: fn2Ty :: Γ) swapSpineBody nat := by
  unfold swapSpineBody
  refine ifzTTy (by otype) Obj.zeroTy (STy (pairTy (by otype) ?_))
  have hf : env.HasType (nat :: nat :: fn2Ty :: Γ) (.bvar 2) fn2Ty := by
    simpa only [inert_fn2Ty.liftN] using HasType.bvar (Γ := nat :: nat :: fn2Ty :: Γ) (.succ (.succ .zero))
  exact app0_fn2_ty' hf (by otype)

private theorem swapSpineStep_ty : env.HasType [] swapSpineStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT swapSpineBody_ty))

theorem swapSpineTTy (hsp : Tm env Γ sp) : Tm env Γ (swapSpineT sp) :=
  srecFn_ty swapSpineStep_ty hsp Obj.zeroTy

private theorem reflLeftSpineBody_ty : env.HasType (nat :: nat :: fn2Ty :: Γ) reflLeftSpineBody nat := by
  unfold reflLeftSpineBody
  refine ifzTTy (by otype) Obj.zeroTy (STy (pairTy (by otype) ?_))
  have hf : env.HasType (nat :: nat :: fn2Ty :: Γ) (.bvar 2) fn2Ty := by
    simpa only [inert_fn2Ty.liftN] using HasType.bvar (Γ := nat :: nat :: fn2Ty :: Γ) (.succ (.succ .zero))
  exact app0_fn2_ty' hf (by otype)

private theorem reflLeftSpineStep_ty : env.HasType [] reflLeftSpineStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT reflLeftSpineBody_ty))

theorem reflLeftSpineTTy (hsp : Tm env Γ sp) : Tm env Γ (reflLeftSpineT sp) :=
  srecFn_ty reflLeftSpineStep_ty hsp Obj.zeroTy

end Ty
end SpineSimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine appsKrLeftTTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine appsKrRightTTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine swapSpineTTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine reflLeftSpineTTy ?_) <;> otype))

section SpineUnfold
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

private theorem appsKrLeftBody_inst_red {f sp p : VExpr} :
    ((appsKrLeftBody.inst f 2).inst sp 1).inst p 0 =
    ifzT sp (fst p) (.app (.app f (snd (sub sp (lit 1)))) (pair (appE (fst p) (krT (fst (fst (sub sp (lit 1)))) (snd p))) (snd p))) := by
  simp only [appsKrLeftBody, obj_simp, pair_inst_nr, VExpr.inst, instVar,
    Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, inst_lift]

private theorem appsKrRightBody_inst_red {f sp p : VExpr} :
    ((appsKrRightBody.inst f 2).inst sp 1).inst p 0 =
    ifzT sp (fst p) (.app (.app f (snd (sub sp (lit 1)))) (pair (appE (fst p) (krT (snd (fst (sub sp (lit 1)))) (snd p))) (snd p))) := by
  simp only [appsKrRightBody, obj_simp, pair_inst_nr, VExpr.inst, instVar,
    Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, inst_lift]

private theorem swapSpineBody_inst_red {f sp y : VExpr} :
    ((swapSpineBody.inst f 2).inst sp 1).inst y 0 =
    ifzT sp zero (S (pair (pair (snd (fst (sub sp (lit 1)))) (fst (fst (sub sp (lit 1))))) (.app (.app f (snd (sub sp (lit 1)))) zero))) := by
  simp only [swapSpineBody, obj_simp, pair_inst_nr, VExpr.inst, instVar,
    Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, inst_lift]

private theorem reflLeftSpineBody_inst_red {f sp y : VExpr} :
    ((reflLeftSpineBody.inst f 2).inst sp 1).inst y 0 =
    ifzT sp zero (S (pair (pair (fst (fst (sub sp (lit 1)))) (fst (fst (sub sp (lit 1))))) (.app (.app f (snd (sub sp (lit 1)))) zero))) := by
  simp only [reflLeftSpineBody, obj_simp, pair_inst_nr, VExpr.inst, instVar,
    Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, inst_lift]

theorem appsKrLeftT_unfold {e sp st : VExpr} (he : Tm env Γ e) (hsp : Tm env Γ sp) (hst : Tm env Γ st) :
    Thm env Γ (appsKrLeftT e sp st =ₒ
      ifzT sp e (appsKrLeftT (appE e (krT (fst (fst (sub sp (lit 1)))) st)) (snd (sub sp (lit 1))) st)) := by
  have hext : ∀ {Δ : List VExpr} {f g x p : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ x → Tm env Δ p →
      Thm env Δ (∀ₒ x', x' <ₒ x.lift →ₒ ∀ₒ p', .app (.app f.lift.lift x') p' =ₒ .app (.app g.lift.lift x') p') →
      Thm env Δ (.app (.app (.app appsKrLeftStep f) x) p =ₒ .app (.app (.app appsKrLeftStep g) x) p) := by
    intro Δ f g x p hf hg hx hp hagree
    have bf := beta_srecFn appsKrLeftBody_ty hf hx hp
    have bg := beta_srecFn appsKrLeftBody_ty hg hx hp
    rw [appsKrLeftBody_inst_red] at bf bg
    have hsf := srecStep_app_ty appsKrLeftStep_ty hf hx hp
    have hsg := srecStep_app_ty appsKrLeftStep_ty hg hx hp
    have htf : Tm env Δ (ifzT x (fst p) (.app (.app f (snd (sub x (lit 1)))) (pair (appE (fst p) (krT (fst (fst (sub x (lit 1)))) (snd p))) (snd p)))) :=
      ifzTTy hx (by otype) (app_fn2_ty' hf (by otype) (by otype))
    have htg : Tm env Δ (ifzT x (fst p) (.app (.app g (snd (sub x (lit 1)))) (pair (appE (fst p) (krT (fst (fst (sub x (lit 1)))) (snd p))) (snd p)))) :=
      ifzTTy hx (by otype) (app_fn2_ty' hg (by otype) (by otype))
    have hmid : Thm env Δ (
      ifzT x (fst p) (.app (.app f (snd (sub x (lit 1)))) (pair (appE (fst p) (krT (fst (fst (sub x (lit 1)))) (snd p))) (snd p))) =ₒ
      ifzT x (fst p) (.app (.app g (snd (sub x (lit 1)))) (pair (appE (fst p) (krT (fst (fst (sub x (lit 1)))) (snd p))) (snd p)))) := by
      refine cases_zero_succ hx (EqNTy htf htg) ?_ ?_
      · ointro_c hz
        let Δ0 := (x =ₒ zero) :: Δ
        have hf0 : env.HasType Δ0 f.lift fn2Ty := by unfold VExpr.lift; simpa only [inert_fn2Ty.liftN] using hf.weak (B := x =ₒ zero)
        have hg0 : env.HasType Δ0 g.lift fn2Ty := by unfold VExpr.lift; simpa only [inert_fn2Ty.liftN] using hg.weak (B := x =ₒ zero)
        have hbf0 : Tm env Δ0 (.app (.app f.lift (snd (sub x.lift (lit 1)))) (pair (appE (fst p.lift) (krT (fst (fst (sub x.lift (lit 1)))) (snd p.lift))) (snd p.lift))) :=
          app_fn2_ty' hf0 (by otype) (by otype)
        have hbg0 : Tm env Δ0 (.app (.app g.lift (snd (sub x.lift (lit 1)))) (pair (appE (fst p.lift) (krT (fst (fst (sub x.lift (lit 1)))) (snd p.lift))) (snd p.lift))) :=
          app_fn2_ty' hg0 (by otype) (by otype)
        exact otrans (ifzT_eq_zero (by otype) (by otype) hbf0 hz)
          (osymm (ifzT_eq_zero (by otype) (by otype) hbg0 hz) (ifzTTy (by otype) (by otype) hbg0) (by otype))
          (ifzTTy (by otype) (by otype) hbf0) (by otype) (ifzTTy (by otype) (by otype) hbg0)
      · ointro_c; ointro_c hS; olift_c hagree
        let Δ2 := (x.lift =ₒ S (.bvar 0)) :: nat :: Δ
        have hf2 : env.HasType Δ2 f.lift.lift fn2Ty := by
          simpa only [VExpr.lift, inert_fn2Ty.liftN] using (hf.weak (B := nat)).weak (B := x.lift =ₒ S (.bvar 0))
        have hg2 : env.HasType Δ2 g.lift.lift fn2Ty := by
          simpa only [VExpr.lift, inert_fn2Ty.liftN] using (hg.weak (B := nat)).weak (B := x.lift =ₒ S (.bvar 0))
        have hlt : Thm env Δ2 (snd (sub x.lift.lift (lit 1)) <ₒ x.lift.lift) := by
          orw_ [hS, sub_one_succ (by otype)]; exact lt_succ_of_le (by otype) (by otype) (Obj.snd_le (by otype))
        have s0 := Thm.allE hagree (by otype : Tm env Δ2 (snd (sub x.lift.lift (lit 1)))); onorm_c at s0
        have s := Thm.allE (s0.mp hlt) (by otype : Tm env Δ2 (pair (appE (fst p.lift.lift) (krT (fst (fst (sub x.lift.lift (lit 1)))) (snd p.lift.lift))) (snd p.lift.lift)))
        onorm_c at s
        have hbf2 : Tm env Δ2 (.app (.app f.lift.lift (snd (sub x.lift.lift (lit 1)))) (pair (appE (fst p.lift.lift) (krT (fst (fst (sub x.lift.lift (lit 1)))) (snd p.lift.lift))) (snd p.lift.lift))) :=
          app_fn2_ty' hf2 (by otype) (by otype)
        have hbg2 : Tm env Δ2 (.app (.app g.lift.lift (snd (sub x.lift.lift (lit 1)))) (pair (appE (fst p.lift.lift) (krT (fst (fst (sub x.lift.lift (lit 1)))) (snd p.lift.lift))) (snd p.lift.lift))) :=
          app_fn2_ty' hg2 (by otype) (by otype)
        exact otrans (ifzT_eq_succ (by otype) (by otype) (by otype) hbf2 hS)
          (otrans s (osymm (ifzT_eq_succ (by otype) (by otype) (by otype) hbg2 hS) (ifzTTy (by otype) (by otype) hbg2) hbg2) hbf2 hbg2 (ifzTTy (by otype) (by otype) hbg2))
          (ifzTTy (by otype) (by otype) hbf2) hbf2 (ifzTTy (by otype) (by otype) hbg2)
    exact otrans bf (otrans hmid (osymm bg hsg htg) htf htg hsg) hsf htf hsg
  have hu := srecFn_unfold inert_appsKrLeftStep appsKrLeftStep_ty hext hsp (pairTy he hst)
  have hb := beta_srecFn appsKrLeftBody_ty (srecFnLam_ty appsKrLeftStep_ty) hsp (pairTy he hst)
  rw [appsKrLeftBody_inst_red] at hb
  have hsl := srecStep_app_ty appsKrLeftStep_ty (srecFnLam_ty appsKrLeftStep_ty) hsp (pairTy he hst)
  have hrec := srecLam_app inert_appsKrLeftStep appsKrLeftStep_ty (by otype : Tm env Γ (snd (sub sp (lit 1))))
    (by otype : Tm env Γ (pair (appE (fst (pair e st)) (krT (fst (fst (sub sp (lit 1)))) (snd (pair e st)))) (snd (pair e st))))
  have hdl : Tm env Γ (ifzT sp (fst (pair e st)) (.app (.app (srecFnLam appsKrLeftStep) (snd (sub sp (lit 1))))
      (pair (appE (fst (pair e st)) (krT (fst (fst (sub sp (lit 1)))) (snd (pair e st)))) (snd (pair e st))))) :=
    ifzTTy hsp (by otype) (app_fn2_ty' (srecFnLam_ty appsKrLeftStep_ty) (by otype) (by otype))
  have hdl2 : Tm env Γ (ifzT sp (fst (pair e st)) (srecFn appsKrLeftStep (snd (sub sp (lit 1)))
      (pair (appE (fst (pair e st)) (krT (fst (fst (sub sp (lit 1)))) (snd (pair e st)))) (snd (pair e st))))) :=
    ifzTTy hsp (by otype) (srecFn_ty appsKrLeftStep_ty (by otype) (by otype))
  have hcon := Thm.congr (f := ifzT sp.lift (fst (pair e.lift st.lift)) (.bvar 0))
    (by otype) (app_fn2_ty' (srecFnLam_ty appsKrLeftStep_ty) (by otype) (by otype))
    (srecFn_ty appsKrLeftStep_ty (by otype) (by otype)) hrec
  onorm_c at hcon
  have h1 := otrans (otrans hu hb (srecFn_ty appsKrLeftStep_ty hsp (pairTy he hst)) hsl hdl) hcon
    (srecFn_ty appsKrLeftStep_ty hsp (pairTy he hst)) hdl hdl2
  rw [show srecFn appsKrLeftStep sp (pair e st) = appsKrLeftT e sp st by unfold appsKrLeftT; rfl,
    show srecFn appsKrLeftStep (snd (sub sp (lit 1)))
      (pair (appE (fst (pair e st)) (krT (fst (fst (sub sp (lit 1)))) (snd (pair e st)))) (snd (pair e st))) =
      appsKrLeftT (appE (fst (pair e st)) (krT (fst (fst (sub sp (lit 1)))) (snd (pair e st))))
        (snd (sub sp (lit 1))) (snd (pair e st)) by unfold appsKrLeftT; rfl] at h1
  orw_ [fst_pair he hst, snd_pair he hst] at h1; exact h1

theorem appsKrRightT_unfold {e sp st : VExpr} (he : Tm env Γ e) (hsp : Tm env Γ sp) (hst : Tm env Γ st) :
    Thm env Γ (appsKrRightT e sp st =ₒ
      ifzT sp e (appsKrRightT (appE e (krT (snd (fst (sub sp (lit 1)))) st)) (snd (sub sp (lit 1))) st)) := by
  have hext : ∀ {Δ : List VExpr} {f g x p : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ x → Tm env Δ p →
      Thm env Δ (∀ₒ x', x' <ₒ x.lift →ₒ ∀ₒ p', .app (.app f.lift.lift x') p' =ₒ .app (.app g.lift.lift x') p') →
      Thm env Δ (.app (.app (.app appsKrRightStep f) x) p =ₒ .app (.app (.app appsKrRightStep g) x) p) := by
    intro Δ f g x p hf hg hx hp hagree
    have bf := beta_srecFn appsKrRightBody_ty hf hx hp
    have bg := beta_srecFn appsKrRightBody_ty hg hx hp
    rw [appsKrRightBody_inst_red] at bf bg
    have hsf := srecStep_app_ty appsKrRightStep_ty hf hx hp
    have hsg := srecStep_app_ty appsKrRightStep_ty hg hx hp
    have htf : Tm env Δ (ifzT x (fst p) (.app (.app f (snd (sub x (lit 1)))) (pair (appE (fst p) (krT (snd (fst (sub x (lit 1)))) (snd p))) (snd p)))) :=
      ifzTTy hx (by otype) (app_fn2_ty' hf (by otype) (by otype))
    have htg : Tm env Δ (ifzT x (fst p) (.app (.app g (snd (sub x (lit 1)))) (pair (appE (fst p) (krT (snd (fst (sub x (lit 1)))) (snd p))) (snd p)))) :=
      ifzTTy hx (by otype) (app_fn2_ty' hg (by otype) (by otype))
    have hmid : Thm env Δ (
      ifzT x (fst p) (.app (.app f (snd (sub x (lit 1)))) (pair (appE (fst p) (krT (snd (fst (sub x (lit 1)))) (snd p))) (snd p))) =ₒ
      ifzT x (fst p) (.app (.app g (snd (sub x (lit 1)))) (pair (appE (fst p) (krT (snd (fst (sub x (lit 1)))) (snd p))) (snd p)))) := by
      refine cases_zero_succ hx (EqNTy htf htg) ?_ ?_
      · ointro_c hz
        let Δ0 := (x =ₒ zero) :: Δ
        have hf0 : env.HasType Δ0 f.lift fn2Ty := by unfold VExpr.lift; simpa only [inert_fn2Ty.liftN] using hf.weak (B := x =ₒ zero)
        have hg0 : env.HasType Δ0 g.lift fn2Ty := by unfold VExpr.lift; simpa only [inert_fn2Ty.liftN] using hg.weak (B := x =ₒ zero)
        have hbf0 : Tm env Δ0 (.app (.app f.lift (snd (sub x.lift (lit 1)))) (pair (appE (fst p.lift) (krT (snd (fst (sub x.lift (lit 1)))) (snd p.lift))) (snd p.lift))) :=
          app_fn2_ty' hf0 (by otype) (by otype)
        have hbg0 : Tm env Δ0 (.app (.app g.lift (snd (sub x.lift (lit 1)))) (pair (appE (fst p.lift) (krT (snd (fst (sub x.lift (lit 1)))) (snd p.lift))) (snd p.lift))) :=
          app_fn2_ty' hg0 (by otype) (by otype)
        exact otrans (ifzT_eq_zero (by otype) (by otype) hbf0 hz)
          (osymm (ifzT_eq_zero (by otype) (by otype) hbg0 hz) (ifzTTy (by otype) (by otype) hbg0) (by otype))
          (ifzTTy (by otype) (by otype) hbf0) (by otype) (ifzTTy (by otype) (by otype) hbg0)
      · ointro_c; ointro_c hS; olift_c hagree
        let Δ2 := (x.lift =ₒ S (.bvar 0)) :: nat :: Δ
        have hf2 : env.HasType Δ2 f.lift.lift fn2Ty := by
          simpa only [VExpr.lift, inert_fn2Ty.liftN] using (hf.weak (B := nat)).weak (B := x.lift =ₒ S (.bvar 0))
        have hg2 : env.HasType Δ2 g.lift.lift fn2Ty := by
          simpa only [VExpr.lift, inert_fn2Ty.liftN] using (hg.weak (B := nat)).weak (B := x.lift =ₒ S (.bvar 0))
        have hlt : Thm env Δ2 (snd (sub x.lift.lift (lit 1)) <ₒ x.lift.lift) := by
          orw_ [hS, sub_one_succ (by otype)]; exact lt_succ_of_le (by otype) (by otype) (Obj.snd_le (by otype))
        have s0 := Thm.allE hagree (by otype : Tm env Δ2 (snd (sub x.lift.lift (lit 1)))); onorm_c at s0
        have s := Thm.allE (s0.mp hlt) (by otype : Tm env Δ2 (pair (appE (fst p.lift.lift) (krT (snd (fst (sub x.lift.lift (lit 1)))) (snd p.lift.lift))) (snd p.lift.lift)))
        onorm_c at s
        have hbf2 : Tm env Δ2 (.app (.app f.lift.lift (snd (sub x.lift.lift (lit 1)))) (pair (appE (fst p.lift.lift) (krT (snd (fst (sub x.lift.lift (lit 1)))) (snd p.lift.lift))) (snd p.lift.lift))) :=
          app_fn2_ty' hf2 (by otype) (by otype)
        have hbg2 : Tm env Δ2 (.app (.app g.lift.lift (snd (sub x.lift.lift (lit 1)))) (pair (appE (fst p.lift.lift) (krT (snd (fst (sub x.lift.lift (lit 1)))) (snd p.lift.lift))) (snd p.lift.lift))) :=
          app_fn2_ty' hg2 (by otype) (by otype)
        exact otrans (ifzT_eq_succ (by otype) (by otype) (by otype) hbf2 hS)
          (otrans s (osymm (ifzT_eq_succ (by otype) (by otype) (by otype) hbg2 hS) (ifzTTy (by otype) (by otype) hbg2) hbg2) hbf2 hbg2 (ifzTTy (by otype) (by otype) hbg2))
          (ifzTTy (by otype) (by otype) hbf2) hbf2 (ifzTTy (by otype) (by otype) hbg2)
    exact otrans bf (otrans hmid (osymm bg hsg htg) htf htg hsg) hsf htf hsg
  have hu := srecFn_unfold inert_appsKrRightStep appsKrRightStep_ty hext hsp (pairTy he hst)
  have hb := beta_srecFn appsKrRightBody_ty (srecFnLam_ty appsKrRightStep_ty) hsp (pairTy he hst)
  rw [appsKrRightBody_inst_red] at hb
  have hsl := srecStep_app_ty appsKrRightStep_ty (srecFnLam_ty appsKrRightStep_ty) hsp (pairTy he hst)
  have hrec := srecLam_app inert_appsKrRightStep appsKrRightStep_ty (by otype : Tm env Γ (snd (sub sp (lit 1))))
    (by otype : Tm env Γ (pair (appE (fst (pair e st)) (krT (snd (fst (sub sp (lit 1)))) (snd (pair e st)))) (snd (pair e st))))
  have hdl : Tm env Γ (ifzT sp (fst (pair e st)) (.app (.app (srecFnLam appsKrRightStep) (snd (sub sp (lit 1))))
      (pair (appE (fst (pair e st)) (krT (snd (fst (sub sp (lit 1)))) (snd (pair e st)))) (snd (pair e st))))) :=
    ifzTTy hsp (by otype) (app_fn2_ty' (srecFnLam_ty appsKrRightStep_ty) (by otype) (by otype))
  have hdl2 : Tm env Γ (ifzT sp (fst (pair e st)) (srecFn appsKrRightStep (snd (sub sp (lit 1)))
      (pair (appE (fst (pair e st)) (krT (snd (fst (sub sp (lit 1)))) (snd (pair e st)))) (snd (pair e st))))) :=
    ifzTTy hsp (by otype) (srecFn_ty appsKrRightStep_ty (by otype) (by otype))
  have hcon := Thm.congr (f := ifzT sp.lift (fst (pair e.lift st.lift)) (.bvar 0))
    (by otype) (app_fn2_ty' (srecFnLam_ty appsKrRightStep_ty) (by otype) (by otype))
    (srecFn_ty appsKrRightStep_ty (by otype) (by otype)) hrec
  onorm_c at hcon
  have h1 := otrans (otrans hu hb (srecFn_ty appsKrRightStep_ty hsp (pairTy he hst)) hsl hdl) hcon
    (srecFn_ty appsKrRightStep_ty hsp (pairTy he hst)) hdl hdl2
  rw [show srecFn appsKrRightStep sp (pair e st) = appsKrRightT e sp st by unfold appsKrRightT; rfl,
    show srecFn appsKrRightStep (snd (sub sp (lit 1)))
      (pair (appE (fst (pair e st)) (krT (snd (fst (sub sp (lit 1)))) (snd (pair e st)))) (snd (pair e st))) =
      appsKrRightT (appE (fst (pair e st)) (krT (snd (fst (sub sp (lit 1)))) (snd (pair e st))))
        (snd (sub sp (lit 1))) (snd (pair e st)) by unfold appsKrRightT; rfl] at h1
  orw_ [fst_pair he hst, snd_pair he hst] at h1; exact h1

theorem swapSpineT_unfold {sp : VExpr} (hsp : Tm env Γ sp) :
    Thm env Γ (swapSpineT sp =ₒ
      ifzT sp zero (S (pair (pair (snd (fst (sub sp (lit 1)))) (fst (fst (sub sp (lit 1))))) (swapSpineT (snd (sub sp (lit 1))))))) := by
  have hext : ∀ {Δ : List VExpr} {f g x p : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ x → Tm env Δ p →
      Thm env Δ (∀ₒ x', x' <ₒ x.lift →ₒ ∀ₒ p', .app (.app f.lift.lift x') p' =ₒ .app (.app g.lift.lift x') p') →
      Thm env Δ (.app (.app (.app swapSpineStep f) x) p =ₒ .app (.app (.app swapSpineStep g) x) p) := by
    intro Δ f g x p hf hg hx hp hagree
    have bf := beta_srecFn swapSpineBody_ty hf hx hp
    have bg := beta_srecFn swapSpineBody_ty hg hx hp
    rw [swapSpineBody_inst_red] at bf bg
    have hsf := srecStep_app_ty swapSpineStep_ty hf hx hp
    have hsg := srecStep_app_ty swapSpineStep_ty hg hx hp
    have htf : Tm env Δ (ifzT x zero (S (pair (pair (snd (fst (sub x (lit 1)))) (fst (fst (sub x (lit 1))))) (.app (.app f (snd (sub x (lit 1)))) zero)))) :=
      ifzTTy hx Obj.zeroTy (STy (pairTy (by otype) (app0_fn2_ty' hf (by otype))))
    have htg : Tm env Δ (ifzT x zero (S (pair (pair (snd (fst (sub x (lit 1)))) (fst (fst (sub x (lit 1))))) (.app (.app g (snd (sub x (lit 1)))) zero)))) :=
      ifzTTy hx Obj.zeroTy (STy (pairTy (by otype) (app0_fn2_ty' hg (by otype))))
    have hmid : Thm env Δ (
      ifzT x zero (S (pair (pair (snd (fst (sub x (lit 1)))) (fst (fst (sub x (lit 1))))) (.app (.app f (snd (sub x (lit 1)))) zero))) =ₒ
      ifzT x zero (S (pair (pair (snd (fst (sub x (lit 1)))) (fst (fst (sub x (lit 1))))) (.app (.app g (snd (sub x (lit 1)))) zero)))) := by
      refine cases_zero_succ hx (EqNTy htf htg) ?_ ?_
      · ointro_c hz
        let Δ0 := (x =ₒ zero) :: Δ
        have hf0 : env.HasType Δ0 f.lift fn2Ty := by unfold VExpr.lift; simpa only [inert_fn2Ty.liftN] using hf.weak (B := x =ₒ zero)
        have hg0 : env.HasType Δ0 g.lift fn2Ty := by unfold VExpr.lift; simpa only [inert_fn2Ty.liftN] using hg.weak (B := x =ₒ zero)
        have hbf0 : Tm env Δ0 (S (pair (pair (snd (fst (sub x.lift (lit 1)))) (fst (fst (sub x.lift (lit 1))))) (.app (.app f.lift (snd (sub x.lift (lit 1)))) zero))) :=
          STy (pairTy (by otype) (app0_fn2_ty' hf0 (by otype)))
        have hbg0 : Tm env Δ0 (S (pair (pair (snd (fst (sub x.lift (lit 1)))) (fst (fst (sub x.lift (lit 1))))) (.app (.app g.lift (snd (sub x.lift (lit 1)))) zero))) :=
          STy (pairTy (by otype) (app0_fn2_ty' hg0 (by otype)))
        exact otrans (ifzT_eq_zero (by otype) Obj.zeroTy hbf0 hz)
          (osymm (ifzT_eq_zero (by otype) Obj.zeroTy hbg0 hz) (ifzTTy (by otype) Obj.zeroTy hbg0) Obj.zeroTy)
          (ifzTTy (by otype) Obj.zeroTy hbf0) Obj.zeroTy (ifzTTy (by otype) Obj.zeroTy hbg0)
      · ointro_c; ointro_c hS; olift_c hagree
        let Δ2 := (x.lift =ₒ S (.bvar 0)) :: nat :: Δ
        have hf2 : env.HasType Δ2 f.lift.lift fn2Ty := by
          simpa only [VExpr.lift, inert_fn2Ty.liftN] using (hf.weak (B := nat)).weak (B := x.lift =ₒ S (.bvar 0))
        have hg2 : env.HasType Δ2 g.lift.lift fn2Ty := by
          simpa only [VExpr.lift, inert_fn2Ty.liftN] using (hg.weak (B := nat)).weak (B := x.lift =ₒ S (.bvar 0))
        have hlt : Thm env Δ2 (snd (sub x.lift.lift (lit 1)) <ₒ x.lift.lift) := by
          orw_ [hS, sub_one_succ (by otype)]; exact lt_succ_of_le (by otype) (by otype) (Obj.snd_le (by otype))
        have s0 := Thm.allE hagree (by otype : Tm env Δ2 (snd (sub x.lift.lift (lit 1)))); onorm_c at s0
        have s := Thm.allE (s0.mp hlt) Obj.zeroTy; onorm_c at s
        have hcon := Thm.congr (f := S (pair (pair (snd (fst (sub x.lift.lift.lift (lit 1)))) (fst (fst (sub x.lift.lift.lift (lit 1))))) (.bvar 0)))
          (by otype) (app0_fn2_ty' hf2 (by otype)) (app0_fn2_ty' hg2 (by otype)) s
        onorm_c at hcon
        have hbf2 : Tm env Δ2 (S (pair (pair (snd (fst (sub x.lift.lift (lit 1)))) (fst (fst (sub x.lift.lift (lit 1))))) (.app (.app f.lift.lift (snd (sub x.lift.lift (lit 1)))) zero))) :=
          STy (pairTy (by otype) (app0_fn2_ty' hf2 (by otype)))
        have hbg2 : Tm env Δ2 (S (pair (pair (snd (fst (sub x.lift.lift (lit 1)))) (fst (fst (sub x.lift.lift (lit 1))))) (.app (.app g.lift.lift (snd (sub x.lift.lift (lit 1)))) zero))) :=
          STy (pairTy (by otype) (app0_fn2_ty' hg2 (by otype)))
        exact otrans (ifzT_eq_succ (by otype) (by otype) Obj.zeroTy hbf2 hS)
          (otrans hcon (osymm (ifzT_eq_succ (by otype) (by otype) Obj.zeroTy hbg2 hS) (ifzTTy (by otype) Obj.zeroTy hbg2) hbg2) hbf2 hbg2 (ifzTTy (by otype) Obj.zeroTy hbg2))
          (ifzTTy (by otype) Obj.zeroTy hbf2) hbf2 (ifzTTy (by otype) Obj.zeroTy hbg2)
    exact otrans bf (otrans hmid (osymm bg hsg htg) htf htg hsg) hsf htf hsg
  have hu := srecFn_unfold inert_swapSpineStep swapSpineStep_ty hext hsp Obj.zeroTy
  have hb := beta_srecFn swapSpineBody_ty (srecFnLam_ty swapSpineStep_ty) hsp Obj.zeroTy
  rw [swapSpineBody_inst_red] at hb
  have hsl := srecStep_app_ty swapSpineStep_ty (srecFnLam_ty swapSpineStep_ty) hsp Obj.zeroTy
  have hrec := srecLam_app inert_swapSpineStep swapSpineStep_ty (by otype : Tm env Γ (snd (sub sp (lit 1)))) Obj.zeroTy
  have hdl : Tm env Γ (ifzT sp zero (S (pair (pair (snd (fst (sub sp (lit 1)))) (fst (fst (sub sp (lit 1))))) (.app (.app (srecFnLam swapSpineStep) (snd (sub sp (lit 1)))) zero)))) :=
    ifzTTy hsp Obj.zeroTy (STy (pairTy (by otype) (app0_fn2_ty' (srecFnLam_ty swapSpineStep_ty) (by otype))))
  have hdl2 : Tm env Γ (ifzT sp zero (S (pair (pair (snd (fst (sub sp (lit 1)))) (fst (fst (sub sp (lit 1))))) (srecFn swapSpineStep (snd (sub sp (lit 1))) zero)))) :=
    ifzTTy hsp Obj.zeroTy (STy (pairTy (by otype) (srecFn_ty swapSpineStep_ty (by otype) Obj.zeroTy)))
  have hcon := Thm.congr (f := ifzT sp.lift zero (S (pair (pair (snd (fst (sub sp.lift (lit 1)))) (fst (fst (sub sp.lift (lit 1))))) (.bvar 0))))
    (by otype) (app0_fn2_ty' (srecFnLam_ty swapSpineStep_ty) (by otype))
    (srecFn_ty swapSpineStep_ty (by otype) Obj.zeroTy) hrec
  onorm_c at hcon
  have h1 := otrans (otrans hu hb (srecFn_ty swapSpineStep_ty hsp Obj.zeroTy) hsl hdl) hcon
    (srecFn_ty swapSpineStep_ty hsp Obj.zeroTy) hdl hdl2
  rw [show srecFn swapSpineStep sp zero = swapSpineT sp by unfold swapSpineT; rfl,
    show srecFn swapSpineStep (snd (sub sp (lit 1))) zero = swapSpineT (snd (sub sp (lit 1))) by unfold swapSpineT; rfl] at h1
  exact h1

theorem reflLeftSpineT_unfold {sp : VExpr} (hsp : Tm env Γ sp) :
    Thm env Γ (reflLeftSpineT sp =ₒ
      ifzT sp zero (S (pair (pair (fst (fst (sub sp (lit 1)))) (fst (fst (sub sp (lit 1))))) (reflLeftSpineT (snd (sub sp (lit 1))))))) := by
  have hext : ∀ {Δ : List VExpr} {f g x p : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ x → Tm env Δ p →
      Thm env Δ (∀ₒ x', x' <ₒ x.lift →ₒ ∀ₒ p', .app (.app f.lift.lift x') p' =ₒ .app (.app g.lift.lift x') p') →
      Thm env Δ (.app (.app (.app reflLeftSpineStep f) x) p =ₒ .app (.app (.app reflLeftSpineStep g) x) p) := by
    intro Δ f g x p hf hg hx hp hagree
    have bf := beta_srecFn reflLeftSpineBody_ty hf hx hp
    have bg := beta_srecFn reflLeftSpineBody_ty hg hx hp
    rw [reflLeftSpineBody_inst_red] at bf bg
    have hsf := srecStep_app_ty reflLeftSpineStep_ty hf hx hp
    have hsg := srecStep_app_ty reflLeftSpineStep_ty hg hx hp
    have htf : Tm env Δ (ifzT x zero (S (pair (pair (fst (fst (sub x (lit 1)))) (fst (fst (sub x (lit 1))))) (.app (.app f (snd (sub x (lit 1)))) zero)))) :=
      ifzTTy hx Obj.zeroTy (STy (pairTy (by otype) (app0_fn2_ty' hf (by otype))))
    have htg : Tm env Δ (ifzT x zero (S (pair (pair (fst (fst (sub x (lit 1)))) (fst (fst (sub x (lit 1))))) (.app (.app g (snd (sub x (lit 1)))) zero)))) :=
      ifzTTy hx Obj.zeroTy (STy (pairTy (by otype) (app0_fn2_ty' hg (by otype))))
    have hmid : Thm env Δ (
      ifzT x zero (S (pair (pair (fst (fst (sub x (lit 1)))) (fst (fst (sub x (lit 1))))) (.app (.app f (snd (sub x (lit 1)))) zero))) =ₒ
      ifzT x zero (S (pair (pair (fst (fst (sub x (lit 1)))) (fst (fst (sub x (lit 1))))) (.app (.app g (snd (sub x (lit 1)))) zero)))) := by
      refine cases_zero_succ hx (EqNTy htf htg) ?_ ?_
      · ointro_c hz
        let Δ0 := (x =ₒ zero) :: Δ
        have hf0 : env.HasType Δ0 f.lift fn2Ty := by unfold VExpr.lift; simpa only [inert_fn2Ty.liftN] using hf.weak (B := x =ₒ zero)
        have hg0 : env.HasType Δ0 g.lift fn2Ty := by unfold VExpr.lift; simpa only [inert_fn2Ty.liftN] using hg.weak (B := x =ₒ zero)
        have hbf0 : Tm env Δ0 (S (pair (pair (fst (fst (sub x.lift (lit 1)))) (fst (fst (sub x.lift (lit 1))))) (.app (.app f.lift (snd (sub x.lift (lit 1)))) zero))) :=
          STy (pairTy (by otype) (app0_fn2_ty' hf0 (by otype)))
        have hbg0 : Tm env Δ0 (S (pair (pair (fst (fst (sub x.lift (lit 1)))) (fst (fst (sub x.lift (lit 1))))) (.app (.app g.lift (snd (sub x.lift (lit 1)))) zero))) :=
          STy (pairTy (by otype) (app0_fn2_ty' hg0 (by otype)))
        exact otrans (ifzT_eq_zero (by otype) Obj.zeroTy hbf0 hz)
          (osymm (ifzT_eq_zero (by otype) Obj.zeroTy hbg0 hz) (ifzTTy (by otype) Obj.zeroTy hbg0) Obj.zeroTy)
          (ifzTTy (by otype) Obj.zeroTy hbf0) Obj.zeroTy (ifzTTy (by otype) Obj.zeroTy hbg0)
      · ointro_c; ointro_c hS; olift_c hagree
        let Δ2 := (x.lift =ₒ S (.bvar 0)) :: nat :: Δ
        have hf2 : env.HasType Δ2 f.lift.lift fn2Ty := by
          simpa only [VExpr.lift, inert_fn2Ty.liftN] using (hf.weak (B := nat)).weak (B := x.lift =ₒ S (.bvar 0))
        have hg2 : env.HasType Δ2 g.lift.lift fn2Ty := by
          simpa only [VExpr.lift, inert_fn2Ty.liftN] using (hg.weak (B := nat)).weak (B := x.lift =ₒ S (.bvar 0))
        have hlt : Thm env Δ2 (snd (sub x.lift.lift (lit 1)) <ₒ x.lift.lift) := by
          orw_ [hS, sub_one_succ (by otype)]; exact lt_succ_of_le (by otype) (by otype) (Obj.snd_le (by otype))
        have s0 := Thm.allE hagree (by otype : Tm env Δ2 (snd (sub x.lift.lift (lit 1)))); onorm_c at s0
        have s := Thm.allE (s0.mp hlt) Obj.zeroTy; onorm_c at s
        have hcon := Thm.congr (f := S (pair (pair (fst (fst (sub x.lift.lift.lift (lit 1)))) (fst (fst (sub x.lift.lift.lift (lit 1))))) (.bvar 0)))
          (by otype) (app0_fn2_ty' hf2 (by otype)) (app0_fn2_ty' hg2 (by otype)) s
        onorm_c at hcon
        have hbf2 : Tm env Δ2 (S (pair (pair (fst (fst (sub x.lift.lift (lit 1)))) (fst (fst (sub x.lift.lift (lit 1))))) (.app (.app f.lift.lift (snd (sub x.lift.lift (lit 1)))) zero))) :=
          STy (pairTy (by otype) (app0_fn2_ty' hf2 (by otype)))
        have hbg2 : Tm env Δ2 (S (pair (pair (fst (fst (sub x.lift.lift (lit 1)))) (fst (fst (sub x.lift.lift (lit 1))))) (.app (.app g.lift.lift (snd (sub x.lift.lift (lit 1)))) zero))) :=
          STy (pairTy (by otype) (app0_fn2_ty' hg2 (by otype)))
        exact otrans (ifzT_eq_succ (by otype) (by otype) Obj.zeroTy hbf2 hS)
          (otrans hcon (osymm (ifzT_eq_succ (by otype) (by otype) Obj.zeroTy hbg2 hS) (ifzTTy (by otype) Obj.zeroTy hbg2) hbg2) hbf2 hbg2 (ifzTTy (by otype) Obj.zeroTy hbg2))
          (ifzTTy (by otype) Obj.zeroTy hbf2) hbf2 (ifzTTy (by otype) Obj.zeroTy hbg2)
    exact otrans bf (otrans hmid (osymm bg hsg htg) htf htg hsg) hsf htf hsg
  have hu := srecFn_unfold inert_reflLeftSpineStep reflLeftSpineStep_ty hext hsp Obj.zeroTy
  have hb := beta_srecFn reflLeftSpineBody_ty (srecFnLam_ty reflLeftSpineStep_ty) hsp Obj.zeroTy
  rw [reflLeftSpineBody_inst_red] at hb
  have hsl := srecStep_app_ty reflLeftSpineStep_ty (srecFnLam_ty reflLeftSpineStep_ty) hsp Obj.zeroTy
  have hrec := srecLam_app inert_reflLeftSpineStep reflLeftSpineStep_ty (by otype : Tm env Γ (snd (sub sp (lit 1)))) Obj.zeroTy
  have hdl : Tm env Γ (ifzT sp zero (S (pair (pair (fst (fst (sub sp (lit 1)))) (fst (fst (sub sp (lit 1))))) (.app (.app (srecFnLam reflLeftSpineStep) (snd (sub sp (lit 1)))) zero)))) :=
    ifzTTy hsp Obj.zeroTy (STy (pairTy (by otype) (app0_fn2_ty' (srecFnLam_ty reflLeftSpineStep_ty) (by otype))))
  have hdl2 : Tm env Γ (ifzT sp zero (S (pair (pair (fst (fst (sub sp (lit 1)))) (fst (fst (sub sp (lit 1))))) (srecFn reflLeftSpineStep (snd (sub sp (lit 1))) zero)))) :=
    ifzTTy hsp Obj.zeroTy (STy (pairTy (by otype) (srecFn_ty reflLeftSpineStep_ty (by otype) Obj.zeroTy)))
  have hcon := Thm.congr (f := ifzT sp.lift zero (S (pair (pair (fst (fst (sub sp.lift (lit 1)))) (fst (fst (sub sp.lift (lit 1))))) (.bvar 0))))
    (by otype) (app0_fn2_ty' (srecFnLam_ty reflLeftSpineStep_ty) (by otype))
    (srecFn_ty reflLeftSpineStep_ty (by otype) Obj.zeroTy) hrec
  onorm_c at hcon
  have h1 := otrans (otrans hu hb (srecFn_ty reflLeftSpineStep_ty hsp Obj.zeroTy) hsl hdl) hcon
    (srecFn_ty reflLeftSpineStep_ty hsp Obj.zeroTy) hdl hdl2
  rw [show srecFn reflLeftSpineStep sp zero = reflLeftSpineT sp by unfold reflLeftSpineT; rfl,
    show srecFn reflLeftSpineStep (snd (sub sp (lit 1))) zero = reflLeftSpineT (snd (sub sp (lit 1))) by unfold reflLeftSpineT; rfl] at h1
  exact h1

theorem appsKrLeftT_zero {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st) :
    Thm env Γ (appsKrLeftT e zero st =ₒ e) := by
  orw_ [appsKrLeftT_unfold he Obj.zeroTy hst, ifzT_zero]

theorem appsKrLeftT_cons {e a1 a2 sp st : VExpr}
    (he : Tm env Γ e) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hsp : Tm env Γ sp) (hst : Tm env Γ st) :
    Thm env Γ (appsKrLeftT e (S (pair (pair a1 a2) sp)) st =ₒ appsKrLeftT (appE e (krT a1 st)) sp st) := by
  orw_ [appsKrLeftT_unfold he (by otype) hst, ifzT_succ, sub_one_succ, fst_pair, snd_pair, fst_pair]

theorem appsKrRightT_zero {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st) :
    Thm env Γ (appsKrRightT e zero st =ₒ e) := by
  orw_ [appsKrRightT_unfold he Obj.zeroTy hst, ifzT_zero]

theorem appsKrRightT_cons {e a1 a2 sp st : VExpr}
    (he : Tm env Γ e) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hsp : Tm env Γ sp) (hst : Tm env Γ st) :
    Thm env Γ (appsKrRightT e (S (pair (pair a1 a2) sp)) st =ₒ appsKrRightT (appE e (krT a2 st)) sp st) := by
  orw_ [appsKrRightT_unfold he (by otype) hst, ifzT_succ, sub_one_succ, fst_pair, snd_pair, snd_pair]

theorem swapSpineT_zero : Thm env Γ (swapSpineT zero =ₒ zero) := by
  orw_ [swapSpineT_unfold Obj.zeroTy, ifzT_zero]

theorem swapSpineT_cons {a1 a2 sp : VExpr} (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hsp : Tm env Γ sp) :
    Thm env Γ (swapSpineT (S (pair (pair a1 a2) sp)) =ₒ S (pair (pair a2 a1) (swapSpineT sp))) := by
  orw_ [swapSpineT_unfold (by otype), ifzT_succ, sub_one_succ, fst_pair, snd_pair, fst_pair, snd_pair]

theorem reflLeftSpineT_zero : Thm env Γ (reflLeftSpineT zero =ₒ zero) := by
  orw_ [reflLeftSpineT_unfold Obj.zeroTy, ifzT_zero]

theorem reflLeftSpineT_cons {a1 a2 sp : VExpr} (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hsp : Tm env Γ sp) :
    Thm env Γ (reflLeftSpineT (S (pair (pair a1 a2) sp)) =ₒ S (pair (pair a1 a1) (reflLeftSpineT sp))) := by
  orw_ [reflLeftSpineT_unfold (by otype), ifzT_succ, sub_one_succ, fst_pair, snd_pair, fst_pair]

private theorem instSpineLeftT_cons' {A a1 a2 sp : VExpr}
    (hA : Tm env Γ A) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hsp : Tm env Γ sp) :
    Thm env Γ (instSpineLeftT A (S (pair (pair a1 a2) sp)) =ₒ
      instSpineLeftT (instT (snd (div 7 A)) a1 zero) sp) := by
  orw_ [instSpineLeftT_unfold hA (STy (pairTy (pairTy ha1 ha2) hsp)),
    ifzT_succ, sub_one_succ, fst_pair, snd_pair, fst_pair]

private theorem instSpineRightT_cons' {A a1 a2 sp : VExpr}
    (hA : Tm env Γ A) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hsp : Tm env Γ sp) :
    Thm env Γ (instSpineRightT A (S (pair (pair a1 a2) sp)) =ₒ
      instSpineRightT (instT (snd (div 7 A)) a2 zero) sp) := by
  orw_ [instSpineRightT_unfold hA (STy (pairTy (pairTy ha1 ha2) hsp)),
    ifzT_succ, sub_one_succ, fst_pair, snd_pair, snd_pair]

set_option maxHeartbeats 600000 in
private theorem swapSpine_laws_c :
    Thm env [] (∀ₒ sp,
      lenListT (swapSpineT sp) =ₒ lenListT sp ∧ₒ
      (∀ₒ e, ∀ₒ st, appsKrLeftT e (swapSpineT sp) st =ₒ appsKrRightT e sp st) ∧ₒ
      (∀ₒ e, ∀ₒ st, appsKrRightT e (swapSpineT sp) st =ₒ appsKrLeftT e sp st) ∧ₒ
      (∀ₒ A, instSpineLeftT A (swapSpineT sp) =ₒ instSpineRightT A sp) ∧ₒ
      (∀ₒ A, instSpineRightT A (swapSpineT sp) =ₒ instSpineLeftT A sp)) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih
  refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
  · ointro_c hz
    orw_ [hz, swapSpineT_zero]
    refine Thm.conjI (by otype) (by otype) (Thm.refl (by otype))
      (Thm.conjI (by otype) (by otype) (by ointro_c; ointro_c; orw_ [appsKrLeftT_zero, appsKrRightT_zero])
        (Thm.conjI (by otype) (by otype) (by ointro_c; ointro_c; orw_ [appsKrRightT_zero, appsKrLeftT_zero])
          (Thm.conjI (by otype) (by otype) (by ointro_c; orw_ [instSpineLeftT_zero, instSpineRightT_zero])
            (by ointro_c; orw_ [instSpineRightT_zero, instSpineLeftT_zero]))))
  · ointro_c; ointro_c hS; olift_c ih
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
    have hlt : Thm env Γc (snd (.bvar 1) <ₒ .bvar 3) := by
      orw_ [hS]; exact lt_succ_of_le (by otype) (by otype) (Obj.snd_le (by otype))
    have s0 := Thm.allE ih (by otype : Tm env Γc (snd (.bvar 1))); onorm_c at s0
    have s := s0.mp hlt
    have hlen := Thm.conjE1 (by otype) (by otype) s
    have h1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s)
    have h2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s))
    have h3 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s)))
    have h4 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s)))
    have hp : Thm env Γc (.bvar 3 =ₒ S (pair (pair (fst (fst (.bvar 1))) (snd (fst (.bvar 1)))) (snd (.bvar 1)))) := by
      orw_ [Obj.pair_fst_snd (by otype : Tm env Γc (fst (.bvar 1))), Obj.pair_fst_snd (by otype : Tm env Γc (.bvar 1)), hS]
    orw_ [hp, swapSpineT_cons]
    refine Thm.conjI (by otype) (by otype) (by orw_ [lenListT_cons, lenListT_cons, hlen])
      (Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)))
    · ointro_c; ointro_c; olift_c h1; olift_c h1
      have t := Thm.allE (Thm.allE h1 (by otype : Tm env _ (appE (.bvar 1) (krT (snd (fst (.bvar 3))) (.bvar 0))))) (by otype : Tm env _ (.bvar 0))
      onorm_c at t; orw_ [appsKrLeftT_cons, appsKrRightT_cons, t]
    · ointro_c; ointro_c; olift_c h2; olift_c h2
      have t := Thm.allE (Thm.allE h2 (by otype : Tm env _ (appE (.bvar 1) (krT (fst (fst (.bvar 3))) (.bvar 0))))) (by otype : Tm env _ (.bvar 0))
      onorm_c at t; orw_ [appsKrRightT_cons, appsKrLeftT_cons, t]
    · ointro_c; olift_c h3
      have t := Thm.allE h3 (by otype : Tm env _ (instT (snd (div 7 (.bvar 0))) (snd (fst (.bvar 2))) zero))
      onorm_c at t
      orw_ [instSpineLeftT_cons', instSpineRightT_cons', t]
    · ointro_c; olift_c h4
      have t := Thm.allE h4 (by otype : Tm env _ (instT (snd (div 7 (.bvar 0))) (fst (fst (.bvar 2))) zero))
      onorm_c at t
      orw_ [instSpineRightT_cons', instSpineLeftT_cons', t]

theorem appsKrLeftT_swapSpine {e sp st : VExpr} (he : Tm env Γ e) (hsp : Tm env Γ sp) (hst : Tm env Γ st) :
    Thm env Γ (appsKrLeftT e (swapSpineT sp) st =ₒ appsKrRightT e sp st) := by
  have s := Thm.allE (swapSpine_laws_c (env := env)).weak0 hsp; onorm_c at s
  have h1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s)
  have t := Thm.allE (Thm.allE h1 he) hst; onorm_c at t; exact t

theorem appsKrRightT_swapSpine {e sp st : VExpr} (he : Tm env Γ e) (hsp : Tm env Γ sp) (hst : Tm env Γ st) :
    Thm env Γ (appsKrRightT e (swapSpineT sp) st =ₒ appsKrLeftT e sp st) := by
  have s := Thm.allE (swapSpine_laws_c (env := env)).weak0 hsp; onorm_c at s
  have h2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s))
  have t := Thm.allE (Thm.allE h2 he) hst; onorm_c at t; exact t

theorem instSpineLeftT_swapSpine {A sp : VExpr} (hA : Tm env Γ A) (hsp : Tm env Γ sp) :
    Thm env Γ (instSpineLeftT A (swapSpineT sp) =ₒ instSpineRightT A sp) := by
  have s := Thm.allE (swapSpine_laws_c (env := env)).weak0 hsp; onorm_c at s
  have h3 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s)))
  have t := Thm.allE h3 hA; onorm_c at t; exact t

theorem instSpineRightT_swapSpine {A sp : VExpr} (hA : Tm env Γ A) (hsp : Tm env Γ sp) :
    Thm env Γ (instSpineRightT A (swapSpineT sp) =ₒ instSpineLeftT A sp) := by
  have s := Thm.allE (swapSpine_laws_c (env := env)).weak0 hsp; onorm_c at s
  have h4 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s)))
  have t := Thm.allE h4 hA; onorm_c at t; exact t

set_option maxHeartbeats 600000 in
private theorem reflLeftSpine_laws_c :
    Thm env [] (∀ₒ sp,
      lenListT (reflLeftSpineT sp) =ₒ lenListT sp ∧ₒ
      (∀ₒ e, ∀ₒ st, appsKrLeftT e (reflLeftSpineT sp) st =ₒ appsKrLeftT e sp st) ∧ₒ
      (∀ₒ e, ∀ₒ st, appsKrRightT e (reflLeftSpineT sp) st =ₒ appsKrLeftT e sp st) ∧ₒ
      (∀ₒ A, instSpineLeftT A (reflLeftSpineT sp) =ₒ instSpineLeftT A sp) ∧ₒ
      (∀ₒ A, instSpineRightT A (reflLeftSpineT sp) =ₒ instSpineLeftT A sp)) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih
  refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
  · ointro_c hz
    orw_ [hz, reflLeftSpineT_zero]
    refine Thm.conjI (by otype) (by otype) (Thm.refl (by otype))
      (Thm.conjI (by otype) (by otype) (by ointro_c; ointro_c; orw_ [appsKrLeftT_zero])
        (Thm.conjI (by otype) (by otype) (by ointro_c; ointro_c; orw_ [appsKrRightT_zero, appsKrLeftT_zero])
          (Thm.conjI (by otype) (by otype) (by ointro_c; orw_ [instSpineLeftT_zero])
            (by ointro_c; orw_ [instSpineRightT_zero, instSpineLeftT_zero]))))
  · ointro_c; ointro_c hS; olift_c ih
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
    have hlt : Thm env Γc (snd (.bvar 1) <ₒ .bvar 3) := by
      orw_ [hS]; exact lt_succ_of_le (by otype) (by otype) (Obj.snd_le (by otype))
    have s0 := Thm.allE ih (by otype : Tm env Γc (snd (.bvar 1))); onorm_c at s0
    have s := s0.mp hlt
    have hlen := Thm.conjE1 (by otype) (by otype) s
    have h1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s)
    have h2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s))
    have h3 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s)))
    have h4 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s)))
    have hp : Thm env Γc (.bvar 3 =ₒ S (pair (pair (fst (fst (.bvar 1))) (snd (fst (.bvar 1)))) (snd (.bvar 1)))) := by
      orw_ [Obj.pair_fst_snd (by otype : Tm env Γc (fst (.bvar 1))), Obj.pair_fst_snd (by otype : Tm env Γc (.bvar 1)), hS]
    orw_ [hp, reflLeftSpineT_cons]
    refine Thm.conjI (by otype) (by otype) (by orw_ [lenListT_cons, lenListT_cons, hlen])
      (Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)))
    · ointro_c; ointro_c; olift_c h1; olift_c h1
      have t := Thm.allE (Thm.allE h1 (by otype : Tm env _ (appE (.bvar 1) (krT (fst (fst (.bvar 3))) (.bvar 0))))) (by otype : Tm env _ (.bvar 0))
      onorm_c at t; orw_ [appsKrLeftT_cons, appsKrLeftT_cons, t]
    · ointro_c; ointro_c; olift_c h2; olift_c h2
      have t := Thm.allE (Thm.allE h2 (by otype : Tm env _ (appE (.bvar 1) (krT (fst (fst (.bvar 3))) (.bvar 0))))) (by otype : Tm env _ (.bvar 0))
      onorm_c at t; orw_ [appsKrRightT_cons, appsKrLeftT_cons, t]
    · ointro_c; olift_c h3
      have t := Thm.allE h3 (by otype : Tm env _ (instT (snd (div 7 (.bvar 0))) (fst (fst (.bvar 2))) zero))
      onorm_c at t
      orw_ [instSpineLeftT_cons', instSpineLeftT_cons', t]
    · ointro_c; olift_c h4
      have t := Thm.allE h4 (by otype : Tm env _ (instT (snd (div 7 (.bvar 0))) (fst (fst (.bvar 2))) zero))
      onorm_c at t
      orw_ [instSpineRightT_cons', instSpineLeftT_cons', t]

theorem appsKrLeftT_reflLeftSpine {e sp st : VExpr} (he : Tm env Γ e) (hsp : Tm env Γ sp) (hst : Tm env Γ st) :
    Thm env Γ (appsKrLeftT e (reflLeftSpineT sp) st =ₒ appsKrLeftT e sp st) := by
  have s := Thm.allE (reflLeftSpine_laws_c (env := env)).weak0 hsp; onorm_c at s
  have h1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s)
  have t := Thm.allE (Thm.allE h1 he) hst; onorm_c at t; exact t

theorem appsKrRightT_reflLeftSpine {e sp st : VExpr} (he : Tm env Γ e) (hsp : Tm env Γ sp) (hst : Tm env Γ st) :
    Thm env Γ (appsKrRightT e (reflLeftSpineT sp) st =ₒ appsKrLeftT e sp st) := by
  have s := Thm.allE (reflLeftSpine_laws_c (env := env)).weak0 hsp; onorm_c at s
  have h2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s))
  have t := Thm.allE (Thm.allE h2 he) hst; onorm_c at t; exact t

theorem instSpineLeftT_reflLeftSpine {A sp : VExpr} (hA : Tm env Γ A) (hsp : Tm env Γ sp) :
    Thm env Γ (instSpineLeftT A (reflLeftSpineT sp) =ₒ instSpineLeftT A sp) := by
  have s := Thm.allE (reflLeftSpine_laws_c (env := env)).weak0 hsp; onorm_c at s
  have h3 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s)))
  have t := Thm.allE h3 hA; onorm_c at t; exact t

theorem instSpineRightT_reflLeftSpine {A sp : VExpr} (hA : Tm env Γ A) (hsp : Tm env Γ sp) :
    Thm env Γ (instSpineRightT A (reflLeftSpineT sp) =ₒ instSpineLeftT A sp) := by
  have s := Thm.allE (reflLeftSpine_laws_c (env := env)).weak0 hsp; onorm_c at s
  have h4 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s)))
  have t := Thm.allE h4 hA; onorm_c at t; exact t

end SpineUnfold

/-! #### `ValidTypeSpine` and `DomWellTyped` -/

/-- One small-domain `Pi`-peeling step of `ValidTypeSpine`. -/
def ValidTypeStep (Δ Aj1 Aj2 a1 a2 st1 st2 Aj1' Aj2' : VExpr) : VExpr :=
  let D1 := fst (div 7 Aj1)
  let B1 := snd (div 7 Aj1)
  let D2 := fst (div 7 Aj2)
  let B2 := snd (div 7 Aj2)
  Aj1 =ₒ piE D1 B1 ∧ₒ Aj2 =ₒ piE D2 B2 ∧ₒ
  NoLargeSortT D1 =ₒ zero ∧ₒ NoLargeSortT D2 =ₒ zero ∧ₒ
  flevelT D1 (stγ st1) =ₒ flevelT D2 (stγ st2) ∧ₒ
  lit 1 ≤ₒ flevelT D1 (stγ st1) ∧ₒ flevelT D1 (stγ st1) ≤ₒ lit 2 ∧ₒ
  NoLargeSortT a1 =ₒ zero ∧ₒ NoLargeSortT a2 =ₒ zero ∧ₒ
  flevelT a1 (stγ st1) =ₒ sub (flevelT D1 (stγ st1)) (lit 1) ∧ₒ
  flevelT a2 (stγ st2) =ₒ sub (flevelT D2 (stγ st2)) (lit 1) ∧ₒ
  AppCompatAll a1 ∧ₒ AppCompatAll a2 ∧ₒ
  HygieneT (krT a1 st1) =ₒ zero ∧ₒ HygieneT (krT a2 st2) =ₒ zero ∧ₒ
  (∃ₒ u, le1T u =ₒ zero ∧ₒ BDeriv natT Δ.lift (domT D1.lift st1.lift) (domT D2.lift st2.lift) (sortE u)) ∧ₒ
  BDeriv natT Δ (krT a1 st1) (krT a2 st2) (domT D1 st1) ∧ₒ
  Aj1' =ₒ instT B1 a1 zero ∧ₒ Aj2' =ₒ instT B2 a2 zero

/-- Purely type-level valid small-domain argument spine peeling `(A1, A2)` along `sp`. -/
def ValidTypeSpine (Δ A1 A2 st1 st2 sp : VExpr) : VExpr :=
  ∃ₒ As1, ∃ₒ As2,
    nthExprT zero As1 zero =ₒ A1.lift.lift ∧ₒ
    nthExprT zero As2 zero =ₒ A2.lift.lift ∧ₒ
    ∀ₒ j, j <ₒ lenListT sp.lift.lift.lift →ₒ
      ValidTypeStep Δ.lift.lift.lift
        (nthExprT j As1 zero) (nthExprT j As2 zero)
        (fst (nthExprT j sp.lift.lift.lift zero)) (snd (nthExprT j sp.lift.lift.lift zero))
        st1.lift.lift.lift st2.lift.lift.lift
        (nthExprT (S j) As1 zero) (nthExprT (S j) As2 zero)

/-- Every small domain along any valid peeling of `A` in `Δ` under `st` is `BDeriv`-well-typed
    and has `flevel ∈ [1, 2]`. -/
def DomWellTyped (Δ A st : VExpr) : VExpr :=
  ∀ₒ sp, ValidTypeSpine Δ.lift A.lift A.lift st.lift st.lift sp →ₒ
    ∀ₒ D, ∀ₒ B, instSpineLeftT A.lift.lift.lift sp =ₒ piE D B →ₒ
      lit 1 ≤ₒ flevelT D (stγ st.lift.lift.lift) ∧ₒ
      flevelT D (stγ st.lift.lift.lift) ≤ₒ lit 2 ∧ₒ
      ∃ₒ uD, le1T uD =ₒ zero ∧ₒ
        BDeriv natT Δ.lift.lift.lift.lift (domT D st.lift.lift.lift.lift)
          (domT D st.lift.lift.lift.lift) (sortE uD)

section ValidSpineSimpTy
variable {m k : Nat} {Δ A1 A2 a1 a2 st1 st2 A1' A2' sp A st x : VExpr}

@[obj_simp] theorem ValidTypeStep_liftN :
    (ValidTypeStep Δ A1 A2 a1 a2 st1 st2 A1' A2').liftN m k =
      ValidTypeStep (Δ.liftN m k) (A1.liftN m k) (A2.liftN m k) (a1.liftN m k) (a2.liftN m k)
        (st1.liftN m k) (st2.liftN m k) (A1'.liftN m k) (A2'.liftN m k) := by
  simp only [ValidTypeStep, obj_simp, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem ValidTypeStep_inst :
    (ValidTypeStep Δ A1 A2 a1 a2 st1 st2 A1' A2').inst x k =
      ValidTypeStep (Δ.inst x k) (A1.inst x k) (A2.inst x k) (a1.inst x k) (a2.inst x k)
        (st1.inst x k) (st2.inst x k) (A1'.inst x k) (A2'.inst x k) := by
  simp only [ValidTypeStep, obj_simp, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem ValidTypeSpine_liftN :
    (ValidTypeSpine Δ A1 A2 st1 st2 sp).liftN m k =
      ValidTypeSpine (Δ.liftN m k) (A1.liftN m k) (A2.liftN m k) (st1.liftN m k) (st2.liftN m k) (sp.liftN m k) := by
  simp only [ValidTypeSpine, obj_simp, VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar,
    Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] theorem ValidTypeSpine_inst :
    (ValidTypeSpine Δ A1 A2 st1 st2 sp).inst x k =
      ValidTypeSpine (Δ.inst x k) (A1.inst x k) (A2.inst x k) (st1.inst x k) (st2.inst x k) (sp.inst x k) := by
  simp only [ValidTypeSpine, obj_simp, VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar,
    Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] theorem DomWellTyped_liftN :
    (DomWellTyped Δ A st).liftN m k = DomWellTyped (Δ.liftN m k) (A.liftN m k) (st.liftN m k) := by
  simp only [DomWellTyped, obj_simp, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] theorem DomWellTyped_inst :
    (DomWellTyped Δ A st).inst x k = DomWellTyped (Δ.inst x k) (A.inst x k) (st.inst x k) := by
  simp only [DomWellTyped, obj_simp, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem ValidTypeStepTy (hΔ : Tm env Γ Δ) (h1 : Tm env Γ A1) (h2 : Tm env Γ A2)
    (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hs1 : Tm env Γ st1) (hs2 : Tm env Γ st2)
    (h1' : Tm env Γ A1') (h2' : Tm env Γ A2') :
    env.HasType Γ (ValidTypeStep Δ A1 A2 a1 a2 st1 st2 A1' A2') (.sort .zero) := by
  unfold ValidTypeStep; otype

theorem ValidTypeSpineTy (hΔ : Tm env Γ Δ) (h1 : Tm env Γ A1) (h2 : Tm env Γ A2)
    (hs1 : Tm env Γ st1) (hs2 : Tm env Γ st2) (hsp : Tm env Γ sp) :
    env.HasType Γ (ValidTypeSpine Δ A1 A2 st1 st2 sp) (.sort .zero) := by
  unfold ValidTypeSpine
  exact exTy (exTy (conjTy (EqNTy (by otype) (by otype))
    (conjTy (EqNTy (by otype) (by otype))
      (allTy (impTy (by otype)
        (ValidTypeStepTy (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)))))))

theorem DomWellTypedTy (hΔ : Tm env Γ Δ) (hA : Tm env Γ A) (hst : Tm env Γ st) :
    env.HasType Γ (DomWellTyped Δ A st) (.sort .zero) := by
  unfold DomWellTyped
  exact allTy (impTy (ValidTypeSpineTy (by otype) (by otype) (by otype) (by otype) (by otype) (by otype))
    (allTy (allTy (impTy (by otype) (by otype)))))

end Ty
end ValidSpineSimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine ValidTypeStepTy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine ValidTypeSpineTy ?_ ?_ ?_ ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine DomWellTypedTy ?_ ?_ ?_) <;> otype))

end
end Incomplete.RealizeObj


