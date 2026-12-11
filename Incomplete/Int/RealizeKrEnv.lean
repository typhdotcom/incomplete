module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.RealizeKrDefs

/-!
# Realizability Environment, `rzFamTyT` Congruence, and Case Invariants (`RealizeKrEnv`)

Core environment and case-invariant layer for Theorem A (`kr_sound_obj`):
1. **Source & target level helpers**:
   - `CtxFLevelLe3T` and `bdefeq_flevel_le3_nat` (`flevelT T γ ≤ 3` on every `BDeriv natT` judgment).
   - `isLargeFamT_isLargeT_pos`, `instL1T_liftT`, `instL1T_krT_of_isLargeFamT_{sort,pi}`.
   - `CtxSmallNoLargeT` and `bdefeq_small_NoLargeSortT_nat` (every `isLargeT T γ = 0` type in
     `BDeriv natT` satisfies `NoLargeSortT T = 0`).
2. **`rzFamTyT` lifting & `FamDomsOK` + `BDeriv_rzFamTyT_defeq`**:
   - `rzFamTyT_lift1_ext` (`rzFamTyT (liftT 1 A 0) (extSt D0 st) (liftT 1 K 0) = liftT 1 (rzFamTyT A st K) 0`).
   - `ValidTypeSpine_{zero,cons,tail}` and `FamDomsOK_{lift,sort,motiveTyT,step_pi,inst_small}`.
   - `BDeriv_rzFamTyT_defeq`: definitional equality of `rzFamTyT A st K1` and `rzFamTyT A st K2`.
3. **4-case invariants & single-substitution `TypeEnvRel`**:
   - `KrCase1OK`, `KrCase2OK`, `KrCase3OK`, `KrCase4OK`, `KrCasesOK`.
   - `KrCasesOK_{symm,trans,refl_left,lift1}`.
   - `TypeEnvRel` with `TypeEnvRel_{zero,ext_small,beta_cons}`.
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
  rzFamTyT appsKrLeftT appsKrRightT swapSpineT reflLeftSpineT

/-! ### Local Helpers -/

section Helpers
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 600000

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

private theorem lit_le {a b : Nat} (h : a ≤ b) : Thm env Γ (lit a ≤ₒ lit b) := by
  show Thm env Γ (sub (lit a) (lit b) =ₒ zero)
  orw_ [lit_sub a b]; rw [Nat.sub_eq_zero_of_le h]; exact Thm.refl Obj.zeroTy

private theorem levT_eq_one_or_two {u : VExpr} (hu : Tm env Γ u)
    (hle1 : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (levT u =ₒ lit 1 ∨ₒ levT u =ₒ lit 2) :=
  (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp hle1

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

private theorem add_eq_zero_both' {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (h : Thm env Γ (add a b =ₒ zero)) : Thm env Γ (a =ₒ zero) ∧ Thm env Γ (b =ₒ zero) := by
  have ha0 : Thm env Γ (a =ₒ zero) := by
    refine cases_zero_succ ha (by otype) (by ointro_c hz; exact hz) ?_
    ointro_c; ointro_c hS; olift_c h; orw_ [hS, succ_add] at h
    exact Thm.exfalso ((succ_ne_zero (by otype)).mp h) (by otype)
  have hb0 : Thm env Γ (b =ₒ zero) := by orw_ [ha0, zero_add hb] at h; exact h
  exact ⟨ha0, hb0⟩

private theorem le2_sub1_eq_zero {n : VExpr} (hn : Tm env Γ n)
    (hle : Thm env Γ (n ≤ₒ lit 2)) : Thm env Γ (sub (sub n (lit 1)) (lit 1) =ₒ zero) := by
  refine cases_zero_succ hn (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, zero_sub (litTy 1), zero_sub (litTy 1)]
  · ointro_c; ointro_c hS; olift_c hle
    orw_ [hS, sub_one_succ (by otype)]
    orw_ [hS] at hle
    exact le_of_succ_le_succ (by otype) (litTy 1) hle

theorem lookT_cons_succ {A g i : VExpr} (hA : Tm env Γ A) (hg : Tm env Γ g) (hi : Tm env Γ i) :
    Thm env Γ (lookT (S (pair A g)) (S i) =ₒ
      ifzT (lookT g i) zero (S (liftT (lit 1) (sub (lookT g i) (lit 1)) zero))) := by
  refine cases_zero_succ (by otype : Tm env Γ (lookT g i)) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, ifzT_zero]; exact lookT_cons_succ_zero (by otype) (by otype) (by otype) hz
  · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ, sub_one_succ (by otype)]
    exact lookT_cons_succ_succ (by otype) (by otype) (by otype) (by otype) hS

private theorem piE_inj {D1 B1 D2 B2 : VExpr}
    (hD1 : Tm env Γ D1) (hB1 : Tm env Γ B1) (hD2 : Tm env Γ D2) (hB2 : Tm env Γ B2)
    (heq : Thm env Γ (piE D1 B1 =ₒ piE D2 B2)) :
    Thm env Γ (D1 =ₒ D2) ∧ Thm env Γ (B1 =ₒ B2) := by
  have hdiv := Thm.congr (f := div 7 (.bvar 0)) (by otype) (by otype) (by otype) heq
  onorm_c at hdiv
  have hd1 := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (pairTy hD1 hB1) (litTy 5) (lit_lt (by decide))
  have hd2 := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (pairTy hD2 hB2) (litTy 5) (lit_lt (by decide))
  unfold piE at hdiv; orw_ [hd1, hd2] at hdiv
  have hD : Thm env Γ (D1 =ₒ D2) := by
    have h := Thm.congr (f := fst (.bvar 0)) (by otype) (by otype) (by otype) hdiv
    onorm_c at h; orw_ [fst_pair hD1 hB1, fst_pair hD2 hB2] at h; exact h
  have hB : Thm env Γ (B1 =ₒ B2) := by
    have h := Thm.congr (f := snd (.bvar 0)) (by otype) (by otype) (by otype) hdiv
    onorm_c at h; orw_ [snd_pair hD1 hB1, snd_pair hD2 hB2] at h; exact h
  exact ⟨hD, hB⟩

private theorem isLargeT_inst_zero_small {B a γ : VExpr}
    (hB : Tm env Γ B) (ha : Tm env Γ a) (hγ : Tm env Γ γ)
    (hsm : Thm env Γ (isLargeT a γ =ₒ zero)) :
    Thm env Γ (isLargeT (instT B a zero) γ =ₒ isLargeT B (S (pair (flevelT a γ) γ))) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_inst_c (env := env)).weak0 hB) ha) Obj.zeroTy) hγ
  onorm_c at s; orw_ [liftT_zero_n ha Obj.zeroTy, insLvlT_zero] at s; exact s.mp hsm

private theorem not_le_3_2 (h : Thm env Γ (lit 3 ≤ₒ lit 2)) : Thm env Γ falseS := by
  change Thm env Γ (sub (lit 3) (lit 2) =ₒ zero) at h
  orw_ [lit_sub 3 2] at h
  exact (succ_ne_zero Obj.zeroTy).mp h

private theorem lit1_lt_of_sub_one_succ {x p : VExpr} (hx : Tm env Γ x) (hp : Tm env Γ p)
    (heq : Thm env Γ (sub x (lit 1) =ₒ S p)) : Thm env Γ (lit 1 <ₒ x) := by
  refine cases_zero_succ hx (by otype) ?_ ?_
  · ointro_c hz; olift_c heq; orw_ [hz, zero_sub (litTy 1)] at heq
    exact Thm.exfalso ((zero_ne_succ (by otype)).mp heq) (by otype)
  · ointro_c; ointro_c hS; olift_c heq; olift_c heq
    orw_ [hS, sub_one_succ (by otype)] at heq
    orw_ [hS, heq]
    exact succ_le_succ (litTy 1) (STy (by otype)) (succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype)))

private theorem lt_or_eq_of_le' {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (hle : Thm env Γ (a ≤ₒ b)) : Thm env Γ (a <ₒ b ∨ₒ a =ₒ b) := by
  have hex := (Thm.iffE1 (by otype) (by otype) (le_iff_exists ha hb)).mp hle
  refine Thm.exEHT (by otype) (by otype) hex fun _ hc => ?_
  onorm_c at hc ⊢
  refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hc; orw_ [hz, add_zero (by otype)] at hc
    exact Thm.disjI2 (by otype) (by otype) hc
  · ointro_c; ointro_c hS; olift_c hc; olift_c hc; orw_ [hS, add_succ] at hc
    refine Thm.disjI1 (by otype) (by otype) ?_
    orw_ [← hc]; exact succ_le_succ (by otype) (by otype) (le_add_right (by otype) (by otype))

private theorem isLargeT_zero_of_flevel_le1 {e γ : VExpr} (he : Tm env Γ e) (hγ : Tm env Γ γ)
    (hle : Thm env Γ (sub (flevelT e γ) (lit 1) =ₒ zero)) :
    Thm env Γ (isLargeT e γ =ₒ zero) := by
  have hlt : Thm env Γ (mod 7 e <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env Γ (mod 7 e)) (by otype) hlt fun tg htg => ?_
  ointro_c htag; olift_c hle
  match tg, htg with
  | 0, _ =>
    have heq := expr_decomp_bvar (weakNat he) htag
    orw_ [heq]; exact isLargeT_bvar (by otype) (weakNat hγ)
  | 1, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_sort (weakNat he) htag
    orw_ [heq] at hle; orw_ [heq]
    have hs := flevelT_sort (by otype : Tm env Γc (div 7 e.lift)) (weakNat hγ)
    unfold sortE at hle; orw_ [hs] at hle
    -- `flevelT (sortE l) γ = add (sub (levT l) 1) 2`, so `sub (flevelT ...) 1 = S (sub (levT l) 1) ≠ 0`
    rw [show lit 2 = S (S zero) from rfl] at hle
    orw_ [add_succ, sub_one_succ (by otype), add_succ] at hle
    exact Thm.exfalso ((succ_ne_zero (by otype)).mp hle) (by otype)
  | 2, _ =>
    have heq := expr_decomp_const (weakNat he) htag
    orw_ [heq]; exact isLargeT_const (by otype) (by otype) (weakNat hγ)
  | 3, _ =>
    have heq := expr_decomp_app (weakNat he) htag
    orw_ [heq]; exact isLargeT_app (by otype) (by otype) (weakNat hγ)
  | 4, _ =>
    have heq := expr_decomp_lam (weakNat he) htag
    orw_ [heq]; exact isLargeT_lam (by otype) (by otype) (weakNat hγ)
  | 5, _ =>
    have heq := expr_decomp_pi (weakNat he) htag
    orw_ [heq] at hle; orw_ [heq]
    unfold piE at hle; orw_ [flevelT_forallE] at hle
    orw_ [isLargeT_pi (by otype) (by otype) (weakNat hγ), hle, ifzT_zero]
  | 6, _ =>
    have heq := expr_decomp_proj (weakNat he) htag
    orw_ [heq]; exact isLargeT_proj (by otype) (by otype) (by otype) (weakNat hγ)

private theorem liftListT1_liftListT1_comm_c :
    Thm env [] (∀ₒ L, ∀ₒ k, liftListT (lit 1) zero (liftListT (lit 1) k L) =ₒ
      liftListT (lit 1) (S k) (liftListT (lit 1) zero L)) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c
  refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
  · ointro_c hz
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
    orw_ [hz, liftListT_zero (litTy 1) (by otype : Tm env Γc (.bvar 1)),
      liftListT_zero (litTy 1) Obj.zeroTy, liftListT_zero (litTy 1) (STy (by otype : Tm env Γc (.bvar 1)))]
  · ointro_c; ointro_c hS; olift_c ih; olift_c ih
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
    have hLp : Thm env Γc (.bvar 4 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by
      orw_ [Obj.pair_fst_snd (by otype : Tm env Γc (.bvar 1)), hS]
    have hlt : Thm env Γc (snd (.bvar 1) <ₒ .bvar 4) := by
      orw_ [hS]; exact lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (lt_succ (by otype))
    have s := Thm.allE ih (by otype : Tm env Γc (snd (.bvar 1))); onorm_c at s
    have s2 := Thm.allE (s.mp hlt) (by otype : Tm env Γc (.bvar 2)); onorm_c at s2
    orw_ [hLp, liftListT_cons, liftListT_cons, liftListT_cons, liftListT_cons,
      liftT_liftT_comm (litTy 1) (by otype) Obj.zeroTy (by otype) (zero_le (by otype)), s2]

private theorem liftListT1_liftListT1_comm {L k : VExpr} (hL : Tm env Γ L) (hk : Tm env Γ k) :
    Thm env Γ (liftListT (lit 1) zero (liftListT (lit 1) k L) =ₒ
      liftListT (lit 1) (S k) (liftListT (lit 1) zero L)) := by
  have s := Thm.allE (Thm.allE (liftListT1_liftListT1_comm_c (env := env)).weak0 hL) hk
  onorm_c at s; exact s

private theorem liftT_m_liftT1_absorb {m e k : VExpr} (hm : Tm env Γ m) (he : Tm env Γ e) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (liftT (lit 1) e k) k =ₒ liftT (add m (lit 1)) e k) := by
  have hgen : Thm env Γ (∀ₒ n, liftT n (liftT (lit 1) e.lift k.lift) k.lift =ₒ liftT (add n (lit 1)) e.lift k.lift) := by
    refine Thm.ind (by otype) ?_ ?_
    · onorm_c; orw_ [liftT_zero_n (by otype) hk, zero_add (litTy 1)]
    · ointro_c ih
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ih
      have hk2 : Tm env Γc k.lift.lift := by otype
      have h1 := liftT_liftT_absorb (by otype : Tm env Γc (.bvar 1)) (by otype : Tm env Γc (liftT (lit 1) e.lift.lift k.lift.lift))
        hk2 hk2 (le_refl hk2) (le_add_right hk2 (by otype))
      have h2 := liftT_liftT_absorb (by otype : Tm env Γc (add (.bvar 1) (lit 1))) (by otype : Tm env Γc e.lift.lift)
        hk2 hk2 (le_refl hk2) (le_add_right hk2 (by otype))
      orw_ [← h1, ih, h2, succ_add]
  have s := Thm.allE hgen hm; onorm_c at s; exact s

private theorem liftT_instT_m {m e a j k : VExpr}
    (hm : Tm env Γ m) (he : Tm env Γ e) (ha : Tm env Γ a) (hj : Tm env Γ j) (hk : Tm env Γ k)
    (hjk : Thm env Γ (j ≤ₒ k)) :
    Thm env Γ (liftT m (instT e a j) k =ₒ
      instT (liftT m e (S k)) (liftT m a (sub k j)) j) := by
  have hgen : Thm env Γ (∀ₒ n, liftT n (instT e.lift a.lift j.lift) k.lift =ₒ
      instT (liftT n e.lift (S k.lift)) (liftT n a.lift (sub k.lift j.lift)) j.lift) := by
    refine Thm.ind (by otype) ?_ ?_
    · onorm_c; orw_ [liftT_zero_n (by otype) hk, liftT_zero_n he (STy hk), liftT_zero_n ha (subTy hk hj)]
    · ointro_c ih; olift_c hjk; olift_c hjk
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ih
      have hn : Tm env Γc (.bvar 1) := by otype
      have hk2 : Tm env Γc k.lift.lift := by otype
      have hj2 : Tm env Γc j.lift.lift := by otype
      have ha2 : Tm env Γc a.lift.lift := by otype
      have he2 : Tm env Γc e.lift.lift := by otype
      have hstep := liftT_instT (by otype : Tm env Γc (liftT (.bvar 1) e.lift.lift (S k.lift.lift)))
        (by otype : Tm env Γc (liftT (.bvar 1) a.lift.lift (sub k.lift.lift j.lift.lift))) hj2 hk2 hjk
      have h1 := liftT_liftT_absorb hn (by otype : Tm env Γc (instT e.lift.lift a.lift.lift j.lift.lift)) hk2 hk2 (le_refl hk2) (le_add_right hk2 hn)
      have h2 := liftT_liftT_absorb hn he2 (STy hk2) (STy hk2) (le_refl (STy hk2)) (le_add_right (STy hk2) hn)
      have h3 := liftT_liftT_absorb hn ha2 (subTy hk2 hj2) (subTy hk2 hj2) (le_refl (subTy hk2 hj2)) (le_add_right (subTy hk2 hj2) hn)
      orw_ [← h1, ih, hstep, h2, h3]
  have s := Thm.allE hgen hm; onorm_c at s; exact s

private theorem mod7_bvar_ne4 {i : VExpr} (hi : Tm env Γ i) :
    Thm env Γ (¬ₒ (mod 7 (bvarE i) =ₒ lit 4)) := by
  ointro_c h
  have hm : Thm env ((mod 7 (bvarE i) =ₒ lit 4) :: Γ) (mod 7 (bvarE i.lift) =ₒ zero) := by
    unfold bvarE tagT; rw [lit_zero]; exact mod_tag (k := 7) (by decide) (weakNat hi) Obj.zeroTy (lit_lt (by decide : 0 < 7))
  orw_ [hm] at h; exact (lit_ne (i := 0) (j := 4) (by decide)).mp h

private theorem lit_mul_l (a : Nat) : ∀ b : Nat, Thm env Γ (mul (lit a) (lit b) =ₒ lit (a * b))
  | 0 => mul_zero (litTy a)
  | b + 1 => by
    rw [lit_eq_succ (j := b), Nat.mul_succ]
    orw_ [mul_succ (litTy a) (litTy b), lit_mul_l a b, add_lit (a * b) a]

private theorem le1T_lvlImax11 : Thm env Γ (le1T lvlImax11Code =ₒ zero) := by
  have heq : Thm env Γ (lvlImax11Code =ₒ tagT 4 3 (pair lvl1Code lvl1Code)) := by
    have hp : Thm env Γ (pair (lit 1) (lit 1) =ₒ numT (PR.pair 1 1)) := by
      orw_ [← numT_lit 1, ← Obj.numT_pair 1 1]
    have hc : encLevel (.imax (.succ .zero) (.succ .zero)) = 4 * PR.pair 1 1 + 3 := rfl
    unfold lvlImax11Code lvl1Code tagT; rw [hc]
    orw_ [hp, numT_lit (PR.pair 1 1), lit_mul_l 4 (PR.pair 1 1), add_lit (4 * PR.pair 1 1) 3, numT_lit (4 * PR.pair 1 1 + 3)]
  orw_ [heq]; exact le1T_imax_of_le1 lvl1CodeTy lvl1CodeTy le1T_lvl1 le1T_lvl1

private theorem HygieneT_trueIT : Thm env Γ (HygieneT trueIT =ₒ zero) :=
  Thm.conjE1 (by otype) (by otype)
    (bdefeq_hygiene_nat Obj.zeroTy trueITTy trueITTy trueSTTy (BDeriv_trueI_ty Obj.zeroTy) CtxHygieneT_zero)

private theorem krT_app_ne4 {f a st : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hne : Thm env Γ (¬ₒ (mod 7 f =ₒ lit 4))) :
    Thm env Γ (krT (appE f a) st =ₒ
      ifzT (flevelT f (stγ st)) trueIT
        (ifzT (sub (lit 2) (flevelT a (stγ st)))
          (applyLargeT (krT f st) (krLevelT a st) (krT a st))
          (appE (krT f st) (krT a st)))) := by
  unfold krT
  orw_ [krRzT_app_of_mod_ne4 hf ha hst hne]
  refine cases_zero_succ (by otype : Tm env Γ (flevelT f (stγ st))) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, fst_pair, fst_pair]
  · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ, ifzT_succ, fst_pair, fst_pair]; unfold krT krLevelT; orefl

end Helpers

/-! ### Part 1: `isLargeFamT`, `instL1T_liftT`, `bdefeq_flevel_le3_nat`, and `bdefeq_small_NoLargeSortT_nat` -/

/-- Every context type in `g` has `flevelT A γ ≤ 3`. -/
def CtxFLevelLe3T (g γ : VExpr) : VExpr :=
  ∀ₒ i, ∀ₒ A, lookT g.lift.lift i =ₒ S A →ₒ flevelT A γ.lift.lift ≤ₒ lit 3

/-- Every small (`isLargeT A γ = 0`) context type in `g` satisfies `NoLargeSortT A = 0`. -/
def CtxSmallNoLargeT (g γ : VExpr) : VExpr :=
  ∀ₒ i, ∀ₒ A, lookT g.lift.lift i =ₒ S A →ₒ isLargeT A γ.lift.lift =ₒ zero →ₒ NoLargeSortT A =ₒ zero

section Part1SimpTy
variable {m k : Nat} {g γ x : VExpr}

@[obj_simp] theorem CtxFLevelLe3T_liftN :
    (CtxFLevelLe3T g γ).liftN m k = CtxFLevelLe3T (g.liftN m k) (γ.liftN m k) := by
  simp only [CtxFLevelLe3T, all_liftN_nr, imp_liftN, EqN_liftN, lookT_liftN, S_liftN_nr,
    flevelT_liftN, lit_liftN, sub_liftN_eq, zero_liftN, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] theorem CtxFLevelLe3T_inst :
    (CtxFLevelLe3T g γ).inst x k = CtxFLevelLe3T (g.inst x k) (γ.inst x k) := by
  simp only [CtxFLevelLe3T, all_inst_nr, imp_inst, EqN_inst, lookT_inst, S_inst_nr,
    flevelT_inst, lit_inst, sub_inst_eq, zero_inst, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] theorem CtxSmallNoLargeT_liftN :
    (CtxSmallNoLargeT g γ).liftN m k = CtxSmallNoLargeT (g.liftN m k) (γ.liftN m k) := by
  simp only [CtxSmallNoLargeT, all_liftN_nr, imp_liftN, EqN_liftN, lookT_liftN, S_liftN_nr,
    isLargeT_liftN, NoLargeSortT_liftN, zero_liftN, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] theorem CtxSmallNoLargeT_inst :
    (CtxSmallNoLargeT g γ).inst x k = CtxSmallNoLargeT (g.inst x k) (γ.inst x k) := by
  simp only [CtxSmallNoLargeT, all_inst_nr, imp_inst, EqN_inst, lookT_inst, S_inst_nr,
    isLargeT_inst, NoLargeSortT_inst, zero_inst, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem CtxFLevelLe3TTy (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    env.HasType Γ (CtxFLevelLe3T g γ) (.sort .zero) := by unfold CtxFLevelLe3T; otype

theorem CtxSmallNoLargeTTy (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    env.HasType Γ (CtxSmallNoLargeT g γ) (.sort .zero) := by unfold CtxSmallNoLargeT; otype

end Ty
end Part1SimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine CtxFLevelLe3TTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine CtxSmallNoLargeTTy ?_ ?_) <;> otype))

section Part1Laws
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

theorem CtxFLevelLe3T_zero {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (CtxFLevelLe3T zero γ) := by
  unfold CtxFLevelLe3T; ointro_c; ointro_c; ointro_c hlk
  orw_ [lookT_zero (by otype)] at hlk
  exact Thm.exfalso ((succ_ne_zero (by otype)).mp (osymm hlk)) (by otype)

theorem CtxFLevelLe3T_cons {g γ D : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) (hD : Tm env Γ D)
    (hc : Thm env Γ (CtxFLevelLe3T g γ)) (hD3 : Thm env Γ (flevelT D γ ≤ₒ lit 3)) :
    Thm env Γ (CtxFLevelLe3T (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))) := by
  unfold CtxFLevelLe3T at hc ⊢
  ointro_c; ointro_c; ointro_c hlk
  olift_c hc; olift_c hD3
  refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
  · ointro_c hi0; olift_c hD3; olift_c hlk
    orw_ [hi0, lookT_cons_zero (by otype) (by otype)] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
    orw_ [hAeq, flevelT_lift1_zero (by otype) (by otype) (by otype)]; exact hD3
  · ointro_c; ointro_c hiS; olift_c hc; olift_c hlk
    orw_ [hiS, lookT_cons_succ (by otype) (by otype) (by otype)] at hlk
    refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
    · ointro_c hz; olift_c hlk; orw_ [hz, ifzT_zero] at hlk
      exact Thm.exfalso ((zero_ne_succ (by otype)).mp hlk) (by otype)
    · ointro_c; ointro_c hS; olift_c hc; olift_c hlk
      orw_ [hS, ifzT_succ, sub_one_succ] at hlk
      have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
      have s := Thm.allE (Thm.allE hc (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 1))
      onorm_c at s
      orw_ [hAeq, flevelT_lift1_zero (by otype) (by otype) (by otype)]; exact s.mp hS

theorem CtxSmallNoLargeT_zero {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (CtxSmallNoLargeT zero γ) := by
  unfold CtxSmallNoLargeT; ointro_c; ointro_c; ointro_c hlk; ointro_c _hlg; olift_c hlk
  orw_ [lookT_zero (by otype)] at hlk
  exact Thm.exfalso ((succ_ne_zero (by otype)).mp (osymm hlk)) (by otype)

theorem CtxSmallNoLargeT_cons {g γ D : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) (hD : Tm env Γ D)
    (hc : Thm env Γ (CtxSmallNoLargeT g γ))
    (hD_ok : Thm env Γ (isLargeT D γ =ₒ zero →ₒ NoLargeSortT D =ₒ zero)) :
    Thm env Γ (CtxSmallNoLargeT (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))) := by
  unfold CtxSmallNoLargeT at hc ⊢
  ointro_c; ointro_c; ointro_c hlk; ointro_c hlg
  olift_c hc; olift_c hD_ok; olift_c hlk
  refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
  · ointro_c hi0; olift_c hD_ok; olift_c hlk; olift_c hlg
    orw_ [hi0, lookT_cons_zero (by otype) (by otype)] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
    orw_ [hAeq, isLargeT_lift1_zero (by otype) (by otype) (by otype)] at hlg
    orw_ [hAeq, NoLargeSortT_liftT (litTy 1) (by otype) Obj.zeroTy]
    exact hD_ok.mp hlg
  · ointro_c; ointro_c hiS; olift_c hc; olift_c hlk; olift_c hlg
    orw_ [hiS, lookT_cons_succ (by otype) (by otype) (by otype)] at hlk
    refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
    · ointro_c hz; olift_c hlk; orw_ [hz, ifzT_zero] at hlk
      exact Thm.exfalso ((zero_ne_succ (by otype)).mp hlk) (by otype)
    · ointro_c; ointro_c hS; olift_c hc; olift_c hlk; olift_c hlg
      orw_ [hS, ifzT_succ, sub_one_succ] at hlk
      have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
      orw_ [hAeq, isLargeT_lift1_zero (by otype) (by otype) (by otype)] at hlg
      have s := Thm.allE (Thm.allE hc (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 1))
      onorm_c at s
      orw_ [hAeq, NoLargeSortT_liftT (litTy 1) (by otype) Obj.zeroTy]
      exact (s.mp hS).mp hlg

private theorem isLargeFamT_isLargeT_pos_c :
    Thm env [] (∀ₒ e, ∀ₒ γ, isLargeFamT e =ₒ zero →ₒ zero <ₒ isLargeT e γ) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ γ, isLargeFamT (.bvar 1) =ₒ zero →ₒ zero <ₒ isLargeT (.bvar 1) γ)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    orw_ [isLargeFamT_bvar_mul (by otype : Tm env Γc (.bvar 2))] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hs := isLargeFamT_sort (env := env) (Γ := Γc) (by otype : Tm env Γc (.bvar 2))
    unfold sortE tagT at hs; orw_ [hs] at h0
    have h2 := eq_of_eqzT_eq_zero (by otype) (litTy 2) h0
    have hl := isLargeT_sort (env := env) (Γ := Γc) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1))
    unfold sortE tagT at hl; orw_ [hl, h2, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]; exact zero_lt_succ Obj.zeroTy
  · onorm_c; ointro_c; ointro_c; ointro_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    orw_ [isLargeFamT_const_p (by otype : Tm env Γc (.bvar 2))] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c; ointro_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have ha := isLargeFamT_app (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 4))
    unfold appE tagT at ha; orw_ [ha] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c; ointro_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have ha := isLargeFamT_lam (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 4))
    unfold lamE tagT at ha; orw_ [ha] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ihD; ointro_c ihB; ointro_c; ointro_c h0
    olift_c ihB
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hpi := isLargeFamT_pi (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 4))
    unfold piE tagT at hpi; orw_ [hpi] at h0
    obtain ⟨hDns, hBlf⟩ := add_eq_zero_both' (by otype) (by otype) h0
    have hDsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γc (.bvar 1)) hDns
    have hBfl := isLargeFamT_flevel_three (by otype : Tm env Γc (.bvar 4))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 5) (.bvar 1)) (lit 1)) (.bvar 1)))) hBlf
    have sB := Thm.allE ihB (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 5) (.bvar 1)) (lit 1)) (.bvar 1))))
    onorm_c at sB
    have hp := isLargeT_pi (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 1))
    unfold piE tagT at hp; orw_ [hp, hBfl, lit_sub 3 1]
    rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ, hDsm, ifzT_zero]
    exact sB.mp hBlf
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ih; ointro_c; ointro_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have hp := isLargeFamT_proj (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3))
    unfold projE tagT at hp; orw_ [hp] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)

theorem isLargeFamT_isLargeT_pos {e γ : VExpr} (he : Tm env Γ e) (hγ : Tm env Γ γ)
    (h0 : Thm env Γ (isLargeFamT e =ₒ zero)) : Thm env Γ (zero <ₒ isLargeT e γ) := by
  have s := Thm.allE (Thm.allE (isLargeFamT_isLargeT_pos_c (env := env)).weak0 he) hγ
  onorm_c at s; exact s.mp h0

theorem instL1T_krT_isLargeFamT_sort {u st v : VExpr}
    (hu : Tm env Γ u) (hst : Tm env Γ st) (hv : Tm env Γ v)
    (hlf : Thm env Γ (isLargeFamT (sortE u) =ₒ zero)) :
    Thm env Γ (instL1T (krT (sortE u) st) v =ₒ sortE v) := by
  orw_ [isLargeFamT_sort hu] at hlf
  have h2 := eq_of_eqzT_eq_zero (by otype) (litTy 2) hlf
  have hk := krT_sort hu hst
  orw_ [hk, h2, lit_sub 2 1]
  rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
  have hi := instL1T_sort param0CodeTy hv
  orw_ [hi, instL1LvlT_param0 hv]

theorem instL1T_krT_isLargeFamT_pi {D B st v : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hst : Tm env Γ st) (hv : Tm env Γ v)
    (hlf : Thm env Γ (isLargeFamT (piE D B) =ₒ zero))
    (hDh : Thm env Γ (HygieneT (domT D st) =ₒ zero)) :
    Thm env Γ (instL1T (krT (piE D B) st) v =ₒ
      piE (domT D st) (instL1T (krT B (extSt D st)) v)) := by
  orw_ [isLargeFamT_pi hD hB] at hlf
  have hBlf := (add_eq_zero_both' (by otype) (by otype) hlf).2
  have hBfl := isLargeFamT_flevel_three hB (by otype : Tm env Γ (stγ (extSt D st))) hBlf
  have hγe : Thm env Γ (stγ (extSt D st) =ₒ S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st))) := by
    unfold extSt; orw_ [stγ_pack]
  have hp := krT_pi hD hB hst
  orw_ [← hγe, hBfl] at hp
  have hne : Thm env Γ (zero <ₒ eqzT (lit 3) (lit 1)) := eqzT_pos_of_ne (litTy 3) (litTy 1) (lit_ne (by decide))
  rw [show lit 3 = S (lit 2) from rfl] at hp; orw_ [ifzT_succ] at hp
  rw [show S (lit 2) = lit 3 from rfl] at hp; orw_ [ifzT_of_pos (hpos := hne)] at hp
  unfold domT at hDh ⊢
  orw_ [hp, instL1T_pi (by otype) (by otype) hv, instL1T_self_of_HygieneT (by otype) hv hDh]

/-! #### `bdefeq_flevel_le3_nat` and `bdefeq_small_NoLargeSortT_nat` -/

private def flLe3P (g _e1 _e2 T : VExpr) : VExpr :=
  CtxSortsOKT g →ₒ ∀ₒ γ, FLevelOKT g.lift γ →ₒ CtxFLevelLe3T g.lift γ →ₒ flevelT T.lift γ ≤ₒ lit 3

@[obj_simp] private theorem flLe3P_liftN (g e1 e2 T : VExpr) (m k : Nat) :
    (flLe3P g e1 e2 T).liftN m k = flLe3P (g.liftN m k) (e1.liftN m k) (e2.liftN m k) (T.liftN m k) := by
  simp only [flLe3P, obj_simp, VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] private theorem flLe3P_inst (g e1 e2 T x : VExpr) (k : Nat) :
    (flLe3P g e1 e2 T).inst x k = flLe3P (g.inst x k) (e1.inst x k) (e2.inst x k) (T.inst x k) := by
  simp only [flLe3P, obj_simp, VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ, ite_true]

private theorem flevelT_rec_parts_eq {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hle1 : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (flevelT (recTyT u) γ =ₒ levT u) ∧
    Thm env Γ (flevelT (iotaZeroTyT u) γ =ₒ levT u) ∧
    Thm env Γ (flevelT (iotaSuccTyT u) γ =ₒ levT u) := by
  have hnat : Thm env Γ (flevelT (numT (encExpr nat)) γ =ₒ lit 2) := by
    have h := flevelT_of_expr nat [] (by simp [nat, VExpr.ClosedN]) (by simp [nat, ConstLevelsWF]) hγ
    simpa [consLits, Friedman.flevel, nat] using h
  have hsf := flevelT_sort_eq_succ hu (by otype : Tm env Γ (S (pair (lit 1) γ))) hle1
  unfold sortE at hsf
  have hm : Thm env Γ (flevelT (motiveTyT u) γ =ₒ S (levT u)) := by
    unfold motiveTyT; orw_ [flevelT_forallE, hnat, lit_sub 2 1, hsf]
  have hf_rec : Thm env Γ (flevelT (recTyT u) γ =ₒ levT u) := by
    unfold recTyT
    orw_ [flevelT_forallE, hm, sub_one_succ (by otype), flevelT_forallE, flevelT_forallE, flevelT_forallE,
      numT_enc_app (.bvar 3) (.bvar 0), flevelT_app, numT_enc_bvar 3, add_zero (by otype), numT_lit 3, flevelT_bvar0]
    rw [show lit 3 = S (S (S zero)) from rfl]
    orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons]
  have hf_iz : Thm env Γ (flevelT (iotaZeroTyT u) γ =ₒ levT u) := by
    unfold iotaZeroTyT
    orw_ [flevelT_forallE, hm, sub_one_succ (by otype), flevelT_forallE, flevelT_forallE,
      numT_enc_app (.bvar 2) Incomplete.zero, flevelT_app, numT_enc_bvar 2, add_zero (by otype), numT_lit 2, flevelT_bvar0]
    rw [show lit 2 = S (S zero) from rfl]
    orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons]
  have hf_is : Thm env Γ (flevelT (iotaSuccTyT u) γ =ₒ levT u) := by
    unfold iotaSuccTyT
    orw_ [flevelT_forallE, hm, sub_one_succ (by otype), flevelT_forallE, flevelT_forallE, flevelT_forallE,
      numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0)), flevelT_app, numT_enc_bvar 3, add_zero (by otype), numT_lit 3, flevelT_bvar0]
    rw [show lit 3 = S (S (S zero)) from rfl]
    orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons]
  exact ⟨hf_rec, hf_iz, hf_is⟩

private theorem flevelT_rec_parts_le2 {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hle1 : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (flevelT (recTyT u) γ ≤ₒ lit 3) ∧
    Thm env Γ (flevelT (iotaZeroTyT u) γ ≤ₒ lit 3) ∧
    Thm env Γ (flevelT (iotaSuccTyT u) γ ≤ₒ lit 3) := by
  obtain ⟨hf_rec, hf_iz, hf_is⟩ := flevelT_rec_parts_eq hu hγ hle1
  have hle3 : Thm env Γ (levT u ≤ₒ lit 3) :=
    Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two hu hle1)
      (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact lit_le (by decide : 1 ≤ 3))
      (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact lit_le (by decide : 2 ≤ 3))
  exact ⟨by orw_ [hf_rec]; exact hle3, by orw_ [hf_iz]; exact hle3, by orw_ [hf_is]; exact hle3⟩

/-- Every `BDeriv natT` judgment under `CtxSortsOKT`, `FLevelOKT`, and `CtxFLevelLe3T`
    satisfies `flevelT T γ ≤ 3`. -/
theorem bdefeq_flevel_le3_nat {g e1 e2 T γ : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hT : Tm env Γ T) (hγ : Tm env Γ γ)
    (hd : Thm env Γ (BDeriv natT g e1 e2 T))
    (hcs : Thm env Γ (CtxSortsOKT g)) (hfl : Thm env Γ (FLevelOKT g γ))
    (hc3 : Thm env Γ (CtxFLevelLe3T g γ)) :
    Thm env Γ (flevelT T γ ≤ₒ lit 3) := by
  have hPty : ∀ {Δ g e1 e2 T}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ T →
      env.HasType Δ (flLe3P g e1 e2 T) (.sort .zero) := fun _ _ _ _ => by unfold flLe3P; otype
  have hP := BDeriv.ind flLe3P hPty flLe3P_liftN flLe3P_inst
    -- 0: bvar
    (fun {Δ g i A} hg hi hA hlk => by
      unfold flLe3P; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c hc3
      olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk
      have s := Thm.allE (Thm.allE hc3 (by otype : Tm env _ i.lift.lift.lift.lift)) (by otype : Tm env _ A.lift.lift.lift.lift)
      onorm_c at s; exact s.mp hlk)
    -- 1: symm
    (fun _ _ _ _ _ ih => ih)
    -- 2: trans
    (fun _ _ _ _ _ _ _ ih1 _ => ih1)
    -- 3: sortDF
    (fun {Δ _ l1 _} _ hl1 _ h1 _ => by
      unfold flLe3P; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc3
      olift_c h1; olift_c h1; olift_c h1; olift_c h1
      ohave hlv : (levT (tagT 4 1 l1.lift.lift.lift.lift) =ₒ lit 2) := by
        orw_ [levT_succ (by otype), h1, ifzT_eq_succ (litTy 1) Obj.zeroTy Obj.zeroTy (STy (litTy 1)) (Thm.refl (litTy 1))]
        exact Thm.refl (litTy 2)
      orw_ [flevelT_sort (by otype) (by otype), hlv, lit_sub 2 1, add_lit 1 2]; exact le_refl (litTy 3))
    -- 4: constDF
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_constDF_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k l1 _ hl1 _ hle1 _ _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [flLe3P_liftN]; unfold flLe3P; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc3
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
          orw_ [hA']; exact (flevelT_rec_parts_le2 (by otype) (by otype) hle1).1)
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [flLe3P_liftN]; unfold flLe3P; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c hc3
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; orw_ [hA']
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hc3
          have h := flevelT_of_expr (.forallE nat nat) [] (by simp [nat, VExpr.ClosedN]) (by simp [nat, ConstLevelsWF]) (by otype : Tm env Γc (.bvar 2))
          have h' : Thm env Γc (flevelT (numT (encExpr (.forallE nat nat))) (.bvar 2) =ₒ lit 2) := by simpa [consLits, Friedman.flevel, nat] using h
          orw_ [h']; exact lit_le (by decide : 2 ≤ 3))
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [flLe3P_liftN]; unfold flLe3P; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c hc3
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; orw_ [hA']
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hc3
          have h := flevelT_of_expr nat [] (by simp [nat, VExpr.ClosedN]) (by simp [nat, ConstLevelsWF]) (by otype : Tm env Γc (.bvar 2))
          have h' : Thm env Γc (flevelT (numT (encExpr nat)) (.bvar 2) =ₒ lit 2) := by simpa [consLits, Friedman.flevel, nat] using h
          orw_ [h']; exact lit_le (by decide : 2 ≤ 3))
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [flLe3P_liftN]; unfold flLe3P; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc3
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; orw_ [hA']
          have h1 : encLevel (.succ .zero) = 1 := rfl
          ohave h1t : (tagT 4 1 zero =ₒ lit 1) := by unfold tagT; orw_ [mul_zero, zero_add]
          ohave hlv : (levT (numT (encLevel (.succ .zero))) =ₒ lit 2) := by
            rw [h1]; orw_ [numT_lit 1, ← h1t, levT_succ Obj.zeroTy, levT_zero]
            rw [lit_eq_succ (j := 0)]; exact ifzT_succ Obj.zeroTy Obj.zeroTy (litTy 2)
          orw_ [numT_enc_sort (.succ .zero), flevelT_sort (by otype) (by otype), hlv, lit_sub 2 1, add_lit 1 2]
          exact le_refl (litTy 3)))
    -- 5: appDF
    (fun {Δ g D B f1 f2 a1 a2} _ _ _ _ _ _ _ _ hda ihf _iha => by
      unfold flLe3P at ihf ⊢; ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hc3
      olift_c ihf; olift_c hcs; olift_c hfl; olift_c hda
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hc3
      have ha_ty := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 2)) hda hcs hfl).2
      ohave ha_sub : (flevelT a1.lift.lift.lift.lift (.bvar 2) =ₒ sub (flevelT D.lift.lift.lift.lift (.bvar 2)) (lit 1)) := by
        orw_ [← ha_ty, sub_one_succ (by otype)]
      have sf := Thm.allE (ihf.mp hcs) (by otype : Tm env Γc (.bvar 2)); onorm_c at sf
      have hpi := (sf.mp hfl).mp hc3
      orw_ [flevelT_forallE] at hpi
      orw_ [flevelT_inst_zero (by otype) (by otype) (by otype), ha_sub]; exact hpi)
    -- 6: lamDF
    (fun {Δ g u D1 D2 b1 b2 B} _ _ _ _ _ _ _ hdD _ _ ihb => by
      unfold flLe3P at ihb ⊢; ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hc3
      olift_c ihb; olift_c hcs; olift_c hfl; olift_c hdD
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hc3
      have hDs := Thm.conjE1 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdD hcs)
      have hDfl := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 2)) hdD hcs hfl).2
      have hus := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdD hcs))
      orw_ [sortsOKT_sort (by otype)] at hus
      orw_ [flevelT_sort_eq_succ (by otype) (by otype) hus] at hDfl
      have hDeq := (succ_inj (by otype) (by otype)).mp hDfl
      have hDge1 : Thm env Γc (lit 1 ≤ₒ flevelT D1.lift.lift.lift.lift (.bvar 2)) := by
        orw_ [hDeq]; exact levT_ge1_of_le1 (by otype) hus
      have hDle3 : Thm env Γc (flevelT D1.lift.lift.lift.lift (.bvar 2) ≤ₒ lit 3) := by
        orw_ [hDeq]
        exact Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hus)
          (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact lit_le (by decide : 1 ≤ 3))
          (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact lit_le (by decide : 2 ≤ 3))
      have sb := Thm.allE (ihb.mp (CtxSortsOKT_cons (by otype) (by otype) hcs hDs))
        (by otype : Tm env Γc (S (pair (sub (flevelT D1.lift.lift.lift.lift (.bvar 2)) (lit 1)) (.bvar 2))))
      onorm_c at sb
      orw_ [flevelT_forallE]
      exact (sb.mp (FLevelOKT_cons (by otype) (by otype) (by otype) hfl hDge1)).mp
        (CtxFLevelLe3T_cons (by otype) (by otype) (by otype) hc3 hDle3))
    -- 7: forallEDF
    (fun {Δ _ u v _ _ _ _} _ hu hv _ _ _ _ hlu hlv _ _ _ _ => by
      unfold flLe3P; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc3
      olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu
      olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv
      have him := le1T_imax_of_le1 (by otype : Tm env _ u.lift.lift.lift.lift) (by otype : Tm env _ v.lift.lift.lift.lift) hlu hlv
      exact Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) him)
        (fun h1 => by onorm_c at h1 ⊢; orw_ [flevelT_sort (by otype) (by otype), h1, lit_sub 1 1, zero_add (litTy 2)]; exact lit_le (by decide : 2 ≤ 3))
        (fun h2 => by onorm_c at h2 ⊢; orw_ [flevelT_sort (by otype) (by otype), h2, lit_sub 2 1, add_lit 1 2]; exact le_refl (litTy 3)))
    -- 8: defeqDF
    (fun {Δ g u A1 A2 _ _} _ _ _ _ _ _ hdA _ _ _ => by
      unfold flLe3P; ointro_c hcs; ointro_c; ointro_c hfl; ointro_c _hc3
      olift_c hcs; olift_c hfl; olift_c hdA
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _hc3
      have hus := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdA hcs))
      orw_ [sortsOKT_sort (by otype)] at hus
      have hf := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 2)) hdA hcs hfl
      have hA2fl : Thm env Γc (S (flevelT A2.lift.lift.lift.lift (.bvar 2)) =ₒ S (levT u.lift.lift.lift.lift)) := by
        orw_ [← hf.1, hf.2, flevelT_sort_eq_succ (by otype) (by otype) hus]
      orw_ [(succ_inj (by otype) (by otype)).mp hA2fl]
      exact Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hus)
        (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact lit_le (by decide : 1 ≤ 3))
        (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact lit_le (by decide : 2 ≤ 3)))
    -- 9: beta
    (fun {Δ g D b B a} _ _ _ _ _ _ hda ihb iha => by
      unfold flLe3P at ihb iha ⊢; ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hc3
      olift_c ihb; olift_c iha; olift_c hcs; olift_c hfl; olift_c hda
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hc3
      have ha_ty := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 2)) hda hcs hfl).2
      have hDs := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hda hcs))
      ohave hDge1 : (lit 1 ≤ₒ flevelT D.lift.lift.lift.lift (.bvar 2)) := by
        orw_ [← ha_ty]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
      ohave ha_sub : (flevelT a.lift.lift.lift.lift (.bvar 2) =ₒ sub (flevelT D.lift.lift.lift.lift (.bvar 2)) (lit 1)) := by
        orw_ [← ha_ty, sub_one_succ (by otype)]
      have sa := Thm.allE (iha.mp hcs) (by otype : Tm env Γc (.bvar 2)); onorm_c at sa
      have hDle3 := (sa.mp hfl).mp hc3
      have sb := Thm.allE (ihb.mp (CtxSortsOKT_cons (by otype) (by otype) hcs hDs))
        (by otype : Tm env Γc (S (pair (sub (flevelT D.lift.lift.lift.lift (.bvar 2)) (lit 1)) (.bvar 2))))
      onorm_c at sb
      orw_ [flevelT_inst_zero (by otype) (by otype) (by otype), ha_sub]
      exact (sb.mp (FLevelOKT_cons (by otype) (by otype) (by otype) hfl hDge1)).mp
        (CtxFLevelLe3T_cons (by otype) (by otype) (by otype) hc3 hDle3))
    -- 10: eta
    (fun _ _ _ _ _ ihe => ihe)
    -- 11: proofIrrel
    (fun _ _ _ _ _ _ _ _ ih1 _ => ih1)
    -- 12: extra
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_extra_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k u _ hle1 _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [flLe3P_liftN]; unfold flLe3P; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc3
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
          orw_ [hA']; exact (flevelT_rec_parts_le2 (by otype) (by otype) hle1).2.2)
        (fun Δ' k u _ hle1 _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [flLe3P_liftN]; unfold flLe3P; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc3
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
          orw_ [hA']; exact (flevelT_rec_parts_le2 (by otype) (by otype) hle1).2.1))
    hg he1 he2 hT hd
  have s := Thm.allE (hP.mp hcs) hγ; onorm_c at s
  exact (s.mp hfl).mp hc3

private def smallNoLargeP (g _e1 _e2 T : VExpr) : VExpr :=
  CtxSortsOKT g →ₒ ∀ₒ γ, FLevelOKT g.lift γ →ₒ
    CtxFLevelLe3T g.lift γ →ₒ CtxFLevel3IsLargeFamT g.lift γ →ₒ
    CtxCase4HeadT g.lift γ →ₒ CtxSmallNoLargeT g.lift γ →ₒ
    isLargeT T.lift γ =ₒ zero →ₒ NoLargeSortT T.lift =ₒ zero

@[obj_simp] private theorem smallNoLargeP_liftN (g e1 e2 T : VExpr) (m k : Nat) :
    (smallNoLargeP g e1 e2 T).liftN m k =
      smallNoLargeP (g.liftN m k) (e1.liftN m k) (e2.liftN m k) (T.liftN m k) := by
  simp only [smallNoLargeP, imp_liftN, all_liftN_nr, CtxSortsOKT_liftN, FLevelOKT_liftN,
    CtxFLevelLe3T_liftN, CtxFLevel3IsLargeFamT_liftN, CtxCase4HeadT_liftN, CtxSmallNoLargeT_liftN,
    EqN_liftN, isLargeT_liftN, NoLargeSortT_liftN, zero_liftN,
    VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] private theorem smallNoLargeP_inst (g e1 e2 T x : VExpr) (k : Nat) :
    (smallNoLargeP g e1 e2 T).inst x k =
      smallNoLargeP (g.inst x k) (e1.inst x k) (e2.inst x k) (T.inst x k) := by
  simp only [smallNoLargeP, imp_inst, all_inst_nr, CtxSortsOKT_inst, FLevelOKT_inst,
    CtxFLevelLe3T_inst, CtxFLevel3IsLargeFamT_inst, CtxCase4HeadT_inst, CtxSmallNoLargeT_inst,
    EqN_inst, isLargeT_inst, NoLargeSortT_inst, zero_inst,
    VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ, ite_true]

private theorem NoLargeSortT_rec_parts_u1 {u : VExpr} (hu : Tm env Γ u)
    (hu1 : Thm env Γ (levT u =ₒ lit 1)) :
    Thm env Γ (NoLargeSortT (recTyT u) =ₒ zero) ∧
    Thm env Γ (NoLargeSortT (iotaZeroTyT u) =ₒ zero) ∧
    Thm env Γ (NoLargeSortT (iotaSuccTyT u) =ₒ zero) := by
  have hnat0 : Thm env Γ (NoLargeSortT (numT (encExpr nat)) =ₒ zero) := by
    unfold nat; orw_ [numT_enc_const ``Nat []]; exact NoLargeSortT_const (by otype) (by otype)
  have hzt0 : Thm env Γ (NoLargeSortT (numT (encExpr zeroTy)) =ₒ zero) := by
    unfold zeroTy; orw_ [numT_enc_app (.bvar 0) Incomplete.zero]; exact NoLargeSortT_app (by otype) (by otype)
  have hst0 : Thm env Γ (NoLargeSortT (numT (encExpr succTy)) =ₒ zero) := by
    unfold succTy
    have h1 := NoLargeSortT_pi (by otype : Tm env Γ (numT (encExpr nat))) (by otype : Tm env Γ (numT (encExpr (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))))))
    have h2 := NoLargeSortT_pi (by otype : Tm env Γ (numT (encExpr (.app (.bvar 2) (.bvar 0))))) (by otype : Tm env Γ (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))))
    ohave ha1 : (NoLargeSortT (numT (encExpr (.app (.bvar 2) (.bvar 0)))) =ₒ zero) := by
      orw_ [numT_enc_app (.bvar 2) (.bvar 0)]; exact NoLargeSortT_app (by otype) (by otype)
    ohave ha2 : (NoLargeSortT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))) =ₒ zero) := by
      orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1))]; exact NoLargeSortT_app (by otype) (by otype)
    unfold piE tagT at h1 h2
    orw_ [numT_enc_forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))),
      h1, hnat0, zero_add, numT_enc_forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))),
      h2, ha1, zero_add, ha2]
  have hm0 : Thm env Γ (NoLargeSortT (motiveTyT u) =ₒ zero) := by
    unfold motiveTyT
    have hp := NoLargeSortT_pi (by otype : Tm env Γ (numT (encExpr nat))) (sortETy hu)
    have hs := NoLargeSortT_sort hu
    unfold piE sortE at hp hs
    orw_ [hp, hnat0, zero_add, hs, hu1, eqzT_eq_zero_of_eq (litTy 1) (litTy 1) (Thm.refl (litTy 1))]
  have hrec : Thm env Γ (NoLargeSortT (recTyT u) =ₒ zero) := by
    ohave hb0 : (NoLargeSortT (numT (encExpr (.app (.bvar 3) (.bvar 0)))) =ₒ zero) := by
      orw_ [numT_enc_app (.bvar 3) (.bvar 0)]; exact NoLargeSortT_app (by otype) (by otype)
    unfold recTyT
    have hp1 := NoLargeSortT_pi (by otype : Tm env Γ (motiveTyT u)) (by otype : Tm env Γ (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))))))
    have hp2 := NoLargeSortT_pi (by otype : Tm env Γ (numT (encExpr zeroTy))) (by otype : Tm env Γ (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))))
    have hp3 := NoLargeSortT_pi (by otype : Tm env Γ (numT (encExpr succTy))) (by otype : Tm env Γ (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))
    have hp4 := NoLargeSortT_pi (by otype : Tm env Γ (numT (encExpr nat))) (by otype : Tm env Γ (numT (encExpr (.app (.bvar 3) (.bvar 0)))))
    unfold piE at hp1 hp2 hp3 hp4
    orw_ [hp1, hm0, zero_add, hp2, hzt0, zero_add, hp3, hst0, zero_add, hp4, hnat0, zero_add, hb0]
  have hiz : Thm env Γ (NoLargeSortT (iotaZeroTyT u) =ₒ zero) := by
    ohave hb0 : (NoLargeSortT (numT (encExpr (.app (.bvar 2) Incomplete.zero))) =ₒ zero) := by
      orw_ [numT_enc_app (.bvar 2) Incomplete.zero]; exact NoLargeSortT_app (by otype) (by otype)
    unfold iotaZeroTyT
    have hp1 := NoLargeSortT_pi (by otype : Tm env Γ (motiveTyT u)) (by otype : Tm env Γ (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))))))
    have hp2 := NoLargeSortT_pi (by otype : Tm env Γ (numT (encExpr zeroTy))) (by otype : Tm env Γ (tagT 7 5 (pair (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))))
    have hp3 := NoLargeSortT_pi (by otype : Tm env Γ (numT (encExpr succTy))) (by otype : Tm env Γ (numT (encExpr (.app (.bvar 2) Incomplete.zero))))
    unfold piE at hp1 hp2 hp3
    orw_ [hp1, hm0, zero_add, hp2, hzt0, zero_add, hp3, hst0, zero_add, hb0]
  have his : Thm env Γ (NoLargeSortT (iotaSuccTyT u) =ₒ zero) := by
    ohave hb0 : (NoLargeSortT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) =ₒ zero) := by
      orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0))]; exact NoLargeSortT_app (by otype) (by otype)
    unfold iotaSuccTyT
    have hp1 := NoLargeSortT_pi (by otype : Tm env Γ (motiveTyT u)) (by otype : Tm env Γ (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))))))))
    have hp2 := NoLargeSortT_pi (by otype : Tm env Γ (numT (encExpr zeroTy))) (by otype : Tm env Γ (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))))))
    have hp3 := NoLargeSortT_pi (by otype : Tm env Γ (numT (encExpr succTy))) (by otype : Tm env Γ (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))))
    have hp4 := NoLargeSortT_pi (by otype : Tm env Γ (numT (encExpr nat))) (by otype : Tm env Γ (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))
    unfold piE at hp1 hp2 hp3 hp4
    orw_ [hp1, hm0, zero_add, hp2, hzt0, zero_add, hp3, hst0, zero_add, hp4, hnat0, zero_add, hb0]
  exact ⟨hrec, hiz, his⟩

private theorem isLargeT_rec_parts_u2 {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (zero <ₒ isLargeT (recTyT u) γ) ∧
    Thm env Γ (zero <ₒ isLargeT (iotaZeroTyT u) γ) ∧
    Thm env Γ (zero <ₒ isLargeT (iotaSuccTyT u) γ) := by
  have hm_lg : Thm env Γ (zero <ₒ isLargeT (motiveTyT u) γ) := by
    have hlf : Thm env Γ (isLargeFamT (motiveTyT u) =ₒ zero) := by
      have hnat0 : Thm env Γ (NoLargeSortT (numT (encExpr nat)) =ₒ zero) := by
        unfold nat; orw_ [numT_enc_const ``Nat []]; exact NoLargeSortT_const (by otype) (by otype)
      have hp := isLargeFamT_pi (by otype : Tm env Γ (numT (encExpr nat))) (sortETy hu)
      have hs := isLargeFamT_sort hu
      unfold motiveTyT; unfold piE sortE at hp hs
      orw_ [hp, hnat0, zero_add, hs, hu2, eqzT_eq_zero_of_eq (litTy 2) (litTy 2) (Thm.refl (litTy 2))]
    exact isLargeFamT_isLargeT_pos (by otype) hγ hlf
  have hle1 : Thm env Γ (le1T u =ₒ zero) :=
    (Thm.iffE2 (by otype) (by otype) (le1T_iff_levT hu)).mp (Thm.disjI2 (by otype) (by otype) hu2)
  obtain ⟨hf_rec, hf_iz, hf_is⟩ := flevelT_rec_parts_eq hu hγ hle1
  have hrec_fl : Thm env Γ (flevelT (recTyT u) γ =ₒ lit 2) := otrans hf_rec hu2
  have hiz_fl : Thm env Γ (flevelT (iotaZeroTyT u) γ =ₒ lit 2) := otrans hf_iz hu2
  have his_fl : Thm env Γ (flevelT (iotaSuccTyT u) γ =ₒ lit 2) := otrans hf_is hu2
  have mk : ∀ {B : VExpr} (hB : Tm env Γ B),
      Thm env Γ (flevelT (tagT 7 5 (pair (motiveTyT u) B)) γ =ₒ lit 2) →
      Thm env Γ (zero <ₒ isLargeT (tagT 7 5 (pair (motiveTyT u) B)) γ) := by
    intro B hB hfl
    orw_ [flevelT_forallE] at hfl
    have hp := isLargeT_pi (by otype : Tm env Γ (motiveTyT u)) hB hγ
    unfold piE at hp; orw_ [hp, hfl, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_of_pos (hpos := hm_lg)]
    exact zero_lt_succ Obj.zeroTy
  exact ⟨mk (by otype) hrec_fl, mk (by otype) hiz_fl, mk (by otype) his_fl⟩

/-- Every `BDeriv natT` judgment whose type satisfies `isLargeT T γ = 0` satisfies `NoLargeSortT T = 0`. -/
theorem bdefeq_small_NoLargeSortT_nat {g e1 e2 T γ : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hT : Tm env Γ T) (hγ : Tm env Γ γ)
    (hd : Thm env Γ (BDeriv natT g e1 e2 T))
    (hcs : Thm env Γ (CtxSortsOKT g)) (hfl : Thm env Γ (FLevelOKT g γ))
    (hle3 : Thm env Γ (CtxFLevelLe3T g γ)) (hc3 : Thm env Γ (CtxFLevel3IsLargeFamT g γ))
    (hc4 : Thm env Γ (CtxCase4HeadT g γ)) (hsn : Thm env Γ (CtxSmallNoLargeT g γ))
    (hsm : Thm env Γ (isLargeT T γ =ₒ zero)) :
    Thm env Γ (NoLargeSortT T =ₒ zero) := by
  have hPty : ∀ {Δ g e1 e2 T}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ T →
      env.HasType Δ (smallNoLargeP g e1 e2 T) (.sort .zero) := fun _ _ _ _ => by unfold smallNoLargeP; otype
  have hP := BDeriv.ind smallNoLargeP hPty smallNoLargeP_liftN smallNoLargeP_inst
    -- 0: bvar
    (fun {Δ g i A} hg hi hA hlk => by
      unfold smallNoLargeP
      ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c hsn; ointro_c hsm
      olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hsn
      have s := Thm.allE (Thm.allE hsn (by otype : Tm env _ i.lift.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env _ A.lift.lift.lift.lift.lift.lift.lift.lift)
      onorm_c at s; exact (s.mp hlk).mp hsm)
    -- 1: symm
    (fun _ _ _ _ _ ih => ih)
    -- 2: trans
    (fun _ _ _ _ _ _ _ ih1 _ => ih1)
    -- 3: sortDF
    (fun {Δ _ l1 _} _ hl1 _ h1 _ => by
      unfold smallNoLargeP
      ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn; ointro_c hsm
      olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1
      ohave hlv : (levT (tagT 4 1 l1.lift.lift.lift.lift.lift.lift.lift.lift) =ₒ lit 2) := by
        orw_ [levT_succ (by otype), h1, ifzT_eq_succ (litTy 1) Obj.zeroTy Obj.zeroTy (STy (litTy 1)) (Thm.refl (litTy 1))]
        exact Thm.refl (litTy 2)
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hsm
      have hs := isLargeT_sort (by otype : Tm env Γc (tagT 4 1 l1.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γc (.bvar 6))
      unfold sortE at hs; orw_ [hs, hlv, lit_sub 2 1] at hsm
      rw [show lit 1 = S zero from rfl] at hsm; orw_ [ifzT_succ] at hsm
      exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hsm) (by otype))
    -- 4: constDF
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_constDF_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k l1 _ hl1 _ hle1 _ _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [smallNoLargeP_liftN]; unfold smallNoLargeP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn; ointro_c hsm
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
          orw_ [hA'] at hsm; orw_ [hA']
          refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle1)
            (fun hu1 => by onorm_c at hu1 ⊢; exact (NoLargeSortT_rec_parts_u1 (by otype) hu1).1)
            (fun hu2 => by
              olift_c hsm; onorm_c at hu2 ⊢
              have hpos := (isLargeT_rec_parts_u2 (by otype) (by otype : Tm env _ (.bvar 7)) hu2).1
              orw_ [hsm] at hpos; exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype)))
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [smallNoLargeP_liftN]; unfold smallNoLargeP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn; ointro_c _hsm
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; orw_ [hA']
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _hsm
          have hnat0 : Thm env Γc (NoLargeSortT (numT (encExpr nat)) =ₒ zero) := by
            unfold nat; orw_ [numT_enc_const ``Nat []]; exact NoLargeSortT_const (by otype) (by otype)
          have hp := NoLargeSortT_pi (by otype : Tm env Γc (numT (encExpr nat))) (by otype : Tm env Γc (numT (encExpr nat)))
          unfold piE tagT at hp; orw_ [numT_enc_forallE nat nat, hp, hnat0, zero_add Obj.zeroTy])
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [smallNoLargeP_liftN]; unfold smallNoLargeP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn; ointro_c _hsm
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; orw_ [hA']
          unfold nat; orw_ [numT_enc_const ``Nat []]; exact NoLargeSortT_const (by otype) (by otype))
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [smallNoLargeP_liftN]; unfold smallNoLargeP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn; ointro_c hsm
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; orw_ [hA'] at hsm
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hsm
          have h1 : encLevel (.succ .zero) = 1 := rfl
          ohave h1t : (tagT 4 1 zero =ₒ lit 1) := by unfold tagT; orw_ [mul_zero, zero_add]
          ohave hlv : (levT (numT (encLevel (.succ .zero))) =ₒ lit 2) := by
            rw [h1]; orw_ [numT_lit 1, ← h1t, levT_succ Obj.zeroTy, levT_zero]
            rw [lit_eq_succ (j := 0)]; exact ifzT_succ Obj.zeroTy Obj.zeroTy (litTy 2)
          have hs := isLargeT_sort (by otype : Tm env Γc (numT (encLevel (.succ .zero)))) (by otype : Tm env Γc (.bvar 6))
          unfold sortE tagT at hs; orw_ [numT_enc_sort (.succ .zero), hs, hlv, lit_sub 2 1] at hsm
          rw [show lit 1 = S zero from rfl] at hsm; orw_ [ifzT_succ] at hsm
          exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hsm) (by otype)))
    -- 5: appDF
    (fun {Δ g D B f1 f2 a1 a2} _ _ _ _ _ _ _ hdf hda ihf _iha => by
      unfold smallNoLargeP at ihf ⊢
      ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hle3; ointro_c hc3; ointro_c hc4; ointro_c hsn; ointro_c hsm
      olift_c ihf; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn; olift_c hdf; olift_c hda
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hsm
      have ha_ns := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hda)
      have ha_sm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γc (.bvar 6)) ha_ns
      have ha_ty := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 6)) hda hcs hfl).2
      ohave ha_sub : (flevelT a1.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6) =ₒ sub (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6)) (lit 1)) := by
        orw_ [← ha_ty, sub_one_succ (by otype)]
      have hsm_B : Thm env Γc (isLargeT B.lift.lift.lift.lift.lift.lift.lift.lift (S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6)) (lit 1)) (.bvar 6))) =ₒ zero) := by
        orw_ [isLargeT_inst_zero_small (by otype) (by otype) (by otype) ha_sm, ha_sub] at hsm; exact hsm
      have hpi_le3 := bdefeq_flevel_le3_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 6)) hdf hcs hfl hle3
      have hpi_ge1 : Thm env Γc (lit 1 ≤ₒ flevelT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 6)) := by
        have h := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 6)) hdf hcs hfl).2
        orw_ [← h]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
      have hBns : Thm env Γc (NoLargeSortT B.lift.lift.lift.lift.lift.lift.lift.lift =ₒ zero) := by
        dsimp only [Γc] at ihf hcs hfl hle3 hc3 hc4 hsn hdf hsm_B hpi_le3 hpi_ge1 ⊢
        refine cases_zero_succ (by otype : Tm env _ (isLargeT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 6))) (by otype) ?_ ?_
        · ointro_c hz; olift_c ihf; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn
          let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
          have sf := Thm.allE (ihf.mp hcs) (by otype : Tm env Γc1 (.bvar 7)); onorm_c at sf
          have hpi_ns := (((((sf.mp hfl).mp hle3).mp hc3).mp hc4).mp hsn).mp hz
          have hp := NoLargeSortT_pi (by otype : Tm env Γc1 D.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc1 B.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          unfold piE at hp; orw_ [hp] at hpi_ns
          exact (add_eq_zero_both' (by otype) (by otype) hpi_ns).2
        · ointro_c; ointro_c hS
          olift_c hcs; olift_c hfl; olift_c hc3; olift_c hc4; olift_c hdf; olift_c hsm_B; olift_c hpi_le3; olift_c hpi_ge1
          let Γc2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
          have hpi_lg : Thm env Γc2 (zero <ₒ isLargeT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 8)) := by
            orw_ [hS]; exact zero_lt_succ (by otype)
          have hfl_ge2 : Thm env Γc2 (lit 2 ≤ₒ flevelT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 8)) := by
            dsimp only [Γc2] at hpi_lg ⊢
            refine cases_zero_succ (by otype : Tm env _ (sub (flevelT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 8)) (lit 1))) (by otype) ?_ ?_
            · ointro_c hz1; olift_c hpi_lg
              let Γc3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hz1
              orw_ [flevelT_forallE] at hz1
              have hp := isLargeT_pi (by otype : Tm env Γc3 D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc3 B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc3 (.bvar 9))
              unfold piE at hp; orw_ [hp, hz1, ifzT_zero] at hpi_lg
              exact Thm.exfalso (not_lt_zero Obj.zeroTy hpi_lg) (by otype)
            · ointro_c; ointro_c hSp
              exact lit1_lt_of_sub_one_succ (by otype) (by otype) hSp
          have h2or3 : Thm env Γc2 (flevelT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 8) =ₒ lit 2 ∨ₒ
              flevelT (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 8) =ₒ lit 3) := by
            dsimp only [Γc2] at hfl_ge2 hpi_le3 ⊢
            refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_eq_of_le' (by otype) (litTy 3) hpi_le3)
              (fun hlt3 => by
                olift_c hfl_ge2; onorm_c at hlt3 ⊢
                exact Thm.disjI1 (by otype) (by otype) (le_antisymm (by otype) (litTy 2) (le_of_succ_le_succ (by otype) (litTy 2) hlt3) hfl_ge2))
              (fun heq3 => by onorm_c at heq3 ⊢; exact Thm.disjI2 (by otype) (by otype) heq3)
          dsimp only [Γc2] at hpi_lg h2or3
          refine Thm.disjEH (by otype) (by otype) (by otype) h2or3
            (fun hf2 => by
              olift_c hcs; olift_c hfl; olift_c hc4; olift_c hdf; olift_c hpi_lg; olift_c hsm_B; onorm_c at hf2 ⊢
              have hc4h := bdefeq_Case4HeadT_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env _ (.bvar 9)) hdf hcs hfl hc4 hpi_lg hf2
              have hsp := Case4HeadT_pi_cases (by otype) (by otype) hc4h
              refine Thm.disjEH (by otype) (by otype) (by otype) hsp
                (fun hb => by onorm_c at hb ⊢; exact Case4BaseT_body_NoLargeSortT (by otype) (by otype) hb)
                (fun hD => by
                  olift_c hpi_lg; olift_c hsm_B; olift_c hf2; onorm_c at hD ⊢
                  let Γc4 := (fun {Γ} (_ : Thm env Γ _) => Γ) hD
                  have hDsm := isLargeT_zero_of_NoLargeSortT (by otype : Tm env Γc4 D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                    (by otype : Tm env Γc4 (.bvar 10)) (Thm.conjE1 (by otype) (by otype) hD)
                  orw_ [flevelT_forallE] at hf2
                  have hp := isLargeT_pi (by otype : Tm env Γc4 D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                    (by otype : Tm env Γc4 B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc4 (.bvar 10))
                  unfold piE at hp; orw_ [hp, hf2, lit_sub 2 1] at hpi_lg
                  rw [show lit 1 = S zero from rfl] at hpi_lg; orw_ [ifzT_succ, hDsm, ifzT_zero] at hpi_lg
                  rw [show S zero = lit 1 from rfl] at hpi_lg; orw_ [hsm_B] at hpi_lg
                  exact Thm.exfalso (not_lt_zero Obj.zeroTy hpi_lg) (by otype)))
            (fun hf3 => by
              olift_c hcs; olift_c hfl; olift_c hc3; olift_c hdf; olift_c hsm_B; onorm_c at hf3 ⊢
              let Γc3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
              have hlf := bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc3 (.bvar 9)) hdf hcs hfl hc3 hf3
              have hp := isLargeFamT_pi (by otype : Tm env Γc3 D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (by otype : Tm env Γc3 B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
              unfold piE tagT at hp; orw_ [hp] at hlf
              have hBlf := (add_eq_zero_both' (by otype) (by otype) hlf).2
              have hBpos := isLargeFamT_isLargeT_pos (by otype : Tm env Γc3 B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
                (by otype : Tm env Γc3 (S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 9)) (lit 1)) (.bvar 9)))) hBlf
              orw_ [hsm_B] at hBpos; exact Thm.exfalso (not_lt_zero Obj.zeroTy hBpos) (by otype))
      exact NoLargeSortT_instT (by otype) (by otype) Obj.zeroTy hBns ha_ns)
    -- 6: lamDF
    (fun {Δ g u D1 D2 b1 b2 B} _ _ _ _ _ _ _ hdD _ _ ihb => by
      unfold smallNoLargeP at ihb ⊢
      ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hle3; ointro_c hc3; ointro_c hc4; ointro_c hsn; ointro_c hsm
      olift_c ihb; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn; olift_c hdD
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hsm
      have hDns := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hdD)
      have hDsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γc (.bvar 6)) hDns
      have hDs := Thm.conjE1 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdD hcs)
      have hDfl := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 6)) hdD hcs hfl).2
      have hus := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdD hcs))
      orw_ [sortsOKT_sort (by otype)] at hus
      orw_ [flevelT_sort_eq_succ (by otype) (by otype) hus] at hDfl
      have hDeq := (succ_inj (by otype) (by otype)).mp hDfl
      have hDge1 : Thm env Γc (lit 1 ≤ₒ flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6)) := by
        orw_ [hDeq]; exact levT_ge1_of_le1 (by otype) hus
      have hDle2 : Thm env Γc (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6) ≤ₒ lit 2) := by
        orw_ [hDeq]
        exact Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hus)
          (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact lit_le (by decide : 1 ≤ 2))
          (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact le_refl (litTy 2))
      have hDle3 : Thm env Γc (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6) ≤ₒ lit 3) :=
        le_trans (by otype) (litTy 2) (litTy 3) hDle2 (lit_le (by decide : 2 ≤ 3))
      have hD3 : Thm env Γc (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6) =ₒ lit 3 →ₒ isLargeFamT D1.lift.lift.lift.lift.lift.lift.lift.lift =ₒ zero) := by
        dsimp only [Γc] at hDle2 ⊢; ointro_c hf3; olift_c hDle2; orw_ [hf3] at hDle2
        exact Thm.exfalso (not_le_3_2 hDle2) (by otype)
      have hD4 : Thm env Γc (zero <ₒ isLargeT D1.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6) →ₒ
          flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6) =ₒ lit 2 →ₒ Case4HeadT D1.lift.lift.lift.lift.lift.lift.lift.lift =ₒ zero) := by
        dsimp only [Γc] at hDsm ⊢; ointro_c hdl; ointro_c _hf; olift_c hDsm; olift_c hDsm; olift_c hdl
        orw_ [hDsm] at hdl; exact Thm.exfalso (not_lt_zero Obj.zeroTy hdl) (by otype)
      have hDsn : Thm env Γc (isLargeT D1.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6) =ₒ zero →ₒ NoLargeSortT D1.lift.lift.lift.lift.lift.lift.lift.lift =ₒ zero) := by
        dsimp only [Γc] at hDns ⊢; ointro_c _h; olift_c hDns; exact hDns
      have hBsm : Thm env Γc (isLargeT B.lift.lift.lift.lift.lift.lift.lift.lift (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6)) (lit 1)) (.bvar 6))) =ₒ zero) := by
        dsimp only [Γc] at hsm hDsm ⊢
        let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hsm
        have hp := isLargeT_pi (by otype : Tm env Γc1 D1.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc1 B.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc1 (.bvar 6))
        unfold piE at hp; orw_ [hp] at hsm
        refine cases_zero_succ (by otype : Tm env Γc1 (sub (flevelT B.lift.lift.lift.lift.lift.lift.lift.lift (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6)) (lit 1)) (.bvar 6)))) (lit 1))) (by otype) ?_ ?_
        · ointro_c hz1
          exact isLargeT_zero_of_flevel_le1 (by otype) (by otype) hz1
        · ointro_c; ointro_c hSp; olift_c hsm; olift_c hsm; olift_c hDsm; olift_c hDsm
          orw_ [hSp, ifzT_succ, hDsm, ifzT_zero] at hsm; exact hsm
      have sb := Thm.allE (ihb.mp (CtxSortsOKT_cons (by otype) (by otype) hcs hDs))
        (by otype : Tm env Γc (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6)) (lit 1)) (.bvar 6))))
      onorm_c at sb
      have hBns := (((((sb.mp (FLevelOKT_cons (by otype) (by otype) (by otype) hfl hDge1)).mp
        (CtxFLevelLe3T_cons (by otype) (by otype) (by otype) hle3 hDle3)).mp
        (CtxFLevel3IsLargeFamT_cons (by otype) (by otype) (by otype) hc3 hD3)).mp
        (CtxCase4HeadT_cons (by otype) (by otype) (by otype) hc4 hD4)).mp
        (CtxSmallNoLargeT_cons (by otype) (by otype) (by otype) hsn hDsn)).mp hBsm
      have hp := NoLargeSortT_pi (by otype : Tm env Γc D1.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift.lift.lift)
      unfold piE at hp; orw_ [hp, hDns, hBns, add_zero Obj.zeroTy])
    -- 7: forallEDF
    (fun {Δ _ u v _ _ _ _} _ hu hv _ _ _ _ hlu hlv _ _ _ _ => by
      unfold smallNoLargeP
      ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn; ointro_c hsm
      olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu; olift_c hlu
      olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv; olift_c hlv
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hsm
      have him := le1T_imax_of_le1 (by otype : Tm env Γc u.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc v.lift.lift.lift.lift.lift.lift.lift.lift) hlu hlv
      refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) him)
        (fun h1 => by
          onorm_c at h1 ⊢
          let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) h1
          have hn := NoLargeSortT_sort (by otype : Tm env Γc1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift.lift)))
          unfold sortE tagT at hn; orw_ [hn, h1, eqzT_eq_zero_of_eq (litTy 1) (litTy 1) (Thm.refl (litTy 1))])
        (fun h2 => by
          olift_c hsm; onorm_c at h2 ⊢
          let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
          have hs := isLargeT_sort (by otype : Tm env Γc1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (by otype : Tm env Γc1 (.bvar 7))
          unfold sortE tagT at hs; orw_ [hs, h2, lit_sub 2 1] at hsm
          rw [show lit 1 = S zero from rfl] at hsm; orw_ [ifzT_succ] at hsm
          exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hsm) (by otype)))
    -- 8: defeqDF
    (fun {Δ g u A1 A2 _ _} _ _ _ _ _ _ hdA _ _ _ => by
      unfold smallNoLargeP
      ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn; ointro_c _hsm
      olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA
      exact Thm.conjE2 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hdA))
    -- 9: beta
    (fun {Δ g D b B a} _ _ _ _ _ _ hda ihb iha => by
      unfold smallNoLargeP at ihb iha ⊢
      ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hle3; ointro_c hc3; ointro_c hc4; ointro_c hsn; ointro_c hsm
      olift_c ihb; olift_c iha; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn; olift_c hda
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hsm
      have ha_ns := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hda)
      have ha_sm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γc (.bvar 6)) ha_ns
      have ha_ty := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 6)) hda hcs hfl).2
      have hDs := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hda hcs))
      ohave hDge1 : (lit 1 ≤ₒ flevelT D.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6)) := by
        orw_ [← ha_ty]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
      ohave ha_sub : (flevelT a.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6) =ₒ sub (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6)) (lit 1)) := by
        orw_ [← ha_ty, sub_one_succ (by otype)]
      have hDle3 := bdefeq_flevel_le3_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 6)) hda hcs hfl hle3
      have hD3 : Thm env Γc (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6) =ₒ lit 3 →ₒ isLargeFamT D.lift.lift.lift.lift.lift.lift.lift.lift =ₒ zero) := by
        dsimp only [Γc] at hda hcs hfl hc3 ⊢; ointro_c hf3; olift_c hda; olift_c hcs; olift_c hfl; olift_c hc3
        exact bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env _ (.bvar 7)) hda hcs hfl hc3 hf3
      have hD4 : Thm env Γc (zero <ₒ isLargeT D.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6) →ₒ
          flevelT D.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6) =ₒ lit 2 →ₒ Case4HeadT D.lift.lift.lift.lift.lift.lift.lift.lift =ₒ zero) := by
        dsimp only [Γc] at hda hcs hfl hc4 ⊢; ointro_c hdl; ointro_c hf2; olift_c hda; olift_c hda; olift_c hcs; olift_c hcs; olift_c hfl; olift_c hfl; olift_c hc4; olift_c hc4; olift_c hdl
        exact bdefeq_Case4HeadT_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env _ (.bvar 8)) hda hcs hfl hc4 hdl hf2
      have sa := Thm.allE (iha.mp hcs) (by otype : Tm env Γc (.bvar 6)); onorm_c at sa
      have hDsn := ((((sa.mp hfl).mp hle3).mp hc3).mp hc4).mp hsn
      have hBsm : Thm env Γc (isLargeT B.lift.lift.lift.lift.lift.lift.lift.lift (S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6)) (lit 1)) (.bvar 6))) =ₒ zero) := by
        orw_ [isLargeT_inst_zero_small (by otype) (by otype) (by otype) ha_sm, ha_sub] at hsm; exact hsm
      have sb := Thm.allE (ihb.mp (CtxSortsOKT_cons (by otype) (by otype) hcs hDs))
        (by otype : Tm env Γc (S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6)) (lit 1)) (.bvar 6))))
      onorm_c at sb
      have hBns := (((((sb.mp (FLevelOKT_cons (by otype) (by otype) (by otype) hfl hDge1)).mp
        (CtxFLevelLe3T_cons (by otype) (by otype) (by otype) hle3 hDle3)).mp
        (CtxFLevel3IsLargeFamT_cons (by otype) (by otype) (by otype) hc3 hD3)).mp
        (CtxCase4HeadT_cons (by otype) (by otype) (by otype) hc4 hD4)).mp
        (CtxSmallNoLargeT_cons (by otype) (by otype) (by otype) hsn hDsn)).mp hBsm
      exact NoLargeSortT_instT (by otype) (by otype) Obj.zeroTy hBns ha_ns)
    -- 10: eta
    (fun _ _ _ _ _ ihe => ihe)
    -- 11: proofIrrel
    (fun _ _ _ _ _ _ _ _ ih1 _ => ih1)
    -- 12: extra
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_extra_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k u _ hle1 _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [smallNoLargeP_liftN]; unfold smallNoLargeP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn; ointro_c hsm
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
          orw_ [hA'] at hsm; orw_ [hA']
          refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle1)
            (fun hu1 => by onorm_c at hu1 ⊢; exact (NoLargeSortT_rec_parts_u1 (by otype) hu1).2.2)
            (fun hu2 => by
              olift_c hsm; onorm_c at hu2 ⊢
              have hpos := (isLargeT_rec_parts_u2 (by otype) (by otype : Tm env _ (.bvar 7)) hu2).2.2
              orw_ [hsm] at hpos; exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype)))
        (fun Δ' k u _ hle1 _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [smallNoLargeP_liftN]; unfold smallNoLargeP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hle3; ointro_c _hc3; ointro_c _hc4; ointro_c _hsn; ointro_c hsm
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
          orw_ [hA'] at hsm; orw_ [hA']
          refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle1)
            (fun hu1 => by onorm_c at hu1 ⊢; exact (NoLargeSortT_rec_parts_u1 (by otype) hu1).2.1)
            (fun hu2 => by
              olift_c hsm; onorm_c at hu2 ⊢
              have hpos := (isLargeT_rec_parts_u2 (by otype) (by otype : Tm env _ (.bvar 7)) hu2).2.1
              orw_ [hsm] at hpos; exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype))))
    hg he1 he2 hT hd
  unfold smallNoLargeP at hP
  have s := Thm.allE (hP.mp hcs) hγ; onorm_c at s
  exact (((((s.mp hfl).mp hle3).mp hc3).mp hc4).mp hsn).mp hsm

end Part1Laws

/-! ### Part 2: `rzFamTyT_lift1_ext`, `ValidTypeSpine`, `FamDomsOK`, and `BDeriv_rzFamTyT_defeq` -/

/-- Every small domain along any lifted valid peeling of `A` is `BDeriv`-well-typed and has `flevel ∈ [1, 2]`. -/
def FamDomsOK (Δ A st : VExpr) : VExpr :=
  ∀ₒ m, ∀ₒ Δ', ∀ₒ st',
    (CtxExtRel m Δ.lift.lift.lift Δ' ∧ₒ CtxHygieneT Δ') →ₒ
    LiftStRel m st.lift.lift.lift st' →ₒ
    DomWellTyped Δ' (liftT m A.lift.lift.lift zero) st'

section Part2SimpTy
variable {m k : Nat} {Δ A st x : VExpr}

@[obj_simp] theorem FamDomsOK_liftN :
    (FamDomsOK Δ A st).liftN m k = FamDomsOK (Δ.liftN m k) (A.liftN m k) (st.liftN m k) := by
  simp only [FamDomsOK, all_liftN_nr, imp_liftN, conj_liftN, CtxExtRel_liftN, CtxHygieneT_liftN,
    LiftStRel_liftN, DomWellTyped_liftN, liftT_liftN, zero_liftN, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] theorem FamDomsOK_inst :
    (FamDomsOK Δ A st).inst x k = FamDomsOK (Δ.inst x k) (A.inst x k) (st.inst x k) := by
  simp only [FamDomsOK, all_inst_nr, imp_inst, conj_inst, CtxExtRel_inst, CtxHygieneT_inst,
    LiftStRel_inst, DomWellTyped_inst, liftT_inst, zero_inst, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem FamDomsOKTy (hΔ : Tm env Γ Δ) (hA : Tm env Γ A) (hst : Tm env Γ st) :
    env.HasType Γ (FamDomsOK Δ A st) (.sort .zero) := by unfold FamDomsOK; otype

end Ty
end Part2SimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine FamDomsOKTy ?_ ?_ ?_) <;> otype))

section Part2Laws
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 2400000

/-! #### `rzFamTyT_lift1_ext` -/

private theorem liftT1_rzFamTyT_ge_c :
    Thm env [] (∀ₒ A, ∀ₒ γ, ∀ₒ σk, ∀ₒ σr, ∀ₒ σv, ∀ₒ sh, ∀ₒ K, ∀ₒ k,
      isLargeFamT A =ₒ zero →ₒ k ≤ₒ sh →ₒ
      liftT (lit 1) (rzFamTyT A (packSt γ σk σr σv sh) K) k =ₒ
        rzFamTyT A (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) (liftT (lit 1) K k)) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c
  ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hlf; ointro_c hle
  -- ctx: 0:hle, 1:hlf, 2:k, 3:K, 4:sh, 5:σv, 6:σr, 7:σk, 8:γ, 9:ih, 10:A
  ohave hlt : (mod 7 (.bvar 10) <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype))
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 10))) (by otype) hlt fun tg htg => ?_
  ointro_c htag; olift_c ih; olift_c hlf; olift_c hle
  -- ctx: 0:htag, 1:hle, 2:hlf, 3:k, 4:K, 5:sh, 6:σv, 7:σr, 8:σk, 9:γ, 10:ih, 11:A
  match tg, htg with
  | 0, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_bvar (by otype : Tm env Γc (.bvar 11)) htag
    orw_ [heq, bvarE_eq_mul7 (by otype), isLargeFamT_bvar_mul (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 1, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_sort (by otype : Tm env Γc (.bvar 11)) htag
    have h1 := rzFamTyT_sort (by otype : Tm env Γc (div 7 (.bvar 11))) (by otype : Tm env Γc (packSt (.bvar 9) (.bvar 8) (.bvar 7) (.bvar 6) (.bvar 5))) (by otype : Tm env Γc (.bvar 4))
    have h2 := rzFamTyT_sort (by otype : Tm env Γc (div 7 (.bvar 11))) (by otype : Tm env Γc (packSt (.bvar 9) (liftListT (lit 1) (.bvar 3) (.bvar 8)) (liftListT (lit 1) (.bvar 3) (.bvar 7)) (.bvar 6) (S (.bvar 5)))) (by otype : Tm env Γc (liftT (lit 1) (.bvar 4) (.bvar 3)))
    have hp := lift1_predTyCode_at (by otype : Tm env Γc (S (.bvar 3)))
    unfold sortE piE tagT at h1 h2
    orw_ [heq]; unfold sortE tagT; orw_ [h1, h2, liftT_forallE (by otype) (by otype) (by otype) (by otype), hp]
  | 2, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_const (by otype : Tm env Γc (.bvar 11)) htag
    orw_ [heq] at hlf; unfold constE at hlf; orw_ [isLargeFamT_const_p (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 3, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_app (by otype : Tm env Γc (.bvar 11)) htag
    orw_ [heq, isLargeFamT_app (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 4, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_lam (by otype : Tm env Γc (.bvar 11)) htag
    orw_ [heq, isLargeFamT_lam (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 5, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have hA_t : Tm env Γc (.bvar 11) := by otype
    have hγ_t : Tm env Γc (.bvar 9) := by otype
    have hσk_t : Tm env Γc (.bvar 8) := by otype
    have hσr_t : Tm env Γc (.bvar 7) := by otype
    have hσv_t : Tm env Γc (.bvar 6) := by otype
    have hsh_t : Tm env Γc (.bvar 5) := by otype
    have hK_t : Tm env Γc (.bvar 4) := by otype
    have hk_t : Tm env Γc (.bvar 3) := by otype
    have hdiv_t : Tm env Γc (div 7 (.bvar 11)) := by otype
    have hD_t : Tm env Γc (fst (div 7 (.bvar 11))) := by otype
    have hB_t : Tm env Γc (snd (div 7 (.bvar 11))) := by otype
    have hst1_t : Tm env Γc (packSt (.bvar 9) (.bvar 8) (.bvar 7) (.bvar 6) (.bvar 5)) :=
      packStTy hγ_t hσk_t hσr_t hσv_t hsh_t
    have hσkl_t : Tm env Γc (liftListT (lit 1) (.bvar 3) (.bvar 8)) := liftListTTy (litTy 1) hk_t hσk_t
    have hσrl_t : Tm env Γc (liftListT (lit 1) (.bvar 3) (.bvar 7)) := liftListTTy (litTy 1) hk_t hσr_t
    have hst2_t : Tm env Γc (packSt (.bvar 9) (liftListT (lit 1) (.bvar 3) (.bvar 8)) (liftListT (lit 1) (.bvar 3) (.bvar 7)) (.bvar 6) (S (.bvar 5))) :=
      packStTy hγ_t hσkl_t hσrl_t hσv_t (STy hsh_t)
    have hKl_t : Tm env Γc (liftT (lit 1) (.bvar 4) (.bvar 3)) := by otype
    have hK1_t : Tm env Γc (liftT (lit 1) (.bvar 4) zero) := by otype
    have hdiv := tag7_sub_lt (by decide) (by decide) hA_t htag
    have hBlt := lt_of_le_of_lt hB_t hdiv_t hA_t (Obj.snd_le hdiv_t) hdiv
    have heq := expr_decomp_pi hA_t htag
    orw_ [heq, isLargeFamT_pi hD_t hB_t] at hlf
    have hlfB := (add_eq_zero_both' (NoLargeSortTTy hD_t) (isLargeFamTTy hB_t) hlf).2
    have hDkr : Thm env Γc (liftT (lit 1) (krT (fst (div 7 (.bvar 11))) (packSt (.bvar 9) (.bvar 8) (.bvar 7) (.bvar 6) (.bvar 5))) (.bvar 3) =ₒ
        krT (fst (div 7 (.bvar 11))) (packSt (.bvar 9) (liftListT (lit 1) (.bvar 3) (.bvar 8)) (liftListT (lit 1) (.bvar 3) (.bvar 7)) (.bvar 6) (S (.bvar 5)))) := by
      have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
        (liftT1_krRzT_ge_c (env := env)).weak0 hD_t) hγ_t) hσk_t) hσr_t) hσv_t) hsh_t) hk_t
      onorm_c at s; exact Thm.conjE1 (by otype) (by otype) (s.mp hle)
    have hdom : Thm env Γc (liftT (lit 1) (domT (fst (div 7 (.bvar 11))) (packSt (.bvar 9) (.bvar 8) (.bvar 7) (.bvar 6) (.bvar 5))) (.bvar 3) =ₒ
        domT (fst (div 7 (.bvar 11))) (packSt (.bvar 9) (liftListT (lit 1) (.bvar 3) (.bvar 8)) (liftListT (lit 1) (.bvar 3) (.bvar 7)) (.bvar 6) (S (.bvar 5)))) := by
      unfold domT; orw_ [stγ_pack hγ_t hσk_t hσr_t hσv_t hsh_t, stγ_pack hγ_t hσkl_t hσrl_t hσv_t (STy hsh_t)]
      refine cases_zero_succ (subTy (flevelTTy hD_t hγ_t) (litTy 1)) (by otype) ?_ ?_
      · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, liftT_trueST (litTy 1) (by otype)]
      · ointro_c; ointro_c hS
        orw_ [hS, ifzT_succ, ifzT_succ]
        exact (hDkr.weak (A := nat)).weak.cast (by simp only [VExpr.lift, obj_simp])
    have hK' : Thm env Γc (liftT (lit 1) (appE (liftT (lit 1) (.bvar 4) zero) (bvarE zero)) (S (.bvar 3)) =ₒ
        appE (liftT (lit 1) (liftT (lit 1) (.bvar 4) (.bvar 3)) zero) (bvarE zero)) := by
      unfold appE tagT
      orw_ [liftT_app (litTy 1) hK1_t (bvarETy Obj.zeroTy) (STy hk_t),
        ← liftT_liftT_comm (litTy 1) hK_t Obj.zeroTy hk_t (zero_le hk_t),
        liftT_bvarE_lt (litTy 1) Obj.zeroTy (STy hk_t) (zero_lt_succ hk_t)]
    have hcommk := liftListT1_liftListT1_comm hσk_t hk_t
    have hcommr := liftListT1_liftListT1_comm hσr_t hk_t
    have htp := liftT_closed_expr truePred 0 (by simp [truePred, nat, trueS, VExpr.ClosedN]) (litTy 1) (STy hk_t) (zero_le (STy hk_t))
    have s0 := Thm.allE ih hB_t; onorm_c at s0
    have s1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (s0.mp hBlt)
      (STy (pairTy (subTy (flevelTTy hD_t hγ_t) (litTy 1)) hγ_t)))
      (STy (pairTy (bvarETy Obj.zeroTy) (liftListTTy (litTy 1) Obj.zeroTy hσk_t))))
      (STy (pairTy truePredCodeTy (liftListTTy (litTy 1) Obj.zeroTy hσr_t))))
      (STy (pairTy param0CodeTy hσv_t)))
      (STy hsh_t))
      (appETy hK1_t (bvarETy Obj.zeroTy)))
      (STy hk_t)
    onorm_c at s1
    have hihB := (s1.mp hlfB).mp (succ_le_succ hk_t hsh_t hle)
    orw_ [liftListT_cons (litTy 1) (STy hk_t) (bvarETy Obj.zeroTy) (liftListTTy (litTy 1) Obj.zeroTy hσk_t),
      liftListT_cons (litTy 1) (STy hk_t) truePredCodeTy (liftListTTy (litTy 1) Obj.zeroTy hσr_t),
      liftT_bvarE_lt (litTy 1) Obj.zeroTy (STy hk_t) (zero_lt_succ hk_t),
      ← hcommk, ← hcommr, hK'] at hihB
    unfold truePredCode at hihB; orw_ [htp] at hihB
    have hp1 := rzFamTyT_pi hD_t hB_t hst1_t hK_t
    have hp2 := rzFamTyT_pi hD_t hB_t hst2_t hKl_t
    have hext1 := extSt_pack hD_t hγ_t hσk_t hσr_t hσv_t hsh_t
    have hext2 := extSt_pack hD_t hγ_t hσkl_t hσrl_t hσv_t (STy hsh_t)
    have hlf_pi := liftT_forallE (litTy 1) (domTTy hD_t hst1_t)
      (rzFamTyTTy hB_t (extStTy hD_t hst1_t) (appETy hK1_t (bvarETy Obj.zeroTy))) hk_t
    unfold piE tagT at hp1 hp2
    orw_ [heq]; unfold piE tagT
    orw_ [hp1, hp2]; orw_ [hlf_pi]; orw_ [hdom, hext1, hext2]; unfold truePredCode; orw_ [hihB]
  | 6, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_proj (by otype : Tm env Γc (.bvar 11)) htag
    orw_ [heq, isLargeFamT_proj (by otype : Tm env Γc (fst (div 7 (.bvar 11))))
      (by otype : Tm env Γc (fst (snd (div 7 (.bvar 11))))) (by otype : Tm env Γc (snd (snd (div 7 (.bvar 11)))))] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)

private theorem rzFamTyT_lift1_src_c :
    Thm env [] (∀ₒ A, ∀ₒ j, ∀ₒ L, ∀ₒ tk, ∀ₒ tr, ∀ₒ tv, ∀ₒ γ, ∀ₒ σk, ∀ₒ σr, ∀ₒ σv, ∀ₒ sh, ∀ₒ K,
      isLargeFamT A =ₒ zero →ₒ j ≤ₒ lenListT σk →ₒ j ≤ₒ lenListT σr →ₒ j ≤ₒ lenListT σv →ₒ
      rzFamTyT (liftT (lit 1) A j)
        (packSt (insLvlT L j γ) (insExprT j tk σk) (insExprT j tr σr) (insExprT j tv σv) sh) K =ₒ
      rzFamTyT A (packSt γ σk σr σv sh) K) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c
  ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
  ointro_c hlf; ointro_c hlek; ointro_c hler; ointro_c hlev
  -- ctx: 0:hlev, 1:hler, 2:hlek, 3:hlf, 4:K, 5:sh, 6:σv, 7:σr, 8:σk, 9:γ, 10:tv, 11:tr, 12:tk, 13:L, 14:j, 15:ih, 16:A
  ohave hlt : (mod 7 (.bvar 16) <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype))
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 16))) (by otype) hlt fun tg htg => ?_
  ointro_c htag; olift_c ih; olift_c hlf; olift_c hlek; olift_c hler; olift_c hlev
  -- ctx: 0:htag, 1:hlev, 2:hler, 3:hlek, 4:hlf, 5:K, 6:sh, 7:σv, 8:σr, 9:σk, 10:γ, 11:tv, 12:tr, 13:tk, 14:L, 15:j, 16:ih, 17:A
  match tg, htg with
  | 0, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_bvar (by otype : Tm env Γc (.bvar 17)) htag
    orw_ [heq, bvarE_eq_mul7 (by otype), isLargeFamT_bvar_mul (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 1, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_sort (by otype : Tm env Γc (.bvar 17)) htag
    have h1 := rzFamTyT_sort (by otype : Tm env Γc (div 7 (.bvar 17)))
      (by otype : Tm env Γc (packSt (insLvlT (.bvar 14) (.bvar 15) (.bvar 10)) (insExprT (.bvar 15) (.bvar 13) (.bvar 9))
        (insExprT (.bvar 15) (.bvar 12) (.bvar 8)) (insExprT (.bvar 15) (.bvar 11) (.bvar 7)) (.bvar 6))) (by otype : Tm env Γc (.bvar 5))
    have h2 := rzFamTyT_sort (by otype : Tm env Γc (div 7 (.bvar 17)))
      (by otype : Tm env Γc (packSt (.bvar 10) (.bvar 9) (.bvar 8) (.bvar 7) (.bvar 6))) (by otype : Tm env Γc (.bvar 5))
    unfold sortE tagT at h1 h2
    orw_ [heq]; unfold sortE tagT; orw_ [liftT_sort (litTy 1) (by otype) (by otype), h1, h2]
  | 2, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_const (by otype : Tm env Γc (.bvar 17)) htag
    orw_ [heq] at hlf; unfold constE at hlf; orw_ [isLargeFamT_const_p (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 3, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_app (by otype : Tm env Γc (.bvar 17)) htag
    orw_ [heq, isLargeFamT_app (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 4, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_lam (by otype : Tm env Γc (.bvar 17)) htag
    orw_ [heq, isLargeFamT_lam (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 5, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have hA_t : Tm env Γc (.bvar 17) := by otype
    have hj_t : Tm env Γc (.bvar 15) := by otype
    have hL_t : Tm env Γc (.bvar 14) := by otype
    have htk_t : Tm env Γc (.bvar 13) := by otype
    have htr_t : Tm env Γc (.bvar 12) := by otype
    have htv_t : Tm env Γc (.bvar 11) := by otype
    have hγ_t : Tm env Γc (.bvar 10) := by otype
    have hσk_t : Tm env Γc (.bvar 9) := by otype
    have hσr_t : Tm env Γc (.bvar 8) := by otype
    have hσv_t : Tm env Γc (.bvar 7) := by otype
    have hsh_t : Tm env Γc (.bvar 6) := by otype
    have hK_t : Tm env Γc (.bvar 5) := by otype
    have hdiv_t : Tm env Γc (div 7 (.bvar 17)) := by otype
    have hD_t : Tm env Γc (fst (div 7 (.bvar 17))) := by otype
    have hB_t : Tm env Γc (snd (div 7 (.bvar 17))) := by otype
    have hDl_t : Tm env Γc (liftT (lit 1) (fst (div 7 (.bvar 17))) (.bvar 15)) := by otype
    have hBl_t : Tm env Γc (liftT (lit 1) (snd (div 7 (.bvar 17))) (S (.bvar 15))) := by otype
    have hK1_t : Tm env Γc (liftT (lit 1) (.bvar 5) zero) := by otype
    have htk1_t : Tm env Γc (liftT (lit 1) (.bvar 13) zero) := by otype
    have htr1_t : Tm env Γc (liftT (lit 1) (.bvar 12) zero) := by otype
    have hlk1_t : Tm env Γc (liftListT (lit 1) zero (.bvar 9)) := liftListTTy (litTy 1) Obj.zeroTy hσk_t
    have hlr1_t : Tm env Γc (liftListT (lit 1) zero (.bvar 8)) := liftListTTy (litTy 1) Obj.zeroTy hσr_t
    have hdiv := tag7_sub_lt (by decide) (by decide) hA_t htag
    have hBlt := lt_of_le_of_lt hB_t hdiv_t hA_t (Obj.snd_le hdiv_t) hdiv
    have heq := expr_decomp_pi hA_t htag
    orw_ [heq, isLargeFamT_pi hD_t hB_t] at hlf
    have hlfB := (add_eq_zero_both' (NoLargeSortTTy hD_t) (isLargeFamTTy hB_t) hlf).2
    let st0 := packSt (.bvar 10) (.bvar 9) (.bvar 8) (.bvar 7) (.bvar 6)
    let γi := insLvlT (.bvar 14) (.bvar 15) (.bvar 10)
    let σki := insExprT (.bvar 15) (.bvar 13) (.bvar 9)
    let σri := insExprT (.bvar 15) (.bvar 12) (.bvar 8)
    let σvi := insExprT (.bvar 15) (.bvar 11) (.bvar 7)
    let sti := packSt γi σki σri σvi (.bvar 6)
    have hst0_t : Tm env Γc st0 := packStTy hγ_t hσk_t hσr_t hσv_t hsh_t
    have hγi_t : Tm env Γc γi := insLvlTTy hL_t hj_t hγ_t
    have hσki_t : Tm env Γc σki := insExprTTy hj_t htk_t hσk_t
    have hσri_t : Tm env Γc σri := insExprTTy hj_t htr_t hσr_t
    have hσvi_t : Tm env Γc σvi := insExprTTy hj_t htv_t hσv_t
    have hsti_t : Tm env Γc sti := packStTy hγi_t hσki_t hσri_t hσvi_t hsh_t
    have hDfl : Thm env Γc (flevelT (liftT (lit 1) (fst (div 7 (.bvar 17))) (.bvar 15)) γi =ₒ
        flevelT (fst (div 7 (.bvar 17))) (.bvar 10)) := by
      have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (flevelT_lift1 (env := env)).weak0
        hD_t) hL_t) hj_t) hγ_t
      onorm_c at s; exact s
    have hDkr : Thm env Γc (krT (liftT (lit 1) (fst (div 7 (.bvar 17))) (.bvar 15)) sti =ₒ
        krT (fst (div 7 (.bvar 17))) st0) := by
      have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
        (krRzT_lift1_c (env := env)).weak0 hD_t) hj_t) hL_t) htk_t) htr_t) htv_t) hγ_t) hσk_t) hσr_t) hσv_t) hsh_t
      onorm_c at s
      have hr := ((s.mp hlek).mp hler).mp hlev
      unfold krT; dsimp only [sti, st0]; orw_ [hr]
    have hdom : Thm env Γc (domT (liftT (lit 1) (fst (div 7 (.bvar 17))) (.bvar 15)) sti =ₒ
        domT (fst (div 7 (.bvar 17))) st0) := by
      unfold domT; dsimp only [sti, st0]; orw_ [stγ_pack hγi_t hσki_t hσri_t hσvi_t hsh_t, stγ_pack hγ_t hσk_t hσr_t hσv_t hsh_t, hDfl, hDkr]
    have hlek1 : Thm env Γc (S (.bvar 15) ≤ₒ lenListT (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 9))))) := by
      orw_ [lenListT_cons (bvarETy Obj.zeroTy) hlk1_t, lenListT_liftListT (litTy 1) Obj.zeroTy hσk_t]
      exact succ_le_succ hj_t (lenListTTy hσk_t) hlek
    have hler1 : Thm env Γc (S (.bvar 15) ≤ₒ lenListT (S (pair truePredCode (liftListT (lit 1) zero (.bvar 8))))) := by
      orw_ [lenListT_cons truePredCodeTy hlr1_t, lenListT_liftListT (litTy 1) Obj.zeroTy hσr_t]
      exact succ_le_succ hj_t (lenListTTy hσr_t) hler
    have hlev1 : Thm env Γc (S (.bvar 15) ≤ₒ lenListT (S (pair param0Code (.bvar 7)))) := by
      orw_ [lenListT_cons param0CodeTy hσv_t]
      exact succ_le_succ hj_t (lenListTTy hσv_t) hlev
    have hLD_t : Tm env Γc (sub (flevelT (fst (div 7 (.bvar 17))) (.bvar 10)) (lit 1)) :=
      subTy (flevelTTy hD_t hγ_t) (litTy 1)
    have s0 := Thm.allE ih hB_t; onorm_c at s0
    have s1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
      (s0.mp hBlt) (STy hj_t))
      hL_t) htk1_t) htr1_t) htv_t)
      (STy (pairTy hLD_t hγ_t)))
      (STy (pairTy (bvarETy Obj.zeroTy) hlk1_t)))
      (STy (pairTy truePredCodeTy hlr1_t)))
      (STy (pairTy param0CodeTy hσv_t)))
      (STy hsh_t))
      (appETy hK1_t (bvarETy Obj.zeroTy))
    onorm_c at s1
    have hihB := (((s1.mp hlfB).mp hlek1).mp hler1).mp hlev1
    have hli1 := liftListT_insExprT (litTy 1) Obj.zeroTy hj_t htk_t hσk_t
    have hli2 := liftListT_insExprT (litTy 1) Obj.zeroTy hj_t htr_t hσr_t
    orw_ [insLvlT_succ_cons hL_t hj_t hLD_t hγ_t,
      insExprT_succ_cons hj_t htk1_t (bvarETy Obj.zeroTy) hlk1_t,
      insExprT_succ_cons hj_t htr1_t truePredCodeTy hlr1_t,
      insExprT_succ_cons hj_t htv_t param0CodeTy hσv_t,
      ← hli1, ← hli2] at hihB
    have hp1 := rzFamTyT_pi hDl_t hBl_t hsti_t hK_t
    have hp2 := rzFamTyT_pi hD_t hB_t hst0_t hK_t
    have hext1 := extSt_pack hDl_t hγi_t hσki_t hσri_t hσvi_t hsh_t
    have hext2 := extSt_pack hD_t hγ_t hσk_t hσr_t hσv_t hsh_t
    have hlf_pi := liftT_forallE (litTy 1) hD_t hB_t hj_t
    unfold piE tagT at hp1 hp2
    orw_ [heq]; unfold piE tagT
    orw_ [hlf_pi]; orw_ [hp1, hp2]; orw_ [hdom, hext1, hext2, hDfl, hihB]
  | 6, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_proj (by otype : Tm env Γc (.bvar 17)) htag
    orw_ [heq, isLargeFamT_proj (by otype : Tm env Γc (fst (div 7 (.bvar 17))))
      (by otype : Tm env Γc (fst (snd (div 7 (.bvar 17))))) (by otype : Tm env Γc (snd (snd (div 7 (.bvar 17)))))] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)

theorem rzFamTyT_lift1_ext {A D0 st K : VExpr}
    (hA : Tm env Γ A) (hD0 : Tm env Γ D0) (hst : Tm env Γ st) (hK : Tm env Γ K)
    (hlf : Thm env Γ (isLargeFamT A =ₒ zero)) :
    Thm env Γ (rzFamTyT (liftT (lit 1) A zero) (extSt D0 st) (liftT (lit 1) K zero) =ₒ
      liftT (lit 1) (rzFamTyT A st K) zero) := by
  have hst_eq := packSt_eta hst
  have h1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
    (liftT1_rzFamTyT_ge_c (env := env)).weak0 hA)
    (by otype : Tm env Γ (stγ st))) (by otype : Tm env Γ (stK st)))
    (by otype : Tm env Γ (stR st))) (by otype : Tm env Γ (stV st)))
    (by otype : Tm env Γ (stSh st))) hK) Obj.zeroTy
  onorm_c at h1
  have hl1 := (h1.mp hlf).mp (zero_le (by otype))
  have h2 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
    (rzFamTyT_lift1_src_c (env := env)).weak0 hA) Obj.zeroTy)
    (by otype : Tm env Γ (sub (flevelT D0 (stγ st)) (lit 1))))
    (bvarETy Obj.zeroTy)) truePredCodeTy) param0CodeTy)
    (by otype : Tm env Γ (stγ st)))
    (by otype : Tm env Γ (liftListT (lit 1) zero (stK st))))
    (by otype : Tm env Γ (liftListT (lit 1) zero (stR st))))
    (by otype : Tm env Γ (stV st))) (STy (by otype : Tm env Γ (stSh st))))
    (by otype : Tm env Γ (liftT (lit 1) K zero))
  onorm_c at h2
  have hs := (((h2.mp hlf).mp (zero_le (by otype))).mp (zero_le (by otype))).mp (zero_le (by otype))
  orw_ [insLvlT_zero, insExprT_zero, insExprT_zero, insExprT_zero] at hs
  orw_ [extSt_eta hD0 hst, hs, ← hl1, ← hst_eq]

/-! #### `ValidTypeSpine` and `FamDomsOK` combinators -/

theorem ValidTypeSpine_zero {Δ A1 A2 st1 st2 : VExpr}
    (hΔ : Tm env Γ Δ) (h1 : Tm env Γ A1) (h2 : Tm env Γ A2) (hs1 : Tm env Γ st1) (hs2 : Tm env Γ st2) :
    Thm env Γ (ValidTypeSpine Δ A1 A2 st1 st2 zero) := by
  unfold ValidTypeSpine
  refine Thm.exI (by otype) (by otype : Tm env Γ (S (pair A1 zero))) ?_
  onorm_c
  refine Thm.exI (by otype) (by otype : Tm env Γ (S (pair A2 zero))) ?_
  onorm_c
  refine Thm.conjI (by otype) (by otype) (nthExprT_zero_cons h1 Obj.zeroTy Obj.zeroTy)
    (Thm.conjI (by otype) (by otype) (nthExprT_zero_cons h2 Obj.zeroTy Obj.zeroTy) ?_)
  ointro_c; ointro_c hlt
  orw_ [lenListT_zero] at hlt
  exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)

theorem ValidTypeSpine_cons {Δ D1 B1 D2 B2 a1 a2 st1 st2 sp : VExpr}
    (hΔ : Tm env Γ Δ) (hD1 : Tm env Γ D1) (hB1 : Tm env Γ B1) (hD2 : Tm env Γ D2) (hB2 : Tm env Γ B2)
    (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hs1 : Tm env Γ st1) (hs2 : Tm env Γ st2) (hsp : Tm env Γ sp)
    (hstep : Thm env Γ (ValidTypeStep Δ (piE D1 B1) (piE D2 B2) a1 a2 st1 st2 (instT B1 a1 zero) (instT B2 a2 zero)))
    (htail : Thm env Γ (ValidTypeSpine Δ (instT B1 a1 zero) (instT B2 a2 zero) st1 st2 sp)) :
    Thm env Γ (ValidTypeSpine Δ (piE D1 B1) (piE D2 B2) st1 st2 (S (pair (pair a1 a2) sp))) := by
  unfold ValidTypeSpine at htail ⊢
  refine Thm.exEHT (by otype) (by otype) htail (fun _ h1 => ?_)
  onorm_c at h1 ⊢
  refine Thm.exEHT (by otype) (by otype) h1 (fun _ h2 => ?_)
  onorm_c at h2 ⊢
  olift_c hstep; olift_c hstep; olift_c hstep; olift_c hstep
  have h01 := Thm.conjE1 (by otype) (by otype) h2
  have h02 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h2)
  have hall := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h2)
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
  refine Thm.exI (by otype) (by otype : Tm env Γc (S (pair (piE D1.lift.lift.lift.lift B1.lift.lift.lift.lift) (.bvar 3)))) ?_
  onorm_c
  refine Thm.exI (by otype) (by otype : Tm env Γc (S (pair (piE D2.lift.lift.lift.lift B2.lift.lift.lift.lift) (.bvar 1)))) ?_
  onorm_c
  refine Thm.conjI (by otype) (by otype) (nthExprT_zero_cons (by otype) (by otype) Obj.zeroTy)
    (Thm.conjI (by otype) (by otype) (nthExprT_zero_cons (by otype) (by otype) Obj.zeroTy) ?_)
  ointro_c; ointro_c hlt
  olift_c hstep; olift_c hstep; olift_c h01; olift_c h01; olift_c h02; olift_c h02; olift_c hall; olift_c hall
  orw_ [lenListT_cons] at hlt
  refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
  · ointro_c hj0; olift_c hstep; olift_c h01; olift_c h02
    orw_ [hj0, nthExprT_zero_cons, nthExprT_zero_cons, nthExprT_zero_cons,
      fst_pair, snd_pair, nthExprT_succ_cons, nthExprT_succ_cons, h01, h02]
    exact hstep
  · ointro_c; ointro_c hjS; olift_c hall; olift_c hlt
    orw_ [hjS] at hlt
    let Γc2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hjS
    have hlt' : Thm env Γc2 (.bvar 1 <ₒ lenListT sp.lift.lift.lift.lift.lift.lift.lift.lift) :=
      le_of_succ_le_succ (STy (by otype)) (by otype) hlt
    have s := Thm.allE hall (by otype : Tm env Γc2 (.bvar 1)); onorm_c at s
    orw_ [hjS, nthExprT_succ_cons, nthExprT_succ_cons, nthExprT_succ_cons,
      nthExprT_succ_cons, nthExprT_succ_cons]
    exact s.mp hlt'

theorem ValidTypeSpine_tail {Δ A1 A2 a1 a2 st1 st2 sp : VExpr}
    (hΔ : Tm env Γ Δ) (h1 : Tm env Γ A1) (h2 : Tm env Γ A2)
    (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hs1 : Tm env Γ st1) (hs2 : Tm env Γ st2) (hsp : Tm env Γ sp)
    (hv : Thm env Γ (ValidTypeSpine Δ A1 A2 st1 st2 (S (pair (pair a1 a2) sp)))) :
    Thm env Γ (ValidTypeStep Δ A1 A2 a1 a2 st1 st2 (instT (snd (div 7 A1)) a1 zero) (instT (snd (div 7 A2)) a2 zero) ∧ₒ
      ValidTypeSpine Δ (instT (snd (div 7 A1)) a1 zero) (instT (snd (div 7 A2)) a2 zero) st1 st2 sp) := by
  unfold ValidTypeSpine at hv
  refine Thm.exEHT (by otype) (by otype) hv (fun _ h1e => ?_)
  onorm_c at h1e ⊢
  refine Thm.exEHT (by otype) (by otype) h1e (fun _ h2e => ?_)
  onorm_c at h2e ⊢
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h2e
  have h01 := Thm.conjE1 (by otype) (by otype) h2e
  have h02 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h2e)
  have hall := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h2e)
  have h0lt : Thm env Γc (zero <ₒ lenListT (S (pair (pair a1.lift.lift.lift.lift a2.lift.lift.lift.lift) sp.lift.lift.lift.lift))) := by
    orw_ [lenListT_cons]; exact zero_lt_succ (by otype)
  have s0 := Thm.allE hall Obj.zeroTy; onorm_c at s0
  have hst0 := s0.mp h0lt
  orw_ [h01, h02, nthExprT_zero_cons, fst_pair, snd_pair] at hst0
  have hA1pi := Thm.conjE1 (by otype) (by otype) hst0
  have hA2pi := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hst0)
  have hAs1_pos : Thm env Γc (zero <ₒ .bvar 3) := by
    dsimp only [Γc]
    refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ (by ointro_c; ointro_c hS; orw_ [hS]; exact zero_lt_succ (by otype))
    ointro_c hz; olift_c h01; olift_c hA1pi
    let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
    orw_ [hz, nthExprT_empty] at h01
    have hgt : Thm env Γc1 (zero <ₒ piE (fst (div 7 A1.lift.lift.lift.lift.lift)) (snd (div 7 A1.lift.lift.lift.lift.lift))) := by
      unfold piE tagT; rw [show lit 5 = S (lit 4) from rfl]; orw_ [add_succ]; exact zero_lt_succ (by otype)
    orw_ [← hA1pi, ← h01] at hgt; exact Thm.exfalso (not_lt_zero Obj.zeroTy hgt) (by otype)
  have hAs2_pos : Thm env Γc (zero <ₒ .bvar 1) := by
    dsimp only [Γc]
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ (by ointro_c; ointro_c hS; orw_ [hS]; exact zero_lt_succ (by otype))
    ointro_c hz; olift_c h02; olift_c hA2pi
    let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
    orw_ [hz, nthExprT_empty] at h02
    have hgt : Thm env Γc1 (zero <ₒ piE (fst (div 7 A2.lift.lift.lift.lift.lift)) (snd (div 7 A2.lift.lift.lift.lift.lift))) := by
      unfold piE tagT; rw [show lit 5 = S (lit 4) from rfl]; orw_ [add_succ]; exact zero_lt_succ (by otype)
    orw_ [← hA2pi, ← h02] at hgt; exact Thm.exfalso (not_lt_zero Obj.zeroTy hgt) (by otype)
  have hAs1_eq : Thm env Γc (.bvar 3 =ₒ S (pair (fst (sub (.bvar 3) (lit 1))) (snd (sub (.bvar 3) (lit 1))))) := by
    dsimp only [Γc] at hAs1_pos ⊢
    refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype)
      (by ointro_c hz; olift_c hAs1_pos; orw_ [hz] at hAs1_pos; exact Thm.exfalso (not_lt_zero Obj.zeroTy hAs1_pos) (by otype))
      (by ointro_c; ointro_c hS; orw_ [hS, sub_one_succ, Obj.pair_fst_snd (by otype)])
  have hAs2_eq : Thm env Γc (.bvar 1 =ₒ S (pair (fst (sub (.bvar 1) (lit 1))) (snd (sub (.bvar 1) (lit 1))))) := by
    dsimp only [Γc] at hAs2_pos ⊢
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype)
      (by ointro_c hz; olift_c hAs2_pos; orw_ [hz] at hAs2_pos; exact Thm.exfalso (not_lt_zero Obj.zeroTy hAs2_pos) (by otype))
      (by ointro_c; ointro_c hS; orw_ [hS, sub_one_succ, Obj.pair_fst_snd (by otype)])
  -- Extract the last two conjuncts of `hst0`:
  have htail_eqs := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
    (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
    (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
    (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
    (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
    (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hst0))))))))))))))))
  have h1' := Thm.conjE1 (by otype) (by otype) htail_eqs
  have h2' := Thm.conjE2 (by otype) (by otype) htail_eqs
  orw_ [h1', h2'] at hst0
  refine Thm.conjI (by otype) (by otype) hst0 ?_
  unfold ValidTypeSpine
  refine Thm.exI (by otype) (by otype : Tm env Γc (snd (sub (.bvar 3) (lit 1)))) ?_
  onorm_c
  refine Thm.exI (by otype) (by otype : Tm env Γc (snd (sub (.bvar 1) (lit 1)))) ?_
  onorm_c
  have ht1 : Thm env Γc (nthExprT zero (snd (sub (.bvar 3) (lit 1))) zero =ₒ instT (snd (div 7 A1.lift.lift.lift.lift)) a1.lift.lift.lift.lift zero) := by
    orw_ [hAs1_eq, nthExprT_succ_cons] at h1'; exact h1'
  have ht2 : Thm env Γc (nthExprT zero (snd (sub (.bvar 1) (lit 1))) zero =ₒ instT (snd (div 7 A2.lift.lift.lift.lift)) a2.lift.lift.lift.lift zero) := by
    orw_ [hAs2_eq, nthExprT_succ_cons] at h2'; exact h2'
  refine Thm.conjI (by otype) (by otype) ht1 (Thm.conjI (by otype) (by otype) ht2 ?_)
  dsimp only [Γc] at hAs1_eq hAs2_eq
  ointro_c; ointro_c hlt
  olift_c hall; olift_c hall; olift_c hAs1_eq; olift_c hAs1_eq; olift_c hAs2_eq; olift_c hAs2_eq
  let Γc2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlt
  have hltS : Thm env Γc2 (S (.bvar 1) <ₒ lenListT (S (pair (pair a1.lift.lift.lift.lift.lift.lift a2.lift.lift.lift.lift.lift.lift) sp.lift.lift.lift.lift.lift.lift))) := by
    orw_ [lenListT_cons]; exact succ_le_succ (STy (by otype)) (by otype) hlt
  have sS0 := Thm.allE hall (STy (by otype : Tm env Γc2 (.bvar 1))); onorm_c at sS0
  have sS := sS0.mp hltS
  orw_ [nthExprT_succ_cons] at sS
  orw_ [hAs1_eq, nthExprT_succ_cons, nthExprT_succ_cons] at sS
  orw_ [hAs2_eq, nthExprT_succ_cons, nthExprT_succ_cons] at sS
  exact sS

theorem FamDomsOK_lift {m Δ Δ' A st st' : VExpr}
    (hm : Tm env Γ m) (hΔ : Tm env Γ Δ) (hΔ' : Tm env Γ Δ') (hA : Tm env Γ A)
    (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hctx : Thm env Γ (CtxExtRel m Δ Δ')) (hlst : Thm env Γ (LiftStRel m st st'))
    (hf : Thm env Γ (FamDomsOK Δ A st)) :
    Thm env Γ (FamDomsOK Δ' (liftT m A zero) st') := by
  unfold FamDomsOK at hf ⊢
  ointro_c; ointro_c; ointro_c; ointro_c hctxh2; ointro_c hlst2
  olift_c hf; olift_c hf; olift_c hf; olift_c hf; olift_c hf
  olift_c hctx; olift_c hctx; olift_c hctx; olift_c hctx; olift_c hctx
  olift_c hlst; olift_c hlst; olift_c hlst; olift_c hlst; olift_c hlst
  olift_c hctxh2
  have hctx2 := Thm.conjE1 (by otype) (by otype) hctxh2
  have hch2 := Thm.conjE2 (by otype) (by otype) hctxh2
  have hct := CtxExtRel_trans (by otype) (by otype) (by otype) (by otype) (by otype) hctx hctx2
  have hst_t := LiftStRel_trans (by otype) (by otype) (by otype) (by otype) (by otype) hlst hlst2
  have s := Thm.allE (Thm.allE (Thm.allE hf (by otype : Tm env _ (add (.bvar 4) m.lift.lift.lift.lift.lift)))
    (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))
  onorm_c at s
  have hd := (s.mp (Thm.conjI (by otype) (by otype) hct hch2)).mp hst_t
  orw_ [← liftT_add_zero (by otype) (by otype) (by otype)] at hd; exact hd

theorem FamDomsOK_sort {Δ u st : VExpr} (hΔ : Tm env Γ Δ) (hu : Tm env Γ u) (hst : Tm env Γ st) :
    Thm env Γ (FamDomsOK Δ (sortE u) st) := by
  unfold FamDomsOK DomWellTyped
  ointro_c; ointro_c; ointro_c; ointro_c _hc; ointro_c _hl; ointro_c; ointro_c hsp; ointro_c; ointro_c; ointro_c heq
  olift_c hsp; olift_c hsp; olift_c hsp
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) heq
  have hls : Thm env Γc (liftT (.bvar 9) (sortE u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero =ₒ
      sortE u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) := by
    unfold sortE tagT; exact liftT_sort (by otype) (by otype) Obj.zeroTy
  orw_ [hls] at hsp; orw_ [hls] at heq
  refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
  · ointro_c hz; olift_c heq
    orw_ [hz, instSpineLeftT_zero] at heq
    have hm := Thm.congr (f := mod 7 (.bvar 0)) (by otype) (by otype) (by otype) heq
    onorm_c at hm
    unfold sortE piE at hm
    orw_ [mod_tag (by decide) (by otype) (litTy 1) (lit_lt (by decide)),
      mod_tag (by decide) (by otype) (litTy 5) (lit_lt (by decide))] at hm
    exact Thm.exfalso ((lit_ne (i := 1) (j := 5) (by decide)).mp hm) (by otype)
  · ointro_c; ointro_c hS; olift_c hsp
    orw_ [hS, ← Obj.pair_fst_snd (by otype : Tm env _ (.bvar 1)),
      ← Obj.pair_fst_snd (by otype : Tm env _ (fst (.bvar 1)))] at hsp
    have hst := Thm.conjE1 (by otype) (by otype) (ValidTypeSpine_tail (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hsp)
    have hpi := Thm.conjE1 (by otype) (by otype) hst
    have hm := Thm.congr (f := mod 7 (.bvar 0)) (by otype) (by otype) (by otype) hpi
    onorm_c at hm
    unfold sortE piE at hm
    orw_ [mod_tag (by decide) (by otype) (litTy 1) (lit_lt (by decide)),
      mod_tag (by decide) (by otype) (litTy 5) (lit_lt (by decide))] at hm
    exact Thm.exfalso ((lit_ne (i := 1) (j := 5) (by decide)).mp hm) (by otype)

theorem FamDomsOK_motiveTyT {Δ u st : VExpr} (hΔ : Tm env Γ Δ) (hu : Tm env Γ u) (hst : Tm env Γ st) :
    Thm env Γ (FamDomsOK Δ (motiveTyT u) st) := by
  unfold FamDomsOK DomWellTyped
  ointro_c; ointro_c; ointro_c; ointro_c hch; ointro_c _hl; ointro_c; ointro_c hsp; ointro_c; ointro_c; ointro_c heq
  olift_c hsp; olift_c hsp; olift_c hsp; olift_c hch
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) heq
  have hlm : Thm env Γc (liftT (.bvar 9) (motiveTyT u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero =ₒ
      motiveTyT u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) :=
    liftT_motiveTyT (by otype : Tm env Γc (.bvar 9)) (by otype) Obj.zeroTy
  orw_ [hlm] at hsp; orw_ [hlm] at heq
  refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
  · ointro_c hz; olift_c heq
    let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
    orw_ [hz, instSpineLeftT_zero] at heq
    have hm_eq : Thm env Γc1 (motiveTyT u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift =ₒ
        piE (numT (encExpr nat)) (sortE u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) :=
      Thm.refl (by otype)
    orw_ [hm_eq] at heq
    have hDeq := (piE_inj (by otype) (by otype) (by otype) (by otype) heq).1
    have hflN : Thm env Γc1 (flevelT (numT (encExpr nat)) (stγ (.bvar 8)) =ₒ lit 2) := by
      have h := flevelT_of_expr nat [] (by simp [nat, VExpr.ClosedN]) (by simp [nat, ConstLevelsWF]) (by otype : Tm env Γc1 (stγ (.bvar 8)))
      simpa [consLits, Friedman.flevel, nat] using h
    have hkrN : Thm env Γc1 (krT (numT (encExpr nat)) (.bvar 8) =ₒ natCode) := by
      have hc : Thm env Γc1 (numT (encExpr nat) =ₒ constE (numT (encName ``Nat)) (numT (encList encLevel []))) := by
        unfold nat; exact numT_enc_const ``Nat []
      have hne : Thm env Γc1 (zero <ₒ eqzT (numT (encName ``Nat)) (numT (encName ``Nat.rec))) :=
        eqzT_pos_of_ne (numTTy _) (numTTy _) (Bimodal.numT_ne (by decide : encName ``Nat ≠ encName ``Nat.rec))
      unfold natCode; orw_ [hc, krT_const, ← hc, hflN]
      rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]
    have hdomN : Thm env Γc1 (domT (numT (encExpr nat)) (.bvar 8) =ₒ natCode) := by
      orw_ [domT_of_flevel_ge2 (by otype) (by otype) (by orw_ [hflN]; exact le_refl (litTy 2)), hkrN]
    refine Thm.conjI (by otype) (by otype) (by orw_ [← hDeq, hflN]; exact lit_le (by decide : 1 ≤ 2))
      (Thm.conjI (by otype) (by otype) (by orw_ [← hDeq, hflN]; exact le_refl (litTy 2)) ?_)
    refine Thm.exI (by otype) lvl1CodeTy ?_; onorm_c
    refine Thm.conjI (by otype) (by otype) le1T_lvl1 ?_
    dsimp only [Γc1] at hdomN
    olift_c hDeq; olift_c hdomN
    orw_ [← hDeq, hdomN]; exact BDeriv_natCode_ty (by otype)
  · ointro_c; ointro_c hS; olift_c hsp; olift_c heq; olift_c hch
    let Γc2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
    have hpS : Thm env Γc2 (.bvar 6 =ₒ S (pair (pair (fst (fst (.bvar 1))) (snd (fst (.bvar 1)))) (snd (.bvar 1)))) := by
      orw_ [Obj.pair_fst_snd (by otype : Tm env Γc2 (fst (.bvar 1))), Obj.pair_fst_snd (by otype : Tm env Γc2 (.bvar 1)), hS]
    orw_ [hpS] at hsp; orw_ [hpS] at heq
    have hm_eq : Thm env Γc2 (motiveTyT u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift =ₒ
        piE (numT (encExpr nat)) (sortE u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) :=
      Thm.refl (by otype)
    have hsp_eq := instSpineLeftT_cons_pi (by otype : Tm env Γc2 (numT (encExpr nat)))
      (sortETy (by otype : Tm env Γc2 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
      (by otype : Tm env Γc2 (fst (fst (.bvar 1)))) (by otype : Tm env Γc2 (snd (fst (.bvar 1)))) (by otype : Tm env Γc2 (snd (.bvar 1)))
    have his_eq := instT_sort (by otype : Tm env Γc2 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
      (by otype : Tm env Γc2 (fst (fst (.bvar 1)))) Obj.zeroTy
    change Thm env Γc2 (instT (sortE _) _ _ =ₒ sortE _) at his_eq
    orw_ [hm_eq, hsp_eq, his_eq] at heq
    have htail := Thm.conjE2 (by otype) (by otype) (ValidTypeSpine_tail (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hsp)
    have hdiv := div_tag (env := env) (Γ := Γc2) (k := 7) (by decide) (by otype : Tm env Γc2 (pair (numT (encExpr nat)) (sortE u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (litTy 5) (lit_lt (by decide))
    have hdiv' : Thm env Γc2 (div 7 (motiveTyT u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) =ₒ
        pair (numT (encExpr nat)) (sortE u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) := hdiv
    have his2 := instT_sort (by otype : Tm env Γc2 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
      (by otype : Tm env Γc2 (snd (fst (.bvar 1)))) Obj.zeroTy
    change Thm env Γc2 (instT (sortE _) _ _ =ₒ sortE _) at his2
    orw_ [hdiv', snd_pair, his_eq, his2] at htail
    have hfs := FamDomsOK_sort (by otype : Tm env Γc2 (.bvar 10)) (by otype : Tm env Γc2 u.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc2 (.bvar 9))
    unfold FamDomsOK DomWellTyped at hfs
    have s := Thm.allE (Thm.allE (Thm.allE hfs Obj.zeroTy) (by otype : Tm env Γc2 (.bvar 10))) (by otype : Tm env Γc2 (.bvar 9))
    onorm_c at s
    have hd := (s.mp (Thm.conjI (by otype) (by otype) (CtxExtRel_zero (by otype)) (Thm.conjE2 (by otype) (by otype) hch))).mp (LiftStRel_zero (by otype))
    orw_ [liftT_zero_n] at hd
    have s1 := Thm.allE hd (by otype : Tm env Γc2 (snd (.bvar 1))); onorm_c at s1
    have s2 := Thm.allE (Thm.allE (s1.mp htail) (by otype : Tm env Γc2 (.bvar 4))) (by otype : Tm env Γc2 (.bvar 3))
    onorm_c at s2; exact s2.mp heq

theorem FamDomsOK_head_pi {Δ D B st : VExpr}
    (hΔ : Tm env Γ Δ) (hD : Tm env Γ D) (hB : Tm env Γ B) (hst : Tm env Γ st)
    (hch : Thm env Γ (CtxHygieneT Δ))
    (hf : Thm env Γ (FamDomsOK Δ (piE D B) st)) :
    Thm env Γ (lit 1 ≤ₒ flevelT D (stγ st)) ∧
    Thm env Γ (flevelT D (stγ st) ≤ₒ lit 2) ∧
    Thm env Γ (∃ₒ uD, le1T uD =ₒ zero ∧ₒ BDeriv natT Δ.lift (domT D.lift st.lift) (domT D.lift st.lift) (sortE uD)) := by
  unfold FamDomsOK at hf
  have s := Thm.allE (Thm.allE (Thm.allE hf Obj.zeroTy) hΔ) hst; onorm_c at s
  have hd := (s.mp (Thm.conjI (by otype) (by otype) (CtxExtRel_zero hΔ) hch)).mp (LiftStRel_zero hst)
  orw_ [liftT_zero_n (piETy hD hB) Obj.zeroTy] at hd
  unfold DomWellTyped at hd
  have s0 := Thm.allE hd Obj.zeroTy; onorm_c at s0
  have s1 := Thm.allE (Thm.allE (s0.mp (ValidTypeSpine_zero hΔ (piETy hD hB) (piETy hD hB) hst hst)) hD) hB
  onorm_c at s1
  have hres := s1.mp (instSpineLeftT_zero (piETy hD hB))
  exact ⟨Thm.conjE1 (by otype) (by otype) hres,
    Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hres),
    Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hres)⟩

private theorem instT_liftT_succ_bvar {m B : VExpr} (hm : Tm env Γ m) (hB : Tm env Γ B) :
    Thm env Γ (instT (liftT (add m (lit 1)) B (lit 1)) (bvarE m) zero =ₒ liftT m B zero) := by
  have hb0 := Thm.allE (Thm.allE (instT_liftT_bvar0 (env := env)).weak0 hB) Obj.zeroTy
  onorm_c at hb0; unfold bvarE tagT
  rw [show S zero = lit 1 from rfl] at hb0
  have hli := liftT_instT_m hm (by otype : Tm env Γ (liftT (lit 1) B (lit 1))) (by otype : Tm env Γ (add (mul (lit 7) zero) zero))
    Obj.zeroTy Obj.zeroTy (zero_le Obj.zeroTy)
  orw_ [sub_zero Obj.zeroTy, hb0] at hli
  have hlb : Thm env Γ (liftT m (add (mul (lit 7) zero) zero) zero =ₒ add (mul (lit 7) m) zero) := by
    orw_ [add_zero, add_zero, liftT_bvar_ge hm Obj.zeroTy Obj.zeroTy (zero_le Obj.zeroTy), add_zero]
  have hll : Thm env Γ (liftT m (liftT (lit 1) B (lit 1)) (lit 1) =ₒ liftT (add m (lit 1)) B (lit 1)) :=
    liftT_m_liftT1_absorb hm hB (litTy 1)
  rw [show S zero = lit 1 from rfl] at hli
  orw_ [← hll, ← hlb, ← hli]

theorem FamDomsOK_step_pi {Δ D B st : VExpr}
    (hΔ : Tm env Γ Δ) (hD : Tm env Γ D) (hB : Tm env Γ B) (hst : Tm env Γ st)
    (hch : Thm env Γ (CtxHygieneT Δ))
    (hDns : Thm env Γ (NoLargeSortT D =ₒ zero))
    (hf : Thm env Γ (FamDomsOK Δ (piE D B) st)) :
    Thm env Γ (FamDomsOK (S (pair (domT D st) Δ)) B (extSt D st)) := by
  obtain ⟨hDge1, hDle2, hDty⟩ := FamDomsOK_head_pi hΔ hD hB hst hch hf
  unfold FamDomsOK at hf ⊢
  ointro_c; ointro_c; ointro_c; ointro_c hctxh'; ointro_c hlst'
  olift_c hf; olift_c hf; olift_c hf; olift_c hf; olift_c hf
  olift_c hDns; olift_c hDns; olift_c hDns; olift_c hDns; olift_c hDns
  olift_c hDge1; olift_c hDge1; olift_c hDge1; olift_c hDge1; olift_c hDge1
  olift_c hDle2; olift_c hDle2; olift_c hDle2; olift_c hDle2; olift_c hDle2
  olift_c hDty; olift_c hDty; olift_c hDty; olift_c hDty; olift_c hDty
  olift_c hctxh'
  -- ctx: 0:hlst', 1:hctxh', 2:st', 3:Δ', 4:m
  have hctx' := Thm.conjE1 (by otype) (by otype) hctxh'
  have hch' := Thm.conjE2 (by otype) (by otype) hctxh'
  have hctx_all := CtxExtRel_trans (litTy 1) (by otype) (by otype) (by otype) (by otype)
    (CtxExtRel_cons (by otype) (by otype)) hctx'
  have hlst_all := LiftStRel_trans (litTy 1) (by otype) (by otype) (by otype) (by otype)
    (LiftStRel_ext (by otype) (by otype)) hlst'
  have s := Thm.allE (Thm.allE (Thm.allE hf (by otype : Tm env _ (add (.bvar 4) (lit 1))))
    (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))
  onorm_c at s
  let Γc0 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlst'
  have hdom_all := (s.mp (Thm.conjI (by otype) (by otype) hctx_all hch')).mp hlst_all
  have hpi_lift : Thm env Γc0 (liftT (add (.bvar 4) (lit 1)) (piE D.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift) zero =ₒ
      piE (liftT (add (.bvar 4) (lit 1)) D.lift.lift.lift.lift.lift zero) (liftT (add (.bvar 4) (lit 1)) B.lift.lift.lift.lift.lift (lit 1))) := by
    unfold piE tagT; exact liftT_forallE (by otype) (by otype) (by otype) Obj.zeroTy
  have hstep : Thm env Γc0 (ValidTypeStep (.bvar 3)
      (piE (liftT (add (.bvar 4) (lit 1)) D.lift.lift.lift.lift.lift zero) (liftT (add (.bvar 4) (lit 1)) B.lift.lift.lift.lift.lift (lit 1)))
      (piE (liftT (add (.bvar 4) (lit 1)) D.lift.lift.lift.lift.lift zero) (liftT (add (.bvar 4) (lit 1)) B.lift.lift.lift.lift.lift (lit 1)))
      (bvarE (.bvar 4)) (bvarE (.bvar 4)) (.bvar 2) (.bvar 2)
      (instT (liftT (add (.bvar 4) (lit 1)) B.lift.lift.lift.lift.lift (lit 1)) (bvarE (.bvar 4)) zero)
      (instT (liftT (add (.bvar 4) (lit 1)) B.lift.lift.lift.lift.lift (lit 1)) (bvarE (.bvar 4)) zero)) := by
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hlst'
    have hdiv := div_tag (env := env) (Γ := Γc) (k := 7) (by decide)
      (by otype : Tm env Γc (pair (liftT (add (.bvar 4) (lit 1)) D.lift.lift.lift.lift.lift zero)
        (liftT (add (.bvar 4) (lit 1)) B.lift.lift.lift.lift.lift (lit 1)))) (litTy 5) (lit_lt (by decide))
    have hflD : Thm env Γc (flevelT (liftT (add (.bvar 4) (lit 1)) D.lift.lift.lift.lift.lift zero) (stγ (.bvar 2)) =ₒ
        flevelT D.lift.lift.lift.lift.lift (stγ st.lift.lift.lift.lift.lift)) :=
      LiftStRel_flevel (by otype) (by otype) (by otype) (by otype) hlst_all
    have hbm_eq : Thm env Γc (bvarE (.bvar 4) =ₒ liftT (.bvar 4) (bvarE zero) zero) := by
      orw_ [liftT_bvarE_ge (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (by otype)]
    have hfl_b0 : Thm env Γc (flevelT (bvarE zero) (stγ (extSt D.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift)) =ₒ
        sub (flevelT D.lift.lift.lift.lift.lift (stγ st.lift.lift.lift.lift.lift)) (lit 1)) := by
      unfold bvarE extSt tagT; rw [lit_zero]; orw_ [add_zero, stγ_pack, flevelT_bvar0, nthLvlT_zero_cons]
    have hfl_bm : Thm env Γc (flevelT (bvarE (.bvar 4)) (stγ (.bvar 2)) =ₒ
        sub (flevelT (liftT (add (.bvar 4) (lit 1)) D.lift.lift.lift.lift.lift zero) (stγ (.bvar 2))) (lit 1)) := by
      orw_ [hbm_eq, LiftStRel_flevel (by otype) (by otype) (by otype) (by otype) hlst', hfl_b0, hflD]
    have hkr_b0 : Thm env Γc (krT (bvarE zero) (extSt D.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift) =ₒ
        ifzT (sub (flevelT D.lift.lift.lift.lift.lift (stγ st.lift.lift.lift.lift.lift)) (lit 1)) trueIT (bvarE zero)) := by
      unfold extSt; orw_ [krT_bvar Obj.zeroTy (by otype), stγ_pack, stK_pack, stSh_pack, nthLvlT_zero_cons, nthBvarT_zero_cons]
    have hkr_bm : Thm env Γc (krT (bvarE (.bvar 4)) (.bvar 2) =ₒ
        liftT (.bvar 4) (ifzT (sub (flevelT D.lift.lift.lift.lift.lift (stγ st.lift.lift.lift.lift.lift)) (lit 1)) trueIT (bvarE zero)) zero) := by
      orw_ [hbm_eq, LiftStRel_kr (by otype) (by otype) (by otype) (by otype) hlst', hkr_b0]
    have hhyg_bm : Thm env Γc (HygieneT (krT (bvarE (.bvar 4)) (.bvar 2)) =ₒ zero) := by
      orw_ [hkr_bm, HygieneT_liftT (by otype) (by otype) Obj.zeroTy]
      dsimp only [Γc]
      refine cases_zero_succ (by otype : Tm env _ (sub (flevelT D.lift.lift.lift.lift.lift (stγ st.lift.lift.lift.lift.lift)) (lit 1))) (by otype) ?_ ?_
      · ointro_c hz; orw_ [hz, ifzT_zero]; exact HygieneT_trueIT
      · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]; unfold bvarE; exact HygieneT_bvar Obj.zeroTy
    have hbd_bm : Thm env Γc (BDeriv natT (.bvar 3) (krT (bvarE (.bvar 4)) (.bvar 2)) (krT (bvarE (.bvar 4)) (.bvar 2))
        (domT (liftT (add (.bvar 4) (lit 1)) D.lift.lift.lift.lift.lift zero) (.bvar 2))) := by
      have hdom_eq : Thm env Γc (domT (liftT (add (.bvar 4) (lit 1)) D.lift.lift.lift.lift.lift zero) (.bvar 2) =ₒ
          liftT (.bvar 4) (liftT (lit 1) (domT D.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift) zero) zero) := by
        orw_ [LiftStRel_domT (by otype) (by otype) (by otype) (by otype) hlst_all, liftT_add_zero]
      orw_ [hkr_bm, hdom_eq]
      dsimp only [Γc] at hctx' ⊢
      refine cases_zero_succ (by otype : Tm env _ (sub (flevelT D.lift.lift.lift.lift.lift (stγ st.lift.lift.lift.lift.lift)) (lit 1))) (by otype) ?_ ?_
      · ointro_c hz; olift_c hctx'; orw_ [hz, ifzT_zero]
        let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
        have hdom1 : Thm env Γc1 (domT D.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift =ₒ trueST) := by
          unfold domT; orw_ [hz, ifzT_zero]
        orw_ [hdom1, liftT_trueIT, liftT_trueST, liftT_trueST]
        exact BDeriv_trueI_ty (by otype)
      · ointro_c; ointro_c hS; olift_c hctx'; olift_c hctx'; orw_ [hS, ifzT_succ]
        let Γc2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
        have hdomD2 : Tm env Γc2 (domT D.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift) := by otype
        have hΔ2 : Tm env Γc2 Δ.lift.lift.lift.lift.lift.lift.lift := by otype
        have hb0 : Thm env Γc2 (BDeriv natT (S (pair (domT D.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift) Δ.lift.lift.lift.lift.lift.lift.lift))
            (bvarE zero) (bvarE zero) (liftT (lit 1) (domT D.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift) zero)) :=
          bbvar (lookT_cons_zero hdomD2 hΔ2)
        exact CtxExtRel_apply (by otype : Tm env Γc2 (.bvar 6)) (STy (pairTy hdomD2 hΔ2))
          (by otype : Tm env Γc2 (.bvar 5)) (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy)
          (by otype : Tm env Γc2 (liftT (lit 1) (domT D.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift) zero)) hctx' hb0
    have hDty' : Thm env Γc (∃ₒ u, le1T u =ₒ zero ∧ₒ
        BDeriv natT (.bvar 4) (domT (liftT (add (.bvar 5) (lit 1)) D.lift.lift.lift.lift.lift.lift zero) (.bvar 3))
          (domT (liftT (add (.bvar 5) (lit 1)) D.lift.lift.lift.lift.lift.lift zero) (.bvar 3)) (sortE u)) := by
      dsimp only [Γc] at hDty hctx_all hlst_all ⊢
      refine Thm.exEHT (by otype) (by otype) hDty (fun _ hu => ?_)
      onorm_c at hu ⊢
      olift_c hctx_all; olift_c hctx_all; olift_c hlst_all; olift_c hlst_all
      let Γc2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hu
      refine Thm.exI (by otype) (by otype : Tm env Γc2 (.bvar 1)) ?_; onorm_c
      refine Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hu) ?_
      have hm2 : Tm env Γc2 (add (.bvar 6) (lit 1)) := by otype
      have hD2 : Tm env Γc2 D.lift.lift.lift.lift.lift.lift.lift := by otype
      have hst2 : Tm env Γc2 st.lift.lift.lift.lift.lift.lift.lift := by otype
      have hd := CtxExtRel_apply hm2 (by otype : Tm env Γc2 Δ.lift.lift.lift.lift.lift.lift.lift)
        (by otype : Tm env Γc2 (.bvar 5)) (domTTy hD2 hst2) (domTTy hD2 hst2)
        (sortETy (by otype : Tm env Γc2 (.bvar 1))) hctx_all (Thm.conjE2 (by otype) (by otype) hu)
      have hds := LiftStRel_domT hm2 hst2 (by otype : Tm env Γc2 (.bvar 4)) hD2 hlst_all
      have hls : Thm env Γc2 (liftT (add (.bvar 6) (lit 1)) (sortE (.bvar 1)) zero =ₒ sortE (.bvar 1)) := by
        unfold sortE tagT; exact liftT_sort hm2 (by otype : Tm env Γc2 (.bvar 1)) Obj.zeroTy
      orw_ [← hds, hls] at hd; exact hd
    unfold ValidTypeStep; unfold piE at hdiv ⊢
    orw_ [hdiv, fst_pair, snd_pair]
    refine Thm.conjI (by otype) (by otype) (Thm.refl (by otype))
      (Thm.conjI (by otype) (by otype) (Thm.refl (by otype))
      (Thm.conjI (by otype) (by otype) (by orw_ [NoLargeSortT_liftT (by otype) (by otype) Obj.zeroTy]; exact hDns)
      (Thm.conjI (by otype) (by otype) (by orw_ [NoLargeSortT_liftT (by otype) (by otype) Obj.zeroTy]; exact hDns)
      (Thm.conjI (by otype) (by otype) (Thm.refl (by otype))
      (Thm.conjI (by otype) (by otype) (by orw_ [hflD]; exact hDge1)
      (Thm.conjI (by otype) (by otype) (by orw_ [hflD]; exact hDle2)
      (Thm.conjI (by otype) (by otype) (by unfold bvarE; exact NoLargeSortT_bvar (by otype))
      (Thm.conjI (by otype) (by otype) (by unfold bvarE; exact NoLargeSortT_bvar (by otype))
      (Thm.conjI (by otype) (by otype) hfl_bm
      (Thm.conjI (by otype) (by otype) hfl_bm
      (Thm.conjI (by otype) (by otype) (AppCompatAll_of_mod_ne4 (by otype) (mod7_bvar_ne4 (by otype)))
      (Thm.conjI (by otype) (by otype) (AppCompatAll_of_mod_ne4 (by otype) (mod7_bvar_ne4 (by otype)))
      (Thm.conjI (by otype) (by otype) hhyg_bm
      (Thm.conjI (by otype) (by otype) hhyg_bm
      (Thm.conjI (by otype) (by otype) hDty'
      (Thm.conjI (by otype) (by otype) hbd_bm
      (Thm.conjI (by otype) (by otype) (Thm.refl (by otype)) (Thm.refl (by otype)))))))))))))))))))
  unfold DomWellTyped at hdom_all ⊢
  dsimp only [Γc0] at hpi_lift hstep
  ointro_c; ointro_c hsp; ointro_c; ointro_c; ointro_c heq
  olift_c hdom_all; olift_c hdom_all; olift_c hdom_all; olift_c hdom_all; olift_c hdom_all
  olift_c hpi_lift; olift_c hpi_lift; olift_c hpi_lift; olift_c hpi_lift; olift_c hpi_lift
  olift_c hstep; olift_c hstep; olift_c hstep; olift_c hstep; olift_c hstep
  olift_c hsp; olift_c hsp; olift_c hsp
  let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) heq
  have hB_eq := instT_liftT_succ_bvar (by otype : Tm env Γc1 (.bvar 9)) (by otype : Tm env Γc1 B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
  orw_ [← hB_eq] at hsp; orw_ [← hB_eq] at heq
  have hv_all := ValidTypeSpine_cons (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hstep hsp
  orw_ [← hpi_lift] at hv_all
  have s0 := Thm.allE hdom_all (by otype : Tm env _ (S (pair (pair (bvarE (.bvar 9)) (bvarE (.bvar 9))) (.bvar 4))))
  onorm_c at s0
  have s1 := Thm.allE (Thm.allE (s0.mp hv_all) (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))
  onorm_c at s1
  orw_ [hpi_lift, instSpineLeftT_cons_pi] at s1
  exact s1.mp heq

theorem FamDomsOK_inst_small {Δ D B a st : VExpr}
    (hΔ : Tm env Γ Δ) (hD : Tm env Γ D) (hB : Tm env Γ B) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hch : Thm env Γ (CtxHygieneT Δ))
    (hDns : Thm env Γ (NoLargeSortT D =ₒ zero))
    (hans : Thm env Γ (NoLargeSortT a =ₒ zero))
    (hafl : Thm env Γ (flevelT a (stγ st) =ₒ sub (flevelT D (stγ st)) (lit 1)))
    (haac : Thm env Γ (AppCompatAll a))
    (hahyg : Thm env Γ (HygieneT (krT a st) =ₒ zero))
    (habd : Thm env Γ (BDeriv natT Δ (krT a st) (krT a st) (domT D st)))
    (hf : Thm env Γ (FamDomsOK Δ (piE D B) st)) :
    Thm env Γ (FamDomsOK Δ (instT B a zero) st) := by
  obtain ⟨hDge1, hDle2, hDty⟩ := FamDomsOK_head_pi hΔ hD hB hst hch hf
  unfold FamDomsOK at hf ⊢
  ointro_c; ointro_c; ointro_c; ointro_c hctxh; ointro_c hlst
  olift_c hf; olift_c hf; olift_c hf; olift_c hf; olift_c hf
  olift_c hDns; olift_c hDns; olift_c hDns; olift_c hDns; olift_c hDns
  olift_c hans; olift_c hans; olift_c hans; olift_c hans; olift_c hans
  olift_c hafl; olift_c hafl; olift_c hafl; olift_c hafl; olift_c hafl
  olift_c haac; olift_c haac; olift_c haac; olift_c haac; olift_c haac
  olift_c hahyg; olift_c hahyg; olift_c hahyg; olift_c hahyg; olift_c hahyg
  olift_c habd; olift_c habd; olift_c habd; olift_c habd; olift_c habd
  olift_c hDge1; olift_c hDge1; olift_c hDge1; olift_c hDge1; olift_c hDge1
  olift_c hDle2; olift_c hDle2; olift_c hDle2; olift_c hDle2; olift_c hDle2
  olift_c hDty; olift_c hDty; olift_c hDty; olift_c hDty; olift_c hDty
  olift_c hctxh
  have hctx := Thm.conjE1 (by otype) (by otype) hctxh
  have s := Thm.allE (Thm.allE (Thm.allE hf (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))
  onorm_c at s
  let Γc0 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlst
  have hdom_all := (s.mp hctxh).mp hlst
  have hpi_lift : Thm env Γc0 (liftT (.bvar 4) (piE D.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift) zero =ₒ
      piE (liftT (.bvar 4) D.lift.lift.lift.lift.lift zero) (liftT (.bvar 4) B.lift.lift.lift.lift.lift (lit 1))) := by
    unfold piE tagT; exact liftT_forallE (by otype) (by otype) (by otype) Obj.zeroTy
  have hinst_lift : Thm env Γc0 (liftT (.bvar 4) (instT B.lift.lift.lift.lift.lift a.lift.lift.lift.lift.lift zero) zero =ₒ
      instT (liftT (.bvar 4) B.lift.lift.lift.lift.lift (lit 1)) (liftT (.bvar 4) a.lift.lift.lift.lift.lift zero) zero) := by
    have h := liftT_instT_m (by otype : Tm env Γc0 (.bvar 4)) (by otype : Tm env Γc0 B.lift.lift.lift.lift.lift)
      (by otype : Tm env Γc0 a.lift.lift.lift.lift.lift) Obj.zeroTy Obj.zeroTy (zero_le Obj.zeroTy)
    orw_ [sub_zero Obj.zeroTy] at h; exact h
  have hstep : Thm env Γc0 (ValidTypeStep (.bvar 3)
      (piE (liftT (.bvar 4) D.lift.lift.lift.lift.lift zero) (liftT (.bvar 4) B.lift.lift.lift.lift.lift (lit 1)))
      (piE (liftT (.bvar 4) D.lift.lift.lift.lift.lift zero) (liftT (.bvar 4) B.lift.lift.lift.lift.lift (lit 1)))
      (liftT (.bvar 4) a.lift.lift.lift.lift.lift zero) (liftT (.bvar 4) a.lift.lift.lift.lift.lift zero)
      (.bvar 2) (.bvar 2)
      (instT (liftT (.bvar 4) B.lift.lift.lift.lift.lift (lit 1)) (liftT (.bvar 4) a.lift.lift.lift.lift.lift zero) zero)
      (instT (liftT (.bvar 4) B.lift.lift.lift.lift.lift (lit 1)) (liftT (.bvar 4) a.lift.lift.lift.lift.lift zero) zero)) := by
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hlst
    have hdiv := div_tag (env := env) (Γ := Γc) (k := 7) (by decide)
      (by otype : Tm env Γc (pair (liftT (.bvar 4) D.lift.lift.lift.lift.lift zero) (liftT (.bvar 4) B.lift.lift.lift.lift.lift (lit 1))))
      (litTy 5) (lit_lt (by decide))
    have hflD := LiftStRel_flevel (by otype) (by otype) (by otype) (by otype : Tm env Γc D.lift.lift.lift.lift.lift) hlst
    have hfla := LiftStRel_flevel (by otype) (by otype) (by otype) (by otype : Tm env Γc a.lift.lift.lift.lift.lift) hlst
    have hkra := LiftStRel_kr (by otype) (by otype) (by otype) (by otype : Tm env Γc a.lift.lift.lift.lift.lift) hlst
    have hdomD := LiftStRel_domT (by otype) (by otype) (by otype) (by otype : Tm env Γc D.lift.lift.lift.lift.lift) hlst
    have hbd_a : Thm env Γc (BDeriv natT (.bvar 3) (krT (liftT (.bvar 4) a.lift.lift.lift.lift.lift zero) (.bvar 2))
        (krT (liftT (.bvar 4) a.lift.lift.lift.lift.lift zero) (.bvar 2))
        (domT (liftT (.bvar 4) D.lift.lift.lift.lift.lift zero) (.bvar 2))) := by
      have hd := CtxExtRel_apply (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hctx habd
      orw_ [← hkra, ← hdomD] at hd; exact hd
    have hDty' : Thm env Γc (∃ₒ u, le1T u =ₒ zero ∧ₒ
        BDeriv natT (.bvar 4) (domT (liftT (.bvar 5) D.lift.lift.lift.lift.lift.lift zero) (.bvar 3))
          (domT (liftT (.bvar 5) D.lift.lift.lift.lift.lift.lift zero) (.bvar 3)) (sortE u)) := by
      dsimp only [Γc] at hDty hctx hlst ⊢
      refine Thm.exEHT (by otype) (by otype) hDty (fun _ hu => ?_)
      onorm_c at hu ⊢
      olift_c hctx; olift_c hctx; olift_c hlst; olift_c hlst
      let Γc2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hu
      refine Thm.exI (by otype) (by otype : Tm env Γc2 (.bvar 1)) ?_; onorm_c
      refine Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hu) ?_
      have hm2 : Tm env Γc2 (.bvar 6) := by otype
      have hD2 : Tm env Γc2 D.lift.lift.lift.lift.lift.lift.lift := by otype
      have hst2 : Tm env Γc2 st.lift.lift.lift.lift.lift.lift.lift := by otype
      have hd := CtxExtRel_apply hm2 (by otype : Tm env Γc2 Δ.lift.lift.lift.lift.lift.lift.lift)
        (by otype : Tm env Γc2 (.bvar 5)) (domTTy hD2 hst2) (domTTy hD2 hst2)
        (sortETy (by otype : Tm env Γc2 (.bvar 1))) hctx (Thm.conjE2 (by otype) (by otype) hu)
      have hds := LiftStRel_domT hm2 hst2 (by otype : Tm env Γc2 (.bvar 4)) hD2 hlst
      have hls : Thm env Γc2 (liftT (.bvar 6) (sortE (.bvar 1)) zero =ₒ sortE (.bvar 1)) := by
        unfold sortE tagT; exact liftT_sort hm2 (by otype : Tm env Γc2 (.bvar 1)) Obj.zeroTy
      orw_ [← hds, hls] at hd; exact hd
    unfold ValidTypeStep; unfold piE at hdiv ⊢
    orw_ [hdiv, fst_pair, snd_pair]
    refine Thm.conjI (by otype) (by otype) (Thm.refl (by otype))
      (Thm.conjI (by otype) (by otype) (Thm.refl (by otype))
      (Thm.conjI (by otype) (by otype) (by orw_ [NoLargeSortT_liftT (by otype) (by otype) Obj.zeroTy]; exact hDns)
      (Thm.conjI (by otype) (by otype) (by orw_ [NoLargeSortT_liftT (by otype) (by otype) Obj.zeroTy]; exact hDns)
      (Thm.conjI (by otype) (by otype) (Thm.refl (by otype))
      (Thm.conjI (by otype) (by otype) (by orw_ [hflD]; exact hDge1)
      (Thm.conjI (by otype) (by otype) (by orw_ [hflD]; exact hDle2)
      (Thm.conjI (by otype) (by otype) (by orw_ [NoLargeSortT_liftT (by otype) (by otype) Obj.zeroTy]; exact hans)
      (Thm.conjI (by otype) (by otype) (by orw_ [NoLargeSortT_liftT (by otype) (by otype) Obj.zeroTy]; exact hans)
      (Thm.conjI (by otype) (by otype) (by orw_ [hfla, hflD]; exact hafl)
      (Thm.conjI (by otype) (by otype) (by orw_ [hfla, hflD]; exact hafl)
      (Thm.conjI (by otype) (by otype) (AppCompatAll_liftT (by otype) (by otype) haac)
      (Thm.conjI (by otype) (by otype) (AppCompatAll_liftT (by otype) (by otype) haac)
      (Thm.conjI (by otype) (by otype) (by orw_ [hkra, HygieneT_liftT (by otype) (by otype) Obj.zeroTy]; exact hahyg)
      (Thm.conjI (by otype) (by otype) (by orw_ [hkra, HygieneT_liftT (by otype) (by otype) Obj.zeroTy]; exact hahyg)
      (Thm.conjI (by otype) (by otype) hDty'
      (Thm.conjI (by otype) (by otype) hbd_a
      (Thm.conjI (by otype) (by otype) (Thm.refl (by otype)) (Thm.refl (by otype)))))))))))))))))))
  unfold DomWellTyped at hdom_all ⊢
  dsimp only [Γc0] at hpi_lift hinst_lift hstep
  ointro_c; ointro_c hsp; ointro_c; ointro_c; ointro_c heq
  olift_c hdom_all; olift_c hdom_all; olift_c hdom_all; olift_c hdom_all; olift_c hdom_all
  olift_c hpi_lift; olift_c hpi_lift; olift_c hpi_lift; olift_c hpi_lift; olift_c hpi_lift
  olift_c hinst_lift; olift_c hinst_lift; olift_c hinst_lift; olift_c hinst_lift; olift_c hinst_lift
  olift_c hstep; olift_c hstep; olift_c hstep; olift_c hstep; olift_c hstep
  olift_c hsp; olift_c hsp; olift_c hsp
  orw_ [hinst_lift] at hsp; orw_ [hinst_lift] at heq
  have hv_all := ValidTypeSpine_cons (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hstep hsp
  orw_ [← hpi_lift] at hv_all
  have s0 := Thm.allE hdom_all (by otype : Tm env _ (S (pair (pair (liftT (.bvar 9) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero)
    (liftT (.bvar 9) a.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero)) (.bvar 4))))
  onorm_c at s0
  have s1 := Thm.allE (Thm.allE (s0.mp hv_all) (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))
  onorm_c at s1
  orw_ [hpi_lift, instSpineLeftT_cons_pi] at s1
  exact s1.mp heq

/-! #### `BDeriv_rzFamTyT_defeq` -/

private theorem BDeriv_rzFamTyT_defeq_c :
    Thm env [] (∀ₒ A, ∀ₒ Δ, ∀ₒ st, ∀ₒ v, ∀ₒ K1, ∀ₒ K2,
      isLargeFamT A =ₒ zero →ₒ CtxHygieneT Δ →ₒ FamDomsOK Δ A st →ₒ
      le1T v =ₒ zero →ₒ BDeriv natT Δ K1 K2 (instL1T (krT A st) v) →ₒ
      ∃ₒ w, le1T w =ₒ zero ∧ₒ BDeriv natT Δ (rzFamTyT A st K1) (rzFamTyT A st K2) (sortE w)) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c
  ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
  ointro_c hlf; ointro_c hch; ointro_c hfd; ointro_c hlv; ointro_c hK
  -- ctx: 0:hK, 1:hlv, 2:hfd, 3:hch, 4:hlf, 5:K2, 6:K1, 7:v, 8:st, 9:Δ, 10:ih, 11:A
  ohave hlt : (mod 7 (.bvar 11) <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype))
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 11))) (by otype) hlt fun tg htg => ?_
  ointro_c htag; olift_c ih; olift_c hlf; olift_c hch; olift_c hfd; olift_c hlv; olift_c hK
  -- ctx: 0:htag, 1:hK, 2:hlv, 3:hfd, 4:hch, 5:hlf, 6:K2, 7:K1, 8:v, 9:st, 10:Δ, 11:ih, 12:A
  match tg, htg with
  | 0, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_bvar (by otype : Tm env Γc (.bvar 12)) htag
    orw_ [heq, bvarE_eq_mul7 (by otype), isLargeFamT_bvar_mul (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 1, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_sort (by otype : Tm env Γc (.bvar 12)) htag
    orw_ [heq] at hlf; orw_ [heq] at hK; orw_ [heq]
    orw_ [instL1T_krT_isLargeFamT_sort (by otype) (by otype) (by otype) hlf] at hK
    orw_ [rzFamTyT_sort (by otype) (by otype) (by otype), rzFamTyT_sort (by otype) (by otype) (by otype)]
    refine Thm.exI (by otype) (by otype : Tm env Γc (tagT 4 3 (pair (.bvar 8) lvlImax11Code))) ?_; onorm_c
    refine Thm.conjI (by otype) (by otype) (le1T_imax_of_le1 (by otype) lvlImax11CodeTy hlv le1T_lvlImax11) ?_
    have hpr := BDeriv_predTyCode_ty (by otype : Tm env Γc (S (pair (.bvar 7) (.bvar 10))))
    unfold piE sortE
    exact BDeriv.forallEDF (by otype) (by otype) lvlImax11CodeTy (by otype) (by otype) predTyCodeTy predTyCodeTy
      hlv le1T_lvlImax11 hK hpr
  | 2, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_const (by otype : Tm env Γc (.bvar 12)) htag
    orw_ [heq] at hlf; unfold constE at hlf; orw_ [isLargeFamT_const_p (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 3, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_app (by otype : Tm env Γc (.bvar 12)) htag
    orw_ [heq, isLargeFamT_app (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 4, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_lam (by otype : Tm env Γc (.bvar 12)) htag
    orw_ [heq, isLargeFamT_lam (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 5, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env Γc (.bvar 12)) htag
    have hBlt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv
    have heq := expr_decomp_pi (by otype : Tm env Γc (.bvar 12)) htag
    orw_ [heq] at hlf; orw_ [heq] at hfd; orw_ [heq] at hK; orw_ [heq]
    obtain ⟨_, _, hDty_ex⟩ := FamDomsOK_head_pi (by otype) (by otype) (by otype) (by otype) hch hfd
    dsimp only [Γc] at hBlt
    refine Thm.exEHT (by otype) (by otype) hDty_ex (fun _ hDu => ?_)
    onorm_c at hDu ⊢
    olift_c ih; olift_c ih; olift_c hlf; olift_c hlf; olift_c hch; olift_c hch
    olift_c hfd; olift_c hfd; olift_c hlv; olift_c hlv; olift_c hK; olift_c hK; olift_c hBlt; olift_c hBlt
    -- ctx: 0:hDu, 1:uD, 2:htag, 3:hK, 4:hlv, 5:hfd, 6:hch, 7:hlf, 8:K2, 9:K1, 10:v, 11:st, 12:Δ, 13:ih, 14:A
    let Γc2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hDu
    have huD_le1 := Thm.conjE1 (by otype) (by otype) hDu
    have hDbd := Thm.conjE2 (by otype) (by otype) hDu
    have hDhyg := Thm.conjE1 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) hDbd hch)
    have hlf' := hlf; orw_ [isLargeFamT_pi (by otype) (by otype)] at hlf'
    obtain ⟨hDns, hBlf⟩ := add_eq_zero_both' (by otype) (by otype) hlf'
    orw_ [instL1T_krT_isLargeFamT_pi (by otype) (by otype) (by otype) (by otype) hlf hDhyg] at hK
    have hΔ1_ch := CtxHygieneT_cons (by otype) (by otype) hch hDhyg
    have hfd_B := FamDomsOK_step_pi (by otype) (by otype) (by otype) (by otype) hch hDns hfd
    have hKw := bweak1_cons (domT (fst (div 7 (.bvar 14))) (.bvar 11)) (by otype) (by otype) (by otype) (by otype) (by otype) hK
    have hpi_w : Thm env Γc2 (liftT (lit 1) (piE (domT (fst (div 7 (.bvar 14))) (.bvar 11))
        (instL1T (krT (snd (div 7 (.bvar 14))) (extSt (fst (div 7 (.bvar 14))) (.bvar 11))) (.bvar 10))) zero =ₒ
        piE (liftT (lit 1) (domT (fst (div 7 (.bvar 14))) (.bvar 11)) zero)
          (liftT (lit 1) (instL1T (krT (snd (div 7 (.bvar 14))) (extSt (fst (div 7 (.bvar 14))) (.bvar 11))) (.bvar 10)) (lit 1))) := by
      unfold piE tagT; exact liftT_forallE (by otype) (by otype) (by otype) Obj.zeroTy
    have hKw' := bcongr_ty hpi_w hKw
    have hb0 : Thm env Γc2 (BDeriv natT (S (pair (domT (fst (div 7 (.bvar 14))) (.bvar 11)) (.bvar 12)))
        (bvarE zero) (bvarE zero) (liftT (lit 1) (domT (fst (div 7 (.bvar 14))) (.bvar 11)) zero)) :=
      bbvar (lookT_cons_zero (by otype) (by otype))
    have hKapp0 := BDeriv.appDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hKw' hb0
    have hty_b0 : Thm env Γc2 (instT (liftT (lit 1) (instL1T (krT (snd (div 7 (.bvar 14))) (extSt (fst (div 7 (.bvar 14))) (.bvar 11))) (.bvar 10)) (lit 1)) (bvarE zero) zero =ₒ
        instL1T (krT (snd (div 7 (.bvar 14))) (extSt (fst (div 7 (.bvar 14))) (.bvar 11))) (.bvar 10)) := by
      have s := Thm.allE (Thm.allE (instT_liftT_bvar0 (env := env)).weak0
        (by otype : Tm env Γc2 (instL1T (krT (snd (div 7 (.bvar 14))) (extSt (fst (div 7 (.bvar 14))) (.bvar 11))) (.bvar 10)))) Obj.zeroTy
      onorm_c at s; unfold bvarE tagT; exact s
    have hKapp := bcongr_ty hty_b0 hKapp0
    have s0 := Thm.allE ih (by otype : Tm env Γc2 (snd (div 7 (.bvar 14)))); onorm_c at s0
    have s1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (s0.mp hBlt)
      (by otype : Tm env Γc2 (S (pair (domT (fst (div 7 (.bvar 14))) (.bvar 11)) (.bvar 12)))))
      (by otype : Tm env Γc2 (extSt (fst (div 7 (.bvar 14))) (.bvar 11))))
      (by otype : Tm env Γc2 (.bvar 10)))
      (by otype : Tm env Γc2 (appE (liftT (lit 1) (.bvar 9) zero) (bvarE zero))))
      (by otype : Tm env Γc2 (appE (liftT (lit 1) (.bvar 8) zero) (bvarE zero)))
    onorm_c at s1
    have hB_ex := ((((s1.mp hBlf).mp hΔ1_ch).mp hfd_B).mp hlv).mp hKapp
    refine Thm.exEHT (by otype) (by otype) hB_ex (fun _ hBw => ?_)
    onorm_c at hBw ⊢
    olift_c huD_le1; olift_c huD_le1; olift_c hDbd; olift_c hDbd
    let Γc3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hBw
    orw_ [rzFamTyT_pi (by otype) (by otype) (by otype) (by otype), rzFamTyT_pi (by otype) (by otype) (by otype) (by otype)]
    refine Thm.exI (by otype) (by otype : Tm env Γc3 (tagT 4 3 (pair (.bvar 3) (.bvar 1)))) ?_; onorm_c
    refine Thm.conjI (by otype) (by otype) (le1T_imax_of_le1 (by otype) (by otype) huD_le1 (Thm.conjE1 (by otype) (by otype) hBw)) ?_
    unfold piE sortE
    exact BDeriv.forallEDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      huD_le1 (Thm.conjE1 (by otype) (by otype) hBw) hDbd (Thm.conjE2 (by otype) (by otype) hBw)
  | 6, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_proj (by otype : Tm env Γc (.bvar 12)) htag
    orw_ [heq, isLargeFamT_proj (by otype) (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)

theorem BDeriv_rzFamTyT_defeq {A Δ st v K1 K2 : VExpr}
    (hA : Tm env Γ A) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st) (hv : Tm env Γ v)
    (hK1 : Tm env Γ K1) (hK2 : Tm env Γ K2)
    (hlf : Thm env Γ (isLargeFamT A =ₒ zero))
    (hch : Thm env Γ (CtxHygieneT Δ))
    (hfd : Thm env Γ (FamDomsOK Δ A st))
    (hlv : Thm env Γ (le1T v =ₒ zero))
    (hK : Thm env Γ (BDeriv natT Δ K1 K2 (instL1T (krT A st) v))) :
    Thm env Γ (∃ₒ w, le1T w =ₒ zero ∧ₒ
      BDeriv natT Δ.lift (rzFamTyT A.lift st.lift K1.lift) (rzFamTyT A.lift st.lift K2.lift) (sortE w)) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
    (BDeriv_rzFamTyT_defeq_c (env := env)).weak0 hA) hΔ) hst) hv) hK1) hK2
  onorm_c at s; exact ((((s.mp hlf).mp hch).mp hfd).mp hlv).mp hK

theorem BDeriv_transport_rzFamTyT {A Δ st v K1 K2 r1 r2 : VExpr}
    (hA : Tm env Γ A) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st) (hv : Tm env Γ v)
    (hK1 : Tm env Γ K1) (hK2 : Tm env Γ K2) (hr1 : Tm env Γ r1) (hr2 : Tm env Γ r2)
    (hlf : Thm env Γ (isLargeFamT A =ₒ zero))
    (hch : Thm env Γ (CtxHygieneT Δ))
    (hfd : Thm env Γ (FamDomsOK Δ A st))
    (hlv : Thm env Γ (le1T v =ₒ zero))
    (hK : Thm env Γ (BDeriv natT Δ K1 K2 (instL1T (krT A st) v)))
    (hr : Thm env Γ (BDeriv natT Δ r1 r2 (rzFamTyT A st K1))) :
    Thm env Γ (BDeriv natT Δ r1 r2 (rzFamTyT A st K2)) := by
  have hex := BDeriv_rzFamTyT_defeq hA hΔ hst hv hK1 hK2 hlf hch hfd hlv hK
  refine Thm.exEHT (by otype) (by otype) hex (fun _ hw => ?_)
  onorm_c at hw ⊢; olift_c hr; olift_c hr
  exact BDeriv.defeqDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.conjE2 (by otype) (by otype) hw) hr

end Part2Laws

/-! ### Part 3: 4-Case Invariants (`KrCasesOK`) and Single-Substitution `TypeEnvRel` -/

/-- Case 1 (`flevel A = 1`): proof terms only need `AppCompatAll`. -/
def KrCase1OK (e1 e2 : VExpr) : VExpr := AppCompatAll e1 ∧ₒ AppCompatAll e2

/-- Case 2 (`flevel A = 2`, `isLarge A = 0`): small-universe terms translate to `BDeriv` at `krT A st`. -/
def KrCase2OK (Δ e1 e2 A st : VExpr) : VExpr :=
  AppCompatAll e1 ∧ₒ AppCompatAll e2 ∧ₒ BDeriv natT Δ (krT e1 st) (krT e2 st) (krT A st)

/-- Case 3 (`flevel A = 3`, `isLargeFamT A = 0`): large types and type families translate to
    `krT` at `instL1T (krT A st) (krLevelT e1 st)` and `rzT` at `rzFamTyT A st (krT e1 st)`. -/
def KrCase3OK (Δ e1 e2 A st : VExpr) : VExpr :=
  krLevelT e1 st =ₒ krLevelT e2 st ∧ₒ
  le1T (krLevelT e1 st) =ₒ zero ∧ₒ
  FamDomsOK Δ A st ∧ₒ
  BDeriv natT Δ (krT e1 st) (krT e2 st) (instL1T (krT A st) (krLevelT e1 st)) ∧ₒ
  BDeriv natT Δ (rzT e1 st) (rzT e2 st) (rzFamTyT A st (krT e1 st))

/-- Case-4 application compatibility for `e : A`: whenever `A` is a `Case4BaseT` type
    (`recTyT u` / `iotaZeroTyT u` / `iotaSuccTyT u`), in any lifted context `(Δ', st')`:
    1. if `liftT m e 0` is a `lamE`, its domain is a large motive with `krT = motiveTyT param0Code`;
    2. applying `liftT m e 0` to any valid motive `P` yields `krT (appE (liftT m e 0) P) st'`
       definitionally equal to `appE (instL1T (krT (liftT m e 0) st') v) (krT P st')`. -/
def Case4AppCompat (Δ e A st : VExpr) : VExpr :=
  ∀ₒ m, ∀ₒ Δ', ∀ₒ st',
    CtxExtRel m Δ.lift.lift.lift Δ' →ₒ
    LiftStRel m st.lift.lift.lift st' →ₒ
    Case4BaseT (liftT m A.lift.lift.lift zero) =ₒ zero →ₒ
    (mod 7 (liftT m e.lift.lift.lift zero) =ₒ lit 4 →ₒ
      zero <ₒ isLargeT (fst (div 7 (liftT m e.lift.lift.lift zero))) (stγ st') ∧ₒ
      flevelT (fst (div 7 (liftT m e.lift.lift.lift zero))) (stγ st') =ₒ lit 3 ∧ₒ
      krT (fst (div 7 (liftT m e.lift.lift.lift zero))) st' =ₒ motiveTyT param0Code) ∧ₒ
    (∀ₒ P, flevelT P (stγ st') =ₒ lit 2 →ₒ
      le1T (krLevelT P st') =ₒ zero →ₒ
      BDeriv natT Δ' (krT P st') (krT P st') (motiveTyT (krLevelT P st')) →ₒ
      BDeriv natT Δ'
        (krT (appE (liftT m e.lift.lift.lift.lift zero) P) st')
        (appE (instL1T (krT (liftT m e.lift.lift.lift.lift zero) st') (krLevelT P st')) (krT P st'))
        (instT (snd (div 7 (instL1T (krT (liftT m A.lift.lift.lift.lift zero) st') (krLevelT P st'))))
          (krT P st') zero))

/-- Case 4 (`flevel A = 2`, `0 < isLarge A`): universe-polymorphic `Nat.rec`/`iota` functions
    translate to `BDeriv` under every `le1T v = 0` instantiation of `param 0`, plus
    `Case4AppCompat` on both sides. -/
def KrCase4OK (Δ e1 e2 A st : VExpr) : VExpr :=
  (∀ₒ v, le1T v =ₒ zero →ₒ
    BDeriv natT Δ.lift (instL1T (krT e1.lift st.lift) v) (instL1T (krT e2.lift st.lift) v)
      (instL1T (krT A.lift st.lift) v)) ∧ₒ
  Case4AppCompat Δ e1 A st ∧ₒ
  Case4AppCompat Δ e2 A st

/-- Combined 4-case type-level realizability invariant for `e1 ≡ e2 : A` in `(Δ, st)`. -/
def KrCasesOK (Δ e1 e2 A st : VExpr) : VExpr :=
  (flevelT A (stγ st) =ₒ lit 1 →ₒ KrCase1OK e1 e2) ∧ₒ
  (flevelT A (stγ st) =ₒ lit 2 →ₒ isLargeT A (stγ st) =ₒ zero →ₒ KrCase2OK Δ e1 e2 A st) ∧ₒ
  (flevelT A (stγ st) =ₒ lit 3 →ₒ KrCase3OK Δ e1 e2 A st) ∧ₒ
  (flevelT A (stγ st) =ₒ lit 2 →ₒ zero <ₒ isLargeT A (stγ st) →ₒ KrCase4OK Δ e1 e2 A st)

/-- Single-substitution type-level environment relation `TypeEnvRel Δ g γ θ sh st`. -/
def TypeEnvRel (Δ g γ θ sh st : VExpr) : VExpr :=
  CtxSortsOKT g ∧ₒ FLevelOKT g γ ∧ₒ CtxFLevelLe3T g γ ∧ₒ CtxFLevel3IsLargeFamT g γ ∧ₒ
  CtxCase4HeadT g γ ∧ₒ CtxSmallNoLargeT g γ ∧ₒ CtxHygieneT Δ ∧ₒ
  (∀ₒ i, flevelT (nthBvarT i θ.lift sh.lift) (stγ st.lift) =ₒ nthLvlT i γ.lift) ∧ₒ
  (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero) ∧ₒ
  (∀ₒ i, ∀ₒ A, lookT g.lift.lift i =ₒ S A →ₒ
    KrCasesOK Δ.lift.lift (nthBvarT i θ.lift.lift sh.lift.lift) (nthBvarT i θ.lift.lift sh.lift.lift)
      (parSubT θ.lift.lift sh.lift.lift A) st.lift.lift)

section Part3SimpTy
variable {m k : Nat} {Δ g γ θ sh st e1 e2 A x : VExpr}

@[obj_simp] theorem KrCase1OK_liftN : (KrCase1OK e1 e2).liftN m k = KrCase1OK (e1.liftN m k) (e2.liftN m k) := by
  simp only [KrCase1OK, conj_liftN, AppCompatAll_liftN]

@[obj_simp] theorem KrCase1OK_inst : (KrCase1OK e1 e2).inst x k = KrCase1OK (e1.inst x k) (e2.inst x k) := by
  simp only [KrCase1OK, conj_inst, AppCompatAll_inst]

@[obj_simp] theorem KrCase2OK_liftN :
    (KrCase2OK Δ e1 e2 A st).liftN m k = KrCase2OK (Δ.liftN m k) (e1.liftN m k) (e2.liftN m k) (A.liftN m k) (st.liftN m k) := by
  simp only [KrCase2OK, conj_liftN, AppCompatAll_liftN, BDeriv_liftN, krT_liftN]

@[obj_simp] theorem KrCase2OK_inst :
    (KrCase2OK Δ e1 e2 A st).inst x k = KrCase2OK (Δ.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k) (st.inst x k) := by
  simp only [KrCase2OK, conj_inst, AppCompatAll_inst, BDeriv_inst, krT_inst]

@[obj_simp] theorem KrCase3OK_liftN :
    (KrCase3OK Δ e1 e2 A st).liftN m k = KrCase3OK (Δ.liftN m k) (e1.liftN m k) (e2.liftN m k) (A.liftN m k) (st.liftN m k) := by
  simp only [KrCase3OK, conj_liftN, EqN_liftN, krLevelT_liftN, le1T_liftN, zero_liftN,
    FamDomsOK_liftN, BDeriv_liftN, krT_liftN, instL1T_liftN, rzT_liftN, rzFamTyT_liftN]

@[obj_simp] theorem KrCase3OK_inst :
    (KrCase3OK Δ e1 e2 A st).inst x k = KrCase3OK (Δ.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k) (st.inst x k) := by
  simp only [KrCase3OK, conj_inst, EqN_inst, krLevelT_inst, le1T_inst, zero_inst,
    FamDomsOK_inst, BDeriv_inst, krT_inst, instL1T_inst, rzT_inst, rzFamTyT_inst]

@[obj_simp] theorem Case4AppCompat_liftN :
    (Case4AppCompat Δ e A st).liftN m k =
      Case4AppCompat (Δ.liftN m k) (e.liftN m k) (A.liftN m k) (st.liftN m k) := by
  have h1 : 1 < k + 1 + 1 + 1 := by omega
  have h2 : 2 < k + 1 + 1 + 1 := by omega
  have h1' : 1 < k + 1 + 1 + 1 + 1 := by omega
  have h2' : 2 < k + 1 + 1 + 1 + 1 := by omega
  have h3' : 3 < k + 1 + 1 + 1 + 1 := by omega
  simp only [Case4AppCompat, obj_simp, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, h1, h2, h1', h2', h3', ite_true]

@[obj_simp] theorem Case4AppCompat_inst :
    (Case4AppCompat Δ e A st).inst x k =
      Case4AppCompat (Δ.inst x k) (e.inst x k) (A.inst x k) (st.inst x k) := by
  have h1 : 1 < k + 1 + 1 + 1 := by omega
  have h2 : 2 < k + 1 + 1 + 1 := by omega
  have h1' : 1 < k + 1 + 1 + 1 + 1 := by omega
  have h2' : 2 < k + 1 + 1 + 1 + 1 := by omega
  have h3' : 3 < k + 1 + 1 + 1 + 1 := by omega
  simp only [Case4AppCompat, obj_simp, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, h1, h2, h1', h2', h3', ite_true]

@[obj_simp] theorem KrCase4OK_liftN :
    (KrCase4OK Δ e1 e2 A st).liftN m k = KrCase4OK (Δ.liftN m k) (e1.liftN m k) (e2.liftN m k) (A.liftN m k) (st.liftN m k) := by
  simp only [KrCase4OK, conj_liftN, all_liftN_nr, imp_liftN, EqN_liftN, le1T_liftN, zero_liftN, BDeriv_liftN,
    instL1T_liftN, krT_liftN, Case4AppCompat_liftN, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem KrCase4OK_inst :
    (KrCase4OK Δ e1 e2 A st).inst x k = KrCase4OK (Δ.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k) (st.inst x k) := by
  simp only [KrCase4OK, conj_inst, all_inst_nr, imp_inst, EqN_inst, le1T_inst, zero_inst, BDeriv_inst,
    instL1T_inst, krT_inst, Case4AppCompat_inst, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem KrCasesOK_liftN :
    (KrCasesOK Δ e1 e2 A st).liftN m k = KrCasesOK (Δ.liftN m k) (e1.liftN m k) (e2.liftN m k) (A.liftN m k) (st.liftN m k) := by
  simp only [KrCasesOK, conj_liftN, imp_liftN, EqN_liftN, flevelT_liftN, stγ_liftN, lit_liftN,
    isLargeT_liftN, zero_liftN, sub_liftN_eq, S_liftN_nr,
    KrCase1OK_liftN, KrCase2OK_liftN, KrCase3OK_liftN, KrCase4OK_liftN]

@[obj_simp] theorem KrCasesOK_inst :
    (KrCasesOK Δ e1 e2 A st).inst x k = KrCasesOK (Δ.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k) (st.inst x k) := by
  simp only [KrCasesOK, conj_inst, imp_inst, EqN_inst, flevelT_inst, stγ_inst, lit_inst,
    isLargeT_inst, zero_inst, sub_inst_eq, S_inst_nr,
    KrCase1OK_inst, KrCase2OK_inst, KrCase3OK_inst, KrCase4OK_inst]

@[obj_simp] theorem TypeEnvRel_liftN :
    (TypeEnvRel Δ g γ θ sh st).liftN m k =
      TypeEnvRel (Δ.liftN m k) (g.liftN m k) (γ.liftN m k) (θ.liftN m k) (sh.liftN m k) (st.liftN m k) := by
  simp only [TypeEnvRel, conj_liftN, CtxSortsOKT_liftN, FLevelOKT_liftN, CtxFLevelLe3T_liftN,
    CtxFLevel3IsLargeFamT_liftN, CtxCase4HeadT_liftN, CtxSmallNoLargeT_liftN, CtxHygieneT_liftN,
    all_liftN_nr, imp_liftN, EqN_liftN, flevelT_liftN, nthBvarT_liftN, stγ_liftN, nthLvlT_liftN,
    NoLargeSortT_liftN, zero_liftN, lookT_liftN, S_liftN_nr, KrCasesOK_liftN, parSubT_liftN,
    VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] theorem TypeEnvRel_inst :
    (TypeEnvRel Δ g γ θ sh st).inst x k =
      TypeEnvRel (Δ.inst x k) (g.inst x k) (γ.inst x k) (θ.inst x k) (sh.inst x k) (st.inst x k) := by
  simp only [TypeEnvRel, conj_inst, CtxSortsOKT_inst, FLevelOKT_inst, CtxFLevelLe3T_inst,
    CtxFLevel3IsLargeFamT_inst, CtxCase4HeadT_inst, CtxSmallNoLargeT_inst, CtxHygieneT_inst,
    all_inst_nr, imp_inst, EqN_inst, flevelT_inst, nthBvarT_inst, stγ_inst, nthLvlT_inst,
    NoLargeSortT_inst, zero_inst, lookT_inst, S_inst_nr, KrCasesOK_inst, parSubT_inst,
    VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 600000

theorem KrCase1OKTy (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) :
    env.HasType Γ (KrCase1OK e1 e2) (.sort .zero) := by unfold KrCase1OK; otype

theorem KrCase2OKTy (hΔ : Tm env Γ Δ) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) (hst : Tm env Γ st) :
    env.HasType Γ (KrCase2OK Δ e1 e2 A st) (.sort .zero) := by unfold KrCase2OK; otype

theorem KrCase3OKTy (hΔ : Tm env Γ Δ) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) (hst : Tm env Γ st) :
    env.HasType Γ (KrCase3OK Δ e1 e2 A st) (.sort .zero) := by unfold KrCase3OK; otype

theorem Case4AppCompatTy (hΔ : Tm env Γ Δ) (he : Tm env Γ e) (hA : Tm env Γ A) (hst : Tm env Γ st) :
    env.HasType Γ (Case4AppCompat Δ e A st) (.sort .zero) := by unfold Case4AppCompat; otype

theorem KrCase4OKTy (hΔ : Tm env Γ Δ) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) (hst : Tm env Γ st) :
    env.HasType Γ (KrCase4OK Δ e1 e2 A st) (.sort .zero) := by
  unfold KrCase4OK
  exact conjTy (allTy (impTy (by otype) (by otype)))
    (conjTy (Case4AppCompatTy hΔ he1 hA hst) (Case4AppCompatTy hΔ he2 hA hst))

theorem KrCasesOKTy (hΔ : Tm env Γ Δ) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) (hst : Tm env Γ st) :
    env.HasType Γ (KrCasesOK Δ e1 e2 A st) (.sort .zero) := by
  unfold KrCasesOK
  exact conjTy (impTy (by otype) (KrCase1OKTy he1 he2))
    (conjTy (impTy (by otype) (impTy (by otype) (KrCase2OKTy hΔ he1 he2 hA hst)))
      (conjTy (impTy (by otype) (KrCase3OKTy hΔ he1 he2 hA hst))
        (impTy (by otype) (impTy (by otype) (KrCase4OKTy hΔ he1 he2 hA hst)))))

theorem TypeEnvRelTy (hΔ : Tm env Γ Δ) (hg : Tm env Γ g) (hγ : Tm env Γ γ)
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hst : Tm env Γ st) :
    env.HasType Γ (TypeEnvRel Δ g γ θ sh st) (.sort .zero) := by
  unfold TypeEnvRel
  exact conjTy (by otype) (conjTy (by otype) (conjTy (by otype) (conjTy (by otype)
    (conjTy (by otype) (conjTy (by otype) (conjTy (by otype)
      (conjTy (by otype) (conjTy (by otype)
        (allTy (allTy (impTy (by otype) (KrCasesOKTy (by otype) (by otype) (by otype) (by otype) (by otype)))))))))))))

end Ty
end Part3SimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine KrCase1OKTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine KrCase2OKTy ?_ ?_ ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine KrCase3OKTy ?_ ?_ ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine Case4AppCompatTy ?_ ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine KrCase4OKTy ?_ ?_ ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine KrCasesOKTy ?_ ?_ ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine TypeEnvRelTy ?_ ?_ ?_ ?_ ?_ ?_) <;> otype))

section Part3Laws
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

/-! #### `Case4AppCompat` helpers -/

theorem Case4AppCompat_lift {m Δ Δ' e A st st' : VExpr}
    (hm : Tm env Γ m) (hΔ : Tm env Γ Δ) (hΔ' : Tm env Γ Δ') (he : Tm env Γ e)
    (hA : Tm env Γ A) (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hctx : Thm env Γ (CtxExtRel m Δ Δ')) (hlst : Thm env Γ (LiftStRel m st st'))
    (hc : Thm env Γ (Case4AppCompat Δ e A st)) :
    Thm env Γ (Case4AppCompat Δ' (liftT m e zero) (liftT m A zero) st') := by
  unfold Case4AppCompat at hc ⊢
  ointro_c; ointro_c; ointro_c; ointro_c hctx'; ointro_c hlst'; ointro_c hb
  olift_c hc; olift_c hc; olift_c hc; olift_c hc; olift_c hc; olift_c hc
  olift_c hctx; olift_c hctx; olift_c hctx; olift_c hctx; olift_c hctx; olift_c hctx
  olift_c hlst; olift_c hlst; olift_c hlst; olift_c hlst; olift_c hlst; olift_c hlst
  olift_c hctx'; olift_c hctx'; olift_c hlst'
  -- ctx: 0:hb, 1:hlst', 2:hctx', 3:st'', 4:Δ'', 5:m'
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hb
  have hctx_all := CtxExtRel_trans (by otype) (by otype) (by otype) (by otype) (by otype) hctx hctx'
  have hlst_all := LiftStRel_trans (by otype) (by otype) (by otype) (by otype) (by otype) hlst hlst'
  have he_eq : Thm env Γc (liftT (.bvar 5) (liftT m.lift.lift.lift.lift.lift.lift e.lift.lift.lift.lift.lift.lift zero) zero =ₒ
      liftT (add (.bvar 5) m.lift.lift.lift.lift.lift.lift) e.lift.lift.lift.lift.lift.lift zero) :=
    liftT_add_zero (by otype) (by otype) (by otype)
  have hA_eq : Thm env Γc (liftT (.bvar 5) (liftT m.lift.lift.lift.lift.lift.lift A.lift.lift.lift.lift.lift.lift zero) zero =ₒ
      liftT (add (.bvar 5) m.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift zero) :=
    liftT_add_zero (by otype) (by otype) (by otype)
  have hb0 : Thm env Γc (Case4BaseT (liftT (add (.bvar 5) m.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift zero) =ₒ zero) := by
    orw_ [hA_eq] at hb; exact hb
  have s := Thm.allE (Thm.allE (Thm.allE hc (by otype : Tm env Γc (add (.bvar 5) m.lift.lift.lift.lift.lift.lift)))
    (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))
  onorm_c at s
  have hres := ((s.mp hctx_all).mp hlst_all).mp hb0
  have hr1 := Thm.conjE1 (by otype) (by otype) hres
  have hr2 := Thm.conjE2 (by otype) (by otype) hres
  dsimp only [Γc] at he_eq hA_eq
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · ointro_c hm4; olift_c hr1; olift_c he_eq
    orw_ [he_eq] at hm4; orw_ [he_eq]; exact hr1.mp hm4
  · ointro_c; ointro_c hflP; ointro_c hleP; ointro_c hdP
    olift_c hr2; olift_c hr2; olift_c hr2; olift_c hr2
    olift_c he_eq; olift_c he_eq; olift_c he_eq; olift_c he_eq
    olift_c hA_eq; olift_c hA_eq; olift_c hA_eq; olift_c hA_eq
    olift_c hflP; olift_c hflP; olift_c hleP
    have sP := Thm.allE hr2 (by otype : Tm env _ (.bvar 3)); onorm_c at sP
    orw_ [he_eq, hA_eq]; exact ((sP.mp hflP).mp hleP).mp hdP

set_option maxHeartbeats 2400000 in
theorem Case4AppCompat_of_ne4 {Δ e A st : VExpr}
    (hΔ : Tm env Γ Δ) (he : Tm env Γ e) (hA : Tm env Γ A) (hst : Tm env Γ st)
    (hne4 : Thm env Γ (¬ₒ (mod 7 e =ₒ lit 4)))
    (hposK : Thm env Γ (zero <ₒ isParamMotiveLamT (krT e st)))
    (hfle : Thm env Γ (flevelT e (stγ st) =ₒ lit 1))
    (hpoly : Thm env Γ (∀ₒ v, le1T v =ₒ zero →ₒ
      BDeriv natT Δ.lift (instL1T (krT e.lift st.lift) v) (instL1T (krT e.lift st.lift) v)
        (instL1T (krT A.lift st.lift) v))) :
    Thm env Γ (Case4AppCompat Δ e A st) := by
  unfold Case4AppCompat
  ointro_c; ointro_c; ointro_c; ointro_c hctx; ointro_c hlst; ointro_c hb
  olift_c hne4; olift_c hne4; olift_c hne4; olift_c hne4; olift_c hne4; olift_c hne4
  olift_c hposK; olift_c hposK; olift_c hposK; olift_c hposK; olift_c hposK; olift_c hposK
  olift_c hfle; olift_c hfle; olift_c hfle; olift_c hfle; olift_c hfle; olift_c hfle
  olift_c hpoly; olift_c hpoly; olift_c hpoly; olift_c hpoly; olift_c hpoly; olift_c hpoly
  olift_c hctx; olift_c hctx; olift_c hlst
  let Γc0 := (fun {Γ} (_ : Thm env Γ _) => Γ) hb
  have hneL : Thm env Γc0 (¬ₒ (mod 7 (liftT (.bvar 5) e.lift.lift.lift.lift.lift.lift zero) =ₒ lit 4)) := by
    dsimp only [Γc0]; ointro_c hm4; olift_c hne4; orw_ [mod7_liftT (by otype) (by otype) Obj.zeroTy] at hm4; exact hne4.mp hm4
  dsimp only [Γc0] at hneL
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · ointro_c hm4; olift_c hneL; exact Thm.exfalso (hneL.mp hm4) (by otype)
  · ointro_c; ointro_c hflP; ointro_c hleP; ointro_c hdP
    olift_c hneL; olift_c hneL; olift_c hneL; olift_c hneL
    olift_c hposK; olift_c hposK; olift_c hposK; olift_c hposK
    olift_c hfle; olift_c hfle; olift_c hfle; olift_c hfle
    olift_c hpoly; olift_c hpoly; olift_c hpoly; olift_c hpoly
    olift_c hctx; olift_c hctx; olift_c hctx; olift_c hctx
    olift_c hlst; olift_c hlst; olift_c hlst; olift_c hlst
    olift_c hb; olift_c hb; olift_c hb; olift_c hb
    olift_c hflP; olift_c hflP; olift_c hleP
    -- ctx: 0:hdP, 1:hleP, 2:hflP, 3:P, 4:hb, 5:hlst, 6:hctx, 7:st', 8:Δ', 9:m
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hdP
    have hfl_eL : Thm env Γc (flevelT (liftT (.bvar 9) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) (stγ (.bvar 7)) =ₒ lit 1) := by
      orw_ [LiftStRel_flevel (by otype) (by otype) (by otype) (by otype) hlst, hfle]
    have hkr_eL := LiftStRel_kr (by otype) (by otype) (by otype) (by otype : Tm env Γc e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) hlst
    have hkr_AL := LiftStRel_kr (by otype) (by otype) (by otype) (by otype : Tm env Γc A.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) hlst
    have hposKL : Thm env Γc (zero <ₒ isParamMotiveLamT (krT (liftT (.bvar 9) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) (.bvar 7))) := by
      orw_ [hkr_eL]
      have hiff := isParamMotiveLamT_liftT (by otype : Tm env Γc (.bvar 9))
        (by otype : Tm env Γc (krT e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) Obj.zeroTy
      dsimp only [Γc] at hiff hposK ⊢
      refine cases_zero_succ (by otype : Tm env _ (isParamMotiveLamT (liftT (.bvar 9) (krT e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero))) (by otype) ?_ ?_
      · ointro_c hz; olift_c hiff; olift_c hposK
        have hz0 := (Thm.conjE1 (by otype) (by otype) hiff).mp hz
        orw_ [hz0] at hposK; exact Thm.exfalso (not_lt_zero Obj.zeroTy hposK) (by otype)
      · ointro_c; ointro_c hS; orw_ [hS]; exact zero_lt_succ (by otype)
    have hkr_app : Thm env Γc (krT (appE (liftT (.bvar 9) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) (.bvar 3)) (.bvar 7) =ₒ
        appE (instL1T (krT (liftT (.bvar 9) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) (.bvar 7)) (krLevelT (.bvar 3) (.bvar 7))) (krT (.bvar 3) (.bvar 7))) := by
      have ha := krT_app_ne4 (by otype : Tm env Γc (liftT (.bvar 9) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero))
        (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 7)) hneL
      orw_ [ha, hfl_eL, hflP, lit_sub 2 2, ifzT_zero, applyLargeT_of_pos (by otype) (by otype) (by otype) hposKL]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
    have sv := Thm.allE hpoly (by otype : Tm env Γc (krLevelT (.bvar 3) (.bvar 7))); onorm_c at sv
    have hdv := CtxExtRel_apply (by otype : Tm env Γc (.bvar 9)) (by otype : Tm env Γc Δ.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
      (by otype : Tm env Γc (.bvar 8)) (by otype) (by otype) (by otype) hctx (sv.mp hleP)
    orw_ [← instL1T_liftT (by otype : Tm env Γc (.bvar 9)) (by otype : Tm env Γc (krT e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) Obj.zeroTy (by otype : Tm env Γc (krLevelT (.bvar 3) (.bvar 7))),
      ← instL1T_liftT (by otype : Tm env Γc (.bvar 9)) (by otype : Tm env Γc (krT A.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) Obj.zeroTy (by otype : Tm env Γc (krLevelT (.bvar 3) (.bvar 7))),
      ← hkr_eL, ← hkr_AL] at hdv
    obtain ⟨_, hu2, hdisj⟩ := Case4BaseT_elim (by otype : Tm env Γc (liftT (.bvar 9) A.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero)) hb
    dsimp only [Γc] at hu2 hdisj hkr_AL hdv hkr_app
    have hA_pi : Thm env Γc (instL1T (krT (liftT (.bvar 9) A.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) (.bvar 7)) (krLevelT (.bvar 3) (.bvar 7)) =ₒ
        piE (motiveTyT (krLevelT (.bvar 3) (.bvar 7)))
          (snd (div 7 (instL1T (krT (liftT (.bvar 9) A.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) (.bvar 7)) (krLevelT (.bvar 3) (.bvar 7)))))) := by
      dsimp only [Γc]
      have hdiv_pi : ∀ {Δp : List VExpr} {D B : VExpr}, Tm env Δp D → Tm env Δp B →
          Thm env Δp (piE D B =ₒ piE D (snd (div 7 (piE D B)))) := fun hD hB => by
        unfold piE
        orw_ [div_tag (k := 7) (by decide) (pairTy hD hB) (litTy 5) (lit_lt (by decide)), snd_pair hD hB]
      refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
        (fun hrec => by
          olift_c hu2; onorm_c at hrec ⊢
          let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hrec
          have hu_t : Tm env Γc1 (div 7 (snd (div 7 (fst (div 7 (liftT (.bvar 10) A.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero)))))) := by otype
          have hst_t : Tm env Γc1 (.bvar 8) := by otype
          have hv_t : Tm env Γc1 (krLevelT (.bvar 4) (.bvar 8)) := by otype
          have hkrA' : Thm env Γc1 (instL1T (krT (liftT (.bvar 10) A.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) (.bvar 8)) (krLevelT (.bvar 4) (.bvar 8)) =ₒ
              recTyT (krLevelT (.bvar 4) (.bvar 8))) := by
            orw_ [hrec, krT_recTyT_u2 hu_t hst_t hu2, instL1T_recTyT_param0 hv_t]
          orw_ [hkrA']; unfold recTyT; exact hdiv_pi (by otype) (by otype))
        (fun hrest => by
          olift_c hu2; onorm_c at hrest ⊢
          refine Thm.disjEH (by otype) (by otype) (by otype) hrest
            (fun hiz => by
              olift_c hu2; onorm_c at hiz ⊢
              let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hiz
              have hu_t : Tm env Γc1 (div 7 (snd (div 7 (fst (div 7 (liftT (.bvar 11) A.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero)))))) := by otype
              have hst_t : Tm env Γc1 (.bvar 9) := by otype
              have hv_t : Tm env Γc1 (krLevelT (.bvar 5) (.bvar 9)) := by otype
              have hkrA' : Thm env Γc1 (instL1T (krT (liftT (.bvar 11) A.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) (.bvar 9)) (krLevelT (.bvar 5) (.bvar 9)) =ₒ
                  iotaZeroTyT (krLevelT (.bvar 5) (.bvar 9))) := by
                orw_ [hiz, krT_iotaZeroTyT_u2 hu_t hst_t hu2, instL1T_iotaZeroTyT_param0 hv_t]
              orw_ [hkrA']; unfold iotaZeroTyT; exact hdiv_pi (by otype) (by otype))
            (fun his => by
              olift_c hu2; onorm_c at his ⊢
              let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) his
              have hu_t : Tm env Γc1 (div 7 (snd (div 7 (fst (div 7 (liftT (.bvar 11) A.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero)))))) := by otype
              have hst_t : Tm env Γc1 (.bvar 9) := by otype
              have hv_t : Tm env Γc1 (krLevelT (.bvar 5) (.bvar 9)) := by otype
              have hkrA' : Thm env Γc1 (instL1T (krT (liftT (.bvar 11) A.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) (.bvar 9)) (krLevelT (.bvar 5) (.bvar 9)) =ₒ
                  iotaSuccTyT (krLevelT (.bvar 5) (.bvar 9))) := by
                orw_ [his, krT_iotaSuccTyT_u2 hu_t hst_t hu2, instL1T_iotaSuccTyT_param0 hv_t]
              orw_ [hkrA']; unfold iotaSuccTyT; exact hdiv_pi (by otype) (by otype)))
    dsimp only [Γc] at hA_pi
    have hdv' := bcongr_ty hA_pi hdv
    have happ := BDeriv.appDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdv' hdP
    orw_ [hkr_app]; exact happ

/-! #### `KrCasesOK` combinators -/

theorem KrCasesOK_symm {Δ e1 e2 A st : VExpr}
    (hΔ : Tm env Γ Δ) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) (hst : Tm env Γ st)
    (hch : Thm env Γ (CtxHygieneT Δ))
    (h3lf : Thm env Γ (flevelT A (stγ st) =ₒ lit 3 →ₒ isLargeFamT A =ₒ zero))
    (hok : Thm env Γ (KrCasesOK Δ e2 e1 A st)) :
    Thm env Γ (KrCasesOK Δ e1 e2 A st) := by
  unfold KrCasesOK at hok ⊢
  have h1 := Thm.conjE1 (by otype) (by otype) hok
  have h2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hok)
  have h3 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hok))
  have h4 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hok))
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_))
  · ointro_c hf1; olift_c h1; have c := h1.mp hf1; unfold KrCase1OK at c ⊢
    exact Thm.conjI (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c) (Thm.conjE1 (by otype) (by otype) c)
  · ointro_c hf2; ointro_c hsm; olift_c h2; olift_c h2; olift_c hf2
    have c := (h2.mp hf2).mp hsm; unfold KrCase2OK at c ⊢
    have ha2 := Thm.conjE1 (by otype) (by otype) c
    have ha1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)
    have hbd := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)
    exact Thm.conjI (by otype) (by otype) ha1 (Thm.conjI (by otype) (by otype) ha2
      (BDeriv.symm (by otype) (by otype) (by otype) (by otype) hbd))
  · ointro_c hf3; olift_c h3; olift_c hch; olift_c h3lf
    have hlf := h3lf.mp hf3
    have c := h3.mp hf3; unfold KrCase3OK at c ⊢
    have hlv := Thm.conjE1 (by otype) (by otype) c
    have hle := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)
    have hfd := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c))
    have hkr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)))
    have hrz := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)))
    have hkr_s := BDeriv.symm (by otype) (by otype) (by otype) (by otype) hkr
    have hrz_s := BDeriv.symm (by otype) (by otype) (by otype) (by otype) hrz
    have hrz_t := BDeriv_transport_rzFamTyT (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      hlf hch hfd hle hkr hrz_s
    orw_ [hlv] at hle; orw_ [hlv] at hkr_s
    exact Thm.conjI (by otype) (by otype) (osymm hlv)
      (Thm.conjI (by otype) (by otype) hle
      (Thm.conjI (by otype) (by otype) hfd
      (Thm.conjI (by otype) (by otype) hkr_s hrz_t)))
  · ointro_c hf2; ointro_c hlg; olift_c h4; olift_c h4; olift_c hf2
    have c := (h4.mp hf2).mp hlg; unfold KrCase4OK at c ⊢
    have cp := Thm.conjE1 (by otype) (by otype) c
    have ca2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)
    have ca1 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)
    refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ca1 ca2)
    ointro_c; ointro_c hlv; olift_c cp; olift_c cp
    have s := Thm.allE cp (by otype : Tm env _ (.bvar 1)); onorm_c at s
    exact BDeriv.symm (by otype) (by otype) (by otype) (by otype) (s.mp hlv)

theorem KrCasesOK_trans {Δ e1 m e2 A st : VExpr}
    (hΔ : Tm env Γ Δ) (he1 : Tm env Γ e1) (hm : Tm env Γ m) (he2 : Tm env Γ e2)
    (hA : Tm env Γ A) (hst : Tm env Γ st)
    (hch : Thm env Γ (CtxHygieneT Δ))
    (h3lf : Thm env Γ (flevelT A (stγ st) =ₒ lit 3 →ₒ isLargeFamT A =ₒ zero))
    (hok1 : Thm env Γ (KrCasesOK Δ e1 m A st))
    (hok2 : Thm env Γ (KrCasesOK Δ m e2 A st)) :
    Thm env Γ (KrCasesOK Δ e1 e2 A st) := by
  unfold KrCasesOK at hok1 hok2 ⊢
  have a1 := Thm.conjE1 (by otype) (by otype) hok1
  have a2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hok1)
  have a3 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hok1))
  have a4 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hok1))
  have b1 := Thm.conjE1 (by otype) (by otype) hok2
  have b2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hok2)
  have b3 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hok2))
  have b4 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hok2))
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_))
  · ointro_c hf1; olift_c a1; olift_c b1
    have c1 := a1.mp hf1; have c2 := b1.mp hf1; unfold KrCase1OK at c1 c2 ⊢
    exact Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) c1) (Thm.conjE2 (by otype) (by otype) c2)
  · ointro_c hf2; ointro_c hsm; olift_c a2; olift_c a2; olift_c b2; olift_c b2; olift_c hf2
    have c1 := (a2.mp hf2).mp hsm; have c2 := (b2.mp hf2).mp hsm; unfold KrCase2OK at c1 c2 ⊢
    exact Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) c1)
      (Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c2))
        (BDeriv.trans (by otype) (by otype) (by otype) (by otype) (by otype)
          (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c1))
          (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c2))))
  · ointro_c hf3; olift_c a3; olift_c b3; olift_c hch; olift_c h3lf
    have hlf := h3lf.mp hf3
    have c1 := a3.mp hf3; have c2 := b3.mp hf3; unfold KrCase3OK at c1 c2 ⊢
    have hlv1 := Thm.conjE1 (by otype) (by otype) c1
    have hle1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c1)
    have hfd1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c1))
    have hkr1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c1)))
    have hrz1 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c1)))
    have hlv2 := Thm.conjE1 (by otype) (by otype) c2
    have hkr2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c2)))
    have hrz2 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c2)))
    orw_ [← hlv1] at hkr2
    have hkr_t := BDeriv.trans (by otype) (by otype) (by otype) (by otype) (by otype) hkr1 hkr2
    have hrz2' := BDeriv_transport_rzFamTyT (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      hlf hch hfd1 hle1 (BDeriv.symm (by otype) (by otype) (by otype) (by otype) hkr1) hrz2
    have hrz_t := BDeriv.trans (by otype) (by otype) (by otype) (by otype) (by otype) hrz1 hrz2'
    exact Thm.conjI (by otype) (by otype) (otrans hlv1 hlv2)
      (Thm.conjI (by otype) (by otype) hle1
      (Thm.conjI (by otype) (by otype) hfd1
      (Thm.conjI (by otype) (by otype) hkr_t hrz_t)))
  · ointro_c hf2; ointro_c hlg; olift_c a4; olift_c a4; olift_c b4; olift_c b4; olift_c hf2
    have c1 := (a4.mp hf2).mp hlg; have c2 := (b4.mp hf2).mp hlg; unfold KrCase4OK at c1 c2 ⊢
    have cp1 := Thm.conjE1 (by otype) (by otype) c1
    have ca1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c1)
    have cp2 := Thm.conjE1 (by otype) (by otype) c2
    have ca2 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c2)
    refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ca1 ca2)
    ointro_c; ointro_c hlv; olift_c cp1; olift_c cp1; olift_c cp2; olift_c cp2
    have s1 := Thm.allE cp1 (by otype : Tm env _ (.bvar 1)); onorm_c at s1
    have s2 := Thm.allE cp2 (by otype : Tm env _ (.bvar 1)); onorm_c at s2
    exact BDeriv.trans (by otype) (by otype) (by otype) (by otype) (by otype) (s1.mp hlv) (s2.mp hlv)

theorem KrCasesOK_refl_left {Δ e1 e2 A st : VExpr}
    (hΔ : Tm env Γ Δ) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) (hst : Tm env Γ st)
    (hch : Thm env Γ (CtxHygieneT Δ))
    (h3lf : Thm env Γ (flevelT A (stγ st) =ₒ lit 3 →ₒ isLargeFamT A =ₒ zero))
    (hok : Thm env Γ (KrCasesOK Δ e1 e2 A st)) :
    Thm env Γ (KrCasesOK Δ e1 e1 A st) :=
  KrCasesOK_trans hΔ he1 he2 he1 hA hst hch h3lf hok (KrCasesOK_symm hΔ he2 he1 hA hst hch h3lf hok)

theorem KrCasesOK_lift1 {X Δ D0 e1 e2 A st : VExpr}
    (hX : Tm env Γ X) (hΔ : Tm env Γ Δ) (hD0 : Tm env Γ D0)
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) (hst : Tm env Γ st)
    (h3lf : Thm env Γ (flevelT A (stγ st) =ₒ lit 3 →ₒ isLargeFamT A =ₒ zero))
    (hok : Thm env Γ (KrCasesOK Δ e1 e2 A st)) :
    Thm env Γ (KrCasesOK (S (pair X Δ)) (liftT (lit 1) e1 zero) (liftT (lit 1) e2 zero)
      (liftT (lit 1) A zero) (extSt D0 st)) := by
  have hl := LiftStRel_ext hD0 hst
  have hc := CtxExtRel_cons hX hΔ
  have hflA := LiftStRel_flevel (litTy 1) hst (extStTy hD0 hst) hA hl
  have hlgA := LiftStRel_isLarge (litTy 1) hst (extStTy hD0 hst) hA hl
  have hkr1 := krT_lift1_ext he1 hD0 hst
  have hkr2 := krT_lift1_ext he2 hD0 hst
  have hkrA := krT_lift1_ext hA hD0 hst
  have hrz1 := rzT_lift1_ext he1 hD0 hst
  have hrz2 := rzT_lift1_ext he2 hD0 hst
  have hvl1 := krLevelT_lift1_ext he1 hD0 hst
  have hvl2 := krLevelT_lift1_ext he2 hD0 hst
  unfold KrCasesOK at hok ⊢
  have h1 := Thm.conjE1 (by otype) (by otype) hok
  have h2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hok)
  have h3 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hok))
  have h4 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hok))
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_))
  · ointro_c hf1; olift_c h1; olift_c hflA
    orw_ [hflA] at hf1; have c := h1.mp hf1; unfold KrCase1OK at c ⊢
    exact Thm.conjI (by otype) (by otype) (AppCompatAll_lift1 (by otype) (Thm.conjE1 (by otype) (by otype) c))
      (AppCompatAll_lift1 (by otype) (Thm.conjE2 (by otype) (by otype) c))
  · ointro_c hf2; ointro_c hsm; olift_c h2; olift_c h2; olift_c hflA; olift_c hflA; olift_c hlgA; olift_c hlgA
    olift_c hkr1; olift_c hkr1; olift_c hkr2; olift_c hkr2; olift_c hkrA; olift_c hkrA; olift_c hf2
    orw_ [hflA] at hf2; orw_ [hlgA] at hsm
    have c := (h2.mp hf2).mp hsm; unfold KrCase2OK at c ⊢
    have ha1 := Thm.conjE1 (by otype) (by otype) c
    have ha2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)
    have hbd := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)
    have hw := bweak1_cons X.lift.lift (by otype) (by otype) (by otype) (by otype) (by otype) hbd
    orw_ [← hkr1, ← hkr2, ← hkrA] at hw
    exact Thm.conjI (by otype) (by otype) (AppCompatAll_lift1 (by otype) ha1)
      (Thm.conjI (by otype) (by otype) (AppCompatAll_lift1 (by otype) ha2) hw)
  · ointro_c hf3; olift_c h3; olift_c h3lf; olift_c hflA; olift_c hc; olift_c hl
    olift_c hkr1; olift_c hkr2; olift_c hkrA; olift_c hrz1; olift_c hrz2; olift_c hvl1; olift_c hvl2
    orw_ [hflA] at hf3
    have hlf := h3lf.mp hf3
    have c := h3.mp hf3; unfold KrCase3OK at c ⊢
    have hlv := Thm.conjE1 (by otype) (by otype) c
    have hle := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)
    have hfd := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c))
    have hkr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)))
    have hrz := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)))
    let Γc3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
    have hkr_w := bweak1_cons X.lift (by otype) (by otype) (by otype) (by otype) (by otype) hkr
    orw_ [← hkr1, ← hkr2, ← instL1T_liftT (litTy 1) (by otype : Tm env Γc3 (krT A.lift st.lift)) Obj.zeroTy (by otype : Tm env Γc3 (krLevelT e1.lift st.lift)), ← hkrA, ← hvl1] at hkr_w
    have hrz_w := bweak1_cons X.lift (by otype) (by otype) (by otype) (by otype) (by otype) hrz
    have hrf := rzFamTyT_lift1_ext (by otype : Tm env Γc3 A.lift) (by otype : Tm env Γc3 D0.lift)
      (by otype : Tm env Γc3 st.lift) (by otype : Tm env Γc3 (krT e1.lift st.lift)) hlf
    orw_ [← hrz1, ← hrz2, ← hrf, ← hkr1] at hrz_w
    have hfd_w := FamDomsOK_lift (litTy 1) (by otype) (by otype) (by otype) (by otype) (by otype) hc hl hfd
    exact Thm.conjI (by otype) (by otype) (by orw_ [hvl1, hvl2]; exact hlv)
      (Thm.conjI (by otype) (by otype) (by orw_ [hvl1]; exact hle)
      (Thm.conjI (by otype) (by otype) hfd_w
      (Thm.conjI (by otype) (by otype) hkr_w hrz_w)))
  · ointro_c hf2; ointro_c hlg; olift_c h4; olift_c h4; olift_c hflA; olift_c hflA; olift_c hlgA; olift_c hlgA
    olift_c hkr1; olift_c hkr1; olift_c hkr2; olift_c hkr2; olift_c hkrA; olift_c hkrA; olift_c hc; olift_c hc; olift_c hl; olift_c hl; olift_c hf2
    orw_ [hflA] at hf2; orw_ [hlgA] at hlg
    have c := (h4.mp hf2).mp hlg; unfold KrCase4OK at c ⊢
    have cp := Thm.conjE1 (by otype) (by otype) c
    have ca1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)
    have ca2 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)
    have ca1' := Case4AppCompat_lift (litTy 1) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hc hl ca1
    have ca2' := Case4AppCompat_lift (litTy 1) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hc hl ca2
    refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ca1' ca2')
    ointro_c; ointro_c hlv; olift_c cp; olift_c cp; olift_c hkr1; olift_c hkr1; olift_c hkr2; olift_c hkr2; olift_c hkrA; olift_c hkrA
    let Γc4 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlv
    have hv4 : Tm env Γc4 (.bvar 1) := by otype
    have s := Thm.allE cp hv4; onorm_c at s
    have hw := bweak1_cons X.lift.lift.lift.lift (by otype) (by otype) (by otype) (by otype) (by otype) (s.mp hlv)
    have hi1 := instL1T_liftT (litTy 1) (by otype : Tm env Γc4 (krT e1.lift.lift.lift.lift st.lift.lift.lift.lift)) Obj.zeroTy hv4
    have hi2 := instL1T_liftT (litTy 1) (by otype : Tm env Γc4 (krT e2.lift.lift.lift.lift st.lift.lift.lift.lift)) Obj.zeroTy hv4
    have hiA := instL1T_liftT (litTy 1) (by otype : Tm env Γc4 (krT A.lift.lift.lift.lift st.lift.lift.lift.lift)) Obj.zeroTy hv4
    orw_ [← hi1, ← hi2, ← hiA, ← hkr1, ← hkr2, ← hkrA] at hw
    exact hw

/-! #### `TypeEnvRel` constructors -/

theorem TypeEnvRel_zero :
    Thm env Γ (TypeEnvRel zero zero zero zero zero (packSt zero zero zero zero zero)) := by
  unfold TypeEnvRel
  refine Thm.conjI (by otype) (by otype) CtxSortsOKT_zero
    (Thm.conjI (by otype) (by otype) FLevelOKT_zero
    (Thm.conjI (by otype) (by otype) (CtxFLevelLe3T_zero Obj.zeroTy)
    (Thm.conjI (by otype) (by otype) (CtxFLevel3IsLargeFamT_zero Obj.zeroTy)
    (Thm.conjI (by otype) (by otype) (CtxCase4HeadT_zero Obj.zeroTy)
    (Thm.conjI (by otype) (by otype) (CtxSmallNoLargeT_zero Obj.zeroTy)
    (Thm.conjI (by otype) (by otype) CtxHygieneT_zero
    (Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_))))))))
  · ointro_c; orw_ [nthBvarT_empty, add_zero, stγ_pack]
    unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, flevelT_bvar0, nthLvlT_any_zero]
  · ointro_c; orw_ [nthBvarT_empty, add_zero]; unfold bvarE; exact NoLargeSortT_bvar (by otype)
  · ointro_c; ointro_c; ointro_c hlk; orw_ [lookT_zero (by otype)] at hlk
    exact Thm.exfalso ((succ_ne_zero (by otype)).mp (osymm hlk)) (by otype)

set_option maxHeartbeats 2400000 in
theorem TypeEnvRel_ext_small {Δ g γ θ sh st D uD : VExpr}
    (hΔ : Tm env Γ Δ) (hg : Tm env Γ g) (hγ : Tm env Γ γ) (hθ : Tm env Γ θ)
    (hsh : Tm env Γ sh) (hst : Tm env Γ st) (hD : Tm env Γ D) (huD : Tm env Γ uD)
    (henv : Thm env Γ (TypeEnvRel Δ g γ θ sh st))
    (hDs : Thm env Γ (sortsOKT D =ₒ zero))
    (hDns : Thm env Γ (NoLargeSortT D =ₒ zero))
    (hDge1 : Thm env Γ (lit 1 ≤ₒ flevelT D γ))
    (hDle2 : Thm env Γ (flevelT D γ ≤ₒ lit 2))
    (hDbd : Thm env Γ (BDeriv natT Δ (domT (parSubT θ sh D) st) (domT (parSubT θ sh D) st) (sortE uD))) :
    Thm env Γ (TypeEnvRel (S (pair (domT (parSubT θ sh D) st) Δ)) (S (pair D g))
      (S (pair (sub (flevelT D γ) (lit 1)) γ)) (extSubT θ) (S sh) (extSt (parSubT θ sh D) st)) := by
  unfold TypeEnvRel at henv ⊢
  have hcs := Thm.conjE1 (by otype) (by otype) henv
  have r1 := Thm.conjE2 (by otype) (by otype) henv
  have hfl := Thm.conjE1 (by otype) (by otype) r1
  have r2 := Thm.conjE2 (by otype) (by otype) r1
  have hle3 := Thm.conjE1 (by otype) (by otype) r2
  have r3 := Thm.conjE2 (by otype) (by otype) r2
  have hc3 := Thm.conjE1 (by otype) (by otype) r3
  have r4 := Thm.conjE2 (by otype) (by otype) r3
  have hc4 := Thm.conjE1 (by otype) (by otype) r4
  have r5 := Thm.conjE2 (by otype) (by otype) r4
  have hsn := Thm.conjE1 (by otype) (by otype) r5
  have r6 := Thm.conjE2 (by otype) (by otype) r5
  have hch := Thm.conjE1 (by otype) (by otype) r6
  have r7 := Thm.conjE2 (by otype) (by otype) r6
  have hfv := Thm.conjE1 (by otype) (by otype) r7
  have r8 := Thm.conjE2 (by otype) (by otype) r7
  have hnsv := Thm.conjE1 (by otype) (by otype) r8
  have hvars := Thm.conjE2 (by otype) (by otype) r8
  have hDsm := isLargeT_zero_of_NoLargeSortT hD hγ hDns
  have hDle3 := le_trans (by otype) (litTy 2) (litTy 3) hDle2 (lit_le (by decide : 2 ≤ 3))
  have hD3 : Thm env Γ (flevelT D γ =ₒ lit 3 →ₒ isLargeFamT D =ₒ zero) := by
    ointro_c hf3; olift_c hDle2; orw_ [hf3] at hDle2
    exact Thm.exfalso (not_le_3_2 hDle2) (by otype)
  have hD4 : Thm env Γ (zero <ₒ isLargeT D γ →ₒ flevelT D γ =ₒ lit 2 →ₒ Case4HeadT D =ₒ zero) := by
    ointro_c hdl; ointro_c _hf; olift_c hDsm; olift_c hDsm; olift_c hdl
    orw_ [hDsm] at hdl; exact Thm.exfalso (not_lt_zero Obj.zeroTy hdl) (by otype)
  have hDsn : Thm env Γ (isLargeT D γ =ₒ zero →ₒ NoLargeSortT D =ₒ zero) := by
    ointro_c _h; olift_c hDns; exact hDns
  have hDhyg := Thm.conjE1 (by otype) (by otype) (bdefeq_hygiene_nat hΔ (by otype) (by otype) (by otype) hDbd hch)
  have hDfl' : Thm env Γ (flevelT (parSubT θ sh D) (stγ st) =ₒ flevelT D γ) :=
    flevelT_parSubT hθ hsh hD hγ (by otype) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))
  have hγe : Thm env Γ (stγ (extSt (parSubT θ sh D) st) =ₒ S (pair (sub (flevelT D γ) (lit 1)) (stγ st))) := by
    unfold extSt; orw_ [stγ_pack, hDfl']
  refine Thm.conjI (by otype) (by otype) (CtxSortsOKT_cons hg hD hcs hDs)
    (Thm.conjI (by otype) (by otype) (FLevelOKT_cons hg hγ hD hfl hDge1)
    (Thm.conjI (by otype) (by otype) (CtxFLevelLe3T_cons hg hγ hD hle3 hDle3)
    (Thm.conjI (by otype) (by otype) (CtxFLevel3IsLargeFamT_cons hg hγ hD hc3 hD3)
    (Thm.conjI (by otype) (by otype) (CtxCase4HeadT_cons hg hγ hD hc4 hD4)
    (Thm.conjI (by otype) (by otype) (CtxSmallNoLargeT_cons hg hγ hD hsn hDsn)
    (Thm.conjI (by otype) (by otype) (CtxHygieneT_cons hΔ (by otype) hch hDhyg)
    (Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_))))))))
  · ointro_c; olift_c hfv; olift_c hγe
    refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
    · ointro_c hi0; olift_c hγe
      orw_ [hi0, nthBvarT_extSubT_zero (by otype) (by otype), hγe, nthLvlT_zero_cons]
      unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, flevelT_bvar0, nthLvlT_zero_cons]
    · ointro_c; ointro_c hiS; olift_c hfv; olift_c hγe
      have s := Thm.allE hfv (by otype : Tm env _ (.bvar 1)); onorm_c at s
      orw_ [hiS, nthBvarT_extSubT_succ (by otype) (by otype) (by otype), hγe,
        flevelT_lift1_zero (by otype) (by otype) (by otype), nthLvlT_succ_cons, s]
  · ointro_c; olift_c hnsv
    refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
    · ointro_c hi0; orw_ [hi0, nthBvarT_extSubT_zero (by otype) (by otype)]
      unfold bvarE; exact NoLargeSortT_bvar Obj.zeroTy
    · ointro_c; ointro_c hiS; olift_c hnsv
      have s := Thm.allE hnsv (by otype : Tm env _ (.bvar 1)); onorm_c at s
      orw_ [hiS, nthBvarT_extSubT_succ (by otype) (by otype) (by otype), NoLargeSortT_liftT (litTy 1) (by otype) Obj.zeroTy, s]
  · ointro_c; ointro_c; ointro_c hlk
    olift_c hvars; olift_c hvars; olift_c hvars
    olift_c hc3; olift_c hc3; olift_c hc3
    olift_c hfv; olift_c hfv; olift_c hfv
    olift_c hnsv; olift_c hnsv; olift_c hnsv
    olift_c hDns; olift_c hDns; olift_c hDns
    olift_c hDle2; olift_c hDle2; olift_c hDle2
    olift_c hDfl'; olift_c hDfl'; olift_c hDfl'
    olift_c hγe; olift_c hγe; olift_c hγe
    refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
    · ointro_c hi0; olift_c hlk; olift_c hDns; olift_c hDle2; olift_c hDfl'; olift_c hγe; olift_c hnsv
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hi0
      orw_ [hi0, lookT_cons_zero (by otype) (by otype)] at hlk
      have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
      orw_ [hi0, hAeq, nthBvarT_extSubT_zero (by otype) (by otype), parSubT_ext_lift1_zero (by otype) (by otype) (by otype)]
      have hD'ns : Thm env Γc (NoLargeSortT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) =ₒ zero) :=
        NoLargeSortT_parSubT (by otype) (by otype) (by otype) hDns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
      have hD'sm := isLargeT_zero_of_NoLargeSortT (by otype : Tm env Γc (liftT (lit 1) (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) zero))
        (by otype : Tm env Γc (stγ (extSt (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift)))
        (by orw_ [NoLargeSortT_liftT (litTy 1) (by otype) Obj.zeroTy]; exact hD'ns)
      have hflD1 : Thm env Γc (flevelT (liftT (lit 1) (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) zero)
          (stγ (extSt (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift)) =ₒ
          flevelT D.lift.lift.lift.lift γ.lift.lift.lift.lift) := by
        orw_ [hγe, flevelT_lift1_zero (by otype) (by otype) (by otype), hDfl']
      dsimp only [Γc] at hD'sm hflD1
      unfold KrCasesOK
      refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_))
      · ointro_c _hf1; unfold KrCase1OK
        exact Thm.conjI (by otype) (by otype) (AppCompatAll_of_mod_ne4 (bvarETy Obj.zeroTy) (mod7_bvar_ne4 Obj.zeroTy))
          (AppCompatAll_of_mod_ne4 (bvarETy Obj.zeroTy) (mod7_bvar_ne4 Obj.zeroTy))
      · ointro_c hf2; ointro_c _hsm; olift_c hf2; olift_c hflD1; olift_c hflD1; olift_c hDfl'; olift_c hDfl'; olift_c hγe; olift_c hγe
        let Γc2 := (fun {Γ} (_ : Thm env Γ _) => Γ) _hsm
        orw_ [hflD1] at hf2
        unfold KrCase2OK
        refine Thm.conjI (by otype) (by otype) (AppCompatAll_of_mod_ne4 (bvarETy Obj.zeroTy) (mod7_bvar_ne4 Obj.zeroTy))
          (Thm.conjI (by otype) (by otype) (AppCompatAll_of_mod_ne4 (bvarETy Obj.zeroTy) (mod7_bvar_ne4 Obj.zeroTy)) ?_)
        have hkr_b0 : Thm env Γc2 (krT (bvarE zero) (extSt (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift D.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift) =ₒ bvarE zero) := by
          unfold extSt; orw_ [krT_bvar Obj.zeroTy (by otype), stγ_pack, stK_pack, stSh_pack, nthLvlT_zero_cons, hDfl', hf2, lit_sub 2 1]
          rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, nthBvarT_zero_cons]
        have hdom_eq : Thm env Γc2 (domT (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift D.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift =ₒ
            krT (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift D.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift) :=
          domT_of_flevel_ge2 (by otype) (by otype) (by orw_ [hDfl', hf2]; exact le_refl (litTy 2))
        have hDps : Tm env Γc2 (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift D.lift.lift.lift.lift.lift.lift) := by otype
        have hkr_ext := krT_lift1_ext hDps hDps (by otype : Tm env Γc2 st.lift.lift.lift.lift.lift.lift)
        orw_ [hkr_b0, hkr_ext, ← hdom_eq]
        exact bbvar (lookT_cons_zero (by otype) (by otype))
      · ointro_c hf3; olift_c hflD1; olift_c hDle2; orw_ [hflD1] at hf3; orw_ [hf3] at hDle2
        exact Thm.exfalso (not_le_3_2 hDle2) (by otype)
      · ointro_c _hf2; ointro_c hlg; olift_c hD'sm; olift_c hD'sm; orw_ [hD'sm] at hlg
        exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)
    · ointro_c; ointro_c hiS; olift_c hlk; olift_c hvars; olift_c hc3; olift_c hfv; olift_c hnsv
      orw_ [hiS, lookT_cons_succ (by otype) (by otype) (by otype)] at hlk
      refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
      · ointro_c hz; olift_c hlk; orw_ [hz, ifzT_zero] at hlk
        exact Thm.exfalso ((zero_ne_succ (by otype)).mp hlk) (by otype)
      · ointro_c; ointro_c hS; olift_c hlk; olift_c hlk; olift_c hvars; olift_c hvars; olift_c hc3; olift_c hc3; olift_c hfv; olift_c hfv; olift_c hnsv; olift_c hnsv; olift_c hiS; olift_c hiS
        let Γc3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
        orw_ [hS, ifzT_succ, sub_one_succ] at hlk
        have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
        have hθ3 : Tm env Γc3 θ.lift.lift.lift.lift.lift.lift.lift := by otype
        have hsh3 : Tm env Γc3 sh.lift.lift.lift.lift.lift.lift.lift := by otype
        have hnth := nthBvarT_extSubT_succ (by otype : Tm env Γc3 (.bvar 3)) hθ3 hsh3
        have hps := parSubT_ext_lift1_zero hθ3 hsh3 (by otype : Tm env Γc3 (.bvar 1))
        orw_ [hiS, hAeq, hnth, hps]
        have sv := Thm.allE (Thm.allE hvars (by otype : Tm env Γc3 (.bvar 3))) (by otype : Tm env Γc3 (.bvar 1))
        onorm_c at sv
        have h3lf : Thm env Γc3 (flevelT (parSubT θ.lift.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift.lift (.bvar 1)) (stγ st.lift.lift.lift.lift.lift.lift.lift) =ₒ lit 3 →ₒ
            isLargeFamT (parSubT θ.lift.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift.lift (.bvar 1)) =ₒ zero) := by
          dsimp only [Γc3] at hc3 hfv hnsv hS ⊢
          ointro_c hf3; olift_c hc3; olift_c hfv; olift_c hnsv; olift_c hS
          let Γc4 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
          have hflA := flevelT_parSubT (by otype : Tm env Γc4 θ.lift.lift.lift.lift.lift.lift.lift.lift)
            (by otype : Tm env Γc4 sh.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc4 (.bvar 2))
            (by otype : Tm env Γc4 γ.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc4 (stγ st.lift.lift.lift.lift.lift.lift.lift.lift))
            (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))
          orw_ [hflA] at hf3
          have s3 := Thm.allE (Thm.allE hc3 (by otype : Tm env Γc4 (.bvar 4))) (by otype : Tm env Γc4 (.bvar 2))
          onorm_c at s3
          exact isLargeFamT_parSubT (by otype : Tm env Γc4 θ.lift.lift.lift.lift.lift.lift.lift.lift)
            (by otype : Tm env Γc4 sh.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc4 (.bvar 2)) ((s3.mp hS).mp hf3)
            (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
        exact KrCasesOK_lift1
          (by otype : Tm env Γc3 (domT (parSubT θ.lift.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift.lift D.lift.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γc3 Δ.lift.lift.lift.lift.lift.lift.lift)
          (by otype : Tm env Γc3 (parSubT θ.lift.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift.lift D.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γc3 (nthBvarT (.bvar 3) θ.lift.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γc3 (nthBvarT (.bvar 3) θ.lift.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift.lift))
          (by otype : Tm env Γc3 (parSubT θ.lift.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift.lift (.bvar 1)))
          (by otype : Tm env Γc3 st.lift.lift.lift.lift.lift.lift.lift)
          h3lf (sv.mp hS)

theorem TypeEnvRel_beta_cons {Δ g γ θ sh st D a : VExpr}
    (hΔ : Tm env Γ Δ) (hg : Tm env Γ g) (hγ : Tm env Γ γ) (hθ : Tm env Γ θ)
    (hsh : Tm env Γ sh) (hst : Tm env Γ st) (hD : Tm env Γ D) (ha : Tm env Γ a)
    (henv : Thm env Γ (TypeEnvRel Δ g γ θ sh st))
    (hDs : Thm env Γ (sortsOKT D =ₒ zero))
    (hDge1 : Thm env Γ (lit 1 ≤ₒ flevelT D γ))
    (hDle3 : Thm env Γ (flevelT D γ ≤ₒ lit 3))
    (hD3 : Thm env Γ (flevelT D γ =ₒ lit 3 →ₒ isLargeFamT D =ₒ zero))
    (hD4 : Thm env Γ (zero <ₒ isLargeT D γ →ₒ flevelT D γ =ₒ lit 2 →ₒ Case4HeadT D =ₒ zero))
    (hDsn : Thm env Γ (isLargeT D γ =ₒ zero →ₒ NoLargeSortT D =ₒ zero))
    (hans : Thm env Γ (NoLargeSortT a =ₒ zero))
    (hafl : Thm env Γ (flevelT a γ =ₒ sub (flevelT D γ) (lit 1)))
    (haok : Thm env Γ (KrCasesOK Δ (parSubT θ sh a) (parSubT θ sh a) (parSubT θ sh D) st)) :
    Thm env Γ (TypeEnvRel Δ (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair (parSubT θ sh a) θ)) sh st) := by
  unfold TypeEnvRel at henv ⊢
  have hcs := Thm.conjE1 (by otype) (by otype) henv
  have r1 := Thm.conjE2 (by otype) (by otype) henv
  have hfl := Thm.conjE1 (by otype) (by otype) r1
  have r2 := Thm.conjE2 (by otype) (by otype) r1
  have hle3 := Thm.conjE1 (by otype) (by otype) r2
  have r3 := Thm.conjE2 (by otype) (by otype) r2
  have hc3 := Thm.conjE1 (by otype) (by otype) r3
  have r4 := Thm.conjE2 (by otype) (by otype) r3
  have hc4 := Thm.conjE1 (by otype) (by otype) r4
  have r5 := Thm.conjE2 (by otype) (by otype) r4
  have hsn := Thm.conjE1 (by otype) (by otype) r5
  have r6 := Thm.conjE2 (by otype) (by otype) r5
  have hch := Thm.conjE1 (by otype) (by otype) r6
  have r7 := Thm.conjE2 (by otype) (by otype) r6
  have hfv := Thm.conjE1 (by otype) (by otype) r7
  have r8 := Thm.conjE2 (by otype) (by otype) r7
  have hnsv := Thm.conjE1 (by otype) (by otype) r8
  have hvars := Thm.conjE2 (by otype) (by otype) r8
  have hafl' : Thm env Γ (flevelT (parSubT θ sh a) (stγ st) =ₒ sub (flevelT D γ) (lit 1)) := by
    orw_ [flevelT_parSubT hθ hsh ha hγ (by otype) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), hafl]
  have hans' : Thm env Γ (NoLargeSortT (parSubT θ sh a) =ₒ zero) :=
    NoLargeSortT_parSubT hθ hsh ha hans (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
  refine Thm.conjI (by otype) (by otype) (CtxSortsOKT_cons hg hD hcs hDs)
    (Thm.conjI (by otype) (by otype) (FLevelOKT_cons hg hγ hD hfl hDge1)
    (Thm.conjI (by otype) (by otype) (CtxFLevelLe3T_cons hg hγ hD hle3 hDle3)
    (Thm.conjI (by otype) (by otype) (CtxFLevel3IsLargeFamT_cons hg hγ hD hc3 hD3)
    (Thm.conjI (by otype) (by otype) (CtxCase4HeadT_cons hg hγ hD hc4 hD4)
    (Thm.conjI (by otype) (by otype) (CtxSmallNoLargeT_cons hg hγ hD hsn hDsn)
    (Thm.conjI (by otype) (by otype) hch
    (Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_))))))))
  · ointro_c; olift_c hfv; olift_c hafl'
    refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
    · ointro_c hi0; olift_c hafl'; orw_ [hi0, nthBvarT_zero_cons, nthLvlT_zero_cons]; exact hafl'
    · ointro_c; ointro_c hiS; olift_c hfv
      have s := Thm.allE hfv (by otype : Tm env _ (.bvar 1)); onorm_c at s
      orw_ [hiS, nthBvarT_succ_cons, nthLvlT_succ_cons, s]
  · ointro_c; olift_c hnsv; olift_c hans'
    refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
    · ointro_c hi0; olift_c hans'; orw_ [hi0, nthBvarT_zero_cons]; exact hans'
    · ointro_c; ointro_c hiS; olift_c hnsv
      have s := Thm.allE hnsv (by otype : Tm env _ (.bvar 1)); onorm_c at s
      orw_ [hiS, nthBvarT_succ_cons, s]
  · ointro_c; ointro_c; ointro_c hlk
    olift_c hvars; olift_c hvars; olift_c hvars
    olift_c haok; olift_c haok; olift_c haok
    refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
    · ointro_c hi0; olift_c hlk; olift_c haok
      orw_ [hi0, lookT_cons_zero (by otype) (by otype)] at hlk
      have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
      orw_ [hi0, hAeq, nthBvarT_zero_cons, parSubT_cons_lift1_zero (by otype) (by otype) (by otype) (by otype)]
      exact haok
    · ointro_c; ointro_c hiS; olift_c hlk; olift_c hvars
      orw_ [hiS, lookT_cons_succ (by otype) (by otype) (by otype)] at hlk
      refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
      · ointro_c hz; olift_c hlk; orw_ [hz, ifzT_zero] at hlk
        exact Thm.exfalso ((zero_ne_succ (by otype)).mp hlk) (by otype)
      · ointro_c; ointro_c hS; olift_c hlk; olift_c hlk; olift_c hvars; olift_c hvars; olift_c hiS; olift_c hiS
        orw_ [hS, ifzT_succ, sub_one_succ] at hlk
        have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
        orw_ [hiS, hAeq, nthBvarT_succ_cons, parSubT_cons_lift1_zero (by otype) (by otype) (by otype) (by otype)]
        have sv := Thm.allE (Thm.allE hvars (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 1))
        onorm_c at sv; exact sv.mp hS

end Part3Laws

end
end Incomplete.RealizeObj
