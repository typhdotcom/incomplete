module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.RealizeKrEnv

/-!
# Auxiliary Lemmas for Type-Level Realizability Soundness (`RealizeKrAux`)

Supporting infrastructure for Theorem A (`kr_sound_obj` in `RealizeKrSound.lean`):
1. **`LiftStRelAt` and `rzFamTyT_LiftStRel`**: lifting `rzFamTyT` across an arbitrary
   `LiftStRel m st st'` using separate source/target cutoffs `(ks, kt)`.
2. **`KrCasesOKFull` and `TypeEnvRelFull`**: enriching `KrCasesOK` and `TypeEnvRel` with
   `¬(Case4BaseT A = 0) → AppCompatAll e1 ∧ AppCompatAll e2`, together with `zero`,
   `ext_small_hyg`, `ext_small`, `beta_cons_raw`, `beta_cons`, and `lift` combinators.
3. **Target combinators**:
   - `BDeriv_eta_dom`: uniform eta over `domT D st` (using `proofIrrel` on `trueST` when
     `flevel D = 1`, and `BDeriv.eta` directly when `flevel D = 2`).
   - `BDeriv_iota{Zero,Succ}{Lhs,Rhs}_beta`: target beta-reductions for `Case4AppCompat` in `extra`.
   - `krT_inst_Case4BaseT_body` and `BDeriv_Case4BaseT_body_congr`: target body transport for
     `appDF` Subcase B (large motive application).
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

section LocalHelpers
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

private theorem liftTm_liftT1_comm {m e k : VExpr}
    (hm : Tm env Γ m) (he : Tm env Γ e) (hk : Tm env Γ k) :
    Thm env Γ (liftT (lit 1) (liftT m e k) zero =ₒ liftT m (liftT (lit 1) e zero) (S k)) := by
  have hgen : Thm env Γ (∀ₒ n, liftT (lit 1) (liftT n e.lift k.lift) zero =ₒ
      liftT n (liftT (lit 1) e.lift zero) (S k.lift)) := by
    refine Thm.ind (by otype) ?_ ?_
    · onorm_c; orw_ [liftT_zero_n he hk, liftT_zero_n (by otype) (STy hk)]
    · ointro_c ih
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ih
      have hn : Tm env Γc (.bvar 1) := by otype
      have he' : Tm env Γc e.lift.lift := by otype
      have hk' : Tm env Γc k.lift.lift := by otype
      have h1 := liftT_liftT_absorb hn he' hk' hk' (le_refl hk') (le_add_right hk' hn)
      have h2 := liftT_liftT_comm (litTy 1) (by otype : Tm env Γc (liftT (.bvar 1) e.lift.lift k.lift.lift))
        Obj.zeroTy hk' (zero_le hk')
      have h3 := liftT_liftT_absorb hn (by otype : Tm env Γc (liftT (lit 1) e.lift.lift zero))
        (STy hk') (STy hk') (le_refl (STy hk')) (le_add_right (STy hk') hn)
      orw_ [← h1, h2, ih, h3]
  have s := Thm.allE hgen hm; onorm_c at s; exact s

theorem liftTm_krPiPropSmallT {m kD kB k : VExpr}
    (hm : Tm env Γ m) (hkD : Tm env Γ kD) (hkB : Tm env Γ kB) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (krPiPropSmallT kD kB) k =ₒ
      krPiPropSmallT (liftT m kD k) (liftT m kB (S k))) := by
  have hgen : Thm env Γ (∀ₒ n, liftT n (krPiPropSmallT kD.lift kB.lift) k.lift =ₒ
      krPiPropSmallT (liftT n kD.lift k.lift) (liftT n kB.lift (S k.lift))) := by
    refine Thm.ind (by otype) ?_ ?_
    · onorm_c; orw_ [liftT_zero_n (by otype) hk, liftT_zero_n hkD hk, liftT_zero_n hkB (STy hk)]
    · ointro_c ih
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ih
      have hn : Tm env Γc (.bvar 1) := by otype
      have hk' : Tm env Γc k.lift.lift := by otype
      have hD' : Tm env Γc kD.lift.lift := by otype
      have hB' : Tm env Γc kB.lift.lift := by otype
      have h1 := liftT_liftT_absorb hn (krPiPropSmallTTy hD' hB') hk' hk' (le_refl hk') (le_add_right hk' hn)
      have h2 := liftT_liftT_absorb hn hD' hk' hk' (le_refl hk') (le_add_right hk' hn)
      have h3 := liftT_liftT_absorb hn hB' (STy hk') (STy hk') (le_refl (STy hk')) (le_add_right (STy hk') hn)
      have hs := liftT1_krPiPropSmallT (by otype : Tm env Γc (liftT (.bvar 1) kD.lift.lift k.lift.lift))
        (by otype : Tm env Γc (liftT (.bvar 1) kB.lift.lift (S k.lift.lift))) hk'
      orw_ [← h1, ih, hs, h2, h3]
  have s := Thm.allE hgen hm; onorm_c at s; exact s

theorem liftTm_krPiPropLargeT {m kD rD kB k : VExpr}
    (hm : Tm env Γ m) (hkD : Tm env Γ kD) (hrD : Tm env Γ rD) (hkB : Tm env Γ kB) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (krPiPropLargeT kD rD kB) k =ₒ
      krPiPropLargeT (liftT m kD k) (liftT m rD k) (liftT m kB (S k))) := by
  have hgen : Thm env Γ (∀ₒ n, liftT n (krPiPropLargeT kD.lift rD.lift kB.lift) k.lift =ₒ
      krPiPropLargeT (liftT n kD.lift k.lift) (liftT n rD.lift k.lift) (liftT n kB.lift (S k.lift))) := by
    refine Thm.ind (by otype) ?_ ?_
    · onorm_c; orw_ [liftT_zero_n (by otype) hk, liftT_zero_n hkD hk, liftT_zero_n hrD hk, liftT_zero_n hkB (STy hk)]
    · ointro_c ih
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ih
      have hn : Tm env Γc (.bvar 1) := by otype
      have hk' : Tm env Γc k.lift.lift := by otype
      have hD' : Tm env Γc kD.lift.lift := by otype
      have hr' : Tm env Γc rD.lift.lift := by otype
      have hB' : Tm env Γc kB.lift.lift := by otype
      have h1 := liftT_liftT_absorb hn (krPiPropLargeTTy hD' hr' hB') hk' hk' (le_refl hk') (le_add_right hk' hn)
      have h2 := liftT_liftT_absorb hn hD' hk' hk' (le_refl hk') (le_add_right hk' hn)
      have h3 := liftT_liftT_absorb hn hr' hk' hk' (le_refl hk') (le_add_right hk' hn)
      have h4 := liftT_liftT_absorb hn hB' (STy hk') (STy hk') (le_refl (STy hk')) (le_add_right (STy hk') hn)
      have hs := liftT1_krPiPropLargeT (by otype : Tm env Γc (liftT (.bvar 1) kD.lift.lift k.lift.lift))
        (by otype : Tm env Γc (liftT (.bvar 1) rD.lift.lift k.lift.lift))
        (by otype : Tm env Γc (liftT (.bvar 1) kB.lift.lift (S k.lift.lift))) hk'
      orw_ [← h1, ih, hs, h2, h3, h4]
  have s := Thm.allE hgen hm; onorm_c at s; exact s

theorem liftTm_rzPiSmallT {m kD kB rB k : VExpr}
    (hm : Tm env Γ m) (hkD : Tm env Γ kD) (hkB : Tm env Γ kB) (hrB : Tm env Γ rB) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (rzPiSmallT kD kB rB) k =ₒ
      rzPiSmallT (liftT m kD k) (liftT m kB (S k)) (liftT m rB (S k))) := by
  have hgen : Thm env Γ (∀ₒ n, liftT n (rzPiSmallT kD.lift kB.lift rB.lift) k.lift =ₒ
      rzPiSmallT (liftT n kD.lift k.lift) (liftT n kB.lift (S k.lift)) (liftT n rB.lift (S k.lift))) := by
    refine Thm.ind (by otype) ?_ ?_
    · onorm_c; orw_ [liftT_zero_n (by otype) hk, liftT_zero_n hkD hk, liftT_zero_n hkB (STy hk), liftT_zero_n hrB (STy hk)]
    · ointro_c ih
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ih
      have hn : Tm env Γc (.bvar 1) := by otype
      have hk' : Tm env Γc k.lift.lift := by otype
      have hD' : Tm env Γc kD.lift.lift := by otype
      have hB' : Tm env Γc kB.lift.lift := by otype
      have hr' : Tm env Γc rB.lift.lift := by otype
      have h1 := liftT_liftT_absorb hn (rzPiSmallTTy hD' hB' hr') hk' hk' (le_refl hk') (le_add_right hk' hn)
      have h2 := liftT_liftT_absorb hn hD' hk' hk' (le_refl hk') (le_add_right hk' hn)
      have h3 := liftT_liftT_absorb hn hB' (STy hk') (STy hk') (le_refl (STy hk')) (le_add_right (STy hk') hn)
      have h4 := liftT_liftT_absorb hn hr' (STy hk') (STy hk') (le_refl (STy hk')) (le_add_right (STy hk') hn)
      have hs := liftT1_rzPiSmallT (by otype : Tm env Γc (liftT (.bvar 1) kD.lift.lift k.lift.lift))
        (by otype : Tm env Γc (liftT (.bvar 1) kB.lift.lift (S k.lift.lift)))
        (by otype : Tm env Γc (liftT (.bvar 1) rB.lift.lift (S k.lift.lift))) hk'
      orw_ [← h1, ih, hs, h2, h3, h4]
  have s := Thm.allE hgen hm; onorm_c at s; exact s

theorem liftTm_rzPiLargeT {m kD rD kB rB k : VExpr}
    (hm : Tm env Γ m) (hkD : Tm env Γ kD) (hrD : Tm env Γ rD) (hkB : Tm env Γ kB) (hrB : Tm env Γ rB) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (rzPiLargeT kD rD kB rB) k =ₒ
      rzPiLargeT (liftT m kD k) (liftT m rD k) (liftT m kB (S k)) (liftT m rB (S k))) := by
  have hgen : Thm env Γ (∀ₒ n, liftT n (rzPiLargeT kD.lift rD.lift kB.lift rB.lift) k.lift =ₒ
      rzPiLargeT (liftT n kD.lift k.lift) (liftT n rD.lift k.lift)
        (liftT n kB.lift (S k.lift)) (liftT n rB.lift (S k.lift))) := by
    refine Thm.ind (by otype) ?_ ?_
    · onorm_c; orw_ [liftT_zero_n (by otype) hk, liftT_zero_n hkD hk, liftT_zero_n hrD hk, liftT_zero_n hkB (STy hk), liftT_zero_n hrB (STy hk)]
    · ointro_c ih
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ih
      have hn : Tm env Γc (.bvar 1) := by otype
      have hk' : Tm env Γc k.lift.lift := by otype
      have hD' : Tm env Γc kD.lift.lift := by otype
      have hrD' : Tm env Γc rD.lift.lift := by otype
      have hB' : Tm env Γc kB.lift.lift := by otype
      have hrB' : Tm env Γc rB.lift.lift := by otype
      have h1 := liftT_liftT_absorb hn (rzPiLargeTTy hD' hrD' hB' hrB') hk' hk' (le_refl hk') (le_add_right hk' hn)
      have h2 := liftT_liftT_absorb hn hD' hk' hk' (le_refl hk') (le_add_right hk' hn)
      have h3 := liftT_liftT_absorb hn hrD' hk' hk' (le_refl hk') (le_add_right hk' hn)
      have h4 := liftT_liftT_absorb hn hB' (STy hk') (STy hk') (le_refl (STy hk')) (le_add_right (STy hk') hn)
      have h5 := liftT_liftT_absorb hn hrB' (STy hk') (STy hk') (le_refl (STy hk')) (le_add_right (STy hk') hn)
      have hs := liftT1_rzPiLargeT (by otype : Tm env Γc (liftT (.bvar 1) kD.lift.lift k.lift.lift))
        (by otype : Tm env Γc (liftT (.bvar 1) rD.lift.lift k.lift.lift))
        (by otype : Tm env Γc (liftT (.bvar 1) kB.lift.lift (S k.lift.lift)))
        (by otype : Tm env Γc (liftT (.bvar 1) rB.lift.lift (S k.lift.lift))) hk'
      orw_ [← h1, ih, hs, h2, h3, h4, h5]
  have s := Thm.allE hgen hm; onorm_c at s; exact s

theorem liftT_predTyCode {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m predTyCode k =ₒ predTyCode) := by
  unfold predTyCode
  exact liftT_closed_expr predTy 0 (by simp [predTy, nat, VExpr.ClosedN]) hm hk (zero_le hk)

private theorem liftT_truePredCode {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m truePredCode k =ₒ truePredCode) := by
  unfold truePredCode
  exact liftT_closed_expr truePred 0 (by simp [truePred, nat, trueS, VExpr.ClosedN]) hm hk (zero_le hk)

theorem liftT_rzNatCode {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m rzNatCode k =ₒ rzNatCode) := by
  unfold rzNatCode
  have hcl : rzNat.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) (rzNatTy (env := bounded natEnv) (Γ := []))).1
  exact liftT_closed_expr rzNat 0 hcl hm hk (zero_le hk)

theorem liftT_natCode {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m natCode k =ₒ natCode) := by
  unfold natCode
  exact liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) hm hk (zero_le hk)

private theorem liftT_zero_expr {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (numT (encExpr Incomplete.zero)) k =ₒ numT (encExpr Incomplete.zero)) :=
  liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) hm hk (zero_le hk)

private theorem liftT_succ_expr {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (numT (encExpr Incomplete.succ)) k =ₒ numT (encExpr Incomplete.succ)) :=
  liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hm hk (zero_le hk)

private theorem liftT_recConstT_k {m u k : VExpr} (hm : Tm env Γ m) (hu : Tm env Γ u) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (recConstT u) k =ₒ recConstT u) := by
  unfold recConstT tagT; exact liftT_const hm (by otype) hk

theorem HygieneT_trueST : Thm env Γ (HygieneT trueST =ₒ zero) :=
  Thm.conjE1 (by otype) (by otype)
    (bdefeq_hygiene_nat Obj.zeroTy trueSTTy trueSTTy (litTy 1) (BDeriv_trueS_ty Obj.zeroTy) CtxHygieneT_zero)

private theorem mod7_bvar_ne4 {i : VExpr} (hi : Tm env Γ i) :
    Thm env Γ (¬ₒ (mod 7 (bvarE i) =ₒ lit 4)) := by
  ointro_c h
  have hm : Thm env ((mod 7 (bvarE i) =ₒ lit 4) :: Γ) (mod 7 (bvarE i.lift) =ₒ zero) := by
    unfold bvarE tagT; rw [lit_zero]; exact mod_tag (k := 7) (by decide) (weakNat hi) Obj.zeroTy (lit_lt (by decide : 0 < 7))
  orw_ [hm] at h; exact (lit_ne (i := 0) (j := 4) (by decide)).mp h

theorem numT_bvar_eq (i : Nat) : Thm env Γ (numT (encExpr (.bvar i)) =ₒ bvarE (lit i)) := by
  unfold bvarE tagT; rw [lit_zero]; orw_ [numT_enc_bvar_mul i, numT_lit i, add_zero]

private theorem lit_le {a b : Nat} (h : a ≤ b) : Thm env Γ (lit a ≤ₒ lit b) := by
  show Thm env Γ (sub (lit a) (lit b) =ₒ zero)
  orw_ [lit_sub a b]; rw [Nat.sub_eq_zero_of_le h]; exact Thm.refl Obj.zeroTy

private theorem liftTm_applyLargeT {m kf va ka k : VExpr}
    (hm : Tm env Γ m) (hkf : Tm env Γ kf) (hva : Tm env Γ va) (hka : Tm env Γ ka) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (applyLargeT kf va ka) k =ₒ
      applyLargeT (liftT m kf k) va (liftT m ka k)) := by
  have hgen : Thm env Γ (∀ₒ n, liftT n (applyLargeT kf.lift va.lift ka.lift) k.lift =ₒ
      applyLargeT (liftT n kf.lift k.lift) va.lift (liftT n ka.lift k.lift)) := by
    refine Thm.ind (by otype) ?_ ?_
    · onorm_c; orw_ [liftT_zero_n (by otype) hk, liftT_zero_n hkf hk, liftT_zero_n hka hk]
    · ointro_c ih
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ih
      have hn : Tm env Γc (.bvar 1) := by otype
      have hk' : Tm env Γc k.lift.lift := by otype
      have hkf' : Tm env Γc kf.lift.lift := by otype
      have hva' : Tm env Γc va.lift.lift := by otype
      have hka' : Tm env Γc ka.lift.lift := by otype
      have h1 := liftT_liftT_absorb hn (applyLargeTTy hkf' hva' hka') hk' hk' (le_refl hk') (le_add_right hk' hn)
      have h2 := liftT_liftT_absorb hn hkf' hk' hk' (le_refl hk') (le_add_right hk' hn)
      have h3 := liftT_liftT_absorb hn hka' hk' hk' (le_refl hk') (le_add_right hk' hn)
      have hs := liftT1_applyLargeT (by otype : Tm env Γc (liftT (.bvar 1) kf.lift.lift k.lift.lift))
        hva' (by otype : Tm env Γc (liftT (.bvar 1) ka.lift.lift k.lift.lift)) hk'
      orw_ [← h1, ih, hs, h2, h3]
  have s := Thm.allE hgen hm; onorm_c at s; exact s

private theorem fst_div7_pi {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) :
    Thm env Γ (fst (div 7 (piE D B)) =ₒ D) := by
  unfold piE; orw_ [div_tag (k := 7) (by decide) (pairTy hD hB) (litTy 5) (lit_lt (by decide)), fst_pair hD hB]

private theorem snd_div7_pi {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) :
    Thm env Γ (snd (div 7 (piE D B)) =ₒ B) := by
  unfold piE; orw_ [div_tag (k := 7) (by decide) (pairTy hD hB) (litTy 5) (lit_lt (by decide)), snd_pair hD hB]

theorem snd_div7_tag5 {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) :
    Thm env Γ (snd (div 7 (tagT 7 5 (pair D B))) =ₒ B) := by
  orw_ [div_tag (k := 7) (by decide) (pairTy hD hB) (litTy 5) (lit_lt (by decide)), snd_pair hD hB]

theorem snd_div7_tag4 {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) :
    Thm env Γ (snd (div 7 (tagT 7 4 (pair D b))) =ₒ b) := by
  orw_ [div_tag (k := 7) (by decide) (pairTy hD hb) (litTy 4) (lit_lt (by decide)), snd_pair hD hb]

theorem bcongr_lr {T : Tables} {g e1 e1' e2 e2' A : VExpr}
    (he1 : Thm env Γ (e1 =ₒ e1')) (he2 : Thm env Γ (e2 =ₒ e2'))
    (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (h1 : Tm env Γ e1 := by otype) (h1' : Tm env Γ e1' := by otype)
    (h2 : Tm env Γ e2 := by otype) (h2' : Tm env Γ e2' := by otype) (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv T g e1' e2' A) := by
  orw_ [he1, he2] at h; exact h

private theorem flevelT_nat' {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (numT (encExpr nat)) γ =ₒ lit 2) := by
  have h := flevelT_of_expr nat [] (by simp [nat, VExpr.ClosedN]) (by simp [nat, ConstLevelsWF]) hγ
  simpa [consLits, Friedman.flevel, nat] using h

private theorem flevelT_zero' {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (numT (encExpr Incomplete.zero)) γ =ₒ lit 1) := by
  have h := flevelT_of_expr Incomplete.zero [] (by simp [Incomplete.zero, VExpr.ClosedN]) (by simp [Incomplete.zero, ConstLevelsWF]) hγ
  simpa [consLits, Friedman.flevel, Incomplete.zero] using h

private theorem flevelT_succ' {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (numT (encExpr Incomplete.succ)) γ =ₒ lit 1) := by
  have h := flevelT_of_expr Incomplete.succ [] (by simp [Incomplete.succ, VExpr.ClosedN]) (by simp [Incomplete.succ, ConstLevelsWF]) hγ
  simpa [consLits, Friedman.flevel, Incomplete.succ] using h

private theorem isLargeT_nat' {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeT (numT (encExpr nat)) γ =ₒ zero) := by
  unfold nat; orw_ [numT_enc_const ``Nat []]; exact isLargeT_const (by otype) (by otype) hγ

private theorem krT_nat' {st : VExpr} (hst : Tm env Γ st) :
    Thm env Γ (krT (numT (encExpr nat)) st =ₒ numT (encExpr nat)) := by
  have hfl := flevelT_nat' (by otype : Tm env Γ (stγ st))
  have hc : Thm env Γ (numT (encExpr nat) =ₒ constE (numT (encName ``Nat)) (numT (encList encLevel []))) := by
    unfold nat; exact numT_enc_const ``Nat []
  have hne : Thm env Γ (zero <ₒ eqzT (numT (encName ``Nat)) (numT (encName ``Nat.rec))) :=
    eqzT_pos_of_ne (numTTy _) (numTTy _) (Bimodal.numT_ne (by decide : encName ``Nat ≠ encName ``Nat.rec))
  orw_ [hc, krT_const, ← hc, hfl]
  rw [show lit 2 = S (lit 1) from rfl]
  orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]

private theorem krT_zero' {st : VExpr} (hst : Tm env Γ st) :
    Thm env Γ (krT (numT (encExpr Incomplete.zero)) st =ₒ numT (encExpr Incomplete.zero)) := by
  have hfl := flevelT_zero' (by otype : Tm env Γ (stγ st))
  have hc : Thm env Γ (numT (encExpr Incomplete.zero) =ₒ constE (numT (encName ``Nat.zero)) (numT (encList encLevel []))) := by
    have heq : encExpr Incomplete.zero = encExpr (.const ``Nat.zero []) := rfl
    rw [heq]; exact numT_enc_const ``Nat.zero []
  have hne : Thm env Γ (zero <ₒ eqzT (numT (encName ``Nat.zero)) (numT (encName ``Nat.rec))) :=
    eqzT_pos_of_ne (numTTy _) (numTTy _) (Bimodal.numT_ne (by decide : encName ``Nat.zero ≠ encName ``Nat.rec))
  orw_ [hc, krT_const, ← hc, hfl]
  rw [show lit 1 = S zero from rfl]
  orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]

private theorem krT_succ' {st : VExpr} (hst : Tm env Γ st) :
    Thm env Γ (krT (numT (encExpr Incomplete.succ)) st =ₒ numT (encExpr Incomplete.succ)) := by
  have hfl := flevelT_succ' (by otype : Tm env Γ (stγ st))
  have hc : Thm env Γ (numT (encExpr Incomplete.succ) =ₒ constE (numT (encName ``Nat.succ)) (numT (encList encLevel []))) := by
    unfold Incomplete.succ; exact numT_enc_const ``Nat.succ []
  have hne : Thm env Γ (zero <ₒ eqzT (numT (encName ``Nat.succ)) (numT (encName ``Nat.rec))) :=
    eqzT_pos_of_ne (numTTy _) (numTTy _) (Bimodal.numT_ne (by decide : encName ``Nat.succ ≠ encName ``Nat.rec))
  orw_ [hc, krT_const, ← hc, hfl]
  rw [show lit 1 = S zero from rfl]
  orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]

private theorem not_le_3_2 (h : Thm env Γ (lit 3 ≤ₒ lit 2)) : Thm env Γ falseS := by
  change Thm env Γ (sub (lit 3) (lit 2) =ₒ zero) at h
  orw_ [lit_sub 3 2] at h
  exact (succ_ne_zero Obj.zeroTy).mp h

theorem krT_app_ne4 {f a st : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st)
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

private theorem rzT_app_ne4 {f a st : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hne : Thm env Γ (¬ₒ (mod 7 f =ₒ lit 4))) :
    Thm env Γ (rzT (appE f a) st =ₒ
      ifzT (sub (flevelT f (stγ st)) (lit 1)) truePredCode (appE (rzT f st) (krT a st))) := by
  unfold rzT
  orw_ [krRzT_app_of_mod_ne4 hf ha hst hne]
  refine cases_zero_succ (by otype : Tm env Γ (flevelT f (stγ st))) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, zero_sub (litTy 1), ifzT_zero, ifzT_zero, fst_pair, snd_pair]
  · ointro_c; ointro_c hS; orw_ [hS, sub_one_succ (by otype), ifzT_succ, fst_pair, snd_pair]
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hz'; orw_ [hz', ifzT_zero, ifzT_zero]
    · ointro_c; ointro_c hS'; orw_ [hS', ifzT_succ, ifzT_succ]; unfold krT rzT; orefl

private theorem krLevelT_app_ne4 {f a st : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hne : Thm env Γ (¬ₒ (mod 7 f =ₒ lit 4))) :
    Thm env Γ (krLevelT (appE f a) st =ₒ
      ifzT (sub (flevelT f (stγ st)) (lit 1)) param0Code (krLevelT f st)) := by
  unfold krLevelT
  orw_ [krRzT_app_of_mod_ne4 hf ha hst hne]
  refine cases_zero_succ (by otype : Tm env Γ (flevelT f (stγ st))) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, zero_sub (litTy 1), ifzT_zero, ifzT_zero, snd_pair]
  · ointro_c; ointro_c hS; orw_ [hS, sub_one_succ (by otype), ifzT_succ, snd_pair]
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hz'; orw_ [hz', ifzT_zero, ifzT_zero]
    · ointro_c; ointro_c hS'; orw_ [hS', ifzT_succ, ifzT_succ]; unfold krLevelT; orefl

end LocalHelpers

/-! ### Part 1: `LiftStRelAt` and `rzFamTyT_LiftStRel` -/

/-- Pointwise state-lifting relation with source cutoff `ks` and target cutoff `kt`:
    `extSt` increments `(ks, kt) ↦ (S ks, S kt)`, while `largeBeta` increments `(ks, kt) ↦ (S ks, kt)`. -/
def LiftStRelAt (m ks kt st st' : VExpr) : VExpr :=
  ∀ₒ i,
    (i <ₒ ks.lift →ₒ
      nthLvlT i (stγ st'.lift) =ₒ nthLvlT i (stγ st.lift) ∧ₒ
      krT (bvarE i) st'.lift =ₒ liftT m.lift (krT (bvarE i) st.lift) kt.lift ∧ₒ
      rzT (bvarE i) st'.lift =ₒ liftT m.lift (rzT (bvarE i) st.lift) kt.lift ∧ₒ
      krLevelT (bvarE i) st'.lift =ₒ krLevelT (bvarE i) st.lift) ∧ₒ
    (ks.lift ≤ₒ i →ₒ
      nthLvlT (add i m.lift) (stγ st'.lift) =ₒ nthLvlT i (stγ st.lift) ∧ₒ
      krT (bvarE (add i m.lift)) st'.lift =ₒ liftT m.lift (krT (bvarE i) st.lift) kt.lift ∧ₒ
      rzT (bvarE (add i m.lift)) st'.lift =ₒ liftT m.lift (rzT (bvarE i) st.lift) kt.lift ∧ₒ
      krLevelT (bvarE (add i m.lift)) st'.lift =ₒ krLevelT (bvarE i) st.lift)

section LiftStRelAtSimpTy
variable {n c : Nat} {m ks kt st st' x : VExpr}

@[obj_simp] theorem LiftStRelAt_liftN :
    (LiftStRelAt m ks kt st st').liftN n c =
      LiftStRelAt (m.liftN n c) (ks.liftN n c) (kt.liftN n c) (st.liftN n c) (st'.liftN n c) := by
  simp only [LiftStRelAt, all_liftN_nr, conj_liftN, imp_liftN, EqN_liftN, sub_liftN_eq, zero_liftN,
    S_liftN_nr, nthLvlT_liftN, stγ_liftN, krT_liftN, rzT_liftN, krLevelT_liftN, bvarE_liftN,
    liftT_liftN, add_liftN, VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem LiftStRelAt_inst :
    (LiftStRelAt m ks kt st st').inst x c =
      LiftStRelAt (m.inst x c) (ks.inst x c) (kt.inst x c) (st.inst x c) (st'.inst x c) := by
  simp only [LiftStRelAt, all_inst_nr, conj_inst, imp_inst, EqN_inst, sub_inst_eq, zero_inst,
    S_inst_nr, nthLvlT_inst, stγ_inst, krT_inst, rzT_inst, krLevelT_inst, bvarE_inst,
    liftT_inst, add_inst, VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ, ite_true]

theorem LiftStRelAtTy {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
    (hm : Tm env Γ m) (hks : Tm env Γ ks) (hkt : Tm env Γ kt) (hst : Tm env Γ st) (hst' : Tm env Γ st') :
    env.HasType Γ (LiftStRelAt m ks kt st st') (.sort .zero) := by
  unfold LiftStRelAt; otype

end LiftStRelAtSimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine LiftStRelAtTy ?_ ?_ ?_ ?_ ?_) <;> otype))

section LiftStRelAtLaws
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 2400000

theorem LiftStRelAt_zero_of_LiftStRel {m st st' : VExpr}
    (hm : Tm env Γ m) (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hl : Thm env Γ (LiftStRel m st st')) :
    Thm env Γ (LiftStRelAt m zero zero st st') := by
  unfold LiftStRelAt
  ointro_c; olift_c hl
  refine Thm.conjI (by otype) (by otype)
    (by ointro_c hlt; exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)) ?_
  ointro_c _hle; olift_c hl
  let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) _hle
  have hi : Tm env Γc1 (.bvar 1) := by otype
  have hm1 : Tm env Γc1 m.lift.lift := by otype
  have hst1 : Tm env Γc1 st.lift.lift := by otype
  have hst1' : Tm env Γc1 st'.lift.lift := by otype
  have hbl := liftT_bvarE_ge hm1 hi Obj.zeroTy (zero_le hi)
  have hfl := LiftStRel_flevel hm1 hst1 hst1' (bvarETy hi) hl
  have hkr := LiftStRel_kr hm1 hst1 hst1' (bvarETy hi) hl
  have hrz := LiftStRel_rz hm1 hst1 hst1' (bvarETy hi) hl
  have hlv := LiftStRel_lvl hm1 hst1 hst1' (bvarETy hi) hl
  orw_ [hbl, add_comm hm1 hi] at hfl
  orw_ [hbl, add_comm hm1 hi] at hkr
  orw_ [hbl, add_comm hm1 hi] at hrz
  orw_ [hbl, add_comm hm1 hi] at hlv
  have hfl' : Thm env Γc1 (nthLvlT (add (.bvar 1) m.lift.lift) (stγ st'.lift.lift) =ₒ nthLvlT (.bvar 1) (stγ st.lift.lift)) := by
    unfold bvarE tagT at hfl; rw [lit_zero] at hfl
    orw_ [add_zero, add_zero, flevelT_bvar0, flevelT_bvar0] at hfl; exact hfl
  exact Thm.conjI (by otype) (by otype) hfl'
    (Thm.conjI (by otype) (by otype) hkr (Thm.conjI (by otype) (by otype) hrz hlv))

private theorem flevelT_LiftStRelAt_c :
    Thm env [] (∀ₒ e, ∀ₒ m, ∀ₒ k, ∀ₒ γ1, ∀ₒ γ2,
      (∀ₒ i, (i <ₒ k →ₒ nthLvlT i γ2 =ₒ nthLvlT i γ1) ∧ₒ
             (k ≤ₒ i →ₒ nthLvlT (add i m) γ2 =ₒ nthLvlT i γ1)) →ₒ
      flevelT (liftT m e k) γ2 =ₒ flevelT e γ1) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ m, ∀ₒ k, ∀ₒ γ1, ∀ₒ γ2,
      (∀ₒ i, (i <ₒ k →ₒ nthLvlT i γ2 =ₒ nthLvlT i γ1) ∧ₒ
             (k ≤ₒ i →ₒ nthLvlT (add i m) γ2 =ₒ nthLvlT i γ1)) →ₒ
      flevelT (liftT m (.bvar 4) k) γ2 =ₒ flevelT (.bvar 4) γ1)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hrel
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hrel
    have hi : Tm env Γc (.bvar 5) := by otype
    have hk : Tm env Γc (.bvar 3) := by otype
    have s := Thm.allE hrel hi; onorm_c at s
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge hi hk)
      (fun hlt => by
        olift_c s; onorm_c at hlt ⊢
        have h1 := (Thm.conjE1 (by otype) (by otype) s).mp hlt
        orw_ [liftT_bvar_lt (by otype) (by otype) (by otype) hlt, flevelT_bvar0, flevelT_bvar0, h1])
      (fun hle => by
        olift_c s; onorm_c at hle ⊢
        have h1 := (Thm.conjE2 (by otype) (by otype) s).mp hle
        orw_ [liftT_bvar_ge (by otype) (by otype) (by otype) hle, add_comm (by otype) (by otype), flevelT_bvar0, flevelT_bvar0, h1])
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _hrel
    orw_ [liftT_sort (by otype) (by otype) (by otype), flevelT_sort, flevelT_sort]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hrel
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hrel
    have hpf := Obj.pair_fst_snd (by otype : Tm env Γc (.bvar 5))
    have hc1 := flevelT_const (by otype : Tm env Γc (fst (.bvar 5))) (by otype : Tm env Γc (snd (.bvar 5))) (by otype : Tm env Γc (.bvar 1))
    have hc2 := flevelT_const (by otype : Tm env Γc (fst (.bvar 5))) (by otype : Tm env Γc (snd (.bvar 5))) (by otype : Tm env Γc (.bvar 2))
    unfold tagT at hc1 hc2
    orw_ [liftT_const (by otype) (by otype) (by otype), ← hpf, hc1, hc2]
  · onorm_c; ointro_c; ointro_c; ointro_c ihf; ointro_c _iha; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hrel
    olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf
    have sf := Thm.allE (Thm.allE (Thm.allE (Thm.allE ihf (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)))
      (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))
    onorm_c at sf
    orw_ [liftT_app (by otype) (by otype) (by otype) (by otype), flevelT_app, flevelT_app, sf.mp hrel]
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihb; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hrel
    olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD
    olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hrel
    have sD := Thm.allE (Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3)))
      (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1))
    onorm_c at sD; have hD := sD.mp hrel
    have hrel' : Thm env Γc (∀ₒ i,
        (i <ₒ S (.bvar 4) →ₒ nthLvlT i (S (pair (sub (flevelT (liftT (.bvar 5) (.bvar 9) (.bvar 4)) (.bvar 2)) (lit 1)) (.bvar 2))) =ₒ
          nthLvlT i (S (pair (sub (flevelT (.bvar 9) (.bvar 3)) (lit 1)) (.bvar 3)))) ∧ₒ
        (S (.bvar 4) ≤ₒ i →ₒ nthLvlT (add i (.bvar 5)) (S (pair (sub (flevelT (liftT (.bvar 5) (.bvar 9) (.bvar 4)) (.bvar 2)) (lit 1)) (.bvar 2))) =ₒ
          nthLvlT i (S (pair (sub (flevelT (.bvar 9) (.bvar 3)) (lit 1)) (.bvar 3))))) := by
      dsimp only [Γc] at hrel hD ⊢
      ointro_c; olift_c hrel; olift_c hD
      refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
      · ointro_c hz; olift_c hD
        refine Thm.conjI (by otype) (by otype)
          (by ointro_c _h; olift_c hz; olift_c hD; orw_ [hz, nthLvlT_zero_cons, nthLvlT_zero_cons, hD])
          (by ointro_c hle; olift_c hz; orw_ [hz] at hle; exact Thm.exfalso (not_lt_zero (by otype) hle) (by otype))
      · ointro_c; ointro_c hS; olift_c hrel
        have s := Thm.allE hrel (by otype : Tm env _ (.bvar 1)); onorm_c at s
        refine Thm.conjI (by otype) (by otype)
          (by ointro_c hlt; olift_c hS; olift_c s; orw_ [hS] at hlt
              have hlt' := le_of_succ_le_succ (by otype) (by otype) hlt
              orw_ [hS, nthLvlT_succ_cons, nthLvlT_succ_cons, (Thm.conjE1 (by otype) (by otype) s).mp hlt'])
          (by ointro_c hle; olift_c hS; olift_c s; orw_ [hS] at hle
              have hle' := le_of_succ_le_succ (by otype) (by otype) hle
              orw_ [hS, succ_add, nthLvlT_succ_cons, nthLvlT_succ_cons, (Thm.conjE2 (by otype) (by otype) s).mp hle'])
    have sb := Thm.allE (Thm.allE (Thm.allE (Thm.allE ihb (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (S (.bvar 3))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 8) (.bvar 2)) (lit 1)) (.bvar 2)))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (liftT (.bvar 4) (.bvar 8) (.bvar 3)) (.bvar 1)) (lit 1)) (.bvar 1))))
    onorm_c at sb
    orw_ [liftT_lam (by otype) (by otype) (by otype) (by otype), flevelT_lam, flevelT_lam, sb.mp hrel']
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hrel
    olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD
    olift_c ihB; olift_c ihB; olift_c ihB; olift_c ihB; olift_c ihB
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hrel
    have sD := Thm.allE (Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3)))
      (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1))
    onorm_c at sD; have hD := sD.mp hrel
    have hrel' : Thm env Γc (∀ₒ i,
        (i <ₒ S (.bvar 4) →ₒ nthLvlT i (S (pair (sub (flevelT (liftT (.bvar 5) (.bvar 9) (.bvar 4)) (.bvar 2)) (lit 1)) (.bvar 2))) =ₒ
          nthLvlT i (S (pair (sub (flevelT (.bvar 9) (.bvar 3)) (lit 1)) (.bvar 3)))) ∧ₒ
        (S (.bvar 4) ≤ₒ i →ₒ nthLvlT (add i (.bvar 5)) (S (pair (sub (flevelT (liftT (.bvar 5) (.bvar 9) (.bvar 4)) (.bvar 2)) (lit 1)) (.bvar 2))) =ₒ
          nthLvlT i (S (pair (sub (flevelT (.bvar 9) (.bvar 3)) (lit 1)) (.bvar 3))))) := by
      dsimp only [Γc] at hrel hD ⊢
      ointro_c; olift_c hrel; olift_c hD
      refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
      · ointro_c hz; olift_c hD
        refine Thm.conjI (by otype) (by otype)
          (by ointro_c _h; olift_c hz; olift_c hD; orw_ [hz, nthLvlT_zero_cons, nthLvlT_zero_cons, hD])
          (by ointro_c hle; olift_c hz; orw_ [hz] at hle; exact Thm.exfalso (not_lt_zero (by otype) hle) (by otype))
      · ointro_c; ointro_c hS; olift_c hrel
        have s := Thm.allE hrel (by otype : Tm env _ (.bvar 1)); onorm_c at s
        refine Thm.conjI (by otype) (by otype)
          (by ointro_c hlt; olift_c hS; olift_c s; orw_ [hS] at hlt
              have hlt' := le_of_succ_le_succ (by otype) (by otype) hlt
              orw_ [hS, nthLvlT_succ_cons, nthLvlT_succ_cons, (Thm.conjE1 (by otype) (by otype) s).mp hlt'])
          (by ointro_c hle; olift_c hS; olift_c s; orw_ [hS] at hle
              have hle' := le_of_succ_le_succ (by otype) (by otype) hle
              orw_ [hS, succ_add, nthLvlT_succ_cons, nthLvlT_succ_cons, (Thm.conjE2 (by otype) (by otype) s).mp hle'])
    have sB := Thm.allE (Thm.allE (Thm.allE (Thm.allE ihB (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (S (.bvar 3))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 8) (.bvar 2)) (lit 1)) (.bvar 2)))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (liftT (.bvar 4) (.bvar 8) (.bvar 3)) (.bvar 1)) (lit 1)) (.bvar 1))))
    onorm_c at sB
    orw_ [liftT_forallE (by otype) (by otype) (by otype) (by otype), flevelT_forallE, flevelT_forallE, sB.mp hrel']
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hrel
    olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih
    have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)))
      (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))
    onorm_c at s
    orw_ [liftT_proj (by otype) (by otype) (by otype) (by otype) (by otype), flevelT_proj (by otype) (by otype) (by otype) (by otype), flevelT_proj (by otype) (by otype) (by otype) (by otype), s.mp hrel]

theorem flevelT_LiftStRelAt {e m ks kt st st' : VExpr}
    (he : Tm env Γ e) (hm : Tm env Γ m) (hks : Tm env Γ ks) (hkt : Tm env Γ kt)
    (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hrel : Thm env Γ (LiftStRelAt m ks kt st st')) :
    Thm env Γ (flevelT (liftT m e ks) (stγ st') =ₒ flevelT e (stγ st)) := by
  have hγ : Thm env Γ (∀ₒ i, (i <ₒ ks.lift →ₒ nthLvlT i (stγ st'.lift) =ₒ nthLvlT i (stγ st.lift)) ∧ₒ
      (ks.lift ≤ₒ i →ₒ nthLvlT (add i m.lift) (stγ st'.lift) =ₒ nthLvlT i (stγ st.lift))) := by
    ointro_c; olift_c hrel
    have s := Thm.allE hrel (by otype : Tm env _ (.bvar 0)); onorm_c at s
    exact Thm.conjI (by otype) (by otype)
      (by ointro_c hlt; olift_c s; exact Thm.conjE1 (by otype) (by otype) ((Thm.conjE1 (by otype) (by otype) s).mp hlt))
      (by ointro_c hle; olift_c s; exact Thm.conjE1 (by otype) (by otype) ((Thm.conjE2 (by otype) (by otype) s).mp hle))
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (flevelT_LiftStRelAt_c (env := env)).weak0 he) hm) hks)
    (by otype : Tm env Γ (stγ st))) (by otype : Tm env Γ (stγ st'))
  onorm_c at s; exact s.mp hγ

private theorem isLargeT_LiftStRelAt_c :
    Thm env [] (∀ₒ e, ∀ₒ m, ∀ₒ k, ∀ₒ γ1, ∀ₒ γ2,
      (∀ₒ i, (i <ₒ k →ₒ nthLvlT i γ2 =ₒ nthLvlT i γ1) ∧ₒ
             (k ≤ₒ i →ₒ nthLvlT (add i m) γ2 =ₒ nthLvlT i γ1)) →ₒ
      isLargeT (liftT m e k) γ2 =ₒ isLargeT e γ1) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ m, ∀ₒ k, ∀ₒ γ1, ∀ₒ γ2,
      (∀ₒ i, (i <ₒ k →ₒ nthLvlT i γ2 =ₒ nthLvlT i γ1) ∧ₒ
             (k ≤ₒ i →ₒ nthLvlT (add i m) γ2 =ₒ nthLvlT i γ1)) →ₒ
      isLargeT (liftT m (.bvar 4) k) γ2 =ₒ isLargeT (.bvar 4) γ1)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _hrel
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (.bvar 5)) (by otype : Tm env _ (.bvar 3)))
      (fun hlt => by
        onorm_c at hlt ⊢; orw_ [liftT_bvar_lt (by otype) (by otype) (by otype) hlt, isLargeT_bvar_mul, isLargeT_bvar_mul])
      (fun hle => by
        onorm_c at hle ⊢; orw_ [liftT_bvar_ge (by otype) (by otype) (by otype) hle, isLargeT_bvar_mul, isLargeT_bvar_mul])
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hrel
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hrel
    have h1 := isLargeT_sort (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 1))
    have h2 := isLargeT_sort (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 2))
    unfold sortE tagT at h1 h2; orw_ [liftT_sort (by otype) (by otype) (by otype), h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hrel
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hrel
    have h1 := isLargeT_const_p (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 1))
    have h2 := isLargeT_const_p (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 2))
    unfold tagT at h1 h2; orw_ [liftT_const (by otype) (by otype) (by otype), h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c _ihf; ointro_c _iha; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hrel
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hrel
    have h1 := isLargeT_app (by otype : Tm env Γc (liftT (.bvar 4) (.bvar 8) (.bvar 3))) (by otype : Tm env Γc (liftT (.bvar 4) (.bvar 7) (.bvar 3))) (by otype : Tm env Γc (.bvar 1))
    have h2 := isLargeT_app (by otype : Tm env Γc (.bvar 8)) (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 2))
    unfold appE tagT at h1 h2; orw_ [liftT_app (by otype) (by otype) (by otype) (by otype), h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c _ihD; ointro_c _ihb; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hrel
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hrel
    have h1 := isLargeT_lam (by otype : Tm env Γc (liftT (.bvar 4) (.bvar 8) (.bvar 3))) (by otype : Tm env Γc (liftT (.bvar 4) (.bvar 7) (S (.bvar 3)))) (by otype : Tm env Γc (.bvar 1))
    have h2 := isLargeT_lam (by otype : Tm env Γc (.bvar 8)) (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 2))
    unfold lamE tagT at h1 h2; orw_ [liftT_lam (by otype) (by otype) (by otype) (by otype), h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hrel
    olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD
    olift_c ihB; olift_c ihB; olift_c ihB; olift_c ihB; olift_c ihB
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hrel
    have hflD := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (flevelT_LiftStRelAt_c (env := env)).weak0
      (by otype : Tm env Γc (.bvar 8))) (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3)))
      (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1))
    onorm_c at hflD; have hDfl := hflD.mp hrel
    have hrel' : Thm env Γc (∀ₒ i,
        (i <ₒ S (.bvar 4) →ₒ nthLvlT i (S (pair (sub (flevelT (liftT (.bvar 5) (.bvar 9) (.bvar 4)) (.bvar 2)) (lit 1)) (.bvar 2))) =ₒ
          nthLvlT i (S (pair (sub (flevelT (.bvar 9) (.bvar 3)) (lit 1)) (.bvar 3)))) ∧ₒ
        (S (.bvar 4) ≤ₒ i →ₒ nthLvlT (add i (.bvar 5)) (S (pair (sub (flevelT (liftT (.bvar 5) (.bvar 9) (.bvar 4)) (.bvar 2)) (lit 1)) (.bvar 2))) =ₒ
          nthLvlT i (S (pair (sub (flevelT (.bvar 9) (.bvar 3)) (lit 1)) (.bvar 3))))) := by
      dsimp only [Γc] at hrel hDfl ⊢
      ointro_c; olift_c hrel; olift_c hDfl
      refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
      · ointro_c hz; olift_c hDfl
        refine Thm.conjI (by otype) (by otype)
          (by ointro_c _h; olift_c hz; olift_c hDfl; orw_ [hz, nthLvlT_zero_cons, nthLvlT_zero_cons, hDfl])
          (by ointro_c hle; olift_c hz; orw_ [hz] at hle; exact Thm.exfalso (not_lt_zero (by otype) hle) (by otype))
      · ointro_c; ointro_c hS; olift_c hrel
        have s := Thm.allE hrel (by otype : Tm env _ (.bvar 1)); onorm_c at s
        refine Thm.conjI (by otype) (by otype)
          (by ointro_c hlt; olift_c hS; olift_c s; orw_ [hS] at hlt
              have hlt' := le_of_succ_le_succ (by otype) (by otype) hlt
              orw_ [hS, nthLvlT_succ_cons, nthLvlT_succ_cons, (Thm.conjE1 (by otype) (by otype) s).mp hlt'])
          (by ointro_c hle; olift_c hS; olift_c s; orw_ [hS] at hle
              have hle' := le_of_succ_le_succ (by otype) (by otype) hle
              orw_ [hS, succ_add, nthLvlT_succ_cons, nthLvlT_succ_cons, (Thm.conjE2 (by otype) (by otype) s).mp hle'])
    have hflB := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (flevelT_LiftStRelAt_c (env := env)).weak0
      (by otype : Tm env Γc (.bvar 7))) (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (S (.bvar 3))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 8) (.bvar 2)) (lit 1)) (.bvar 2)))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (liftT (.bvar 4) (.bvar 8) (.bvar 3)) (.bvar 1)) (lit 1)) (.bvar 1))))
    onorm_c at hflB; have hBfl := hflB.mp hrel'
    have sD := Thm.allE (Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3)))
      (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1))
    onorm_c at sD; have hD := sD.mp hrel
    have sB := Thm.allE (Thm.allE (Thm.allE (Thm.allE ihB (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (S (.bvar 3))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 8) (.bvar 2)) (lit 1)) (.bvar 2)))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (liftT (.bvar 4) (.bvar 8) (.bvar 3)) (.bvar 1)) (lit 1)) (.bvar 1))))
    onorm_c at sB; have hB := sB.mp hrel'
    orw_ [liftT_forallE (by otype) (by otype) (by otype) (by otype)]
    have hp1 := isLargeT_pi (by otype : Tm env Γc (liftT (.bvar 4) (.bvar 8) (.bvar 3)))
      (by otype : Tm env Γc (liftT (.bvar 4) (.bvar 7) (S (.bvar 3)))) (by otype : Tm env Γc (.bvar 1))
    have hp2 := isLargeT_pi (by otype : Tm env Γc (.bvar 8)) (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 2))
    unfold piE tagT at hp1 hp2; orw_ [hp1, hp2, hBfl, hD, hB]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hrel
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hrel
    have h1 := isLargeT_proj (by otype : Tm env Γc (.bvar 8)) (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (liftT (.bvar 4) (.bvar 6) (.bvar 3))) (by otype : Tm env Γc (.bvar 1))
    have h2 := isLargeT_proj (by otype : Tm env Γc (.bvar 8)) (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 2))
    unfold projE tagT at h1 h2; orw_ [liftT_proj (by otype) (by otype) (by otype) (by otype) (by otype), h1, h2]

theorem isLargeT_LiftStRelAt {e m ks kt st st' : VExpr}
    (he : Tm env Γ e) (hm : Tm env Γ m) (hks : Tm env Γ ks) (hkt : Tm env Γ kt)
    (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hrel : Thm env Γ (LiftStRelAt m ks kt st st')) :
    Thm env Γ (isLargeT (liftT m e ks) (stγ st') =ₒ isLargeT e (stγ st)) := by
  have hγ : Thm env Γ (∀ₒ i, (i <ₒ ks.lift →ₒ nthLvlT i (stγ st'.lift) =ₒ nthLvlT i (stγ st.lift)) ∧ₒ
      (ks.lift ≤ₒ i →ₒ nthLvlT (add i m.lift) (stγ st'.lift) =ₒ nthLvlT i (stγ st.lift))) := by
    ointro_c; olift_c hrel
    have s := Thm.allE hrel (by otype : Tm env _ (.bvar 0)); onorm_c at s
    exact Thm.conjI (by otype) (by otype)
      (by ointro_c hlt; olift_c s; exact Thm.conjE1 (by otype) (by otype) ((Thm.conjE1 (by otype) (by otype) s).mp hlt))
      (by ointro_c hle; olift_c s; exact Thm.conjE1 (by otype) (by otype) ((Thm.conjE2 (by otype) (by otype) s).mp hle))
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_LiftStRelAt_c (env := env)).weak0 he) hm) hks)
    (by otype : Tm env Γ (stγ st))) (by otype : Tm env Γ (stγ st'))
  onorm_c at s; exact s.mp hγ

private theorem bvar_extSt_succ {i D st : VExpr}
    (hi : Tm env Γ i) (hD : Tm env Γ D) (hst : Tm env Γ st) :
    Thm env Γ (nthLvlT (S i) (stγ (extSt D st)) =ₒ nthLvlT i (stγ st)) ∧
    Thm env Γ (krT (bvarE (S i)) (extSt D st) =ₒ liftT (lit 1) (krT (bvarE i) st) zero) ∧
    Thm env Γ (rzT (bvarE (S i)) (extSt D st) =ₒ liftT (lit 1) (rzT (bvarE i) st) zero) ∧
    Thm env Γ (krLevelT (bvarE (S i)) (extSt D st) =ₒ krLevelT (bvarE i) st) := by
  have hγ : Thm env Γ (nthLvlT (S i) (stγ (extSt D st)) =ₒ nthLvlT i (stγ st)) := by
    unfold extSt; orw_ [stγ_pack, nthLvlT_succ_cons]
  have hbl : Thm env Γ (bvarE (S i) =ₒ liftT (lit 1) (bvarE i) zero) := by
    orw_ [liftT_bvarE_ge (litTy 1) hi Obj.zeroTy (zero_le hi)]
    rw [show lit 1 = S zero from rfl]; orw_ [succ_add, zero_add hi]
  have hkr : Thm env Γ (krT (bvarE (S i)) (extSt D st) =ₒ liftT (lit 1) (krT (bvarE i) st) zero) := by
    orw_ [hbl, krT_lift1_ext (bvarETy hi) hD hst]
  have hrz : Thm env Γ (rzT (bvarE (S i)) (extSt D st) =ₒ liftT (lit 1) (rzT (bvarE i) st) zero) := by
    orw_ [hbl, rzT_lift1_ext (bvarETy hi) hD hst]
  have hlv : Thm env Γ (krLevelT (bvarE (S i)) (extSt D st) =ₒ krLevelT (bvarE i) st) := by
    orw_ [hbl, krLevelT_lift1_ext (bvarETy hi) hD hst]
  exact ⟨hγ, hkr, hrz, hlv⟩

private theorem bvar0_extSt {D st : VExpr}
    (hD : Tm env Γ D) (hst : Tm env Γ st) :
    Thm env Γ (nthLvlT zero (stγ (extSt D st)) =ₒ sub (flevelT D (stγ st)) (lit 1)) ∧
    Thm env Γ (krT (bvarE zero) (extSt D st) =ₒ ifzT (sub (flevelT D (stγ st)) (lit 1)) trueIT (bvarE zero)) ∧
    Thm env Γ (rzT (bvarE zero) (extSt D st) =ₒ truePredCode) ∧
    Thm env Γ (krLevelT (bvarE zero) (extSt D st) =ₒ param0Code) := by
  have hγ : Thm env Γ (nthLvlT zero (stγ (extSt D st)) =ₒ sub (flevelT D (stγ st)) (lit 1)) := by
    unfold extSt; orw_ [stγ_pack, nthLvlT_zero_cons]
  have hkr : Thm env Γ (krT (bvarE zero) (extSt D st) =ₒ ifzT (sub (flevelT D (stγ st)) (lit 1)) trueIT (bvarE zero)) := by
    have hk := krT_bvar Obj.zeroTy (extStTy hD hst)
    unfold extSt at hk ⊢
    orw_ [hk, stγ_pack, stK_pack, stSh_pack, nthLvlT_zero_cons, nthBvarT_zero_cons]
  have hrz : Thm env Γ (rzT (bvarE zero) (extSt D st) =ₒ truePredCode) := by
    have hr := rzT_bvar Obj.zeroTy (extStTy hD hst)
    unfold extSt at hr ⊢
    orw_ [hr, stγ_pack, stR_pack, nthLvlT_zero_cons, nthExprT_zero_cons]
    refine cases_zero_succ (by otype : Tm env Γ (sub (sub (flevelT D (stγ st)) (lit 1)) (lit 1))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero]
    · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]
  have hlv : Thm env Γ (krLevelT (bvarE zero) (extSt D st) =ₒ param0Code) := by
    have hl := krLevelT_bvar Obj.zeroTy (extStTy hD hst)
    unfold extSt at hl ⊢
    orw_ [hl, stγ_pack, stV_pack, nthLvlT_zero_cons, nthExprT_zero_cons]
    refine cases_zero_succ (by otype : Tm env Γ (sub (sub (flevelT D (stγ st)) (lit 1)) (lit 1))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero]
    · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]
  exact ⟨hγ, hkr, hrz, hlv⟩

theorem LiftStRelAt_extSt {m ks kt D st st' : VExpr}
    (hm : Tm env Γ m) (hks : Tm env Γ ks) (hkt : Tm env Γ kt) (hD : Tm env Γ D)
    (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hrel : Thm env Γ (LiftStRelAt m ks kt st st')) :
    Thm env Γ (LiftStRelAt m (S ks) (S kt) (extSt D st) (extSt (liftT m D ks) st')) := by
  have hflD := flevelT_LiftStRelAt hD hm hks hkt hst hst' hrel
  unfold LiftStRelAt
  ointro_c; olift_c hrel; olift_c hflD
  refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hflD
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
    have ⟨hγ1, hkr1, hrz1, hlv1⟩ := bvar0_extSt (by otype : Tm env Γc D.lift.lift) (by otype : Tm env Γc st.lift.lift)
    have ⟨hγ2, hkr2, hrz2, hlv2⟩ := bvar0_extSt (by otype : Tm env Γc (liftT m.lift.lift D.lift.lift ks.lift.lift)) (by otype : Tm env Γc st'.lift.lift)
    have hγ0 : Thm env Γc (nthLvlT zero (stγ (extSt (liftT m.lift.lift D.lift.lift ks.lift.lift) st'.lift.lift)) =ₒ
        nthLvlT zero (stγ (extSt D.lift.lift st.lift.lift))) := by
      orw_ [hγ1, hγ2, hflD]
    have hkr0 : Thm env Γc (krT (bvarE zero) (extSt (liftT m.lift.lift D.lift.lift ks.lift.lift) st'.lift.lift) =ₒ
        liftT m.lift.lift (krT (bvarE zero) (extSt D.lift.lift st.lift.lift)) (S kt.lift.lift)) := by
      orw_ [hkr1, hkr2, hflD]
      dsimp only [Γc]
      refine cases_zero_succ (by otype : Tm env _ (sub (flevelT D.lift.lift (stγ st.lift.lift)) (lit 1))) (by otype) ?_ ?_
      · ointro_c hz1; orw_ [hz1, ifzT_zero, liftT_trueIT]
      · ointro_c; ointro_c hS1; orw_ [hS1, ifzT_succ, liftT_bvarE_lt (by otype) Obj.zeroTy (STy (by otype)) (zero_lt_succ (by otype))]
    have hrz0 : Thm env Γc (rzT (bvarE zero) (extSt (liftT m.lift.lift D.lift.lift ks.lift.lift) st'.lift.lift) =ₒ
        liftT m.lift.lift (rzT (bvarE zero) (extSt D.lift.lift st.lift.lift)) (S kt.lift.lift)) := by
      orw_ [hrz1, hrz2, liftT_truePredCode]
    have hlv0 : Thm env Γc (krLevelT (bvarE zero) (extSt (liftT m.lift.lift D.lift.lift ks.lift.lift) st'.lift.lift) =ₒ
        krLevelT (bvarE zero) (extSt D.lift.lift st.lift.lift)) := by
      orw_ [hlv1, hlv2]
    dsimp only [Γc] at hγ0 hkr0 hrz0 hlv0
    refine Thm.conjI (by otype) (by otype)
      (by ointro_c _h; olift_c hz; olift_c hγ0; olift_c hkr0; olift_c hrz0; olift_c hlv0
          orw_ [hz]
          exact Thm.conjI (by otype) (by otype) hγ0 (Thm.conjI (by otype) (by otype) hkr0 (Thm.conjI (by otype) (by otype) hrz0 hlv0)))
      (by ointro_c hle; olift_c hz; orw_ [hz] at hle; exact Thm.exfalso (not_lt_zero (by otype) hle) (by otype))
  · ointro_c; ointro_c hS; olift_c hrel
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
    have hj : Tm env Γc (.bvar 1) := by otype
    have hm3 : Tm env Γc m.lift.lift.lift := by otype
    have hkt3 : Tm env Γc kt.lift.lift.lift := by otype
    have hD3 : Tm env Γc D.lift.lift.lift := by otype
    have hst3 : Tm env Γc st.lift.lift.lift := by otype
    have hst3' : Tm env Γc st'.lift.lift.lift := by otype
    have s := Thm.allE hrel hj; onorm_c at s
    obtain ⟨hγ_l, hkr_l, hrz_l, hlv_l⟩ := bvar_extSt_succ hj hD3 hst3
    obtain ⟨hγ_r1, hkr_r1, hrz_r1, hlv_r1⟩ := bvar_extSt_succ hj (by otype : Tm env Γc (liftT m.lift.lift.lift D.lift.lift.lift ks.lift.lift.lift)) hst3'
    obtain ⟨hγ_r2, hkr_r2, hrz_r2, hlv_r2⟩ := bvar_extSt_succ (addTy hj hm3) (by otype : Tm env Γc (liftT m.lift.lift.lift D.lift.lift.lift ks.lift.lift.lift)) hst3'
    have hcm_kr := liftTm_liftT1_comm hm3 (by otype : Tm env Γc (krT (bvarE (.bvar 1)) st.lift.lift.lift)) hkt3
    have hcm_rz := liftTm_liftT1_comm hm3 (by otype : Tm env Γc (rzT (bvarE (.bvar 1)) st.lift.lift.lift)) hkt3
    dsimp only [Γc] at s hγ_l hkr_l hrz_l hlv_l hγ_r1 hkr_r1 hrz_r1 hlv_r1 hγ_r2 hkr_r2 hrz_r2 hlv_r2 hcm_kr hcm_rz
    refine Thm.conjI (by otype) (by otype) ?_ ?_
    · ointro_c hlt; olift_c hS; olift_c s
      olift_c hγ_l; olift_c hkr_l; olift_c hrz_l; olift_c hlv_l
      olift_c hγ_r1; olift_c hkr_r1; olift_c hrz_r1; olift_c hlv_r1; olift_c hcm_kr; olift_c hcm_rz
      orw_ [hS] at hlt
      have hlt' := le_of_succ_le_succ (by otype) (by otype) hlt
      have c := (Thm.conjE1 (by otype) (by otype) s).mp hlt'
      have c1 := Thm.conjE1 (by otype) (by otype) c
      have c2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)
      have c3 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c))
      have c4 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c))
      orw_ [hS, hγ_l, hγ_r1, hkr_l, hkr_r1, hrz_l, hrz_r1, hlv_l, hlv_r1, c1, c2, c3, c4, hcm_kr, hcm_rz]
      exact Thm.conjI (by otype) (by otype) (Thm.refl (by otype))
        (Thm.conjI (by otype) (by otype) (Thm.refl (by otype))
        (Thm.conjI (by otype) (by otype) (Thm.refl (by otype)) (Thm.refl (by otype))))
    · ointro_c hle; olift_c hS; olift_c s
      olift_c hγ_l; olift_c hkr_l; olift_c hrz_l; olift_c hlv_l
      olift_c hγ_r2; olift_c hkr_r2; olift_c hrz_r2; olift_c hlv_r2; olift_c hcm_kr; olift_c hcm_rz
      orw_ [hS] at hle
      have hle' := le_of_succ_le_succ (by otype) (by otype) hle
      have c := (Thm.conjE2 (by otype) (by otype) s).mp hle'
      have c1 := Thm.conjE1 (by otype) (by otype) c
      have c2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)
      have c3 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c))
      have c4 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c))
      orw_ [hS, succ_add, hγ_l, hγ_r2, hkr_l, hkr_r2, hrz_l, hrz_r2, hlv_l, hlv_r2, c1, c2, c3, c4, hcm_kr, hcm_rz]
      exact Thm.conjI (by otype) (by otype) (Thm.refl (by otype))
        (Thm.conjI (by otype) (by otype) (Thm.refl (by otype))
        (Thm.conjI (by otype) (by otype) (Thm.refl (by otype)) (Thm.refl (by otype))))

private theorem bvar_pack_cons_succ {i fl tk tr tv st : VExpr}
    (hi : Tm env Γ i) (hfl : Tm env Γ fl) (htk : Tm env Γ tk) (htr : Tm env Γ tr) (htv : Tm env Γ tv) (hst : Tm env Γ st) :
    let st1 := packSt (S (pair fl (stγ st))) (S (pair tk (stK st))) (S (pair tr (stR st))) (S (pair tv (stV st))) (stSh st)
    Thm env Γ (nthLvlT (S i) (stγ st1) =ₒ nthLvlT i (stγ st)) ∧
    Thm env Γ (krT (bvarE (S i)) st1 =ₒ krT (bvarE i) st) ∧
    Thm env Γ (rzT (bvarE (S i)) st1 =ₒ rzT (bvarE i) st) ∧
    Thm env Γ (krLevelT (bvarE (S i)) st1 =ₒ krLevelT (bvarE i) st) := by
  intro st1
  have hγ : Thm env Γ (nthLvlT (S i) (stγ st1) =ₒ nthLvlT i (stγ st)) := by
    dsimp only [st1]; orw_ [stγ_pack, nthLvlT_succ_cons]
  have hkr : Thm env Γ (krT (bvarE (S i)) st1 =ₒ krT (bvarE i) st) := by
    dsimp only [st1]
    orw_ [krT_bvar (STy hi) (by otype), krT_bvar hi hst, stγ_pack, stK_pack, stSh_pack, nthLvlT_succ_cons, nthBvarT_succ_cons]
  have hrz : Thm env Γ (rzT (bvarE (S i)) st1 =ₒ rzT (bvarE i) st) := by
    dsimp only [st1]
    orw_ [rzT_bvar (STy hi) (by otype), rzT_bvar hi hst, stγ_pack, stR_pack, nthLvlT_succ_cons, nthExprT_succ_cons]
  have hlv : Thm env Γ (krLevelT (bvarE (S i)) st1 =ₒ krLevelT (bvarE i) st) := by
    dsimp only [st1]
    orw_ [krLevelT_bvar (STy hi) (by otype), krLevelT_bvar hi hst, stγ_pack, stV_pack, nthLvlT_succ_cons, nthExprT_succ_cons]
  exact ⟨hγ, hkr, hrz, hlv⟩

private theorem bvar0_pack_cons {fl tk tr tv st : VExpr}
    (hfl : Tm env Γ fl) (htk : Tm env Γ tk) (htr : Tm env Γ tr) (htv : Tm env Γ tv) (hst : Tm env Γ st) :
    let st1 := packSt (S (pair fl (stγ st))) (S (pair tk (stK st))) (S (pair tr (stR st))) (S (pair tv (stV st))) (stSh st)
    Thm env Γ (nthLvlT zero (stγ st1) =ₒ fl) ∧
    Thm env Γ (krT (bvarE zero) st1 =ₒ ifzT fl trueIT tk) ∧
    Thm env Γ (rzT (bvarE zero) st1 =ₒ ifzT (sub fl (lit 1)) truePredCode tr) ∧
    Thm env Γ (krLevelT (bvarE zero) st1 =ₒ ifzT (sub fl (lit 1)) param0Code tv) := by
  intro st1
  have hγ : Thm env Γ (nthLvlT zero (stγ st1) =ₒ fl) := by
    dsimp only [st1]; orw_ [stγ_pack, nthLvlT_zero_cons]
  have hkr : Thm env Γ (krT (bvarE zero) st1 =ₒ ifzT fl trueIT tk) := by
    dsimp only [st1]
    orw_ [krT_bvar Obj.zeroTy (by otype), stγ_pack, stK_pack, stSh_pack, nthLvlT_zero_cons, nthBvarT_zero_cons]
  have hrz : Thm env Γ (rzT (bvarE zero) st1 =ₒ ifzT (sub fl (lit 1)) truePredCode tr) := by
    dsimp only [st1]
    orw_ [rzT_bvar Obj.zeroTy (by otype), stγ_pack, stR_pack, nthLvlT_zero_cons, nthExprT_zero_cons]
  have hlv : Thm env Γ (krLevelT (bvarE zero) st1 =ₒ ifzT (sub fl (lit 1)) param0Code tv) := by
    dsimp only [st1]
    orw_ [krLevelT_bvar Obj.zeroTy (by otype), stγ_pack, stV_pack, nthLvlT_zero_cons, nthExprT_zero_cons]
  exact ⟨hγ, hkr, hrz, hlv⟩

private theorem LiftStRelAt_beta {m ks kt fl tk tr tv st st' : VExpr}
    (hm : Tm env Γ m) (hks : Tm env Γ ks) (hkt : Tm env Γ kt) (hfl : Tm env Γ fl)
    (htk : Tm env Γ tk) (htr : Tm env Γ tr) (htv : Tm env Γ tv)
    (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hrel : Thm env Γ (LiftStRelAt m ks kt st st')) :
    Thm env Γ (LiftStRelAt m (S ks) kt
      (packSt (S (pair fl (stγ st))) (S (pair tk (stK st))) (S (pair tr (stR st))) (S (pair tv (stV st))) (stSh st))
      (packSt (S (pair fl (stγ st'))) (S (pair (liftT m tk kt) (stK st'))) (S (pair (liftT m tr kt) (stR st'))) (S (pair tv (stV st'))) (stSh st'))) := by
  unfold LiftStRelAt
  ointro_c; olift_c hrel
  refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
  · ointro_c hz
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
    have ⟨hγ1, hkr1, hrz1, hlv1⟩ := bvar0_pack_cons
      (by otype : Tm env Γc fl.lift.lift) (by otype : Tm env Γc tk.lift.lift)
      (by otype : Tm env Γc tr.lift.lift) (by otype : Tm env Γc tv.lift.lift) (by otype : Tm env Γc st.lift.lift)
    have ⟨hγ2, hkr2, hrz2, hlv2⟩ := bvar0_pack_cons
      (by otype : Tm env Γc fl.lift.lift)
      (by otype : Tm env Γc (liftT m.lift.lift tk.lift.lift kt.lift.lift))
      (by otype : Tm env Γc (liftT m.lift.lift tr.lift.lift kt.lift.lift))
      (by otype : Tm env Γc tv.lift.lift) (by otype : Tm env Γc st'.lift.lift)
    have hγ0 : Thm env Γc (nthLvlT zero (stγ (packSt (S (pair fl.lift.lift (stγ st'.lift.lift)))
          (S (pair (liftT m.lift.lift tk.lift.lift kt.lift.lift) (stK st'.lift.lift)))
          (S (pair (liftT m.lift.lift tr.lift.lift kt.lift.lift) (stR st'.lift.lift)))
          (S (pair tv.lift.lift (stV st'.lift.lift))) (stSh st'.lift.lift))) =ₒ
        nthLvlT zero (stγ (packSt (S (pair fl.lift.lift (stγ st.lift.lift)))
          (S (pair tk.lift.lift (stK st.lift.lift))) (S (pair tr.lift.lift (stR st.lift.lift)))
          (S (pair tv.lift.lift (stV st.lift.lift))) (stSh st.lift.lift)))) := by
      orw_ [hγ1, hγ2]
    have hkr0 : Thm env Γc (krT (bvarE zero) (packSt (S (pair fl.lift.lift (stγ st'.lift.lift)))
          (S (pair (liftT m.lift.lift tk.lift.lift kt.lift.lift) (stK st'.lift.lift)))
          (S (pair (liftT m.lift.lift tr.lift.lift kt.lift.lift) (stR st'.lift.lift)))
          (S (pair tv.lift.lift (stV st'.lift.lift))) (stSh st'.lift.lift)) =ₒ
        liftT m.lift.lift (krT (bvarE zero) (packSt (S (pair fl.lift.lift (stγ st.lift.lift)))
          (S (pair tk.lift.lift (stK st.lift.lift))) (S (pair tr.lift.lift (stR st.lift.lift)))
          (S (pair tv.lift.lift (stV st.lift.lift))) (stSh st.lift.lift))) kt.lift.lift) := by
      orw_ [hkr1, hkr2]
      dsimp only [Γc]
      refine cases_zero_succ (by otype : Tm env _ fl.lift.lift) (by otype) ?_ ?_
      · ointro_c hz1; orw_ [hz1, ifzT_zero, ifzT_zero, liftT_trueIT]
      · ointro_c; ointro_c hS1; orw_ [hS1, ifzT_succ, ifzT_succ]
    have hrz0 : Thm env Γc (rzT (bvarE zero) (packSt (S (pair fl.lift.lift (stγ st'.lift.lift)))
          (S (pair (liftT m.lift.lift tk.lift.lift kt.lift.lift) (stK st'.lift.lift)))
          (S (pair (liftT m.lift.lift tr.lift.lift kt.lift.lift) (stR st'.lift.lift)))
          (S (pair tv.lift.lift (stV st'.lift.lift))) (stSh st'.lift.lift)) =ₒ
        liftT m.lift.lift (rzT (bvarE zero) (packSt (S (pair fl.lift.lift (stγ st.lift.lift)))
          (S (pair tk.lift.lift (stK st.lift.lift))) (S (pair tr.lift.lift (stR st.lift.lift)))
          (S (pair tv.lift.lift (stV st.lift.lift))) (stSh st.lift.lift))) kt.lift.lift) := by
      orw_ [hrz1, hrz2]
      dsimp only [Γc]
      refine cases_zero_succ (by otype : Tm env _ (sub fl.lift.lift (lit 1))) (by otype) ?_ ?_
      · ointro_c hz1; orw_ [hz1, ifzT_zero, ifzT_zero, liftT_truePredCode]
      · ointro_c; ointro_c hS1; orw_ [hS1, ifzT_succ, ifzT_succ]
    have hlv0 : Thm env Γc (krLevelT (bvarE zero) (packSt (S (pair fl.lift.lift (stγ st'.lift.lift)))
          (S (pair (liftT m.lift.lift tk.lift.lift kt.lift.lift) (stK st'.lift.lift)))
          (S (pair (liftT m.lift.lift tr.lift.lift kt.lift.lift) (stR st'.lift.lift)))
          (S (pair tv.lift.lift (stV st'.lift.lift))) (stSh st'.lift.lift)) =ₒ
        krLevelT (bvarE zero) (packSt (S (pair fl.lift.lift (stγ st.lift.lift)))
          (S (pair tk.lift.lift (stK st.lift.lift))) (S (pair tr.lift.lift (stR st.lift.lift)))
          (S (pair tv.lift.lift (stV st.lift.lift))) (stSh st.lift.lift))) := by
      orw_ [hlv1, hlv2]
    dsimp only [Γc] at hγ0 hkr0 hrz0 hlv0
    refine Thm.conjI (by otype) (by otype)
      (by ointro_c _h; olift_c hz; olift_c hγ0; olift_c hkr0; olift_c hrz0; olift_c hlv0
          orw_ [hz]
          exact Thm.conjI (by otype) (by otype) hγ0 (Thm.conjI (by otype) (by otype) hkr0 (Thm.conjI (by otype) (by otype) hrz0 hlv0)))
      (by ointro_c hle; olift_c hz; orw_ [hz] at hle; exact Thm.exfalso (not_lt_zero (by otype) hle) (by otype))
  · ointro_c; ointro_c hS; olift_c hrel
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
    have hj : Tm env Γc (.bvar 1) := by otype
    have hm3 : Tm env Γc m.lift.lift.lift := by otype
    have hfl3 : Tm env Γc fl.lift.lift.lift := by otype
    have htk3 : Tm env Γc tk.lift.lift.lift := by otype
    have htr3 : Tm env Γc tr.lift.lift.lift := by otype
    have htv3 : Tm env Γc tv.lift.lift.lift := by otype
    have hst3 : Tm env Γc st.lift.lift.lift := by otype
    have hst3' : Tm env Γc st'.lift.lift.lift := by otype
    have htk3' : Tm env Γc (liftT m.lift.lift.lift tk.lift.lift.lift kt.lift.lift.lift) := by otype
    have htr3' : Tm env Γc (liftT m.lift.lift.lift tr.lift.lift.lift kt.lift.lift.lift) := by otype
    have s := Thm.allE hrel hj; onorm_c at s
    obtain ⟨hγ_l, hkr_l, hrz_l, hlv_l⟩ := bvar_pack_cons_succ hj hfl3 htk3 htr3 htv3 hst3
    obtain ⟨hγ_r1, hkr_r1, hrz_r1, hlv_r1⟩ := bvar_pack_cons_succ hj hfl3 htk3' htr3' htv3 hst3'
    obtain ⟨hγ_r2, hkr_r2, hrz_r2, hlv_r2⟩ := bvar_pack_cons_succ (addTy hj hm3) hfl3 htk3' htr3' htv3 hst3'
    dsimp only [Γc] at s hγ_l hkr_l hrz_l hlv_l hγ_r1 hkr_r1 hrz_r1 hlv_r1 hγ_r2 hkr_r2 hrz_r2 hlv_r2
    refine Thm.conjI (by otype) (by otype) ?_ ?_
    · ointro_c hlt; olift_c hS; olift_c s
      olift_c hγ_l; olift_c hkr_l; olift_c hrz_l; olift_c hlv_l
      olift_c hγ_r1; olift_c hkr_r1; olift_c hrz_r1; olift_c hlv_r1
      orw_ [hS] at hlt
      have hlt' := le_of_succ_le_succ (by otype) (by otype) hlt
      have c := (Thm.conjE1 (by otype) (by otype) s).mp hlt'
      orw_ [hS, hγ_l, hγ_r1, hkr_l, hkr_r1, hrz_l, hrz_r1, hlv_l, hlv_r1]; exact c
    · ointro_c hle; olift_c hS; olift_c s
      olift_c hγ_l; olift_c hkr_l; olift_c hrz_l; olift_c hlv_l
      olift_c hγ_r2; olift_c hkr_r2; olift_c hrz_r2; olift_c hlv_r2
      orw_ [hS] at hle
      have hle' := le_of_succ_le_succ (by otype) (by otype) hle
      have c := (Thm.conjE2 (by otype) (by otype) s).mp hle'
      orw_ [hS, succ_add, hγ_l, hγ_r2, hkr_l, hkr_r2, hrz_l, hrz_r2, hlv_l, hlv_r2]; exact c

private theorem liftT_app_norm_parts {m kt flf fla kf rf ka la : VExpr}
    (hm : Tm env Γ m) (hkt : Tm env Γ kt) (hflf : Tm env Γ flf) (hfla : Tm env Γ fla)
    (hkf : Tm env Γ kf) (hrf : Tm env Γ rf) (hka : Tm env Γ ka) (hla : Tm env Γ la) :
    Thm env Γ (ifzT flf trueIT
        (ifzT (sub (lit 2) fla) (applyLargeT (liftT m kf kt) la (liftT m ka kt)) (appE (liftT m kf kt) (liftT m ka kt))) =ₒ
      liftT m (ifzT flf trueIT (ifzT (sub (lit 2) fla) (applyLargeT kf la ka) (appE kf ka))) kt) ∧
    Thm env Γ (ifzT (sub flf (lit 1)) truePredCode (appE (liftT m rf kt) (liftT m ka kt)) =ₒ
      liftT m (ifzT (sub flf (lit 1)) truePredCode (appE rf ka)) kt) ∧
    Thm env Γ (ifzT flf truePredCode (ifzT (sub flf (lit 1)) truePredCode (appE (liftT m rf kt) (liftT m ka kt))) =ₒ
      liftT m (ifzT flf truePredCode (ifzT (sub flf (lit 1)) truePredCode (appE rf ka))) kt) := by
  have h2 : Thm env Γ (ifzT (sub flf (lit 1)) truePredCode (appE (liftT m rf kt) (liftT m ka kt)) =ₒ
      liftT m (ifzT (sub flf (lit 1)) truePredCode (appE rf ka)) kt) := by
    refine cases_zero_succ (by otype : Tm env Γ (sub flf (lit 1))) (by otype) ?_ ?_
    · ointro_c hz'; orw_ [hz', ifzT_zero, ifzT_zero, liftT_truePredCode]
    · ointro_c; ointro_c hS'; orw_ [hS', ifzT_succ, ifzT_succ]
      unfold appE tagT; orw_ [liftT_app (by otype) (by otype) (by otype) (by otype)]
  refine ⟨?_, h2, ?_⟩
  · refine cases_zero_succ hflf (by otype) ?_ ?_
    · ointro_c hz'; orw_ [hz', ifzT_zero, ifzT_zero, liftT_trueIT]
    · ointro_c; ointro_c hS'; orw_ [hS', ifzT_succ, ifzT_succ]
      refine cases_zero_succ (by otype : Tm env _ (sub (lit 2) fla.lift.lift)) (by otype) ?_ ?_
      · ointro_c hz2; orw_ [hz2, ifzT_zero, ifzT_zero, liftTm_applyLargeT (by otype) (by otype) (by otype) (by otype) (by otype)]
      · ointro_c; ointro_c hS2; orw_ [hS2, ifzT_succ, ifzT_succ]
        unfold appE tagT; orw_ [liftT_app (by otype) (by otype) (by otype) (by otype)]
  · refine cases_zero_succ hflf (by otype) ?_ ?_
    · ointro_c hz'; orw_ [hz', ifzT_zero, ifzT_zero, liftT_truePredCode]
    · ointro_c; ointro_c hS'; olift_c h2; olift_c h2; orw_ [hS'] at h2; orw_ [hS', ifzT_succ, ifzT_succ]; exact h2

private theorem krRzT_LiftStRelAt_app_smallBeta {f D b a m ks kt st st' : VExpr}
    (hf : Tm env Γ f) (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a)
    (hm : Tm env Γ m) (hks : Tm env Γ ks) (hkt : Tm env Γ kt) (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hflam : Thm env Γ (f =ₒ lamE D b))
    (hzlg : Thm env Γ (isLargeBetaT D a (stγ st) =ₒ zero))
    (hlb_eq : Thm env Γ (isLargeBetaT (liftT m D ks) (liftT m a ks) (stγ st') =ₒ isLargeBetaT D a (stγ st)))
    (hflf : Thm env Γ (flevelT (liftT m f ks) (stγ st') =ₒ flevelT f (stγ st)))
    (hfla : Thm env Γ (flevelT (liftT m a ks) (stγ st') =ₒ flevelT a (stγ st)))
    (ihfk : Thm env Γ (krT (liftT m f ks) st' =ₒ liftT m (krT f st) kt))
    (ihfr : Thm env Γ (rzT (liftT m f ks) st' =ₒ liftT m (rzT f st) kt))
    (ihfl : Thm env Γ (krLevelT (liftT m f ks) st' =ₒ krLevelT f st))
    (ihak : Thm env Γ (krT (liftT m a ks) st' =ₒ liftT m (krT a st) kt))
    (ihal : Thm env Γ (krLevelT (liftT m a ks) st' =ₒ krLevelT a st)) :
    Thm env Γ (krT (appE (liftT m f ks) (liftT m a ks)) st' =ₒ liftT m (krT (appE f a) st) kt ∧ₒ
      rzT (appE (liftT m f ks) (liftT m a ks)) st' =ₒ liftT m (rzT (appE f a) st) kt ∧ₒ
      krLevelT (appE (liftT m f ks) (liftT m a ks)) st' =ₒ krLevelT (appE f a) st) := by
  have hll : Thm env Γ (liftT m (lamE D b) ks =ₒ lamE (liftT m D ks) (liftT m b (S ks))) := by
    unfold lamE tagT; exact liftT_lam hm hD hb hks
  have hfl_eq : Thm env Γ (liftT m f ks =ₒ lamE (liftT m D ks) (liftT m b (S ks))) := by
    orw_ [hflam, hll]
  have hDl : Tm env Γ (liftT m D ks) := by otype
  have hbl : Tm env Γ (liftT m b (S ks)) := by otype
  have hal : Tm env Γ (liftT m a ks) := by otype
  have hn1 := krRzT_app_lam_normal hD hb ha hst hzlg
  have hn2 := krRzT_app_lam_normal hDl hbl hal hst' (by orw_ [hlb_eq]; exact hzlg)
  have hkr1 := krT_of_krRzT_app_norm (lamETy hD hb) ha hst (stγTy hst) hn1
  have hrz1 := rzT_of_krRzT_app_norm (lamETy hD hb) ha hst (stγTy hst) hn1
  have hlv1 := krLevelT_of_krRzT_app_norm (lamETy hD hb) ha hst (stγTy hst) hn1
  have hkr2 := krT_of_krRzT_app_norm (lamETy hDl hbl) hal hst' (stγTy hst') hn2
  have hrz2 := rzT_of_krRzT_app_norm (lamETy hDl hbl) hal hst' (stγTy hst') hn2
  have hlv2 := krLevelT_of_krRzT_app_norm (lamETy hDl hbl) hal hst' (stγTy hst') hn2
  orw_ [← hflam] at hkr1; orw_ [← hflam] at hrz1; orw_ [← hflam] at hlv1
  orw_ [← hfl_eq] at hkr2; orw_ [← hfl_eq] at hrz2; orw_ [← hfl_eq] at hlv2
  have ⟨hnp1, _, hnp2b⟩ := liftT_app_norm_parts hm hkt
    (by otype : Tm env Γ (flevelT f (stγ st))) (by otype : Tm env Γ (flevelT a (stγ st)))
    (by otype : Tm env Γ (krT f st)) (by otype : Tm env Γ (rzT f st))
    (by otype : Tm env Γ (krT a st)) (by otype : Tm env Γ (krLevelT a st))
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
  · orw_ [hkr1, hkr2, hflf, hfla, ihfk, ihak, ihal]; exact hnp1
  · orw_ [hrz1, hrz2, hflf, ihfr, ihak]; exact hnp2b
  · orw_ [hlv1, hlv2, hflf, ihfl]

private theorem krRzT_LiftStRelAt_app_largeBeta {f D b a m ks kt st st' : VExpr}
    (hf : Tm env Γ f) (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a)
    (hm : Tm env Γ m) (hks : Tm env Γ ks) (hkt : Tm env Γ kt) (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hflam : Thm env Γ (f =ₒ lamE D b))
    (hpos1 : Thm env Γ (zero <ₒ isLargeBetaT D a (stγ st)))
    (hlb_eq : Thm env Γ (isLargeBetaT (liftT m D ks) (liftT m a ks) (stγ st') =ₒ isLargeBetaT D a (stγ st)))
    (hflD : Thm env Γ (flevelT (liftT m D ks) (stγ st') =ₒ flevelT D (stγ st)))
    (ihak : Thm env Γ (krT (liftT m a ks) st' =ₒ liftT m (krT a st) kt))
    (ihar : Thm env Γ (rzT (liftT m a ks) st' =ₒ liftT m (rzT a st) kt))
    (ihal : Thm env Γ (krLevelT (liftT m a ks) st' =ₒ krLevelT a st))
    (ihbk : Thm env Γ (krT (liftT m b (S ks)) (packSt
        (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st')))
        (S (pair (liftT m (krT a st) kt) (stK st')))
        (S (pair (liftT m (rzT a st) kt) (stR st')))
        (S (pair (krLevelT a st) (stV st'))) (stSh st')) =ₒ
      liftT m (krT b (packSt
        (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))
        (S (pair (krT a st) (stK st)))
        (S (pair (rzT a st) (stR st)))
        (S (pair (krLevelT a st) (stV st))) (stSh st))) kt))
    (ihbr : Thm env Γ (rzT (liftT m b (S ks)) (packSt
        (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st')))
        (S (pair (liftT m (krT a st) kt) (stK st')))
        (S (pair (liftT m (rzT a st) kt) (stR st')))
        (S (pair (krLevelT a st) (stV st'))) (stSh st')) =ₒ
      liftT m (rzT b (packSt
        (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))
        (S (pair (krT a st) (stK st)))
        (S (pair (rzT a st) (stR st)))
        (S (pair (krLevelT a st) (stV st))) (stSh st))) kt))
    (ihbl : Thm env Γ (krLevelT (liftT m b (S ks)) (packSt
        (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st')))
        (S (pair (liftT m (krT a st) kt) (stK st')))
        (S (pair (liftT m (rzT a st) kt) (stR st')))
        (S (pair (krLevelT a st) (stV st'))) (stSh st')) =ₒ
      krLevelT b (packSt
        (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))
        (S (pair (krT a st) (stK st)))
        (S (pair (rzT a st) (stR st)))
        (S (pair (krLevelT a st) (stV st))) (stSh st)))) :
    Thm env Γ (krT (appE (liftT m f ks) (liftT m a ks)) st' =ₒ liftT m (krT (appE f a) st) kt ∧ₒ
      rzT (appE (liftT m f ks) (liftT m a ks)) st' =ₒ liftT m (rzT (appE f a) st) kt ∧ₒ
      krLevelT (appE (liftT m f ks) (liftT m a ks)) st' =ₒ krLevelT (appE f a) st) := by
  have hpos2 : Thm env Γ (zero <ₒ isLargeBetaT (liftT m D ks) (liftT m a ks) (stγ st')) := by
    orw_ [hlb_eq]; exact hpos1
  have hll : Thm env Γ (liftT m (lamE D b) ks =ₒ lamE (liftT m D ks) (liftT m b (S ks))) := by
    unfold lamE tagT; exact liftT_lam hm hD hb hks
  have hfl_eq : Thm env Γ (liftT m f ks =ₒ lamE (liftT m D ks) (liftT m b (S ks))) := by
    orw_ [hflam, hll]
  have hDl : Tm env Γ (liftT m D ks) := by otype
  have hbl : Tm env Γ (liftT m b (S ks)) := by otype
  have hal : Tm env Γ (liftT m a ks) := by otype
  have hkr1 := krT_app_largeBeta hD hb ha hst hpos1
  have hkr2 := krT_app_largeBeta hDl hbl hal hst' hpos2
  have hrz1 := rzT_app_largeBeta hD hb ha hst hpos1
  have hrz2 := rzT_app_largeBeta hDl hbl hal hst' hpos2
  have hlv1 := krLevelT_app_largeBeta hD hb ha hst hpos1
  have hlv2 := krLevelT_app_largeBeta hDl hbl hal hst' hpos2
  orw_ [← hflam] at hkr1; orw_ [← hflam] at hrz1; orw_ [← hflam] at hlv1
  orw_ [← hfl_eq] at hkr2; orw_ [← hfl_eq] at hrz2; orw_ [← hfl_eq] at hlv2
  have hpack : Thm env Γ (packSt
      (S (pair (sub (flevelT (liftT m D ks) (stγ st')) (lit 1)) (stγ st')))
      (S (pair (krT (liftT m a ks) st') (stK st')))
      (S (pair (rzT (liftT m a ks) st') (stR st')))
      (S (pair (krLevelT (liftT m a ks) st') (stV st'))) (stSh st') =ₒ
    packSt
      (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st')))
      (S (pair (liftT m (krT a st) kt) (stK st')))
      (S (pair (liftT m (rzT a st) kt) (stR st')))
      (S (pair (krLevelT a st) (stV st'))) (stSh st')) := by
    orw_ [hflD, ihak, ihar, ihal]
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
  · orw_ [hkr1, hkr2, hpack]; exact ihbk
  · orw_ [hrz1, hrz2, hpack]; exact ihbr
  · orw_ [hlv1, hlv2, hpack]; exact ihbl

private theorem krRzT_LiftStRelAt_app_ne4 {f a m ks kt st st' : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a)
    (hm : Tm env Γ m) (hks : Tm env Γ ks) (hkt : Tm env Γ kt) (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hne4 : Thm env Γ (¬ₒ (mod 7 f =ₒ lit 4)))
    (hflf : Thm env Γ (flevelT (liftT m f ks) (stγ st') =ₒ flevelT f (stγ st)))
    (hfla : Thm env Γ (flevelT (liftT m a ks) (stγ st') =ₒ flevelT a (stγ st)))
    (ihfk : Thm env Γ (krT (liftT m f ks) st' =ₒ liftT m (krT f st) kt))
    (ihfr : Thm env Γ (rzT (liftT m f ks) st' =ₒ liftT m (rzT f st) kt))
    (ihfl : Thm env Γ (krLevelT (liftT m f ks) st' =ₒ krLevelT f st))
    (ihak : Thm env Γ (krT (liftT m a ks) st' =ₒ liftT m (krT a st) kt))
    (ihal : Thm env Γ (krLevelT (liftT m a ks) st' =ₒ krLevelT a st)) :
    Thm env Γ (krT (appE (liftT m f ks) (liftT m a ks)) st' =ₒ liftT m (krT (appE f a) st) kt ∧ₒ
      rzT (appE (liftT m f ks) (liftT m a ks)) st' =ₒ liftT m (rzT (appE f a) st) kt ∧ₒ
      krLevelT (appE (liftT m f ks) (liftT m a ks)) st' =ₒ krLevelT (appE f a) st) := by
  have hne4L : Thm env Γ (¬ₒ (mod 7 (liftT m f ks) =ₒ lit 4)) := by
    ointro_c hc; olift_c hne4; orw_ [mod7_liftT (by otype) (by otype) (by otype)] at hc; exact hne4.mp hc
  have ⟨hnp1, hnp2, _⟩ := liftT_app_norm_parts hm hkt
    (by otype : Tm env Γ (flevelT f (stγ st))) (by otype : Tm env Γ (flevelT a (stγ st)))
    (by otype : Tm env Γ (krT f st)) (by otype : Tm env Γ (rzT f st))
    (by otype : Tm env Γ (krT a st)) (by otype : Tm env Γ (krLevelT a st))
  have hfl : Tm env Γ (liftT m f ks) := by otype
  have hal : Tm env Γ (liftT m a ks) := by otype
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
  · orw_ [krT_app_ne4 hf ha hst hne4, krT_app_ne4 hfl hal hst' hne4L, hflf, hfla, ihfk, ihak, ihal]; exact hnp1
  · orw_ [rzT_app_ne4 hf ha hst hne4, rzT_app_ne4 hfl hal hst' hne4L, hflf, ihfr, ihak]; exact hnp2
  · orw_ [krLevelT_app_ne4 hf ha hst hne4, krLevelT_app_ne4 hfl hal hst' hne4L, hflf, ihfl]

private theorem krRzT_LiftStRelAt_lam_case {D b m ks kt st st' : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (hm : Tm env Γ m) (hks : Tm env Γ ks) (hkt : Tm env Γ kt)
    (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hflD : Thm env Γ (flevelT (liftT m D ks) (stγ st') =ₒ flevelT D (stγ st)))
    (hflb : Thm env Γ (flevelT (liftT m b (S ks)) (S (pair (sub (flevelT (liftT m D ks) (stγ st')) (lit 1)) (stγ st'))) =ₒ
      flevelT b (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))))
    (ihDk : Thm env Γ (krT (liftT m D ks) st' =ₒ liftT m (krT D st) kt))
    (ihbk : Thm env Γ (krT (liftT m b (S ks)) (extSt (liftT m D ks) st') =ₒ liftT m (krT b (extSt D st)) (S kt)))
    (ihbr : Thm env Γ (rzT (liftT m b (S ks)) (extSt (liftT m D ks) st') =ₒ liftT m (rzT b (extSt D st)) (S kt)))
    (ihbl : Thm env Γ (krLevelT (liftT m b (S ks)) (extSt (liftT m D ks) st') =ₒ krLevelT b (extSt D st))) :
    Thm env Γ (krT (lamE (liftT m D ks) (liftT m b (S ks))) st' =ₒ liftT m (krT (lamE D b) st) kt ∧ₒ
      rzT (lamE (liftT m D ks) (liftT m b (S ks))) st' =ₒ liftT m (rzT (lamE D b) st) kt ∧ₒ
      krLevelT (lamE (liftT m D ks) (liftT m b (S ks))) st' =ₒ krLevelT (lamE D b) st) := by
  have hDl : Tm env Γ (liftT m D ks) := by otype
  have hbl : Tm env Γ (liftT m b (S ks)) := by otype
  have hdom_lift : Thm env Γ (ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (liftT m (krT D st) kt) =ₒ
      liftT m (ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (krT D st)) kt) := by
    refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT D (stγ st)) (lit 1))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, liftT_trueST]
    · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ, ifzT_succ]
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
  · orw_ [krT_lam hD hb hst, krT_lam hDl hbl hst', hflb, hflD, ihDk, ihbk]
    refine cases_zero_succ (by otype : Tm env Γ (flevelT b (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st))))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, liftT_trueIT]
    · ointro_c; ointro_c hS; olift_c hdom_lift; olift_c hdom_lift; orw_ [hS, ifzT_succ, ifzT_succ]
      unfold lamE tagT; orw_ [liftT_lam, hdom_lift]
  · orw_ [rzT_lam hD hb hst, rzT_lam hDl hbl hst', hflb, hflD, ihDk, ihbr]
    refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT b (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))) (lit 1))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, liftT_truePredCode]
    · ointro_c; ointro_c hS; olift_c hdom_lift; olift_c hdom_lift; orw_ [hS, ifzT_succ, ifzT_succ]
      unfold lamE tagT; orw_ [liftT_lam, hdom_lift]
  · orw_ [krLevelT_lam hD hb hst, krLevelT_lam hDl hbl hst', hflb, ihbl]

private theorem krRzT_LiftStRelAt_pi_case {D B m ks kt st st' : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hm : Tm env Γ m) (hks : Tm env Γ ks) (hkt : Tm env Γ kt)
    (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hflD : Thm env Γ (flevelT (liftT m D ks) (stγ st') =ₒ flevelT D (stγ st)))
    (hflB : Thm env Γ (flevelT (liftT m B (S ks)) (S (pair (sub (flevelT (liftT m D ks) (stγ st')) (lit 1)) (stγ st'))) =ₒ
      flevelT B (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))))
    (ihDk : Thm env Γ (krT (liftT m D ks) st' =ₒ liftT m (krT D st) kt))
    (ihDr : Thm env Γ (rzT (liftT m D ks) st' =ₒ liftT m (rzT D st) kt))
    (ihDl : Thm env Γ (krLevelT (liftT m D ks) st' =ₒ krLevelT D st))
    (ihBk : Thm env Γ (krT (liftT m B (S ks)) (extSt (liftT m D ks) st') =ₒ liftT m (krT B (extSt D st)) (S kt)))
    (ihBr : Thm env Γ (rzT (liftT m B (S ks)) (extSt (liftT m D ks) st') =ₒ liftT m (rzT B (extSt D st)) (S kt)))
    (ihBl : Thm env Γ (krLevelT (liftT m B (S ks)) (extSt (liftT m D ks) st') =ₒ krLevelT B (extSt D st))) :
    Thm env Γ (krT (piE (liftT m D ks) (liftT m B (S ks))) st' =ₒ liftT m (krT (piE D B) st) kt ∧ₒ
      rzT (piE (liftT m D ks) (liftT m B (S ks))) st' =ₒ liftT m (rzT (piE D B) st) kt ∧ₒ
      krLevelT (piE (liftT m D ks) (liftT m B (S ks))) st' =ₒ krLevelT (piE D B) st) := by
  have hDl : Tm env Γ (liftT m D ks) := by otype
  have hBl : Tm env Γ (liftT m B (S ks)) := by otype
  have hdom_lift : Thm env Γ (ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (liftT m (krT D st) kt) =ₒ
      liftT m (ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (krT D st)) kt) := by
    refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT D (stγ st)) (lit 1))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, liftT_trueST]
    · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ, ifzT_succ]
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
  · orw_ [krT_pi hD hB hst, krT_pi hDl hBl hst', hflB, hflD, ihDk, ihDr, ihBk]
    refine cases_zero_succ (by otype : Tm env Γ (flevelT B (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st))))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, liftT_trueIT]
    · ointro_c; ointro_c hS; olift_c hdom_lift; olift_c hdom_lift; orw_ [hS, ifzT_succ, ifzT_succ]
      refine cases_zero_succ (by otype : Tm env _ (eqzT (S (.bvar 1)) (lit 1))) (by otype) ?_ ?_
      · ointro_c hz1; orw_ [hz1, ifzT_zero, ifzT_zero]
        refine cases_zero_succ (by otype : Tm env _ (sub (flevelT D.lift.lift.lift (stγ st.lift.lift.lift)) (lit 1))) (by otype) ?_ ?_
        · ointro_c hzd; orw_ [hzd, ifzT_zero, ifzT_zero, liftTm_krPiPropSmallT]
        · ointro_c; ointro_c hSd; orw_ [hSd, ifzT_succ, ifzT_succ, liftTm_krPiPropLargeT]
      · ointro_c; ointro_c hS1; olift_c hdom_lift; olift_c hdom_lift; orw_ [hS1, ifzT_succ, ifzT_succ]
        unfold piE tagT; orw_ [liftT_forallE, hdom_lift]
  · orw_ [rzT_pi hD hB hst, rzT_pi hDl hBl hst', hflB, hflD, ihDk, ihDr, ihBk, ihBr]
    refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT B (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))) (lit 1))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, liftT_truePredCode]
    · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ, ifzT_succ]
      refine cases_zero_succ (by otype : Tm env _ (sub (flevelT D.lift.lift (stγ st.lift.lift)) (lit 1))) (by otype) ?_ ?_
      · ointro_c hzd; orw_ [hzd, ifzT_zero, ifzT_zero, liftTm_rzPiSmallT]
      · ointro_c; ointro_c hSd; orw_ [hSd, ifzT_succ, ifzT_succ, liftTm_rzPiLargeT]
  · orw_ [krLevelT_pi hD hB hst, krLevelT_pi hDl hBl hst', hflB, hflD, ihDl, ihBl]

set_option maxHeartbeats 3600000 in
private theorem krRzT_LiftStRelAt_c :
    Thm env [] (∀ₒ e, ∀ₒ m, ∀ₒ ks, ∀ₒ kt, ∀ₒ st, ∀ₒ st',
      LiftStRelAt m ks kt st st' →ₒ
      krT (liftT m e ks) st' =ₒ liftT m (krT e st) kt ∧ₒ
      rzT (liftT m e ks) st' =ₒ liftT m (rzT e st) kt ∧ₒ
      krLevelT (liftT m e ks) st' =ₒ krLevelT e st) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hrel
  olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih
  -- ctx: 0:hrel, 1:st', 2:st, 3:kt, 4:ks, 5:m, 6:ih, 7:e
  let Γc0 := (fun {Γ} (_ : Thm env Γ _) => Γ) hrel
  have hlt7 : Thm env Γc0 (mod 7 (.bvar 7) <ₒ lit 7) :=
    Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype : Tm env Γc0 (.bvar 7)))
  dsimp only [Γc0] at hlt7
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 7))) (by otype) hlt7 fun tg htg => ?_
  ointro_c htag; olift_c ih; olift_c hrel
  -- ctx: 0:htag, 1:hrel, 2:st', 3:st, 4:kt, 5:ks, 6:m, 7:ih, 8:e
  match tg, htg with
  | 0, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_bvar (by otype : Tm env Γc (.bvar 8)) htag
    orw_ [heq]
    have hi : Tm env Γc (div 7 (.bvar 8)) := by otype
    have hks : Tm env Γc (.bvar 5) := by otype
    have s := Thm.allE hrel hi; onorm_c at s
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge hi hks)
      (fun hlt => by
        olift_c s; onorm_c at hlt ⊢
        orw_ [liftT_bvarE_lt (by otype) (by otype) (by otype) hlt]
        exact Thm.conjE2 (by otype) (by otype) ((Thm.conjE1 (by otype) (by otype) s).mp hlt))
      (fun hle => by
        olift_c s; onorm_c at hle ⊢
        orw_ [liftT_bvarE_ge (by otype) (by otype) (by otype) hle, add_comm (by otype) (by otype)]
        exact Thm.conjE2 (by otype) (by otype) ((Thm.conjE2 (by otype) (by otype) s).mp hle))
  | 1, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_sort (by otype : Tm env Γc (.bvar 8)) htag
    orw_ [heq]
    have hl : Tm env Γc (div 7 (.bvar 8)) := by otype
    have hm : Tm env Γc (.bvar 6) := by otype
    have hks : Tm env Γc (.bvar 5) := by otype
    have hkt : Tm env Γc (.bvar 4) := by otype
    have hls : Thm env Γc (liftT (.bvar 6) (sortE (div 7 (.bvar 8))) (.bvar 5) =ₒ sortE (div 7 (.bvar 8))) := by
      unfold sortE tagT; exact liftT_sort hm hl hks
    orw_ [hls]
    refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
    · orw_ [krT_sort hl (by otype), krT_sort hl (by otype)]
      refine cases_zero_succ (by otype : Tm env _ (sub (levT (div 7 (.bvar 8))) (lit 1))) (by otype) ?_ ?_
      · ointro_c hz; orw_ [hz, ifzT_zero, liftT_predTyCode]
      · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]
        unfold sortE tagT; exact osymm (liftT_sort (by otype) param0CodeTy (by otype))
    · orw_ [rzT_sort hl (by otype), rzT_sort hl (by otype)]
      unfold lamE tagT
      orw_ [liftT_lam hm predTyCodeTy truePredCodeTy hkt, liftT_predTyCode hm hkt, liftT_truePredCode hm (STy hkt)]
    · orw_ [krLevelT_sort hl (by otype), krLevelT_sort hl (by otype)]
  | 2, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_const (by otype : Tm env Γc (.bvar 8)) htag
    orw_ [heq]
    have hc : Tm env Γc (fst (div 7 (.bvar 8))) := by otype
    have hls : Tm env Γc (snd (div 7 (.bvar 8))) := by otype
    have hm : Tm env Γc (.bvar 6) := by otype
    have hks : Tm env Γc (.bvar 5) := by otype
    have hkt : Tm env Γc (.bvar 4) := by otype
    have hlc : Thm env Γc (liftT (.bvar 6) (constE (fst (div 7 (.bvar 8))) (snd (div 7 (.bvar 8)))) (.bvar 5) =ₒ
        constE (fst (div 7 (.bvar 8))) (snd (div 7 (.bvar 8)))) := by
      unfold constE tagT; exact liftT_const hm (pairTy hc hls) hks
    have hfl := flevelT_LiftStRelAt (constETy hc hls) hm hks hkt (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) hrel
    orw_ [hlc] at hfl
    orw_ [hlc]
    refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
    · orw_ [krT_const hc hls (by otype), krT_const hc hls (by otype), hfl]
      refine cases_zero_succ (by otype : Tm env _ (flevelT (constE (fst (div 7 (.bvar 8))) (snd (div 7 (.bvar 8)))) (stγ (.bvar 3)))) (by otype) ?_ ?_
      · ointro_c hz; orw_ [hz, ifzT_zero, liftT_trueIT]
      · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]
        refine cases_zero_succ (by otype : Tm env _ (eqzT (fst (div 7 (.bvar 10))) (numT (encName ``Nat.rec)))) (by otype) ?_ ?_
        · ointro_c hz'; orw_ [hz', ifzT_zero, liftT_recConstT_k]
        · ointro_c; ointro_c hS'; orw_ [hS', ifzT_succ]
          unfold constE tagT; exact osymm (liftT_const (by otype) (by otype) (by otype))
    · orw_ [rzT_const hc hls (by otype), rzT_const hc hls (by otype)]
      refine cases_zero_succ (by otype : Tm env _ (eqzT (fst (div 7 (.bvar 8))) (numT (encName ``Nat)))) (by otype) ?_ ?_
      · ointro_c hz; orw_ [hz, ifzT_zero, liftT_rzNatCode]
      · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ, liftT_truePredCode]
    · orw_ [krLevelT_const hc hls (by otype), krLevelT_const hc hls (by otype), hfl]
  | 3, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env Γc (.bvar 8)) htag
    have hf_lt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv
    have ha_lt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv
    have heq := expr_decomp_app (by otype : Tm env Γc (.bvar 8)) htag
    orw_ [heq]
    have hf_t : Tm env Γc (fst (div 7 (.bvar 8))) := by otype
    have ha_t : Tm env Γc (snd (div 7 (.bvar 8))) := by otype
    have hm : Tm env Γc (.bvar 6) := by otype
    have hks : Tm env Γc (.bvar 5) := by otype
    have hkt : Tm env Γc (.bvar 4) := by otype
    have hst : Tm env Γc (.bvar 3) := by otype
    have hst' : Tm env Γc (.bvar 2) := by otype
    have hla : Thm env Γc (liftT (.bvar 6) (appE (fst (div 7 (.bvar 8))) (snd (div 7 (.bvar 8)))) (.bvar 5) =ₒ
        appE (liftT (.bvar 6) (fst (div 7 (.bvar 8))) (.bvar 5)) (liftT (.bvar 6) (snd (div 7 (.bvar 8))) (.bvar 5))) := by
      unfold appE tagT; exact liftT_app hm hf_t ha_t hks
    orw_ [hla]
    have sa0 := Thm.allE ih ha_t; onorm_c at sa0
    have sa := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (sa0.mp ha_lt) hm) hks) hkt) hst) hst'; onorm_c at sa
    have iha := sa.mp hrel
    have ihak := Thm.conjE1 (by otype) (by otype) iha
    have ihar := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) iha)
    have ihal := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) iha)
    have sf0 := Thm.allE ih hf_t; onorm_c at sf0
    have sf := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (sf0.mp hf_lt) hm) hks) hkt) hst) hst'; onorm_c at sf
    have ihf := sf.mp hrel
    have ihfk := Thm.conjE1 (by otype) (by otype) ihf
    have ihfr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihf)
    have ihfl := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihf)
    have hflf := flevelT_LiftStRelAt hf_t hm hks hkt hst hst' hrel
    have hfla := flevelT_LiftStRelAt ha_t hm hks hkt hst hst' hrel
    dsimp only [Γc] at ih hrel hf_lt ihak ihar ihal ihfk ihfr ihfl hflf hfla
    refine cases_zero_succ (by otype : Tm env _ (eqzT (mod 7 (fst (div 7 (.bvar 8)))) (lit 4))) (by otype) ?_ ?_
    · ointro_c hz4
      olift_c ih; olift_c hrel; olift_c hf_lt; olift_c ihak; olift_c ihar; olift_c ihal
      olift_c ihfk; olift_c ihfr; olift_c ihfl; olift_c hflf; olift_c hfla
      let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hz4
      have hm4 := eq_of_eqzT_eq_zero (by otype : Tm env Γc1 (mod 7 (fst (div 7 (.bvar 9))))) (litTy 4) hz4
      have hflam := expr_decomp_lam (by otype : Tm env Γc1 (fst (div 7 (.bvar 9)))) hm4
      have hdiv_f := tag7_sub_lt (by decide) (by decide) (by otype : Tm env Γc1 (fst (div 7 (.bvar 9)))) hm4
      have hb_lt := lt_trans (by otype) (by otype) (by otype)
        (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv_f) hf_lt
      have hD_t : Tm env Γc1 (fst (div 7 (fst (div 7 (.bvar 9))))) := by otype
      have hlgD := isLargeT_LiftStRelAt hD_t (by otype) (by otype) (by otype) (by otype) (by otype) hrel
      have hflD := flevelT_LiftStRelAt hD_t (by otype) (by otype) (by otype) (by otype) (by otype) hrel
      have hlb_eq : Thm env Γc1 (isLargeBetaT (liftT (.bvar 7) (fst (div 7 (fst (div 7 (.bvar 9))))) (.bvar 6))
          (liftT (.bvar 7) (snd (div 7 (.bvar 9))) (.bvar 6)) (stγ (.bvar 3)) =ₒ
          isLargeBetaT (fst (div 7 (fst (div 7 (.bvar 9))))) (snd (div 7 (.bvar 9))) (stγ (.bvar 4))) := by
        unfold isLargeBetaT; orw_ [hlgD, hflD, hfla]
      dsimp only [Γc1] at ih hrel hb_lt hflam hflD hlb_eq ihak ihar ihal ihfk ihfr ihfl hflf hfla
      refine cases_zero_succ (by otype : Tm env _ (isLargeBetaT (fst (div 7 (fst (div 7 (.bvar 9))))) (snd (div 7 (.bvar 9))) (stγ (.bvar 4)))) (by otype) ?_ ?_
      · ointro_c hzlg
        olift_c hflam; olift_c hlb_eq; olift_c ihak; olift_c ihfk; olift_c ihfr; olift_c ihfl; olift_c hflf; olift_c hfla; olift_c ihal
        exact krRzT_LiftStRelAt_app_smallBeta (by otype) (by otype) (by otype) (by otype)
          (by otype) (by otype) (by otype) (by otype) (by otype)
          hflam hzlg hlb_eq hflf hfla ihfk ihfr ihfl ihak ihal
      · ointro_c; ointro_c hSlg
        olift_c ih; olift_c hrel; olift_c hb_lt; olift_c hflam; olift_c hlb_eq; olift_c hflD
        olift_c ihak; olift_c ihar; olift_c ihal
        let Γc2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hSlg
        have hpos1 : Thm env Γc2 (zero <ₒ isLargeBetaT (fst (div 7 (fst (div 7 (.bvar 11))))) (snd (div 7 (.bvar 11))) (stγ (.bvar 6))) := by
          orw_ [hSlg]; exact zero_lt_succ (by otype)
        have hrelB := LiftStRelAt_beta (by otype : Tm env Γc2 (.bvar 9)) (by otype : Tm env Γc2 (.bvar 8)) (by otype : Tm env Γc2 (.bvar 7))
          (by otype : Tm env Γc2 (sub (flevelT (fst (div 7 (fst (div 7 (.bvar 11))))) (stγ (.bvar 6))) (lit 1)))
          (by otype : Tm env Γc2 (krT (snd (div 7 (.bvar 11))) (.bvar 6)))
          (by otype : Tm env Γc2 (rzT (snd (div 7 (.bvar 11))) (.bvar 6)))
          (by otype : Tm env Γc2 (krLevelT (snd (div 7 (.bvar 11))) (.bvar 6)))
          (by otype : Tm env Γc2 (.bvar 6)) (by otype : Tm env Γc2 (.bvar 5)) hrel
        have sb0 := Thm.allE ih (by otype : Tm env Γc2 (snd (div 7 (fst (div 7 (.bvar 11)))))); onorm_c at sb0
        have sb := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (sb0.mp hb_lt) (by otype : Tm env Γc2 (.bvar 9))) (STy (by otype : Tm env Γc2 (.bvar 8)))) (by otype : Tm env Γc2 (.bvar 7)))
          (by otype : Tm env Γc2 (packSt
            (S (pair (sub (flevelT (fst (div 7 (fst (div 7 (.bvar 11))))) (stγ (.bvar 6))) (lit 1)) (stγ (.bvar 6))))
            (S (pair (krT (snd (div 7 (.bvar 11))) (.bvar 6)) (stK (.bvar 6))))
            (S (pair (rzT (snd (div 7 (.bvar 11))) (.bvar 6)) (stR (.bvar 6))))
            (S (pair (krLevelT (snd (div 7 (.bvar 11))) (.bvar 6)) (stV (.bvar 6)))) (stSh (.bvar 6)))))
          (by otype : Tm env Γc2 (packSt
            (S (pair (sub (flevelT (fst (div 7 (fst (div 7 (.bvar 11))))) (stγ (.bvar 6))) (lit 1)) (stγ (.bvar 5))))
            (S (pair (liftT (.bvar 9) (krT (snd (div 7 (.bvar 11))) (.bvar 6)) (.bvar 7)) (stK (.bvar 5))))
            (S (pair (liftT (.bvar 9) (rzT (snd (div 7 (.bvar 11))) (.bvar 6)) (.bvar 7)) (stR (.bvar 5))))
            (S (pair (krLevelT (snd (div 7 (.bvar 11))) (.bvar 6)) (stV (.bvar 5)))) (stSh (.bvar 5))))
        onorm_c at sb
        have ihb := sb.mp hrelB
        exact krRzT_LiftStRelAt_app_largeBeta (by otype) (by otype) (by otype) (by otype)
          (by otype) (by otype) (by otype) (by otype) (by otype)
          hflam hpos1 hlb_eq hflD ihak ihar ihal
          (Thm.conjE1 (by otype) (by otype) ihb)
          (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihb))
          (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihb))
    · ointro_c; ointro_c hSne4
      olift_c ihak; olift_c ihal; olift_c ihfk; olift_c ihfr; olift_c ihfl; olift_c hflf; olift_c hfla
      let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hSne4
      have hne4 : Thm env Γc1 (¬ₒ (mod 7 (fst (div 7 (.bvar 10))) =ₒ lit 4)) := by
        dsimp only [Γc1] at hSne4 ⊢
        ointro_c hc; olift_c hSne4
        orw_ [eqzT_eq_zero_of_eq (by otype) (litTy 4) hc] at hSne4
        exact (zero_ne_succ (by otype)).mp hSne4
      exact krRzT_LiftStRelAt_app_ne4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        hne4 hflf hfla ihfk ihfr ihfl ihak ihal
  | 4, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env Γc (.bvar 8)) htag
    have hD_lt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv
    have hb_lt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv
    have heq := expr_decomp_lam (by otype : Tm env Γc (.bvar 8)) htag
    orw_ [heq]
    have hD_t : Tm env Γc (fst (div 7 (.bvar 8))) := by otype
    have hb_t : Tm env Γc (snd (div 7 (.bvar 8))) := by otype
    have hm : Tm env Γc (.bvar 6) := by otype
    have hks : Tm env Γc (.bvar 5) := by otype
    have hkt : Tm env Γc (.bvar 4) := by otype
    have hst : Tm env Γc (.bvar 3) := by otype
    have hst' : Tm env Γc (.bvar 2) := by otype
    have hll : Thm env Γc (liftT (.bvar 6) (lamE (fst (div 7 (.bvar 8))) (snd (div 7 (.bvar 8)))) (.bvar 5) =ₒ
        lamE (liftT (.bvar 6) (fst (div 7 (.bvar 8))) (.bvar 5)) (liftT (.bvar 6) (snd (div 7 (.bvar 8))) (S (.bvar 5)))) := by
      unfold lamE tagT; exact liftT_lam hm hD_t hb_t hks
    orw_ [hll]
    have hflD := flevelT_LiftStRelAt hD_t hm hks hkt hst hst' hrel
    have hrelE := LiftStRelAt_extSt hm hks hkt hD_t hst hst' hrel
    have hflb := flevelT_LiftStRelAt hb_t hm (STy hks) (STy hkt) (extStTy hD_t hst) (by otype) hrelE
    have hγ1 : Thm env Γc (stγ (extSt (fst (div 7 (.bvar 8))) (.bvar 3)) =ₒ S (pair (sub (flevelT (fst (div 7 (.bvar 8))) (stγ (.bvar 3))) (lit 1)) (stγ (.bvar 3)))) := by
      unfold extSt; exact stγ_pack (by otype) (by otype) (by otype) (by otype) (by otype)
    have hγ2 : Thm env Γc (stγ (extSt (liftT (.bvar 6) (fst (div 7 (.bvar 8))) (.bvar 5)) (.bvar 2)) =ₒ
        S (pair (sub (flevelT (liftT (.bvar 6) (fst (div 7 (.bvar 8))) (.bvar 5)) (stγ (.bvar 2))) (lit 1)) (stγ (.bvar 2)))) := by
      unfold extSt; exact stγ_pack (by otype) (by otype) (by otype) (by otype) (by otype)
    orw_ [hγ1, hγ2] at hflb
    have sD0 := Thm.allE ih hD_t; onorm_c at sD0
    have sD := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (sD0.mp hD_lt) hm) hks) hkt) hst) hst'; onorm_c at sD
    have ihDk := Thm.conjE1 (by otype) (by otype) (sD.mp hrel)
    have hstE' : Tm env Γc (extSt (liftT (.bvar 6) (fst (div 7 (.bvar 8))) (.bvar 5)) (.bvar 2)) := by otype
    have sb0 := Thm.allE ih hb_t; onorm_c at sb0
    have sb := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (sb0.mp hb_lt) hm) (STy hks)) (STy hkt)) (extStTy hD_t hst)) hstE'; onorm_c at sb
    have ihb := sb.mp hrelE
    exact krRzT_LiftStRelAt_lam_case hD_t hb_t hm hks hkt hst hst' hflD hflb ihDk
      (Thm.conjE1 (by otype) (by otype) ihb)
      (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihb))
      (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihb))
  | 5, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env Γc (.bvar 8)) htag
    have hD_lt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv
    have hB_lt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv
    have heq := expr_decomp_pi (by otype : Tm env Γc (.bvar 8)) htag
    orw_ [heq]
    have hD_t : Tm env Γc (fst (div 7 (.bvar 8))) := by otype
    have hB_t : Tm env Γc (snd (div 7 (.bvar 8))) := by otype
    have hm : Tm env Γc (.bvar 6) := by otype
    have hks : Tm env Γc (.bvar 5) := by otype
    have hkt : Tm env Γc (.bvar 4) := by otype
    have hst : Tm env Γc (.bvar 3) := by otype
    have hst' : Tm env Γc (.bvar 2) := by otype
    have hlp : Thm env Γc (liftT (.bvar 6) (piE (fst (div 7 (.bvar 8))) (snd (div 7 (.bvar 8)))) (.bvar 5) =ₒ
        piE (liftT (.bvar 6) (fst (div 7 (.bvar 8))) (.bvar 5)) (liftT (.bvar 6) (snd (div 7 (.bvar 8))) (S (.bvar 5)))) := by
      unfold piE tagT; exact liftT_forallE hm hD_t hB_t hks
    orw_ [hlp]
    have hflD := flevelT_LiftStRelAt hD_t hm hks hkt hst hst' hrel
    have hrelE := LiftStRelAt_extSt hm hks hkt hD_t hst hst' hrel
    have hflB := flevelT_LiftStRelAt hB_t hm (STy hks) (STy hkt) (extStTy hD_t hst) (by otype) hrelE
    have hγ1 : Thm env Γc (stγ (extSt (fst (div 7 (.bvar 8))) (.bvar 3)) =ₒ S (pair (sub (flevelT (fst (div 7 (.bvar 8))) (stγ (.bvar 3))) (lit 1)) (stγ (.bvar 3)))) := by
      unfold extSt; exact stγ_pack (by otype) (by otype) (by otype) (by otype) (by otype)
    have hγ2 : Thm env Γc (stγ (extSt (liftT (.bvar 6) (fst (div 7 (.bvar 8))) (.bvar 5)) (.bvar 2)) =ₒ
        S (pair (sub (flevelT (liftT (.bvar 6) (fst (div 7 (.bvar 8))) (.bvar 5)) (stγ (.bvar 2))) (lit 1)) (stγ (.bvar 2)))) := by
      unfold extSt; exact stγ_pack (by otype) (by otype) (by otype) (by otype) (by otype)
    orw_ [hγ1, hγ2] at hflB
    have sD0 := Thm.allE ih hD_t; onorm_c at sD0
    have sD := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (sD0.mp hD_lt) hm) hks) hkt) hst) hst'; onorm_c at sD
    have ihD := sD.mp hrel
    have ihDk := Thm.conjE1 (by otype) (by otype) ihD
    have ihDr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihD)
    have ihDl := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihD)
    have hstE' : Tm env Γc (extSt (liftT (.bvar 6) (fst (div 7 (.bvar 8))) (.bvar 5)) (.bvar 2)) := by otype
    have sB0 := Thm.allE ih hB_t; onorm_c at sB0
    have sB := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (sB0.mp hB_lt) hm) (STy hks)) (STy hkt)) (extStTy hD_t hst)) hstE'; onorm_c at sB
    have ihB := sB.mp hrelE
    exact krRzT_LiftStRelAt_pi_case hD_t hB_t hm hks hkt hst hst' hflD hflB ihDk ihDr ihDl
      (Thm.conjE1 (by otype) (by otype) ihB)
      (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihB))
      (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihB))
  | 6, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env Γc (.bvar 8)) htag
    have he_lt := lt_of_le_of_lt (by otype) (by otype) (by otype)
      (le_trans (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (Obj.snd_le (by otype))) hdiv
    have heq := expr_decomp_proj (by otype : Tm env Γc (.bvar 8)) htag
    orw_ [heq]
    have hlp : Thm env Γc (liftT (.bvar 6) (projE (fst (div 7 (.bvar 8))) (fst (snd (div 7 (.bvar 8)))) (snd (snd (div 7 (.bvar 8))))) (.bvar 5) =ₒ
        projE (fst (div 7 (.bvar 8))) (fst (snd (div 7 (.bvar 8)))) (liftT (.bvar 6) (snd (snd (div 7 (.bvar 8)))) (.bvar 5))) := by
      unfold projE tagT; exact liftT_proj (by otype) (by otype) (by otype) (by otype) (by otype)
    orw_ [hlp]
    have hn_t : Tm env Γc (fst (div 7 (.bvar 8))) := by otype
    have hi_t : Tm env Γc (fst (snd (div 7 (.bvar 8)))) := by otype
    have he_t : Tm env Γc (snd (snd (div 7 (.bvar 8)))) := by otype
    have hel_t : Tm env Γc (liftT (.bvar 6) (snd (snd (div 7 (.bvar 8)))) (.bvar 5)) := by otype
    have hm : Tm env Γc (.bvar 6) := by otype
    have hks : Tm env Γc (.bvar 5) := by otype
    have hkt : Tm env Γc (.bvar 4) := by otype
    have hst : Tm env Γc (.bvar 3) := by otype
    have hst' : Tm env Γc (.bvar 2) := by otype
    have hfle := flevelT_LiftStRelAt he_t hm hks hkt hst hst' hrel
    have se0 := Thm.allE ih he_t; onorm_c at se0
    have se := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (se0.mp he_lt) hm) hks) hkt) hst) hst'; onorm_c at se
    have ihel := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (se.mp hrel))
    refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
    · orw_ [krT_proj hn_t hi_t he_t hst, krT_proj hn_t hi_t hel_t hst', liftT_trueIT]
    · orw_ [rzT_proj hn_t hi_t he_t hst, rzT_proj hn_t hi_t hel_t hst', liftT_truePredCode]
    · orw_ [krLevelT_proj hn_t hi_t he_t hst, krLevelT_proj hn_t hi_t hel_t hst', hfle, ihel]

theorem krT_LiftStRelAt {e m ks kt st st' : VExpr}
    (he : Tm env Γ e) (hm : Tm env Γ m) (hks : Tm env Γ ks) (hkt : Tm env Γ kt)
    (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hrel : Thm env Γ (LiftStRelAt m ks kt st st')) :
    Thm env Γ (krT (liftT m e ks) st' =ₒ liftT m (krT e st) kt) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (krRzT_LiftStRelAt_c (env := env)).weak0 he) hm) hks) hkt) hst) hst'
  onorm_c at s; exact Thm.conjE1 (by otype) (by otype) (s.mp hrel)

theorem rzT_LiftStRelAt {e m ks kt st st' : VExpr}
    (he : Tm env Γ e) (hm : Tm env Γ m) (hks : Tm env Γ ks) (hkt : Tm env Γ kt)
    (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hrel : Thm env Γ (LiftStRelAt m ks kt st st')) :
    Thm env Γ (rzT (liftT m e ks) st' =ₒ liftT m (rzT e st) kt) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (krRzT_LiftStRelAt_c (env := env)).weak0 he) hm) hks) hkt) hst) hst'
  onorm_c at s; exact Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (s.mp hrel))

theorem domT_LiftStRelAt {D m ks kt st st' : VExpr}
    (hD : Tm env Γ D) (hm : Tm env Γ m) (hks : Tm env Γ ks) (hkt : Tm env Γ kt)
    (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hrel : Thm env Γ (LiftStRelAt m ks kt st st')) :
    Thm env Γ (domT (liftT m D ks) st' =ₒ liftT m (domT D st) kt) := by
  have hfl := flevelT_LiftStRelAt hD hm hks hkt hst hst' hrel
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (krRzT_LiftStRelAt_c (env := env)).weak0 hD) hm) hks) hkt) hst) hst'
  onorm_c at s
  have hkr := Thm.conjE1 (by otype) (by otype) (s.mp hrel)
  unfold domT; orw_ [hfl, hkr]
  refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT D (stγ st)) (lit 1))) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, liftT_trueST]
  · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ, ifzT_succ]

private theorem rzFamTyT_LiftStRelAt_c :
    Thm env [] (∀ₒ A, ∀ₒ m, ∀ₒ ks, ∀ₒ kt, ∀ₒ st, ∀ₒ st', ∀ₒ K,
      isLargeFamT A =ₒ zero →ₒ
      LiftStRelAt m ks kt st st' →ₒ
      rzFamTyT (liftT m A ks) st' (liftT m K kt) =ₒ liftT m (rzFamTyT A st K) kt) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hlf; ointro_c hrel
  olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih
  olift_c hlf
  -- ctx: 0:hrel, 1:hlf, 2:K, 3:st', 4:st, 5:kt, 6:ks, 7:m, 8:ih, 9:A
  let Γc0 := (fun {Γ} (_ : Thm env Γ _) => Γ) hrel
  have hlt7 : Thm env Γc0 (mod 7 (.bvar 9) <ₒ lit 7) :=
    Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype : Tm env Γc0 (.bvar 9)))
  dsimp only [Γc0] at hlt7
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env _ (mod 7 (.bvar 9))) (by otype) hlt7 fun tg htg => ?_
  ointro_c htag; olift_c ih; olift_c hlf; olift_c hrel
  -- ctx: 0:htag, 1:hrel, 2:hlf, 3:K, 4:st', 5:st, 6:kt, 7:ks, 8:m, 9:ih, 10:A
  match tg, htg with
  | 0, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_bvar (by otype : Tm env Γc (.bvar 10)) htag
    orw_ [heq, bvarE_eq_mul7 (by otype), isLargeFamT_bvar_mul (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 1, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_sort (by otype : Tm env Γc (.bvar 10)) htag
    orw_ [heq]
    have hls : Thm env Γc (liftT (.bvar 8) (sortE (div 7 (.bvar 10))) (.bvar 7) =ₒ sortE (div 7 (.bvar 10))) := by
      unfold sortE tagT; exact liftT_sort (by otype) (by otype) (by otype)
    orw_ [hls, rzFamTyT_sort (by otype) (by otype) (by otype), rzFamTyT_sort (by otype) (by otype) (by otype)]
    unfold piE tagT; orw_ [liftT_forallE (by otype) (by otype) predTyCodeTy (by otype), liftT_predTyCode]
  | 2, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_const (by otype : Tm env Γc (.bvar 10)) htag
    orw_ [heq] at hlf; unfold constE at hlf; orw_ [isLargeFamT_const_p (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 3, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_app (by otype : Tm env Γc (.bvar 10)) htag
    orw_ [heq, isLargeFamT_app (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 4, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_lam (by otype : Tm env Γc (.bvar 10)) htag
    orw_ [heq, isLargeFamT_lam (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)
  | 5, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env Γc (.bvar 10)) htag
    have hBlt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv
    have heq := expr_decomp_pi (by otype : Tm env Γc (.bvar 10)) htag
    orw_ [heq] at hlf; orw_ [heq]
    orw_ [isLargeFamT_pi (by otype) (by otype)] at hlf
    have hBlf := Thm.conjE2 (by otype) (by otype) ((add_eq_zero (by otype) (by otype)).mp hlf)
    have hD_t : Tm env Γc (fst (div 7 (.bvar 10))) := by otype
    have hB_t : Tm env Γc (snd (div 7 (.bvar 10))) := by otype
    have hm : Tm env Γc (.bvar 8) := by otype
    have hks : Tm env Γc (.bvar 7) := by otype
    have hkt : Tm env Γc (.bvar 6) := by otype
    have hst : Tm env Γc (.bvar 5) := by otype
    have hst' : Tm env Γc (.bvar 4) := by otype
    have hK : Tm env Γc (.bvar 3) := by otype
    have hlp : Thm env Γc (liftT (.bvar 8) (piE (fst (div 7 (.bvar 10))) (snd (div 7 (.bvar 10)))) (.bvar 7) =ₒ
        piE (liftT (.bvar 8) (fst (div 7 (.bvar 10))) (.bvar 7)) (liftT (.bvar 8) (snd (div 7 (.bvar 10))) (S (.bvar 7)))) := by
      unfold piE tagT; exact liftT_forallE hm hD_t hB_t hks
    have hdom := domT_LiftStRelAt hD_t hm hks hkt hst hst' hrel
    have hrelE := LiftStRelAt_extSt hm hks hkt hD_t hst hst' hrel
    have hK' : Thm env Γc (appE (liftT (lit 1) (liftT (.bvar 8) (.bvar 3) (.bvar 6)) zero) (bvarE zero) =ₒ
        liftT (.bvar 8) (appE (liftT (lit 1) (.bvar 3) zero) (bvarE zero)) (S (.bvar 6))) := by
      unfold appE tagT
      orw_ [liftT_app hm (by otype) (bvarETy Obj.zeroTy) (STy hkt),
        liftTm_liftT1_comm hm hK hkt,
        liftT_bvarE_lt hm Obj.zeroTy (STy hkt) (zero_lt_succ hkt)]
    have s0 := Thm.allE ih hB_t; onorm_c at s0
    have s1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (s0.mp hBlt) hm) (STy hks)) (STy hkt))
      (extStTy hD_t hst))
      (extStTy (by otype : Tm env Γc (liftT (.bvar 8) (fst (div 7 (.bvar 10))) (.bvar 7))) hst'))
      (appETy (by otype : Tm env Γc (liftT (lit 1) (.bvar 3) zero)) (bvarETy Obj.zeroTy))
    onorm_c at s1
    have ihB := (s1.mp hBlf).mp hrelE
    orw_ [hlp, rzFamTyT_pi hD_t hB_t hst hK, rzFamTyT_pi (by otype) (by otype) hst' (by otype), hK', ihB, hdom]
    unfold piE tagT; orw_ [liftT_forallE hm (domTTy hD_t hst) (by otype) hkt]
  | 6, _ =>
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) htag
    have heq := expr_decomp_proj (by otype : Tm env Γc (.bvar 10)) htag
    orw_ [heq, isLargeFamT_proj (by otype) (by otype) (by otype)] at hlf
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hlf) (by otype)

theorem rzFamTyT_LiftStRel {m A st st' K : VExpr}
    (hm : Tm env Γ m) (hA : Tm env Γ A) (hst : Tm env Γ st) (hst' : Tm env Γ st') (hK : Tm env Γ K)
    (hlf : Thm env Γ (isLargeFamT A =ₒ zero))
    (hl : Thm env Γ (LiftStRel m st st')) :
    Thm env Γ (rzFamTyT (liftT m A zero) st' (liftT m K zero) =ₒ liftT m (rzFamTyT A st K) zero) := by
  have hrel := LiftStRelAt_zero_of_LiftStRel hm hst hst' hl
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
    (rzFamTyT_LiftStRelAt_c (env := env)).weak0 hA) hm) Obj.zeroTy) Obj.zeroTy) hst) hst') hK
  onorm_c at s; exact (s.mp hlf).mp hrel

end LiftStRelAtLaws

/-! ### Part 2: `Case4DomOK`, `KrCasesOKFull`, and `TypeEnvRelFull` -/

/-- Any Case 4 term whose `krT` is a parametric motive lambda has domain `motiveTyT param0Code`. -/
def Case4DomOK (e st : VExpr) : VExpr :=
  isParamMotiveLamT (krT e st) =ₒ zero →ₒ fst (div 7 (krT e st)) =ₒ motiveTyT param0Code

/-- Enriched 4-case realizability invariant: `KrCasesOK`, unconditional `AppCompatAll`,
    and Case 4 domain shape `Case4DomOK`. -/
def KrCasesOKFull (Δ e1 e2 A st : VExpr) : VExpr :=
  KrCasesOK Δ e1 e2 A st ∧ₒ
  (AppCompatAll e1 ∧ₒ AppCompatAll e2) ∧ₒ
  (flevelT A (stγ st) =ₒ lit 2 →ₒ zero <ₒ isLargeT A (stγ st) →ₒ Case4DomOK e1 st ∧ₒ Case4DomOK e2 st)

/-- Enriched single-substitution type-level environment relation: `TypeEnvRel` plus per-variable
    unconditional `AppCompatAll`, `Case4DomOK`, and universal `Case4HeadT` flevel-1. -/
def TypeEnvRelFull (Δ g γ θ sh st : VExpr) : VExpr :=
  TypeEnvRel Δ g γ θ sh st ∧ₒ
  (∀ₒ i, ∀ₒ A, lookT g.lift.lift i =ₒ S A →ₒ
    AppCompatAll (nthBvarT i θ.lift.lift sh.lift.lift) ∧ₒ
    (flevelT (parSubT θ.lift.lift sh.lift.lift A) (stγ st.lift.lift) =ₒ lit 2 →ₒ
     zero <ₒ isLargeT (parSubT θ.lift.lift sh.lift.lift A) (stγ st.lift.lift) →ₒ
     Case4DomOK (nthBvarT i θ.lift.lift sh.lift.lift) st.lift.lift) ∧ₒ
    (Case4HeadT A =ₒ zero →ₒ
     ∀ₒ m, ∀ₒ γ1, flevelT (liftT m (nthBvarT i θ.lift.lift.lift.lift sh.lift.lift.lift.lift) zero) γ1 =ₒ lit 1))

section FullSimpTy
variable {m k : Nat} {Δ g γ θ sh st e e1 e2 A x : VExpr}

@[obj_simp] theorem Case4DomOK_liftN :
    (Case4DomOK e st).liftN m k = Case4DomOK (e.liftN m k) (st.liftN m k) := by
  simp only [Case4DomOK, obj_simp]

@[obj_simp] theorem Case4DomOK_inst :
    (Case4DomOK e st).inst x k = Case4DomOK (e.inst x k) (st.inst x k) := by
  simp only [Case4DomOK, obj_simp]

@[obj_simp] theorem KrCasesOKFull_liftN :
    (KrCasesOKFull Δ e1 e2 A st).liftN m k =
      KrCasesOKFull (Δ.liftN m k) (e1.liftN m k) (e2.liftN m k) (A.liftN m k) (st.liftN m k) := by
  simp only [KrCasesOKFull, obj_simp]

@[obj_simp] theorem KrCasesOKFull_inst :
    (KrCasesOKFull Δ e1 e2 A st).inst x k =
      KrCasesOKFull (Δ.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k) (st.inst x k) := by
  simp only [KrCasesOKFull, obj_simp]

@[obj_simp] theorem TypeEnvRelFull_liftN :
    (TypeEnvRelFull Δ g γ θ sh st).liftN m k =
      TypeEnvRelFull (Δ.liftN m k) (g.liftN m k) (γ.liftN m k) (θ.liftN m k) (sh.liftN m k) (st.liftN m k) := by
  simp only [TypeEnvRelFull, obj_simp, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]
  rfl

@[obj_simp] theorem TypeEnvRelFull_inst :
    (TypeEnvRelFull Δ g γ θ sh st).inst x k =
      TypeEnvRelFull (Δ.inst x k) (g.inst x k) (γ.inst x k) (θ.inst x k) (sh.inst x k) (st.inst x k) := by
  simp only [TypeEnvRelFull, obj_simp, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]
  rfl

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem Case4DomOKTy (he : Tm env Γ e) (hst : Tm env Γ st) :
    env.HasType Γ (Case4DomOK e st) (.sort .zero) := by
  unfold Case4DomOK; otype

theorem KrCasesOKFullTy (hΔ : Tm env Γ Δ) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2)
    (hA : Tm env Γ A) (hst : Tm env Γ st) :
    env.HasType Γ (KrCasesOKFull Δ e1 e2 A st) (.sort .zero) := by
  unfold KrCasesOKFull Case4DomOK; otype

theorem TypeEnvRelFullTy (hΔ : Tm env Γ Δ) (hg : Tm env Γ g) (hγ : Tm env Γ γ)
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hst : Tm env Γ st) :
    env.HasType Γ (TypeEnvRelFull Δ g γ θ sh st) (.sort .zero) := by
  unfold TypeEnvRelFull Case4DomOK; otype

end Ty
end FullSimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine Case4DomOKTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine KrCasesOKFullTy ?_ ?_ ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine TypeEnvRelFullTy ?_ ?_ ?_ ?_ ?_ ?_) <;> otype))

section FullLaws
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 2400000

theorem Case4BaseT_flevel2_isLarge_pos {A γ : VExpr} (hA : Tm env Γ A) (hγ : Tm env Γ γ)
    (hcb : Thm env Γ (Case4BaseT A =ₒ zero)) :
    Thm env Γ (flevelT A γ =ₒ lit 2 ∧ₒ zero <ₒ isLargeT A γ) := by
  obtain ⟨_, hu2, hdisj⟩ := Case4BaseT_elim hA hcb
  have mk : ∀ {Γ' : List VExpr} {X u γ' : VExpr}, Tm env Γ' X → Tm env Γ' u → Tm env Γ' γ' →
      Thm env Γ' (levT u =ₒ lit 2) →
      Thm env Γ' (flevelT X (S (pair (lit 2) γ')) =ₒ lit 2) →
      Thm env Γ' (flevelT (piE (motiveTyT u) X) γ' =ₒ lit 2 ∧ₒ zero <ₒ isLargeT (piE (motiveTyT u) X) γ') :=
    fun {Γ' X u γ'} hX hu hγ' hu2' hflX => by
      have hflM := flevelT_motiveTyT_u2 hu hγ' hu2'
      have hlgM := isLargeT_motiveTyT_u2 hu hγ' hu2'
      have hfl : Thm env Γ' (flevelT (piE (motiveTyT u) X) γ' =ₒ lit 2) := by
        unfold piE tagT; orw_ [flevelT_forallE (by otype) hX hγ', hflM, lit_sub 3 1, hflX]
      have hlg : Thm env Γ' (zero <ₒ isLargeT (piE (motiveTyT u) X) γ') := by
        have hp := isLargeT_pi (by otype : Tm env Γ' (motiveTyT u)) hX hγ'
        orw_ [hp, hflM, lit_sub 3 1, hflX, lit_sub 2 1]
        rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, hlgM]
        rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]; exact zero_lt_succ Obj.zeroTy
      exact Thm.conjI (by otype) (by otype) hfl hlg
  refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
    (fun hrec => by
      olift_c hu2; onorm_c at hrec; orw_ [hrec]; unfold recTyT
      have h := mk (X := tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy))
        (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0))))))))))
        (u := div 7 (snd (div 7 (fst (div 7 A.lift))))) (γ' := γ.lift)
        (by otype) (by otype) (by otype) hu2 (by
        orw_ [flevelT_forallE, flevelT_forallE, flevelT_forallE, numT_enc_app (.bvar 3) (.bvar 0), flevelT_app]
        orw_ [numT_bvar_eq 3]; unfold bvarE tagT; rw [lit_zero]
        orw_ [add_zero, flevelT_bvar0]; rw [show lit 3 = S (S (S zero)) from rfl]
        orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons])
      unfold piE at h; exact h)
    (fun hrest => by
      olift_c hu2; onorm_c at hrest
      refine Thm.disjEH (by otype) (by otype) (by otype) hrest
        (fun hiz => by
          olift_c hu2; onorm_c at hiz; orw_ [hiz]; unfold iotaZeroTyT
          have h := mk (X := tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy))
            (numT (encExpr (.app (.bvar 2) Incomplete.zero)))))))
            (u := div 7 (snd (div 7 (fst (div 7 A.lift.lift))))) (γ' := γ.lift.lift)
            (by otype) (by otype) (by otype) hu2 (by
            orw_ [flevelT_forallE, flevelT_forallE, numT_enc_app (.bvar 2) Incomplete.zero, flevelT_app]
            orw_ [numT_bvar_eq 2]; unfold bvarE tagT; rw [lit_zero]
            orw_ [add_zero, flevelT_bvar0]; rw [show lit 2 = S (S zero) from rfl]
            orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons])
          unfold piE at h; exact h)
        (fun his => by
          olift_c hu2; onorm_c at his; orw_ [his]; unfold iotaSuccTyT
          have h := mk (X := tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy))
            (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0)))))))))))
            (u := div 7 (snd (div 7 (fst (div 7 A.lift.lift))))) (γ' := γ.lift.lift)
            (by otype) (by otype) (by otype) hu2 (by
            orw_ [flevelT_forallE, flevelT_forallE, flevelT_forallE, numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0)), flevelT_app]
            orw_ [numT_bvar_eq 3]; unfold bvarE tagT; rw [lit_zero]
            orw_ [add_zero, flevelT_bvar0]; rw [show lit 3 = S (S (S zero)) from rfl]
            orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons])
          unfold piE at h; exact h))

theorem Case4HeadT_flevel2_isLarge_pos_c :
    Thm env [] (∀ₒ A, Case4HeadT A =ₒ zero →ₒ ∀ₒ γ, flevelT A γ =ₒ lit 2 ∧ₒ zero <ₒ isLargeT A γ) := by
  refine Thm.sind (P := Case4HeadT (.bvar 0) =ₒ zero →ₒ ∀ₒ γ, flevelT (.bvar 1) γ =ₒ lit 2 ∧ₒ zero <ₒ isLargeT (.bvar 1) γ) (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c hc4; ointro_c
  olift_c ih; olift_c ih; olift_c hc4
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hc4
  have hA : Tm env Γc (.bvar 3) := by otype
  have hγ : Tm env Γc (.bvar 0) := by otype
  have hpi := Case4HeadT_is_pi hA hc4
  have hm5 : Thm env Γc (mod 7 (.bvar 3) =ₒ lit 5) := by
    orw_ [hpi]; unfold piE; exact mod_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide))
  have hdiv := tag7_sub_lt (by decide) (by decide) hA hm5
  have hBlt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv
  orw_ [hpi] at hc4; orw_ [hpi]
  have hD_t : Tm env Γc (fst (div 7 (.bvar 3))) := by otype
  have hB_t : Tm env Γc (snd (div 7 (.bvar 3))) := by otype
  have hcases := Case4HeadT_pi_cases hD_t hB_t hc4
  dsimp only [Γc] at ih hBlt hcases
  refine Thm.disjEH (by otype) (by otype) (by otype) hcases
    (fun hbase => by
      onorm_c at hbase ⊢
      exact Case4BaseT_flevel2_isLarge_pos (by otype : Tm env _ (piE (fst (div 7 (.bvar 4))) (snd (div 7 (.bvar 4)))))
        (by otype : Tm env _ (.bvar 1)) hbase)
    (fun hstep => by
      olift_c ih; olift_c hBlt; onorm_c at hstep ⊢
      let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hstep
      have hcB := Thm.conjE2 (by otype : env.HasType Γ2 _ (.sort .zero)) (by otype : env.HasType Γ2 _ (.sort .zero)) hstep
      have s0 := Thm.allE ih (by otype : Tm env Γ2 (snd (div 7 (.bvar 4)))); onorm_c at s0
      have s1 := Thm.allE ((s0.mp hBlt).mp hcB)
        (by otype : Tm env Γ2 (S (pair (sub (flevelT (fst (div 7 (.bvar 4))) (.bvar 1)) (lit 1)) (.bvar 1))))
      onorm_c at s1
      have hflB := Thm.conjE1 (by otype) (by otype) s1
      have hlgB := Thm.conjE2 (by otype) (by otype) s1
      have hfl : Thm env Γ2 (flevelT (piE (fst (div 7 (.bvar 4))) (snd (div 7 (.bvar 4)))) (.bvar 1) =ₒ lit 2) := by
        unfold piE tagT; orw_ [flevelT_forallE (by otype) (by otype) (by otype), hflB]
      have hlg : Thm env Γ2 (zero <ₒ isLargeT (piE (fst (div 7 (.bvar 4))) (snd (div 7 (.bvar 4)))) (.bvar 1)) := by
        have hp := isLargeT_pi (by otype : Tm env Γ2 (fst (div 7 (.bvar 4)))) (by otype : Tm env Γ2 (snd (div 7 (.bvar 4)))) (by otype : Tm env Γ2 (.bvar 1))
        orw_ [hp, hflB, lit_sub 2 1]
        rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
        dsimp only [Γ2] at hlgB ⊢
        refine cases_zero_succ (by otype : Tm env _ (isLargeT (fst (div 7 (.bvar 4))) (.bvar 1))) (by otype) ?_ ?_
        · ointro_c hz; olift_c hlgB; orw_ [hz, ifzT_zero]; exact hlgB
        · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]; exact zero_lt_succ Obj.zeroTy
      exact Thm.conjI (by otype) (by otype) hfl hlg)

theorem Case4HeadT_flevel2_isLarge_pos {A γ : VExpr} (hA : Tm env Γ A) (hγ : Tm env Γ γ)
    (hc4 : Thm env Γ (Case4HeadT A =ₒ zero)) :
    Thm env Γ (flevelT A γ =ₒ lit 2 ∧ₒ zero <ₒ isLargeT A γ) := by
  have s0 := Thm.allE (Case4HeadT_flevel2_isLarge_pos_c (env := env)).weak0 hA
  onorm_c at s0
  have s := Thm.allE (s0.mp hc4) hγ
  onorm_c at s; exact s

private theorem Case4HeadT_of_liftT1 {e : VExpr} (he : Tm env Γ e)
    (hc4 : Thm env Γ (Case4HeadT (liftT (lit 1) e zero) =ₒ zero)) :
    Thm env Γ (Case4HeadT e =ₒ zero) := by
  have hns0 : Thm env Γ (NoLargeSortT zero =ₒ zero) := by
    have h0 := NoLargeSortT_bvar_mul (env := env) (Γ := Γ) Obj.zeroTy
    orw_ [mul_zero] at h0; exact h0
  have h := Case4HeadT_instT (by otype) Obj.zeroTy Obj.zeroTy hc4 hns0
  orw_ [instT_liftT_self he Obj.zeroTy Obj.zeroTy] at h; exact h

theorem Case4DomOK_lift {m e st st' : VExpr}
    (hm : Tm env Γ m) (he : Tm env Γ e) (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hlst : Thm env Γ (LiftStRel m st st'))
    (hd : Thm env Γ (Case4DomOK e st)) :
    Thm env Γ (Case4DomOK (liftT m e zero) st') := by
  have hkr := LiftStRel_kr hm hst hst' he hlst
  unfold Case4DomOK at hd ⊢
  ointro_c h0; olift_c hd; olift_c hkr
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
  orw_ [hkr] at h0
  have hiff := isParamMotiveLamT_liftT (by otype : Tm env Γc m.lift) (by otype : Tm env Γc (krT e.lift st.lift)) Obj.zeroTy
  have h0' := (Thm.conjE1 (by otype) (by otype) hiff).mp h0
  have hdom := hd.mp h0'
  have ⟨hm4, _, _⟩ := isParamMotiveLamT_zero_elim (by otype : Tm env Γc (krT e.lift st.lift)) h0'
  have heq := expr_decomp_lam (by otype : Tm env Γc (krT e.lift st.lift)) hm4
  have hll : Thm env Γc (liftT m.lift (krT e.lift st.lift) zero =ₒ
      lamE (liftT m.lift (fst (div 7 (krT e.lift st.lift))) zero) (liftT m.lift (snd (div 7 (krT e.lift st.lift))) (lit 1))) := by
    have h : Thm env Γc (liftT m.lift (lamE (fst (div 7 (krT e.lift st.lift))) (snd (div 7 (krT e.lift st.lift)))) zero =ₒ
        lamE (liftT m.lift (fst (div 7 (krT e.lift st.lift))) zero) (liftT m.lift (snd (div 7 (krT e.lift st.lift))) (lit 1))) := by
      unfold lamE tagT; exact liftT_lam (by otype) (by otype) (by otype) Obj.zeroTy
    orw_ [← heq] at h; exact h
  orw_ [hkr, hll]
  unfold lamE
  orw_ [div_tag (k := 7) (by decide) (by otype) (litTy 4) (lit_lt (by decide)), fst_pair (by otype) (by otype),
    hdom, liftT_motiveTyT (by otype) param0CodeTy Obj.zeroTy]

theorem KrCasesOKFull_symm {Δ e1 e2 A st : VExpr}
    (hΔ : Tm env Γ Δ) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) (hst : Tm env Γ st)
    (hch : Thm env Γ (CtxHygieneT Δ))
    (h3lf : Thm env Γ (flevelT A (stγ st) =ₒ lit 3 →ₒ isLargeFamT A =ₒ zero))
    (h : Thm env Γ (KrCasesOKFull Δ e1 e2 A st)) :
    Thm env Γ (KrCasesOKFull Δ e2 e1 A st) := by
  unfold KrCasesOKFull at h ⊢
  have r1 := Thm.conjE2 (by otype) (by otype) h
  have p := Thm.conjE1 (by otype) (by otype) r1
  have d := Thm.conjE2 (by otype) (by otype) r1
  refine Thm.conjI (by otype) (by otype)
    (KrCasesOK_symm hΔ he2 he1 hA hst hch h3lf (Thm.conjE1 (by otype) (by otype) h))
    (Thm.conjI (by otype) (by otype)
      (Thm.conjI (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) p) (Thm.conjE1 (by otype) (by otype) p)) ?_)
  ointro_c hf2; ointro_c hlg; olift_c d; olift_c d; olift_c hf2
  have dd := (d.mp hf2).mp hlg
  exact Thm.conjI (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) dd) (Thm.conjE1 (by otype) (by otype) dd)

theorem KrCasesOKFull_trans {Δ e1 m e2 A st : VExpr}
    (hΔ : Tm env Γ Δ) (he1 : Tm env Γ e1) (hm : Tm env Γ m) (he2 : Tm env Γ e2)
    (hA : Tm env Γ A) (hst : Tm env Γ st)
    (hch : Thm env Γ (CtxHygieneT Δ))
    (h3lf : Thm env Γ (flevelT A (stγ st) =ₒ lit 3 →ₒ isLargeFamT A =ₒ zero))
    (h1 : Thm env Γ (KrCasesOKFull Δ e1 m A st))
    (h2 : Thm env Γ (KrCasesOKFull Δ m e2 A st)) :
    Thm env Γ (KrCasesOKFull Δ e1 e2 A st) := by
  unfold KrCasesOKFull at h1 h2 ⊢
  have r1 := Thm.conjE2 (by otype) (by otype) h1
  have r2 := Thm.conjE2 (by otype) (by otype) h2
  have p1 := Thm.conjE1 (by otype) (by otype) r1; have d1 := Thm.conjE2 (by otype) (by otype) r1
  have p2 := Thm.conjE1 (by otype) (by otype) r2; have d2 := Thm.conjE2 (by otype) (by otype) r2
  refine Thm.conjI (by otype) (by otype)
    (KrCasesOK_trans hΔ he1 hm he2 hA hst hch h3lf (Thm.conjE1 (by otype) (by otype) h1) (Thm.conjE1 (by otype) (by otype) h2))
    (Thm.conjI (by otype) (by otype)
      (Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) p1) (Thm.conjE2 (by otype) (by otype) p2)) ?_)
  ointro_c hf2; ointro_c hlg; olift_c d1; olift_c d1; olift_c d2; olift_c d2; olift_c hf2
  exact Thm.conjI (by otype) (by otype)
    (Thm.conjE1 (by otype) (by otype) ((d1.mp hf2).mp hlg))
    (Thm.conjE2 (by otype) (by otype) ((d2.mp hf2).mp hlg))

theorem KrCasesOKFull_refl_left {Δ e1 e2 A st : VExpr}
    (hΔ : Tm env Γ Δ) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) (hst : Tm env Γ st)
    (hch : Thm env Γ (CtxHygieneT Δ))
    (h3lf : Thm env Γ (flevelT A (stγ st) =ₒ lit 3 →ₒ isLargeFamT A =ₒ zero))
    (h : Thm env Γ (KrCasesOKFull Δ e1 e2 A st)) :
    Thm env Γ (KrCasesOKFull Δ e1 e1 A st) := by
  unfold KrCasesOKFull at h ⊢
  have r1 := Thm.conjE2 (by otype) (by otype) h
  have a1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) r1)
  have d := Thm.conjE2 (by otype) (by otype) r1
  refine Thm.conjI (by otype) (by otype)
    (KrCasesOK_refl_left hΔ he1 he2 hA hst hch h3lf (Thm.conjE1 (by otype) (by otype) h))
    (Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) a1 a1) ?_)
  ointro_c hf2; ointro_c hlg; olift_c d; olift_c d; olift_c hf2
  have d1 := Thm.conjE1 (by otype) (by otype) ((d.mp hf2).mp hlg)
  exact Thm.conjI (by otype) (by otype) d1 d1

theorem KrCasesOK_lift {m Δ Δ' e1 e2 A st st' : VExpr}
    (hm : Tm env Γ m) (hΔ : Tm env Γ Δ) (hΔ' : Tm env Γ Δ') (he1 : Tm env Γ e1)
    (he2 : Tm env Γ e2) (hA : Tm env Γ A) (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hctx : Thm env Γ (CtxExtRel m Δ Δ')) (hlst : Thm env Γ (LiftStRel m st st'))
    (h3lf : Thm env Γ (flevelT A (stγ st) =ₒ lit 3 →ₒ isLargeFamT A =ₒ zero))
    (h : Thm env Γ (KrCasesOK Δ e1 e2 A st)) :
    Thm env Γ (KrCasesOK Δ' (liftT m e1 zero) (liftT m e2 zero) (liftT m A zero) st') := by
  have hflA := LiftStRel_flevel hm hst hst' hA hlst
  have hlgA := LiftStRel_isLarge hm hst hst' hA hlst
  have hkr1 := LiftStRel_kr hm hst hst' he1 hlst
  have hkr2 := LiftStRel_kr hm hst hst' he2 hlst
  have hkrA := LiftStRel_kr hm hst hst' hA hlst
  have hrz1 := LiftStRel_rz hm hst hst' he1 hlst
  have hrz2 := LiftStRel_rz hm hst hst' he2 hlst
  have hvl1 := LiftStRel_lvl hm hst hst' he1 hlst
  have hvl2 := LiftStRel_lvl hm hst hst' he2 hlst
  unfold KrCasesOK at h ⊢
  have h1 := Thm.conjE1 (by otype) (by otype) h
  have r1 := Thm.conjE2 (by otype) (by otype) h
  have h2 := Thm.conjE1 (by otype) (by otype) r1
  have r2 := Thm.conjE2 (by otype) (by otype) r1
  have h3 := Thm.conjE1 (by otype) (by otype) r2
  have h4 := Thm.conjE2 (by otype) (by otype) r2
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_))
  · ointro_c hf1; olift_c h1; olift_c hflA
    orw_ [hflA] at hf1
    have c := h1.mp hf1; unfold KrCase1OK at c ⊢
    exact Thm.conjI (by otype) (by otype)
      (AppCompatAll_liftT (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) c))
      (AppCompatAll_liftT (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c))
  · ointro_c hf2; ointro_c hsm; olift_c h2; olift_c h2; olift_c hflA; olift_c hflA; olift_c hlgA; olift_c hlgA
    olift_c hctx; olift_c hctx; olift_c hkr1; olift_c hkr1; olift_c hkr2; olift_c hkr2; olift_c hkrA; olift_c hkrA; olift_c hf2
    orw_ [hflA] at hf2; orw_ [hlgA] at hsm
    have c := (h2.mp hf2).mp hsm; unfold KrCase2OK at c ⊢
    have ca1 := Thm.conjE1 (by otype) (by otype) c
    have ca2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)
    have cbd := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)
    have cbd' := CtxExtRel_apply (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hctx cbd
    orw_ [← hkr1, ← hkr2, ← hkrA] at cbd'
    exact Thm.conjI (by otype) (by otype) (AppCompatAll_liftT (by otype) (by otype) ca1)
      (Thm.conjI (by otype) (by otype) (AppCompatAll_liftT (by otype) (by otype) ca2) cbd')
  · ointro_c hf3; olift_c h3; olift_c h3lf; olift_c hflA; olift_c hctx; olift_c hlst
    olift_c hkr1; olift_c hkr2; olift_c hkrA; olift_c hrz1; olift_c hrz2; olift_c hvl1; olift_c hvl2
    let Γc3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
    orw_ [hflA] at hf3
    have hlf := h3lf.mp hf3
    have c := h3.mp hf3; unfold KrCase3OK at c ⊢
    have hlv := Thm.conjE1 (by otype) (by otype) c
    have hle := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)
    have hfd := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c))
    have hkr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)))
    have hrz := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)))
    have hkr_w := CtxExtRel_apply (by otype : Tm env Γc3 m.lift) (by otype : Tm env Γc3 Δ.lift) (by otype : Tm env Γc3 Δ'.lift)
      (by otype) (by otype) (by otype) hctx hkr
    have hiA := instL1T_liftT (by otype : Tm env Γc3 m.lift) (by otype : Tm env Γc3 (krT A.lift st.lift)) Obj.zeroTy (by otype : Tm env Γc3 (krLevelT e1.lift st.lift))
    orw_ [← hkr1, ← hkr2, ← hiA, ← hkrA, ← hvl1] at hkr_w
    have hrz_w := CtxExtRel_apply (by otype : Tm env Γc3 m.lift) (by otype : Tm env Γc3 Δ.lift) (by otype : Tm env Γc3 Δ'.lift)
      (by otype) (by otype) (by otype) hctx hrz
    have hrf := rzFamTyT_LiftStRel (by otype : Tm env Γc3 m.lift) (by otype : Tm env Γc3 A.lift)
      (by otype : Tm env Γc3 st.lift) (by otype : Tm env Γc3 st'.lift) (by otype : Tm env Γc3 (krT e1.lift st.lift)) hlf hlst
    orw_ [← hrz1, ← hrz2, ← hrf, ← hkr1] at hrz_w
    have hfd_w := FamDomsOK_lift (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hctx hlst hfd
    exact Thm.conjI (by otype) (by otype) (by orw_ [hvl1, hvl2]; exact hlv)
      (Thm.conjI (by otype) (by otype) (by orw_ [hvl1]; exact hle)
      (Thm.conjI (by otype) (by otype) hfd_w
      (Thm.conjI (by otype) (by otype) hkr_w hrz_w)))
  · ointro_c hf2; ointro_c hlg; olift_c h4; olift_c h4; olift_c hflA; olift_c hflA; olift_c hlgA; olift_c hlgA
    olift_c hkr1; olift_c hkr1; olift_c hkr2; olift_c hkr2; olift_c hkrA; olift_c hkrA
    olift_c hctx; olift_c hctx; olift_c hlst; olift_c hlst; olift_c hf2
    orw_ [hflA] at hf2; orw_ [hlgA] at hlg
    have c := (h4.mp hf2).mp hlg; unfold KrCase4OK at c ⊢
    have cp := Thm.conjE1 (by otype) (by otype) c
    have ca1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)
    have ca2 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) c)
    have ca1' := Case4AppCompat_lift (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hctx hlst ca1
    have ca2' := Case4AppCompat_lift (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hctx hlst ca2
    refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ca1' ca2')
    ointro_c; ointro_c hlv; olift_c cp; olift_c cp; olift_c hctx; olift_c hctx
    olift_c hkr1; olift_c hkr1; olift_c hkr2; olift_c hkr2; olift_c hkrA; olift_c hkrA
    let Γc4 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlv
    have hm4 : Tm env Γc4 m.lift.lift.lift.lift := by otype
    have hv4 : Tm env Γc4 (.bvar 1) := by otype
    have s := Thm.allE cp hv4; onorm_c at s
    have hw := CtxExtRel_apply hm4 (by otype : Tm env Γc4 Δ.lift.lift.lift.lift) (by otype : Tm env Γc4 Δ'.lift.lift.lift.lift)
      (by otype) (by otype) (by otype) hctx (s.mp hlv)
    have hi1 := instL1T_liftT hm4 (by otype : Tm env Γc4 (krT e1.lift.lift.lift.lift st.lift.lift.lift.lift)) Obj.zeroTy hv4
    have hi2 := instL1T_liftT hm4 (by otype : Tm env Γc4 (krT e2.lift.lift.lift.lift st.lift.lift.lift.lift)) Obj.zeroTy hv4
    have hiA := instL1T_liftT hm4 (by otype : Tm env Γc4 (krT A.lift.lift.lift.lift st.lift.lift.lift.lift)) Obj.zeroTy hv4
    orw_ [← hi1, ← hi2, ← hiA, ← hkr1, ← hkr2, ← hkrA] at hw; exact hw

theorem KrCasesOKFull_lift {m Δ Δ' e1 e2 A st st' : VExpr}
    (hm : Tm env Γ m) (hΔ : Tm env Γ Δ) (hΔ' : Tm env Γ Δ') (he1 : Tm env Γ e1)
    (he2 : Tm env Γ e2) (hA : Tm env Γ A) (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hctx : Thm env Γ (CtxExtRel m Δ Δ')) (hlst : Thm env Γ (LiftStRel m st st'))
    (h3lf : Thm env Γ (flevelT A (stγ st) =ₒ lit 3 →ₒ isLargeFamT A =ₒ zero))
    (h : Thm env Γ (KrCasesOKFull Δ e1 e2 A st)) :
    Thm env Γ (KrCasesOKFull Δ' (liftT m e1 zero) (liftT m e2 zero) (liftT m A zero) st') := by
  unfold KrCasesOKFull at h ⊢
  have r1 := Thm.conjE2 (by otype) (by otype) h
  have p := Thm.conjE1 (by otype) (by otype) r1
  have d := Thm.conjE2 (by otype) (by otype) r1
  have hflA := LiftStRel_flevel hm hst hst' hA hlst
  have hlgA := LiftStRel_isLarge hm hst hst' hA hlst
  refine Thm.conjI (by otype) (by otype)
    (KrCasesOK_lift hm hΔ hΔ' he1 he2 hA hst hst' hctx hlst h3lf (Thm.conjE1 (by otype) (by otype) h))
    (Thm.conjI (by otype) (by otype)
      (Thm.conjI (by otype) (by otype)
        (AppCompatAll_liftT hm he1 (Thm.conjE1 (by otype) (by otype) p))
        (AppCompatAll_liftT hm he2 (Thm.conjE2 (by otype) (by otype) p))) ?_)
  ointro_c hf2; ointro_c hlg; olift_c d; olift_c d; olift_c hflA; olift_c hflA; olift_c hlgA; olift_c hlgA; olift_c hlst; olift_c hlst; olift_c hf2
  orw_ [hflA] at hf2; orw_ [hlgA] at hlg
  have dd := (d.mp hf2).mp hlg
  exact Thm.conjI (by otype) (by otype)
    (Case4DomOK_lift (by otype) (by otype) (by otype) (by otype) hlst (Thm.conjE1 (by otype) (by otype) dd))
    (Case4DomOK_lift (by otype) (by otype) (by otype) (by otype) hlst (Thm.conjE2 (by otype) (by otype) dd))

theorem TypeEnvRelFull_zero :
    Thm env Γ (TypeEnvRelFull zero zero zero zero zero (packSt zero zero zero zero zero)) := by
  unfold TypeEnvRelFull
  refine Thm.conjI (by otype) (by otype) TypeEnvRel_zero ?_
  ointro_c; ointro_c; ointro_c hlk
  orw_ [lookT_zero (by otype)] at hlk
  exact Thm.exfalso ((succ_ne_zero (by otype)).mp (osymm hlk)) (by otype)

/-- `TypeEnvRel` extension requiring only `HygieneT (domT (parSubT θ sh D) st) = 0`
    (used in `beta` where no explicit `BDeriv` of `D : sortE u` is present). -/
theorem TypeEnvRel_ext_small_hyg {Δ g γ θ sh st D : VExpr}
    (hΔ : Tm env Γ Δ) (hg : Tm env Γ g) (hγ : Tm env Γ γ) (hθ : Tm env Γ θ)
    (hsh : Tm env Γ sh) (hst : Tm env Γ st) (hD : Tm env Γ D)
    (henv : Thm env Γ (TypeEnvRel Δ g γ θ sh st))
    (hDs : Thm env Γ (sortsOKT D =ₒ zero))
    (hDns : Thm env Γ (NoLargeSortT D =ₒ zero))
    (hDge1 : Thm env Γ (lit 1 ≤ₒ flevelT D γ))
    (hDle2 : Thm env Γ (flevelT D γ ≤ₒ lit 2))
    (hDhyg : Thm env Γ (HygieneT (domT (parSubT θ sh D) st) =ₒ zero)) :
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
      · ointro_c; ointro_c hS; olift_c hlk; olift_c hvars; olift_c hc3; olift_c hfv; olift_c hnsv; olift_c hiS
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

theorem TypeEnvRelFull_ext_small_hyg {Δ g γ θ sh st D : VExpr}
    (hΔ : Tm env Γ Δ) (hg : Tm env Γ g) (hγ : Tm env Γ γ) (hθ : Tm env Γ θ)
    (hsh : Tm env Γ sh) (hst : Tm env Γ st) (hD : Tm env Γ D)
    (henv : Thm env Γ (TypeEnvRelFull Δ g γ θ sh st))
    (hDs : Thm env Γ (sortsOKT D =ₒ zero))
    (hDns : Thm env Γ (NoLargeSortT D =ₒ zero))
    (hDge1 : Thm env Γ (lit 1 ≤ₒ flevelT D γ))
    (hDle2 : Thm env Γ (flevelT D γ ≤ₒ lit 2))
    (hDhyg : Thm env Γ (HygieneT (domT (parSubT θ sh D) st) =ₒ zero)) :
    Thm env Γ (TypeEnvRelFull (S (pair (domT (parSubT θ sh D) st) Δ)) (S (pair D g))
      (S (pair (sub (flevelT D γ) (lit 1)) γ)) (extSubT θ) (S sh) (extSt (parSubT θ sh D) st)) := by
  unfold TypeEnvRelFull at henv ⊢
  have he := Thm.conjE1 (by otype) (by otype) henv
  have ha := Thm.conjE2 (by otype) (by otype) henv
  have hnsv : Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero) := by
    unfold TypeEnvRel at he
    exact Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
      (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
      (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) he))))))))
  refine Thm.conjI (by otype) (by otype)
    (TypeEnvRel_ext_small_hyg hΔ hg hγ hθ hsh hst hD he hDs hDns hDge1 hDle2 hDhyg) ?_
  ointro_c; ointro_c; ointro_c hlk
  olift_c ha; olift_c ha; olift_c ha
  olift_c hDns; olift_c hDns; olift_c hDns
  olift_c hnsv; olift_c hnsv; olift_c hnsv
  refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
  · ointro_c hi0; olift_c hlk; olift_c hDns; olift_c hnsv
    orw_ [hi0, lookT_cons_zero (by otype) (by otype)] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
    orw_ [hi0, nthBvarT_extSubT_zero (by otype) (by otype)]
    refine Thm.conjI (by otype) (by otype)
      (AppCompatAll_of_mod_ne4 (bvarETy Obj.zeroTy) (mod7_bvar_ne4 Obj.zeroTy))
      (Thm.conjI (by otype) (by otype) ?_ ?_)
    · ointro_c _hf2; ointro_c hlg; olift_c hAeq; olift_c hAeq; olift_c hDns; olift_c hDns; olift_c hnsv; olift_c hnsv
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hlg
      orw_ [hAeq, parSubT_ext_lift1_zero (by otype) (by otype) (by otype)] at hlg
      have hD'ns : Thm env Γc (NoLargeSortT (liftT (lit 1) (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift D.lift.lift.lift.lift.lift.lift) zero) =ₒ zero) := by
        orw_ [NoLargeSortT_liftT (litTy 1) (by otype) Obj.zeroTy]
        exact NoLargeSortT_parSubT (by otype) (by otype) (by otype) hDns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
      have hsm := isLargeT_zero_of_NoLargeSortT (by otype)
        (by otype : Tm env Γc (stγ (extSt (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift D.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift))) hD'ns
      orw_ [hsm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)
    · ointro_c hc4; olift_c hAeq; olift_c hDns
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hc4
      orw_ [hAeq] at hc4
      have hc4' := Case4HeadT_of_liftT1 (by otype : Tm env Γc D.lift.lift.lift.lift.lift) hc4
      have hlg := Thm.conjE2 (by otype) (by otype) (Case4HeadT_flevel2_isLarge_pos (by otype : Tm env Γc D.lift.lift.lift.lift.lift) Obj.zeroTy hc4')
      have hsm := isLargeT_zero_of_NoLargeSortT (by otype : Tm env Γc D.lift.lift.lift.lift.lift) Obj.zeroTy hDns
      orw_ [hsm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)
  · ointro_c; ointro_c hiS; olift_c hlk; olift_c ha
    orw_ [hiS, lookT_cons_succ (by otype) (by otype) (by otype)] at hlk
    refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
    · ointro_c hz; olift_c hlk; orw_ [hz, ifzT_zero] at hlk
      exact Thm.exfalso ((zero_ne_succ (by otype)).mp hlk) (by otype)
    · ointro_c; ointro_c hS; olift_c hlk; olift_c ha; olift_c hiS
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
      orw_ [hS, ifzT_succ, sub_one_succ] at hlk
      have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
      have hθc : Tm env Γc θ.lift.lift.lift.lift.lift.lift.lift := by otype
      have hshc : Tm env Γc sh.lift.lift.lift.lift.lift.lift.lift := by otype
      have hnth := nthBvarT_extSubT_succ (by otype : Tm env Γc (.bvar 3)) hθc hshc
      have s := Thm.allE (Thm.allE ha (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 1))
      onorm_c at s
      have sp := s.mp hS
      have sp1 := Thm.conjE1 (by otype) (by otype) sp
      have sp2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) sp)
      have sp3 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) sp)
      have hlst := LiftStRel_ext (by otype : Tm env Γc (parSubT θ.lift.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift.lift D.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γc st.lift.lift.lift.lift.lift.lift.lift)
      have hps := parSubT_ext_lift1_zero hθc hshc (by otype : Tm env Γc (.bvar 1))
      orw_ [hiS, hnth]
      refine Thm.conjI (by otype) (by otype) (AppCompatAll_liftT (litTy 1) (by otype) sp1)
        (Thm.conjI (by otype) (by otype) ?_ ?_)
      · dsimp only [Γc] at hAeq hps hlst sp2 ⊢
        ointro_c hf2; ointro_c hlg
        olift_c hAeq; olift_c hAeq; olift_c hps; olift_c hps; olift_c hlst; olift_c hlst; olift_c sp2; olift_c sp2; olift_c hf2
        orw_ [hAeq, hps, LiftStRel_flevel (litTy 1) (by otype) (by otype) (by otype) hlst] at hf2
        orw_ [hAeq, hps, LiftStRel_isLarge (litTy 1) (by otype) (by otype) (by otype) hlst] at hlg
        exact Case4DomOK_lift (litTy 1) (by otype) (by otype) (by otype) hlst ((sp2.mp hf2).mp hlg)
      · ointro_c hc4; ointro_c; ointro_c; olift_c hAeq; olift_c hAeq; olift_c hAeq; olift_c sp3; olift_c sp3; olift_c sp3; olift_c hc4; olift_c hc4
        orw_ [hAeq] at hc4
        have hlc : Thm env _ (Case4HeadT (.bvar 4) =ₒ zero) :=
          Case4HeadT_of_liftT1 (by otype : Tm env ((fun {Γ} (_ : Thm env Γ _) => Γ) hc4) (.bvar 4)) hc4
        have s3 := Thm.allE (Thm.allE (sp3.mp hlc) (by otype : Tm env _ (add (.bvar 1) (lit 1)))) (by otype : Tm env _ (.bvar 0))
        onorm_c at s3
        orw_ [liftT_add_zero (by otype) (litTy 1) (by otype)]; exact s3

theorem TypeEnvRelFull_ext_small {Δ g γ θ sh st D uD : VExpr}
    (hΔ : Tm env Γ Δ) (hg : Tm env Γ g) (hγ : Tm env Γ γ) (hθ : Tm env Γ θ)
    (hsh : Tm env Γ sh) (hst : Tm env Γ st) (hD : Tm env Γ D) (huD : Tm env Γ uD)
    (henv : Thm env Γ (TypeEnvRelFull Δ g γ θ sh st))
    (hDs : Thm env Γ (sortsOKT D =ₒ zero))
    (hDns : Thm env Γ (NoLargeSortT D =ₒ zero))
    (hDge1 : Thm env Γ (lit 1 ≤ₒ flevelT D γ))
    (hDle2 : Thm env Γ (flevelT D γ ≤ₒ lit 2))
    (hDbd : Thm env Γ (BDeriv natT Δ (domT (parSubT θ sh D) st) (domT (parSubT θ sh D) st) (sortE uD))) :
    Thm env Γ (TypeEnvRelFull (S (pair (domT (parSubT θ sh D) st) Δ)) (S (pair D g))
      (S (pair (sub (flevelT D γ) (lit 1)) γ)) (extSubT θ) (S sh) (extSt (parSubT θ sh D) st)) := by
  have he := Thm.conjE1 (by otype) (by otype) henv
  unfold TypeEnvRel at he
  have hch := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
    (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
    (Thm.conjE2 (by otype) (by otype) he))))))
  have hDhyg := Thm.conjE1 (by otype) (by otype) (bdefeq_hygiene_nat hΔ (by otype) (by otype) (by otype) hDbd hch)
  exact TypeEnvRelFull_ext_small_hyg hΔ hg hγ hθ hsh hst hD henv hDs hDns hDge1 hDle2 hDhyg

/-- Beta-cons with an already-substituted term `a'` (used both for `beta` and for `lamDF` Case 3). -/
theorem TypeEnvRelFull_beta_cons_raw {Δ g γ θ sh st D a' : VExpr}
    (hΔ : Tm env Γ Δ) (hg : Tm env Γ g) (hγ : Tm env Γ γ) (hθ : Tm env Γ θ)
    (hsh : Tm env Γ sh) (hst : Tm env Γ st) (hD : Tm env Γ D) (ha' : Tm env Γ a')
    (henv : Thm env Γ (TypeEnvRelFull Δ g γ θ sh st))
    (hDs : Thm env Γ (sortsOKT D =ₒ zero))
    (hDge1 : Thm env Γ (lit 1 ≤ₒ flevelT D γ))
    (hDle3 : Thm env Γ (flevelT D γ ≤ₒ lit 3))
    (hD3 : Thm env Γ (flevelT D γ =ₒ lit 3 →ₒ isLargeFamT D =ₒ zero))
    (hD4 : Thm env Γ (zero <ₒ isLargeT D γ →ₒ flevelT D γ =ₒ lit 2 →ₒ Case4HeadT D =ₒ zero))
    (hDsn : Thm env Γ (isLargeT D γ =ₒ zero →ₒ NoLargeSortT D =ₒ zero))
    (ha'ns : Thm env Γ (NoLargeSortT a' =ₒ zero))
    (ha'fl : Thm env Γ (flevelT a' (stγ st) =ₒ sub (flevelT D γ) (lit 1)))
    (ha'ok : Thm env Γ (KrCasesOKFull Δ a' a' (parSubT θ sh D) st))
    (ha'c4 : Thm env Γ (Case4HeadT D =ₒ zero →ₒ ∀ₒ m, ∀ₒ γ1, flevelT (liftT m a'.lift.lift zero) γ1 =ₒ lit 1)) :
    Thm env Γ (TypeEnvRelFull Δ (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair a' θ)) sh st) := by
  unfold TypeEnvRelFull at henv ⊢
  have he := Thm.conjE1 (by otype) (by otype) henv
  have ha_env := Thm.conjE2 (by otype) (by otype) henv
  unfold KrCasesOKFull at ha'ok
  have haok := Thm.conjE1 (by otype) (by otype) ha'ok
  have har := Thm.conjE2 (by otype) (by otype) ha'ok
  have haac := Thm.conjE1 (by otype) (by otype) har
  have hadom := Thm.conjE2 (by otype) (by otype) har
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · unfold TypeEnvRel at he ⊢
    have hcs := Thm.conjE1 (by otype) (by otype) he; have r1 := Thm.conjE2 (by otype) (by otype) he
    have hfl := Thm.conjE1 (by otype) (by otype) r1; have r2 := Thm.conjE2 (by otype) (by otype) r1
    have hle3 := Thm.conjE1 (by otype) (by otype) r2; have r3 := Thm.conjE2 (by otype) (by otype) r2
    have hc3 := Thm.conjE1 (by otype) (by otype) r3; have r4 := Thm.conjE2 (by otype) (by otype) r3
    have hc4 := Thm.conjE1 (by otype) (by otype) r4; have r5 := Thm.conjE2 (by otype) (by otype) r4
    have hsn := Thm.conjE1 (by otype) (by otype) r5; have r6 := Thm.conjE2 (by otype) (by otype) r5
    have hch := Thm.conjE1 (by otype) (by otype) r6; have r7 := Thm.conjE2 (by otype) (by otype) r6
    have hfv := Thm.conjE1 (by otype) (by otype) r7; have r8 := Thm.conjE2 (by otype) (by otype) r7
    have hnsv := Thm.conjE1 (by otype) (by otype) r8; have hvars := Thm.conjE2 (by otype) (by otype) r8
    refine Thm.conjI (by otype) (by otype) (CtxSortsOKT_cons hg hD hcs hDs)
      (Thm.conjI (by otype) (by otype) (FLevelOKT_cons hg hγ hD hfl hDge1)
      (Thm.conjI (by otype) (by otype) (CtxFLevelLe3T_cons hg hγ hD hle3 hDle3)
      (Thm.conjI (by otype) (by otype) (CtxFLevel3IsLargeFamT_cons hg hγ hD hc3 hD3)
      (Thm.conjI (by otype) (by otype) (CtxCase4HeadT_cons hg hγ hD hc4 hD4)
      (Thm.conjI (by otype) (by otype) (CtxSmallNoLargeT_cons hg hγ hD hsn hDsn)
      (Thm.conjI (by otype) (by otype) hch
      (Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_))))))))
    · ointro_c; olift_c hfv; olift_c ha'fl
      refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
      · ointro_c hi0; olift_c ha'fl; orw_ [hi0, nthBvarT_zero_cons, nthLvlT_zero_cons]; exact ha'fl
      · ointro_c; ointro_c hiS; olift_c hfv
        have s := Thm.allE hfv (by otype : Tm env _ (.bvar 1)); onorm_c at s
        orw_ [hiS, nthBvarT_succ_cons, nthLvlT_succ_cons, s]
    · ointro_c; olift_c hnsv; olift_c ha'ns
      refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
      · ointro_c hi0; olift_c ha'ns; orw_ [hi0, nthBvarT_zero_cons]; exact ha'ns
      · ointro_c; ointro_c hiS; olift_c hnsv
        have s := Thm.allE hnsv (by otype : Tm env _ (.bvar 1)); onorm_c at s
        orw_ [hiS, nthBvarT_succ_cons, s]
    · ointro_c; ointro_c; ointro_c hlk; olift_c hvars; olift_c hvars; olift_c hvars; olift_c haok; olift_c haok; olift_c haok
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
        · ointro_c; ointro_c hS; olift_c hlk; olift_c hvars; olift_c hiS
          orw_ [hS, ifzT_succ, sub_one_succ] at hlk
          have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
          orw_ [hiS, hAeq, nthBvarT_succ_cons, parSubT_cons_lift1_zero (by otype) (by otype) (by otype) (by otype)]
          have sv := Thm.allE (Thm.allE hvars (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 1))
          onorm_c at sv; exact sv.mp hS
  · ointro_c; ointro_c; ointro_c hlk
    olift_c ha_env; olift_c ha_env; olift_c ha_env
    olift_c haac; olift_c haac; olift_c haac
    olift_c hadom; olift_c hadom; olift_c hadom
    olift_c ha'c4; olift_c ha'c4; olift_c ha'c4
    refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
    · ointro_c hi0; olift_c hlk; olift_c haac; olift_c hadom; olift_c ha'c4
      orw_ [hi0, lookT_cons_zero (by otype) (by otype)] at hlk
      have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
      orw_ [hi0, nthBvarT_zero_cons]
      refine Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) haac)
        (Thm.conjI (by otype) (by otype) ?_ ?_)
      · ointro_c hf2; ointro_c hlg; olift_c hAeq; olift_c hAeq; olift_c hadom; olift_c hadom; olift_c hf2
        orw_ [hAeq, parSubT_cons_lift1_zero (by otype) (by otype) (by otype) (by otype)] at hf2
        orw_ [hAeq, parSubT_cons_lift1_zero (by otype) (by otype) (by otype) (by otype)] at hlg
        exact Thm.conjE1 (by otype) (by otype) ((hadom.mp hf2).mp hlg)
      · ointro_c hc4; olift_c hAeq; olift_c ha'c4
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hc4
        orw_ [hAeq] at hc4
        have hc4' := Case4HeadT_of_liftT1 (by otype : Tm env Γc D.lift.lift.lift.lift.lift) hc4
        exact ha'c4.mp hc4'
    · ointro_c; ointro_c hiS; olift_c hlk; olift_c ha_env
      orw_ [hiS, lookT_cons_succ (by otype) (by otype) (by otype)] at hlk
      refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
      · ointro_c hz; olift_c hlk; orw_ [hz, ifzT_zero] at hlk
        exact Thm.exfalso ((zero_ne_succ (by otype)).mp hlk) (by otype)
      · ointro_c; ointro_c hS; olift_c hlk; olift_c ha_env; olift_c hiS
        orw_ [hS, ifzT_succ, sub_one_succ] at hlk
        have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
        orw_ [hiS, nthBvarT_succ_cons]
        have sv := Thm.allE (Thm.allE ha_env (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 1))
        onorm_c at sv
        have sp := sv.mp hS
        have sp1 := Thm.conjE1 (by otype) (by otype) sp
        have sp2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) sp)
        have sp3 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) sp)
        refine Thm.conjI (by otype) (by otype) sp1 (Thm.conjI (by otype) (by otype) ?_ ?_)
        · ointro_c hf2; ointro_c hlg; olift_c hAeq; olift_c hAeq; olift_c sp2; olift_c sp2; olift_c hf2
          orw_ [hAeq, parSubT_cons_lift1_zero (by otype) (by otype) (by otype) (by otype)] at hf2
          orw_ [hAeq, parSubT_cons_lift1_zero (by otype) (by otype) (by otype) (by otype)] at hlg
          exact (sp2.mp hf2).mp hlg
        · ointro_c hc4; olift_c hAeq; olift_c sp3
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hc4
          orw_ [hAeq] at hc4
          have hc4' := Case4HeadT_of_liftT1 (by otype : Tm env Γc (.bvar 2)) hc4
          exact sp3.mp hc4'

theorem TypeEnvRelFull_lift {m Δ Δ' g γ θ sh st st' : VExpr}
    (hm : Tm env Γ m) (hΔ : Tm env Γ Δ) (hΔ' : Tm env Γ Δ') (hg : Tm env Γ g)
    (hγ : Tm env Γ γ) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hctx : Thm env Γ (CtxExtRel m Δ Δ')) (hch' : Thm env Γ (CtxHygieneT Δ'))
    (hlst : Thm env Γ (LiftStRel m st st'))
    (henv : Thm env Γ (TypeEnvRelFull Δ g γ θ sh st)) :
    Thm env Γ (TypeEnvRelFull Δ' g γ (liftListT m zero θ) (add m sh) st') := by
  unfold TypeEnvRelFull at henv ⊢
  have he := Thm.conjE1 (by otype) (by otype) henv
  have ha_env := Thm.conjE2 (by otype) (by otype) henv
  unfold TypeEnvRel at he ⊢
  have hcs := Thm.conjE1 (by otype) (by otype) he; have r1 := Thm.conjE2 (by otype) (by otype) he
  have hfl := Thm.conjE1 (by otype) (by otype) r1; have r2 := Thm.conjE2 (by otype) (by otype) r1
  have hle3 := Thm.conjE1 (by otype) (by otype) r2; have r3 := Thm.conjE2 (by otype) (by otype) r2
  have hc3 := Thm.conjE1 (by otype) (by otype) r3; have r4 := Thm.conjE2 (by otype) (by otype) r3
  have hc4 := Thm.conjE1 (by otype) (by otype) r4; have r5 := Thm.conjE2 (by otype) (by otype) r4
  have hsn := Thm.conjE1 (by otype) (by otype) r5; have r6 := Thm.conjE2 (by otype) (by otype) r5
  have _hch := Thm.conjE1 (by otype) (by otype) r6; have r7 := Thm.conjE2 (by otype) (by otype) r6
  have hfv := Thm.conjE1 (by otype) (by otype) r7; have r8 := Thm.conjE2 (by otype) (by otype) r7
  have hnsv := Thm.conjE1 (by otype) (by otype) r8; have hvars := Thm.conjE2 (by otype) (by otype) r8
  refine Thm.conjI (by otype) (by otype)
    (Thm.conjI (by otype) (by otype) hcs
    (Thm.conjI (by otype) (by otype) hfl
    (Thm.conjI (by otype) (by otype) hle3
    (Thm.conjI (by otype) (by otype) hc3
    (Thm.conjI (by otype) (by otype) hc4
    (Thm.conjI (by otype) (by otype) hsn
    (Thm.conjI (by otype) (by otype) hch'
    (Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_))))))))) ?_
  · ointro_c; olift_c hfv; olift_c hlst
    have s := Thm.allE hfv (by otype : Tm env _ (.bvar 0)); onorm_c at s
    orw_ [nthBvarT_liftListT_zero (by otype) (by otype) (by otype) (by otype),
      LiftStRel_flevel (by otype) (by otype) (by otype) (by otype) hlst, s]
  · ointro_c; olift_c hnsv
    have s := Thm.allE hnsv (by otype : Tm env _ (.bvar 0)); onorm_c at s
    orw_ [nthBvarT_liftListT_zero (by otype) (by otype) (by otype) (by otype),
      NoLargeSortT_liftT (by otype) (by otype) Obj.zeroTy, s]
  · ointro_c; ointro_c; ointro_c hlk
    olift_c hvars; olift_c hvars; olift_c hvars; olift_c hc3; olift_c hc3; olift_c hc3
    olift_c hfv; olift_c hfv; olift_c hfv; olift_c hnsv; olift_c hnsv; olift_c hnsv
    olift_c hctx; olift_c hctx; olift_c hctx; olift_c hlst; olift_c hlst; olift_c hlst
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hlk
    have hm3 : Tm env Γc m.lift.lift.lift := by otype
    have hθ3 : Tm env Γc θ.lift.lift.lift := by otype
    have hsh3 : Tm env Γc sh.lift.lift.lift := by otype
    have hi3 : Tm env Γc (.bvar 2) := by otype
    have hA3 : Tm env Γc (.bvar 1) := by otype
    have sv := Thm.allE (Thm.allE hvars hi3) hA3; onorm_c at sv
    have h3lf : Thm env Γc (flevelT (parSubT θ.lift.lift.lift sh.lift.lift.lift (.bvar 1)) (stγ st.lift.lift.lift) =ₒ lit 3 →ₒ
        isLargeFamT (parSubT θ.lift.lift.lift sh.lift.lift.lift (.bvar 1)) =ₒ zero) := by
      dsimp only [Γc] at hc3 hfv hnsv hlk ⊢
      ointro_c hf3; olift_c hc3; olift_c hfv; olift_c hnsv; olift_c hlk
      let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
      have hflA := flevelT_parSubT (by otype : Tm env Γc1 θ.lift.lift.lift.lift)
        (by otype : Tm env Γc1 sh.lift.lift.lift.lift) (by otype : Tm env Γc1 (.bvar 2))
        (by otype : Tm env Γc1 γ.lift.lift.lift.lift) (by otype : Tm env Γc1 (stγ st.lift.lift.lift.lift))
        (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))
      orw_ [hflA] at hf3
      have s3 := Thm.allE (Thm.allE hc3 (by otype : Tm env Γc1 (.bvar 3))) (by otype : Tm env Γc1 (.bvar 2))
      onorm_c at s3
      exact isLargeFamT_parSubT (by otype : Tm env Γc1 θ.lift.lift.lift.lift)
        (by otype : Tm env Γc1 sh.lift.lift.lift.lift) (by otype : Tm env Γc1 (.bvar 2)) ((s3.mp hlk).mp hf3)
        (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
    orw_ [nthBvarT_liftListT_zero hi3 hm3 hθ3 hsh3, parSubT_liftListT hm3 hθ3 hsh3 hA3]
    exact KrCasesOK_lift hm3 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      hctx hlst h3lf (sv.mp hlk)
  · ointro_c; ointro_c; ointro_c hlk
    olift_c ha_env; olift_c ha_env; olift_c ha_env; olift_c hlst; olift_c hlst; olift_c hlst
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hlk
    have hm3 : Tm env Γc m.lift.lift.lift := by otype
    have hθ3 : Tm env Γc θ.lift.lift.lift := by otype
    have hsh3 : Tm env Γc sh.lift.lift.lift := by otype
    have hi3 : Tm env Γc (.bvar 2) := by otype
    have hA3 : Tm env Γc (.bvar 1) := by otype
    have s := Thm.allE (Thm.allE ha_env hi3) hA3; onorm_c at s
    have sp := s.mp hlk
    have sp1 := Thm.conjE1 (by otype) (by otype) sp
    have sp2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) sp)
    have sp3 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) sp)
    orw_ [nthBvarT_liftListT_zero hi3 hm3 hθ3 hsh3]
    refine Thm.conjI (by otype) (by otype) (AppCompatAll_liftT hm3 (by otype) sp1)
      (Thm.conjI (by otype) (by otype) ?_ ?_)
    · ointro_c hf2; ointro_c hlg; olift_c hlst; olift_c hlst; olift_c sp2; olift_c sp2; olift_c hf2
      orw_ [parSubT_liftListT (by otype) (by otype) (by otype) (by otype),
        LiftStRel_flevel (by otype) (by otype) (by otype) (by otype) hlst] at hf2
      orw_ [parSubT_liftListT (by otype) (by otype) (by otype) (by otype),
        LiftStRel_isLarge (by otype) (by otype) (by otype) (by otype) hlst] at hlg
      exact Case4DomOK_lift (by otype) (by otype) (by otype) (by otype) hlst ((sp2.mp hf2).mp hlg)
    · ointro_c hc4; ointro_c; ointro_c; olift_c sp3; olift_c sp3; olift_c sp3; olift_c hc4; olift_c hc4
      have s3 := Thm.allE (Thm.allE (sp3.mp hc4) (by otype : Tm env _ (add (.bvar 1) m.lift.lift.lift.lift.lift.lift)))
        (by otype : Tm env _ (.bvar 0))
      onorm_c at s3
      orw_ [liftT_add_zero (by otype) (by otype) (by otype)]; exact s3

end FullLaws

/-! ### Part 3: Target Combinators for `eta`, `extra`, and `appDF` Subcase B -/

section TargetCombinators
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 2400000

/-- Uniform target eta over `domT D st`:
    - if `flevelT D (stγ st) = 1`, `domT D st = trueST` and `krT (bvarE 0) (extSt D st) = trueIT`,
      handled via `BDeriv.proofIrrel` on `trueST`;
    - if `2 ≤ flevelT D (stγ st)`, `krT (bvarE 0) (extSt D st) = bvarE 0`, handled via `BDeriv.eta`. -/
theorem BDeriv_eta_dom {Δ D st f B : VExpr}
    (hΔ : Tm env Γ Δ) (hD : Tm env Γ D) (hst : Tm env Γ st) (hf : Tm env Γ f) (hB : Tm env Γ B)
    (hdf : Thm env Γ (BDeriv natT Δ f f (piE (domT D st) B))) :
    Thm env Γ (BDeriv natT Δ
      (lamE (domT D st) (appE (liftT (lit 1) f zero) (krT (bvarE zero) (extSt D st))))
      f (piE (domT D st) B)) := by
  have hkb0 : Thm env Γ (krT (bvarE zero) (extSt D st) =ₒ
      ifzT (sub (flevelT D (stγ st)) (lit 1)) trueIT (bvarE zero)) := by
    unfold extSt
    orw_ [krT_bvar Obj.zeroTy (by otype), stγ_pack, stK_pack, stSh_pack, nthLvlT_zero_cons, nthBvarT_zero_cons]
  orw_ [hkb0]
  refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT D (stγ st)) (lit 1))) (by otype) ?_ ?_
  · ointro_c hz; olift_c hdf
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
    have hdom1 : Thm env Γc (domT D.lift st.lift =ₒ trueST) := by unfold domT; orw_ [hz, ifzT_zero]
    orw_ [hz, ifzT_zero, hdom1]
    orw_ [hdom1] at hdf
    have hΔ1 : Tm env Γc (S (pair trueST Δ.lift)) := by otype
    have hfw := bweak1_cons trueST (by otype) trueSTTy (by otype) (by otype) (by otype) hdf
    have hpi_w : Thm env Γc (liftT (lit 1) (piE trueST B.lift) zero =ₒ piE trueST (liftT (lit 1) B.lift (lit 1))) := by
      unfold piE tagT; rw [show lit 1 = S zero from rfl]
      orw_ [liftT_forallE (STy Obj.zeroTy) trueSTTy (by otype) Obj.zeroTy, liftT_trueST (STy Obj.zeroTy) Obj.zeroTy]
    have hfw' := bcongr_ty hpi_w hfw
    have hb0 : Thm env Γc (BDeriv natT (S (pair trueST Δ.lift)) (bvarE zero) (bvarE zero) trueST) := by
      have h := bbvar (T := natT) (lookT_cons_zero trueSTTy (by otype : Tm env Γc Δ.lift))
      exact bcongr_ty (liftT_trueST (litTy 1) Obj.zeroTy) h
    have hpi := BDeriv.proofIrrel hΔ1 trueSTTy (bvarETy Obj.zeroTy) trueITTy
      (BDeriv_trueS_ty hΔ1) hb0 (BDeriv_trueI_ty hΔ1)
    have happ := BDeriv.appDF hΔ1 trueSTTy (by otype) (by otype) (by otype) (bvarETy Obj.zeroTy) trueITTy hfw' hpi
    have hB_eq : Thm env Γc (instT (liftT (lit 1) B.lift (lit 1)) (bvarE zero) zero =ₒ B.lift) :=
      instT_liftT1_bvar0 (by otype : Tm env Γc B.lift)
    have happ' := BDeriv.symm hΔ1 (by otype) (by otype) (by otype) (bcongr_ty hB_eq happ)
    have hΔc : Tm env Γc Δ.lift := by otype
    have hfc : Tm env Γc f.lift := by otype
    have hBc : Tm env Γc B.lift := by otype
    have hts : Thm env Γc (BDeriv natT Δ.lift trueST trueST (tagT 7 1 zero)) := by
      have h := BDeriv_trueS_ty hΔc
      have h1 : Thm env Γc (lit 1 =ₒ tagT 7 1 zero) := by unfold tagT; orw_ [mul_zero, zero_add]
      exact bcongr_ty h1 h
    have hlam := BDeriv.lamDF hΔc Obj.zeroTy trueSTTy trueSTTy
      (by otype : Tm env Γc (appE (liftT (lit 1) f.lift zero) trueIT))
      (by otype : Tm env Γc (appE (liftT (lit 1) f.lift zero) (bvarE zero)))
      hBc hts happ'
    have heta := BDeriv.eta hΔc hfc trueSTTy hBc hdf
    have heta' : Thm env Γc (BDeriv natT Δ.lift
        (lamE trueST (appE (liftT (lit 1) f.lift zero) (bvarE zero))) f.lift (piE trueST B.lift)) := by
      unfold tagT at heta; unfold lamE appE piE bvarE tagT
      rw [lit_zero]
      orw_ [mul_zero, add_zero]; exact heta
    exact BDeriv.trans hΔc (by otype) (by otype) hfc (by otype) hlam heta'
  · ointro_c; ointro_c hS; olift_c hdf
    orw_ [hS, ifzT_succ]
    have heta := BDeriv.eta (by otype) (by otype) (by otype) (by otype) hdf
    unfold lamE appE piE bvarE tagT; unfold tagT at heta
    rw [lit_zero]
    orw_ [mul_zero, add_zero]; exact heta

/-! #### Instantiation & congruence combinators for `Case4BaseT` bodies and `iota` rules -/

def krSuccTy0T (K : VExpr) : VExpr :=
  piE natCode
    (piE (appE (liftT (lit 1) K zero) (bvarE zero))
         (appE (liftT (lit 2) K zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))

@[obj_simp] theorem krSuccTy0T_liftN {K : VExpr} {m k : Nat} :
    (krSuccTy0T K).liftN m k = krSuccTy0T (K.liftN m k) := by
  simp only [krSuccTy0T, obj_simp]

@[obj_simp] theorem krSuccTy0T_inst {K x : VExpr} {k : Nat} :
    (krSuccTy0T K).inst x k = krSuccTy0T (K.inst x k) := by
  simp only [krSuccTy0T, obj_simp]

theorem krSuccTy0TTy {K : VExpr} (hK : Tm env Γ K) : Tm env Γ (krSuccTy0T K) := by
  unfold krSuccTy0T; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine krSuccTy0TTy ?_) <;> otype))

theorem instT_liftT_succ_at (m : Nat) {x y : VExpr} (hx : Tm env Γ x) (hy : Tm env Γ y) :
    Thm env Γ (instT (liftT (lit (m + 1)) x zero) y (lit m) =ₒ liftT (lit m) x zero) := by
  have h1 : Thm env Γ (liftT (lit 1) (liftT (lit m) x zero) (lit m) =ₒ liftT (lit (m + 1)) x zero) := by
    have h := liftT_liftT_absorb (litTy m) hx Obj.zeroTy (litTy m) (zero_le (litTy m))
      (by orw_ [zero_add (litTy m)]; exact le_refl (litTy m))
    simpa only [lit_eq_succ] using h
  orw_ [← h1, instT_liftT_self (by otype) hy (litTy m)]

private theorem instT_krZeroTyT_eq {K a k : VExpr} (hK : Tm env Γ K) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (krZeroTyT K) a k =ₒ krZeroTyT (instT K a k)) := by
  unfold krZeroTyT appE tagT
  orw_ [instT_app hK (numTTy _) ha hk,
    instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) ha hk (zero_le hk)]

private theorem instT_krSuccTyT_eq {K a : VExpr} (hK : Tm env Γ K) (ha : Tm env Γ a) :
    Thm env Γ (instT (krSuccTyT K) a zero =ₒ krSuccTy0T K) := by
  unfold krSuccTyT krSuccTy0T natCode piE appE tagT
  orw_ [instT_forallE (numTTy _) (by otype) ha Obj.zeroTy,
    instT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) ha Obj.zeroTy (le_refl Obj.zeroTy)]
  rw [show S zero = lit 1 from rfl]
  orw_ [instT_forallE (by otype) (by otype) ha (litTy 1),
    instT_app (by otype) (by otype) ha (litTy 1),
    instT_liftT_succ_at 1 hK ha,
    instT_bvarE_lt Obj.zeroTy ha (litTy 1) (lit_lt (by decide : 0 < 1))]
  rw [show S (lit 1) = lit 2 from rfl]
  orw_ [instT_app (by otype) (by otype) ha (litTy 2),
    instT_liftT_succ_at 2 hK ha,
    instT_app (numTTy _) (by otype) ha (litTy 2),
    instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) ha (litTy 2) (zero_le (litTy 2)),
    instT_bvarE_lt (litTy 1) ha (litTy 2) (lit_lt (by decide : 1 < 2))]

theorem instT_recTy_body {v K : VExpr} (hv : Tm env Γ v) (hK : Tm env Γ K) :
    Thm env Γ (instT (snd (div 7 (recTyT v))) K zero =ₒ
      piE (krZeroTyT K) (piE (krSuccTyT K) (piE natCode (appE (liftT (lit 3) K zero) (bvarE zero))))) := by
  unfold recTyT
  orw_ [snd_div7_tag5 (by otype) (by otype)]
  have hpi1 : Thm env Γ (instT (piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy))
      (piE natCode (numT (encExpr (.app (.bvar 3) (.bvar 0))))))) K zero =ₒ
      piE (instT (numT (encExpr zeroTy)) K zero)
        (instT (piE (numT (encExpr succTy)) (piE natCode (numT (encExpr (.app (.bvar 3) (.bvar 0)))))) K (lit 1))) := by
    unfold piE tagT; rw [show lit 1 = S zero from rfl]; exact instT_forallE (numTTy _) (by otype) hK Obj.zeroTy
  have hpi2 : Thm env Γ (instT (piE (numT (encExpr succTy)) (piE natCode (numT (encExpr (.app (.bvar 3) (.bvar 0)))))) K (lit 1) =ₒ
      piE (instT (numT (encExpr succTy)) K (lit 1))
        (instT (piE natCode (numT (encExpr (.app (.bvar 3) (.bvar 0))))) K (lit 2))) := by
    unfold piE tagT; rw [show lit 2 = S (lit 1) from rfl]; exact instT_forallE (numTTy _) (by otype) hK (litTy 1)
  have hpi3 : Thm env Γ (instT (piE natCode (numT (encExpr (.app (.bvar 3) (.bvar 0))))) K (lit 2) =ₒ
      piE (instT natCode K (lit 2)) (instT (numT (encExpr (.app (.bvar 3) (.bvar 0)))) K (lit 3))) := by
    unfold piE tagT; rw [show lit 3 = S (lit 2) from rfl]; exact instT_forallE (numTTy _) (numTTy _) hK (litTy 2)
  have hz : Thm env Γ (instT (numT (encExpr zeroTy)) K zero =ₒ krZeroTyT K) := by
    unfold zeroTy krZeroTyT appE tagT
    orw_ [numT_enc_app (.bvar 0) Incomplete.zero, numT_bvar_eq 0, instT_app (bvarETy Obj.zeroTy) (numTTy _) hK Obj.zeroTy,
      instT_bvarE_eq hK Obj.zeroTy, liftT_zero_n hK Obj.zeroTy,
      instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) hK Obj.zeroTy (le_refl Obj.zeroTy)]
  have hs : Thm env Γ (instT (numT (encExpr succTy)) K (lit 1) =ₒ krSuccTyT K) := by
    unfold succTy krSuccTyT piE appE tagT
    orw_ [numT_enc_forallE nat _, numT_enc_forallE (.app (.bvar 2) (.bvar 0)) _,
      numT_enc_app (.bvar 2) (.bvar 0), numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1)),
      numT_enc_app Incomplete.succ (.bvar 1),
      numT_bvar_eq 3, numT_bvar_eq 2, numT_bvar_eq 1, numT_bvar_eq 0,
      instT_forallE (numTTy _) (by otype) hK (litTy 1),
      instT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) hK (litTy 1) (zero_le (litTy 1))]
    rw [show S (lit 1) = lit 2 from rfl]
    orw_ [instT_forallE (by otype) (by otype) hK (litTy 2),
      instT_app (bvarETy (litTy 2)) (bvarETy Obj.zeroTy) hK (litTy 2),
      instT_bvarE_eq hK (litTy 2),
      instT_bvarE_lt Obj.zeroTy hK (litTy 2) (lit_lt (by decide : 0 < 2))]
    rw [show S (lit 2) = lit 3 from rfl]
    orw_ [instT_app (bvarETy (litTy 3)) (by otype) hK (litTy 3),
      instT_bvarE_eq hK (litTy 3),
      instT_app (numTTy _) (bvarETy (litTy 1)) hK (litTy 3),
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hK (litTy 3) (zero_le (litTy 3)),
      instT_bvarE_lt (litTy 1) hK (litTy 3) (lit_lt (by decide : 1 < 3))]
  have hn : Thm env Γ (instT natCode K (lit 2) =ₒ natCode) :=
    instT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) hK (litTy 2) (zero_le (litTy 2))
  have hb : Thm env Γ (instT (numT (encExpr (.app (.bvar 3) (.bvar 0)))) K (lit 3) =ₒ
      appE (liftT (lit 3) K zero) (bvarE zero)) := by
    unfold appE tagT
    orw_ [numT_enc_app (.bvar 3) (.bvar 0), numT_bvar_eq 3, numT_bvar_eq 0,
      instT_app (bvarETy (litTy 3)) (bvarETy Obj.zeroTy) hK (litTy 3),
      instT_bvarE_eq hK (litTy 3),
      instT_bvarE_lt Obj.zeroTy hK (litTy 3) (lit_lt (by decide : 0 < 3))]
  unfold natCode at hpi1 hpi2 hpi3 hn ⊢; unfold piE tagT at hpi1 hpi2 hpi3; unfold piE at ⊢
  orw_ [hpi1, hpi2, hpi3, hz, hs, hn, hb]

theorem instT_iotaZeroTy_body {v K : VExpr} (hv : Tm env Γ v) (hK : Tm env Γ K) :
    Thm env Γ (instT (snd (div 7 (iotaZeroTyT v))) K zero =ₒ
      piE (krZeroTyT K) (piE (krSuccTyT K) (appE (liftT (lit 2) K zero) (numT (encExpr Incomplete.zero))))) := by
  unfold iotaZeroTyT
  orw_ [snd_div7_tag5 (by otype) (by otype)]
  have hpi1 : Thm env Γ (instT (piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy))
      (numT (encExpr (.app (.bvar 2) Incomplete.zero))))) K zero =ₒ
      piE (instT (numT (encExpr zeroTy)) K zero)
        (instT (piE (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero)))) K (lit 1))) := by
    unfold piE tagT; rw [show lit 1 = S zero from rfl]; exact instT_forallE (numTTy _) (by otype) hK Obj.zeroTy
  have hpi2 : Thm env Γ (instT (piE (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero)))) K (lit 1) =ₒ
      piE (instT (numT (encExpr succTy)) K (lit 1))
        (instT (numT (encExpr (.app (.bvar 2) Incomplete.zero))) K (lit 2))) := by
    unfold piE tagT; rw [show lit 2 = S (lit 1) from rfl]; exact instT_forallE (numTTy _) (numTTy _) hK (litTy 1)
  have hz : Thm env Γ (instT (numT (encExpr zeroTy)) K zero =ₒ krZeroTyT K) := by
    unfold zeroTy krZeroTyT appE tagT
    orw_ [numT_enc_app (.bvar 0) Incomplete.zero, numT_bvar_eq 0, instT_app (bvarETy Obj.zeroTy) (numTTy _) hK Obj.zeroTy,
      instT_bvarE_eq hK Obj.zeroTy, liftT_zero_n hK Obj.zeroTy,
      instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) hK Obj.zeroTy (le_refl Obj.zeroTy)]
  have hs : Thm env Γ (instT (numT (encExpr succTy)) K (lit 1) =ₒ krSuccTyT K) := by
    unfold succTy krSuccTyT piE appE tagT
    orw_ [numT_enc_forallE nat _, numT_enc_forallE (.app (.bvar 2) (.bvar 0)) _,
      numT_enc_app (.bvar 2) (.bvar 0), numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1)),
      numT_enc_app Incomplete.succ (.bvar 1),
      numT_bvar_eq 3, numT_bvar_eq 2, numT_bvar_eq 1, numT_bvar_eq 0,
      instT_forallE (numTTy _) (by otype) hK (litTy 1),
      instT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) hK (litTy 1) (zero_le (litTy 1))]
    rw [show S (lit 1) = lit 2 from rfl]
    orw_ [instT_forallE (by otype) (by otype) hK (litTy 2),
      instT_app (bvarETy (litTy 2)) (bvarETy Obj.zeroTy) hK (litTy 2),
      instT_bvarE_eq hK (litTy 2),
      instT_bvarE_lt Obj.zeroTy hK (litTy 2) (lit_lt (by decide : 0 < 2))]
    rw [show S (lit 2) = lit 3 from rfl]
    orw_ [instT_app (bvarETy (litTy 3)) (by otype) hK (litTy 3),
      instT_bvarE_eq hK (litTy 3),
      instT_app (numTTy _) (bvarETy (litTy 1)) hK (litTy 3),
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hK (litTy 3) (zero_le (litTy 3)),
      instT_bvarE_lt (litTy 1) hK (litTy 3) (lit_lt (by decide : 1 < 3))]
  have hb : Thm env Γ (instT (numT (encExpr (.app (.bvar 2) Incomplete.zero))) K (lit 2) =ₒ
      appE (liftT (lit 2) K zero) (numT (encExpr Incomplete.zero))) := by
    unfold appE tagT
    orw_ [numT_enc_app (.bvar 2) Incomplete.zero, numT_bvar_eq 2,
      instT_app (bvarETy (litTy 2)) (numTTy _) hK (litTy 2),
      instT_bvarE_eq hK (litTy 2),
      instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) hK (litTy 2) (zero_le (litTy 2))]
  unfold piE at hpi1 hpi2 ⊢
  orw_ [hpi1, hpi2, hz, hs, hb]

theorem instT_iotaSuccTy_body {v K : VExpr} (hv : Tm env Γ v) (hK : Tm env Γ K) :
    Thm env Γ (instT (snd (div 7 (iotaSuccTyT v))) K zero =ₒ
      piE (krZeroTyT K) (piE (krSuccTyT K) (piE natCode
        (appE (liftT (lit 3) K zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) := by
  unfold iotaSuccTyT
  orw_ [snd_div7_tag5 (by otype) (by otype)]
  have hpi1 : Thm env Γ (instT (piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy))
      (piE natCode (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0)))))))) K zero =ₒ
      piE (instT (numT (encExpr zeroTy)) K zero)
        (instT (piE (numT (encExpr succTy)) (piE natCode (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))) K (lit 1))) := by
    unfold piE tagT; rw [show lit 1 = S zero from rfl]; exact instT_forallE (numTTy _) (by otype) hK Obj.zeroTy
  have hpi2 : Thm env Γ (instT (piE (numT (encExpr succTy)) (piE natCode (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))) K (lit 1) =ₒ
      piE (instT (numT (encExpr succTy)) K (lit 1))
        (instT (piE natCode (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0)))))) K (lit 2))) := by
    unfold piE tagT; rw [show lit 2 = S (lit 1) from rfl]; exact instT_forallE (numTTy _) (by otype) hK (litTy 1)
  have hpi3 : Thm env Γ (instT (piE natCode (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0)))))) K (lit 2) =ₒ
      piE (instT natCode K (lit 2)) (instT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) K (lit 3))) := by
    unfold piE tagT; rw [show lit 3 = S (lit 2) from rfl]; exact instT_forallE (numTTy _) (numTTy _) hK (litTy 2)
  have hz : Thm env Γ (instT (numT (encExpr zeroTy)) K zero =ₒ krZeroTyT K) := by
    unfold zeroTy krZeroTyT appE tagT
    orw_ [numT_enc_app (.bvar 0) Incomplete.zero, numT_bvar_eq 0, instT_app (bvarETy Obj.zeroTy) (numTTy _) hK Obj.zeroTy,
      instT_bvarE_eq hK Obj.zeroTy, liftT_zero_n hK Obj.zeroTy,
      instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) hK Obj.zeroTy (le_refl Obj.zeroTy)]
  have hs : Thm env Γ (instT (numT (encExpr succTy)) K (lit 1) =ₒ krSuccTyT K) := by
    unfold succTy krSuccTyT piE appE tagT
    orw_ [numT_enc_forallE nat _, numT_enc_forallE (.app (.bvar 2) (.bvar 0)) _,
      numT_enc_app (.bvar 2) (.bvar 0), numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1)),
      numT_enc_app Incomplete.succ (.bvar 1),
      numT_bvar_eq 3, numT_bvar_eq 2, numT_bvar_eq 1, numT_bvar_eq 0,
      instT_forallE (numTTy _) (by otype) hK (litTy 1),
      instT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) hK (litTy 1) (zero_le (litTy 1))]
    rw [show S (lit 1) = lit 2 from rfl]
    orw_ [instT_forallE (by otype) (by otype) hK (litTy 2),
      instT_app (bvarETy (litTy 2)) (bvarETy Obj.zeroTy) hK (litTy 2),
      instT_bvarE_eq hK (litTy 2),
      instT_bvarE_lt Obj.zeroTy hK (litTy 2) (lit_lt (by decide : 0 < 2))]
    rw [show S (lit 2) = lit 3 from rfl]
    orw_ [instT_app (bvarETy (litTy 3)) (by otype) hK (litTy 3),
      instT_bvarE_eq hK (litTy 3),
      instT_app (numTTy _) (bvarETy (litTy 1)) hK (litTy 3),
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hK (litTy 3) (zero_le (litTy 3)),
      instT_bvarE_lt (litTy 1) hK (litTy 3) (lit_lt (by decide : 1 < 3))]
  have hn : Thm env Γ (instT natCode K (lit 2) =ₒ natCode) :=
    instT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) hK (litTy 2) (zero_le (litTy 2))
  have hb : Thm env Γ (instT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) K (lit 3) =ₒ
      appE (liftT (lit 3) K zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) := by
    unfold appE tagT
    orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0)), numT_enc_app Incomplete.succ (.bvar 0),
      numT_bvar_eq 3, numT_bvar_eq 0,
      instT_app (bvarETy (litTy 3)) (by otype) hK (litTy 3),
      instT_bvarE_eq hK (litTy 3),
      instT_app (numTTy _) (bvarETy Obj.zeroTy) hK (litTy 3),
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hK (litTy 3) (zero_le (litTy 3)),
      instT_bvarE_lt Obj.zeroTy hK (litTy 3) (lit_lt (by decide : 0 < 3))]
  unfold natCode at hpi1 hpi2 hpi3 hn ⊢; unfold piE tagT at hpi1 hpi2 hpi3; unfold piE at ⊢
  orw_ [hpi1, hpi2, hpi3, hz, hs, hn, hb]

theorem BDeriv_motive_app {Δ K1 K2 n1 n2 v : VExpr}
    (hΔ : Tm env Γ Δ) (hK1 : Tm env Γ K1) (hK2 : Tm env Γ K2) (hn1 : Tm env Γ n1) (hn2 : Tm env Γ n2) (hv : Tm env Γ v)
    (hK : Thm env Γ (BDeriv natT Δ K1 K2 (motiveTyT v)))
    (hn : Thm env Γ (BDeriv natT Δ n1 n2 natCode)) :
    Thm env Γ (BDeriv natT Δ (appE K1 n1) (appE K2 n2) (sortE v)) := by
  have h1 := BDeriv.appDF hΔ (numTTy _) (sortETy hv) hK1 hK2 hn1 hn2 hK hn
  have hs : Thm env Γ (instT (sortE v) n1 zero =ₒ sortE v) := by
    unfold sortE tagT; exact instT_sort hv hn1 Obj.zeroTy
  exact bcongr_ty hs h1

theorem BDeriv_motive_weak {Δ X K1 K2 v : VExpr}
    (hΔ : Tm env Γ Δ) (hX : Tm env Γ X) (hK1 : Tm env Γ K1) (hK2 : Tm env Γ K2) (hv : Tm env Γ v)
    (hK : Thm env Γ (BDeriv natT Δ K1 K2 (motiveTyT v))) :
    Thm env Γ (BDeriv natT (S (pair X Δ)) (liftT (lit 1) K1 zero) (liftT (lit 1) K2 zero) (motiveTyT v)) := by
  have hw := bweak1_cons X hΔ hX hK1 hK2 (by otype) hK
  have hm : Thm env Γ (liftT (lit 1) (motiveTyT v) zero =ₒ motiveTyT v) := by
    unfold motiveTyT tagT
    orw_ [liftT_forallE (litTy 1) (numTTy _) (by otype) Obj.zeroTy,
      liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy),
      liftT_sort (litTy 1) hv (STy Obj.zeroTy)]
  exact bcongr_ty hm hw

private theorem BDeriv_motive_weak2 {Δ X1 X2 K1 K2 v : VExpr}
    (hΔ : Tm env Γ Δ) (hX1 : Tm env Γ X1) (hX2 : Tm env Γ X2) (hK1 : Tm env Γ K1) (hK2 : Tm env Γ K2) (hv : Tm env Γ v)
    (hK : Thm env Γ (BDeriv natT Δ K1 K2 (motiveTyT v))) :
    Thm env Γ (BDeriv natT (S (pair X2 (S (pair X1 Δ)))) (liftT (lit 2) K1 zero) (liftT (lit 2) K2 zero) (motiveTyT v)) := by
  have h1 := BDeriv_motive_weak hΔ hX1 hK1 hK2 hv hK
  have h2 := BDeriv_motive_weak (by otype) hX2 (by otype) (by otype) hv h1
  have hl1 : Thm env Γ (liftT (lit 1) (liftT (lit 1) K1 zero) zero =ₒ liftT (lit 2) K1 zero) := by
    have h := liftT_liftT_absorb (litTy 1) hK1 Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
    simpa only [show S (lit 1) = lit 2 from rfl] using h
  have hl2 : Thm env Γ (liftT (lit 1) (liftT (lit 1) K2 zero) zero =ₒ liftT (lit 2) K2 zero) := by
    have h := liftT_liftT_absorb (litTy 1) hK2 Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
    simpa only [show S (lit 1) = lit 2 from rfl] using h
  exact bcongr_lr hl1 hl2 h2

private theorem BDeriv_motive_weak3 {Δ X1 X2 X3 K1 K2 v : VExpr}
    (hΔ : Tm env Γ Δ) (hX1 : Tm env Γ X1) (hX2 : Tm env Γ X2) (hX3 : Tm env Γ X3) (hK1 : Tm env Γ K1) (hK2 : Tm env Γ K2) (hv : Tm env Γ v)
    (hK : Thm env Γ (BDeriv natT Δ K1 K2 (motiveTyT v))) :
    Thm env Γ (BDeriv natT (S (pair X3 (S (pair X2 (S (pair X1 Δ)))))) (liftT (lit 3) K1 zero) (liftT (lit 3) K2 zero) (motiveTyT v)) := by
  have h2 := BDeriv_motive_weak2 hΔ hX1 hX2 hK1 hK2 hv hK
  have h3 := BDeriv_motive_weak (by otype) hX3 (by otype) (by otype) hv h2
  have hl1 : Thm env Γ (liftT (lit 1) (liftT (lit 2) K1 zero) zero =ₒ liftT (lit 3) K1 zero) := by
    have h := liftT_liftT_absorb (litTy 2) hK1 Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
    simpa only [show S (lit 2) = lit 3 from rfl] using h
  have hl2 : Thm env Γ (liftT (lit 1) (liftT (lit 2) K2 zero) zero =ₒ liftT (lit 3) K2 zero) := by
    have h := liftT_liftT_absorb (litTy 2) hK2 Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
    simpa only [show S (lit 2) = lit 3 from rfl] using h
  exact bcongr_lr hl1 hl2 h3

private theorem BDeriv_bvar_nat {Δ : VExpr} (hΔ : Tm env Γ Δ) :
    Thm env Γ (BDeriv natT (S (pair natCode Δ)) (bvarE zero) (bvarE zero) natCode) :=
  bvar_nat0 Δ hΔ

private theorem BDeriv_bvar1_nat {Δ X : VExpr} (hΔ : Tm env Γ Δ) (hX : Tm env Γ X) :
    Thm env Γ (BDeriv natT (S (pair X (S (pair natCode Δ)))) (bvarE (lit 1)) (bvarE (lit 1)) natCode) := by
  have h1 := BDeriv_bvar_nat hΔ
  have h2 := bweak1_cons X (by otype) hX (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) (numTTy _) h1
  have hb : Thm env Γ (liftT (lit 1) (bvarE zero) zero =ₒ bvarE (lit 1)) := by
    orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
  have hn := liftT_closed_expr (env := env) (Γ := Γ) nat 0 (by simp [nat, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)
  exact bcongr_ty hn (bcongr_lr hb hb h2)

theorem BDeriv_succ_app {Δ n : VExpr} (hΔ : Tm env Γ Δ) (hn : Tm env Γ n)
    (hdn : Thm env Γ (BDeriv natT Δ n n natCode)) :
    Thm env Γ (BDeriv natT Δ (appE (numT (encExpr Incomplete.succ)) n) (appE (numT (encExpr Incomplete.succ)) n) natCode) := by
  have h := BDeriv.appDF hΔ (numTTy _) (numTTy _) (numTTy _) (numTTy _) hn hn (BDeriv_succ_ty hΔ) hdn
  exact bcongr_ty (instT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) hn Obj.zeroTy (le_refl Obj.zeroTy)) h

private theorem BDeriv_krZeroTyT_defeq {Δ K1 K2 v : VExpr}
    (hΔ : Tm env Γ Δ) (hK1 : Tm env Γ K1) (hK2 : Tm env Γ K2) (hv : Tm env Γ v)
    (hK : Thm env Γ (BDeriv natT Δ K1 K2 (motiveTyT v))) :
    Thm env Γ (BDeriv natT Δ (krZeroTyT K1) (krZeroTyT K2) (sortE v)) :=
  BDeriv_motive_app hΔ hK1 hK2 (numTTy _) (numTTy _) hv hK (BDeriv_zero_ty hΔ)

theorem BDeriv_krSuccTyT_defeq {Δ X K1 K2 v : VExpr}
    (hΔ : Tm env Γ Δ) (hX : Tm env Γ X) (hK1 : Tm env Γ K1) (hK2 : Tm env Γ K2) (hv : Tm env Γ v)
    (hle1 : Thm env Γ (le1T v =ₒ zero))
    (hK : Thm env Γ (BDeriv natT Δ K1 K2 (motiveTyT v))) :
    Thm env Γ (BDeriv natT (S (pair X Δ)) (krSuccTyT K1) (krSuccTyT K2)
      (sortE (tagT 4 3 (pair lvl1Code (tagT 4 3 (pair v v)))))) := by
  let Δ1 := S (pair X Δ)
  let Δ2 := S (pair natCode Δ1)
  let Δ3 := S (pair (appE (liftT (lit 2) K1 zero) (bvarE zero)) Δ2)
  have hΔ1 : Tm env Γ Δ1 := by otype
  have hΔ2 : Tm env Γ Δ2 := by otype
  have hΔ3 : Tm env Γ Δ3 := by otype
  have hK_2 := BDeriv_motive_weak2 hΔ hX (numTTy (encExpr nat)) hK1 hK2 hv hK
  have hK_3 := BDeriv_motive_weak3 hΔ hX (numTTy (encExpr nat)) (by otype : Tm env Γ (appE (liftT (lit 2) K1 zero) (bvarE zero))) hK1 hK2 hv hK
  have hP0 := BDeriv_motive_app hΔ2 (by otype) (by otype) (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) hv hK_2 (BDeriv_bvar_nat hΔ1)
  have hP1 := BDeriv_motive_app hΔ3 (by otype) (by otype) (by otype) (by otype) hv hK_3
    (BDeriv_succ_app hΔ3 (bvarETy (litTy 1)) (BDeriv_bvar1_nat hΔ1 (by otype)))
  have hinner := BDeriv.forallEDF hΔ2 hv hv (by otype) (by otype) (by otype) (by otype) hle1 hle1 hP0 hP1
  have hle_vv := le1T_imax_of_le1 hv hv hle1 hle1
  exact BDeriv.forallEDF hΔ1 lvl1CodeTy (by otype) (numTTy _) (numTTy _) (by otype) (by otype)
    le1T_lvl1 hle_vv (BDeriv_natCode_ty hΔ1) hinner

theorem BDeriv_Case4BaseT_body_congr {Δ A st K1 K2 v : VExpr}
    (hΔ : Tm env Γ Δ) (hA : Tm env Γ A) (hst : Tm env Γ st) (hK1 : Tm env Γ K1) (hK2 : Tm env Γ K2) (hv : Tm env Γ v)
    (hcb : Thm env Γ (Case4BaseT A =ₒ zero))
    (hle1v : Thm env Γ (le1T v =ₒ zero))
    (hK : Thm env Γ (BDeriv natT Δ K1 K2 (motiveTyT v))) :
    Thm env Γ (∃ₒ u',
      BDeriv natT Δ.lift
        (instT (snd (div 7 (instL1T (krT A.lift st.lift) v.lift))) K1.lift zero)
        (instT (snd (div 7 (instL1T (krT A.lift st.lift) v.lift))) K2.lift zero)
        (sortE u')) := by
  obtain ⟨_, hu2, hdisj⟩ := Case4BaseT_elim hA hcb
  let u := div 7 (snd (div 7 (fst (div 7 A))))
  have huT : Tm env Γ u := by otype
  have hle_vv := le1T_imax_of_le1 hv hv hle1v hle1v
  let uS := tagT 4 3 (pair lvl1Code (tagT 4 3 (pair v v)))
  have huST : Tm env Γ uS := by otype
  have hle_uS := le1T_imax_of_le1 lvl1CodeTy (by otype) le1T_lvl1 hle_vv
  have hle_1v := le1T_imax_of_le1 lvl1CodeTy hv le1T_lvl1 hle1v
  have hz := BDeriv_krZeroTyT_defeq hΔ hK1 hK2 hv hK
  have hs := BDeriv_krSuccTyT_defeq hΔ (krZeroTyTTy hK1) hK1 hK2 hv hle1v hK
  let Δ1 := S (pair (krZeroTyT K1) Δ)
  let Δ2 := S (pair (krSuccTyT K1) Δ1)
  let Δ3 := S (pair natCode Δ2)
  have hΔ1 : Tm env Γ Δ1 := by otype
  have hΔ2 : Tm env Γ Δ2 := by otype
  have hΔ3 : Tm env Γ Δ3 := by otype
  have hres_rec : Thm env Γ (BDeriv natT Δ
      (piE (krZeroTyT K1) (piE (krSuccTyT K1) (piE natCode (appE (liftT (lit 3) K1 zero) (bvarE zero)))))
      (piE (krZeroTyT K2) (piE (krSuccTyT K2) (piE natCode (appE (liftT (lit 3) K2 zero) (bvarE zero)))))
      (sortE (tagT 4 3 (pair v (tagT 4 3 (pair uS (tagT 4 3 (pair lvl1Code v)))))))) := by
    have hK_3 := BDeriv_motive_weak3 hΔ (krZeroTyTTy hK1) (krSuccTyTTy hK1) (numTTy (encExpr nat)) hK1 hK2 hv hK
    have hb := BDeriv_motive_app hΔ3 (by otype) (by otype) (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) hv hK_3 (BDeriv_bvar_nat hΔ2)
    have hp3 := BDeriv.forallEDF hΔ2 lvl1CodeTy hv (numTTy (encExpr nat)) (numTTy (encExpr nat)) (by otype) (by otype)
      le1T_lvl1 hle1v (BDeriv_natCode_ty hΔ2) hb
    have hp2 := BDeriv.forallEDF hΔ1 huST (by otype) (krSuccTyTTy hK1) (krSuccTyTTy hK2) (by otype) (by otype)
      hle_uS hle_1v hs hp3
    have hle_23 := le1T_imax_of_le1 huST (by otype) hle_uS hle_1v
    exact BDeriv.forallEDF hΔ hv (by otype) (krZeroTyTTy hK1) (krZeroTyTTy hK2) (by otype) (by otype)
      hle1v hle_23 hz hp2
  have hres_iz : Thm env Γ (BDeriv natT Δ
      (piE (krZeroTyT K1) (piE (krSuccTyT K1) (appE (liftT (lit 2) K1 zero) (numT (encExpr Incomplete.zero)))))
      (piE (krZeroTyT K2) (piE (krSuccTyT K2) (appE (liftT (lit 2) K2 zero) (numT (encExpr Incomplete.zero)))))
      (sortE (tagT 4 3 (pair v (tagT 4 3 (pair uS v)))))) := by
    have hK_2 := BDeriv_motive_weak2 hΔ (krZeroTyTTy hK1) (krSuccTyTTy hK1) hK1 hK2 hv hK
    have hb := BDeriv_motive_app hΔ2 (by otype) (by otype) (numTTy (encExpr Incomplete.zero)) (numTTy (encExpr Incomplete.zero)) hv hK_2 (BDeriv_zero_ty hΔ2)
    have hp2 := BDeriv.forallEDF hΔ1 huST hv (krSuccTyTTy hK1) (krSuccTyTTy hK2) (by otype) (by otype)
      hle_uS hle1v hs hb
    have hle_23 := le1T_imax_of_le1 huST hv hle_uS hle1v
    exact BDeriv.forallEDF hΔ hv (by otype) (krZeroTyTTy hK1) (krZeroTyTTy hK2) (by otype) (by otype)
      hle1v hle_23 hz hp2
  have hres_is : Thm env Γ (BDeriv natT Δ
      (piE (krZeroTyT K1) (piE (krSuccTyT K1) (piE natCode (appE (liftT (lit 3) K1 zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))))
      (piE (krZeroTyT K2) (piE (krSuccTyT K2) (piE natCode (appE (liftT (lit 3) K2 zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))))
      (sortE (tagT 4 3 (pair v (tagT 4 3 (pair uS (tagT 4 3 (pair lvl1Code v)))))))) := by
    have hK_3 := BDeriv_motive_weak3 hΔ (krZeroTyTTy hK1) (krSuccTyTTy hK1) (numTTy (encExpr nat)) hK1 hK2 hv hK
    have hb := BDeriv_motive_app hΔ3 (by otype) (by otype) (by otype) (by otype) hv hK_3
      (BDeriv_succ_app hΔ3 (bvarETy Obj.zeroTy) (BDeriv_bvar_nat hΔ2))
    have hp3 := BDeriv.forallEDF hΔ2 lvl1CodeTy hv (numTTy (encExpr nat)) (numTTy (encExpr nat)) (by otype) (by otype)
      le1T_lvl1 hle1v (BDeriv_natCode_ty hΔ2) hb
    have hp2 := BDeriv.forallEDF hΔ1 huST (by otype) (krSuccTyTTy hK1) (krSuccTyTTy hK2) (by otype) (by otype)
      hle_uS hle_1v hs hp3
    have hle_23 := le1T_imax_of_le1 huST (by otype) hle_uS hle_1v
    exact BDeriv.forallEDF hΔ hv (by otype) (krZeroTyTTy hK1) (krZeroTyTTy hK2) (by otype) (by otype)
      hle1v hle_23 hz hp2
  refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
    (fun hrec => by
      olift_c hu2; olift_c hres_rec; onorm_c at hrec ⊢
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hrec
      have hkrA : Thm env Γc (instL1T (krT A.lift st.lift) v.lift =ₒ recTyT v.lift) := by
        orw_ [hrec, krT_recTyT_u2 (by otype) (by otype) hu2, instL1T_recTyT_param0 (by otype)]
      have hl1 : Thm env Γc (piE (krZeroTyT K1.lift) (piE (krSuccTyT K1.lift) (piE natCode (appE (liftT (lit 3) K1.lift zero) (bvarE zero)))) =ₒ
          instT (snd (div 7 (instL1T (krT A.lift st.lift) v.lift))) K1.lift zero) := by
        orw_ [hkrA, instT_recTy_body (by otype) (by otype)]
      have hl2 : Thm env Γc (piE (krZeroTyT K2.lift) (piE (krSuccTyT K2.lift) (piE natCode (appE (liftT (lit 3) K2.lift zero) (bvarE zero)))) =ₒ
          instT (snd (div 7 (instL1T (krT A.lift st.lift) v.lift))) K2.lift zero) := by
        orw_ [hkrA, instT_recTy_body (by otype) (by otype)]
      refine Thm.exI (by otype) (by otype : Tm env Γc (tagT 4 3 (pair v.lift (tagT 4 3 (pair uS.lift (tagT 4 3 (pair lvl1Code v.lift)))))))
        (by onorm_c; exact bcongr_lr hl1 hl2 hres_rec))
    (fun hrest => by
      olift_c hu2; olift_c hres_iz; olift_c hres_is; onorm_c at hrest
      refine Thm.disjEH (by otype) (by otype) (by otype) hrest
        (fun hiz => by
          olift_c hu2; olift_c hres_iz; onorm_c at hiz ⊢
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hiz
          have hkrA : Thm env Γc (instL1T (krT A.lift.lift st.lift.lift) v.lift.lift =ₒ iotaZeroTyT v.lift.lift) := by
            orw_ [hiz, krT_iotaZeroTyT_u2 (by otype) (by otype) hu2, instL1T_iotaZeroTyT_param0 (by otype)]
          have hl1 : Thm env Γc (piE (krZeroTyT K1.lift.lift) (piE (krSuccTyT K1.lift.lift) (appE (liftT (lit 2) K1.lift.lift zero) (numT (encExpr Incomplete.zero)))) =ₒ
              instT (snd (div 7 (instL1T (krT A.lift.lift st.lift.lift) v.lift.lift))) K1.lift.lift zero) := by
            orw_ [hkrA, instT_iotaZeroTy_body (by otype) (by otype)]
          have hl2 : Thm env Γc (piE (krZeroTyT K2.lift.lift) (piE (krSuccTyT K2.lift.lift) (appE (liftT (lit 2) K2.lift.lift zero) (numT (encExpr Incomplete.zero)))) =ₒ
              instT (snd (div 7 (instL1T (krT A.lift.lift st.lift.lift) v.lift.lift))) K2.lift.lift zero) := by
            orw_ [hkrA, instT_iotaZeroTy_body (by otype) (by otype)]
          refine Thm.exI (by otype) (by otype : Tm env Γc (tagT 4 3 (pair v.lift.lift (tagT 4 3 (pair uS.lift.lift v.lift.lift)))))
            (by onorm_c; exact bcongr_lr hl1 hl2 hres_iz))
        (fun his => by
          olift_c hu2; olift_c hres_is; onorm_c at his ⊢
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) his
          have hkrA : Thm env Γc (instL1T (krT A.lift.lift st.lift.lift) v.lift.lift =ₒ iotaSuccTyT v.lift.lift) := by
            orw_ [his, krT_iotaSuccTyT_u2 (by otype) (by otype) hu2, instL1T_iotaSuccTyT_param0 (by otype)]
          have hl1 : Thm env Γc (piE (krZeroTyT K1.lift.lift) (piE (krSuccTyT K1.lift.lift) (piE natCode (appE (liftT (lit 3) K1.lift.lift zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) =ₒ
              instT (snd (div 7 (instL1T (krT A.lift.lift st.lift.lift) v.lift.lift))) K1.lift.lift zero) := by
            orw_ [hkrA, instT_iotaSuccTy_body (by otype) (by otype)]
          have hl2 : Thm env Γc (piE (krZeroTyT K2.lift.lift) (piE (krSuccTyT K2.lift.lift) (piE natCode (appE (liftT (lit 3) K2.lift.lift zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) =ₒ
              instT (snd (div 7 (instL1T (krT A.lift.lift st.lift.lift) v.lift.lift))) K2.lift.lift zero) := by
            orw_ [hkrA, instT_iotaSuccTy_body (by otype) (by otype)]
          refine Thm.exI (by otype) (by otype : Tm env Γc (tagT 4 3 (pair v.lift.lift (tagT 4 3 (pair uS.lift.lift (tagT 4 3 (pair lvl1Code v.lift.lift)))))))
            (by onorm_c; exact bcongr_lr hl1 hl2 hres_is)))

private theorem krT_app_of_AppCompatAll_fl21 {P a st m : VExpr}
    (hP : Tm env Γ P) (ha : Tm env Γ a) (hst : Tm env Γ st) (hm : Tm env Γ m)
    (hac : Thm env Γ (AppCompatAll P))
    (hflP : Thm env Γ (flevelT (liftT m P zero) (stγ st) =ₒ lit 2))
    (hfla : Thm env Γ (flevelT a (stγ st) =ₒ lit 1)) :
    Thm env Γ (krT (appE (liftT m P zero) a) st =ₒ appE (krT (liftT m P zero) st) (krT a st)) := by
  unfold AppCompatAll at hac
  have s := Thm.allE (Thm.allE (Thm.allE hac hm) hst) ha; onorm_c at s
  have hk := krT_of_krRzT_app_norm (by otype) ha hst (by otype) s
  orw_ [hk, hflP, hfla, lit_sub 2 1]
  rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]
  orw_ [ifzT_succ, ifzT_succ]

private theorem krT_lift_ext2 {P D1 D2 st : VExpr}
    (hP : Tm env Γ P) (hD1 : Tm env Γ D1) (hD2 : Tm env Γ D2) (hst : Tm env Γ st) :
    Thm env Γ (krT (liftT (lit 2) P zero) (extSt D2 (extSt D1 st)) =ₒ liftT (lit 2) (krT P st) zero) := by
  have hl1 : Thm env Γ (liftT (lit 2) P zero =ₒ liftT (lit 1) (liftT (lit 1) P zero) zero) := by
    have h := liftT_liftT_absorb (litTy 1) hP Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
    exact osymm (by simpa only [show S (lit 1) = lit 2 from rfl] using h)
  have hl2 : Thm env Γ (liftT (lit 1) (liftT (lit 1) (krT P st) zero) zero =ₒ liftT (lit 2) (krT P st) zero) := by
    have h := liftT_liftT_absorb (litTy 1) (by otype : Tm env Γ (krT P st)) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
    simpa only [show S (lit 1) = lit 2 from rfl] using h
  orw_ [hl1, krT_lift1_ext (by otype) hD2 (extStTy hD1 hst), krT_lift1_ext hP hD1 hst, hl2]

private theorem krT_lift_ext3 {P D1 D2 D3 st : VExpr}
    (hP : Tm env Γ P) (hD1 : Tm env Γ D1) (hD2 : Tm env Γ D2) (hD3 : Tm env Γ D3) (hst : Tm env Γ st) :
    Thm env Γ (krT (liftT (lit 3) P zero) (extSt D3 (extSt D2 (extSt D1 st))) =ₒ liftT (lit 3) (krT P st) zero) := by
  have hl1 : Thm env Γ (liftT (lit 3) P zero =ₒ liftT (lit 1) (liftT (lit 2) P zero) zero) := by
    have h := liftT_liftT_absorb (litTy 2) hP Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
    exact osymm (by simpa only [show S (lit 2) = lit 3 from rfl] using h)
  have hl2 : Thm env Γ (liftT (lit 1) (liftT (lit 2) (krT P st) zero) zero =ₒ liftT (lit 3) (krT P st) zero) := by
    have h := liftT_liftT_absorb (litTy 2) (by otype : Tm env Γ (krT P st)) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
    simpa only [show S (lit 2) = lit 3 from rfl] using h
  orw_ [hl1, krT_lift1_ext (by otype) hD3 (extStTy hD2 (extStTy hD1 hst)), krT_lift_ext2 hP hD1 hD2 hst, hl2]

private theorem flevelT_lift2_ext {P D1 D2 st : VExpr}
    (hP : Tm env Γ P) (hD1 : Tm env Γ D1) (hD2 : Tm env Γ D2) (hst : Tm env Γ st) :
    Thm env Γ (flevelT (liftT (lit 2) P zero) (stγ (extSt D2 (extSt D1 st))) =ₒ flevelT P (stγ st)) := by
  have hl : Thm env Γ (liftT (lit 2) P zero =ₒ liftT (lit 1) (liftT (lit 1) P zero) zero) := by
    have h := liftT_liftT_absorb (litTy 1) hP Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
    exact osymm (by simpa only [show S (lit 1) = lit 2 from rfl] using h)
  unfold extSt
  orw_ [hl, stγ_pack, flevelT_lift1_zero (by otype) (by otype) (by otype), stγ_pack, flevelT_lift1_zero hP (by otype) (by otype)]

private theorem flevelT_lift3_ext {P D1 D2 D3 st : VExpr}
    (hP : Tm env Γ P) (hD1 : Tm env Γ D1) (hD2 : Tm env Γ D2) (hD3 : Tm env Γ D3) (hst : Tm env Γ st) :
    Thm env Γ (flevelT (liftT (lit 3) P zero) (stγ (extSt D3 (extSt D2 (extSt D1 st)))) =ₒ flevelT P (stγ st)) := by
  have hl : Thm env Γ (liftT (lit 3) P zero =ₒ liftT (lit 1) (liftT (lit 2) P zero) zero) := by
    have h := liftT_liftT_absorb (litTy 2) hP Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
    exact osymm (by simpa only [show S (lit 2) = lit 3 from rfl] using h)
  have hγ3 : Thm env Γ (stγ (extSt D3 (extSt D2 (extSt D1 st))) =ₒ
      S (pair (sub (flevelT D3 (stγ (extSt D2 (extSt D1 st)))) (lit 1)) (stγ (extSt D2 (extSt D1 st))))) := by
    unfold extSt; exact stγ_pack (by otype) (by otype) (by otype) (by otype) (by otype)
  orw_ [hl, hγ3, flevelT_lift1_zero (by otype) (by otype) (by otype), flevelT_lift2_ext hP hD1 hD2 hst]

theorem krT_pi_22 {D B st : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) (hst : Tm env Γ st)
    (hflD : Thm env Γ (flevelT D (stγ st) =ₒ lit 2))
    (hflB : Thm env Γ (flevelT B (stγ (extSt D st)) =ₒ lit 2)) :
    Thm env Γ (krT (piE D B) st =ₒ piE (krT D st) (krT B (extSt D st))) := by
  have hne21 : Thm env Γ (zero <ₒ eqzT (lit 2) (lit 1)) := eqzT_pos_of_ne (litTy 2) (litTy 1) (lit_ne (by decide))
  have hγ1 : Thm env Γ (stγ (extSt D st) =ₒ S (pair (lit 1) (stγ st))) := by
    unfold extSt; orw_ [stγ_pack, hflD, lit_sub 2 1]
  orw_ [krT_pi hD hB hst, hflD, lit_sub 2 1, ← hγ1, hflB]
  rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ]
  rw [show S (lit 1) = lit 2 from rfl]; orw_ [ifzT_of_pos (hpos := hne21)]
  rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]

theorem krT_krZeroTyT_inst {P st : VExpr} (hP : Tm env Γ P) (hst : Tm env Γ st)
    (hflP : Thm env Γ (flevelT P (stγ st) =ₒ lit 2))
    (hac : Thm env Γ (AppCompatAll P)) :
    Thm env Γ (flevelT (krZeroTyT P) (stγ st) =ₒ lit 2) ∧
    Thm env Γ (isLargeT (krZeroTyT P) (stγ st) =ₒ zero) ∧
    Thm env Γ (krT (krZeroTyT P) st =ₒ krZeroTyT (krT P st)) := by
  have hfl : Thm env Γ (flevelT (krZeroTyT P) (stγ st) =ₒ lit 2) := by
    unfold krZeroTyT appE tagT; orw_ [flevelT_app hP (numTTy _) (by otype), hflP]
  have hsm : Thm env Γ (isLargeT (krZeroTyT P) (stγ st) =ₒ zero) := by
    unfold krZeroTyT appE tagT; exact isLargeT_app hP (numTTy _) (by otype)
  have hkr : Thm env Γ (krT (krZeroTyT P) st =ₒ krZeroTyT (krT P st)) := by
    unfold krZeroTyT
    have h0 := krT_app_of_AppCompatAll_fl21 hP (numTTy _) hst Obj.zeroTy hac
      (by orw_ [liftT_zero_n hP Obj.zeroTy]; exact hflP) (flevelT_zero' (by otype))
    orw_ [liftT_zero_n hP Obj.zeroTy, krT_zero' hst] at h0; exact h0
  exact ⟨hfl, hsm, hkr⟩

theorem krT_krSuccTyT_inst {P st : VExpr} (hP : Tm env Γ P) (hst : Tm env Γ st)
    (hflP : Thm env Γ (flevelT P (stγ st) =ₒ lit 2))
    (hac : Thm env Γ (AppCompatAll P)) :
    let st1 := extSt (krZeroTyT P) st
    Thm env Γ (flevelT (krSuccTyT P) (stγ st1) =ₒ lit 2) ∧
    Thm env Γ (isLargeT (krSuccTyT P) (stγ st1) =ₒ zero) ∧
    Thm env Γ (krT (krSuccTyT P) st1 =ₒ krSuccTyT (krT P st)) := by
  intro st1
  have ⟨hflz, _, _⟩ := krT_krZeroTyT_inst hP hst hflP hac
  let st2 := extSt (numT (encExpr nat)) st1
  let D3 := appE (liftT (lit 2) P zero) (bvarE zero)
  let st3 := extSt D3 st2
  have hst1T : Tm env Γ st1 := by otype
  have hst2T : Tm env Γ st2 := by otype
  have hst3T : Tm env Γ st3 := by otype
  have hγ1 : Thm env Γ (stγ st1 =ₒ S (pair (lit 1) (stγ st))) := by
    dsimp only [st1]; unfold extSt; orw_ [stγ_pack, hflz, lit_sub 2 1]
  have hγ2 : Thm env Γ (stγ st2 =ₒ S (pair (lit 1) (stγ st1))) := by
    dsimp only [st2]; unfold extSt; orw_ [stγ_pack, flevelT_nat' (by otype), lit_sub 2 1]
  have hflP2 : Thm env Γ (flevelT (liftT (lit 2) P zero) (stγ st2) =ₒ lit 2) := by
    dsimp only [st2, st1]; orw_ [flevelT_lift2_ext hP (krZeroTyTTy hP) (numTTy (encExpr nat)) hst, hflP]
  have hflD3 : Thm env Γ (flevelT D3 (stγ st2) =ₒ lit 2) := by
    dsimp only [D3]; unfold appE tagT; orw_ [flevelT_app (by otype) (bvarETy Obj.zeroTy) (by otype), hflP2]
  have hγ3 : Thm env Γ (stγ st3 =ₒ S (pair (lit 1) (stγ st2))) := by
    dsimp only [st3]; unfold extSt; orw_ [stγ_pack, hflD3, lit_sub 2 1]
  have hflP3 : Thm env Γ (flevelT (liftT (lit 3) P zero) (stγ st3) =ₒ lit 2) := by
    dsimp only [st3, st2, st1]; orw_ [flevelT_lift3_ext hP (krZeroTyTTy hP) (numTTy (encExpr nat)) (by otype) hst, hflP]
  let B3 := appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))
  have hflB3 : Thm env Γ (flevelT B3 (stγ st3) =ₒ lit 2) := by
    dsimp only [B3]; unfold appE tagT; orw_ [flevelT_app (by otype) (by otype) (by otype), hflP3]
  have hfl_in : Thm env Γ (flevelT (piE D3 B3) (stγ st2) =ₒ lit 2) := by
    unfold piE tagT; orw_ [flevelT_forallE (by otype) (by otype) (by otype), hflD3, lit_sub 2 1, ← hγ3, hflB3]
  have hfl : Thm env Γ (flevelT (krSuccTyT P) (stγ st1) =ₒ lit 2) := by
    unfold krSuccTyT piE tagT
    unfold piE tagT at hfl_in
    orw_ [flevelT_forallE (numTTy (encExpr nat)) (by otype) (by otype), flevelT_nat' (by otype), lit_sub 2 1, ← hγ2, hfl_in]
  have hsm_in : Thm env Γ (isLargeT (piE D3 B3) (stγ st2) =ₒ zero) := by
    orw_ [isLargeT_pi (by otype) (by otype) (by otype), hflD3, lit_sub 2 1, ← hγ3, hflB3, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
    have hsmD3 : Thm env Γ (isLargeT D3 (stγ st2) =ₒ zero) := by dsimp only [D3]; unfold appE tagT; exact isLargeT_app (by otype) (by otype) (by otype)
    have hsmB3 : Thm env Γ (isLargeT B3 (stγ st3) =ₒ zero) := by dsimp only [B3]; unfold appE tagT; exact isLargeT_app (by otype) (by otype) (by otype)
    orw_ [hsmD3, ifzT_zero, hsmB3]
  have hsm : Thm env Γ (isLargeT (krSuccTyT P) (stγ st1) =ₒ zero) := by
    unfold krSuccTyT; dsimp only [D3, B3] at hsm_in hfl_in
    orw_ [isLargeT_pi (numTTy (encExpr nat)) (by otype) (by otype), flevelT_nat' (by otype), lit_sub 2 1, ← hγ2, hfl_in, lit_sub 2 1, hsm_in]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, isLargeT_nat' (by otype), ifzT_zero]
  have hfl_b0 : Thm env Γ (flevelT (bvarE zero) (stγ st2) =ₒ lit 1) := by
    unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ2, flevelT_bvar0, nthLvlT_zero_cons]
  have hkr_b0 : Thm env Γ (krT (bvarE zero) st2 =ₒ bvarE zero) := by
    dsimp only [st2]; unfold extSt
    orw_ [krT_bvar Obj.zeroTy (by otype), stγ_pack, stK_pack, stSh_pack, nthLvlT_zero_cons, nthBvarT_zero_cons,
      flevelT_nat' (by otype), lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
  have hkrD3 : Thm env Γ (krT D3 st2 =ₒ appE (liftT (lit 2) (krT P st) zero) (bvarE zero)) := by
    dsimp only [D3]
    orw_ [krT_app_of_AppCompatAll_fl21 hP (bvarETy Obj.zeroTy) hst2T (litTy 2) hac hflP2 hfl_b0,
      krT_lift_ext2 hP (krZeroTyTTy hP) (numTTy (encExpr nat)) hst, hkr_b0]
  have hfl_b1 : Thm env Γ (flevelT (bvarE (lit 1)) (stγ st3) =ₒ lit 1) := by
    unfold bvarE tagT; rw [lit_zero]
    orw_ [add_zero, hγ3, hγ2, flevelT_bvar0]
    rw [show lit 1 = S zero from rfl]
    orw_ [nthLvlT_succ_cons, nthLvlT_zero_cons]
  have hkr_b1 : Thm env Γ (krT (bvarE (lit 1)) st3 =ₒ bvarE (lit 1)) := by
    have hb : Thm env Γ (bvarE (lit 1) =ₒ liftT (lit 1) (bvarE zero) zero) := by
      orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
    dsimp only [st3]; orw_ [hb, krT_lift1_ext (bvarETy Obj.zeroTy) (by otype) hst2T, hkr_b0, ← hb]
  have hfl_sb1 : Thm env Γ (flevelT (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) (stγ st3) =ₒ lit 1) := by
    unfold appE tagT; orw_ [flevelT_app (numTTy _) (bvarETy (litTy 1)) (by otype), flevelT_succ' (by otype)]
  have hkr_sb1 : Thm env Γ (krT (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) st3 =ₒ
      appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) := by
    have hne_s : Thm env Γ (¬ₒ (mod 7 (numT (encExpr Incomplete.succ)) =ₒ lit 4)) := by
      ointro_c hm; unfold Incomplete.succ at hm; orw_ [numT_enc_const ``Nat.succ []] at hm
      orw_ [mod_tag (k := 7) (by decide) (by otype) (litTy 2) (lit_lt (by decide))] at hm
      exact (lit_ne (by decide : 2 ≠ 4)).mp hm
    orw_ [krT_app_ne4 (numTTy _) (bvarETy (litTy 1)) hst3T hne_s, flevelT_succ' (by otype), hfl_b1, lit_sub 2 1,
      krT_succ' hst3T, hkr_b1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
  have hkrB3 : Thm env Γ (krT B3 st3 =ₒ appE (liftT (lit 3) (krT P st) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))) := by
    dsimp only [B3]
    have hD3T : Tm env Γ D3 := by otype
    have hl3 := krT_lift_ext3 hP (krZeroTyTTy hP) (numTTy (encExpr nat)) hD3T hst
    dsimp only [st3, st2, st1]
    orw_ [krT_app_of_AppCompatAll_fl21 hP (by otype) hst3T (litTy 3) hac hflP3 hfl_sb1, hl3, hkr_sb1]
  have hkr_in : Thm env Γ (krT (piE D3 B3) st2 =ₒ
      piE (appE (liftT (lit 2) (krT P st) zero) (bvarE zero))
          (appE (liftT (lit 3) (krT P st) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) := by
    orw_ [krT_pi_22 (by otype) (by otype) hst2T hflD3 hflB3, hkrD3, hkrB3]
  have hkr : Thm env Γ (krT (krSuccTyT P) st1 =ₒ krSuccTyT (krT P st)) := by
    unfold krSuccTyT
    orw_ [krT_pi_22 (numTTy (encExpr nat)) (by otype) hst1T (flevelT_nat' (by otype)) hfl_in, krT_nat' hst1T, hkr_in]
  exact ⟨hfl, hsm, hkr⟩

private theorem not_Case4BaseT_of_dom_app {K B : VExpr} (hK : Tm env Γ K) (hB : Tm env Γ B) :
    Thm env Γ (¬ₒ (Case4BaseT (piE (krZeroTyT K) B) =ₒ zero)) := by
  ointro_c hc
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hc
  obtain ⟨_, _, hdisj⟩ := Case4BaseT_elim (by otype : Tm env Γc (piE (krZeroTyT K.lift) B.lift)) hc
  have hd_eq : Thm env Γc (fst (div 7 (piE (krZeroTyT K.lift) B.lift)) =ₒ krZeroTyT K.lift) :=
    fst_div7_pi (krZeroTyTTy (by otype)) (by otype)
  have hm_app : Thm env Γc (mod 7 (krZeroTyT K.lift) =ₒ lit 3) := by
    unfold krZeroTyT appE; exact mod_tag (k := 7) (by decide) (by otype) (litTy 3) (lit_lt (by decide))
  have hm_pi : ∀ {Γ' : List VExpr} (u : VExpr), Tm env Γ' u → Thm env Γ' (mod 7 (motiveTyT u) =ₒ lit 5) := fun u hu => by
    unfold motiveTyT; exact mod_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide))
  dsimp only [Γc] at hdisj hd_eq hm_app
  refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
    (fun hrec => by
      olift_c hd_eq; olift_c hm_app; onorm_c at hrec
      orw_ [hrec] at hd_eq; unfold recTyT at hd_eq
      orw_ [div_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide)), fst_pair (by otype) (by otype)] at hd_eq
      have hm := hm_pi (Γ' := (fun {Γ} (_ : Thm env Γ _) => Γ) hrec)
        (div 7 (snd (div 7 (fst (div 7 (piE (krZeroTyT K.lift.lift) B.lift.lift)))))) (by otype)
      orw_ [hd_eq] at hm; orw_ [hm_app] at hm; exact (lit_ne (by decide : 5 ≠ 3)).mp (osymm hm))
    (fun hrest => by
      olift_c hd_eq; olift_c hm_app; onorm_c at hrest
      refine Thm.disjEH (by otype) (by otype) (by otype) hrest
        (fun hiz => by
          olift_c hd_eq; olift_c hm_app; onorm_c at hiz
          orw_ [hiz] at hd_eq; unfold iotaZeroTyT at hd_eq
          orw_ [div_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide)), fst_pair (by otype) (by otype)] at hd_eq
          have hm := hm_pi (Γ' := (fun {Γ} (_ : Thm env Γ _) => Γ) hiz)
            (div 7 (snd (div 7 (fst (div 7 (piE (krZeroTyT K.lift.lift.lift) B.lift.lift.lift)))))) (by otype)
          orw_ [hd_eq] at hm; orw_ [hm_app] at hm; exact (lit_ne (by decide : 5 ≠ 3)).mp (osymm hm))
        (fun his => by
          olift_c hd_eq; olift_c hm_app; onorm_c at his
          orw_ [his] at hd_eq; unfold iotaSuccTyT at hd_eq
          orw_ [div_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide)), fst_pair (by otype) (by otype)] at hd_eq
          have hm := hm_pi (Γ' := (fun {Γ} (_ : Thm env Γ _) => Γ) his)
            (div 7 (snd (div 7 (fst (div 7 (piE (krZeroTyT K.lift.lift.lift) B.lift.lift.lift)))))) (by otype)
          orw_ [hd_eq] at hm; orw_ [hm_app] at hm; exact (lit_ne (by decide : 5 ≠ 3)).mp (osymm hm)))

private theorem krT_inst_rec_all {P st : VExpr}
    (hP : Tm env Γ P) (hst : Tm env Γ st)
    (hflP : Thm env Γ (flevelT P (stγ st) =ₒ lit 2))
    (hac : Thm env Γ (AppCompatAll P)) :
    Thm env Γ (
      flevelT (piE (krZeroTyT P) (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (bvarE zero))))) (stγ st) =ₒ lit 2 ∧ₒ
      isLargeT (piE (krZeroTyT P) (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (bvarE zero))))) (stγ st) =ₒ zero ∧ₒ
      ¬ₒ (Case4BaseT (piE (krZeroTyT P) (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (bvarE zero))))) =ₒ zero) ∧ₒ
      krT (piE (krZeroTyT P) (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (bvarE zero))))) st =ₒ
        piE (krZeroTyT (krT P st)) (piE (krSuccTyT (krT P st)) (piE natCode (appE (liftT (lit 3) (krT P st) zero) (bvarE zero))))) := by
  have ⟨hflz, hsmz, hkrz⟩ := krT_krZeroTyT_inst hP hst hflP hac
  have ⟨hfls, hsms, hkrs⟩ := krT_krSuccTyT_inst hP hst hflP hac
  let st1 := extSt (krZeroTyT P) st
  let st2 := extSt (krSuccTyT P) st1
  let st3 := extSt (numT (encExpr nat)) st2
  have hst1T : Tm env Γ st1 := by otype
  have hst2T : Tm env Γ st2 := by otype
  have hst3T : Tm env Γ st3 := by otype
  have hγ1 : Thm env Γ (stγ st1 =ₒ S (pair (lit 1) (stγ st))) := by
    dsimp only [st1]; unfold extSt; orw_ [stγ_pack, hflz, lit_sub 2 1]
  have hγ2 : Thm env Γ (stγ st2 =ₒ S (pair (lit 1) (stγ st1))) := by
    dsimp only [st2]; unfold extSt; orw_ [stγ_pack, hfls, lit_sub 2 1]
  have hγ3 : Thm env Γ (stγ st3 =ₒ S (pair (lit 1) (stγ st2))) := by
    dsimp only [st3]; unfold extSt; orw_ [stγ_pack, flevelT_nat' (by otype), lit_sub 2 1]
  have hfl_b0_3 : Thm env Γ (flevelT (bvarE zero) (stγ st3) =ₒ lit 1) := by
    unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ3, flevelT_bvar0, nthLvlT_zero_cons]
  have hkr_b0_3 : Thm env Γ (krT (bvarE zero) st3 =ₒ bvarE zero) := by
    dsimp only [st3]; unfold extSt
    orw_ [krT_bvar Obj.zeroTy (by otype), stγ_pack, stK_pack, stSh_pack, nthLvlT_zero_cons, nthBvarT_zero_cons,
      flevelT_nat' (by otype), lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
  have hflP3 : Thm env Γ (flevelT (liftT (lit 3) P zero) (stγ st3) =ₒ lit 2) := by
    dsimp only [st3, st2, st1]; orw_ [flevelT_lift3_ext hP (krZeroTyTTy hP) (krSuccTyTTy hP) (numTTy (encExpr nat)) hst, hflP]
  have hfl3 : Thm env Γ (flevelT (appE (liftT (lit 3) P zero) (bvarE zero)) (stγ st3) =ₒ lit 2) := by
    unfold appE tagT; orw_ [flevelT_app (by otype) (bvarETy Obj.zeroTy) (by otype), hflP3]
  have hfl2 : Thm env Γ (flevelT (piE natCode (appE (liftT (lit 3) P zero) (bvarE zero))) (stγ st2) =ₒ lit 2) := by
    unfold natCode piE tagT; orw_ [flevelT_forallE (numTTy (encExpr nat)) (by otype) (by otype), flevelT_nat' (by otype), lit_sub 2 1, ← hγ3, hfl3]
  have hfl1 : Thm env Γ (flevelT (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (bvarE zero)))) (stγ st1) =ₒ lit 2) := by
    have hfl2' := hfl2; unfold piE tagT at hfl2' ⊢; orw_ [flevelT_forallE (by otype) (by otype) (by otype), hfls, lit_sub 2 1, ← hγ2, hfl2']
  have hfl0 : Thm env Γ (flevelT (piE (krZeroTyT P) (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (bvarE zero))))) (stγ st) =ₒ lit 2) := by
    have hfl1' := hfl1; unfold piE tagT at hfl1' ⊢; orw_ [flevelT_forallE (by otype) (by otype) (by otype), hflz, lit_sub 2 1, ← hγ1, hfl1']
  have hsm3 : Thm env Γ (isLargeT (appE (liftT (lit 3) P zero) (bvarE zero)) (stγ st3) =ₒ zero) := by
    unfold appE tagT; exact isLargeT_app (by otype) (bvarETy Obj.zeroTy) (by otype)
  have hsm2 : Thm env Γ (isLargeT (piE natCode (appE (liftT (lit 3) P zero) (bvarE zero))) (stγ st2) =ₒ zero) := by
    unfold natCode; orw_ [isLargeT_pi (numTTy (encExpr nat)) (by otype) (by otype), flevelT_nat' (by otype), lit_sub 2 1, ← hγ3, hfl3, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, isLargeT_nat' (by otype), ifzT_zero, hsm3]
  have hsm1 : Thm env Γ (isLargeT (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (bvarE zero)))) (stγ st1) =ₒ zero) := by
    orw_ [isLargeT_pi (by otype) (by otype) (by otype), hfls, lit_sub 2 1, ← hγ2, hfl2, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, hsms, ifzT_zero, hsm2]
  have hsm0 : Thm env Γ (isLargeT (piE (krZeroTyT P) (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (bvarE zero))))) (stγ st) =ₒ zero) := by
    orw_ [isLargeT_pi (by otype) (by otype) (by otype), hflz, lit_sub 2 1, ← hγ1, hfl1, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, hsmz, ifzT_zero, hsm1]
  have hkr3 : Thm env Γ (krT (appE (liftT (lit 3) P zero) (bvarE zero)) st3 =ₒ
      appE (liftT (lit 3) (krT P st) zero) (bvarE zero)) := by
    dsimp only [st3, st2, st1]
    orw_ [krT_app_of_AppCompatAll_fl21 hP (bvarETy Obj.zeroTy) hst3T (litTy 3) hac hflP3 hfl_b0_3,
      krT_lift_ext3 hP (krZeroTyTTy hP) (krSuccTyTTy hP) (numTTy (encExpr nat)) hst, hkr_b0_3]
  have hkr2 : Thm env Γ (krT (piE natCode (appE (liftT (lit 3) P zero) (bvarE zero))) st2 =ₒ
      piE natCode (appE (liftT (lit 3) (krT P st) zero) (bvarE zero))) := by
    unfold natCode; orw_ [krT_pi_22 (numTTy (encExpr nat)) (by otype) hst2T (flevelT_nat' (by otype)) hfl3, krT_nat' hst2T, hkr3]
  have hkr1 : Thm env Γ (krT (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (bvarE zero)))) st1 =ₒ
      piE (krSuccTyT (krT P st)) (piE natCode (appE (liftT (lit 3) (krT P st) zero) (bvarE zero)))) := by
    orw_ [krT_pi_22 (krSuccTyTTy hP) (by otype) hst1T hfls hfl2, hkrs, hkr2]
  have hkr0 : Thm env Γ (krT (piE (krZeroTyT P) (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (bvarE zero))))) st =ₒ
      piE (krZeroTyT (krT P st)) (piE (krSuccTyT (krT P st)) (piE natCode (appE (liftT (lit 3) (krT P st) zero) (bvarE zero))))) := by
    orw_ [krT_pi_22 (krZeroTyTTy hP) (by otype) hst hflz hfl1, hkrz, hkr1]
  exact Thm.conjI (by otype) (by otype) hfl0 (Thm.conjI (by otype) (by otype) hsm0
    (Thm.conjI (by otype) (by otype) (not_Case4BaseT_of_dom_app hP (by otype)) hkr0))

private theorem krT_inst_iz_all {P st : VExpr}
    (hP : Tm env Γ P) (hst : Tm env Γ st)
    (hflP : Thm env Γ (flevelT P (stγ st) =ₒ lit 2))
    (hac : Thm env Γ (AppCompatAll P)) :
    Thm env Γ (
      flevelT (piE (krZeroTyT P) (piE (krSuccTyT P) (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero))))) (stγ st) =ₒ lit 2 ∧ₒ
      isLargeT (piE (krZeroTyT P) (piE (krSuccTyT P) (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero))))) (stγ st) =ₒ zero ∧ₒ
      ¬ₒ (Case4BaseT (piE (krZeroTyT P) (piE (krSuccTyT P) (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero))))) =ₒ zero) ∧ₒ
      krT (piE (krZeroTyT P) (piE (krSuccTyT P) (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero))))) st =ₒ
        piE (krZeroTyT (krT P st)) (piE (krSuccTyT (krT P st)) (appE (liftT (lit 2) (krT P st) zero) (numT (encExpr Incomplete.zero))))) := by
  have ⟨hflz, hsmz, hkrz⟩ := krT_krZeroTyT_inst hP hst hflP hac
  have ⟨hfls, hsms, hkrs⟩ := krT_krSuccTyT_inst hP hst hflP hac
  let st1 := extSt (krZeroTyT P) st
  let st2 := extSt (krSuccTyT P) st1
  have hst1T : Tm env Γ st1 := by otype
  have hst2T : Tm env Γ st2 := by otype
  have hγ1 : Thm env Γ (stγ st1 =ₒ S (pair (lit 1) (stγ st))) := by
    dsimp only [st1]; unfold extSt; orw_ [stγ_pack, hflz, lit_sub 2 1]
  have hγ2 : Thm env Γ (stγ st2 =ₒ S (pair (lit 1) (stγ st1))) := by
    dsimp only [st2]; unfold extSt; orw_ [stγ_pack, hfls, lit_sub 2 1]
  have hflP2 : Thm env Γ (flevelT (liftT (lit 2) P zero) (stγ st2) =ₒ lit 2) := by
    dsimp only [st2, st1]; orw_ [flevelT_lift2_ext hP (krZeroTyTTy hP) (krSuccTyTTy hP) hst, hflP]
  have hfl2 : Thm env Γ (flevelT (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero))) (stγ st2) =ₒ lit 2) := by
    unfold appE tagT; orw_ [flevelT_app (by otype) (numTTy _) (by otype), hflP2]
  have hfl1 : Thm env Γ (flevelT (piE (krSuccTyT P) (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero)))) (stγ st1) =ₒ lit 2) := by
    unfold piE tagT; orw_ [flevelT_forallE (by otype) (by otype) (by otype), hfls, lit_sub 2 1, ← hγ2, hfl2]
  have hfl0 : Thm env Γ (flevelT (piE (krZeroTyT P) (piE (krSuccTyT P) (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero))))) (stγ st) =ₒ lit 2) := by
    have hfl1' := hfl1; unfold piE tagT at hfl1' ⊢; orw_ [flevelT_forallE (by otype) (by otype) (by otype), hflz, lit_sub 2 1, ← hγ1, hfl1']
  have hsm2 : Thm env Γ (isLargeT (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero))) (stγ st2) =ₒ zero) := by
    unfold appE tagT; exact isLargeT_app (by otype) (numTTy _) (by otype)
  have hsm1 : Thm env Γ (isLargeT (piE (krSuccTyT P) (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero)))) (stγ st1) =ₒ zero) := by
    orw_ [isLargeT_pi (by otype) (by otype) (by otype), hfls, lit_sub 2 1, ← hγ2, hfl2, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, hsms, ifzT_zero, hsm2]
  have hsm0 : Thm env Γ (isLargeT (piE (krZeroTyT P) (piE (krSuccTyT P) (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero))))) (stγ st) =ₒ zero) := by
    orw_ [isLargeT_pi (by otype) (by otype) (by otype), hflz, lit_sub 2 1, ← hγ1, hfl1, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, hsmz, ifzT_zero, hsm1]
  have hkr2 : Thm env Γ (krT (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero))) st2 =ₒ
      appE (liftT (lit 2) (krT P st) zero) (numT (encExpr Incomplete.zero))) := by
    dsimp only [st2, st1]
    orw_ [krT_app_of_AppCompatAll_fl21 hP (numTTy _) hst2T (litTy 2) hac hflP2 (flevelT_zero' (by otype)),
      krT_lift_ext2 hP (krZeroTyTTy hP) (krSuccTyTTy hP) hst, krT_zero' hst2T]
  have hkr1 : Thm env Γ (krT (piE (krSuccTyT P) (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero)))) st1 =ₒ
      piE (krSuccTyT (krT P st)) (appE (liftT (lit 2) (krT P st) zero) (numT (encExpr Incomplete.zero)))) := by
    orw_ [krT_pi_22 (krSuccTyTTy hP) (by otype) hst1T hfls hfl2, hkrs, hkr2]
  have hkr0 : Thm env Γ (krT (piE (krZeroTyT P) (piE (krSuccTyT P) (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero))))) st =ₒ
      piE (krZeroTyT (krT P st)) (piE (krSuccTyT (krT P st)) (appE (liftT (lit 2) (krT P st) zero) (numT (encExpr Incomplete.zero))))) := by
    orw_ [krT_pi_22 (krZeroTyTTy hP) (by otype) hst hflz hfl1, hkrz, hkr1]
  exact Thm.conjI (by otype) (by otype) hfl0 (Thm.conjI (by otype) (by otype) hsm0
    (Thm.conjI (by otype) (by otype) (not_Case4BaseT_of_dom_app hP (by otype)) hkr0))

private theorem krT_inst_is_all {P st : VExpr}
    (hP : Tm env Γ P) (hst : Tm env Γ st)
    (hflP : Thm env Γ (flevelT P (stγ st) =ₒ lit 2))
    (hac : Thm env Γ (AppCompatAll P)) :
    Thm env Γ (
      flevelT (piE (krZeroTyT P) (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) (stγ st) =ₒ lit 2 ∧ₒ
      isLargeT (piE (krZeroTyT P) (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) (stγ st) =ₒ zero ∧ₒ
      ¬ₒ (Case4BaseT (piE (krZeroTyT P) (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) =ₒ zero) ∧ₒ
      krT (piE (krZeroTyT P) (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) st =ₒ
        piE (krZeroTyT (krT P st)) (piE (krSuccTyT (krT P st)) (piE natCode (appE (liftT (lit 3) (krT P st) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) := by
  have ⟨hflz, hsmz, hkrz⟩ := krT_krZeroTyT_inst hP hst hflP hac
  have ⟨hfls, hsms, hkrs⟩ := krT_krSuccTyT_inst hP hst hflP hac
  let st1 := extSt (krZeroTyT P) st
  let st2 := extSt (krSuccTyT P) st1
  let st3 := extSt (numT (encExpr nat)) st2
  have hst1T : Tm env Γ st1 := by otype
  have hst2T : Tm env Γ st2 := by otype
  have hst3T : Tm env Γ st3 := by otype
  have hγ1 : Thm env Γ (stγ st1 =ₒ S (pair (lit 1) (stγ st))) := by
    dsimp only [st1]; unfold extSt; orw_ [stγ_pack, hflz, lit_sub 2 1]
  have hγ2 : Thm env Γ (stγ st2 =ₒ S (pair (lit 1) (stγ st1))) := by
    dsimp only [st2]; unfold extSt; orw_ [stγ_pack, hfls, lit_sub 2 1]
  have hγ3 : Thm env Γ (stγ st3 =ₒ S (pair (lit 1) (stγ st2))) := by
    dsimp only [st3]; unfold extSt; orw_ [stγ_pack, flevelT_nat' (by otype), lit_sub 2 1]
  have hfl_b0_3 : Thm env Γ (flevelT (bvarE zero) (stγ st3) =ₒ lit 1) := by
    unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ3, flevelT_bvar0, nthLvlT_zero_cons]
  have hkr_b0_3 : Thm env Γ (krT (bvarE zero) st3 =ₒ bvarE zero) := by
    dsimp only [st3]; unfold extSt
    orw_ [krT_bvar Obj.zeroTy (by otype), stγ_pack, stK_pack, stSh_pack, nthLvlT_zero_cons, nthBvarT_zero_cons,
      flevelT_nat' (by otype), lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
  have hflP3 : Thm env Γ (flevelT (liftT (lit 3) P zero) (stγ st3) =ₒ lit 2) := by
    dsimp only [st3, st2, st1]; orw_ [flevelT_lift3_ext hP (krZeroTyTTy hP) (krSuccTyTTy hP) (numTTy (encExpr nat)) hst, hflP]
  have hfl_sb0 : Thm env Γ (flevelT (appE (numT (encExpr Incomplete.succ)) (bvarE zero)) (stγ st3) =ₒ lit 1) := by
    unfold appE tagT; orw_ [flevelT_app (numTTy _) (bvarETy Obj.zeroTy) (by otype), flevelT_succ' (by otype)]
  have hkr_sb0 : Thm env Γ (krT (appE (numT (encExpr Incomplete.succ)) (bvarE zero)) st3 =ₒ
      appE (numT (encExpr Incomplete.succ)) (bvarE zero)) := by
    have hne_s : Thm env Γ (¬ₒ (mod 7 (numT (encExpr Incomplete.succ)) =ₒ lit 4)) := by
      ointro_c hm; unfold Incomplete.succ at hm; orw_ [numT_enc_const ``Nat.succ []] at hm
      orw_ [mod_tag (k := 7) (by decide) (by otype) (litTy 2) (lit_lt (by decide))] at hm
      exact (lit_ne (by decide : 2 ≠ 4)).mp hm
    orw_ [krT_app_ne4 (numTTy _) (bvarETy Obj.zeroTy) hst3T hne_s, flevelT_succ' (by otype), hfl_b0_3, lit_sub 2 1,
      krT_succ' hst3T, hkr_b0_3]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
  have hfl3 : Thm env Γ (flevelT (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) (stγ st3) =ₒ lit 2) := by
    unfold appE tagT; orw_ [flevelT_app (by otype) (by otype) (by otype), hflP3]
  have hfl2 : Thm env Γ (flevelT (piE natCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) (stγ st2) =ₒ lit 2) := by
    unfold natCode piE tagT; orw_ [flevelT_forallE (numTTy (encExpr nat)) (by otype) (by otype), flevelT_nat' (by otype), lit_sub 2 1, ← hγ3, hfl3]
  have hfl1 : Thm env Γ (flevelT (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) (stγ st1) =ₒ lit 2) := by
    have hfl2' := hfl2; unfold piE tagT at hfl2' ⊢; orw_ [flevelT_forallE (by otype) (by otype) (by otype), hfls, lit_sub 2 1, ← hγ2, hfl2']
  have hfl0 : Thm env Γ (flevelT (piE (krZeroTyT P) (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) (stγ st) =ₒ lit 2) := by
    have hfl1' := hfl1; unfold piE tagT at hfl1' ⊢; orw_ [flevelT_forallE (by otype) (by otype) (by otype), hflz, lit_sub 2 1, ← hγ1, hfl1']
  have hsm3 : Thm env Γ (isLargeT (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) (stγ st3) =ₒ zero) := by
    unfold appE tagT; exact isLargeT_app (by otype) (by otype) (by otype)
  have hsm2 : Thm env Γ (isLargeT (piE natCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) (stγ st2) =ₒ zero) := by
    unfold natCode; orw_ [isLargeT_pi (numTTy (encExpr nat)) (by otype) (by otype), flevelT_nat' (by otype), lit_sub 2 1, ← hγ3, hfl3, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, isLargeT_nat' (by otype), ifzT_zero, hsm3]
  have hsm1 : Thm env Γ (isLargeT (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) (stγ st1) =ₒ zero) := by
    orw_ [isLargeT_pi (by otype) (by otype) (by otype), hfls, lit_sub 2 1, ← hγ2, hfl2, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, hsms, ifzT_zero, hsm2]
  have hsm0 : Thm env Γ (isLargeT (piE (krZeroTyT P) (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) (stγ st) =ₒ zero) := by
    orw_ [isLargeT_pi (by otype) (by otype) (by otype), hflz, lit_sub 2 1, ← hγ1, hfl1, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, hsmz, ifzT_zero, hsm1]
  have hkr3 : Thm env Γ (krT (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) st3 =ₒ
      appE (liftT (lit 3) (krT P st) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) := by
    dsimp only [st3, st2, st1]
    orw_ [krT_app_of_AppCompatAll_fl21 hP (by otype) hst3T (litTy 3) hac hflP3 hfl_sb0,
      krT_lift_ext3 hP (krZeroTyTTy hP) (krSuccTyTTy hP) (numTTy (encExpr nat)) hst, hkr_sb0]
  have hkr2 : Thm env Γ (krT (piE natCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) st2 =ₒ
      piE natCode (appE (liftT (lit 3) (krT P st) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) := by
    unfold natCode; orw_ [krT_pi_22 (numTTy (encExpr nat)) (by otype) hst2T (flevelT_nat' (by otype)) hfl3, krT_nat' hst2T, hkr3]
  have hkr1 : Thm env Γ (krT (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) st1 =ₒ
      piE (krSuccTyT (krT P st)) (piE natCode (appE (liftT (lit 3) (krT P st) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) := by
    orw_ [krT_pi_22 (krSuccTyTTy hP) (by otype) hst1T hfls hfl2, hkrs, hkr2]
  have hkr0 : Thm env Γ (krT (piE (krZeroTyT P) (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) st =ₒ
      piE (krZeroTyT (krT P st)) (piE (krSuccTyT (krT P st)) (piE natCode (appE (liftT (lit 3) (krT P st) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) := by
    orw_ [krT_pi_22 (krZeroTyTTy hP) (by otype) hst hflz hfl1, hkrz, hkr1]
  exact Thm.conjI (by otype) (by otype) hfl0 (Thm.conjI (by otype) (by otype) hsm0
    (Thm.conjI (by otype) (by otype) (not_Case4BaseT_of_dom_app hP (by otype)) hkr0))

theorem krT_inst_Case4BaseT_body {A P st : VExpr}
    (hA : Tm env Γ A) (hP : Tm env Γ P) (hst : Tm env Γ st)
    (hcb : Thm env Γ (Case4BaseT A =ₒ zero))
    (hflP : Thm env Γ (flevelT P (stγ st) =ₒ lit 2))
    (hac : Thm env Γ (AppCompatAll P)) :
    let B := snd (div 7 A)
    let Bv := snd (div 7 (instL1T (krT A st) (krLevelT P st)))
    Thm env Γ (flevelT (instT B P zero) (stγ st) =ₒ lit 2 ∧ₒ
      isLargeT (instT B P zero) (stγ st) =ₒ zero ∧ₒ
      ¬ₒ (Case4BaseT (instT B P zero) =ₒ zero) ∧ₒ
      krT (instT B P zero) st =ₒ instT Bv (krT P st) zero) := by
  intro B Bv
  obtain ⟨_, hu2, hdisj⟩ := Case4BaseT_elim hA hcb
  have hrec_all := krT_inst_rec_all hP hst hflP hac
  have hiz_all := krT_inst_iz_all hP hst hflP hac
  have his_all := krT_inst_is_all hP hst hflP hac
  refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
    (fun hrec => by
      olift_c hu2; olift_c hrec_all; onorm_c at hrec
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hrec
      have hB : Thm env Γc (instT (snd (div 7 A.lift)) P.lift zero =ₒ
          piE (krZeroTyT P.lift) (piE (krSuccTyT P.lift) (piE natCode (appE (liftT (lit 3) P.lift zero) (bvarE zero))))) := by
        orw_ [hrec, instT_recTy_body (by otype) (by otype)]
      have hBv : Thm env Γc (instT (snd (div 7 (instL1T (krT A.lift st.lift) (krLevelT P.lift st.lift)))) (krT P.lift st.lift) zero =ₒ
          piE (krZeroTyT (krT P.lift st.lift)) (piE (krSuccTyT (krT P.lift st.lift)) (piE natCode (appE (liftT (lit 3) (krT P.lift st.lift) zero) (bvarE zero))))) := by
        orw_ [hrec, krT_recTyT_u2 (by otype) (by otype) hu2, instL1T_recTyT_param0 (by otype), instT_recTy_body (by otype) (by otype)]
      dsimp only [B, Bv]; orw_ [hB, hBv]; exact hrec_all)
    (fun hrest => by
      olift_c hu2; olift_c hiz_all; olift_c his_all; onorm_c at hrest
      refine Thm.disjEH (by otype) (by otype) (by otype) hrest
        (fun hiz => by
          olift_c hu2; olift_c hiz_all; onorm_c at hiz
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hiz
          have hB : Thm env Γc (instT (snd (div 7 A.lift.lift)) P.lift.lift zero =ₒ
              piE (krZeroTyT P.lift.lift) (piE (krSuccTyT P.lift.lift) (appE (liftT (lit 2) P.lift.lift zero) (numT (encExpr Incomplete.zero))))) := by
            orw_ [hiz, instT_iotaZeroTy_body (by otype) (by otype)]
          have hBv : Thm env Γc (instT (snd (div 7 (instL1T (krT A.lift.lift st.lift.lift) (krLevelT P.lift.lift st.lift.lift)))) (krT P.lift.lift st.lift.lift) zero =ₒ
              piE (krZeroTyT (krT P.lift.lift st.lift.lift)) (piE (krSuccTyT (krT P.lift.lift st.lift.lift)) (appE (liftT (lit 2) (krT P.lift.lift st.lift.lift) zero) (numT (encExpr Incomplete.zero))))) := by
            orw_ [hiz, krT_iotaZeroTyT_u2 (by otype) (by otype) hu2, instL1T_iotaZeroTyT_param0 (by otype), instT_iotaZeroTy_body (by otype) (by otype)]
          dsimp only [B, Bv]; orw_ [hB, hBv]; exact hiz_all)
        (fun his => by
          olift_c hu2; olift_c his_all; onorm_c at his
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) his
          have hB : Thm env Γc (instT (snd (div 7 A.lift.lift)) P.lift.lift zero =ₒ
              piE (krZeroTyT P.lift.lift) (piE (krSuccTyT P.lift.lift) (piE natCode (appE (liftT (lit 3) P.lift.lift zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) := by
            orw_ [his, instT_iotaSuccTy_body (by otype) (by otype)]
          have hBv : Thm env Γc (instT (snd (div 7 (instL1T (krT A.lift.lift st.lift.lift) (krLevelT P.lift.lift st.lift.lift)))) (krT P.lift.lift st.lift.lift) zero =ₒ
              piE (krZeroTyT (krT P.lift.lift st.lift.lift)) (piE (krSuccTyT (krT P.lift.lift st.lift.lift)) (piE natCode (appE (liftT (lit 3) (krT P.lift.lift st.lift.lift) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) := by
            orw_ [his, krT_iotaSuccTyT_u2 (by otype) (by otype) hu2, instL1T_iotaSuccTyT_param0 (by otype), instT_iotaSuccTy_body (by otype) (by otype)]
          dsimp only [B, Bv]; orw_ [hB, hBv]; exact his_all))

theorem BDeriv_rec_apply4 {Δ v P hz hs n : VExpr}
    (hΔ : Tm env Γ Δ) (hv : Tm env Γ v) (hP : Tm env Γ P) (hhzT : Tm env Γ hz) (hhsT : Tm env Γ hs) (hnT : Tm env Γ n)
    (hle1 : Thm env Γ (le1T v =ₒ zero))
    (hdP : Thm env Γ (BDeriv natT Δ P P (motiveTyT v)))
    (hdhz : Thm env Γ (BDeriv natT Δ hz hz (krZeroTyT P)))
    (hdhs : Thm env Γ (BDeriv natT Δ hs hs (krSuccTy0T P)))
    (hdn : Thm env Γ (BDeriv natT Δ n n natCode)) :
    Thm env Γ (BDeriv natT Δ
      (appE (appE (appE (appE (recConstT v) P) hz) hs) n)
      (appE (appE (appE (appE (recConstT v) P) hz) hs) n)
      (appE P n)) := by
  have hrec := BDeriv_rec_constDF hΔ hv hv hle1 (Thm.refl (by otype))
  have h1 := BDeriv.appDF hΔ (by otype) (by otype) (by otype) (by otype) hP hP hrec hdP
  have h1_ty : Thm env Γ (instT (piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy))
      (piE natCode (numT (encExpr (.app (.bvar 3) (.bvar 0))))))) P zero =ₒ
      piE (krZeroTyT P) (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (bvarE zero))))) := by
    have ht := instT_recTy_body hv hP
    unfold recTyT at ht; orw_ [snd_div7_tag5 (by otype) (by otype)] at ht; exact ht
  have h1' := bcongr_ty h1_ty h1
  have h2 := BDeriv.appDF hΔ (krZeroTyTTy hP) (by otype) (by otype) (by otype) hhzT hhzT h1' hdhz
  have h2_ty : Thm env Γ (instT (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (bvarE zero)))) hz zero =ₒ
      piE (krSuccTy0T P) (piE natCode (appE (liftT (lit 2) P zero) (bvarE zero)))) := by
    unfold natCode piE appE tagT
    orw_ [instT_forallE (krSuccTyTTy hP) (by otype) hhzT Obj.zeroTy, instT_krSuccTyT_eq hP hhzT]
    rw [show S zero = lit 1 from rfl]
    orw_ [instT_forallE (numTTy _) (by otype) hhzT (litTy 1),
      instT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) hhzT (litTy 1) (zero_le (litTy 1))]
    rw [show S (lit 1) = lit 2 from rfl]
    orw_ [instT_app (by otype) (bvarETy Obj.zeroTy) hhzT (litTy 2),
      instT_liftT_succ_at 2 hP hhzT,
      instT_bvarE_lt Obj.zeroTy hhzT (litTy 2) (lit_lt (by decide : 0 < 2))]
  have h2' := bcongr_ty h2_ty h2
  have h3 := BDeriv.appDF hΔ (krSuccTy0TTy hP) (by otype) (by otype) (by otype) hhsT hhsT h2' hdhs
  have h3_ty : Thm env Γ (instT (piE natCode (appE (liftT (lit 2) P zero) (bvarE zero))) hs zero =ₒ
      piE natCode (appE (liftT (lit 1) P zero) (bvarE zero))) := by
    unfold natCode piE appE tagT
    orw_ [instT_forallE (numTTy _) (by otype) hhsT Obj.zeroTy,
      instT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) hhsT Obj.zeroTy (le_refl Obj.zeroTy)]
    rw [show S zero = lit 1 from rfl]
    orw_ [instT_app (by otype) (bvarETy Obj.zeroTy) hhsT (litTy 1),
      instT_liftT_succ_at 1 hP hhsT,
      instT_bvarE_lt Obj.zeroTy hhsT (litTy 1) (lit_lt (by decide : 0 < 1))]
  have h3' := bcongr_ty h3_ty h3
  have h4 := BDeriv.appDF hΔ (numTTy _) (by otype) (by otype) (by otype) hnT hnT h3' hdn
  have h4_ty : Thm env Γ (instT (appE (liftT (lit 1) P zero) (bvarE zero)) n zero =ₒ appE P n) := by
    unfold appE tagT
    orw_ [instT_app (by otype) (bvarETy Obj.zeroTy) hnT Obj.zeroTy,
      instT_liftT_self hP hnT Obj.zeroTy, instT_bvarE_eq hnT Obj.zeroTy, liftT_zero_n hnT Obj.zeroTy]
  exact bcongr_ty h4_ty h4

private theorem liftT_zeroTy_2 :
    Thm env Γ (liftT (lit 2) (numT (encExpr zeroTy)) zero =ₒ krZeroTyT (bvarE (lit 2))) := by
  unfold zeroTy krZeroTyT appE tagT
  orw_ [numT_enc_app (.bvar 0) Incomplete.zero, numT_bvar_eq 0,
    liftT_app (litTy 2) (bvarETy Obj.zeroTy) (numTTy _) Obj.zeroTy,
    liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2),
    liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 2) Obj.zeroTy (le_refl Obj.zeroTy)]

private theorem liftT_succTy_1 :
    Thm env Γ (liftT (lit 1) (numT (encExpr succTy)) zero =ₒ krSuccTy0T (bvarE (lit 2))) := by
  unfold succTy krSuccTy0T natCode piE appE tagT
  have hb3 : Thm env Γ (liftT (lit 1) (bvarE (lit 2)) zero =ₒ bvarE (lit 3)) := by
    orw_ [liftT_bvarE_ge (litTy 1) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 1 2]
  have hb4 : Thm env Γ (liftT (lit 2) (bvarE (lit 2)) zero =ₒ bvarE (lit 4)) := by
    orw_ [liftT_bvarE_ge (litTy 2) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 2 2]
  orw_ [numT_enc_forallE nat _, numT_enc_forallE (.app (.bvar 2) (.bvar 0)) _,
    numT_enc_app (.bvar 2) (.bvar 0), numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1)),
    numT_enc_app Incomplete.succ (.bvar 1),
    numT_bvar_eq 3, numT_bvar_eq 2, numT_bvar_eq 1, numT_bvar_eq 0,
    liftT_forallE (litTy 1) (numTTy _) (by otype) Obj.zeroTy,
    liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)]
  rw [show S zero = lit 1 from rfl]
  orw_ [liftT_forallE (litTy 1) (by otype) (by otype) (litTy 1),
    liftT_app (litTy 1) (bvarETy (litTy 2)) (bvarETy Obj.zeroTy) (litTy 1),
    liftT_bvarE_ge (litTy 1) (litTy 2) (litTy 1) (lit_le (by decide : 1 ≤ 2)), add_lit 1 2,
    liftT_bvarE_lt (litTy 1) Obj.zeroTy (litTy 1) (lit_lt (by decide : 0 < 1))]
  rw [show S (lit 1) = lit 2 from rfl]
  orw_ [liftT_app (litTy 1) (bvarETy (litTy 3)) (by otype) (litTy 2),
    liftT_bvarE_ge (litTy 1) (litTy 3) (litTy 2) (lit_le (by decide : 2 ≤ 3)), add_lit 1 3,
    liftT_app (litTy 1) (numTTy _) (bvarETy (litTy 1)) (litTy 2),
    liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 1) (litTy 2) (zero_le (litTy 2)),
    liftT_bvarE_lt (litTy 1) (litTy 1) (litTy 2) (lit_lt (by decide : 1 < 2)),
    hb3, hb4]

private theorem BDeriv_motive_ctx_vars {Δ v : VExpr} (hΔ : Tm env Γ Δ) (hv : Tm env Γ v) (hle1 : Thm env Γ (le1T v =ₒ zero)) :
    let Δ1 := S (pair (motiveTyT v) Δ)
    let Δ2 := S (pair (numT (encExpr zeroTy)) Δ1)
    let Δ3 := S (pair (numT (encExpr succTy)) Δ2)
    Thm env Γ (BDeriv natT Δ1 (numT (encExpr zeroTy)) (numT (encExpr zeroTy)) (sortE v)) ∧
    Thm env Γ (BDeriv natT Δ2 (numT (encExpr succTy)) (numT (encExpr succTy))
      (sortE (tagT 4 3 (pair lvl1Code (tagT 4 3 (pair v v)))))) ∧
    Thm env Γ (BDeriv natT Δ3 (bvarE (lit 2)) (bvarE (lit 2)) (motiveTyT v)) ∧
    Thm env Γ (BDeriv natT Δ3 (bvarE (lit 1)) (bvarE (lit 1)) (krZeroTyT (bvarE (lit 2)))) ∧
    Thm env Γ (BDeriv natT Δ3 (bvarE zero) (bvarE zero) (krSuccTy0T (bvarE (lit 2)))) := by
  intro Δ1 Δ2 Δ3
  have hΔ1 : Tm env Γ Δ1 := by otype
  have hΔ2 : Tm env Γ Δ2 := by otype
  have hΔ3 : Tm env Γ Δ3 := by otype
  have hlift_m : Thm env Γ (liftT (lit 1) (motiveTyT v) zero =ₒ motiveTyT v) := by
    unfold motiveTyT tagT
    orw_ [liftT_forallE (litTy 1) (numTTy _) (by otype) Obj.zeroTy,
      liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy),
      liftT_sort (litTy 1) hv (STy Obj.zeroTy)]
  have hb0_1 : Thm env Γ (BDeriv natT Δ1 (bvarE zero) (bvarE zero) (motiveTyT v)) :=
    bcongr_ty hlift_m (bbvar (lookT_cons_zero (by otype) hΔ))
  have hz_eq : Thm env Γ (numT (encExpr zeroTy) =ₒ krZeroTyT (bvarE zero)) := by
    unfold zeroTy krZeroTyT appE tagT; orw_ [numT_enc_app (.bvar 0) Incomplete.zero, numT_bvar_eq 0]
  have hs_eq : Thm env Γ (numT (encExpr succTy) =ₒ krSuccTyT (bvarE zero)) := by
    unfold succTy krSuccTyT piE appE tagT
    have hb2 : Thm env Γ (liftT (lit 2) (bvarE zero) zero =ₒ bvarE (lit 2)) := by
      orw_ [liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
    have hb3 : Thm env Γ (liftT (lit 3) (bvarE zero) zero =ₒ bvarE (lit 3)) := by
      orw_ [liftT_bvarE_ge (litTy 3) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 3)]
    orw_ [numT_enc_forallE nat _, numT_enc_forallE (.app (.bvar 2) (.bvar 0)) _,
      numT_enc_app (.bvar 2) (.bvar 0), numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1)),
      numT_enc_app Incomplete.succ (.bvar 1),
      numT_bvar_eq 3, numT_bvar_eq 2, numT_bvar_eq 1, numT_bvar_eq 0, hb2, hb3]
  have hzt := bcongr_lr (osymm hz_eq) (osymm hz_eq) (BDeriv_krZeroTyT_defeq hΔ1 (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) hv hb0_1)
  have hst := bcongr_lr (osymm hs_eq) (osymm hs_eq) (BDeriv_krSuccTyT_defeq hΔ1 (numTTy _) (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) hv hle1 hb0_1)
  have hb2_3 : Thm env Γ (BDeriv natT Δ3 (bvarE (lit 2)) (bvarE (lit 2)) (motiveTyT v)) := by
    have hw := BDeriv_motive_weak2 hΔ1 (numTTy (encExpr zeroTy)) (numTTy (encExpr succTy)) (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) hv hb0_1
    have hb2 : Thm env Γ (liftT (lit 2) (bvarE zero) zero =ₒ bvarE (lit 2)) := by
      orw_ [liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
    exact bcongr_lr hb2 hb2 hw
  have hb1_3 : Thm env Γ (BDeriv natT Δ3 (bvarE (lit 1)) (bvarE (lit 1)) (krZeroTyT (bvarE (lit 2)))) := by
    have h0 := bbvar (T := natT) (lookT_cons_zero (numTTy _) hΔ1)
    have h1 := bweak1_cons (numT (encExpr succTy)) hΔ2 (numTTy _) (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) (by otype) h0
    have hb : Thm env Γ (liftT (lit 1) (bvarE zero) zero =ₒ bvarE (lit 1)) := by
      orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
    have hty : Thm env Γ (liftT (lit 1) (liftT (lit 1) (numT (encExpr zeroTy)) zero) zero =ₒ krZeroTyT (bvarE (lit 2))) := by
      have ha : Thm env Γ (liftT (lit 1) (liftT (lit 1) (numT (encExpr zeroTy)) zero) zero =ₒ liftT (lit 2) (numT (encExpr zeroTy)) zero) := by
        have h := liftT_liftT_absorb (litTy 1) (numTTy (encExpr zeroTy)) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype : Tm env Γ (add zero (lit 1))))
        simpa only [show S (lit 1) = lit 2 from rfl] using h
      orw_ [ha, liftT_zeroTy_2]
    exact bcongr_ty hty (bcongr_lr hb hb h1)
  have hb0_3 : Thm env Γ (BDeriv natT Δ3 (bvarE zero) (bvarE zero) (krSuccTy0T (bvarE (lit 2)))) :=
    bcongr_ty liftT_succTy_1 (bbvar (lookT_cons_zero (numTTy _) hΔ2))
  exact ⟨hzt, hst, hb2_3, hb1_3, hb0_3⟩

private theorem lift1_krZeroTy_b2 :
    Thm env Γ (liftT (lit 1) (krZeroTyT (bvarE (lit 2))) zero =ₒ krZeroTyT (bvarE (lit 3))) := by
  unfold krZeroTyT appE tagT
  orw_ [liftT_app (litTy 1) (bvarETy (litTy 2)) (numTTy _) Obj.zeroTy,
    liftT_bvarE_ge (litTy 1) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 1 2,
    liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)]

private theorem lift1_krSuccTy0_b2 :
    Thm env Γ (liftT (lit 1) (krSuccTy0T (bvarE (lit 2))) zero =ₒ krSuccTy0T (bvarE (lit 3))) := by
  unfold krSuccTy0T natCode piE appE tagT
  have hb21 : Thm env Γ (liftT (lit 1) (bvarE (lit 2)) zero =ₒ bvarE (lit 3)) := by
    orw_ [liftT_bvarE_ge (litTy 1) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 1 2]
  have hb22 : Thm env Γ (liftT (lit 2) (bvarE (lit 2)) zero =ₒ bvarE (lit 4)) := by
    orw_ [liftT_bvarE_ge (litTy 2) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 2 2]
  have hb31 : Thm env Γ (liftT (lit 1) (bvarE (lit 3)) zero =ₒ bvarE (lit 4)) := by
    orw_ [liftT_bvarE_ge (litTy 1) (litTy 3) Obj.zeroTy (zero_le (litTy 3)), add_lit 1 3]
  have hb32 : Thm env Γ (liftT (lit 2) (bvarE (lit 3)) zero =ₒ bvarE (lit 5)) := by
    orw_ [liftT_bvarE_ge (litTy 2) (litTy 3) Obj.zeroTy (zero_le (litTy 3)), add_lit 2 3]
  orw_ [hb21, hb22, hb31, hb32,
    liftT_forallE (litTy 1) (numTTy _) (by otype) Obj.zeroTy,
    liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)]
  rw [show S zero = lit 1 from rfl]
  orw_ [liftT_forallE (litTy 1) (by otype) (by otype) (litTy 1),
    liftT_app (litTy 1) (bvarETy (litTy 3)) (bvarETy Obj.zeroTy) (litTy 1),
    liftT_bvarE_ge (litTy 1) (litTy 3) (litTy 1) (lit_le (by decide : 1 ≤ 3)), add_lit 1 3,
    liftT_bvarE_lt (litTy 1) Obj.zeroTy (litTy 1) (lit_lt (by decide : 0 < 1))]
  rw [show S (lit 1) = lit 2 from rfl]
  orw_ [liftT_app (litTy 1) (bvarETy (litTy 4)) (by otype) (litTy 2),
    liftT_bvarE_ge (litTy 1) (litTy 4) (litTy 2) (lit_le (by decide : 2 ≤ 4)), add_lit 1 4,
    liftT_app (litTy 1) (numTTy _) (bvarETy (litTy 1)) (litTy 2),
    liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 1) (litTy 2) (zero_le (litTy 2)),
    liftT_bvarE_lt (litTy 1) (litTy 1) (litTy 2) (lit_lt (by decide : 1 < 2))]

theorem BDeriv_iotaZeroLhs_beta {Δ v K : VExpr}
    (hΔ : Tm env Γ Δ) (hv : Tm env Γ v) (hK : Tm env Γ K)
    (hle1 : Thm env Γ (le1T v =ₒ zero))
    (hdK : Thm env Γ (BDeriv natT Δ K K (motiveTyT v))) :
    Thm env Γ (BDeriv natT Δ
      (appE (iotaZeroLhsT v) K)
      (instT (snd (div 7 (iotaZeroLhsT v))) K zero)
      (instT (snd (div 7 (iotaZeroTyT v))) K zero)) := by
  obtain ⟨hzt, hst, hb2, hb1, hb0⟩ := BDeriv_motive_ctx_vars hΔ hv hle1
  let Δ1 := S (pair (motiveTyT v) Δ)
  let Δ2 := S (pair (numT (encExpr zeroTy)) Δ1)
  let Δ3 := S (pair (numT (encExpr succTy)) Δ2)
  have hrec := BDeriv_rec_apply4 (by otype : Tm env Γ Δ3) hv (bvarETy (litTy 2)) (bvarETy (litTy 1)) (bvarETy Obj.zeroTy) (numTTy _)
    hle1 hb2 hb1 hb0 (BDeriv_zero_ty (by otype))
  have hbody_eq : Thm env Γ (appE (appE (appE (appE (recConstT v) (bvarE (lit 2))) (bvarE (lit 1))) (bvarE zero)) (numT (encExpr Incomplete.zero)) =ₒ
      tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT v) (numT (encExpr (.bvar 2)))))
        (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))) (numT (encExpr Incomplete.zero)))) := by
    unfold appE tagT; orw_ [numT_bvar_eq 2, numT_bvar_eq 1, numT_bvar_eq 0]
  have hty_eq : Thm env Γ (appE (bvarE (lit 2)) (numT (encExpr Incomplete.zero)) =ₒ
      numT (encExpr (.app (.bvar 2) Incomplete.zero))) := by
    unfold appE tagT; orw_ [numT_enc_app (.bvar 2) Incomplete.zero, numT_bvar_eq 2]
  have hrec' := bcongr_ty hty_eq (bcongr_lr hbody_eq hbody_eq hrec)
  have hlam2 := BDeriv.lamDF (by otype) (by otype) (numTTy (encExpr succTy)) (numTTy (encExpr succTy)) (by otype) (by otype) (numTTy _) hst hrec'
  have hlam1 := BDeriv.lamDF (by otype) hv (numTTy (encExpr zeroTy)) (numTTy (encExpr zeroTy)) (by otype) (by otype) (by otype) hzt hlam2
  have hbeta := BDeriv.beta hΔ (by otype) (by otype) (by otype) hK hlam1 hdK
  have hdiv_lhs : Thm env Γ (snd (div 7 (iotaZeroLhsT v)) =ₒ
      tagT 7 4 (pair (numT (encExpr zeroTy)) (tagT 7 4 (pair (numT (encExpr succTy))
        (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT v) (numT (encExpr (.bvar 2)))))
          (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))) (numT (encExpr Incomplete.zero)))))))) := by
    unfold iotaZeroLhsT; exact snd_div7_tag4 (by otype) (by otype)
  have hdiv_ty : Thm env Γ (snd (div 7 (iotaZeroTyT v)) =ₒ
      piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))) := by
    unfold iotaZeroTyT; exact snd_div7_tag5 (by otype) (by otype)
  orw_ [hdiv_lhs, hdiv_ty]; unfold iotaZeroLhsT at hbeta ⊢; exact hbeta

theorem BDeriv_iotaZeroRhs_beta {Δ v K : VExpr}
    (hΔ : Tm env Γ Δ) (hv : Tm env Γ v) (hK : Tm env Γ K)
    (hle1 : Thm env Γ (le1T v =ₒ zero))
    (hdK : Thm env Γ (BDeriv natT Δ K K (motiveTyT v))) :
    Thm env Γ (BDeriv natT Δ
      (appE (iotaZeroRhsT v) K)
      (instT (snd (div 7 (iotaZeroRhsT v))) K zero)
      (instT (snd (div 7 (iotaZeroTyT v))) K zero)) := by
  obtain ⟨hzt, hst, _, hb1, _⟩ := BDeriv_motive_ctx_vars hΔ hv hle1
  have hb1_eq : Thm env Γ (bvarE (lit 1) =ₒ numT (encExpr (.bvar 1))) := osymm (numT_bvar_eq 1)
  have hty_eq : Thm env Γ (krZeroTyT (bvarE (lit 2)) =ₒ numT (encExpr (.app (.bvar 2) Incomplete.zero))) := by
    unfold krZeroTyT appE tagT; orw_ [numT_enc_app (.bvar 2) Incomplete.zero, numT_bvar_eq 2]
  have hb1' := bcongr_ty hty_eq (bcongr_lr hb1_eq hb1_eq hb1)
  have hlam2 := BDeriv.lamDF (by otype) (by otype) (numTTy (encExpr succTy)) (numTTy (encExpr succTy)) (numTTy _) (numTTy _) (numTTy _) hst hb1'
  have hlam1 := BDeriv.lamDF (by otype) hv (numTTy (encExpr zeroTy)) (numTTy (encExpr zeroTy)) (by otype) (by otype) (by otype) hzt hlam2
  have hbeta := BDeriv.beta hΔ (by otype) (by otype) (by otype) hK hlam1 hdK
  have hdiv_rhs : Thm env Γ (snd (div 7 (iotaZeroRhsT v)) =ₒ
      tagT 7 4 (pair (numT (encExpr zeroTy)) (tagT 7 4 (pair (numT (encExpr succTy)) (numT (encExpr (.bvar 1))))))) := by
    unfold iotaZeroRhsT; exact snd_div7_tag4 (by otype) (by otype)
  have hdiv_ty : Thm env Γ (snd (div 7 (iotaZeroTyT v)) =ₒ
      piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))) := by
    unfold iotaZeroTyT; exact snd_div7_tag5 (by otype) (by otype)
  orw_ [hdiv_rhs, hdiv_ty]; unfold iotaZeroRhsT at hbeta ⊢; exact hbeta

theorem BDeriv_iotaSuccLhs_beta {Δ v K : VExpr}
    (hΔ : Tm env Γ Δ) (hv : Tm env Γ v) (hK : Tm env Γ K)
    (hle1 : Thm env Γ (le1T v =ₒ zero))
    (hdK : Thm env Γ (BDeriv natT Δ K K (motiveTyT v))) :
    Thm env Γ (BDeriv natT Δ
      (appE (iotaSuccLhsT v) K)
      (instT (snd (div 7 (iotaSuccLhsT v))) K zero)
      (instT (snd (div 7 (iotaSuccTyT v))) K zero)) := by
  obtain ⟨hzt, hst, hb2, hb1, hb0⟩ := BDeriv_motive_ctx_vars hΔ hv hle1
  let Δ1 := S (pair (motiveTyT v) Δ)
  let Δ2 := S (pair (numT (encExpr zeroTy)) Δ1)
  let Δ3 := S (pair (numT (encExpr succTy)) Δ2)
  let Δ4 := S (pair natCode Δ3)
  have hb3_4 : Thm env Γ (BDeriv natT Δ4 (bvarE (lit 3)) (bvarE (lit 3)) (motiveTyT v)) := by
    have hw := BDeriv_motive_weak (by otype) (numTTy (encExpr nat)) (bvarETy (litTy 2)) (bvarETy (litTy 2)) hv hb2
    have hl : Thm env Γ (liftT (lit 1) (bvarE (lit 2)) zero =ₒ bvarE (lit 3)) := by
      orw_ [liftT_bvarE_ge (litTy 1) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 1 2]
    exact bcongr_lr hl hl hw
  have hb2_4 : Thm env Γ (BDeriv natT Δ4 (bvarE (lit 2)) (bvarE (lit 2)) (krZeroTyT (bvarE (lit 3)))) := by
    have hw := bweak1_cons natCode (by otype) (numTTy (encExpr nat)) (bvarETy (litTy 1)) (bvarETy (litTy 1)) (by otype) hb1
    have hl : Thm env Γ (liftT (lit 1) (bvarE (lit 1)) zero =ₒ bvarE (lit 2)) := by
      orw_ [liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1]
    exact bcongr_ty lift1_krZeroTy_b2 (bcongr_lr hl hl hw)
  have hb1_4 : Thm env Γ (BDeriv natT Δ4 (bvarE (lit 1)) (bvarE (lit 1)) (krSuccTy0T (bvarE (lit 3)))) := by
    have hw := bweak1_cons natCode (by otype) (numTTy (encExpr nat)) (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) (by otype) hb0
    have hl : Thm env Γ (liftT (lit 1) (bvarE zero) zero =ₒ bvarE (lit 1)) := by
      orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
    exact bcongr_ty lift1_krSuccTy0_b2 (bcongr_lr hl hl hw)
  have hsb0 := BDeriv_succ_app (by otype : Tm env Γ Δ4) (bvarETy Obj.zeroTy) (BDeriv_bvar_nat (by otype : Tm env Γ Δ3))
  have hrec := BDeriv_rec_apply4 (by otype : Tm env Γ Δ4) hv (bvarETy (litTy 3)) (bvarETy (litTy 2)) (bvarETy (litTy 1)) (by otype)
    hle1 hb3_4 hb2_4 hb1_4 hsb0
  have hbody_eq : Thm env Γ (appE (appE (appE (appE (recConstT v) (bvarE (lit 3))) (bvarE (lit 2))) (bvarE (lit 1)))
      (appE (numT (encExpr Incomplete.succ)) (bvarE zero)) =ₒ
      tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT v) (numT (encExpr (.bvar 3)))))
        (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.app Incomplete.succ (.bvar 0)))))) := by
    unfold appE tagT; orw_ [numT_enc_app Incomplete.succ (.bvar 0), numT_bvar_eq 3, numT_bvar_eq 2, numT_bvar_eq 1, numT_bvar_eq 0]
  have hty_eq : Thm env Γ (appE (bvarE (lit 3)) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)) =ₒ
      numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) := by
    unfold appE tagT; orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0)), numT_enc_app Incomplete.succ (.bvar 0),
      numT_bvar_eq 3, numT_bvar_eq 0]
  have hrec' := bcongr_ty hty_eq (bcongr_lr hbody_eq hbody_eq hrec)
  have hlam3 := BDeriv.lamDF (by otype) lvl1CodeTy (numTTy (encExpr nat)) (numTTy (encExpr nat)) (by otype) (by otype) (numTTy _) (BDeriv_natCode_ty (by otype)) hrec'
  have hlam2 := BDeriv.lamDF (by otype) (by otype) (numTTy (encExpr succTy)) (numTTy (encExpr succTy)) (by otype) (by otype) (by otype) hst hlam3
  have hlam1 := BDeriv.lamDF (by otype) hv (numTTy (encExpr zeroTy)) (numTTy (encExpr zeroTy)) (by otype) (by otype) (by otype) hzt hlam2
  have hbeta := BDeriv.beta hΔ (by otype) (by otype) (by otype) hK hlam1 hdK
  have hdiv_lhs : Thm env Γ (snd (div 7 (iotaSuccLhsT v)) =ₒ
      tagT 7 4 (pair (numT (encExpr zeroTy)) (tagT 7 4 (pair (numT (encExpr succTy)) (tagT 7 4 (pair natCode
        (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT v) (numT (encExpr (.bvar 3)))))
          (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.app Incomplete.succ (.bvar 0)))))))))))) := by
    unfold iotaSuccLhsT; exact snd_div7_tag4 (by otype) (by otype)
  have hdiv_ty : Thm env Γ (snd (div 7 (iotaSuccTyT v)) =ₒ
      piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy)) (piE natCode (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0)))))))) := by
    unfold iotaSuccTyT; exact snd_div7_tag5 (by otype) (by otype)
  orw_ [hdiv_lhs, hdiv_ty]; unfold iotaSuccLhsT at hbeta ⊢; exact hbeta

theorem BDeriv_iotaSuccRhs_beta {Δ v K : VExpr}
    (hΔ : Tm env Γ Δ) (hv : Tm env Γ v) (hK : Tm env Γ K)
    (hle1 : Thm env Γ (le1T v =ₒ zero))
    (hdK : Thm env Γ (BDeriv natT Δ K K (motiveTyT v))) :
    Thm env Γ (BDeriv natT Δ
      (appE (iotaSuccRhsT v) K)
      (instT (snd (div 7 (iotaSuccRhsT v))) K zero)
      (instT (snd (div 7 (iotaSuccTyT v))) K zero)) := by
  obtain ⟨hzt, hst, hb2, hb1, hb0⟩ := BDeriv_motive_ctx_vars hΔ hv hle1
  let Δ1 := S (pair (motiveTyT v) Δ)
  let Δ2 := S (pair (numT (encExpr zeroTy)) Δ1)
  let Δ3 := S (pair (numT (encExpr succTy)) Δ2)
  let Δ4 := S (pair natCode Δ3)
  have hb3_4 : Thm env Γ (BDeriv natT Δ4 (bvarE (lit 3)) (bvarE (lit 3)) (motiveTyT v)) := by
    have hw := BDeriv_motive_weak (by otype) (numTTy (encExpr nat)) (bvarETy (litTy 2)) (bvarETy (litTy 2)) hv hb2
    have hl : Thm env Γ (liftT (lit 1) (bvarE (lit 2)) zero =ₒ bvarE (lit 3)) := by
      orw_ [liftT_bvarE_ge (litTy 1) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 1 2]
    exact bcongr_lr hl hl hw
  have hb2_4 : Thm env Γ (BDeriv natT Δ4 (bvarE (lit 2)) (bvarE (lit 2)) (krZeroTyT (bvarE (lit 3)))) := by
    have hw := bweak1_cons natCode (by otype) (numTTy (encExpr nat)) (bvarETy (litTy 1)) (bvarETy (litTy 1)) (by otype) hb1
    have hl : Thm env Γ (liftT (lit 1) (bvarE (lit 1)) zero =ₒ bvarE (lit 2)) := by
      orw_ [liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1]
    exact bcongr_ty lift1_krZeroTy_b2 (bcongr_lr hl hl hw)
  have hb1_4 : Thm env Γ (BDeriv natT Δ4 (bvarE (lit 1)) (bvarE (lit 1)) (krSuccTy0T (bvarE (lit 3)))) := by
    have hw := bweak1_cons natCode (by otype) (numTTy (encExpr nat)) (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) (by otype) hb0
    have hl : Thm env Γ (liftT (lit 1) (bvarE zero) zero =ₒ bvarE (lit 1)) := by
      orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
    exact bcongr_ty lift1_krSuccTy0_b2 (bcongr_lr hl hl hw)
  have hb0_4 := BDeriv_bvar_nat (by otype : Tm env Γ Δ3)
  have hrec := BDeriv_rec_apply4 (by otype : Tm env Γ Δ4) hv (bvarETy (litTy 3)) (bvarETy (litTy 2)) (bvarETy (litTy 1)) (bvarETy Obj.zeroTy)
    hle1 hb3_4 hb2_4 hb1_4 hb0_4
  have hs1 := BDeriv.appDF (by otype : Tm env Γ Δ4) (numTTy _) (by otype) (bvarETy (litTy 1)) (bvarETy (litTy 1))
    (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) hb1_4 hb0_4
  have hs1_ty : Thm env Γ (instT (piE (appE (liftT (lit 1) (bvarE (lit 3)) zero) (bvarE zero))
      (appE (liftT (lit 2) (bvarE (lit 3)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) (bvarE zero) zero =ₒ
      piE (appE (bvarE (lit 3)) (bvarE zero)) (appE (bvarE (lit 4)) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) := by
    unfold piE appE tagT
    have hb31 : Thm env Γ (liftT (lit 1) (bvarE (lit 3)) zero =ₒ bvarE (lit 4)) := by
      orw_ [liftT_bvarE_ge (litTy 1) (litTy 3) Obj.zeroTy (zero_le (litTy 3)), add_lit 1 3]
    have hb32 : Thm env Γ (liftT (lit 2) (bvarE (lit 3)) zero =ₒ bvarE (lit 5)) := by
      orw_ [liftT_bvarE_ge (litTy 2) (litTy 3) Obj.zeroTy (zero_le (litTy 3)), add_lit 2 3]
    orw_ [hb31, hb32, instT_forallE (by otype) (by otype) (bvarETy Obj.zeroTy) Obj.zeroTy,
      instT_app (bvarETy (litTy 4)) (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) Obj.zeroTy,
      instT_bvarE_gt (litTy 4) (bvarETy Obj.zeroTy) Obj.zeroTy (lit_lt (by decide : 0 < 4)), lit_sub 4 1,
      instT_bvarE_eq (bvarETy Obj.zeroTy) Obj.zeroTy, liftT_zero_n (bvarETy Obj.zeroTy) Obj.zeroTy]
    rw [show S zero = lit 1 from rfl]
    orw_ [instT_app (bvarETy (litTy 5)) (by otype) (bvarETy Obj.zeroTy) (litTy 1),
      instT_bvarE_gt (litTy 5) (bvarETy Obj.zeroTy) (litTy 1) (lit_lt (by decide : 1 < 5)), lit_sub 5 1,
      instT_app (numTTy _) (bvarETy (litTy 1)) (bvarETy Obj.zeroTy) (litTy 1),
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (bvarETy Obj.zeroTy) (litTy 1) (zero_le (litTy 1)),
      instT_bvarE_eq (bvarETy Obj.zeroTy) (litTy 1),
      liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
  have hs1' := bcongr_ty hs1_ty hs1
  have hs2 := BDeriv.appDF (by otype : Tm env Γ Δ4) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hs1' hrec
  let recArg := appE (appE (appE (appE (recConstT v) (bvarE (lit 3))) (bvarE (lit 2))) (bvarE (lit 1))) (bvarE zero)
  have hrecArg : Tm env Γ recArg := by otype
  have hs2_ty : Thm env Γ (instT (appE (bvarE (lit 4)) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))) recArg zero =ₒ
      numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) := by
    unfold appE tagT
    orw_ [instT_app (bvarETy (litTy 4)) (by otype) hrecArg Obj.zeroTy,
      instT_bvarE_gt (litTy 4) hrecArg Obj.zeroTy (lit_lt (by decide : 0 < 4)), lit_sub 4 1,
      instT_app (numTTy _) (bvarETy (litTy 1)) hrecArg Obj.zeroTy,
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hrecArg Obj.zeroTy (le_refl Obj.zeroTy),
      instT_bvarE_gt (litTy 1) hrecArg Obj.zeroTy (lit_lt (by decide : 0 < 1)), lit_sub 1 1,
      numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0)), numT_enc_app Incomplete.succ (.bvar 0),
      numT_bvar_eq 3, numT_bvar_eq 0]
  have hbody_eq : Thm env Γ (appE (appE (bvarE (lit 1)) (bvarE zero))
      (appE (appE (appE (appE (recConstT v) (bvarE (lit 3))) (bvarE (lit 2))) (bvarE (lit 1))) (bvarE zero)) =ₒ
      tagT 7 3 (pair (numT (encExpr (.app (.bvar 1) (.bvar 0))))
        (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT v) (numT (encExpr (.bvar 3)))))
          (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))))) := by
    unfold appE tagT; orw_ [numT_enc_app (.bvar 1) (.bvar 0), numT_bvar_eq 3, numT_bvar_eq 2, numT_bvar_eq 1, numT_bvar_eq 0]
  have hs2' := bcongr_ty hs2_ty (bcongr_lr hbody_eq hbody_eq hs2)
  have hlam3 := BDeriv.lamDF (by otype) lvl1CodeTy (numTTy (encExpr nat)) (numTTy (encExpr nat)) (by otype) (by otype) (numTTy _) (BDeriv_natCode_ty (by otype)) hs2'
  have hlam2 := BDeriv.lamDF (by otype) (by otype) (numTTy (encExpr succTy)) (numTTy (encExpr succTy)) (by otype) (by otype) (by otype) hst hlam3
  have hlam1 := BDeriv.lamDF (by otype) hv (numTTy (encExpr zeroTy)) (numTTy (encExpr zeroTy)) (by otype) (by otype) (by otype) hzt hlam2
  have hbeta := BDeriv.beta hΔ (by otype) (by otype) (by otype) hK hlam1 hdK
  have hdiv_rhs : Thm env Γ (snd (div 7 (iotaSuccRhsT v)) =ₒ
      tagT 7 4 (pair (numT (encExpr zeroTy)) (tagT 7 4 (pair (numT (encExpr succTy)) (tagT 7 4 (pair natCode
        (tagT 7 3 (pair (numT (encExpr (.app (.bvar 1) (.bvar 0))))
          (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT v) (numT (encExpr (.bvar 3)))))
            (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))))))))))) := by
    unfold iotaSuccRhsT; exact snd_div7_tag4 (by otype) (by otype)
  have hdiv_ty : Thm env Γ (snd (div 7 (iotaSuccTyT v)) =ₒ
      piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy)) (piE natCode (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0)))))))) := by
    unfold iotaSuccTyT; exact snd_div7_tag5 (by otype) (by otype)
  orw_ [hdiv_rhs, hdiv_ty]; unfold iotaSuccRhsT at hbeta ⊢; exact hbeta

end TargetCombinators
end
end Incomplete.RealizeObj
