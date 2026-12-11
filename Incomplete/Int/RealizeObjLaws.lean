module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.RealizeObj

/-!
# Target `liftT`/`instT` commutation and accessor laws for `krRzT` (`RealizeObjLaws`)

Proves:
- Accessor constructor equations (`krT_*`, `rzT_*`, `krLevelT_*`);
- Clamping invariants (`krT_eq_trueI_of_flevel_zero`, `rzT_eq_truePred_of_flevel_le1`,
  `krLevelT_eq_param0_of_flevel_le1`);
- Target `liftT` commutation (`liftT1_krRzT_ge_c`, `liftT1_krT`, `liftT1_rzT`, `liftT1_krLevelT`);
- Target `instT` commutation (`instT_krRzT_ge_c`, `instT0_krT_ext`,
  `instT0_rzT_ext`, `instT0_krLevelT_ext`).
-/

@[expose] public section

namespace Incomplete.RealizeObj
open Lean4Lean
open Obj hiding tlL appT appT_liftN appT_inst
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct FriedmanObj FriedmanSound Realize

attribute [local irreducible] krRzT flevelT nthLvlT nthExprT nthBvarT instL1T

theorem ocut {env : Typing} {Γ : List VExpr} {P Q : VExpr}
    (hP : Thm env Γ P) (k : Thm env Γ P → Thm env Γ Q) : Thm env Γ Q := k hP

macro "ohave " h:ident " : " p:term " := " v:term : tactic =>
  `(tactic| refine ocut (P := $p) ($v) fun $h => ?_)

section Laws
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

/-! ### Part 1: Accessor constructor equations -/

theorem krT_bvar {i st : VExpr} (hi : Tm env Γ i) (hst : Tm env Γ st) :
    Thm env Γ (krT (bvarE i) st =ₒ ifzT (nthLvlT i (stγ st)) trueIT (nthBvarT i (stK st) (stSh st))) := by
  unfold krT; orw_ [krRzT_bvar hi hst, fst_pair, fst_pair]

theorem rzT_bvar {i st : VExpr} (hi : Tm env Γ i) (hst : Tm env Γ st) :
    Thm env Γ (rzT (bvarE i) st =ₒ ifzT (sub (nthLvlT i (stγ st)) (lit 1)) truePredCode (nthExprT i (stR st) truePredCode)) := by
  unfold rzT; orw_ [krRzT_bvar hi hst, fst_pair, snd_pair]

theorem krLevelT_bvar {i st : VExpr} (hi : Tm env Γ i) (hst : Tm env Γ st) :
    Thm env Γ (krLevelT (bvarE i) st =ₒ ifzT (sub (nthLvlT i (stγ st)) (lit 1)) param0Code (nthExprT i (stV st) param0Code)) := by
  unfold krLevelT; orw_ [krRzT_bvar hi hst, snd_pair]

theorem krT_sort {l st : VExpr} (hl : Tm env Γ l) (hst : Tm env Γ st) :
    Thm env Γ (krT (sortE l) st =ₒ ifzT (sub (levT l) (lit 1)) predTyCode (sortE param0Code)) := by
  unfold krT; orw_ [krRzT_sort hl hst, fst_pair, fst_pair]

theorem rzT_sort {l st : VExpr} (hl : Tm env Γ l) (hst : Tm env Γ st) :
    Thm env Γ (rzT (sortE l) st =ₒ lamE predTyCode truePredCode) := by
  unfold rzT; orw_ [krRzT_sort hl hst, fst_pair, snd_pair]

theorem krLevelT_sort {l st : VExpr} (hl : Tm env Γ l) (hst : Tm env Γ st) :
    Thm env Γ (krLevelT (sortE l) st =ₒ lvlImax11Code) := by
  unfold krLevelT; orw_ [krRzT_sort hl hst, snd_pair]

theorem krT_const {c ls st : VExpr} (hc : Tm env Γ c) (hls : Tm env Γ ls) (hst : Tm env Γ st) :
    Thm env Γ (krT (constE c ls) st =ₒ
      ifzT (flevelT (constE c ls) (stγ st)) trueIT
        (ifzT (eqzT c (numT (encName ``Nat.rec))) (recConstT param0Code) (constE c ls))) := by
  unfold krT; orw_ [krRzT_const hc hls hst, fst_pair, fst_pair]

theorem rzT_const {c ls st : VExpr} (hc : Tm env Γ c) (hls : Tm env Γ ls) (hst : Tm env Γ st) :
    Thm env Γ (rzT (constE c ls) st =ₒ ifzT (eqzT c (numT (encName ``Nat))) rzNatCode truePredCode) := by
  unfold rzT; orw_ [krRzT_const hc hls hst, fst_pair, snd_pair]

theorem krLevelT_const {c ls st : VExpr} (hc : Tm env Γ c) (hls : Tm env Γ ls) (hst : Tm env Γ st) :
    Thm env Γ (krLevelT (constE c ls) st =ₒ ifzT (sub (flevelT (constE c ls) (stγ st)) (lit 1)) param0Code lvl1Code) := by
  unfold krLevelT; orw_ [krRzT_const hc hls hst, snd_pair]

theorem krT_lam {D b st : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (hst : Tm env Γ st) :
    Thm env Γ (krT (lamE D b) st =ₒ
      ifzT (flevelT b (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))) trueIT
        (lamE (ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (krT D st))
          (krT b (extSt D st)))) := by
  unfold krT; orw_ [krRzT_lam hD hb hst, fst_pair, fst_pair]; unfold krT; orefl

theorem rzT_lam {D b st : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (hst : Tm env Γ st) :
    Thm env Γ (rzT (lamE D b) st =ₒ
      ifzT (sub (flevelT b (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))) (lit 1)) truePredCode
        (lamE (ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (krT D st))
          (rzT b (extSt D st)))) := by
  unfold rzT; orw_ [krRzT_lam hD hb hst, fst_pair, snd_pair]; unfold rzT; orefl

theorem krLevelT_lam {D b st : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (hst : Tm env Γ st) :
    Thm env Γ (krLevelT (lamE D b) st =ₒ
      ifzT (sub (flevelT b (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))) (lit 1))
        param0Code (krLevelT b (extSt D st))) := by
  unfold krLevelT; orw_ [krRzT_lam hD hb hst, snd_pair]; unfold krLevelT; orefl

theorem krT_pi {D B st : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) (hst : Tm env Γ st) :
    Thm env Γ (krT (piE D B) st =ₒ
      ifzT (flevelT B (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))) trueIT
        (ifzT (eqzT (flevelT B (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))) (lit 1))
          (ifzT (sub (flevelT D (stγ st)) (lit 1))
            (krPiPropSmallT (krT D st) (krT B (extSt D st)))
            (krPiPropLargeT (krT D st) (rzT D st) (krT B (extSt D st))))
          (piE (ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (krT D st)) (krT B (extSt D st))))) := by
  unfold krT; orw_ [krRzT_pi hD hB hst, fst_pair, fst_pair]; unfold krT; orefl

theorem rzT_pi {D B st : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) (hst : Tm env Γ st) :
    Thm env Γ (rzT (piE D B) st =ₒ
      ifzT (sub (flevelT B (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))) (lit 1)) truePredCode
        (ifzT (sub (flevelT D (stγ st)) (lit 1))
          (rzPiSmallT (krT D st) (krT B (extSt D st)) (rzT B (extSt D st)))
          (rzPiLargeT (krT D st) (rzT D st) (krT B (extSt D st)) (rzT B (extSt D st))))) := by
  unfold rzT; orw_ [krRzT_pi hD hB hst, fst_pair, snd_pair]; unfold rzT; orefl

theorem krLevelT_pi {D B st : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) (hst : Tm env Γ st) :
    Thm env Γ (krLevelT (piE D B) st =ₒ
      ifzT (sub (flevelT B (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))) (lit 1)) param0Code
        (imaxLT (ifzT (sub (flevelT D (stγ st)) (lit 1)) zero (krLevelT D st)) (krLevelT B (extSt D st)))) := by
  unfold krLevelT; orw_ [krRzT_pi hD hB hst, snd_pair]; unfold krLevelT; orefl

theorem krT_proj {s i e st : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) (hst : Tm env Γ st) :
    Thm env Γ (krT (projE s i e) st =ₒ trueIT) := by
  unfold krT; orw_ [krRzT_proj hs hi he hst, fst_pair, fst_pair]

theorem rzT_proj {s i e st : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) (hst : Tm env Γ st) :
    Thm env Γ (rzT (projE s i e) st =ₒ truePredCode) := by
  unfold rzT; orw_ [krRzT_proj hs hi he hst, fst_pair, snd_pair]

theorem krLevelT_proj {s i e st : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) (hst : Tm env Γ st) :
    Thm env Γ (krLevelT (projE s i e) st =ₒ ifzT (sub (flevelT e (stγ st)) (lit 1)) param0Code (krLevelT e st)) := by
  unfold krLevelT; orw_ [krRzT_proj hs hi he hst, snd_pair]; unfold krLevelT; orefl

theorem krT_app_largeBeta {D b a st : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hlg : Thm env Γ (zero <ₒ isLargeBetaT D a (stγ st))) :
    Thm env Γ (krT (appE (lamE D b) a) st =ₒ
      krT b (packSt (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))
        (S (pair (krT a st) (stK st))) (S (pair (rzT a st) (stR st)))
        (S (pair (krLevelT a st) (stV st))) (stSh st))) := by
  unfold krT; orw_ [krRzT_app_largeBeta hD hb ha hst hlg]; unfold krT; orefl

theorem rzT_app_largeBeta {D b a st : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hlg : Thm env Γ (zero <ₒ isLargeBetaT D a (stγ st))) :
    Thm env Γ (rzT (appE (lamE D b) a) st =ₒ
      rzT b (packSt (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))
        (S (pair (krT a st) (stK st))) (S (pair (rzT a st) (stR st)))
        (S (pair (krLevelT a st) (stV st))) (stSh st))) := by
  unfold rzT; orw_ [krRzT_app_largeBeta hD hb ha hst hlg]; unfold rzT; orefl

theorem krLevelT_app_largeBeta {D b a st : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hlg : Thm env Γ (zero <ₒ isLargeBetaT D a (stγ st))) :
    Thm env Γ (krLevelT (appE (lamE D b) a) st =ₒ
      krLevelT b (packSt (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))
        (S (pair (krT a st) (stK st))) (S (pair (rzT a st) (stR st)))
        (S (pair (krLevelT a st) (stV st))) (stSh st))) := by
  unfold krLevelT; orw_ [krRzT_app_largeBeta hD hb ha hst hlg]; unfold krLevelT; orefl

theorem krT_of_krRzT_app_norm {f a st γ : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st) (hγ : Tm env Γ γ)
    (h : Thm env Γ (krRzT (appE f a) st =ₒ
      ifzT (flevelT f γ) (pair (pair trueIT truePredCode) param0Code)
        (pair (pair (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT (krT f st) (krLevelT a st) (krT a st)) (appE (krT f st) (krT a st)))
                    (ifzT (sub (flevelT f γ) (lit 1)) truePredCode (appE (rzT f st) (krT a st))))
              (ifzT (sub (flevelT f γ) (lit 1)) param0Code (krLevelT f st))))) :
    Thm env Γ (krT (appE f a) st =ₒ
      ifzT (flevelT f γ) trueIT
        (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT (krT f st) (krLevelT a st) (krT a st)) (appE (krT f st) (krT a st)))) := by
  refine cases_zero_succ (by otype : Tm env Γ (flevelT f γ)) (by otype) ?_ ?_
  · ointro_c hz; olift_c h; unfold krT; orw_ [h, hz, ifzT_zero, ifzT_zero, fst_pair, fst_pair]
  · ointro_c; ointro_c hS; olift_c h; unfold krT; orw_ [h, hS, ifzT_succ, ifzT_succ, fst_pair, fst_pair]; unfold krT; orefl

theorem rzT_of_krRzT_app_norm {f a st γ : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st) (hγ : Tm env Γ γ)
    (h : Thm env Γ (krRzT (appE f a) st =ₒ
      ifzT (flevelT f γ) (pair (pair trueIT truePredCode) param0Code)
        (pair (pair (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT (krT f st) (krLevelT a st) (krT a st)) (appE (krT f st) (krT a st)))
                    (ifzT (sub (flevelT f γ) (lit 1)) truePredCode (appE (rzT f st) (krT a st))))
              (ifzT (sub (flevelT f γ) (lit 1)) param0Code (krLevelT f st))))) :
    Thm env Γ (rzT (appE f a) st =ₒ
      ifzT (flevelT f γ) truePredCode
        (ifzT (sub (flevelT f γ) (lit 1)) truePredCode (appE (rzT f st) (krT a st)))) := by
  refine cases_zero_succ (by otype : Tm env Γ (flevelT f γ)) (by otype) ?_ ?_
  · ointro_c hz; olift_c h; unfold rzT; orw_ [h, hz, ifzT_zero, ifzT_zero, fst_pair, snd_pair]
  · ointro_c; ointro_c hS; olift_c h; unfold rzT; orw_ [h, hS, ifzT_succ, ifzT_succ, fst_pair, snd_pair]; unfold rzT; orefl

theorem krLevelT_of_krRzT_app_norm {f a st γ : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st) (hγ : Tm env Γ γ)
    (h : Thm env Γ (krRzT (appE f a) st =ₒ
      ifzT (flevelT f γ) (pair (pair trueIT truePredCode) param0Code)
        (pair (pair (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT (krT f st) (krLevelT a st) (krT a st)) (appE (krT f st) (krT a st)))
                    (ifzT (sub (flevelT f γ) (lit 1)) truePredCode (appE (rzT f st) (krT a st))))
              (ifzT (sub (flevelT f γ) (lit 1)) param0Code (krLevelT f st))))) :
    Thm env Γ (krLevelT (appE f a) st =ₒ
      ifzT (flevelT f γ) param0Code
        (ifzT (sub (flevelT f γ) (lit 1)) param0Code (krLevelT f st))) := by
  refine cases_zero_succ (by otype : Tm env Γ (flevelT f γ)) (by otype) ?_ ?_
  · ointro_c hz; olift_c h; unfold krLevelT; orw_ [h, hz, ifzT_zero, ifzT_zero, snd_pair]
  · ointro_c; ointro_c hS; olift_c h; unfold krLevelT; orw_ [h, hS, ifzT_succ, ifzT_succ, snd_pair]; unfold krLevelT; orefl

/-! ### Part 2: Clamping invariants for `flevel = 0` and `flevel ≤ 1` -/

theorem div_mod_spec7 {P x : VExpr} (_ : Thm env Γ P) (hx : Tm env Γ x) :
    Thm env Γ (x =ₒ add (mul (lit 7) (div 7 x)) (mod 7 x) ∧ₒ mod 7 x <ₒ lit 7) :=
  div_mod_spec (by decide : 0 < 7) hx

/-- Whenever `flevelT e (stγ st) = 0`, `krT e st = trueIT`. -/
theorem krT_eq_trueI_of_flevel_zero_c :
    Thm env [] (∀ₒ e, ∀ₒ st, flevelT e (stγ st) =ₒ zero →ₒ krT e st =ₒ trueIT) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c hfl
  have hspec := div_mod_spec7 hfl (by otype : Tm env _ (.bvar 3))
  have hdiv := Thm.conjE1 (by otype) (by otype) hspec
  have hlt := Thm.conjE2 (by otype) (by otype) hspec
  refine cases_lt7_h (by otype) hlt (by otype)
    (fun h0 => by
      olift_c hdiv; olift_c hfl; onorm_c at h0 ⊢
      ohave heq : (.bvar 4 =ₒ bvarE (div 7 (.bvar 4))) := by
        unfold bvarE tagT; orw_ [h0, add_zero] at hdiv; orw_ [add_zero]; exact hdiv
      orw_ [heq] at hfl; orw_ [heq]
      unfold bvarE tagT at hfl
      orw_ [flevelT_bvar] at hfl
      orw_ [krT_bvar, hfl, ifzT_zero])
    (fun h1 => by
      olift_c hdiv; olift_c hfl; onorm_c at h1 ⊢
      ohave heq : (.bvar 4 =ₒ sortE (div 7 (.bvar 4))) := by
        unfold sortE tagT; orw_ [h1] at hdiv; exact hdiv
      orw_ [heq] at hfl
      unfold sortE tagT at hfl
      orw_ [flevelT_sort] at hfl
      ohave hpos : (zero <ₒ add (sub (levT (div 7 (.bvar 4))) (lit 1)) (lit 2)) := by
        refine lt_of_lt_of_le Obj.zeroTy (litTy 2) (by otype) (lit_lt (by decide : 0 < 2)) ?_
        refine le_add_left (litTy 2) ?_; otype
      orw_ [hfl] at hpos; exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype))
    (fun h2 => by
      olift_c hdiv; olift_c hfl; onorm_c at h2 ⊢
      ohave heq : (.bvar 4 =ₒ constE (fst (div 7 (.bvar 4))) (snd (div 7 (.bvar 4)))) := by
        unfold constE tagT; orw_ [h2, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 4)))] at hdiv; exact hdiv
      orw_ [heq] at hfl; orw_ [heq]
      orw_ [krT_const, hfl, ifzT_zero])
    (fun h3 => by
      olift_c hdiv; olift_c hfl; olift_c ih; onorm_c at h3 ⊢
      ohave heq : (.bvar 4 =ₒ appE (fst (div 7 (.bvar 4))) (snd (div 7 (.bvar 4)))) := by
        unfold appE tagT; orw_ [h3, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 4)))] at hdiv; exact hdiv
      orw_ [heq] at hfl; orw_ [heq]
      unfold appE tagT at hfl
      orw_ [flevelT_app] at hfl
      have hspecf := div_mod_spec7 hfl (by otype : Tm env _ (fst (div 7 (.bvar 4))))
      have hdivf := Thm.conjE1 (by otype) (by otype) hspecf
      have hltf := Thm.conjE2 (by otype) (by otype) hspecf
      have doNormal : ∀ {Δ' : List VExpr} {f a st : VExpr},
          Tm env Δ' f → Tm env Δ' a → Tm env Δ' st →
          Thm env Δ' (flevelT f (stγ st) =ₒ zero) →
          Thm env Δ' (¬ₒ (mod 7 f =ₒ lit 4)) →
          Thm env Δ' (krT (appE f a) st =ₒ trueIT) := fun hf ha hst hfl' hne => by
        unfold krT
        orw_ [krRzT_app_of_mod_ne4 hf ha hst hne, hfl', ifzT_zero, fst_pair, fst_pair]
      refine cases_lt7_h (by otype) hltf (by otype)
        (fun c0 => by olift_c hfl; onorm_c at c0 ⊢; exact doNormal (by otype) (by otype) (by otype) hfl (by ointro_c hc; olift_c c0; orw_ [c0] at hc; exact (lit_ne (i := 0) (j := 4) (by decide)).mp hc))
        (fun c1 => by olift_c hfl; onorm_c at c1 ⊢; exact doNormal (by otype) (by otype) (by otype) hfl (by ointro_c hc; olift_c c1; orw_ [c1] at hc; exact (lit_ne (by decide)).mp hc))
        (fun c2 => by olift_c hfl; onorm_c at c2 ⊢; exact doNormal (by otype) (by otype) (by otype) hfl (by ointro_c hc; olift_c c2; orw_ [c2] at hc; exact (lit_ne (by decide)).mp hc))
        (fun c3 => by olift_c hfl; onorm_c at c3 ⊢; exact doNormal (by otype) (by otype) (by otype) hfl (by ointro_c hc; olift_c c3; orw_ [c3] at hc; exact (lit_ne (by decide)).mp hc))
        (fun c4 => by
          olift_c hdivf; olift_c hfl; olift_c ih; olift_c h3; onorm_c at c4 ⊢
          ohave hfeq : (fst (div 7 (.bvar 5)) =ₒ lamE (fst (div 7 (fst (div 7 (.bvar 5))))) (snd (div 7 (fst (div 7 (.bvar 5)))))) := by
            unfold lamE tagT; orw_ [c4, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (fst (div 7 (.bvar 5)))))] at hdivf; exact hdivf
          refine cases_zero_succ (by otype : Tm env _ (isLargeBetaT (fst (div 7 (fst (div 7 (.bvar 5))))) (snd (div 7 (.bvar 5))) (stγ (.bvar 3)))) (by otype) ?_ ?_
          · ointro_c hsm
            olift_c hfeq; olift_c hfl
            orw_ [hfeq] at hfl; orw_ [hfeq]
            unfold krT
            orw_ [krRzT_app_lam_normal (h0 := hsm), hfl, ifzT_zero, fst_pair, fst_pair]
          · ointro_c; ointro_c hlgS
            olift_c hfeq; olift_c hfl; olift_c ih; olift_c h3; olift_c c4
            ohave hlg : (zero <ₒ isLargeBetaT (fst (div 7 (fst (div 7 (.bvar 7))))) (snd (div 7 (.bvar 7))) (stγ (.bvar 5))) := by
              orw_ [hlgS]; exact zero_lt_succ (by otype)
            ohave hflb : (flevelT (snd (div 7 (fst (div 7 (.bvar 7))))) (S (pair (sub (flevelT (fst (div 7 (fst (div 7 (.bvar 7))))) (stγ (.bvar 5))) (lit 1)) (stγ (.bvar 5)))) =ₒ zero) := by
              orw_ [hfeq] at hfl; unfold lamE tagT at hfl; orw_ [flevelT_lam] at hfl; exact hfl
            have hlt_f := lt_of_le_of_lt (by otype) (by otype) (by otype : Tm env _ (.bvar 7)) (Obj.fst_le (by otype)) (tag7_sub_lt (by decide) (by decide) (by otype) h3)
            have hlt_bf := lt_trans (by otype) (by otype) (by otype)
              (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (tag7_sub_lt (by decide) (by decide) (by otype) c4)) hlt_f
            let stB := packSt (S (pair (sub (flevelT (fst (div 7 (fst (div 7 (.bvar 7))))) (stγ (.bvar 5))) (lit 1)) (stγ (.bvar 5))))
              (S (pair (krT (snd (div 7 (.bvar 7))) (.bvar 5)) (stK (.bvar 5))))
              (S (pair (rzT (snd (div 7 (.bvar 7))) (.bvar 5)) (stR (.bvar 5))))
              (S (pair (krLevelT (snd (div 7 (.bvar 7))) (.bvar 5)) (stV (.bvar 5)))) (stSh (.bvar 5))
            have sih := Thm.allE ih (by otype : Tm env _ (snd (div 7 (fst (div 7 (.bvar 7)))))); onorm_c at sih
            have sih2 := Thm.allE (sih.mp hlt_bf) (by otype : Tm env _ stB); onorm_c at sih2
            ohave hflb' : (flevelT (snd (div 7 (fst (div 7 (.bvar 7))))) (stγ stB) =ₒ zero) := by
              dsimp only [stB]; orw_ [stγ_pack]; exact hflb
            orw_ [hfeq]
            unfold krT
            orw_ [krRzT_app_largeBeta (hlg := hlg)]
            exact sih2.mp hflb')
        (fun c5 => by olift_c hfl; onorm_c at c5 ⊢; exact doNormal (by otype) (by otype) (by otype) hfl (by ointro_c hc; olift_c c5; orw_ [c5] at hc; exact (lit_ne (by decide)).mp hc))
        (fun c6 => by olift_c hfl; onorm_c at c6 ⊢; exact doNormal (by otype) (by otype) (by otype) hfl (by ointro_c hc; olift_c c6; orw_ [c6] at hc; exact (lit_ne (by decide)).mp hc)))
    (fun h4 => by
      olift_c hdiv; olift_c hfl; onorm_c at h4 ⊢
      ohave heq : (.bvar 4 =ₒ lamE (fst (div 7 (.bvar 4))) (snd (div 7 (.bvar 4)))) := by
        unfold lamE tagT; orw_ [h4, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 4)))] at hdiv; exact hdiv
      orw_ [heq] at hfl; orw_ [heq]
      unfold lamE tagT at hfl
      orw_ [flevelT_lam] at hfl
      orw_ [krT_lam, hfl, ifzT_zero])
    (fun h5 => by
      olift_c hdiv; olift_c hfl; onorm_c at h5 ⊢
      ohave heq : (.bvar 4 =ₒ piE (fst (div 7 (.bvar 4))) (snd (div 7 (.bvar 4)))) := by
        unfold piE tagT; orw_ [h5, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 4)))] at hdiv; exact hdiv
      orw_ [heq] at hfl; orw_ [heq]
      unfold piE tagT at hfl
      orw_ [flevelT_forallE] at hfl
      orw_ [krT_pi, hfl, ifzT_zero])
    (fun h6 => by
      olift_c hdiv; onorm_c at h6 ⊢
      ohave heq : (.bvar 4 =ₒ projE (fst (div 7 (.bvar 4))) (fst (snd (div 7 (.bvar 4)))) (snd (snd (div 7 (.bvar 4))))) := by
        unfold projE tagT
        orw_ [h6, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 4))),
          ← Obj.pair_fst_snd (by otype : Tm env _ (snd (div 7 (.bvar 4))))] at hdiv; exact hdiv
      orw_ [heq, krT_proj])

theorem krT_eq_trueI_of_flevel_zero {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st)
    (hfl : Thm env Γ (flevelT e (stγ st) =ₒ zero)) : Thm env Γ (krT e st =ₒ trueIT) := by
  have s := Thm.allE (Thm.allE (krT_eq_trueI_of_flevel_zero_c (env := env)).weak0 he) hst
  onorm_c at s; exact s.mp hfl

private theorem rz_lvl_clamped_app_normal {f a st : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hle' : Thm env Γ (sub (flevelT f (stγ st)) (lit 1) =ₒ zero))
    (hne : Thm env Γ (¬ₒ (mod 7 f =ₒ lit 4))) :
    Thm env Γ (rzT (appE f a) st =ₒ truePredCode ∧ₒ krLevelT (appE f a) st =ₒ param0Code) := by
  refine cases_zero_succ (by otype : Tm env Γ (flevelT f (stγ st))) (by otype) ?_ ?_
  · ointro_c hz; olift_c hne
    exact Thm.conjI (by otype) (by otype)
      (by unfold rzT; orw_ [krRzT_app_of_mod_ne4 (weakNat hf) (weakNat ha) (weakNat hst) hne, hz, ifzT_zero, fst_pair, snd_pair])
      (by unfold krLevelT; orw_ [krRzT_app_of_mod_ne4 (weakNat hf) (weakNat ha) (weakNat hst) hne, hz, ifzT_zero, snd_pair])
  · ointro_c; ointro_c hS; olift_c hne; olift_c hle'
    exact Thm.conjI (by otype) (by otype)
      (by unfold rzT; orw_ [krRzT_app_of_mod_ne4 (weakNat (weakNat hf)) (weakNat (weakNat ha)) (weakNat (weakNat hst)) hne, hS, ifzT_succ, fst_pair, snd_pair, ← hS, hle', ifzT_zero])
      (by unfold krLevelT; orw_ [krRzT_app_of_mod_ne4 (weakNat (weakNat hf)) (weakNat (weakNat ha)) (weakNat (weakNat hst)) hne, hS, ifzT_succ, snd_pair, ← hS, hle', ifzT_zero])

private theorem rz_lvl_clamped_app_lam_normal {D b a st : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hsm : Thm env Γ (isLargeBetaT D a (stγ st) =ₒ zero))
    (hle : Thm env Γ (sub (flevelT (lamE D b) (stγ st)) (lit 1) =ₒ zero)) :
    Thm env Γ (rzT (appE (lamE D b) a) st =ₒ truePredCode ∧ₒ krLevelT (appE (lamE D b) a) st =ₒ param0Code) := by
  refine cases_zero_succ (by otype : Tm env Γ (flevelT (lamE D b) (stγ st))) (by otype) ?_ ?_
  · ointro_c hz; olift_c hsm
    exact Thm.conjI (by otype) (by otype)
      (by unfold rzT; orw_ [krRzT_app_lam_normal (h0 := hsm), hz, ifzT_zero, fst_pair, snd_pair])
      (by unfold krLevelT; orw_ [krRzT_app_lam_normal (h0 := hsm), hz, ifzT_zero, snd_pair])
  · ointro_c; ointro_c hS; olift_c hsm; olift_c hle
    exact Thm.conjI (by otype) (by otype)
      (by unfold rzT; orw_ [krRzT_app_lam_normal (h0 := hsm), hS, ifzT_succ, fst_pair, snd_pair, ← hS, hle, ifzT_zero])
      (by unfold krLevelT; orw_ [krRzT_app_lam_normal (h0 := hsm), hS, ifzT_succ, snd_pair, ← hS, hle, ifzT_zero])

/-- Whenever `sub (flevelT e (stγ st)) (lit 1) = 0` (`flevel ≤ 1`), `rzT e st = truePredCode` and
`krLevelT e st = param0Code`. -/
theorem rz_lvl_clamped_c :
    Thm env [] (∀ₒ e, ∀ₒ st, sub (flevelT e (stγ st)) (lit 1) =ₒ zero →ₒ
      rzT e st =ₒ truePredCode ∧ₒ krLevelT e st =ₒ param0Code) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c hle
  have hspec := div_mod_spec7 hle (by otype : Tm env _ (.bvar 3))
  have hdiv := Thm.conjE1 (by otype) (by otype) hspec
  have hlt := Thm.conjE2 (by otype) (by otype) hspec
  refine cases_lt7_h (by otype) hlt (by otype)
    (fun h0 => by
      olift_c hdiv; olift_c hle; onorm_c at h0 ⊢
      ohave heq : (.bvar 4 =ₒ bvarE (div 7 (.bvar 4))) := by
        unfold bvarE tagT; orw_ [h0, add_zero] at hdiv; orw_ [add_zero]; exact hdiv
      orw_ [heq] at hle; orw_ [heq]; unfold bvarE tagT at hle; orw_ [flevelT_bvar] at hle
      exact Thm.conjI (by otype) (by otype)
        (by orw_ [rzT_bvar, hle, ifzT_zero])
        (by orw_ [krLevelT_bvar, hle, ifzT_zero]))
    (fun h1 => by
      olift_c hdiv; olift_c hle; onorm_c at h1 ⊢
      ohave heq : (.bvar 4 =ₒ sortE (div 7 (.bvar 4))) := by
        unfold sortE tagT; orw_ [h1] at hdiv; exact hdiv
      orw_ [heq] at hle; unfold sortE tagT at hle; orw_ [flevelT_sort] at hle
      ohave hge2 : (lit 2 ≤ₒ add (sub (levT (div 7 (.bvar 4))) (lit 1)) (lit 2)) := by
        refine le_add_left (litTy 2) ?_; otype
      ohave hlt1 : (lit 1 <ₒ lit 1) := by
        exact le_trans (litTy 2) (by otype) (litTy 1) hge2 hle
      exact Thm.exfalso (lt_irrefl (litTy 1) hlt1) (by otype))
    (fun h2 => by
      olift_c hdiv; olift_c hle; onorm_c at h2 ⊢
      ohave heq : (.bvar 4 =ₒ constE (fst (div 7 (.bvar 4))) (snd (div 7 (.bvar 4)))) := by
        unfold constE tagT; orw_ [h2, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 4)))] at hdiv; exact hdiv
      orw_ [heq] at hle; orw_ [heq]
      ohave hneNat : (¬ₒ (fst (div 7 (.bvar 4)) =ₒ numT (encName ``Nat))) := by
        ointro_c hc; olift_c hle
        unfold constE tagT at hle
        orw_ [flevelT_const, hc, flevelConstT_nat] at hle
        exact lt_irrefl (litTy 1) hle
      have hposNat := eqzT_pos_of_ne (by otype) (by otype) hneNat
      exact Thm.conjI (by otype) (by otype)
        (by orw_ [rzT_const, ifzT_of_pos (hpos := hposNat)])
        (by orw_ [krLevelT_const, hle, ifzT_zero]))
    (fun h3 => by
      olift_c hdiv; olift_c hle; olift_c ih; onorm_c at h3 ⊢
      ohave heq : (.bvar 4 =ₒ appE (fst (div 7 (.bvar 4))) (snd (div 7 (.bvar 4)))) := by
        unfold appE tagT; orw_ [h3, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 4)))] at hdiv; exact hdiv
      orw_ [heq] at hle; orw_ [heq]; unfold appE tagT at hle; orw_ [flevelT_app] at hle
      have hspecf := div_mod_spec7 hle (by otype : Tm env _ (fst (div 7 (.bvar 4))))
      have hdivf := Thm.conjE1 (by otype) (by otype) hspecf
      have hltf := Thm.conjE2 (by otype) (by otype) hspecf
      refine cases_lt7_h (by otype) hltf (by otype)
        (fun c0 => by olift_c hle; onorm_c at c0 ⊢; exact rz_lvl_clamped_app_normal (by otype) (by otype) (by otype) hle (by ointro_c hc; olift_c c0; orw_ [c0] at hc; exact (lit_ne (i := 0) (j := 4) (by decide)).mp hc))
        (fun c1 => by olift_c hle; onorm_c at c1 ⊢; exact rz_lvl_clamped_app_normal (by otype) (by otype) (by otype) hle (by ointro_c hc; olift_c c1; orw_ [c1] at hc; exact (lit_ne (by decide)).mp hc))
        (fun c2 => by olift_c hle; onorm_c at c2 ⊢; exact rz_lvl_clamped_app_normal (by otype) (by otype) (by otype) hle (by ointro_c hc; olift_c c2; orw_ [c2] at hc; exact (lit_ne (by decide)).mp hc))
        (fun c3 => by olift_c hle; onorm_c at c3 ⊢; exact rz_lvl_clamped_app_normal (by otype) (by otype) (by otype) hle (by ointro_c hc; olift_c c3; orw_ [c3] at hc; exact (lit_ne (by decide)).mp hc))
        (fun c4 => by
          olift_c hdivf; olift_c hle; olift_c ih; olift_c h3; onorm_c at c4 ⊢
          ohave hfeq : (fst (div 7 (.bvar 5)) =ₒ lamE (fst (div 7 (fst (div 7 (.bvar 5))))) (snd (div 7 (fst (div 7 (.bvar 5)))))) := by
            unfold lamE tagT; orw_ [c4, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (fst (div 7 (.bvar 5)))))] at hdivf; exact hdivf
          refine cases_zero_succ (by otype : Tm env _ (isLargeBetaT (fst (div 7 (fst (div 7 (.bvar 5))))) (snd (div 7 (.bvar 5))) (stγ (.bvar 3)))) (by otype) ?_ ?_
          · ointro_c hsm; olift_c hfeq; olift_c hle; orw_ [hfeq] at hle; orw_ [hfeq]
            exact rz_lvl_clamped_app_lam_normal (by otype) (by otype) (by otype) (by otype) hsm hle
          · ointro_c; ointro_c hlgS; olift_c hfeq; olift_c hle; olift_c ih; olift_c h3; olift_c c4
            ohave hlg : (zero <ₒ isLargeBetaT (fst (div 7 (fst (div 7 (.bvar 7))))) (snd (div 7 (.bvar 7))) (stγ (.bvar 5))) := by
              orw_ [hlgS]; exact zero_lt_succ (by otype)
            ohave hflb : (sub (flevelT (snd (div 7 (fst (div 7 (.bvar 7))))) (S (pair (sub (flevelT (fst (div 7 (fst (div 7 (.bvar 7))))) (stγ (.bvar 5))) (lit 1)) (stγ (.bvar 5))))) (lit 1) =ₒ zero) := by
              orw_ [hfeq] at hle; unfold lamE tagT at hle; orw_ [flevelT_lam] at hle; exact hle
            have hlt_f := lt_of_le_of_lt (by otype) (by otype) (by otype : Tm env _ (.bvar 7)) (Obj.fst_le (by otype)) (tag7_sub_lt (by decide) (by decide) (by otype) h3)
            have hlt_bf := lt_trans (by otype) (by otype) (by otype)
              (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (tag7_sub_lt (by decide) (by decide) (by otype) c4)) hlt_f
            let stB := packSt (S (pair (sub (flevelT (fst (div 7 (fst (div 7 (.bvar 7))))) (stγ (.bvar 5))) (lit 1)) (stγ (.bvar 5))))
              (S (pair (krT (snd (div 7 (.bvar 7))) (.bvar 5)) (stK (.bvar 5))))
              (S (pair (rzT (snd (div 7 (.bvar 7))) (.bvar 5)) (stR (.bvar 5))))
              (S (pair (krLevelT (snd (div 7 (.bvar 7))) (.bvar 5)) (stV (.bvar 5)))) (stSh (.bvar 5))
            have sih := Thm.allE ih (by otype : Tm env _ (snd (div 7 (fst (div 7 (.bvar 7)))))); onorm_c at sih
            have sih2 := Thm.allE (sih.mp hlt_bf) (by otype : Tm env _ stB); onorm_c at sih2
            ohave hflb' : (sub (flevelT (snd (div 7 (fst (div 7 (.bvar 7))))) (stγ stB)) (lit 1) =ₒ zero) := by
              dsimp only [stB]; orw_ [stγ_pack]; exact hflb
            orw_ [hfeq]
            have hres := sih2.mp hflb'
            have hres1 := Thm.conjE1 (by otype) (by otype) hres
            have hres2 := Thm.conjE2 (by otype) (by otype) hres
            exact Thm.conjI (by otype) (by otype)
              (by unfold rzT at hres1 ⊢; orw_ [krRzT_app_largeBeta (hlg := hlg)]; exact hres1)
              (by unfold krLevelT at hres2 ⊢; orw_ [krRzT_app_largeBeta (hlg := hlg)]; exact hres2))
        (fun c5 => by olift_c hle; onorm_c at c5 ⊢; exact rz_lvl_clamped_app_normal (by otype) (by otype) (by otype) hle (by ointro_c hc; olift_c c5; orw_ [c5] at hc; exact (lit_ne (by decide)).mp hc))
        (fun c6 => by olift_c hle; onorm_c at c6 ⊢; exact rz_lvl_clamped_app_normal (by otype) (by otype) (by otype) hle (by ointro_c hc; olift_c c6; orw_ [c6] at hc; exact (lit_ne (by decide)).mp hc)))
    (fun h4 => by
      olift_c hdiv; olift_c hle; onorm_c at h4 ⊢
      ohave heq : (.bvar 4 =ₒ lamE (fst (div 7 (.bvar 4))) (snd (div 7 (.bvar 4)))) := by
        unfold lamE tagT; orw_ [h4, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 4)))] at hdiv; exact hdiv
      orw_ [heq] at hle; orw_ [heq]; unfold lamE tagT at hle; orw_ [flevelT_lam] at hle
      exact Thm.conjI (by otype) (by otype)
        (by orw_ [rzT_lam, hle, ifzT_zero])
        (by orw_ [krLevelT_lam, hle, ifzT_zero]))
    (fun h5 => by
      olift_c hdiv; olift_c hle; onorm_c at h5 ⊢
      ohave heq : (.bvar 4 =ₒ piE (fst (div 7 (.bvar 4))) (snd (div 7 (.bvar 4)))) := by
        unfold piE tagT; orw_ [h5, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 4)))] at hdiv; exact hdiv
      orw_ [heq] at hle; orw_ [heq]; unfold piE tagT at hle; orw_ [flevelT_forallE] at hle
      exact Thm.conjI (by otype) (by otype)
        (by orw_ [rzT_pi, hle, ifzT_zero])
        (by orw_ [krLevelT_pi, hle, ifzT_zero]))
    (fun h6 => by
      olift_c hdiv; olift_c hle; onorm_c at h6 ⊢
      ohave heq : (.bvar 4 =ₒ projE (fst (div 7 (.bvar 4))) (fst (snd (div 7 (.bvar 4)))) (snd (snd (div 7 (.bvar 4))))) := by
        unfold projE tagT
        orw_ [h6, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 4))),
          ← Obj.pair_fst_snd (by otype : Tm env _ (snd (div 7 (.bvar 4))))] at hdiv; exact hdiv
      orw_ [heq] at hle; orw_ [heq]; unfold projE tagT at hle; orw_ [flevelT_proj] at hle
      exact Thm.conjI (by otype) (by otype)
        (by orw_ [rzT_proj])
        (by orw_ [krLevelT_proj, hle, ifzT_zero]))

theorem rzT_eq_truePred_of_flevel_le1 {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st)
    (hle : Thm env Γ (sub (flevelT e (stγ st)) (lit 1) =ₒ zero)) :
    Thm env Γ (rzT e st =ₒ truePredCode) := by
  have s := Thm.allE (Thm.allE (rz_lvl_clamped_c (env := env)).weak0 he) hst
  onorm_c at s; exact Thm.conjE1 (by otype) (by otype) (s.mp hle)

theorem krLevelT_eq_param0_of_flevel_le1 {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st)
    (hle : Thm env Γ (sub (flevelT e (stγ st)) (lit 1) =ₒ zero)) :
    Thm env Γ (krLevelT e st =ₒ param0Code) := by
  have s := Thm.allE (Thm.allE (rz_lvl_clamped_c (env := env)).weak0 he) hst
  onorm_c at s; exact Thm.conjE2 (by otype) (by otype) (s.mp hle)

/-! ### Part 3: Target `liftT` commutation (`liftT1_krRzT_ge_c`) -/

private theorem rzNat_closed : rzNat.ClosedN 0 :=
  (rzNatTy (env := natEnv) (Γ := [])).closedN.1

private theorem liftT_predTyCode {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m predTyCode k =ₒ predTyCode) := by
  unfold predTyCode; exact liftT_closed_expr predTy 0 (by simp [predTy, nat, VExpr.ClosedN]) hm hk (zero_le hk)
private theorem liftT_truePredCode {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m truePredCode k =ₒ truePredCode) := by
  unfold truePredCode; exact liftT_closed_expr truePred 0 (by simp [truePred, nat, trueS, VExpr.ClosedN]) hm hk (zero_le hk)
private theorem liftT_rzNatCode {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m rzNatCode k =ₒ rzNatCode) := by
  unfold rzNatCode; exact liftT_closed_expr rzNat 0 rzNat_closed hm hk (zero_le hk)
private theorem liftT_recConstT {m u k : VExpr} (hm : Tm env Γ m) (hu : Tm env Γ u) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (recConstT u) k =ₒ recConstT u) := by
  unfold recConstT tagT; exact liftT_const hm (by otype) hk
private theorem liftT_trueST' {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m trueST k =ₒ trueST) := by
  unfold trueST; exact liftT_closed_expr trueS 0 (by simp [trueS, VExpr.ClosedN]) hm hk (zero_le hk)
private theorem liftT_trueIT' {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m trueIT k =ₒ trueIT) := by
  unfold trueIT; exact liftT_closed_expr trueI 0 (by simp [trueI, VExpr.ClosedN]) hm hk (zero_le hk)

private theorem instT_predTyCode {a k : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT predTyCode a k =ₒ predTyCode) := by
  unfold predTyCode; exact instT_closed_expr predTy 0 (by simp [predTy, nat, VExpr.ClosedN]) ha hk (zero_le hk)
private theorem instT_truePredCode {a k : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT truePredCode a k =ₒ truePredCode) := by
  unfold truePredCode; exact instT_closed_expr truePred 0 (by simp [truePred, nat, trueS, VExpr.ClosedN]) ha hk (zero_le hk)
private theorem instT_rzNatCode {a k : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT rzNatCode a k =ₒ rzNatCode) := by
  unfold rzNatCode; exact instT_closed_expr rzNat 0 rzNat_closed ha hk (zero_le hk)
private theorem instT_recConstT {u a k : VExpr} (hu : Tm env Γ u) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (recConstT u) a k =ₒ recConstT u) := by
  unfold recConstT tagT; exact instT_const (by otype) ha hk
private theorem instT_trueST' {a k : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT trueST a k =ₒ trueST) := by
  unfold trueST; exact instT_closed_expr trueS 0 (by simp [trueS, VExpr.ClosedN]) ha hk (zero_le hk)
private theorem instT_trueIT' {a k : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT trueIT a k =ₒ trueIT) := by
  unfold trueIT; exact instT_closed_expr trueI 0 (by simp [trueI, VExpr.ClosedN]) ha hk (zero_le hk)

attribute [local irreducible] krT rzT krLevelT packSt stγ stK stR stV stSh extSt
  liftListT instListT isLargeT krPiPropSmallT krPiPropLargeT rzPiSmallT rzPiLargeT

private noncomputable abbrev Lift1Goal (e γ σk σr σv sh k : VExpr) : VExpr :=
  liftT (lit 1) (krT e (packSt γ σk σr σv sh)) k =ₒ
    krT e (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) ∧ₒ
  liftT (lit 1) (rzT e (packSt γ σk σr σv sh)) k =ₒ
    rzT e (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) ∧ₒ
  krLevelT e (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) =ₒ
    krLevelT e (packSt γ σk σr σv sh)

private theorem liftT1_bvar_step {i γ σk σr σv sh k : VExpr}
    (hi : Tm env Γ i) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (hk : Tm env Γ k)
    (hle : Thm env Γ (k ≤ₒ sh)) :
    Thm env Γ (Lift1Goal (bvarE i) γ σk σr σv sh k) := by
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
  · orw_ [krT_bvar, krT_bvar, stγ_pack, stγ_pack, stK_pack, stK_pack, stSh_pack, stSh_pack]
    refine cases_zero_succ (by otype : Tm env Γ (nthLvlT i γ)) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, liftT_trueIT']
    · ointro_c; ointro_c hS; olift_c hle
      orw_ [hS, ifzT_succ, ifzT_succ, liftT1_nthBvarT_ge (hle := hle)]
  · orw_ [rzT_bvar, rzT_bvar, stγ_pack, stγ_pack, stR_pack, stR_pack]
    refine cases_zero_succ (by otype : Tm env Γ (sub (nthLvlT i γ) (lit 1))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, liftT_truePredCode]
    · ointro_c; ointro_c hS
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
      have hnth := nthExprT_liftListT (by otype : Tm env Γc i.lift.lift) (by otype : Tm env Γc σr.lift.lift)
        (litTy 1) (by otype : Tm env Γc k.lift.lift) truePredCodeTy
      orw_ [liftT_truePredCode] at hnth
      orw_ [hS, ifzT_succ, ifzT_succ, ← hnth]
  · orw_ [krLevelT_bvar, krLevelT_bvar, stγ_pack, stγ_pack, stV_pack, stV_pack]

private theorem liftT1_sort_step {l γ σk σr σv sh k : VExpr}
    (hl : Tm env Γ l) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (hk : Tm env Γ k) :
    Thm env Γ (Lift1Goal (sortE l) γ σk σr σv sh k) := by
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
  · orw_ [krT_sort, krT_sort]
    refine cases_zero_succ (by otype : Tm env Γ (sub (levT l) (lit 1))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, liftT_predTyCode]
    · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]; unfold sortE tagT; exact liftT_sort (litTy 1) param0CodeTy (by otype)
  · orw_ [rzT_sort, rzT_sort]
    unfold lamE tagT; orw_ [liftT_lam, liftT_predTyCode, liftT_truePredCode]
  · orw_ [krLevelT_sort, krLevelT_sort]

private theorem liftT1_const_step {c ls γ σk σr σv sh k : VExpr}
    (hc : Tm env Γ c) (hls : Tm env Γ ls) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (hk : Tm env Γ k) :
    Thm env Γ (Lift1Goal (constE c ls) γ σk σr σv sh k) := by
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
  · orw_ [krT_const, krT_const, stγ_pack, stγ_pack]
    refine cases_zero_succ (by otype : Tm env Γ (flevelT (constE c ls) γ)) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, liftT_trueIT']
    · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]
      refine cases_zero_succ (by otype : Tm env _ (eqzT c.lift.lift (numT (encName ``Nat.rec)))) (by otype) ?_ ?_
      · ointro_c hz; orw_ [hz, ifzT_zero, liftT_recConstT]
      · ointro_c; ointro_c hS2; orw_ [hS2, ifzT_succ]; unfold constE tagT; exact liftT_const (litTy 1) (by otype) (by otype)
  · orw_ [rzT_const, rzT_const]
    refine cases_zero_succ (by otype : Tm env Γ (eqzT c (numT (encName ``Nat)))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, liftT_rzNatCode]
    · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ, liftT_truePredCode]
  · orw_ [krLevelT_const, krLevelT_const, stγ_pack, stγ_pack]

private theorem liftT1_app_normal {f a γ σk σr σv sh k : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (hk : Tm env Γ k)
    (efk : Thm env Γ (liftT (lit 1) (krT f (packSt γ σk σr σv sh)) k =ₒ krT f (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (efr : Thm env Γ (liftT (lit 1) (rzT f (packSt γ σk σr σv sh)) k =ₒ rzT f (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (efv : Thm env Γ (krLevelT f (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) =ₒ krLevelT f (packSt γ σk σr σv sh)))
    (eak : Thm env Γ (liftT (lit 1) (krT a (packSt γ σk σr σv sh)) k =ₒ krT a (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (eav : Thm env Γ (krLevelT a (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) =ₒ krLevelT a (packSt γ σk σr σv sh)))
    (hL : Thm env Γ (krRzT (appE f a) (packSt γ σk σr σv sh) =ₒ
      ifzT (flevelT f γ) (pair (pair trueIT truePredCode) param0Code)
        (pair (pair (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT (krT f (packSt γ σk σr σv sh)) (krLevelT a (packSt γ σk σr σv sh)) (krT a (packSt γ σk σr σv sh))) (appE (krT f (packSt γ σk σr σv sh)) (krT a (packSt γ σk σr σv sh))))
                    (ifzT (sub (flevelT f γ) (lit 1)) truePredCode (appE (rzT f (packSt γ σk σr σv sh)) (krT a (packSt γ σk σr σv sh)))))
              (ifzT (sub (flevelT f γ) (lit 1)) param0Code (krLevelT f (packSt γ σk σr σv sh))))))
    (hR : Thm env Γ (krRzT (appE f a) (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) =ₒ
      ifzT (flevelT f γ) (pair (pair trueIT truePredCode) param0Code)
        (pair (pair (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT (krT f (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))) (krLevelT a (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))) (krT a (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)))) (appE (krT f (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))) (krT a (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)))))
                    (ifzT (sub (flevelT f γ) (lit 1)) truePredCode (appE (rzT f (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))) (krT a (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))))
              (ifzT (sub (flevelT f γ) (lit 1)) param0Code (krLevelT f (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))))) :
    Thm env Γ (Lift1Goal (appE f a) γ σk σr σv sh k) := by
  have hLk := krT_of_krRzT_app_norm hf ha (packStTy hγ hσk hσr hσv hsh) hγ hL
  have hLr := rzT_of_krRzT_app_norm hf ha (packStTy hγ hσk hσr hσv hsh) hγ hL
  have hLv := krLevelT_of_krRzT_app_norm hf ha (packStTy hγ hσk hσr hσv hsh) hγ hL
  have hst' : Tm env Γ (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) :=
    packStTy hγ (by otype : Tm env Γ (liftListT (lit 1) k σk)) (by otype : Tm env Γ (liftListT (lit 1) k σr)) hσv (STy hsh)
  have hRk := krT_of_krRzT_app_norm hf ha hst' hγ hR
  have hRr := rzT_of_krRzT_app_norm hf ha hst' hγ hR
  have hRv := krLevelT_of_krRzT_app_norm hf ha hst' hγ hR
  refine cases_zero_succ (by otype : Tm env Γ (flevelT f γ)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hLk; olift_c hLr; olift_c hLv; olift_c hRk; olift_c hRr; olift_c hRv
    refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
    · orw_ [hLk, hRk, hz, ifzT_zero, ifzT_zero, liftT_trueIT']
    · orw_ [hLr, hRr, hz, ifzT_zero, ifzT_zero, liftT_truePredCode]
    · orw_ [hLv, hRv, hz, ifzT_zero, ifzT_zero]
  · ointro_c; ointro_c hS; olift_c hLk; olift_c hLr; olift_c hLv; olift_c hRk; olift_c hRr; olift_c hRv
    olift_c efk; olift_c efr; olift_c efv; olift_c eak; olift_c eav
    refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
    · orw_ [hLk, hRk, hS, ifzT_succ, ifzT_succ]
      refine cases_zero_succ (by otype : Tm env _ (sub (lit 2) (flevelT a.lift.lift γ.lift.lift))) (by otype) ?_ ?_
      · ointro_c hz2; olift_c efk; olift_c eav; olift_c eak
        orw_ [hz2, ifzT_zero, ifzT_zero, liftT1_applyLargeT, efk, eav, eak]
      · ointro_c; ointro_c hS2; olift_c efk; olift_c eak
        orw_ [hS2, ifzT_succ, ifzT_succ]; unfold appE tagT; orw_ [liftT_app, efk, eak]
    · orw_ [hLr, hRr, hS, ifzT_succ, ifzT_succ, sub_one_succ]
      refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
      · ointro_c hz1; orw_ [hz1, ifzT_zero, ifzT_zero, liftT_truePredCode]
      · ointro_c; ointro_c hS1; olift_c efr; olift_c eak
        orw_ [hS1, ifzT_succ, ifzT_succ]; unfold appE tagT; orw_ [liftT_app, efr, eak]
    · orw_ [hLv, hRv, hS, ifzT_succ, ifzT_succ, efv]

private theorem liftT1_app_ne4 {f a γ σk σr σv sh k : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (hk : Tm env Γ k)
    (efk : Thm env Γ (liftT (lit 1) (krT f (packSt γ σk σr σv sh)) k =ₒ krT f (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (efr : Thm env Γ (liftT (lit 1) (rzT f (packSt γ σk σr σv sh)) k =ₒ rzT f (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (efv : Thm env Γ (krLevelT f (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) =ₒ krLevelT f (packSt γ σk σr σv sh)))
    (eak : Thm env Γ (liftT (lit 1) (krT a (packSt γ σk σr σv sh)) k =ₒ krT a (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (eav : Thm env Γ (krLevelT a (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) =ₒ krLevelT a (packSt γ σk σr σv sh)))
    (hne : Thm env Γ (¬ₒ (mod 7 f =ₒ lit 4))) :
    Thm env Γ (Lift1Goal (appE f a) γ σk σr σv sh k) := by
  have hL := krRzT_app_of_mod_ne4 hf ha (packStTy hγ hσk hσr hσv hsh) hne
  dsimp only at hL; orw_ [stγ_pack] at hL
  have hR := krRzT_app_of_mod_ne4 hf ha (packStTy hγ (by otype : Tm env Γ (liftListT (lit 1) k σk)) (by otype : Tm env Γ (liftListT (lit 1) k σr)) hσv (STy hsh)) hne
  dsimp only at hR; orw_ [stγ_pack] at hR
  exact liftT1_app_normal hf ha hγ hσk hσr hσv hsh hk efk efr efv eak eav hL hR

private theorem liftT1_app_lam_normal_step {D b a γ σk σr σv sh k : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (hk : Tm env Γ k)
    (hsm : Thm env Γ (isLargeBetaT D a γ =ₒ zero))
    (efk : Thm env Γ (liftT (lit 1) (krT (lamE D b) (packSt γ σk σr σv sh)) k =ₒ krT (lamE D b) (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (efr : Thm env Γ (liftT (lit 1) (rzT (lamE D b) (packSt γ σk σr σv sh)) k =ₒ rzT (lamE D b) (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (efv : Thm env Γ (krLevelT (lamE D b) (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) =ₒ krLevelT (lamE D b) (packSt γ σk σr σv sh)))
    (eak : Thm env Γ (liftT (lit 1) (krT a (packSt γ σk σr σv sh)) k =ₒ krT a (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (eav : Thm env Γ (krLevelT a (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) =ₒ krLevelT a (packSt γ σk σr σv sh))) :
    Thm env Γ (Lift1Goal (appE (lamE D b) a) γ σk σr σv sh k) := by
  ohave hsm1 : (isLargeBetaT D a (stγ (packSt γ σk σr σv sh)) =ₒ zero) := by orw_ [stγ_pack]; exact hsm
  ohave hsm2 : (isLargeBetaT D a (stγ (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))) =ₒ zero) := by orw_ [stγ_pack]; exact hsm
  have hL := krRzT_app_lam_normal hD hb ha (packStTy hγ hσk hσr hσv hsh) hsm1
  dsimp only at hL; orw_ [stγ_pack] at hL
  have hR := krRzT_app_lam_normal hD hb ha (packStTy hγ (by otype : Tm env Γ (liftListT (lit 1) k σk)) (by otype : Tm env Γ (liftListT (lit 1) k σr)) hσv (STy hsh)) hsm2
  dsimp only at hR; orw_ [stγ_pack] at hR
  exact liftT1_app_normal (by otype) ha hγ hσk hσr hσv hsh hk efk efr efv eak eav hL hR

private theorem liftT1_app_largeBeta_step {D b a γ σk σr σv sh k : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (hk : Tm env Γ k)
    (hlg : Thm env Γ (zero <ₒ isLargeBetaT D a γ))
    (ihak : Thm env Γ (liftT (lit 1) (krT a (packSt γ σk σr σv sh)) k =ₒ krT a (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (ihar : Thm env Γ (liftT (lit 1) (rzT a (packSt γ σk σr σv sh)) k =ₒ rzT a (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (ihav : Thm env Γ (krLevelT a (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) =ₒ krLevelT a (packSt γ σk σr σv sh)))
    (ihb : Thm env Γ (Lift1Goal b
      (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair (krT a (packSt γ σk σr σv sh)) σk))
      (S (pair (rzT a (packSt γ σk σr σv sh)) σr))
      (S (pair (krLevelT a (packSt γ σk σr σv sh)) σv)) sh k)) :
    Thm env Γ (Lift1Goal (appE (lamE D b) a) γ σk σr σv sh k) := by
  unfold Lift1Goal at ihb ⊢
  ohave hlg1 : (zero <ₒ isLargeBetaT D a (stγ (packSt γ σk σr σv sh))) := by orw_ [stγ_pack]; exact hlg
  ohave hlg2 : (zero <ₒ isLargeBetaT D a (stγ (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)))) := by orw_ [stγ_pack]; exact hlg
  orw_ [liftListT_cons, liftListT_cons, ihak, ihar] at ihb
  have ihbk := Thm.conjE1 (by otype) (by otype) ihb
  have ihbr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihb)
  have ihbv := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihb)
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
  · orw_ [krT_app_largeBeta (hlg := hlg1), krT_app_largeBeta (hlg := hlg2),
      stγ_pack, stK_pack, stR_pack, stV_pack, stSh_pack,
      stγ_pack, stK_pack, stR_pack, stV_pack, stSh_pack, ihav]
    exact ihbk
  · orw_ [rzT_app_largeBeta (hlg := hlg1), rzT_app_largeBeta (hlg := hlg2),
      stγ_pack, stK_pack, stR_pack, stV_pack, stSh_pack,
      stγ_pack, stK_pack, stR_pack, stV_pack, stSh_pack, ihav]
    exact ihbr
  · orw_ [krLevelT_app_largeBeta (hlg := hlg1), krLevelT_app_largeBeta (hlg := hlg2),
      stγ_pack, stK_pack, stR_pack, stV_pack, stSh_pack,
      stγ_pack, stK_pack, stR_pack, stV_pack, stSh_pack, ihav]
    exact ihbv

set_option maxHeartbeats 2400000 in
private theorem liftT1_lam_step {D b γ σk σr σv sh k : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (hk : Tm env Γ k)
    (ihD : Thm env Γ (Lift1Goal D γ σk σr σv sh k))
    (ihb : Thm env Γ (Lift1Goal b
      (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
      (S (pair truePredCode (liftListT (lit 1) zero σr)))
      (S (pair param0Code σv)) (S sh) (S k))) :
    Thm env Γ (Lift1Goal (lamE D b) γ σk σr σv sh k) := by
  unfold Lift1Goal at ihD ihb ⊢
  have hcommk := liftListT_comm (litTy 1) hσk Obj.zeroTy hk (zero_le hk)
  have hcommr := liftListT_comm (litTy 1) hσr Obj.zeroTy hk (zero_le hk)
  have h0lt := zero_lt_succ hk
  orw_ [liftListT_cons, liftListT_cons, liftT_bvarE_lt (hlt := h0lt),
    liftT_truePredCode, ← hcommk, ← hcommr] at ihb
  have ihDk := Thm.conjE1 (by otype) (by otype) ihD
  have ihbk := Thm.conjE1 (by otype) (by otype) ihb
  have ihbr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihb)
  have ihbv := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihb)
  ohave hdom : (liftT (lit 1)
      (ifzT (sub (flevelT D γ) (lit 1)) trueST (krT D (packSt γ σk σr σv sh))) k =ₒ
      ifzT (sub (flevelT D γ) (lit 1)) trueST (krT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)))) := by
    refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT D γ) (lit 1))) (by otype) ?_ ?_
    · ointro_c hz2; orw_ [hz2, ifzT_zero, ifzT_zero, liftT_trueST']
    · ointro_c; ointro_c hS2; olift_c ihDk; orw_ [hS2, ifzT_succ, ifzT_succ]; exact ihDk
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
  · orw_ [krT_lam, krT_lam, stγ_pack, stγ_pack, extSt_pack, extSt_pack]
    refine cases_zero_succ (by otype : Tm env Γ (flevelT b (S (pair (sub (flevelT D γ) (lit 1)) γ)))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, liftT_trueIT']
    · ointro_c; ointro_c hS; olift_c hdom; olift_c ihbk
      orw_ [hS, ifzT_succ, ifzT_succ]; unfold lamE tagT; orw_ [liftT_lam, hdom, ihbk]
  · orw_ [rzT_lam, rzT_lam, stγ_pack, stγ_pack, extSt_pack, extSt_pack]
    refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT b (S (pair (sub (flevelT D γ) (lit 1)) γ))) (lit 1))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, liftT_truePredCode]
    · ointro_c; ointro_c hS; olift_c hdom; olift_c ihbr
      orw_ [hS, ifzT_succ, ifzT_succ]; unfold lamE tagT; orw_ [liftT_lam, hdom, ihbr]
  · orw_ [krLevelT_lam, krLevelT_lam, stγ_pack, stγ_pack, extSt_pack, extSt_pack, ihbv]

private theorem liftT1_pi_kr_prop {D B γ σk σr σv sh k : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (hk : Tm env Γ k)
    (ihDk : Thm env Γ (liftT (lit 1) (krT D (packSt γ σk σr σv sh)) k =ₒ
      krT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (ihDr : Thm env Γ (liftT (lit 1) (rzT D (packSt γ σk σr σv sh)) k =ₒ
      rzT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (ihBk : Thm env Γ (liftT (lit 1) (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
      (S (pair param0Code σv)) (S sh))) (S k) =ₒ
      krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (liftListT (lit 1) k σk))))
        (S (pair truePredCode (liftListT (lit 1) zero (liftListT (lit 1) k σr))))
        (S (pair param0Code σv)) (S (S sh))))) :
    Thm env Γ (liftT (lit 1) (ifzT (sub (flevelT D γ) (lit 1))
      (krPiPropSmallT (krT D (packSt γ σk σr σv sh)) (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
        (S (pair param0Code σv)) (S sh))))
      (krPiPropLargeT (krT D (packSt γ σk σr σv sh)) (rzT D (packSt γ σk σr σv sh))
        (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
          (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
          (S (pair param0Code σv)) (S sh))))) k =ₒ
      ifzT (sub (flevelT D γ) (lit 1))
        (krPiPropSmallT (krT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)))
          (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero (liftListT (lit 1) k σk))))
            (S (pair truePredCode (liftListT (lit 1) zero (liftListT (lit 1) k σr))))
            (S (pair param0Code σv)) (S (S sh)))))
        (krPiPropLargeT (krT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)))
          (rzT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)))
          (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero (liftListT (lit 1) k σk))))
            (S (pair truePredCode (liftListT (lit 1) zero (liftListT (lit 1) k σr))))
            (S (pair param0Code σv)) (S (S sh)))))) := by
  refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT D γ) (lit 1))) (by otype) ?_ ?_
  · ointro_c hzk; olift_c ihDk; olift_c ihBk
    orw_ [hzk] at ihBk
    orw_ [hzk, ifzT_zero, ifzT_zero, liftT1_krPiPropSmallT, ihDk, ihBk]
  · ointro_c; ointro_c hSk; olift_c ihDk; olift_c ihDr; olift_c ihBk
    orw_ [hSk] at ihBk
    orw_ [hSk, ifzT_succ, ifzT_succ, liftT1_krPiPropLargeT, ihDk, ihDr, ihBk]

private theorem liftT1_pi_kr_type {D B γ σk σr σv sh k : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (hk : Tm env Γ k)
    (ihDk : Thm env Γ (liftT (lit 1) (krT D (packSt γ σk σr σv sh)) k =ₒ
      krT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (ihBk : Thm env Γ (liftT (lit 1) (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
      (S (pair param0Code σv)) (S sh))) (S k) =ₒ
      krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (liftListT (lit 1) k σk))))
        (S (pair truePredCode (liftListT (lit 1) zero (liftListT (lit 1) k σr))))
        (S (pair param0Code σv)) (S (S sh))))) :
    Thm env Γ (liftT (lit 1) (piE (ifzT (sub (flevelT D γ) (lit 1)) trueST (krT D (packSt γ σk σr σv sh)))
      (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
        (S (pair param0Code σv)) (S sh)))) k =ₒ
      piE (ifzT (sub (flevelT D γ) (lit 1)) trueST (krT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
        (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
          (S (pair (bvarE zero) (liftListT (lit 1) zero (liftListT (lit 1) k σk))))
          (S (pair truePredCode (liftListT (lit 1) zero (liftListT (lit 1) k σr))))
          (S (pair param0Code σv)) (S (S sh))))) := by
  unfold piE tagT; orw_ [liftT_forallE, ihBk]
  refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT D γ) (lit 1))) (by otype) ?_ ?_
  · ointro_c hzk; orw_ [hzk, ifzT_zero, ifzT_zero, liftT_trueST']
  · ointro_c; ointro_c hSk; olift_c ihDk; orw_ [hSk, ifzT_succ, ifzT_succ, ihDk]

private theorem liftT1_pi_rz_pos {D B γ σk σr σv sh k : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (hk : Tm env Γ k)
    (ihDk : Thm env Γ (liftT (lit 1) (krT D (packSt γ σk σr σv sh)) k =ₒ
      krT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (ihDr : Thm env Γ (liftT (lit 1) (rzT D (packSt γ σk σr σv sh)) k =ₒ
      rzT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (ihBk : Thm env Γ (liftT (lit 1) (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
      (S (pair param0Code σv)) (S sh))) (S k) =ₒ
      krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (liftListT (lit 1) k σk))))
        (S (pair truePredCode (liftListT (lit 1) zero (liftListT (lit 1) k σr))))
        (S (pair param0Code σv)) (S (S sh)))))
    (ihBr : Thm env Γ (liftT (lit 1) (rzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
      (S (pair param0Code σv)) (S sh))) (S k) =ₒ
      rzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (liftListT (lit 1) k σk))))
        (S (pair truePredCode (liftListT (lit 1) zero (liftListT (lit 1) k σr))))
        (S (pair param0Code σv)) (S (S sh))))) :
    Thm env Γ (liftT (lit 1) (ifzT (sub (flevelT D γ) (lit 1))
      (rzPiSmallT (krT D (packSt γ σk σr σv sh))
        (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
          (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
          (S (pair param0Code σv)) (S sh)))
        (rzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
          (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
          (S (pair param0Code σv)) (S sh))))
      (rzPiLargeT (krT D (packSt γ σk σr σv sh)) (rzT D (packSt γ σk σr σv sh))
        (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
          (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
          (S (pair param0Code σv)) (S sh)))
        (rzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
          (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
          (S (pair param0Code σv)) (S sh))))) k =ₒ
      ifzT (sub (flevelT D γ) (lit 1))
        (rzPiSmallT (krT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)))
          (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero (liftListT (lit 1) k σk))))
            (S (pair truePredCode (liftListT (lit 1) zero (liftListT (lit 1) k σr))))
            (S (pair param0Code σv)) (S (S sh))))
          (rzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero (liftListT (lit 1) k σk))))
            (S (pair truePredCode (liftListT (lit 1) zero (liftListT (lit 1) k σr))))
            (S (pair param0Code σv)) (S (S sh)))))
        (rzPiLargeT (krT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)))
          (rzT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)))
          (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero (liftListT (lit 1) k σk))))
            (S (pair truePredCode (liftListT (lit 1) zero (liftListT (lit 1) k σr))))
            (S (pair param0Code σv)) (S (S sh))))
          (rzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero (liftListT (lit 1) k σk))))
            (S (pair truePredCode (liftListT (lit 1) zero (liftListT (lit 1) k σr))))
            (S (pair param0Code σv)) (S (S sh)))))) := by
  refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT D γ) (lit 1))) (by otype) ?_ ?_
  · ointro_c hzk; olift_c ihDk; olift_c ihBk; olift_c ihBr
    orw_ [hzk] at ihBk; orw_ [hzk] at ihBr
    orw_ [hzk, ifzT_zero, ifzT_zero, liftT1_rzPiSmallT, ihDk, ihBk, ihBr]
  · ointro_c; ointro_c hSk; olift_c ihDk; olift_c ihDr; olift_c ihBk; olift_c ihBr
    orw_ [hSk] at ihBk; orw_ [hSk] at ihBr
    orw_ [hSk, ifzT_succ, ifzT_succ, liftT1_rzPiLargeT, ihDk, ihDr, ihBk, ihBr]

private theorem liftT1_ifz {n a b a' b' k : VExpr}
    (hn : Tm env Γ n) (ha : Tm env Γ a) (hb : Tm env Γ b)
    (ha' : Tm env Γ a') (hb' : Tm env Γ b') (hk : Tm env Γ k)
    (h0 : Thm env Γ (liftT (lit 1) a k =ₒ a'))
    (h1 : Thm env Γ (liftT (lit 1) b k =ₒ b')) :
    Thm env Γ (liftT (lit 1) (ifzT n a b) k =ₒ ifzT n a' b') := by
  refine cases_zero_succ hn (by otype) ?_ ?_
  · ointro_c hz; olift_c h0; orw_ [hz, ifzT_zero, ifzT_zero]; exact h0
  · ointro_c; ointro_c hS; olift_c h1; orw_ [hS, ifzT_succ, ifzT_succ]; exact h1

private theorem liftT1_ifz_ifz {n m a b c a' b' c' k : VExpr}
    (hn : Tm env Γ n) (hm : Tm env Γ m) (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c)
    (ha' : Tm env Γ a') (hb' : Tm env Γ b') (hc' : Tm env Γ c') (hk : Tm env Γ k)
    (h0 : Thm env Γ (liftT (lit 1) a k =ₒ a'))
    (h1 : Thm env Γ (liftT (lit 1) b k =ₒ b'))
    (h2 : Thm env Γ (liftT (lit 1) c k =ₒ c')) :
    Thm env Γ (liftT (lit 1) (ifzT n a (ifzT m b c)) k =ₒ ifzT n a' (ifzT m b' c')) :=
  liftT1_ifz hn ha (by otype) ha' (by otype) hk h0 (liftT1_ifz hm hb hc hb' hc' hk h1 h2)

private theorem liftT1_pi_kr {D B γ σk σr σv sh k : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (hk : Tm env Γ k)
    (ihDk : Thm env Γ (liftT (lit 1) (krT D (packSt γ σk σr σv sh)) k =ₒ
      krT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (ihDr : Thm env Γ (liftT (lit 1) (rzT D (packSt γ σk σr σv sh)) k =ₒ
      rzT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (ihBk : Thm env Γ (liftT (lit 1) (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
        (S (pair truePredCode (liftListT (lit 1) zero σr)))
        (S (pair param0Code σv)) (S sh))) (S k) =ₒ
      krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (liftListT (lit 1) k σk))))
        (S (pair truePredCode (liftListT (lit 1) zero (liftListT (lit 1) k σr))))
        (S (pair param0Code σv)) (S (S sh))))) :
    Thm env Γ (liftT (lit 1) (krT (piE D B) (packSt γ σk σr σv sh)) k =ₒ
      krT (piE D B) (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))) := by
  have hprop := liftT1_pi_kr_prop hD hB hγ hσk hσr hσv hsh hk ihDk ihDr ihBk
  have htype := liftT1_pi_kr_type hD hB hγ hσk hσr hσv hsh hk ihDk ihBk
  orw_ [krT_pi, krT_pi, stγ_pack, stγ_pack, extSt_pack, extSt_pack]
  exact liftT1_ifz_ifz (by otype) (by otype) (by otype) (by otype) (by otype)
    (by otype) (by otype) (by otype) hk (liftT_trueIT' (litTy 1) hk) hprop htype

private theorem liftT1_pi_rz {D B γ σk σr σv sh k : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (hk : Tm env Γ k)
    (ihDk : Thm env Γ (liftT (lit 1) (krT D (packSt γ σk σr σv sh)) k =ₒ
      krT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (ihDr : Thm env Γ (liftT (lit 1) (rzT D (packSt γ σk σr σv sh)) k =ₒ
      rzT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))))
    (ihBk : Thm env Γ (liftT (lit 1) (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
        (S (pair truePredCode (liftListT (lit 1) zero σr)))
        (S (pair param0Code σv)) (S sh))) (S k) =ₒ
      krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (liftListT (lit 1) k σk))))
        (S (pair truePredCode (liftListT (lit 1) zero (liftListT (lit 1) k σr))))
        (S (pair param0Code σv)) (S (S sh)))))
    (ihBr : Thm env Γ (liftT (lit 1) (rzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
        (S (pair truePredCode (liftListT (lit 1) zero σr)))
        (S (pair param0Code σv)) (S sh))) (S k) =ₒ
      rzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (liftListT (lit 1) k σk))))
        (S (pair truePredCode (liftListT (lit 1) zero (liftListT (lit 1) k σr))))
        (S (pair param0Code σv)) (S (S sh))))) :
    Thm env Γ (liftT (lit 1) (rzT (piE D B) (packSt γ σk σr σv sh)) k =ₒ
      rzT (piE D B) (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh))) := by
  have hrzp := liftT1_pi_rz_pos hD hB hγ hσk hσr hσv hsh hk ihDk ihDr ihBk ihBr
  orw_ [rzT_pi, rzT_pi, stγ_pack, stγ_pack, extSt_pack, extSt_pack]
  exact liftT1_ifz (by otype) (by otype) (by otype) (by otype) (by otype) hk (liftT_truePredCode (litTy 1) hk) hrzp

private theorem liftT1_pi_lvl {D B γ σk σr σv sh k : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (hk : Tm env Γ k)
    (ihDv : Thm env Γ (krLevelT D (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) =ₒ
      krLevelT D (packSt γ σk σr σv sh)))
    (ihBv : Thm env Γ (krLevelT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (liftListT (lit 1) k σk))))
        (S (pair truePredCode (liftListT (lit 1) zero (liftListT (lit 1) k σr))))
        (S (pair param0Code σv)) (S (S sh))) =ₒ
      krLevelT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
        (S (pair truePredCode (liftListT (lit 1) zero σr)))
        (S (pair param0Code σv)) (S sh)))) :
    Thm env Γ (krLevelT (piE D B) (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) =ₒ
      krLevelT (piE D B) (packSt γ σk σr σv sh)) := by
  orw_ [krLevelT_pi, krLevelT_pi, stγ_pack, stγ_pack, extSt_pack, extSt_pack, ihDv, ihBv]

private theorem liftT1_pi_step {D B γ σk σr σv sh k : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (hk : Tm env Γ k)
    (ihD : Thm env Γ (Lift1Goal D γ σk σr σv sh k))
    (ihB : Thm env Γ (Lift1Goal B
      (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
      (S (pair truePredCode (liftListT (lit 1) zero σr)))
      (S (pair param0Code σv)) (S sh) (S k))) :
    Thm env Γ (Lift1Goal (piE D B) γ σk σr σv sh k) := by
  unfold Lift1Goal at ihD ihB ⊢
  have hcommk := liftListT_comm (litTy 1) hσk Obj.zeroTy hk (zero_le hk)
  have hcommr := liftListT_comm (litTy 1) hσr Obj.zeroTy hk (zero_le hk)
  have h0lt := zero_lt_succ hk
  orw_ [liftListT_cons, liftListT_cons, liftT_bvarE_lt (hlt := h0lt),
    liftT_truePredCode, ← hcommk, ← hcommr] at ihB
  have ihDk := Thm.conjE1 (by otype) (by otype) ihD
  have ihDr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihD)
  have ihDv := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihD)
  have ihBk := Thm.conjE1 (by otype) (by otype) ihB
  have ihBr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihB)
  have ihBv := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihB)
  exact Thm.conjI (by otype) (by otype) (liftT1_pi_kr hD hB hγ hσk hσr hσv hsh hk ihDk ihDr ihBk)
    (Thm.conjI (by otype) (by otype) (liftT1_pi_rz hD hB hγ hσk hσr hσv hsh hk ihDk ihDr ihBk ihBr)
      (liftT1_pi_lvl hD hB hγ hσk hσr hσv hsh hk ihDv ihBv))

private theorem liftT1_proj_step {s i e γ σk σr σv sh k : VExpr}
    (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) (hγ : Tm env Γ γ)
    (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (hk : Tm env Γ k)
    (ihe : Thm env Γ (Lift1Goal e γ σk σr σv sh k)) :
    Thm env Γ (Lift1Goal (projE s i e) γ σk σr σv sh k) := by
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
  · orw_ [krT_proj, krT_proj, liftT_trueIT']
  · orw_ [rzT_proj, rzT_proj, liftT_truePredCode]
  · orw_ [krLevelT_proj, krLevelT_proj, stγ_pack, stγ_pack,
      Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihe)]

theorem liftT1_krRzT_ge_c :
    Thm env [] (∀ₒ e, ∀ₒ γ, ∀ₒ σk, ∀ₒ σr, ∀ₒ σv, ∀ₒ sh, ∀ₒ k, k ≤ₒ sh →ₒ
      liftT (lit 1) (krT e (packSt γ σk σr σv sh)) k =ₒ
        krT e (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) ∧ₒ
      liftT (lit 1) (rzT e (packSt γ σk σr σv sh)) k =ₒ
        rzT e (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) ∧ₒ
      krLevelT e (packSt γ (liftListT (lit 1) k σk) (liftListT (lit 1) k σr) σv (S sh)) =ₒ
        krLevelT e (packSt γ σk σr σv sh)) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c
  ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hle
  -- ctx: 0:hle, 1:k, 2:sh, 3:σv, 4:σr, 5:σk, 6:γ, 7:ih, 8:e
  have hspec := div_mod_spec7 hle (by otype : Tm env _ (.bvar 8))
  have hdiv := Thm.conjE1 (by otype) (by otype) hspec
  have hlt := Thm.conjE2 (by otype) (by otype) hspec
  refine cases_lt7_h (by otype) hlt (by otype)
    (fun h0 => by
      olift_c hdiv; olift_c hle; onorm_c at h0 ⊢
      ohave heq : (.bvar 9 =ₒ bvarE (div 7 (.bvar 9))) := by
        unfold bvarE tagT; orw_ [h0, add_zero] at hdiv; orw_ [add_zero]; exact hdiv
      orw_ [heq]
      exact liftT1_bvar_step (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hle)
    (fun h1 => by
      olift_c hdiv; onorm_c at h1 ⊢
      ohave heq : (.bvar 9 =ₒ sortE (div 7 (.bvar 9))) := by
        unfold sortE tagT; orw_ [h1] at hdiv; exact hdiv
      orw_ [heq]
      exact liftT1_sort_step (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype))
    (fun h2 => by
      olift_c hdiv; onorm_c at h2 ⊢
      ohave heq : (.bvar 9 =ₒ constE (fst (div 7 (.bvar 9))) (snd (div 7 (.bvar 9)))) := by
        unfold constE tagT; orw_ [h2, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 9)))] at hdiv; exact hdiv
      orw_ [heq]
      exact liftT1_const_step (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype))
    (fun h3 => by
      olift_c hdiv; olift_c hle; olift_c ih; onorm_c at h3 ⊢
      ohave heq : (.bvar 9 =ₒ appE (fst (div 7 (.bvar 9))) (snd (div 7 (.bvar 9)))) := by
        unfold appE tagT; orw_ [h3, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 9)))] at hdiv; exact hdiv
      orw_ [heq]
      have hdiv3 := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 9)) h3
      have hlt_f := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv3
      have hlt_a := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv3
      have ihf0 := Thm.allE ih (by otype : Tm env _ (fst (div 7 (.bvar 9)))); onorm_c at ihf0
      have ihf1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihf0.mp hlt_f)
        (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5)))
        (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))
      onorm_c at ihf1; have ihf := ihf1.mp hle
      have iha0 := Thm.allE ih (by otype : Tm env _ (snd (div 7 (.bvar 9)))); onorm_c at iha0
      have iha1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (iha0.mp hlt_a)
        (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5)))
        (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))
      onorm_c at iha1; have iha := iha1.mp hle
      have ihfk := Thm.conjE1 (by otype) (by otype) ihf
      have ihfr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihf)
      have ihfv := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihf)
      have ihak := Thm.conjE1 (by otype) (by otype) iha
      have ihar := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) iha)
      have ihav := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) iha)
      have hspecf := div_mod_spec7 hle (by otype : Tm env _ (fst (div 7 (.bvar 9))))
      have hdivf := Thm.conjE1 (by otype) (by otype) hspecf
      have hltf := Thm.conjE2 (by otype) (by otype) hspecf
      refine cases_lt7_h (by otype) hltf (by otype)
        (fun c0 => by olift_c ihfk; olift_c ihfr; olift_c ihfv; olift_c ihak; olift_c ihav; onorm_c at c0 ⊢; exact liftT1_app_ne4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) ihfk ihfr ihfv ihak ihav (by ointro_c hc; olift_c c0; orw_ [c0] at hc; exact (lit_ne (i := 0) (j := 4) (by decide)).mp hc))
        (fun c1 => by olift_c ihfk; olift_c ihfr; olift_c ihfv; olift_c ihak; olift_c ihav; onorm_c at c1 ⊢; exact liftT1_app_ne4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) ihfk ihfr ihfv ihak ihav (by ointro_c hc; olift_c c1; orw_ [c1] at hc; exact (lit_ne (by decide)).mp hc))
        (fun c2 => by olift_c ihfk; olift_c ihfr; olift_c ihfv; olift_c ihak; olift_c ihav; onorm_c at c2 ⊢; exact liftT1_app_ne4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) ihfk ihfr ihfv ihak ihav (by ointro_c hc; olift_c c2; orw_ [c2] at hc; exact (lit_ne (by decide)).mp hc))
        (fun c3 => by olift_c ihfk; olift_c ihfr; olift_c ihfv; olift_c ihak; olift_c ihav; onorm_c at c3 ⊢; exact liftT1_app_ne4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) ihfk ihfr ihfv ihak ihav (by ointro_c hc; olift_c c3; orw_ [c3] at hc; exact (lit_ne (by decide)).mp hc))
        (fun c4 => by
          olift_c hdivf; olift_c ihfk; olift_c ihfr; olift_c ihfv; olift_c ihak; olift_c ihar; olift_c ihav; olift_c ih; olift_c hlt_f; olift_c hle; onorm_c at c4 ⊢
          ohave hfeq : (fst (div 7 (.bvar 10)) =ₒ lamE (fst (div 7 (fst (div 7 (.bvar 10))))) (snd (div 7 (fst (div 7 (.bvar 10)))))) := by
            unfold lamE tagT; orw_ [c4, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (fst (div 7 (.bvar 10)))))] at hdivf; exact hdivf
          refine cases_zero_succ (by otype : Tm env _ (isLargeBetaT (fst (div 7 (fst (div 7 (.bvar 10))))) (snd (div 7 (.bvar 10))) (.bvar 8))) (by otype) ?_ ?_
          · ointro_c hsm; olift_c hfeq; olift_c ihfk; olift_c ihfr; olift_c ihfv; olift_c ihak; olift_c ihav
            orw_ [hfeq] at ihfk; orw_ [hfeq] at ihfr; orw_ [hfeq] at ihfv; orw_ [hfeq]
            exact liftT1_app_lam_normal_step (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hsm ihfk ihfr ihfv ihak ihav
          · ointro_c; ointro_c hlgS; olift_c hfeq; olift_c ihak; olift_c ihar; olift_c ihav; olift_c ih; olift_c hlt_f; olift_c hle; olift_c c4
            ohave hlg : (zero <ₒ isLargeBetaT (fst (div 7 (fst (div 7 (.bvar 12))))) (snd (div 7 (.bvar 12))) (.bvar 10)) := by
              orw_ [hlgS]; exact zero_lt_succ (by otype)
            have hlt_bf := lt_trans (by otype) (by otype) (by otype)
              (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (tag7_sub_lt (by decide) (by decide) (by otype) c4)) hlt_f
            have ihb0 := Thm.allE ih (by otype : Tm env _ (snd (div 7 (fst (div 7 (.bvar 12)))))); onorm_c at ihb0
            have ihb1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihb0.mp hlt_bf)
              (by otype : Tm env _ (S (pair (sub (flevelT (fst (div 7 (fst (div 7 (.bvar 12))))) (.bvar 10)) (lit 1)) (.bvar 10)))))
              (by otype : Tm env _ (S (pair (krT (snd (div 7 (.bvar 12))) (packSt (.bvar 10) (.bvar 9) (.bvar 8) (.bvar 7) (.bvar 6))) (.bvar 9)))))
              (by otype : Tm env _ (S (pair (rzT (snd (div 7 (.bvar 12))) (packSt (.bvar 10) (.bvar 9) (.bvar 8) (.bvar 7) (.bvar 6))) (.bvar 8)))))
              (by otype : Tm env _ (S (pair (krLevelT (snd (div 7 (.bvar 12))) (packSt (.bvar 10) (.bvar 9) (.bvar 8) (.bvar 7) (.bvar 6))) (.bvar 7)))))
              (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))
            onorm_c at ihb1; have ihb := ihb1.mp hle
            orw_ [hfeq]
            exact liftT1_app_largeBeta_step (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hlg ihak ihar ihav ihb)
        (fun c5 => by olift_c ihfk; olift_c ihfr; olift_c ihfv; olift_c ihak; olift_c ihav; onorm_c at c5 ⊢; exact liftT1_app_ne4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) ihfk ihfr ihfv ihak ihav (by ointro_c hc; olift_c c5; orw_ [c5] at hc; exact (lit_ne (by decide)).mp hc))
        (fun c6 => by olift_c ihfk; olift_c ihfr; olift_c ihfv; olift_c ihak; olift_c ihav; onorm_c at c6 ⊢; exact liftT1_app_ne4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) ihfk ihfr ihfv ihak ihav (by ointro_c hc; olift_c c6; orw_ [c6] at hc; exact (lit_ne (by decide)).mp hc)))
    (fun h4 => by
      olift_c hdiv; olift_c hle; olift_c ih; onorm_c at h4 ⊢
      ohave heq : (.bvar 9 =ₒ lamE (fst (div 7 (.bvar 9))) (snd (div 7 (.bvar 9)))) := by
        unfold lamE tagT; orw_ [h4, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 9)))] at hdiv; exact hdiv
      orw_ [heq]
      have hdiv4 := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 9)) h4
      have hlt_D := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv4
      have hlt_b := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv4
      have ihD0 := Thm.allE ih (by otype : Tm env _ (fst (div 7 (.bvar 9)))); onorm_c at ihD0
      have ihD1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihD0.mp hlt_D)
        (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5)))
        (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))
      onorm_c at ihD1; have ihD := ihD1.mp hle
      have ihb0 := Thm.allE ih (by otype : Tm env _ (snd (div 7 (.bvar 9)))); onorm_c at ihb0
      have ihb1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihb0.mp hlt_b)
        (by otype : Tm env _ (S (pair (sub (flevelT (fst (div 7 (.bvar 9))) (.bvar 7)) (lit 1)) (.bvar 7)))))
        (by otype : Tm env _ (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 6))))))
        (by otype : Tm env _ (S (pair truePredCode (liftListT (lit 1) zero (.bvar 5))))))
        (by otype : Tm env _ (S (pair param0Code (.bvar 4)))))
        (STy (by otype : Tm env _ (.bvar 3)))) (STy (by otype : Tm env _ (.bvar 2)))
      onorm_c at ihb1; have ihb := ihb1.mp (succ_le_succ (by otype) (by otype) hle)
      exact liftT1_lam_step (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) ihD ihb)
    (fun h5 => by
      olift_c hdiv; olift_c hle; olift_c ih; onorm_c at h5 ⊢
      ohave heq : (.bvar 9 =ₒ piE (fst (div 7 (.bvar 9))) (snd (div 7 (.bvar 9)))) := by
        unfold piE tagT; orw_ [h5, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 9)))] at hdiv; exact hdiv
      orw_ [heq]
      have hdiv5 := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 9)) h5
      have hlt_D := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv5
      have hlt_B := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv5
      have ihD0 := Thm.allE ih (by otype : Tm env _ (fst (div 7 (.bvar 9)))); onorm_c at ihD0
      have ihD1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihD0.mp hlt_D)
        (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5)))
        (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))
      onorm_c at ihD1; have ihD := ihD1.mp hle
      have ihB0 := Thm.allE ih (by otype : Tm env _ (snd (div 7 (.bvar 9)))); onorm_c at ihB0
      have ihB1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihB0.mp hlt_B)
        (by otype : Tm env _ (S (pair (sub (flevelT (fst (div 7 (.bvar 9))) (.bvar 7)) (lit 1)) (.bvar 7)))))
        (by otype : Tm env _ (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 6))))))
        (by otype : Tm env _ (S (pair truePredCode (liftListT (lit 1) zero (.bvar 5))))))
        (by otype : Tm env _ (S (pair param0Code (.bvar 4)))))
        (STy (by otype : Tm env _ (.bvar 3)))) (STy (by otype : Tm env _ (.bvar 2)))
      onorm_c at ihB1; have ihB := ihB1.mp (succ_le_succ (by otype) (by otype) hle)
      exact liftT1_pi_step (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) ihD ihB)
    (fun h6 => by
      olift_c hdiv; olift_c hle; olift_c ih; onorm_c at h6 ⊢
      ohave heq : (.bvar 9 =ₒ projE (fst (div 7 (.bvar 9))) (fst (snd (div 7 (.bvar 9)))) (snd (snd (div 7 (.bvar 9))))) := by
        unfold projE tagT
        orw_ [h6, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 9))),
          ← Obj.pair_fst_snd (by otype : Tm env _ (snd (div 7 (.bvar 9))))] at hdiv; exact hdiv
      orw_ [heq]
      have hlt_e := lt_of_le_of_lt (by otype) (by otype) (by otype : Tm env _ (.bvar 9))
        (le_trans (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (Obj.snd_le (by otype)))
        (tag7_sub_lt (by decide) (by decide) (by otype) h6)
      have ihe0 := Thm.allE ih (by otype : Tm env _ (snd (snd (div 7 (.bvar 9))))); onorm_c at ihe0
      have ihe1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihe0.mp hlt_e)
        (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5)))
        (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))
      onorm_c at ihe1; have ihe := ihe1.mp hle
      exact liftT1_proj_step (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) ihe)

theorem liftT1_krT {e γ σk σr σv sh : VExpr}
    (he : Tm env Γ e) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) :
    Thm env Γ (liftT (lit 1) (krT e (packSt γ σk σr σv sh)) zero =ₒ
      krT e (packSt γ (liftListT (lit 1) zero σk) (liftListT (lit 1) zero σr) σv (S sh))) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (liftT1_krRzT_ge_c (env := env)).weak0 he) hγ) hσk) hσr) hσv) hsh) Obj.zeroTy
  onorm_c at s; exact Thm.conjE1 (by otype) (by otype) (s.mp (zero_le hsh))

theorem liftT1_rzT {e γ σk σr σv sh : VExpr}
    (he : Tm env Γ e) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) :
    Thm env Γ (liftT (lit 1) (rzT e (packSt γ σk σr σv sh)) zero =ₒ
      rzT e (packSt γ (liftListT (lit 1) zero σk) (liftListT (lit 1) zero σr) σv (S sh))) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (liftT1_krRzT_ge_c (env := env)).weak0 he) hγ) hσk) hσr) hσv) hsh) Obj.zeroTy
  onorm_c at s; exact Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (s.mp (zero_le hsh)))

theorem liftT1_krLevelT {e γ σk σr σv sh : VExpr}
    (he : Tm env Γ e) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) :
    Thm env Γ (krLevelT e (packSt γ (liftListT (lit 1) zero σk) (liftListT (lit 1) zero σr) σv (S sh)) =ₒ
      krLevelT e (packSt γ σk σr σv sh)) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (liftT1_krRzT_ge_c (env := env)).weak0 he) hγ) hσk) hσr) hσv) hsh) Obj.zeroTy
  onorm_c at s; exact Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (s.mp (zero_le hsh)))

/-! ### Part 4: Target `instT` commutation (`instT_krRzT_ge_c`, `instT0_*_ext`) -/

private noncomputable abbrev InstGoal (e γ σk σr σv sh t k : VExpr) : VExpr :=
  instT (krT e (packSt γ σk σr σv (S sh))) t k =ₒ
    krT e (packSt γ (instListT t k σk) (instListT t k σr) σv sh) ∧ₒ
  instT (rzT e (packSt γ σk σr σv (S sh))) t k =ₒ
    rzT e (packSt γ (instListT t k σk) (instListT t k σr) σv sh) ∧ₒ
  krLevelT e (packSt γ (instListT t k σk) (instListT t k σr) σv sh) =ₒ
    krLevelT e (packSt γ σk σr σv (S sh))

private theorem instT_bvar_step {i γ σk σr σv sh t k : VExpr}
    (hi : Tm env Γ i) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (hle : Thm env Γ (k ≤ₒ sh)) :
    Thm env Γ (InstGoal (bvarE i) γ σk σr σv sh t k) := by
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
  · orw_ [krT_bvar, krT_bvar, stγ_pack, stγ_pack, stK_pack, stK_pack, stSh_pack, stSh_pack]
    refine cases_zero_succ (by otype : Tm env Γ (nthLvlT i γ)) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, instT_trueIT']
    · ointro_c; ointro_c hS; olift_c hle
      orw_ [hS, ifzT_succ, ifzT_succ, instT_nthBvarT_ge (hle := hle)]
  · orw_ [rzT_bvar, rzT_bvar, stγ_pack, stγ_pack, stR_pack, stR_pack]
    refine cases_zero_succ (by otype : Tm env Γ (sub (nthLvlT i γ) (lit 1))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, instT_truePredCode]
    · ointro_c; ointro_c hS
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
      have hnth := nthExprT_instListT (by otype : Tm env Γc i.lift.lift) (by otype : Tm env Γc σr.lift.lift)
        (by otype : Tm env Γc t.lift.lift) (by otype : Tm env Γc k.lift.lift) truePredCodeTy
      orw_ [instT_truePredCode] at hnth
      orw_ [hS, ifzT_succ, ifzT_succ, ← hnth]
  · orw_ [krLevelT_bvar, krLevelT_bvar, stγ_pack, stγ_pack, stV_pack, stV_pack]

private theorem instT_sort_step {l γ σk σr σv sh t k : VExpr}
    (hl : Tm env Γ l) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t) (hk : Tm env Γ k) :
    Thm env Γ (InstGoal (sortE l) γ σk σr σv sh t k) := by
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
  · orw_ [krT_sort, krT_sort]
    refine cases_zero_succ (by otype : Tm env Γ (sub (levT l) (lit 1))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, instT_predTyCode]
    · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]; unfold sortE tagT; exact instT_sort param0CodeTy (by otype) (by otype)
  · orw_ [rzT_sort, rzT_sort]
    unfold lamE tagT; orw_ [instT_lam, instT_predTyCode, instT_truePredCode]
  · orw_ [krLevelT_sort, krLevelT_sort]

private theorem instT_const_step {c ls γ σk σr σv sh t k : VExpr}
    (hc : Tm env Γ c) (hls : Tm env Γ ls) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t) (hk : Tm env Γ k) :
    Thm env Γ (InstGoal (constE c ls) γ σk σr σv sh t k) := by
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
  · orw_ [krT_const, krT_const, stγ_pack, stγ_pack]
    refine cases_zero_succ (by otype : Tm env Γ (flevelT (constE c ls) γ)) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, instT_trueIT']
    · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]
      refine cases_zero_succ (by otype : Tm env _ (eqzT c.lift.lift (numT (encName ``Nat.rec)))) (by otype) ?_ ?_
      · ointro_c hz; orw_ [hz, ifzT_zero, instT_recConstT]
      · ointro_c; ointro_c hS2; orw_ [hS2, ifzT_succ]; unfold constE tagT; exact instT_const (by otype) (by otype) (by otype)
  · orw_ [rzT_const, rzT_const]
    refine cases_zero_succ (by otype : Tm env Γ (eqzT c (numT (encName ``Nat)))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, instT_rzNatCode]
    · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ, instT_truePredCode]
  · orw_ [krLevelT_const, krLevelT_const, stγ_pack, stγ_pack]

private theorem instT_app_normal {f a γ σk σr σv sh t k : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (hwf : Thm env Γ (∀ₒ v, instL1T t.lift v =ₒ t.lift))
    (efk : Thm env Γ (instT (krT f (packSt γ σk σr σv (S sh))) t k =ₒ krT f (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (efr : Thm env Γ (instT (rzT f (packSt γ σk σr σv (S sh))) t k =ₒ rzT f (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (efv : Thm env Γ (krLevelT f (packSt γ (instListT t k σk) (instListT t k σr) σv sh) =ₒ krLevelT f (packSt γ σk σr σv (S sh))))
    (eak : Thm env Γ (instT (krT a (packSt γ σk σr σv (S sh))) t k =ₒ krT a (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (eav : Thm env Γ (krLevelT a (packSt γ (instListT t k σk) (instListT t k σr) σv sh) =ₒ krLevelT a (packSt γ σk σr σv (S sh))))
    (hL : Thm env Γ (krRzT (appE f a) (packSt γ σk σr σv (S sh)) =ₒ
      ifzT (flevelT f γ) (pair (pair trueIT truePredCode) param0Code)
        (pair (pair (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT (krT f (packSt γ σk σr σv (S sh))) (krLevelT a (packSt γ σk σr σv (S sh))) (krT a (packSt γ σk σr σv (S sh)))) (appE (krT f (packSt γ σk σr σv (S sh))) (krT a (packSt γ σk σr σv (S sh)))))
                    (ifzT (sub (flevelT f γ) (lit 1)) truePredCode (appE (rzT f (packSt γ σk σr σv (S sh))) (krT a (packSt γ σk σr σv (S sh))))))
              (ifzT (sub (flevelT f γ) (lit 1)) param0Code (krLevelT f (packSt γ σk σr σv (S sh)))))))
    (hR : Thm env Γ (krRzT (appE f a) (packSt γ (instListT t k σk) (instListT t k σr) σv sh) =ₒ
      ifzT (flevelT f γ) (pair (pair trueIT truePredCode) param0Code)
        (pair (pair (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT (krT f (packSt γ (instListT t k σk) (instListT t k σr) σv sh)) (krLevelT a (packSt γ (instListT t k σk) (instListT t k σr) σv sh)) (krT a (packSt γ (instListT t k σk) (instListT t k σr) σv sh))) (appE (krT f (packSt γ (instListT t k σk) (instListT t k σr) σv sh)) (krT a (packSt γ (instListT t k σk) (instListT t k σr) σv sh))))
                    (ifzT (sub (flevelT f γ) (lit 1)) truePredCode (appE (rzT f (packSt γ (instListT t k σk) (instListT t k σr) σv sh)) (krT a (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))))
              (ifzT (sub (flevelT f γ) (lit 1)) param0Code (krLevelT f (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))))) :
    Thm env Γ (InstGoal (appE f a) γ σk σr σv sh t k) := by
  have hLk := krT_of_krRzT_app_norm hf ha (packStTy hγ hσk hσr hσv (STy hsh)) hγ hL
  have hLr := rzT_of_krRzT_app_norm hf ha (packStTy hγ hσk hσr hσv (STy hsh)) hγ hL
  have hLv := krLevelT_of_krRzT_app_norm hf ha (packStTy hγ hσk hσr hσv (STy hsh)) hγ hL
  have hst' : Tm env Γ (packSt γ (instListT t k σk) (instListT t k σr) σv sh) :=
    packStTy hγ (by otype : Tm env Γ (instListT t k σk)) (by otype : Tm env Γ (instListT t k σr)) hσv hsh
  have hRk := krT_of_krRzT_app_norm hf ha hst' hγ hR
  have hRr := rzT_of_krRzT_app_norm hf ha hst' hγ hR
  have hRv := krLevelT_of_krRzT_app_norm hf ha hst' hγ hR
  refine cases_zero_succ (by otype : Tm env Γ (flevelT f γ)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hLk; olift_c hLr; olift_c hLv; olift_c hRk; olift_c hRr; olift_c hRv
    refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
    · orw_ [hLk, hRk, hz, ifzT_zero, ifzT_zero, instT_trueIT']
    · orw_ [hLr, hRr, hz, ifzT_zero, ifzT_zero, instT_truePredCode]
    · orw_ [hLv, hRv, hz, ifzT_zero, ifzT_zero]
  · ointro_c; ointro_c hS; olift_c hLk; olift_c hLr; olift_c hLv; olift_c hRk; olift_c hRr; olift_c hRv
    olift_c hwf; olift_c efk; olift_c efr; olift_c efv; olift_c eak; olift_c eav
    refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
    · orw_ [hLk, hRk, hS, ifzT_succ, ifzT_succ]
      refine cases_zero_succ (by otype : Tm env _ (sub (lit 2) (flevelT a.lift.lift γ.lift.lift))) (by otype) ?_ ?_
      · ointro_c hz2; olift_c hwf; olift_c efk; olift_c eav; olift_c eak
        orw_ [hz2, ifzT_zero, ifzT_zero, instT_applyLargeT (hwf := hwf), efk, eav, eak]
      · ointro_c; ointro_c hS2; olift_c efk; olift_c eak
        orw_ [hS2, ifzT_succ, ifzT_succ]; unfold appE tagT; orw_ [instT_app, efk, eak]
    · orw_ [hLr, hRr, hS, ifzT_succ, ifzT_succ, sub_one_succ]
      refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
      · ointro_c hz1; orw_ [hz1, ifzT_zero, ifzT_zero, instT_truePredCode]
      · ointro_c; ointro_c hS1; olift_c efr; olift_c eak
        orw_ [hS1, ifzT_succ, ifzT_succ]; unfold appE tagT; orw_ [instT_app, efr, eak]
    · orw_ [hLv, hRv, hS, ifzT_succ, ifzT_succ, efv]

private theorem instT_app_ne4 {f a γ σk σr σv sh t k : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (hwf : Thm env Γ (∀ₒ v, instL1T t.lift v =ₒ t.lift))
    (efk : Thm env Γ (instT (krT f (packSt γ σk σr σv (S sh))) t k =ₒ krT f (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (efr : Thm env Γ (instT (rzT f (packSt γ σk σr σv (S sh))) t k =ₒ rzT f (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (efv : Thm env Γ (krLevelT f (packSt γ (instListT t k σk) (instListT t k σr) σv sh) =ₒ krLevelT f (packSt γ σk σr σv (S sh))))
    (eak : Thm env Γ (instT (krT a (packSt γ σk σr σv (S sh))) t k =ₒ krT a (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (eav : Thm env Γ (krLevelT a (packSt γ (instListT t k σk) (instListT t k σr) σv sh) =ₒ krLevelT a (packSt γ σk σr σv (S sh))))
    (hne : Thm env Γ (¬ₒ (mod 7 f =ₒ lit 4))) :
    Thm env Γ (InstGoal (appE f a) γ σk σr σv sh t k) := by
  have hL := krRzT_app_of_mod_ne4 hf ha (packStTy hγ hσk hσr hσv (STy hsh)) hne
  dsimp only at hL; orw_ [stγ_pack] at hL
  have hR := krRzT_app_of_mod_ne4 hf ha (packStTy hγ (by otype : Tm env Γ (instListT t k σk)) (by otype : Tm env Γ (instListT t k σr)) hσv hsh) hne
  dsimp only at hR; orw_ [stγ_pack] at hR
  exact instT_app_normal hf ha hγ hσk hσr hσv hsh ht hk hwf efk efr efv eak eav hL hR

private theorem instT_app_lam_normal_step {D b a γ σk σr σv sh t k : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (hsm : Thm env Γ (isLargeBetaT D a γ =ₒ zero))
    (hwf : Thm env Γ (∀ₒ v, instL1T t.lift v =ₒ t.lift))
    (efk : Thm env Γ (instT (krT (lamE D b) (packSt γ σk σr σv (S sh))) t k =ₒ krT (lamE D b) (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (efr : Thm env Γ (instT (rzT (lamE D b) (packSt γ σk σr σv (S sh))) t k =ₒ rzT (lamE D b) (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (efv : Thm env Γ (krLevelT (lamE D b) (packSt γ (instListT t k σk) (instListT t k σr) σv sh) =ₒ krLevelT (lamE D b) (packSt γ σk σr σv (S sh))))
    (eak : Thm env Γ (instT (krT a (packSt γ σk σr σv (S sh))) t k =ₒ krT a (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (eav : Thm env Γ (krLevelT a (packSt γ (instListT t k σk) (instListT t k σr) σv sh) =ₒ krLevelT a (packSt γ σk σr σv (S sh)))) :
    Thm env Γ (InstGoal (appE (lamE D b) a) γ σk σr σv sh t k) := by
  ohave hsm1 : (isLargeBetaT D a (stγ (packSt γ σk σr σv (S sh))) =ₒ zero) := by orw_ [stγ_pack]; exact hsm
  ohave hsm2 : (isLargeBetaT D a (stγ (packSt γ (instListT t k σk) (instListT t k σr) σv sh)) =ₒ zero) := by orw_ [stγ_pack]; exact hsm
  have hL := krRzT_app_lam_normal hD hb ha (packStTy hγ hσk hσr hσv (STy hsh)) hsm1
  dsimp only at hL; orw_ [stγ_pack] at hL
  have hR := krRzT_app_lam_normal hD hb ha (packStTy hγ (by otype : Tm env Γ (instListT t k σk)) (by otype : Tm env Γ (instListT t k σr)) hσv hsh) hsm2
  dsimp only at hR; orw_ [stγ_pack] at hR
  exact instT_app_normal (by otype) ha hγ hσk hσr hσv hsh ht hk hwf efk efr efv eak eav hL hR

private theorem instT_app_largeBeta_step {D b a γ σk σr σv sh t k : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (hlg : Thm env Γ (zero <ₒ isLargeBetaT D a γ))
    (ihak : Thm env Γ (instT (krT a (packSt γ σk σr σv (S sh))) t k =ₒ krT a (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (ihar : Thm env Γ (instT (rzT a (packSt γ σk σr σv (S sh))) t k =ₒ rzT a (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (ihav : Thm env Γ (krLevelT a (packSt γ (instListT t k σk) (instListT t k σr) σv sh) =ₒ krLevelT a (packSt γ σk σr σv (S sh))))
    (ihb : Thm env Γ (InstGoal b
      (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair (krT a (packSt γ σk σr σv (S sh))) σk))
      (S (pair (rzT a (packSt γ σk σr σv (S sh))) σr))
      (S (pair (krLevelT a (packSt γ σk σr σv (S sh))) σv)) sh t k)) :
    Thm env Γ (InstGoal (appE (lamE D b) a) γ σk σr σv sh t k) := by
  unfold InstGoal at ihb ⊢
  ohave hlg1 : (zero <ₒ isLargeBetaT D a (stγ (packSt γ σk σr σv (S sh)))) := by orw_ [stγ_pack]; exact hlg
  ohave hlg2 : (zero <ₒ isLargeBetaT D a (stγ (packSt γ (instListT t k σk) (instListT t k σr) σv sh))) := by orw_ [stγ_pack]; exact hlg
  orw_ [instListT_cons, instListT_cons, ihak, ihar] at ihb
  have ihbk := Thm.conjE1 (by otype) (by otype) ihb
  have ihbr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihb)
  have ihbv := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihb)
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
  · orw_ [krT_app_largeBeta (hlg := hlg1), krT_app_largeBeta (hlg := hlg2),
      stγ_pack, stK_pack, stR_pack, stV_pack, stSh_pack,
      stγ_pack, stK_pack, stR_pack, stV_pack, stSh_pack, ihav]
    exact ihbk
  · orw_ [rzT_app_largeBeta (hlg := hlg1), rzT_app_largeBeta (hlg := hlg2),
      stγ_pack, stK_pack, stR_pack, stV_pack, stSh_pack,
      stγ_pack, stK_pack, stR_pack, stV_pack, stSh_pack, ihav]
    exact ihbr
  · orw_ [krLevelT_app_largeBeta (hlg := hlg1), krLevelT_app_largeBeta (hlg := hlg2),
      stγ_pack, stK_pack, stR_pack, stV_pack, stSh_pack,
      stγ_pack, stK_pack, stR_pack, stV_pack, stSh_pack, ihav]
    exact ihbv

set_option maxHeartbeats 2400000 in
private theorem instT_lam_step {D b γ σk σr σv sh t k : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (ihD : Thm env Γ (InstGoal D γ σk σr σv sh t k))
    (ihb : Thm env Γ (InstGoal b
      (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
      (S (pair truePredCode (liftListT (lit 1) zero σr)))
      (S (pair param0Code σv)) (S sh) t (S k))) :
    Thm env Γ (InstGoal (lamE D b) γ σk σr σv sh t k) := by
  unfold InstGoal at ihD ihb ⊢
  have hlok := instListT_liftListT_lo hσk ht Obj.zeroTy hk (zero_le hk)
  have hlor := instListT_liftListT_lo hσr ht Obj.zeroTy hk (zero_le hk)
  have h0lt := zero_lt_succ hk
  orw_ [instListT_cons, instListT_cons, instT_bvarE_lt (hlt := h0lt),
    instT_truePredCode, hlok, hlor] at ihb
  have ihDk := Thm.conjE1 (by otype) (by otype) ihD
  have ihbk := Thm.conjE1 (by otype) (by otype) ihb
  have ihbr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihb)
  have ihbv := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihb)
  ohave hdom : (instT
      (ifzT (sub (flevelT D γ) (lit 1)) trueST (krT D (packSt γ σk σr σv (S sh)))) t k =ₒ
      ifzT (sub (flevelT D γ) (lit 1)) trueST (krT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh))) := by
    refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT D γ) (lit 1))) (by otype) ?_ ?_
    · ointro_c hz2; orw_ [hz2, ifzT_zero, ifzT_zero, instT_trueST']
    · ointro_c; ointro_c hS2; olift_c ihDk; orw_ [hS2, ifzT_succ, ifzT_succ]; exact ihDk
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
  · orw_ [krT_lam, krT_lam, stγ_pack, stγ_pack, extSt_pack, extSt_pack]
    refine cases_zero_succ (by otype : Tm env Γ (flevelT b (S (pair (sub (flevelT D γ) (lit 1)) γ)))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, instT_trueIT']
    · ointro_c; ointro_c hS; olift_c hdom; olift_c ihbk
      orw_ [hS, ifzT_succ, ifzT_succ]; unfold lamE tagT; orw_ [instT_lam, hdom, ihbk]
  · orw_ [rzT_lam, rzT_lam, stγ_pack, stγ_pack, extSt_pack, extSt_pack]
    refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT b (S (pair (sub (flevelT D γ) (lit 1)) γ))) (lit 1))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, instT_truePredCode]
    · ointro_c; ointro_c hS; olift_c hdom; olift_c ihbr
      orw_ [hS, ifzT_succ, ifzT_succ]; unfold lamE tagT; orw_ [instT_lam, hdom, ihbr]
  · orw_ [krLevelT_lam, krLevelT_lam, stγ_pack, stγ_pack, extSt_pack, extSt_pack, ihbv]

private theorem instT_pi_kr_prop {D B γ σk σr σv sh t k : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (ihDk : Thm env Γ (instT (krT D (packSt γ σk σr σv (S sh))) t k =ₒ
      krT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (ihDr : Thm env Γ (instT (rzT D (packSt γ σk σr σv (S sh))) t k =ₒ
      rzT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (ihBk : Thm env Γ (instT (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
      (S (pair param0Code σv)) (S (S sh)))) t (S k) =ₒ
      krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (instListT t k σk))))
        (S (pair truePredCode (liftListT (lit 1) zero (instListT t k σr))))
        (S (pair param0Code σv)) (S sh)))) :
    Thm env Γ (instT (ifzT (sub (flevelT D γ) (lit 1))
      (krPiPropSmallT (krT D (packSt γ σk σr σv (S sh))) (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
        (S (pair param0Code σv)) (S (S sh)))))
      (krPiPropLargeT (krT D (packSt γ σk σr σv (S sh))) (rzT D (packSt γ σk σr σv (S sh)))
        (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
          (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
          (S (pair param0Code σv)) (S (S sh)))))) t k =ₒ
      ifzT (sub (flevelT D γ) (lit 1))
        (krPiPropSmallT (krT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh))
          (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero (instListT t k σk))))
            (S (pair truePredCode (liftListT (lit 1) zero (instListT t k σr))))
            (S (pair param0Code σv)) (S sh))))
        (krPiPropLargeT (krT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh))
          (rzT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh))
          (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero (instListT t k σk))))
            (S (pair truePredCode (liftListT (lit 1) zero (instListT t k σr))))
            (S (pair param0Code σv)) (S sh))))) := by
  refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT D γ) (lit 1))) (by otype) ?_ ?_
  · ointro_c hzk; olift_c ihDk; olift_c ihBk
    orw_ [hzk] at ihBk
    orw_ [hzk, ifzT_zero, ifzT_zero, instT_krPiPropSmallT, ihDk, ihBk]
  · ointro_c; ointro_c hSk; olift_c ihDk; olift_c ihDr; olift_c ihBk
    orw_ [hSk] at ihBk
    orw_ [hSk, ifzT_succ, ifzT_succ, instT_krPiPropLargeT, ihDk, ihDr, ihBk]

private theorem instT_pi_kr_type {D B γ σk σr σv sh t k : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (ihDk : Thm env Γ (instT (krT D (packSt γ σk σr σv (S sh))) t k =ₒ
      krT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (ihBk : Thm env Γ (instT (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
      (S (pair param0Code σv)) (S (S sh)))) t (S k) =ₒ
      krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (instListT t k σk))))
        (S (pair truePredCode (liftListT (lit 1) zero (instListT t k σr))))
        (S (pair param0Code σv)) (S sh)))) :
    Thm env Γ (instT (piE (ifzT (sub (flevelT D γ) (lit 1)) trueST (krT D (packSt γ σk σr σv (S sh))))
      (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
        (S (pair param0Code σv)) (S (S sh))))) t k =ₒ
      piE (ifzT (sub (flevelT D γ) (lit 1)) trueST (krT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
        (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
          (S (pair (bvarE zero) (liftListT (lit 1) zero (instListT t k σk))))
          (S (pair truePredCode (liftListT (lit 1) zero (instListT t k σr))))
          (S (pair param0Code σv)) (S sh)))) := by
  unfold piE tagT; orw_ [instT_forallE, ihBk]
  refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT D γ) (lit 1))) (by otype) ?_ ?_
  · ointro_c hzk; orw_ [hzk, ifzT_zero, ifzT_zero, instT_trueST']
  · ointro_c; ointro_c hSk; olift_c ihDk; orw_ [hSk, ifzT_succ, ifzT_succ, ihDk]

private theorem instT_pi_rz_pos {D B γ σk σr σv sh t k : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (ihDk : Thm env Γ (instT (krT D (packSt γ σk σr σv (S sh))) t k =ₒ
      krT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (ihDr : Thm env Γ (instT (rzT D (packSt γ σk σr σv (S sh))) t k =ₒ
      rzT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (ihBk : Thm env Γ (instT (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
      (S (pair param0Code σv)) (S (S sh)))) t (S k) =ₒ
      krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (instListT t k σk))))
        (S (pair truePredCode (liftListT (lit 1) zero (instListT t k σr))))
        (S (pair param0Code σv)) (S sh))))
    (ihBr : Thm env Γ (instT (rzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
      (S (pair param0Code σv)) (S (S sh)))) t (S k) =ₒ
      rzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (instListT t k σk))))
        (S (pair truePredCode (liftListT (lit 1) zero (instListT t k σr))))
        (S (pair param0Code σv)) (S sh)))) :
    Thm env Γ (instT (ifzT (sub (flevelT D γ) (lit 1))
      (rzPiSmallT (krT D (packSt γ σk σr σv (S sh)))
        (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
          (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
          (S (pair param0Code σv)) (S (S sh))))
        (rzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
          (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
          (S (pair param0Code σv)) (S (S sh)))))
      (rzPiLargeT (krT D (packSt γ σk σr σv (S sh))) (rzT D (packSt γ σk σr σv (S sh)))
        (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
          (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
          (S (pair param0Code σv)) (S (S sh))))
        (rzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
          (S (pair (bvarE zero) (liftListT (lit 1) zero σk))) (S (pair truePredCode (liftListT (lit 1) zero σr)))
          (S (pair param0Code σv)) (S (S sh)))))) t k =ₒ
      ifzT (sub (flevelT D γ) (lit 1))
        (rzPiSmallT (krT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh))
          (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero (instListT t k σk))))
            (S (pair truePredCode (liftListT (lit 1) zero (instListT t k σr))))
            (S (pair param0Code σv)) (S sh)))
          (rzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero (instListT t k σk))))
            (S (pair truePredCode (liftListT (lit 1) zero (instListT t k σr))))
            (S (pair param0Code σv)) (S sh))))
        (rzPiLargeT (krT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh))
          (rzT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh))
          (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero (instListT t k σk))))
            (S (pair truePredCode (liftListT (lit 1) zero (instListT t k σr))))
            (S (pair param0Code σv)) (S sh)))
          (rzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero (instListT t k σk))))
            (S (pair truePredCode (liftListT (lit 1) zero (instListT t k σr))))
            (S (pair param0Code σv)) (S sh))))) := by
  refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT D γ) (lit 1))) (by otype) ?_ ?_
  · ointro_c hzk; olift_c ihDk; olift_c ihBk; olift_c ihBr
    orw_ [hzk] at ihBk; orw_ [hzk] at ihBr
    orw_ [hzk, ifzT_zero, ifzT_zero, instT_rzPiSmallT, ihDk, ihBk, ihBr]
  · ointro_c; ointro_c hSk; olift_c ihDk; olift_c ihDr; olift_c ihBk; olift_c ihBr
    orw_ [hSk] at ihBk; orw_ [hSk] at ihBr
    orw_ [hSk, ifzT_succ, ifzT_succ, instT_rzPiLargeT, ihDk, ihDr, ihBk, ihBr]

private theorem instT_ifz {n a b a' b' t k : VExpr}
    (hn : Tm env Γ n) (ha : Tm env Γ a) (hb : Tm env Γ b)
    (ha' : Tm env Γ a') (hb' : Tm env Γ b') (ht : Tm env Γ t) (hk : Tm env Γ k)
    (h0 : Thm env Γ (instT a t k =ₒ a'))
    (h1 : Thm env Γ (instT b t k =ₒ b')) :
    Thm env Γ (instT (ifzT n a b) t k =ₒ ifzT n a' b') := by
  refine cases_zero_succ hn (by otype) ?_ ?_
  · ointro_c hz; olift_c h0; orw_ [hz, ifzT_zero, ifzT_zero]; exact h0
  · ointro_c; ointro_c hS; olift_c h1; orw_ [hS, ifzT_succ, ifzT_succ]; exact h1

private theorem instT_ifz_ifz {n m a b c a' b' c' t k : VExpr}
    (hn : Tm env Γ n) (hm : Tm env Γ m) (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c)
    (ha' : Tm env Γ a') (hb' : Tm env Γ b') (hc' : Tm env Γ c') (ht : Tm env Γ t) (hk : Tm env Γ k)
    (h0 : Thm env Γ (instT a t k =ₒ a'))
    (h1 : Thm env Γ (instT b t k =ₒ b'))
    (h2 : Thm env Γ (instT c t k =ₒ c')) :
    Thm env Γ (instT (ifzT n a (ifzT m b c)) t k =ₒ ifzT n a' (ifzT m b' c')) :=
  instT_ifz hn ha (by otype) ha' (by otype) ht hk h0 (instT_ifz hm hb hc hb' hc' ht hk h1 h2)

private theorem instT_pi_kr {D B γ σk σr σv sh t k : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (ihDk : Thm env Γ (instT (krT D (packSt γ σk σr σv (S sh))) t k =ₒ
      krT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (ihDr : Thm env Γ (instT (rzT D (packSt γ σk σr σv (S sh))) t k =ₒ
      rzT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (ihBk : Thm env Γ (instT (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
        (S (pair truePredCode (liftListT (lit 1) zero σr)))
        (S (pair param0Code σv)) (S (S sh)))) t (S k) =ₒ
      krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (instListT t k σk))))
        (S (pair truePredCode (liftListT (lit 1) zero (instListT t k σr))))
        (S (pair param0Code σv)) (S sh)))) :
    Thm env Γ (instT (krT (piE D B) (packSt γ σk σr σv (S sh))) t k =ₒ
      krT (piE D B) (packSt γ (instListT t k σk) (instListT t k σr) σv sh)) := by
  have hprop := instT_pi_kr_prop hD hB hγ hσk hσr hσv hsh ht hk ihDk ihDr ihBk
  have htype := instT_pi_kr_type hD hB hγ hσk hσr hσv hsh ht hk ihDk ihBk
  orw_ [krT_pi, krT_pi, stγ_pack, stγ_pack, extSt_pack, extSt_pack]
  exact instT_ifz_ifz (by otype) (by otype) (by otype) (by otype) (by otype)
    (by otype) (by otype) (by otype) ht hk (instT_trueIT' ht hk) hprop htype

private theorem instT_pi_rz {D B γ σk σr σv sh t k : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (ihDk : Thm env Γ (instT (krT D (packSt γ σk σr σv (S sh))) t k =ₒ
      krT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (ihDr : Thm env Γ (instT (rzT D (packSt γ σk σr σv (S sh))) t k =ₒ
      rzT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh)))
    (ihBk : Thm env Γ (instT (krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
        (S (pair truePredCode (liftListT (lit 1) zero σr)))
        (S (pair param0Code σv)) (S (S sh)))) t (S k) =ₒ
      krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (instListT t k σk))))
        (S (pair truePredCode (liftListT (lit 1) zero (instListT t k σr))))
        (S (pair param0Code σv)) (S sh))))
    (ihBr : Thm env Γ (instT (rzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
        (S (pair truePredCode (liftListT (lit 1) zero σr)))
        (S (pair param0Code σv)) (S (S sh)))) t (S k) =ₒ
      rzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (instListT t k σk))))
        (S (pair truePredCode (liftListT (lit 1) zero (instListT t k σr))))
        (S (pair param0Code σv)) (S sh)))) :
    Thm env Γ (instT (rzT (piE D B) (packSt γ σk σr σv (S sh))) t k =ₒ
      rzT (piE D B) (packSt γ (instListT t k σk) (instListT t k σr) σv sh)) := by
  have hrzp := instT_pi_rz_pos hD hB hγ hσk hσr hσv hsh ht hk ihDk ihDr ihBk ihBr
  orw_ [rzT_pi, rzT_pi, stγ_pack, stγ_pack, extSt_pack, extSt_pack]
  exact instT_ifz (by otype) (by otype) (by otype) (by otype) (by otype) ht hk (instT_truePredCode ht hk) hrzp

private theorem instT_pi_lvl {D B γ σk σr σv sh t k : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (ihDv : Thm env Γ (krLevelT D (packSt γ (instListT t k σk) (instListT t k σr) σv sh) =ₒ
      krLevelT D (packSt γ σk σr σv (S sh))))
    (ihBv : Thm env Γ (krLevelT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (instListT t k σk))))
        (S (pair truePredCode (liftListT (lit 1) zero (instListT t k σr))))
        (S (pair param0Code σv)) (S sh)) =ₒ
      krLevelT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
        (S (pair truePredCode (liftListT (lit 1) zero σr)))
        (S (pair param0Code σv)) (S (S sh))))) :
    Thm env Γ (krLevelT (piE D B) (packSt γ (instListT t k σk) (instListT t k σr) σv sh) =ₒ
      krLevelT (piE D B) (packSt γ σk σr σv (S sh))) := by
  orw_ [krLevelT_pi, krLevelT_pi, stγ_pack, stγ_pack, extSt_pack, extSt_pack, ihDv, ihBv]

private theorem instT_pi_step {D B γ σk σr σv sh t k : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (ihD : Thm env Γ (InstGoal D γ σk σr σv sh t k))
    (ihB : Thm env Γ (InstGoal B
      (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
      (S (pair truePredCode (liftListT (lit 1) zero σr)))
      (S (pair param0Code σv)) (S sh) t (S k))) :
    Thm env Γ (InstGoal (piE D B) γ σk σr σv sh t k) := by
  unfold InstGoal at ihD ihB ⊢
  have hlok := instListT_liftListT_lo hσk ht Obj.zeroTy hk (zero_le hk)
  have hlor := instListT_liftListT_lo hσr ht Obj.zeroTy hk (zero_le hk)
  have h0lt := zero_lt_succ hk
  orw_ [instListT_cons, instListT_cons, instT_bvarE_lt (hlt := h0lt),
    instT_truePredCode, hlok, hlor] at ihB
  have ihDk := Thm.conjE1 (by otype) (by otype) ihD
  have ihDr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihD)
  have ihDv := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihD)
  have ihBk := Thm.conjE1 (by otype) (by otype) ihB
  have ihBr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihB)
  have ihBv := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihB)
  exact Thm.conjI (by otype) (by otype) (instT_pi_kr hD hB hγ hσk hσr hσv hsh ht hk ihDk ihDr ihBk)
    (Thm.conjI (by otype) (by otype) (instT_pi_rz hD hB hγ hσk hσr hσv hsh ht hk ihDk ihDr ihBk ihBr)
      (instT_pi_lvl hD hB hγ hσk hσr hσv hsh ht hk ihDv ihBv))

private theorem instT_proj_step {s i e γ σk σr σv sh t k : VExpr}
    (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) (hγ : Tm env Γ γ)
    (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (ht : Tm env Γ t) (hk : Tm env Γ k)
    (ihe : Thm env Γ (InstGoal e γ σk σr σv sh t k)) :
    Thm env Γ (InstGoal (projE s i e) γ σk σr σv sh t k) := by
  refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjI (by otype) (by otype) ?_ ?_)
  · orw_ [krT_proj, krT_proj, instT_trueIT']
  · orw_ [rzT_proj, rzT_proj, instT_truePredCode]
  · orw_ [krLevelT_proj, krLevelT_proj, stγ_pack, stγ_pack,
      Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihe)]

set_option maxHeartbeats 2400000 in
/-- Target `instT` commutation for `krRzT` when `k ≤ sh` and `t` is universe-parameter-free (`∀ v, instL1T t v = t`). -/
theorem instT_krRzT_ge_c :
    Thm env [] (∀ₒ e, ∀ₒ γ, ∀ₒ σk, ∀ₒ σr, ∀ₒ σv, ∀ₒ sh, ∀ₒ t, ∀ₒ k,
      k ≤ₒ sh →ₒ (∀ₒ v, instL1T t v =ₒ t) →ₒ
      instT (krT e (packSt γ σk σr σv (S sh))) t k =ₒ
        krT e (packSt γ (instListT t k σk) (instListT t k σr) σv sh) ∧ₒ
      instT (rzT e (packSt γ σk σr σv (S sh))) t k =ₒ
        rzT e (packSt γ (instListT t k σk) (instListT t k σr) σv sh) ∧ₒ
      krLevelT e (packSt γ (instListT t k σk) (instListT t k σr) σv sh) =ₒ
        krLevelT e (packSt γ σk σr σv (S sh))) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c
  ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hle; ointro_c hwf
  -- ctx: 0:hwf, 1:hle, 2:k, 3:t, 4:sh, 5:σv, 6:σr, 7:σk, 8:γ, 9:ih, 10:e
  have hspec := div_mod_spec7 hwf (by otype : Tm env _ (.bvar 10))
  have hdiv := Thm.conjE1 (by otype) (by otype) hspec
  have hlt := Thm.conjE2 (by otype) (by otype) hspec
  refine cases_lt7_h (by otype) hlt (by otype)
    (fun h0 => by
      olift_c hdiv; olift_c hle; onorm_c at h0 ⊢
      ohave heq : (.bvar 11 =ₒ bvarE (div 7 (.bvar 11))) := by
        unfold bvarE tagT; orw_ [h0, add_zero] at hdiv; orw_ [add_zero]; exact hdiv
      orw_ [heq]
      exact instT_bvar_step (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hle)
    (fun h1 => by
      olift_c hdiv; onorm_c at h1 ⊢
      ohave heq : (.bvar 11 =ₒ sortE (div 7 (.bvar 11))) := by
        unfold sortE tagT; orw_ [h1] at hdiv; exact hdiv
      orw_ [heq]
      exact instT_sort_step (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype))
    (fun h2 => by
      olift_c hdiv; onorm_c at h2 ⊢
      ohave heq : (.bvar 11 =ₒ constE (fst (div 7 (.bvar 11))) (snd (div 7 (.bvar 11)))) := by
        unfold constE tagT; orw_ [h2, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 11)))] at hdiv; exact hdiv
      orw_ [heq]
      exact instT_const_step (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype))
    (fun h3 => by
      olift_c hdiv; olift_c hle; olift_c hwf; olift_c ih; onorm_c at h3 ⊢
      ohave heq : (.bvar 11 =ₒ appE (fst (div 7 (.bvar 11))) (snd (div 7 (.bvar 11)))) := by
        unfold appE tagT; orw_ [h3, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 11)))] at hdiv; exact hdiv
      orw_ [heq]
      have hdiv3 := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 11)) h3
      have hlt_f := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv3
      have hlt_a := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv3
      have ihf0 := Thm.allE ih (by otype : Tm env _ (fst (div 7 (.bvar 11)))); onorm_c at ihf0
      have ihf1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihf0.mp hlt_f)
        (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7)))
        (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))
      onorm_c at ihf1; have ihf := (ihf1.mp hle).mp hwf
      have iha0 := Thm.allE ih (by otype : Tm env _ (snd (div 7 (.bvar 11)))); onorm_c at iha0
      have iha1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (iha0.mp hlt_a)
        (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7)))
        (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))
      onorm_c at iha1; have iha := (iha1.mp hle).mp hwf
      have ihfk := Thm.conjE1 (by otype) (by otype) ihf
      have ihfr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihf)
      have ihfv := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ihf)
      have ihak := Thm.conjE1 (by otype) (by otype) iha
      have ihar := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) iha)
      have ihav := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) iha)
      have hspecf := div_mod_spec7 hwf (by otype : Tm env _ (fst (div 7 (.bvar 11))))
      have hdivf := Thm.conjE1 (by otype) (by otype) hspecf
      have hltf := Thm.conjE2 (by otype) (by otype) hspecf
      refine cases_lt7_h (by otype) hltf (by otype)
        (fun c0 => by olift_c hwf; olift_c ihfk; olift_c ihfr; olift_c ihfv; olift_c ihak; olift_c ihav; onorm_c at c0 ⊢; exact instT_app_ne4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hwf ihfk ihfr ihfv ihak ihav (by ointro_c hc; olift_c c0; orw_ [c0] at hc; exact (lit_ne (i := 0) (j := 4) (by decide)).mp hc))
        (fun c1 => by olift_c hwf; olift_c ihfk; olift_c ihfr; olift_c ihfv; olift_c ihak; olift_c ihav; onorm_c at c1 ⊢; exact instT_app_ne4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hwf ihfk ihfr ihfv ihak ihav (by ointro_c hc; olift_c c1; orw_ [c1] at hc; exact (lit_ne (by decide)).mp hc))
        (fun c2 => by olift_c hwf; olift_c ihfk; olift_c ihfr; olift_c ihfv; olift_c ihak; olift_c ihav; onorm_c at c2 ⊢; exact instT_app_ne4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hwf ihfk ihfr ihfv ihak ihav (by ointro_c hc; olift_c c2; orw_ [c2] at hc; exact (lit_ne (by decide)).mp hc))
        (fun c3 => by olift_c hwf; olift_c ihfk; olift_c ihfr; olift_c ihfv; olift_c ihak; olift_c ihav; onorm_c at c3 ⊢; exact instT_app_ne4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hwf ihfk ihfr ihfv ihak ihav (by ointro_c hc; olift_c c3; orw_ [c3] at hc; exact (lit_ne (by decide)).mp hc))
        (fun c4 => by
          olift_c hdivf; olift_c hle; olift_c hwf; olift_c ihfk; olift_c ihfr; olift_c ihfv; olift_c ihak; olift_c ihar; olift_c ihav; olift_c ih; olift_c hlt_f; onorm_c at c4 ⊢
          ohave hfeq : (fst (div 7 (.bvar 12)) =ₒ lamE (fst (div 7 (fst (div 7 (.bvar 12))))) (snd (div 7 (fst (div 7 (.bvar 12)))))) := by
            unfold lamE tagT; orw_ [c4, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (fst (div 7 (.bvar 12)))))] at hdivf; exact hdivf
          refine cases_zero_succ (by otype : Tm env _ (isLargeBetaT (fst (div 7 (fst (div 7 (.bvar 12))))) (snd (div 7 (.bvar 12))) (.bvar 10))) (by otype) ?_ ?_
          · ointro_c hsm; olift_c hfeq; olift_c hwf; olift_c ihfk; olift_c ihfr; olift_c ihfv; olift_c ihak; olift_c ihav
            orw_ [hfeq] at ihfk; orw_ [hfeq] at ihfr; orw_ [hfeq] at ihfv; orw_ [hfeq]
            exact instT_app_lam_normal_step (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hsm hwf ihfk ihfr ihfv ihak ihav
          · ointro_c; ointro_c hlgS; olift_c hfeq; olift_c ihak; olift_c ihar; olift_c ihav; olift_c ih; olift_c hlt_f; olift_c hle; olift_c hwf; olift_c c4
            ohave hlg : (zero <ₒ isLargeBetaT (fst (div 7 (fst (div 7 (.bvar 14))))) (snd (div 7 (.bvar 14))) (.bvar 12)) := by
              orw_ [hlgS]; exact zero_lt_succ (by otype)
            have hlt_bf := lt_trans (by otype) (by otype) (by otype)
              (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (tag7_sub_lt (by decide) (by decide) (by otype) c4)) hlt_f
            have ihb0 := Thm.allE ih (by otype : Tm env _ (snd (div 7 (fst (div 7 (.bvar 14)))))); onorm_c at ihb0
            have ihb1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihb0.mp hlt_bf)
              (by otype : Tm env _ (S (pair (sub (flevelT (fst (div 7 (fst (div 7 (.bvar 14))))) (.bvar 12)) (lit 1)) (.bvar 12)))))
              (by otype : Tm env _ (S (pair (krT (snd (div 7 (.bvar 14))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (S (.bvar 8)))) (.bvar 11)))))
              (by otype : Tm env _ (S (pair (rzT (snd (div 7 (.bvar 14))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (S (.bvar 8)))) (.bvar 10)))))
              (by otype : Tm env _ (S (pair (krLevelT (snd (div 7 (.bvar 14))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (S (.bvar 8)))) (.bvar 9)))))
              (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))
            onorm_c at ihb1; have ihb := (ihb1.mp hle).mp hwf
            orw_ [hfeq]
            exact instT_app_largeBeta_step (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hlg ihak ihar ihav ihb)
        (fun c5 => by olift_c hwf; olift_c ihfk; olift_c ihfr; olift_c ihfv; olift_c ihak; olift_c ihav; onorm_c at c5 ⊢; exact instT_app_ne4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hwf ihfk ihfr ihfv ihak ihav (by ointro_c hc; olift_c c5; orw_ [c5] at hc; exact (lit_ne (by decide)).mp hc))
        (fun c6 => by olift_c hwf; olift_c ihfk; olift_c ihfr; olift_c ihfv; olift_c ihak; olift_c ihav; onorm_c at c6 ⊢; exact instT_app_ne4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hwf ihfk ihfr ihfv ihak ihav (by ointro_c hc; olift_c c6; orw_ [c6] at hc; exact (lit_ne (by decide)).mp hc)))
    (fun h4 => by
      olift_c hdiv; olift_c hle; olift_c hwf; olift_c ih; onorm_c at h4 ⊢
      ohave heq : (.bvar 11 =ₒ lamE (fst (div 7 (.bvar 11))) (snd (div 7 (.bvar 11)))) := by
        unfold lamE tagT; orw_ [h4, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 11)))] at hdiv; exact hdiv
      orw_ [heq]
      have hdiv4 := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 11)) h4
      have hlt_D := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv4
      have hlt_b := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv4
      have ihD0 := Thm.allE ih (by otype : Tm env _ (fst (div 7 (.bvar 11)))); onorm_c at ihD0
      have ihD1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihD0.mp hlt_D)
        (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7)))
        (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))
      onorm_c at ihD1; have ihD := (ihD1.mp hle).mp hwf
      have ihb0 := Thm.allE ih (by otype : Tm env _ (snd (div 7 (.bvar 11)))); onorm_c at ihb0
      have ihb1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihb0.mp hlt_b)
        (by otype : Tm env _ (S (pair (sub (flevelT (fst (div 7 (.bvar 11))) (.bvar 9)) (lit 1)) (.bvar 9)))))
        (by otype : Tm env _ (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 8))))))
        (by otype : Tm env _ (S (pair truePredCode (liftListT (lit 1) zero (.bvar 7))))))
        (by otype : Tm env _ (S (pair param0Code (.bvar 6)))))
        (STy (by otype : Tm env _ (.bvar 5)))) (by otype : Tm env _ (.bvar 4))) (STy (by otype : Tm env _ (.bvar 3)))
      onorm_c at ihb1; have ihb := (ihb1.mp (succ_le_succ (by otype) (by otype) hle)).mp hwf
      exact instT_lam_step (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) ihD ihb)
    (fun h5 => by
      olift_c hdiv; olift_c hle; olift_c hwf; olift_c ih; onorm_c at h5 ⊢
      ohave heq : (.bvar 11 =ₒ piE (fst (div 7 (.bvar 11))) (snd (div 7 (.bvar 11)))) := by
        unfold piE tagT; orw_ [h5, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 11)))] at hdiv; exact hdiv
      orw_ [heq]
      have hdiv5 := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 11)) h5
      have hlt_D := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv5
      have hlt_B := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv5
      have ihD0 := Thm.allE ih (by otype : Tm env _ (fst (div 7 (.bvar 11)))); onorm_c at ihD0
      have ihD1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihD0.mp hlt_D)
        (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7)))
        (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))
      onorm_c at ihD1; have ihD := (ihD1.mp hle).mp hwf
      have ihB0 := Thm.allE ih (by otype : Tm env _ (snd (div 7 (.bvar 11)))); onorm_c at ihB0
      have ihB1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihB0.mp hlt_B)
        (by otype : Tm env _ (S (pair (sub (flevelT (fst (div 7 (.bvar 11))) (.bvar 9)) (lit 1)) (.bvar 9)))))
        (by otype : Tm env _ (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 8))))))
        (by otype : Tm env _ (S (pair truePredCode (liftListT (lit 1) zero (.bvar 7))))))
        (by otype : Tm env _ (S (pair param0Code (.bvar 6)))))
        (STy (by otype : Tm env _ (.bvar 5)))) (by otype : Tm env _ (.bvar 4))) (STy (by otype : Tm env _ (.bvar 3)))
      onorm_c at ihB1; have ihB := (ihB1.mp (succ_le_succ (by otype) (by otype) hle)).mp hwf
      exact instT_pi_step (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) ihD ihB)
    (fun h6 => by
      olift_c hdiv; olift_c hle; olift_c hwf; olift_c ih; onorm_c at h6 ⊢
      ohave heq : (.bvar 11 =ₒ projE (fst (div 7 (.bvar 11))) (fst (snd (div 7 (.bvar 11)))) (snd (snd (div 7 (.bvar 11))))) := by
        unfold projE tagT
        orw_ [h6, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 11))),
          ← Obj.pair_fst_snd (by otype : Tm env _ (snd (div 7 (.bvar 11))))] at hdiv; exact hdiv
      orw_ [heq]
      have hlt_e := lt_of_le_of_lt (by otype) (by otype) (by otype : Tm env _ (.bvar 11))
        (le_trans (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (Obj.snd_le (by otype)))
        (tag7_sub_lt (by decide) (by decide) (by otype) h6)
      have ihe0 := Thm.allE ih (by otype : Tm env _ (snd (snd (div 7 (.bvar 11))))); onorm_c at ihe0
      have ihe1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihe0.mp hlt_e)
        (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7)))
        (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))
      onorm_c at ihe1; have ihe := (ihe1.mp hle).mp hwf
      exact instT_proj_step (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) ihe)

private theorem instT0_krRzT_ext_aux {B D γ σk σr σv sh t : VExpr}
    (hB : Tm env Γ B) (hD : Tm env Γ D) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk)
    (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t)
    (hwf : Thm env Γ (∀ₒ v, instL1T t.lift v =ₒ t.lift)) :
    let stExt := extSt D (packSt γ σk σr σv sh)
    let stSub := packSt (S (pair (sub (flevelT D γ) (lit 1)) γ)) (S (pair t σk)) (S (pair truePredCode σr)) (S (pair param0Code σv)) sh
    Thm env Γ (instT (krT B stExt) t zero =ₒ krT B stSub ∧ₒ
      instT (rzT B stExt) t zero =ₒ rzT B stSub ∧ₒ
      krLevelT B stSub =ₒ krLevelT B stExt) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
    (instT_krRzT_ge_c (env := env)).weak0 hB)
    (by otype : Tm env Γ (S (pair (sub (flevelT D γ) (lit 1)) γ))))
    (by otype : Tm env Γ (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))))
    (by otype : Tm env Γ (S (pair truePredCode (liftListT (lit 1) zero σr)))))
    (by otype : Tm env Γ (S (pair param0Code σv))))
    hsh) ht) Obj.zeroTy
  onorm_c at s
  have hres := (s.mp (zero_le hsh)).mp hwf
  have hb0 : Thm env Γ (instT (bvarE zero) t zero =ₒ t) := by
    unfold bvarE tagT; orw_ [add_zero, instT_bvar_eq, liftT_zero_n]
  orw_ [instListT_cons, instListT_cons, hb0, instT_truePredCode,
    instListT_liftListT_self, instListT_liftListT_self] at hres
  orw_ [extSt_pack hD hγ hσk hσr hσv hsh]
  exact hres

theorem instT0_krT_ext {B D γ σk σr σv sh t : VExpr}
    (hB : Tm env Γ B) (hD : Tm env Γ D) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk)
    (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t)
    (hwf : Thm env Γ (∀ₒ v, instL1T t.lift v =ₒ t.lift)) :
    Thm env Γ (instT (krT B (extSt D (packSt γ σk σr σv sh))) t zero =ₒ
      krT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ)) (S (pair t σk)) (S (pair truePredCode σr)) (S (pair param0Code σv)) sh)) :=
  Thm.conjE1 (by otype) (by otype) (instT0_krRzT_ext_aux hB hD hγ hσk hσr hσv hsh ht hwf)

theorem instT0_rzT_ext {B D γ σk σr σv sh t : VExpr}
    (hB : Tm env Γ B) (hD : Tm env Γ D) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk)
    (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t)
    (hwf : Thm env Γ (∀ₒ v, instL1T t.lift v =ₒ t.lift)) :
    Thm env Γ (instT (rzT B (extSt D (packSt γ σk σr σv sh))) t zero =ₒ
      rzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ)) (S (pair t σk)) (S (pair truePredCode σr)) (S (pair param0Code σv)) sh)) :=
  Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (instT0_krRzT_ext_aux hB hD hγ hσk hσr hσv hsh ht hwf))

theorem instT0_krLevelT_ext {B D γ σk σr σv sh t : VExpr}
    (hB : Tm env Γ B) (hD : Tm env Γ D) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk)
    (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) (ht : Tm env Γ t)
    (hwf : Thm env Γ (∀ₒ v, instL1T t.lift v =ₒ t.lift)) :
    Thm env Γ (krLevelT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ)) (S (pair t σk)) (S (pair truePredCode σr)) (S (pair param0Code σv)) sh) =ₒ
      krLevelT B (extSt D (packSt γ σk σr σv sh))) :=
  Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (instT0_krRzT_ext_aux hB hD hγ hσk hσr hσv hsh ht hwf))

end Laws

end Incomplete.RealizeObj
