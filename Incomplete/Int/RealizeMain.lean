module
import all Init.Prelude
import all Lean.Level

public import Incomplete.Int.RealizeRec

/-!
# Internalized Realizability Main Theorem (`RealizeMain`)

Proves soundness of `iotaZero` / `iotaSucc` (`ev_rule_extra`), the internalized
1-track Kleene realizability compiler over `BDeriv natT` (`ev_sound_obj`), and
the headline refutation `blem_imp_box2Bot : BProvable natEnv (□(□⊥ ∨ ¬□⊥) → □□⊥)`.
-/

@[expose] public section

namespace Incomplete.RealizeObj
open Lean4Lean
open Incomplete
open Incomplete.Obj hiding tlL appT appT_liftN appT_inst
open Incomplete.Bimodal
open Incomplete.EvalPR
open Incomplete.EvalLaws
open Incomplete.EvalClose
open Incomplete.FriedmanObj

section RealizeMainSec
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct
  FriedmanCtx FriedmanSound Realize

set_option maxHeartbeats 2400000

attribute [local irreducible] krRzT flevelT nthLvlT nthExprT nthBvarT instL1T
  extSt liftListT instListT isLargeT
  krPiPropSmallT krPiPropLargeT rzPiSmallT rzPiLargeT
  krT rzT krLevelT packSt stγ stK stR stV stSh
  NoLargeSortT isLargeFamT okTyT lsPosT HygieneT
  parSubT extSubN extSubT Case4HeadT Case4BaseT
  BaseTyOK SmallTyOK EnvSmallTyOK domT insLvlT insExprT replaceCtxT lenListT
  AppCompatAll TypeEnvRel EnvNonBasePos

local macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact rM_u1Ty)
local macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact kS_u1Ty)
local macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact kRec_u1Ty)
local macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact kIz_u1Ty)
local macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact kIs_u1Ty)
local macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine rzSuccTyTTy ?_ ?_) <;> otype))
local macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine rzSuccTy0TTy ?_ ?_) <;> otype))
local macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine iotaZeroLhsT_ty ?_) <;> otype))
local macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine iotaZeroRhsT_ty ?_) <;> otype))
local macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine iotaZeroTyT_ty ?_) <;> otype))
local macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine iotaSuccLhsT_ty ?_) <;> otype))
local macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine iotaSuccRhsT_ty ?_) <;> otype))
local macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine iotaSuccTyT_ty ?_) <;> otype))

private theorem bevalsub_ev {Γ : List VExpr} {Δ A c1 c2 : VExpr}
    (hdA : Thm envM Γ (BDeriv natT Δ A A predTyCode))
    (hd1 : Thm envM Γ (BDeriv natT Δ c1 c1 natCode))
    (hd2 : Thm envM Γ (BDeriv natT Δ c2 c2 natCode))
    (hsub : Thm envM Γ (BInhabT Δ (EvalSubT c1 c2)))
    (hev : Thm envM Γ (BInhabT Δ (EvT A c2)))
    (hΔ : Tm envM Γ Δ := by otype) (hA : Tm envM Γ A := by otype)
    (hc1 : Tm envM Γ c1 := by otype) (hc2 : Tm envM Γ c2 := by otype) :
    Thm envM Γ (BInhabT Δ (EvT A c1)) :=
  BInhabT_EvalSub_Ev hΔ hA hc1 hc2 hdA hd1 hd2 hsub hev

private theorem bkr_small_intro {Γ : List VExpr} {Δ A B c : VExpr}
    (hdA : Thm envM Γ (BDeriv natT Δ A A predTyCode))
    (hdB : Thm envM Γ (BDeriv natT (S (pair trueST Δ)) B B predTyCode))
    (hdc : Thm envM Γ (BDeriv natT Δ c c natCode))
    (heval : Thm envM Γ (BInhabT Δ (EvalTT c c)))
    (hbody : Thm envM Γ (BInhabT (S (pair (EvT (liftT (lit 1) A zero) (bvarE zero)) (S (pair natCode Δ))))
      (EvT (liftT (lit 2) (instT B trueIT zero) zero) (appTT (liftT (lit 2) c zero) (bvarE (lit 1))))))
    (hΔ : Tm envM Γ Δ := by otype) (hA : Tm envM Γ A := by otype)
    (hB : Tm envM Γ B := by otype) (hc : Tm envM Γ c := by otype) :
    Thm envM Γ (BInhabT Δ (EvT (krPiPropSmallT A B) c)) :=
  BInhabT_Ev_krPiPropSmallT_intro hΔ hA hB hc hdA hdB hdc heval hbody

private theorem bkr_large_intro {Γ : List VExpr} {Δ D rD B u c : VExpr}
    (hle : Thm envM Γ (le1T u =ₒ zero))
    (hdD : Thm envM Γ (BDeriv natT Δ D D (sortE u)))
    (hdrD : Thm envM Γ (BDeriv natT Δ rD rD (piE D predTyCode)))
    (hdB : Thm envM Γ (BDeriv natT (S (pair D Δ)) B B predTyCode))
    (hdc : Thm envM Γ (BDeriv natT Δ c c natCode))
    (heval : Thm envM Γ (BInhabT Δ (EvalTT c c)))
    (hbody : Thm envM Γ (BInhabT (S (pair (EvT (appE (liftT (lit 2) rD zero) (bvarE (lit 1))) (bvarE zero)) (S (pair natCode (S (pair D Δ))))))
      (EvT (liftT (lit 2) B zero) (appTT (liftT (lit 3) c zero) (bvarE (lit 1))))))
    (hΔ : Tm envM Γ Δ := by otype) (hD : Tm envM Γ D := by otype)
    (hrD : Tm envM Γ rD := by otype) (hB : Tm envM Γ B := by otype)
    (hu : Tm envM Γ u := by otype) (hc : Tm envM Γ c := by otype) :
    Thm envM Γ (BInhabT Δ (EvT (krPiPropLargeT D rD B) c)) :=
  BInhabT_Ev_krPiPropLargeT_intro hΔ hD hrD hB hu hc hle hdD hdrD hdB hdc heval hbody

private theorem brz_large_intro {Γ : List VExpr} {Δ kD rD kB rB uD uB kf f : VExpr}
    (hluD : Thm envM Γ (le1T uD =ₒ zero)) (hluB : Thm envM Γ (le1T uB =ₒ zero))
    (hdD : Thm envM Γ (BDeriv natT Δ kD kD (sortE uD)))
    (hdrD : Thm envM Γ (BDeriv natT Δ rD rD (piE kD predTyCode)))
    (hdB : Thm envM Γ (BDeriv natT (S (pair kD Δ)) kB kB (sortE uB)))
    (hdrB : Thm envM Γ (BDeriv natT (S (pair kD Δ)) rB rB (piE kB predTyCode)))
    (hdkf : Thm envM Γ (BDeriv natT Δ kf kf (piE kD kB)))
    (hdf : Thm envM Γ (BDeriv natT Δ f f natCode))
    (hval : Thm envM Γ (BInhabT Δ (EvalTT f f)))
    (hbody : Thm envM Γ (BInhabT
      (S (pair (EvT (appE (liftT (lit 2) rD zero) (bvarE (lit 1))) (bvarE zero))
        (S (pair natCode (S (pair kD Δ))))))
      (EvT (appE (liftT (lit 2) rB zero) (appE (liftT (lit 3) kf zero) (bvarE (lit 2))))
           (appTT (liftT (lit 3) f zero) (bvarE (lit 1))))))
    (hΔ : Tm envM Γ Δ := by otype) (hkD : Tm envM Γ kD := by otype)
    (hrD : Tm envM Γ rD := by otype) (hkB : Tm envM Γ kB := by otype)
    (hrB : Tm envM Γ rB := by otype) (huD : Tm envM Γ uD := by otype)
    (huB : Tm envM Γ uB := by otype) (hkf : Tm envM Γ kf := by otype)
    (hf : Tm envM Γ f := by otype) :
    Thm envM Γ (BInhabT Δ (EvT (appE (rzPiLargeT kD rD kB rB) kf) f)) :=
  BInhabT_Ev_rzPiLargeT_intro hΔ hkD hrD hkB hrB huD huB hkf hf hluD hluB hdD hdrD hdB hdrB hdkf hdf hval hbody

private theorem bapp_pred {Γ : List VExpr} {Δ D f1 f2 a1 a2 : VExpr}
    (hdf : Thm envM Γ (BDeriv natT Δ f1 f2 (piE D predTyCode)))
    (hda : Thm envM Γ (BDeriv natT Δ a1 a2 D))
    (hΔ : Tm envM Γ Δ := by otype) (hD : Tm envM Γ D := by otype)
    (hf1 : Tm envM Γ f1 := by otype) (hf2 : Tm envM Γ f2 := by otype)
    (ha1 : Tm envM Γ a1 := by otype) (ha2 : Tm envM Γ a2 := by otype) :
    Thm envM Γ (BDeriv natT Δ (appE f1 a1) (appE f2 a2) predTyCode) :=
  bcongr_ty (instT_predTyCode ha1 Obj.zeroTy) (bapp hdf hda hΔ hD predTyCodeTy hf1 hf2 ha1 ha2)

private theorem bforalle {Γ : List VExpr} {g u v D1 D2 B1 B2 : VExpr}
    (hleu : Thm envM Γ (le1T u =ₒ zero)) (hlev : Thm envM Γ (le1T v =ₒ zero))
    (hdD : Thm envM Γ (BDeriv natT g D1 D2 (sortE u)))
    (hdB : Thm envM Γ (BDeriv natT (S (pair D1 g)) B1 B2 (sortE v)))
    (hg : Tm envM Γ g := by otype) (hu : Tm envM Γ u := by otype) (hv : Tm envM Γ v := by otype)
    (hD1 : Tm envM Γ D1 := by otype) (hD2 : Tm envM Γ D2 := by otype)
    (hB1 : Tm envM Γ B1 := by otype) (hB2 : Tm envM Γ B2 := by otype) :
    Thm envM Γ (BDeriv natT g (piE D1 B1) (piE D2 B2) (sortE (tagT 4 3 (pair u v)))) :=
  BDeriv.forallEDF hg hu hv hD1 hD2 hB1 hB2 hleu hlev hdD hdB

private theorem brz_pi_ty {Γ : List VExpr} {g kD rD kB rB uD uB : VExpr}
    (hluD : Thm envM Γ (le1T uD =ₒ zero)) (hluB : Thm envM Γ (le1T uB =ₒ zero))
    (hdD : Thm envM Γ (BDeriv natT g kD kD (sortE uD)))
    (hdrD : Thm envM Γ (BDeriv natT g rD rD (piE kD predTyCode)))
    (hdB : Thm envM Γ (BDeriv natT (S (pair kD g)) kB kB (sortE uB)))
    (hdrB : Thm envM Γ (BDeriv natT (S (pair kD g)) rB rB (piE kB predTyCode)))
    (hg : Tm envM Γ g := by otype) (hkD : Tm envM Γ kD := by otype) (hrD : Tm envM Γ rD := by otype)
    (hkB : Tm envM Γ kB := by otype) (hrB : Tm envM Γ rB := by otype)
    (huD : Tm envM Γ uD := by otype) (huB : Tm envM Γ uB := by otype) :
    Thm envM Γ (BDeriv natT g (rzPiLargeT kD rD kB rB) (rzPiLargeT kD rD kB rB) (piE (piE kD kB) predTyCode)) :=
  BDeriv_rzPiLargeT_ty hg hkD hrD hkB hrB huD huB hluD hluB hdD hdrD hdB hdrB

private theorem bev_congr_symm {Γ : List VExpr} {Δ A c1 c2 : VExpr}
    (hdA : Thm envM Γ (BDeriv natT Δ A A predTyCode))
    (hd1 : Thm envM Γ (BDeriv natT Δ c1 c1 natCode))
    (hd2 : Thm envM Γ (BDeriv natT Δ c2 c2 natCode))
    (heq : Thm envM Γ (BInhabT Δ (EqNT c2 c1)))
    (hev : Thm envM Γ (BInhabT Δ (EvT A c1)))
    (hΔ : Tm envM Γ Δ := by otype) (hA : Tm envM Γ A := by otype)
    (hc1 : Tm envM Γ c1 := by otype) (hc2 : Tm envM Γ c2 := by otype) :
    Thm envM Γ (BInhabT Δ (EvT A c2)) :=
  BInhabT_Ev_congr hΔ hA hc1 hc2 hdA hd1 hd2 (BInhabT_EqNT_symm hΔ hc2 hc1 hd2 hd1 heq) hev

private theorem liftT_kIz_u1_body3_inst {Γ : List VExpr} :
    Thm envM Γ (liftT (lit 2) (instT (appE (liftT (lit 1) (bvarE (lit 4)) zero) (numT (encExpr Incomplete.zero))) trueIT zero) zero =ₒ
      appE (bvarE (lit 6)) (numT (encExpr Incomplete.zero))) := by
  orw_ [instT_appE, instT_liftT_self,
    instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) trueITTy Obj.zeroTy (le_refl Obj.zeroTy),
    liftT_appE, liftT_bvarE_ge (litTy 2) (litTy 4) Obj.zeroTy (zero_le (litTy 4)), add_lit 2 4,
    liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 2) Obj.zeroTy (le_refl Obj.zeroTy)]

/-! #### 3.11 `extra` (`iotaZero`, `iotaSucc`) -/

/-- One-step `EvalSub` for a substituted lambda applied to `a`:
`appTT (subCodeT ρ 0 (litT (lamE D b))) a ≤_EvalSub subCodeT (S (pair a ρ)) 0 (litT b)`. -/
private theorem BInhabT_EvalSub_lam_subCode_app {Γ : List VExpr} {Δ ρ D b a : VExpr}
    (hΔ : Tm envM Γ Δ) (hρ : Tm envM Γ ρ) (hD : Tm envM Γ D) (hb : Tm envM Γ b) (ha : Tm envM Γ a)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ))
    (hda : Thm envM Γ (BDeriv natT Δ a a natCode)) :
    Thm envM Γ (BInhabT Δ (EvalSubT
      (appTT (subCodeT ρ zero (litT (tagT 7 4 (pair D b)))) a)
      (subCodeT (S (pair a ρ)) zero (litT b)))) := by
  have hlamE : Tm envM Γ (tagT 7 4 (pair D b)) := by otype
  have hsubLam : Tm envM Γ (subCodeT ρ zero (litT (tagT 7 4 (pair D b)))) := subCodeTTy hρ Obj.zeroTy (litTTy hlamE)
  have hsubD : Tm envM Γ (subCodeT ρ zero (litT D)) := subCodeTTy hρ Obj.zeroTy (litTTy hD)
  have hsubB : Tm envM Γ (subCodeT ρ (lit 1) (litT b)) := subCodeTTy hρ (litTy 1) (litTTy hb)
  have hlamTT : Tm envM Γ (lamTT (subCodeT ρ zero (litT D)) (subCodeT ρ (lit 1) (litT b))) := lamTTTy hsubD hsubB
  have hsubCons : Tm envM Γ (subCodeT (S (pair a ρ)) zero (litT b)) := subCodeTTy (STy (pairTy ha hρ)) Obj.zeroTy (litTTy hb)
  have hd_lam_sub := BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy (litTTy hlamE) hnc (BDeriv_litT_ty hΔ hlamE)
  have hdD := BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy (litTTy hD) hnc (BDeriv_litT_ty hΔ hD)
  have hdb := BDeriv_subCodeT_ty hΔ hρ (litTy 1) (litTTy hb) hnc (BDeriv_litT_ty hΔ hb)
  have hd_lam := BDeriv_lamTT_defeq hΔ hsubD hsubD hsubB hsubB hdD hdb
  have heq_lam := BInhabT_subCodeT_lam hΔ hρ hD hb Obj.zeroTy hnc
  unfold lamE at heq_lam; rw [show S zero = lit 1 from rfl] at heq_lam
  have hsub1 := BInhabT_EvalSub_app_left hΔ hsubLam hlamTT ha hd_lam_sub hd_lam hda
    (BInhabT_EvalSub_eqN hΔ hsubLam hlamTT hd_lam_sub hd_lam heq_lam)
  have hsub2 := BInhabT_EvalSub_beta_bw hΔ hsubD hsubB ha hdD hdb hda
  have hcons := subCodeT_cons ha hρ Obj.zeroTy (litTTy hb)
  rw [show S zero = lit 1 from rfl] at hcons
  orw_ [← hcons] at hsub2
  exact BInhabT_EvalSub_trans hΔ (appTTTy hsubLam ha) (appTTTy hlamTT ha) hsubCons
    (bappTT hd_lam_sub hda) (bappTT hd_lam hda)
    (BDeriv_subCodeT_ty hΔ (STy (pairTy ha hρ)) Obj.zeroTy (litTTy hb) (CtxNatCodeT_cons hΔ ha hρ hda hnc) (BDeriv_litT_ty hΔ hb))
    hsub1 hsub2

/-- Any substituted lambda `subCodeT ρ 0 (litT (lamE D b))` self-evaluates (`EvalTT c c`). -/
private theorem BInhabT_EvalT_subCode_lam {Γ : List VExpr} {Δ ρ D b : VExpr}
    (hΔ : Tm envM Γ Δ) (hρ : Tm envM Γ ρ) (hD : Tm envM Γ D) (hb : Tm envM Γ b)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (BInhabT Δ (EvalTT (subCodeT ρ zero (litT (tagT 7 4 (pair D b))))
      (subCodeT ρ zero (litT (tagT 7 4 (pair D b)))))) := by
  have hlamE : Tm envM Γ (tagT 7 4 (pair D b)) := by otype
  have hsubLam : Tm envM Γ (subCodeT ρ zero (litT (tagT 7 4 (pair D b)))) := subCodeTTy hρ Obj.zeroTy (litTTy hlamE)
  have hsubD : Tm envM Γ (subCodeT ρ zero (litT D)) := subCodeTTy hρ Obj.zeroTy (litTTy hD)
  have hsubB : Tm envM Γ (subCodeT ρ (lit 1) (litT b)) := subCodeTTy hρ (litTy 1) (litTTy hb)
  have hlamTT : Tm envM Γ (lamTT (subCodeT ρ zero (litT D)) (subCodeT ρ (lit 1) (litT b))) := lamTTTy hsubD hsubB
  have hd_sub := BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy (litTTy hlamE) hnc (BDeriv_litT_ty hΔ hlamE)
  have hdD := BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy (litTTy hD) hnc (BDeriv_litT_ty hΔ hD)
  have hdb := BDeriv_subCodeT_ty hΔ hρ (litTy 1) (litTTy hb) hnc (BDeriv_litT_ty hΔ hb)
  have hd_lam := BDeriv_lamTT_defeq hΔ hsubD hsubD hsubB hsubB hdD hdb
  have heq := BInhabT_subCodeT_lam hΔ hρ hD hb Obj.zeroTy hnc
  unfold lamE at heq; rw [show S zero = lit 1 from rfl] at heq
  have hsym := BInhabT_EqNT_symm hΔ hsubLam hlamTT hd_sub hd_lam heq
  exact BInhabT_EvalT_congr hΔ hlamTT hsubLam hlamTT hsubLam hd_lam hd_sub hd_lam hd_sub hsym hsym
    (BInhabT_EvalT_lam hΔ hsubD hsubB hdD hdb)

private theorem BInhabT_subCodeT_app_congr {Γ : List VExpr} {Δ ρ f a rf ra : VExpr}
    (hΔ : Tm envM Γ Δ) (hρ : Tm envM Γ ρ) (hf : Tm envM Γ f) (ha : Tm envM Γ a)
    (hrf : Tm envM Γ rf) (hra : Tm envM Γ ra)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ))
    (hdrf : Thm envM Γ (BDeriv natT Δ rf rf natCode))
    (hdra : Thm envM Γ (BDeriv natT Δ ra ra natCode))
    (hef : Thm envM Γ (BInhabT Δ (EqNT (subCodeT ρ zero (litT f)) rf)))
    (hea : Thm envM Γ (BInhabT Δ (EqNT (subCodeT ρ zero (litT a)) ra))) :
    Thm envM Γ (BInhabT Δ (EqNT (subCodeT ρ zero (litT (appE f a))) (appTT rf ra))) := by
  have hsfT : Tm envM Γ (subCodeT ρ zero (litT f)) := subCodeTTy hρ Obj.zeroTy (litTTy hf)
  have hsaT : Tm envM Γ (subCodeT ρ zero (litT a)) := subCodeTTy hρ Obj.zeroTy (litTTy ha)
  have hsfaT : Tm envM Γ (subCodeT ρ zero (litT (appE f a))) := subCodeTTy hρ Obj.zeroTy (litTTy (appETy hf ha))
  have hsf := BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy (litTTy hf) hnc (BDeriv_litT_ty hΔ hf)
  have hsa := BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy (litTTy ha) hnc (BDeriv_litT_ty hΔ ha)
  have hsfa := BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy (litTTy (appETy hf ha)) hnc (BDeriv_litT_ty hΔ (appETy hf ha))
  have hmid := bappTT hsf hsa
  have hr := bappTT hdrf hdra
  exact BInhabT_EqNT_trans hΔ hsfaT (appTTTy hsfT hsaT) (appTTTy hrf hra) hsfa hmid hr
    (BInhabT_subCodeT_app hΔ hρ hf ha Obj.zeroTy hnc)
    (BInhabT_EqNT_appTT_congr hΔ hsfT hrf hsaT hra hsf hdrf hsa hdra hef hea)

private theorem BDeriv_rec4_code_ty {Γ : List VExpr} {Δ ls cP cz cs cn : VExpr}
    (hΔ : Tm envM Γ Δ) (hls : Tm envM Γ ls) (hcP : Tm envM Γ cP) (hcz : Tm envM Γ cz) (hcs : Tm envM Γ cs) (hcn : Tm envM Γ cn)
    (hdls : Thm envM Γ (BDeriv natT Δ ls ls natCode))
    (hdcP : Thm envM Γ (BDeriv natT Δ cP cP natCode))
    (hdcz : Thm envM Γ (BDeriv natT Δ cz cz natCode))
    (hdcs : Thm envM Γ (BDeriv natT Δ cs cs natCode))
    (hdcn : Thm envM Γ (BDeriv natT Δ cn cn natCode)) :
    Thm envM Γ (BDeriv natT Δ
      (appTT (appTT (appTT (appTT (recCodeTT ls) cP) cz) cs) cn)
      (appTT (appTT (appTT (appTT (recCodeTT ls) cP) cz) cs) cn) natCode) :=
  bappTT (bappTT (bappTT (bappTT (BDeriv_recCodeTT_defeq hΔ hls hls hdls) hdcP) hdcz) hdcs) hdcn

private theorem BInhabT_subCodeT_recConst {Γ : List VExpr} {Δ ρ u : VExpr}
    (hΔ : Tm envM Γ Δ) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (BInhabT Δ (EqNT (subCodeT ρ zero (litT (recConstT u))) (recCodeTT (litT (S (pair u zero)))))) := by
  have hls : Tm envM Γ (S (pair u zero)) := STy (pairTy hu Obj.zeroTy)
  have hrcE : Tm envM Γ (recConstT u) := recConstTTy hu
  have hlit_rc : Tm envM Γ (litT (recConstT u)) := litTTy hrcE
  have hsub_rc : Tm envM Γ (subCodeT ρ zero (litT (recConstT u))) := subCodeTTy hρ Obj.zeroTy hlit_rc
  have hrcC : Tm envM Γ (recCodeTT (litT (S (pair u zero)))) := recCodeTTTy (litTTy hls)
  have hd_rc := BDeriv_recCodeTT_defeq hΔ (litTTy hls) (litTTy hls) (BDeriv_litT_ty hΔ hls)
  have hd_lit := BDeriv_litT_ty hΔ hrcE
  have hd_sub := BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy hlit_rc hnc hd_lit
  have h1 := BInhabT_subCodeT_const hΔ hρ (numTTy (encName ``Nat.rec)) hls Obj.zeroTy hnc
  unfold constE at h1
  have h2 := BInhabT_EqNT_symm hΔ hrcC hlit_rc hd_rc hd_lit (BInhabT_litT_recCode hΔ hls)
  exact BInhabT_EqNT_trans hΔ hsub_rc hlit_rc hrcC hd_sub hd_lit hd_rc h1 h2

private theorem BInhabT_subCodeT_iotaZeroLhs_body {Γ : List VExpr} {Δ ρ u cP cz cs : VExpr}
    (hΔ : Tm envM Γ Δ) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u)
    (hcP : Tm envM Γ cP) (hcz : Tm envM Γ cz) (hcs : Tm envM Γ cs)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ))
    (hdcP : Thm envM Γ (BDeriv natT Δ cP cP natCode))
    (hdcz : Thm envM Γ (BDeriv natT Δ cz cz natCode))
    (hdcs : Thm envM Γ (BDeriv natT Δ cs cs natCode)) :
    Thm envM Γ (BInhabT Δ (EqNT
      (subCodeT (S (pair cs (S (pair cz (S (pair cP ρ)))))) zero
        (litT (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))) (numT (encExpr Incomplete.zero))))))
      (appTT (appTT (appTT (appTT (recCodeTT (litT (S (pair u zero)))) cP) cz) cs) (litT (numT zeroCode))))) := by
  let ρ1 := S (pair cP ρ)
  let ρ2 := S (pair cz ρ1)
  let ρ3 := S (pair cs ρ2)
  have hρ1 : Tm envM Γ ρ1 := STy (pairTy hcP hρ)
  have hρ2 : Tm envM Γ ρ2 := STy (pairTy hcz hρ1)
  have hρ3 : Tm envM Γ ρ3 := STy (pairTy hcs hρ2)
  have hnc1 := CtxNatCodeT_cons hΔ hcP hρ hdcP hnc
  have hnc2 := CtxNatCodeT_cons hΔ hcz hρ1 hdcz hnc1
  have hnc3 := CtxNatCodeT_cons hΔ hcs hρ2 hdcs hnc2
  have hls : Tm envM Γ (S (pair u zero)) := STy (pairTy hu Obj.zeroTy)
  have hrcE : Tm envM Γ (recConstT u) := recConstTTy hu
  have hrcC : Tm envM Γ (recCodeTT (litT (S (pair u zero)))) := recCodeTTTy (litTTy hls)
  have hd_rc := BDeriv_recCodeTT_defeq hΔ (litTTy hls) (litTTy hls) (BDeriv_litT_ty hΔ hls)
  have heq_rc := BInhabT_subCodeT_recConst hΔ hρ3 hu hnc3
  have heq_b2 := BInhabT_subCodeT_bvar hΔ hρ3 (litTy 2) hnc3
    (by dsimp only [ρ3, ρ2, ρ1]; orw_ [lenListT_cons, lenListT_cons, lenListT_cons]
        exact succ_le_succ (litTy 2) (by otype) (succ_le_succ (litTy 1) (by otype) (succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype)))))
  orw_ [← numT_bvar_eq 2] at heq_b2
  dsimp only [ρ3, ρ2, ρ1] at heq_b2; rw [show lit 2 = S (S zero) from rfl] at heq_b2
  orw_ [nthExprT_succ_cons, nthExprT_succ_cons, nthExprT_zero_cons] at heq_b2
  have heq_b1 := BInhabT_subCodeT_bvar hΔ hρ3 (litTy 1) hnc3
    (by dsimp only [ρ3, ρ2, ρ1]; orw_ [lenListT_cons, lenListT_cons]
        exact succ_le_succ (litTy 1) (by otype) (succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))))
  orw_ [← numT_bvar_eq 1] at heq_b1
  dsimp only [ρ3, ρ2, ρ1] at heq_b1; rw [show lit 1 = S zero from rfl] at heq_b1
  orw_ [nthExprT_succ_cons, nthExprT_zero_cons] at heq_b1
  have heq_b0 := BInhabT_subCodeT_bvar hΔ hρ3 Obj.zeroTy hnc3
    (by dsimp only [ρ3]; orw_ [lenListT_cons]; exact zero_lt_succ (by otype))
  have hb0_eq : Thm envM Γ (bvarE zero =ₒ numT (encExpr (.bvar 0))) := by
    rw [show zero = lit 0 from rfl]; exact osymmM (numT_bvar_eq 0)
  orw_ [hb0_eq] at heq_b0
  dsimp only [ρ3] at heq_b0; orw_ [nthExprT_zero_cons] at heq_b0
  have heq_z : Thm envM Γ (BInhabT Δ (EqNT (subCodeT ρ3 zero (litT (numT (encExpr Incomplete.zero)))) (litT (numT zeroCode)))) := by
    have hz : Thm envM Γ (numT (encExpr Incomplete.zero) =ₒ constE (numT (encName ``Nat.zero)) (numT (encList encLevel []))) := by
      unfold Incomplete.zero; exact numT_enc_const ``Nat.zero []
    have h1 := BInhabT_subCodeT_const hΔ hρ3 (numTTy (encName ``Nat.zero)) (numTTy (encList encLevel [])) Obj.zeroTy hnc3
    orw_ [← hz] at h1; exact h1
  have hd_a1 := bappTT hd_rc hdcP
  have hd_a2 := bappTT hd_a1 hdcz
  have hd_a3 := bappTT hd_a2 hdcs
  have he1 : Tm envM Γ (appE (recConstT u) (numT (encExpr (.bvar 2)))) := appETy hrcE (numTTy _)
  have he2 : Tm envM Γ (appE (appE (recConstT u) (numT (encExpr (.bvar 2)))) (numT (encExpr (.bvar 1)))) := appETy he1 (numTTy _)
  have he3 : Tm envM Γ (appE (appE (appE (recConstT u) (numT (encExpr (.bvar 2)))) (numT (encExpr (.bvar 1)))) (numT (encExpr (.bvar 0)))) := appETy he2 (numTTy _)
  have ha1C : Tm envM Γ (appTT (recCodeTT (litT (S (pair u zero)))) cP) := appTTTy hrcC hcP
  have ha2C : Tm envM Γ (appTT (appTT (recCodeTT (litT (S (pair u zero)))) cP) cz) := appTTTy ha1C hcz
  have ha3C : Tm envM Γ (appTT (appTT (appTT (recCodeTT (litT (S (pair u zero)))) cP) cz) cs) := appTTTy ha2C hcs
  have heq_a1 := BInhabT_subCodeT_app_congr hΔ hρ3 hrcE (numTTy (encExpr (.bvar 2))) hrcC hcP hnc3 hd_rc hdcP heq_rc heq_b2
  have heq_a2 := BInhabT_subCodeT_app_congr hΔ hρ3 he1 (numTTy (encExpr (.bvar 1))) ha1C hcz hnc3 hd_a1 hdcz heq_a1 heq_b1
  have heq_a3 := BInhabT_subCodeT_app_congr hΔ hρ3 he2 (numTTy (encExpr (.bvar 0))) ha2C hcs hnc3 hd_a2 hdcs heq_a2 heq_b0
  have heq_a4 := BInhabT_subCodeT_app_congr hΔ hρ3 he3 (numTTy (encExpr Incomplete.zero)) ha3C (litTTy (numTTy zeroCode)) hnc3 hd_a3 (BDeriv_litT_ty hΔ (numTTy zeroCode)) heq_a3 heq_z
  unfold appE at heq_a4; exact heq_a4

private theorem BInhabT_subCodeT_iotaSuccRhs_body {Γ : List VExpr} {Δ ρ u cP cz cs cn : VExpr}
    (hΔ : Tm envM Γ Δ) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u)
    (hcP : Tm envM Γ cP) (hcz : Tm envM Γ cz) (hcs : Tm envM Γ cs) (hcn : Tm envM Γ cn)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ))
    (hdcP : Thm envM Γ (BDeriv natT Δ cP cP natCode))
    (hdcz : Thm envM Γ (BDeriv natT Δ cz cz natCode))
    (hdcs : Thm envM Γ (BDeriv natT Δ cs cs natCode))
    (hdcn : Thm envM Γ (BDeriv natT Δ cn cn natCode)) :
    Thm envM Γ (BInhabT Δ (EqNT
      (subCodeT (S (pair cn (S (pair cs (S (pair cz (S (pair cP ρ)))))))) zero
        (litT (tagT 7 3 (pair (numT (encExpr (.app (.bvar 1) (.bvar 0))))
          (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3))))) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0)))))))))
      (appTT (appTT cs cn) (appTT (appTT (appTT (appTT (recCodeTT (litT (S (pair u zero)))) cP) cz) cs) cn)))) := by
  let ρ1 := S (pair cP ρ)
  let ρ2 := S (pair cz ρ1)
  let ρ3 := S (pair cs ρ2)
  let ρ4 := S (pair cn ρ3)
  have hρ1 : Tm envM Γ ρ1 := STy (pairTy hcP hρ)
  have hρ2 : Tm envM Γ ρ2 := STy (pairTy hcz hρ1)
  have hρ3 : Tm envM Γ ρ3 := STy (pairTy hcs hρ2)
  have hρ4 : Tm envM Γ ρ4 := STy (pairTy hcn hρ3)
  have hnc1 := CtxNatCodeT_cons hΔ hcP hρ hdcP hnc
  have hnc2 := CtxNatCodeT_cons hΔ hcz hρ1 hdcz hnc1
  have hnc3 := CtxNatCodeT_cons hΔ hcs hρ2 hdcs hnc2
  have hnc4 := CtxNatCodeT_cons hΔ hcn hρ3 hdcn hnc3
  have hls : Tm envM Γ (S (pair u zero)) := STy (pairTy hu Obj.zeroTy)
  have hrcE : Tm envM Γ (recConstT u) := recConstTTy hu
  have hrcC : Tm envM Γ (recCodeTT (litT (S (pair u zero)))) := recCodeTTTy (litTTy hls)
  have hd_rc := BDeriv_recCodeTT_defeq hΔ (litTTy hls) (litTTy hls) (BDeriv_litT_ty hΔ hls)
  have heq_rc := BInhabT_subCodeT_recConst hΔ hρ4 hu hnc4
  have heq_b3 := BInhabT_subCodeT_bvar hΔ hρ4 (litTy 3) hnc4
    (by dsimp only [ρ4, ρ3, ρ2, ρ1]; orw_ [lenListT_cons, lenListT_cons, lenListT_cons, lenListT_cons]
        exact succ_le_succ (litTy 3) (by otype) (succ_le_succ (litTy 2) (by otype) (succ_le_succ (litTy 1) (by otype) (succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))))))
  orw_ [← numT_bvar_eq 3] at heq_b3
  dsimp only [ρ4, ρ3, ρ2, ρ1] at heq_b3; rw [show lit 3 = S (S (S zero)) from rfl] at heq_b3
  orw_ [nthExprT_succ_cons, nthExprT_succ_cons, nthExprT_succ_cons, nthExprT_zero_cons] at heq_b3
  have heq_b2 := BInhabT_subCodeT_bvar hΔ hρ4 (litTy 2) hnc4
    (by dsimp only [ρ4, ρ3, ρ2, ρ1]; orw_ [lenListT_cons, lenListT_cons, lenListT_cons]
        exact succ_le_succ (litTy 2) (by otype) (succ_le_succ (litTy 1) (by otype) (succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype)))))
  orw_ [← numT_bvar_eq 2] at heq_b2
  dsimp only [ρ4, ρ3, ρ2, ρ1] at heq_b2; rw [show lit 2 = S (S zero) from rfl] at heq_b2
  orw_ [nthExprT_succ_cons, nthExprT_succ_cons, nthExprT_zero_cons] at heq_b2
  have heq_b1 := BInhabT_subCodeT_bvar hΔ hρ4 (litTy 1) hnc4
    (by dsimp only [ρ4, ρ3]; orw_ [lenListT_cons, lenListT_cons]; exact succ_le_succ (litTy 1) (by otype) (succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))))
  orw_ [← numT_bvar_eq 1] at heq_b1
  dsimp only [ρ4, ρ3] at heq_b1; rw [show lit 1 = S zero from rfl] at heq_b1
  orw_ [nthExprT_succ_cons, nthExprT_zero_cons] at heq_b1
  have heq_b0 := BInhabT_subCodeT_bvar hΔ hρ4 Obj.zeroTy hnc4
    (by dsimp only [ρ4]; orw_ [lenListT_cons]; exact zero_lt_succ (by otype))
  have hb0_eq : Thm envM Γ (bvarE zero =ₒ numT (encExpr (.bvar 0))) := by
    rw [show zero = lit 0 from rfl]; exact osymmM (numT_bvar_eq 0)
  orw_ [hb0_eq] at heq_b0
  dsimp only [ρ4] at heq_b0; orw_ [nthExprT_zero_cons] at heq_b0
  have hd_a1 := bappTT hd_rc hdcP
  have hd_a2 := bappTT hd_a1 hdcz
  have hd_a3 := bappTT hd_a2 hdcs
  have hd_a4 := bappTT hd_a3 hdcn
  have he1 : Tm envM Γ (appE (recConstT u) (numT (encExpr (.bvar 3)))) := appETy hrcE (numTTy _)
  have he2 : Tm envM Γ (appE (appE (recConstT u) (numT (encExpr (.bvar 3)))) (numT (encExpr (.bvar 2)))) := appETy he1 (numTTy _)
  have he3 : Tm envM Γ (appE (appE (appE (recConstT u) (numT (encExpr (.bvar 3)))) (numT (encExpr (.bvar 2)))) (numT (encExpr (.bvar 1)))) := appETy he2 (numTTy _)
  have he4 : Tm envM Γ (appE (appE (appE (appE (recConstT u) (numT (encExpr (.bvar 3)))) (numT (encExpr (.bvar 2)))) (numT (encExpr (.bvar 1)))) (numT (encExpr (.bvar 0)))) := appETy he3 (numTTy _)
  have ha1C : Tm envM Γ (appTT (recCodeTT (litT (S (pair u zero)))) cP) := appTTTy hrcC hcP
  have ha2C : Tm envM Γ (appTT (appTT (recCodeTT (litT (S (pair u zero)))) cP) cz) := appTTTy ha1C hcz
  have ha3C : Tm envM Γ (appTT (appTT (appTT (recCodeTT (litT (S (pair u zero)))) cP) cz) cs) := appTTTy ha2C hcs
  have ha4C : Tm envM Γ (appTT (appTT (appTT (appTT (recCodeTT (litT (S (pair u zero)))) cP) cz) cs) cn) := appTTTy ha3C hcn
  have heq_a1 := BInhabT_subCodeT_app_congr hΔ hρ4 hrcE (numTTy (encExpr (.bvar 3))) hrcC hcP hnc4 hd_rc hdcP heq_rc heq_b3
  have heq_a2 := BInhabT_subCodeT_app_congr hΔ hρ4 he1 (numTTy (encExpr (.bvar 2))) ha1C hcz hnc4 hd_a1 hdcz heq_a1 heq_b2
  have heq_a3 := BInhabT_subCodeT_app_congr hΔ hρ4 he2 (numTTy (encExpr (.bvar 1))) ha2C hcs hnc4 hd_a2 hdcs heq_a2 heq_b1
  have heq_a4 := BInhabT_subCodeT_app_congr hΔ hρ4 he3 (numTTy (encExpr (.bvar 0))) ha3C hcn hnc4 hd_a3 hdcn heq_a3 heq_b0
  have heq_s10 : Thm envM Γ (BInhabT Δ (EqNT (subCodeT ρ4 zero (litT (numT (encExpr (.app (.bvar 1) (.bvar 0)))))) (appTT cs cn))) := by
    orw_ [numT_enc_app (.bvar 1) (.bvar 0)]
    exact BInhabT_subCodeT_app_congr hΔ hρ4 (numTTy (encExpr (.bvar 1))) (numTTy (encExpr (.bvar 0))) hcs hcn hnc4 hdcs hdcn heq_b1 heq_b0
  have heq_tot := BInhabT_subCodeT_app_congr hΔ hρ4 (numTTy (encExpr (.app (.bvar 1) (.bvar 0)))) he4 (appTTTy hcs hcn) ha4C hnc4
    (bappTT hdcs hdcn) hd_a4 heq_s10 heq_a4
  unfold appE at heq_tot; exact heq_tot

private theorem BInhabT_subCodeT_iotaSuccLhs_body {Γ : List VExpr} {Δ ρ u cP cz cs cn : VExpr}
    (hΔ : Tm envM Γ Δ) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u)
    (hcP : Tm envM Γ cP) (hcz : Tm envM Γ cz) (hcs : Tm envM Γ cs) (hcn : Tm envM Γ cn)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ))
    (hdcP : Thm envM Γ (BDeriv natT Δ cP cP natCode))
    (hdcz : Thm envM Γ (BDeriv natT Δ cz cz natCode))
    (hdcs : Thm envM Γ (BDeriv natT Δ cs cs natCode))
    (hdcn : Thm envM Γ (BDeriv natT Δ cn cn natCode)) :
    Thm envM Γ (BInhabT Δ (EqNT
      (subCodeT (S (pair cn (S (pair cs (S (pair cz (S (pair cP ρ)))))))) zero
        (litT (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3))))) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.app Incomplete.succ (.bvar 0))))))))
      (appTT (appTT (appTT (appTT (recCodeTT (litT (S (pair u zero)))) cP) cz) cs) (appTT (litT (numT succCode)) cn)))) := by
  let ρ1 := S (pair cP ρ)
  let ρ2 := S (pair cz ρ1)
  let ρ3 := S (pair cs ρ2)
  let ρ4 := S (pair cn ρ3)
  have hρ1 : Tm envM Γ ρ1 := STy (pairTy hcP hρ)
  have hρ2 : Tm envM Γ ρ2 := STy (pairTy hcz hρ1)
  have hρ3 : Tm envM Γ ρ3 := STy (pairTy hcs hρ2)
  have hρ4 : Tm envM Γ ρ4 := STy (pairTy hcn hρ3)
  have hnc1 := CtxNatCodeT_cons hΔ hcP hρ hdcP hnc
  have hnc2 := CtxNatCodeT_cons hΔ hcz hρ1 hdcz hnc1
  have hnc3 := CtxNatCodeT_cons hΔ hcs hρ2 hdcs hnc2
  have hnc4 := CtxNatCodeT_cons hΔ hcn hρ3 hdcn hnc3
  have hls : Tm envM Γ (S (pair u zero)) := STy (pairTy hu Obj.zeroTy)
  have hrcE : Tm envM Γ (recConstT u) := recConstTTy hu
  have hrcC : Tm envM Γ (recCodeTT (litT (S (pair u zero)))) := recCodeTTTy (litTTy hls)
  have hd_rc := BDeriv_recCodeTT_defeq hΔ (litTTy hls) (litTTy hls) (BDeriv_litT_ty hΔ hls)
  have heq_rc := BInhabT_subCodeT_recConst hΔ hρ4 hu hnc4
  have heq_b3 := BInhabT_subCodeT_bvar hΔ hρ4 (litTy 3) hnc4
    (by dsimp only [ρ4, ρ3, ρ2, ρ1]; orw_ [lenListT_cons, lenListT_cons, lenListT_cons, lenListT_cons]
        exact succ_le_succ (litTy 3) (by otype) (succ_le_succ (litTy 2) (by otype) (succ_le_succ (litTy 1) (by otype) (succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))))))
  orw_ [← numT_bvar_eq 3] at heq_b3
  dsimp only [ρ4, ρ3, ρ2, ρ1] at heq_b3; rw [show lit 3 = S (S (S zero)) from rfl] at heq_b3
  orw_ [nthExprT_succ_cons, nthExprT_succ_cons, nthExprT_succ_cons, nthExprT_zero_cons] at heq_b3
  have heq_b2 := BInhabT_subCodeT_bvar hΔ hρ4 (litTy 2) hnc4
    (by dsimp only [ρ4, ρ3, ρ2, ρ1]; orw_ [lenListT_cons, lenListT_cons, lenListT_cons]
        exact succ_le_succ (litTy 2) (by otype) (succ_le_succ (litTy 1) (by otype) (succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype)))))
  orw_ [← numT_bvar_eq 2] at heq_b2
  dsimp only [ρ4, ρ3, ρ2, ρ1] at heq_b2; rw [show lit 2 = S (S zero) from rfl] at heq_b2
  orw_ [nthExprT_succ_cons, nthExprT_succ_cons, nthExprT_zero_cons] at heq_b2
  have heq_b1 := BInhabT_subCodeT_bvar hΔ hρ4 (litTy 1) hnc4
    (by dsimp only [ρ4, ρ3]; orw_ [lenListT_cons, lenListT_cons]; exact succ_le_succ (litTy 1) (by otype) (succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))))
  orw_ [← numT_bvar_eq 1] at heq_b1
  dsimp only [ρ4, ρ3] at heq_b1; rw [show lit 1 = S zero from rfl] at heq_b1
  orw_ [nthExprT_succ_cons, nthExprT_zero_cons] at heq_b1
  have heq_b0 := BInhabT_subCodeT_bvar hΔ hρ4 Obj.zeroTy hnc4
    (by dsimp only [ρ4]; orw_ [lenListT_cons]; exact zero_lt_succ (by otype))
  have hb0_eq : Thm envM Γ (bvarE zero =ₒ numT (encExpr (.bvar 0))) := by
    rw [show zero = lit 0 from rfl]; exact osymmM (numT_bvar_eq 0)
  orw_ [hb0_eq] at heq_b0
  dsimp only [ρ4] at heq_b0; orw_ [nthExprT_zero_cons] at heq_b0
  have heq_sc : Thm envM Γ (BInhabT Δ (EqNT (subCodeT ρ4 zero (litT (numT (encExpr Incomplete.succ)))) (litT (numT succCode)))) := by
    have hs : Thm envM Γ (numT (encExpr Incomplete.succ) =ₒ constE (numT (encName ``Nat.succ)) (numT (encList encLevel []))) := by
      unfold Incomplete.succ; exact numT_enc_const ``Nat.succ []
    have h1 := BInhabT_subCodeT_const hΔ hρ4 (numTTy (encName ``Nat.succ)) (numTTy (encList encLevel [])) Obj.zeroTy hnc4
    orw_ [← hs] at h1; exact h1
  have hd_sc := BDeriv_litT_ty hΔ (numTTy succCode)
  have heq_sb0 : Thm envM Γ (BInhabT Δ (EqNT (subCodeT ρ4 zero (litT (numT (encExpr (.app Incomplete.succ (.bvar 0)))))) (appTT (litT (numT succCode)) cn))) := by
    orw_ [numT_enc_app Incomplete.succ (.bvar 0)]
    exact BInhabT_subCodeT_app_congr hΔ hρ4 (numTTy (encExpr Incomplete.succ)) (numTTy (encExpr (.bvar 0))) (litTTy (numTTy succCode)) hcn hnc4 hd_sc hdcn heq_sc heq_b0
  have hd_a1 := bappTT hd_rc hdcP
  have hd_a2 := bappTT hd_a1 hdcz
  have hd_a3 := bappTT hd_a2 hdcs
  have he1 : Tm envM Γ (appE (recConstT u) (numT (encExpr (.bvar 3)))) := appETy hrcE (numTTy _)
  have he2 : Tm envM Γ (appE (appE (recConstT u) (numT (encExpr (.bvar 3)))) (numT (encExpr (.bvar 2)))) := appETy he1 (numTTy _)
  have he3 : Tm envM Γ (appE (appE (appE (recConstT u) (numT (encExpr (.bvar 3)))) (numT (encExpr (.bvar 2)))) (numT (encExpr (.bvar 1)))) := appETy he2 (numTTy _)
  have ha1C : Tm envM Γ (appTT (recCodeTT (litT (S (pair u zero)))) cP) := appTTTy hrcC hcP
  have ha2C : Tm envM Γ (appTT (appTT (recCodeTT (litT (S (pair u zero)))) cP) cz) := appTTTy ha1C hcz
  have ha3C : Tm envM Γ (appTT (appTT (appTT (recCodeTT (litT (S (pair u zero)))) cP) cz) cs) := appTTTy ha2C hcs
  have heq_a1 := BInhabT_subCodeT_app_congr hΔ hρ4 hrcE (numTTy (encExpr (.bvar 3))) hrcC hcP hnc4 hd_rc hdcP heq_rc heq_b3
  have heq_a2 := BInhabT_subCodeT_app_congr hΔ hρ4 he1 (numTTy (encExpr (.bvar 2))) ha1C hcz hnc4 hd_a1 hdcz heq_a1 heq_b2
  have heq_a3 := BInhabT_subCodeT_app_congr hΔ hρ4 he2 (numTTy (encExpr (.bvar 1))) ha2C hcs hnc4 hd_a2 hdcs heq_a2 heq_b1
  have heq_a4 := BInhabT_subCodeT_app_congr hΔ hρ4 he3 (numTTy (encExpr (.app Incomplete.succ (.bvar 0)))) ha3C (appTTTy (litTTy (numTTy succCode)) hcn) hnc4 hd_a3
    (bappTT hd_sc hdcn) heq_a3 heq_sb0
  unfold appE at heq_a4; exact heq_a4

/-- Generic 3-lambda Case-1 realizability wrapper for `iotaZeroLhsT` and `iotaZeroRhsT` (`levT u = 1`). -/
private theorem ev_iotaZero_u1_gen {Γ : List VExpr} {Δ ρ u body : VExpr}
    (hΔ : Tm envM Γ Δ) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u) (hbody : Tm envM Γ body)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ))
    (hcore : ∀ {Δ3 ρ3 P cP cz cs : VExpr}, Tm envM Γ Δ3 → Tm envM Γ ρ3 →
        Tm envM Γ P → Tm envM Γ cP → Tm envM Γ cz → Tm envM Γ cs →
        Thm envM Γ (CtxNatCodeT Δ3 ρ3) →
        Thm envM Γ (BDeriv natT Δ3 P P relTyCode) →
        Thm envM Γ (BDeriv natT Δ3 cP cP natCode) →
        Thm envM Γ (BDeriv natT Δ3 cz cz natCode) →
        Thm envM Γ (BDeriv natT Δ3 cs cs natCode) →
        Thm envM Γ (BInhabT Δ3 (EvT (appE P (numT (encExpr Incomplete.zero))) cz)) →
        Thm envM Γ (BInhabT Δ3 (EvT (appE P (numT (encExpr Incomplete.zero)))
          (subCodeT (S (pair cs (S (pair cz (S (pair cP ρ3)))))) zero (litT body))))) :
    Thm envM Γ (BInhabT Δ (EvT kIz_u1
      (subCodeT ρ zero (litT (tagT 7 4 (pair (motiveTyT u) (tagT 7 4 (pair (numT (encExpr zeroTy)) (tagT 7 4 (pair (numT (encExpr succTy)) body)))))))))) := by
  let e0 := tagT 7 4 (pair (motiveTyT u) (tagT 7 4 (pair (numT (encExpr zeroTy)) (tagT 7 4 (pair (numT (encExpr succTy)) body)))))
  let e1 := tagT 7 4 (pair (numT (encExpr zeroTy)) (tagT 7 4 (pair (numT (encExpr succTy)) body)))
  let e2 := tagT 7 4 (pair (numT (encExpr succTy)) body)
  have he2 : Tm envM Γ e2 := by dsimp only [e2]; otype
  have he1 : Tm envM Γ e1 := by dsimp only [e1]; otype
  have he0 : Tm envM Γ e0 := by dsimp only [e0]; otype
  unfold kIz_u1
  -- Step 1: intro `P : relTyCode`, `cP`, `hP`
  refine bkr_large_intro
    (le1T_imax_of_le1 lvl1CodeTy lvlImax11CodeTy le1T_lvl1 le1T_lvlImax11) (BDeriv_relTyCode_ty hΔ) (BDeriv_rM_u1_ty hΔ) (BDeriv_kIz_u1_body1 hΔ)
    (BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy (litTTy he0) hnc (BDeriv_litT_ty hΔ he0))
    (BInhabT_EvalT_subCode_lam hΔ hρ (motiveTyT_ty hu) he1 hnc) ?_
  -- Context `Δ1` (+3 above `Δ`)
  let evP := EvT (appE (liftT (lit 2) rM_u1 zero) (bvarE (lit 1))) (bvarE zero)
  let Δ1 := S (pair evP (S (pair natCode (S (pair relTyCode Δ)))))
  have hevP : Tm envM Γ evP := by dsimp only [evP]; otype
  have hΔ1 : Tm envM Γ Δ1 := STy (pairTy hevP (STy (pairTy natCodeTy (STy (pairTy relTyCodeTy hΔ)))))
  have hρ1 : Tm envM Γ (liftListT (lit 3) zero ρ) := liftListTTy (litTy 3) Obj.zeroTy hρ
  have hctx1 := CtxExtRel_cons3 hΔ relTyCodeTy natCodeTy hevP
  have hnc1 := CtxNatCodeT_weak_CtxExtRel (litTy 3) hΔ hΔ1 hρ hctx1 hnc
  have hcP1 := bvar_nat1 (S (pair relTyCode Δ)) evP (STy (pairTy relTyCodeTy hΔ)) hevP
  have hP1 := bvar_relTy2 hΔ natCodeTy hevP
  have hsub1 := BInhabT_EvalSub_lam_subCode_app hΔ1 hρ1 (motiveTyT_ty hu) he1 (bvarETy (litTy 1)) hnc1 hcP1
  orw_ [← liftT_subCodeT_litT] at hsub1
  orw_ [liftT_kIz_u1_body1_inst]
  have hd_s0_1 := BDeriv_subCodeT_ty hΔ1 hρ1 Obj.zeroTy (litTTy he0) hnc1 (BDeriv_litT_ty hΔ1 he0)
  orw_ [← liftT_subCodeT_litT] at hd_s0_1
  have hρ1' : Tm envM Γ (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ))) := STy (pairTy (bvarETy (litTy 1)) hρ1)
  have hnc1' := CtxNatCodeT_cons hΔ1 (bvarETy (litTy 1)) hρ1 hcP1 hnc1
  have hd_s1_1 := BDeriv_subCodeT_ty hΔ1 hρ1' Obj.zeroTy (litTTy he1) hnc1' (BDeriv_litT_ty hΔ1 he1)
  refine bevalsub_ev (BDeriv_kIz_u1_body1_at hΔ1 (bvarETy (litTy 2)) hP1) (bappTT hd_s0_1 hcP1) hd_s1_1 hsub1 ?_
  -- Step 2: intro `cz`, `hz` on `subCodeT (S (pair cP ρ1)) 0 (litT e1)`
  refine bkr_small_intro (BDeriv_app_rel_zero hΔ1 (bvarETy (litTy 2)) hP1) (BDeriv_kIz_u1_body2 hΔ1 (bvarETy (litTy 2)) hP1)
    hd_s1_1 (BInhabT_EvalT_subCode_lam hΔ1 hρ1' (numTTy (encExpr zeroTy)) he2 hnc1') ?_
  -- Context `Δ2` (+2 above `Δ1`, total +5 above `Δ`)
  let evZ := EvT (liftT (lit 1) (appE (bvarE (lit 2)) (numT (encExpr Incomplete.zero))) zero) (bvarE zero)
  let Δ2 := S (pair evZ (S (pair natCode Δ1)))
  have hevZ : Tm envM Γ evZ := by dsimp only [evZ]; otype
  have hΔ2 : Tm envM Γ Δ2 := STy (pairTy hevZ (STy (pairTy natCodeTy hΔ1)))
  have hρ2 : Tm envM Γ (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ)))) := liftListTTy (litTy 2) Obj.zeroTy hρ1'
  have hctx2 := CtxExtRel_cons2 hΔ1 natCodeTy hevZ
  have hnc2 := CtxNatCodeT_weak_CtxExtRel (litTy 2) hΔ1 hΔ2 hρ1' hctx2 hnc1'
  have hcz2 := bvar_nat1 Δ1 evZ hΔ1 hevZ
  have hP2 := bvar_relTy4 hΔ natCodeTy hevP natCodeTy hevZ
  have hsub2 := BInhabT_EvalSub_lam_subCode_app hΔ2 hρ2 (numTTy (encExpr zeroTy)) he2 (bvarETy (litTy 1)) hnc2 hcz2
  orw_ [← liftT_subCodeT_litT] at hsub2
  orw_ [liftT_kIz_u1_body2_inst]
  have hd_s1_2 := BDeriv_subCodeT_ty hΔ2 hρ2 Obj.zeroTy (litTTy he1) hnc2 (BDeriv_litT_ty hΔ2 he1)
  orw_ [← liftT_subCodeT_litT] at hd_s1_2
  have hρ2' : Tm envM Γ (S (pair (bvarE (lit 1)) (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ)))))) := STy (pairTy (bvarETy (litTy 1)) hρ2)
  have hnc2' := CtxNatCodeT_cons hΔ2 (bvarETy (litTy 1)) hρ2 hcz2 hnc2
  have hd_s2_2 := BDeriv_subCodeT_ty hΔ2 hρ2' Obj.zeroTy (litTTy he2) hnc2' (BDeriv_litT_ty hΔ2 he2)
  refine bevalsub_ev (BDeriv_kIz_u1_body2_at hΔ2 (bvarETy (litTy 4)) hP2) (bappTT hd_s1_2 hcz2) hd_s2_2 hsub2 ?_
  -- Step 3: intro `cs`, `hs` on `subCodeT (S (pair cz ρ2)) 0 (litT e2)`
  refine bkr_small_intro (BDeriv_kS_u1_at hΔ2 (bvarETy (litTy 4)) hP2) (BDeriv_kIz_u1_body3 hΔ2 (bvarETy (litTy 4)) hP2)
    hd_s2_2 (BInhabT_EvalT_subCode_lam hΔ2 hρ2' (numTTy (encExpr succTy)) hbody hnc2') ?_
  -- Context `Δ3` (+2 above `Δ2`, total +7 above `Δ`): `hs=0, cs=1, hz=2, cz=3, cP=5, P=6`
  let evS := EvT (liftT (lit 1) (krPiPropLargeT natCode rzNatCode
    (krPiPropSmallT (appE (liftT (lit 1) (bvarE (lit 4)) zero) (bvarE zero))
      (appE (liftT (lit 2) (bvarE (lit 4)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))) zero) (bvarE zero)
  let Δ3 := S (pair evS (S (pair natCode Δ2)))
  have hevS : Tm envM Γ evS := by dsimp only [evS]; otype
  have hΔ3 : Tm envM Γ Δ3 := STy (pairTy hevS (STy (pairTy natCodeTy hΔ2)))
  have hρ3_from2 : Tm envM Γ (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ))))))) :=
    liftListTTy (litTy 2) Obj.zeroTy hρ2'
  have hρ3_orig : Tm envM Γ (liftListT (lit 7) zero ρ) := liftListTTy (litTy 7) Obj.zeroTy hρ
  have hctx3 := CtxExtRel_cons2 hΔ2 natCodeTy hevS
  have hctx3_tot : Thm envM Γ (CtxExtRel (lit 7) Δ Δ3) := by
    have h12 := CtxExtRel_trans (litTy 3) (litTy 2) hΔ hΔ1 hΔ2 hctx1 hctx2
    orw_ [add_lit 2 3] at h12
    have h123 := CtxExtRel_trans (litTy 5) (litTy 2) hΔ hΔ2 hΔ3 h12 hctx3
    orw_ [add_lit 2 5] at h123; exact h123
  have hnc3_orig := CtxNatCodeT_weak_CtxExtRel (litTy 7) hΔ hΔ3 hρ hctx3_tot hnc
  have hcP3 := bvar_nat5_from1 hΔ3 hcP1 hctx2 hctx3 hΔ1 hΔ2
  have hcz3 := bvar_nat3_from1 hΔ3 hcz2 hctx3 hΔ2
  have hcs3 := bvar_nat1 Δ2 evS hΔ2 hevS
  have hP3 := bvar_relTy6 hΔ natCodeTy hevP natCodeTy hevZ natCodeTy hevS
  have hBase3 := bvar_hyp_u1_base_d7 (STy (pairTy natCodeTy hΔ1)) natCodeTy hevS
  have hnc3_from2 := CtxNatCodeT_weak_CtxExtRel (litTy 2) hΔ2 hΔ3 hρ2' hctx3 hnc2'
  have hsub3 := BInhabT_EvalSub_lam_subCode_app hΔ3 hρ3_from2 (numTTy (encExpr succTy)) hbody (bvarETy (litTy 1)) hnc3_from2 hcs3
  have hlift_e2 : Thm envM Γ (liftT (lit 2) (subCodeT (S (pair (bvarE (lit 1)) (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ)))))) zero (litT e2)) zero =ₒ
      subCodeT (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ))))))) zero (litT e2)) := by
    orw_ [liftT_subCodeT, Obj.liftT_litT]
  have hrho3_eq : Thm envM Γ (S (pair (bvarE (lit 1)) (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ)))))))) =ₒ
      S (pair (bvarE (lit 1)) (S (pair (bvarE (lit 3)) (S (pair (bvarE (lit 5)) (liftListT (lit 7) zero ρ))))))) := by
    orw_ [liftListT_cons, liftListT_liftListT_absorb, add_lit 2 2,
      liftListT_cons, liftListT_liftListT_absorb, add_lit 4 3,
      liftT_bvarE_ge (litTy 2) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 2 1,
      liftT_bvarE_ge (litTy 4) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 4 1]
  orw_ [← hlift_e2, hrho3_eq] at hsub3
  have hd_s2_3 := BDeriv_subCodeT_ty hΔ3 hρ3_from2 Obj.zeroTy (litTTy he2) hnc3_from2 (BDeriv_litT_ty hΔ3 he2)
  orw_ [← hlift_e2] at hd_s2_3
  have hnc3_full := CtxNatCodeT_cons hΔ3 (bvarETy (litTy 1)) (STy (pairTy (bvarETy (litTy 3)) (STy (pairTy (bvarETy (litTy 5)) hρ3_orig)))) hcs3
    (CtxNatCodeT_cons hΔ3 (bvarETy (litTy 3)) (STy (pairTy (bvarETy (litTy 5)) hρ3_orig)) hcz3
      (CtxNatCodeT_cons hΔ3 (bvarETy (litTy 5)) hρ3_orig hcP3 hnc3_orig))
  have hd_body3 := BDeriv_subCodeT_ty hΔ3 (STy (pairTy (bvarETy (litTy 1)) (STy (pairTy (bvarETy (litTy 3)) (STy (pairTy (bvarETy (litTy 5)) hρ3_orig)))))) Obj.zeroTy (litTTy hbody) hnc3_full (BDeriv_litT_ty hΔ3 hbody)
  orw_ [liftT_kIz_u1_body3_inst]
  have hgoal := hcore hΔ3 hρ3_orig (bvarETy (litTy 6)) (bvarETy (litTy 5)) (bvarETy (litTy 3)) (bvarETy (litTy 1))
    hnc3_orig hP3 hcP3 hcz3 hcs3 hBase3
  exact bevalsub_ev (BDeriv_app_rel_zero hΔ3 (bvarETy (litTy 6)) hP3) (bappTT hd_s2_3 hcs3) hd_body3 hsub3 hgoal

private theorem ev_iotaZeroRhs_u1 {Γ : List VExpr} {Δ ρ u : VExpr}
    (hΔ : Tm envM Γ Δ) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (BInhabT Δ (EvT kIz_u1 (subCodeT ρ zero (litT (iotaZeroRhsT u))))) := by
  unfold iotaZeroRhsT
  refine ev_iotaZero_u1_gen hΔ hρ hu (numTTy (encExpr (.bvar 1))) hnc ?_
  intro Δ3 ρ3 P cP cz cs hΔ3 hρ3 hP hcP hcz hcs hnc3 hdP hdcP hdcz hdcs hBase
  let ρ3' := S (pair cs (S (pair cz (S (pair cP ρ3)))))
  have hρ3' : Tm envM Γ ρ3' := STy (pairTy hcs (STy (pairTy hcz (STy (pairTy hcP hρ3)))))
  have hnc3' := CtxNatCodeT_cons hΔ3 hcs (STy (pairTy hcz (STy (pairTy hcP hρ3)))) hdcs (CtxNatCodeT_cons hΔ3 hcz (STy (pairTy hcP hρ3)) hdcz (CtxNatCodeT_cons hΔ3 hcP hρ3 hdcP hnc3))
  have heq_bv1 := BInhabT_subCodeT_bvar hΔ3 hρ3' (litTy 1) hnc3'
    (by dsimp only [ρ3']; orw_ [lenListT_cons, lenListT_cons]; exact succ_le_succ (litTy 1) (by otype) (succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))))
  orw_ [← numT_bvar_eq 1] at heq_bv1
  dsimp only [ρ3'] at heq_bv1; rw [show lit 1 = S zero from rfl] at heq_bv1
  orw_ [nthExprT_succ_cons, nthExprT_zero_cons] at heq_bv1
  have hsubT : Tm envM Γ (subCodeT ρ3' zero (litT (numT (encExpr (.bvar 1))))) := subCodeTTy hρ3' Obj.zeroTy (litTTy (numTTy (encExpr (.bvar 1))))
  have hd_sub := BDeriv_subCodeT_ty hΔ3 hρ3' Obj.zeroTy (litTTy (numTTy (encExpr (.bvar 1)))) hnc3' (BDeriv_litT_ty hΔ3 (numTTy (encExpr (.bvar 1))))
  exact BInhabT_Ev_congr hΔ3 (appETy hP (numTTy _)) hcz hsubT (BDeriv_app_rel_zero hΔ3 hP hdP) hdcz hd_sub
    (BInhabT_EqNT_symm hΔ3 hsubT hcz hd_sub hdcz heq_bv1) hBase

private theorem ev_iotaZeroLhs_u1 {Γ : List VExpr} {Δ ρ u : VExpr}
    (hΔ : Tm envM Γ Δ) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (BInhabT Δ (EvT kIz_u1 (subCodeT ρ zero (litT (iotaZeroLhsT u))))) := by
  unfold iotaZeroLhsT
  let body := tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))) (numT (encExpr Incomplete.zero)))
  have hbody : Tm envM Γ body := by dsimp only [body]; otype
  refine ev_iotaZero_u1_gen hΔ hρ hu hbody hnc ?_
  intro Δ3 ρ3 P cP cz cs hΔ3 hρ3 hP hcP hcz hcs hnc3 hdP hdcP hdcz hdcs hBase
  let ρ3' := S (pair cs (S (pair cz (S (pair cP ρ3)))))
  have hρ3' : Tm envM Γ ρ3' := STy (pairTy hcs (STy (pairTy hcz (STy (pairTy hcP hρ3)))))
  have hls : Tm envM Γ (S (pair u zero)) := STy (pairTy hu Obj.zeroTy)
  have hd_ls := BDeriv_litT_ty hΔ3 hls
  have hP0T : Tm envM Γ (appE P (numT (encExpr Incomplete.zero))) := appETy hP (numTTy _)
  have hi0 := BInhabT_Ev_iotaZero_bw hΔ3 hP0T (litTTy hls) hcP hcz hcs
    (BDeriv_app_rel_zero hΔ3 hP hdP) hd_ls hdcP hdcz hdcs hBase
  have hnc3' := CtxNatCodeT_cons hΔ3 hcs (STy (pairTy hcz (STy (pairTy hcP hρ3)))) hdcs (CtxNatCodeT_cons hΔ3 hcz (STy (pairTy hcP hρ3)) hdcz (CtxNatCodeT_cons hΔ3 hcP hρ3 hdcP hnc3))
  have hrecC : Tm envM Γ (appTT (appTT (appTT (appTT (recCodeTT (litT (S (pair u zero)))) cP) cz) cs) (litT (numT zeroCode))) :=
    appTTTy (appTTTy (appTTTy (appTTTy (recCodeTTTy (litTTy hls)) hcP) hcz) hcs) (litTTy (numTTy zeroCode))
  have hsubT : Tm envM Γ (subCodeT ρ3' zero (litT body)) := subCodeTTy hρ3' Obj.zeroTy (litTTy hbody)
  have hd_rec := BDeriv_rec4_code_ty hΔ3 (litTTy hls) hcP hcz hcs (litTTy (numTTy zeroCode)) hd_ls hdcP hdcz hdcs (BDeriv_litT_ty hΔ3 (numTTy zeroCode))
  have hd_sub := BDeriv_subCodeT_ty hΔ3 hρ3' Obj.zeroTy (litTTy hbody) hnc3' (BDeriv_litT_ty hΔ3 hbody)
  have heq := BInhabT_subCodeT_iotaZeroLhs_body hΔ3 hρ3 hu hcP hcz hcs hnc3 hdcP hdcz hdcs
  exact BInhabT_Ev_congr hΔ3 hP0T hrecC hsubT (BDeriv_app_rel_zero hΔ3 hP hdP) hd_rec hd_sub
    (BInhabT_EqNT_symm hΔ3 hsubT hrecC hd_sub hd_rec heq) hi0

/-- Generic 4-lambda Case-1 realizability wrapper for `iotaSuccLhsT` and `iotaSuccRhsT` (`levT u = 1`). -/
private theorem ev_iotaSucc_u1_gen {Γ : List VExpr} {Δ ρ u body : VExpr}
    (hΔ : Tm envM Γ Δ) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u) (hbody : Tm envM Γ body)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ))
    (hcore : ∀ {Δ4 ρ4 P cP cz cs n cn : VExpr}, Tm envM Γ Δ4 → Tm envM Γ ρ4 →
        Tm envM Γ P → Tm envM Γ cP → Tm envM Γ cz → Tm envM Γ cs → Tm envM Γ n → Tm envM Γ cn →
        Thm envM Γ (CtxNatCodeT Δ4 ρ4) →
        Thm envM Γ (BDeriv natT Δ4 P P relTyCode) →
        Thm envM Γ (BDeriv natT Δ4 cP cP natCode) →
        Thm envM Γ (BDeriv natT Δ4 cz cz natCode) →
        Thm envM Γ (BDeriv natT Δ4 cs cs natCode) →
        Thm envM Γ (BDeriv natT Δ4 n n natCode) →
        Thm envM Γ (BDeriv natT Δ4 cn cn natCode) →
        Thm envM Γ (BInhabT Δ4 (EvT (appE P (numT (encExpr Incomplete.zero))) cz)) →
        Thm envM Γ (BInhabT Δ4 (EvT (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 1) P zero) (bvarE zero))
            (appE (liftT (lit 2) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))) cs)) →
        Thm envM Γ (BInhabT Δ4 (EvT (appE rzNatCode n) cn)) →
        Thm envM Γ (BInhabT Δ4 (EvT (appE P (appE (numT (encExpr Incomplete.succ)) n))
          (subCodeT (S (pair cn (S (pair cs (S (pair cz (S (pair cP ρ4)))))))) zero (litT body))))) :
    Thm envM Γ (BInhabT Δ (EvT kIs_u1
      (subCodeT ρ zero (litT (tagT 7 4 (pair (motiveTyT u) (tagT 7 4 (pair (numT (encExpr zeroTy))
        (tagT 7 4 (pair (numT (encExpr succTy)) (tagT 7 4 (pair (numT (encExpr nat)) body)))))))))))) := by
  let e3 := tagT 7 4 (pair (numT (encExpr nat)) body)
  let e2 := tagT 7 4 (pair (numT (encExpr succTy)) e3)
  let e1 := tagT 7 4 (pair (numT (encExpr zeroTy)) e2)
  let e0 := tagT 7 4 (pair (motiveTyT u) e1)
  have he3 : Tm envM Γ e3 := by dsimp only [e3]; otype
  have he2 : Tm envM Γ e2 := by dsimp only [e2]; otype
  have he1 : Tm envM Γ e1 := by dsimp only [e1]; otype
  have he0 : Tm envM Γ e0 := by dsimp only [e0]; otype
  unfold kIs_u1
  refine bkr_large_intro
    (le1T_imax_of_le1 lvl1CodeTy lvlImax11CodeTy le1T_lvl1 le1T_lvlImax11) (BDeriv_relTyCode_ty hΔ) (BDeriv_rM_u1_ty hΔ) (BDeriv_kIs_u1_body1 hΔ)
    (BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy (litTTy he0) hnc (BDeriv_litT_ty hΔ he0))
    (BInhabT_EvalT_subCode_lam hΔ hρ (motiveTyT_ty hu) he1 hnc) ?_
  let evP := EvT (appE (liftT (lit 2) rM_u1 zero) (bvarE (lit 1))) (bvarE zero)
  let Δ1 := S (pair evP (S (pair natCode (S (pair relTyCode Δ)))))
  have hevP : Tm envM Γ evP := by dsimp only [evP]; otype
  have hΔ1 : Tm envM Γ Δ1 := STy (pairTy hevP (STy (pairTy natCodeTy (STy (pairTy relTyCodeTy hΔ)))))
  have hρ1 : Tm envM Γ (liftListT (lit 3) zero ρ) := liftListTTy (litTy 3) Obj.zeroTy hρ
  have hctx1 := CtxExtRel_cons3 hΔ relTyCodeTy natCodeTy hevP
  have hnc1 := CtxNatCodeT_weak_CtxExtRel (litTy 3) hΔ hΔ1 hρ hctx1 hnc
  have hcP1 := bvar_nat1 (S (pair relTyCode Δ)) evP (STy (pairTy relTyCodeTy hΔ)) hevP
  have hP1 := bvar_relTy2 hΔ natCodeTy hevP
  have hsub1 := BInhabT_EvalSub_lam_subCode_app hΔ1 hρ1 (motiveTyT_ty hu) he1 (bvarETy (litTy 1)) hnc1 hcP1
  orw_ [← liftT_subCodeT_litT] at hsub1
  orw_ [liftT_kIs_u1_body1_inst]
  have hd_s0_1 := BDeriv_subCodeT_ty hΔ1 hρ1 Obj.zeroTy (litTTy he0) hnc1 (BDeriv_litT_ty hΔ1 he0)
  orw_ [← liftT_subCodeT_litT] at hd_s0_1
  have hρ1' : Tm envM Γ (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ))) := STy (pairTy (bvarETy (litTy 1)) hρ1)
  have hnc1' := CtxNatCodeT_cons hΔ1 (bvarETy (litTy 1)) hρ1 hcP1 hnc1
  have hd_s1_1 := BDeriv_subCodeT_ty hΔ1 hρ1' Obj.zeroTy (litTTy he1) hnc1' (BDeriv_litT_ty hΔ1 he1)
  refine bevalsub_ev (BDeriv_kIs_u1_body1_at hΔ1 (bvarETy (litTy 2)) hP1) (bappTT hd_s0_1 hcP1) hd_s1_1 hsub1 ?_
  refine bkr_small_intro (BDeriv_app_rel_zero hΔ1 (bvarETy (litTy 2)) hP1) (BDeriv_kIs_u1_body2 hΔ1 (bvarETy (litTy 2)) hP1)
    hd_s1_1 (BInhabT_EvalT_subCode_lam hΔ1 hρ1' (numTTy (encExpr zeroTy)) he2 hnc1') ?_
  let evZ := EvT (liftT (lit 1) (appE (bvarE (lit 2)) (numT (encExpr Incomplete.zero))) zero) (bvarE zero)
  let Δ2 := S (pair evZ (S (pair natCode Δ1)))
  have hevZ : Tm envM Γ evZ := by dsimp only [evZ]; otype
  have hΔ2 : Tm envM Γ Δ2 := STy (pairTy hevZ (STy (pairTy natCodeTy hΔ1)))
  have hρ2 : Tm envM Γ (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ)))) := liftListTTy (litTy 2) Obj.zeroTy hρ1'
  have hctx2 := CtxExtRel_cons2 hΔ1 natCodeTy hevZ
  have hnc2 := CtxNatCodeT_weak_CtxExtRel (litTy 2) hΔ1 hΔ2 hρ1' hctx2 hnc1'
  have hcz2 := bvar_nat1 Δ1 evZ hΔ1 hevZ
  have hP2 := bvar_relTy4 hΔ natCodeTy hevP natCodeTy hevZ
  have hsub2 := BInhabT_EvalSub_lam_subCode_app hΔ2 hρ2 (numTTy (encExpr zeroTy)) he2 (bvarETy (litTy 1)) hnc2 hcz2
  orw_ [← liftT_subCodeT_litT] at hsub2
  orw_ [liftT_kIs_u1_body2_inst]
  have hd_s1_2 := BDeriv_subCodeT_ty hΔ2 hρ2 Obj.zeroTy (litTTy he1) hnc2 (BDeriv_litT_ty hΔ2 he1)
  orw_ [← liftT_subCodeT_litT] at hd_s1_2
  have hρ2' : Tm envM Γ (S (pair (bvarE (lit 1)) (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ)))))) := STy (pairTy (bvarETy (litTy 1)) hρ2)
  have hnc2' := CtxNatCodeT_cons hΔ2 (bvarETy (litTy 1)) hρ2 hcz2 hnc2
  have hd_s2_2 := BDeriv_subCodeT_ty hΔ2 hρ2' Obj.zeroTy (litTTy he2) hnc2' (BDeriv_litT_ty hΔ2 he2)
  refine bevalsub_ev (BDeriv_kIs_u1_body2_at hΔ2 (bvarETy (litTy 4)) hP2) (bappTT hd_s1_2 hcz2) hd_s2_2 hsub2 ?_
  refine bkr_small_intro (BDeriv_kS_u1_at hΔ2 (bvarETy (litTy 4)) hP2) (BDeriv_kIs_u1_body3 hΔ2 (bvarETy (litTy 4)) hP2)
    hd_s2_2 (BInhabT_EvalT_subCode_lam hΔ2 hρ2' (numTTy (encExpr succTy)) he3 hnc2') ?_
  let evS := EvT (liftT (lit 1) (krPiPropLargeT natCode rzNatCode
    (krPiPropSmallT (appE (liftT (lit 1) (bvarE (lit 4)) zero) (bvarE zero))
      (appE (liftT (lit 2) (bvarE (lit 4)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))) zero) (bvarE zero)
  let Δ3 := S (pair evS (S (pair natCode Δ2)))
  have hevS : Tm envM Γ evS := by dsimp only [evS]; otype
  have hΔ3 : Tm envM Γ Δ3 := STy (pairTy hevS (STy (pairTy natCodeTy hΔ2)))
  have hρ3 : Tm envM Γ (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ))))))) :=
    liftListTTy (litTy 2) Obj.zeroTy hρ2'
  have hctx3 := CtxExtRel_cons2 hΔ2 natCodeTy hevS
  have hnc3 := CtxNatCodeT_weak_CtxExtRel (litTy 2) hΔ2 hΔ3 hρ2' hctx3 hnc2'
  have hcs3 := bvar_nat1 Δ2 evS hΔ2 hevS
  have hP3 := bvar_relTy6 hΔ natCodeTy hevP natCodeTy hevZ natCodeTy hevS
  have hsub3 := BInhabT_EvalSub_lam_subCode_app hΔ3 hρ3 (numTTy (encExpr succTy)) he3 (bvarETy (litTy 1)) hnc3 hcs3
  orw_ [← liftT_subCodeT_litT] at hsub3
  orw_ [liftT_kIs_u1_body3_inst]
  have hd_s2_3 := BDeriv_subCodeT_ty hΔ3 hρ3 Obj.zeroTy (litTTy he2) hnc3 (BDeriv_litT_ty hΔ3 he2)
  orw_ [← liftT_subCodeT_litT] at hd_s2_3
  have hρ3' : Tm envM Γ (S (pair (bvarE (lit 1)) (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ))))))))) :=
    STy (pairTy (bvarETy (litTy 1)) hρ3)
  have hnc3' := CtxNatCodeT_cons hΔ3 (bvarETy (litTy 1)) hρ3 hcs3 hnc3
  have hd_s3_3 := BDeriv_subCodeT_ty hΔ3 hρ3' Obj.zeroTy (litTTy he3) hnc3' (BDeriv_litT_ty hΔ3 he3)
  refine bevalsub_ev (BDeriv_kIs_u1_body3_at hΔ3 (bvarETy (litTy 6)) hP3) (bappTT hd_s2_3 hcs3) hd_s3_3 hsub3 ?_
  refine bkr_large_intro le1T_lvl1 (BDeriv_natCode_ty hΔ3) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty hΔ3))
    (BDeriv_app_rel_sb0 hΔ3 (bvarETy (litTy 6)) hP3)
    hd_s3_3 (BInhabT_EvalT_subCode_lam hΔ3 hρ3' (numTTy (encExpr nat)) hbody hnc3') ?_
  -- Context `Δ4` (+3 above `Δ3`, total +10 above `Δ`): `hn=0, cn=1, n=2, hs=3, cs=4, hz=5, cz=6, cP=8, P=9`
  let evN := EvT (appE (liftT (lit 2) rzNatCode zero) (bvarE (lit 1))) (bvarE zero)
  let Δ4 := S (pair evN (S (pair natCode (S (pair natCode Δ3)))))
  have hevN : Tm envM Γ evN := by dsimp only [evN]; otype
  have hΔ4 : Tm envM Γ Δ4 := STy (pairTy hevN (STy (pairTy natCodeTy (STy (pairTy natCodeTy hΔ3)))))
  have hρ4_orig : Tm envM Γ (liftListT (lit 10) zero ρ) := liftListTTy (litTy 10) Obj.zeroTy hρ
  have hρ4_from3 : Tm envM Γ (liftListT (lit 3) zero (S (pair (bvarE (lit 1)) (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ)))))))))) :=
    liftListTTy (litTy 3) Obj.zeroTy hρ3'
  have hctx4 := CtxExtRel_cons3 hΔ3 natCodeTy natCodeTy hevN
  have hctx4_tot : Thm envM Γ (CtxExtRel (lit 10) Δ Δ4) := by
    have h12 := CtxExtRel_trans (litTy 3) (litTy 2) hΔ hΔ1 hΔ2 hctx1 hctx2
    orw_ [add_lit 2 3] at h12
    have h123 := CtxExtRel_trans (litTy 5) (litTy 2) hΔ hΔ2 hΔ3 h12 hctx3
    orw_ [add_lit 2 5] at h123
    have h1234 := CtxExtRel_trans (litTy 7) (litTy 3) hΔ hΔ3 hΔ4 h123 hctx4
    orw_ [add_lit 3 7] at h1234; exact h1234
  have hnc4_orig := CtxNatCodeT_weak_CtxExtRel (litTy 10) hΔ hΔ4 hρ hctx4_tot hnc
  have hnc4_from3 := CtxNatCodeT_weak_CtxExtRel (litTy 3) hΔ3 hΔ4 hρ3' hctx4 hnc3'
  have hcn4 := bvar_nat1 (S (pair natCode Δ3)) evN (STy (pairTy natCodeTy hΔ3)) hevN
  have hn4 := bvar_nat2 Δ3 evN natCode hΔ3 hevN natCodeTy
  have hcs4 := bvar_nat4_from1 hΔ4 hcs3 hctx4 hΔ3
  have hcz4 := bvar_nat6_from1 hΔ4 hcz2 hctx3 hctx4 hΔ2 hΔ3
  have hcP4 := bvar_nat8_from1 hΔ4 hcP1 hctx2 hctx3 hctx4 hΔ1 hΔ2 hΔ3
  have hP4 := bvar_relTy9 hΔ natCodeTy hevP natCodeTy hevZ natCodeTy hevS natCodeTy natCodeTy hevN
  have hsub4 := BInhabT_EvalSub_lam_subCode_app hΔ4 hρ4_from3 (numTTy (encExpr nat)) hbody (bvarETy (litTy 1)) hnc4_from3 hcn4
  let ρ3_w := S (pair (bvarE (lit 1)) (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ))))))))
  have hlift_e3 : Thm envM Γ (liftT (lit 3) (subCodeT ρ3_w zero (litT e3)) zero =ₒ subCodeT (liftListT (lit 3) zero ρ3_w) zero (litT e3)) := by
    orw_ [liftT_subCodeT, Obj.liftT_litT]
  have hrho4_eq := liftListT_rho4_eq hρ
  orw_ [← hlift_e3, hrho4_eq] at hsub4
  have hd_s3_4 := BDeriv_subCodeT_ty hΔ4 hρ4_from3 Obj.zeroTy (litTTy he3) hnc4_from3 (BDeriv_litT_ty hΔ4 he3)
  orw_ [← hlift_e3] at hd_s3_4
  have hρ4_1 : Tm envM Γ (S (pair (bvarE (lit 8)) (liftListT (lit 10) zero ρ))) := STy (pairTy (bvarETy (litTy 8)) hρ4_orig)
  have hρ4_2 : Tm envM Γ (S (pair (bvarE (lit 6)) (S (pair (bvarE (lit 8)) (liftListT (lit 10) zero ρ))))) := STy (pairTy (bvarETy (litTy 6)) hρ4_1)
  have hρ4_3 : Tm envM Γ (S (pair (bvarE (lit 4)) (S (pair (bvarE (lit 6)) (S (pair (bvarE (lit 8)) (liftListT (lit 10) zero ρ))))))) := STy (pairTy (bvarETy (litTy 4)) hρ4_2)
  have hρ4_4 : Tm envM Γ (S (pair (bvarE (lit 1)) (S (pair (bvarE (lit 4)) (S (pair (bvarE (lit 6)) (S (pair (bvarE (lit 8)) (liftListT (lit 10) zero ρ))))))))) := STy (pairTy (bvarETy (litTy 1)) hρ4_3)
  have hnc4_full := CtxNatCodeT_cons hΔ4 (bvarETy (litTy 1)) hρ4_3 hcn4
    (CtxNatCodeT_cons hΔ4 (bvarETy (litTy 4)) hρ4_2 hcs4
      (CtxNatCodeT_cons hΔ4 (bvarETy (litTy 6)) hρ4_1 hcz4
        (CtxNatCodeT_cons hΔ4 (bvarETy (litTy 8)) hρ4_orig hcP4 hnc4_orig)))
  have hd_body4 := BDeriv_subCodeT_ty hΔ4 hρ4_4 Obj.zeroTy (litTTy hbody) hnc4_full (BDeriv_litT_ty hΔ4 hbody)
  orw_ [liftT_kIs_u1_body4_inst]
  have hgoal := hcore hΔ4 hρ4_orig (bvarETy (litTy 9)) (bvarETy (litTy 8)) (bvarETy (litTy 6)) (bvarETy (litTy 4))
    (bvarETy (litTy 2)) (bvarETy (litTy 1)) hnc4_orig hP4 hcP4 hcz4 hcs4 hn4 hcn4
    (bvar_hyp_u1_base (STy (pairTy natCodeTy hΔ1)) natCodeTy hevS natCodeTy natCodeTy hevN)
    (bvar_hyp_u1_step (STy (pairTy natCodeTy hΔ2)) natCodeTy natCodeTy hevN)
    (bvar_hyp_u1_arg (STy (pairTy natCodeTy (STy (pairTy natCodeTy hΔ3)))))
  exact bevalsub_ev (BDeriv_app_rel_sn hΔ4 (bvarETy (litTy 9)) (bvarETy (litTy 2)) hP4 hn4) (bappTT hd_s3_4 hcn4) hd_body4 hsub4 hgoal

private theorem ev_iotaSuccRhs_u1 {Γ : List VExpr} {Δ ρ u : VExpr}
    (hΔ : Tm envM Γ Δ) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (BInhabT Δ (EvT kIs_u1 (subCodeT ρ zero (litT (iotaSuccRhsT u))))) := by
  unfold iotaSuccRhsT
  let body := tagT 7 3 (pair (numT (encExpr (.app (.bvar 1) (.bvar 0))))
    (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3))))) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))))
  have hbody : Tm envM Γ body := by dsimp only [body]; otype
  refine ev_iotaSucc_u1_gen hΔ hρ hu hbody hnc ?_
  intro Δ4 ρ4 P cP cz cs n cn hΔ4 hρ4 hP hcP hcz hcs hn hcn hnc4 hdP hdcP hdcz hdcs hdn hdcn hBase hStep hN
  have hls : Tm envM Γ (S (pair u zero)) := STy (pairTy hu Obj.zeroTy)
  have hd_ls := BDeriv_litT_ty hΔ4 hls
  have hrec := BInhabT_rec_u1_body hΔ4 hP (litTTy hls) hcP hcz hcs hn hcn hdP hd_ls hdcP hdcz hdcs hdn hdcn hBase hStep hN
  have hd_rec := BDeriv_rec4_code_ty hΔ4 (litTTy hls) hcP hcz hcs hcn hd_ls hdcP hdcz hdcs hdcn
  have hstep_n := BInhabT_Ev_krPiPropLargeT_elim hΔ4 natCodeTy rzNatCodeTy (by otype) lvl1CodeTy hcs hn hcn
    le1T_lvl1 (BDeriv_natCode_ty hΔ4) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty hΔ4))
    (BDeriv_kS_u1_inner hΔ4 hP hdP) hdcs hdn hdcn hStep hN
  have hinst_kS := instT_kS_u1_inner hP hn
  orw_ [hinst_kS] at hstep_n
  have hd_sc := bappTT hdcs hdcn
  have hres := BInhabT_Ev_krPiPropSmallT_elim hΔ4 (by otype) (by otype) (appTTTy hcs hcn) (by otype)
    (BDeriv_app_rel_n hΔ4 hP hn hdP hdn) (BDeriv_app_rel_sn_w1 hΔ4 hP hn hdP hdn)
    hd_sc hd_rec hstep_n hrec
  orw_ [instT_app_rel_sn_trueIT hP hn] at hres
  let ρ4' := S (pair cn (S (pair cs (S (pair cz (S (pair cP ρ4)))))))
  have hρ4' : Tm envM Γ ρ4' := STy (pairTy hcn (STy (pairTy hcs (STy (pairTy hcz (STy (pairTy hcP hρ4)))))))
  have hnc4' := CtxNatCodeT_cons hΔ4 hcn (by otype) hdcn (CtxNatCodeT_cons hΔ4 hcs (by otype) hdcs (CtxNatCodeT_cons hΔ4 hcz (by otype) hdcz (CtxNatCodeT_cons hΔ4 hcP hρ4 hdcP hnc4)))
  have hrecC : Tm envM Γ (appTT (appTT (appTT (appTT (recCodeTT (litT (S (pair u zero)))) cP) cz) cs) cn) :=
    appTTTy (appTTTy (appTTTy (appTTTy (recCodeTTTy (litTTy hls)) hcP) hcz) hcs) hcn
  have hrhsC : Tm envM Γ (appTT (appTT cs cn) (appTT (appTT (appTT (appTT (recCodeTT (litT (S (pair u zero)))) cP) cz) cs) cn)) :=
    appTTTy (appTTTy hcs hcn) hrecC
  have hsubT : Tm envM Γ (subCodeT ρ4' zero (litT body)) := subCodeTTy hρ4' Obj.zeroTy (litTTy hbody)
  have hPsnT : Tm envM Γ (appE P (appE (numT (encExpr Incomplete.succ)) n)) := appETy hP (appETy (numTTy _) hn)
  have hd_rhs := bappTT hd_sc hd_rec
  have hd_sub := BDeriv_subCodeT_ty hΔ4 hρ4' Obj.zeroTy (litTTy hbody) hnc4' (BDeriv_litT_ty hΔ4 hbody)
  have heq := BInhabT_subCodeT_iotaSuccRhs_body hΔ4 hρ4 hu hcP hcz hcs hcn hnc4 hdcP hdcz hdcs hdcn
  exact BInhabT_Ev_congr hΔ4 hPsnT hrhsC hsubT (BDeriv_app_rel_sn hΔ4 hP hn hdP hdn) hd_rhs hd_sub
    (BInhabT_EqNT_symm hΔ4 hsubT hrhsC hd_sub hd_rhs heq) hres

private theorem ev_iotaSuccLhs_u1 {Γ : List VExpr} {Δ ρ u : VExpr}
    (hΔ : Tm envM Γ Δ) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (BInhabT Δ (EvT kIs_u1 (subCodeT ρ zero (litT (iotaSuccLhsT u))))) := by
  unfold iotaSuccLhsT
  let body := tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3))))) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.app Incomplete.succ (.bvar 0)))))
  have hbody : Tm envM Γ body := by dsimp only [body]; otype
  refine ev_iotaSucc_u1_gen hΔ hρ hu hbody hnc ?_
  intro Δ4 ρ4 P cP cz cs n cn hΔ4 hρ4 hP hcP hcz hcs hn hcn hnc4 hdP hdcP hdcz hdcs hdn hdcn hBase hStep hN
  have hls : Tm envM Γ (S (pair u zero)) := STy (pairTy hu Obj.zeroTy)
  have hd_ls := BDeriv_litT_ty hΔ4 hls
  have hrec := BInhabT_rec_u1_body hΔ4 hP (litTTy hls) hcP hcz hcs hn hcn hdP hd_ls hdcP hdcz hdcs hdn hdcn hBase hStep hN
  have hd_rec := BDeriv_rec4_code_ty hΔ4 (litTTy hls) hcP hcz hcs hcn hd_ls hdcP hdcz hdcs hdcn
  have hstep_n := BInhabT_Ev_krPiPropLargeT_elim hΔ4 natCodeTy rzNatCodeTy (by otype) lvl1CodeTy hcs hn hcn
    le1T_lvl1 (BDeriv_natCode_ty hΔ4) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty hΔ4))
    (BDeriv_kS_u1_inner hΔ4 hP hdP) hdcs hdn hdcn hStep hN
  orw_ [instT_kS_u1_inner hP hn] at hstep_n
  have hd_sc := bappTT hdcs hdcn
  have hrhs := BInhabT_Ev_krPiPropSmallT_elim hΔ4 (by otype) (by otype) (appTTTy hcs hcn) (by otype)
    (BDeriv_app_rel_n hΔ4 hP hn hdP hdn) (BDeriv_app_rel_sn_w1 hΔ4 hP hn hdP hdn)
    hd_sc hd_rec hstep_n hrec
  orw_ [instT_app_rel_sn_trueIT hP hn] at hrhs
  have hPsnT : Tm envM Γ (appE P (appE (numT (encExpr Incomplete.succ)) n)) := appETy hP (appETy (numTTy _) hn)
  have hlhs := BInhabT_Ev_iotaSucc_bw hΔ4 hPsnT (litTTy hls) hcP hcz hcs hcn
    (BDeriv_app_rel_sn hΔ4 hP hn hdP hdn) hd_ls hdcP hdcz hdcs hdcn hrhs
  let ρ4' := S (pair cn (S (pair cs (S (pair cz (S (pair cP ρ4)))))))
  have hρ4' : Tm envM Γ ρ4' := STy (pairTy hcn (STy (pairTy hcs (STy (pairTy hcz (STy (pairTy hcP hρ4)))))))
  have hnc4' := CtxNatCodeT_cons hΔ4 hcn (by otype) hdcn (CtxNatCodeT_cons hΔ4 hcs (by otype) hdcs (CtxNatCodeT_cons hΔ4 hcz (by otype) hdcz (CtxNatCodeT_cons hΔ4 hcP hρ4 hdcP hnc4)))
  have hlhsC : Tm envM Γ (appTT (appTT (appTT (appTT (recCodeTT (litT (S (pair u zero)))) cP) cz) cs) (appTT (litT (numT succCode)) cn)) :=
    appTTTy (appTTTy (appTTTy (appTTTy (recCodeTTTy (litTTy hls)) hcP) hcz) hcs) (appTTTy (litTTy (numTTy succCode)) hcn)
  have hsubT : Tm envM Γ (subCodeT ρ4' zero (litT body)) := subCodeTTy hρ4' Obj.zeroTy (litTTy hbody)
  have hd_lhs := BDeriv_rec4_code_ty hΔ4 (litTTy hls) hcP hcz hcs (appTTTy (litTTy (numTTy succCode)) hcn) hd_ls hdcP hdcz hdcs
    (bappTT (BDeriv_litT_ty hΔ4 (numTTy succCode)) hdcn)
  have hd_sub := BDeriv_subCodeT_ty hΔ4 hρ4' Obj.zeroTy (litTTy hbody) hnc4' (BDeriv_litT_ty hΔ4 hbody)
  have heq := BInhabT_subCodeT_iotaSuccLhs_body hΔ4 hρ4 hu hcP hcz hcs hcn hnc4 hdcP hdcz hdcs hdcn
  exact BInhabT_Ev_congr hΔ4 hPsnT hlhsC hsubT (BDeriv_app_rel_sn hΔ4 hP hn hdP hdn) hd_lhs hd_sub
    (BInhabT_EqNT_symm hΔ4 hsubT hlhsC hd_sub hd_lhs heq) hlhs


private theorem liftT_rzZero_step1 {Γ : List VExpr} {kP rP : VExpr}
    (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP) :
    Thm envM Γ (liftT (lit 2)
      (rzPiLargeT (krSuccTyT kP) (rzSuccTyT kP rP)
        (appE (liftT (lit 2) kP zero) (numT (encExpr Incomplete.zero)))
        (appE (liftT (lit 2) rP zero) (numT (encExpr Incomplete.zero)))) zero =ₒ
      rzPiLargeT (krSuccTy0T (liftT (lit 3) kP zero)) (rzSuccTy0T (liftT (lit 3) kP zero) (liftT (lit 3) rP zero))
        (appE (liftT (lit 1) (liftT (lit 3) kP zero) zero) (numT (encExpr Incomplete.zero)))
        (appE (liftT (lit 1) (liftT (lit 3) rP zero) zero) (numT (encExpr Incomplete.zero)))) := by
  have h1 : Thm envM Γ (liftT (lit 2) (krSuccTyT kP) zero =ₒ krSuccTy0T (liftT (lit 3) kP zero)) := by
    unfold krSuccTyT krSuccTy0T
    orw_ [liftT_piE, S0_1, liftT_nat_c (litTy 2) Obj.zeroTy, liftT_piE, S1_2,
      liftT_app_b0_eq (litTy 2) hkP (by decide), liftT_app_succ_eq (litTy 2) hkP (by decide),
      add_lit 2 2, add_lit 2 3, ← lift_add_lit 1 3 hkP, ← lift_add_lit 2 3 hkP]
  have h2 : Thm envM Γ (liftT (lit 2) (rzSuccTyT kP rP) zero =ₒ rzSuccTy0T (liftT (lit 3) kP zero) (liftT (lit 3) rP zero)) := by
    unfold rzSuccTyT rzSuccTy0T
    orw_ [liftT_rzPiLargeT, S0_1, liftT_natCode (litTy 2) Obj.zeroTy, liftT_rzNatCode (litTy 2) Obj.zeroTy,
      liftT_piE, liftT_rzPiLargeT, S1_2,
      liftT_app_b0_eq (litTy 2) hkP (by decide), liftT_app_b0_eq (litTy 2) hrP (by decide),
      liftT_app_succ_eq (litTy 2) hkP (by decide), liftT_app_succ_eq (litTy 2) hrP (by decide),
      add_lit 2 2, add_lit 2 3, ← lift_add_lit 1 3 hkP, ← lift_add_lit 2 3 hkP, ← lift_add_lit 1 3 hrP, ← lift_add_lit 2 3 hrP]
  orw_ [liftT_rzPiLargeT, S0_1, h1, h2, liftT_appE, liftT_appE,
    liftT_liftT_absorb (litTy 2) hkP (litTy 2) Obj.zeroTy (zero_le (litTy 1)) (lit_le (by decide : 1 ≤ 2)) (litTy 1),
    liftT_liftT_absorb (litTy 2) hrP (litTy 2) Obj.zeroTy (zero_le (litTy 1)) (lit_le (by decide : 1 ≤ 2)) (litTy 1),
    liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 2) (litTy 1) (zero_le (litTy 1)),
    add_lit 2 2, ← lift_add_lit 1 3 hkP, ← lift_add_lit 1 3 hrP]

set_option maxHeartbeats 4800000 in
private theorem ev_iotaZero_u2_body {Γ : List VExpr} {Δ ρ u v kP rP cP : VExpr}
    (hΔ : Tm envM Γ Δ) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u) (hv : Tm envM Γ v)
    (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP) (hcP : Tm envM Γ cP) (isLhs : Bool)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ))
    (hvl : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode))))
    (hdcP : Thm envM Γ (BDeriv natT Δ cP cP natCode)) :
    let e_v := if isLhs then iotaZeroLhsT v else iotaZeroRhsT v
    let e_u := if isLhs then iotaZeroLhsT u else iotaZeroRhsT u
    Thm envM Γ (BInhabT Δ (EvT
      (appE (rzPiLargeT (krZeroTyT kP) (appE rP (numT (encExpr Incomplete.zero)))
              (piE (krSuccTyT kP) (appE (liftT (lit 2) kP zero) (numT (encExpr Incomplete.zero))))
              (rzPiLargeT (krSuccTyT kP) (rzSuccTyT kP rP)
                (appE (liftT (lit 2) kP zero) (numT (encExpr Incomplete.zero)))
                (appE (liftT (lit 2) rP zero) (numT (encExpr Incomplete.zero)))))
        (appE e_v kP))
      (appTT (subCodeT ρ zero (litT e_u)) cP))) := by
  intro e_v e_u
  let b1_u := if isLhs
    then tagT 7 4 (pair (numT (encExpr zeroTy)) (tagT 7 4 (pair (numT (encExpr succTy))
      (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))) (numT (encExpr Incomplete.zero)))))))
    else tagT 7 4 (pair (numT (encExpr zeroTy)) (tagT 7 4 (pair (numT (encExpr succTy)) (numT (encExpr (.bvar 1))))))
  let b2_u := if isLhs
    then tagT 7 4 (pair (numT (encExpr succTy))
      (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))) (numT (encExpr Incomplete.zero)))))
    else tagT 7 4 (pair (numT (encExpr succTy)) (numT (encExpr (.bvar 1))))
  let b3_u := if isLhs
    then tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))) (numT (encExpr Incomplete.zero)))
    else numT (encExpr (.bvar 1))
  have heu_eq : e_u = tagT 7 4 (pair (motiveTyT u) b1_u) := by cases isLhs <;> rfl
  have hb1_eq : b1_u = tagT 7 4 (pair (numT (encExpr zeroTy)) b2_u) := by cases isLhs <;> rfl
  have hb2_eq : b2_u = tagT 7 4 (pair (numT (encExpr succTy)) b3_u) := by cases isLhs <;> rfl
  have he_v : Tm envM Γ e_v := by dsimp only [e_v]; cases isLhs <;> (simp only [Bool.false_eq_true, ↓reduceIte]; otype)
  have hb3_u : Tm envM Γ b3_u := by dsimp only [b3_u]; cases isLhs <;> (simp only [Bool.false_eq_true, ↓reduceIte]; otype)
  have hb2_u : Tm envM Γ b2_u := by rw [hb2_eq]; otype
  have hb1_u : Tm envM Γ b1_u := by rw [hb1_eq]; otype
  have he_u : Tm envM Γ e_u := by rw [heu_eq]; otype
  have he_v_ty : ∀ {Δ' : VExpr}, Tm envM Γ Δ' → Thm envM Γ (BDeriv natT Δ' e_v e_v (iotaZeroTyT v)) := fun {Δ'} hΔ' => by
    have hi := BDeriv_iotaZero_extra hΔ' hv hvl
    cases isLhs
    · dsimp only [e_v]; simp only [Bool.false_eq_true, ↓reduceIte]; exact btrans (bsymm hi) hi
    · dsimp only [e_v]; simp only [↓reduceIte]; exact btrans hi (bsymm hi)
  have h1_ty := BDeriv_motive_app hΔ hkP hkP (numTTy _) (numTTy _) hv hdkP (BDeriv_zero_ty hΔ)
  have h1_rz := BDeriv_rP_app_ty hΔ hkP hrP (numTTy _) hdrP (BDeriv_zero_ty hΔ)
  have ⟨hk1_0, hr1_0⟩ := BDeriv_motive_rP_weak (litTy 1) hΔ (by otype) hv hkP hrP (CtxExtRel_cons (krZeroTyTTy hkP) hΔ) hdkP hdrP
  have ⟨h2a_0, h2a_r0⟩ := BDeriv_krSuccTy0T_and_rz (by otype) hv (by otype) (by otype) hvl hk1_0 hr1_0
  have hks_eq : Thm envM Γ (krSuccTy0T (liftT (lit 1) kP zero) =ₒ krSuccTyT kP) := by
    unfold krSuccTy0T krSuccTyT natCode; orw_ [lift2_eq_lift11 hkP, lift3_eq_lift21 hkP]
  have hrS_eq : Thm envM Γ (rzSuccTy0T (liftT (lit 1) kP zero) (liftT (lit 1) rP zero) =ₒ rzSuccTyT kP rP) := by
    unfold rzSuccTy0T rzSuccTyT; orw_ [lift2_eq_lift11 hkP, lift3_eq_lift21 hkP, lift2_eq_lift11 hrP, lift3_eq_lift21 hrP]
  orw_ [hks_eq] at h2a_0; orw_ [hks_eq, hrS_eq] at h2a_r0
  have ⟨hk2_0, hr2_0⟩ := BDeriv_motive_rP_weak (litTy 2) hΔ (by otype) hv hkP hrP (CtxExtRel_cons2 hΔ (krZeroTyTTy hkP) (krSuccTyTTy hkP)) hdkP hdrP
  have h2b_0 := BDeriv_motive_app (by otype) (by otype) (by otype) (numTTy _) (numTTy _) hv hk2_0 (BDeriv_zero_ty (by otype))
  have h2b_r0 := BDeriv_rP_app_ty (by otype) (by otype) (by otype) (numTTy _) hr2_0 (BDeriv_zero_ty (by otype))
  let uS := tagT 4 3 (pair lvl1Code (tagT 4 3 (pair v v)))
  have hle_uS : Thm envM Γ (le1T uS =ₒ zero) := le1T_imax_of_le1 lvl1CodeTy (by otype) le1T_lvl1 (le1T_imax_of_le1 hv hv hvl hvl)
  have hle_uSv : Thm envM Γ (le1T (tagT 4 3 (pair uS v)) =ₒ zero) := le1T_imax_of_le1 (by otype) hv hle_uS hvl
  have h2_ty := bforalle hle_uS hvl h2a_0 h2b_0
  have h2_rz := brz_pi_ty hle_uS hvl h2a_0 h2a_r0 h2b_0 h2b_r0
  have hev_kP := bcongr_ty (instT_iotaZeroTy_body' hkP) (bapp (he_v_ty hΔ) hdkP)
  have hrz_tot := brz_pi_ty hvl hle_uSv h1_ty h1_rz h2_ty h2_rz
  have hd_P0 := bapp_pred hrz_tot hev_kP
  -- Reduce step 0: `appTT (subCodeT ρ 0 (litT e_u)) cP ≤ subCodeT (S (pair cP ρ)) 0 (litT b1_u)`
  rw [heu_eq]
  have hsub0 := BInhabT_EvalSub_lam_subCode_app hΔ hρ (motiveTyT_ty hu) hb1_u hcP hnc hdcP
  have hnc1 := CtxNatCodeT_cons hΔ hcP hρ hdcP hnc
  have hd_s0 := BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy (litTTy (by otype : Tm envM Γ (tagT 7 4 (pair (motiveTyT u) b1_u)))) hnc
    (BDeriv_litT_ty hΔ (by otype : Tm envM Γ (tagT 7 4 (pair (motiveTyT u) b1_u))))
  have hd_s1 := BDeriv_subCodeT_ty hΔ (STy (pairTy hcP hρ)) Obj.zeroTy (litTTy hb1_u) hnc1 (BDeriv_litT_ty hΔ hb1_u)
  refine bevalsub_ev hd_P0 (bappTT hd_s0 hdcP) hd_s1 hsub0 ?_
  -- Step 1: intro `hz : krZeroTyT kP`, `chz`, `hEv_z`
  rw [hb1_eq] at hd_s1 ⊢
  refine brz_large_intro
    hvl hle_uSv h1_ty h1_rz h2_ty h2_rz hev_kP hd_s1
    (BInhabT_EvalT_subCode_lam hΔ (STy (pairTy hcP hρ)) (numTTy (encExpr zeroTy)) hb2_u hnc1) ?_
  -- Context `Δ1 = [hEv_z(0), chz(1), hz(2)] ++ Δ`
  let evZ := EvT (appE (liftT (lit 2) (appE rP (numT (encExpr Incomplete.zero))) zero) (bvarE (lit 1))) (bvarE zero)
  let Δ1 := S (pair evZ (S (pair natCode (S (pair (krZeroTyT kP) Δ)))))
  have hevZ : Tm envM Γ evZ := by dsimp only [evZ]; otype
  have hΔ1 : Tm envM Γ Δ1 := STy (pairTy hevZ (STy (pairTy natCodeTy (STy (pairTy (krZeroTyTTy hkP) hΔ)))))
  have hctx1 := CtxExtRel_cons3 hΔ (krZeroTyTTy hkP) natCodeTy hevZ
  have hnc1_w := CtxNatCodeT_weak_CtxExtRel (litTy 3) hΔ hΔ1 (STy (pairTy hcP hρ)) hctx1 hnc1
  have hchz1 := bvar_nat1 (S (pair (krZeroTyT kP) Δ)) evZ (STy (pairTy (krZeroTyTTy hkP) hΔ)) hevZ
  have ⟨hdkP1, hdrP1, hdhz1, _⟩ := BDeriv_rec_u2_step1 hΔ hv hkP hrP hvl hdkP hdrP
  have hev_kP1 := bcongr_ty (instT_iotaZeroTy_body' (liftTTy (litTy 3) hkP Obj.zeroTy))
    (bapp (he_v_ty hΔ1) hdkP1)
  have hev_hz1 : Thm envM Γ (BDeriv natT Δ1 (appE (appE e_v (liftT (lit 3) kP zero)) (bvarE (lit 2))) (appE (appE e_v (liftT (lit 3) kP zero)) (bvarE (lit 2)))
      (piE (krSuccTy0T (liftT (lit 3) kP zero)) (appE (liftT (lit 1) (liftT (lit 3) kP zero) zero) (numT (encExpr Incomplete.zero))))) := by
    have h := bapp hev_kP1 hdhz1
    have hty : Thm envM Γ (instT (piE (krSuccTyT (liftT (lit 3) kP zero)) (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (numT (encExpr Incomplete.zero)))) (bvarE (lit 2)) zero =ₒ
        piE (krSuccTy0T (liftT (lit 3) kP zero)) (appE (liftT (lit 1) (liftT (lit 3) kP zero) zero) (numT (encExpr Incomplete.zero)))) := by
      orw_ [instT_piE, S0_1, instT_krSuccTyT_to_0,
        instT_appE, instT_liftT_succ_at 1 (liftTTy (litTy 3) hkP Obj.zeroTy) (bvarETy (litTy 2)),
        instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (bvarETy (litTy 2)) (litTy 1) (zero_le (litTy 1))]
    exact bcongr_ty hty h
  have hlift_e_v : Thm envM Γ (liftT (lit 3) (appE e_v kP) zero =ₒ appE e_v (liftT (lit 3) kP zero)) := by
    orw_ [liftT_appE]
    cases isLhs
    · dsimp only [e_v]; simp only [Bool.false_eq_true, ↓reduceIte]; orw_ [liftT_iotaZeroRhsT (litTy 3) hv Obj.zeroTy]
    · dsimp only [e_v]; simp only [↓reduceIte]; orw_ [liftT_iotaZeroLhsT (litTy 3) hv Obj.zeroTy]
  have hlift_rz1 := liftT_rzZero_step1 hkP hrP
  orw_ [hlift_e_v, hlift_rz1, liftT_subCodeT, Obj.liftT_litT]
  have ⟨h2a_1, h2a_r1⟩ := BDeriv_krSuccTy0T_and_rz hΔ1 hv (liftTTy (litTy 3) hkP Obj.zeroTy) (liftTTy (litTy 3) hrP Obj.zeroTy) hvl hdkP1 hdrP1
  have hks1T : Tm envM Γ (krSuccTy0T (liftT (lit 3) kP zero)) := krSuccTy0TTy (liftTTy (litTy 3) hkP Obj.zeroTy)
  have hΔ1s : Tm envM Γ (S (pair (krSuccTy0T (liftT (lit 3) kP zero)) Δ1)) := STy (pairTy hks1T hΔ1)
  have ⟨hk1_1, hr1_1⟩ := BDeriv_motive_rP_weak (litTy 1) hΔ1 hΔ1s hv (liftTTy (litTy 3) hkP Obj.zeroTy) (liftTTy (litTy 3) hrP Obj.zeroTy) (CtxExtRel_cons hks1T hΔ1) hdkP1 hdrP1
  have h2b_1 := BDeriv_motive_app hΔ1s (by otype) (by otype) (numTTy _) (numTTy _) hv hk1_1 (BDeriv_zero_ty hΔ1s)
  have h2b_r1 := BDeriv_rP_app_ty hΔ1s (by otype) (by otype) (numTTy _) hr1_1 (BDeriv_zero_ty hΔ1s)
  have hrz1_ty := brz_pi_ty hle_uS hvl h2a_1 h2a_r1 h2b_1 h2b_r1
  have hd_P1 := bapp_pred hrz1_ty hev_hz1
  have hsub1 := BInhabT_EvalSub_lam_subCode_app hΔ1 (by otype) (numTTy (encExpr zeroTy)) hb2_u (bvarETy (litTy 1)) hnc1_w hchz1
  have hnc2 := CtxNatCodeT_cons hΔ1 (bvarETy (litTy 1)) (by otype) hchz1 hnc1_w
  have hd_s1_1 := BDeriv_subCodeT_ty hΔ1 (by otype) Obj.zeroTy (litTTy (by otype : Tm envM Γ (tagT 7 4 (pair (numT (encExpr zeroTy)) b2_u)))) hnc1_w
    (BDeriv_litT_ty hΔ1 (by otype : Tm envM Γ (tagT 7 4 (pair (numT (encExpr zeroTy)) b2_u))))
  have hd_s2_1 := BDeriv_subCodeT_ty hΔ1 (by otype) Obj.zeroTy (litTTy hb2_u) hnc2 (BDeriv_litT_ty hΔ1 hb2_u)
  refine bevalsub_ev hd_P1 (bappTT hd_s1_1 hchz1) hd_s2_1 hsub1 ?_
  -- Step 2: intro `hs : krSuccTy0T (lift 3 kP 0)`, `chs`, `hEv_s`
  rw [hb2_eq] at hd_s2_1 ⊢
  refine brz_large_intro
    hle_uS hvl h2a_1 h2a_r1 h2b_1 h2b_r1 hev_hz1 hd_s2_1
    (BInhabT_EvalT_subCode_lam hΔ1 (by otype) (numTTy (encExpr succTy)) hb3_u hnc2) ?_
  -- Context `Δ2 = [hEv_s(0), chs(1), hs(2)] ++ Δ1` (total +6 above `Δ`: `hz=5, chz=4`)
  let evS := EvT (appE (liftT (lit 2) (rzSuccTy0T (liftT (lit 3) kP zero) (liftT (lit 3) rP zero)) zero) (bvarE (lit 1))) (bvarE zero)
  let Δ2 := S (pair evS (S (pair natCode (S (pair (krSuccTy0T (liftT (lit 3) kP zero)) Δ1)))))
  have hevS : Tm envM Γ evS := by dsimp only [evS]; otype
  have hΔ2 : Tm envM Γ Δ2 := STy (pairTy hevS (STy (pairTy natCodeTy hΔ1s)))
  have hctx2 := CtxExtRel_cons3 hΔ1 hks1T natCodeTy hevS
  have hctx2_tot := CtxExtRel_trans (litTy 3) (litTy 3) hΔ hΔ1 hΔ2 hctx1 hctx2
  orw_ [add_lit 3 3] at hctx2_tot
  have hnc2_orig := CtxNatCodeT_weak_CtxExtRel (litTy 6) hΔ hΔ2 hρ hctx2_tot hnc
  have hnc2_w := CtxNatCodeT_weak_CtxExtRel (litTy 3) hΔ1 hΔ2 (by otype) hctx2 hnc2
  have hcP2 := bcongr_ty lift3_natCode (bcongr_lr (lift6_eq_lift33 hcP) (lift6_eq_lift33 hcP)
    (bweak_ext hctx2 (bcongr_ty lift3_natCode (bweak_ext hctx1 hdcP))))
  have hchz2 := bvar_nat4_from1 hΔ2 hchz1 hctx2 hΔ1
  have hchs2 := bvar_nat1 (S (pair (krSuccTy0T (liftT (lit 3) kP zero)) Δ1)) evS hΔ1s hevS
  have ⟨hdkP2, hdrP2, hdhz2, hdhs2, _⟩ := BDeriv_rec_u2_step2 hΔ hv hkP hrP hvl hdkP hdrP
  have hBase2 : Thm envM Γ (BInhabT Δ2 (EvT (appE (appE (liftT (lit 6) rP zero) (numT (encExpr Incomplete.zero))) (bvarE (lit 5))) (bvarE (lit 4)))) := by
    have h0 := bvar_hyp0_ (STy (pairTy natCodeTy (STy (pairTy (krZeroTyTTy hkP) hΔ)))) hevZ
    have hw := binhab_weak_ext hctx2 h0
    have heq : Thm envM Γ (liftT (lit 3) (liftT (lit 1) evZ zero) zero =ₒ
        EvT (appE (appE (liftT (lit 6) rP zero) (numT (encExpr Incomplete.zero))) (bvarE (lit 5))) (bvarE (lit 4))) := by
      dsimp only [evZ]
      orw_ [liftT_add_zero, add_lit 3 1, liftT_EvT, liftT_appE, liftT_add_zero, add_lit 4 2, liftT_appE,
        liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 6) Obj.zeroTy (le_refl Obj.zeroTy),
        liftT_bvarE_ge (litTy 4) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 4 1,
        liftT_bvarE_ge (litTy 4) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 4)]
    orw_ [heq] at hw; exact hw
  have hlift_e_v2 : Thm envM Γ (liftT (lit 3) (appE (appE e_v (liftT (lit 3) kP zero)) (bvarE (lit 2))) zero =ₒ
      appE (appE e_v (liftT (lit 6) kP zero)) (bvarE (lit 5))) := by
    orw_ [liftT_appE, liftT_appE, lift6_eq_lift33 hkP,
      liftT_bvarE_ge (litTy 3) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 3 2]
    cases isLhs
    · dsimp only [e_v]; simp only [Bool.false_eq_true, ↓reduceIte]; orw_ [liftT_iotaZeroRhsT (litTy 3) hv Obj.zeroTy]
    · dsimp only [e_v]; simp only [↓reduceIte]; orw_ [liftT_iotaZeroLhsT (litTy 3) hv Obj.zeroTy]
  have hlift_rz2 : Thm envM Γ (liftT (lit 2) (appE (liftT (lit 1) (liftT (lit 3) rP zero) zero) (numT (encExpr Incomplete.zero))) zero =ₒ
      appE (liftT (lit 6) rP zero) (numT (encExpr Incomplete.zero))) := by
    orw_ [liftT_appE, lift_add_lit 1 3 hrP, lift_add_lit 2 4 hrP,
      liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 2) Obj.zeroTy (le_refl Obj.zeroTy)]
  have hrho3_eq : Thm envM Γ (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero (S (pair cP ρ))))))) =ₒ
      S (pair (bvarE (lit 1)) (S (pair (bvarE (lit 4)) (S (pair (liftT (lit 6) cP zero) (liftListT (lit 6) zero ρ))))))) := by
    orw_ [liftListT_cons, liftListT_liftListT_absorb, add_lit 3 3,
      liftListT_cons, liftT_bvarE_ge (litTy 3) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 3 1]
  orw_ [hlift_e_v2, hlift_rz2, liftT_subCodeT, Obj.liftT_litT]
  -- `BDeriv`: `app3 e_v (lift 6 kP 0) (bvar 5) (bvar 2) ≡ bvar 5 : krZeroTyT (lift 6 kP 0)`
  have hdeq_e_hz : Thm envM Γ (BDeriv natT Δ2 (appE (appE (appE e_v (liftT (lit 6) kP zero)) (bvarE (lit 5))) (bvarE (lit 2))) (bvarE (lit 5))
      (krZeroTyT (liftT (lit 6) kP zero))) := by
    have hr := BDeriv_iotaZeroRhs_app3_beta hΔ2 hv (liftTTy (litTy 6) hkP Obj.zeroTy) (bvarETy (litTy 5)) (bvarETy (litTy 2)) hvl hdkP2 hdhz2 hdhs2
    cases isLhs
    · dsimp only [e_v]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hr
    · dsimp only [e_v]; simp only [↓reduceIte]
      have hi := BDeriv_iotaZero_extra hΔ2 hv hvl
      have ha1 := bcongr_ty (instT_iotaZeroTy_body' (liftTTy (litTy 6) hkP Obj.zeroTy)) (bapp hi hdkP2)
      have ha2 : Thm envM Γ (BDeriv natT Δ2
          (appE (appE (iotaZeroLhsT v) (liftT (lit 6) kP zero)) (bvarE (lit 5)))
          (appE (appE (iotaZeroRhsT v) (liftT (lit 6) kP zero)) (bvarE (lit 5)))
          (piE (krSuccTy0T (liftT (lit 6) kP zero)) (appE (liftT (lit 1) (liftT (lit 6) kP zero) zero) (numT (encExpr Incomplete.zero))))) :=
        bcongr_ty (by orw_ [instT_piE, S0_1, instT_krSuccTyT_to_0,
          instT_appE, instT_liftT_succ_at 1 (liftTTy (litTy 6) hkP Obj.zeroTy) (bvarETy (litTy 5)),
          instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (bvarETy (litTy 5)) (litTy 1) (zero_le (litTy 1))])
        (bapp ha1 hdhz2)
      have ha3 : Thm envM Γ (BDeriv natT Δ2
          (appE (appE (appE (iotaZeroLhsT v) (liftT (lit 6) kP zero)) (bvarE (lit 5))) (bvarE (lit 2)))
          (appE (appE (appE (iotaZeroRhsT v) (liftT (lit 6) kP zero)) (bvarE (lit 5))) (bvarE (lit 2)))
          (krZeroTyT (liftT (lit 6) kP zero))) :=
        bcongr_ty (by unfold krZeroTyT; orw_ [instT_appE, instT_liftT_self,
          instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (bvarETy (litTy 2)) Obj.zeroTy (le_refl Obj.zeroTy)])
        (bapp ha2 hdhs2)
      exact btrans ha3 hr
  have hrp0 := BDeriv_rP_app_ty hΔ2 (liftTTy (litTy 6) hkP Obj.zeroTy) (liftTTy (litTy 6) hrP Obj.zeroTy) (numTTy _) hdrP2 (BDeriv_zero_ty hΔ2)
  have hd_Peq := bapp_pred hrp0 hdeq_e_hz
  have hd_P2 := btrans hd_Peq (bsymm hd_Peq)
  have hsub2 := BInhabT_EvalSub_lam_subCode_app hΔ2 (by otype) (numTTy (encExpr succTy)) hb3_u (bvarETy (litTy 1)) hnc2_w hchs2
  orw_ [hrho3_eq] at hsub2
  have hd_s2_2 := BDeriv_subCodeT_ty hΔ2 (by otype) Obj.zeroTy (litTTy (by otype : Tm envM Γ (tagT 7 4 (pair (numT (encExpr succTy)) b3_u)))) hnc2_w
    (BDeriv_litT_ty hΔ2 (by otype : Tm envM Γ (tagT 7 4 (pair (numT (encExpr succTy)) b3_u))))
  have hnc3 := CtxNatCodeT_cons hΔ2 (bvarETy (litTy 1)) (by otype) hchs2
    (CtxNatCodeT_cons hΔ2 (bvarETy (litTy 4)) (by otype) hchz2
      (CtxNatCodeT_cons hΔ2 (liftTTy (litTy 6) hcP Obj.zeroTy) (liftListTTy (litTy 6) Obj.zeroTy hρ) hcP2 hnc2_orig))
  have hd_b3_2 := BDeriv_subCodeT_ty hΔ2 (by otype) Obj.zeroTy (litTTy hb3_u) hnc3 (BDeriv_litT_ty hΔ2 hb3_u)
  refine bevalsub_ev hd_P2 (bappTT hd_s2_2 hchs2) hd_b3_2 hsub2 ?_
  have hBase2' := bev_defeq (bsymm hd_Peq) hchz2 hBase2
  cases isLhs
  · dsimp only [e_v, b3_u] at hd_P2 hd_b3_2 hBase2' ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hd_P2 hd_b3_2 hBase2' ⊢
    have heq_bv1 := BInhabT_subCodeT_bvar hΔ2 (by otype) (litTy 1) hnc3
      (by orw_ [lenListT_cons, lenListT_cons]
          exact succ_le_succ (litTy 1) (by otype) (succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))))
    have hnth1 : Thm envM Γ (nthExprT (lit 1) (S (pair (bvarE (lit 1)) (S (pair (bvarE (lit 4)) (S (pair (liftT (lit 6) cP zero) (liftListT (lit 6) zero ρ))))))) zero =ₒ bvarE (lit 4)) := by
      change Thm envM Γ (nthExprT (S zero) (S (pair (bvarE (lit 1)) (S (pair (bvarE (lit 4)) (S (pair (liftT (lit 6) cP zero) (liftListT (lit 6) zero ρ))))))) zero =ₒ bvarE (lit 4))
      orw_ [nthExprT_succ_cons, nthExprT_zero_cons]
    have hlit1 : Thm envM Γ (litT (bvarE (lit 1)) =ₒ litT (numT (encExpr (.bvar 1)))) := by
      orw_ [← numT_bvar_eq 1]
    orw_ [hnth1, hlit1] at heq_bv1
    exact bev_congr_symm hd_P2 hchz2 hd_b3_2 heq_bv1 hBase2'
  · dsimp only [e_v, b3_u] at hd_P2 hd_b3_2 hBase2' ⊢; simp only [↓reduceIte] at hd_P2 hd_b3_2 hBase2' ⊢
    have hP2T : Tm envM Γ (appE (appE (liftT (lit 6) rP zero) (numT (encExpr Incomplete.zero)))
        (appE (appE (appE (iotaZeroLhsT v) (liftT (lit 6) kP zero)) (bvarE (lit 5))) (bvarE (lit 2)))) :=
      appETy (appETy (liftTTy (litTy 6) hrP Obj.zeroTy) (numTTy (encExpr Incomplete.zero)))
        (appETy (appETy (appETy (iotaZeroLhsT_ty hv) (liftTTy (litTy 6) hkP Obj.zeroTy)) (bvarETy (litTy 5))) (bvarETy (litTy 2)))
    have hd_ls := BDeriv_litT_ty hΔ2 (STy (pairTy hu Obj.zeroTy))
    have hi0 := BInhabT_Ev_iotaZero_bw hΔ2 hP2T (litTTy (STy (pairTy hu Obj.zeroTy))) (liftTTy (litTy 6) hcP Obj.zeroTy) (bvarETy (litTy 4)) (bvarETy (litTy 1))
      hd_P2 hd_ls hcP2 hchz2 hchs2 hBase2'
    have hd_rec := BDeriv_rec4_code_ty hΔ2 (litTTy (STy (pairTy hu Obj.zeroTy))) (liftTTy (litTy 6) hcP Obj.zeroTy) (bvarETy (litTy 4)) (bvarETy (litTy 1)) (litTTy (numTTy zeroCode))
      hd_ls hcP2 hchz2 hchs2 (BDeriv_litT_ty hΔ2 (numTTy zeroCode))
    have heq := BInhabT_subCodeT_iotaZeroLhs_body hΔ2 (liftListTTy (litTy 6) Obj.zeroTy hρ) hu (liftTTy (litTy 6) hcP Obj.zeroTy) (bvarETy (litTy 4)) (bvarETy (litTy 1))
      hnc2_orig hcP2 hchz2 hchs2
    exact bev_congr_symm hd_P2 hd_rec hd_b3_2 heq hi0

private theorem liftT_rzSucc_step1 {Γ : List VExpr} {kP rP : VExpr}
    (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP) :
    Thm envM Γ (liftT (lit 2)
      (rzPiLargeT (krSuccTyT kP) (rzSuccTyT kP rP)
        (piE natCode (appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))
        (rzPiLargeT natCode rzNatCode
          (appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))
          (appE (liftT (lit 3) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) zero =ₒ
      rzPiLargeT (krSuccTy0T (liftT (lit 3) kP zero)) (rzSuccTy0T (liftT (lit 3) kP zero) (liftT (lit 3) rP zero))
        (piE natCode (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))
        (rzPiLargeT natCode rzNatCode
          (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))
          (appE (liftT (lit 2) (liftT (lit 3) rP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) := by
  have h1 : Thm envM Γ (liftT (lit 2) (krSuccTyT kP) zero =ₒ krSuccTy0T (liftT (lit 3) kP zero)) := by
    unfold krSuccTyT krSuccTy0T
    orw_ [liftT_piE, S0_1, liftT_nat_c (litTy 2) Obj.zeroTy, liftT_piE, S1_2,
      liftT_app_b0_eq (litTy 2) hkP (by decide), liftT_app_succ_eq (litTy 2) hkP (by decide),
      add_lit 2 2, add_lit 2 3, ← lift_add_lit 1 3 hkP, ← lift_add_lit 2 3 hkP]
  have h2 : Thm envM Γ (liftT (lit 2) (rzSuccTyT kP rP) zero =ₒ rzSuccTy0T (liftT (lit 3) kP zero) (liftT (lit 3) rP zero)) := by
    unfold rzSuccTyT rzSuccTy0T
    orw_ [liftT_rzPiLargeT, S0_1, liftT_natCode (litTy 2) Obj.zeroTy, liftT_rzNatCode (litTy 2) Obj.zeroTy,
      liftT_piE, liftT_rzPiLargeT, S1_2,
      liftT_app_b0_eq (litTy 2) hkP (by decide), liftT_app_b0_eq (litTy 2) hrP (by decide),
      liftT_app_succ_eq (litTy 2) hkP (by decide), liftT_app_succ_eq (litTy 2) hrP (by decide),
      add_lit 2 2, add_lit 2 3, ← lift_add_lit 1 3 hkP, ← lift_add_lit 2 3 hkP, ← lift_add_lit 1 3 hrP, ← lift_add_lit 2 3 hrP]
  have h3 : Thm envM Γ (liftT (lit 2) (piE natCode (appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) (lit 1) =ₒ
      piE natCode (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) := by
    orw_ [liftT_piE, S1_2, liftT_natCode (litTy 2) (litTy 1), liftT_appE, liftT_appE,
      liftT_liftT_absorb (litTy 2) hkP (litTy 3) Obj.zeroTy (zero_le (litTy 2)) (lit_le (by decide : 2 ≤ 3)) (litTy 2),
      liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 2) (litTy 2) (zero_le (litTy 2)),
      liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 2) (lit_lt (by decide : 0 < 2)),
      add_lit 2 3, ← lift_add_lit 2 3 hkP]
  have h4 : Thm envM Γ (liftT (lit 2) (rzPiLargeT natCode rzNatCode
      (appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))
      (appE (liftT (lit 3) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) (lit 1) =ₒ
      rzPiLargeT natCode rzNatCode
        (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))
        (appE (liftT (lit 2) (liftT (lit 3) rP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) := by
    orw_ [liftT_rzPiLargeT, S1_2, liftT_natCode (litTy 2) (litTy 1), liftT_rzNatCode (litTy 2) (litTy 1),
      liftT_appE, liftT_appE, liftT_appE, liftT_appE,
      liftT_liftT_absorb (litTy 2) hkP (litTy 3) Obj.zeroTy (zero_le (litTy 2)) (lit_le (by decide : 2 ≤ 3)) (litTy 2),
      liftT_liftT_absorb (litTy 2) hrP (litTy 3) Obj.zeroTy (zero_le (litTy 2)) (lit_le (by decide : 2 ≤ 3)) (litTy 2),
      liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 2) (litTy 2) (zero_le (litTy 2)),
      liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 2) (lit_lt (by decide : 0 < 2)),
      add_lit 2 3, ← lift_add_lit 2 3 hkP, ← lift_add_lit 2 3 hrP]
  orw_ [liftT_rzPiLargeT, S0_1, h1, h2, h3, h4]

private theorem liftT_rzSucc_step2 {Γ : List VExpr} {kP rP : VExpr}
    (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP) :
    Thm envM Γ (liftT (lit 2)
      (rzPiLargeT natCode rzNatCode
        (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))
        (appE (liftT (lit 2) (liftT (lit 3) rP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) zero =ₒ
      rzPiLargeT natCode rzNatCode
        (appE (liftT (lit 1) (liftT (lit 6) kP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))
        (appE (liftT (lit 1) (liftT (lit 6) rP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) := by
  orw_ [liftT_rzPiLargeT, S0_1, liftT_natCode (litTy 2) Obj.zeroTy, liftT_rzNatCode (litTy 2) Obj.zeroTy,
    liftT_appE, liftT_appE, liftT_appE, liftT_appE,
    liftT_liftT_absorb (litTy 2) (liftTTy (litTy 3) hkP Obj.zeroTy) (litTy 2) Obj.zeroTy (zero_le (litTy 1)) (lit_le (by decide : 1 ≤ 2)) (litTy 1),
    liftT_liftT_absorb (litTy 2) (liftTTy (litTy 3) hrP Obj.zeroTy) (litTy 2) Obj.zeroTy (zero_le (litTy 1)) (lit_le (by decide : 1 ≤ 2)) (litTy 1),
    liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 2) (litTy 1) (zero_le (litTy 1)),
    liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy),
    add_lit 2 2, lift_add_lit 4 3 hkP, lift_add_lit 4 3 hrP, ← lift_add_lit 1 6 hkP, ← lift_add_lit 1 6 hrP]

set_option maxHeartbeats 4800000 in
private theorem ev_iotaSucc_u2_body {Γ : List VExpr} {Δ ρ u v kP rP cP : VExpr}
    (hΔ : Tm envM Γ Δ) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u) (hv : Tm envM Γ v)
    (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP) (hcP : Tm envM Γ cP) (isLhs : Bool)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ))
    (hvl : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode))))
    (hdcP : Thm envM Γ (BDeriv natT Δ cP cP natCode)) :
    let e_v := if isLhs then iotaSuccLhsT v else iotaSuccRhsT v
    let e_u := if isLhs then iotaSuccLhsT u else iotaSuccRhsT u
    Thm envM Γ (BInhabT Δ (EvT
      (appE (rzPiLargeT (krZeroTyT kP) (appE rP (numT (encExpr Incomplete.zero)))
              (piE (krSuccTyT kP) (piE natCode (appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))
              (rzPiLargeT (krSuccTyT kP) (rzSuccTyT kP rP)
                (piE natCode (appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))
                (rzPiLargeT natCode rzNatCode
                  (appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))
                  (appE (liftT (lit 3) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))))
        (appE e_v kP))
      (appTT (subCodeT ρ zero (litT e_u)) cP))) := by
  intro e_v e_u
  let b4_u := if isLhs
    then tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3))))) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.app Incomplete.succ (.bvar 0)))))
    else tagT 7 3 (pair (numT (encExpr (.app (.bvar 1) (.bvar 0))))
      (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3))))) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))))
  let b3_u := tagT 7 4 (pair (numT (encExpr nat)) b4_u)
  let b2_u := tagT 7 4 (pair (numT (encExpr succTy)) b3_u)
  let b1_u := tagT 7 4 (pair (numT (encExpr zeroTy)) b2_u)
  have heu_eq : e_u = tagT 7 4 (pair (motiveTyT u) b1_u) := by cases isLhs <;> rfl
  have he_v : Tm envM Γ e_v := by dsimp only [e_v]; cases isLhs <;> (simp only [Bool.false_eq_true, ↓reduceIte]; otype)
  have hb4_u : Tm envM Γ b4_u := by dsimp only [b4_u]; cases isLhs <;> (simp only [Bool.false_eq_true, ↓reduceIte]; otype)
  have hb3_u : Tm envM Γ b3_u := by dsimp only [b3_u]; otype
  have hb2_u : Tm envM Γ b2_u := by dsimp only [b2_u]; otype
  have hb1_u : Tm envM Γ b1_u := by dsimp only [b1_u]; otype
  have he_u : Tm envM Γ e_u := by rw [heu_eq]; otype
  have he_v_ty : ∀ {Δ' : VExpr}, Tm envM Γ Δ' → Thm envM Γ (BDeriv natT Δ' e_v e_v (iotaSuccTyT v)) := fun {Δ'} hΔ' => by
    have hi := BDeriv_iotaSucc_extra hΔ' hv hvl
    cases isLhs
    · dsimp only [e_v]; simp only [Bool.false_eq_true, ↓reduceIte]; exact btrans (bsymm hi) hi
    · dsimp only [e_v]; simp only [↓reduceIte]; exact btrans hi (bsymm hi)
  have mk_pis3_succ : ∀ {Δ' kP' rP' : VExpr} (hΔ' : Tm envM Γ Δ') (hkP' : Tm envM Γ kP') (hrP' : Tm envM Γ rP'),
      Thm envM Γ (BDeriv natT Δ' kP' kP' (motiveTyT v)) →
      Thm envM Γ (BDeriv natT Δ' rP' rP' (piE natCode (piE (appE (liftT (lit 1) kP' zero) (bvarE zero)) predTyCode))) →
      Thm envM Γ (BDeriv natT (S (pair natCode Δ')) (appE (liftT (lit 1) kP' zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))
        (appE (liftT (lit 1) kP' zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) (sortE v)) ∧
      Thm envM Γ (BDeriv natT (S (pair natCode Δ')) (appE (liftT (lit 1) rP' zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))
        (appE (liftT (lit 1) rP' zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))
        (piE (appE (liftT (lit 1) kP' zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) predTyCode)) :=
    fun {Δ' kP' rP'} hΔ' hkP' hrP' dk dr => by
      have ⟨hk1, hr1⟩ := BDeriv_motive_rP_weak (litTy 1) hΔ' (by otype) hv hkP' hrP' (CtxExtRel_cons natCodeTy hΔ') dk dr
      have hsb0 := BDeriv_succ_app (STy (pairTy natCodeTy hΔ')) (bvarETy Obj.zeroTy) (bvar_nat0 Δ' hΔ')
      exact ⟨BDeriv_motive_app (by otype) (by otype) (by otype) (by otype) (by otype) hv hk1 hsb0,
        BDeriv_rP_app_ty (by otype) (by otype) (by otype) (by otype) hr1 hsb0⟩
  let uS := tagT 4 3 (pair lvl1Code (tagT 4 3 (pair v v)))
  let uN := tagT 4 3 (pair lvl1Code v)
  have hle_uS : Thm envM Γ (le1T uS =ₒ zero) := le1T_imax_of_le1 lvl1CodeTy (by otype) le1T_lvl1 (le1T_imax_of_le1 hv hv hvl hvl)
  have hle_uN : Thm envM Γ (le1T uN =ₒ zero) := le1T_imax_of_le1 lvl1CodeTy hv le1T_lvl1 hvl
  have hle_tot : Thm envM Γ (le1T (tagT 4 3 (pair uS uN)) =ₒ zero) := le1T_imax_of_le1 (by otype) (by otype) hle_uS hle_uN
  have h1_ty := BDeriv_motive_app hΔ hkP hkP (numTTy _) (numTTy _) hv hdkP (BDeriv_zero_ty hΔ)
  have h1_rz := BDeriv_rP_app_ty hΔ hkP hrP (numTTy _) hdrP (BDeriv_zero_ty hΔ)
  have ⟨hk1_0, hr1_0⟩ := BDeriv_motive_rP_weak (litTy 1) hΔ (by otype) hv hkP hrP (CtxExtRel_cons (krZeroTyTTy hkP) hΔ) hdkP hdrP
  have ⟨h2a_0, h2a_r0⟩ := BDeriv_krSuccTy0T_and_rz (by otype) hv (by otype) (by otype) hvl hk1_0 hr1_0
  have hks_eq : Thm envM Γ (krSuccTy0T (liftT (lit 1) kP zero) =ₒ krSuccTyT kP) := by
    unfold krSuccTy0T krSuccTyT natCode; orw_ [lift2_eq_lift11 hkP, lift3_eq_lift21 hkP]
  have hrS_eq : Thm envM Γ (rzSuccTy0T (liftT (lit 1) kP zero) (liftT (lit 1) rP zero) =ₒ rzSuccTyT kP rP) := by
    unfold rzSuccTy0T rzSuccTyT; orw_ [lift2_eq_lift11 hkP, lift3_eq_lift21 hkP, lift2_eq_lift11 hrP, lift3_eq_lift21 hrP]
  orw_ [hks_eq] at h2a_0; orw_ [hks_eq, hrS_eq] at h2a_r0
  have ⟨hk2_0, hr2_0⟩ := BDeriv_motive_rP_weak (litTy 2) hΔ (by otype) hv hkP hrP (CtxExtRel_cons2 hΔ (krZeroTyTTy hkP) (krSuccTyTTy hkP)) hdkP hdrP
  have ⟨h3_0, h3_r0⟩ := mk_pis3_succ (by otype) (by otype) (by otype) hk2_0 hr2_0
  orw_ [lift_add_lit 1 2 hkP] at h3_0; orw_ [lift_add_lit 1 2 hkP, lift_add_lit 1 2 hrP] at h3_r0
  have hΔ2_0 : Tm envM Γ (S (pair (krSuccTyT kP) (S (pair (krZeroTyT kP) Δ)))) := STy (pairTy (krSuccTyTTy hkP) (STy (pairTy (krZeroTyTTy hkP) hΔ)))
  have h2b_0 := bforalle le1T_lvl1 hvl (BDeriv_natCode_ty hΔ2_0) h3_0
  have h2b_r0 := brz_pi_ty le1T_lvl1 hvl (BDeriv_natCode_ty hΔ2_0) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty hΔ2_0)) h3_0 h3_r0
  have h2_ty := bforalle hle_uS hle_uN h2a_0 h2b_0
  have h2_rz := brz_pi_ty hle_uS hle_uN h2a_0 h2a_r0 h2b_0 h2b_r0
  have hev_kP := bcongr_ty (instT_iotaSuccTy_body' hkP) (bapp (he_v_ty hΔ) hdkP)
  have hrz_tot := brz_pi_ty hvl hle_tot h1_ty h1_rz h2_ty h2_rz
  have hd_P0 := bapp_pred hrz_tot hev_kP
  -- Step 0: reduce `appTT (subCodeT ρ 0 (litT e_u)) cP`
  rw [heu_eq]
  have hsub0 := BInhabT_EvalSub_lam_subCode_app hΔ hρ (motiveTyT_ty hu) hb1_u hcP hnc hdcP
  have hnc1 := CtxNatCodeT_cons hΔ hcP hρ hdcP hnc
  have hd_s0 := BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy (litTTy (by otype : Tm envM Γ (tagT 7 4 (pair (motiveTyT u) b1_u)))) hnc
    (BDeriv_litT_ty hΔ (by otype : Tm envM Γ (tagT 7 4 (pair (motiveTyT u) b1_u))))
  have hd_s1 := BDeriv_subCodeT_ty hΔ (STy (pairTy hcP hρ)) Obj.zeroTy (litTTy hb1_u) hnc1 (BDeriv_litT_ty hΔ hb1_u)
  refine bevalsub_ev hd_P0 (bappTT hd_s0 hdcP) hd_s1 hsub0 ?_
  -- Step 1: intro `hz`, `chz`, `hEv_z`
  refine brz_large_intro
    hvl hle_tot h1_ty h1_rz h2_ty h2_rz hev_kP hd_s1
    (BInhabT_EvalT_subCode_lam hΔ (STy (pairTy hcP hρ)) (numTTy (encExpr zeroTy)) hb2_u hnc1) ?_
  -- Context `Δ1` (+3 above `Δ`)
  let evZ := EvT (appE (liftT (lit 2) (appE rP (numT (encExpr Incomplete.zero))) zero) (bvarE (lit 1))) (bvarE zero)
  let Δ1 := S (pair evZ (S (pair natCode (S (pair (krZeroTyT kP) Δ)))))
  have hΔ1 : Tm envM Γ Δ1 := by otype
  have hctx1 := CtxExtRel_cons3 hΔ (krZeroTyTTy hkP) natCodeTy (by otype : Tm envM Γ evZ)
  have hnc1_w := CtxNatCodeT_weak_CtxExtRel (litTy 3) hΔ hΔ1 (by otype) hctx1 hnc1
  have hchz1 := bvar_nat1 (S (pair (krZeroTyT kP) Δ)) evZ (by otype : Tm envM Γ _) (by otype : Tm envM Γ _)
  have ⟨hdkP1, hdrP1, hdhz1, _⟩ := BDeriv_rec_u2_step1 hΔ hv hkP hrP hvl hdkP hdrP
  have hev_kP1 := bcongr_ty (instT_iotaSuccTy_body' (by otype : Tm envM Γ (liftT (lit 3) kP zero))) (bapp (he_v_ty hΔ1) hdkP1)
  have hev_hz1 : Thm envM Γ (BDeriv natT Δ1 (appE (appE e_v (liftT (lit 3) kP zero)) (bvarE (lit 2))) (appE (appE e_v (liftT (lit 3) kP zero)) (bvarE (lit 2)))
      (piE (krSuccTy0T (liftT (lit 3) kP zero)) (piE natCode (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) := by
    have h := bapp hev_kP1 hdhz1
    have hty : Thm envM Γ (instT (piE (krSuccTyT (liftT (lit 3) kP zero)) (piE natCode (appE (liftT (lit 3) (liftT (lit 3) kP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) (bvarE (lit 2)) zero =ₒ
        piE (krSuccTy0T (liftT (lit 3) kP zero)) (piE natCode (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) := by
      orw_ [instT_piE, S0_1, instT_krSuccTyT_to_0,
        instT_piE, S1_2, instT_natCode (bvarETy (litTy 2)) (litTy 1),
        instT_appE, instT_liftT_succ_at 2 (by otype : Tm envM Γ (liftT (lit 3) kP zero)) (bvarETy (litTy 2)),
        instT_appE,
        instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (bvarETy (litTy 2)) (litTy 2) (zero_le (litTy 2)),
        instT_bvarE_lt Obj.zeroTy (bvarETy (litTy 2)) (litTy 2) (lit_lt (by decide : 0 < 2))]
    exact bcongr_ty hty h
  have hlift_e_v1 : Thm envM Γ (liftT (lit 3) (appE e_v kP) zero =ₒ appE e_v (liftT (lit 3) kP zero)) := by
    orw_ [liftT_appE]
    cases isLhs
    · dsimp only [e_v]; simp only [Bool.false_eq_true, ↓reduceIte]; orw_ [liftT_iotaSuccRhsT (litTy 3) hv Obj.zeroTy]
    · dsimp only [e_v]; simp only [↓reduceIte]; orw_ [liftT_iotaSuccLhsT (litTy 3) hv Obj.zeroTy]
  have hlift_rz1 := liftT_rzSucc_step1 hkP hrP
  orw_ [hlift_e_v1, hlift_rz1, liftT_subCodeT, Obj.liftT_litT]
  have ⟨h2a_1, h2a_r1⟩ := BDeriv_krSuccTy0T_and_rz hΔ1 hv (liftTTy (litTy 3) hkP Obj.zeroTy) (liftTTy (litTy 3) hrP Obj.zeroTy) hvl hdkP1 hdrP1
  have hks1T : Tm envM Γ (krSuccTy0T (liftT (lit 3) kP zero)) := krSuccTy0TTy (liftTTy (litTy 3) hkP Obj.zeroTy)
  have ⟨hk1_1, hr1_1⟩ := BDeriv_motive_rP_weak (litTy 1) hΔ1 (STy (pairTy hks1T hΔ1)) hv (liftTTy (litTy 3) hkP Obj.zeroTy) (liftTTy (litTy 3) hrP Obj.zeroTy) (CtxExtRel_cons hks1T hΔ1) hdkP1 hdrP1
  have hΔ1s : Tm envM Γ (S (pair (krSuccTy0T (liftT (lit 3) kP zero)) Δ1)) := STy (pairTy hks1T hΔ1)
  have ⟨h3_1, h3_r1⟩ := mk_pis3_succ hΔ1s (by otype) (by otype) hk1_1 hr1_1
  orw_ [lift2_eq_lift11 (liftTTy (litTy 3) hkP Obj.zeroTy)] at h3_1
  orw_ [lift2_eq_lift11 (liftTTy (litTy 3) hkP Obj.zeroTy), lift2_eq_lift11 (liftTTy (litTy 3) hrP Obj.zeroTy)] at h3_r1
  have h2b_1 := bforalle le1T_lvl1 hvl (BDeriv_natCode_ty hΔ1s) h3_1
  have h2b_r1 := brz_pi_ty le1T_lvl1 hvl (BDeriv_natCode_ty hΔ1s) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty hΔ1s)) h3_1 h3_r1
  have hrz1_ty := brz_pi_ty hle_uS hle_uN h2a_1 h2a_r1 h2b_1 h2b_r1
  have hd_P1 := bapp_pred hrz1_ty hev_hz1
  have hsub1 := BInhabT_EvalSub_lam_subCode_app hΔ1 (by otype) (numTTy (encExpr zeroTy)) (by otype : Tm envM Γ b2_u) (bvarETy (litTy 1)) hnc1_w hchz1
  have hnc2 := CtxNatCodeT_cons hΔ1 (bvarETy (litTy 1)) (by otype) hchz1 hnc1_w
  have hd_s1_1 := BDeriv_subCodeT_ty hΔ1 (by otype) Obj.zeroTy (litTTy hb1_u) hnc1_w (BDeriv_litT_ty hΔ1 hb1_u)
  have hd_s2_1 := BDeriv_subCodeT_ty hΔ1 (by otype) Obj.zeroTy (litTTy hb2_u) hnc2 (BDeriv_litT_ty hΔ1 hb2_u)
  refine bevalsub_ev hd_P1 (bappTT hd_s1_1 hchz1) hd_s2_1 hsub1 ?_
  -- Step 2: intro `hs`, `chs`, `hEv_s`
  refine brz_large_intro
    hle_uS hle_uN h2a_1 h2a_r1 h2b_1 h2b_r1 hev_hz1 hd_s2_1
    (BInhabT_EvalT_subCode_lam hΔ1 (by otype) (numTTy (encExpr succTy)) hb3_u hnc2) ?_
  -- Context `Δ2` (+6 above `Δ`)
  let evS := EvT (appE (liftT (lit 2) (rzSuccTy0T (liftT (lit 3) kP zero) (liftT (lit 3) rP zero)) zero) (bvarE (lit 1))) (bvarE zero)
  let Δ2 := S (pair evS (S (pair natCode (S (pair (krSuccTy0T (liftT (lit 3) kP zero)) Δ1)))))
  have hΔ2 : Tm envM Γ Δ2 := by otype
  have hctx2 := CtxExtRel_cons3 hΔ1 (by otype : Tm envM Γ (krSuccTy0T (liftT (lit 3) kP zero))) natCodeTy (by otype : Tm envM Γ evS)
  have hnc2_w := CtxNatCodeT_weak_CtxExtRel (litTy 3) hΔ1 hΔ2 (by otype) hctx2 hnc2
  have hchs2 := bvar_nat1 (S (pair (krSuccTy0T (liftT (lit 3) kP zero)) Δ1)) evS (by otype : Tm envM Γ _) (by otype : Tm envM Γ _)
  have ⟨hdkP2, hdrP2, hdhz2, hdhs2, _⟩ := BDeriv_rec_u2_step2 hΔ hv hkP hrP hvl hdkP hdrP
  have hev_hs2 : Thm envM Γ (BDeriv natT Δ2 (appE (appE (appE e_v (liftT (lit 6) kP zero)) (bvarE (lit 5))) (bvarE (lit 2)))
      (appE (appE (appE e_v (liftT (lit 6) kP zero)) (bvarE (lit 5))) (bvarE (lit 2)))
      (piE natCode (appE (liftT (lit 1) (liftT (lit 6) kP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) := by
    have hk := bcongr_ty (instT_iotaSuccTy_body' (by otype : Tm envM Γ (liftT (lit 6) kP zero))) (bapp (he_v_ty hΔ2) hdkP2)
    have hz : Thm envM Γ (BDeriv natT Δ2
        (appE (appE e_v (liftT (lit 6) kP zero)) (bvarE (lit 5)))
        (appE (appE e_v (liftT (lit 6) kP zero)) (bvarE (lit 5)))
        (piE (krSuccTy0T (liftT (lit 6) kP zero))
          (piE natCode (appE (liftT (lit 2) (liftT (lit 6) kP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) :=
      bcongr_ty (by
        orw_ [instT_piE, S0_1, instT_krSuccTyT_to_0,
          instT_piE, S1_2, instT_natCode (bvarETy (litTy 5)) (litTy 1),
          instT_appE, instT_liftT_succ_at 2 (by otype : Tm envM Γ (liftT (lit 6) kP zero)) (bvarETy (litTy 5)),
          instT_appE,
          instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (bvarETy (litTy 5)) (litTy 2) (zero_le (litTy 2)),
          instT_bvarE_lt Obj.zeroTy (bvarETy (litTy 5)) (litTy 2) (lit_lt (by decide : 0 < 2))])
      (bapp hk hdhz2)
    exact bcongr_ty (by
        orw_ [instT_piE, S0_1, instT_natCode (bvarETy (litTy 2)) Obj.zeroTy,
          instT_appE, instT_liftT_succ_at 1 (by otype : Tm envM Γ (liftT (lit 6) kP zero)) (bvarETy (litTy 2)),
          instT_appE,
          instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (bvarETy (litTy 2)) (litTy 1) (zero_le (litTy 1)),
          instT_bvarE_lt Obj.zeroTy (bvarETy (litTy 2)) (litTy 1) (zero_lt_succ Obj.zeroTy)])
      (bapp hz hdhs2)
  have hlift_e_v2 : Thm envM Γ (liftT (lit 3) (appE (appE e_v (liftT (lit 3) kP zero)) (bvarE (lit 2))) zero =ₒ
      appE (appE e_v (liftT (lit 6) kP zero)) (bvarE (lit 5))) := by
    orw_ [liftT_appE, liftT_appE, lift6_eq_lift33 hkP,
      liftT_bvarE_ge (litTy 3) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 3 2]
    cases isLhs
    · dsimp only [e_v]; simp only [Bool.false_eq_true, ↓reduceIte]; orw_ [liftT_iotaSuccRhsT (litTy 3) hv Obj.zeroTy]
    · dsimp only [e_v]; simp only [↓reduceIte]; orw_ [liftT_iotaSuccLhsT (litTy 3) hv Obj.zeroTy]
  have hlift_rz2 := liftT_rzSucc_step2 hkP hrP
  orw_ [hlift_e_v2, hlift_rz2, liftT_subCodeT, Obj.liftT_litT]
  have ⟨h3_2, h3_r2⟩ := mk_pis3_succ hΔ2 (by otype) (by otype) hdkP2 hdrP2
  have hrz2_ty := brz_pi_ty le1T_lvl1 hvl (BDeriv_natCode_ty hΔ2) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty hΔ2)) h3_2 h3_r2
  have hd_P2 := bapp_pred hrz2_ty hev_hs2
  have hsub2 := BInhabT_EvalSub_lam_subCode_app hΔ2 (by otype) (numTTy (encExpr succTy)) (by otype : Tm envM Γ b3_u) (bvarETy (litTy 1)) hnc2_w hchs2
  have hnc3 := CtxNatCodeT_cons hΔ2 (bvarETy (litTy 1)) (by otype) hchs2 hnc2_w
  have hd_s2_2 := BDeriv_subCodeT_ty hΔ2 (by otype) Obj.zeroTy (litTTy hb2_u) hnc2_w (BDeriv_litT_ty hΔ2 hb2_u)
  have hd_s3_2 := BDeriv_subCodeT_ty hΔ2 (by otype) Obj.zeroTy (litTTy hb3_u) hnc3 (BDeriv_litT_ty hΔ2 hb3_u)
  refine bevalsub_ev hd_P2 (bappTT hd_s2_2 hchs2) hd_s3_2 hsub2 ?_
  -- Step 3: intro `n`, `cn`, `hEv_n`
  refine brz_large_intro
    le1T_lvl1 hvl (BDeriv_natCode_ty hΔ2) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty hΔ2)) h3_2 h3_r2 hev_hs2 hd_s3_2
    (BInhabT_EvalT_subCode_lam hΔ2 (by otype) (numTTy (encExpr nat)) hb4_u hnc3) ?_
  -- Context `Δ3` (+9 above `Δ`: `n=2, cn=1, hs=5, chs=4, hz=8, chz=7`)
  let evN := EvT (appE (liftT (lit 2) rzNatCode zero) (bvarE (lit 1))) (bvarE zero)
  let Δ3 := S (pair evN (S (pair natCode (S (pair natCode Δ2)))))
  have hΔ3 : Tm envM Γ Δ3 := by otype
  have hctx3 := CtxExtRel_cons3 hΔ2 natCodeTy natCodeTy (by otype : Tm envM Γ evN)
  have hctx23 := CtxExtRel_trans (litTy 3) (litTy 3) hΔ1 hΔ2 hΔ3 hctx2 hctx3
  orw_ [add_lit 3 3] at hctx23
  have hctx3_tot := CtxExtRel_trans (litTy 3) (litTy 6) hΔ hΔ1 hΔ3 hctx1 hctx23
  orw_ [add_lit 6 3] at hctx3_tot
  have hnc3_orig := CtxNatCodeT_weak_CtxExtRel (litTy 9) hΔ hΔ3 hρ hctx3_tot hnc
  have hnc3_w := CtxNatCodeT_weak_CtxExtRel (litTy 3) hΔ2 hΔ3 (by otype) hctx3 hnc3
  have hcP3 := bcongr_ty lift3_natCode (bcongr_lr (lift9_eq_lift36 hcP) (lift9_eq_lift36 hcP)
    (bweak_ext hctx3 (bcongr_ty lift3_natCode (bcongr_lr (lift6_eq_lift33 hcP) (lift6_eq_lift33 hcP)
      (bweak_ext hctx2 (bcongr_ty lift3_natCode (bweak_ext hctx1 hdcP)))))))
  have hchz3 : Thm envM Γ (BDeriv natT Δ3 (bvarE (lit 7)) (bvarE (lit 7)) natCode) := by
    have h4 := bvar_nat4_from1 hΔ2 hchz1 hctx2 hΔ1
    have hw := bweak_ext hctx3 h4
    have hl : Thm envM Γ (liftT (lit 3) (bvarE (lit 4)) zero =ₒ bvarE (lit 7)) := by
      orw_ [liftT_bvarE_ge (litTy 3) (litTy 4) Obj.zeroTy (zero_le (litTy 4)), add_lit 3 4]
    exact bcongr_ty lift3_natCode (bcongr_lr hl hl hw)
  have hchs3 := bvar_nat4_from1 hΔ3 hchs2 hctx3 hΔ2
  have hn3 := bvar_nat2 Δ2 evN natCode hΔ2 (by otype) natCodeTy
  have hcn3 := bvar_nat1 (S (pair natCode Δ2)) evN (by otype : Tm envM Γ _) (by otype : Tm envM Γ _)
  have ⟨hdkP3, hdrP3, hdhz3, hdhs3, hBase3, hStep3, hN3⟩ := BDeriv_rec_u2_step3 hΔ hv hkP hrP hvl hdkP hdrP
  have hlift_e_v3 : Thm envM Γ (liftT (lit 3) (appE (appE (appE e_v (liftT (lit 6) kP zero)) (bvarE (lit 5))) (bvarE (lit 2))) zero =ₒ
      appE (appE (appE e_v (liftT (lit 9) kP zero)) (bvarE (lit 8))) (bvarE (lit 5))) := by
    orw_ [liftT_appE, liftT_appE, liftT_appE, lift9_eq_lift36 hkP,
      liftT_bvarE_ge (litTy 3) (litTy 5) Obj.zeroTy (zero_le (litTy 5)), add_lit 3 5,
      liftT_bvarE_ge (litTy 3) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 3 2]
    cases isLhs
    · dsimp only [e_v]; simp only [Bool.false_eq_true, ↓reduceIte]; orw_ [liftT_iotaSuccRhsT (litTy 3) hv Obj.zeroTy]
    · dsimp only [e_v]; simp only [↓reduceIte]; orw_ [liftT_iotaSuccLhsT (litTy 3) hv Obj.zeroTy]
  have hlift_rz3 : Thm envM Γ (liftT (lit 2) (appE (liftT (lit 1) (liftT (lit 6) rP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) zero =ₒ
      appE (liftT (lit 9) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 2)))) := by
    orw_ [liftT_appE, lift_add_lit 1 6 hrP, lift_add_lit 2 7 hrP, liftT_appE,
      liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 2) Obj.zeroTy (le_refl Obj.zeroTy),
      liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
  have hrho4_eq : Thm envM Γ (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero (S (pair cP ρ)))))))))) =ₒ
      S (pair (bvarE (lit 1)) (S (pair (bvarE (lit 4)) (S (pair (bvarE (lit 7)) (S (pair (liftT (lit 9) cP zero) (liftListT (lit 9) zero ρ))))))))) := by
    orw_ [liftListT_cons, liftListT_liftListT_absorb, add_lit 3 3,
      liftListT_cons, liftListT_liftListT_absorb, add_lit 6 3,
      liftListT_cons, liftT_bvarE_ge (litTy 3) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 3 1,
      liftT_bvarE_ge (litTy 6) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 6 1]
  orw_ [hlift_e_v3, hlift_rz3, liftT_subCodeT, Obj.liftT_litT]
  -- Build `EvT (appE (appE (lift 9 rP 0) (S n)) (hs n (rec4 ... n))) (chs cn (recCodeTT ... cn))` via `BInhabT_rec_u2_body` + `BInhabT_Ev_rzSuccTy0T_elim2`!
  have hlsT : Tm envM Γ (litT (S (pair u zero))) := litTTy (STy (pairTy hu Obj.zeroTy))
  have hd_ls := BDeriv_litT_ty hΔ3 (STy (pairTy hu Obj.zeroTy))
  have hrec_ev := BInhabT_rec_u2_body hΔ3 hv (liftTTy (litTy 9) hkP Obj.zeroTy) (liftTTy (litTy 9) hrP Obj.zeroTy) (bvarETy (litTy 8)) (bvarETy (litTy 5)) (bvarETy (litTy 2))
    hlsT (liftTTy (litTy 9) hcP Obj.zeroTy) (bvarETy (litTy 7)) (bvarETy (litTy 4)) (bvarETy (litTy 1))
    hvl hdkP3 hdrP3 hdhz3 hdhs3 hn3 hd_ls hcP3 hchz3 hchs3 hcn3 hBase3 hStep3 hN3
  have hrec_ty := BDeriv_rec_apply4 hΔ3 hv (liftTTy (litTy 9) hkP Obj.zeroTy) (bvarETy (litTy 8)) (bvarETy (litTy 5)) (bvarETy (litTy 2)) hvl hdkP3 hdhz3 hdhs3 hn3
  have hd_rec := BDeriv_rec4_code_ty hΔ3 hlsT (liftTTy (litTy 9) hcP Obj.zeroTy) (bvarETy (litTy 7)) (bvarETy (litTy 4)) (bvarETy (litTy 1))
    hd_ls hcP3 hchz3 hchs3 hcn3
  have hrecE_T : Tm envM Γ (appE (appE (appE (appE (recConstT v) (liftT (lit 9) kP zero)) (bvarE (lit 8))) (bvarE (lit 5))) (bvarE (lit 2))) :=
    appETy (appETy (appETy (appETy (recConstTTy hv) (liftTTy (litTy 9) hkP Obj.zeroTy)) (bvarETy (litTy 8))) (bvarETy (litTy 5))) (bvarETy (litTy 2))
  have hrecC_T : Tm envM Γ (appTT (appTT (appTT (appTT (recCodeTT (litT (S (pair u zero)))) (liftT (lit 9) cP zero)) (bvarE (lit 7))) (bvarE (lit 4))) (bvarE (lit 1))) :=
    appTTTy (appTTTy (appTTTy (appTTTy (recCodeTTTy hlsT) (liftTTy (litTy 9) hcP Obj.zeroTy)) (bvarETy (litTy 7))) (bvarETy (litTy 4))) (bvarETy (litTy 1))
  have hrhs_ev := BInhabT_Ev_rzSuccTy0T_elim2 hΔ3 hv (liftTTy (litTy 9) hkP Obj.zeroTy) (liftTTy (litTy 9) hrP Obj.zeroTy) (bvarETy (litTy 5)) (bvarETy (litTy 4))
    (bvarETy (litTy 2)) (bvarETy (litTy 1)) hrecE_T hrecC_T
    hvl hdkP3 hdrP3 hdhs3 hchs3 hn3 hcn3 hrec_ty hd_rec hStep3 hN3 hrec_ev
  -- `BDeriv`: `app4 e_v ... ≡ hs n (rec4 ... n)`!
  have hdeq_e_rhs : Thm envM Γ (BDeriv natT Δ3
      (appE (appE (appE (appE e_v (liftT (lit 9) kP zero)) (bvarE (lit 8))) (bvarE (lit 5))) (bvarE (lit 2)))
      (appE (appE (bvarE (lit 5)) (bvarE (lit 2))) (appE (appE (appE (appE (recConstT v) (liftT (lit 9) kP zero)) (bvarE (lit 8))) (bvarE (lit 5))) (bvarE (lit 2))))
      (appE (liftT (lit 9) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 2))))) := by
    cases isLhs
    · dsimp only [e_v]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact BDeriv_iotaSuccRhs_app4_beta hΔ3 hv (liftTTy (litTy 9) hkP Obj.zeroTy) (bvarETy (litTy 8)) (bvarETy (litTy 5)) (bvarETy (litTy 2)) hvl hdkP3 hdhz3 hdhs3 hn3
    · dsimp only [e_v]; simp only [↓reduceIte]
      exact btrans
        (BDeriv_iotaSuccLhs_app4_beta hΔ3 hv (liftTTy (litTy 9) hkP Obj.zeroTy) (bvarETy (litTy 8)) (bvarETy (litTy 5)) (bvarETy (litTy 2)) hvl hdkP3 hdhz3 hdhs3 hn3)
        (BDeriv_iotaSucc_apply4 hΔ3 hv (liftTTy (litTy 9) hkP Obj.zeroTy) (bvarETy (litTy 8)) (bvarETy (litTy 5)) (bvarETy (litTy 2)) hvl hdkP3 hdhz3 hdhs3 hn3)
  have hrp_sn := BDeriv_rP_app_ty hΔ3 (liftTTy (litTy 9) hkP Obj.zeroTy) (liftTTy (litTy 9) hrP Obj.zeroTy) (by otype) hdrP3 (BDeriv_succ_app hΔ3 (bvarETy (litTy 2)) hn3)
  have hd_Peq := bapp_pred hrp_sn hdeq_e_rhs
  have hd_P3 := btrans hd_Peq (bsymm hd_Peq)
  have hsub3 := BInhabT_EvalSub_lam_subCode_app hΔ3 (by otype) (numTTy (encExpr nat)) hb4_u (bvarETy (litTy 1)) hnc3_w hcn3
  orw_ [hrho4_eq] at hsub3
  have hd_s3_3 := BDeriv_subCodeT_ty hΔ3 (by otype) Obj.zeroTy (litTTy hb3_u) hnc3_w (BDeriv_litT_ty hΔ3 hb3_u)
  have hnc4 := CtxNatCodeT_cons hΔ3 (bvarETy (litTy 1)) (by otype) hcn3
    (CtxNatCodeT_cons hΔ3 (bvarETy (litTy 4)) (by otype) hchs3
      (CtxNatCodeT_cons hΔ3 (bvarETy (litTy 7)) (by otype) hchz3
        (CtxNatCodeT_cons hΔ3 (liftTTy (litTy 9) hcP Obj.zeroTy) (liftListTTy (litTy 9) Obj.zeroTy hρ) hcP3 hnc3_orig)))
  have hd_b4_3 := BDeriv_subCodeT_ty hΔ3 (by otype) Obj.zeroTy (litTTy hb4_u) hnc4 (BDeriv_litT_ty hΔ3 hb4_u)
  refine bevalsub_ev hd_P3 (bappTT hd_s3_3 hcn3) hd_b4_3 hsub3 ?_
  have hd_rhs_code := bappTT (bappTT hchs3 hcn3) hd_rec
  have hrhs_ev' := bev_defeq (bsymm hd_Peq) hd_rhs_code hrhs_ev
  cases isLhs
  · dsimp only [b4_u] at hd_b4_3 ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hd_b4_3 ⊢
    have heq := BInhabT_subCodeT_iotaSuccRhs_body hΔ3 (liftListTTy (litTy 9) Obj.zeroTy hρ) hu (liftTTy (litTy 9) hcP Obj.zeroTy) (bvarETy (litTy 7)) (bvarETy (litTy 4)) (bvarETy (litTy 1))
      hnc3_orig hcP3 hchz3 hchs3 hcn3
    exact bev_congr_symm hd_P3 hd_rhs_code hd_b4_3 heq hrhs_ev'
  · dsimp only [e_v, b4_u] at hd_P3 hd_b4_3 hrhs_ev' ⊢; simp only [↓reduceIte] at hd_P3 hd_b4_3 hrhs_ev' ⊢
    have hP3T : Tm envM Γ (appE (appE (liftT (lit 9) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 2))))
        (appE (appE (appE (appE (iotaSuccLhsT v) (liftT (lit 9) kP zero)) (bvarE (lit 8))) (bvarE (lit 5))) (bvarE (lit 2)))) :=
      appETy (appETy (liftTTy (litTy 9) hrP Obj.zeroTy) (appETy (numTTy (encExpr Incomplete.succ)) (bvarETy (litTy 2))))
        (appETy (appETy (appETy (appETy (iotaSuccLhsT_ty hv) (liftTTy (litTy 9) hkP Obj.zeroTy)) (bvarETy (litTy 8))) (bvarETy (litTy 5))) (bvarETy (litTy 2)))
    have hlhs_ev := BInhabT_Ev_iotaSucc_bw hΔ3 hP3T hlsT (liftTTy (litTy 9) hcP Obj.zeroTy) (bvarETy (litTy 7)) (bvarETy (litTy 4)) (bvarETy (litTy 1))
      hd_P3 hd_ls hcP3 hchz3 hchs3 hcn3 hrhs_ev'
    have hd_lhs_code := BDeriv_rec4_code_ty hΔ3 (litTTy (STy (pairTy hu Obj.zeroTy))) (liftTTy (litTy 9) hcP Obj.zeroTy) (bvarETy (litTy 7)) (bvarETy (litTy 4)) (appTTTy (litTTy (numTTy succCode)) (bvarETy (litTy 1)))
      hd_ls hcP3 hchz3 hchs3 (bappTT (BDeriv_litT_ty hΔ3 (numTTy succCode)) hcn3)
    have heq := BInhabT_subCodeT_iotaSuccLhs_body hΔ3 (liftListTTy (litTy 9) Obj.zeroTy hρ) hu (liftTTy (litTy 9) hcP Obj.zeroTy) (bvarETy (litTy 7)) (bvarETy (litTy 4)) (bvarETy (litTy 1))
      hnc3_orig hcP3 hchz3 hchs3 hcn3
    exact bev_congr_symm hd_P3 hd_lhs_code hd_b4_3 heq hlhs_ev

/-- Case-4 realizability for `iotaZeroLhsT u` (`isLhs = true`) and `iotaZeroRhsT u` (`isLhs = false`), `levT u = 2`. -/
private theorem ev_iotaZero_u2 {Γ : List VExpr} {Δ st ρ u : VExpr}
    (hΔ : Tm envM Γ Δ) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u) (isLhs : Bool)
    (h2 : Thm envM Γ (levT u =ₒ lit 2))
    (hcb : Thm envM Γ (Case4BaseT (iotaZeroTyT u) =ₒ zero))
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    let e := if isLhs then iotaZeroLhsT u else iotaZeroRhsT u
    Thm envM Γ (EvCasesOK Δ e (iotaZeroTyT u) st (subCodeT ρ zero (litT e))) := by
  intro e; dsimp only [e]
  have hkr_e : Thm envM Γ (krT (if isLhs then iotaZeroLhsT u else iotaZeroRhsT u) st =ₒ
      (if isLhs then iotaZeroLhsT param0Code else iotaZeroRhsT param0Code)) := by
    cases isLhs
    · exact krT_iotaZeroRhsT_u2 hu hst h2
    · exact krT_iotaZeroLhsT_u2 hu hst h2
  cases isLhs <;> (
    simp only [Bool.false_eq_true, ↓reduceIte] at hkr_e ⊢
    have hfl_lg := Case4BaseT_flevel2_isLarge_pos (by otype) (stγTy hst) hcb
    have hflA := Thm.conjE1 (by otype) (by otype) hfl_lg
    have hlgA := Thm.conjE2 (by otype) (by otype) hfl_lg
    unfold EvCasesOK EvCasesSmallOK
    refine Thm.conjI (by otype) (by otype) ?_ ?_
    · refine Thm.conjI (by otype) (by otype)
        (by ointro_c hf1; olift_c hflA; orw_ [hflA] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype))
        (by ointro_c _h; ointro_c hsm; olift_c hlgA; olift_c hlgA; orw_ [hsm] at hlgA; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlgA) (by otype))
    ointro_c _h; ointro_c _h
    olift_c h2; olift_c h2; olift_c hcb; olift_c hcb; olift_c hnc; olift_c hnc; olift_c hkr_e; olift_c hkr_e
    unfold EvCase4OK
    ointro_c; ointro_c; ointro_c; ointro_c hpre; ointro_c hch'; ointro_c
    olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2
    olift_c hcb; olift_c hcb; olift_c hcb; olift_c hcb; olift_c hcb; olift_c hcb
    olift_c hnc; olift_c hnc; olift_c hnc; olift_c hnc; olift_c hnc; olift_c hnc
    olift_c hkr_e; olift_c hkr_e; olift_c hkr_e; olift_c hkr_e; olift_c hkr_e; olift_c hkr_e
    olift_c hpre; olift_c hpre; olift_c hch'
    let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hch'
    let u1 := (fun {u} (_ : Thm envM Γ1 (levT u =ₒ lit 2)) => u) h2
    let e1 := (fun {e st ke} (_ : Thm envM Γ1 (krT e st =ₒ ke)) => e) hkr_e
    let st1 := (fun {e st ke} (_ : Thm envM Γ1 (krT e st =ₒ ke)) => st) hkr_e
    let ρ1 := (fun {Δ ρ} (_ : Thm envM Γ1 (CtxNatCodeT Δ ρ)) => ρ) hnc
    have hu1 : Tm envM Γ1 u1 := by dsimp only [u1]; otype
    have he1 : Tm envM Γ1 e1 := by dsimp only [e1]; otype
    have hst1 : Tm envM Γ1 st1 := by dsimp only [st1]; otype
    have hρ1 : Tm envM Γ1 ρ1 := by dsimp only [ρ1]; otype
    have hsp1 : Tm envM Γ1 (.bvar 0) := by otype
    have hΔ1 : Tm envM Γ1 (.bvar 4) := by otype
    have hst1' : Tm envM Γ1 (.bvar 3) := by otype
    have hm1 : Tm envM Γ1 (.bvar 5) := by otype
    have hctx := PrefixLiftRel_to_CtxExtRel hm1 (by otype) hΔ1 (by otype) hst1' hpre
    have hnc' := CtxNatCodeT_weak_CtxExtRel hm1 (by otype) hΔ1 hρ1 hctx hnc
    have hcb' : Thm envM Γ1 (Case4BaseT (liftT (.bvar 5) (iotaZeroTyT u1) zero) =ₒ zero) := by
      orw_ [liftT_iotaZeroTyT]; exact hcb
    have hA1 : Tm envM Γ1 (liftT (.bvar 5) (iotaZeroTyT u1) zero) := liftTTy hm1 (iotaZeroTyT_ty hu1) Obj.zeroTy
    have hke1 : Tm envM Γ1 (liftT (.bvar 5) (krT e1 st1) zero) := liftTTy hm1 (krTTy he1 hst1) Obj.zeroTy
    have hc1 : Tm envM Γ1 (liftT (.bvar 5) (subCodeT ρ1 zero (litT e1)) zero) := liftTTy hm1 (subCodeTTy hρ1 Obj.zeroTy (litTTy he1)) Obj.zeroTy
    refine (Thm.iffE2 (by otype) (by otype) (EvCase4At_unfold hsp1 hΔ1 hst1' hA1 hke1 hc1)).mp ?_
    refine Thm.conjI (by otype) (by otype) ?_
      (by ointro_c; ointro_c; ointro_c; ointro_c _h; ointro_c _h; ointro_c hnc4; ointro_c _h
          olift_c hcb'; olift_c hcb'; olift_c hcb'; olift_c hcb'; olift_c hcb'; olift_c hcb'; olift_c hcb'; olift_c hnc4
          exact Thm.exfalso (hnc4.mp hcb') (by otype))
    ointro_c _h; ointro_c _h; ointro_c; ointro_c; ointro_c hvm
    dsimp only [Γ1, u1, e1, st1, ρ1] at hnc' hvm ⊢
    olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2
    olift_c hcb; olift_c hcb; olift_c hcb; olift_c hcb; olift_c hcb
    olift_c hnc'; olift_c hnc'; olift_c hnc'; olift_c hnc'; olift_c hnc'
    olift_c hkr_e; olift_c hkr_e; olift_c hkr_e; olift_c hkr_e; olift_c hkr_e
    orw_ [liftT_iotaZeroTyT] at hvm
    orw_ [liftT_iotaZeroTyT]
    have hvm' := ValidMotive_elim hvm
    have hvm1 := Thm.conjE2 (by otype) (by otype) hvm'
    have hPfl := Thm.conjE1 (by otype) (by otype) hvm1
    have hvm2 := Thm.conjE2 (by otype) (by otype) hvm1
    have hPok := Thm.conjE1 (by otype) (by otype) hvm2
    have hdcP := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hvm2)
    have hPac := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hPok))
    have hinst_all := krT_inst_Case4BaseT_body (by otype) (by otype) (by otype) hcb hPfl hPac
    dsimp only at hinst_all
    have hfl_inst := Thm.conjE1 (by otype) (by otype) hinst_all
    refine Thm.conjI (by otype) (by otype)
      (by ointro_c hf1; olift_c hfl_inst; orw_ [hfl_inst] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype)) ?_
    ointro_c _h
    olift_c h2; olift_c hcb; olift_c hnc'; olift_c hkr_e; olift_c hPfl; olift_c hPok; olift_c hdcP; olift_c hPac
    let Γ3 := (fun {Γ} (_ : Thm envM Γ _) => Γ) _h
    let u3 := (fun {u} (_ : Thm envM Γ3 (levT u =ₒ lit 2)) => u) h2
    have hu3 : Tm envM Γ3 u3 := by dsimp only [u3]; otype
    have hst3 : Tm envM Γ3 (.bvar 9) := by otype
    have hP3 : Tm envM Γ3 (.bvar 3) := by otype
    have hΔ3 : Tm envM Γ3 (.bvar 10) := by otype
    have hm3 : Tm envM Γ3 (.bvar 11) := by otype
    have hv3 : Tm envM Γ3 (krLevelT (.bvar 3) (.bvar 9)) := by otype
    have hkP3 : Tm envM Γ3 (krT (.bvar 3) (.bvar 9)) := by otype
    have hrP3 : Tm envM Γ3 (rzT (.bvar 3) (.bvar 9)) := by otype
    have hcP3 : Tm envM Γ3 (.bvar 2) := by otype
    have hD_eq : Thm envM Γ3 (fst (Obj.div 7 (iotaZeroTyT u3)) =ₒ motiveTyT u3) := by
      unfold iotaZeroTyT; exact fst_div7_pi (motiveTyT_ty hu3) (by otype)
    have hD_fl3 : Thm envM Γ3 (flevelT (fst (Obj.div 7 (iotaZeroTyT u3))) (stγ (.bvar 9)) =ₒ lit 3) := by
      orw_ [hD_eq]; exact flevelT_motiveTyT_u2 hu3 (by otype) h2
    have hk3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hPok)))).mp hD_fl3
    unfold KrCase3OK at hk3
    have hvl := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk3)
    have hkrP_raw := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk3)))
    have hrzP_raw := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk3)))
    have hdkP : Thm envM Γ3 (BDeriv natT (.bvar 10) (krT (.bvar 3) (.bvar 9)) (krT (.bvar 3) (.bvar 9))
        (motiveTyT (krLevelT (.bvar 3) (.bvar 9)))) :=
      bcongr_ty (by orw_ [hD_eq, krT_motiveTyT_u2 hu3 hst3 h2, instL1T_motiveTyT_param0]) hkrP_raw
    have hdrP : Thm envM Γ3 (BDeriv natT (.bvar 10) (rzT (.bvar 3) (.bvar 9)) (rzT (.bvar 3) (.bvar 9))
        (piE natCode (piE (appE (liftT (lit 1) (krT (.bvar 3) (.bvar 9)) zero) (bvarE zero)) predTyCode))) :=
      bcongr_ty (by orw_ [hD_eq]; exact rzFamTyT_motiveTyT hu3 hst3 hkP3) hrzP_raw
    have hrz_body := (rzT_rec_parts_u2 hP3 hst3 hPfl hPac).2.1
    have hinst_B := instT_iotaZeroTy_body hu3 hP3
    first
    | (orw_ [hkr_e, liftT_iotaZeroRhsT hm3 param0CodeTy Obj.zeroTy, instL1T_iotaZeroRhsT_param0 hv3, hinst_B, hrz_body, liftT_subCodeT, Obj.liftT_litT]
       exact ev_iotaZero_u2_body hΔ3 (by otype) hu3 hv3 hkP3 hrP3 hcP3 false hnc' hvl hdkP hdrP hdcP)
    | (orw_ [hkr_e, liftT_iotaZeroLhsT hm3 param0CodeTy Obj.zeroTy, instL1T_iotaZeroLhsT_param0 hv3, hinst_B, hrz_body, liftT_subCodeT, Obj.liftT_litT]
       exact ev_iotaZero_u2_body hΔ3 (by otype) hu3 hv3 hkP3 hrP3 hcP3 true hnc' hvl hdkP hdrP hdcP)
  )

private theorem ev_iotaZeroLhs_u2 {Γ : List VExpr} {Δ st ρ u : VExpr}
    (hΔ : Tm envM Γ Δ) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u)
    (h2 : Thm envM Γ (levT u =ₒ lit 2))
    (hcb : Thm envM Γ (Case4BaseT (iotaZeroTyT u) =ₒ zero))
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (EvCasesOK Δ (iotaZeroLhsT u) (iotaZeroTyT u) st (subCodeT ρ zero (litT (iotaZeroLhsT u)))) :=
  ev_iotaZero_u2 hΔ hst hρ hu true h2 hcb hnc

private theorem ev_iotaZeroRhs_u2 {Γ : List VExpr} {Δ st ρ u : VExpr}
    (hΔ : Tm envM Γ Δ) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u)
    (h2 : Thm envM Γ (levT u =ₒ lit 2))
    (hcb : Thm envM Γ (Case4BaseT (iotaZeroTyT u) =ₒ zero))
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (EvCasesOK Δ (iotaZeroRhsT u) (iotaZeroTyT u) st (subCodeT ρ zero (litT (iotaZeroRhsT u)))) :=
  ev_iotaZero_u2 hΔ hst hρ hu false h2 hcb hnc

/-- Case-4 realizability for `iotaSuccLhsT u` (`isLhs = true`) and `iotaSuccRhsT u` (`isLhs = false`), `levT u = 2`. -/
private theorem ev_iotaSucc_u2 {Γ : List VExpr} {Δ st ρ u : VExpr}
    (hΔ : Tm envM Γ Δ) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u) (isLhs : Bool)
    (h2 : Thm envM Γ (levT u =ₒ lit 2))
    (hcb : Thm envM Γ (Case4BaseT (iotaSuccTyT u) =ₒ zero))
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    let e := if isLhs then iotaSuccLhsT u else iotaSuccRhsT u
    Thm envM Γ (EvCasesOK Δ e (iotaSuccTyT u) st (subCodeT ρ zero (litT e))) := by
  intro e; dsimp only [e]
  have hkr_e : Thm envM Γ (krT (if isLhs then iotaSuccLhsT u else iotaSuccRhsT u) st =ₒ
      (if isLhs then iotaSuccLhsT param0Code else iotaSuccRhsT param0Code)) := by
    cases isLhs
    · exact krT_iotaSuccRhsT_u2 hu hst h2
    · exact krT_iotaSuccLhsT_u2 hu hst h2
  cases isLhs <;> (
    simp only [Bool.false_eq_true, ↓reduceIte] at hkr_e ⊢
    have hfl_lg := Case4BaseT_flevel2_isLarge_pos (by otype) (stγTy hst) hcb
    have hflA := Thm.conjE1 (by otype) (by otype) hfl_lg
    have hlgA := Thm.conjE2 (by otype) (by otype) hfl_lg
    unfold EvCasesOK EvCasesSmallOK
    refine Thm.conjI (by otype) (by otype) ?_ ?_
    · refine Thm.conjI (by otype) (by otype)
        (by ointro_c hf1; olift_c hflA; orw_ [hflA] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype))
        (by ointro_c _h; ointro_c hsm; olift_c hlgA; olift_c hlgA; orw_ [hsm] at hlgA; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlgA) (by otype))
    ointro_c _h; ointro_c _h
    olift_c h2; olift_c h2; olift_c hcb; olift_c hcb; olift_c hnc; olift_c hnc; olift_c hkr_e; olift_c hkr_e
    unfold EvCase4OK
    ointro_c; ointro_c; ointro_c; ointro_c hpre; ointro_c hch'; ointro_c
    olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2
    olift_c hcb; olift_c hcb; olift_c hcb; olift_c hcb; olift_c hcb; olift_c hcb
    olift_c hnc; olift_c hnc; olift_c hnc; olift_c hnc; olift_c hnc; olift_c hnc
    olift_c hkr_e; olift_c hkr_e; olift_c hkr_e; olift_c hkr_e; olift_c hkr_e; olift_c hkr_e
    olift_c hpre; olift_c hpre; olift_c hch'
    let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hch'
    let u1 := (fun {u} (_ : Thm envM Γ1 (levT u =ₒ lit 2)) => u) h2
    let e1 := (fun {e st ke} (_ : Thm envM Γ1 (krT e st =ₒ ke)) => e) hkr_e
    let st1 := (fun {e st ke} (_ : Thm envM Γ1 (krT e st =ₒ ke)) => st) hkr_e
    let ρ1 := (fun {Δ ρ} (_ : Thm envM Γ1 (CtxNatCodeT Δ ρ)) => ρ) hnc
    have hu1 : Tm envM Γ1 u1 := by dsimp only [u1]; otype
    have he1 : Tm envM Γ1 e1 := by dsimp only [e1]; otype
    have hst1 : Tm envM Γ1 st1 := by dsimp only [st1]; otype
    have hρ1 : Tm envM Γ1 ρ1 := by dsimp only [ρ1]; otype
    have hsp1 : Tm envM Γ1 (.bvar 0) := by otype
    have hΔ1 : Tm envM Γ1 (.bvar 4) := by otype
    have hst1' : Tm envM Γ1 (.bvar 3) := by otype
    have hm1 : Tm envM Γ1 (.bvar 5) := by otype
    have hctx := PrefixLiftRel_to_CtxExtRel hm1 (by otype) hΔ1 (by otype) hst1' hpre
    have hnc' := CtxNatCodeT_weak_CtxExtRel hm1 (by otype) hΔ1 hρ1 hctx hnc
    have hcb' : Thm envM Γ1 (Case4BaseT (liftT (.bvar 5) (iotaSuccTyT u1) zero) =ₒ zero) := by
      orw_ [liftT_iotaSuccTyT]; exact hcb
    have hA1 : Tm envM Γ1 (liftT (.bvar 5) (iotaSuccTyT u1) zero) := liftTTy hm1 (iotaSuccTyT_ty hu1) Obj.zeroTy
    have hke1 : Tm envM Γ1 (liftT (.bvar 5) (krT e1 st1) zero) := liftTTy hm1 (krTTy he1 hst1) Obj.zeroTy
    have hc1 : Tm envM Γ1 (liftT (.bvar 5) (subCodeT ρ1 zero (litT e1)) zero) := liftTTy hm1 (subCodeTTy hρ1 Obj.zeroTy (litTTy he1)) Obj.zeroTy
    refine (Thm.iffE2 (by otype) (by otype) (EvCase4At_unfold hsp1 hΔ1 hst1' hA1 hke1 hc1)).mp ?_
    refine Thm.conjI (by otype) (by otype) ?_
      (by ointro_c; ointro_c; ointro_c; ointro_c _h; ointro_c _h; ointro_c hnc4; ointro_c _h
          olift_c hcb'; olift_c hcb'; olift_c hcb'; olift_c hcb'; olift_c hcb'; olift_c hcb'; olift_c hcb'; olift_c hnc4
          exact Thm.exfalso (hnc4.mp hcb') (by otype))
    ointro_c _h; ointro_c _h; ointro_c; ointro_c; ointro_c hvm
    dsimp only [Γ1, u1, e1, st1, ρ1] at hnc' hvm ⊢
    olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2
    olift_c hcb; olift_c hcb; olift_c hcb; olift_c hcb; olift_c hcb
    olift_c hnc'; olift_c hnc'; olift_c hnc'; olift_c hnc'; olift_c hnc'
    olift_c hkr_e; olift_c hkr_e; olift_c hkr_e; olift_c hkr_e; olift_c hkr_e
    orw_ [liftT_iotaSuccTyT] at hvm
    orw_ [liftT_iotaSuccTyT]
    have hvm' := ValidMotive_elim hvm
    have hvm1 := Thm.conjE2 (by otype) (by otype) hvm'
    have hPfl := Thm.conjE1 (by otype) (by otype) hvm1
    have hvm2 := Thm.conjE2 (by otype) (by otype) hvm1
    have hPok := Thm.conjE1 (by otype) (by otype) hvm2
    have hdcP := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hvm2)
    have hPac := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hPok))
    have hinst_all := krT_inst_Case4BaseT_body (by otype) (by otype) (by otype) hcb hPfl hPac
    dsimp only at hinst_all
    have hfl_inst := Thm.conjE1 (by otype) (by otype) hinst_all
    refine Thm.conjI (by otype) (by otype)
      (by ointro_c hf1; olift_c hfl_inst; orw_ [hfl_inst] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype)) ?_
    ointro_c _h
    olift_c h2; olift_c hcb; olift_c hnc'; olift_c hkr_e; olift_c hPfl; olift_c hPok; olift_c hdcP; olift_c hPac
    let Γ3 := (fun {Γ} (_ : Thm envM Γ _) => Γ) _h
    let u3 := (fun {u} (_ : Thm envM Γ3 (levT u =ₒ lit 2)) => u) h2
    have hu3 : Tm envM Γ3 u3 := by dsimp only [u3]; otype
    have hst3 : Tm envM Γ3 (.bvar 9) := by otype
    have hP3 : Tm envM Γ3 (.bvar 3) := by otype
    have hΔ3 : Tm envM Γ3 (.bvar 10) := by otype
    have hm3 : Tm envM Γ3 (.bvar 11) := by otype
    have hv3 : Tm envM Γ3 (krLevelT (.bvar 3) (.bvar 9)) := by otype
    have hkP3 : Tm envM Γ3 (krT (.bvar 3) (.bvar 9)) := by otype
    have hrP3 : Tm envM Γ3 (rzT (.bvar 3) (.bvar 9)) := by otype
    have hcP3 : Tm envM Γ3 (.bvar 2) := by otype
    have hD_eq : Thm envM Γ3 (fst (Obj.div 7 (iotaSuccTyT u3)) =ₒ motiveTyT u3) := by
      unfold iotaSuccTyT; exact fst_div7_pi (motiveTyT_ty hu3) (by otype)
    have hD_fl3 : Thm envM Γ3 (flevelT (fst (Obj.div 7 (iotaSuccTyT u3))) (stγ (.bvar 9)) =ₒ lit 3) := by
      orw_ [hD_eq]; exact flevelT_motiveTyT_u2 hu3 (by otype) h2
    have hk3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hPok)))).mp hD_fl3
    unfold KrCase3OK at hk3
    have hvl := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk3)
    have hkrP_raw := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk3)))
    have hrzP_raw := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk3)))
    have hdkP : Thm envM Γ3 (BDeriv natT (.bvar 10) (krT (.bvar 3) (.bvar 9)) (krT (.bvar 3) (.bvar 9))
        (motiveTyT (krLevelT (.bvar 3) (.bvar 9)))) :=
      bcongr_ty (by orw_ [hD_eq, krT_motiveTyT_u2 hu3 hst3 h2, instL1T_motiveTyT_param0]) hkrP_raw
    have hdrP : Thm envM Γ3 (BDeriv natT (.bvar 10) (rzT (.bvar 3) (.bvar 9)) (rzT (.bvar 3) (.bvar 9))
        (piE natCode (piE (appE (liftT (lit 1) (krT (.bvar 3) (.bvar 9)) zero) (bvarE zero)) predTyCode))) :=
      bcongr_ty (by orw_ [hD_eq]; exact rzFamTyT_motiveTyT hu3 hst3 hkP3) hrzP_raw
    have hrz_body := (rzT_rec_parts_u2 hP3 hst3 hPfl hPac).2.2
    have hinst_B := instT_iotaSuccTy_body hu3 hP3
    first
    | (orw_ [hkr_e, liftT_iotaSuccRhsT hm3 param0CodeTy Obj.zeroTy, instL1T_iotaSuccRhsT_param0 hv3, hinst_B, hrz_body, liftT_subCodeT, Obj.liftT_litT]
       exact ev_iotaSucc_u2_body hΔ3 (by otype) hu3 hv3 hkP3 hrP3 hcP3 false hnc' hvl hdkP hdrP hdcP)
    | (orw_ [hkr_e, liftT_iotaSuccLhsT hm3 param0CodeTy Obj.zeroTy, instL1T_iotaSuccLhsT_param0 hv3, hinst_B, hrz_body, liftT_subCodeT, Obj.liftT_litT]
       exact ev_iotaSucc_u2_body hΔ3 (by otype) hu3 hv3 hkP3 hrP3 hcP3 true hnc' hvl hdkP hdrP hdcP)
  )

private theorem ev_iotaSuccLhs_u2 {Γ : List VExpr} {Δ st ρ u : VExpr}
    (hΔ : Tm envM Γ Δ) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u)
    (h2 : Thm envM Γ (levT u =ₒ lit 2))
    (hcb : Thm envM Γ (Case4BaseT (iotaSuccTyT u) =ₒ zero))
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (EvCasesOK Δ (iotaSuccLhsT u) (iotaSuccTyT u) st (subCodeT ρ zero (litT (iotaSuccLhsT u)))) :=
  ev_iotaSucc_u2 hΔ hst hρ hu true h2 hcb hnc

private theorem ev_iotaSuccRhs_u2 {Γ : List VExpr} {Δ st ρ u : VExpr}
    (hΔ : Tm envM Γ Δ) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ) (hu : Tm envM Γ u)
    (h2 : Thm envM Γ (levT u =ₒ lit 2))
    (hcb : Thm envM Γ (Case4BaseT (iotaSuccTyT u) =ₒ zero))
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (EvCasesOK Δ (iotaSuccRhsT u) (iotaSuccTyT u) st (subCodeT ρ zero (litT (iotaSuccRhsT u)))) :=
  ev_iotaSucc_u2 hΔ hst hρ hu false h2 hcb hnc

private theorem ev_rule_extra {Γ : List VExpr} {c g e1 e2 A : VExpr}
    (hc : Tm envM Γ c) (hg : Tm envM Γ g) (he1 : Tm envM Γ e1) (he2 : Tm envM Γ e2) (hA : Tm envM Γ A)
    (htag : Thm envM Γ (mod 16 c =ₒ lit 12))
    (hcert : Thm envM Γ (certT natT (fun _ => true) c =ₒ zero))
    (hleaf : Thm envM Γ (leafT c =ₒ zero))
    (hj : Thm envM Γ (jT c =ₒ judgT g e1 e2 A)) :
    Thm envM Γ (evSoundP g e1 e2 A) := by
  refine nat_extra_elim hc hg he1 he2 hA (evSoundPTy hg he1 he2 hA) htag hcert hleaf hj ?_ ?_
  · -- iotaSucc
    intro Δ' k u hu hle1 he1' he2' hA' _ wkT _
    have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
    rw [evSoundP_liftN]; unfold evSoundP
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
    olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
    olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
    olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
    olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
    orw_ [he1', he2', hA', parSubT_iotaSuccLhsT, parSubT_iotaSuccRhsT, parSubT_iotaSuccTyT]
    let Γc := (fun {Γ} (_ : Thm envM Γ _) => Γ) henv
    have ev := unpackEvEnv (by otype : Tm envM Γc (.bvar 6)) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
    have hnc := ev.hnc
    dsimp only [Γc] at hle1 hnc ⊢
    refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle1) ?_ ?_
    · -- `levT u = 1` (Case 1)
      intro h1; olift_c hnc; onorm_c at h1 ⊢
      let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) h1
      let u1 := (fun {u} (_ : Thm envM Γ1 (levT u =ₒ lit 1)) => u) h1
      have hu1 : Tm envM Γ1 u1 := by dsimp only [u1]; otype
      have hst1 : Tm envM Γ1 (.bvar 3) := by otype
      have hf1 := (flevelT_rec_parts_u1 hu1 (stγTy hst1) h1).2.2
      have hkr := (krT_rec_parts_u1 hu1 hst1 h1).2.2
      have mk_u1 : ∀ {e : VExpr} (he : Tm envM Γ1 e),
          Thm envM Γ1 (BInhabT (.bvar 7) (EvT kIs_u1 (subCodeT (.bvar 2) zero (litT e)))) →
          Thm envM Γ1 (EvCasesOK (.bvar 7) e (iotaSuccTyT u1) (.bvar 3) (subCodeT (.bvar 2) zero (litT e))) :=
        fun he hev => by
          unfold EvCasesOK EvCasesSmallOK
          dsimp only [Γ1] at hkr hf1 he hev ⊢
          refine Thm.conjI (by otype) (by otype) ?_
            (by ointro_c hf2; ointro_c _h; olift_c hf1; olift_c hf1; olift_c hf2; orw_ [hf1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype))
          exact Thm.conjI (by otype) (by otype)
            (by ointro_c _h; olift_c hkr; olift_c hev; orw_ [hkr]; exact hev)
            (by ointro_c hf2; ointro_c _h; olift_c hf1; olift_c hf1; olift_c hf2; orw_ [hf1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype))
      exact Thm.conjI (by otype) (by otype)
        (mk_u1 (iotaSuccLhsT_ty hu1) (ev_iotaSuccLhs_u1 (by otype) (by otype) hu1 hnc))
        (mk_u1 (iotaSuccRhsT_ty hu1) (ev_iotaSuccRhs_u1 (by otype) (by otype) hu1 hnc))
    · -- `levT u = 2` (Case 4)
      intro h2; olift_c hnc; olift_c hle1; onorm_c at h2 ⊢
      let Γ2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) h2
      let u2 := (fun {u} (_ : Thm envM Γ2 (levT u =ₒ lit 2)) => u) h2
      have hu2 : Tm envM Γ2 u2 := by dsimp only [u2]; otype
      have hcb := Case4BaseT_iotaSuccTyT hu2 hle1 h2
      exact Thm.conjI (by otype) (by otype)
        (ev_iotaSuccLhs_u2 (by otype) (by otype) (by otype) hu2 h2 hcb hnc)
        (ev_iotaSuccRhs_u2 (by otype) (by otype) (by otype) hu2 h2 hcb hnc)
  · -- iotaZero
    intro Δ' k u hu hle1 he1' he2' hA' _ wkT _
    have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
    rw [evSoundP_liftN]; unfold evSoundP
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
    olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
    olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
    olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
    olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
    orw_ [he1', he2', hA', parSubT_iotaZeroLhsT, parSubT_iotaZeroRhsT, parSubT_iotaZeroTyT]
    let Γc := (fun {Γ} (_ : Thm envM Γ _) => Γ) henv
    have ev := unpackEvEnv (by otype : Tm envM Γc (.bvar 6)) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
    have hnc := ev.hnc
    dsimp only [Γc] at hle1 hnc ⊢
    refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle1) ?_ ?_
    · -- `levT u = 1` (Case 1)
      intro h1; olift_c hnc; onorm_c at h1 ⊢
      let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) h1
      let u1 := (fun {u} (_ : Thm envM Γ1 (levT u =ₒ lit 1)) => u) h1
      have hu1 : Tm envM Γ1 u1 := by dsimp only [u1]; otype
      have hst1 : Tm envM Γ1 (.bvar 3) := by otype
      have hf1 := (flevelT_rec_parts_u1 hu1 (stγTy hst1) h1).2.1
      have hkr := (krT_rec_parts_u1 hu1 hst1 h1).2.1
      have mk_u1 : ∀ {e : VExpr} (he : Tm envM Γ1 e),
          Thm envM Γ1 (BInhabT (.bvar 7) (EvT kIz_u1 (subCodeT (.bvar 2) zero (litT e)))) →
          Thm envM Γ1 (EvCasesOK (.bvar 7) e (iotaZeroTyT u1) (.bvar 3) (subCodeT (.bvar 2) zero (litT e))) :=
        fun he hev => by
          unfold EvCasesOK EvCasesSmallOK
          dsimp only [Γ1] at hkr hf1 he hev ⊢
          refine Thm.conjI (by otype) (by otype) ?_
            (by ointro_c hf2; ointro_c _h; olift_c hf1; olift_c hf1; olift_c hf2; orw_ [hf1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype))
          exact Thm.conjI (by otype) (by otype)
            (by ointro_c _h; olift_c hkr; olift_c hev; orw_ [hkr]; exact hev)
            (by ointro_c hf2; ointro_c _h; olift_c hf1; olift_c hf1; olift_c hf2; orw_ [hf1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype))
      exact Thm.conjI (by otype) (by otype)
        (mk_u1 (iotaZeroLhsT_ty hu1) (ev_iotaZeroLhs_u1 (by otype) (by otype) hu1 hnc))
        (mk_u1 (iotaZeroRhsT_ty hu1) (ev_iotaZeroRhs_u1 (by otype) (by otype) hu1 hnc))
    · -- `levT u = 2` (Case 4)
      intro h2; olift_c hnc; olift_c hle1; onorm_c at h2 ⊢
      let Γ2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) h2
      let u2 := (fun {u} (_ : Thm envM Γ2 (levT u =ₒ lit 2)) => u) h2
      have hu2 : Tm envM Γ2 u2 := by dsimp only [u2]; otype
      have hcb := Case4BaseT_iotaZeroTyT hu2 hle1 h2
      exact Thm.conjI (by otype) (by otype)
        (ev_iotaZeroLhs_u2 (by otype) (by otype) (by otype) hu2 h2 hcb hnc)
        (ev_iotaZeroRhs_u2 (by otype) (by otype) (by otype) hu2 h2 hcb hnc)

/-! #### 3.12 Main Soundness Theorem `ev_sound_obj` and Closed Corollary -/

/-- **Theorem B (object-level realizability soundness over `BDeriv natT`)**:
every bounded derivation `BDeriv natT g e1 e2 A` is realized under any valid `EvEnvRel`. -/
theorem ev_sound_obj {Γ : List VExpr} {g e1 e2 A Δ γ θ sh st ρ : VExpr}
    (hg : Tm envM Γ g) (he1 : Tm envM Γ e1) (he2 : Tm envM Γ e2) (hA : Tm envM Γ A)
    (hΔ : Tm envM Γ Δ) (hγ : Tm envM Γ γ) (hθ : Tm envM Γ θ) (hsh : Tm envM Γ sh) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ)
    (hd : Thm envM Γ (BDeriv natT g e1 e2 A))
    (henv : Thm envM Γ (EvEnvRel Δ g γ θ sh st ρ)) :
    Thm envM Γ (EvCasesOK Δ (parSubT θ sh e1) (parSubT θ sh A) st (subCodeT ρ zero (litT e1)) ∧ₒ
      EvCasesOK Δ (parSubT θ sh e2) (parSubT θ sh A) st (subCodeT ρ zero (litT e2))) := by
  have hPty : ∀ {Γ' g e1 e2 A}, Tm envM Γ' g → Tm envM Γ' e1 → Tm envM Γ' e2 → Tm envM Γ' A →
      envM.HasType Γ' (evSoundP g e1 e2 A) (.sort .zero) := fun hg he1 he2 hA => evSoundPTy hg he1 he2 hA
  have hP := BDeriv.ind evSoundP hPty (fun _ _ _ _ _ _ => evSoundP_liftN) (fun _ _ _ _ _ _ => evSoundP_inst)
    -- 0: bvar
    (fun {Γ' g i A} hg hi hA hlk => ev_rule_bvar hg hi hA hlk)
    -- 1: symm
    (fun {Γ' g e1 e2 A} hg he1 he2 hA _ ih => ev_rule_symm hg he2 he1 hA ih)
    -- 2: trans
    (fun {Γ' g e1 m e2 A} hg he1 hm he2 hA _ _ ih1 ih2 => ev_rule_trans hg he1 hm he2 hA ih1 ih2)
    -- 3: sortDF
    (fun {Γ' g l1 l2} hg hl1 hl2 h1 _ => ev_rule_sortDF hg hl1 hl2 h1)
    -- 4: constDF
    (fun {Γ' c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      ev_rule_constDF hc hg he1 he2 hA htag hcert hleaf hj)
    -- 5: appDF
    (fun {Γ' g D B f1 f2 a1 a2} hg hD hB hf1 hf2 ha1 ha2 hdf hda ihf iha =>
      ev_rule_appDF hg hD hB hf1 hf2 ha1 ha2 hdf hda ihf iha)
    -- 6: lamDF
    (fun {Γ' g u D1 D2 b1 b2 B} hg hu hD1 hD2 hb1 hb2 hB hdD hdb _ ihb =>
      ev_rule_lamDF hg hu hD1 hD2 hb1 hb2 hB hdD hdb ihb)
    -- 7: forallEDF
    (fun {Γ' g u v D1 D2 B1 B2} hg hu hv hD1 hD2 hB1 hB2 hleu hlev hdD hdB _ _ =>
      ev_rule_forallEDF hg hu hv hD1 hD2 hB1 hB2 hleu hlev
        (BDeriv.forallEDF hg hu hv hD1 hD2 hB1 hB2 hleu hlev hdD hdB))
    -- 8: defeqDF
    (fun {Γ' g u A1 A2 e1 e2} hg hu hA1 hA2 he1 he2 hdA hde _ ihe =>
      ev_rule_defeqDF hg hu hA1 hA2 he1 he2 hdA hde ihe)
    -- 9: beta
    (fun {Γ' g D b B a} hg hD hb hB ha hdb hda ihb iha =>
      ev_rule_beta hg hD hb hB ha hdb hda ihb iha)
    -- 10: eta
    (fun {Γ' g e D B} hg he hD hB hde ihe =>
      ev_rule_eta hg he hD hB hde ihe)
    -- 11: proofIrrel
    (fun {Γ' g p h1 h2} hg hp hh1 hh2 _ _ _ _ ih1 ih2 =>
      ev_rule_proofIrrel hg hp hh1 hh2 ih1 ih2)
    -- 12: extra
    (fun {Γ' c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      ev_rule_extra hc hg he1 he2 hA htag hcert hleaf hj)
    hg he1 he2 hA hd
  unfold evSoundP at hP
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE hP hΔ) hγ) hθ) hsh) hst) hρ
  onorm_c at s
  exact s.mp henv

/-- Closed specialization of Theorem B: any closed derivation `BDeriv natT 0 e1 e2 A`
satisfies `EvCasesOK 0 e1 A (packSt 0 0 0 0 0) (litT e1)`. -/
theorem ev_sound_obj_closed {Γ : List VExpr} {e1 e2 A : VExpr}
    (he1 : Tm envM Γ e1) (he2 : Tm envM Γ e2) (hA : Tm envM Γ A)
    (hd : Thm envM Γ (BDeriv natT zero e1 e2 A)) :
    Thm envM Γ (EvCasesOK zero e1 A (packSt zero zero zero zero zero) (litT e1)) := by
  have hres := Thm.conjE1 (by otype) (by otype)
    (ev_sound_obj Obj.zeroTy he1 he2 hA Obj.zeroTy Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype) Obj.zeroTy hd EvEnvRel_zero)
  orw_ [parSubT_zero_zero he1, parSubT_zero_zero hA, subCodeT_zero Obj.zeroTy (litTTy he1)] at hres
  exact hres

end RealizeMainSec

/-! ### Part 4: Headline Theorem `blem_imp_box2Bot` -/

section RealizeMainPart4
open VExpr Typing PR CertRules ExprPR FriedmanSound Realize EvalClose
set_option maxHeartbeats 1200000

/-- **Internalized Kleene realizability refutation of `PL_nat ⊆ PL_cl`**:
inside `bounded natEnv`, provability of `BProvN ⊥ ∨ ¬ BProvN ⊥` in `bchkT natT`
implies provability of `BProvN ⊥` in `bchkT natT`. -/
theorem blem_imp_box2Bot :
    BProvable natEnv (Obj.imp (BProvN (disj (BProvN falseS) (neg (BProvN falseS)))) (BProvN (BProvN falseS))) := by
  refine Thm.introH (env := envM) (BProvNTy X₀) fun hbox => ?_
  have hbox' : Thm envM [BProvN X₀] (BProvN X₀) := hbox.cast (by simp only [VExpr.lift, obj_simp, X₀])
  refine (Thm.exEHT (by otype) (BProvNTy (BProvN falseS)) hbox' fun hc hprf => ?_).cast (by simp only [VExpr.lift, obj_simp])
  onorm_c at hc hprf ⊢
  let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hprf
  have hbp := (bprf_iff (T := natT) (numTTy (encExpr X₀)) (by otype : Tm envM Γ1 (.bvar 1))).1 hprf
  have hinv := prfT_inv (T := natT) (numTTy (encExpr X₀)) (by otype : Tm envM Γ1 (.bvar 1)) hbp.1
  have hder : Thm envM Γ1 (BDeriv natT zero (fldT 1 (jT (.bvar 1))) (fldT 1 (jT (.bvar 1))) (numT (encExpr X₀))) :=
    BDeriv.intro Obj.zeroTy (by otype) (by otype) (numTTy (encExpr X₀)) (by otype) hinv.1 hbp.2 hinv.2
  have hev := ev_sound_obj_closed (by otype) (by otype) (numTTy (encExpr X₀)) hder
  have hflX0 : Thm envM Γ1 (flevelT (numT (encExpr X₀)) (stγ (packSt zero zero zero zero zero)) =ₒ lit 1) := by
    orw_ [stγ_pack]
    have h := flevelT_of_expr (env := envM) (Γ := Γ1) X₀ [] smallExpr_X0.closedN smallExpr_X0.constLevelsWF Obj.zeroTy
    simpa [consLits, Friedman.flevel, VLevel.eval, X₀, disj, neg, BProvN, falseS, Obj.imp, obj_simp] using h
  unfold EvCasesOK EvCasesSmallOK at hev
  have hev1 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hev)).mp hflX0
  orw_ [packSt_zero, krT_X0_eq] at hev1
  have hps := BInhabT_lem_extractor (by otype : Tm envM Γ1 (fldT 1 (jT (.bvar 1)))) hev1
  have hclose := Thm.allE (blem_of_prov_lemEval.weak0 (Γ := Γ1))
    (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (by otype : Tm envM Γ1 (fldT 1 (jT (.bvar 1)))) (numTTy zeroCode)) const0Ty) const1Ty)
  onorm_c at hclose
  exact hclose.mp hps

end RealizeMainPart4

end Incomplete.RealizeObj
