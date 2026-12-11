module
import all Init.Prelude
import all Lean.Level

public import Incomplete.Int.RealizeRecCore

/-!
# Recursor & Constant Realizability (`RealizeRec`)

Object-level realizability soundness for `nat.rec` (`ev_rec_u1`, `ev_rec_u2`)
and constant derivations (`ev_rule_constDF`).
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

section RealizeRecSec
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

private theorem krT_nat_c {Γ : List VExpr} {st' : VExpr} (hst' : Tm envM Γ st') :
    Thm envM Γ (krT (numT (encExpr nat)) st' =ₒ natCode) := by
  have hc : Thm envM Γ (numT (encExpr nat) =ₒ constE (numT (encName ``Nat)) (numT (encList encLevel []))) := by
    unfold nat constE tagT; exact numT_enc_const ``Nat []
  have hne : Thm envM Γ (zero <ₒ eqzT (numT (encName ``Nat)) (numT (encName ``Nat.rec))) :=
    eqzT_pos_of_ne (env := envM) (numTTy (encName ``Nat)) (numTTy (encName ``Nat.rec))
      (Bimodal.numT_ne (env := envM) (Γ := Γ) (by decide : encName ``Nat ≠ encName ``Nat.rec))
  orw_ [hc, krT_const (numTTy _) (numTTy _) hst', ← hc, flevelT_nat_c (stγTy hst')]
  rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]; unfold natCode; orefl

private theorem rzT_nat_c {Γ : List VExpr} {st' : VExpr} (hst' : Tm envM Γ st') :
    Thm envM Γ (rzT (numT (encExpr nat)) st' =ₒ rzNatCode) := by
  have hc : Thm envM Γ (numT (encExpr nat) =ₒ constE (numT (encName ``Nat)) (numT (encList encLevel []))) := by
    unfold nat constE tagT; exact numT_enc_const ``Nat []
  orw_ [hc, rzT_const (numTTy _) (numTTy _) hst', eqzT_eq_zero_of_eq (numTTy _) (numTTy _) (Thm.refl (numTTy _)), ifzT_zero]

private theorem krT_zero_c {Γ : List VExpr} {st' : VExpr} (hst' : Tm envM Γ st') :
    Thm envM Γ (krT (numT (encExpr Incomplete.zero)) st' =ₒ numT (encExpr Incomplete.zero)) := by
  have hc : Thm envM Γ (numT (encExpr Incomplete.zero) =ₒ constE (numT (encName ``Nat.zero)) (numT (encList encLevel []))) := by
    unfold Incomplete.zero constE tagT; exact numT_enc_const ``Nat.zero []
  have hne : Thm envM Γ (zero <ₒ eqzT (numT (encName ``Nat.zero)) (numT (encName ``Nat.rec))) :=
    eqzT_pos_of_ne (env := envM) (numTTy (encName ``Nat.zero)) (numTTy (encName ``Nat.rec))
      (Bimodal.numT_ne (env := envM) (Γ := Γ) (by decide : encName ``Nat.zero ≠ encName ``Nat.rec))
  orw_ [hc, krT_const (numTTy _) (numTTy _) hst', ← hc, flevelT_zero_c (stγTy hst')]
  rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]

private theorem krT_succ_c {Γ : List VExpr} {st' : VExpr} (hst' : Tm envM Γ st') :
    Thm envM Γ (krT (numT (encExpr Incomplete.succ)) st' =ₒ numT (encExpr Incomplete.succ)) := by
  have hc : Thm envM Γ (numT (encExpr Incomplete.succ) =ₒ constE (numT (encName ``Nat.succ)) (numT (encList encLevel []))) := by
    unfold Incomplete.succ constE tagT; exact numT_enc_const ``Nat.succ []
  have hne : Thm envM Γ (zero <ₒ eqzT (numT (encName ``Nat.succ)) (numT (encName ``Nat.rec))) :=
    eqzT_pos_of_ne (env := envM) (numTTy (encName ``Nat.succ)) (numTTy (encName ``Nat.rec))
      (Bimodal.numT_ne (env := envM) (Γ := Γ) (by decide : encName ``Nat.succ ≠ encName ``Nat.rec))
  orw_ [hc, krT_const (numTTy _) (numTTy _) hst', ← hc, flevelT_succ_c (stγTy hst')]
  rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]

theorem liftT_subCodeT_litT {Γ : List VExpr} {m ρ e : VExpr}
    (hm : Tm envM Γ m) (hρ : Tm envM Γ ρ) (he : Tm envM Γ e) :
    Thm envM Γ (liftT m (subCodeT ρ zero (litT e)) zero =ₒ subCodeT (liftListT m zero ρ) zero (litT e)) := by
  orw_ [liftT_subCodeT hρ hm Obj.zeroTy Obj.zeroTy (litTTy he), Obj.liftT_litT]

local macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact rM_u1Ty)
local macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact kS_u1Ty)
local macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact kRec_u1Ty)
local macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact kIz_u1Ty)
local macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact kIs_u1Ty)
local macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine rzSuccTyTTy ?_ ?_) <;> otype))
local macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine rzSuccTy0TTy ?_ ?_) <;> otype))

theorem BDeriv_rM_u1_ty {Γ : List VExpr} {Δ : VExpr} (hΔ : Tm envM Γ Δ) :
    Thm envM Γ (BDeriv natT Δ rM_u1 rM_u1 (piE relTyCode predTyCode)) := by
  unfold rM_u1
  have h := BDeriv_rzPiLargeT_ty hΔ natCodeTy rzNatCodeTy predTyCodeTy (lamETy predTyCodeTy truePredCodeTy)
    lvl1CodeTy lvlImax11CodeTy le1T_lvl1 le1T_lvlImax11
    (BDeriv_natCode_ty hΔ) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty hΔ))
    (BDeriv_predTyCode_ty (by otype)) (BDeriv_lam_truePred_ty (by otype))
  exact bcongr_ty (by orw_ [relTyCode_eq_pi]) h

theorem BDeriv_app_rel_n {Γ : List VExpr} {Δ P n : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P) (hn : Tm envM Γ n)
    (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode))
    (hdn : Thm envM Γ (BDeriv natT Δ n n natCode)) :
    Thm envM Γ (BDeriv natT Δ (appE P n) (appE P n) predTyCode) :=
  bcongr_ty (instT_predTyCode hn Obj.zeroTy)
    (BDeriv.appDF hΔ natCodeTy predTyCodeTy hP hP hn hn (bcongr_ty relTyCode_eq_pi hdP) hdn)

theorem BDeriv_app_rel_zero {Γ : List VExpr} {Δ P : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P)
    (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode)) :
    Thm envM Γ (BDeriv natT Δ (appE P (numT (encExpr Incomplete.zero))) (appE P (numT (encExpr Incomplete.zero))) predTyCode) :=
  BDeriv_app_rel_n hΔ hP (numTTy _) hdP (BDeriv_zero_ty hΔ)

theorem BDeriv_app_rel_sn {Γ : List VExpr} {Δ P n : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P) (hn : Tm envM Γ n)
    (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode))
    (hdn : Thm envM Γ (BDeriv natT Δ n n natCode)) :
    Thm envM Γ (BDeriv natT Δ (appE P (appE (numT (encExpr Incomplete.succ)) n)) (appE P (appE (numT (encExpr Incomplete.succ)) n)) predTyCode) :=
  BDeriv_app_rel_n hΔ hP (by otype) hdP (BDeriv_succ_app hΔ hn hdn)

theorem BDeriv_app_rel_sn_w1 {Γ : List VExpr} {Δ P n : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P) (hn : Tm envM Γ n)
    (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode))
    (hdn : Thm envM Γ (BDeriv natT Δ n n natCode)) :
    Thm envM Γ (BDeriv natT (S (pair trueST Δ))
      (appE (liftT (lit 1) P zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) n zero)))
      (appE (liftT (lit 1) P zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) n zero))) predTyCode) := by
  have hP1 := bcongr_ty lift1_relTyCode (bweak1_cons trueST hΔ trueSTTy hP hP relTyCodeTy hdP)
  have hn1 := bcongr_ty lift1_natCode (bweak1_cons trueST hΔ trueSTTy hn hn natCodeTy hdn)
  exact BDeriv_app_rel_sn (by otype) (by otype) (by otype) hP1 hn1

private theorem BDeriv_app_rel_b0 {Γ : List VExpr} {Δ P : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P)
    (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode)) :
    Thm envM Γ (BDeriv natT (S (pair natCode Δ)) (appE (liftT (lit 1) P zero) (bvarE zero)) (appE (liftT (lit 1) P zero) (bvarE zero)) predTyCode) :=
  BDeriv_app_rel_n (by otype) (by otype) (bvarETy Obj.zeroTy)
    (bcongr_ty lift1_relTyCode (bweak1_cons natCode hΔ natCodeTy hP hP relTyCodeTy hdP)) (bvar_nat0 Δ hΔ)

theorem BDeriv_app_rel_sb0 {Γ : List VExpr} {Δ P : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P)
    (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode)) :
    Thm envM Γ (BDeriv natT (S (pair natCode Δ))
      (appE (liftT (lit 1) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))
      (appE (liftT (lit 1) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) predTyCode) :=
  BDeriv_app_rel_sn (by otype) (by otype) (bvarETy Obj.zeroTy)
    (bcongr_ty lift1_relTyCode (bweak1_cons natCode hΔ natCodeTy hP hP relTyCodeTy hdP)) (bvar_nat0 Δ hΔ)

theorem BDeriv_kS_u1_inner {Γ : List VExpr} {Δ P : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P)
    (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode)) :
    Thm envM Γ (BDeriv natT (S (pair natCode Δ))
      (krPiPropSmallT (appE (liftT (lit 1) P zero) (bvarE zero))
        (appE (liftT (lit 2) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))
      (krPiPropSmallT (appE (liftT (lit 1) P zero) (bvarE zero))
        (appE (liftT (lit 2) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) predTyCode) := by
  have hP1 := bcongr_ty lift1_relTyCode (bweak1_cons natCode hΔ natCodeTy hP hP relTyCodeTy hdP)
  have hP2 := bcongr_ty lift1_relTyCode (bcongr_lr (lift2_eq_lift11 hP) (lift2_eq_lift11 hP)
    (bweak1_cons trueST (by otype) trueSTTy (by otype) (by otype) relTyCodeTy hP1))
  exact BDeriv_krPiPropSmallT_ty (by otype) (by otype) (by otype)
    (BDeriv_app_rel_n (by otype) (by otype) (bvarETy Obj.zeroTy) hP1 (bvar_nat0 Δ hΔ))
    (BDeriv_app_rel_sn (by otype) (by otype) (bvarETy (litTy 1)) hP2 (bvar_nat1 Δ trueST hΔ trueSTTy))

theorem BDeriv_kS_u1_at {Γ : List VExpr} {Δ P : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P)
    (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode)) :
    Thm envM Γ (BDeriv natT Δ
      (krPiPropLargeT natCode rzNatCode
        (krPiPropSmallT (appE (liftT (lit 1) P zero) (bvarE zero))
          (appE (liftT (lit 2) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
      (krPiPropLargeT natCode rzNatCode
        (krPiPropSmallT (appE (liftT (lit 1) P zero) (bvarE zero))
          (appE (liftT (lit 2) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))) predTyCode) :=
  BDeriv_krPiPropLargeT_ty hΔ natCodeTy rzNatCodeTy (by otype) lvl1CodeTy le1T_lvl1
    (BDeriv_natCode_ty hΔ) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty hΔ))
    (BDeriv_kS_u1_inner hΔ hP hdP)

theorem instT_kS_u1_inner {Γ : List VExpr} {P n : VExpr}
    (hP : Tm envM Γ P) (hn : Tm envM Γ n) :
    Thm envM Γ (instT (krPiPropSmallT (appE (liftT (lit 1) P zero) (bvarE zero))
        (appE (liftT (lit 2) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) n zero =ₒ
      krPiPropSmallT (appE P n)
        (appE (liftT (lit 1) P zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) n zero)))) := by
  orw_ [instT_krPiPropSmallT, S0_1,
    instT_appE, instT_liftT_self hP hn Obj.zeroTy,
    instT_bvarE_eq hn Obj.zeroTy, liftT_zero_n hn Obj.zeroTy,
    instT_appE, instT_liftT_succ_at 1 hP hn,
    instT_appE,
    instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hn (litTy 1) (zero_le (litTy 1)),
    instT_bvarE_eq hn (litTy 1)]

theorem instT_app_rel_sn_trueIT {Γ : List VExpr} {P n : VExpr}
    (hP : Tm envM Γ P) (hn : Tm envM Γ n) :
    Thm envM Γ (instT (appE (liftT (lit 1) P zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) n zero))) trueIT zero =ₒ
      appE P (appE (numT (encExpr Incomplete.succ)) n)) := by
  orw_ [instT_appE, instT_liftT_self hP trueITTy Obj.zeroTy,
    instT_appE,
    instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) trueITTy Obj.zeroTy (le_refl Obj.zeroTy),
    instT_liftT_self hn trueITTy Obj.zeroTy]

private theorem bvar_relTy0 {Γ : List VExpr} {Δ : VExpr} (hΔ : Tm envM Γ Δ) :
    Thm envM Γ (BDeriv natT (S (pair relTyCode Δ)) (bvarE zero) (bvarE zero) relTyCode) :=
  bcongr_ty lift1_relTyCode (bbvar (lookT_cons_zero relTyCodeTy hΔ))

private theorem bvar_relTy1 {Γ : List VExpr} {Δ D1 : VExpr} (hΔ : Tm envM Γ Δ) (h1 : Tm envM Γ D1) :
    Thm envM Γ (BDeriv natT (S (pair D1 (S (pair relTyCode Δ)))) (bvarE (lit 1)) (bvarE (lit 1)) relTyCode) := by
  have hw := bweak1_cons D1 (by otype) h1 (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) relTyCodeTy (bvar_relTy0 hΔ)
  have hl : Thm envM Γ (liftT (lit 1) (bvarE zero) zero =ₒ bvarE (lit 1)) := by
    orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
  exact bcongr_ty lift1_relTyCode (bcongr_lr hl hl hw)

theorem bvar_relTy2 {Γ : List VExpr} {Δ D1 D2 : VExpr}
    (hΔ : Tm envM Γ Δ) (h1 : Tm envM Γ D1) (h2 : Tm envM Γ D2) :
    Thm envM Γ (BDeriv natT (S (pair D2 (S (pair D1 (S (pair relTyCode Δ)))))) (bvarE (lit 2)) (bvarE (lit 2)) relTyCode) := by
  have hw := bweak1_cons D2 (by otype) h2 (bvarETy (litTy 1)) (bvarETy (litTy 1)) relTyCodeTy (bvar_relTy1 hΔ h1)
  have hl : Thm envM Γ (liftT (lit 1) (bvarE (lit 1)) zero =ₒ bvarE (lit 2)) := by
    orw_ [liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1]
  exact bcongr_ty lift1_relTyCode (bcongr_lr hl hl hw)

theorem bvar_relTy4 {Γ : List VExpr} {Δ D1 D2 D3 D4 : VExpr}
    (hΔ : Tm envM Γ Δ) (h1 : Tm envM Γ D1) (h2 : Tm envM Γ D2) (h3 : Tm envM Γ D3) (h4 : Tm envM Γ D4) :
    Thm envM Γ (BDeriv natT (S (pair D4 (S (pair D3 (S (pair D2 (S (pair D1 (S (pair relTyCode Δ))))))))))
      (bvarE (lit 4)) (bvarE (lit 4)) relTyCode) := by
  have hw := CtxExtRel_apply (litTy 2) (by otype) (by otype) (bvarETy (litTy 2)) (bvarETy (litTy 2)) relTyCodeTy
    (CtxExtRel_cons2 (by otype) h3 h4) (bvar_relTy2 hΔ h1 h2)
  have hl : Thm envM Γ (liftT (lit 2) (bvarE (lit 2)) zero =ₒ bvarE (lit 4)) := by
    orw_ [liftT_bvarE_ge (litTy 2) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 2 2]
  exact bcongr_ty lift2_relTyCode (bcongr_lr hl hl hw)

theorem bvar_relTy6 {Γ : List VExpr} {Δ D1 D2 D3 D4 D5 D6 : VExpr}
    (hΔ : Tm envM Γ Δ) (h1 : Tm envM Γ D1) (h2 : Tm envM Γ D2) (h3 : Tm envM Γ D3)
    (h4 : Tm envM Γ D4) (h5 : Tm envM Γ D5) (h6 : Tm envM Γ D6) :
    Thm envM Γ (BDeriv natT (S (pair D6 (S (pair D5 (S (pair D4 (S (pair D3 (S (pair D2 (S (pair D1 (S (pair relTyCode Δ))))))))))))))
      (bvarE (lit 6)) (bvarE (lit 6)) relTyCode) := by
  have hw := CtxExtRel_apply (litTy 2) (by otype) (by otype) (bvarETy (litTy 4)) (bvarETy (litTy 4)) relTyCodeTy
    (CtxExtRel_cons2 (by otype) h5 h6) (bvar_relTy4 hΔ h1 h2 h3 h4)
  have hl : Thm envM Γ (liftT (lit 2) (bvarE (lit 4)) zero =ₒ bvarE (lit 6)) := by
    orw_ [liftT_bvarE_ge (litTy 2) (litTy 4) Obj.zeroTy (zero_le (litTy 4)), add_lit 2 4]
  exact bcongr_ty lift2_relTyCode (bcongr_lr hl hl hw)

theorem bvar_relTy9 {Γ : List VExpr} {Δ D1 D2 D3 D4 D5 D6 D7 D8 D9 : VExpr}
    (hΔ : Tm envM Γ Δ) (h1 : Tm envM Γ D1) (h2 : Tm envM Γ D2) (h3 : Tm envM Γ D3)
    (h4 : Tm envM Γ D4) (h5 : Tm envM Γ D5) (h6 : Tm envM Γ D6) (h7 : Tm envM Γ D7) (h8 : Tm envM Γ D8) (h9 : Tm envM Γ D9) :
    Thm envM Γ (BDeriv natT
      (S (pair D9 (S (pair D8 (S (pair D7 (S (pair D6 (S (pair D5 (S (pair D4 (S (pair D3 (S (pair D2 (S (pair D1 (S (pair relTyCode Δ))))))))))))))))))))
      (bvarE (lit 9)) (bvarE (lit 9)) relTyCode) := by
  have hw := CtxExtRel_apply (litTy 3) (by otype) (by otype) (bvarETy (litTy 6)) (bvarETy (litTy 6)) relTyCodeTy
    (CtxExtRel_cons3 (by otype) h7 h8 h9) (bvar_relTy6 hΔ h1 h2 h3 h4 h5 h6)
  have hl : Thm envM Γ (liftT (lit 3) (bvarE (lit 6)) zero =ₒ bvarE (lit 9)) := by
    orw_ [liftT_bvarE_ge (litTy 3) (litTy 6) Obj.zeroTy (zero_le (litTy 6)), add_lit 3 6]
  exact bcongr_ty lift3_relTyCode (bcongr_lr hl hl hw)

private theorem BDeriv_kRec_u1_body3 {Γ : List VExpr} {Δ P : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P) (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode)) :
    Thm envM Γ (BDeriv natT (S (pair trueST Δ))
      (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 2) P zero) (bvarE zero)))
      (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 2) P zero) (bvarE zero))) predTyCode) := by
  have hP1 := bcongr_ty lift1_relTyCode (bweak1_cons trueST hΔ trueSTTy hP hP relTyCodeTy hdP)
  have hP2 := bcongr_ty lift1_relTyCode (bcongr_lr (lift2_eq_lift11 hP) (lift2_eq_lift11 hP)
    (bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) relTyCodeTy hP1))
  exact BDeriv_krPiPropLargeT_ty (by otype) natCodeTy rzNatCodeTy (by otype) lvl1CodeTy le1T_lvl1
    (BDeriv_natCode_ty (by otype)) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty (by otype)))
    (BDeriv_app_rel_n (by otype) (by otype) (bvarETy Obj.zeroTy) hP2 (bvar_nat0 (S (pair trueST Δ)) (by otype)))

private theorem BDeriv_kRec_u1_body2 {Γ : List VExpr} {Δ P : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P) (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode)) :
    Thm envM Γ (BDeriv natT (S (pair trueST Δ))
      (krPiPropSmallT
        (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 2) P zero) (bvarE zero))
            (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
        (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 3) P zero) (bvarE zero))))
      (krPiPropSmallT
        (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 2) P zero) (bvarE zero))
            (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
        (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 3) P zero) (bvarE zero)))) predTyCode) := by
  have hP1 := bcongr_ty lift1_relTyCode (bweak1_cons trueST hΔ trueSTTy hP hP relTyCodeTy hdP)
  have hdD := BDeriv_kS_u1_at (by otype) (by otype) hP1
  orw_ [lift2_eq_lift11 hP, lift3_eq_lift21 hP] at hdD
  have hdB := BDeriv_kRec_u1_body3 (by otype) (by otype) hP1
  orw_ [lift3_eq_lift21 hP] at hdB
  exact BDeriv_krPiPropSmallT_ty (by otype) (by otype) (by otype) hdD hdB

private theorem BDeriv_kRec_u1_body1 {Γ : List VExpr} {Δ : VExpr} (hΔ : Tm envM Γ Δ) :
    Thm envM Γ (BDeriv natT (S (pair relTyCode Δ))
      (krPiPropSmallT (appE (bvarE zero) (numT (encExpr Incomplete.zero)))
        (krPiPropSmallT kS_u1 (krPiPropLargeT natCode rzNatCode (appE (bvarE (lit 3)) (bvarE zero)))))
      (krPiPropSmallT (appE (bvarE zero) (numT (encExpr Incomplete.zero)))
        (krPiPropSmallT kS_u1 (krPiPropLargeT natCode rzNatCode (appE (bvarE (lit 3)) (bvarE zero))))) predTyCode) := by
  have hP0 := bvar_relTy0 hΔ
  have hdB := BDeriv_kRec_u1_body2 (by otype) (bvarETy Obj.zeroTy) hP0
  have hl2 : Thm envM Γ (liftT (lit 2) (bvarE zero) zero =ₒ bvarE (lit 2)) := by
    orw_ [liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
  have hl3 : Thm envM Γ (liftT (lit 3) (bvarE zero) zero =ₒ bvarE (lit 3)) := by
    orw_ [liftT_bvarE_ge (litTy 3) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 3)]
  orw_ [hl2, hl3] at hdB
  exact BDeriv_krPiPropSmallT_ty (by otype) (by otype) (by otype) (BDeriv_app_rel_zero (by otype) (bvarETy Obj.zeroTy) hP0) hdB

private theorem BDeriv_kRec_u1_ty {Γ : List VExpr} {Δ : VExpr} (hΔ : Tm envM Γ Δ) :
    Thm envM Γ (BDeriv natT Δ kRec_u1 kRec_u1 predTyCode) := by
  unfold kRec_u1
  exact BDeriv_krPiPropLargeT_ty hΔ relTyCodeTy rM_u1Ty (by otype) (imaxLTTy lvl1CodeTy lvlImax11CodeTy)
    (le1T_imax_of_le1 lvl1CodeTy lvlImax11CodeTy le1T_lvl1 le1T_lvlImax11)
    (BDeriv_relTyCode_ty hΔ) (BDeriv_rM_u1_ty hΔ) (BDeriv_kRec_u1_body1 hΔ)

theorem BDeriv_kIz_u1_body3 {Γ : List VExpr} {Δ P : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P) (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode)) :
    Thm envM Γ (BDeriv natT (S (pair trueST Δ))
      (appE (liftT (lit 1) P zero) (numT (encExpr Incomplete.zero)))
      (appE (liftT (lit 1) P zero) (numT (encExpr Incomplete.zero))) predTyCode) :=
  BDeriv_app_rel_zero (by otype) (by otype) (bcongr_ty lift1_relTyCode (bweak1_cons trueST hΔ trueSTTy hP hP relTyCodeTy hdP))

theorem BDeriv_kIz_u1_body2_at {Γ : List VExpr} {Δ P : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P) (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode)) :
    Thm envM Γ (BDeriv natT Δ
      (krPiPropSmallT
        (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 1) P zero) (bvarE zero))
            (appE (liftT (lit 2) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
        (appE (liftT (lit 1) P zero) (numT (encExpr Incomplete.zero))))
      (krPiPropSmallT
        (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 1) P zero) (bvarE zero))
            (appE (liftT (lit 2) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
        (appE (liftT (lit 1) P zero) (numT (encExpr Incomplete.zero)))) predTyCode) :=
  BDeriv_krPiPropSmallT_ty hΔ (by otype) (by otype) (BDeriv_kS_u1_at hΔ hP hdP) (BDeriv_kIz_u1_body3 hΔ hP hdP)

theorem BDeriv_kIz_u1_body2 {Γ : List VExpr} {Δ P : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P) (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode)) :
    Thm envM Γ (BDeriv natT (S (pair trueST Δ))
      (krPiPropSmallT
        (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 2) P zero) (bvarE zero))
            (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
        (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero))))
      (krPiPropSmallT
        (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 2) P zero) (bvarE zero))
            (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
        (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero)))) predTyCode) := by
  have hP1 := bcongr_ty lift1_relTyCode (bweak1_cons trueST hΔ trueSTTy hP hP relTyCodeTy hdP)
  have h := BDeriv_kIz_u1_body2_at (by otype) (by otype) hP1
  orw_ [lift2_eq_lift11 hP, lift3_eq_lift21 hP] at h; exact h

theorem BDeriv_kIz_u1_body1_at {Γ : List VExpr} {Δ P : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P) (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode)) :
    Thm envM Γ (BDeriv natT Δ
      (krPiPropSmallT (appE P (numT (encExpr Incomplete.zero)))
        (krPiPropSmallT
          (krPiPropLargeT natCode rzNatCode
            (krPiPropSmallT (appE (liftT (lit 2) P zero) (bvarE zero))
              (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
          (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero)))))
      (krPiPropSmallT (appE P (numT (encExpr Incomplete.zero)))
        (krPiPropSmallT
          (krPiPropLargeT natCode rzNatCode
            (krPiPropSmallT (appE (liftT (lit 2) P zero) (bvarE zero))
              (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
          (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero))))) predTyCode) :=
  BDeriv_krPiPropSmallT_ty hΔ (by otype) (by otype) (BDeriv_app_rel_zero hΔ hP hdP) (BDeriv_kIz_u1_body2 hΔ hP hdP)

theorem BDeriv_kIz_u1_body1 {Γ : List VExpr} {Δ : VExpr} (hΔ : Tm envM Γ Δ) :
    Thm envM Γ (BDeriv natT (S (pair relTyCode Δ))
      (krPiPropSmallT (appE (bvarE zero) (numT (encExpr Incomplete.zero)))
        (krPiPropSmallT kS_u1 (appE (bvarE (lit 2)) (numT (encExpr Incomplete.zero)))))
      (krPiPropSmallT (appE (bvarE zero) (numT (encExpr Incomplete.zero)))
        (krPiPropSmallT kS_u1 (appE (bvarE (lit 2)) (numT (encExpr Incomplete.zero))))) predTyCode) := by
  have h := BDeriv_kIz_u1_body1_at (by otype) (bvarETy Obj.zeroTy) (bvar_relTy0 hΔ)
  have hl2 : Thm envM Γ (liftT (lit 2) (bvarE zero) zero =ₒ bvarE (lit 2)) := by
    orw_ [liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
  have hl3 : Thm envM Γ (liftT (lit 3) (bvarE zero) zero =ₒ bvarE (lit 3)) := by
    orw_ [liftT_bvarE_ge (litTy 3) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 3)]
  orw_ [hl2, hl3] at h; exact h

theorem BDeriv_kIs_u1_body3_at {Γ : List VExpr} {Δ P : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P) (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode)) :
    Thm envM Γ (BDeriv natT Δ
      (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 1) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))
      (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 1) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) predTyCode) :=
  BDeriv_krPiPropLargeT_ty hΔ natCodeTy rzNatCodeTy (by otype) lvl1CodeTy le1T_lvl1
    (BDeriv_natCode_ty hΔ) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty hΔ))
    (BDeriv_app_rel_sb0 hΔ hP hdP)

theorem BDeriv_kIs_u1_body3 {Γ : List VExpr} {Δ P : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P) (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode)) :
    Thm envM Γ (BDeriv natT (S (pair trueST Δ))
      (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 2) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))
      (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 2) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) predTyCode) := by
  have hP1 := bcongr_ty lift1_relTyCode (bweak1_cons trueST hΔ trueSTTy hP hP relTyCodeTy hdP)
  have h := BDeriv_kIs_u1_body3_at (by otype) (by otype) hP1
  orw_ [lift2_eq_lift11 hP] at h; exact h

theorem BDeriv_kIs_u1_body2_at {Γ : List VExpr} {Δ P : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P) (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode)) :
    Thm envM Γ (BDeriv natT Δ
      (krPiPropSmallT
        (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 1) P zero) (bvarE zero))
            (appE (liftT (lit 2) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
        (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 2) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))
      (krPiPropSmallT
        (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 1) P zero) (bvarE zero))
            (appE (liftT (lit 2) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
        (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 2) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) predTyCode) :=
  BDeriv_krPiPropSmallT_ty hΔ (by otype) (by otype) (BDeriv_kS_u1_at hΔ hP hdP) (BDeriv_kIs_u1_body3 hΔ hP hdP)

theorem BDeriv_kIs_u1_body2 {Γ : List VExpr} {Δ P : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P) (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode)) :
    Thm envM Γ (BDeriv natT (S (pair trueST Δ))
      (krPiPropSmallT
        (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 2) P zero) (bvarE zero))
            (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
        (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))
      (krPiPropSmallT
        (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 2) P zero) (bvarE zero))
            (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
        (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) predTyCode) := by
  have hP1 := bcongr_ty lift1_relTyCode (bweak1_cons trueST hΔ trueSTTy hP hP relTyCodeTy hdP)
  have h := BDeriv_kIs_u1_body2_at (by otype) (by otype) hP1
  orw_ [lift2_eq_lift11 hP, lift3_eq_lift21 hP] at h; exact h

theorem BDeriv_kIs_u1_body1_at {Γ : List VExpr} {Δ P : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P) (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode)) :
    Thm envM Γ (BDeriv natT Δ
      (krPiPropSmallT (appE P (numT (encExpr Incomplete.zero)))
        (krPiPropSmallT
          (krPiPropLargeT natCode rzNatCode
            (krPiPropSmallT (appE (liftT (lit 2) P zero) (bvarE zero))
              (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
          (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))))
      (krPiPropSmallT (appE P (numT (encExpr Incomplete.zero)))
        (krPiPropSmallT
          (krPiPropLargeT natCode rzNatCode
            (krPiPropSmallT (appE (liftT (lit 2) P zero) (bvarE zero))
              (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
          (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) predTyCode) :=
  BDeriv_krPiPropSmallT_ty hΔ (by otype) (by otype) (BDeriv_app_rel_zero hΔ hP hdP) (BDeriv_kIs_u1_body2 hΔ hP hdP)

theorem BDeriv_kIs_u1_body1 {Γ : List VExpr} {Δ : VExpr} (hΔ : Tm envM Γ Δ) :
    Thm envM Γ (BDeriv natT (S (pair relTyCode Δ))
      (krPiPropSmallT (appE (bvarE zero) (numT (encExpr Incomplete.zero)))
        (krPiPropSmallT kS_u1 (krPiPropLargeT natCode rzNatCode (appE (bvarE (lit 3)) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))))
      (krPiPropSmallT (appE (bvarE zero) (numT (encExpr Incomplete.zero)))
        (krPiPropSmallT kS_u1 (krPiPropLargeT natCode rzNatCode (appE (bvarE (lit 3)) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) predTyCode) := by
  have h := BDeriv_kIs_u1_body1_at (by otype) (bvarETy Obj.zeroTy) (bvar_relTy0 hΔ)
  have hl2 : Thm envM Γ (liftT (lit 2) (bvarE zero) zero =ₒ bvarE (lit 2)) := by
    orw_ [liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
  have hl3 : Thm envM Γ (liftT (lit 3) (bvarE zero) zero =ₒ bvarE (lit 3)) := by
    orw_ [liftT_bvarE_ge (litTy 3) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 3)]
  orw_ [hl2, hl3] at h; exact h

private theorem liftT_kS_u1_lift {Γ : List VExpr} {m k : VExpr} (hm : Tm envM Γ m) (_hk : Tm envM Γ k)
    (_hle : Thm envM Γ (lit 2 ≤ₒ k)) :
    Thm envM Γ (liftT m kS_u1 (lit 1) =ₒ
      krPiPropLargeT natCode rzNatCode
        (krPiPropSmallT (appE (bvarE (add m (lit 2))) (bvarE zero))
          (appE (bvarE (add m (lit 3))) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))) := by
  -- Note `kS_u1` has `bvar 2` at depth +1 (outer `natCode`) and `bvar 3` at depth +2 (inner `trueST`):
  -- Lifting `kS_u1` at cutoff 1 lifts `bvar 2` at cutoff 2 (≥ 2) and `bvar 3` at cutoff 3 (≥ 3)!
  unfold kS_u1
  orw_ [liftT_krPiPropLargeT, S1_2,
    liftT_natCode hm (litTy 1), liftT_rzNatCode hm (litTy 1),
    liftT_krPiPropSmallT, S2_3,
    liftT_appE hm (bvarETy (litTy 2)) (bvarETy Obj.zeroTy) (litTy 2),
    liftT_bvarE_ge hm (litTy 2) (litTy 2) (le_refl (litTy 2)),
    liftT_bvarE_lt hm Obj.zeroTy (litTy 2) (lit_lt (by decide : 0 < 2)),
    liftT_appE,
    liftT_bvarE_ge hm (litTy 3) (litTy 3) (le_refl (litTy 3)),
    liftT_appE,
    liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hm (litTy 3) (zero_le (litTy 3)),
    liftT_bvarE_lt hm (litTy 1) (litTy 3) (lit_lt (by decide : 1 < 3))]

private theorem liftT_kRec_u1_body1_inst {Γ : List VExpr} :
    Thm envM Γ (liftT (lit 2) (krPiPropSmallT (appE (bvarE zero) (numT (encExpr Incomplete.zero)))
        (krPiPropSmallT kS_u1 (krPiPropLargeT natCode rzNatCode (appE (bvarE (lit 3)) (bvarE zero))))) zero =ₒ
      krPiPropSmallT (appE (bvarE (lit 2)) (numT (encExpr Incomplete.zero)))
        (krPiPropSmallT
          (krPiPropLargeT natCode rzNatCode
            (krPiPropSmallT (appE (liftT (lit 2) (bvarE (lit 2)) zero) (bvarE zero))
              (appE (liftT (lit 3) (bvarE (lit 2)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
          (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 3) (bvarE (lit 2)) zero) (bvarE zero))))) := by
  orw_ [liftT_krPiPropSmallT, S0_1,
    liftT_appE,
    liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2),
    liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 2) Obj.zeroTy (le_refl Obj.zeroTy),
    liftT_krPiPropSmallT, S1_2,
    liftT_kS_u1_lift (litTy 2) (litTy 2) (le_refl (litTy 2)),
    liftT_krPiPropLargeT, S2_3,
    liftT_natCode (litTy 2) (litTy 2), liftT_rzNatCode (litTy 2) (litTy 2),
    liftT_appE (litTy 2) (bvarETy (litTy 3)) (bvarETy Obj.zeroTy) (litTy 3),
    liftT_bvarE_ge (litTy 2) (litTy 3) (litTy 3) (le_refl (litTy 3)),
    liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 3) (lit_lt (by decide : 0 < 3)),
    liftT_bvarE_ge (litTy 2) (litTy 2) Obj.zeroTy (zero_le (litTy 2)),
    liftT_bvarE_ge (litTy 3) (litTy 2) Obj.zeroTy (zero_le (litTy 2)),
    add_lit 2 2, add_lit 2 3, add_lit 3 2]

private theorem liftT_kRec_u1_body2_inst {Γ : List VExpr} :
    Thm envM Γ (liftT (lit 2) (instT (krPiPropSmallT
        (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 2) (bvarE (lit 2)) zero) (bvarE zero))
            (appE (liftT (lit 3) (bvarE (lit 2)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
        (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 3) (bvarE (lit 2)) zero) (bvarE zero)))) trueIT zero) zero =ₒ
      krPiPropSmallT
        (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 1) (bvarE (lit 4)) zero) (bvarE zero))
            (appE (liftT (lit 2) (bvarE (lit 4)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
        (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 2) (bvarE (lit 4)) zero) (bvarE zero)))) := by
  orw_ [liftT_bvarE_ge (litTy 2) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 2 2,
    liftT_bvarE_ge (litTy 3) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 3 2,
    liftT_bvarE_ge (litTy 1) (litTy 4) Obj.zeroTy (zero_le (litTy 4)), add_lit 1 4,
    liftT_bvarE_ge (litTy 2) (litTy 4) Obj.zeroTy (zero_le (litTy 4)), add_lit 2 4,
    instT_krPiPropSmallT, S0_1,
    instT_krPiPropLargeT natCodeTy rzNatCodeTy (by otype) trueITTy Obj.zeroTy, S0_1,
    instT_natCode trueITTy Obj.zeroTy, instT_rzNatCode trueITTy Obj.zeroTy,
    instT_krPiPropSmallT, S1_2,
    instT_appE (bvarETy (litTy 4)) (bvarETy Obj.zeroTy) trueITTy (litTy 1),
    instT_bvarE_gt (litTy 4) trueITTy (litTy 1) (lit_lt (by decide : 1 < 4)), lit_sub 4 1,
    instT_bvarE_lt Obj.zeroTy trueITTy (litTy 1) (zero_lt_succ Obj.zeroTy),
    instT_appE,
    instT_bvarE_gt (litTy 5) trueITTy (litTy 2) (lit_lt (by decide : 2 < 5)), lit_sub 5 1,
    instT_appE,
    instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) trueITTy (litTy 2) (zero_le (litTy 2)),
    instT_bvarE_lt (litTy 1) trueITTy (litTy 2) (lit_lt (by decide : 1 < 2)),
    instT_krPiPropLargeT natCodeTy rzNatCodeTy (by otype) trueITTy (litTy 1), S1_2,
    instT_natCode trueITTy (litTy 1), instT_rzNatCode trueITTy (litTy 1),
    instT_appE (bvarETy (litTy 5)) (bvarETy Obj.zeroTy) trueITTy (litTy 2),
    instT_bvarE_gt (litTy 5) trueITTy (litTy 2) (lit_lt (by decide : 2 < 5)), lit_sub 5 1,
    instT_bvarE_lt Obj.zeroTy trueITTy (litTy 2) (lit_lt (by decide : 0 < 2)),
    liftT_krPiPropSmallT, S0_1,
    liftT_krPiPropLargeT, S0_1,
    liftT_natCode (litTy 2) Obj.zeroTy, liftT_rzNatCode (litTy 2) Obj.zeroTy,
    liftT_krPiPropSmallT, S1_2,
    liftT_appE (litTy 2) (bvarETy (litTy 3)) (bvarETy Obj.zeroTy) (litTy 1),
    liftT_bvarE_ge (litTy 2) (litTy 3) (litTy 1) (lit_le (by decide : 1 ≤ 3)), add_lit 2 3,
    liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy),
    liftT_appE,
    liftT_bvarE_ge (litTy 2) (litTy 4) (litTy 2) (lit_le (by decide : 2 ≤ 4)), add_lit 2 4,
    liftT_appE,
    liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 2) (litTy 2) (zero_le (litTy 2)),
    liftT_bvarE_lt (litTy 2) (litTy 1) (litTy 2) (lit_lt (by decide : 1 < 2)),
    liftT_krPiPropLargeT, S1_2,
    liftT_natCode (litTy 2) (litTy 1), liftT_rzNatCode (litTy 2) (litTy 1),
    liftT_appE (litTy 2) (bvarETy (litTy 4)) (bvarETy Obj.zeroTy) (litTy 2),
    liftT_bvarE_ge (litTy 2) (litTy 4) (litTy 2) (lit_le (by decide : 2 ≤ 4)), add_lit 2 4,
    liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 2) (lit_lt (by decide : 0 < 2))]

private theorem liftT_kRec_u1_body3_inst {Γ : List VExpr} :
    Thm envM Γ (liftT (lit 2) (instT (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 2) (bvarE (lit 4)) zero) (bvarE zero))) trueIT zero) zero =ₒ
      krPiPropLargeT natCode rzNatCode (appE (liftT (lit 1) (bvarE (lit 6)) zero) (bvarE zero))) := by
  orw_ [liftT_bvarE_ge (litTy 2) (litTy 4) Obj.zeroTy (zero_le (litTy 4)), add_lit 2 4,
    liftT_bvarE_ge (litTy 1) (litTy 6) Obj.zeroTy (zero_le (litTy 6)), add_lit 1 6,
    instT_krPiPropLargeT natCodeTy rzNatCodeTy (by otype) trueITTy Obj.zeroTy, S0_1,
    instT_natCode trueITTy Obj.zeroTy, instT_rzNatCode trueITTy Obj.zeroTy,
    instT_appE (bvarETy (litTy 6)) (bvarETy Obj.zeroTy) trueITTy (litTy 1),
    instT_bvarE_gt (litTy 6) trueITTy (litTy 1) (lit_lt (by decide : 1 < 6)), lit_sub 6 1,
    instT_bvarE_lt Obj.zeroTy trueITTy (litTy 1) (zero_lt_succ Obj.zeroTy),
    liftT_krPiPropLargeT, S0_1,
    liftT_natCode (litTy 2) Obj.zeroTy, liftT_rzNatCode (litTy 2) Obj.zeroTy,
    liftT_appE (litTy 2) (bvarETy (litTy 5)) (bvarETy Obj.zeroTy) (litTy 1),
    liftT_bvarE_ge (litTy 2) (litTy 5) (litTy 1) (lit_le (by decide : 1 ≤ 5)), add_lit 2 5,
    liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy)]

private theorem liftT_kRec_u1_body4_inst {Γ : List VExpr} :
    Thm envM Γ (liftT (lit 2) (appE (liftT (lit 1) (bvarE (lit 6)) zero) (bvarE zero)) zero =ₒ
      appE (bvarE (lit 9)) (bvarE (lit 2))) := by
  orw_ [liftT_bvarE_ge (litTy 1) (litTy 6) Obj.zeroTy (zero_le (litTy 6)), add_lit 1 6,
    liftT_appE (litTy 2) (bvarETy (litTy 7)) (bvarETy Obj.zeroTy) Obj.zeroTy,
    liftT_bvarE_ge (litTy 2) (litTy 7) Obj.zeroTy (zero_le (litTy 7)), add_lit 2 7,
    liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]

theorem liftT_kIz_u1_body1_inst {Γ : List VExpr} :
    Thm envM Γ (liftT (lit 2) (krPiPropSmallT (appE (bvarE zero) (numT (encExpr Incomplete.zero)))
        (krPiPropSmallT kS_u1 (appE (bvarE (lit 2)) (numT (encExpr Incomplete.zero))))) zero =ₒ
      krPiPropSmallT (appE (bvarE (lit 2)) (numT (encExpr Incomplete.zero)))
        (krPiPropSmallT
          (krPiPropLargeT natCode rzNatCode
            (krPiPropSmallT (appE (liftT (lit 2) (bvarE (lit 2)) zero) (bvarE zero))
              (appE (liftT (lit 3) (bvarE (lit 2)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
          (appE (liftT (lit 2) (bvarE (lit 2)) zero) (numT (encExpr Incomplete.zero))))) := by
  orw_ [liftT_krPiPropSmallT, S0_1,
    liftT_appE,
    liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2),
    liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 2) Obj.zeroTy (le_refl Obj.zeroTy),
    liftT_krPiPropSmallT, S1_2,
    liftT_kS_u1_lift (litTy 2) (litTy 2) (le_refl (litTy 2)),
    liftT_appE,
    liftT_bvarE_ge (litTy 2) (litTy 2) (litTy 2) (le_refl (litTy 2)),
    liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 2) (litTy 2) (zero_le (litTy 2)),
    liftT_bvarE_ge (litTy 2) (litTy 2) Obj.zeroTy (zero_le (litTy 2)),
    liftT_bvarE_ge (litTy 3) (litTy 2) Obj.zeroTy (zero_le (litTy 2)),
    add_lit 2 2, add_lit 2 3, add_lit 3 2]

theorem liftT_kIz_u1_body2_inst {Γ : List VExpr} :
    Thm envM Γ (liftT (lit 2) (instT (krPiPropSmallT
        (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 2) (bvarE (lit 2)) zero) (bvarE zero))
            (appE (liftT (lit 3) (bvarE (lit 2)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
        (appE (liftT (lit 2) (bvarE (lit 2)) zero) (numT (encExpr Incomplete.zero)))) trueIT zero) zero =ₒ
      krPiPropSmallT
        (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 1) (bvarE (lit 4)) zero) (bvarE zero))
            (appE (liftT (lit 2) (bvarE (lit 4)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
        (appE (liftT (lit 1) (bvarE (lit 4)) zero) (numT (encExpr Incomplete.zero)))) := by
  orw_ [liftT_bvarE_ge (litTy 2) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 2 2,
    liftT_bvarE_ge (litTy 3) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 3 2,
    liftT_bvarE_ge (litTy 1) (litTy 4) Obj.zeroTy (zero_le (litTy 4)), add_lit 1 4,
    liftT_bvarE_ge (litTy 2) (litTy 4) Obj.zeroTy (zero_le (litTy 4)), add_lit 2 4,
    instT_krPiPropSmallT, S0_1,
    instT_krPiPropLargeT natCodeTy rzNatCodeTy (by otype) trueITTy Obj.zeroTy, S0_1,
    instT_natCode trueITTy Obj.zeroTy, instT_rzNatCode trueITTy Obj.zeroTy,
    instT_krPiPropSmallT, S1_2,
    instT_appE (bvarETy (litTy 4)) (bvarETy Obj.zeroTy) trueITTy (litTy 1),
    instT_bvarE_gt (litTy 4) trueITTy (litTy 1) (lit_lt (by decide : 1 < 4)), lit_sub 4 1,
    instT_bvarE_lt Obj.zeroTy trueITTy (litTy 1) (zero_lt_succ Obj.zeroTy),
    instT_appE,
    instT_bvarE_gt (litTy 5) trueITTy (litTy 2) (lit_lt (by decide : 2 < 5)), lit_sub 5 1,
    instT_appE,
    instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) trueITTy (litTy 2) (zero_le (litTy 2)),
    instT_bvarE_lt (litTy 1) trueITTy (litTy 2) (lit_lt (by decide : 1 < 2)),
    instT_appE,
    instT_bvarE_gt (litTy 4) trueITTy (litTy 1) (lit_lt (by decide : 1 < 4)), lit_sub 4 1,
    instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) trueITTy (litTy 1) (zero_le (litTy 1)),
    liftT_krPiPropSmallT, S0_1,
    liftT_krPiPropLargeT, S0_1,
    liftT_natCode (litTy 2) Obj.zeroTy, liftT_rzNatCode (litTy 2) Obj.zeroTy,
    liftT_krPiPropSmallT, S1_2,
    liftT_appE (litTy 2) (bvarETy (litTy 3)) (bvarETy Obj.zeroTy) (litTy 1),
    liftT_bvarE_ge (litTy 2) (litTy 3) (litTy 1) (lit_le (by decide : 1 ≤ 3)), add_lit 2 3,
    liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy),
    liftT_appE,
    liftT_bvarE_ge (litTy 2) (litTy 4) (litTy 2) (lit_le (by decide : 2 ≤ 4)), add_lit 2 4,
    liftT_appE,
    liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 2) (litTy 2) (zero_le (litTy 2)),
    liftT_bvarE_lt (litTy 2) (litTy 1) (litTy 2) (lit_lt (by decide : 1 < 2)),
    liftT_appE,
    liftT_bvarE_ge (litTy 2) (litTy 3) (litTy 1) (lit_le (by decide : 1 ≤ 3)), add_lit 2 3,
    liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 2) (litTy 1) (zero_le (litTy 1))]

theorem liftT_kIs_u1_body1_inst {Γ : List VExpr} :
    Thm envM Γ (liftT (lit 2) (krPiPropSmallT (appE (bvarE zero) (numT (encExpr Incomplete.zero)))
        (krPiPropSmallT kS_u1 (krPiPropLargeT natCode rzNatCode (appE (bvarE (lit 3)) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) zero =ₒ
      krPiPropSmallT (appE (bvarE (lit 2)) (numT (encExpr Incomplete.zero)))
        (krPiPropSmallT
          (krPiPropLargeT natCode rzNatCode
            (krPiPropSmallT (appE (liftT (lit 2) (bvarE (lit 2)) zero) (bvarE zero))
              (appE (liftT (lit 3) (bvarE (lit 2)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
          (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 3) (bvarE (lit 2)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) := by
  orw_ [liftT_krPiPropSmallT, S0_1,
    liftT_appE,
    liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2),
    liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 2) Obj.zeroTy (le_refl Obj.zeroTy),
    liftT_krPiPropSmallT, S1_2,
    liftT_kS_u1_lift (litTy 2) (litTy 2) (le_refl (litTy 2)),
    liftT_krPiPropLargeT, S2_3,
    liftT_natCode (litTy 2) (litTy 2), liftT_rzNatCode (litTy 2) (litTy 2),
    liftT_appE,
    liftT_bvarE_ge (litTy 2) (litTy 3) (litTy 3) (le_refl (litTy 3)),
    liftT_appE,
    liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 2) (litTy 3) (zero_le (litTy 3)),
    liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 3) (lit_lt (by decide : 0 < 3)),
    liftT_bvarE_ge (litTy 2) (litTy 2) Obj.zeroTy (zero_le (litTy 2)),
    liftT_bvarE_ge (litTy 3) (litTy 2) Obj.zeroTy (zero_le (litTy 2)),
    add_lit 2 2, add_lit 2 3, add_lit 3 2]

theorem liftT_kIs_u1_body2_inst {Γ : List VExpr} :
    Thm envM Γ (liftT (lit 2) (instT (krPiPropSmallT
        (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 2) (bvarE (lit 2)) zero) (bvarE zero))
            (appE (liftT (lit 3) (bvarE (lit 2)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
        (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 3) (bvarE (lit 2)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) trueIT zero) zero =ₒ
      krPiPropSmallT
        (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 1) (bvarE (lit 4)) zero) (bvarE zero))
            (appE (liftT (lit 2) (bvarE (lit 4)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
        (krPiPropLargeT natCode rzNatCode (appE (liftT (lit 2) (bvarE (lit 4)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) := by
  orw_ [liftT_bvarE_ge (litTy 2) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 2 2,
    liftT_bvarE_ge (litTy 3) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 3 2,
    liftT_bvarE_ge (litTy 1) (litTy 4) Obj.zeroTy (zero_le (litTy 4)), add_lit 1 4,
    liftT_bvarE_ge (litTy 2) (litTy 4) Obj.zeroTy (zero_le (litTy 4)), add_lit 2 4,
    instT_krPiPropSmallT, S0_1,
    instT_krPiPropLargeT natCodeTy rzNatCodeTy (by otype) trueITTy Obj.zeroTy, S0_1,
    instT_natCode trueITTy Obj.zeroTy, instT_rzNatCode trueITTy Obj.zeroTy,
    instT_krPiPropSmallT, S1_2,
    instT_appE (bvarETy (litTy 4)) (bvarETy Obj.zeroTy) trueITTy (litTy 1),
    instT_bvarE_gt (litTy 4) trueITTy (litTy 1) (lit_lt (by decide : 1 < 4)), lit_sub 4 1,
    instT_bvarE_lt Obj.zeroTy trueITTy (litTy 1) (zero_lt_succ Obj.zeroTy),
    instT_appE,
    instT_bvarE_gt (litTy 5) trueITTy (litTy 2) (lit_lt (by decide : 2 < 5)), lit_sub 5 1,
    instT_appE,
    instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) trueITTy (litTy 2) (zero_le (litTy 2)),
    instT_bvarE_lt (litTy 1) trueITTy (litTy 2) (lit_lt (by decide : 1 < 2)),
    instT_krPiPropLargeT natCodeTy rzNatCodeTy (by otype) trueITTy (litTy 1), S1_2,
    instT_natCode trueITTy (litTy 1), instT_rzNatCode trueITTy (litTy 1),
    instT_appE,
    instT_bvarE_gt (litTy 5) trueITTy (litTy 2) (lit_lt (by decide : 2 < 5)), lit_sub 5 1,
    instT_appE,
    instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) trueITTy (litTy 2) (zero_le (litTy 2)),
    instT_bvarE_lt Obj.zeroTy trueITTy (litTy 2) (lit_lt (by decide : 0 < 2))]
  orw_ [liftT_krPiPropSmallT, S0_1,
    liftT_krPiPropLargeT, S0_1,
    liftT_natCode (litTy 2) Obj.zeroTy, liftT_rzNatCode (litTy 2) Obj.zeroTy,
    liftT_krPiPropSmallT, S1_2,
    liftT_appE (litTy 2) (bvarETy (litTy 3)) (bvarETy Obj.zeroTy) (litTy 1),
    liftT_bvarE_ge (litTy 2) (litTy 3) (litTy 1) (lit_le (by decide : 1 ≤ 3)), add_lit 2 3,
    liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy),
    liftT_appE,
    liftT_bvarE_ge (litTy 2) (litTy 4) (litTy 2) (lit_le (by decide : 2 ≤ 4)), add_lit 2 4,
    liftT_appE,
    liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 2) (litTy 2) (zero_le (litTy 2)),
    liftT_bvarE_lt (litTy 2) (litTy 1) (litTy 2) (lit_lt (by decide : 1 < 2)),
    liftT_krPiPropLargeT, S1_2,
    liftT_natCode (litTy 2) (litTy 1), liftT_rzNatCode (litTy 2) (litTy 1),
    liftT_appE,
    liftT_bvarE_ge (litTy 2) (litTy 4) (litTy 2) (lit_le (by decide : 2 ≤ 4)), add_lit 2 4,
    liftT_appE,
    liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 2) (litTy 2) (zero_le (litTy 2)),
    liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 2) (lit_lt (by decide : 0 < 2))]

theorem liftT_kIs_u1_body3_inst {Γ : List VExpr} :
    Thm envM Γ (liftT (lit 2) (instT (krPiPropLargeT natCode rzNatCode
        (appE (liftT (lit 2) (bvarE (lit 4)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) trueIT zero) zero =ₒ
      krPiPropLargeT natCode rzNatCode (appE (liftT (lit 1) (bvarE (lit 6)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) := by
  orw_ [liftT_bvarE_ge (litTy 2) (litTy 4) Obj.zeroTy (zero_le (litTy 4)), add_lit 2 4,
    liftT_bvarE_ge (litTy 1) (litTy 6) Obj.zeroTy (zero_le (litTy 6)), add_lit 1 6,
    instT_krPiPropLargeT natCodeTy rzNatCodeTy (by otype) trueITTy Obj.zeroTy, S0_1,
    instT_natCode trueITTy Obj.zeroTy, instT_rzNatCode trueITTy Obj.zeroTy,
    instT_appE,
    instT_bvarE_gt (litTy 6) trueITTy (litTy 1) (lit_lt (by decide : 1 < 6)), lit_sub 6 1,
    instT_appE,
    instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) trueITTy (litTy 1) (zero_le (litTy 1)),
    instT_bvarE_lt Obj.zeroTy trueITTy (litTy 1) (zero_lt_succ Obj.zeroTy),
    liftT_krPiPropLargeT, S0_1,
    liftT_natCode (litTy 2) Obj.zeroTy, liftT_rzNatCode (litTy 2) Obj.zeroTy,
    liftT_appE,
    liftT_bvarE_ge (litTy 2) (litTy 5) (litTy 1) (lit_le (by decide : 1 ≤ 5)), add_lit 2 5,
    liftT_appE,
    liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 2) (litTy 1) (zero_le (litTy 1)),
    liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy)]

theorem liftT_kIs_u1_body4_inst {Γ : List VExpr} :
    Thm envM Γ (liftT (lit 2) (appE (liftT (lit 1) (bvarE (lit 6)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) zero =ₒ
      appE (bvarE (lit 9)) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 2)))) := by
  orw_ [liftT_bvarE_ge (litTy 1) (litTy 6) Obj.zeroTy (zero_le (litTy 6)), add_lit 1 6,
    liftT_appE,
    liftT_bvarE_ge (litTy 2) (litTy 7) Obj.zeroTy (zero_le (litTy 7)), add_lit 2 7,
    liftT_appE,
    liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 2) Obj.zeroTy (le_refl Obj.zeroTy),
    liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]

theorem bvar_nat3_from1 {Γ : List VExpr} {Δ1 Δ2 : VExpr}
    (hΔ2 : Tm envM Γ Δ2)
    (hb : Thm envM Γ (BDeriv natT Δ1 (bvarE (lit 1)) (bvarE (lit 1)) natCode))
    (hctx : Thm envM Γ (CtxExtRel (lit 2) Δ1 Δ2))
    (hΔ1 : Tm envM Γ Δ1 := by otype) :
    Thm envM Γ (BDeriv natT Δ2 (bvarE (lit 3)) (bvarE (lit 3)) natCode) := by
  have hw := CtxExtRel_apply (litTy 2) hΔ1 hΔ2 (bvarETy (litTy 1)) (bvarETy (litTy 1)) natCodeTy hctx hb
  have hl : Thm envM Γ (liftT (lit 2) (bvarE (lit 1)) zero =ₒ bvarE (lit 3)) := by
    orw_ [liftT_bvarE_ge (litTy 2) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 2 1]
  exact bcongr_ty lift2_natCode (bcongr_lr hl hl hw)

theorem bvar_nat4_from1 {Γ : List VExpr} {Δ1 Δ2 : VExpr}
    (hΔ2 : Tm envM Γ Δ2)
    (hb : Thm envM Γ (BDeriv natT Δ1 (bvarE (lit 1)) (bvarE (lit 1)) natCode))
    (hctx : Thm envM Γ (CtxExtRel (lit 3) Δ1 Δ2))
    (hΔ1 : Tm envM Γ Δ1 := by otype) :
    Thm envM Γ (BDeriv natT Δ2 (bvarE (lit 4)) (bvarE (lit 4)) natCode) := by
  have hw := CtxExtRel_apply (litTy 3) hΔ1 hΔ2 (bvarETy (litTy 1)) (bvarETy (litTy 1)) natCodeTy hctx hb
  have hl : Thm envM Γ (liftT (lit 3) (bvarE (lit 1)) zero =ₒ bvarE (lit 4)) := by
    orw_ [liftT_bvarE_ge (litTy 3) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 3 1]
  exact bcongr_ty lift3_natCode (bcongr_lr hl hl hw)

theorem bvar_nat5_from1 {Γ : List VExpr} {Δ1 Δ2 Δ3 : VExpr}
    (hΔ3 : Tm envM Γ Δ3)
    (hb : Thm envM Γ (BDeriv natT Δ1 (bvarE (lit 1)) (bvarE (lit 1)) natCode))
    (hctx1 : Thm envM Γ (CtxExtRel (lit 2) Δ1 Δ2)) (hctx2 : Thm envM Γ (CtxExtRel (lit 2) Δ2 Δ3))
    (hΔ1 : Tm envM Γ Δ1 := by otype) (hΔ2 : Tm envM Γ Δ2 := by otype) :
    Thm envM Γ (BDeriv natT Δ3 (bvarE (lit 5)) (bvarE (lit 5)) natCode) := by
  have h3 := bvar_nat3_from1 hΔ2 hb hctx1 hΔ1
  have hw := CtxExtRel_apply (litTy 2) hΔ2 hΔ3 (bvarETy (litTy 3)) (bvarETy (litTy 3)) natCodeTy hctx2 h3
  have hl : Thm envM Γ (liftT (lit 2) (bvarE (lit 3)) zero =ₒ bvarE (lit 5)) := by
    orw_ [liftT_bvarE_ge (litTy 2) (litTy 3) Obj.zeroTy (zero_le (litTy 3)), add_lit 2 3]
  exact bcongr_ty lift2_natCode (bcongr_lr hl hl hw)

theorem bvar_nat6_from1 {Γ : List VExpr} {Δ1 Δ2 Δ3 : VExpr}
    (hΔ3 : Tm envM Γ Δ3)
    (hb : Thm envM Γ (BDeriv natT Δ1 (bvarE (lit 1)) (bvarE (lit 1)) natCode))
    (hctx1 : Thm envM Γ (CtxExtRel (lit 2) Δ1 Δ2)) (hctx2 : Thm envM Γ (CtxExtRel (lit 3) Δ2 Δ3))
    (hΔ1 : Tm envM Γ Δ1 := by otype) (hΔ2 : Tm envM Γ Δ2 := by otype) :
    Thm envM Γ (BDeriv natT Δ3 (bvarE (lit 6)) (bvarE (lit 6)) natCode) := by
  have h3 := bvar_nat3_from1 hΔ2 hb hctx1 hΔ1
  have hw := CtxExtRel_apply (litTy 3) hΔ2 hΔ3 (bvarETy (litTy 3)) (bvarETy (litTy 3)) natCodeTy hctx2 h3
  have hl : Thm envM Γ (liftT (lit 3) (bvarE (lit 3)) zero =ₒ bvarE (lit 6)) := by
    orw_ [liftT_bvarE_ge (litTy 3) (litTy 3) Obj.zeroTy (zero_le (litTy 3)), add_lit 3 3]
  exact bcongr_ty lift3_natCode (bcongr_lr hl hl hw)

theorem bvar_nat8_from1 {Γ : List VExpr} {Δ1 Δ2 Δ3 Δ4 : VExpr}
    (hΔ4 : Tm envM Γ Δ4)
    (hb : Thm envM Γ (BDeriv natT Δ1 (bvarE (lit 1)) (bvarE (lit 1)) natCode))
    (hctx1 : Thm envM Γ (CtxExtRel (lit 2) Δ1 Δ2)) (hctx2 : Thm envM Γ (CtxExtRel (lit 2) Δ2 Δ3))
    (hctx3 : Thm envM Γ (CtxExtRel (lit 3) Δ3 Δ4))
    (hΔ1 : Tm envM Γ Δ1 := by otype) (hΔ2 : Tm envM Γ Δ2 := by otype) (hΔ3 : Tm envM Γ Δ3 := by otype) :
    Thm envM Γ (BDeriv natT Δ4 (bvarE (lit 8)) (bvarE (lit 8)) natCode) := by
  have h5 := bvar_nat5_from1 hΔ3 hb hctx1 hctx2 hΔ1 hΔ2
  have hw := CtxExtRel_apply (litTy 3) hΔ3 hΔ4 (bvarETy (litTy 5)) (bvarETy (litTy 5)) natCodeTy hctx3 h5
  have hl : Thm envM Γ (liftT (lit 3) (bvarE (lit 5)) zero =ₒ bvarE (lit 8)) := by
    orw_ [liftT_bvarE_ge (litTy 3) (litTy 5) Obj.zeroTy (zero_le (litTy 5)), add_lit 3 5]
  exact bcongr_ty lift3_natCode (bcongr_lr hl hl hw)

theorem bvar_hyp_u1_base_d7 {Γ : List VExpr} {Δ1 D1 D2 : VExpr}
    (hΔ1 : Tm envM Γ Δ1) (h1 : Tm envM Γ D1 := by otype) (h2 : Tm envM Γ D2 := by otype) :
    Thm envM Γ (BInhabT
      (S (pair D2 (S (pair D1 (S (pair (EvT (liftT (lit 1) (appE (bvarE (lit 2)) (numT (encExpr Incomplete.zero))) zero) (bvarE zero)) Δ1))))))
      (EvT (appE (bvarE (lit 6)) (numT (encExpr Incomplete.zero))) (bvarE (lit 3)))) := by
  have h0 := bvar_hyp0_ hΔ1 (by otype : Tm envM Γ (EvT (liftT (lit 1) (appE (bvarE (lit 2)) (numT (encExpr Incomplete.zero))) zero) (bvarE zero)))
  have hw := binhab_weak_ext (CtxExtRel_cons2 (by otype) h1 h2) h0
  have heq : Thm envM Γ (liftT (lit 2) (liftT (lit 1) (EvT (liftT (lit 1) (appE (bvarE (lit 2)) (numT (encExpr Incomplete.zero))) zero) (bvarE zero)) zero) zero =ₒ
      EvT (appE (bvarE (lit 6)) (numT (encExpr Incomplete.zero))) (bvarE (lit 3))) := by
    orw_ [liftT_add_zero, add_lit 2 1,
      liftT_EvT,
      liftT_add_zero, add_lit 3 1,
      liftT_appE,
      liftT_bvarE_ge (litTy 4) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 4 2,
      liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 4) Obj.zeroTy (le_refl Obj.zeroTy),
      liftT_bvarE_ge (litTy 3) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 3)]
  orw_ [heq] at hw; exact hw

theorem bvar_hyp_u1_base {Γ : List VExpr} {Δ1 D1 D2 D3 D4 D5 : VExpr}
    (hΔ1 : Tm envM Γ Δ1) (h1 : Tm envM Γ D1 := by otype) (h2 : Tm envM Γ D2 := by otype)
    (h3 : Tm envM Γ D3 := by otype) (h4 : Tm envM Γ D4 := by otype) (h5 : Tm envM Γ D5 := by otype) :
    Thm envM Γ (BInhabT
      (S (pair D5 (S (pair D4 (S (pair D3 (S (pair D2 (S (pair D1 (S (pair (EvT (liftT (lit 1) (appE (bvarE (lit 2)) (numT (encExpr Incomplete.zero))) zero) (bvarE zero)) Δ1))))))))))))
      (EvT (appE (bvarE (lit 9)) (numT (encExpr Incomplete.zero))) (bvarE (lit 6)))) := by
  have h7 := bvar_hyp_u1_base_d7 hΔ1 h1 h2
  have hw := binhab_weak_ext (CtxExtRel_cons3 (by otype) h3 h4 h5) h7
  have heq : Thm envM Γ (liftT (lit 3) (EvT (appE (bvarE (lit 6)) (numT (encExpr Incomplete.zero))) (bvarE (lit 3))) zero =ₒ
      EvT (appE (bvarE (lit 9)) (numT (encExpr Incomplete.zero))) (bvarE (lit 6))) := by
    orw_ [liftT_EvT,
      liftT_appE,
      liftT_bvarE_ge (litTy 3) (litTy 6) Obj.zeroTy (zero_le (litTy 6)), add_lit 3 6,
      liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 3) Obj.zeroTy (le_refl Obj.zeroTy),
      liftT_bvarE_ge (litTy 3) (litTy 3) Obj.zeroTy (zero_le (litTy 3)), add_lit 3 3]
  orw_ [heq] at hw; exact hw

theorem bvar_hyp_u1_step {Γ : List VExpr} {Δ2 D3 D4 D5 : VExpr}
    (hΔ2 : Tm envM Γ Δ2) (h3 : Tm envM Γ D3 := by otype) (h4 : Tm envM Γ D4 := by otype) (h5 : Tm envM Γ D5 := by otype) :
    Thm envM Γ (BInhabT
      (S (pair D5 (S (pair D4 (S (pair D3 (S (pair (EvT (liftT (lit 1)
        (krPiPropLargeT natCode rzNatCode
          (krPiPropSmallT (appE (liftT (lit 1) (bvarE (lit 4)) zero) (bvarE zero))
            (appE (liftT (lit 2) (bvarE (lit 4)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))) zero) (bvarE zero)) Δ2))))))))
      (EvT (krPiPropLargeT natCode rzNatCode
        (krPiPropSmallT (appE (liftT (lit 1) (bvarE (lit 9)) zero) (bvarE zero))
          (appE (liftT (lit 2) (bvarE (lit 9)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))) (bvarE (lit 4)))) := by
  let A := EvT (liftT (lit 1)
    (krPiPropLargeT natCode rzNatCode
      (krPiPropSmallT (appE (liftT (lit 1) (bvarE (lit 4)) zero) (bvarE zero))
        (appE (liftT (lit 2) (bvarE (lit 4)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))) zero) (bvarE zero)
  have h0 := bvar_hyp0_ hΔ2 (by otype : Tm envM Γ A)
  have hw := binhab_weak_ext (CtxExtRel_cons3 (by otype) h3 h4 h5) h0
  have heq : Thm envM Γ (liftT (lit 3) (liftT (lit 1) A zero) zero =ₒ
      EvT (krPiPropLargeT natCode rzNatCode
        (krPiPropSmallT (appE (liftT (lit 1) (bvarE (lit 9)) zero) (bvarE zero))
          (appE (liftT (lit 2) (bvarE (lit 9)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))) (bvarE (lit 4))) := by
    dsimp only [A]
    orw_ [liftT_add_zero, add_lit 3 1,
      liftT_EvT,
      liftT_add_zero, add_lit 4 1,
      liftT_krPiPropLargeT, S0_1,
      liftT_natCode (litTy 5) Obj.zeroTy, liftT_rzNatCode (litTy 5) Obj.zeroTy,
      liftT_krPiPropSmallT, S1_2,
      liftT_appE,
      liftT_bvarE_ge (litTy 1) (litTy 4) Obj.zeroTy (zero_le (litTy 4)), add_lit 1 4,
      liftT_bvarE_ge (litTy 5) (litTy 5) (litTy 1) (lit_le (by decide : 1 ≤ 5)), add_lit 5 5,
      liftT_bvarE_lt (litTy 5) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy),
      liftT_appE,
      liftT_bvarE_ge (litTy 2) (litTy 4) Obj.zeroTy (zero_le (litTy 4)), add_lit 2 4,
      liftT_bvarE_ge (litTy 5) (litTy 6) (litTy 2) (lit_le (by decide : 2 ≤ 6)), add_lit 5 6,
      liftT_appE,
      liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 5) (litTy 2) (zero_le (litTy 2)),
      liftT_bvarE_lt (litTy 5) (litTy 1) (litTy 2) (lit_lt (by decide : 1 < 2)),
      liftT_bvarE_ge (litTy 4) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 4),
      liftT_bvarE_ge (litTy 1) (litTy 9) Obj.zeroTy (zero_le (litTy 9)), add_lit 1 9,
      liftT_bvarE_ge (litTy 2) (litTy 9) Obj.zeroTy (zero_le (litTy 9)), add_lit 2 9]
  orw_ [heq] at hw; exact hw

theorem bvar_hyp_u1_arg {Γ : List VExpr} {Δ3 : VExpr} (hΔ3 : Tm envM Γ Δ3) :
    Thm envM Γ (BInhabT (S (pair (EvT (appE (liftT (lit 2) rzNatCode zero) (bvarE (lit 1))) (bvarE zero)) Δ3))
      (EvT (appE rzNatCode (bvarE (lit 2))) (bvarE (lit 1)))) := by
  let A := EvT (appE (liftT (lit 2) rzNatCode zero) (bvarE (lit 1))) (bvarE zero)
  have h0 := bvar_hyp0_ hΔ3 (by otype : Tm envM Γ A)
  have heq : Thm envM Γ (liftT (lit 1) A zero =ₒ EvT (appE rzNatCode (bvarE (lit 2))) (bvarE (lit 1))) := by
    dsimp only [A]
    orw_ [liftT_EvT,
      liftT_appE,
      liftT_rzNatCode (litTy 2) Obj.zeroTy, liftT_rzNatCode (litTy 1) Obj.zeroTy,
      liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1,
      liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
  orw_ [heq] at h0; exact h0

theorem liftListT_rho4_eq {Γ : List VExpr} {ρ : VExpr} (hρ : Tm envM Γ ρ) :
    Thm envM Γ (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero (S (pair (bvarE (lit 1)) (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 2) zero (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ))))))))))) =ₒ
      S (pair (bvarE (lit 1)) (S (pair (bvarE (lit 4)) (S (pair (bvarE (lit 6)) (S (pair (bvarE (lit 8)) (liftListT (lit 10) zero ρ))))))))) := by
  orw_ [liftListT_cons,
    liftListT_liftListT_absorb, add_lit 3 2,
    liftListT_cons,
    liftListT_liftListT_absorb, add_lit 5 2,
    liftListT_cons,
    liftListT_liftListT_absorb (litTy 7) (litTy 3) hρ, add_lit 7 3,
    liftT_bvarE_ge (litTy 3) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 3 1,
    liftT_bvarE_ge (litTy 5) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 5 1,
    liftT_bvarE_ge (litTy 7) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 7 1]

private theorem BInhabT_EvalT_const_recCode {Γ : List VExpr} {Δ ls : VExpr}
    (hΔ : Tm envM Γ Δ) (hls : Tm envM Γ ls) :
    Thm envM Γ (BInhabT Δ (EvalTT (recCodeTT (litT ls)) (recCodeTT (litT ls)))) := by
  have hev := BInhabT_EvalT_const hΔ (numTTy (encName ``Nat.rec)) hls
  have heq := BInhabT_litT_recCode hΔ hls
  have hd_rc := BDeriv_recCodeTT_defeq hΔ (by otype) (by otype) (BDeriv_litT_ty hΔ hls)
  have hd_lit := BDeriv_litT_ty hΔ (constETy (numTTy (encName ``Nat.rec)) hls)
  have hsym := BInhabT_EqNT_symm hΔ (by otype) (by otype) hd_rc hd_lit heq
  exact BInhabT_EvalT_congr hΔ (by otype) (by otype) (by otype) (by otype) hd_lit hd_rc hd_lit hd_rc hsym hsym hev

private theorem BDeriv_rzNat_succ_app_ty {Γ : List VExpr} {Δ : VExpr} (hΔ : Tm envM Γ Δ) :
    Thm envM Γ (BDeriv natT Δ
      (appE (rzPiLargeT natCode rzNatCode natCode rzNatCode) (numT (encExpr Incomplete.succ)))
      (appE (rzPiLargeT natCode rzNatCode natCode rzNatCode) (numT (encExpr Incomplete.succ))) predTyCode) := by
  have hrz := BDeriv_rzPiLargeT_ty hΔ natCodeTy rzNatCodeTy natCodeTy rzNatCodeTy lvl1CodeTy lvl1CodeTy le1T_lvl1 le1T_lvl1
    (BDeriv_natCode_ty hΔ) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty hΔ))
    (BDeriv_natCode_ty (by otype)) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty (by otype)))
  have hs := BDeriv_succ_ty hΔ
  exact bcongr_ty (instT_predTyCode (numTTy (encExpr Incomplete.succ)) Obj.zeroTy) (bapp hrz hs)

/-- Realizability of `Nat.rec.{u}` when `levT u = 1` (Case 1). -/
private theorem ev_rec_u1 {Γ : List VExpr} {Δ ls : VExpr}
    (hΔ : Tm envM Γ Δ) (hls : Tm envM Γ ls)
    (hdls : Thm envM Γ (BDeriv natT Δ ls ls natCode))
    (hval0 : Thm envM Γ (BInhabT Δ (EvalTT (recCodeTT ls) (recCodeTT ls)))) :
    Thm envM Γ (BInhabT Δ (EvT kRec_u1 (recCodeTT ls))) := by
  unfold kRec_u1
  -- Step 1: intro `P : relTyCode`, `cP : natCode`, `hP`
  refine BInhabT_Ev_krPiPropLargeT_intro hΔ relTyCodeTy rM_u1Ty (by otype) (imaxLTTy lvl1CodeTy lvlImax11CodeTy) (by otype)
    (le1T_imax_of_le1 lvl1CodeTy lvlImax11CodeTy le1T_lvl1 le1T_lvlImax11)
    (BDeriv_relTyCode_ty hΔ) (BDeriv_rM_u1_ty hΔ) (BDeriv_kRec_u1_body1 hΔ) (BDeriv_recCodeTT_defeq hΔ hls hls hdls) hval0 ?_
  -- Context `Δ1 = [hP(0), cP(1), P(2)] ++ Δ`
  let A1 := EvT (appE (liftT (lit 2) rM_u1 zero) (bvarE (lit 1))) (bvarE zero)
  let Δ1 := S (pair A1 (S (pair natCode (S (pair relTyCode Δ)))))
  have hA1T : Tm envM Γ A1 := by otype
  have hΔ1 : Tm envM Γ Δ1 := STy (pairTy hA1T (STy (pairTy natCodeTy (STy (pairTy relTyCodeTy hΔ)))))
  have hctx1 := CtxExtRel_cons3 hΔ relTyCodeTy natCodeTy hA1T
  have hls1 := bcongr_ty lift3_natCode (bweak_ext hctx1 hdls)
  have hcP1 : Thm envM Γ (BDeriv natT Δ1 (bvarE (lit 1)) (bvarE (lit 1)) natCode) :=
    bvar_nat1 (S (pair relTyCode Δ)) A1 (STy (pairTy relTyCodeTy hΔ)) hA1T
  have hP1 : Thm envM Γ (BDeriv natT Δ1 (bvarE (lit 2)) (bvarE (lit 2)) relTyCode) :=
    bvar_relTy2 hΔ natCodeTy hA1T
  have hval1 := BInhabT_EvalT_rec1 hΔ1 (liftTTy (litTy 3) hls Obj.zeroTy) (bvarETy (litTy 1)) hls1 hcP1
  orw_ [liftT_recCodeTT (litTy 3) hls Obj.zeroTy, liftT_kRec_u1_body1_inst]
  -- Step 2: intro `cz : natCode`, `hz : EvT (appE P 0) cz`
  refine BInhabT_Ev_krPiPropSmallT_intro hΔ1 (by otype) (by otype) (by otype)
    (BDeriv_app_rel_zero hΔ1 (bvarETy (litTy 2)) hP1) (BDeriv_kRec_u1_body2 hΔ1 (bvarETy (litTy 2)) hP1)
    (bappTT (BDeriv_recCodeTT_defeq hΔ1 (liftTTy (litTy 3) hls Obj.zeroTy) (liftTTy (litTy 3) hls Obj.zeroTy) hls1) hcP1)
    hval1 ?_
  -- Context `Δ2 = [hz(0), cz(1)] ++ Δ1` (total +5 above `Δ`: `cP=3, P=4`)
  let A2 := EvT (liftT (lit 1) (appE (bvarE (lit 2)) (numT (encExpr Incomplete.zero))) zero) (bvarE zero)
  let Δ2 := S (pair A2 (S (pair natCode Δ1)))
  have hA2T : Tm envM Γ A2 := by otype
  have hΔ2 : Tm envM Γ Δ2 := STy (pairTy hA2T (STy (pairTy natCodeTy hΔ1)))
  have hctx2 := CtxExtRel_cons2 hΔ1 natCodeTy hA2T
  have hls2 := bcongr_ty lift2_natCode (bcongr_lr (lift5_eq_lift23 hls) (lift5_eq_lift23 hls) (bweak_ext hctx2 hls1))
  have hcP2 : Thm envM Γ (BDeriv natT Δ2 (bvarE (lit 3)) (bvarE (lit 3)) natCode) := by
    have hw := bweak_ext hctx2 hcP1
    have hl : Thm envM Γ (liftT (lit 2) (bvarE (lit 1)) zero =ₒ bvarE (lit 3)) := by
      orw_ [liftT_bvarE_ge (litTy 2) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 2 1]
    exact bcongr_ty lift2_natCode (bcongr_lr hl hl hw)
  have hP2 : Thm envM Γ (BDeriv natT Δ2 (bvarE (lit 4)) (bvarE (lit 4)) relTyCode) := by
    have hw := bweak_ext hctx2 hP1
    have hl : Thm envM Γ (liftT (lit 2) (bvarE (lit 2)) zero =ₒ bvarE (lit 4)) := by
      orw_ [liftT_bvarE_ge (litTy 2) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 2 2]
    exact bcongr_ty lift2_relTyCode (bcongr_lr hl hl hw)
  have hcz2 : Thm envM Γ (BDeriv natT Δ2 (bvarE (lit 1)) (bvarE (lit 1)) natCode) :=
    bvar_nat1 Δ1 A2 hΔ1 hA2T
  have hval2 := BInhabT_EvalT_rec2 hΔ2 (liftTTy (litTy 5) hls Obj.zeroTy) (bvarETy (litTy 3)) (bvarETy (litTy 1)) hls2 hcP2 hcz2
  orw_ [liftT_appTT, liftT_recCodeTT,
    lift5_eq_lift23 hls, liftT_bvarE_ge (litTy 2) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 2 1, liftT_kRec_u1_body2_inst]
  -- Step 3: intro `cs : natCode`, `hs : EvT (kS P) cs`
  refine BInhabT_Ev_krPiPropSmallT_intro hΔ2 (by otype) (by otype) (by otype)
    (BDeriv_kS_u1_at hΔ2 (bvarETy (litTy 4)) hP2) (BDeriv_kRec_u1_body3 hΔ2 (bvarETy (litTy 4)) hP2)
    (bappTT (bappTT (BDeriv_recCodeTT_defeq hΔ2 (liftTTy (litTy 5) hls Obj.zeroTy) (liftTTy (litTy 5) hls Obj.zeroTy) hls2) hcP2) hcz2)
    hval2 ?_
  -- Context `Δ3 = [hs(0), cs(1)] ++ Δ2` (total +7 above `Δ`: `hz=2, cz=3, cP=5, P=6`)
  let A3 := EvT (liftT (lit 1) (krPiPropLargeT natCode rzNatCode
    (krPiPropSmallT (appE (liftT (lit 1) (bvarE (lit 4)) zero) (bvarE zero))
      (appE (liftT (lit 2) (bvarE (lit 4)) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))) zero) (bvarE zero)
  let Δ3 := S (pair A3 (S (pair natCode Δ2)))
  have hA3T : Tm envM Γ A3 := by otype
  have hΔ3 : Tm envM Γ Δ3 := STy (pairTy hA3T (STy (pairTy natCodeTy hΔ2)))
  have hctx3 := CtxExtRel_cons2 hΔ2 natCodeTy hA3T
  have hls3 := bcongr_ty lift2_natCode (bcongr_lr (lift7_eq_lift25 hls) (lift7_eq_lift25 hls) (bweak_ext hctx3 hls2))
  have hcP3 : Thm envM Γ (BDeriv natT Δ3 (bvarE (lit 5)) (bvarE (lit 5)) natCode) := by
    have hw := bweak_ext hctx3 hcP2
    have hl : Thm envM Γ (liftT (lit 2) (bvarE (lit 3)) zero =ₒ bvarE (lit 5)) := by
      orw_ [liftT_bvarE_ge (litTy 2) (litTy 3) Obj.zeroTy (zero_le (litTy 3)), add_lit 2 3]
    exact bcongr_ty lift2_natCode (bcongr_lr hl hl hw)
  have hcz3 : Thm envM Γ (BDeriv natT Δ3 (bvarE (lit 3)) (bvarE (lit 3)) natCode) := by
    have hw := bweak_ext hctx3 hcz2
    have hl : Thm envM Γ (liftT (lit 2) (bvarE (lit 1)) zero =ₒ bvarE (lit 3)) := by
      orw_ [liftT_bvarE_ge (litTy 2) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 2 1]
    exact bcongr_ty lift2_natCode (bcongr_lr hl hl hw)
  have hP3 : Thm envM Γ (BDeriv natT Δ3 (bvarE (lit 6)) (bvarE (lit 6)) relTyCode) := by
    have hw := bweak_ext hctx3 hP2
    have hl : Thm envM Γ (liftT (lit 2) (bvarE (lit 4)) zero =ₒ bvarE (lit 6)) := by
      orw_ [liftT_bvarE_ge (litTy 2) (litTy 4) Obj.zeroTy (zero_le (litTy 4)), add_lit 2 4]
    exact bcongr_ty lift2_relTyCode (bcongr_lr hl hl hw)
  have hcs3 : Thm envM Γ (BDeriv natT Δ3 (bvarE (lit 1)) (bvarE (lit 1)) natCode) :=
    bvar_nat1 Δ2 A3 hΔ2 hA3T
  have hval3 := BInhabT_EvalT_rec3 hΔ3 (liftTTy (litTy 7) hls Obj.zeroTy) (bvarETy (litTy 5)) (bvarETy (litTy 3)) (bvarETy (litTy 1)) hls3 hcP3 hcz3 hcs3
  orw_ [liftT_appTT, liftT_appTT,
    liftT_recCodeTT, lift7_eq_lift25 hls,
    liftT_bvarE_ge (litTy 2) (litTy 3) Obj.zeroTy (zero_le (litTy 3)), add_lit 2 3,
    liftT_bvarE_ge (litTy 2) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 2 1, liftT_kRec_u1_body3_inst]
  -- Step 4: intro `n : natCode`, `cn : natCode`, `hn : EvT (appE rzNatCode n) cn` and call `BInhabT_rec_u1_body`!
  refine BInhabT_Ev_krPiPropLargeT_intro hΔ3 natCodeTy rzNatCodeTy (by otype) lvl1CodeTy (by otype)
    le1T_lvl1 (BDeriv_natCode_ty hΔ3) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty hΔ3))
    (BDeriv_app_rel_b0 hΔ3 (bvarETy (litTy 6)) hP3)
    (bappTT (bappTT (bappTT (BDeriv_recCodeTT_defeq hΔ3 (liftTTy (litTy 7) hls Obj.zeroTy) (liftTTy (litTy 7) hls Obj.zeroTy) hls3) hcP3) hcz3) hcs3)
    hval3 ?_
  -- Context `Δ4 = [hn(0), cn(1), n(2)] ++ Δ3` (total +10 above `Δ`: `hs=3, cs=4, hz=5, cz=6, cP=8, P=9`)
  let A4 := EvT (appE (liftT (lit 2) rzNatCode zero) (bvarE (lit 1))) (bvarE zero)
  let Δ4 := S (pair A4 (S (pair natCode (S (pair natCode Δ3)))))
  have hA4T : Tm envM Γ A4 := by otype
  have hΔ4 : Tm envM Γ Δ4 := STy (pairTy hA4T (STy (pairTy natCodeTy (STy (pairTy natCodeTy hΔ3)))))
  have hctx4 := CtxExtRel_cons3 hΔ3 natCodeTy natCodeTy hA4T
  have hls4 := bcongr_ty lift3_natCode (bcongr_lr (lift10_eq_lift37 hls) (lift10_eq_lift37 hls) (bweak_ext hctx4 hls3))
  have hcP4 : Thm envM Γ (BDeriv natT Δ4 (bvarE (lit 8)) (bvarE (lit 8)) natCode) := by
    have hw := bweak_ext hctx4 hcP3
    have hl : Thm envM Γ (liftT (lit 3) (bvarE (lit 5)) zero =ₒ bvarE (lit 8)) := by
      orw_ [liftT_bvarE_ge (litTy 3) (litTy 5) Obj.zeroTy (zero_le (litTy 5)), add_lit 3 5]
    exact bcongr_ty lift3_natCode (bcongr_lr hl hl hw)
  have hcz4 : Thm envM Γ (BDeriv natT Δ4 (bvarE (lit 6)) (bvarE (lit 6)) natCode) := by
    have hw := bweak_ext hctx4 hcz3
    have hl : Thm envM Γ (liftT (lit 3) (bvarE (lit 3)) zero =ₒ bvarE (lit 6)) := by
      orw_ [liftT_bvarE_ge (litTy 3) (litTy 3) Obj.zeroTy (zero_le (litTy 3)), add_lit 3 3]
    exact bcongr_ty lift3_natCode (bcongr_lr hl hl hw)
  have hcs4 : Thm envM Γ (BDeriv natT Δ4 (bvarE (lit 4)) (bvarE (lit 4)) natCode) := by
    have hw := bweak_ext hctx4 hcs3
    have hl : Thm envM Γ (liftT (lit 3) (bvarE (lit 1)) zero =ₒ bvarE (lit 4)) := by
      orw_ [liftT_bvarE_ge (litTy 3) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 3 1]
    exact bcongr_ty lift3_natCode (bcongr_lr hl hl hw)
  have hP4 : Thm envM Γ (BDeriv natT Δ4 (bvarE (lit 9)) (bvarE (lit 9)) relTyCode) := by
    have hw := bweak_ext hctx4 hP3
    have hl : Thm envM Γ (liftT (lit 3) (bvarE (lit 6)) zero =ₒ bvarE (lit 9)) := by
      orw_ [liftT_bvarE_ge (litTy 3) (litTy 6) Obj.zeroTy (zero_le (litTy 6)), add_lit 3 6]
    exact bcongr_ty lift3_relTyCode (bcongr_lr hl hl hw)
  have hn4 : Thm envM Γ (BDeriv natT Δ4 (bvarE (lit 2)) (bvarE (lit 2)) natCode) :=
    bvar_nat2 Δ3 A4 natCode hΔ3 hA4T natCodeTy
  have hcn4 : Thm envM Γ (BDeriv natT Δ4 (bvarE (lit 1)) (bvarE (lit 1)) natCode) :=
    bvar_nat1 (S (pair natCode Δ3)) A4 (STy (pairTy natCodeTy hΔ3)) hA4T
  have hBase4 := bvar_hyp_u1_base (STy (pairTy natCodeTy hΔ1)) natCodeTy hA3T natCodeTy natCodeTy hA4T
  have hStep4 := bvar_hyp_u1_step (STy (pairTy natCodeTy hΔ2)) natCodeTy natCodeTy hA4T
  have hN4 := bvar_hyp_u1_arg (STy (pairTy natCodeTy (STy (pairTy natCodeTy hΔ3))))
  orw_ [liftT_appTT, liftT_appTT,
    liftT_appTT, liftT_recCodeTT,
    lift10_eq_lift37 hls, liftT_bvarE_ge (litTy 3) (litTy 5) Obj.zeroTy (zero_le (litTy 5)), add_lit 3 5,
    liftT_bvarE_ge (litTy 3) (litTy 3) Obj.zeroTy (zero_le (litTy 3)), add_lit 3 3,
    liftT_bvarE_ge (litTy 3) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 3 1, liftT_kRec_u1_body4_inst]
  exact BInhabT_rec_u1_body hΔ4 (bvarETy (litTy 9)) (liftTTy (litTy 10) hls Obj.zeroTy) (bvarETy (litTy 8)) (bvarETy (litTy 6)) (bvarETy (litTy 4))
    (bvarETy (litTy 2)) (bvarETy (litTy 1)) hP4 hls4 hcP4 hcz4 hcs4 hn4 hcn4 hBase4 hStep4 hN4

/-- Helper: weaken `motiveTyT v` and `rP` across `CtxExtRel m Δ Δ'`. -/
theorem BDeriv_motive_rP_weak {Γ : List VExpr} {m Δ Δ' v kP rP : VExpr}
    (hm : Tm envM Γ m) (hΔ : Tm envM Γ Δ) (hΔ' : Tm envM Γ Δ') (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP)
    (hctx : Thm envM Γ (CtxExtRel m Δ Δ'))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode)))) :
    Thm envM Γ (BDeriv natT Δ' (liftT m kP zero) (liftT m kP zero) (motiveTyT v)) ∧
    Thm envM Γ (BDeriv natT Δ' (liftT m rP zero) (liftT m rP zero)
      (piE natCode (piE (appE (liftT (lit 1) (liftT m kP zero) zero) (bvarE zero)) predTyCode))) := by
  have hk' := bcongr_ty (liftT_motiveTyT hm hv Obj.zeroTy) (bweak_ext hctx hdkP)
  have hr' : Thm envM Γ (BDeriv natT Δ' (liftT m rP zero) (liftT m rP zero)
      (piE natCode (piE (appE (liftT (lit 1) (liftT m kP zero) zero) (bvarE zero)) predTyCode))) := by
    have hw := bweak_ext hctx hdrP
    have hty : Thm envM Γ (liftT m (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode)) zero =ₒ
        piE natCode (piE (appE (liftT (lit 1) (liftT m kP zero) zero) (bvarE zero)) predTyCode)) := by
      orw_ [liftT_piE, S0_1, liftT_natCode hm Obj.zeroTy,
        liftT_piE, S1_2, liftT_appE,
        liftT_liftT_absorb hm hkP (litTy 1) Obj.zeroTy (zero_le (litTy 1)) (le_refl (litTy 1)),
        liftT_bvarE_lt hm Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy), liftT_predTyCode hm (litTy 2),
        add_comm hm (litTy 1), ← liftT_add_zero (litTy 1) hm hkP]
    exact bcongr_ty hty hw
  exact ⟨hk', hr'⟩

theorem BDeriv_rP_app_ty {Γ : List VExpr} {Δ kP rP n : VExpr}
    (hΔ : Tm envM Γ Δ) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP) (hn : Tm envM Γ n)
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode))))
    (hdn : Thm envM Γ (BDeriv natT Δ n n natCode)) :
    Thm envM Γ (BDeriv natT Δ (appE rP n) (appE rP n) (piE (appE kP n) predTyCode)) :=
  bcongr_ty (by
      orw_ [instT_piE, S0_1,
        instT_appE, instT_liftT_self hkP hn Obj.zeroTy,
        instT_bvarE_eq hn Obj.zeroTy, liftT_zero_n hn Obj.zeroTy, instT_predTyCode hn (litTy 1)])
    (bapp hdrP hdn)

theorem BDeriv_krSuccTy0T_and_rz {Γ : List VExpr} {Δ v kP rP : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode)))) :
    Thm envM Γ (BDeriv natT Δ (krSuccTy0T kP) (krSuccTy0T kP) (sortE (tagT 4 3 (pair lvl1Code (tagT 4 3 (pair v v)))))) ∧
    Thm envM Γ (BDeriv natT Δ (rzSuccTy0T kP rP) (rzSuccTy0T kP rP) (piE (krSuccTy0T kP) predTyCode)) := by
  let Δ1 := S (pair natCode Δ)
  let Δ2 := S (pair (appE (liftT (lit 1) kP zero) (bvarE zero)) Δ1)
  have ⟨hdkP1, hdrP1⟩ := BDeriv_motive_rP_weak (litTy 1) hΔ (by otype : Tm envM Γ Δ1) hv hkP hrP (CtxExtRel_cons natCodeTy hΔ) hdkP hdrP
  have ⟨hdkP2, hdrP2⟩ := BDeriv_motive_rP_weak (litTy 2) hΔ (by otype : Tm envM Γ Δ2) hv hkP hrP
    (CtxExtRel_cons2 hΔ natCodeTy (by otype : Tm envM Γ (appE (liftT (lit 1) kP zero) (bvarE zero)))) hdkP hdrP
  have hPm1 := BDeriv_motive_app (by otype : Tm envM Γ Δ1) (by otype) (by otype) (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) hv hdkP1 (bvar_nat0 Δ hΔ)
  have hsb1 := BDeriv_succ_app (by otype : Tm envM Γ Δ2) (bvarETy (litTy 1)) (bvar_nat1 Δ (appE (liftT (lit 1) kP zero) (bvarE zero)) hΔ (by otype))
  have hPsm2 := BDeriv_motive_app (by otype : Tm envM Γ Δ2) (by otype) (by otype) (by otype) (by otype) hv hdkP2 hsb1
  have hle_vv := le1T_imax_of_le1 hv hv hle1 hle1
  have hpi_in := BDeriv.forallEDF (by otype : Tm envM Γ Δ1) hv hv (by otype) (by otype) (by otype) (by otype) hle1 hle1 hPm1 hPsm2
  have hty := BDeriv.forallEDF hΔ lvl1CodeTy (by otype) natCodeTy natCodeTy (by otype) (by otype) le1T_lvl1 hle_vv (BDeriv_natCode_ty hΔ) hpi_in
  have hdr_a1 := BDeriv_rP_app_ty (by otype : Tm envM Γ Δ1) (by otype) (by otype) (bvarETy Obj.zeroTy) hdrP1 (bvar_nat0 Δ hΔ)
  have hdr_b2 := BDeriv_rP_app_ty (by otype : Tm envM Γ Δ2) (by otype) (by otype) (by otype) hdrP2 hsb1
  have hdr_in := BDeriv_rzPiLargeT_ty (by otype : Tm envM Γ Δ1) (by otype) (by otype) (by otype) (by otype) hv hv hle1 hle1 hPm1 hdr_a1 hPsm2 hdr_b2
  have hrz := BDeriv_rzPiLargeT_ty hΔ natCodeTy rzNatCodeTy (by otype) (by otype) lvl1CodeTy (by otype) le1T_lvl1 hle_vv
    (BDeriv_natCode_ty hΔ) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty hΔ)) hpi_in hdr_in
  exact ⟨hty, hrz⟩

private theorem BDeriv_rec_u2_pis3 {Γ : List VExpr} {Δ v kP rP : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP)
    (_hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode)))) :
    Thm envM Γ (BDeriv natT (S (pair natCode Δ)) (appE (liftT (lit 1) kP zero) (bvarE zero)) (appE (liftT (lit 1) kP zero) (bvarE zero)) (sortE v)) ∧
    Thm envM Γ (BDeriv natT (S (pair natCode Δ)) (appE (liftT (lit 1) rP zero) (bvarE zero)) (appE (liftT (lit 1) rP zero) (bvarE zero))
      (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode)) := by
  have ⟨hk1, hr1⟩ := BDeriv_motive_rP_weak (litTy 1) hΔ (by otype) hv hkP hrP (CtxExtRel_cons natCodeTy hΔ) hdkP hdrP
  exact ⟨BDeriv_motive_app (by otype) (by otype) (by otype) (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) hv hk1 (bvar_nat0 Δ hΔ),
    BDeriv_rP_app_ty (by otype) (by otype) (by otype) (bvarETy Obj.zeroTy) hr1 (bvar_nat0 Δ hΔ)⟩

private theorem BDeriv_rec_u2_pis2 {Γ : List VExpr} {Δ v kP rP : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode)))) :
    Thm envM Γ (BDeriv natT Δ (krSuccTy0T kP) (krSuccTy0T kP) (sortE (tagT 4 3 (pair lvl1Code (tagT 4 3 (pair v v)))))) ∧
    Thm envM Γ (BDeriv natT Δ (rzSuccTy0T kP rP) (rzSuccTy0T kP rP) (piE (krSuccTy0T kP) predTyCode)) ∧
    Thm envM Γ (BDeriv natT (S (pair (krSuccTy0T kP) Δ))
      (piE natCode (appE (liftT (lit 2) kP zero) (bvarE zero)))
      (piE natCode (appE (liftT (lit 2) kP zero) (bvarE zero))) (sortE (tagT 4 3 (pair lvl1Code v)))) ∧
    Thm envM Γ (BDeriv natT (S (pair (krSuccTy0T kP) Δ))
      (rzPiLargeT natCode rzNatCode (appE (liftT (lit 2) kP zero) (bvarE zero)) (appE (liftT (lit 2) rP zero) (bvarE zero)))
      (rzPiLargeT natCode rzNatCode (appE (liftT (lit 2) kP zero) (bvarE zero)) (appE (liftT (lit 2) rP zero) (bvarE zero)))
      (piE (piE natCode (appE (liftT (lit 2) kP zero) (bvarE zero))) predTyCode)) := by
  have ⟨h2a_ty, h2a_rz⟩ := BDeriv_krSuccTy0T_and_rz hΔ hv hkP hrP hle1 hdkP hdrP
  have ⟨hk1, hr1⟩ := BDeriv_motive_rP_weak (litTy 1) hΔ (by otype) hv hkP hrP (CtxExtRel_cons (krSuccTy0TTy hkP) hΔ) hdkP hdrP
  have ⟨h3_ty, h3_rz⟩ := BDeriv_rec_u2_pis3 (by otype) hv (by otype) (by otype) hle1 hk1 hr1
  orw_ [lift2_eq_lift11 hkP] at h3_ty; orw_ [lift2_eq_lift11 hkP, lift2_eq_lift11 hrP] at h3_rz
  have h2b_ty := BDeriv.forallEDF (by otype) lvl1CodeTy hv natCodeTy natCodeTy (by otype) (by otype) le1T_lvl1 hle1 (BDeriv_natCode_ty (by otype)) h3_ty
  have h2b_rz := BDeriv_rzPiLargeT_ty (by otype) natCodeTy rzNatCodeTy (by otype) (by otype) lvl1CodeTy hv le1T_lvl1 hle1
    (BDeriv_natCode_ty (by otype)) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty (by otype))) h3_ty h3_rz
  exact ⟨h2a_ty, h2a_rz, h2b_ty, h2b_rz⟩

private theorem BDeriv_rec_u2_pis {Γ : List VExpr} {Δ v kP rP : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode)))) :
    let uS := tagT 4 3 (pair lvl1Code (tagT 4 3 (pair v v)))
    let uN := tagT 4 3 (pair lvl1Code v)
    Thm envM Γ (BDeriv natT Δ (krZeroTyT kP) (krZeroTyT kP) (sortE v)) ∧
    Thm envM Γ (BDeriv natT Δ (appE rP (numT (encExpr Incomplete.zero))) (appE rP (numT (encExpr Incomplete.zero))) (piE (krZeroTyT kP) predTyCode)) ∧
    Thm envM Γ (BDeriv natT (S (pair (krZeroTyT kP) Δ))
      (piE (krSuccTyT kP) (piE natCode (appE (liftT (lit 3) kP zero) (bvarE zero))))
      (piE (krSuccTyT kP) (piE natCode (appE (liftT (lit 3) kP zero) (bvarE zero)))) (sortE (tagT 4 3 (pair uS uN)))) ∧
    Thm envM Γ (BDeriv natT (S (pair (krZeroTyT kP) Δ))
      (rzPiLargeT (krSuccTyT kP) (rzSuccTyT kP rP)
        (piE natCode (appE (liftT (lit 3) kP zero) (bvarE zero)))
        (rzPiLargeT natCode rzNatCode (appE (liftT (lit 3) kP zero) (bvarE zero)) (appE (liftT (lit 3) rP zero) (bvarE zero))))
      (rzPiLargeT (krSuccTyT kP) (rzSuccTyT kP rP)
        (piE natCode (appE (liftT (lit 3) kP zero) (bvarE zero)))
        (rzPiLargeT natCode rzNatCode (appE (liftT (lit 3) kP zero) (bvarE zero)) (appE (liftT (lit 3) rP zero) (bvarE zero))))
      (piE (piE (krSuccTyT kP) (piE natCode (appE (liftT (lit 3) kP zero) (bvarE zero)))) predTyCode)) ∧
    Thm envM Γ (le1T (tagT 4 3 (pair uS uN)) =ₒ zero) ∧
    Thm envM Γ (le1T uS =ₒ zero) := by
  intro uS uN
  have h1_ty := BDeriv_motive_app hΔ hkP hkP (numTTy _) (numTTy _) hv hdkP (BDeriv_zero_ty hΔ)
  have h1_rz := BDeriv_rP_app_ty hΔ hkP hrP (numTTy _) hdrP (BDeriv_zero_ty hΔ)
  have ⟨hk1, hr1⟩ := BDeriv_motive_rP_weak (litTy 1) hΔ (by otype) hv hkP hrP (CtxExtRel_cons (krZeroTyTTy hkP) hΔ) hdkP hdrP
  have ⟨h2a_ty, h2a_rz, h2b_ty, h2b_rz⟩ := BDeriv_rec_u2_pis2 (by otype) hv (by otype) (by otype) hle1 hk1 hr1
  have hks_eq : Thm envM Γ (krSuccTy0T (liftT (lit 1) kP zero) =ₒ krSuccTyT kP) := by
    unfold krSuccTy0T krSuccTyT natCode; orw_ [lift2_eq_lift11 hkP, lift3_eq_lift21 hkP]
  have hrS_eq : Thm envM Γ (rzSuccTy0T (liftT (lit 1) kP zero) (liftT (lit 1) rP zero) =ₒ rzSuccTyT kP rP) := by
    unfold rzSuccTy0T rzSuccTyT; orw_ [lift2_eq_lift11 hkP, lift3_eq_lift21 hkP, lift2_eq_lift11 hrP, lift3_eq_lift21 hrP]
  orw_ [hks_eq] at h2a_ty; orw_ [hks_eq, hrS_eq] at h2a_rz
  orw_ [hks_eq, lift3_eq_lift21 hkP] at h2b_ty; orw_ [hks_eq, lift3_eq_lift21 hkP, lift3_eq_lift21 hrP] at h2b_rz
  have hle_uS : Thm envM Γ (le1T uS =ₒ zero) := le1T_imax_of_le1 lvl1CodeTy (by otype) le1T_lvl1 (le1T_imax_of_le1 hv hv hle1 hle1)
  have hle_uN : Thm envM Γ (le1T uN =ₒ zero) := le1T_imax_of_le1 lvl1CodeTy hv le1T_lvl1 hle1
  have hle_tot : Thm envM Γ (le1T (tagT 4 3 (pair uS uN)) =ₒ zero) := le1T_imax_of_le1 (by otype) (by otype) hle_uS hle_uN
  have h2_ty := BDeriv.forallEDF (by otype) (by otype) (by otype) (krSuccTyTTy hkP) (krSuccTyTTy hkP) (by otype) (by otype) hle_uS hle_uN h2a_ty h2b_ty
  have h2_rz := BDeriv_rzPiLargeT_ty (by otype) (krSuccTyTTy hkP) (by otype) (by otype) (by otype) (by otype) (by otype) hle_uS hle_uN h2a_ty h2a_rz h2b_ty h2b_rz
  exact ⟨h1_ty, h1_rz, h2_ty, h2_rz, hle_tot, hle_uS⟩

private theorem BDeriv_rz_rec_app_ty {Γ : List VExpr} {Δ v kP rP : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode)))) :
    Thm envM Γ (BDeriv natT Δ
      (appE (rzPiLargeT (krZeroTyT kP) (appE rP (numT (encExpr Incomplete.zero)))
              (piE (krSuccTyT kP) (piE natCode (appE (liftT (lit 3) kP zero) (bvarE zero))))
              (rzPiLargeT (krSuccTyT kP) (rzSuccTyT kP rP)
                (piE natCode (appE (liftT (lit 3) kP zero) (bvarE zero)))
                (rzPiLargeT natCode rzNatCode (appE (liftT (lit 3) kP zero) (bvarE zero)) (appE (liftT (lit 3) rP zero) (bvarE zero)))))
        (appE (recConstT v) kP))
      (appE (rzPiLargeT (krZeroTyT kP) (appE rP (numT (encExpr Incomplete.zero)))
              (piE (krSuccTyT kP) (piE natCode (appE (liftT (lit 3) kP zero) (bvarE zero))))
              (rzPiLargeT (krSuccTyT kP) (rzSuccTyT kP rP)
                (piE natCode (appE (liftT (lit 3) kP zero) (bvarE zero)))
                (rzPiLargeT natCode rzNatCode (appE (liftT (lit 3) kP zero) (bvarE zero)) (appE (liftT (lit 3) rP zero) (bvarE zero)))))
        (appE (recConstT v) kP)) predTyCode) := by
  have ⟨h1_ty, h1_rz, h2_ty, h2_rz, hle_tot, _⟩ := BDeriv_rec_u2_pis hΔ hv hkP hrP hle1 hdkP hdrP
  have hrz := BDeriv_rzPiLargeT_ty hΔ (krZeroTyTTy hkP) (by otype) (by otype) (by otype) hv (by otype) hle1 hle_tot h1_ty h1_rz h2_ty h2_rz
  have hrec1 := bcongr_ty (instT_recTy_body' hkP)
    (bapp (BDeriv_rec_constDF hΔ hv hv hle1 (Thm.refl (by otype : Tm envM Γ (levT v)))) hdkP)
  exact bcongr_inst_predTy (bapp hrz hrec1)

theorem BDeriv_rec_u2_step1 {Γ : List VExpr} {Δ v kP rP : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode)))) :
    let Δ1 := S (pair (EvT (appE (liftT (lit 2) (appE rP (numT (encExpr Incomplete.zero))) zero) (bvarE (lit 1))) (bvarE zero))
                (S (pair natCode (S (pair (krZeroTyT kP) Δ)))))
    Thm envM Γ (BDeriv natT Δ1 (liftT (lit 3) kP zero) (liftT (lit 3) kP zero) (motiveTyT v)) ∧
    Thm envM Γ (BDeriv natT Δ1 (liftT (lit 3) rP zero) (liftT (lit 3) rP zero)
      (piE natCode (piE (appE (liftT (lit 1) (liftT (lit 3) kP zero) zero) (bvarE zero)) predTyCode))) ∧
    Thm envM Γ (BDeriv natT Δ1 (bvarE (lit 2)) (bvarE (lit 2)) (krZeroTyT (liftT (lit 3) kP zero))) ∧
    Thm envM Γ (BDeriv natT Δ1
      (appE (appE (recConstT v) (liftT (lit 3) kP zero)) (bvarE (lit 2)))
      (appE (appE (recConstT v) (liftT (lit 3) kP zero)) (bvarE (lit 2)))
      (piE (krSuccTy0T (liftT (lit 3) kP zero)) (piE natCode (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (bvarE zero))))) := by
  intro Δ1
  let B1 := EvT (appE (liftT (lit 2) (appE rP (numT (encExpr Incomplete.zero))) zero) (bvarE (lit 1))) (bvarE zero)
  have hctx1 := CtxExtRel_cons3 hΔ (krZeroTyTTy hkP) natCodeTy (by otype : Tm envM Γ B1)
  have ⟨hdkP1, hdrP1⟩ := BDeriv_motive_rP_weak (litTy 3) hΔ (by otype : Tm envM Γ Δ1) hv hkP hrP hctx1 hdkP hdrP
  have hdhz1 : Thm envM Γ (BDeriv natT Δ1 (bvarE (lit 2)) (bvarE (lit 2)) (krZeroTyT (liftT (lit 3) kP zero))) := by
    have h0 := bbvar (T := natT) (lookT_cons_zero (krZeroTyTTy hkP) hΔ)
    have hw := bweak_ext (CtxExtRel_cons2 (by otype : Tm envM Γ (S (pair (krZeroTyT kP) Δ))) natCodeTy (by otype : Tm envM Γ B1)) h0
    have hl : Thm envM Γ (liftT (lit 2) (bvarE zero) zero =ₒ bvarE (lit 2)) := by
      orw_ [liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
    have hty : Thm envM Γ (liftT (lit 2) (liftT (lit 1) (krZeroTyT kP) zero) zero =ₒ krZeroTyT (liftT (lit 3) kP zero)) := by
      unfold krZeroTyT; orw_ [lift3_eq_lift21, liftT_appE,
        liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 3) Obj.zeroTy (le_refl Obj.zeroTy)]
    exact bcongr_ty hty (bcongr_lr hl hl hw)
  have hrec1 := bcongr_ty (instT_recTy_body' (liftTTy (litTy 3) hkP Obj.zeroTy))
    (bapp (BDeriv_rec_constDF (by otype : Tm envM Γ Δ1) hv hv hle1 (Thm.refl (by otype : Tm envM Γ (levT v)))) hdkP1)
  have hrec2 : Thm envM Γ (BDeriv natT Δ1
      (appE (appE (recConstT v) (liftT (lit 3) kP zero)) (bvarE (lit 2)))
      (appE (appE (recConstT v) (liftT (lit 3) kP zero)) (bvarE (lit 2)))
      (piE (krSuccTy0T (liftT (lit 3) kP zero)) (piE natCode (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (bvarE zero))))) := by
    have h := bapp hrec1 hdhz1
    have hty : Thm envM Γ (instT (piE (krSuccTyT (liftT (lit 3) kP zero)) (piE natCode (appE (liftT (lit 3) (liftT (lit 3) kP zero) zero) (bvarE zero)))) (bvarE (lit 2)) zero =ₒ
        piE (krSuccTy0T (liftT (lit 3) kP zero)) (piE natCode (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (bvarE zero)))) := by
      orw_ [instT_piE, S0_1, instT_krSuccTyT_to_0,
        instT_piE, S1_2, instT_natCode (bvarETy (litTy 2)) (litTy 1),
        instT_appE, instT_liftT_succ_at 2 (liftTTy (litTy 3) hkP Obj.zeroTy) (bvarETy (litTy 2)),
        instT_bvarE_lt Obj.zeroTy (bvarETy (litTy 2)) (litTy 2) (lit_lt (by decide : 0 < 2))]
    exact bcongr_ty hty h
  exact ⟨hdkP1, hdrP1, hdhz1, hrec2⟩

theorem BDeriv_rec_u2_step2 {Γ : List VExpr} {Δ v kP rP : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode)))) :
    let Δ1 := S (pair (EvT (appE (liftT (lit 2) (appE rP (numT (encExpr Incomplete.zero))) zero) (bvarE (lit 1))) (bvarE zero))
                (S (pair natCode (S (pair (krZeroTyT kP) Δ)))))
    let Δ2 := S (pair (EvT (appE (liftT (lit 2) (rzSuccTy0T (liftT (lit 3) kP zero) (liftT (lit 3) rP zero)) zero) (bvarE (lit 1))) (bvarE zero))
                (S (pair natCode (S (pair (krSuccTy0T (liftT (lit 3) kP zero)) Δ1)))))
    Thm envM Γ (BDeriv natT Δ2 (liftT (lit 6) kP zero) (liftT (lit 6) kP zero) (motiveTyT v)) ∧
    Thm envM Γ (BDeriv natT Δ2 (liftT (lit 6) rP zero) (liftT (lit 6) rP zero)
      (piE natCode (piE (appE (liftT (lit 1) (liftT (lit 6) kP zero) zero) (bvarE zero)) predTyCode))) ∧
    Thm envM Γ (BDeriv natT Δ2 (bvarE (lit 5)) (bvarE (lit 5)) (krZeroTyT (liftT (lit 6) kP zero))) ∧
    Thm envM Γ (BDeriv natT Δ2 (bvarE (lit 2)) (bvarE (lit 2)) (krSuccTy0T (liftT (lit 6) kP zero))) ∧
    Thm envM Γ (BDeriv natT Δ2
      (appE (appE (appE (recConstT v) (liftT (lit 6) kP zero)) (bvarE (lit 5))) (bvarE (lit 2)))
      (appE (appE (appE (recConstT v) (liftT (lit 6) kP zero)) (bvarE (lit 5))) (bvarE (lit 2)))
      (piE natCode (appE (liftT (lit 1) (liftT (lit 6) kP zero) zero) (bvarE zero)))) := by
  intro Δ1 Δ2
  let B1 := EvT (appE (liftT (lit 2) (appE rP (numT (encExpr Incomplete.zero))) zero) (bvarE (lit 1))) (bvarE zero)
  let B2 := EvT (appE (liftT (lit 2) (rzSuccTy0T (liftT (lit 3) kP zero) (liftT (lit 3) rP zero)) zero) (bvarE (lit 1))) (bvarE zero)
  have ⟨hdkP1, _, hdhz1, hrec2_1⟩ := BDeriv_rec_u2_step1 hΔ hv hkP hrP hle1 hdkP hdrP
  have hctx2 := CtxExtRel_cons3 (by otype : Tm envM Γ Δ1) (by otype : Tm envM Γ (krSuccTy0T (liftT (lit 3) kP zero))) natCodeTy (by otype : Tm envM Γ B2)
  have hctx2_tot := CtxExtRel_trans (litTy 3) (litTy 3) hΔ (by otype : Tm envM Γ Δ1) (by otype : Tm envM Γ Δ2)
    (CtxExtRel_cons3 hΔ (krZeroTyTTy hkP) natCodeTy (by otype : Tm envM Γ B1)) hctx2
  orw_ [add_lit 3 3] at hctx2_tot
  have ⟨hdkP2, hdrP2⟩ := BDeriv_motive_rP_weak (litTy 6) hΔ (by otype : Tm envM Γ Δ2) hv hkP hrP hctx2_tot hdkP hdrP
  have hdhz2 : Thm envM Γ (BDeriv natT Δ2 (bvarE (lit 5)) (bvarE (lit 5)) (krZeroTyT (liftT (lit 6) kP zero))) := by
    have hw := bweak_ext hctx2 hdhz1
    have hl : Thm envM Γ (liftT (lit 3) (bvarE (lit 2)) zero =ₒ bvarE (lit 5)) := by
      orw_ [liftT_bvarE_ge (litTy 3) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 3 2]
    have hty : Thm envM Γ (liftT (lit 3) (krZeroTyT (liftT (lit 3) kP zero)) zero =ₒ krZeroTyT (liftT (lit 6) kP zero)) := by
      unfold krZeroTyT; orw_ [liftT_appE, lift6_eq_lift33 hkP,
        liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 3) Obj.zeroTy (le_refl Obj.zeroTy)]
    exact bcongr_ty hty (bcongr_lr hl hl hw)
  have hdhs2 : Thm envM Γ (BDeriv natT Δ2 (bvarE (lit 2)) (bvarE (lit 2)) (krSuccTy0T (liftT (lit 6) kP zero))) := by
    have h0 := bbvar (T := natT) (lookT_cons_zero (by otype : Tm envM Γ (krSuccTy0T (liftT (lit 3) kP zero))) (by otype : Tm envM Γ Δ1))
    have hw := bweak_ext (CtxExtRel_cons2 (by otype : Tm envM Γ (S (pair (krSuccTy0T (liftT (lit 3) kP zero)) Δ1))) natCodeTy (by otype : Tm envM Γ B2)) h0
    have hl : Thm envM Γ (liftT (lit 2) (bvarE zero) zero =ₒ bvarE (lit 2)) := by
      orw_ [liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
    have hty : Thm envM Γ (liftT (lit 2) (liftT (lit 1) (krSuccTy0T (liftT (lit 3) kP zero)) zero) zero =ₒ krSuccTy0T (liftT (lit 6) kP zero)) := by
      orw_ [lift3_eq_lift21]
      unfold krSuccTy0T
      orw_ [liftT_piE, S0_1, liftT_natCode (litTy 3) Obj.zeroTy,
        liftT_piE, S1_2,
        liftT_appE,
        liftT_liftT_absorb (litTy 3) (liftTTy (litTy 3) hkP Obj.zeroTy) (litTy 1) Obj.zeroTy (zero_le (litTy 1)) (le_refl (litTy 1)),
        liftT_bvarE_lt (litTy 3) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy),
        liftT_appE,
        liftT_liftT_absorb (litTy 3) (liftTTy (litTy 3) hkP Obj.zeroTy) (litTy 2) Obj.zeroTy (zero_le (litTy 2)) (le_refl (litTy 2)),
        liftT_appE,
        liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 3) (litTy 2) (zero_le (litTy 2)),
        liftT_bvarE_lt (litTy 3) (litTy 1) (litTy 2) (lit_lt (by decide : 1 < 2))]
      orw_ [add_lit 3 1, add_lit 3 2]
      orw_ [lift_add_lit 4 3 hkP, lift_add_lit 5 3 hkP, ← lift_add_lit 1 6 hkP, ← lift_add_lit 2 6 hkP]
    exact bcongr_ty hty (bcongr_lr hl hl hw)
  have hrec3 : Thm envM Γ (BDeriv natT Δ2
      (appE (appE (appE (recConstT v) (liftT (lit 6) kP zero)) (bvarE (lit 5))) (bvarE (lit 2)))
      (appE (appE (appE (recConstT v) (liftT (lit 6) kP zero)) (bvarE (lit 5))) (bvarE (lit 2)))
      (piE natCode (appE (liftT (lit 1) (liftT (lit 6) kP zero) zero) (bvarE zero)))) := by
    have hr1 := bcongr_ty (instT_recTy_body' (liftTTy (litTy 6) hkP Obj.zeroTy))
      (bapp (BDeriv_rec_constDF (by otype : Tm envM Γ Δ2) hv hv hle1 (Thm.refl (by otype : Tm envM Γ (levT v)))) hdkP2)
    have hr2 : Thm envM Γ (BDeriv natT Δ2
        (appE (appE (recConstT v) (liftT (lit 6) kP zero)) (bvarE (lit 5)))
        (appE (appE (recConstT v) (liftT (lit 6) kP zero)) (bvarE (lit 5)))
        (piE (krSuccTy0T (liftT (lit 6) kP zero)) (piE natCode (appE (liftT (lit 2) (liftT (lit 6) kP zero) zero) (bvarE zero))))) := bcongr_ty (by
        orw_ [instT_piE, S0_1, instT_krSuccTyT_to_0,
          instT_piE, S1_2, instT_natCode (bvarETy (litTy 5)) (litTy 1),
          instT_appE, instT_liftT_succ_at 2 (liftTTy (litTy 6) hkP Obj.zeroTy) (bvarETy (litTy 5)),
          instT_bvarE_lt Obj.zeroTy (bvarETy (litTy 5)) (litTy 2) (lit_lt (by decide : 0 < 2))])
      (bapp hr1 hdhz2)
    exact bcongr_ty (by
        orw_ [instT_piE, S0_1, instT_natCode (bvarETy (litTy 2)) Obj.zeroTy,
          instT_appE, instT_liftT_succ_at 1 (liftTTy (litTy 6) hkP Obj.zeroTy) (bvarETy (litTy 2)),
          instT_bvarE_lt Obj.zeroTy (bvarETy (litTy 2)) (litTy 1) (zero_lt_succ Obj.zeroTy)])
      (bapp hr2 hdhs2)
  exact ⟨hdkP2, hdrP2, hdhz2, hdhs2, hrec3⟩

theorem BDeriv_rec_u2_step3 {Γ : List VExpr} {Δ v kP rP : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode)))) :
    let Δ1 := S (pair (EvT (appE (liftT (lit 2) (appE rP (numT (encExpr Incomplete.zero))) zero) (bvarE (lit 1))) (bvarE zero))
                (S (pair natCode (S (pair (krZeroTyT kP) Δ)))))
    let Δ2 := S (pair (EvT (appE (liftT (lit 2) (rzSuccTy0T (liftT (lit 3) kP zero) (liftT (lit 3) rP zero)) zero) (bvarE (lit 1))) (bvarE zero))
                (S (pair natCode (S (pair (krSuccTy0T (liftT (lit 3) kP zero)) Δ1)))))
    let Δ3 := S (pair (EvT (appE (liftT (lit 2) rzNatCode zero) (bvarE (lit 1))) (bvarE zero))
                (S (pair natCode (S (pair natCode Δ2)))))
    Thm envM Γ (BDeriv natT Δ3 (liftT (lit 9) kP zero) (liftT (lit 9) kP zero) (motiveTyT v)) ∧
    Thm envM Γ (BDeriv natT Δ3 (liftT (lit 9) rP zero) (liftT (lit 9) rP zero)
      (piE natCode (piE (appE (liftT (lit 1) (liftT (lit 9) kP zero) zero) (bvarE zero)) predTyCode))) ∧
    Thm envM Γ (BDeriv natT Δ3 (bvarE (lit 8)) (bvarE (lit 8)) (krZeroTyT (liftT (lit 9) kP zero))) ∧
    Thm envM Γ (BDeriv natT Δ3 (bvarE (lit 5)) (bvarE (lit 5)) (krSuccTy0T (liftT (lit 9) kP zero))) ∧
    Thm envM Γ (BInhabT Δ3 (EvT (appE (appE (liftT (lit 9) rP zero) (numT (encExpr Incomplete.zero))) (bvarE (lit 8))) (bvarE (lit 7)))) ∧
    Thm envM Γ (BInhabT Δ3 (EvT (appE (rzSuccTy0T (liftT (lit 9) kP zero) (liftT (lit 9) rP zero)) (bvarE (lit 5))) (bvarE (lit 4)))) ∧
    Thm envM Γ (BInhabT Δ3 (EvT (appE rzNatCode (bvarE (lit 2))) (bvarE (lit 1)))) := by
  intro Δ1 Δ2 Δ3
  let B1 := EvT (appE (liftT (lit 2) (appE rP (numT (encExpr Incomplete.zero))) zero) (bvarE (lit 1))) (bvarE zero)
  let B2 := EvT (appE (liftT (lit 2) (rzSuccTy0T (liftT (lit 3) kP zero) (liftT (lit 3) rP zero)) zero) (bvarE (lit 1))) (bvarE zero)
  let B3 := EvT (appE (liftT (lit 2) rzNatCode zero) (bvarE (lit 1))) (bvarE zero)
  have ⟨_, _, hdhz2, hdhs2, _⟩ := BDeriv_rec_u2_step2 hΔ hv hkP hrP hle1 hdkP hdrP
  have hctx1 := CtxExtRel_cons3 hΔ (krZeroTyTTy hkP) natCodeTy (by otype : Tm envM Γ B1)
  have hctx2 := CtxExtRel_cons3 (by otype : Tm envM Γ Δ1) (by otype : Tm envM Γ (krSuccTy0T (liftT (lit 3) kP zero))) natCodeTy (by otype : Tm envM Γ B2)
  have hctx3 := CtxExtRel_cons3 (by otype : Tm envM Γ Δ2) natCodeTy natCodeTy (by otype : Tm envM Γ B3)
  have hctx23 := CtxExtRel_trans (litTy 3) (litTy 3) (by otype : Tm envM Γ Δ1) (by otype : Tm envM Γ Δ2) (by otype : Tm envM Γ Δ3) hctx2 hctx3
  orw_ [add_lit 3 3] at hctx23
  have hctx3_tot := CtxExtRel_trans (litTy 3) (litTy 6) hΔ (by otype : Tm envM Γ Δ1) (by otype : Tm envM Γ Δ3) hctx1 hctx23
  orw_ [add_lit 6 3] at hctx3_tot
  have ⟨hdkP3, hdrP3⟩ := BDeriv_motive_rP_weak (litTy 9) hΔ (by otype : Tm envM Γ Δ3) hv hkP hrP hctx3_tot hdkP hdrP
  have hdhz3 : Thm envM Γ (BDeriv natT Δ3 (bvarE (lit 8)) (bvarE (lit 8)) (krZeroTyT (liftT (lit 9) kP zero))) := by
    have hw := bweak_ext hctx3 hdhz2
    have hl : Thm envM Γ (liftT (lit 3) (bvarE (lit 5)) zero =ₒ bvarE (lit 8)) := by
      orw_ [liftT_bvarE_ge (litTy 3) (litTy 5) Obj.zeroTy (zero_le (litTy 5)), add_lit 3 5]
    have hty : Thm envM Γ (liftT (lit 3) (krZeroTyT (liftT (lit 6) kP zero)) zero =ₒ krZeroTyT (liftT (lit 9) kP zero)) := by
      unfold krZeroTyT; orw_ [liftT_appE, lift9_eq_lift36 hkP,
        liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 3) Obj.zeroTy (le_refl Obj.zeroTy)]
    exact bcongr_ty hty (bcongr_lr hl hl hw)
  have hdhs3 : Thm envM Γ (BDeriv natT Δ3 (bvarE (lit 5)) (bvarE (lit 5)) (krSuccTy0T (liftT (lit 9) kP zero))) := by
    have hw := bweak_ext hctx3 hdhs2
    have hl : Thm envM Γ (liftT (lit 3) (bvarE (lit 2)) zero =ₒ bvarE (lit 5)) := by
      orw_ [liftT_bvarE_ge (litTy 3) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 3 2]
    have hty : Thm envM Γ (liftT (lit 3) (krSuccTy0T (liftT (lit 6) kP zero)) zero =ₒ krSuccTy0T (liftT (lit 9) kP zero)) := by
      unfold krSuccTy0T
      orw_ [liftT_piE, S0_1, liftT_natCode (litTy 3) Obj.zeroTy,
        liftT_piE, S1_2,
        liftT_appE,
        liftT_liftT_absorb (litTy 3) (liftTTy (litTy 6) hkP Obj.zeroTy) (litTy 1) Obj.zeroTy (zero_le (litTy 1)) (le_refl (litTy 1)),
        liftT_bvarE_lt (litTy 3) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy),
        liftT_appE,
        liftT_liftT_absorb (litTy 3) (liftTTy (litTy 6) hkP Obj.zeroTy) (litTy 2) Obj.zeroTy (zero_le (litTy 2)) (le_refl (litTy 2)),
        liftT_appE,
        liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 3) (litTy 2) (zero_le (litTy 2)),
        liftT_bvarE_lt (litTy 3) (litTy 1) (litTy 2) (lit_lt (by decide : 1 < 2))]
      orw_ [add_lit 3 1, add_lit 3 2]
      orw_ [lift_add_lit 4 6 hkP, lift_add_lit 5 6 hkP, ← lift_add_lit 1 9 hkP, ← lift_add_lit 2 9 hkP]
    exact bcongr_ty hty (bcongr_lr hl hl hw)
  have hBase3 : Thm envM Γ (BInhabT Δ3 (EvT (appE (appE (liftT (lit 9) rP zero) (numT (encExpr Incomplete.zero))) (bvarE (lit 8))) (bvarE (lit 7)))) := by
    have h0 := bvar_hyp0_ (by otype : Tm envM Γ (S (pair natCode (S (pair (krZeroTyT kP) Δ))))) (by otype : Tm envM Γ B1)
    have hw := binhab_weak_ext hctx23 h0
    have heq : Thm envM Γ (liftT (lit 6) (liftT (lit 1) B1 zero) zero =ₒ
        EvT (appE (appE (liftT (lit 9) rP zero) (numT (encExpr Incomplete.zero))) (bvarE (lit 8))) (bvarE (lit 7))) := by
      dsimp only [B1]
      orw_ [liftT_add_zero, add_lit 6 1,
        liftT_EvT,
        liftT_appE,
        liftT_add_zero, add_lit 7 2,
        liftT_appE,
        liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 9) Obj.zeroTy (le_refl Obj.zeroTy),
        liftT_bvarE_ge (litTy 7) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 7 1,
        liftT_bvarE_ge (litTy 7) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 7)]
    orw_ [heq] at hw; exact hw
  have hStep3 : Thm envM Γ (BInhabT Δ3 (EvT (appE (rzSuccTy0T (liftT (lit 9) kP zero) (liftT (lit 9) rP zero)) (bvarE (lit 5))) (bvarE (lit 4)))) := by
    have h0 := bvar_hyp0_ (by otype : Tm envM Γ (S (pair natCode (S (pair (krSuccTy0T (liftT (lit 3) kP zero)) Δ1))))) (by otype : Tm envM Γ B2)
    have hw := binhab_weak_ext hctx3 h0
    have hrz6 : Thm envM Γ (liftT (lit 6) (rzSuccTy0T (liftT (lit 3) kP zero) (liftT (lit 3) rP zero)) zero =ₒ
        rzSuccTy0T (liftT (lit 9) kP zero) (liftT (lit 9) rP zero)) := by
      orw_ [liftT_rzSuccTy0T_eq, lift_add_lit 6 3 hkP, lift_add_lit 6 3 hrP]
    have heq : Thm envM Γ (liftT (lit 3) (liftT (lit 1) B2 zero) zero =ₒ
        EvT (appE (rzSuccTy0T (liftT (lit 9) kP zero) (liftT (lit 9) rP zero)) (bvarE (lit 5))) (bvarE (lit 4))) := by
      dsimp only [B2]
      orw_ [liftT_add_zero, add_lit 3 1,
        liftT_EvT,
        liftT_appE,
        liftT_add_zero, add_lit 4 2, hrz6,
        liftT_bvarE_ge (litTy 4) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 4 1,
        liftT_bvarE_ge (litTy 4) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 4)]
    orw_ [heq] at hw; exact hw
  have hN3 := bvar_hyp_u1_arg (by otype : Tm envM Γ (S (pair natCode (S (pair natCode Δ2)))))
  exact ⟨hdkP3, hdrP3, hdhz3, hdhs3, hBase3, hStep3, hN3⟩

private theorem liftT_rec_u2_body1 {Γ : List VExpr} {kP rP : VExpr}
    (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP) :
    Thm envM Γ (liftT (lit 2)
      (rzPiLargeT (krSuccTyT kP) (rzSuccTyT kP rP)
        (piE natCode (appE (liftT (lit 3) kP zero) (bvarE zero)))
        (rzPiLargeT natCode rzNatCode (appE (liftT (lit 3) kP zero) (bvarE zero)) (appE (liftT (lit 3) rP zero) (bvarE zero)))) zero =ₒ
      rzPiLargeT (krSuccTy0T (liftT (lit 3) kP zero)) (rzSuccTy0T (liftT (lit 3) kP zero) (liftT (lit 3) rP zero))
        (piE natCode (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (bvarE zero)))
        (rzPiLargeT natCode rzNatCode (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (bvarE zero))
          (appE (liftT (lit 2) (liftT (lit 3) rP zero) zero) (bvarE zero)))) := by
  have h1 : Thm envM Γ (liftT (lit 2) (krSuccTyT kP) zero =ₒ krSuccTy0T (liftT (lit 3) kP zero)) := by
    unfold krSuccTyT krSuccTy0T
    orw_ [liftT_piE, S0_1, liftT_nat_c (litTy 2) Obj.zeroTy,
      liftT_piE, S1_2,
      liftT_appE,
      liftT_liftT_absorb (litTy 2) hkP (litTy 2) Obj.zeroTy (zero_le (litTy 1)) (lit_le (by decide : 1 ≤ 2)),
      liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy),
      liftT_appE,
      liftT_liftT_absorb (litTy 2) hkP (litTy 3) Obj.zeroTy (zero_le (litTy 2)) (lit_le (by decide : 2 ≤ 3)),
      liftT_appE,
      liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 2) (litTy 2) (zero_le (litTy 2)),
      liftT_bvarE_lt (litTy 2) (litTy 1) (litTy 2) (lit_lt (by decide : 1 < 2)),
      add_lit 2 2, add_lit 2 3, ← lift_add_lit 1 3 hkP, ← lift_add_lit 2 3 hkP]
  have h2 : Thm envM Γ (liftT (lit 2) (rzSuccTyT kP rP) zero =ₒ rzSuccTy0T (liftT (lit 3) kP zero) (liftT (lit 3) rP zero)) := by
    unfold rzSuccTyT rzSuccTy0T
    have hpi : Thm envM Γ (liftT (lit 2) (piE (appE (liftT (lit 2) kP zero) (bvarE zero))
          (appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) (lit 1) =ₒ
        piE (appE (liftT (lit 1) (liftT (lit 3) kP zero) zero) (bvarE zero))
          (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) := by
      orw_ [liftT_piE, S1_2,
        liftT_app_b0_eq (litTy 2) hkP (by decide), liftT_app_succ_eq (litTy 2) hkP (by decide),
        add_lit 2 2, add_lit 2 3, ← lift_add_lit 1 3 hkP, ← lift_add_lit 2 3 hkP]
    have hrz : Thm envM Γ (liftT (lit 2) (rzPiLargeT (appE (liftT (lit 2) kP zero) (bvarE zero))
          (appE (liftT (lit 2) rP zero) (bvarE zero))
          (appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))
          (appE (liftT (lit 3) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) (lit 1) =ₒ
        rzPiLargeT (appE (liftT (lit 1) (liftT (lit 3) kP zero) zero) (bvarE zero))
          (appE (liftT (lit 1) (liftT (lit 3) rP zero) zero) (bvarE zero))
          (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))
          (appE (liftT (lit 2) (liftT (lit 3) rP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) := by
      orw_ [liftT_rzPiLargeT, S1_2,
        liftT_app_b0_eq (litTy 2) hkP (by decide), liftT_app_b0_eq (litTy 2) hrP (by decide),
        liftT_app_succ_eq (litTy 2) hkP (by decide), liftT_app_succ_eq (litTy 2) hrP (by decide),
        add_lit 2 2, add_lit 2 3,
        ← lift_add_lit 1 3 hkP, ← lift_add_lit 1 3 hrP, ← lift_add_lit 2 3 hkP, ← lift_add_lit 2 3 hrP]
    orw_ [liftT_rzPiLargeT, S0_1,
      liftT_natCode (litTy 2) Obj.zeroTy, liftT_rzNatCode (litTy 2) Obj.zeroTy, hpi, hrz]
  have h3 : Thm envM Γ (liftT (lit 2) (piE natCode (appE (liftT (lit 3) kP zero) (bvarE zero))) (lit 1) =ₒ
      piE natCode (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (bvarE zero))) := by
    orw_ [liftT_piE, S1_2, liftT_natCode (litTy 2) (litTy 1),
      liftT_appE,
      liftT_liftT_absorb (litTy 2) hkP (litTy 3) Obj.zeroTy (zero_le (litTy 2)) (lit_le (by decide : 2 ≤ 3)),
      liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 2) (lit_lt (by decide : 0 < 2)),
      add_lit 2 3, ← lift_add_lit 2 3 hkP]
  have h4 : Thm envM Γ (liftT (lit 2) (rzPiLargeT natCode rzNatCode (appE (liftT (lit 3) kP zero) (bvarE zero)) (appE (liftT (lit 3) rP zero) (bvarE zero))) (lit 1) =ₒ
      rzPiLargeT natCode rzNatCode (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (bvarE zero)) (appE (liftT (lit 2) (liftT (lit 3) rP zero) zero) (bvarE zero))) := by
    orw_ [liftT_rzPiLargeT, S1_2,
      liftT_natCode (litTy 2) (litTy 1), liftT_rzNatCode (litTy 2) (litTy 1),
      liftT_appE,
      liftT_appE,
      liftT_liftT_absorb (litTy 2) hkP (litTy 3) Obj.zeroTy (zero_le (litTy 2)) (lit_le (by decide : 2 ≤ 3)),
      liftT_liftT_absorb (litTy 2) hrP (litTy 3) Obj.zeroTy (zero_le (litTy 2)) (lit_le (by decide : 2 ≤ 3)),
      liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 2) (lit_lt (by decide : 0 < 2)),
      add_lit 2 3, ← lift_add_lit 2 3 hkP, ← lift_add_lit 2 3 hrP]
  orw_ [liftT_rzPiLargeT, S0_1, h1, h2, h3, h4]

private theorem liftT_rec_u2_body2 {Γ : List VExpr} {kP rP : VExpr}
    (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP) :
    Thm envM Γ (liftT (lit 2)
      (rzPiLargeT natCode rzNatCode (appE (liftT (lit 2) (liftT (lit 3) kP zero) zero) (bvarE zero))
        (appE (liftT (lit 2) (liftT (lit 3) rP zero) zero) (bvarE zero))) zero =ₒ
      rzPiLargeT natCode rzNatCode (appE (liftT (lit 1) (liftT (lit 6) kP zero) zero) (bvarE zero))
        (appE (liftT (lit 1) (liftT (lit 6) rP zero) zero) (bvarE zero))) := by
  orw_ [liftT_rzPiLargeT, S0_1,
    liftT_natCode (litTy 2) Obj.zeroTy, liftT_rzNatCode (litTy 2) Obj.zeroTy,
    liftT_appE,
    liftT_appE,
    liftT_liftT_absorb (litTy 2) (by otype) (litTy 2) Obj.zeroTy (zero_le (litTy 1)) (lit_le (by decide : 1 ≤ 2)),
    liftT_liftT_absorb (litTy 2) (by otype) (litTy 2) Obj.zeroTy (zero_le (litTy 1)) (lit_le (by decide : 1 ≤ 2)),
    liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy)]
  orw_ [add_lit 2 2]
  orw_ [lift_add_lit 4 3 hkP, lift_add_lit 4 3 hrP, ← lift_add_lit 1 6 hkP, ← lift_add_lit 1 6 hrP]

private theorem liftT_rec_u2_body3 {Γ : List VExpr} {kP rP : VExpr}
    (_hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP) :
    Thm envM Γ (liftT (lit 2) (appE (liftT (lit 1) (liftT (lit 6) rP zero) zero) (bvarE zero)) zero =ₒ
      appE (liftT (lit 9) rP zero) (bvarE (lit 2))) := by
  orw_ [liftT_appE,
    lift_add_lit 1 6 hrP, lift_add_lit 2 7 hrP,
    liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]

/-- Realizability of `Nat.rec.{u}` when `levT u = 2` (Case 4: given polymorphic motive `(kP, rP, cP)`). -/
private theorem ev_rec_u2 {Γ : List VExpr} {Δ v kP rP ls cP : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP) (hls : Tm envM Γ ls) (hcP : Tm envM Γ cP)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode))))
    (hdls : Thm envM Γ (BDeriv natT Δ ls ls natCode))
    (hdcP : Thm envM Γ (BDeriv natT Δ cP cP natCode)) :
    Thm envM Γ (BInhabT Δ (EvT
      (appE (rzPiLargeT (krZeroTyT kP) (appE rP (numT (encExpr Incomplete.zero)))
              (piE (krSuccTyT kP) (piE natCode (appE (liftT (lit 3) kP zero) (bvarE zero))))
              (rzPiLargeT (krSuccTyT kP) (rzSuccTyT kP rP)
                (piE natCode (appE (liftT (lit 3) kP zero) (bvarE zero)))
                (rzPiLargeT natCode rzNatCode (appE (liftT (lit 3) kP zero) (bvarE zero)) (appE (liftT (lit 3) rP zero) (bvarE zero)))))
        (appE (recConstT v) kP))
      (appTT (recCodeTT ls) cP))) := by
  have hval1 := BInhabT_EvalT_rec1 hΔ hls hcP hdls hdcP
  have hrec1 : Thm envM Γ (BDeriv natT Δ (appE (recConstT v) kP) (appE (recConstT v) kP)
      (piE (krZeroTyT kP) (piE (krSuccTyT kP) (piE natCode (appE (liftT (lit 3) kP zero) (bvarE zero)))))) :=
    bcongr_ty (instT_recTy_body' hkP)
      (bapp (BDeriv_rec_constDF hΔ hv hv hle1 (Thm.refl (by otype : Tm envM Γ (levT v)))) hdkP)
  -- Step 1: intro `hz : krZeroTyT kP`, `chz : natCode`, `hEv_z`
  have ⟨h1_ty, h1_rz, h2_ty, h2_rz, hle_tot, hle_uS⟩ := BDeriv_rec_u2_pis hΔ hv hkP hrP hle1 hdkP hdrP
  refine BInhabT_Ev_rzPiLargeT_intro hΔ (krZeroTyTTy hkP) (by otype) (by otype) (by otype) hv (by otype) (by otype) (by otype)
    hle1 hle_tot h1_ty h1_rz h2_ty h2_rz hrec1 (bappTT (BDeriv_recCodeTT_defeq hΔ hls hls hdls) hdcP) hval1 ?_
  -- Context `Δ1 = [hEv_z(0), chz(1), hz(2)] ++ Δ`
  let B1 := EvT (appE (liftT (lit 2) (appE rP (numT (encExpr Incomplete.zero))) zero) (bvarE (lit 1))) (bvarE zero)
  let Δ1 := S (pair B1 (S (pair natCode (S (pair (krZeroTyT kP) Δ)))))
  have hctx1 := CtxExtRel_cons3 hΔ (krZeroTyTTy hkP) natCodeTy (by otype : Tm envM Γ B1)
  have hls1 := bcongr_ty lift3_natCode (bweak_ext hctx1 hdls)
  have hcP1 := bcongr_ty lift3_natCode (bweak_ext hctx1 hdcP)
  have hchz1 : Thm envM Γ (BDeriv natT Δ1 (bvarE (lit 1)) (bvarE (lit 1)) natCode) :=
    bvar_nat1 (S (pair (krZeroTyT kP) Δ)) B1 (STy (pairTy (krZeroTyTTy hkP) hΔ)) (by otype)
  have hval2 := BInhabT_EvalT_rec2 (by otype) (by otype) (by otype) (bvarETy (litTy 1)) hls1 hcP1 hchz1
  have ⟨hdkP1, hdrP1, hdhz1, hrec2⟩ := BDeriv_rec_u2_step1 hΔ hv hkP hrP hle1 hdkP hdrP
  have hke1 : Thm envM Γ (liftT (lit 3) (appE (recConstT v) kP) zero =ₒ appE (recConstT v) (liftT (lit 3) kP zero)) := by
    orw_ [liftT_appE, liftT_recConstT]
  orw_ [hke1, liftT_appTT, liftT_recCodeTT (litTy 3) hls Obj.zeroTy, liftT_rec_u2_body1 hkP hrP]
  -- Step 2: intro `hs : krSuccTy0T (lift 3 kP 0)`, `chs : natCode`, `hEv_s`
  have ⟨h2a_ty, h2a_rz, h2b_ty, h2b_rz⟩ := BDeriv_rec_u2_pis2 (by otype) hv (by otype) (by otype) hle1 hdkP1 hdrP1
  refine BInhabT_Ev_rzPiLargeT_intro (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hle_uS (le1T_imax_of_le1 lvl1CodeTy hv le1T_lvl1 hle1) h2a_ty h2a_rz h2b_ty h2b_rz hrec2
    (bappTT (bappTT (BDeriv_recCodeTT_defeq (by otype) (by otype) (by otype) hls1) hcP1) hchz1)
    hval2 ?_
  -- Context `Δ2 = [hEv_s(0), chs(1), hs(2)] ++ Δ1` (total +6 above `Δ`)
  let B2 := EvT (appE (liftT (lit 2) (rzSuccTy0T (liftT (lit 3) kP zero) (liftT (lit 3) rP zero)) zero) (bvarE (lit 1))) (bvarE zero)
  let Δ2 := S (pair B2 (S (pair natCode (S (pair (krSuccTy0T (liftT (lit 3) kP zero)) Δ1)))))
  have hctx2 := CtxExtRel_cons3 (by otype : Tm envM Γ Δ1) (by otype : Tm envM Γ (krSuccTy0T (liftT (lit 3) kP zero))) natCodeTy (by otype : Tm envM Γ B2)
  have hls2 := bcongr_ty lift3_natCode (bcongr_lr (lift6_eq_lift33 hls) (lift6_eq_lift33 hls) (bweak_ext hctx2 hls1))
  have hcP2 := bcongr_ty lift3_natCode (bcongr_lr (lift6_eq_lift33 hcP) (lift6_eq_lift33 hcP) (bweak_ext hctx2 hcP1))
  have hchz2 : Thm envM Γ (BDeriv natT Δ2 (bvarE (lit 4)) (bvarE (lit 4)) natCode) := by
    have hw := bweak_ext hctx2 hchz1
    have hl : Thm envM Γ (liftT (lit 3) (bvarE (lit 1)) zero =ₒ bvarE (lit 4)) := by
      orw_ [liftT_bvarE_ge (litTy 3) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 3 1]
    exact bcongr_ty lift3_natCode (bcongr_lr hl hl hw)
  have hchs2 : Thm envM Γ (BDeriv natT Δ2 (bvarE (lit 1)) (bvarE (lit 1)) natCode) :=
    bvar_nat1 (S (pair (krSuccTy0T (liftT (lit 3) kP zero)) Δ1)) B2 (by otype) (by otype)
  have hval3 := BInhabT_EvalT_rec3 (by otype) (by otype) (by otype) (bvarETy (litTy 4)) (bvarETy (litTy 1)) hls2 hcP2 hchz2 hchs2
  have ⟨hdkP2, hdrP2, hdhz2, hdhs2, hrec3⟩ := BDeriv_rec_u2_step2 hΔ hv hkP hrP hle1 hdkP hdrP
  have hke2 : Thm envM Γ (liftT (lit 3) (appE (appE (recConstT v) (liftT (lit 3) kP zero)) (bvarE (lit 2))) zero =ₒ
      appE (appE (recConstT v) (liftT (lit 6) kP zero)) (bvarE (lit 5))) := by
    orw_ [liftT_appE, liftT_appE, liftT_recConstT, lift6_eq_lift33 hkP,
      liftT_bvarE_ge (litTy 3) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 3 2]
  orw_ [hke2, liftT_appTT, liftT_appTT,
    liftT_recCodeTT, lift6_eq_lift33 hls, lift6_eq_lift33 hcP,
    liftT_bvarE_ge (litTy 3) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 3 1, liftT_rec_u2_body2 hkP hrP]
  -- Step 3: intro `n : natCode`, `cn : natCode`, `hEv_n` and call `BInhabT_rec_u2_body`!
  have ⟨h3a_ty, h3a_rz⟩ := BDeriv_rec_u2_pis3 (by otype) hv (by otype) (by otype) hle1 hdkP2 hdrP2
  refine BInhabT_Ev_rzPiLargeT_intro (by otype) natCodeTy rzNatCodeTy (by otype) (by otype) lvl1CodeTy hv (by otype) (by otype)
    le1T_lvl1 hle1 (BDeriv_natCode_ty (by otype)) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty (by otype))) h3a_ty h3a_rz hrec3
    (bappTT (bappTT (bappTT (BDeriv_recCodeTT_defeq (by otype) (by otype) (by otype) hls2) hcP2) hchz2) hchs2)
    hval3 ?_
  -- Context `Δ3 = [hEv_n(0), cn(1), n(2)] ++ Δ2` (total +9 above `Δ`: `hs=5, chs=4, hz=8, chz=7`)
  let B3 := EvT (appE (liftT (lit 2) rzNatCode zero) (bvarE (lit 1))) (bvarE zero)
  let Δ3 := S (pair B3 (S (pair natCode (S (pair natCode Δ2)))))
  have hctx3 := CtxExtRel_cons3 (by otype : Tm envM Γ Δ2) natCodeTy natCodeTy (by otype : Tm envM Γ B3)
  have hls3 := bcongr_ty lift3_natCode (bcongr_lr (lift9_eq_lift36 hls) (lift9_eq_lift36 hls) (bweak_ext hctx3 hls2))
  have hcP3 := bcongr_ty lift3_natCode (bcongr_lr (lift9_eq_lift36 hcP) (lift9_eq_lift36 hcP) (bweak_ext hctx3 hcP2))
  have hchz3 : Thm envM Γ (BDeriv natT Δ3 (bvarE (lit 7)) (bvarE (lit 7)) natCode) := by
    have hw := bweak_ext hctx3 hchz2
    have hl : Thm envM Γ (liftT (lit 3) (bvarE (lit 4)) zero =ₒ bvarE (lit 7)) := by
      orw_ [liftT_bvarE_ge (litTy 3) (litTy 4) Obj.zeroTy (zero_le (litTy 4)), add_lit 3 4]
    exact bcongr_ty lift3_natCode (bcongr_lr hl hl hw)
  have hchs3 : Thm envM Γ (BDeriv natT Δ3 (bvarE (lit 4)) (bvarE (lit 4)) natCode) := by
    have hw := bweak_ext hctx3 hchs2
    have hl : Thm envM Γ (liftT (lit 3) (bvarE (lit 1)) zero =ₒ bvarE (lit 4)) := by
      orw_ [liftT_bvarE_ge (litTy 3) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 3 1]
    exact bcongr_ty lift3_natCode (bcongr_lr hl hl hw)
  have hn3 : Thm envM Γ (BDeriv natT Δ3 (bvarE (lit 2)) (bvarE (lit 2)) natCode) :=
    bvar_nat2 Δ2 B3 natCode (by otype) (by otype) natCodeTy
  have hcn3 : Thm envM Γ (BDeriv natT Δ3 (bvarE (lit 1)) (bvarE (lit 1)) natCode) :=
    bvar_nat1 (S (pair natCode Δ2)) B3 (by otype) (by otype)
  have ⟨hdkP3, hdrP3, hdhz3, hdhs3, hBase3, hStep3, hN3⟩ := BDeriv_rec_u2_step3 hΔ hv hkP hrP hle1 hdkP hdrP
  have hke3 : Thm envM Γ (liftT (lit 3) (appE (appE (appE (recConstT v) (liftT (lit 6) kP zero)) (bvarE (lit 5))) (bvarE (lit 2))) zero =ₒ
      appE (appE (appE (recConstT v) (liftT (lit 9) kP zero)) (bvarE (lit 8))) (bvarE (lit 5))) := by
    orw_ [liftT_appE, liftT_appE, liftT_appE, liftT_recConstT, lift9_eq_lift36 hkP,
      liftT_bvarE_ge (litTy 3) (litTy 5) Obj.zeroTy (zero_le (litTy 5)), add_lit 3 5,
      liftT_bvarE_ge (litTy 3) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 3 2]
  orw_ [hke3, liftT_appTT, liftT_appTT,
    liftT_appTT, liftT_recCodeTT,
    lift9_eq_lift36 hls, lift9_eq_lift36 hcP, liftT_bvarE_ge (litTy 3) (litTy 4) Obj.zeroTy (zero_le (litTy 4)), add_lit 3 4,
    liftT_bvarE_ge (litTy 3) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 3 1, liftT_rec_u2_body3 hkP hrP]
  exact BInhabT_rec_u2_body (by otype) hv (by otype) (by otype) (bvarETy (litTy 8)) (bvarETy (litTy 5)) (bvarETy (litTy 2))
    (by otype) (by otype) (bvarETy (litTy 7)) (bvarETy (litTy 4)) (bvarETy (litTy 1))
    hle1 hdkP3 hdrP3 hdhz3 hdhs3 hn3 hls3 hcP3 hchz3 hchs3 hcn3 hBase3 hStep3 hN3

theorem ev_rule_constDF {Γ : List VExpr} {c g e1 e2 A : VExpr}
    (hc : Tm envM Γ c) (hg : Tm envM Γ g) (he1 : Tm envM Γ e1) (he2 : Tm envM Γ e2) (hA : Tm envM Γ A)
    (htag : Thm envM Γ (mod 16 c =ₒ lit 4))
    (hcert : Thm envM Γ (certT natT (fun _ => true) c =ₒ zero))
    (hleaf : Thm envM Γ (leafT c =ₒ zero))
    (hj : Thm envM Γ (jT c =ₒ judgT g e1 e2 A)) :
    Thm envM Γ (evSoundP g e1 e2 A) := by
  refine nat_constDF_elim hc hg he1 he2 hA (evSoundPTy hg he1 he2 hA) htag hcert hleaf hj ?_ ?_ ?_ ?_
  · -- Nat.rec.{l1} ≡ Nat.rec.{l2} : recTyT l1
    intro Δ' k l1 l2 hl1 hl2 hle1 hlev_eq he1' he2' hA' _ wkT _
    have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
    rw [evSoundP_liftN]; unfold evSoundP
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
    olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
    olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq; olift_c hlev_eq
    olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
    olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
    olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
    orw_ [he1', he2', hA', parSubT_recConstT,
      parSubT_recConstT, parSubT_recTyT (by otype) (by otype) (by otype)]
    let Γc := (fun {Γ} (_ : Thm envM Γ _) => Γ) henv
    have ev := unpackEvEnv (by otype : Tm envM Γc (.bvar 6)) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
    have hside : ∀ {l : VExpr}, Tm envM Γc l → Thm envM Γc (levT l =ₒ levT l1.lift.lift.lift.lift.lift.lift.lift) →
        Thm envM Γc (EvCasesOK (.bvar 6) (recConstT l) (recTyT l1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2) (subCodeT (.bvar 1) zero (litT (recConstT l)))) := by
      intro l hl hleq
      have hnc := ev.hnc
      dsimp only [Γc] at hle1 hnc hleq hl ⊢
      refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle1) ?_ ?_
      · -- `levT l1 = 1` (Case 1)
        intro h1
        olift_c hnc; onorm_c at h1 ⊢
        have hf1 := (flevelT_rec_parts_u1 (by otype) (by otype : Tm envM _ (stγ (.bvar 3))) h1).1
        unfold EvCasesOK EvCasesSmallOK
        refine Thm.conjI (by otype) (by otype) ?_ ?_
        refine Thm.conjI (by otype) (by otype) ?_ ?_
        · ointro_c _h; olift_c h1; olift_c hnc
          let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) _h
          have hΔ1 : Tm envM Γ1 (.bvar 8) := by otype
          have hρ1 : Tm envM Γ1 (.bvar 3) := by otype
          have hl1' : Tm envM Γ1 l.lift.lift := weakNat (weakNat hl)
          have hls1 : Tm envM Γ1 (S (pair l.lift.lift zero)) := STy (pairTy hl1' Obj.zeroTy)
          have hrc1 : Tm envM Γ1 (recConstT l.lift.lift) := recConstTTy hl1'
          have hkr := (krT_rec_parts_u1 (by otype) (by otype : Tm envM Γ1 (.bvar 4)) h1).1
          orw_ [hkr]
          have heq1 := BInhabT_subCodeT_const hΔ1 hρ1 (numTTy (encName ``Nat.rec)) hls1 Obj.zeroTy hnc
          unfold constE at heq1
          have hd_ls := BDeriv_litT_ty hΔ1 hls1
          have hd_rc := BDeriv_recCodeTT_defeq hΔ1 (litTTy hls1) (litTTy hls1) hd_ls
          have hd_lit := BDeriv_litT_ty hΔ1 hrc1
          have hd_sub := BDeriv_subCodeT_ty hΔ1 hρ1 Obj.zeroTy (litTTy hrc1) hnc hd_lit
          have heq2 := BInhabT_EqNT_symm hΔ1 (by otype) (by otype) hd_rc hd_lit (BInhabT_litT_recCode hΔ1 hls1)
          have hrec_ev := ev_rec_u1 hΔ1 (litTTy hls1) hd_ls (BInhabT_EvalT_const_recCode hΔ1 hls1)
          have heq_tot := BInhabT_EqNT_trans hΔ1 (by otype) (by otype) (by otype) hd_rc hd_lit hd_sub
            (BInhabT_EqNT_symm hΔ1 (by otype) (by otype) hd_lit hd_rc heq2)
            (BInhabT_EqNT_symm hΔ1 (by otype) (by otype) hd_sub hd_lit heq1)
          exact BInhabT_Ev_congr hΔ1 kRec_u1Ty (by otype) (by otype) (BDeriv_kRec_u1_ty hΔ1) hd_rc hd_sub heq_tot hrec_ev
        · ointro_c hf2; ointro_c _h; olift_c hf1; olift_c hf1; olift_c hf2; orw_ [hf1] at hf2
          exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype)
        · ointro_c hf2; ointro_c _h; olift_c hf1; olift_c hf1; olift_c hf2; orw_ [hf1] at hf2
          exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype)
      · -- `levT l1 = 2` (Case 4)
        intro h2
        olift_c hnc; onorm_c at h2 ⊢; olift_c hleq; olift_c hle1
        have hcb := Case4BaseT_recTyT (by otype) hle1 h2
        have hfl_lg := Case4BaseT_flevel2_isLarge_pos (by otype) (by otype : Tm envM _ (stγ (.bvar 3))) hcb
        have hflA := Thm.conjE1 (by otype) (by otype) hfl_lg
        have hlgA := Thm.conjE2 (by otype) (by otype) hfl_lg
        let Γ20 := (fun {Γ} (_ : Thm envM Γ _) => Γ) h2
        have hl2 : Thm envM Γ20 (levT l.lift =ₒ lit 2) := by orw_ [hleq]; exact h2
        dsimp only [Γ20] at hl2
        unfold EvCasesOK EvCasesSmallOK
        refine Thm.conjI (by otype) (by otype)
          (Thm.conjI (by otype) (by otype)
            (by ointro_c hf1; olift_c hflA; orw_ [hflA] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype))
            (by ointro_c _h; ointro_c hsm; olift_c hlgA; olift_c hlgA; orw_ [hsm] at hlgA; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlgA) (by otype))) ?_
        ointro_c _h; ointro_c _h
        olift_c h2; olift_c h2; olift_c hl2; olift_c hl2; olift_c hcb; olift_c hcb; olift_c hnc; olift_c hnc
        unfold EvCase4OK
        ointro_c; ointro_c; ointro_c; ointro_c hpre; ointro_c hch'; ointro_c
        olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2
        olift_c hl2; olift_c hl2; olift_c hl2; olift_c hl2; olift_c hl2; olift_c hl2
        olift_c hcb; olift_c hcb; olift_c hcb; olift_c hcb; olift_c hcb; olift_c hcb
        olift_c hnc; olift_c hnc; olift_c hnc; olift_c hnc; olift_c hnc; olift_c hnc
        olift_c hpre; olift_c hpre; olift_c hch'
        let Γ21 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hch'
        have hctx := PrefixLiftRel_to_CtxExtRel (by otype) (by otype) (by otype) (by otype) (by otype) hpre
        have hnc' := CtxNatCodeT_weak_CtxExtRel (by otype) (by otype) (by otype) (by otype) hctx hnc
        have hcb' : Thm envM Γ21 (Case4BaseT (liftT (.bvar 5) (recTyT l1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) =ₒ zero) := by
          orw_ [liftT_recTyT]; exact hcb
        have hsp21 : Tm envM Γ21 (.bvar 0) := by otype
        have hΔ21 : Tm envM Γ21 (.bvar 4) := by otype
        have hst21 : Tm envM Γ21 (.bvar 3) := by otype
        have hA21 : Tm envM Γ21 (liftT (.bvar 5) (recTyT l1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) := by otype
        have hl21 : Tm envM Γ21 l.lift.lift.lift.lift.lift.lift.lift.lift.lift :=
          weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hl))))))))
        have hke21 : Tm envM Γ21 (liftT (.bvar 5) (krT (recConstT l.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 11)) zero) := by
          have : Tm envM Γ21 (recConstT l.lift.lift.lift.lift.lift.lift.lift.lift.lift) := by unfold recConstT; otype
          otype
        have hc21 : Tm envM Γ21 (liftT (.bvar 5) (subCodeT (.bvar 10) zero (litT (recConstT l.lift.lift.lift.lift.lift.lift.lift.lift.lift))) zero) := by
          have : Tm envM Γ21 (recConstT l.lift.lift.lift.lift.lift.lift.lift.lift.lift) := by unfold recConstT; otype
          otype
        refine (Thm.iffE2 (by otype) (by otype) (EvCase4At_unfold hsp21 hΔ21 hst21 hA21 hke21 hc21)).mp ?_
        refine Thm.conjI (by otype) (by otype) ?_ ?_
        · -- `sp = 0`
          ointro_c _h; ointro_c _h; ointro_c; ointro_c; ointro_c hvm
          dsimp only [Γ21] at hvm ⊢
          olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2
          olift_c hl2; olift_c hl2; olift_c hl2; olift_c hl2; olift_c hl2
          olift_c hcb; olift_c hcb; olift_c hcb; olift_c hcb; olift_c hcb
          olift_c hnc'; olift_c hnc'; olift_c hnc'; olift_c hnc'; olift_c hnc'
          orw_ [liftT_recTyT] at hvm
          orw_ [liftT_recTyT]
          have hvm' := ValidMotive_elim hvm
          have hPns := Thm.conjE1 (by otype) (by otype) hvm'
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
          ointro_c _h2b
          olift_c h2; olift_c hl2; olift_c hcb; olift_c hnc'; olift_c hPfl; olift_c hPok; olift_c hdcP; olift_c hPac
          let Γ22 := (fun {Γ} (_ : Thm envM Γ _) => Γ) _h2b
          let u22 := (fun {u} (_ : Thm envM Γ22 (levT u =ₒ lit 2)) => u) h2
          let l15 := (fun {u} (_ : Thm envM Γ22 (levT u =ₒ lit 2)) => u) hl2
          have hu22 : Tm envM Γ22 u22 := by dsimp only [u22]; otype
          have hl15 : Tm envM Γ22 l15 := by
            dsimp only [l15]
            exact weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hl))))))))))))))
          have hD_eq : Thm envM Γ22 (fst (Obj.div 7 (recTyT u22)) =ₒ motiveTyT u22) := by
            unfold recTyT; exact fst_div7_pi (motiveTyT_ty hu22) (by otype)
          have hD_fl3 : Thm envM Γ22 (flevelT (fst (Obj.div 7 (recTyT u22))) (stγ (.bvar 9)) =ₒ lit 3) := by
            orw_ [hD_eq]; exact flevelT_motiveTyT_u2 hu22 (by otype) h2
          have hk3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hPok)))).mp hD_fl3
          unfold KrCase3OK at hk3
          have hvl := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk3)
          have hkrP_raw := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk3)))
          have hrzP_raw := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk3)))
          have hst22 : Tm envM Γ22 (.bvar 9) := by otype
          have hP22 : Tm envM Γ22 (.bvar 3) := by otype
          have hv22 : Tm envM Γ22 (krLevelT (.bvar 3) (.bvar 9)) := by otype
          have hkP22 : Tm envM Γ22 (krT (.bvar 3) (.bvar 9)) := by otype
          have hrP22 : Tm envM Γ22 (rzT (.bvar 3) (.bvar 9)) := by otype
          have hdkP : Thm envM Γ22 (BDeriv natT (.bvar 10) (krT (.bvar 3) (.bvar 9)) (krT (.bvar 3) (.bvar 9))
              (motiveTyT (krLevelT (.bvar 3) (.bvar 9)))) :=
            bcongr_ty (by orw_ [hD_eq, krT_motiveTyT_u2 hu22 hst22 h2, instL1T_motiveTyT_param0]) hkrP_raw
          have hdrP : Thm envM Γ22 (BDeriv natT (.bvar 10) (rzT (.bvar 3) (.bvar 9)) (rzT (.bvar 3) (.bvar 9))
              (piE natCode (piE (appE (liftT (lit 1) (krT (.bvar 3) (.bvar 9)) zero) (bvarE zero)) predTyCode))) :=
            bcongr_ty (by orw_ [hD_eq]; exact rzFamTyT_motiveTyT hu22 hst22 hkP22) hrzP_raw
          have hkr_rc : Thm envM Γ22 (krT (recConstT l15) (.bvar 17) =ₒ recConstT param0Code) := by
            have hflr := flevelT_recConstT_u2 hl15 (stγTy (by otype : Tm envM Γ22 (.bvar 17))) hl2
            unfold recConstT at hflr ⊢
            have hkc : Thm envM Γ22 (tagT 7 2 (pair (numT (encName ``Nat.rec)) (S (pair l15 zero))) =ₒ
                constE (numT (encName ``Nat.rec)) (S (pair l15 zero))) := by unfold constE; orefl
            orw_ [hkc, krT_const, ← hkc, hflr]; rw [show lit 1 = S zero from rfl]
            orw_ [ifzT_succ, eqzT_eq_zero_of_eq (numTTy (encName ``Nat.rec)) (numTTy (encName ``Nat.rec)) (Thm.refl (numTTy (encName ``Nat.rec))), ifzT_zero]; unfold recConstT; orefl
          have hrz_body := (rzT_rec_parts_u2 hP22 hst22 hPfl hPac).1
          have hinst_B := instT_recTy_body hu22 hP22
          orw_ [hkr_rc, liftT_recConstT, instL1T_recConstT_param0, hinst_B, hrz_body]
          have hΔ22 : Tm envM Γ22 (.bvar 10) := by otype
          have hls22 : Tm envM Γ22 (S (pair l15 zero)) := STy (pairTy hl15 Obj.zeroTy)
          have hrc22 : Tm envM Γ22 (recConstT l15) := recConstTTy hl15
          have hd_ls22 := BDeriv_litT_ty hΔ22 hls22
          have hcPT : Tm envM Γ22 (.bvar 2) := by otype
          have hrec_ev := ev_rec_u2 hΔ22 hv22 hkP22 hrP22 (litTTy hls22) hcPT hvl hdkP hdrP hd_ls22 hdcP
          -- Transport `appTT (recCodeTT (litT (S (pair l 0)))) cP` to `appTT (lift m (subCodeT ρ 0 (litT (recConstT l))) 0) cP` via `BInhabT_Ev_congr`!
          have heq_sub := BInhabT_subCodeT_const hΔ22 (by otype) (numTTy (encName ``Nat.rec)) hls22 Obj.zeroTy hnc'
          unfold constE at heq_sub
          orw_ [← liftT_subCodeT_litT] at heq_sub
          have heq_rc := BInhabT_litT_recCode hΔ22 hls22
          have hd_rc := BDeriv_recCodeTT_defeq hΔ22 (litTTy hls22) (litTTy hls22) hd_ls22
          have hd_lit := BDeriv_litT_ty hΔ22 hrc22
          have hd_sub := BDeriv_subCodeT_ty hΔ22 (by otype) Obj.zeroTy (litTTy hrc22) hnc' hd_lit
          orw_ [← liftT_subCodeT_litT] at hd_sub
          have hrcT : Tm envM Γ22 (recCodeTT (litT (S (pair l15 zero)))) := by otype
          have hsubT : Tm envM Γ22 (liftT (.bvar 11) (subCodeT (.bvar 16) zero (litT (recConstT l15))) zero) := by otype
          have heq_f := BInhabT_EqNT_trans hΔ22 hrcT (litTTy hrc22) hsubT hd_rc hd_lit hd_sub
            heq_rc (BInhabT_EqNT_symm hΔ22 hsubT (litTTy hrc22) hd_sub hd_lit heq_sub)
          have heq_app := BInhabT_EqNT_appTT_congr hΔ22 hrcT hsubT hcPT hcPT
            hd_rc hd_sub hdcP hdcP heq_f (BInhabT_EqNT_refl hΔ22 hcPT hdcP)
          exact BInhabT_Ev_congr hΔ22 (by otype) (appTTTy hrcT hcPT) (appTTTy hsubT hcPT)
            (BDeriv_rz_rec_app_ty hΔ22 hv22 hkP22 hrP22 hvl hdkP hdrP)
            (bappTT hd_rc hdcP) (bappTT hd_sub hdcP)
            heq_app hrec_ev
        · -- `sp = S ...` vacuous because `Case4BaseT = 0`!
          ointro_c; ointro_c; ointro_c; ointro_c _h; ointro_c _h; ointro_c hnc4; ointro_c _h
          olift_c hcb'; olift_c hcb'; olift_c hcb'; olift_c hcb'; olift_c hcb'; olift_c hcb'; olift_c hcb'; olift_c hnc4
          exact Thm.exfalso (hnc4.mp hcb') (by otype)
    exact Thm.conjI (by otype) (by otype) (hside (by otype) (Thm.refl (by otype))) (hside (by otype) (osymmM hlev_eq))
  · -- Nat.succ
    intro Δ' k he1' he2' hA' _ wkT _
    have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
    rw [evSoundP_liftN]; unfold evSoundP
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
    olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
    olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
    olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
    orw_ [he1', he2', hA',
      parSubT_closed_expr Incomplete.succ (by simp [Incomplete.succ, VExpr.ClosedN]),
      parSubT_closed_expr (.forallE nat nat) (by simp [nat, VExpr.ClosedN])]
    let Γc := (fun {Γ} (_ : Thm envM Γ _) => Γ) henv
    have ev := unpackEvEnv (by otype : Tm envM Γc (.bvar 6)) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
    have hflA := flevelT_natToNat_c (by otype : Tm envM Γc (stγ (.bvar 2)))
    have hsmA := isLargeT_natToNat_c (by otype : Tm envM Γc (stγ (.bvar 2)))
    have hkr_s : Thm envM Γc (krT (numT (encExpr Incomplete.succ)) (.bvar 2) =ₒ numT (encExpr Incomplete.succ)) :=
      krT_succ_c (by otype)
    have hrz_A : Thm envM Γc (rzT (numT (encExpr (.forallE nat nat))) (.bvar 2) =ₒ rzPiLargeT natCode rzNatCode natCode rzNatCode) := by
      have hp : Thm envM Γc (numT (encExpr (.forallE nat nat)) =ₒ piE (numT (encExpr nat)) (numT (encExpr nat))) := by
        unfold piE; exact numT_enc_forallE nat nat
      orw_ [hp, rzT_pi, flevelT_nat_c, lit_sub 2 1,
        flevelT_nat_c, lit_sub 2 1, krT_nat_c, rzT_nat_c, krT_nat_c, rzT_nat_c]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
    have hside : Thm envM Γc (EvCasesOK (.bvar 6) (numT (encExpr Incomplete.succ)) (numT (encExpr (.forallE nat nat))) (.bvar 2)
        (subCodeT (.bvar 1) zero (litT (numT (encExpr Incomplete.succ))))) := by
      have hnc := ev.hnc
      unfold EvCasesOK EvCasesSmallOK
      dsimp only [Γc] at hflA hsmA hkr_s hrz_A hnc ⊢
      refine Thm.conjI (by otype) (by otype) ?_
        (by ointro_c _h; ointro_c hlg; olift_c hsmA; olift_c hsmA; orw_ [hsmA] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
      refine Thm.conjI (by otype) (by otype)
        (by ointro_c hf1; olift_c hflA; orw_ [hflA] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype)) ?_
      ointro_c _h1; ointro_c _h2; olift_c hkr_s; olift_c hkr_s; olift_c hrz_A; olift_c hrz_A; olift_c hnc; olift_c hnc
      orw_ [hkr_s, hrz_A]
      let Γs := (fun {Γ} (_ : Thm envM Γ _) => Γ) _h2
      have hΔs : Tm envM Γs (.bvar 8) := by otype
      have hρs : Tm envM Γs (.bvar 3) := by otype
      have hsc_ev := BInhabT_Ev_rzNat_succ_fn hΔs
      have heq_s : Thm envM Γs (numT (encExpr Incomplete.succ) =ₒ constE (numT (encName ``Nat.succ)) (numT (encList encLevel []))) := by
        unfold Incomplete.succ; exact numT_enc_const ``Nat.succ []
      have heq_sub := BInhabT_subCodeT_const hΔs hρs (numTTy (encName ``Nat.succ)) (numTTy (encList encLevel [])) Obj.zeroTy hnc
      orw_ [← heq_s] at heq_sub
      have hsc_eq : encExpr Incomplete.succ = succCode := rfl
      rw [hsc_eq] at heq_sub ⊢
      have hlit_s : Tm envM Γs (litT (numT succCode)) := litTTy (numTTy succCode)
      have hsub_s : Tm envM Γs (subCodeT (.bvar 3) zero (litT (numT succCode))) := subCodeTTy hρs Obj.zeroTy hlit_s
      have hd_lit := BDeriv_litT_ty hΔs (numTTy succCode)
      have hd_sub := BDeriv_subCodeT_ty hΔs hρs Obj.zeroTy hlit_s hnc hd_lit
      exact BInhabT_Ev_congr hΔs (by otype) hlit_s hsub_s (BDeriv_rzNat_succ_app_ty hΔs) hd_lit hd_sub
        (BInhabT_EqNT_symm hΔs hsub_s hlit_s hd_sub hd_lit heq_sub) hsc_ev
    exact Thm.conjI (by otype) (by otype) hside hside
  · -- Nat.zero
    intro Δ' k he1' he2' hA' _ wkT _
    have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
    rw [evSoundP_liftN]; unfold evSoundP
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
    olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
    olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
    olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
    orw_ [he1', he2', hA',
      parSubT_closed_expr Incomplete.zero (by simp [Incomplete.zero, VExpr.ClosedN]),
      parSubT_closed_expr nat (by simp [nat, VExpr.ClosedN])]
    let Γc := (fun {Γ} (_ : Thm envM Γ _) => Γ) henv
    have ev := unpackEvEnv (by otype : Tm envM Γc (.bvar 6)) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
    have hflA := flevelT_nat_c (by otype : Tm envM Γc (stγ (.bvar 2)))
    have hsmA := isLargeT_nat_c (by otype : Tm envM Γc (stγ (.bvar 2)))
    have hkr_z : Thm envM Γc (krT (numT (encExpr Incomplete.zero)) (.bvar 2) =ₒ numT (encExpr Incomplete.zero)) :=
      krT_zero_c (by otype)
    have hrz_A : Thm envM Γc (rzT (numT (encExpr nat)) (.bvar 2) =ₒ rzNatCode) :=
      rzT_nat_c (by otype)
    have hside : Thm envM Γc (EvCasesOK (.bvar 6) (numT (encExpr Incomplete.zero)) (numT (encExpr nat)) (.bvar 2)
        (subCodeT (.bvar 1) zero (litT (numT (encExpr Incomplete.zero))))) := by
      have hnc := ev.hnc
      unfold EvCasesOK EvCasesSmallOK
      dsimp only [Γc] at hflA hsmA hkr_z hrz_A hnc ⊢
      refine Thm.conjI (by otype) (by otype) ?_
        (by ointro_c _h; ointro_c hlg; olift_c hsmA; olift_c hsmA; orw_ [hsmA] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
      refine Thm.conjI (by otype) (by otype)
        (by ointro_c hf1; olift_c hflA; orw_ [hflA] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype)) ?_
      ointro_c _h1; ointro_c _h2; olift_c hkr_z; olift_c hkr_z; olift_c hrz_A; olift_c hrz_A; olift_c hnc; olift_c hnc
      orw_ [hkr_z, hrz_A]
      let Γz := (fun {Γ} (_ : Thm envM Γ _) => Γ) _h2
      have hΔz : Tm envM Γz (.bvar 8) := by otype
      have hρz : Tm envM Γz (.bvar 3) := by otype
      have hz_ev := BInhabT_Ev_rzNat_zero hΔz
      have heq_z : Thm envM Γz (numT (encExpr Incomplete.zero) =ₒ constE (numT (encName ``Nat.zero)) (numT (encList encLevel []))) := by
        unfold Incomplete.zero; exact numT_enc_const ``Nat.zero []
      have heq_sub := BInhabT_subCodeT_const hΔz hρz (numTTy (encName ``Nat.zero)) (numTTy (encList encLevel [])) Obj.zeroTy hnc
      orw_ [← heq_z] at heq_sub
      have hz_eq : encExpr Incomplete.zero = zeroCode := rfl
      rw [hz_eq] at heq_sub ⊢
      have hlit_z : Tm envM Γz (litT (numT zeroCode)) := litTTy (numTTy zeroCode)
      have hsub_z : Tm envM Γz (subCodeT (.bvar 3) zero (litT (numT zeroCode))) := subCodeTTy hρz Obj.zeroTy hlit_z
      have hd_lit := BDeriv_litT_ty hΔz (numTTy zeroCode)
      have hd_sub := BDeriv_subCodeT_ty hΔz hρz Obj.zeroTy hlit_z hnc hd_lit
      have hd_rz0 : Thm envM Γz (BDeriv natT (.bvar 8) (appE rzNatCode (numT zeroCode)) (appE rzNatCode (numT zeroCode)) predTyCode) :=
        bcongr_ty (instT_predTyCode (numTTy zeroCode) Obj.zeroTy)
          (bapp (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty hΔz)) (BDeriv_zero_ty hΔz))
      exact BInhabT_Ev_congr hΔz (appETy rzNatCodeTy (numTTy zeroCode)) hlit_z hsub_z hd_rz0 hd_lit hd_sub
        (BInhabT_EqNT_symm hΔz hsub_z hlit_z hd_sub hd_lit heq_sub) hz_ev
    exact Thm.conjI (by otype) (by otype) hside hside
  · -- Nat : Sort 1 (`flevel = 3`, vacuous!)
    intro Δ' k he1' he2' hA' _ wkT _
    have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
    rw [evSoundP_liftN]; unfold evSoundP
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
    olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
    olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
    olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
    orw_ [he1', he2', hA',
      parSubT_closed_expr nat (by simp [nat, VExpr.ClosedN]),
      parSubT_closed_expr (.sort (.succ .zero)) (by simp [VExpr.ClosedN])]
    let Γn := (fun {Γ} (_ : Thm envM Γ _) => Γ) henv
    have hfl3 : Thm envM Γn (flevelT (numT (encExpr (.sort (.succ .zero)))) (stγ (.bvar 2)) =ₒ lit 3) := by
      have h := flevelT_of_expr (env := envM) (Γ := Γn) (.sort (.succ .zero)) [] (by simp [VExpr.ClosedN])
        (by simp [ConstLevelsWF, VLevel.WF]) (by otype : Tm envM Γn (stγ (.bvar 2)))
      simpa [consLits, Friedman.flevel, VLevel.eval] using h
    have hside : Thm envM Γn (EvCasesOK (.bvar 6) (numT (encExpr nat)) (numT (encExpr (.sort (.succ .zero)))) (.bvar 2)
        (subCodeT (.bvar 1) zero (litT (numT (encExpr nat))))) :=
      EvCasesOK_of_flevel_ge3 (by otype : Tm envM Γn (.bvar 6)) (numTTy (encExpr nat)) (numTTy (encExpr (.sort (.succ .zero))))
        (by otype : Tm envM Γn (.bvar 2)) (by otype : Tm envM Γn (subCodeT (.bvar 1) zero (litT (numT (encExpr nat)))))
        (by orw_ [hfl3]; exact le_refl (litTy 3))
    dsimp only [Γn] at hside
    exact Thm.conjI (by otype) (by otype) hside hside

end RealizeRecSec

end Incomplete.RealizeObj
