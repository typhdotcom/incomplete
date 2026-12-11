module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.RealizeEv

/-!
# Core Derivation-Rule Realizability (`RealizeRules`)

Object-level realizability soundness for the core `BDeriv natT` rules:
`bvar`, `symm`, `trans`, `sortDF`, `proofIrrel`, `forallEDF`, `defeqDF`,
`appDF`, `lamDF`, `beta`, and `eta`.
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

section RealizeRulesSec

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

theorem instT_predTyCode {Γ : List VExpr} {a k : VExpr}
    (ha : Tm envM Γ a) (hk : Tm envM Γ k) :
    Thm envM Γ (instT predTyCode a k =ₒ predTyCode) :=
  instT_closed_expr predTy 0 (by simp [predTy, nat, VExpr.ClosedN]) ha hk (zero_le hk)

theorem eqzT_refl {Γ : List VExpr} {a : VExpr} (ha : Tm envM Γ a) :
    Thm envM Γ (eqzT a a =ₒ zero) :=
  eqzT_eq_zero_of_eq ha ha (Thm.refl ha)

noncomputable def evSoundP (g e1 e2 A : VExpr) : VExpr :=
  ∀ₒ Δ, ∀ₒ γ, ∀ₒ θ, ∀ₒ sh, ∀ₒ st, ∀ₒ ρ,
    EvEnvRel Δ g.lift.lift.lift.lift.lift.lift γ θ sh st ρ →ₒ
    EvCasesOK Δ (parSubT θ sh e1.lift.lift.lift.lift.lift.lift) (parSubT θ sh A.lift.lift.lift.lift.lift.lift) st
      (subCodeT ρ zero (litT e1.lift.lift.lift.lift.lift.lift)) ∧ₒ
    EvCasesOK Δ (parSubT θ sh e2.lift.lift.lift.lift.lift.lift) (parSubT θ sh A.lift.lift.lift.lift.lift.lift) st
      (subCodeT ρ zero (litT e2.lift.lift.lift.lift.lift.lift))

@[obj_simp] theorem evSoundP_liftN {g e1 e2 A : VExpr} {m k : Nat} :
    (evSoundP g e1 e2 A).liftN m k = evSoundP (g.liftN m k) (e1.liftN m k) (e2.liftN m k) (A.liftN m k) := by
  have h5 : 5 < k + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h4 : 4 < k + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h3 : 3 < k + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h2 : 2 < k + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  simp only [evSoundP, obj_simp, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, h2, h3, h4, h5, ite_true]

@[obj_simp] theorem evSoundP_inst {g e1 e2 A x : VExpr} {k : Nat} :
    (evSoundP g e1 e2 A).inst x k = evSoundP (g.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k) := by
  have h5 : 5 < k + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h4 : 4 < k + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h3 : 3 < k + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have h2 : 2 < k + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  simp only [evSoundP, obj_simp, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, h2, h3, h4, h5, ite_true]

theorem evSoundPTy {Γ : List VExpr} {g e1 e2 A : VExpr}
    (hg : Tm envM Γ g) (he1 : Tm envM Γ e1) (he2 : Tm envM Γ e2) (hA : Tm envM Γ A) :
    envM.HasType Γ (evSoundP g e1 e2 A) (.sort .zero) := by
  unfold evSoundP; otype

structure EvData {Γ : List VExpr} (Δ g γ θ sh st ρ : VExpr) where
  htf : Thm envM Γ (TypeEnvRelFull Δ g γ θ sh st)
  hnbp : Thm envM Γ (EnvNonBasePos g θ sh st)
  hest : Thm envM Γ (EnvSmallTyOK Δ g θ sh st)
  hnc : Thm envM Γ (CtxNatCodeT Δ ρ)
  hlen : Thm envM Γ (lenListT ρ =ₒ lenListT g)
  hevs : Thm envM Γ (∀ₒ i, ∀ₒ A, lookT g.lift.lift i =ₒ S A →ₒ
    EvCasesOK Δ.lift.lift (nthBvarT i θ.lift.lift sh.lift.lift)
      (parSubT θ.lift.lift sh.lift.lift A) st.lift.lift (nthExprT i ρ.lift.lift zero))
  ed : EnvData (env := envM) (Γ := Γ) Δ g γ θ sh st

theorem unpackEvEnv {Γ : List VExpr} {Δ g γ θ sh st ρ : VExpr}
    (hΔ : Tm envM Γ Δ) (hg : Tm envM Γ g) (hγ : Tm envM Γ γ)
    (hθ : Tm envM Γ θ) (hsh : Tm envM Γ sh) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ)
    (henv : Thm envM Γ (EvEnvRel Δ g γ θ sh st ρ)) :
    EvData (Γ := Γ) Δ g γ θ sh st ρ := by
  unfold EvEnvRel at henv
  have htf := Thm.conjE1 (by otype) (by otype) henv
  have r1 := Thm.conjE2 (by otype) (by otype) henv
  have hnbp := Thm.conjE1 (by otype) (by otype) r1
  have r2 := Thm.conjE2 (by otype) (by otype) r1
  have hest := Thm.conjE1 (by otype) (by otype) r2
  have r3 := Thm.conjE2 (by otype) (by otype) r2
  have hnc := Thm.conjE1 (by otype) (by otype) r3
  have r4 := Thm.conjE2 (by otype) (by otype) r3
  have hlen := Thm.conjE1 (by otype) (by otype) r4
  have hevs := Thm.conjE2 (by otype) (by otype) r4
  exact ⟨htf, hnbp, hest, hnc, hlen, hevs, unpackEnv hΔ hg hγ hθ hsh hst (Thm.conjI (by otype) (by otype) htf hnbp)⟩

theorem EvCasesOK_of_flevel_ge3 {Γ : List VExpr} {Δ e A st c : VExpr}
    (hΔ : Tm envM Γ Δ) (he : Tm envM Γ e) (hA : Tm envM Γ A) (hst : Tm envM Γ st) (hc : Tm envM Γ c)
    (hge3 : Thm envM Γ (lit 3 ≤ₒ flevelT A (stγ st))) :
    Thm envM Γ (EvCasesOK Δ e A st c) := by
  unfold EvCasesOK EvCasesSmallOK
  refine Thm.conjI (by otype) (by otype)
    (Thm.conjI (by otype) (by otype)
      (by ointro_c hf1; olift_c hge3; orw_ [hf1, lit_sub 3 1] at hge3; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 0)).mp hge3) (by otype))
      (by ointro_c hf2; ointro_c _h; olift_c hge3; olift_c hge3; olift_c hf2; orw_ [hf2, lit_sub 3 2] at hge3; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 0)).mp hge3) (by otype)))
    (by ointro_c hf2; ointro_c _h; olift_c hge3; olift_c hge3; olift_c hf2; orw_ [hf2, lit_sub 3 2] at hge3; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 0)).mp hge3) (by otype))

/-! #### 3.1 Simple rules: `bvar`, `sort`, `forallEDF`, `defeqDF`, `proofIrrel`, `refl`, `symm`, `trans` -/

theorem ev_rule_bvar {Γ : List VExpr} {g i A : VExpr}
    (hg : Tm envM Γ g) (hi : Tm envM Γ i) (hA : Tm envM Γ A)
    (hlk : Thm envM Γ (lookT g i =ₒ S A)) :
    Thm envM Γ (evSoundP g (tagT 7 0 i) (tagT 7 0 i) A) := by
  unfold evSoundP
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk
  let Γc := (fun {Γ} (_ : Thm envM Γ _) => Γ) henv
  have ev := unpackEvEnv (by otype : Tm envM Γc (.bvar 6)) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
  have hltρ : Thm envM Γc (i.lift.lift.lift.lift.lift.lift.lift <ₒ lenListT (.bvar 1)) := by
    orw_ [ev.hlen]; exact lookT_lt_lenListT (by otype) (by otype) (by otype) hlk
  have hev_i0 := Thm.allE (Thm.allE ev.hevs (by otype : Tm envM Γc i.lift.lift.lift.lift.lift.lift.lift))
    (by otype : Tm envM Γc A.lift.lift.lift.lift.lift.lift.lift); onorm_c at hev_i0
  have hev_i := hev_i0.mp hlk
  have hest := ev.hest; unfold EnvSmallTyOK at hest
  have hst_i0 := Thm.allE (Thm.allE hest (by otype : Tm envM Γc i.lift.lift.lift.lift.lift.lift.lift))
    (by otype : Tm envM Γc A.lift.lift.lift.lift.lift.lift.lift); onorm_c at hst_i0
  have hst_i := hst_i0.mp hlk
  have hbA := Thm.conjE1 (by otype) (by otype) hst_i
  have hkr_i0 := Thm.allE (Thm.allE ev.ed.hvars (by otype : Tm envM Γc i.lift.lift.lift.lift.lift.lift.lift))
    (by otype : Tm envM Γc A.lift.lift.lift.lift.lift.lift.lift); onorm_c at hkr_i0
  have hkr_i := hkr_i0.mp hlk
  have hpar_bv : Thm envM Γc (parSubT (.bvar 4) (.bvar 3) (tagT 7 0 i.lift.lift.lift.lift.lift.lift.lift) =ₒ
      nthBvarT i.lift.lift.lift.lift.lift.lift.lift (.bvar 4) (.bvar 3)) :=
    parSubT_bvar (by otype : Tm envM Γc (.bvar 4)) (by otype : Tm envM Γc (.bvar 3))
      (by otype : Tm envM Γc i.lift.lift.lift.lift.lift.lift.lift)
  have hc4A : Thm envM Γc (flevelT (parSubT (.bvar 4) (.bvar 3) A.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ lit 2 →ₒ
      zero <ₒ isLargeT (parSubT (.bvar 4) (.bvar 3) A.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) →ₒ
      Case4HeadT (parSubT (.bvar 4) (.bvar 3) A.lift.lift.lift.lift.lift.lift.lift) =ₒ zero) := by
    have hc4 := ev.ed.hc4; have hfv := ev.ed.hfv; have hnsv := ev.ed.hnsv
    dsimp only [Γc] at hlk hc4 hfv hnsv ⊢
    ointro_c hf2; ointro_c hlg
    olift_c hlk; olift_c hlk; olift_c hc4; olift_c hc4; olift_c hfv; olift_c hfv
    olift_c hnsv; olift_c hnsv; olift_c hf2
    orw_ [flevelT_parSubT_st (θ := .bvar 6) (sh := .bvar 5) (γ := .bvar 7) (st := .bvar 4) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hf2
    orw_ [isLargeT_parSubT_st (θ := .bvar 6) (sh := .bvar 5) (γ := .bvar 7) (st := .bvar 4) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])) (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hlg
    have hc4_a := Thm.allE (Thm.allE hc4 (by otype : Tm envM _ i.lift.lift.lift.lift.lift.lift.lift.lift.lift))
      (by otype : Tm envM _ A.lift.lift.lift.lift.lift.lift.lift.lift.lift)
    onorm_c at hc4_a
    have hc4_0 := ((hc4_a.mp hlk).mp hlg).mp hf2
    exact Case4HeadT_parSubT' (θ := .bvar 6) (sh := .bvar 5) hc4_0 (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
  have hi_c : Tm envM Γc i.lift.lift.lift.lift.lift.lift.lift := by otype
  have hdc1 := BDeriv_subCodeT_ty (by otype : Tm envM Γc (.bvar 6)) (by otype : Tm envM Γc (.bvar 1)) Obj.zeroTy
    (litTTy (bvarETy hi_c)) ev.hnc (BDeriv_litT_ty (by otype : Tm envM Γc (.bvar 6)) (bvarETy hi_c))
  have hdc2 := BDeriv_nthExprT_natCode (by otype) (by otype) (by otype) ev.hnc hltρ
  have heq_code : Thm envM Γc (BInhabT (.bvar 6) (EqNT (subCodeT (.bvar 1) zero (litT (bvarE i.lift.lift.lift.lift.lift.lift.lift)))
      (nthExprT i.lift.lift.lift.lift.lift.lift.lift (.bvar 1) zero))) :=
    BInhabT_subCodeT_bvar (by otype) (by otype) (by otype) ev.hnc hltρ
  have hsub := BInhabT_EvalSub_eqN (by otype) (by otype) (by otype) hdc1 hdc2 heq_code
  have hres := BInhabT_EvalSub_EvCasesOK (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hbA hc4A hkr_i hdc1 hdc2 hsub hev_i
  unfold tagT at hpar_bv; rw [lit_zero] at hpar_bv
  orw_ [hpar_bv]; exact Thm.conjI (by otype) (by otype) hres hres

theorem ev_rule_symm {Γ : List VExpr} {g e1 e2 A : VExpr}
    (hg : Tm envM Γ g) (he1 : Tm envM Γ e1) (he2 : Tm envM Γ e2) (hA : Tm envM Γ A)
    (ih : Thm envM Γ (evSoundP g e1 e2 A)) :
    Thm envM Γ (evSoundP g e2 e1 A) := by
  unfold evSoundP at ih ⊢
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih
  have s0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih
    (by otype : Tm envM _ (.bvar 6))) (by otype : Tm envM _ (.bvar 5))) (by otype : Tm envM _ (.bvar 4)))
    (by otype : Tm envM _ (.bvar 3))) (by otype : Tm envM _ (.bvar 2))) (by otype : Tm envM _ (.bvar 1))
  onorm_c at s0
  have s := s0.mp henv
  exact Thm.conjI (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s) (Thm.conjE1 (by otype) (by otype) s)

theorem ev_rule_trans {Γ : List VExpr} {g e1 m e2 A : VExpr}
    (hg : Tm envM Γ g) (he1 : Tm envM Γ e1) (hm : Tm envM Γ m) (he2 : Tm envM Γ e2) (hA : Tm envM Γ A)
    (ih1 : Thm envM Γ (evSoundP g e1 m A)) (ih2 : Thm envM Γ (evSoundP g m e2 A)) :
    Thm envM Γ (evSoundP g e1 e2 A) := by
  unfold evSoundP at ih1 ih2 ⊢
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1
  olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2
  have s1_0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih1
    (by otype : Tm envM _ (.bvar 6))) (by otype : Tm envM _ (.bvar 5))) (by otype : Tm envM _ (.bvar 4)))
    (by otype : Tm envM _ (.bvar 3))) (by otype : Tm envM _ (.bvar 2))) (by otype : Tm envM _ (.bvar 1))
  onorm_c at s1_0
  have s1 := s1_0.mp henv
  have s2_0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih2
    (by otype : Tm envM _ (.bvar 6))) (by otype : Tm envM _ (.bvar 5))) (by otype : Tm envM _ (.bvar 4)))
    (by otype : Tm envM _ (.bvar 3))) (by otype : Tm envM _ (.bvar 2))) (by otype : Tm envM _ (.bvar 1))
  onorm_c at s2_0
  have s2 := s2_0.mp henv
  exact Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) s1) (Thm.conjE2 (by otype) (by otype) s2)

theorem ev_rule_sortDF {Γ : List VExpr} {g l1 l2 : VExpr}
    (hg : Tm envM Γ g) (hl1 : Tm envM Γ l1) (hl2 : Tm envM Γ l2)
    (h1 : Thm envM Γ (levT l1 =ₒ lit 1)) :
    Thm envM Γ (evSoundP g (tagT 7 1 l1) (tagT 7 1 l2) (tagT 7 1 (tagT 4 1 l1))) := by
  unfold evSoundP
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _henv
  olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1
  let Γc := (fun {Γ} (_ : Thm envM Γ _) => Γ) _henv
  have hge3 : Thm envM Γc (lit 3 ≤ₒ flevelT (parSubT (.bvar 4) (.bvar 3) (tagT 7 1 (tagT 4 1 l1.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 2))) := by
    have hps := parSubT_sort (by otype : Tm envM Γc (.bvar 4)) (by otype : Tm envM Γc (.bvar 3))
      (by otype : Tm envM Γc (tagT 4 1 l1.lift.lift.lift.lift.lift.lift.lift))
    unfold sortE at hps
    have hlv2 : Thm envM Γc (levT (tagT 4 1 l1.lift.lift.lift.lift.lift.lift.lift) =ₒ lit 2) := by
      orw_ [levT_succ (by otype), h1, ifzT_eq_succ (litTy 1) Obj.zeroTy Obj.zeroTy (STy (litTy 1)) (Thm.refl (litTy 1))]
      exact Thm.refl (litTy 2)
    orw_ [hps, flevelT_sort (by otype) (by otype), hlv2, lit_sub 2 1, add_lit 1 2]
    exact le_refl (litTy 3)
  dsimp only [Γc] at hge3
  exact Thm.conjI (by otype) (by otype)
    (EvCasesOK_of_flevel_ge3 (by otype) (by otype) (by otype) (by otype) (by otype) hge3)
    (EvCasesOK_of_flevel_ge3 (by otype) (by otype) (by otype) (by otype) (by otype) hge3)

theorem ev_rule_proofIrrel {Γ : List VExpr} {g p h1 h2 : VExpr}
    (hg : Tm envM Γ g) (hp : Tm envM Γ p) (hh1 : Tm envM Γ h1) (hh2 : Tm envM Γ h2)
    (ih1 : Thm envM Γ (evSoundP g h1 h1 p)) (ih2 : Thm envM Γ (evSoundP g h2 h2 p)) :
    Thm envM Γ (evSoundP g h1 h2 p) := by
  unfold evSoundP at ih1 ih2 ⊢
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1
  olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2
  have s1_0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih1
    (by otype : Tm envM _ (.bvar 6))) (by otype : Tm envM _ (.bvar 5))) (by otype : Tm envM _ (.bvar 4)))
    (by otype : Tm envM _ (.bvar 3))) (by otype : Tm envM _ (.bvar 2))) (by otype : Tm envM _ (.bvar 1))
  onorm_c at s1_0
  have s1 := s1_0.mp henv
  have s2_0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih2
    (by otype : Tm envM _ (.bvar 6))) (by otype : Tm envM _ (.bvar 5))) (by otype : Tm envM _ (.bvar 4)))
    (by otype : Tm envM _ (.bvar 3))) (by otype : Tm envM _ (.bvar 2))) (by otype : Tm envM _ (.bvar 1))
  onorm_c at s2_0
  have s2 := s2_0.mp henv
  exact Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) s1) (Thm.conjE1 (by otype) (by otype) s2)

private noncomputable def mod7Eq5F : VExpr := Obj.mod 7 (.bvar 0) =ₒ lit 5
private noncomputable def Mod7Eq5T (c : VExpr) : VExpr := instT (numT (encExpr mod7Eq5F)) c zero

@[obj_simp] private theorem Mod7Eq5T_liftN {c : VExpr} {m k : Nat} :
    (Mod7Eq5T c).liftN m k = Mod7Eq5T (c.liftN m k) := by
  simp only [Mod7Eq5T, obj_simp]

@[obj_simp] private theorem Mod7Eq5T_inst {c x : VExpr} {k : Nat} :
    (Mod7Eq5T c).inst x k = Mod7Eq5T (c.inst x k) := by
  simp only [Mod7Eq5T, obj_simp]

private theorem Mod7Eq5TTy {Γ : List VExpr} {c : VExpr} (hc : Tm envM Γ c) : Tm envM Γ (Mod7Eq5T c) := by
  unfold Mod7Eq5T; otype

local macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine Mod7Eq5TTy ?_) <;> otype))

private theorem mod7Eq5F_closed1 : mod7Eq5F.ClosedN 1 :=
  bdefeq_closedN_nats (k := 1) (by unfold mod7Eq5F; otype : envM.HasType [nat] mod7Eq5F (.sort .zero))

private theorem BInhabT_Mod7Eq5T_lit_pi {Γ : List VExpr} {Δ A B : VExpr}
    (hΔ : Tm envM Γ Δ) (hA : Tm envM Γ A) (hB : Tm envM Γ B) :
    Thm envM Γ (BInhabT Δ (Mod7Eq5T (litT (piE A B)))) := by
  let f : PR := modC 7 (var 0)
  have hev_gen : Thm envM (List.replicate 2 nat) (ev f (args 1 1) =ₒ Obj.mod 7 (.bvar 1)) := by
    simp only [f, args, List.replicate]
    orw_ [ev_modC (by otype), ← mod_eq (by otype)]
  have hev : Thm envM Γ (ev f [piE A B] =ₒ lit 5) := by
    orw_ [ev_modC (by otype), ← mod_eq (by otype)]
    unfold piE; exact mod_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide))
  have h1 := BInhabT_pr_eq f 1 (Obj.mod 7 (.bvar 1)) (by otype) hev_gen hΔ (.cons (piETy hA hB) .nil) rfl
  have hred : Thm envM Γ (instArgsT [litT (piE A B), litT (ev f [piE A B])]
      (numT (encExpr (EqN (Obj.mod 7 (.bvar 1)) (.bvar 0)))) =ₒ Mod7Eq5T (litT (piE A B))) := by
    rw [instArgsT_cons, instArgsT_cons, instArgsT_nil]
    simp only [List.length, lit_zero]
    have hEq := EqNT_numT (env := envM) (Γ := Γ) (Obj.mod 7 (.bvar 1)) (.bvar 0)
    have hpiL : Tm envM Γ (litT (piE A B)) := litTTy (piETy hA hB)
    have hevL : Tm envM Γ (litT (ev f [piE A B])) := litTTy (by otype)
    unfold Mod7Eq5T mod7Eq5F
    orw_ [← hEq, instT_EqNT (numTTy _) (numTTy _) hpiL (litTy 1),
      instT_EqNT (by otype) (by otype) hevL Obj.zeroTy,
      numT_bvarE_lit 0, instT_bvarE_lt Obj.zeroTy hpiL (litTy 1) (zero_lt_succ Obj.zeroTy),
      instT_bvarE_eq hevL Obj.zeroTy, liftT_zero_n hevL Obj.zeroTy]
    have hm1 : Thm envM Γ (instT (instT (numT (encExpr (Obj.mod 7 (.bvar 1)))) (litT (piE A B)) (lit 1)) (litT (ev f [piE A B])) zero =ₒ
        instT (numT (encExpr (Obj.mod 7 (.bvar 0)))) (litT (piE A B)) zero) := by
      have hl1 : (Obj.mod 7 (.bvar 0)).liftN 1 0 = Obj.mod 7 (.bvar 1) := by simp [Obj.mod, obj_simp]
      have hli := liftT_numT_eq (env := envM) (Γ := Γ) (Obj.mod 7 (.bvar 0)) 1 0
      rw [hl1] at hli
      have hsw := instT_instT (numTTy (encExpr (Obj.mod 7 (.bvar 1)))) hevL hpiL Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy)
      orw_ [sub_zero Obj.zeroTy, Realize.instT_litT (by otype : Tm envM Γ (ev f [piE A B])) hpiL Obj.zeroTy] at hsw
      rw [show S zero = lit 1 from rfl] at hsw
      orw_ [← hsw, ← hli, instT_liftT_self (numTTy _) hevL Obj.zeroTy]
    have hcl5 : (lit 5).ClosedN 0 := by simp [lit, Incomplete.zero, Incomplete.succ, VExpr.ClosedN]
    orw_ [hm1, ← EqNT_numT (env := envM) (Γ := Γ) (Obj.mod 7 (.bvar 0)) (lit 5),
      instT_EqNT (numTTy _) (numTTy _) hpiL Obj.zeroTy,
      instT_closed_expr (lit 5) 0 hcl5 hpiL Obj.zeroTy (le_refl Obj.zeroTy),
      hev, litT_lit 5]
  exact BInhabT_congr hΔ hΔ (by otype) (Mod7Eq5TTy (by otype)) (Thm.refl hΔ) hred h1

private theorem BInhabT_Mod7Eq5T_instTT {Γ : List VExpr} {Δ c r k : VExpr}
    (hΔ : Tm envM Γ Δ) (hc : Tm envM Γ c) (hr : Tm envM Γ r) (hk : Tm envM Γ k)
    (hdc : Thm envM Γ (BDeriv natT Δ c c natCode))
    (hdr : Thm envM Γ (BDeriv natT Δ r r natCode))
    (h5 : Thm envM Γ (BInhabT Δ (Mod7Eq5T c))) :
    Thm envM Γ (BInhabT Δ (Mod7Eq5T (instTT c r (litT k)))) := by
  have hcl : Thm envM [] (allN 3 (Obj.imp (Obj.mod 7 (.bvar 2) =ₒ lit 5) (Obj.mod 7 (instT (.bvar 2) (.bvar 1) (.bvar 0)) =ₒ lit 5))) := by
    refine Thm.allI (Thm.allI (Thm.allI (Thm.introH (EqNTy (by otype) (litTy 5)) fun hm => ?_)))
    have hm' : Thm envM _ (Obj.mod 7 (.bvar 3) =ₒ lit 5) := hm.cast (by simp only [VExpr.lift, obj_simp])
    let Γm := (fun {Γ} (_ : Thm envM Γ _) => Γ) hm'
    have hsplit : Thm envM Γm (.bvar 3 =ₒ piE (fst (div 7 (.bvar 3))) (snd (div 7 (.bvar 3)))) := by
      unfold piE tagT
      have hdm := Thm.conjE1 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (by otype : Tm envM Γm (.bvar 3)))
      orw_ [hm'] at hdm
      orw_ [Obj.pair_fst_snd (by otype : Tm envM Γm (div 7 (.bvar 3))), ← hdm]
    have hstep : Thm envM Γm (instT (.bvar 3) (.bvar 2) (.bvar 1) =ₒ
        piE (instT (fst (div 7 (.bvar 3))) (.bvar 2) (.bvar 1)) (instT (snd (div 7 (.bvar 3))) (.bvar 2) (S (.bvar 1)))) := by
      have hb3 : Tm envM Γm (.bvar 3) := HasType.bvar (.succ (.succ (.succ .zero)))
      have hb2 : Tm envM Γm (.bvar 2) := HasType.bvar (.succ (.succ .zero))
      have hb1 : Tm envM Γm (.bvar 1) := HasType.bvar (.succ .zero)
      have hstep' := instT_piE (by otype : Tm envM Γm (fst (div 7 (.bvar 3)))) (by otype : Tm envM Γm (snd (div 7 (.bvar 3)))) hb2 hb1
      orw_ [← hsplit] at hstep'; exact hstep'
    have hres : Thm envM Γm (Obj.mod 7 (instT (.bvar 3) (.bvar 2) (.bvar 1)) =ₒ lit 5) := by
      orw_ [hstep]; unfold piE; exact mod_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide))
    exact hres.cast (by simp only [VExpr.lift, obj_simp])
  have has : Tms envM Γ [c, r, litT k] := .cons hc (.cons hr (.cons (litTTy hk) .nil))
  have hl := BInhabT_closed_allN (as := [c, r, litT k]) hcl hΔ has rfl
    (fun j _ => by match j with | 0 => exact hdc | 1 => exact hdr | 2 => exact BDeriv_litT_ty hΔ hk)
  have hred : Thm envM Γ (instArgsT [c, r, litT k]
      (numT (encExpr (Obj.imp (Obj.mod 7 (.bvar 2) =ₒ lit 5) (Obj.mod 7 (instT (.bvar 2) (.bvar 1) (.bvar 0)) =ₒ lit 5)))) =ₒ
      impE (Mod7Eq5T c) (Mod7Eq5T (instTT c r (litT k)))) := by
    have heq1 : (Obj.mod 7 (.bvar 2) =ₒ lit 5) = mod7Eq5F.inst (.bvar 2) 0 := by simp [mod7Eq5F, Obj.mod, obj_simp]
    have heq2 : (Obj.mod 7 (instT (.bvar 2) (.bvar 1) (.bvar 0)) =ₒ lit 5) =
        mod7Eq5F.inst (instT (.bvar 2) (.bvar 1) (.bvar 0)) 0 := by
      simp [mod7Eq5F, Obj.mod, obj_simp]
    have hinst_mj : ∀ {e a j : VExpr}, Tm envM Γ e → Tm envM Γ a → Tm envM Γ j →
        Thm envM Γ (instT (instT (numT (encExpr mod7Eq5F)) e zero) a j =ₒ
          instT (numT (encExpr mod7Eq5F)) (instT e a j) zero) := fun he ha hj => by
      orw_ [instT_instT (numTTy _) he ha Obj.zeroTy hj (zero_le hj),
        instT_closed_expr mod7Eq5F 1 mod7Eq5F_closed1 ha (STy hj) (succ_le_succ Obj.zeroTy hj (zero_le hj)), sub_zero hj]
    have hcomm_gen : ∀ {e : VExpr}, Tm envM Γ e →
        Thm envM Γ (instArgsT [c, r, litT k] (instT (numT (encExpr mod7Eq5F)) e zero) =ₒ
          instT (numT (encExpr mod7Eq5F)) (instArgsT [c, r, litT k] e) zero) := fun he => by
      simp only [instArgsT_cons, instArgsT_nil, List.length, lit_zero]
      orw_ [hinst_mj he hc (litTy 2), hinst_mj (by otype) hr (litTy 1), hinst_mj (by otype) (litTTy hk) Obj.zeroTy]
    have hred_imp := instArgsT_congr [c, r, litT k] has (osymmM (impE_numT (Obj.mod 7 (.bvar 2) =ₒ lit 5) (Obj.mod 7 (instT (.bvar 2) (.bvar 1) (.bvar 0)) =ₒ lit 5)))
    orw_ [hred_imp, instArgsT_impE [c, r, litT k] has (numTTy _) (numTTy _)]
    have hL : Thm envM Γ (instArgsT [c, r, litT k] (numT (encExpr (Obj.mod 7 (.bvar 2) =ₒ lit 5))) =ₒ Mod7Eq5T c) := by
      rw [heq1]
      have hi := instT_numT_eq (env := envM) (Γ := Γ) mod7Eq5F (.bvar 2) 0
      orw_ [← hi, hcomm_gen (numTTy _), numT_bvarE_lit 2, instArgsT_bvarE_val [c, r, litT k] has 2 c]
      unfold Mod7Eq5T; exact Thm.refl (by otype)
    have hR : Thm envM Γ (instArgsT [c, r, litT k] (numT (encExpr (Obj.mod 7 (instT (.bvar 2) (.bvar 1) (.bvar 0)) =ₒ lit 5))) =ₒ
        Mod7Eq5T (instTT c r (litT k))) := by
      rw [heq2]
      have hi := instT_numT_eq (env := envM) (Γ := Γ) mod7Eq5F (instT (.bvar 2) (.bvar 1) (.bvar 0)) 0
      orw_ [← hi, hcomm_gen (numTTy _), ← instTT_numT (.bvar 2) (.bvar 1) (.bvar 0), numT_bvarE_lit 2, numT_bvarE_lit 1, numT_bvarE_lit 0,
        instArgsT_instTT [c, r, litT k] has,
        instArgsT_bvarE_val [c, r, litT k] has 2 c,
        instArgsT_bvarE_val [c, r, litT k] has 1 r,
        instArgsT_bvarE_val0 [c, r, litT k] has (litT k)]
      unfold Mod7Eq5T; exact Thm.refl (by otype)
    orw_ [hL, hR]
  exact BInhabT_mp hΔ (Mod7Eq5TTy hc) (Mod7Eq5TTy (by otype))
    (BInhabT_congr hΔ hΔ (by otype) (impETy (Mod7Eq5TTy hc) (Mod7Eq5TTy (by otype))) (Thm.refl hΔ) hred hl) h5

private theorem BInhabT_Mod7Eq5T_subCodeT_pi_c :
    Thm envM [] (∀ₒ ρ, ∀ₒ Δ, ∀ₒ A, ∀ₒ B, ∀ₒ k,
      CtxNatCodeT Δ ρ →ₒ BInhabT Δ (Mod7Eq5T (subCodeT ρ k (litT (piE A B))))) := by
  refine Thm.sind (P := ∀ₒ Δ, ∀ₒ A, ∀ₒ B, ∀ₒ k,
      CtxNatCodeT Δ (.bvar 4) →ₒ BInhabT Δ (Mod7Eq5T (subCodeT (.bvar 4) k (litT (piE A B))))) (by unfold Mod7Eq5T; otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hc
  refine cases_zero_succ (by otype : Tm envM _ (.bvar 6)) (by unfold Mod7Eq5T; otype) ?_ ?_
  · ointro_c hz; orw_ [hz, subCodeT_zero (by otype) (by otype)]
    exact BInhabT_Mod7Eq5T_lit_pi (by otype) (by otype) (by otype)
  · ointro_c; ointro_c hS; olift_c ih; olift_c ih; olift_c hc; olift_c hc
    let Γs := (fun {Γ} (_ : Thm envM Γ _) => Γ) hS
    have hρp : Thm envM Γs (.bvar 8 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by orw_ [hS, Obj.pair_fst_snd (by otype)]
    orw_ [hρp] at hc; orw_ [hρp]
    have hhd := CtxNatCodeT_head hc
    have htl := CtxNatCodeT_tail hc
    have hlt : Thm envM Γs (snd (.bvar 1) <ₒ .bvar 8) := by
      orw_ [hS]; exact Obj.lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (lt_succ_self (by otype))
    have s0 := Thm.allE ih (by otype : Tm envM _ (snd (.bvar 1))); onorm_c at s0
    have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (s0.mp hlt) (by otype : Tm envM _ (.bvar 6)))
      (by otype : Tm envM _ (.bvar 5))) (by otype : Tm envM _ (.bvar 4))) (STy (by otype : Tm envM _ (.bvar 3)))
    onorm_c at s
    have hrec := s.mp htl
    have hdsub := BDeriv_subCodeT_ty (by otype : Tm envM Γs (.bvar 6)) (by otype : Tm envM Γs (snd (.bvar 1)))
      (STy (by otype : Tm envM Γs (.bvar 3)))
      (litTTy (piETy (by otype : Tm envM Γs (.bvar 5)) (by otype : Tm envM Γs (.bvar 4))))
      htl (BDeriv_litT_ty (by otype : Tm envM Γs (.bvar 6)) (piETy (by otype : Tm envM Γs (.bvar 5)) (by otype : Tm envM Γs (.bvar 4))))
    orw_ [subCodeT_cons (by otype) (by otype) (by otype) (by otype)]
    exact BInhabT_Mod7Eq5T_instTT (by otype) (by otype) (by otype) (by otype) hdsub hhd hrec

private theorem BInhabT_EvalT_subCodeT_pi {Γ : List VExpr} {Δ ρ A B : VExpr}
    (hΔ : Tm envM Γ Δ) (hρ : Tm envM Γ ρ) (hA : Tm envM Γ A) (hB : Tm envM Γ B)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (BInhabT Δ (EvalTT (subCodeT ρ zero (litT (piE A B))) (subCodeT ρ zero (litT (piE A B))))) := by
  have h5 : Thm envM Γ (BInhabT Δ (Mod7Eq5T (subCodeT ρ zero (litT (piE A B))))) := by
    have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE BInhabT_Mod7Eq5T_subCodeT_pi_c.weak0 hρ) hΔ) hA) hB) Obj.zeroTy
    onorm_c at s; exact s.mp hnc
  have hcl : Thm envM [] (allN 1 (Obj.imp (Obj.mod 7 (.bvar 0) =ₒ lit 5) (EvalT (.bvar 0) (.bvar 0)))) := by
    refine Thm.allI (Thm.introH (EqNTy (by otype) (litTy 5)) fun hm => ?_)
    have hm' : Thm envM _ (Obj.mod 7 (.bvar 1) =ₒ lit 5) := hm.cast (by simp only [VExpr.lift, obj_simp])
    refine (EvalT_val (by otype : Tm envM _ (.bvar 1)) ?_).cast (by simp only [VExpr.lift, obj_simp])
    refine Thm.introH (EqNTy (by otype) (litTy 3)) fun h3 => ?_
    have hm2 : Thm envM _ (Obj.mod 7 (.bvar 2) =ₒ lit 5) := (hm'.weak (A := Obj.mod 7 (.bvar 1) =ₒ lit 3)).cast (by simp only [VExpr.lift, obj_simp])
    have h3' : Thm envM _ (Obj.mod 7 (.bvar 2) =ₒ lit 3) := h3.cast (by simp only [VExpr.lift, obj_simp])
    exact (lit_ne (by decide : 5 ≠ 3)).mp (Thm.trans (litTy 5) (by otype) (litTy 3) (Thm.symm (by otype) (litTy 5) hm2) h3')
  let c := subCodeT ρ zero (litT (piE A B))
  have hcT : Tm envM Γ c := by otype
  have hdc : Thm envM Γ (BDeriv natT Δ c c natCode) :=
    BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy (by otype) hnc (BDeriv_litT_ty hΔ (by otype))
  have hl := BInhabT_closed_allN (as := [c]) hcl hΔ (.cons hcT .nil) rfl (fun j _ => by match j with | 0 => exact hdc)
  have hred : Thm envM Γ (instArgsT [c] (numT (encExpr (Obj.imp (Obj.mod 7 (.bvar 0) =ₒ lit 5) (EvalT (.bvar 0) (.bvar 0))))) =ₒ
      impE (Mod7Eq5T c) (EvalTT c c)) := by
    rw [instArgsT_cons, instArgsT_nil]; simp only [List.length, lit_zero]
    orw_ [← impE_numT (Obj.mod 7 (.bvar 0) =ₒ lit 5) (EvalT (.bvar 0) (.bvar 0)), instT_impE (numTTy _) (numTTy _) hcT Obj.zeroTy,
      ← EvalTT_numT (.bvar 0) (.bvar 0), numT_bvarE_lit 0, instT_EvalTT (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) hcT Obj.zeroTy,
      instT_bvarE_eq hcT Obj.zeroTy, liftT_zero_n hcT Obj.zeroTy]
    unfold Mod7Eq5T mod7Eq5F; exact Thm.refl (by otype)
  exact BInhabT_mp hΔ (Mod7Eq5TTy hcT) (by otype) (BInhabT_congr hΔ hΔ (by otype) (impETy (Mod7Eq5TTy hcT) (by otype)) (Thm.refl hΔ) hred hl) h5

theorem ev_rule_forallEDF {Γ : List VExpr} {g u v A1 A2 B1 B2 : VExpr}
    (hg : Tm envM Γ g) (hu : Tm envM Γ u) (hv : Tm envM Γ v)
    (hA1 : Tm envM Γ A1) (hA2 : Tm envM Γ A2) (hB1 : Tm envM Γ B1) (hB2 : Tm envM Γ B2)
    (hleu : Thm envM Γ (le1T u =ₒ zero)) (hlev : Thm envM Γ (le1T v =ₒ zero))
    (hd : Thm envM Γ (BDeriv natT g (tagT 7 5 (pair A1 B1)) (tagT 7 5 (pair A2 B2)) (tagT 7 1 (tagT 4 3 (pair u v))))) :
    Thm envM Γ (evSoundP g (tagT 7 5 (pair A1 B1)) (tagT 7 5 (pair A2 B2)) (tagT 7 1 (tagT 4 3 (pair u v)))) := by
  unfold evSoundP
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hleu; olift_c hleu; olift_c hleu; olift_c hleu; olift_c hleu; olift_c hleu; olift_c hleu
  olift_c hlev; olift_c hlev; olift_c hlev; olift_c hlev; olift_c hlev; olift_c hlev; olift_c hlev
  olift_c hd; olift_c hd; olift_c hd; olift_c hd; olift_c hd; olift_c hd; olift_c hd
  let Γc := (fun {Γ} (_ : Thm envM Γ _) => Γ) henv
  have ev := unpackEvEnv (by otype : Tm envM Γc (.bvar 6)) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
  have hle_im := le1T_imax_of_le1 (by otype : Tm envM Γc u.lift.lift.lift.lift.lift.lift.lift)
    (by otype : Tm envM Γc v.lift.lift.lift.lift.lift.lift.lift) hleu hlev
  have hpsS : Thm envM Γc (parSubT (.bvar 4) (.bvar 3) (tagT 7 1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift))) =ₒ
      sortE (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift))) := by
    have h := parSubT_sort (by otype : Tm envM Γc (.bvar 4)) (by otype : Tm envM Γc (.bvar 3))
      (by otype : Tm envM Γc (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift)))
    unfold sortE at h ⊢; exact h
  have hkr_all := Thm.conjE1 (by otype) (by otype)
    (kr_sound_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      hd (Thm.conjI (by otype) (by otype) ev.htf ev.hnbp))
  have hkr := Thm.conjE1 (by otype) (by otype) hkr_all
  have hnc := ev.hnc
  dsimp only [Γc] at hle_im hpsS hkr hnc ⊢
  refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle_im) ?_ ?_
  · -- `levT (imax u v) = 1`: `Sort (imax u v) = Prop` (`flevel = 2, isLarge = 0`)
    intro h1
    olift_c hle_im; olift_c hpsS; olift_c hkr; olift_c hnc
    onorm_c at h1 ⊢
    let Γf := (fun {Γ} (_ : Thm envM Γ _) => Γ) h1
    have hfl2 : Thm envM Γf (flevelT (parSubT (.bvar 5) (.bvar 4) (tagT 7 1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift)))) (stγ (.bvar 3)) =ₒ lit 2) := by
      orw_ [hpsS]; unfold sortE tagT; orw_ [flevelT_sort_eq_succ (by otype) (by otype) hle_im, h1]; exact Thm.refl (litTy 2)
    have hsm : Thm envM Γf (isLargeT (parSubT (.bvar 5) (.bvar 4) (tagT 7 1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift)))) (stγ (.bvar 3)) =ₒ zero) := by
      orw_ [hpsS, isLargeT_sort (by otype) (by otype), h1, lit_sub 1 1, ifzT_zero]
    unfold KrCasesOK at hkr
    have hk2 := ((Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkr)).mp hfl2).mp hsm
    unfold KrCase2OK at hk2
    have hdk12 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk2)
    have hkr_sort : Thm envM Γf (krT (parSubT (.bvar 5) (.bvar 4) (tagT 7 1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift)))) (.bvar 3) =ₒ predTyCode) := by
      orw_ [hpsS, krT_sort (by otype) (by otype), h1, lit_sub 1 1, ifzT_zero]
    have hrz_sort : Thm envM Γf (rzT (parSubT (.bvar 5) (.bvar 4) (tagT 7 1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift)))) (.bvar 3) =ₒ lamE predTyCode truePredCode) := by
      orw_ [hpsS, rzT_sort (by otype) (by otype)]
    orw_ [hkr_sort] at hdk12
    have hΔf : Tm envM Γf (.bvar 7) := by otype
    have hk1f : Tm envM Γf (krT (parSubT (.bvar 5) (.bvar 4) (tagT 7 5 (pair A1.lift.lift.lift.lift.lift.lift.lift.lift B1.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 3)) := by otype
    have hk2f : Tm envM Γf (krT (parSubT (.bvar 5) (.bvar 4) (tagT 7 5 (pair A2.lift.lift.lift.lift.lift.lift.lift.lift B2.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 3)) := by otype
    have hdk1 := BDeriv.trans hΔf hk1f hk2f hk1f predTyCodeTy hdk12 (BDeriv.symm hΔf hk2f hk1f predTyCodeTy hdk12)
    have hdk2 := BDeriv.trans hΔf hk2f hk1f hk2f predTyCodeTy (BDeriv.symm hΔf hk2f hk1f predTyCodeTy hdk12) hdk12
    have mkEv : ∀ {A B e' : VExpr} (hA : Tm envM Γf A) (hB : Tm envM Γf B) (he' : Tm envM Γf e'),
        Thm envM Γf (BDeriv natT (.bvar 7) (krT e' (.bvar 3)) (krT e' (.bvar 3)) predTyCode) →
        Thm envM Γf (EvCasesOK (.bvar 7) e' (parSubT (.bvar 5) (.bvar 4) (tagT 7 1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift)))) (.bvar 3)
          (subCodeT (.bvar 2) zero (litT (tagT 7 5 (pair A B))))) := by
      intro A B e' hA hB he' hdk
      dsimp only [Γf] at hfl2 hsm hrz_sort hdk hnc hA hB he' ⊢
      unfold EvCasesOK EvCasesSmallOK
      refine Thm.conjI (by otype) (by otype) ?_
        (by ointro_c _h; ointro_c hlg; olift_c hsm; olift_c hsm; orw_ [hsm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
      refine Thm.conjI (by otype) (by otype)
        (by ointro_c hf1; olift_c hfl2; orw_ [hfl2] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype)) ?_
      ointro_c _h1; ointro_c _h2
      olift_c hrz_sort; olift_c hrz_sort; olift_c hdk; olift_c hdk; olift_c hnc; olift_c hnc
      let Γf2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) _h2
      have hΔ2 : Tm envM Γf2 (.bvar 9) := by otype
      have hρ2 : Tm envM Γf2 (.bvar 4) := by otype
      have hA2 : Tm envM Γf2 A.lift.lift := weakNat (weakNat hA)
      have hB2 : Tm envM Γf2 B.lift.lift := weakNat (weakNat hB)
      have hval := BInhabT_EvalT_subCodeT_pi hΔ2 hρ2 hA2 hB2 hnc
      have hdc := BDeriv_subCodeT_ty hΔ2 hρ2 Obj.zeroTy (litTTy (piETy hA2 hB2)) hnc (BDeriv_litT_ty hΔ2 (piETy hA2 hB2))
      have htp := BInhabT_Ev_truePred_of_eval hΔ2 (by otype) (by otype) hdc hdc hval
      have hlam_tp : Thm envM Γf2 (BDeriv natT (S (pair predTyCode (.bvar 9))) truePredCode truePredCode predTyCode) :=
        BDeriv_truePredCode_ty (STy (pairTy predTyCodeTy hΔ2))
      have hbeta := BDeriv.beta hΔ2 predTyCodeTy truePredCodeTy predTyCodeTy (by otype) hlam_tp hdk
      have hinst_tp : Thm envM Γf2 (instT truePredCode (krT e'.lift.lift (.bvar 5)) zero =ₒ truePredCode) :=
        instT_closed_expr truePred 0 (by simp [truePred, nat, trueS, VExpr.ClosedN]) (by otype) Obj.zeroTy (le_refl Obj.zeroTy)
      have hbeta' := bcongr_lr (Thm.refl (by otype)) hinst_tp (bcongr_inst_predTy hbeta)
      orw_ [hrz_sort]
      exact BInhabT_Ev_defeq hΔ2 truePredCodeTy (by otype) (by otype) (by otype)
        (BDeriv.symm hΔ2 truePredCodeTy (by otype) predTyCodeTy hbeta') hdc htp
    exact Thm.conjI (by otype) (by otype)
      (mkEv (by otype : Tm envM Γf A1.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm envM Γf B1.lift.lift.lift.lift.lift.lift.lift.lift) (by otype) hdk1)
      (mkEv (by otype : Tm envM Γf A2.lift.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm envM Γf B2.lift.lift.lift.lift.lift.lift.lift.lift) (by otype) hdk2)
  · -- `levT (imax u v) = 2`: `flevel = 3` (Case 3)
    intro h2
    olift_c hle_im; olift_c hpsS; onorm_c at h2 ⊢
    let Γf3 := (fun {Γ} (_ : Thm envM Γ _) => Γ) h2
    have hge3 : Thm envM Γf3 (lit 3 ≤ₒ flevelT (parSubT (.bvar 5) (.bvar 4)
        (tagT 7 1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift.lift)))) (stγ (.bvar 3))) := by
      orw_ [hpsS]; unfold sortE tagT; orw_ [flevelT_sort_eq_succ (by otype) (by otype) hle_im, h2]; exact le_refl (litTy 3)
    exact Thm.conjI (by otype) (by otype)
      (EvCasesOK_of_flevel_ge3 (by otype) (by otype) (by otype) (by otype) (by otype) hge3)
      (EvCasesOK_of_flevel_ge3 (by otype) (by otype) (by otype) (by otype) (by otype) hge3)

theorem ev_rule_defeqDF {Γ : List VExpr} {g u A1 A2 e1 e2 : VExpr}
    (hg : Tm envM Γ g) (hu : Tm envM Γ u) (hA1 : Tm envM Γ A1) (hA2 : Tm envM Γ A2)
    (he1 : Tm envM Γ e1) (he2 : Tm envM Γ e2)
    (hdA : Thm envM Γ (BDeriv natT g A1 A2 (tagT 7 1 u)))
    (hde : Thm envM Γ (BDeriv natT g e1 e2 A1))
    (ihe : Thm envM Γ (evSoundP g e1 e2 A1)) :
    Thm envM Γ (evSoundP g e1 e2 A2) := by
  unfold evSoundP at ihe ⊢
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA
  olift_c hde; olift_c hde; olift_c hde; olift_c hde; olift_c hde; olift_c hde; olift_c hde
  olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe
  let Γc := (fun {Γ} (_ : Thm envM Γ _) => Γ) henv
  have ev := unpackEvEnv (by otype : Tm envM Γc (.bvar 6)) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
  have se0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihe
    (by otype : Tm envM Γc (.bvar 6))) (by otype : Tm envM Γc (.bvar 5))) (by otype : Tm envM Γc (.bvar 4)))
    (by otype : Tm envM Γc (.bvar 3))) (by otype : Tm envM Γc (.bvar 2))) (by otype : Tm envM Γc (.bvar 1))
  onorm_c at se0
  have se := se0.mp henv
  have hus := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdA ev.ed.hcs))
  orw_ [sortsOKT_sort (by otype)] at hus
  have hfA := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm envM Γc (.bvar 5)) hdA ev.ed.hcs ev.ed.hfl
  have hfA12 := hfA.1; have hfA_ty := hfA.2
  orw_ [flevelT_sort_eq_succ (by otype) (by otype) hus] at hfA_ty
  have hA1_lev := (succ_inj (by otype) (by otype)).mp hfA_ty
  have hnsA := bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hdA
  have hA1'sm := isLargeT_zero_of_NoLargeSortT (by otype) (stγTy (by otype : Tm envM Γc (.bvar 2)))
    (NoLargeSortT_parSubT' (Thm.conjE1 (by otype) (by otype) hnsA) ev.ed.hnsv)
  have hA2'sm := isLargeT_zero_of_NoLargeSortT (by otype) (stγTy (by otype : Tm envM Γc (.bvar 2)))
    (NoLargeSortT_parSubT' (Thm.conjE2 (by otype) (by otype) hnsA) ev.ed.hnsv)
  have hflA1' : Thm envM Γc (flevelT (parSubT (.bvar 4) (.bvar 3) A1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ levT u.lift.lift.lift.lift.lift.lift.lift) := by
    orw_ [flevelT_parSubT_st ev.ed.hfv, hA1_lev]
  have hflA2' : Thm envM Γc (flevelT (parSubT (.bvar 4) (.bvar 3) A2.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ levT u.lift.lift.lift.lift.lift.lift.lift) := by
    orw_ [flevelT_parSubT_st ev.ed.hfv, ← hfA12, hA1_lev]
  have hkrA := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype)
    (kr_sound_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      hdA (Thm.conjI (by otype) (by otype) ev.htf ev.hnbp)))
  have hkre := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype)
    (kr_sound_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      hde (Thm.conjI (by otype) (by otype) ev.htf ev.hnbp)))
  have hps_su : Thm envM Γc (parSubT (.bvar 4) (.bvar 3) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift) =ₒ sortE u.lift.lift.lift.lift.lift.lift.lift) := by
    have h := parSubT_sort (by otype : Tm envM Γc (.bvar 4)) (by otype : Tm envM Γc (.bvar 3)) (by otype : Tm envM Γc u.lift.lift.lift.lift.lift.lift.lift)
    unfold sortE at h ⊢; exact h
  have mkEv : ∀ {e : VExpr} (he : Tm envM Γc e),
      Thm envM Γc (flevelT (parSubT (.bvar 4) (.bvar 3) A1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ lit 2 →ₒ
        BDeriv natT (.bvar 6) (krT (parSubT (.bvar 4) (.bvar 3) e) (.bvar 2)) (krT (parSubT (.bvar 4) (.bvar 3) e) (.bvar 2))
          (krT (parSubT (.bvar 4) (.bvar 3) A1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))) →
      Thm envM Γc (EvCasesOK (.bvar 6) (parSubT (.bvar 4) (.bvar 3) e) (parSubT (.bvar 4) (.bvar 3) A1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)
        (subCodeT (.bvar 1) zero (litT e))) →
      Thm envM Γc (EvCasesOK (.bvar 6) (parSubT (.bvar 4) (.bvar 3) e) (parSubT (.bvar 4) (.bvar 3) A2.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)
        (subCodeT (.bvar 1) zero (litT e))) := by
    intro e he hdke hev1
    unfold EvCasesOK EvCasesSmallOK at hev1 ⊢
    have hsm1 := Thm.conjE1 (by otype) (by otype) hev1
    have hc1 := Thm.conjE1 (by otype) (by otype) hsm1
    have hc2 := Thm.conjE2 (by otype) (by otype) hsm1
    refine Thm.conjI (by otype) (by otype) ?_
      (by dsimp only [Γc] at hA2'sm ⊢; ointro_c _h; ointro_c hlg; olift_c hA2'sm; olift_c hA2'sm; orw_ [hA2'sm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
    refine Thm.conjI (by otype) (by otype) ?_ ?_
    · -- Case 1: `flevel A2' = 1`, so `levT u = 1`, `A1' ≡ A2' : Prop`
      have hnc := ev.hnc
      dsimp only [Γc] at hc1 hflA1' hflA2' hkrA hps_su hus hnc he ⊢
      ointro_c hf1
      olift_c hc1; olift_c hflA1'; olift_c hflA2'; olift_c hkrA; olift_c hps_su; olift_c hus; olift_c hnc
      orw_ [hflA2'] at hf1
      let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hf1
      have hA1_1 : Thm envM Γ1 (flevelT (parSubT (.bvar 5) (.bvar 4) A1.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3)) =ₒ lit 1) := by
        orw_ [hflA1', hf1]
      have hsu2 : Thm envM Γ1 (flevelT (parSubT (.bvar 5) (.bvar 4) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 3)) =ₒ lit 2) := by
        orw_ [hps_su]; unfold sortE tagT; orw_ [flevelT_sort_eq_succ (by otype) (by otype) hus, hf1]; exact Thm.refl (litTy 2)
      have hsu_sm : Thm envM Γ1 (isLargeT (parSubT (.bvar 5) (.bvar 4) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 3)) =ₒ zero) := by
        orw_ [hps_su, isLargeT_sort (by otype) (by otype), hf1, lit_sub 1 1, ifzT_zero]
      unfold KrCasesOK at hkrA
      have hA_k2 := ((Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkrA)).mp hsu2).mp hsu_sm
      unfold KrCase2OK at hA_k2
      have hdA12 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hA_k2)
      have hkr_su : Thm envM Γ1 (krT (parSubT (.bvar 5) (.bvar 4) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 3) =ₒ predTyCode) := by
        orw_ [hps_su, krT_sort (by otype) (by otype), hf1, lit_sub 1 1, ifzT_zero]
      orw_ [hkr_su] at hdA12
      have he1' : Tm envM Γ1 e.lift := weakNat he
      have hdc := BDeriv_subCodeT_ty (by otype) (by otype) Obj.zeroTy (litTTy he1') hnc (BDeriv_litT_ty (by otype) he1')
      exact BInhabT_Ev_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hdA12 hdc (hc1.mp hA1_1)
    · -- Case 2: `flevel A2' = 2`, so `levT u = 2`, `A1' ≡ A2' : Type 0`
      have hnc := ev.hnc
      dsimp only [Γc] at hc2 hdke hflA1' hflA2' hA1'sm hkrA hps_su hus hnc he ⊢
      ointro_c hf2; ointro_c _hsm2
      olift_c hc2; olift_c hc2; olift_c hdke; olift_c hdke; olift_c hflA1'; olift_c hflA1'; olift_c hflA2'; olift_c hflA2'
      olift_c hA1'sm; olift_c hA1'sm; olift_c hkrA; olift_c hkrA; olift_c hps_su; olift_c hps_su; olift_c hus; olift_c hus; olift_c hnc; olift_c hnc; olift_c hf2
      orw_ [hflA2'] at hf2
      let Γ2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) _hsm2
      have hA1_2 : Thm envM Γ2 (flevelT (parSubT (.bvar 6) (.bvar 5) A1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 4)) =ₒ lit 2) := by
        orw_ [hflA1', hf2]
      have hsu3 : Thm envM Γ2 (flevelT (parSubT (.bvar 6) (.bvar 5) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 4)) =ₒ lit 3) := by
        orw_ [hps_su]; unfold sortE tagT; orw_ [flevelT_sort_eq_succ (by otype) (by otype) hus, hf2]; exact Thm.refl (litTy 3)
      unfold KrCasesOK at hkrA
      have hA_k3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkrA))).mp hsu3
      unfold KrCase3OK at hA_k3
      have hrz12 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hA_k3)))
      have hrz_ty : Thm envM Γ2 (rzFamTyT (parSubT (.bvar 6) (.bvar 5) (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 4)
          (krT (parSubT (.bvar 6) (.bvar 5) A1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)) =ₒ
          piE (krT (parSubT (.bvar 6) (.bvar 5) A1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)) predTyCode) := by
        orw_ [hps_su]; unfold sortE; exact rzFamTyT_sort (by otype) (by otype) (by otype)
      orw_ [hrz_ty] at hrz12
      have hdk := hdke.mp hA1_2
      have happ_rz := bcongr_inst_predTy
        (BDeriv.appDF (by otype) (by otype) predTyCodeTy (by otype) (by otype) (by otype) (by otype) hrz12 hdk)
      have he2' : Tm envM Γ2 e.lift.lift := weakNat (weakNat he)
      have hdc := BDeriv_subCodeT_ty (by otype) (by otype) Obj.zeroTy (litTTy he2') hnc (BDeriv_litT_ty (by otype) he2')
      exact BInhabT_Ev_defeq (by otype) (by otype) (by otype) (by otype) (by otype) happ_rz hdc ((hc2.mp hA1_2).mp hA1'sm)
  have hdke12 : Thm envM Γc (flevelT (parSubT (.bvar 4) (.bvar 3) A1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ lit 2 →ₒ
      BDeriv natT (.bvar 6) (krT (parSubT (.bvar 4) (.bvar 3) e1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))
        (krT (parSubT (.bvar 4) (.bvar 3) e2.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))
        (krT (parSubT (.bvar 4) (.bvar 3) A1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))) := by
    dsimp only [Γc] at hkre hA1'sm ⊢
    ointro_c hf2; olift_c hkre; olift_c hA1'sm
    unfold KrCasesOK at hkre
    have hk2 := ((Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkre)).mp hf2).mp hA1'sm
    unfold KrCase2OK at hk2; exact Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk2)
  have hdke1 : Thm envM Γc (flevelT (parSubT (.bvar 4) (.bvar 3) A1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ lit 2 →ₒ
      BDeriv natT (.bvar 6) (krT (parSubT (.bvar 4) (.bvar 3) e1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))
        (krT (parSubT (.bvar 4) (.bvar 3) e1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))
        (krT (parSubT (.bvar 4) (.bvar 3) A1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))) := by
    dsimp only [Γc] at hdke12 ⊢
    ointro_c hf2; olift_c hdke12; have h := hdke12.mp hf2
    exact BDeriv.trans (by otype) (by otype) (by otype) (by otype) (by otype) h (BDeriv.symm (by otype) (by otype) (by otype) (by otype) h)
  have hdke2 : Thm envM Γc (flevelT (parSubT (.bvar 4) (.bvar 3) A1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ lit 2 →ₒ
      BDeriv natT (.bvar 6) (krT (parSubT (.bvar 4) (.bvar 3) e2.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))
        (krT (parSubT (.bvar 4) (.bvar 3) e2.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))
        (krT (parSubT (.bvar 4) (.bvar 3) A1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))) := by
    dsimp only [Γc] at hdke12 ⊢
    ointro_c hf2; olift_c hdke12; have h := hdke12.mp hf2
    exact BDeriv.trans (by otype) (by otype) (by otype) (by otype) (by otype) (BDeriv.symm (by otype) (by otype) (by otype) (by otype) h) h
  exact Thm.conjI (by otype) (by otype)
    (mkEv (by otype) hdke1 (Thm.conjE1 (by otype) (by otype) se))
    (mkEv (by otype) hdke2 (Thm.conjE2 (by otype) (by otype) se))

/-! #### 3.2 Core rules: `appDF`, `lamDF`, `beta`, `eta` -/

private theorem not_Case4BaseT_of_isLarge_dom_zero {Γ : List VExpr} {D B γ : VExpr}
    (hD : Tm envM Γ D) (hB : Tm envM Γ B) (hγ : Tm envM Γ γ)
    (hDsm : Thm envM Γ (isLargeT D γ =ₒ zero)) :
    Thm envM Γ (¬ₒ (Case4BaseT (piE D B) =ₒ zero)) := by
  ointro_c hcb; olift_c hDsm
  obtain ⟨_, hu2, _⟩ := Case4BaseT_elim (piETy (weakNat hD) (weakNat hB)) hcb
  have hD_eq := Case4BaseT_dom_eq (piETy (weakNat hD) (weakNat hB)) hcb
  orw_ [fst_div7_pi (weakNat hD) (weakNat hB)] at hD_eq
  orw_ [fst_div7_pi (weakNat hD) (weakNat hB)] at hu2
  have hlgM := isLargeT_motiveTyT_u2 (by otype) (weakNat hγ) hu2
  orw_ [hD_eq, hlgM] at hDsm
  exact (lit_ne (by decide : 1 ≠ 0)).mp hDsm

private theorem ev_appDF_apply_base {Γ : List VExpr} {Δ D' B' f' a' st cf ca : VExpr}
    (hΔ : Tm envM Γ Δ) (hD' : Tm envM Γ D') (hB' : Tm envM Γ B')
    (hf' : Tm envM Γ f') (ha' : Tm envM Γ a') (hst : Tm envM Γ st)
    (hcf : Tm envM Γ cf) (hca : Tm envM Γ ca)
    (hch : Thm envM Γ (CtxHygieneT Δ))
    (hcb : Thm envM Γ (Case4BaseT (piE D' B') =ₒ zero))
    (hfla' : Thm envM Γ (S (flevelT a' (stγ st)) =ₒ flevelT D' (stγ st)))
    (ha'ns : Thm envM Γ (NoLargeSortT a' =ₒ zero))
    (hkrf : Thm envM Γ (KrCasesOKFull Δ f' f' (piE D' B') st))
    (hkra : Thm envM Γ (KrCasesOKFull Δ a' a' D' st))
    (hsma : Thm envM Γ (SmallTyOK a' Δ st))
    (hdca : Thm envM Γ (BDeriv natT Δ ca ca natCode))
    (hdapp : Thm envM Γ (BDeriv natT Δ (appTT cf ca) (appTT cf ca) natCode))
    (hevf : Thm envM Γ (EvCasesOK Δ f' (piE D' B') st cf)) :
    Thm envM Γ (EvCasesOK Δ (appE f' a') (instT B' a' zero) st (appTT cf ca)) := by
  have hpi_2lg := Case4BaseT_flevel2_isLarge_pos (piETy hD' hB') (stγTy hst) hcb
  have hpi2 := Thm.conjE1 (by otype) (by otype) hpi_2lg
  have hpi_lg := Thm.conjE2 (by otype) (by otype) hpi_2lg
  obtain ⟨_, hu2, _⟩ := Case4BaseT_elim (piETy hD' hB') hcb
  have hD_eq0 := Case4BaseT_dom_eq (piETy hD' hB') hcb
  orw_ [fst_div7_pi hD' hB'] at hD_eq0
  orw_ [fst_div7_pi hD' hB'] at hu2
  have hD_eq := hD_eq0
  have hflD3 : Thm envM Γ (flevelT D' (stγ st) =ₒ lit 3) := by
    orw_ [hD_eq]; exact flevelT_motiveTyT_u2 (by otype) (stγTy hst) hu2
  have hfla2 : Thm envM Γ (flevelT a' (stγ st) =ₒ lit 2) := by
    orw_ [hflD3] at hfla'; exact (succ_inj (by otype) (litTy 2)).mp hfla'
  have hac_a := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkra))
  have hinst_info := krT_inst_Case4BaseT_body (piETy hD' hB') ha' hst hcb hfla2 hac_a
  dsimp only at hinst_info
  orw_ [snd_div7_pi hD' hB'] at hinst_info
  have hflB2 := Thm.conjE1 (by otype) (by otype) hinst_info
  have hsmB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hinst_info)
  have hvm : Thm envM Γ (ValidMotive Δ st (fst (Obj.div 7 (piE D' B'))) a' ca) := by
    orw_ [fst_div7_pi hD' hB']; unfold ValidMotive
    exact Thm.conjI (by otype) (by otype) ha'ns (Thm.conjI (by otype) (by otype) hfla2
      (Thm.conjI (by otype) (by otype) hkra (Thm.conjI (by otype) (by otype) hsma hdca)))
  unfold EvCasesOK at hevf
  have hevf4 := ((Thm.conjE2 (by otype) (by otype) hevf).mp hpi2).mp hpi_lg
  unfold EvCase4OK at hevf4
  have hsp0a := Thm.allE (Thm.allE (Thm.allE hevf4 Obj.zeroTy) hΔ) hst; onorm_c at hsp0a
  have hsp0 := Thm.allE ((hsp0a.mp (PrefixLiftRel_zero hΔ hst)).mp hch) Obj.zeroTy
  onorm_c at hsp0
  orw_ [liftT_zero_n (piETy hD' hB') Obj.zeroTy, liftT_zero_n (krTTy hf' hst) Obj.zeroTy, liftT_zero_n hcf Obj.zeroTy] at hsp0
  have huf := Thm.conjE1 (by otype) (by otype)
    ((Thm.iffE1 (by otype) (by otype) (EvCase4At_unfold Obj.zeroTy hΔ hst (piETy hD' hB') (krTTy hf' hst) hcf)).mp hsp0)
  have hbase0 := Thm.allE (Thm.allE ((huf.mp (Thm.refl Obj.zeroTy)).mp hcb) ha') hca; onorm_c at hbase0
  have hbase := hbase0.mp hvm
  orw_ [snd_div7_pi hD' hB'] at hbase
  have hev_instL := (Thm.conjE2 (by otype) (by otype) hbase).mp hflB2
  have hkra_kr := Thm.conjE1 (by otype) (by otype) hkra
  unfold KrCasesOK at hkra_kr
  have hka3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkra_kr))).mp hflD3
  unfold KrCase3OK at hka3
  have hle1_v := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hka3)
  have hdk_a := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hka3)))
  have hdr_a := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hka3)))
  have hkrD_v : Thm envM Γ (instL1T (krT D' st) (krLevelT a' st) =ₒ motiveTyT (krLevelT a' st)) := by
    orw_ [hD_eq, krT_motiveTyT_u2 (by otype) hst hu2, instL1T_motiveTyT_param0 (by otype)]
  have hdk_a' := bcongr_ty hkrD_v hdk_a
  have hrzD_v : Thm envM Γ (rzFamTyT D' st (krT a' st) =ₒ
      piE natCode (piE (appE (liftT (lit 1) (krT a' st) zero) (bvarE zero)) predTyCode)) := by
    orw_ [hD_eq]; exact rzFamTyT_motiveTyT (by otype) hst (krTTy ha' hst)
  have hdr_a' := bcongr_ty hrzD_v hdr_a
  have hkrf_kr := Thm.conjE1 (by otype) (by otype) hkrf
  unfold KrCasesOK at hkrf_kr
  have hk4 := ((Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkrf_kr))).mp hpi2).mp hpi_lg
  unfold KrCase4OK at hk4
  have hc4ac := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk4)
  unfold Case4AppCompat at hc4ac
  have hc4_0a := Thm.allE (Thm.allE (Thm.allE hc4ac Obj.zeroTy) hΔ) hst
  onorm_c at hc4_0a
  have hc4_0 := ((hc4_0a.mp (CtxExtRel_zero hΔ)).mp (LiftStRel_zero hst)).mp
    (by orw_ [liftT_zero_n (piETy hD' hB') Obj.zeroTy]; exact hcb)
  have hc4_Pa := Thm.allE (Thm.conjE2 (by otype) (by otype) hc4_0) ha'
  onorm_c at hc4_Pa
  have hc4_P := ((hc4_Pa.mp hfla2).mp hle1_v).mp hdk_a'
  have hA_v_pi := Case4BaseT_instL1T_krT_pi (piETy hD' hB') hst (krLevelTTy ha' hst) hcb
  have hmot_tm : Tm envM Γ (motiveTyT (krLevelT a' st)) := by otype
  have hbody_tm : Tm envM Γ (snd (Obj.div 7 (instL1T (krT (piE D' B') st) (krLevelT a' st)))) := by otype
  orw_ [liftT_zero_n (piETy hD' hB') Obj.zeroTy] at hc4_P
  orw_ [hA_v_pi] at hc4_P
  orw_ [snd_div7_pi hmot_tm hbody_tm] at hc4_P
  orw_ [liftT_zero_n hf' Obj.zeroTy] at hc4_P
  have hkr_B_eq := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hinst_info))
  orw_ [← hkr_B_eq] at hc4_P
  have hb_inst := Thm.conjE1 (by otype) (by otype)
    (BaseSmallTyOK_Case4BaseT_instP hD' hB' ha' hΔ hst hcb ha'ns hfla2 hac_a hle1_v hdk_a' hdr_a')
  unfold BaseTyOK at hb_inst
  have hexB := ((Thm.conjE2 (by otype) (by otype) hb_inst).mp hflB2).mp hsmB
  have hev2 : Thm envM Γ (BInhabT Δ (EvT (appE (rzT (instT B' a' zero) st) (krT (appE f' a') st)) (appTT cf ca))) := by
    refine Thm.exEHT (by otype) (by otype) hexB (fun _ hw => ?_)
    onorm_c at hw ⊢
    olift_c hc4_P; olift_c hc4_P; olift_c hdapp; olift_c hdapp; olift_c hev_instL; olift_c hev_instL
    have hdrB := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw)
    have happ_rz := bcongr_inst_predTy
      (BDeriv.appDF (by otype) (by otype) predTyCodeTy (by otype) (by otype) (by otype) (by otype)
        hdrB (BDeriv.symm (by otype) (by otype) (by otype) (by otype) hc4_P))
    exact BInhabT_Ev_defeq (by otype) (by otype) (by otype) (by otype) (by otype) happ_rz hdapp hev_instL
  unfold EvCasesOK EvCasesSmallOK
  refine Thm.conjI (by otype) (by otype)
    (Thm.conjI (by otype) (by otype)
      (by ointro_c hf1; olift_c hflB2; orw_ [hflB2] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype))
      (by ointro_c _h; ointro_c _h; olift_c hev2; olift_c hev2; exact hev2))
    (by ointro_c _h; ointro_c hlg; olift_c hsmB; olift_c hsmB; orw_ [hsmB] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))

private theorem ev_appDF_apply {Γ : List VExpr} {Δ D' B' f' a' st cf ca : VExpr}
    (hΔ : Tm envM Γ Δ) (hD' : Tm envM Γ D') (hB' : Tm envM Γ B')
    (hf' : Tm envM Γ f') (ha' : Tm envM Γ a') (hst : Tm envM Γ st)
    (hcf : Tm envM Γ cf) (hca : Tm envM Γ ca)
    (hch : Thm envM Γ (CtxHygieneT Δ))
    (hpi_ok : Thm envM Γ (NoLargeSortT D' =ₒ zero ∨ₒ Case4BaseT (piE D' B') =ₒ zero))
    (hD'le2_imp : Thm envM Γ (NoLargeSortT D' =ₒ zero →ₒ flevelT D' (stγ st) ≤ₒ lit 2))
    (hfla' : Thm envM Γ (S (flevelT a' (stγ st)) =ₒ flevelT D' (stγ st)))
    (hflf' : Thm envM Γ (S (flevelT f' (stγ st)) =ₒ flevelT (piE D' B') (stγ st)))
    (ha'ns : Thm envM Γ (NoLargeSortT a' =ₒ zero))
    (hkrf : Thm envM Γ (KrCasesOKFull Δ f' f' (piE D' B') st))
    (hkra : Thm envM Γ (KrCasesOKFull Δ a' a' D' st))
    (hsmPi : Thm envM Γ (SmallTyOK (piE D' B') Δ st))
    (hsma : Thm envM Γ (SmallTyOK a' Δ st))
    (hdcf : Thm envM Γ (BDeriv natT Δ cf cf natCode))
    (hdca : Thm envM Γ (BDeriv natT Δ ca ca natCode))
    (hevf : Thm envM Γ (EvCasesOK Δ f' (piE D' B') st cf))
    (heva : Thm envM Γ (EvCasesSmallOK Δ a' D' st ca)) :
    Thm envM Γ (EvCasesOK Δ (appE f' a') (instT B' a' zero) st (appTT cf ca)) := by
  have hdapp : Thm envM Γ (BDeriv natT Δ (appTT cf ca) (appTT cf ca) natCode) :=
    BDeriv_appTT_defeq hΔ hcf hcf hca hca hdcf hdca
  refine Thm.disjEH (by otype) (by otype) (by otype) hpi_ok ?_ ?_
  · -- Subcase A: small domain (`NoLargeSortT D' = 0`)
    intro hD'ns
    olift_c hch; olift_c hD'le2_imp; olift_c hfla'; olift_c hflf'; olift_c ha'ns
    olift_c hkrf; olift_c hkra; olift_c hsmPi; olift_c hsma; olift_c hdcf; olift_c hdca; olift_c hdapp
    olift_c hevf; olift_c heva
    onorm_c at hD'ns ⊢
    let ΓA := (fun {Γ} (_ : Thm envM Γ _) => Γ) hD'ns
    have hD'sm := isLargeT_zero_of_NoLargeSortT (by otype : Tm envM ΓA D'.lift) (by otype : Tm envM ΓA (stγ st.lift)) hD'ns
    have ha'sm := isLargeT_zero_of_NoLargeSortT (by otype : Tm envM ΓA a'.lift) (by otype : Tm envM ΓA (stγ st.lift)) ha'ns
    have hD'ge1 : Thm envM ΓA (lit 1 ≤ₒ flevelT D'.lift (stγ st.lift)) := by
      orw_ [← hfla']; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
    have hD'le2 : Thm envM ΓA (flevelT D'.lift (stγ st.lift) ≤ₒ lit 2) := hD'le2_imp.mp hD'ns
    have hD'1or2 : Thm envM ΓA (flevelT D'.lift (stγ st.lift) =ₒ lit 1 ∨ₒ flevelT D'.lift (stγ st.lift) =ₒ lit 2) :=
      Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 2) hD'le2)
        (fun h2 => by onorm_c at h2 ⊢; exact Thm.disjI2 (by otype) (by otype) h2)
        (fun hlt2 => by
          onorm_c at hlt2 ⊢; olift_c hD'ge1; have hle1 := le_of_succ_le_succ (by otype) (litTy 1) hlt2
          exact Thm.disjI1 (by otype) (by otype) (le_antisymm (by otype) (litTy 1) hle1 hD'ge1))
    have hfla_sub : Thm envM ΓA (flevelT a'.lift (stγ st.lift) =ₒ sub (flevelT D'.lift (stγ st.lift)) (lit 1)) := by
      orw_ [← hfla', sub_one_succ]
    have hfla_le1 : Thm envM ΓA (flevelT a'.lift (stγ st.lift) ≤ₒ lit 1) := by
      orw_ [← hfla'] at hD'le2; exact le_of_succ_le_succ (by otype) (litTy 1) hD'le2
    have hfla_sub1 : Thm envM ΓA (sub (flevelT a'.lift (stγ st.lift)) (lit 1) =ₒ zero) := hfla_le1
    have hfl_inst : Thm envM ΓA (flevelT (instT B'.lift a'.lift zero) (stγ st.lift) =ₒ flevelT (piE D'.lift B'.lift) (stγ st.lift)) := by
      unfold piE tagT; orw_ [flevelT_forallE (by otype) (by otype) (by otype), flevelT_inst_zero (by otype) (by otype) (by otype), hfla_sub]
    have hkra_kr := Thm.conjE1 (by otype) (by otype) hkra
    have hac_a := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkra))
    have hkrf_kr := Thm.conjE1 (by otype) (by otype) hkrf
    have hac_f := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkrf))
    have ha_wf := instL1T_self_of_kr_small (by otype) (by otype) (by otype) (by otype) hch hD'ge1 hD'le2 hD'sm hfla' hkra_kr
    have hkr_Binst := krT_inst_zero_small (by otype : Tm envM ΓA B'.lift) (by otype) (by otype) (by otype) hfla_sub hfla_sub1 ha'sm hac_a ha_wf
    have hrz_Binst := rzT_inst_zero_small (by otype : Tm envM ΓA B'.lift) (by otype) (by otype) (by otype) hfla_sub hfla_sub1 ha'sm hac_a ha_wf
    have hlg_eq : Thm envM ΓA (flevelT (instT B'.lift a'.lift zero) (stγ st.lift) =ₒ lit 2 →ₒ
        isLargeT (instT B'.lift a'.lift zero) (stγ st.lift) =ₒ isLargeT (piE D'.lift B'.lift) (stγ st.lift)) := by
      dsimp only [ΓA] at hfla_sub hD'sm ha'sm ⊢
      ointro_c hf2; olift_c hfla_sub; olift_c hD'sm; olift_c ha'sm
      let ΓA1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hf2
      have hi := isLargeT_inst_zero (by otype : Tm envM ΓA1 B'.lift.lift) (by otype) (by otype) ha'sm
      have hfB : Thm envM ΓA1 (flevelT B'.lift.lift (S (pair (sub (flevelT D'.lift.lift (stγ st.lift.lift)) (lit 1)) (stγ st.lift.lift))) =ₒ lit 2) := by
        orw_ [flevelT_inst_zero (by otype) (by otype) (by otype), hfla_sub] at hf2; exact hf2
      orw_ [isLargeT_pi (by otype) (by otype) (by otype), hfB, lit_sub 2 1, hD'sm, ifzT_zero]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, hi, hfla_sub]; exact Thm.refl (by otype)
    have hkr_app2 : Thm envM ΓA (flevelT (instT B'.lift a'.lift zero) (stγ st.lift) =ₒ lit 2 →ₒ
        krT (appE f'.lift a'.lift) st.lift =ₒ appE (krT f'.lift st.lift) (krT a'.lift st.lift)) := by
      dsimp only [ΓA] at hfl_inst hflf' hfla_le1 hac_f ⊢
      ointro_c hf2; olift_c hfl_inst; olift_c hflf'; olift_c hfla_le1; olift_c hac_f
      orw_ [hfl_inst] at hf2; orw_ [hf2] at hflf'
      let ΓA2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hf2
      have hf1 : Thm envM ΓA2 (flevelT f'.lift.lift (stγ st.lift.lift) =ₒ lit 1) := (succ_inj (by otype) (litTy 1)).mp hflf'
      unfold AppCompatAll at hac_f
      have s := Thm.allE (Thm.allE (Thm.allE hac_f Obj.zeroTy) (by otype : Tm envM ΓA2 st.lift.lift)) (by otype : Tm envM ΓA2 a'.lift.lift)
      onorm_c at s; orw_ [liftT_zero_n (by otype) Obj.zeroTy] at s
      have hk := krT_of_krRzT_app_norm (by otype) (by otype) (by otype) (by otype) s
      orw_ [hk, hf1]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
      have hpos : Thm envM ΓA2 (zero <ₒ sub (lit 2) (flevelT a'.lift.lift (stγ st.lift.lift))) := by
        exact Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 1) hfla_le1)
          (fun h1 => by onorm_c at h1 ⊢; orw_ [h1, lit_sub 2 1]; exact zero_lt_succ Obj.zeroTy)
          (fun hlt1 => by
            onorm_c at hlt1 ⊢
            have h0 := le_of_succ_le_succ (by otype) Obj.zeroTy hlt1
            have hz := le_antisymm (by otype) Obj.zeroTy h0 (zero_le (by otype))
            orw_ [hz, sub_zero (litTy 2)]; exact zero_lt_succ (litTy 1))
      dsimp only [ΓA2] at hpos ⊢
      exact cases_zero_succ (by otype : Tm envM _ (sub (lit 2) (flevelT a'.lift.lift (stγ st.lift.lift)))) (by otype)
        (by ointro_c hz; olift_c hpos; orw_ [hz] at hpos; exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype))
        (by ointro_c; ointro_c hS; orw_ [hS, ifzT_succ])
    unfold EvCasesOK EvCasesSmallOK
    refine Thm.conjI (by otype) (by otype) ?_ ?_
    refine Thm.conjI (by otype) (by otype) ?_ ?_
    · -- Case 1: `flevel (instT B' a' 0) = 1`
      dsimp only [ΓA] at hfl_inst hD'1or2 hD'ns hD'sm hsmPi hfla_sub hkr_Binst hkra_kr hdcf hdca hevf heva ⊢
      ointro_c hf1
      olift_c hfl_inst; olift_c hD'1or2; olift_c hD'ns; olift_c hD'sm; olift_c hsmPi; olift_c hfla_sub; olift_c hkr_Binst
      olift_c hkra_kr; olift_c hdcf; olift_c hdca; olift_c hevf; olift_c heva
      let ΓA_c1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hf1
      have hpi1 : Thm envM ΓA_c1 (flevelT (piE D'.lift.lift B'.lift.lift) (stγ st.lift.lift) =ₒ lit 1) := by
        orw_ [← hfl_inst]; exact hf1
      have hB1 : Thm envM ΓA_c1 (flevelT B'.lift.lift (S (pair (sub (flevelT D'.lift.lift (stγ st.lift.lift)) (lit 1)) (stγ st.lift.lift))) =ₒ lit 1) := by
        have h := hpi1; unfold piE tagT at h; orw_ [flevelT_forallE (by otype) (by otype) (by otype)] at h; exact h
      dsimp only [ΓA_c1] at hpi1 hB1 ⊢
      have hsm_pi := ((SmallTyOK_pi_mp (by otype : Tm envM _ D'.lift.lift) (by otype : Tm envM _ B'.lift.lift)
        (by otype : Tm envM _ Δ.lift.lift) (by otype : Tm envM _ st.lift.lift) hsmPi).mp hD'ns).mp (Thm.disjI1 (by otype) (by otype) hpi1)
      have hbD := Thm.conjE1 (by otype) (by otype) hsm_pi
      have hbB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hsm_pi)
      unfold BaseTyOK at hbD hbB
      have hevf1 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hevf)).mp hpi1
      refine Thm.disjEH (by otype) (by otype) (by otype) hD'1or2 ?_ ?_
      · -- `flevel D' = 1`
        intro hD1
        olift_c hB1; olift_c hbD; olift_c hbB; olift_c hfla_sub; olift_c hkr_Binst; olift_c hdcf; olift_c hdca; olift_c hevf1; olift_c heva
        onorm_c at hD1 ⊢
        let ΓA_d1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hD1
        have hdkD : Thm envM ΓA_d1 (BDeriv natT Δ.lift.lift.lift (krT D'.lift.lift.lift st.lift.lift.lift) (krT D'.lift.lift.lift st.lift.lift.lift) predTyCode) :=
          (Thm.conjE1 (by otype) (by otype) hbD).mp hD1
        have hdom_eq : Thm envM ΓA_d1 (domT D'.lift.lift.lift st.lift.lift.lift =ₒ trueST) := by
          unfold domT; orw_ [hD1, lit_sub 1 1, ifzT_zero]
        have hB1' : Thm envM ΓA_d1 (flevelT B'.lift.lift.lift (stγ (extSt D'.lift.lift.lift st.lift.lift.lift)) =ₒ lit 1) := by
          unfold extSt; orw_ [stγ_pack]; exact hB1
        have hdkB : Thm envM ΓA_d1 (BDeriv natT (S (pair trueST Δ.lift.lift.lift)) (krT B'.lift.lift.lift (extSt D'.lift.lift.lift st.lift.lift.lift))
            (krT B'.lift.lift.lift (extSt D'.lift.lift.lift st.lift.lift.lift)) predTyCode) := by
          have h := (Thm.conjE1 (by otype) (by otype) hbB).mp hB1'; orw_ [hdom_eq] at h; exact h
        have hkr_pi : Thm envM ΓA_d1 (krT (piE D'.lift.lift.lift B'.lift.lift.lift) st.lift.lift.lift =ₒ
            krPiPropSmallT (krT D'.lift.lift.lift st.lift.lift.lift) (krT B'.lift.lift.lift (extSt D'.lift.lift.lift st.lift.lift.lift))) := by
          orw_ [krT_pi (by otype) (by otype) (by otype), hB1, eqzT_refl (litTy 1), hD1, lit_sub 1 1]
          rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_zero, ifzT_zero]
        orw_ [hkr_pi] at hevf1
        have heva1 := (Thm.conjE1 (by otype) (by otype) heva).mp hD1
        have hres := BInhabT_Ev_krPiPropSmallT_elim (by otype) (by otype) (by otype) (by otype) (by otype)
          hdkD hdkB hdcf hdca hevf1 heva1
        have ha0 : Thm envM ΓA_d1 (flevelT a'.lift.lift.lift (stγ st.lift.lift.lift) =ₒ zero) := by
          orw_ [hfla_sub, hD1, lit_sub 1 1]
        have hkra_t : Thm envM ΓA_d1 (krT a'.lift.lift.lift st.lift.lift.lift =ₒ trueIT) :=
          krT_eq_trueIT_of_flevel_zero (by otype) (by otype) ha0
        orw_ [hkr_Binst, hkra_t]; exact hres
      · -- `flevel D' = 2`
        intro hD2
        olift_c hB1; olift_c hbD; olift_c hbB; olift_c hD'sm; olift_c hkr_Binst; olift_c hkra_kr; olift_c hdcf; olift_c hdca; olift_c hevf1; olift_c heva
        onorm_c at hD2 ⊢
        let ΓA_d2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hD2
        have hdom_eq : Thm envM ΓA_d2 (domT D'.lift.lift.lift st.lift.lift.lift =ₒ krT D'.lift.lift.lift st.lift.lift.lift) := by
          unfold domT; orw_ [hD2, lit_sub 2 1]; rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
        have hB1' : Thm envM ΓA_d2 (flevelT B'.lift.lift.lift (stγ (extSt D'.lift.lift.lift st.lift.lift.lift)) =ₒ lit 1) := by
          unfold extSt; orw_ [stγ_pack]; exact hB1
        have hdkB : Thm envM ΓA_d2 (BDeriv natT (S (pair (krT D'.lift.lift.lift st.lift.lift.lift) Δ.lift.lift.lift))
            (krT B'.lift.lift.lift (extSt D'.lift.lift.lift st.lift.lift.lift))
            (krT B'.lift.lift.lift (extSt D'.lift.lift.lift st.lift.lift.lift)) predTyCode) := by
          have h := (Thm.conjE1 (by otype) (by otype) hbB).mp hB1'; orw_ [hdom_eq] at h; exact h
        have hkr_pi : Thm envM ΓA_d2 (krT (piE D'.lift.lift.lift B'.lift.lift.lift) st.lift.lift.lift =ₒ
            krPiPropLargeT (krT D'.lift.lift.lift st.lift.lift.lift) (rzT D'.lift.lift.lift st.lift.lift.lift)
              (krT B'.lift.lift.lift (extSt D'.lift.lift.lift st.lift.lift.lift))) := by
          orw_ [krT_pi (by otype) (by otype) (by otype), hB1, eqzT_refl (litTy 1), hD2, lit_sub 2 1]
          rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_zero, ifzT_succ]
        dsimp only [ΓA_d2] at hdom_eq hB1' hdkB hkr_pi ⊢
        orw_ [hkr_pi] at hevf1
        have heva2 := ((Thm.conjE2 (by otype) (by otype) heva).mp hD2).mp hD'sm
        unfold KrCasesOK at hkra_kr
        have hka2 := ((Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkra_kr)).mp hD2).mp hD'sm
        unfold KrCase2OK at hka2
        have hdka := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hka2)
        have hexD := ((Thm.conjE2 (by otype) (by otype) hbD).mp hD2).mp hD'sm
        refine Thm.exEHT (by otype) (by otype) hexD (fun _ hw => ?_)
        onorm_c at hw ⊢
        olift_c hdkB; olift_c hdkB; olift_c hdka; olift_c hdka; olift_c hdcf; olift_c hdcf; olift_c hdca; olift_c hdca
        olift_c hevf1; olift_c hevf1; olift_c heva2; olift_c heva2; olift_c hkr_Binst; olift_c hkr_Binst
        have hluD := Thm.conjE1 (by otype) (by otype) hw
        have hdkD := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw)
        have hdrD := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw)
        orw_ [hkr_Binst]
        exact BInhabT_Ev_krPiPropLargeT_elim (by otype) (by otype) (by otype) (by otype) (by otype)
          (by otype) (by otype) (by otype) hluD hdkD hdrD hdkB hdcf hdka hdca hevf1 heva2
    · -- Case 2: `flevel (instT B' a' 0) = 2 ∧ isLarge (instT B' a' 0) = 0`
      dsimp only [ΓA] at hfl_inst hlg_eq hkr_app2 hD'1or2 hD'ns hD'sm hsmPi hfla_sub hrz_Binst hkrf_kr hkra_kr hdcf hdca hevf heva ⊢
      ointro_c hf2; ointro_c hsm2
      olift_c hfl_inst; olift_c hfl_inst; olift_c hlg_eq; olift_c hlg_eq; olift_c hkr_app2; olift_c hkr_app2
      olift_c hD'1or2; olift_c hD'1or2; olift_c hD'ns; olift_c hD'ns; olift_c hD'sm; olift_c hD'sm
      olift_c hsmPi; olift_c hsmPi; olift_c hfla_sub; olift_c hfla_sub; olift_c hrz_Binst; olift_c hrz_Binst
      olift_c hkrf_kr; olift_c hkrf_kr; olift_c hkra_kr; olift_c hkra_kr
      olift_c hdcf; olift_c hdcf; olift_c hdca; olift_c hdca; olift_c hevf; olift_c hevf; olift_c heva; olift_c heva; olift_c hf2
      let ΓA_c2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hsm2
      have hpi2 : Thm envM ΓA_c2 (flevelT (piE D'.lift.lift.lift B'.lift.lift.lift) (stγ st.lift.lift.lift) =ₒ lit 2) := by
        orw_ [← hfl_inst]; exact hf2
      have hpi_sm : Thm envM ΓA_c2 (isLargeT (piE D'.lift.lift.lift B'.lift.lift.lift) (stγ st.lift.lift.lift) =ₒ zero) := by
        orw_ [← hlg_eq.mp hf2]; exact hsm2
      have hB2 : Thm envM ΓA_c2 (flevelT B'.lift.lift.lift (S (pair (sub (flevelT D'.lift.lift.lift (stγ st.lift.lift.lift)) (lit 1)) (stγ st.lift.lift.lift))) =ₒ lit 2) := by
        have h := hpi2; unfold piE tagT at h; orw_ [flevelT_forallE (by otype) (by otype) (by otype)] at h; exact h
      have hBsm : Thm envM ΓA_c2 (isLargeT B'.lift.lift.lift (S (pair (sub (flevelT D'.lift.lift.lift (stγ st.lift.lift.lift)) (lit 1)) (stγ st.lift.lift.lift))) =ₒ zero) := by
        have h := hpi_sm; orw_ [isLargeT_pi (by otype) (by otype) (by otype), hB2, lit_sub 2 1, hD'sm, ifzT_zero] at h
        rw [show lit 1 = S zero from rfl] at h; orw_ [ifzT_succ] at h; exact h
      have hsm_pi := ((SmallTyOK_pi_mp (by otype : Tm envM ΓA_c2 D'.lift.lift.lift) (by otype : Tm envM ΓA_c2 B'.lift.lift.lift)
        (by otype : Tm envM ΓA_c2 Δ.lift.lift.lift) (by otype : Tm envM ΓA_c2 st.lift.lift.lift) hsmPi).mp hD'ns).mp
        (Thm.disjI2 (by otype) (by otype) (Thm.conjI (by otype) (by otype) hpi2 hpi_sm))
      have hbD := Thm.conjE1 (by otype) (by otype) hsm_pi
      have hbB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hsm_pi)
      unfold BaseTyOK at hbD hbB
      have hevf2 := ((Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hevf)).mp hpi2).mp hpi_sm
      unfold KrCasesOK at hkrf_kr
      have hkf2 := ((Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkrf_kr)).mp hpi2).mp hpi_sm
      unfold KrCase2OK at hkf2
      have hdkf := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkf2)
      have hka_app := hkr_app2.mp hf2
      have hB2' : Thm envM ΓA_c2 (flevelT B'.lift.lift.lift (stγ (extSt D'.lift.lift.lift st.lift.lift.lift)) =ₒ lit 2) := by
        unfold extSt; orw_ [stγ_pack]; exact hB2
      have hBsm' : Thm envM ΓA_c2 (isLargeT B'.lift.lift.lift (stγ (extSt D'.lift.lift.lift st.lift.lift.lift)) =ₒ zero) := by
        unfold extSt; orw_ [stγ_pack]; exact hBsm
      have hexB := ((Thm.conjE2 (by otype) (by otype) hbB).mp hB2').mp hBsm'
      dsimp only [ΓA_c2] at hpi2 hpi_sm hB2 hBsm hbD hbB hevf2 hkf2 hdkf hka_app hB2' hBsm' hexB ⊢
      refine Thm.disjEH (by otype) (by otype) (by otype) hD'1or2 ?_ ?_
      · -- `flevel D' = 1`
        intro hD1
        olift_c hB2; olift_c hbD; olift_c hexB; olift_c hfla_sub; olift_c hrz_Binst; olift_c hka_app; olift_c hdkf
        olift_c hdcf; olift_c hdca; olift_c hevf2; olift_c heva
        onorm_c at hD1 ⊢
        let ΓA_c2_d1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hD1
        have hdkD : Thm envM ΓA_c2_d1 (BDeriv natT Δ.lift.lift.lift.lift (krT D'.lift.lift.lift.lift st.lift.lift.lift.lift) (krT D'.lift.lift.lift.lift st.lift.lift.lift.lift) predTyCode) :=
          (Thm.conjE1 (by otype) (by otype) hbD).mp hD1
        have hdom_eq : Thm envM ΓA_c2_d1 (domT D'.lift.lift.lift.lift st.lift.lift.lift.lift =ₒ trueST) := by
          unfold domT; orw_ [hD1, lit_sub 1 1, ifzT_zero]
        have hkr_pi : Thm envM ΓA_c2_d1 (krT (piE D'.lift.lift.lift.lift B'.lift.lift.lift.lift) st.lift.lift.lift.lift =ₒ
            piE trueST (krT B'.lift.lift.lift.lift (extSt D'.lift.lift.lift.lift st.lift.lift.lift.lift))) := by
          have hne21 : Thm envM ΓA_c2_d1 (zero <ₒ eqzT (lit 2) (lit 1)) := eqzT_pos_of_ne (litTy 2) (litTy 1) (lit_ne (by decide))
          orw_ [krT_pi (by otype) (by otype) (by otype), hB2, hD1, lit_sub 1 1]
          rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ]
          rw [show S (lit 1) = lit 2 from rfl]; orw_ [ifzT_of_pos (hpos := hne21), ifzT_zero]
        have hrz_pi : Thm envM ΓA_c2_d1 (rzT (piE D'.lift.lift.lift.lift B'.lift.lift.lift.lift) st.lift.lift.lift.lift =ₒ
            rzPiSmallT (krT D'.lift.lift.lift.lift st.lift.lift.lift.lift)
              (krT B'.lift.lift.lift.lift (extSt D'.lift.lift.lift.lift st.lift.lift.lift.lift))
              (rzT B'.lift.lift.lift.lift (extSt D'.lift.lift.lift.lift st.lift.lift.lift.lift))) := by
          orw_ [rzT_pi (by otype) (by otype) (by otype), hB2, lit_sub 2 1, hD1, lit_sub 1 1]
          rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_zero]
        orw_ [hkr_pi] at hdkf; orw_ [hrz_pi] at hevf2; orw_ [hdom_eq] at hexB
        have heva1 := (Thm.conjE1 (by otype) (by otype) heva).mp hD1
        have ha0 : Thm envM ΓA_c2_d1 (flevelT a'.lift.lift.lift.lift (stγ st.lift.lift.lift.lift) =ₒ zero) := by
          orw_ [hfla_sub, hD1, lit_sub 1 1]
        have hkra_t : Thm envM ΓA_c2_d1 (krT a'.lift.lift.lift.lift st.lift.lift.lift.lift =ₒ trueIT) :=
          krT_eq_trueIT_of_flevel_zero (by otype) (by otype) ha0
        dsimp only [ΓA_c2_d1] at hdkD hdom_eq hkr_pi hrz_pi heva1 ha0 hkra_t hdkf hevf2 hexB ⊢
        refine Thm.exEHT (by otype) (by otype) hexB (fun _ hwB => ?_)
        onorm_c at hwB ⊢
        olift_c hdkD; olift_c hdkD; olift_c hdkf; olift_c hdkf; olift_c hdcf; olift_c hdcf; olift_c hdca; olift_c hdca
        olift_c hevf2; olift_c hevf2; olift_c heva1; olift_c heva1; olift_c hrz_Binst; olift_c hrz_Binst
        olift_c hka_app; olift_c hka_app; olift_c hkra_t; olift_c hkra_t
        have hluB := Thm.conjE1 (by otype) (by otype) hwB
        have hdkB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwB)
        have hdrB := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwB)
        orw_ [hrz_Binst, hka_app, hkra_t]
        exact BInhabT_Ev_rzPiSmallT_elim (by otype) (by otype) (by otype) (by otype) (by otype)
          (by otype) (by otype) (by otype) hluB hdkD hdkB hdrB hdkf hdcf hdca hevf2 heva1
      · -- `flevel D' = 2`
        intro hD2
        olift_c hB2; olift_c hbD; olift_c hexB; olift_c hD'sm; olift_c hrz_Binst; olift_c hka_app; olift_c hdkf
        olift_c hkra_kr; olift_c hdcf; olift_c hdca; olift_c hevf2; olift_c heva
        onorm_c at hD2 ⊢
        let ΓA_c2_d2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hD2
        have hdom_eq : Thm envM ΓA_c2_d2 (domT D'.lift.lift.lift.lift st.lift.lift.lift.lift =ₒ krT D'.lift.lift.lift.lift st.lift.lift.lift.lift) := by
          unfold domT; orw_ [hD2, lit_sub 2 1]; rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
        have hkr_pi : Thm envM ΓA_c2_d2 (krT (piE D'.lift.lift.lift.lift B'.lift.lift.lift.lift) st.lift.lift.lift.lift =ₒ
            piE (krT D'.lift.lift.lift.lift st.lift.lift.lift.lift) (krT B'.lift.lift.lift.lift (extSt D'.lift.lift.lift.lift st.lift.lift.lift.lift))) := by
          have hne21 : Thm envM ΓA_c2_d2 (zero <ₒ eqzT (lit 2) (lit 1)) := eqzT_pos_of_ne (litTy 2) (litTy 1) (lit_ne (by decide))
          orw_ [krT_pi (by otype) (by otype) (by otype), hB2, hD2, lit_sub 2 1]
          rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ]
          rw [show S (lit 1) = lit 2 from rfl]; orw_ [ifzT_of_pos (hpos := hne21)]
          rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
        have hrz_pi : Thm envM ΓA_c2_d2 (rzT (piE D'.lift.lift.lift.lift B'.lift.lift.lift.lift) st.lift.lift.lift.lift =ₒ
            rzPiLargeT (krT D'.lift.lift.lift.lift st.lift.lift.lift.lift) (rzT D'.lift.lift.lift.lift st.lift.lift.lift.lift)
              (krT B'.lift.lift.lift.lift (extSt D'.lift.lift.lift.lift st.lift.lift.lift.lift))
              (rzT B'.lift.lift.lift.lift (extSt D'.lift.lift.lift.lift st.lift.lift.lift.lift))) := by
          orw_ [rzT_pi (by otype) (by otype) (by otype), hB2, lit_sub 2 1, hD2, lit_sub 2 1]
          rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
        orw_ [hkr_pi] at hdkf; orw_ [hrz_pi] at hevf2; orw_ [hdom_eq] at hexB
        have heva2 := ((Thm.conjE2 (by otype) (by otype) heva).mp hD2).mp hD'sm
        unfold KrCasesOK at hkra_kr
        have hka2 := ((Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkra_kr)).mp hD2).mp hD'sm
        unfold KrCase2OK at hka2
        have hdka := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hka2)
        have hexD := ((Thm.conjE2 (by otype) (by otype) hbD).mp hD2).mp hD'sm
        dsimp only [ΓA_c2_d2] at hdom_eq hkr_pi hrz_pi hdkf hevf2 hexB heva2 hdka hexD ⊢
        refine Thm.exEHT (by otype) (by otype) hexD (fun _ hwD => ?_)
        onorm_c at hwD ⊢
        olift_c hexB; olift_c hexB; olift_c hdkf; olift_c hdkf; olift_c hdka; olift_c hdka
        olift_c hdcf; olift_c hdcf; olift_c hdca; olift_c hdca; olift_c hevf2; olift_c hevf2; olift_c heva2; olift_c heva2
        olift_c hrz_Binst; olift_c hrz_Binst; olift_c hka_app; olift_c hka_app
        refine Thm.exEHT (by otype) (by otype) hexB (fun _ hwB => ?_)
        onorm_c at hwB ⊢
        olift_c hwD; olift_c hwD; olift_c hdkf; olift_c hdkf; olift_c hdka; olift_c hdka
        olift_c hdcf; olift_c hdcf; olift_c hdca; olift_c hdca; olift_c hevf2; olift_c hevf2; olift_c heva2; olift_c heva2
        olift_c hrz_Binst; olift_c hrz_Binst; olift_c hka_app; olift_c hka_app
        have hluD := Thm.conjE1 (by otype) (by otype) hwD
        have hdkD := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwD)
        have hdrD := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwD)
        have hluB := Thm.conjE1 (by otype) (by otype) hwB
        have hdkB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwB)
        have hdrB := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwB)
        orw_ [hrz_Binst, hka_app]
        exact BInhabT_Ev_rzPiLargeT_elim (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
          (by otype) (by otype) (by otype) (by otype) hluD hluB hdkD hdrD hdkB hdrB hdkf hdcf hdka hdca hevf2 heva2
    · -- Case 4: `flevel (instT B' a' 0) = 2 ∧ 0 < isLarge (instT B' a' 0)`
      dsimp only [ΓA] at hfl_inst hlg_eq hkr_app2 hD'sm hD'1or2 ha'ns hfla_sub hkra hsma hdca heva hevf ⊢
      ointro_c hf2; ointro_c hlg2
      olift_c hfl_inst; olift_c hfl_inst; olift_c hlg_eq; olift_c hlg_eq; olift_c hkr_app2; olift_c hkr_app2
      olift_c hD'sm; olift_c hD'sm; olift_c hD'1or2; olift_c hD'1or2; olift_c ha'ns; olift_c ha'ns
      olift_c hfla_sub; olift_c hfla_sub; olift_c hkra; olift_c hkra; olift_c hsma; olift_c hsma
      olift_c hdca; olift_c hdca; olift_c heva; olift_c heva; olift_c hevf; olift_c hevf; olift_c hf2
      let ΓA_c4 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hlg2
      have hpi2 : Thm envM ΓA_c4 (flevelT (piE D'.lift.lift.lift B'.lift.lift.lift) (stγ st.lift.lift.lift) =ₒ lit 2) := by
        orw_ [← hfl_inst]; exact hf2
      have hpi_lg : Thm envM ΓA_c4 (zero <ₒ isLargeT (piE D'.lift.lift.lift B'.lift.lift.lift) (stγ st.lift.lift.lift)) := by
        orw_ [← hlg_eq.mp hf2]; exact hlg2
      have hevf4 := ((Thm.conjE2 (by otype) (by otype) hevf).mp hpi2).mp hpi_lg
      have hka_app := hkr_app2.mp hf2
      dsimp only [ΓA_c4] at hpi2 hpi_lg hevf4 hka_app ⊢
      unfold EvCase4OK at hevf4 ⊢
      ointro_c; ointro_c; ointro_c; ointro_c hpre; ointro_c hch'; ointro_c
      olift_c hevf4; olift_c hevf4; olift_c hevf4; olift_c hevf4; olift_c hevf4; olift_c hevf4
      olift_c hD'sm; olift_c hD'sm; olift_c hD'sm; olift_c hD'sm; olift_c hD'sm; olift_c hD'sm
      olift_c hD'1or2; olift_c hD'1or2; olift_c hD'1or2; olift_c hD'1or2; olift_c hD'1or2; olift_c hD'1or2
      olift_c ha'ns; olift_c ha'ns; olift_c ha'ns; olift_c ha'ns; olift_c ha'ns; olift_c ha'ns
      olift_c hfla_sub; olift_c hfla_sub; olift_c hfla_sub; olift_c hfla_sub; olift_c hfla_sub; olift_c hfla_sub
      olift_c hkra; olift_c hkra; olift_c hkra; olift_c hkra; olift_c hkra; olift_c hkra
      olift_c hsma; olift_c hsma; olift_c hsma; olift_c hsma; olift_c hsma; olift_c hsma
      olift_c hdca; olift_c hdca; olift_c hdca; olift_c hdca; olift_c hdca; olift_c hdca
      olift_c heva; olift_c heva; olift_c heva; olift_c heva; olift_c heva; olift_c heva
      olift_c hka_app; olift_c hka_app; olift_c hka_app; olift_c hka_app; olift_c hka_app; olift_c hka_app
      olift_c hpre; olift_c hpre; olift_c hch'
      let Γ4 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hch'
      have hctx := PrefixLiftRel_to_CtxExtRel (by otype) (by otype) (by otype) (by otype) (by otype) hpre
      have hlst := PrefixLiftRel_to_LiftStRel (by otype) (by otype) (by otype) (by otype) (by otype) hpre
      have hsp4_tm : Tm envM Γ4 (S (pair (pair (liftT (.bvar 5) a'.lift.lift.lift.lift.lift.lift.lift.lift.lift zero)
          (liftT (.bvar 5) ca.lift.lift.lift.lift.lift.lift.lift.lift.lift zero)) (.bvar 0))) := by otype
      have hevf4_0 := Thm.allE (Thm.allE (Thm.allE hevf4 (by otype : Tm envM Γ4 (.bvar 5)))
        (by otype : Tm envM Γ4 (.bvar 4))) (by otype : Tm envM Γ4 (.bvar 3))
      onorm_c at hevf4_0
      have hsp_out := Thm.allE ((hevf4_0.mp hpre).mp hch') hsp4_tm
      onorm_c at hsp_out
      have hΔ4_tm : Tm envM Γ4 (.bvar 4) := by otype
      have hst4_tm : Tm envM Γ4 (.bvar 3) := by otype
      have hA4_tm : Tm envM Γ4 (liftT (.bvar 5) (piE D'.lift.lift.lift.lift.lift.lift.lift.lift.lift B'.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) := by otype
      have hke4_tm : Tm envM Γ4 (liftT (.bvar 5) (krT f'.lift.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) := by otype
      have hc4_tm : Tm envM Γ4 (liftT (.bvar 5) cf.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) := by otype
      have huf := (Thm.iffE1 (by otype) (by otype) (EvCase4At_unfold hsp4_tm hΔ4_tm hst4_tm hA4_tm hke4_tm hc4_tm)).mp hsp_out
      have hstep := Thm.conjE2 (by otype) (by otype) huf
      have s := Thm.allE (Thm.allE (Thm.allE hstep
        (by otype : Tm envM Γ4 (liftT (.bvar 5) a'.lift.lift.lift.lift.lift.lift.lift.lift.lift zero)))
        (by otype : Tm envM Γ4 (liftT (.bvar 5) ca.lift.lift.lift.lift.lift.lift.lift.lift.lift zero)))
        (by otype : Tm envM Γ4 (.bvar 0))
      onorm_c at s
      have hpi_lift : Thm envM Γ4 (liftT (.bvar 5) (piE D'.lift.lift.lift.lift.lift.lift.lift.lift.lift B'.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero =ₒ
          piE (liftT (.bvar 5) D'.lift.lift.lift.lift.lift.lift.lift.lift.lift zero)
              (liftT (.bvar 5) B'.lift.lift.lift.lift.lift.lift.lift.lift.lift (lit 1))) := by
        unfold piE tagT; rw [show lit 1 = S zero from rfl]; exact liftT_forallE (by otype) (by otype) (by otype) Obj.zeroTy
      have hm5 : Thm envM Γ4 (Obj.mod 7 (liftT (.bvar 5) (piE D'.lift.lift.lift.lift.lift.lift.lift.lift.lift B'.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) =ₒ lit 5) := by
        orw_ [hpi_lift]; unfold piE; exact mod_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide))
      have hD'L_sm : Thm envM Γ4 (isLargeT (liftT (.bvar 5) D'.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) (stγ (.bvar 3)) =ₒ zero) := by
        orw_ [LiftStRel_isLarge (by otype) (by otype) (by otype) (by otype) hlst, hD'sm]
      have hncb : Thm envM Γ4 (¬ₒ (Case4BaseT (liftT (.bvar 5) (piE D'.lift.lift.lift.lift.lift.lift.lift.lift.lift B'.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) =ₒ zero)) := by
        orw_ [hpi_lift]; exact not_Case4BaseT_of_isLarge_dom_zero (by otype) (by otype) (by otype) hD'L_sm
      have hfst_pi : Thm envM Γ4 (fst (Obj.div 7 (liftT (.bvar 5) (piE D'.lift.lift.lift.lift.lift.lift.lift.lift.lift B'.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero)) =ₒ
          liftT (.bvar 5) D'.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) := by
        orw_ [hpi_lift]; exact fst_div7_pi (by otype) (by otype)
      have hsnd_pi : Thm envM Γ4 (snd (Obj.div 7 (liftT (.bvar 5) (piE D'.lift.lift.lift.lift.lift.lift.lift.lift.lift B'.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero)) =ₒ
          liftT (.bvar 5) B'.lift.lift.lift.lift.lift.lift.lift.lift.lift (lit 1)) := by
        orw_ [hpi_lift]; exact snd_div7_pi (by otype) (by otype)
      have hvsa : Thm envM Γ4 (ValidSmallArg (.bvar 4) (.bvar 3)
          (fst (Obj.div 7 (liftT (.bvar 5) (piE D'.lift.lift.lift.lift.lift.lift.lift.lift.lift B'.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero)))
          (liftT (.bvar 5) a'.lift.lift.lift.lift.lift.lift.lift.lift.lift zero)
          (liftT (.bvar 5) ca.lift.lift.lift.lift.lift.lift.lift.lift.lift zero)) := by
        orw_ [hfst_pi]; unfold ValidSmallArg
        have hdcaL : Thm envM Γ4 (BDeriv natT (.bvar 4) (liftT (.bvar 5) ca.lift.lift.lift.lift.lift.lift.lift.lift.lift zero)
            (liftT (.bvar 5) ca.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) natCode) := by
          have hw := CtxExtRel_apply (by otype) (by otype) (by otype) (by otype) (by otype) natCodeTy hctx hdca
          exact bcongr_lift_natCode hw
        have hD'L_le2 : Thm envM Γ4 (flevelT (liftT (.bvar 5) D'.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) (stγ (.bvar 3)) ≤ₒ lit 2) := by
          orw_ [LiftStRel_flevel (by otype : Tm envM Γ4 (.bvar 5)) (by otype) hst4_tm (by otype : Tm envM Γ4 D'.lift.lift.lift.lift.lift.lift.lift.lift.lift) hlst]
          dsimp only [Γ4] at hD'1or2 ⊢
          exact Thm.disjEH (by otype) (by otype) (by otype) hD'1or2
            (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact lit_le (by decide : 1 ≤ 2))
            (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact le_refl (litTy 2))
        have hD'3_vac : Thm envM Γ4 (flevelT D'.lift.lift.lift.lift.lift.lift.lift.lift.lift (stγ st.lift.lift.lift.lift.lift.lift.lift.lift.lift) =ₒ lit 3 →ₒ
            isLargeFamT D'.lift.lift.lift.lift.lift.lift.lift.lift.lift =ₒ zero) := by
          dsimp only [Γ4] at hD'1or2 ⊢
          ointro_c hf3; olift_c hD'1or2
          exact Thm.disjEH (by otype) (by otype) (by otype) hD'1or2
            (fun h1 => by olift_c hf3; onorm_c at h1 ⊢; orw_ [h1] at hf3; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 3)).mp hf3) (by otype))
            (fun h2 => by olift_c hf3; onorm_c at h2 ⊢; orw_ [h2] at hf3; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 3)).mp hf3) (by otype))
        have hm4_tm : Tm envM Γ4 (.bvar 5) := by otype
        have hΔ0_tm : Tm envM Γ4 Δ.lift.lift.lift.lift.lift.lift.lift.lift.lift := by otype
        have hst0_tm : Tm envM Γ4 st.lift.lift.lift.lift.lift.lift.lift.lift.lift := by otype
        have ha'_tm : Tm envM Γ4 a'.lift.lift.lift.lift.lift.lift.lift.lift.lift := by otype
        have hD'_tm : Tm envM Γ4 D'.lift.lift.lift.lift.lift.lift.lift.lift.lift := by otype
        have hca_tm : Tm envM Γ4 ca.lift.lift.lift.lift.lift.lift.lift.lift.lift := by otype
        have hkraL := KrCasesOKFull_lift hm4_tm hΔ0_tm hΔ4_tm ha'_tm ha'_tm hD'_tm hst0_tm hst4_tm hctx hlst hD'3_vac hkra
        have hevaL := EvCasesSmallOK_lift hm4_tm hΔ0_tm hΔ4_tm ha'_tm hD'_tm hst0_tm hst4_tm hca_tm hctx hlst heva
        have hsmaL := PrefixLiftRel_SmallTyOK hm4_tm hΔ0_tm hΔ4_tm hst0_tm hst4_tm ha'_tm hpre hsma
        refine Thm.conjI (by otype) (by otype) (by orw_ [NoLargeSortT_liftT hm4_tm ha'_tm Obj.zeroTy]; exact ha'ns)
          (Thm.conjI (by otype) (by otype) (by orw_ [LiftStRel_flevel hm4_tm hst0_tm hst4_tm ha'_tm hlst, LiftStRel_flevel hm4_tm hst0_tm hst4_tm hD'_tm hlst, hfla_sub])
            (Thm.conjI (by otype) (by otype) hkraL
              (Thm.conjI (by otype) (by otype) hsmaL
                (Thm.conjI (by otype) (by otype) hdcaL
                  (Thm.conjI (by otype) (by otype) hevaL hD'L_le2)))))
      have hres := (((s.mp (Thm.refl (by otype))).mp hm5).mp hncb).mp hvsa
      have hB_eq : Thm envM Γ4 (instT (snd (Obj.div 7 (liftT (.bvar 5) (piE D'.lift.lift.lift.lift.lift.lift.lift.lift.lift B'.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero)))
          (liftT (.bvar 5) a'.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) zero =ₒ
          liftT (.bvar 5) (instT B'.lift.lift.lift.lift.lift.lift.lift.lift.lift a'.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) zero) := by
        orw_ [hsnd_pi]; exact osymmM (liftT_instT_zero (by otype) (by otype) (by otype))
      have harg_eq : Thm envM Γ4 (argT (fst (Obj.div 7 (liftT (.bvar 5) (piE D'.lift.lift.lift.lift.lift.lift.lift.lift.lift B'.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero)))
          (liftT (.bvar 5) a'.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) (.bvar 3) =ₒ
          liftT (.bvar 5) (krT a'.lift.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) := by
        orw_ [hfst_pi, LiftStRel_argT (by otype) (by otype) (by otype) (by otype) (by otype) hlst]
        have harg0 : Thm envM Γ4 (argT D'.lift.lift.lift.lift.lift.lift.lift.lift.lift a'.lift.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift.lift =ₒ
            krT a'.lift.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift.lift) := by
          dsimp only [Γ4] at hD'1or2 hfla_sub ⊢
          exact Thm.disjEH (by otype) (by otype) (by otype) hD'1or2
            (fun h1 => by
              olift_c hfla_sub; onorm_c at h1 ⊢
              let Γa1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) h1
              have ha0 : Thm envM Γa1 (flevelT a'.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (stγ st.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) =ₒ zero) := by
                orw_ [hfla_sub, h1, lit_sub 1 1]
              orw_ [argT_fl1 (by otype) (by otype) (by otype) h1, krT_eq_trueIT_of_flevel_zero (by otype) (by otype) ha0])
            (fun h2 => by onorm_c at h2 ⊢; exact argT_fl2 (by otype) (by otype) (by otype) (by orw_ [h2]))
        orw_ [harg0]
      have hke_eq : Thm envM Γ4 (appE (liftT (.bvar 5) (krT f'.lift.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero)
          (argT (fst (Obj.div 7 (liftT (.bvar 5) (piE D'.lift.lift.lift.lift.lift.lift.lift.lift.lift B'.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero)))
            (liftT (.bvar 5) a'.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) (.bvar 3)) =ₒ
          liftT (.bvar 5) (krT (appE f'.lift.lift.lift.lift.lift.lift.lift.lift.lift a'.lift.lift.lift.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) := by
        have hm4_t : Tm envM Γ4 (.bvar 5) := by otype
        have hst0_t : Tm envM Γ4 st.lift.lift.lift.lift.lift.lift.lift.lift.lift := by otype
        have hf'_t : Tm envM Γ4 f'.lift.lift.lift.lift.lift.lift.lift.lift.lift := by otype
        have ha'_t : Tm envM Γ4 a'.lift.lift.lift.lift.lift.lift.lift.lift.lift := by otype
        orw_ [harg_eq, hka_app]
        exact osymmM (liftT_appE hm4_t (krTTy hf'_t hst0_t) (krTTy ha'_t hst0_t) Obj.zeroTy)
      have hc_eq : Thm envM Γ4 (appTT (liftT (.bvar 5) cf.lift.lift.lift.lift.lift.lift.lift.lift.lift zero)
          (liftT (.bvar 5) ca.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) =ₒ
          liftT (.bvar 5) (appTT cf.lift.lift.lift.lift.lift.lift.lift.lift.lift ca.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) :=
        osymmM (liftT_appTT (by otype : Tm envM Γ4 (.bvar 5))
          (by otype : Tm envM Γ4 cf.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (by otype : Tm envM Γ4 ca.lift.lift.lift.lift.lift.lift.lift.lift.lift) Obj.zeroTy)
      orw_ [hB_eq, hke_eq, hc_eq] at hres; exact hres
  · -- Subcase B: `Case4BaseT (piE D' B') = 0` (large motive application)
    intro hcb
    olift_c hch; olift_c hfla'; olift_c ha'ns; olift_c hkrf; olift_c hkra; olift_c hsma; olift_c hdca; olift_c hdapp; olift_c hevf
    onorm_c at hcb ⊢
    exact ev_appDF_apply_base (weakNat hΔ) (weakNat hD') (weakNat hB') (weakNat hf') (weakNat ha')
      (weakNat hst) (weakNat hcf) (weakNat hca) hch hcb hfla' ha'ns hkrf hkra hsma hdca hdapp hevf

theorem ev_rule_appDF {Γ : List VExpr} {g D B f1 f2 a1 a2 : VExpr}
    (hg : Tm envM Γ g) (hD : Tm envM Γ D) (hB : Tm envM Γ B)
    (hf1 : Tm envM Γ f1) (hf2 : Tm envM Γ f2) (ha1 : Tm envM Γ a1) (ha2 : Tm envM Γ a2)
    (hdf : Thm envM Γ (BDeriv natT g f1 f2 (tagT 7 5 (pair D B))))
    (hda : Thm envM Γ (BDeriv natT g a1 a2 D))
    (ihf : Thm envM Γ (evSoundP g f1 f2 (tagT 7 5 (pair D B))))
    (iha : Thm envM Γ (evSoundP g a1 a2 D)) :
    Thm envM Γ (evSoundP g (tagT 7 3 (pair f1 a1)) (tagT 7 3 (pair f2 a2)) (instT B a1 zero)) := by
  unfold evSoundP at ihf iha ⊢
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hdf; olift_c hdf; olift_c hdf; olift_c hdf; olift_c hdf; olift_c hdf; olift_c hdf
  olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda
  olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf
  olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha
  let Γc := (fun {Γ} (_ : Thm envM Γ _) => Γ) henv
  have ev := unpackEvEnv (by otype : Tm envM Γc (.bvar 6)) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
  have sf0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihf
    (by otype : Tm envM Γc (.bvar 6))) (by otype : Tm envM Γc (.bvar 5))) (by otype : Tm envM Γc (.bvar 4)))
    (by otype : Tm envM Γc (.bvar 3))) (by otype : Tm envM Γc (.bvar 2))) (by otype : Tm envM Γc (.bvar 1))
  onorm_c at sf0
  have sf := sf0.mp henv
  have sa0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE iha
    (by otype : Tm envM Γc (.bvar 6))) (by otype : Tm envM Γc (.bvar 5))) (by otype : Tm envM Γc (.bvar 4)))
    (by otype : Tm envM Γc (.bvar 3))) (by otype : Tm envM Γc (.bvar 2))) (by otype : Tm envM Γc (.bvar 1))
  onorm_c at sa0
  have sa := sa0.mp henv
  have hevf1 := Thm.conjE1 (by otype) (by otype) sf
  have hevf2 := Thm.conjE2 (by otype) (by otype) sf
  have heva1 := Thm.conjE1 (by otype) (by otype) sa
  have heva2 := Thm.conjE2 (by otype) (by otype) sa
  have hps1 := parSubT_app (by otype : Tm envM Γc (.bvar 4)) (by otype : Tm envM Γc (.bvar 3))
    (by otype : Tm envM Γc f1.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm envM Γc a1.lift.lift.lift.lift.lift.lift.lift)
  have hps2 := parSubT_app (by otype : Tm envM Γc (.bvar 4)) (by otype : Tm envM Γc (.bvar 3))
    (by otype : Tm envM Γc f2.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm envM Γc a2.lift.lift.lift.lift.lift.lift.lift)
  have hpsA : Thm envM Γc (parSubT (.bvar 4) (.bvar 3) (instT B.lift.lift.lift.lift.lift.lift.lift a1.lift.lift.lift.lift.lift.lift.lift zero) =ₒ
      instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) zero) :=
    Thm.trans (by otype) (by otype) (by otype)
      (parSubT_inst0_zero (by otype : Tm envM Γc a1.lift.lift.lift.lift.lift.lift.lift)
        (by otype : Tm envM Γc (.bvar 4)) (by otype : Tm envM Γc (.bvar 3)) (by otype : Tm envM Γc B.lift.lift.lift.lift.lift.lift.lift))
      (Thm.symm (by otype) (by otype) (instT0_parSubT_ext_zero (by otype : Tm envM Γc (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift))
        (by otype : Tm envM Γc (.bvar 4)) (by otype : Tm envM Γc (.bvar 3)) (by otype : Tm envM Γc B.lift.lift.lift.lift.lift.lift.lift)))
  have hpsPi := parSubT_pi (by otype : Tm envM Γc (.bvar 4)) (by otype : Tm envM Γc (.bvar 3))
    (by otype : Tm envM Γc D.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm envM Γc B.lift.lift.lift.lift.lift.lift.lift)
  unfold appE at hps1 hps2; unfold piE at hpsPi
  orw_ [hpsPi] at hevf1; orw_ [hpsPi] at hevf2
  have hΔc : Tm envM Γc (.bvar 6) := by otype
  have hγc : Tm envM Γc (.bvar 5) := by otype
  have hθc : Tm envM Γc (.bvar 4) := by otype
  have hshc : Tm envM Γc (.bvar 3) := by otype
  have hstc : Tm envM Γc (.bvar 2) := by otype
  have hρc : Tm envM Γc (.bvar 1) := by otype
  have hgc : Tm envM Γc g.lift.lift.lift.lift.lift.lift.lift := by otype
  have hDc : Tm envM Γc D.lift.lift.lift.lift.lift.lift.lift := by otype
  have hBc : Tm envM Γc B.lift.lift.lift.lift.lift.lift.lift := by otype
  have hf1c : Tm envM Γc f1.lift.lift.lift.lift.lift.lift.lift := by otype
  have hf2c : Tm envM Γc f2.lift.lift.lift.lift.lift.lift.lift := by otype
  have ha1c : Tm envM Γc a1.lift.lift.lift.lift.lift.lift.lift := by otype
  have ha2c : Tm envM Γc a2.lift.lift.lift.lift.lift.lift.lift := by otype
  have hPic : Tm envM Γc (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift)) := piETy hDc hBc
  have hkr_env := Thm.conjI (by otype) (by otype) ev.htf ev.hnbp
  have hwf_env := Thm.conjI (by otype) (by otype) ev.htf (Thm.conjI (by otype) (by otype) ev.hnbp ev.hest)
  have hdf1 := BDeriv.trans hgc hf1c hf2c hf1c hPic hdf (BDeriv.symm hgc hf2c hf1c hPic hdf)
  have hdf2 := BDeriv.trans hgc hf2c hf1c hf2c hPic (BDeriv.symm hgc hf2c hf1c hPic hdf) hdf
  have hda1 := BDeriv.trans hgc ha1c ha2c ha1c hDc hda (BDeriv.symm hgc ha2c ha1c hDc hda)
  have hd_app1 := BDeriv.appDF hgc hDc hBc hf1c hf1c ha1c ha1c hdf1 hda1
  have hd_app21 := BDeriv.symm hgc (appETy hf2c ha2c) (appETy hf2c ha1c) (instTTy hBc ha1c Obj.zeroTy)
    (BDeriv.appDF hgc hDc hBc hf2c hf2c ha1c ha2c hdf2 hda)
  have hkrf1 := Thm.conjE1 (by otype) (by otype) (kr_sound_obj hgc hf1c hf1c hPic hΔc hγc hθc hshc hstc hdf1 hkr_env)
  have hkrf2 := Thm.conjE1 (by otype) (by otype) (kr_sound_obj hgc hf2c hf2c hPic hΔc hγc hθc hshc hstc hdf2 hkr_env)
  have hkra1 := Thm.conjE1 (by otype) (by otype) (kr_sound_obj hgc ha1c ha1c hDc hΔc hγc hθc hshc hstc hda1 hkr_env)
  have hkra12 := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (kr_sound_obj hgc ha1c ha2c hDc hΔc hγc hθc hshc hstc hda hkr_env))
  have hkr_app1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (kr_sound_obj hgc (appETy hf1c ha1c) (appETy hf1c ha1c) (instTTy hBc ha1c Obj.zeroTy) hΔc hγc hθc hshc hstc hd_app1 hkr_env))
  have hkr_app21 := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (kr_sound_obj hgc (appETy hf2c ha2c) (appETy hf2c ha1c) (instTTy hBc ha1c Obj.zeroTy) hΔc hγc hθc hshc hstc hd_app21 hkr_env))
  orw_ [hpsPi] at hkrf1; orw_ [hpsPi] at hkrf2
  have hps21 := parSubT_app hθc hshc hf2c ha1c
  unfold appE at hps21 hkr_app1 hkr_app21
  orw_ [hps1, hpsA] at hkr_app1
  orw_ [hps2, hps21, hpsA] at hkr_app21
  have hwf_f := small_ty_wf_obj hgc hf1c hf2c hPic hΔc hγc hθc hshc hstc hdf hwf_env
  have hwf_a := small_ty_wf_obj hgc ha1c ha2c hDc hΔc hγc hθc hshc hstc hda hwf_env
  have hwf_app1 := small_ty_wf_obj hgc (appETy hf1c ha1c) (appETy hf1c ha1c) (instTTy hBc ha1c Obj.zeroTy) hΔc hγc hθc hshc hstc hd_app1 hwf_env
  have hsmPi := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwf_f)
  orw_ [hpsPi] at hsmPi
  have hbD := Thm.conjE1 (by otype) (by otype) hwf_a
  have hsma1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwf_a))
  have hbBinst := Thm.conjE1 (by otype) (by otype) hwf_app1
  orw_ [hpsA] at hbBinst
  have hok_ctx := CtxOkTyT_of_EnvData hΔc hgc hγc hθc hshc hstc ev.ed
  have hok_pi := bdefeq_okTyT_nat hgc hf1c hf2c hPic hdf hok_ctx
  have hpi_cases := okTyT_pi_cases hDc hBc hok_pi
  have hcs := ev.ed.hcs; have hfl := ev.ed.hfl; have hle3 := ev.ed.hle3; have hc3 := ev.ed.hc3
  have hc4 := ev.ed.hc4; have hsn := ev.ed.hsn; have hfv := ev.ed.hfv; have hnsv := ev.ed.hnsv
  have hpi_ok : Thm envM Γc (NoLargeSortT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) =ₒ zero ∨ₒ
      Case4BaseT (piE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)) =ₒ zero) := by
    dsimp only [Γc] at hpi_cases hdf hpsPi hcs hfl hle3 hc3 hc4 hsn hnsv ⊢
    exact Thm.disjEH (by otype) (by otype) (by otype) hpi_cases
      (fun hA => by
        onorm_c at hA ⊢; olift_c hnsv
        exact Thm.disjI1 (by otype) (by otype) (NoLargeSortT_parSubT' (θ := .bvar 5) (sh := .bvar 4) (Thm.conjE1 (by otype) (by otype) hA) (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))))
      (fun hB => by
        onorm_c at hB ⊢; olift_c hdf; olift_c hpsPi
        olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn
        let ΓB := (fun {Γ} (_ : Thm envM Γ _) => Γ) hB
        have hcb := Case4BaseT_of_largeDom_pi (by otype) (by otype) (by otype) (by otype) (by otype) (by otype : Tm envM ΓB (.bvar 6))
          hdf hcs hfl hle3 hc3 hc4 hsn (Thm.conjE1 (by otype) (by otype) hB)
        have h : Thm envM ΓB (Case4BaseT (parSubT (.bvar 5) (.bvar 4) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift))) =ₒ zero) := by
          orw_ [Case4BaseT_closed_parSubT (by otype) (by otype) (by otype) hcb]; exact hcb
        orw_ [hpsPi] at h; exact Thm.disjI2 (by otype) (by otype) h)
  have hDle3 := bdefeq_flevel_le3_nat hgc ha1c ha2c hDc hγc hda hcs hfl hle3
  have hD'le2_imp : Thm envM Γc (NoLargeSortT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) =ₒ zero →ₒ
      flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) ≤ₒ lit 2) := by
    dsimp only [Γc] at hDle3 hda hcs hfl hc3 hfv hnsv ⊢
    ointro_c hD'ns; olift_c hDle3; olift_c hda; olift_c hcs; olift_c hfl; olift_c hc3; olift_c hfv; olift_c hnsv
    have hD'sm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm envM _ (stγ (.bvar 3))) hD'ns
    orw_ [isLargeT_parSubT_st (θ := .bvar 5) (sh := .bvar 4) (γ := .bvar 6) (st := .bvar 3) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])) (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hD'sm
    orw_ [flevelT_parSubT_st (θ := .bvar 5) (sh := .bvar 4) (γ := .bvar 6) (st := .bvar 3) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))]
    exact Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 3) hDle3)
      (fun hf3 => by
        onorm_c at hf3 ⊢
        olift_c hda; olift_c hcs; olift_c hfl; olift_c hc3; olift_c hD'sm
        have hlf := bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hda hcs hfl hc3 hf3
        have hpos := isLargeFamT_isLargeT_pos (by otype) (by otype : Tm envM _ (.bvar 7)) hlf
        orw_ [hD'sm] at hpos; exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype))
      (fun hlt3 => by onorm_c at hlt3 ⊢; exact le_of_succ_le_succ (by otype) (litTy 2) hlt3)
  have hfa := bdefeq_flevel_nat hgc ha1c ha2c hDc hγc hda hcs hfl
  have hff := bdefeq_flevel_nat hgc hf1c hf2c hPic hγc hdf hcs hfl
  have hfla1' : Thm envM Γc (S (flevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) =ₒ
      flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) := by
    orw_ [flevelT_parSubT_st hfv, flevelT_parSubT_st hfv, hfa.2]
  have hflf1' : Thm envM Γc (S (flevelT (parSubT (.bvar 4) (.bvar 3) f1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) =ₒ
      flevelT (piE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 2))) := by
    unfold piE; orw_ [← hpsPi, flevelT_parSubT_st hfv, flevelT_parSubT_st hfv, hff.2]
  have hflf2' : Thm envM Γc (S (flevelT (parSubT (.bvar 4) (.bvar 3) f2.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) =ₒ
      flevelT (piE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 2))) := by
    unfold piE; orw_ [← hpsPi, flevelT_parSubT_st hfv, flevelT_parSubT_st hfv, ← hff.1, hff.2]
  have ha1'ns := NoLargeSortT_parSubT'
    (Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat hgc ha1c ha2c hDc hda)) hnsv
  have hc4_Binst : Thm envM Γc (flevelT (instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) zero) (stγ (.bvar 2)) =ₒ lit 2 →ₒ
      zero <ₒ isLargeT (instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) zero) (stγ (.bvar 2)) →ₒ
      Case4HeadT (instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) zero) =ₒ zero) := by
    dsimp only [Γc] at hd_app1 hpsA hcs hfl hc4 hfv hnsv ⊢
    ointro_c hf2; ointro_c hlg
    olift_c hd_app1; olift_c hd_app1; olift_c hpsA; olift_c hpsA; olift_c hcs; olift_c hcs
    olift_c hfl; olift_c hfl; olift_c hc4; olift_c hc4; olift_c hfv; olift_c hfv
    olift_c hnsv; olift_c hnsv; olift_c hf2
    orw_ [← hpsA] at hf2; orw_ [← hpsA] at hlg; orw_ [← hpsA]
    orw_ [flevelT_parSubT_st (θ := .bvar 6) (sh := .bvar 5) (γ := .bvar 7) (st := .bvar 4) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hf2
    orw_ [isLargeT_parSubT_st (θ := .bvar 6) (sh := .bvar 5) (γ := .bvar 7) (st := .bvar 4) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])) (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hlg
    have hc4_0 := bdefeq_Case4HeadT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hd_app1 hcs hfl hc4 hlg hf2
    exact Case4HeadT_parSubT' (θ := .bvar 6) (sh := .bvar 5) hc4_0 (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
  have hD'c : Tm envM Γc (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) := parSubTTy hθc hshc hDc
  have hB'c : Tm envM Γc (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift) := parSubTTy (extSubTTy hθc) (STy hshc) hBc
  have hf1'c : Tm envM Γc (parSubT (.bvar 4) (.bvar 3) f1.lift.lift.lift.lift.lift.lift.lift) := parSubTTy hθc hshc hf1c
  have hf2'c : Tm envM Γc (parSubT (.bvar 4) (.bvar 3) f2.lift.lift.lift.lift.lift.lift.lift) := parSubTTy hθc hshc hf2c
  have ha1'c : Tm envM Γc (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) := parSubTTy hθc hshc ha1c
  have ha2'c : Tm envM Γc (parSubT (.bvar 4) (.bvar 3) a2.lift.lift.lift.lift.lift.lift.lift) := parSubTTy hθc hshc ha2c
  have hBinst'c : Tm envM Γc (instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) zero) :=
    instTTy hB'c ha1'c Obj.zeroTy
  have hcf1c : Tm envM Γc (subCodeT (.bvar 1) zero (litT f1.lift.lift.lift.lift.lift.lift.lift)) := subCodeTTy hρc Obj.zeroTy (litTTy hf1c)
  have hcf2c : Tm envM Γc (subCodeT (.bvar 1) zero (litT f2.lift.lift.lift.lift.lift.lift.lift)) := subCodeTTy hρc Obj.zeroTy (litTTy hf2c)
  have hca1c : Tm envM Γc (subCodeT (.bvar 1) zero (litT a1.lift.lift.lift.lift.lift.lift.lift)) := subCodeTTy hρc Obj.zeroTy (litTTy ha1c)
  have hca2c : Tm envM Γc (subCodeT (.bvar 1) zero (litT a2.lift.lift.lift.lift.lift.lift.lift)) := subCodeTTy hρc Obj.zeroTy (litTTy ha2c)
  have hcsub1c : Tm envM Γc (subCodeT (.bvar 1) zero (litT (tagT 7 3 (pair f1.lift.lift.lift.lift.lift.lift.lift a1.lift.lift.lift.lift.lift.lift.lift)))) :=
    subCodeTTy hρc Obj.zeroTy (litTTy (appETy hf1c ha1c))
  have hcsub2c : Tm envM Γc (subCodeT (.bvar 1) zero (litT (tagT 7 3 (pair f2.lift.lift.lift.lift.lift.lift.lift a2.lift.lift.lift.lift.lift.lift.lift)))) :=
    subCodeTTy hρc Obj.zeroTy (litTTy (appETy hf2c ha2c))
  have hdcf1 := BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy hf1c) ev.hnc (BDeriv_litT_ty hΔc hf1c)
  have hdcf2 := BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy hf2c) ev.hnc (BDeriv_litT_ty hΔc hf2c)
  have hdca1 := BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy ha1c) ev.hnc (BDeriv_litT_ty hΔc ha1c)
  have hdca2 := BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy ha2c) ev.hnc (BDeriv_litT_ty hΔc ha2c)
  have hd_sub1 := BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy (appETy hf1c ha1c)) ev.hnc (BDeriv_litT_ty hΔc (appETy hf1c ha1c))
  have hd_sub2 := BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy (appETy hf2c ha2c)) ev.hnc (BDeriv_litT_ty hΔc (appETy hf2c ha2c))
  have hd_app1_c := BDeriv_appTT_defeq hΔc hcf1c hcf1c hca1c hca1c hdcf1 hdca1
  have hd_app2_c := BDeriv_appTT_defeq hΔc hcf2c hcf2c hca2c hca2c hdcf2 hdca2
  have heq_a1 := BInhabT_subCodeT_app hΔc hρc hf1c ha1c Obj.zeroTy ev.hnc; unfold appE at heq_a1
  have heq_a2 := BInhabT_subCodeT_app hΔc hρc hf2c ha2c Obj.zeroTy ev.hnc; unfold appE at heq_a2
  have hsub1 := BInhabT_EvalSub_eqN hΔc hcsub1c (appTTTy hcf1c hca1c) hd_sub1 hd_app1_c heq_a1
  have hsub2 := BInhabT_EvalSub_eqN hΔc hcsub2c (appTTTy hcf2c hca2c) hd_sub2 hd_app2_c heq_a2
  -- Side 1: `f1 a1`
  have hres1_app := ev_appDF_apply hΔc hD'c hB'c hf1'c ha1'c hstc hcf1c hca1c
    ev.ed.hch hpi_ok hD'le2_imp hfla1' hflf1' ha1'ns hkrf1 hkra1 hsmPi hsma1 hdcf1 hdca1 hevf1 (Thm.conjE1 (by otype) (by otype) heva1)
  have hres1 := BInhabT_EvalSub_EvCasesOK hΔc (appETy hf1'c ha1'c) (appETy hf1'c ha1'c) hBinst'c hstc hcsub1c (appTTTy hcf1c hca1c)
    hbBinst hc4_Binst hkr_app1 hd_sub1 hd_app1_c hsub1 hres1_app
  -- Side 2: transport `EvCasesSmallOK Δ a2' D' st ca2` to `a1'` via `hkra12`, apply `ev_appDF_apply` to `(f2', a1')`, then transport `appE f2' a1'` to `appE f2' a2'`!
  have heva2_on_a1 := BInhabT_EvalSub_EvCasesSmallOK hΔc ha1'c ha2'c hD'c hstc hca2c hca2c
    hbD hkra12 hdca2 hdca2 (BInhabT_EvalSub_refl hΔc hca2c hdca2) (Thm.conjE1 (by otype) (by otype) heva2)
  have hres2_on_a1 := ev_appDF_apply hΔc hD'c hB'c hf2'c ha1'c hstc hcf2c hca2c
    ev.ed.hch hpi_ok hD'le2_imp hfla1' hflf2' ha1'ns hkrf2 hkra1 hsmPi hsma1 hdcf2 hdca2 hevf2 heva2_on_a1
  have hres2 := BInhabT_EvalSub_EvCasesOK hΔc (appETy hf2'c ha2'c) (appETy hf2'c ha1'c) hBinst'c hstc hcsub2c (appTTTy hcf2c hca2c)
    hbBinst hc4_Binst hkr_app21 hd_sub2 hd_app2_c hsub2 hres2_on_a1
  orw_ [hps1, hps2, hpsA]
  exact Thm.conjI (by otype) (by otype) hres1 hres2

private theorem instT_lift3_at1_bvar2_c :
    Thm envM [] (∀ₒ X, ∀ₒ k, instT (liftT (lit 3) X (S k)) (bvarE (lit 2)) k =ₒ liftT (lit 2) X k) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ k, instT (liftT (lit 3) (.bvar 1) (S k)) (bvarE (lit 2)) k =ₒ liftT (lit 2) (.bvar 1) k)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm envM _ (.bvar 1)) (by otype : Tm envM _ (.bvar 0)))
      (fun hlt => by
        onorm_c at hlt ⊢
        have hltS : Thm envM _ (.bvar 2 <ₒ S (.bvar 1)) := lt_trans (by otype) (by otype) (by otype) hlt (lt_succ_self (by otype))
        orw_ [liftT_bvar_lt (litTy 3) (by otype) (STy (by otype)) hltS, liftT_bvar_lt (litTy 2) (by otype) (by otype) hlt]
        have hi := instT_bvarE_lt (by otype : Tm envM _ (.bvar 2)) (bvarETy (litTy 2)) (by otype : Tm envM _ (.bvar 1)) hlt
        unfold bvarE tagT at hi; rw [lit_zero] at hi; orw_ [add_zero] at hi; exact hi)
      (fun hge => by
        onorm_c at hge ⊢
        refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (by otype) hge)
          (fun heq => by
            onorm_c at heq ⊢
            let Γeq := (fun {Γ} (_ : Thm envM Γ _) => Γ) heq
            have hltS : Thm envM Γeq (.bvar 3 <ₒ S (.bvar 2)) := by orw_ [← heq]; exact lt_succ_self (by otype)
            orw_ [liftT_bvar_lt (litTy 3) (by otype) (STy (by otype)) hltS, liftT_bvar_ge (litTy 2) (by otype) (by otype) (by orw_ [heq]; exact le_refl (by otype))]
            orw_ [← heq]
            have h7a : Thm envM Γeq (mul (lit 7) (.bvar 2) =ₒ bvarE (.bvar 2)) := by
              unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero]
            have h7b : Thm envM Γeq (bvarE (add (.bvar 2) (lit 2)) =ₒ mul (lit 7) (add (.bvar 2) (lit 2))) := by
              unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero]
            orw_ [h7a, instT_bvarE_eq (bvarETy (litTy 2)) (by otype : Tm envM Γeq (.bvar 2)),
              liftT_bvarE_ge (by otype : Tm envM Γeq (.bvar 2)) (litTy 2) Obj.zeroTy (zero_le (litTy 2)),
              h7b, add_comm (by otype : Tm envM Γeq (.bvar 2)) (litTy 2)])
          (fun hlt => by
            onorm_c at hlt ⊢
            let Γlt := (fun {Γ} (_ : Thm envM Γ _) => Γ) hlt
            have hgeS : Thm envM Γlt (S (.bvar 2) ≤ₒ .bvar 3) := hlt
            have hge0 : Thm envM Γlt (.bvar 2 ≤ₒ .bvar 3) := le_of_lt (by otype) (by otype) hlt
            orw_ [liftT_bvar_ge (litTy 3) (by otype) (STy (by otype)) hgeS, liftT_bvar_ge (litTy 2) (by otype) (by otype) hge0]
            have hgt : Thm envM Γlt (.bvar 2 <ₒ add (lit 3) (.bvar 3)) :=
              lt_of_lt_of_le (by otype) (by otype) (by otype) hlt (by orw_ [add_comm (litTy 3) (by otype)]; exact le_add_right (by otype) (litTy 3))
            have h7a : Thm envM Γlt (mul (lit 7) (add (lit 3) (.bvar 3)) =ₒ bvarE (add (lit 3) (.bvar 3))) := by
              unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero]
            have h7b : Thm envM Γlt (bvarE (sub (add (lit 3) (.bvar 3)) (lit 1)) =ₒ mul (lit 7) (sub (add (lit 3) (.bvar 3)) (lit 1))) := by
              unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero]
            orw_ [h7a, instT_bvarE_gt (by otype : Tm envM Γlt (add (lit 3) (.bvar 3))) (bvarETy (litTy 2)) (by otype : Tm envM Γlt (.bvar 2)) hgt, h7b]
            rw [show lit 3 = S (lit 2) from rfl]; orw_ [succ_add (litTy 2) (by otype), sub_one_succ]))
  · onorm_c; ointro_c; ointro_c
    orw_ [liftT_sort (litTy 3) (by otype) (STy (by otype)), liftT_sort (litTy 2) (by otype) (by otype), instT_sort (by otype) (by otype) (by otype)]
  · onorm_c; ointro_c; ointro_c
    orw_ [liftT_const (litTy 3) (by otype) (STy (by otype)), liftT_const (litTy 2) (by otype) (by otype), instT_const (by otype) (by otype) (by otype)]
  · onorm_c; ointro_c; ointro_c; ointro_c ihf; ointro_c iha; ointro_c; olift_c ihf; olift_c iha
    have sf := Thm.allE ihf (by otype : Tm envM _ (.bvar 0)); onorm_c at sf
    have sa := Thm.allE iha (by otype : Tm envM _ (.bvar 0)); onorm_c at sa
    orw_ [liftT_app (litTy 3) (by otype) (by otype) (STy (by otype)), liftT_app (litTy 2) (by otype) (by otype) (by otype),
      instT_app (by otype) (by otype) (by otype) (by otype), sf, sa]
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihb; ointro_c; olift_c ihD; olift_c ihb
    have sD := Thm.allE ihD (by otype : Tm envM _ (.bvar 0)); onorm_c at sD
    have sb := Thm.allE ihb (STy (by otype : Tm envM _ (.bvar 0))); onorm_c at sb
    orw_ [liftT_lam (litTy 3) (by otype) (by otype) (STy (by otype)), liftT_lam (litTy 2) (by otype) (by otype) (by otype),
      instT_lam (by otype) (by otype) (by otype) (by otype), sD, sb]
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; olift_c ihD; olift_c ihB
    have sD := Thm.allE ihD (by otype : Tm envM _ (.bvar 0)); onorm_c at sD
    have sB := Thm.allE ihB (STy (by otype : Tm envM _ (.bvar 0))); onorm_c at sB
    orw_ [liftT_forallE (litTy 3) (by otype) (by otype) (STy (by otype)), liftT_forallE (litTy 2) (by otype) (by otype) (by otype),
      instT_forallE (by otype) (by otype) (by otype) (by otype), sD, sB]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih; ointro_c; olift_c ih
    have s := Thm.allE ih (by otype : Tm envM _ (.bvar 0)); onorm_c at s
    orw_ [liftT_proj (litTy 3) (by otype) (by otype) (by otype) (STy (by otype)), liftT_proj (litTy 2) (by otype) (by otype) (by otype) (by otype),
      instT_proj (by otype) (by otype) (by otype) (by otype) (by otype), s]

private theorem instT_lift3_at1_bvar2 {Γ : List VExpr} {X : VExpr} (hX : Tm envM Γ X) :
    Thm envM Γ (instT (liftT (lit 3) X (lit 1)) (bvarE (lit 2)) zero =ₒ liftT (lit 2) X zero) := by
  have s := Thm.allE (Thm.allE instT_lift3_at1_bvar2_c.weak0 hX) Obj.zeroTy
  onorm_c at s; rw [show lit 1 = S zero from rfl]; exact s

private theorem allE6_of_env {Γ : List VExpr} {P Δ g γ θ sh st ρ : VExpr}
    (h : Thm envM Γ (.forallE nat (.forallE nat (.forallE nat (.forallE nat (.forallE nat (.forallE nat P)))))))
    (_henv : Thm envM Γ (EvEnvRel Δ g γ θ sh st ρ))
    (hΔ : Tm envM Γ Δ := by otype) (hγ : Tm envM Γ γ := by otype) (hθ : Tm envM Γ θ := by otype)
    (hsh : Tm envM Γ sh := by otype) (hst : Tm envM Γ st := by otype) (hρ : Tm envM Γ ρ := by otype) :
    Thm envM Γ ((((((P.inst Δ 5).inst γ 4).inst θ 3).inst sh 2).inst st 1).inst ρ 0) :=
  Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE h hΔ) hγ) hθ) hsh) hst) hρ

private theorem LiftStRel_ext2_zero {Γ : List VExpr} {st : VExpr} (hst : Tm envM Γ st) :
    Thm envM Γ (LiftStRel (lit 2) st (extSt zero (extSt zero st))) := by
  have h := LiftStRel_trans (litTy 1) (litTy 1) hst (extStTy Obj.zeroTy hst)
    (extStTy Obj.zeroTy (extStTy Obj.zeroTy hst))
    (LiftStRel_ext Obj.zeroTy hst) (LiftStRel_ext Obj.zeroTy (extStTy Obj.zeroTy hst))
  orw_ [add_lit 1 1] at h; exact h

private theorem subCodeT_cons_liftList {Γ : List VExpr} {m v ρ b : VExpr}
    (hm : Tm envM Γ m) (hv : Tm envM Γ v) (hρ : Tm envM Γ ρ) (hb : Tm envM Γ b) :
    Thm envM Γ (subCodeT (S (pair v (liftListT m zero ρ))) zero (litT b) =ₒ
      instTT (liftT m (subCodeT ρ (lit 1) (litT b)) zero) v (litT zero)) := by
  have h1 := liftT_subCodeT hρ hm Obj.zeroTy (litTy 1) (litTTy hb)
  orw_ [Obj.liftT_litT hm Obj.zeroTy hb] at h1
  orw_ [subCodeT_cons hv (liftListTTy hm Obj.zeroTy hρ) Obj.zeroTy (litTTy hb)]
  rw [show S zero = lit 1 from rfl]
  orw_ [← h1]

private theorem instT_liftT3_zero {Γ : List VExpr} {x y : VExpr}
    (hx : Tm envM Γ x) (hy : Tm envM Γ y) :
    Thm envM Γ (instT (liftT (lit 3) x zero) y zero =ₒ liftT (lit 2) x zero) := by
  orw_ [← lift3_eq_lift12 hx, instT_liftT_self (liftTTy (litTy 2) hx Obj.zeroTy) hy Obj.zeroTy]

private theorem ev_lamDF_side_case4_step {Γ : List VExpr}
    {Δ g γ θ sh st ρ D1 D_s b B m Δ' st' a ca sp_tail : VExpr}
    (hΔ : Tm envM Γ Δ) (hg : Tm envM Γ g) (hγ : Tm envM Γ γ) (hθ : Tm envM Γ θ)
    (hsh : Tm envM Γ sh) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ)
    (hD1 : Tm envM Γ D1) (hDsT : Tm envM Γ D_s) (hb : Tm envM Γ b) (hB : Tm envM Γ B)
    (hm : Tm envM Γ m) (hΔ' : Tm envM Γ Δ') (hst' : Tm envM Γ st')
    (ha : Tm envM Γ a) (hca : Tm envM Γ ca) (hsp_tail : Tm envM Γ sp_tail)
    (henv : Thm envM Γ (EvEnvRel Δ g γ θ sh st ρ))
    (hD1s : Thm envM Γ (sortsOKT D1 =ₒ zero))
    (hD1ns : Thm envM Γ (NoLargeSortT D1 =ₒ zero))
    (hD'ge1 : Thm envM Γ (lit 1 ≤ₒ flevelT D1 γ))
    (hD'le2 : Thm envM Γ (flevelT D1 γ ≤ₒ lit 2))
    (hD1sm_γ : Thm envM Γ (isLargeT D1 γ =ₒ zero))
    (hbD1 : Thm envM Γ (BaseTyOK Δ (parSubT θ sh D1) st))
    (hsD1 : Thm envM Γ (SmallTyOK (parSubT θ sh D1) Δ st))
    (hD'sm : Thm envM Γ (isLargeT (parSubT θ sh D1) (stγ st) =ₒ zero))
    (hc4_0 : Thm envM Γ (Case4HeadT (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) =ₒ zero))
    (hdcD : Thm envM Γ (BDeriv natT Δ (subCodeT ρ zero (litT D_s)) (subCodeT ρ zero (litT D_s)) natCode))
    (hdcb : Thm envM Γ (BDeriv natT Δ (subCodeT ρ (lit 1) (litT b)) (subCodeT ρ (lit 1) (litT b)) natCode))
    (hdb_raw : Thm envM Γ (BDeriv natT (S (pair D1 g)) b b B))
    (ihb : Thm envM Γ (∀ₒ Δ₀, ∀ₒ γ₀, ∀ₒ θ₀, ∀ₒ sh₀, ∀ₒ st₀, ∀ₒ ρ₀,
      EvEnvRel Δ₀ (S (pair D1.lift.lift.lift.lift.lift.lift g.lift.lift.lift.lift.lift.lift)) γ₀ θ₀ sh₀ st₀ ρ₀ →ₒ
      EvCasesOK Δ₀ (parSubT θ₀ sh₀ b.lift.lift.lift.lift.lift.lift) (parSubT θ₀ sh₀ B.lift.lift.lift.lift.lift.lift) st₀
        (subCodeT ρ₀ zero (litT b.lift.lift.lift.lift.lift.lift))))
    (hpre : Thm envM Γ (PrefixLiftRel m Δ Δ' st st'))
    (hch' : Thm envM Γ (CtxHygieneT Δ'))
    (hpi_lift : Thm envM Γ (liftT m (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) zero =ₒ
        piE (liftT m (parSubT θ sh D1) zero) (liftT m (parSubT (extSubT θ) (S sh) B) (lit 1))))
    (hvsa : Thm envM Γ (ValidSmallArg Δ' st' (fst (Obj.div 7 (liftT m (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) zero))) a ca)) :
    Thm envM Γ (EvCase4At sp_tail Δ' st'
      (instT (snd (Obj.div 7 (liftT m (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) zero))) a zero)
      (appE (liftT m (krT (lamE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) b)) st) zero)
        (argT (fst (Obj.div 7 (liftT m (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) zero))) a st'))
      (appTT (liftT m (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b))) zero) ca)) := by
  have hθm : Tm envM Γ (liftListT m zero θ) := liftListTTy hm Obj.zeroTy hθ
  have hshm : Tm envM Γ (add m sh) := addTy hm hsh
  have hρm : Tm envM Γ (liftListT m zero ρ) := liftListTTy hm Obj.zeroTy hρ
  have hD' : Tm envM Γ (parSubT θ sh D1) := by otype
  have hb' : Tm envM Γ (parSubT (extSubT θ) (S sh) b) := by otype
  have hB' : Tm envM Γ (parSubT (extSubT θ) (S sh) B) := by otype
  have hcD : Tm envM Γ (subCodeT ρ zero (litT D_s)) := by otype
  have hcb : Tm envM Γ (subCodeT ρ (lit 1) (litT b)) := by otype
  have henvL := EvEnvRel_lift hm hΔ hΔ' hg hγ hθ hsh hst hst' hρ hpre hch' henv
  have hfst_pi : Thm envM Γ (fst (Obj.div 7 (liftT m (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) zero)) =ₒ
      parSubT (liftListT m zero θ) (add m sh) D1) := by
    orw_ [hpi_lift, fst_div7_pi (liftTTy hm hD' Obj.zeroTy) (liftTTy hm hB' (litTy 1)),
      parSubT_liftListT hm hθ hsh hD1]
  orw_ [hfst_pi] at hvsa
  have hvsa' := ValidSmallArg_elim hvsa
  have ha_ns := Thm.conjE1 (by otype) (by otype) hvsa'
  have r1 := Thm.conjE2 (by otype) (by otype) hvsa'
  have ha_fl := Thm.conjE1 (by otype) (by otype) r1
  have r2 := Thm.conjE2 (by otype) (by otype) r1
  have ha_kr := Thm.conjE1 (by otype) (by otype) r2
  have r3 := Thm.conjE2 (by otype) (by otype) r2
  have ha_sm := Thm.conjE1 (by otype) (by otype) r3
  have r4 := Thm.conjE2 (by otype) (by otype) r3
  have hdca := Thm.conjE1 (by otype) (by otype) r4
  have ha_evs := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) r4)
  have hlstL := PrefixLiftRel_to_LiftStRel hm hΔ hΔ' hst hst' hpre
  have hctxL := PrefixLiftRel_to_CtxExtRel hm hΔ hΔ' hst hst' hpre
  have hbD1L : Thm envM Γ (BaseTyOK Δ' (parSubT (liftListT m zero θ) (add m sh) D1) st') := by
    orw_ [parSubT_liftListT hm hθ hsh hD1]
    exact PrefixLiftRel_BaseTyOK hm hΔ hΔ' hst hst' hD' hpre hbD1
  have hsD1L : Thm envM Γ (SmallTyOK (parSubT (liftListT m zero θ) (add m sh) D1) Δ' st') := by
    orw_ [parSubT_liftListT hm hθ hsh hD1]
    exact PrefixLiftRel_SmallTyOK hm hΔ hΔ' hst hst' hD' hpre hsD1
  have hD1L_sm : Thm envM Γ (isLargeT (parSubT (liftListT m zero θ) (add m sh) D1) (stγ st') =ₒ zero) := by
    orw_ [parSubT_liftListT hm hθ hsh hD1, LiftStRel_isLarge hm hst hst' hD' hlstL, hD'sm]
  have ha_ev : Thm envM Γ (EvCasesOK Δ' a (parSubT (liftListT m zero θ) (add m sh) D1) st' ca) :=
    Thm.conjI (by otype) (by otype) ha_evs
      (by ointro_c _h; ointro_c hlg; olift_c hD1L_sm; olift_c hD1L_sm; orw_ [hD1L_sm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
  have evL := unpackEvEnv hΔ' hg hγ hθm hshm hst' hρm henvL
  have ha_fl_γ : Thm envM Γ (flevelT a (stγ st') =ₒ sub (flevelT D1 γ) (lit 1)) := by
    orw_ [ha_fl, flevelT_parSubT_st evL.ed.hfv]
  have henvB := EvEnvRel_beta_cons hΔ' hg hγ hθm hshm hst' hρm hD1 ha hca henvL hD1s hD'ge1
    (le_trans (by otype) (litTy 2) (litTy 3) hD'le2 (lit_le (by decide : 2 ≤ 3)))
    (by ointro_c hf3; olift_c hD'le2; orw_ [hf3] at hD'le2; exact Thm.exfalso (not_le_3_2 hD'le2) (by otype))
    (by ointro_c hlg; ointro_c _h; olift_c hD1sm_γ; olift_c hD1sm_γ; olift_c hlg; orw_ [hD1sm_γ] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
    (by ointro_c _h; olift_c hD1ns; exact hD1ns)
    hbD1L hsD1L ha_ns ha_fl_γ ha_kr
    (by ointro_c hc4; olift_c hD1sm_γ; have hlg := Thm.conjE2 (by otype) (by otype) (Case4HeadT_flevel2_isLarge_pos (by otype : Tm envM _ D1.lift) (by otype : Tm envM _ γ.lift) hc4); orw_ [hD1sm_γ] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
    (by ointro_c _h; ointro_c hlg; olift_c hD1L_sm; olift_c hD1L_sm; orw_ [hD1L_sm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
    ha_sm hdca ha_ev
  have sb0 := allE6_of_env ihb henvB; onorm_c at sb0; have sb := sb0.mp henvB
  have hpsB_eq : Thm envM Γ (parSubT (S (pair a (liftListT m zero θ))) (add m sh) B =ₒ
      instT (snd (Obj.div 7 (liftT m (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) zero))) a zero) := by
    orw_ [hpi_lift, snd_div7_pi (liftTTy hm hD' Obj.zeroTy) (liftTTy hm hB' (litTy 1)),
      parSubT_cons_inst0 ha hθm hshm hB, parSubT_ext_liftListT hm hθ hsh hB]
  have hpsb_eq : Thm envM Γ (parSubT (S (pair a (liftListT m zero θ))) (add m sh) b =ₒ
      instT (liftT m (parSubT (extSubT θ) (S sh) b) (lit 1)) a zero) := by
    orw_ [parSubT_cons_inst0 ha hθm hshm hb, parSubT_ext_liftListT hm hθ hsh hb]
  have hc4_inst : Thm envM Γ (Case4HeadT (instT (snd (Obj.div 7 (liftT m (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) zero))) a zero) =ₒ zero) := by
    have hc4L := Case4HeadT_liftT (piETy hD' hB') hm Obj.zeroTy hc4_0
    orw_ [hpi_lift] at hc4L
    have hc4_st : Thm envM Γ (Case4HeadT (liftT m (parSubT (extSubT θ) (S sh) B) (lit 1)) =ₒ zero) :=
      Thm.disjEH (by otype) (by otype) (by otype) (Case4HeadT_pi_cases (liftTTy hm hD' Obj.zeroTy) (liftTTy hm hB' (litTy 1)) hc4L)
        (fun hbase => by
          onorm_c at hbase ⊢
          olift_c hD'sm; olift_c hlstL
          have hL := LiftStRel_isLarge (weakNat hm) (weakNat hst) (weakNat hst') (weakNat hD') hlstL
          onorm_c at hL
          have hnc := not_Case4BaseT_of_isLarge_dom_zero
            (liftTTy (weakNat hm) (parSubTTy (weakNat hθ) (weakNat hsh) (weakNat hD1)) Obj.zeroTy)
            (liftTTy (weakNat hm) (parSubTTy (extSubTTy (weakNat hθ)) (STy (weakNat hsh)) (weakNat hB)) (litTy 1))
            (stγTy (weakNat hst'))
            (by orw_ [hL, hD'sm])
          exact Thm.exfalso (hnc.mp hbase) (by otype))
        (fun hstep => by onorm_c at hstep ⊢; exact Thm.conjE2 (by otype) (by otype) hstep)
    orw_ [hpi_lift, snd_div7_pi (liftTTy hm hD' Obj.zeroTy) (liftTTy hm hB' (litTy 1))]
    exact Case4HeadT_instT (liftTTy hm hB' (litTy 1)) ha Obj.zeroTy hc4_st ha_ns
  have hfl_lg_inst := Case4HeadT_flevel2_isLarge_pos (by otype) (stγTy hst') hc4_inst
  orw_ [hpsB_eq] at sb
  unfold EvCasesOK at sb
  have hsb4 := ((Thm.conjE2 (by otype) (by otype) sb).mp (Thm.conjE1 (by otype) (by otype) hfl_lg_inst)).mp (Thm.conjE2 (by otype) (by otype) hfl_lg_inst)
  unfold EvCase4OK at hsb4
  have hsp_b0 := Thm.allE (Thm.allE (Thm.allE hsb4 Obj.zeroTy) hΔ') hst'
  onorm_c at hsp_b0
  have hsp_b := Thm.allE ((hsp_b0.mp (PrefixLiftRel_zero hΔ' hst')).mp hch') hsp_tail
  onorm_c at hsp_b
  orw_ [liftT_zero_n (by otype) Obj.zeroTy, liftT_zero_n (by otype) Obj.zeroTy, liftT_zero_n (by otype) Obj.zeroTy] at hsp_b
  have hsub_cons : Thm envM Γ (subCodeT (S (pair ca (liftListT m zero ρ))) zero (litT b) =ₒ
      instTT (liftT m (subCodeT ρ (lit 1) (litT b)) zero) ca (litT zero)) :=
    subCodeT_cons_liftList hm hca hρ hb
  orw_ [hsub_cons] at hsp_b
  have hdcDL := bcongr_lift_natCode (CtxExtRel_apply hm hΔ hΔ' hcD hcD natCodeTy hctxL hdcD)
  have hdcbL := bcongr_lift_natCode (CtxExtRel_apply hm hΔ hΔ' hcb hcb natCodeTy hctxL hdcb)
  have hsub_bw := BInhabT_EvalSub_beta_bw hΔ' (liftTTy hm hcD Obj.zeroTy) (liftTTy hm hcb Obj.zeroTy) hca hdcDL hdcbL hdca
  have hlamL := osymmM (liftT_lamTT hm hcD hcb Obj.zeroTy)
  orw_ [hlamL] at hsub_bw
  have hkr_beta : Thm envM Γ (∀ₒ v, le1T v =ₒ zero →ₒ
      BDeriv natT Δ'.lift
        (instL1T (appE (liftT m (krT (lamE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) b)) st) zero)
          (argT (fst (Obj.div 7 (liftT m (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) zero))) a st')).lift v)
        (instL1T (krT (parSubT (S (pair a (liftListT m zero θ))) (add m sh) b) st').lift v)
        (instL1T (krT (instT (snd (Obj.div 7 (liftT m (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) zero))) a zero).lift st'.lift) v)) := by
    ointro_c; ointro_c hlev
    olift_c henvL; olift_c henvL; olift_c hD1s; olift_c hD1s; olift_c hD1ns; olift_c hD1ns
    olift_c hD'ge1; olift_c hD'ge1; olift_c hD'le2; olift_c hD'le2; olift_c hD1sm_γ; olift_c hD1sm_γ
    olift_c hD1L_sm; olift_c hD1L_sm; olift_c ha_fl; olift_c ha_fl
    olift_c ha_kr; olift_c ha_kr; olift_c ha_ns; olift_c ha_ns; olift_c hch'; olift_c hch'
    olift_c hlstL; olift_c hlstL; olift_c hpi_lift; olift_c hpi_lift; olift_c hfst_pi; olift_c hfst_pi
    olift_c hpsb_eq; olift_c hpsb_eq; olift_c hfl_lg_inst; olift_c hfl_lg_inst
    olift_c hdb_raw; olift_c hdb_raw
    let Γv := (fun {Γ} (_ : Thm envM Γ _) => Γ) hlev
    have evL2 := unpackEvEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henvL
    have hflDL : Thm envM Γv (flevelT (parSubT (liftListT m.lift.lift zero θ.lift.lift) (add m.lift.lift sh.lift.lift) D1.lift.lift) (stγ st'.lift.lift) =ₒ
        flevelT D1.lift.lift γ.lift.lift) := by
      dsimp only [Γv]; onorm_c; orw_ [flevelT_parSubT_st evL2.ed.hfv]
    have hDL_ge1 : Thm envM Γv (lit 1 ≤ₒ flevelT (parSubT (liftListT m.lift.lift zero θ.lift.lift) (add m.lift.lift sh.lift.lift) D1.lift.lift) (stγ st'.lift.lift)) := by
      dsimp only [Γv] at hflDL ⊢; onorm_c at hflDL ⊢; orw_ [hflDL]; exact hD'ge1
    have hDL_le2 : Thm envM Γv (flevelT (parSubT (liftListT m.lift.lift zero θ.lift.lift) (add m.lift.lift sh.lift.lift) D1.lift.lift) (stγ st'.lift.lift) ≤ₒ lit 2) := by
      dsimp only [Γv] at hflDL ⊢; onorm_c at hflDL ⊢; orw_ [hflDL]; exact hD'le2
    have hflaS : Thm envM Γv (S (flevelT a.lift.lift (stγ st'.lift.lift)) =ₒ
        flevelT (parSubT (liftListT m.lift.lift zero θ.lift.lift) (add m.lift.lift sh.lift.lift) D1.lift.lift) (stγ st'.lift.lift)) := by
      dsimp only [Γv] at hDL_ge1 ⊢; onorm_c at hDL_ge1 ⊢; orw_ [ha_fl]; exact succ_sub_one_of_pos (by otype) hDL_ge1
    dsimp only [Γv] at hflDL hDL_ge1 hDL_le2 hflaS; onorm_c at hflDL hDL_ge1 hDL_le2 hflaS
    have hkra_kr := Thm.conjE1 (by otype) (by otype) ha_kr
    have hda_dom := BDeriv_krT_domT_small (by otype) (by otype) (by otype) (by otype) (by otype) hDL_ge1 hDL_le2 hD1L_sm hflaS hflaS hkra_kr
    have hhyg_a := bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) hda_dom hch'
    have hdom_hyg := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hhyg_a)
    have ha_hyg := Thm.conjE1 (by otype) (by otype) hhyg_a
    have htf_ext := TypeEnvRelFull_ext_small_hyg (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      evL2.htf hD1s hD1ns hD'ge1 hD'le2 hdom_hyg
    have hnbp_ext := EnvNonBasePos_ext_small (by otype) (by otype) (by otype) (by otype) (by otype) hD1ns evL2.ed.hnsv evL2.hnbp
    have hkr_b_e := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype)
      (kr_sound_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        hdb_raw (Thm.conjI (by otype) (by otype) htf_ext hnbp_ext)))
    have hm2 : Tm envM Γv m.lift.lift := by otype
    have hθ2 : Tm envM Γv θ.lift.lift := by otype
    have hsh2 : Tm envM Γv sh.lift.lift := by otype
    have hD12 : Tm envM Γv D1.lift.lift := by otype
    have hb2 : Tm envM Γv b.lift.lift := by otype
    have hB2 : Tm envM Γv B.lift.lift := by otype
    have hst'2 : Tm envM Γv st'.lift.lift := by otype
    have ha2 : Tm envM Γv a.lift.lift := by otype
    dsimp only [Γv] at hm2 hθ2 hsh2 hD12 hb2 hB2 hst'2 ha2
    have hB_e2 : Thm envM Γv (flevelT (parSubT (extSubT (liftListT m.lift.lift zero θ.lift.lift)) (S (add m.lift.lift sh.lift.lift)) B.lift.lift)
        (stγ (extSt (parSubT (liftListT m.lift.lift zero θ.lift.lift) (add m.lift.lift sh.lift.lift) D1.lift.lift) st'.lift.lift)) =ₒ lit 2) := by
      dsimp only [Γv]; onorm_c
      have h := Thm.conjE1 (by otype) (by otype) hfl_lg_inst
      orw_ [hpi_lift, snd_div7_pi (by otype) (by otype), ← parSubT_ext_liftListT hm2 hθ2 hsh2 hB2,
        flevelT_inst_zero (by otype) ha2 (stγTy hst'2), ha_fl] at h
      unfold extSt; orw_ [stγ_pack]; exact h
    have hB_elg : Thm envM Γv (zero <ₒ isLargeT (parSubT (extSubT (liftListT m.lift.lift zero θ.lift.lift)) (S (add m.lift.lift sh.lift.lift)) B.lift.lift)
        (stγ (extSt (parSubT (liftListT m.lift.lift zero θ.lift.lift) (add m.lift.lift sh.lift.lift) D1.lift.lift) st'.lift.lift))) := by
      dsimp only [Γv]; onorm_c
      have h := Thm.conjE2 (by otype) (by otype) hfl_lg_inst
      have ha_sm' := isLargeT_zero_of_NoLargeSortT ha2 (stγTy hst'2) ha_ns
      orw_ [hpi_lift, snd_div7_pi (by otype) (by otype), ← parSubT_ext_liftListT hm2 hθ2 hsh2 hB2,
        isLargeT_inst_zero (by otype) ha2 (stγTy hst'2) ha_sm', ha_fl] at h
      unfold extSt; orw_ [stγ_pack]; exact h
    dsimp only [Γv] at hB_e2 hB_elg; onorm_c at hB_e2 hB_elg
    unfold KrCasesOK at hkr_b_e
    have hkb4 := ((Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkr_b_e))).mp hB_e2).mp hB_elg
    unfold KrCase4OK at hkb4
    have hkb_v0 := Thm.allE (Thm.conjE1 (by otype) (by otype) hkb4) (by otype : Tm envM _ (.bvar 1)); onorm_c at hkb_v0
    have hkb_v := hkb_v0.mp hlev
    have hbeta_v := BDeriv.beta (by otype) (by otype) (by otype) (by otype) (by otype) hkb_v hda_dom
    have hfla_sub1 : Thm envM Γv (sub (flevelT a.lift.lift (stγ st'.lift.lift)) (lit 1) =ₒ zero) := by
      dsimp only [Γv]; onorm_c; orw_ [← hflaS] at hDL_le2; exact le_of_succ_le_succ (by otype) (litTy 1) hDL_le2
    dsimp only [Γv] at hfla_sub1; onorm_c at hfla_sub1
    have ha_sm' := isLargeT_zero_of_NoLargeSortT ha2 (stγTy hst'2) ha_ns
    have hac_a := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ha_kr))
    have ha_wf := instL1T_self_of_kr_small (by otype) (by otype) (by otype) (by otype) hch' hDL_ge1 hDL_le2 hD1L_sm hflaS hkra_kr
    have hkr_b_inst_eq : Thm envM Γv (krT (parSubT (S (pair a.lift.lift (liftListT m.lift.lift zero θ.lift.lift))) (add m.lift.lift sh.lift.lift) b.lift.lift) st'.lift.lift =ₒ
        instT (krT (parSubT (extSubT (liftListT m.lift.lift zero θ.lift.lift)) (S (add m.lift.lift sh.lift.lift)) b.lift.lift)
          (extSt (parSubT (liftListT m.lift.lift zero θ.lift.lift) (add m.lift.lift sh.lift.lift) D1.lift.lift) st'.lift.lift))
          (krT a.lift.lift st'.lift.lift) zero) := by
      dsimp only [Γv]; onorm_c
      orw_ [hpsb_eq, ← parSubT_ext_liftListT hm2 hθ2 hsh2 hb2]
      exact krT_inst_zero_small (by otype) (by otype) ha2 hst'2 ha_fl hfla_sub1 ha_sm' hac_a ha_wf
    have hkr_B_inst_eq : Thm envM Γv (krT (instT (snd (Obj.div 7 (liftT m.lift.lift (piE (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift)) zero))) a.lift.lift zero) st'.lift.lift =ₒ
        instT (krT (parSubT (extSubT (liftListT m.lift.lift zero θ.lift.lift)) (S (add m.lift.lift sh.lift.lift)) B.lift.lift)
          (extSt (parSubT (liftListT m.lift.lift zero θ.lift.lift) (add m.lift.lift sh.lift.lift) D1.lift.lift) st'.lift.lift))
          (krT a.lift.lift st'.lift.lift) zero) := by
      dsimp only [Γv]; onorm_c
      orw_ [hpi_lift, snd_div7_pi (by otype) (by otype), ← parSubT_ext_liftListT hm2 hθ2 hsh2 hB2]
      exact krT_inst_zero_small (by otype) (by otype) ha2 hst'2 ha_fl hfla_sub1 ha_sm' hac_a ha_wf
    have harg_eq : Thm envM Γv (argT (fst (Obj.div 7 (liftT m.lift.lift (piE (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift)) zero))) a.lift.lift st'.lift.lift =ₒ
        krT a.lift.lift st'.lift.lift) := by
      dsimp only [Γv]; onorm_c
      orw_ [hfst_pi]
      exact Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 2) hDL_le2)
        (fun h2 => by onorm_c at h2 ⊢; exact argT_fl2 (by otype) (by otype) (by otype) h2)
        (fun hlt2 => by
          onorm_c at hlt2 ⊢
          olift_c hDL_ge1; olift_c ha_fl
          let Γlt := (fun {Γ} (_ : Thm envM Γ _) => Γ) hlt2
          have h1 := le_antisymm (by otype) (litTy 1) (le_of_succ_le_succ (by otype) (litTy 1) hlt2) hDL_ge1
          have ha0 : Thm envM Γlt (flevelT a.lift.lift.lift (stγ st'.lift.lift.lift) =ₒ zero) := by
            dsimp only [Γlt]; onorm_c; orw_ [ha_fl, h1, lit_sub 1 1]
          dsimp only [Γlt] at ha0; onorm_c at ha0
          orw_ [argT_fl1 (by otype) (by otype) (by otype) h1, krT_eq_trueIT_of_flevel_zero (by otype) (by otype) ha0])
    have hkr_lamL : Thm envM Γv (liftT m.lift.lift (krT (lamE (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) b.lift.lift)) st.lift.lift) zero =ₒ
        lamE (domT (parSubT (liftListT m.lift.lift zero θ.lift.lift) (add m.lift.lift sh.lift.lift) D1.lift.lift) st'.lift.lift)
          (krT (parSubT (extSubT (liftListT m.lift.lift zero θ.lift.lift)) (S (add m.lift.lift sh.lift.lift)) b.lift.lift)
            (extSt (parSubT (liftListT m.lift.lift zero θ.lift.lift) (add m.lift.lift sh.lift.lift) D1.lift.lift) st'.lift.lift))) := by
      dsimp only [Γv]; onorm_c
      have hl_lam : Thm envM Γv (liftT m.lift.lift (lamE (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) b.lift.lift)) zero =ₒ
          lamE (parSubT (liftListT m.lift.lift zero θ.lift.lift) (add m.lift.lift sh.lift.lift) D1.lift.lift)
            (parSubT (extSubT (liftListT m.lift.lift zero θ.lift.lift)) (S (add m.lift.lift sh.lift.lift)) b.lift.lift)) := by
        dsimp only [Γv]; onorm_c
        unfold lamE tagT
        orw_ [liftT_lam hm2 (by otype) (by otype) Obj.zeroTy]
        rw [show S zero = lit 1 from rfl]
        orw_ [← parSubT_liftListT hm2 hθ2 hsh2 hD12,
          ← parSubT_ext_liftListT hm2 hθ2 hsh2 hb2]
      have hfl_b_e : Thm envM Γv (flevelT (parSubT (extSubT (liftListT m.lift.lift zero θ.lift.lift)) (S (add m.lift.lift sh.lift.lift)) b.lift.lift)
          (S (pair (sub (flevelT (parSubT (liftListT m.lift.lift zero θ.lift.lift) (add m.lift.lift sh.lift.lift) D1.lift.lift) (stγ st'.lift.lift)) (lit 1)) (stγ st'.lift.lift))) =ₒ lit 1) := by
        dsimp only [Γv]; onorm_c
        have evE := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (Thm.conjI (by otype) (by otype) htf_ext hnbp_ext)
        have hfb := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype) hdb_raw evE.hcs evE.hfl
        have h1 : Thm envM Γv (S (flevelT (parSubT (extSubT (liftListT m.lift.lift zero θ.lift.lift)) (S (add m.lift.lift sh.lift.lift)) b.lift.lift)
            (stγ (extSt (parSubT (liftListT m.lift.lift zero θ.lift.lift) (add m.lift.lift sh.lift.lift) D1.lift.lift) st'.lift.lift))) =ₒ lit 2) := by
          dsimp only [Γv]; onorm_c
          orw_ [flevelT_parSubT_st evE.hfv, hfb.2, ← flevelT_parSubT_st evE.hfv, hB_e2]
        have h2 := (succ_inj (by otype) (litTy 1)).mp h1
        unfold extSt at h2; orw_ [stγ_pack] at h2; exact h2
      dsimp only [Γv] at hl_lam hfl_b_e; onorm_c at hl_lam hfl_b_e
      orw_ [← LiftStRel_kr (by otype) (by otype) (by otype) (by otype) hlstL, hl_lam, krT_lam (by otype) (by otype) (by otype), hfl_b_e]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]; unfold domT; exact Thm.refl (by otype)
    dsimp only [Γv] at hkr_b_inst_eq hkr_B_inst_eq harg_eq hkr_lamL
    onorm_c at hkr_b_inst_eq hkr_B_inst_eq harg_eq hkr_lamL
    have hinst_lhs : Thm envM Γv (instL1T (appE (liftT m.lift.lift (krT (lamE (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) b.lift.lift)) st.lift.lift) zero)
          (argT (fst (Obj.div 7 (liftT m.lift.lift (piE (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift)) zero))) a.lift.lift st'.lift.lift)) (.bvar 1) =ₒ
        appE (lamE (domT (parSubT (liftListT m.lift.lift zero θ.lift.lift) (add m.lift.lift sh.lift.lift) D1.lift.lift) st'.lift.lift)
          (instL1T (krT (parSubT (extSubT (liftListT m.lift.lift zero θ.lift.lift)) (S (add m.lift.lift sh.lift.lift)) b.lift.lift)
            (extSt (parSubT (liftListT m.lift.lift zero θ.lift.lift) (add m.lift.lift sh.lift.lift) D1.lift.lift) st'.lift.lift)) (.bvar 1)))
          (krT a.lift.lift st'.lift.lift)) := by
      dsimp only [Γv]; onorm_c
      orw_ [hkr_lamL, harg_eq, instL1T_app (by otype) (by otype) (by otype), instL1T_lam (by otype) (by otype) (by otype),
        instL1T_self_of_HygieneT (by otype) (by otype) hdom_hyg, instL1T_self_of_HygieneT (by otype) (by otype) ha_hyg]
    have hinst_rhs : Thm envM Γv (instL1T (krT (parSubT (S (pair a.lift.lift (liftListT m.lift.lift zero θ.lift.lift))) (add m.lift.lift sh.lift.lift) b.lift.lift) st'.lift.lift) (.bvar 1) =ₒ
        instT (instL1T (krT (parSubT (extSubT (liftListT m.lift.lift zero θ.lift.lift)) (S (add m.lift.lift sh.lift.lift)) b.lift.lift)
          (extSt (parSubT (liftListT m.lift.lift zero θ.lift.lift) (add m.lift.lift sh.lift.lift) D1.lift.lift) st'.lift.lift)) (.bvar 1))
          (krT a.lift.lift st'.lift.lift) zero) := by
      dsimp only [Γv]; onorm_c
      orw_ [hkr_b_inst_eq, instL1T_instT (by otype) (by otype) Obj.zeroTy (by otype),
        instL1T_self_of_HygieneT (by otype) (by otype) ha_hyg]
    have hinst_ty : Thm envM Γv (instL1T (krT (instT (snd (Obj.div 7 (liftT m.lift.lift (piE (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift)) zero))) a.lift.lift zero) st'.lift.lift) (.bvar 1) =ₒ
        instT (instL1T (krT (parSubT (extSubT (liftListT m.lift.lift zero θ.lift.lift)) (S (add m.lift.lift sh.lift.lift)) B.lift.lift)
          (extSt (parSubT (liftListT m.lift.lift zero θ.lift.lift) (add m.lift.lift sh.lift.lift) D1.lift.lift) st'.lift.lift)) (.bvar 1))
          (krT a.lift.lift st'.lift.lift) zero) := by
      dsimp only [Γv]; onorm_c
      orw_ [hkr_B_inst_eq, instL1T_instT (by otype) (by otype) Obj.zeroTy (by otype),
        instL1T_self_of_HygieneT (by otype) (by otype) ha_hyg]
    dsimp only [Γv] at hinst_lhs hinst_rhs hinst_ty; onorm_c at hinst_lhs hinst_rhs hinst_ty
    orw_ [hinst_lhs, hinst_rhs, hinst_ty]; exact hbeta_v
  exact BInhabT_EvalSub_EvCase4At
    (hch := hch') (hc4 := hc4_inst) (hev2 := hsp_b) (hkeq := hkr_beta)
    (hdc1 := BDeriv_appTT_defeq hΔ' (by otype) (by otype) hca hca
      (bcongr_lift_natCode
        (CtxExtRel_apply hm hΔ hΔ' (lamTTTy hcD hcb) (lamTTTy hcD hcb) natCodeTy hctxL
          (BDeriv_lamTT_defeq hΔ hcD hcD hcb hcb hdcD hdcb)))
      hdca)
    (hdc2 := BDeriv_instTT_defeq hΔ' (liftTTy hm hcb Obj.zeroTy) (liftTTy hm hcb Obj.zeroTy) hca hca (litTTy Obj.zeroTy) (litTTy Obj.zeroTy)
      hdcbL hdca (BDeriv_litT_ty hΔ' Obj.zeroTy))
    (hsub := hsub_bw)
    hsp_tail hΔ' hst' (by otype) (by otype) (by otype) (by otype) (by otype)

private theorem ev_lamDF_side_case4 {Γ : List VExpr} {Δ g γ θ sh st ρ D1 D_s b B : VExpr}
    (hΔ : Tm envM Γ Δ) (hg : Tm envM Γ g) (hγ : Tm envM Γ γ) (hθ : Tm envM Γ θ)
    (hsh : Tm envM Γ sh) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ)
    (hD1 : Tm envM Γ D1) (hDsT : Tm envM Γ D_s) (hb : Tm envM Γ b) (hB : Tm envM Γ B)
    (henv : Thm envM Γ (EvEnvRel Δ g γ θ sh st ρ))
    (hD1s : Thm envM Γ (sortsOKT D1 =ₒ zero))
    (hD1ns : Thm envM Γ (NoLargeSortT D1 =ₒ zero))
    (hD'ge1 : Thm envM Γ (lit 1 ≤ₒ flevelT D1 γ))
    (hD'le2 : Thm envM Γ (flevelT D1 γ ≤ₒ lit 2))
    (hD1sm_γ : Thm envM Γ (isLargeT D1 γ =ₒ zero))
    (hbD1 : Thm envM Γ (BaseTyOK Δ (parSubT θ sh D1) st))
    (hsD1 : Thm envM Γ (SmallTyOK (parSubT θ sh D1) Δ st))
    (hD'sm : Thm envM Γ (isLargeT (parSubT θ sh D1) (stγ st) =ₒ zero))
    (hc4_0 : Thm envM Γ (Case4HeadT (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) =ₒ zero))
    (hdcD : Thm envM Γ (BDeriv natT Δ (subCodeT ρ zero (litT D_s)) (subCodeT ρ zero (litT D_s)) natCode))
    (hdcb : Thm envM Γ (BDeriv natT Δ (subCodeT ρ (lit 1) (litT b)) (subCodeT ρ (lit 1) (litT b)) natCode))
    (hdb_raw : Thm envM Γ (BDeriv natT (S (pair D1 g)) b b B))
    (ihb : Thm envM Γ (∀ₒ Δ', ∀ₒ γ', ∀ₒ θ', ∀ₒ sh', ∀ₒ st', ∀ₒ ρ',
      EvEnvRel Δ' (S (pair D1.lift.lift.lift.lift.lift.lift g.lift.lift.lift.lift.lift.lift)) γ' θ' sh' st' ρ' →ₒ
      EvCasesOK Δ' (parSubT θ' sh' b.lift.lift.lift.lift.lift.lift) (parSubT θ' sh' B.lift.lift.lift.lift.lift.lift) st'
        (subCodeT ρ' zero (litT b.lift.lift.lift.lift.lift.lift)))) :
    Thm envM Γ (EvCase4OK Δ (lamE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) b))
      (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) st
      (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b)))) := by
  let D' := parSubT θ sh D1
  let b' := parSubT (extSubT θ) (S sh) b
  let B' := parSubT (extSubT θ) (S sh) B
  let cD := subCodeT ρ zero (litT D_s)
  let cb := subCodeT ρ (lit 1) (litT b)
  let c_lam := lamTT cD cb
  unfold EvCase4OK
  ointro_c; ointro_c; ointro_c; ointro_c hpre; ointro_c hch'; ointro_c
  olift_c henv; olift_c henv; olift_c henv; olift_c henv; olift_c henv; olift_c henv
  olift_c hD1s; olift_c hD1s; olift_c hD1s; olift_c hD1s; olift_c hD1s; olift_c hD1s
  olift_c hD1ns; olift_c hD1ns; olift_c hD1ns; olift_c hD1ns; olift_c hD1ns; olift_c hD1ns
  olift_c hD'ge1; olift_c hD'ge1; olift_c hD'ge1; olift_c hD'ge1; olift_c hD'ge1; olift_c hD'ge1
  olift_c hD'le2; olift_c hD'le2; olift_c hD'le2; olift_c hD'le2; olift_c hD'le2; olift_c hD'le2
  olift_c hD1sm_γ; olift_c hD1sm_γ; olift_c hD1sm_γ; olift_c hD1sm_γ; olift_c hD1sm_γ; olift_c hD1sm_γ
  olift_c hbD1; olift_c hbD1; olift_c hbD1; olift_c hbD1; olift_c hbD1; olift_c hbD1
  olift_c hsD1; olift_c hsD1; olift_c hsD1; olift_c hsD1; olift_c hsD1; olift_c hsD1
  olift_c hD'sm; olift_c hD'sm; olift_c hD'sm; olift_c hD'sm; olift_c hD'sm; olift_c hD'sm
  olift_c hc4_0; olift_c hc4_0; olift_c hc4_0; olift_c hc4_0; olift_c hc4_0; olift_c hc4_0
  olift_c hdcD; olift_c hdcD; olift_c hdcD; olift_c hdcD; olift_c hdcD; olift_c hdcD
  olift_c hdcb; olift_c hdcb; olift_c hdcb; olift_c hdcb; olift_c hdcb; olift_c hdcb
  olift_c hdb_raw; olift_c hdb_raw; olift_c hdb_raw; olift_c hdb_raw; olift_c hdb_raw; olift_c hdb_raw
  olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb
  olift_c hpre; olift_c hpre; olift_c hch'
  let Γ4 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hch'
  have hsp4 : Tm envM Γ4 (.bvar 0) := by otype
  have hΔ4 : Tm envM Γ4 (.bvar 4) := by otype
  have hst4 : Tm envM Γ4 (.bvar 3) := by otype
  have hm4 : Tm envM Γ4 (.bvar 5) := by otype
  have hA4 : Tm envM Γ4 (liftT (.bvar 5) (piE (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift D1.lift.lift.lift.lift.lift.lift)
      (parSubT (extSubT θ.lift.lift.lift.lift.lift.lift) (S sh.lift.lift.lift.lift.lift.lift) B.lift.lift.lift.lift.lift.lift)) zero) := by otype
  have hke4 : Tm envM Γ4 (liftT (.bvar 5) (krT (lamE (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift D1.lift.lift.lift.lift.lift.lift)
      (parSubT (extSubT θ.lift.lift.lift.lift.lift.lift) (S sh.lift.lift.lift.lift.lift.lift) b.lift.lift.lift.lift.lift.lift))
      st.lift.lift.lift.lift.lift.lift) zero) := by otype
  have hc4_tm : Tm envM Γ4 (liftT (.bvar 5) (lamTT (subCodeT ρ.lift.lift.lift.lift.lift.lift zero (litT D_s.lift.lift.lift.lift.lift.lift))
      (subCodeT ρ.lift.lift.lift.lift.lift.lift (lit 1) (litT b.lift.lift.lift.lift.lift.lift))) zero) := by otype
  refine (Thm.iffE2 (by otype) (by otype) (EvCase4At_unfold hsp4 hΔ4 hst4 hA4 hke4 hc4_tm)).mp ?_
  have hlst := PrefixLiftRel_to_LiftStRel hm4 (by otype) hΔ4 (by otype) hst4 hpre
  have hpi_lift : Thm envM Γ4 (liftT (.bvar 5) (piE D'.lift.lift.lift.lift.lift.lift B'.lift.lift.lift.lift.lift.lift) zero =ₒ
      piE (liftT (.bvar 5) D'.lift.lift.lift.lift.lift.lift zero)
          (liftT (.bvar 5) B'.lift.lift.lift.lift.lift.lift (lit 1))) := by
    unfold piE tagT; rw [show lit 1 = S zero from rfl]; exact liftT_forallE hm4 (by otype) (by otype) Obj.zeroTy
  have hncb : Thm envM Γ4 (¬ₒ (Case4BaseT (liftT (.bvar 5) (piE D'.lift.lift.lift.lift.lift.lift B'.lift.lift.lift.lift.lift.lift) zero) =ₒ zero)) := by
    orw_ [hpi_lift]
    exact not_Case4BaseT_of_isLarge_dom_zero (by otype) (by otype) (stγTy hst4)
      (by dsimp only [D']; onorm_c
          orw_ [LiftStRel_isLarge hm4 (by otype : Tm envM Γ4 st.lift.lift.lift.lift.lift.lift) hst4
            (by otype : Tm envM Γ4 (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift D1.lift.lift.lift.lift.lift.lift)) hlst, hD'sm])
  dsimp only [Γ4] at hpi_lift hncb ⊢
  dsimp only [D', B'] at hpi_lift hncb
  onorm_c at hpi_lift; onorm_c at hncb
  refine Thm.conjI (by otype) (by otype)
    (by ointro_c _h; ointro_c hcb; olift_c hncb; olift_c hncb; exact Thm.exfalso (hncb.mp hcb) (by otype)) ?_
  ointro_c; ointro_c; ointro_c; ointro_c _hsp; ointro_c _hm5; ointro_c _hncb2; ointro_c hvsa
  olift_c henv; olift_c henv; olift_c henv; olift_c henv; olift_c henv; olift_c henv; olift_c henv
  olift_c hD1s; olift_c hD1s; olift_c hD1s; olift_c hD1s; olift_c hD1s; olift_c hD1s; olift_c hD1s
  olift_c hD1ns; olift_c hD1ns; olift_c hD1ns; olift_c hD1ns; olift_c hD1ns; olift_c hD1ns; olift_c hD1ns
  olift_c hD'ge1; olift_c hD'ge1; olift_c hD'ge1; olift_c hD'ge1; olift_c hD'ge1; olift_c hD'ge1; olift_c hD'ge1
  olift_c hD'le2; olift_c hD'le2; olift_c hD'le2; olift_c hD'le2; olift_c hD'le2; olift_c hD'le2; olift_c hD'le2
  olift_c hD1sm_γ; olift_c hD1sm_γ; olift_c hD1sm_γ; olift_c hD1sm_γ; olift_c hD1sm_γ; olift_c hD1sm_γ; olift_c hD1sm_γ
  olift_c hbD1; olift_c hbD1; olift_c hbD1; olift_c hbD1; olift_c hbD1; olift_c hbD1; olift_c hbD1
  olift_c hsD1; olift_c hsD1; olift_c hsD1; olift_c hsD1; olift_c hsD1; olift_c hsD1; olift_c hsD1
  olift_c hD'sm; olift_c hD'sm; olift_c hD'sm; olift_c hD'sm; olift_c hD'sm; olift_c hD'sm; olift_c hD'sm
  olift_c hc4_0; olift_c hc4_0; olift_c hc4_0; olift_c hc4_0; olift_c hc4_0; olift_c hc4_0; olift_c hc4_0
  olift_c hdcD; olift_c hdcD; olift_c hdcD; olift_c hdcD; olift_c hdcD; olift_c hdcD; olift_c hdcD
  olift_c hdcb; olift_c hdcb; olift_c hdcb; olift_c hdcb; olift_c hdcb; olift_c hdcb; olift_c hdcb
  olift_c hdb_raw; olift_c hdb_raw; olift_c hdb_raw; olift_c hdb_raw; olift_c hdb_raw; olift_c hdb_raw; olift_c hdb_raw
  olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb
  olift_c hpre; olift_c hpre; olift_c hpre; olift_c hpre; olift_c hpre; olift_c hpre; olift_c hpre
  olift_c hch'; olift_c hch'; olift_c hch'; olift_c hch'; olift_c hch'; olift_c hch'; olift_c hch'
  olift_c hpi_lift; olift_c hpi_lift; olift_c hpi_lift; olift_c hpi_lift; olift_c hpi_lift; olift_c hpi_lift; olift_c hpi_lift
  exact ev_lamDF_side_case4_step (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    henv hD1s hD1ns hD'ge1 hD'le2 hD1sm_γ hbD1 hsD1 hD'sm hc4_0 hdcD hdcb hdb_raw ihb hpre hch' hpi_lift hvsa

private theorem ev_lamDF_side_case1 {Γ : List VExpr} {Δ g γ θ sh st ρ D1 D_s b B : VExpr}
    (hΔ : Tm envM Γ Δ) (hg : Tm envM Γ g) (hγ : Tm envM Γ γ) (hθ : Tm envM Γ θ)
    (hsh : Tm envM Γ sh) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ)
    (hD1 : Tm envM Γ D1) (hDsT : Tm envM Γ D_s) (hb : Tm envM Γ b) (hB : Tm envM Γ B)
    (henv : Thm envM Γ (EvEnvRel Δ g γ θ sh st ρ))
    (hD1s : Thm envM Γ (sortsOKT D1 =ₒ zero))
    (hD1ns : Thm envM Γ (NoLargeSortT D1 =ₒ zero))
    (hD1_1or2 : Thm envM Γ (flevelT D1 γ =ₒ lit 1 ∨ₒ flevelT D1 γ =ₒ lit 2))
    (hbD1 : Thm envM Γ (BaseTyOK Δ (parSubT θ sh D1) st))
    (hsD1 : Thm envM Γ (SmallTyOK (parSubT θ sh D1) Δ st))
    (hbB : Thm envM Γ (BaseTyOK (S (pair (domT (parSubT θ sh D1) st) Δ)) (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D1) st)))
    (hD'fl : Thm envM Γ (flevelT (parSubT θ sh D1) (stγ st) =ₒ flevelT D1 γ))
    (hD'sm : Thm envM Γ (isLargeT (parSubT θ sh D1) (stγ st) =ₒ zero))
    (hdcD : Thm envM Γ (BDeriv natT Δ (subCodeT ρ zero (litT D_s)) (subCodeT ρ zero (litT D_s)) natCode))
    (hdcb : Thm envM Γ (BDeriv natT Δ (subCodeT ρ (lit 1) (litT b)) (subCodeT ρ (lit 1) (litT b)) natCode))
    (hdc_lam : Thm envM Γ (BDeriv natT Δ (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b)))
      (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b))) natCode))
    (hval_lam : Thm envM Γ (BInhabT Δ (EvalTT (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b)))
      (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b))))))
    (ihb : Thm envM Γ (∀ₒ Δ', ∀ₒ γ', ∀ₒ θ', ∀ₒ sh', ∀ₒ st', ∀ₒ ρ',
      EvEnvRel Δ' (S (pair D1.lift.lift.lift.lift.lift.lift g.lift.lift.lift.lift.lift.lift)) γ' θ' sh' st' ρ' →ₒ
      EvCasesOK Δ' (parSubT θ' sh' b.lift.lift.lift.lift.lift.lift) (parSubT θ' sh' B.lift.lift.lift.lift.lift.lift) st'
        (subCodeT ρ' zero (litT b.lift.lift.lift.lift.lift.lift)))) :
    Thm envM Γ (flevelT (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) (stγ st) =ₒ lit 1 →ₒ
      BInhabT Δ (EvT (krT (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) st)
        (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b))))) := by
  let D' := parSubT θ sh D1
  let B' := parSubT (extSubT θ) (S sh) B
  let cD := subCodeT ρ zero (litT D_s)
  let cb := subCodeT ρ (lit 1) (litT b)
  let c_lam := lamTT cD cb
  ointro_c hf1
  olift_c henv; olift_c hD1s; olift_c hD1ns; olift_c hD1_1or2; olift_c hbD1; olift_c hsD1; olift_c hbB
  olift_c hD'fl; olift_c hD'sm; olift_c hdcD; olift_c hdcb; olift_c hdc_lam; olift_c hval_lam; olift_c ihb
  let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hf1
  have hB1 : Thm envM Γ1 (flevelT B'.lift (S (pair (sub (flevelT D'.lift (stγ st.lift)) (lit 1)) (stγ st.lift))) =ₒ lit 1) := by
    have h := hf1; unfold piE tagT at h; orw_ [flevelT_forallE (by otype) (by otype) (by otype)] at h
    exact h.cast (by dsimp only [B', D']; simp only [VExpr.lift, obj_simp])
  have hB1_ext : Thm envM Γ1 (flevelT B'.lift (stγ (extSt D'.lift st.lift)) =ₒ lit 1) := by
    unfold extSt; orw_ [stγ_pack]; exact hB1
  dsimp only [Γ1, D', B'] at hB1 hB1_ext ⊢
  onorm_c at hB1; onorm_c at hB1_ext
  refine Thm.disjEH (by otype) (by otype) (by otype) hD1_1or2 ?_ ?_
  · -- `flevel D1 = 1`
    intro hD1
    olift_c henv; olift_c hD1s; olift_c hD1ns; olift_c hbD1; olift_c hsD1; olift_c hbB
    olift_c hD'fl; olift_c hB1; olift_c hB1_ext; olift_c hdcD; olift_c hdcb; olift_c hdc_lam; olift_c hval_lam; olift_c ihb
    onorm_c at hD1 ⊢
    let Γd1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hD1
    have hD'1 : Thm envM Γd1 (flevelT D'.lift.lift (stγ st.lift.lift) =ₒ lit 1) := by dsimp only [Γd1, D']; onorm_c; orw_ [hD'fl]; exact hD1
    have hdom_t : Thm envM Γd1 (domT D'.lift.lift st.lift.lift =ₒ trueST) := by unfold domT; orw_ [hD'1, lit_sub 1 1, ifzT_zero]
    dsimp only [Γd1, D'] at hD'1 hdom_t
    onorm_c at hD'1; onorm_c at hdom_t
    have hdkD : Thm envM Γd1 (BDeriv natT Δ.lift.lift (krT (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift)
        (krT (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift) predTyCode) := by
      have hbD1' := hbD1; unfold BaseTyOK at hbD1'
      exact (Thm.conjE1 (by otype) (by otype) hbD1').mp hD'1
    have hdkB : Thm envM Γd1 (BDeriv natT (S (pair trueST Δ.lift.lift))
        (krT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift) (extSt (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift))
        (krT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift) (extSt (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift)) predTyCode) := by
      have hbB' := hbB; unfold BaseTyOK at hbB'
      have h := (Thm.conjE1 (by otype) (by otype) hbB').mp hB1_ext; orw_ [hdom_t] at h; exact h
    have hkr_pi : Thm envM Γd1 (krT (piE (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift)) st.lift.lift =ₒ
        krPiPropSmallT (krT (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift)
          (krT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift) (extSt (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift))) := by
      orw_ [krT_pi (by otype) (by otype) (by otype), hB1, eqzT_refl (litTy 1), hD'1, lit_sub 1 1]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_zero, ifzT_zero]
    dsimp only [Γd1] at hdkD hdkB hkr_pi ⊢
    orw_ [hkr_pi]
    refine BInhabT_Ev_krPiPropSmallT_intro (by otype) (by otype) (by otype) (by otype) hdkD hdkB hdc_lam hval_lam ?_
    have henv3 := EvEnvRel_ext_small_prop (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      henv hD1s hD1 hD1ns hbD1 hsD1
    have sb0 := allE6_of_env ihb henv3; onorm_c at sb0; have sb := sb0.mp henv3
    let Γd1' := (fun {Γ} (_ : Thm envM Γ _) => Γ) sb
    have hpsB3 : Thm envM Γd1' (parSubT (extSubT (liftListT (lit 2) zero θ.lift.lift)) (S (add (lit 2) sh.lift.lift)) B.lift.lift =ₒ
        liftT (lit 2) B'.lift.lift (lit 1)) := by
      dsimp only [B']; onorm_c; exact parSubT_ext_liftListT (litTy 2) (by otype) (by otype) (by otype)
    have hst3_rel : Thm envM Γd1' (LiftStRelAt (lit 2) (lit 1) (lit 1) (extSt D'.lift.lift st.lift.lift)
        (extSt (liftT (lit 2) D'.lift.lift zero) (extSt zero (extSt zero st.lift.lift)))) :=
      LiftStRelAt_ext (litTy 2) (by otype : Tm envM Γd1' D'.lift.lift)
        (by otype : Tm envM Γd1' st.lift.lift)
        (by otype : Tm envM Γd1' (extSt zero (extSt zero st.lift.lift)))
        (LiftStRel_ext2_zero (by otype : Tm envM Γd1' st.lift.lift))
    have hB3_1 : Thm envM Γd1' (flevelT (parSubT (extSubT (liftListT (lit 2) zero θ.lift.lift)) (S (add (lit 2) sh.lift.lift)) B.lift.lift)
        (stγ (extSt (liftT (lit 2) D'.lift.lift zero) (extSt zero (extSt zero st.lift.lift)))) =ₒ lit 1) := by
      orw_ [hpsB3, flevelT_LiftStRelAt (by otype : Tm envM Γd1' B'.lift.lift) (litTy 2) (litTy 1) (litTy 1) (by otype) (by otype) hst3_rel]
      dsimp only [D', B']; onorm_c; exact hB1_ext
    dsimp only [D', B'] at hB3_1; onorm_c at hB3_1
    unfold EvCasesOK EvCasesSmallOK at sb
    have hev_b3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) sb)).mp hB3_1
    have hkr_B3 : Thm envM Γd1' (krT (parSubT (extSubT (liftListT (lit 2) zero θ.lift.lift)) (S (add (lit 2) sh.lift.lift)) B.lift.lift)
        (extSt (liftT (lit 2) D'.lift.lift zero) (extSt zero (extSt zero st.lift.lift))) =ₒ
        liftT (lit 2) (krT B'.lift.lift (extSt D'.lift.lift st.lift.lift)) (lit 1)) := by
      orw_ [hpsB3]; exact krT_LiftStRelAt (by otype : Tm envM Γd1' B'.lift.lift) (litTy 2) (litTy 1) (litTy 1) (by otype) (by otype) hst3_rel
    dsimp only [D', B'] at hkr_B3; onorm_c at hkr_B3
    have hsub3 : Thm envM Γd1' (subCodeT (S (pair (bvarE (lit 2)) (liftListT (lit 3) zero ρ.lift.lift))) zero (litT b.lift.lift) =ₒ
        instTT (liftT (lit 3) cb.lift.lift zero) (bvarE (lit 2)) (litT zero)) := by
      dsimp only [cb]; onorm_c
      exact subCodeT_cons_liftList (litTy 3) (bvarETy (litTy 2)) (by otype : Tm envM Γd1' ρ.lift.lift) (by otype : Tm envM Γd1' b.lift.lift)
    dsimp only [cb] at hsub3; onorm_c at hsub3
    orw_ [hkr_B3, hsub3] at hev_b3
    have hEv_d1 : Tm envM Γd1' (EvT (liftT (lit 1) (krT (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift) zero) (bvarE zero)) := by otype
    have hΔ3_d1 : Tm envM Γd1' (S (pair trueST (S (pair (EvT (liftT (lit 1) (krT (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift) zero) (bvarE zero)) (S (pair natCode Δ.lift.lift)))))) := by otype
    have hctx3 := CtxExtRel_cons3 (by otype : Tm envM Γd1' Δ.lift.lift) natCodeTy hEv_d1 trueSTTy
    have hdcD3 := bcongr_ty lift3_natCode
      (CtxExtRel_apply (litTy 3) (by otype : Tm envM Γd1' Δ.lift.lift) hΔ3_d1 (by otype) (by otype) natCodeTy hctx3 hdcD)
    have hdcb3 := bcongr_ty lift3_natCode
      (CtxExtRel_apply (litTy 3) (by otype : Tm envM Γd1' Δ.lift.lift) hΔ3_d1 (by otype) (by otype) natCodeTy hctx3 hdcb)
    have hdb2_3 : Thm envM Γd1' (BDeriv natT (S (pair trueST (S (pair (EvT (liftT (lit 1) (krT (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift) zero) (bvarE zero)) (S (pair natCode Δ.lift.lift)))))) (bvarE (lit 2)) (bvarE (lit 2)) natCode) := by
      have h0 := bvar_nat0 Δ.lift.lift (by otype : Tm envM Γd1' Δ.lift.lift)
      have h1 := bweak1_cons _ (by otype : Tm envM Γd1' (S (pair natCode Δ.lift.lift))) hEv_d1 (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) natCodeTy h0
      have h2 := bweak1_cons trueST (by otype : Tm envM Γd1' (S (pair (EvT (liftT (lit 1) (krT (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift) zero) (bvarE zero)) (S (pair natCode Δ.lift.lift))))) trueSTTy (by otype) (by otype) (by otype) h1
      have hb : Thm envM Γd1' (liftT (lit 1) (liftT (lit 1) (bvarE zero) zero) zero =ₒ bvarE (lit 2)) := by
        orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1),
          liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1]
      have hn : Thm envM Γd1' (liftT (lit 1) (liftT (lit 1) natCode zero) zero =ₒ natCode) := by
        unfold natCode; orw_ [liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy),
          liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)]
      exact bcongr_ty hn (bcongr_lr hb hb h2)
    have hdkB3 := by
      have h := bweak2_at1 (by otype : Tm envM Γd1' Δ.lift.lift) trueSTTy natCodeTy hEv_d1 (by otype) (by otype) predTyCodeTy hdkB
      orw_ [liftT_trueST (litTy 2) Obj.zeroTy, lift2_predTyCode] at h; exact h
    have hbeta3 := BInhabT_Ev_beta_bw (hdP := hdkB3) (hdD := hdcD3) (hdb := hdcb3) (hda := hdb2_3) (hev := hev_b3)
      hΔ3_d1 (by otype) (by otype) (by otype) (bvarETy (litTy 2))
    have hinst2 := BInhabT_inst0 (by otype : Tm envM Γd1' (S (pair (EvT (liftT (lit 1) (krT (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift) zero) (bvarE zero)) (S (pair natCode Δ.lift.lift)))))
      trueSTTy (by otype) trueITTy hbeta3 (BDeriv_trueI_ty (by otype : Tm envM Γd1' (S (pair (EvT (liftT (lit 1) (krT (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift) zero) (bvarE zero)) (S (pair natCode Δ.lift.lift))))))
    have heq_f : Thm envM Γd1' (instT (EvT (liftT (lit 2) (krT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift) (extSt (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift)) (lit 1))
          (appTT (lamTT (liftT (lit 3) (subCodeT ρ.lift.lift zero (litT D_s.lift.lift)) zero) (liftT (lit 3) (subCodeT ρ.lift.lift (lit 1) (litT b.lift.lift)) zero)) (bvarE (lit 2)))) trueIT zero =ₒ
        EvT (liftT (lit 2) (instT (krT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift) (extSt (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift)) trueIT zero) zero)
          (appTT (liftT (lit 2) (lamTT (subCodeT ρ.lift.lift zero (litT D_s.lift.lift)) (subCodeT ρ.lift.lift (lit 1) (litT b.lift.lift))) zero) (bvarE (lit 1)))) := by
      have hliB : Thm envM Γd1' (instT (liftT (lit 2) (krT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift) (extSt (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift)) (lit 1)) trueIT zero =ₒ
          liftT (lit 2) (instT (krT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift) (extSt (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift)) trueIT zero) zero) := by
        orw_ [liftT_instT_zero (litTy 2) (by otype) trueITTy, liftT_trueIT (litTy 2) Obj.zeroTy]
      have hlam3 : Thm envM Γd1' (instT (lamTT (liftT (lit 3) (subCodeT ρ.lift.lift zero (litT D_s.lift.lift)) zero) (liftT (lit 3) (subCodeT ρ.lift.lift (lit 1) (litT b.lift.lift)) zero)) trueIT zero =ₒ
          liftT (lit 2) (lamTT (subCodeT ρ.lift.lift zero (litT D_s.lift.lift)) (subCodeT ρ.lift.lift (lit 1) (litT b.lift.lift))) zero) := by
        orw_ [instT_lamTT (by otype) (by otype) trueITTy Obj.zeroTy,
          liftT_lamTT (litTy 2) (by otype) (by otype) Obj.zeroTy,
          instT_liftT3_zero (by otype) trueITTy, instT_liftT3_zero (by otype) trueITTy]
      have hP_1703 : Tm envM Γd1' (liftT (lit 2) (krT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift) (extSt (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift)) (lit 1)) := by otype
      have hlam_1703 : Tm envM Γd1' (lamTT (liftT (lit 3) (subCodeT ρ.lift.lift zero (litT D_s.lift.lift)) zero) (liftT (lit 3) (subCodeT ρ.lift.lift (lit 1) (litT b.lift.lift)) zero)) := by otype
      have happ_1703 : Tm envM Γd1' (appTT (lamTT (liftT (lit 3) (subCodeT ρ.lift.lift zero (litT D_s.lift.lift)) zero) (liftT (lit 3) (subCodeT ρ.lift.lift (lit 1) (litT b.lift.lift)) zero)) (bvarE (lit 2))) := by otype
      orw_ [instT_EvT hP_1703 happ_1703 trueITTy Obj.zeroTy,
        instT_appTT hlam_1703 (bvarETy (litTy 2)) trueITTy Obj.zeroTy,
        hliB, hlam3, instT_bvarE_gt (litTy 2) trueITTy Obj.zeroTy (lit_lt (by decide : 0 < 2)), lit_sub 2 1]
    exact BInhabT_congr (by otype) (by otype) (by otype) (by otype) (Thm.refl (by otype)) heq_f hinst2
  · -- `flevel D1 = 2`
    intro hD2
    olift_c henv; olift_c hD1s; olift_c hD1ns; olift_c hbD1; olift_c hsD1; olift_c hbB
    olift_c hD'fl; olift_c hD'sm; olift_c hB1; olift_c hB1_ext; olift_c hdcD; olift_c hdcb; olift_c hdc_lam; olift_c hval_lam; olift_c ihb
    onorm_c at hD2 ⊢
    let Γd2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hD2
    have hD'2 : Thm envM Γd2 (flevelT D'.lift.lift (stγ st.lift.lift) =ₒ lit 2) := by dsimp only [Γd2, D']; onorm_c; orw_ [hD'fl]; exact hD2
    have hdom_k : Thm envM Γd2 (domT D'.lift.lift st.lift.lift =ₒ krT D'.lift.lift st.lift.lift) := by
      unfold domT; orw_ [hD'2, lit_sub 2 1]; rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
    dsimp only [Γd2, D'] at hD'2 hdom_k
    onorm_c at hD'2; onorm_c at hdom_k
    have hdkB : Thm envM Γd2 (BDeriv natT (S (pair (krT (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift) Δ.lift.lift))
        (krT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift) (extSt (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift))
        (krT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift) (extSt (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift)) predTyCode) := by
      have hbB' := hbB; unfold BaseTyOK at hbB'
      have h := (Thm.conjE1 (by otype) (by otype) hbB').mp hB1_ext; orw_ [hdom_k] at h; exact h
    have hkr_pi : Thm envM Γd2 (krT (piE (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift)) st.lift.lift =ₒ
        krPiPropLargeT (krT (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift)
          (rzT (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift)
          (krT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift) (extSt (parSubT θ.lift.lift sh.lift.lift D1.lift.lift) st.lift.lift))) := by
      orw_ [krT_pi (by otype) (by otype) (by otype), hB1, eqzT_refl (litTy 1), hD'2, lit_sub 2 1]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_zero, ifzT_succ]
    dsimp only [Γd2] at hdkB hkr_pi ⊢
    orw_ [hkr_pi]
    have hexD := by
      have hbD1' := hbD1; unfold BaseTyOK at hbD1'
      exact ((Thm.conjE2 (by otype) (by otype) hbD1').mp hD'2).mp hD'sm
    refine Thm.exEHT (by otype) (by otype) hexD (fun _ hwD => ?_)
    onorm_c at hwD ⊢
    olift_c henv; olift_c henv; olift_c hD1s; olift_c hD1s; olift_c hD1ns; olift_c hD1ns; olift_c hD2; olift_c hD2
    olift_c hbD1; olift_c hbD1; olift_c hsD1; olift_c hsD1; olift_c hdkB; olift_c hdkB
    olift_c hB1_ext; olift_c hB1_ext; olift_c hdcD; olift_c hdcD; olift_c hdcb; olift_c hdcb
    olift_c hdc_lam; olift_c hdc_lam; olift_c hval_lam; olift_c hval_lam; olift_c ihb; olift_c ihb
    have hluD := Thm.conjE1 (by otype) (by otype) hwD
    have hdkD := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwD)
    have hdrD := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwD)
    refine BInhabT_Ev_krPiPropLargeT_intro (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      hluD hdkD hdrD hdkB hdc_lam hval_lam ?_
    have henv3 := EvEnvRel_ext_small_type (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      henv hD1s hD2 hD1ns hbD1 hsD1
    have sb0 := allE6_of_env ihb henv3; onorm_c at sb0; have sb := sb0.mp henv3
    let Γd2' := (fun {Γ} (_ : Thm envM Γ _) => Γ) sb
    have hpsB3 : Thm envM Γd2' (parSubT (liftListT (lit 2) zero (extSubT θ.lift.lift.lift.lift)) (add (lit 2) (S sh.lift.lift.lift.lift)) B.lift.lift.lift.lift =ₒ
        liftT (lit 2) B'.lift.lift.lift.lift zero) := by
      dsimp only [B']; onorm_c; exact parSubT_liftListT (litTy 2) (by otype) (by otype) (by otype)
    have hlst13 : Thm envM Γd2' (LiftStRel (lit 2) (extSt D'.lift.lift.lift.lift st.lift.lift.lift.lift)
        (extSt zero (extSt zero (extSt D'.lift.lift.lift.lift st.lift.lift.lift.lift)))) :=
      LiftStRel_ext2_zero (by otype : Tm envM Γd2' (extSt D'.lift.lift.lift.lift st.lift.lift.lift.lift))
    have hB3_1 : Thm envM Γd2' (flevelT (parSubT (liftListT (lit 2) zero (extSubT θ.lift.lift.lift.lift)) (add (lit 2) (S sh.lift.lift.lift.lift)) B.lift.lift.lift.lift)
        (stγ (extSt zero (extSt zero (extSt D'.lift.lift.lift.lift st.lift.lift.lift.lift)))) =ₒ lit 1) := by
      orw_ [hpsB3, LiftStRel_flevel (litTy 2) (by otype) (by otype) (by otype : Tm envM Γd2' B'.lift.lift.lift.lift) hlst13]
      dsimp only [D', B']; onorm_c; exact hB1_ext
    dsimp only [D', B'] at hB3_1; onorm_c at hB3_1
    unfold EvCasesOK EvCasesSmallOK at sb
    have hev_b3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) sb)).mp hB3_1
    have hkr_B3 : Thm envM Γd2' (krT (parSubT (liftListT (lit 2) zero (extSubT θ.lift.lift.lift.lift)) (add (lit 2) (S sh.lift.lift.lift.lift)) B.lift.lift.lift.lift)
        (extSt zero (extSt zero (extSt D'.lift.lift.lift.lift st.lift.lift.lift.lift))) =ₒ
        liftT (lit 2) (krT B'.lift.lift.lift.lift (extSt D'.lift.lift.lift.lift st.lift.lift.lift.lift)) zero) := by
      orw_ [hpsB3]; exact LiftStRel_kr (litTy 2) (by otype) (by otype) (by otype : Tm envM Γd2' B'.lift.lift.lift.lift) hlst13
    dsimp only [D', B'] at hkr_B3; onorm_c at hkr_B3
    have hsub3 : Thm envM Γd2' (subCodeT (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ.lift.lift.lift.lift))) zero (litT b.lift.lift.lift.lift) =ₒ
        instTT (liftT (lit 3) cb.lift.lift.lift.lift zero) (bvarE (lit 1)) (litT zero)) := by
      dsimp only [cb]; onorm_c
      exact subCodeT_cons_liftList (litTy 3) (bvarETy (litTy 1)) (by otype : Tm envM Γd2' ρ.lift.lift.lift.lift) (by otype : Tm envM Γd2' b.lift.lift.lift.lift)
    dsimp only [cb] at hsub3; onorm_c at hsub3
    orw_ [hkr_B3, hsub3] at hev_b3
    let kD_d2 := krT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D1.lift.lift.lift.lift) st.lift.lift.lift.lift
    let rD_d2 := rzT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D1.lift.lift.lift.lift) st.lift.lift.lift.lift
    let Δ1_d2 := S (pair kD_d2 Δ.lift.lift.lift.lift)
    let Ev_d2 := EvT (appE (liftT (lit 2) rD_d2 zero) (bvarE (lit 1))) (bvarE zero)
    let Δ3_d2 := S (pair Ev_d2 (S (pair natCode Δ1_d2)))
    have hctx13 := CtxExtRel_cons2 (by otype : Tm envM Γd2' Δ1_d2) natCodeTy (by otype : Tm envM Γd2' Ev_d2)
    have hctx03 := CtxExtRel_cons3 (by otype : Tm envM Γd2' Δ.lift.lift.lift.lift) (by otype : Tm envM Γd2' kD_d2) natCodeTy (by otype : Tm envM Γd2' Ev_d2)
    have hdkB3 := bcongr_ty lift2_predTyCode
      (CtxExtRel_apply (litTy 2) (by otype : Tm envM Γd2' Δ1_d2) (by otype : Tm envM Γd2' Δ3_d2) (by otype) (by otype) predTyCodeTy hctx13 hdkB)
    have hdcD3 := bcongr_ty lift3_natCode
      (CtxExtRel_apply (litTy 3) (by otype : Tm envM Γd2' Δ.lift.lift.lift.lift) (by otype : Tm envM Γd2' Δ3_d2) (by otype) (by otype) natCodeTy hctx03 hdcD)
    have hdcb3 := bcongr_ty lift3_natCode
      (CtxExtRel_apply (litTy 3) (by otype : Tm envM Γd2' Δ.lift.lift.lift.lift) (by otype : Tm envM Γd2' Δ3_d2) (by otype) (by otype) natCodeTy hctx03 hdcb)
    have hdb1_3 := bvar_nat1 Δ1_d2 Ev_d2 (by otype : Tm envM Γd2' Δ1_d2) (by otype : Tm envM Γd2' Ev_d2)
    dsimp only [Δ3_d2, Δ1_d2, Ev_d2, kD_d2, rD_d2] at hdkB3 hdcD3 hdcb3 hdb1_3
    have hbeta3 := BInhabT_Ev_beta_bw (hdP := hdkB3) (hdD := hdcD3) (hdb := hdcb3) (hda := hdb1_3) (hev := hev_b3)
      (by otype) (by otype) (by otype) (by otype) (bvarETy (litTy 1))
    have hcD_d2 : Tm envM Γd2' (subCodeT ρ.lift.lift.lift.lift zero (litT D_s.lift.lift.lift.lift)) := by otype
    have hcb_d2 : Tm envM Γd2' (subCodeT ρ.lift.lift.lift.lift (lit 1) (litT b.lift.lift.lift.lift)) := by otype
    have hlam3 : Thm envM Γd2' (lamTT (liftT (lit 3) (subCodeT ρ.lift.lift.lift.lift zero (litT D_s.lift.lift.lift.lift)) zero)
        (liftT (lit 3) (subCodeT ρ.lift.lift.lift.lift (lit 1) (litT b.lift.lift.lift.lift)) zero) =ₒ
        liftT (lit 3) (lamTT (subCodeT ρ.lift.lift.lift.lift zero (litT D_s.lift.lift.lift.lift))
          (subCodeT ρ.lift.lift.lift.lift (lit 1) (litT b.lift.lift.lift.lift))) zero) :=
      osymmM (liftT_lamTT (litTy 3) hcD_d2 hcb_d2 Obj.zeroTy)
    onorm_c at hlam3
    orw_ [hlam3] at hbeta3; exact hbeta3

private theorem ev_lamDF_side_case2_d1 {Γ : List VExpr} {Δ g γ θ sh st ρ D1 D_s b B : VExpr}
    (hΔ : Tm envM Γ Δ) (hg : Tm envM Γ g) (hγ : Tm envM Γ γ) (hθ : Tm envM Γ θ)
    (hsh : Tm envM Γ sh) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ)
    (hD1 : Tm envM Γ D1) (hDsT : Tm envM Γ D_s) (hb : Tm envM Γ b) (hB : Tm envM Γ B)
    (henv : Thm envM Γ (EvEnvRel Δ g γ θ sh st ρ))
    (hD1s : Thm envM Γ (sortsOKT D1 =ₒ zero))
    (hD1ns : Thm envM Γ (NoLargeSortT D1 =ₒ zero))
    (hD1_1 : Thm envM Γ (flevelT D1 γ =ₒ lit 1))
    (hbD1 : Thm envM Γ (BaseTyOK Δ (parSubT θ sh D1) st))
    (hsD1 : Thm envM Γ (SmallTyOK (parSubT θ sh D1) Δ st))
    (hbB : Thm envM Γ (BaseTyOK (S (pair (domT (parSubT θ sh D1) st) Δ)) (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D1) st)))
    (hD'fl : Thm envM Γ (flevelT (parSubT θ sh D1) (stγ st) =ₒ flevelT D1 γ))
    (hB2 : Thm envM Γ (flevelT (parSubT (extSubT θ) (S sh) B) (S (pair (sub (flevelT (parSubT θ sh D1) (stγ st)) (lit 1)) (stγ st))) =ₒ lit 2))
    (hB2_ext : Thm envM Γ (flevelT (parSubT (extSubT θ) (S sh) B) (stγ (extSt (parSubT θ sh D1) st)) =ₒ lit 2))
    (hBsm_ext : Thm envM Γ (isLargeT (parSubT (extSubT θ) (S sh) B) (stγ (extSt (parSubT θ sh D1) st)) =ₒ zero))
    (hfb1 : Thm envM Γ (flevelT (parSubT (extSubT θ) (S sh) b) (S (pair (sub (flevelT (parSubT θ sh D1) (stγ st)) (lit 1)) (stγ st))) =ₒ lit 1))
    (hdk_b_ext : Thm envM Γ (BDeriv natT (S (pair (domT (parSubT θ sh D1) st) Δ))
      (krT (parSubT (extSubT θ) (S sh) b) (extSt (parSubT θ sh D1) st))
      (krT (parSubT (extSubT θ) (S sh) b) (extSt (parSubT θ sh D1) st))
      (krT (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D1) st))))
    (hdk_lam : Thm envM Γ (BDeriv natT Δ
      (krT (lamE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) b)) st)
      (krT (lamE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) b)) st)
      (krT (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) st)))
    (hdcD : Thm envM Γ (BDeriv natT Δ (subCodeT ρ zero (litT D_s)) (subCodeT ρ zero (litT D_s)) natCode))
    (hdcb : Thm envM Γ (BDeriv natT Δ (subCodeT ρ (lit 1) (litT b)) (subCodeT ρ (lit 1) (litT b)) natCode))
    (hdc_lam : Thm envM Γ (BDeriv natT Δ
      (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b)))
      (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b))) natCode))
    (hval_lam : Thm envM Γ (BInhabT Δ (EvalTT
      (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b)))
      (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b))))))
    (ihb : Thm envM Γ (∀ₒ Δ', ∀ₒ γ', ∀ₒ θ', ∀ₒ sh', ∀ₒ st', ∀ₒ ρ',
      EvEnvRel Δ' (S (pair D1.lift.lift.lift.lift.lift.lift g.lift.lift.lift.lift.lift.lift)) γ' θ' sh' st' ρ' →ₒ
      EvCasesOK Δ' (parSubT θ' sh' b.lift.lift.lift.lift.lift.lift) (parSubT θ' sh' B.lift.lift.lift.lift.lift.lift) st'
        (subCodeT ρ' zero (litT b.lift.lift.lift.lift.lift.lift)))) :
    Thm envM Γ (BInhabT Δ (EvT
      (appE (rzT (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) st)
        (krT (lamE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) b)) st))
      (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b))))) := by
  let D' := parSubT θ sh D1
  let b' := parSubT (extSubT θ) (S sh) b
  let B' := parSubT (extSubT θ) (S sh) B
  have hD' : Tm envM Γ D' := parSubTTy hθ hsh hD1
  have hb' : Tm envM Γ b' := parSubTTy (extSubTTy hθ) (STy hsh) hb
  have hB' : Tm envM Γ B' := parSubTTy (extSubTTy hθ) (STy hsh) hB
  have hD'1 : Thm envM Γ (flevelT D' (stγ st) =ₒ lit 1) := by orw_ [hD'fl]; exact hD1_1
  have hdom_t : Thm envM Γ (domT D' st =ₒ trueST) := by unfold domT; orw_ [hD'1, lit_sub 1 1, ifzT_zero]
  have hkr_pi : Thm envM Γ (krT (piE D' B') st =ₒ piE trueST (krT B' (extSt D' st))) := by
    orw_ [krT_pi hD' hB' hst, hB2, hD'1, lit_sub 1 1,
      ifzT_eqzT_ne (litTy 2) (litTy 1) (by otype) (by otype) (lit_ne (by decide : 2 ≠ 1))]
    rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ, ifzT_zero]
  have hrz_pi : Thm envM Γ (rzT (piE D' B') st =ₒ rzPiSmallT (krT D' st) (krT B' (extSt D' st)) (rzT B' (extSt D' st))) := by
    orw_ [rzT_pi hD' hB' hst, hB2, lit_sub 2 1, hD'1, lit_sub 1 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_zero]
  have hkr_lam_eq : Thm envM Γ (krT (lamE D' b') st =ₒ lamE trueST (krT b' (extSt D' st))) := by
    orw_ [krT_lam hD' hb' hst, hfb1, hD'1, lit_sub 1 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_zero]
  dsimp only [D', B', b'] at hdom_t hkr_pi hrz_pi hkr_lam_eq
  have hdkD : Thm envM Γ (BDeriv natT Δ (krT (parSubT θ sh D1) st) (krT (parSubT θ sh D1) st) predTyCode) := by
    have hbD1' := hbD1; unfold BaseTyOK at hbD1'
    exact (Thm.conjE1 (by otype) (by otype) hbD1').mp hD'1
  orw_ [hkr_pi] at hdk_lam; orw_ [hdom_t] at hbB; orw_ [hdom_t] at hdk_b_ext; orw_ [hrz_pi]
  unfold BaseTyOK at hbB
  have hexB := ((Thm.conjE2 (by otype) (by otype) hbB).mp hB2_ext).mp hBsm_ext
  refine Thm.exEHT (by otype) (by otype) hexB (fun _ hwB => ?_)
  onorm_c at hwB ⊢
  olift_c henv; olift_c henv; olift_c hD1s; olift_c hD1s; olift_c hD1ns; olift_c hD1ns; olift_c hD1_1; olift_c hD1_1
  olift_c hbD1; olift_c hbD1; olift_c hsD1; olift_c hsD1; olift_c hdkD; olift_c hdkD
  olift_c hD'1; olift_c hD'1; olift_c hB2_ext; olift_c hB2_ext; olift_c hBsm_ext; olift_c hBsm_ext
  olift_c hdk_b_ext; olift_c hdk_b_ext; olift_c hkr_lam_eq; olift_c hkr_lam_eq
  olift_c hdk_lam; olift_c hdk_lam; olift_c hdcD; olift_c hdcD; olift_c hdcb; olift_c hdcb
  olift_c hdc_lam; olift_c hdc_lam; olift_c hval_lam; olift_c hval_lam; olift_c ihb; olift_c ihb
  have hluB := Thm.conjE1 (by otype) (by otype) hwB
  have hdkB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwB)
  have hdrB := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwB)
  refine BInhabT_Ev_rzPiSmallT_intro (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hluB hdkD hdkB hdrB hdk_lam hdc_lam hval_lam ?_
  have henv3 := EvEnvRel_ext_small_prop (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    henv hD1s hD1_1 hD1ns hbD1 hsD1
  have sb0 := allE6_of_env ihb henv3; onorm_c at sb0; have sb := sb0.mp henv3
  let Γ2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) sb
  have hΔ2 : Tm envM Γ2 Δ.lift.lift := by otype
  have hθ2 : Tm envM Γ2 θ.lift.lift := by otype
  have hsh2 : Tm envM Γ2 sh.lift.lift := by otype
  have hst2 : Tm envM Γ2 st.lift.lift := by otype
  have hρ2 : Tm envM Γ2 ρ.lift.lift := by otype
  have hD12 : Tm envM Γ2 D1.lift.lift := by otype
  have hDs2 : Tm envM Γ2 D_s.lift.lift := by otype
  have hb2 : Tm envM Γ2 b.lift.lift := by otype
  have hB2' : Tm envM Γ2 B.lift.lift := by otype
  let D2 := parSubT θ.lift.lift sh.lift.lift D1.lift.lift
  let b2 := parSubT (extSubT θ.lift.lift) (S sh.lift.lift) b.lift.lift
  let B2 := parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift
  let cD2 := subCodeT ρ.lift.lift zero (litT D_s.lift.lift)
  let cb2 := subCodeT ρ.lift.lift (lit 1) (litT b.lift.lift)
  let st1 := extSt D2 st.lift.lift
  let kD2 := krT D2 st.lift.lift
  let Ev2 := EvT (liftT (lit 1) kD2 zero) (bvarE zero)
  let Δ2 := S (pair Ev2 (S (pair natCode Δ.lift.lift)))
  have hD2' : Tm envM Γ2 D2 := parSubTTy hθ2 hsh2 hD12
  have hb2' : Tm envM Γ2 b2 := parSubTTy (extSubTTy hθ2) (STy hsh2) hb2
  have hB2_t : Tm envM Γ2 B2 := parSubTTy (extSubTTy hθ2) (STy hsh2) hB2'
  have hcD2 : Tm envM Γ2 cD2 := subCodeTTy hρ2 Obj.zeroTy (litTTy hDs2)
  have hcb2 : Tm envM Γ2 cb2 := subCodeTTy hρ2 (litTy 1) (litTTy hb2)
  have hst1 : Tm envM Γ2 st1 := extStTy hD2' hst2
  have hkD2 : Tm envM Γ2 kD2 := krTTy hD2' hst2
  have hEv2 : Tm envM Γ2 Ev2 := EvTTy (liftTTy (litTy 1) hkD2 Obj.zeroTy) (bvarETy Obj.zeroTy)
  have hΔ2_t : Tm envM Γ2 Δ2 := STy (pairTy hEv2 (STy (pairTy natCodeTy hΔ2)))
  have hpsB3 : Thm envM Γ2 (parSubT (extSubT (liftListT (lit 2) zero θ.lift.lift)) (S (add (lit 2) sh.lift.lift)) B.lift.lift =ₒ liftT (lit 2) B2 (lit 1)) := by
    dsimp only [B2]; exact parSubT_ext_liftListT (litTy 2) hθ2 hsh2 hB2'
  have hpsb3 : Thm envM Γ2 (parSubT (extSubT (liftListT (lit 2) zero θ.lift.lift)) (S (add (lit 2) sh.lift.lift)) b.lift.lift =ₒ liftT (lit 2) b2 (lit 1)) := by
    dsimp only [b2]; exact parSubT_ext_liftListT (litTy 2) hθ2 hsh2 hb2
  have hst3_rel : Thm envM Γ2 (LiftStRelAt (lit 2) (lit 1) (lit 1) st1 (extSt (liftT (lit 2) D2 zero) (extSt zero (extSt zero st.lift.lift)))) :=
    LiftStRelAt_ext (litTy 2) hD2' hst2 (extStTy Obj.zeroTy (extStTy Obj.zeroTy hst2)) (LiftStRel_ext2_zero hst2)
  have hB3_2 : Thm envM Γ2 (flevelT (parSubT (extSubT (liftListT (lit 2) zero θ.lift.lift)) (S (add (lit 2) sh.lift.lift)) B.lift.lift)
      (stγ (extSt (liftT (lit 2) D2 zero) (extSt zero (extSt zero st.lift.lift)))) =ₒ lit 2) := by
    orw_ [hpsB3, flevelT_LiftStRelAt hB2_t (litTy 2) (litTy 1) (litTy 1) hst1 (extStTy (liftTTy (litTy 2) hD2' Obj.zeroTy) (extStTy Obj.zeroTy (extStTy Obj.zeroTy hst2))) hst3_rel]
    dsimp only [Γ2, D2, B2, st1]; onorm_c; exact hB2_ext
  have hB3_sm : Thm envM Γ2 (isLargeT (parSubT (extSubT (liftListT (lit 2) zero θ.lift.lift)) (S (add (lit 2) sh.lift.lift)) B.lift.lift)
      (stγ (extSt (liftT (lit 2) D2 zero) (extSt zero (extSt zero st.lift.lift)))) =ₒ zero) := by
    orw_ [hpsB3, isLargeT_LiftStRelAt hB2_t (litTy 2) (litTy 1) (litTy 1) hst1 (extStTy (liftTTy (litTy 2) hD2' Obj.zeroTy) (extStTy Obj.zeroTy (extStTy Obj.zeroTy hst2))) hst3_rel]
    dsimp only [Γ2, D2, B2, st1]; onorm_c; exact hBsm_ext
  dsimp only [Γ2, D2, B2, st1] at hB3_2 hB3_sm; onorm_c at hB3_2 hB3_sm
  unfold EvCasesOK EvCasesSmallOK at sb
  have hev_b3 := ((Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) sb)).mp hB3_2).mp hB3_sm
  have hrz_B3 : Thm envM Γ2 (rzT (parSubT (extSubT (liftListT (lit 2) zero θ.lift.lift)) (S (add (lit 2) sh.lift.lift)) B.lift.lift)
      (extSt (liftT (lit 2) D2 zero) (extSt zero (extSt zero st.lift.lift))) =ₒ liftT (lit 2) (rzT B2 st1) (lit 1)) := by
    orw_ [hpsB3]; exact rzT_LiftStRelAt hB2_t (litTy 2) (litTy 1) (litTy 1) hst1 (extStTy (liftTTy (litTy 2) hD2' Obj.zeroTy) (extStTy Obj.zeroTy (extStTy Obj.zeroTy hst2))) hst3_rel
  have hkr_b3 : Thm envM Γ2 (krT (parSubT (extSubT (liftListT (lit 2) zero θ.lift.lift)) (S (add (lit 2) sh.lift.lift)) b.lift.lift)
      (extSt (liftT (lit 2) D2 zero) (extSt zero (extSt zero st.lift.lift))) =ₒ liftT (lit 2) (krT b2 st1) (lit 1)) := by
    orw_ [hpsb3]; exact krT_LiftStRelAt hb2' (litTy 2) (litTy 1) (litTy 1) hst1 (extStTy (liftTTy (litTy 2) hD2' Obj.zeroTy) (extStTy Obj.zeroTy (extStTy Obj.zeroTy hst2))) hst3_rel
  dsimp only [Γ2, D2, B2, b2, st1] at hrz_B3 hkr_b3; onorm_c at hrz_B3 hkr_b3
  have hsub3 : Thm envM Γ2 (subCodeT (S (pair (bvarE (lit 2)) (liftListT (lit 3) zero ρ.lift.lift))) zero (litT b.lift.lift) =ₒ
      instTT (liftT (lit 3) cb2 zero) (bvarE (lit 2)) (litT zero)) := by
    dsimp only [cb2]; exact subCodeT_cons_liftList (litTy 3) (bvarETy (litTy 2)) hρ2 hb2
  dsimp only [Γ2, cb2] at hsub3; onorm_c at hsub3
  orw_ [hrz_B3, hkr_b3, hsub3] at hev_b3
  have hev_b3' : Thm envM Γ2 (BInhabT (S (pair trueST Δ2))
      (EvT (appE (liftT (lit 2) (rzT B2 st1) (lit 1)) (liftT (lit 2) (krT b2 st1) (lit 1)))
        (instTT (liftT (lit 3) cb2 zero) (bvarE (lit 2)) (litT zero)))) := by
    dsimp only [Γ2, D2, b2, B2, cb2, st1, kD2, Ev2, Δ2]; onorm_c; exact hev_b3
  have hinst2 := BInhabT_inst0 hΔ2_t trueSTTy
    (EvTTy (appETy (liftTTy (litTy 2) (rzTTy hB2_t hst1) (litTy 1)) (liftTTy (litTy 2) (krTTy hb2' hst1) (litTy 1)))
      (instTTTy (liftTTy (litTy 3) hcb2 Obj.zeroTy) (bvarETy (litTy 2)) (litTTy Obj.zeroTy)))
    trueITTy hev_b3' (BDeriv_trueI_ty hΔ2_t)
  have hctx2 : Thm envM Γ2 (CtxExtRel (lit 2) Δ.lift.lift Δ2) := CtxExtRel_cons2 hΔ2 natCodeTy hEv2
  have hinst2_eq : Thm envM Γ2 (instT (EvT (appE (liftT (lit 2) (rzT B2 st1) (lit 1)) (liftT (lit 2) (krT b2 st1) (lit 1)))
          (instTT (liftT (lit 3) cb2 zero) (bvarE (lit 2)) (litT zero))) trueIT zero =ₒ
      EvT (liftT (lit 2) (appE (instT (rzT B2 st1) trueIT zero) (instT (krT b2 st1) trueIT zero)) zero)
        (instTT (liftT (lit 2) cb2 zero) (bvarE (lit 1)) (litT zero))) := by
    have hl1 : Thm envM Γ2 (instT (liftT (lit 2) (rzT B2 st1) (lit 1)) trueIT zero =ₒ liftT (lit 2) (instT (rzT B2 st1) trueIT zero) zero) := by
      orw_ [liftT_instT_zero (litTy 2) (rzTTy hB2_t hst1) trueITTy, liftT_trueIT (litTy 2) Obj.zeroTy]
    have hl2 : Thm envM Γ2 (instT (liftT (lit 2) (krT b2 st1) (lit 1)) trueIT zero =ₒ liftT (lit 2) (instT (krT b2 st1) trueIT zero) zero) := by
      orw_ [liftT_instT_zero (litTy 2) (krTTy hb2' hst1) trueITTy, liftT_trueIT (litTy 2) Obj.zeroTy]
    unfold appE
    orw_ [instT_EvT (by otype)
        (instTTTy (liftTTy (litTy 3) hcb2 Obj.zeroTy) (bvarETy (litTy 2)) (litTTy Obj.zeroTy)) trueITTy Obj.zeroTy,
      instT_app (liftTTy (litTy 2) (rzTTy hB2_t hst1) (litTy 1)) (liftTTy (litTy 2) (krTTy hb2' hst1) (litTy 1)) trueITTy Obj.zeroTy,
      hl1, hl2, ← liftT_app (litTy 2) (instTTy (rzTTy hB2_t hst1) trueITTy Obj.zeroTy) (instTTy (krTTy hb2' hst1) trueITTy Obj.zeroTy) Obj.zeroTy,
      instT_instTT (liftTTy (litTy 3) hcb2 Obj.zeroTy) (bvarETy (litTy 2)) (litTTy Obj.zeroTy) trueITTy Obj.zeroTy,
      instT_liftT3_zero hcb2 trueITTy,
      instT_bvarE_gt (litTy 2) trueITTy Obj.zeroTy (lit_lt (by decide : 0 < 2)), lit_sub 2 1,
      Realize.instT_litT Obj.zeroTy trueITTy Obj.zeroTy]
  have hev2_inst := BInhabT_congr hΔ2_t hΔ2_t
    (instTTy (EvTTy (appETy (liftTTy (litTy 2) (rzTTy hB2_t hst1) (litTy 1)) (liftTTy (litTy 2) (krTTy hb2' hst1) (litTy 1)))
      (instTTTy (liftTTy (litTy 3) hcb2 Obj.zeroTy) (bvarETy (litTy 2)) (litTTy Obj.zeroTy))) trueITTy Obj.zeroTy)
    (EvTTy (liftTTy (litTy 2) (appETy (instTTy (rzTTy hB2_t hst1) trueITTy Obj.zeroTy) (instTTy (krTTy hb2' hst1) trueITTy Obj.zeroTy)) Obj.zeroTy)
      (instTTTy (liftTTy (litTy 2) hcb2 Obj.zeroTy) (bvarETy (litTy 1)) (litTTy Obj.zeroTy)))
    (Thm.refl hΔ2_t) hinst2_eq hinst2
  have hbeta_kr : Thm envM Γ2 (BDeriv natT Δ.lift.lift
      (appE (krT (lamE D2 b2) st.lift.lift) trueIT)
      (instT (krT b2 st1) trueIT zero)
      (instT (krT B2 st1) trueIT zero)) := by
    orw_ [show Thm envM Γ2 (krT (lamE D2 b2) st.lift.lift =ₒ lamE trueST (krT b2 st1)) from by dsimp only [Γ2, D2, b2, st1]; onorm_c; exact hkr_lam_eq]
    exact BDeriv.beta hΔ2 trueSTTy (krTTy hb2' hst1) (krTTy hB2_t hst1) trueITTy
      (by dsimp only [Γ2, D2, b2, B2, st1]; onorm_c; exact hdk_b_ext) (BDeriv_trueI_ty hΔ2)
  have hdrB_i : Thm envM Γ2 (BDeriv natT Δ.lift.lift
      (instT (rzT B2 st1) trueIT zero) (instT (rzT B2 st1) trueIT zero)
      (piE (instT (krT B2 st1) trueIT zero) predTyCode)) := by
    have h := BDeriv_inst0 hΔ2 trueSTTy (rzTTy hB2_t hst1) (rzTTy hB2_t hst1) (piETy (krTTy hB2_t hst1) predTyCodeTy) trueITTy
      (by dsimp only [Γ2, D2, B2, st1]; onorm_c; exact hdrB) (BDeriv_trueI_ty hΔ2)
    have hpi_i : Thm envM Γ2 (instT (piE (krT B2 st1) predTyCode) trueIT zero =ₒ piE (instT (krT B2 st1) trueIT zero) predTyCode) := by
      unfold piE tagT; orw_ [instT_forallE (krTTy hB2_t hst1) predTyCodeTy trueITTy Obj.zeroTy]
      rw [show S zero = lit 1 from rfl]; unfold predTyCode
      orw_ [instT_closed_expr predTy 0 closed_predTy trueITTy (litTy 1) (zero_le (litTy 1))]
    exact bcongr_ty hpi_i h
  have happ_rz : Thm envM Γ2 (BDeriv natT Δ.lift.lift
      (appE (instT (rzT B2 st1) trueIT zero) (instT (krT b2 st1) trueIT zero))
      (appE (instT (rzT B2 st1) trueIT zero) (appE (krT (lamE D2 b2) st.lift.lift) trueIT))
      predTyCode) :=
    bcongr_inst_predTy
      (BDeriv.appDF hΔ2 (instTTy (krTTy hB2_t hst1) trueITTy Obj.zeroTy) predTyCodeTy
        (instTTy (rzTTy hB2_t hst1) trueITTy Obj.zeroTy) (instTTy (rzTTy hB2_t hst1) trueITTy Obj.zeroTy)
        (instTTy (krTTy hb2' hst1) trueITTy Obj.zeroTy) (appETy (krTTy (lamETy hD2' hb2') hst2) trueITTy)
        hdrB_i (BDeriv.symm hΔ2 (instTTy (krTTy hb2' hst1) trueITTy Obj.zeroTy) (appETy (krTTy (lamETy hD2' hb2') hst2) trueITTy)
          (instTTy (krTTy hB2_t hst1) trueITTy Obj.zeroTy) hbeta_kr))
  have happ_rz2 := bcongr_ty (liftT_closed_expr predTy 0 closed_predTy (litTy 2) Obj.zeroTy (le_refl Obj.zeroTy))
    (CtxExtRel_apply (litTy 2) hΔ2 hΔ2_t
      (appETy (instTTy (rzTTy hB2_t hst1) trueITTy Obj.zeroTy) (instTTy (krTTy hb2' hst1) trueITTy Obj.zeroTy))
      (appETy (instTTy (rzTTy hB2_t hst1) trueITTy Obj.zeroTy) (appETy (krTTy (lamETy hD2' hb2') hst2) trueITTy))
      predTyCodeTy hctx2 happ_rz)
  have hdcD2 : Thm envM Γ2 (BDeriv natT Δ2 (liftT (lit 2) cD2 zero) (liftT (lit 2) cD2 zero) natCode) :=
    bcongr_ty (liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (litTy 2) Obj.zeroTy (le_refl Obj.zeroTy))
      (CtxExtRel_apply (litTy 2) hΔ2 hΔ2_t hcD2 hcD2 natCodeTy hctx2 (by dsimp only [Γ2, cD2]; onorm_c; exact hdcD))
  have hdcb2 : Thm envM Γ2 (BDeriv natT Δ2 (liftT (lit 2) cb2 zero) (liftT (lit 2) cb2 zero) natCode) :=
    bcongr_ty (liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (litTy 2) Obj.zeroTy (le_refl Obj.zeroTy))
      (CtxExtRel_apply (litTy 2) hΔ2 hΔ2_t hcb2 hcb2 natCodeTy hctx2 (by dsimp only [Γ2, cb2]; onorm_c; exact hdcb))
  have hdb1_2 : Thm envM Γ2 (BDeriv natT Δ2 (bvarE (lit 1)) (bvarE (lit 1)) natCode) :=
    bvar_nat1 Δ.lift.lift Ev2 hΔ2 hEv2
  have hd_inst := BDeriv_instTT_defeq hΔ2_t (liftTTy (litTy 2) hcb2 Obj.zeroTy) (liftTTy (litTy 2) hcb2 Obj.zeroTy)
    (bvarETy (litTy 1)) (bvarETy (litTy 1)) (litTTy Obj.zeroTy) (litTTy Obj.zeroTy)
    hdcb2 hdb1_2 (BDeriv_litT_ty hΔ2_t Obj.zeroTy)
  have hP2_l : Tm envM Γ2 (liftT (lit 2) (appE (instT (rzT B2 st1) trueIT zero) (instT (krT b2 st1) trueIT zero)) zero) :=
    liftTTy (litTy 2) (appETy (instTTy (rzTTy hB2_t hst1) trueITTy Obj.zeroTy) (instTTy (krTTy hb2' hst1) trueITTy Obj.zeroTy)) Obj.zeroTy
  have hP2_r : Tm envM Γ2 (liftT (lit 2) (appE (instT (rzT B2 st1) trueIT zero) (appE (krT (lamE D2 b2) st.lift.lift) trueIT)) zero) :=
    liftTTy (litTy 2) (appETy (instTTy (rzTTy hB2_t hst1) trueITTy Obj.zeroTy) (appETy (krTTy (lamETy hD2' hb2') hst2) trueITTy)) Obj.zeroTy
  have hev2_t := BInhabT_Ev_defeq hΔ2_t hP2_l hP2_r
    (instTTTy (liftTTy (litTy 2) hcb2 Obj.zeroTy) (bvarETy (litTy 1)) (litTTy Obj.zeroTy))
    (instTTTy (liftTTy (litTy 2) hcb2 Obj.zeroTy) (bvarETy (litTy 1)) (litTTy Obj.zeroTy))
    happ_rz2 hd_inst hev2_inst
  have hdP2 := BDeriv.trans hΔ2_t hP2_r hP2_l hP2_r predTyCodeTy (BDeriv.symm hΔ2_t hP2_r hP2_l predTyCodeTy happ_rz2) happ_rz2
  have hbeta2 := BInhabT_Ev_beta_bw (hdP := hdP2) (hdD := hdcD2) (hdb := hdcb2) (hda := hdb1_2) (hev := hev2_t)
    hΔ2_t hP2_r (liftTTy (litTy 2) hcD2 Obj.zeroTy) (liftTTy (litTy 2) hcb2 Obj.zeroTy) (bvarETy (litTy 1))
  have hlam2 : Thm envM Γ2 (lamTT (liftT (lit 2) cD2 zero) (liftT (lit 2) cb2 zero) =ₒ liftT (lit 2) (lamTT cD2 cb2) zero) :=
    osymmM (liftT_lamTT (litTy 2) hcD2 hcb2 Obj.zeroTy)
  orw_ [hlam2] at hbeta2
  dsimp only [Γ2, D2, b2, B2, cD2, cb2, st1, kD2, Ev2, Δ2] at hbeta2
  onorm_c at hbeta2 ⊢; exact hbeta2

private theorem ev_lamDF_side_case2_d2 {Γ : List VExpr} {Δ g γ θ sh st ρ D1 D_s b B : VExpr}
    (hΔ : Tm envM Γ Δ) (hg : Tm envM Γ g) (hγ : Tm envM Γ γ) (hθ : Tm envM Γ θ)
    (hsh : Tm envM Γ sh) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ)
    (hD1 : Tm envM Γ D1) (hDsT : Tm envM Γ D_s) (hb : Tm envM Γ b) (hB : Tm envM Γ B)
    (henv : Thm envM Γ (EvEnvRel Δ g γ θ sh st ρ))
    (hD1s : Thm envM Γ (sortsOKT D1 =ₒ zero))
    (hD1ns : Thm envM Γ (NoLargeSortT D1 =ₒ zero))
    (hD2 : Thm envM Γ (flevelT D1 γ =ₒ lit 2))
    (hbD1 : Thm envM Γ (BaseTyOK Δ (parSubT θ sh D1) st))
    (hsD1 : Thm envM Γ (SmallTyOK (parSubT θ sh D1) Δ st))
    (hbB : Thm envM Γ (BaseTyOK (S (pair (domT (parSubT θ sh D1) st) Δ)) (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D1) st)))
    (hD'fl : Thm envM Γ (flevelT (parSubT θ sh D1) (stγ st) =ₒ flevelT D1 γ))
    (hD'sm : Thm envM Γ (isLargeT (parSubT θ sh D1) (stγ st) =ₒ zero))
    (hB2 : Thm envM Γ (flevelT (parSubT (extSubT θ) (S sh) B) (S (pair (sub (flevelT (parSubT θ sh D1) (stγ st)) (lit 1)) (stγ st))) =ₒ lit 2))
    (hB2_ext : Thm envM Γ (flevelT (parSubT (extSubT θ) (S sh) B) (stγ (extSt (parSubT θ sh D1) st)) =ₒ lit 2))
    (hBsm_ext : Thm envM Γ (isLargeT (parSubT (extSubT θ) (S sh) B) (stγ (extSt (parSubT θ sh D1) st)) =ₒ zero))
    (hfb1 : Thm envM Γ (flevelT (parSubT (extSubT θ) (S sh) b) (S (pair (sub (flevelT (parSubT θ sh D1) (stγ st)) (lit 1)) (stγ st))) =ₒ lit 1))
    (hdk_b_ext : Thm envM Γ (BDeriv natT (S (pair (domT (parSubT θ sh D1) st) Δ))
      (krT (parSubT (extSubT θ) (S sh) b) (extSt (parSubT θ sh D1) st))
      (krT (parSubT (extSubT θ) (S sh) b) (extSt (parSubT θ sh D1) st))
      (krT (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D1) st))))
    (hdk_lam : Thm envM Γ (BDeriv natT Δ
      (krT (lamE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) b)) st)
      (krT (lamE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) b)) st)
      (krT (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) st)))
    (hdcD : Thm envM Γ (BDeriv natT Δ (subCodeT ρ zero (litT D_s)) (subCodeT ρ zero (litT D_s)) natCode))
    (hdcb : Thm envM Γ (BDeriv natT Δ (subCodeT ρ (lit 1) (litT b)) (subCodeT ρ (lit 1) (litT b)) natCode))
    (hdc_lam : Thm envM Γ (BDeriv natT Δ
      (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b)))
      (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b))) natCode))
    (hval_lam : Thm envM Γ (BInhabT Δ (EvalTT
      (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b)))
      (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b))))))
    (ihb : Thm envM Γ (∀ₒ Δ', ∀ₒ γ', ∀ₒ θ', ∀ₒ sh', ∀ₒ st', ∀ₒ ρ',
      EvEnvRel Δ' (S (pair D1.lift.lift.lift.lift.lift.lift g.lift.lift.lift.lift.lift.lift)) γ' θ' sh' st' ρ' →ₒ
      EvCasesOK Δ' (parSubT θ' sh' b.lift.lift.lift.lift.lift.lift) (parSubT θ' sh' B.lift.lift.lift.lift.lift.lift) st'
        (subCodeT ρ' zero (litT b.lift.lift.lift.lift.lift.lift)))) :
    Thm envM Γ (BInhabT Δ (EvT
      (appE (rzT (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) st)
        (krT (lamE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) b)) st))
      (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b))))) := by
  let D' := parSubT θ sh D1
  let b' := parSubT (extSubT θ) (S sh) b
  let B' := parSubT (extSubT θ) (S sh) B
  let cD := subCodeT ρ zero (litT D_s)
  let cb := subCodeT ρ (lit 1) (litT b)
  let c_lam := lamTT cD cb
  have hD' : Tm envM Γ D' := parSubTTy hθ hsh hD1
  have hb' : Tm envM Γ b' := parSubTTy (extSubTTy hθ) (STy hsh) hb
  have hB' : Tm envM Γ B' := parSubTTy (extSubTTy hθ) (STy hsh) hB
  have hD'2 : Thm envM Γ (flevelT D' (stγ st) =ₒ lit 2) := by
    orw_ [hD'fl]; exact hD2
  have hdom_k : Thm envM Γ (domT D' st =ₒ krT D' st) := by
    unfold domT; orw_ [hD'2, lit_sub 2 1]; rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
  have hkr_pi : Thm envM Γ (krT (piE D' B') st =ₒ piE (krT D' st) (krT B' (extSt D' st))) := by
    orw_ [krT_pi hD' hB' hst, hB2, hD'2, lit_sub 2 1,
      ifzT_eqzT_ne (litTy 2) (litTy 1) (by otype) (by otype) (lit_ne (by decide : 2 ≠ 1))]
    rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
  have hrz_pi : Thm envM Γ (rzT (piE D' B') st =ₒ
      rzPiLargeT (krT D' st) (rzT D' st) (krT B' (extSt D' st)) (rzT B' (extSt D' st))) := by
    orw_ [rzT_pi hD' hB' hst, hB2, lit_sub 2 1, hD'2, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
  have hkr_lam_eq : Thm envM Γ (krT (lamE D' b') st =ₒ lamE (krT D' st) (krT b' (extSt D' st))) := by
    orw_ [krT_lam hD' hb' hst, hfb1, hD'2, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
  dsimp only [D', B', b'] at hdom_k hkr_pi hrz_pi hkr_lam_eq
  orw_ [hkr_pi] at hdk_lam; orw_ [hdom_k] at hbB; orw_ [hdom_k] at hdk_b_ext; orw_ [hrz_pi]
  unfold BaseTyOK at hbB
  have hexB := ((Thm.conjE2 (by otype) (by otype) hbB).mp hB2_ext).mp hBsm_ext
  have hexD := by
    have hbD1' := hbD1; unfold BaseTyOK at hbD1'
    exact ((Thm.conjE2 (by otype) (by otype) hbD1').mp hD'2).mp hD'sm
  refine Thm.exEHT (by otype) (by otype) hexD (fun _ hwD => ?_)
  onorm_c at hwD ⊢
  olift_c henv; olift_c henv; olift_c hD1s; olift_c hD1s; olift_c hD1ns; olift_c hD1ns; olift_c hD2; olift_c hD2
  olift_c hbD1; olift_c hbD1; olift_c hsD1; olift_c hsD1; olift_c hexB; olift_c hexB
  olift_c hB2_ext; olift_c hB2_ext; olift_c hBsm_ext; olift_c hBsm_ext
  olift_c hdk_b_ext; olift_c hdk_b_ext; olift_c hkr_lam_eq; olift_c hkr_lam_eq
  olift_c hdk_lam; olift_c hdk_lam; olift_c hdcD; olift_c hdcD; olift_c hdcb; olift_c hdcb
  olift_c hdc_lam; olift_c hdc_lam; olift_c hval_lam; olift_c hval_lam; olift_c ihb; olift_c ihb
  refine Thm.exEHT (by otype) (by otype) hexB (fun _ hwB => ?_)
  onorm_c at hwB ⊢
  olift_c hwD; olift_c hwD; olift_c henv; olift_c henv; olift_c hD1s; olift_c hD1s; olift_c hD1ns; olift_c hD1ns; olift_c hD2; olift_c hD2
  olift_c hbD1; olift_c hbD1; olift_c hsD1; olift_c hsD1
  olift_c hB2_ext; olift_c hB2_ext; olift_c hBsm_ext; olift_c hBsm_ext
  olift_c hdk_b_ext; olift_c hdk_b_ext; olift_c hkr_lam_eq; olift_c hkr_lam_eq
  olift_c hdk_lam; olift_c hdk_lam; olift_c hdcD; olift_c hdcD; olift_c hdcb; olift_c hdcb
  olift_c hdc_lam; olift_c hdc_lam; olift_c hval_lam; olift_c hval_lam; olift_c ihb; olift_c ihb
  have hluD := Thm.conjE1 (by otype) (by otype) hwD
  have hdkD := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwD)
  have hdrD := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwD)
  have hluB := Thm.conjE1 (by otype) (by otype) hwB
  have hdkB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwB)
  have hdrB := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwB)
  refine BInhabT_Ev_rzPiLargeT_intro (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hluD hluB hdkD hdrD hdkB hdrB hdk_lam hdc_lam hval_lam ?_
  have henv3 := EvEnvRel_ext_small_type (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    henv hD1s hD2 hD1ns hbD1 hsD1
  have sb0 := allE6_of_env ihb henv3; onorm_c at sb0; have sb := sb0.mp henv3
  let Γ4 := (fun {Γ} (_ : Thm envM Γ _) => Γ) sb
  have hΔ4 : Tm envM Γ4 Δ.lift.lift.lift.lift := by otype
  have hθ4 : Tm envM Γ4 θ.lift.lift.lift.lift := by otype
  have hsh4 : Tm envM Γ4 sh.lift.lift.lift.lift := by otype
  have hst4 : Tm envM Γ4 st.lift.lift.lift.lift := by otype
  have hρ4 : Tm envM Γ4 ρ.lift.lift.lift.lift := by otype
  have hD14 : Tm envM Γ4 D1.lift.lift.lift.lift := by otype
  have hDs4 : Tm envM Γ4 D_s.lift.lift.lift.lift := by otype
  have hb4 : Tm envM Γ4 b.lift.lift.lift.lift := by otype
  have hB4 : Tm envM Γ4 B.lift.lift.lift.lift := by otype
  let D4 := parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D1.lift.lift.lift.lift
  let b4 := parSubT (extSubT θ.lift.lift.lift.lift) (S sh.lift.lift.lift.lift) b.lift.lift.lift.lift
  let B4 := parSubT (extSubT θ.lift.lift.lift.lift) (S sh.lift.lift.lift.lift) B.lift.lift.lift.lift
  let cD4 := subCodeT ρ.lift.lift.lift.lift zero (litT D_s.lift.lift.lift.lift)
  let cb4 := subCodeT ρ.lift.lift.lift.lift (lit 1) (litT b.lift.lift.lift.lift)
  let st1 := extSt D4 st.lift.lift.lift.lift
  let kD4 := krT D4 st.lift.lift.lift.lift
  let rD4 := rzT D4 st.lift.lift.lift.lift
  let Δ1 := S (pair kD4 Δ.lift.lift.lift.lift)
  let Ev4 := EvT (appE (liftT (lit 2) rD4 zero) (bvarE (lit 1))) (bvarE zero)
  let Δ2 := S (pair natCode Δ1)
  let Δ3 := S (pair Ev4 Δ2)
  have hD4 : Tm envM Γ4 D4 := parSubTTy hθ4 hsh4 hD14
  have hb4' : Tm envM Γ4 b4 := parSubTTy (extSubTTy hθ4) (STy hsh4) hb4
  have hB4' : Tm envM Γ4 B4 := parSubTTy (extSubTTy hθ4) (STy hsh4) hB4
  have hcD4 : Tm envM Γ4 cD4 := subCodeTTy hρ4 Obj.zeroTy (litTTy hDs4)
  have hcb4 : Tm envM Γ4 cb4 := subCodeTTy hρ4 (litTy 1) (litTTy hb4)
  have hst1 : Tm envM Γ4 st1 := extStTy hD4 hst4
  have hkD4 : Tm envM Γ4 kD4 := krTTy hD4 hst4
  have hrD4 : Tm envM Γ4 rD4 := rzTTy hD4 hst4
  have hΔ1 : Tm envM Γ4 Δ1 := STy (pairTy hkD4 hΔ4)
  have hEv4 : Tm envM Γ4 Ev4 := EvTTy (appETy (liftTTy (litTy 2) hrD4 Obj.zeroTy) (bvarETy (litTy 1))) (bvarETy Obj.zeroTy)
  have hΔ2 : Tm envM Γ4 Δ2 := STy (pairTy natCodeTy hΔ1)
  have hΔ3 : Tm envM Γ4 Δ3 := STy (pairTy hEv4 hΔ2)
  have hpsB3 : Thm envM Γ4 (parSubT (liftListT (lit 2) zero (extSubT θ.lift.lift.lift.lift)) (add (lit 2) (S sh.lift.lift.lift.lift)) B.lift.lift.lift.lift =ₒ
      liftT (lit 2) B4 zero) := by
    dsimp only [B4]; exact parSubT_liftListT (litTy 2) (extSubTTy hθ4) (STy hsh4) hB4
  have hpsb3 : Thm envM Γ4 (parSubT (liftListT (lit 2) zero (extSubT θ.lift.lift.lift.lift)) (add (lit 2) (S sh.lift.lift.lift.lift)) b.lift.lift.lift.lift =ₒ
      liftT (lit 2) b4 zero) := by
    dsimp only [b4]; exact parSubT_liftListT (litTy 2) (extSubTTy hθ4) (STy hsh4) hb4
  have hlst13 : Thm envM Γ4 (LiftStRel (lit 2) st1 (extSt zero (extSt zero st1))) :=
    LiftStRel_ext2_zero hst1
  have hB3_2 : Thm envM Γ4 (flevelT (parSubT (liftListT (lit 2) zero (extSubT θ.lift.lift.lift.lift)) (add (lit 2) (S sh.lift.lift.lift.lift)) B.lift.lift.lift.lift)
      (stγ (extSt zero (extSt zero st1))) =ₒ lit 2) := by
    orw_ [hpsB3, LiftStRel_flevel (litTy 2) hst1 (extStTy Obj.zeroTy (extStTy Obj.zeroTy hst1)) hB4' hlst13]
    dsimp only [Γ4, D4, B4, st1]; onorm_c; exact hB2_ext
  have hB3_sm : Thm envM Γ4 (isLargeT (parSubT (liftListT (lit 2) zero (extSubT θ.lift.lift.lift.lift)) (add (lit 2) (S sh.lift.lift.lift.lift)) B.lift.lift.lift.lift)
      (stγ (extSt zero (extSt zero st1))) =ₒ zero) := by
    orw_ [hpsB3, LiftStRel_isLarge (litTy 2) hst1 (extStTy Obj.zeroTy (extStTy Obj.zeroTy hst1)) hB4' hlst13]
    dsimp only [Γ4, D4, B4, st1]; onorm_c; exact hBsm_ext
  dsimp only [Γ4, D4, B4, st1] at hB3_2 hB3_sm; onorm_c at hB3_2 hB3_sm
  unfold EvCasesOK EvCasesSmallOK at sb
  have hev_b3 := ((Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) sb)).mp hB3_2).mp hB3_sm
  have hrz_B3 : Thm envM Γ4 (rzT (parSubT (liftListT (lit 2) zero (extSubT θ.lift.lift.lift.lift)) (add (lit 2) (S sh.lift.lift.lift.lift)) B.lift.lift.lift.lift)
      (extSt zero (extSt zero st1)) =ₒ liftT (lit 2) (rzT B4 st1) zero) := by
    orw_ [hpsB3]; exact LiftStRel_rz (litTy 2) hst1 (extStTy Obj.zeroTy (extStTy Obj.zeroTy hst1)) hB4' hlst13
  have hkr_b3 : Thm envM Γ4 (krT (parSubT (liftListT (lit 2) zero (extSubT θ.lift.lift.lift.lift)) (add (lit 2) (S sh.lift.lift.lift.lift)) b.lift.lift.lift.lift)
      (extSt zero (extSt zero st1)) =ₒ liftT (lit 2) (krT b4 st1) zero) := by
    orw_ [hpsb3]; exact LiftStRel_kr (litTy 2) hst1 (extStTy Obj.zeroTy (extStTy Obj.zeroTy hst1)) hb4' hlst13
  dsimp only [Γ4, D4, B4, b4, st1] at hrz_B3 hkr_b3; onorm_c at hrz_B3 hkr_b3
  have hsub3 : Thm envM Γ4 (subCodeT (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ.lift.lift.lift.lift))) zero (litT b.lift.lift.lift.lift) =ₒ
      instTT (liftT (lit 3) cb4 zero) (bvarE (lit 1)) (litT zero)) := by
    dsimp only [cb4]; exact subCodeT_cons_liftList (litTy 3) (bvarETy (litTy 1)) hρ4 hb4
  dsimp only [Γ4, cb4] at hsub3; onorm_c at hsub3
  orw_ [hrz_B3, hkr_b3, hsub3] at hev_b3
  have hctx13 : Thm envM Γ4 (CtxExtRel (lit 2) Δ1 Δ3) := CtxExtRel_cons2 hΔ1 natCodeTy hEv4
  have hctx03 : Thm envM Γ4 (CtxExtRel (lit 3) Δ.lift.lift.lift.lift Δ3) := CtxExtRel_cons3 hΔ4 hkD4 natCodeTy hEv4
  have hdk_b_3 : Thm envM Γ4 (BDeriv natT (S (pair (liftT (lit 3) kD4 zero) Δ3))
      (liftT (lit 3) (krT b4 st1) (lit 1)) (liftT (lit 3) (krT b4 st1) (lit 1)) (liftT (lit 3) (krT B4 st1) (lit 1))) := by
    have h1 := bweak_at1 hΔ4 hkD4 hkD4 (krTTy hb4' hst1) (krTTy hb4' hst1) (krTTy hB4' hst1) (by dsimp only [Γ4, D4, b4, B4, st1, kD4]; onorm_c; exact hdk_b_ext)
    have h2 := bweak_at1 hΔ1 (liftTTy (litTy 1) hkD4 Obj.zeroTy) natCodeTy (liftTTy (litTy 1) (krTTy hb4' hst1) (litTy 1))
      (liftTTy (litTy 1) (krTTy hb4' hst1) (litTy 1)) (liftTTy (litTy 1) (krTTy hB4' hst1) (litTy 1)) h1
    have h3 := bweak_at1 hΔ2 (liftTTy (litTy 1) (liftTTy (litTy 1) hkD4 Obj.zeroTy) Obj.zeroTy) hEv4
      (liftTTy (litTy 1) (liftTTy (litTy 1) (krTTy hb4' hst1) (litTy 1)) (litTy 1))
      (liftTTy (litTy 1) (liftTTy (litTy 1) (krTTy hb4' hst1) (litTy 1)) (litTy 1))
      (liftTTy (litTy 1) (liftTTy (litTy 1) (krTTy hB4' hst1) (litTy 1)) (litTy 1)) h2
    have hl3_kD : Thm envM Γ4 (liftT (lit 1) (liftT (lit 1) (liftT (lit 1) kD4 zero) zero) zero =ₒ liftT (lit 3) kD4 zero) := by
      orw_ [liftT_add_zero (litTy 1) (litTy 1) hkD4, add_lit 1 1, liftT_add_zero (litTy 1) (litTy 2) hkD4, add_lit 1 2]
    have hl3_at1 : ∀ {X : VExpr} (hX : Tm envM Γ4 X), Thm envM Γ4 (liftT (lit 1) (liftT (lit 1) (liftT (lit 1) X (lit 1)) (lit 1)) (lit 1) =ₒ liftT (lit 3) X (lit 1)) := fun hX => by
      have ha1 := liftT_liftT_absorb (litTy 1) hX (litTy 1) (litTy 1) (le_refl (litTy 1)) (by orw_ [add_lit 1 1]; exact lit_le (by decide : 1 ≤ 2))
      have ha2 := liftT_liftT_absorb (litTy 2) hX (litTy 1) (litTy 1) (le_refl (litTy 1)) (by orw_ [add_lit 1 2]; exact lit_le (by decide : 1 ≤ 3))
      rw [show S (lit 1) = lit 2 from rfl] at ha1; rw [show S (lit 2) = lit 3 from rfl] at ha2
      orw_ [ha1, ha2]
    have hctx_eq : Thm envM Γ4 (S (pair (liftT (lit 1) (liftT (lit 1) (liftT (lit 1) kD4 zero) zero) zero) Δ3) =ₒ S (pair (liftT (lit 3) kD4 zero) Δ3)) := by
      orw_ [hl3_kD]
    exact bcongr hctx_eq (hl3_at1 (krTTy hb4' hst1)) (hl3_at1 (krTTy hb4' hst1)) (hl3_at1 (krTTy hB4' hst1)) h3
  have hb2_kD : Thm envM Γ4 (BDeriv natT Δ3 (bvarE (lit 2)) (bvarE (lit 2)) (liftT (lit 3) kD4 zero)) := by
    have h0 := bbvar (T := natT) (lookT_cons_zero hkD4 hΔ4)
    have h1 := CtxExtRel_apply (litTy 2) hΔ1 hΔ3 (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) (liftTTy (litTy 1) hkD4 Obj.zeroTy) hctx13 h0
    have hb_eq : Thm envM Γ4 (liftT (lit 2) (bvarE zero) zero =ₒ bvarE (lit 2)) := by
      orw_ [liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
    have hk_eq : Thm envM Γ4 (liftT (lit 2) (liftT (lit 1) kD4 zero) zero =ₒ liftT (lit 3) kD4 zero) := by
      orw_ [liftT_add_zero (litTy 2) (litTy 1) hkD4, add_lit 2 1]
    exact bcongr_ty hk_eq (bcongr_lr hb_eq hb_eq h1)
  have hbeta_kr := BDeriv.beta hΔ3 (liftTTy (litTy 3) hkD4 Obj.zeroTy) (liftTTy (litTy 3) (krTTy hb4' hst1) (litTy 1))
    (liftTTy (litTy 3) (krTTy hB4' hst1) (litTy 1)) (bvarETy (litTy 2)) hdk_b_3 hb2_kD
  have hlam_l3 : Thm envM Γ4 (lamE (liftT (lit 3) kD4 zero) (liftT (lit 3) (krT b4 st1) (lit 1)) =ₒ
      liftT (lit 3) (krT (lamE D4 b4) st.lift.lift.lift.lift) zero) := by
    orw_ [show Thm envM Γ4 (krT (lamE D4 b4) st.lift.lift.lift.lift =ₒ lamE kD4 (krT b4 st1)) from by dsimp only [Γ4, D4, b4, kD4, st1]; onorm_c; exact hkr_lam_eq]
    unfold lamE tagT; rw [show lit 1 = S zero from rfl]; exact osymmM (liftT_lam (litTy 3) hkD4 (krTTy hb4' hst1) Obj.zeroTy)
  have hbeta_kr' : Thm envM Γ4 (BDeriv natT Δ3
      (liftT (lit 2) (krT b4 st1) zero)
      (appE (liftT (lit 3) (krT (lamE D4 b4) st.lift.lift.lift.lift) zero) (bvarE (lit 2)))
      (liftT (lit 2) (krT B4 st1) zero)) := by
    have h := BDeriv.symm hΔ3
      (instTTy (liftTTy (litTy 3) (krTTy hb4' hst1) (litTy 1)) (bvarETy (litTy 2)) Obj.zeroTy)
      (appETy (lamETy (liftTTy (litTy 3) hkD4 Obj.zeroTy) (liftTTy (litTy 3) (krTTy hb4' hst1) (litTy 1))) (bvarETy (litTy 2)))
      (instTTy (liftTTy (litTy 3) (krTTy hB4' hst1) (litTy 1)) (bvarETy (litTy 2)) Obj.zeroTy) hbeta_kr
    orw_ [hlam_l3, instT_lift3_at1_bvar2 (krTTy hb4' hst1), instT_lift3_at1_bvar2 (krTTy hB4' hst1)] at h; exact h
  have hdrB3 : Thm envM Γ4 (BDeriv natT Δ3
      (liftT (lit 2) (rzT B4 st1) zero) (liftT (lit 2) (rzT B4 st1) zero)
      (piE (liftT (lit 2) (krT B4 st1) zero) predTyCode)) := by
    have h := CtxExtRel_apply (litTy 2) hΔ1 hΔ3 (rzTTy hB4' hst1) (rzTTy hB4' hst1) (piETy (krTTy hB4' hst1) predTyCodeTy) hctx13
      (by dsimp only [Γ4, D4, B4, st1, Δ1, kD4]; onorm_c; exact hdrB)
    have hpiL : Thm envM Γ4 (liftT (lit 2) (piE (krT B4 st1) predTyCode) zero =ₒ piE (liftT (lit 2) (krT B4 st1) zero) predTyCode) := by
      unfold piE tagT; orw_ [liftT_forallE (litTy 2) (krTTy hB4' hst1) predTyCodeTy Obj.zeroTy]
      rw [show S zero = lit 1 from rfl]; unfold predTyCode
      orw_ [liftT_closed_expr predTy 0 closed_predTy (litTy 2) (litTy 1) (zero_le (litTy 1))]
    exact bcongr_ty hpiL h
  have happ_rz3 := bcongr_inst_predTy
    (BDeriv.appDF hΔ3 (liftTTy (litTy 2) (krTTy hB4' hst1) Obj.zeroTy) predTyCodeTy
      (liftTTy (litTy 2) (rzTTy hB4' hst1) Obj.zeroTy) (liftTTy (litTy 2) (rzTTy hB4' hst1) Obj.zeroTy)
      (liftTTy (litTy 2) (krTTy hb4' hst1) Obj.zeroTy) (appETy (liftTTy (litTy 3) (krTTy (lamETy hD4 hb4') hst4) Obj.zeroTy) (bvarETy (litTy 2)))
      hdrB3 hbeta_kr')
  have hdcD3 : Thm envM Γ4 (BDeriv natT Δ3 (liftT (lit 3) cD4 zero) (liftT (lit 3) cD4 zero) natCode) :=
    bcongr_ty (liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (litTy 3) Obj.zeroTy (le_refl Obj.zeroTy))
      (CtxExtRel_apply (litTy 3) hΔ4 hΔ3 hcD4 hcD4 natCodeTy hctx03 (by dsimp only [Γ4, cD4]; onorm_c; exact hdcD))
  have hdcb3 : Thm envM Γ4 (BDeriv natT Δ3 (liftT (lit 3) cb4 zero) (liftT (lit 3) cb4 zero) natCode) :=
    bcongr_ty (liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (litTy 3) Obj.zeroTy (le_refl Obj.zeroTy))
      (CtxExtRel_apply (litTy 3) hΔ4 hΔ3 hcb4 hcb4 natCodeTy hctx03 (by dsimp only [Γ4, cb4]; onorm_c; exact hdcb))
  have hdb1_3 : Thm envM Γ4 (BDeriv natT Δ3 (bvarE (lit 1)) (bvarE (lit 1)) natCode) :=
    bvar_nat1 Δ1 Ev4 hΔ1 hEv4
  have hd_inst := BDeriv_instTT_defeq hΔ3 (liftTTy (litTy 3) hcb4 Obj.zeroTy) (liftTTy (litTy 3) hcb4 Obj.zeroTy)
    (bvarETy (litTy 1)) (bvarETy (litTy 1)) (litTTy Obj.zeroTy) (litTTy Obj.zeroTy)
    hdcb3 hdb1_3 (BDeriv_litT_ty hΔ3 Obj.zeroTy)
  have hev_b3' : Thm envM Γ4 (BInhabT Δ3 (EvT (appE (liftT (lit 2) (rzT B4 st1) zero) (liftT (lit 2) (krT b4 st1) zero))
      (instTT (liftT (lit 3) cb4 zero) (bvarE (lit 1)) (litT zero)))) := by
    dsimp only [Γ4, D4, b4, B4, cb4, st1, kD4, rD4, Δ1, Ev4, Δ2, Δ3]; onorm_c; exact hev_b3
  have hP3_l : Tm envM Γ4 (appE (liftT (lit 2) (rzT B4 st1) zero) (liftT (lit 2) (krT b4 st1) zero)) :=
    appETy (liftTTy (litTy 2) (rzTTy hB4' hst1) Obj.zeroTy) (liftTTy (litTy 2) (krTTy hb4' hst1) Obj.zeroTy)
  have hP3_r : Tm envM Γ4 (appE (liftT (lit 2) (rzT B4 st1) zero) (appE (liftT (lit 3) (krT (lamE D4 b4) st.lift.lift.lift.lift) zero) (bvarE (lit 2)))) :=
    appETy (liftTTy (litTy 2) (rzTTy hB4' hst1) Obj.zeroTy) (appETy (liftTTy (litTy 3) (krTTy (lamETy hD4 hb4') hst4) Obj.zeroTy) (bvarETy (litTy 2)))
  have hev3_t := BInhabT_Ev_defeq hΔ3 hP3_l hP3_r
    (instTTTy (liftTTy (litTy 3) hcb4 Obj.zeroTy) (bvarETy (litTy 1)) (litTTy Obj.zeroTy))
    (instTTTy (liftTTy (litTy 3) hcb4 Obj.zeroTy) (bvarETy (litTy 1)) (litTTy Obj.zeroTy))
    happ_rz3 hd_inst hev_b3'
  have hdP3 := BDeriv.trans hΔ3 hP3_r hP3_l hP3_r predTyCodeTy (BDeriv.symm hΔ3 hP3_r hP3_l predTyCodeTy happ_rz3) happ_rz3
  have hbeta3 := BInhabT_Ev_beta_bw (hdP := hdP3) (hdD := hdcD3) (hdb := hdcb3) (hda := hdb1_3) (hev := hev3_t)
    hΔ3 hP3_r (liftTTy (litTy 3) hcD4 Obj.zeroTy) (liftTTy (litTy 3) hcb4 Obj.zeroTy) (bvarETy (litTy 1))
  have hlam3 : Thm envM Γ4 (lamTT (liftT (lit 3) cD4 zero) (liftT (lit 3) cb4 zero) =ₒ liftT (lit 3) (lamTT cD4 cb4) zero) :=
    osymmM (liftT_lamTT (litTy 3) hcD4 hcb4 Obj.zeroTy)
  orw_ [hlam3] at hbeta3
  dsimp only [Γ4, D4, b4, B4, cD4, cb4, st1, kD4, rD4, Δ1, Ev4, Δ2, Δ3] at hbeta3
  onorm_c at hbeta3 ⊢; exact hbeta3

private theorem ev_lamDF_side {Γ : List VExpr} {Δ g γ θ sh st ρ D1 D_s b B : VExpr}
    (hΔ : Tm envM Γ Δ) (hg : Tm envM Γ g) (hγ : Tm envM Γ γ) (hθ : Tm envM Γ θ)
    (hsh : Tm envM Γ sh) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ)
    (hD1 : Tm envM Γ D1) (hDsT : Tm envM Γ D_s) (hb : Tm envM Γ b) (hB : Tm envM Γ B)
    (henv : Thm envM Γ (EvEnvRel Δ g γ θ sh st ρ))
    (hD1s : Thm envM Γ (sortsOKT D1 =ₒ zero))
    (hD1ns : Thm envM Γ (NoLargeSortT D1 =ₒ zero))
    (hD1_1or2 : Thm envM Γ (flevelT D1 γ =ₒ lit 1 ∨ₒ flevelT D1 γ =ₒ lit 2))
    (hbD1 : Thm envM Γ (BaseTyOK Δ (parSubT θ sh D1) st))
    (hsD1 : Thm envM Γ (SmallTyOK (parSubT θ sh D1) Δ st))
    (hbB : Thm envM Γ (BaseTyOK (S (pair (domT (parSubT θ sh D1) st) Δ)) (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D1) st)))
    (hkr_lam : Thm envM Γ (KrCasesOK Δ (lamE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) b))
      (lamE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) b))
      (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) st))
    (hc4_pi : Thm envM Γ (flevelT (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) (stγ st) =ₒ lit 2 →ₒ
      zero <ₒ isLargeT (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) (stγ st) →ₒ
      Case4HeadT (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) =ₒ zero))
    (hfl_b_B : Thm envM Γ (S (flevelT (parSubT (extSubT θ) (S sh) b) (stγ (extSt (parSubT θ sh D1) st))) =ₒ
      flevelT (parSubT (extSubT θ) (S sh) B) (stγ (extSt (parSubT θ sh D1) st))))
    (hkr_b_ext : Thm envM Γ (flevelT (parSubT (extSubT θ) (S sh) B) (stγ (extSt (parSubT θ sh D1) st)) =ₒ lit 2 →ₒ
      isLargeT (parSubT (extSubT θ) (S sh) B) (stγ (extSt (parSubT θ sh D1) st)) =ₒ zero →ₒ
      BDeriv natT (S (pair (domT (parSubT θ sh D1) st) Δ))
        (krT (parSubT (extSubT θ) (S sh) b) (extSt (parSubT θ sh D1) st))
        (krT (parSubT (extSubT θ) (S sh) b) (extSt (parSubT θ sh D1) st))
        (krT (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D1) st))))
    (hdb_raw : Thm envM Γ (BDeriv natT (S (pair D1 g)) b b B))
    (ihb : Thm envM Γ (∀ₒ Δ', ∀ₒ γ', ∀ₒ θ', ∀ₒ sh', ∀ₒ st', ∀ₒ ρ',
      EvEnvRel Δ' (S (pair D1.lift.lift.lift.lift.lift.lift g.lift.lift.lift.lift.lift.lift)) γ' θ' sh' st' ρ' →ₒ
      EvCasesOK Δ' (parSubT θ' sh' b.lift.lift.lift.lift.lift.lift) (parSubT θ' sh' B.lift.lift.lift.lift.lift.lift) st'
        (subCodeT ρ' zero (litT b.lift.lift.lift.lift.lift.lift)))) :
    Thm envM Γ (EvCasesOK Δ (lamE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) b))
      (piE (parSubT θ sh D1) (parSubT (extSubT θ) (S sh) B)) st
      (lamTT (subCodeT ρ zero (litT D_s)) (subCodeT ρ (lit 1) (litT b)))) := by
  let D' := parSubT θ sh D1
  let b' := parSubT (extSubT θ) (S sh) b
  let B' := parSubT (extSubT θ) (S sh) B
  let cD := subCodeT ρ zero (litT D_s)
  let cb := subCodeT ρ (lit 1) (litT b)
  let c_lam := lamTT cD cb
  have ev := unpackEvEnv hΔ hg hγ hθ hsh hst hρ henv
  have hdcD : Thm envM Γ (BDeriv natT Δ cD cD natCode) :=
    BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy (by otype) ev.hnc (BDeriv_litT_ty hΔ hDsT)
  have hdcb : Thm envM Γ (BDeriv natT Δ cb cb natCode) :=
    BDeriv_subCodeT_ty hΔ hρ (litTy 1) (by otype) ev.hnc (BDeriv_litT_ty hΔ hb)
  have hdc_lam : Thm envM Γ (BDeriv natT Δ c_lam c_lam natCode) :=
    BDeriv_lamTT_defeq hΔ (by otype) (by otype) (by otype) (by otype) hdcD hdcb
  have hval_lam : Thm envM Γ (BInhabT Δ (EvalTT c_lam c_lam)) :=
    BInhabT_EvalT_lam hΔ (by otype) (by otype) hdcD hdcb
  have hD'ns : Thm envM Γ (NoLargeSortT D' =ₒ zero) := NoLargeSortT_parSubT hθ hsh hD1 hD1ns ev.ed.hnsv
  have hD'sm : Thm envM Γ (isLargeT D' (stγ st) =ₒ zero) := isLargeT_zero_of_NoLargeSortT (by otype) (stγTy hst) hD'ns
  have hD'fl : Thm envM Γ (flevelT D' (stγ st) =ₒ flevelT D1 γ) := by
    orw_ [flevelT_parSubT_st ev.ed.hfv]
  have hD'ge1 : Thm envM Γ (lit 1 ≤ₒ flevelT D1 γ) :=
    Thm.disjEH (by otype) (by otype) (by otype) hD1_1or2
      (fun h1 => by onorm_c at h1; orw_ [h1]; exact le_refl (litTy 1))
      (fun h2 => by onorm_c at h2; orw_ [h2]; exact lit_le (by decide : 1 ≤ 2))
  have hD'le2 : Thm envM Γ (flevelT D1 γ ≤ₒ lit 2) :=
    Thm.disjEH (by otype) (by otype) (by otype) hD1_1or2
      (fun h1 => by onorm_c at h1; orw_ [h1]; exact lit_le (by decide : 1 ≤ 2))
      (fun h2 => by onorm_c at h2; orw_ [h2]; exact le_refl (litTy 2))
  have hD1sm_γ : Thm envM Γ (isLargeT D1 γ =ₒ zero) := isLargeT_zero_of_NoLargeSortT hD1 hγ hD1ns
  dsimp only [c_lam, cD, cb] at hdcD hdcb hdc_lam hval_lam
  unfold EvCasesOK EvCasesSmallOK
  refine Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) ?_ ?_) ?_
  · -- Case 1: `flevel (piE D' B') = 1`
    exact ev_lamDF_side_case1 hΔ hg hγ hθ hsh hst hρ hD1 hDsT hb hB
      henv hD1s hD1ns hD1_1or2 hbD1 hsD1 hbB hD'fl hD'sm hdcD hdcb hdc_lam hval_lam ihb
  · -- Case 2: `flevel (piE D' B') = 2 ∧ isLarge (piE D' B') = 0`
    ointro_c hf2; ointro_c hsm2
    olift_c henv; olift_c henv; olift_c hD1s; olift_c hD1s; olift_c hD1ns; olift_c hD1ns
    olift_c hD1_1or2; olift_c hD1_1or2; olift_c hbD1; olift_c hbD1; olift_c hsD1; olift_c hsD1
    olift_c hbB; olift_c hbB; olift_c hkr_lam; olift_c hkr_lam; olift_c hfl_b_B; olift_c hfl_b_B; olift_c hkr_b_ext; olift_c hkr_b_ext
    olift_c hD'fl; olift_c hD'fl; olift_c hD'sm; olift_c hD'sm
    olift_c hdcD; olift_c hdcD; olift_c hdcb; olift_c hdcb; olift_c hdc_lam; olift_c hdc_lam; olift_c hval_lam; olift_c hval_lam
    olift_c ihb; olift_c ihb; olift_c hf2
    let Γ2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hsm2
    have hB2 : Thm envM Γ2 (flevelT B'.lift.lift (S (pair (sub (flevelT D'.lift.lift (stγ st.lift.lift)) (lit 1)) (stγ st.lift.lift))) =ₒ lit 2) := by
      dsimp only [Γ2, D', B']; onorm_c
      have h := hf2; unfold piE tagT at h; orw_ [flevelT_forallE (by otype) (by otype) (by otype)] at h; exact h
    have hB2_ext : Thm envM Γ2 (flevelT B'.lift.lift (stγ (extSt D'.lift.lift st.lift.lift)) =ₒ lit 2) := by
      unfold extSt; orw_ [stγ_pack]; exact hB2
    have hBsm : Thm envM Γ2 (isLargeT B'.lift.lift (S (pair (sub (flevelT D'.lift.lift (stγ st.lift.lift)) (lit 1)) (stγ st.lift.lift))) =ₒ zero) := by
      dsimp only [Γ2, D', B'] at hB2 hD'sm ⊢; onorm_c at hB2 hD'sm ⊢
      have h := hsm2; orw_ [isLargeT_pi (by otype) (by otype) (by otype), hB2, lit_sub 2 1, hD'sm, ifzT_zero] at h
      rw [show lit 1 = S zero from rfl] at h; orw_ [ifzT_succ] at h; exact h
    have hBsm_ext : Thm envM Γ2 (isLargeT B'.lift.lift (stγ (extSt D'.lift.lift st.lift.lift)) =ₒ zero) := by
      unfold extSt; orw_ [stγ_pack]; exact hBsm
    have hfb1 : Thm envM Γ2 (flevelT b'.lift.lift (S (pair (sub (flevelT D'.lift.lift (stγ st.lift.lift)) (lit 1)) (stγ st.lift.lift))) =ₒ lit 1) := by
      dsimp only [Γ2, D', b', B'] at hB2_ext ⊢; onorm_c at hB2_ext ⊢
      have h := hfl_b_B; orw_ [hB2_ext] at h
      have h1 := (succ_inj (by otype) (litTy 1)).mp h
      unfold extSt at h1; orw_ [stγ_pack] at h1; exact h1
    dsimp only [Γ2, D', B', b'] at hB2 hB2_ext hBsm hBsm_ext hfb1
    onorm_c at hB2 hB2_ext hBsm hBsm_ext hfb1
    have hdk_b_ext := (hkr_b_ext.mp hB2_ext).mp hBsm_ext
    unfold KrCasesOK at hkr_lam
    have hklam2 := ((Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkr_lam)).mp hf2).mp hsm2
    unfold KrCase2OK at hklam2
    have hdk_lam := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hklam2)
    refine Thm.disjEH (by otype) (by otype) (by otype) hD1_1or2 ?_ ?_
    · -- `flevel D1 = 1`
      intro hD1
      olift_c henv; olift_c hD1s; olift_c hD1ns; olift_c hbD1; olift_c hsD1; olift_c hbB
      olift_c hD'fl; olift_c hB2; olift_c hB2_ext; olift_c hBsm_ext; olift_c hfb1; olift_c hdk_b_ext; olift_c hdk_lam
      olift_c hdcD; olift_c hdcb; olift_c hdc_lam; olift_c hval_lam; olift_c ihb
      onorm_c at hD1 ⊢
      dsimp only [D'] at hD'fl; onorm_c at hD'fl
      exact ev_lamDF_side_case2_d1 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        (by otype) (by otype) (by otype) (by otype)
        henv hD1s hD1ns hD1 hbD1 hsD1 hbB hD'fl hB2 hB2_ext hBsm_ext hfb1 hdk_b_ext hdk_lam
        hdcD hdcb hdc_lam hval_lam ihb
    · -- `flevel D1 = 2`
      intro hD2
      olift_c henv; olift_c hD1s; olift_c hD1ns; olift_c hbD1; olift_c hsD1; olift_c hbB
      olift_c hD'fl; olift_c hD'sm; olift_c hB2; olift_c hB2_ext; olift_c hBsm_ext; olift_c hfb1; olift_c hdk_b_ext; olift_c hdk_lam
      olift_c hdcD; olift_c hdcb; olift_c hdc_lam; olift_c hval_lam; olift_c ihb
      onorm_c at hD2 ⊢
      dsimp only [D'] at hD'fl hD'sm; onorm_c at hD'fl hD'sm
      exact ev_lamDF_side_case2_d2 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        (by otype) (by otype) (by otype) (by otype)
        henv hD1s hD1ns hD2 hbD1 hsD1 hbB hD'fl hD'sm hB2 hB2_ext hBsm_ext hfb1 hdk_b_ext hdk_lam
        hdcD hdcb hdc_lam hval_lam ihb
  · -- Case 4: `flevel (piE D' B') = 2 ∧ 0 < isLarge (piE D' B')`
    ointro_c hf2; ointro_c hlg2
    olift_c henv; olift_c henv; olift_c hD1s; olift_c hD1s; olift_c hD1ns; olift_c hD1ns
    olift_c hD'ge1; olift_c hD'ge1; olift_c hD'le2; olift_c hD'le2; olift_c hD1sm_γ; olift_c hD1sm_γ
    olift_c hbD1; olift_c hbD1; olift_c hsD1; olift_c hsD1; olift_c hD'sm; olift_c hD'sm
    olift_c hc4_pi; olift_c hc4_pi; olift_c hdcD; olift_c hdcD; olift_c hdcb; olift_c hdcb
    olift_c hdb_raw; olift_c hdb_raw; olift_c ihb; olift_c ihb; olift_c hf2
    dsimp only [D'] at hD'sm; onorm_c at hD'sm
    exact ev_lamDF_side_case4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      (by otype) (by otype) (by otype) (by otype)
      henv hD1s hD1ns hD'ge1 hD'le2 hD1sm_γ hbD1 hsD1 hD'sm ((hc4_pi.mp hf2).mp hlg2) hdcD hdcb hdb_raw ihb

theorem ev_rule_lamDF {Γ : List VExpr} {g u D1 D2 b1 b2 B : VExpr}
    (hg : Tm envM Γ g) (hu : Tm envM Γ u) (hD1 : Tm envM Γ D1) (hD2 : Tm envM Γ D2)
    (hb1 : Tm envM Γ b1) (hb2 : Tm envM Γ b2) (hB : Tm envM Γ B)
    (hdD : Thm envM Γ (BDeriv natT g D1 D2 (tagT 7 1 u)))
    (hdb : Thm envM Γ (BDeriv natT (S (pair D1 g)) b1 b2 B))
    (ihb : Thm envM Γ (evSoundP (S (pair D1 g)) b1 b2 B)) :
    Thm envM Γ (evSoundP g (tagT 7 4 (pair D1 b1)) (tagT 7 4 (pair D2 b2)) (tagT 7 5 (pair D1 B))) := by
  unfold evSoundP at ihb ⊢
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD
  olift_c hdb; olift_c hdb; olift_c hdb; olift_c hdb; olift_c hdb; olift_c hdb; olift_c hdb
  olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb
  let Γc := (fun {Γ} (_ : Thm envM Γ _) => Γ) henv
  have ev := unpackEvEnv (by otype : Tm envM Γc (.bvar 6)) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
  have hps1 := parSubT_lam (by otype : Tm envM Γc (.bvar 4)) (by otype : Tm envM Γc (.bvar 3))
    (by otype : Tm envM Γc D1.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm envM Γc b1.lift.lift.lift.lift.lift.lift.lift)
  have hps2 := parSubT_lam (by otype : Tm envM Γc (.bvar 4)) (by otype : Tm envM Γc (.bvar 3))
    (by otype : Tm envM Γc D2.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm envM Γc b2.lift.lift.lift.lift.lift.lift.lift)
  have hpsPi := parSubT_pi (by otype : Tm envM Γc (.bvar 4)) (by otype : Tm envM Γc (.bvar 3))
    (by otype : Tm envM Γc D1.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm envM Γc B.lift.lift.lift.lift.lift.lift.lift)
  unfold lamE at hps1 hps2; unfold piE at hpsPi
  have hdD1 := BDeriv.trans (by otype) (by otype) (by otype) (by otype) (by otype) hdD (BDeriv.symm (by otype) (by otype) (by otype) (by otype) hdD)
  have hdb1 := BDeriv.trans (by otype) (by otype) (by otype) (by otype) (by otype) hdb (BDeriv.symm (by otype) (by otype) (by otype) (by otype) hdb)
  have hdb2 := BDeriv.trans (by otype) (by otype) (by otype) (by otype) (by otype) (BDeriv.symm (by otype) (by otype) (by otype) (by otype) hdb) hdb
  have hd_lam1 := BDeriv.lamDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdD1 hdb1
  have hd_lam12b2 := BDeriv.lamDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdD1 hdb2
  have hd_lam12_b2 := BDeriv.lamDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdD hdb2
  have hd_lam21_b2 := BDeriv.symm (by otype) (by otype) (by otype) (by otype) hd_lam12_b2
  have hD_sorts := bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdD ev.ed.hcs
  have hD1s := Thm.conjE1 (by otype) (by otype) hD_sorts
  have hus := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hD_sorts)
  orw_ [sortsOKT_sort (by otype)] at hus
  have hD1ns := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hdD)
  have hfD := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm envM Γc (.bvar 5)) hdD ev.ed.hcs ev.ed.hfl
  have hfD_ty := hfD.2; orw_ [flevelT_sort_eq_succ (by otype) (by otype) hus] at hfD_ty
  have hD1_lev := (succ_inj (by otype) (by otype)).mp hfD_ty
  have hD1_1or2 : Thm envM Γc (flevelT D1.lift.lift.lift.lift.lift.lift.lift (.bvar 5) =ₒ lit 1 ∨ₒ flevelT D1.lift.lift.lift.lift.lift.lift.lift (.bvar 5) =ₒ lit 2) := by
    orw_ [hD1_lev]; exact levT_eq_one_or_two (by otype) hus
  have hwf_lam1 := small_ty_wf_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hd_lam1 (Thm.conjI (by otype) (by otype) ev.htf (Thm.conjI (by otype) (by otype) ev.hnbp ev.hest))
  have hbPi := Thm.conjE1 (by otype) (by otype) hwf_lam1
  have hsmPi := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwf_lam1)
  orw_ [hpsPi] at hbPi; orw_ [hpsPi] at hsmPi
  have hwf_D := small_ty_wf_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hdD (Thm.conjI (by otype) (by otype) ev.htf (Thm.conjI (by otype) (by otype) ev.hnbp ev.hest))
  have hsD1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwf_D))
  have hkr_D := Thm.conjE1 (by otype) (by otype) (kr_sound_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hdD1 (Thm.conjI (by otype) (by otype) ev.htf ev.hnbp))
  have hD1'_lev : Thm envM Γc (flevelT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ levT u.lift.lift.lift.lift.lift.lift.lift) := by
    orw_ [flevelT_parSubT_st ev.ed.hfv, hD1_lev]
  have hbD1 : Thm envM Γc (BaseTyOK (.bvar 6) (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) :=
    Thm.conjE1 (by otype) (by otype)
      (BaseTyOK_of_KrCases_sort (by otype) (by otype) (by otype) (by otype) (by otype) hus hD1'_lev hD1'_lev ev.ed.hch
        (by have hpsu := parSubT_sort (by otype : Tm envM Γc (.bvar 4)) (by otype : Tm envM Γc (.bvar 3)) (by otype : Tm envM Γc u.lift.lift.lift.lift.lift.lift.lift)
            unfold sortE at hpsu; orw_ [hpsu] at hkr_D; exact hkr_D))
  -- Extended environment `(domT D1' :: Δ, D1 :: g, ...)` for `hbB`, `hfl_b_B`, `hkr_b_ext`:
  have hD1_ge1 : Thm envM Γc (lit 1 ≤ₒ flevelT D1.lift.lift.lift.lift.lift.lift.lift (.bvar 5)) :=
    Thm.disjEH (by otype) (by otype) (by otype) hD1_1or2
      (fun h1 => by onorm_c at h1; orw_ [h1]; exact le_refl (litTy 1))
      (fun h2 => by onorm_c at h2; orw_ [h2]; exact lit_le (by decide : 1 ≤ 2))
  have hD1_le2 : Thm envM Γc (flevelT D1.lift.lift.lift.lift.lift.lift.lift (.bvar 5) ≤ₒ lit 2) :=
    Thm.disjEH (by otype) (by otype) (by otype) hD1_1or2
      (fun h1 => by onorm_c at h1; orw_ [h1]; exact lit_le (by decide : 1 ≤ 2))
      (fun h2 => by onorm_c at h2; orw_ [h2]; exact le_refl (litTy 2))
  have hdom_hyg : Thm envM Γc (HygieneT (domT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) =ₒ zero) := by
    have hfv := ev.ed.hfv; have hnsv := ev.ed.hnsv; have hch := ev.ed.hch
    dsimp only [Γc] at hD1_1or2 hfv hnsv hch hD1ns hbD1 ⊢
    refine Thm.disjEH (by otype) (by otype) (by otype) hD1_1or2
      (fun h1 => by
        onorm_c at h1 ⊢; olift_c hfv
        let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) h1
        have h1' : Thm envM Γ1 (flevelT (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3)) =ₒ lit 1) := by
          orw_ [flevelT_parSubT_st (θ := .bvar 5) (sh := .bvar 4) (γ := .bvar 6) (st := .bvar 3) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))]; exact h1
        unfold domT; orw_ [h1', lit_sub 1 1, ifzT_zero]; exact HygieneT_trueST)
      (fun h2 => by
        onorm_c at h2 ⊢; olift_c hfv; olift_c hnsv; olift_c hch; olift_c hD1ns; olift_c hbD1
        let Γ2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) h2
        have h2' : Thm envM Γ2 (flevelT (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3)) =ₒ lit 2) := by
          orw_ [flevelT_parSubT_st (θ := .bvar 5) (sh := .bvar 4) (γ := .bvar 6) (st := .bvar 3) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))]; exact h2
        have hsm' := isLargeT_zero_of_NoLargeSortT (by otype) (stγTy (by otype : Tm envM Γ2 (.bvar 3))) (NoLargeSortT_parSubT' (θ := .bvar 5) (sh := .bvar 4) hD1ns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp])))
        dsimp only [Γ2] at h2' hsm' ⊢
        unfold domT; orw_ [h2', lit_sub 2 1]; rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
        unfold BaseTyOK at hbD1
        have hex := ((Thm.conjE2 (by otype) (by otype) hbD1).mp h2').mp hsm'
        refine Thm.exEHT (by otype) (by otype) hex (fun _ hw => ?_)
        onorm_c at hw ⊢; olift_c hch; olift_c hch
        have hdk := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw)
        exact Thm.conjE1 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) hdk hch))
  have htf_ext := TypeEnvRelFull_ext_small_hyg (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    ev.htf hD1s hD1ns hD1_ge1 hD1_le2 hdom_hyg
  have hnbp_ext := EnvNonBasePos_ext_small (by otype) (by otype) (by otype) (by otype) (by otype) hD1ns ev.ed.hnsv ev.hnbp
  have hest_ext := EnvSmallTyOK_ext_small (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hbD1 hsD1 ev.hest
  have hwf_b := small_ty_wf_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hdb (Thm.conjI (by otype) (by otype) htf_ext (Thm.conjI (by otype) (by otype) hnbp_ext hest_ext))
  have hbB := Thm.conjE1 (by otype) (by otype) hwf_b
  have ed_ext := unpackEnv (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (Thm.conjI (by otype) (by otype) htf_ext hnbp_ext)
  have hfb := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype) hdb ed_ext.hcs ed_ext.hfl
  have hfl_b1_B : Thm envM Γc (S (flevelT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) b1.lift.lift.lift.lift.lift.lift.lift) (stγ (extSt (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))) =ₒ
      flevelT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift) (stγ (extSt (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))) := by
    orw_ [flevelT_parSubT_st ed_ext.hfv, flevelT_parSubT_st ed_ext.hfv, hfb.2]
  have hfl_b2_B : Thm envM Γc (S (flevelT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) b2.lift.lift.lift.lift.lift.lift.lift) (stγ (extSt (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))) =ₒ
      flevelT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift) (stγ (extSt (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))) := by
    orw_ [flevelT_parSubT_st ed_ext.hfv, flevelT_parSubT_st ed_ext.hfv, ← hfb.1, hfb.2]
  have hkr_b1_all := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype)
    (kr_sound_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      hdb1 (Thm.conjI (by otype) (by otype) htf_ext hnbp_ext)))
  have hkr_b2_all := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype)
    (kr_sound_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      hdb2 (Thm.conjI (by otype) (by otype) htf_ext hnbp_ext)))
  have mk_krb : ∀ {b' : VExpr} (hb' : Tm envM Γc b'),
      Thm envM Γc (KrCasesOK (S (pair (domT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) (.bvar 6)))
        b' b' (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)
        (extSt (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))) →
      Thm envM Γc (flevelT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift) (stγ (extSt (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))) =ₒ lit 2 →ₒ
        isLargeT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift) (stγ (extSt (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))) =ₒ zero →ₒ
        BDeriv natT (S (pair (domT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) (.bvar 6)))
          (krT b' (extSt (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))
          (krT b' (extSt (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))
          (krT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift) (extSt (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))) := fun hb' hk => by
    dsimp only [Γc] at hk ⊢; ointro_c hf2; ointro_c hsm; olift_c hk; olift_c hk; olift_c hf2
    unfold KrCasesOK at hk
    have h2 := ((Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk)).mp hf2).mp hsm
    unfold KrCase2OK at h2; exact Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h2)
  have hkr_lam1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype)
    (kr_sound_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      hd_lam1 (Thm.conjI (by otype) (by otype) ev.htf ev.hnbp)))
  have hkr_lam12b2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype)
    (kr_sound_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      hd_lam12b2 (Thm.conjI (by otype) (by otype) ev.htf ev.hnbp)))
  have hkr_lam21b2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype)
    (kr_sound_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      hd_lam21_b2 (Thm.conjI (by otype) (by otype) ev.htf ev.hnbp)))
  orw_ [hps1, hpsPi] at hkr_lam1
  orw_ [hpsPi] at hkr_lam12b2; orw_ [hpsPi] at hkr_lam21b2
  have hps_l1b2 := parSubT_lam (by otype : Tm envM Γc (.bvar 4)) (by otype : Tm envM Γc (.bvar 3))
    (by otype : Tm envM Γc D1.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm envM Γc b2.lift.lift.lift.lift.lift.lift.lift)
  unfold lamE at hps_l1b2
  orw_ [hps_l1b2] at hkr_lam12b2; orw_ [hps_l1b2] at hkr_lam21b2; orw_ [hps2] at hkr_lam21b2
  have hc4_pi : Thm envM Γc (flevelT (piE (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 2)) =ₒ lit 2 →ₒ
      zero <ₒ isLargeT (piE (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 2)) →ₒ
      Case4HeadT (piE (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)) =ₒ zero) := by
    have hcs := ev.ed.hcs; have hfl := ev.ed.hfl; have hc4 := ev.ed.hc4; have hfv := ev.ed.hfv; have hnsv := ev.ed.hnsv
    dsimp only [Γc] at hd_lam1 hpsPi hcs hfl hc4 hfv hnsv ⊢
    ointro_c hf2; ointro_c hlg
    olift_c hd_lam1; olift_c hd_lam1; olift_c hpsPi; olift_c hpsPi; olift_c hcs; olift_c hcs
    olift_c hfl; olift_c hfl; olift_c hc4; olift_c hc4; olift_c hfv; olift_c hfv
    olift_c hnsv; olift_c hnsv; olift_c hf2
    unfold piE at hf2 hlg ⊢
    orw_ [← hpsPi] at hf2; orw_ [← hpsPi] at hlg; orw_ [← hpsPi]
    orw_ [flevelT_parSubT_st (θ := .bvar 6) (sh := .bvar 5) (γ := .bvar 7) (st := .bvar 4) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hf2
    orw_ [isLargeT_parSubT_st (θ := .bvar 6) (sh := .bvar 5) (γ := .bvar 7) (st := .bvar 4) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])) (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hlg
    have hc4_0 := bdefeq_Case4HeadT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hd_lam1 hcs hfl hc4 hlg hf2
    exact Case4HeadT_parSubT' (θ := .bvar 6) (sh := .bvar 5) hc4_0 (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
  have ihb1 : Thm envM Γc (∀ₒ Δ', ∀ₒ γ', ∀ₒ θ', ∀ₒ sh', ∀ₒ st', ∀ₒ ρ',
      EvEnvRel Δ' (S (pair D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift g.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) γ' θ' sh' st' ρ' →ₒ
      EvCasesOK Δ' (parSubT θ' sh' b1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT θ' sh' B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) st'
        (subCodeT ρ' zero (litT b1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) := by
    dsimp only [Γc] at ihb ⊢
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c h'
    olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb
    have s0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihb
      (by otype : Tm envM _ (.bvar 6))) (by otype : Tm envM _ (.bvar 5))) (by otype : Tm envM _ (.bvar 4)))
      (by otype : Tm envM _ (.bvar 3))) (by otype : Tm envM _ (.bvar 2))) (by otype : Tm envM _ (.bvar 1))
    onorm_c at s0
    exact Thm.conjE1 (by otype) (by otype) (s0.mp h')
  have ihb2 : Thm envM Γc (∀ₒ Δ', ∀ₒ γ', ∀ₒ θ', ∀ₒ sh', ∀ₒ st', ∀ₒ ρ',
      EvEnvRel Δ' (S (pair D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift g.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) γ' θ' sh' st' ρ' →ₒ
      EvCasesOK Δ' (parSubT θ' sh' b2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT θ' sh' B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) st'
        (subCodeT ρ' zero (litT b2.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) := by
    dsimp only [Γc] at ihb ⊢
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c h'
    olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb
    have s0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihb
      (by otype : Tm envM _ (.bvar 6))) (by otype : Tm envM _ (.bvar 5))) (by otype : Tm envM _ (.bvar 4)))
      (by otype : Tm envM _ (.bvar 3))) (by otype : Tm envM _ (.bvar 2))) (by otype : Tm envM _ (.bvar 1))
    onorm_c at s0
    exact Thm.conjE2 (by otype) (by otype) (s0.mp h')
  have hΔc : Tm envM Γc (.bvar 6) := by otype
  have hρc : Tm envM Γc (.bvar 1) := by otype
  have hD1c : Tm envM Γc D1.lift.lift.lift.lift.lift.lift.lift := by otype
  have hD2c : Tm envM Γc D2.lift.lift.lift.lift.lift.lift.lift := by otype
  have hb1c : Tm envM Γc b1.lift.lift.lift.lift.lift.lift.lift := by otype
  have hb2c : Tm envM Γc b2.lift.lift.lift.lift.lift.lift.lift := by otype
  have hres1_lam := ev_lamDF_side (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hD1c hD1c hb1c (by otype) henv hD1s hD1ns hD1_1or2 hbD1 hsD1 hbB hkr_lam1 hc4_pi hfl_b1_B (mk_krb (by otype) hkr_b1_all) hdb1 ihb1
  have hres2_lam := ev_lamDF_side (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hD1c hD2c hb2c (by otype) henv hD1s hD1ns hD1_1or2 hbD1 hsD1 hbB hkr_lam12b2 hc4_pi hfl_b2_B (mk_krb (by otype) hkr_b2_all) hdb2 ihb2
  have hd_l1 := BDeriv_lamTT_defeq hΔc (by otype) (by otype) (by otype) (by otype)
    (BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy hD1c) ev.hnc (BDeriv_litT_ty hΔc hD1c))
    (BDeriv_subCodeT_ty hΔc hρc (litTy 1) (litTTy hb1c) ev.hnc (BDeriv_litT_ty hΔc hb1c))
  have hd_l2 := BDeriv_lamTT_defeq hΔc (by otype) (by otype) (by otype) (by otype)
    (BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy hD2c) ev.hnc (BDeriv_litT_ty hΔc hD2c))
    (BDeriv_subCodeT_ty hΔc hρc (litTy 1) (litTTy hb2c) ev.hnc (BDeriv_litT_ty hΔc hb2c))
  have hd_sub1 := BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy (lamETy hD1c hb1c)) ev.hnc (BDeriv_litT_ty hΔc (lamETy hD1c hb1c))
  have hd_sub2 := BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy (lamETy hD2c hb2c)) ev.hnc (BDeriv_litT_ty hΔc (lamETy hD2c hb2c))
  have heq_l1 := BInhabT_subCodeT_lam hΔc hρc hD1c hb1c Obj.zeroTy ev.hnc
  unfold lamE at heq_l1; rw [show S zero = lit 1 from rfl] at heq_l1
  have heq_l2 := BInhabT_subCodeT_lam hΔc hρc hD2c hb2c Obj.zeroTy ev.hnc
  unfold lamE at heq_l2; rw [show S zero = lit 1 from rfl] at heq_l2
  have hsub1 := BInhabT_EvalSub_eqN hΔc (by otype) (by otype) hd_sub1 hd_l1 heq_l1
  have hsub2 := BInhabT_EvalSub_eqN hΔc (by otype) (by otype) hd_sub2 hd_l2 heq_l2
  have hres1 := BInhabT_EvalSub_EvCasesOK hΔc (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hbPi hc4_pi hkr_lam1 hd_sub1 hd_l1 hsub1 hres1_lam
  have hres2 := BInhabT_EvalSub_EvCasesOK hΔc (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hbPi hc4_pi hkr_lam21b2 hd_sub2 hd_l2 hsub2 hres2_lam
  orw_ [hps1, hps2, hpsPi]
  exact Thm.conjI (by otype) (by otype) hres1 hres2

/-! #### 3.9 `beta` and `eta` -/

theorem BInhabT_EqNT_appTT_congr {Γ : List VExpr} {Δ f1 f2 a1 a2 : VExpr}
    (hΔ : Tm envM Γ Δ) (hf1 : Tm envM Γ f1) (hf2 : Tm envM Γ f2) (ha1 : Tm envM Γ a1) (ha2 : Tm envM Γ a2)
    (hdf1 : Thm envM Γ (BDeriv natT Δ f1 f1 natCode)) (hdf2 : Thm envM Γ (BDeriv natT Δ f2 f2 natCode))
    (hda1 : Thm envM Γ (BDeriv natT Δ a1 a1 natCode)) (hda2 : Thm envM Γ (BDeriv natT Δ a2 a2 natCode))
    (hf : Thm envM Γ (BInhabT Δ (EqNT f1 f2))) (ha : Thm envM Γ (BInhabT Δ (EqNT a1 a2))) :
    Thm envM Γ (BInhabT Δ (EqNT (appTT f1 a1) (appTT f2 a2))) := by
  have hcl : Thm envM [] (allN 4 (Obj.imp (EqN (.bvar 3) (.bvar 2))
      (Obj.imp (EqN (.bvar 1) (.bvar 0))
        (EqN (EvalPR.appT (.bvar 3) (.bvar 1)) (EvalPR.appT (.bvar 2) (.bvar 0)))))) := by
    refine Thm.allI (Thm.allI (Thm.allI (Thm.allI (Thm.introH (EqNTy (by otype) (by otype)) fun h1 => ?_))))
    refine (Thm.introH (Q := EqN (EvalPR.appT (.bvar 4) (.bvar 2)) (EvalPR.appT (.bvar 3) (.bvar 1)))
      (EqNTy (by otype : Tm envM _ (.bvar 2)) (by otype : Tm envM _ (.bvar 1))) fun h2 => ?_).cast (by simp only [VExpr.lift, obj_simp])
    have h1' : Thm envM _ ((.bvar 5) =ₒ (.bvar 4)) := (h1.weak (A := (.bvar 2) =ₒ (.bvar 1))).cast (by simp only [VExpr.lift, obj_simp])
    have h2' : Thm envM _ ((.bvar 3) =ₒ (.bvar 2)) := h2.cast (by simp only [VExpr.lift, obj_simp])
    let Γc := (fun {Γ} (_ : Thm envM Γ _) => Γ) h2'
    have hres : Thm envM Γc (EvalPR.appT (.bvar 5) (.bvar 3) =ₒ EvalPR.appT (.bvar 4) (.bvar 2)) := by
      orw_ [h1', h2']
    exact hres.cast (by simp only [VExpr.lift, obj_simp])
  have has : Tms envM Γ [f1, f2, a1, a2] := .cons hf1 (.cons hf2 (.cons ha1 (.cons ha2 .nil)))
  have hl := BInhabT_closed_allN (as := [f1, f2, a1, a2]) hcl hΔ has rfl
    (fun i hi => by match i with | 0 => exact hdf1 | 1 => exact hdf2 | 2 => exact hda1 | 3 => exact hda2)
  have heq : Thm envM Γ (instArgsT [f1, f2, a1, a2] (numT (encExpr (Obj.imp (EqN (.bvar 3) (.bvar 2))
      (Obj.imp (EqN (.bvar 1) (.bvar 0))
        (EqN (EvalPR.appT (.bvar 3) (.bvar 1)) (EvalPR.appT (.bvar 2) (.bvar 0))))))) =ₒ
      impE (EqNT f1 f2) (impE (EqNT a1 a2) (EqNT (appTT f1 a1) (appTT f2 a2)))) := by
    orw_ [← impE_numT, ← impE_numT, ← EqNT_numT, ← EqNT_numT, ← EqNT_numT, ← appTT_numT, ← appTT_numT,
      numT_bvarE_lit 3, numT_bvarE_lit 2, numT_bvarE_lit 1, numT_bvarE_lit 0,
      instArgsT_impE _ has, instArgsT_impE _ has,
      instArgsT_EqNT _ has, instArgsT_EqNT _ has, instArgsT_EqNT _ has,
      instArgsT_appTT _ has, instArgsT_appTT _ has,
      instArgsT_bvarE_val _ has 3 f1, instArgsT_bvarE_val _ has 2 f2,
      instArgsT_bvarE_val _ has 1 a1, instArgsT_bvarE_val0 _ has a2]
  have h1 := BInhabT_mp hΔ (by otype) (by otype) (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) heq hl) hf
  exact BInhabT_mp hΔ (by otype) (by otype) h1 ha

private theorem ev_beta_envB {Γ : List VExpr} {Δ g γ θ sh st ρ D a : VExpr}
    (hΔ : Tm envM Γ Δ) (hg : Tm envM Γ g) (hγ : Tm envM Γ γ) (hθ : Tm envM Γ θ)
    (hsh : Tm envM Γ sh) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ)
    (hD : Tm envM Γ D) (ha : Tm envM Γ a)
    (henv : Thm envM Γ (EvEnvRel Δ g γ θ sh st ρ))
    (hda : Thm envM Γ (BDeriv natT g a a D))
    (heva : Thm envM Γ (EvCasesOK Δ (parSubT θ sh a) (parSubT θ sh D) st (subCodeT ρ zero (litT a)))) :
    Thm envM Γ (EvEnvRel Δ (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair (parSubT θ sh a) θ)) sh st (S (pair (subCodeT ρ zero (litT a)) ρ))) := by
  have ev := unpackEvEnv hΔ hg hγ hθ hsh hst hρ henv
  have hkr_env := Thm.conjI (by otype) (by otype) ev.htf ev.hnbp
  have hwf_env := Thm.conjI (by otype) (by otype) ev.htf (Thm.conjI (by otype) (by otype) ev.hnbp ev.hest)
  have hkra_all := kr_sound_obj hg ha ha hD hΔ hγ hθ hsh hst hda hkr_env
  have hoka := Thm.conjE1 (by otype) (by otype) hkra_all
  have hnbpa := Thm.conjE2 (by otype) (by otype) hkra_all
  have hwfa := small_ty_wf_obj hg ha ha hD hΔ hγ hθ hsh hst hda hwf_env
  have hbD := Thm.conjE1 (by otype) (by otype) hwfa
  have hsD := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwfa)
  have hsm_a := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwfa))
  have hDs := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
    (bdefeq_sorts_ok_nat hg ha ha hD hda ev.ed.hcs))
  have hfa := bdefeq_flevel_nat hg ha ha hD hγ hda ev.ed.hcs ev.ed.hfl
  have hDge1 : Thm envM Γ (lit 1 ≤ₒ flevelT D γ) := by
    orw_ [← hfa.2]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
  have hDle3 := bdefeq_flevel_le3_nat hg ha ha hD hγ hda ev.ed.hcs ev.ed.hfl ev.ed.hle3
  have ha'ns := NoLargeSortT_parSubT'
    (Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat hg ha ha hD hda)) ev.ed.hnsv
  have hfla_sub : Thm envM Γ (flevelT (parSubT θ sh a) (stγ st) =ₒ sub (flevelT D γ) (lit 1)) := by
    orw_ [flevelT_parSubT_st ev.ed.hfv, ← hfa.2, sub_one_succ]
  have hcs := ev.ed.hcs; have hfl := ev.ed.hfl; have hle3 := ev.ed.hle3; have hc3 := ev.ed.hc3
  have hc4 := ev.ed.hc4; have hsn := ev.ed.hsn
  have hdca := BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy (litTTy ha) ev.hnc (BDeriv_litT_ty hΔ ha)
  exact EvEnvRel_beta_cons hΔ hg hγ hθ hsh hst hρ hD (parSubTTy hθ hsh ha) (subCodeTTy hρ Obj.zeroTy (litTTy ha)) henv hDs hDge1 hDle3
    (by ointro_c hf3; olift_c hda; olift_c hcs; olift_c hfl; olift_c hc3
        exact bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hda hcs hfl hc3 hf3)
    (by ointro_c hlg; ointro_c hf2
        olift_c hda; olift_c hda; olift_c hcs; olift_c hcs; olift_c hfl; olift_c hfl
        olift_c hc4; olift_c hc4; olift_c hlg
        exact bdefeq_Case4HeadT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hda hcs hfl hc4 hlg hf2)
    (by ointro_c hsm
        olift_c hda; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn
        exact bdefeq_small_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hda hcs hfl hle3 hc3 hc4 hsn hsm)
    hbD hsD ha'ns hfla_sub hoka
    (by have htf := ev.htf; have hnbp := ev.hnbp
        ointro_c hc4d; olift_c hda; olift_c htf; olift_c hnbp
        let Γd := (fun {Γ} (_ : Thm envM Γ _) => Γ) hc4d
        have hΔd : Tm envM Γd Δ.lift := by otype
        have hgd : Tm envM Γd g.lift := by otype
        have hγd : Tm envM Γd γ.lift := by otype
        have hθd : Tm envM Γd θ.lift := by otype
        have hshd : Tm envM Γd sh.lift := by otype
        have hstd : Tm envM Γd st.lift := by otype
        have hDd : Tm envM Γd D.lift := by otype
        have had : Tm envM Γd a.lift := by otype
        have hfl_lg := Case4HeadT_flevel2_isLarge_pos hDd hγd hc4d
        have hed' := unpackEnv hΔd hgd hγd hθd hshd hstd (Thm.conjI (by otype) (by otype) htf hnbp)
        exact Thm.conjE1 (by otype) (by otype) (bdefeq_Case4_flevel1_lift hΔd hgd hγd hθd hshd hstd had had hDd
          hed' hda (Thm.conjE1 (by otype) (by otype) hfl_lg) (Thm.conjE2 (by otype) (by otype) hfl_lg)))
    (by unfold Case4NonBasePos at hnbpa
        ointro_c hf2; ointro_c hlg; olift_c hnbpa; olift_c hnbpa; olift_c hf2
        have hr := (hnbpa.mp hf2).mp hlg
        refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjE2 (by otype) (by otype) hr)
        have hp := Thm.conjE1 (by otype) (by otype) hr
        ointro_c hcb; olift_c hp; exact Thm.conjE1 (by otype) (by otype) (hp.mp hcb))
    hsm_a hdca heva

theorem ev_rule_beta {Γ : List VExpr} {g D b B a : VExpr}
    (hg : Tm envM Γ g) (hD : Tm envM Γ D) (hb : Tm envM Γ b) (hB : Tm envM Γ B) (ha : Tm envM Γ a)
    (hdb : Thm envM Γ (BDeriv natT (S (pair D g)) b b B))
    (hda : Thm envM Γ (BDeriv natT g a a D))
    (ihb : Thm envM Γ (evSoundP (S (pair D g)) b b B))
    (iha : Thm envM Γ (evSoundP g a a D)) :
    Thm envM Γ (evSoundP g (tagT 7 3 (pair (tagT 7 4 (pair D b)) a)) (instT b a zero) (instT B a zero)) := by
  unfold evSoundP at ihb iha ⊢
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hdb; olift_c hdb; olift_c hdb; olift_c hdb; olift_c hdb; olift_c hdb; olift_c hdb
  olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda
  olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb
  olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha
  let Γc := (fun {Γ} (_ : Thm envM Γ _) => Γ) henv
  have hΔc : Tm envM Γc (.bvar 6) := by otype
  have hγc : Tm envM Γc (.bvar 5) := by otype
  have hθc : Tm envM Γc (.bvar 4) := by otype
  have hshc : Tm envM Γc (.bvar 3) := by otype
  have hstc : Tm envM Γc (.bvar 2) := by otype
  have hρc : Tm envM Γc (.bvar 1) := by otype
  have hgc : Tm envM Γc g.lift.lift.lift.lift.lift.lift.lift := by otype
  have hDc : Tm envM Γc D.lift.lift.lift.lift.lift.lift.lift := by otype
  have hbc : Tm envM Γc b.lift.lift.lift.lift.lift.lift.lift := by otype
  have hBc : Tm envM Γc B.lift.lift.lift.lift.lift.lift.lift := by otype
  have hac : Tm envM Γc a.lift.lift.lift.lift.lift.lift.lift := by otype
  have ev := unpackEvEnv hΔc hgc hγc hθc hshc hstc hρc henv
  have sa0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE iha
    hΔc) hγc) hθc) hshc) hstc) hρc
  onorm_c at sa0
  have sa := sa0.mp henv
  have heva := Thm.conjE1 (by otype) (by otype) sa
  have hkr_env := Thm.conjI (by otype) (by otype) ev.htf ev.hnbp
  have hwf_env := Thm.conjI (by otype) (by otype) ev.htf (Thm.conjI (by otype) (by otype) ev.hnbp ev.hest)
  have hcs := ev.ed.hcs; have hfl := ev.ed.hfl; have hc4 := ev.ed.hc4
  have hca_tm : Tm envM Γc (subCodeT (.bvar 1) zero (litT a.lift.lift.lift.lift.lift.lift.lift)) :=
    subCodeTTy hρc Obj.zeroTy (litTTy hac)
  have hdca := BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy hac) ev.hnc (BDeriv_litT_ty hΔc hac)
  have henvB := ev_beta_envB hΔc hgc hγc hθc hshc hstc hρc hDc hac henv hda heva
  have sb0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihb
    hΔc) (by otype : Tm envM Γc (S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift.lift (.bvar 5)) (lit 1)) (.bvar 5)))))
    (by otype : Tm envM Γc (S (pair (parSubT (.bvar 4) (.bvar 3) a.lift.lift.lift.lift.lift.lift.lift) (.bvar 4)))))
    hshc) hstc)
    (by otype : Tm envM Γc (S (pair (subCodeT (.bvar 1) zero (litT a.lift.lift.lift.lift.lift.lift.lift)) (.bvar 1))))
  onorm_c at sb0
  have sb := sb0.mp henvB
  have hev_inst := Thm.conjE1 (by otype) (by otype) sb
  orw_ [subCodeT_cons hca_tm hρc Obj.zeroTy (litTTy hbc)] at hev_inst
  rw [show S zero = lit 1 from rfl] at hev_inst
  have hps_b := parSubT_inst0_zero hac hθc hshc hbc
  have hps_B := parSubT_inst0_zero hac hθc hshc hBc
  orw_ [← hps_b, ← hps_B] at hev_inst
  -- Derive `BDeriv.beta` to obtain `BaseTyOK`, `Case4HeadT`, and `KrCasesOK` for LHS and RHS
  have hinst_ba : Tm envM Γc (instT b.lift.lift.lift.lift.lift.lift.lift a.lift.lift.lift.lift.lift.lift.lift zero) := instTTy hbc hac Obj.zeroTy
  have hinst_Ba : Tm envM Γc (instT B.lift.lift.lift.lift.lift.lift.lift a.lift.lift.lift.lift.lift.lift.lift zero) := instTTy hBc hac Obj.zeroTy
  have hlam_Db : Tm envM Γc (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift b.lift.lift.lift.lift.lift.lift.lift)) := lamETy hDc hbc
  have happ_lba : Tm envM Γc (tagT 7 3 (pair (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift b.lift.lift.lift.lift.lift.lift.lift)) a.lift.lift.lift.lift.lift.lift.lift)) := appETy hlam_Db hac
  have hps_inst_ba : Tm envM Γc (parSubT (.bvar 4) (.bvar 3) (instT b.lift.lift.lift.lift.lift.lift.lift a.lift.lift.lift.lift.lift.lift.lift zero)) :=
    parSubTTy hθc hshc hinst_ba
  have hps_inst_Ba : Tm envM Γc (parSubT (.bvar 4) (.bvar 3) (instT B.lift.lift.lift.lift.lift.lift.lift a.lift.lift.lift.lift.lift.lift.lift zero)) :=
    parSubTTy hθc hshc hinst_Ba
  have hps_app_lba : Tm envM Γc (parSubT (.bvar 4) (.bvar 3) (tagT 7 3 (pair (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift b.lift.lift.lift.lift.lift.lift.lift)) a.lift.lift.lift.lift.lift.lift.lift))) :=
    parSubTTy hθc hshc happ_lba
  have hd_beta := BDeriv.beta hgc hDc hbc hBc hac hdb hda
  have hd_rhs := BDeriv.trans hgc hinst_ba happ_lba hinst_ba hinst_Ba
    (BDeriv.symm hgc hinst_ba happ_lba hinst_Ba hd_beta) hd_beta
  have hwf_beta := small_ty_wf_obj hgc happ_lba hinst_ba hinst_Ba hΔc hγc hθc hshc hstc hd_beta hwf_env
  have hbInst := Thm.conjE1 (by otype) (by otype) hwf_beta
  have hkr_beta := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype)
    (kr_sound_obj hgc happ_lba hinst_ba hinst_Ba hΔc hγc hθc hshc hstc hd_beta hkr_env))
  have hkr_rhs := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype)
    (kr_sound_obj hgc hinst_ba hinst_ba hinst_Ba hΔc hγc hθc hshc hstc hd_rhs hkr_env))
  have hc4_inst : Thm envM Γc (flevelT (parSubT (.bvar 4) (.bvar 3) (instT B.lift.lift.lift.lift.lift.lift.lift a.lift.lift.lift.lift.lift.lift.lift zero)) (stγ (.bvar 2)) =ₒ lit 2 →ₒ
      zero <ₒ isLargeT (parSubT (.bvar 4) (.bvar 3) (instT B.lift.lift.lift.lift.lift.lift.lift a.lift.lift.lift.lift.lift.lift.lift zero)) (stγ (.bvar 2)) →ₒ
      Case4HeadT (parSubT (.bvar 4) (.bvar 3) (instT B.lift.lift.lift.lift.lift.lift.lift a.lift.lift.lift.lift.lift.lift.lift zero)) =ₒ zero) := by
    have hfv := ev.ed.hfv; have hnsv := ev.ed.hnsv
    dsimp only [Γc] at hd_beta hcs hfl hc4 hfv hnsv ⊢
    ointro_c hf2; ointro_c hlg
    olift_c hd_beta; olift_c hd_beta; olift_c hcs; olift_c hcs
    olift_c hfl; olift_c hfl; olift_c hc4; olift_c hc4
    olift_c hfv; olift_c hfv; olift_c hnsv; olift_c hnsv; olift_c hf2
    orw_ [flevelT_parSubT_st (θ := .bvar 6) (sh := .bvar 5) (γ := .bvar 7) (st := .bvar 4) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hf2
    orw_ [isLargeT_parSubT_st (θ := .bvar 6) (sh := .bvar 5) (γ := .bvar 7) (st := .bvar 4) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])) (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hlg
    exact Case4HeadT_parSubT' (θ := .bvar 6) (sh := .bvar 5)
      (bdefeq_Case4HeadT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hd_beta hcs hfl hc4 hlg hf2)
      (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
  -- Common natCode derivations and pre-bound term witnesses
  have hc_b1_tm : Tm envM Γc (subCodeT (.bvar 1) (lit 1) (litT b.lift.lift.lift.lift.lift.lift.lift)) :=
    subCodeTTy hρc (litTy 1) (litTTy hbc)
  have hc_D0_tm : Tm envM Γc (subCodeT (.bvar 1) zero (litT D.lift.lift.lift.lift.lift.lift.lift)) :=
    subCodeTTy hρc Obj.zeroTy (litTTy hDc)
  have hc_inst_tm : Tm envM Γc (instTT (subCodeT (.bvar 1) (lit 1) (litT b.lift.lift.lift.lift.lift.lift.lift))
      (subCodeT (.bvar 1) zero (litT a.lift.lift.lift.lift.lift.lift.lift)) (litT zero)) :=
    instTTTy hc_b1_tm hca_tm (litTTy Obj.zeroTy)
  have hc_rhs_tm : Tm envM Γc (subCodeT (.bvar 1) zero (litT (instT b.lift.lift.lift.lift.lift.lift.lift a.lift.lift.lift.lift.lift.lift.lift zero))) :=
    subCodeTTy hρc Obj.zeroTy (litTTy hinst_ba)
  have hc_lhs_tm : Tm envM Γc (subCodeT (.bvar 1) zero (litT (tagT 7 3 (pair (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift b.lift.lift.lift.lift.lift.lift.lift)) a.lift.lift.lift.lift.lift.lift.lift)))) :=
    subCodeTTy hρc Obj.zeroTy (litTTy happ_lba)
  have hc_lam_sub_tm : Tm envM Γc (subCodeT (.bvar 1) zero (litT (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift b.lift.lift.lift.lift.lift.lift.lift)))) :=
    subCodeTTy hρc Obj.zeroTy (litTTy hlam_Db)
  have hc_lam_tm : Tm envM Γc (lamTT (subCodeT (.bvar 1) zero (litT D.lift.lift.lift.lift.lift.lift.lift))
      (subCodeT (.bvar 1) (lit 1) (litT b.lift.lift.lift.lift.lift.lift.lift))) :=
    lamTTTy hc_D0_tm hc_b1_tm
  have hc_app_sub_tm : Tm envM Γc (appTT (subCodeT (.bvar 1) zero (litT (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift b.lift.lift.lift.lift.lift.lift.lift))))
      (subCodeT (.bvar 1) zero (litT a.lift.lift.lift.lift.lift.lift.lift))) :=
    appTTTy hc_lam_sub_tm hca_tm
  have hc_app_lam_tm : Tm envM Γc (appTT (lamTT (subCodeT (.bvar 1) zero (litT D.lift.lift.lift.lift.lift.lift.lift))
      (subCodeT (.bvar 1) (lit 1) (litT b.lift.lift.lift.lift.lift.lift.lift)))
      (subCodeT (.bvar 1) zero (litT a.lift.lift.lift.lift.lift.lift.lift))) :=
    appTTTy hc_lam_tm hca_tm
  have hdc_b1 := BDeriv_subCodeT_ty hΔc hρc (litTy 1) (litTTy hbc) ev.hnc (BDeriv_litT_ty hΔc hbc)
  have hdc_D0 := BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy hDc) ev.hnc (BDeriv_litT_ty hΔc hDc)
  have hdc_inst := BDeriv_instTT_defeq hΔc hc_b1_tm hc_b1_tm hca_tm hca_tm (litTTy Obj.zeroTy) (litTTy Obj.zeroTy)
    hdc_b1 hdca (BDeriv_litT_ty hΔc Obj.zeroTy)
  have hdc_rhs := BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy hinst_ba) ev.hnc (BDeriv_litT_ty hΔc hinst_ba)
  have hdc_lhs := BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy happ_lba) ev.hnc (BDeriv_litT_ty hΔc happ_lba)
  have hdc_lam_sub := BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy hlam_Db) ev.hnc (BDeriv_litT_ty hΔc hlam_Db)
  have hdc_lam := BDeriv_lamTT_defeq hΔc hc_D0_tm hc_D0_tm hc_b1_tm hc_b1_tm hdc_D0 hdc_b1
  -- Side 2 (RHS): `subCodeT ρ 0 (litT (instT b a 0)) = instTT (subCodeT ρ 1 (litT b)) ca (litT 0)`
  have heq_rhs := BInhabT_subCodeT_inst0 hΔc hρc hbc hac Obj.zeroTy ev.hnc
  rw [show S zero = lit 1 from rfl] at heq_rhs
  have hsub_rhs := BInhabT_EvalSub_eqN hΔc hc_rhs_tm hc_inst_tm hdc_rhs hdc_inst heq_rhs
  have hres2 := BInhabT_EvalSub_EvCasesOK hΔc hps_inst_ba hps_inst_ba hps_inst_Ba hstc hc_rhs_tm hc_inst_tm
    hbInst hc4_inst hkr_rhs hdc_rhs hdc_inst hsub_rhs hev_inst
  -- Side 1 (LHS): `subCodeT ρ 0 (litT (appE (lamE D b) a)) = appTT (subCodeT ρ 0 (litT (lamE D b))) ca ≤ appTT (lamTT ...) ca ≤ instTT ...`
  have heq_app := BInhabT_subCodeT_app hΔc hρc hlam_Db hac Obj.zeroTy ev.hnc
  unfold appE at heq_app
  have hd_app_sub := BDeriv_appTT_defeq hΔc hc_lam_sub_tm hc_lam_sub_tm hca_tm hca_tm hdc_lam_sub hdca
  have hd_app_lam := BDeriv_appTT_defeq hΔc hc_lam_tm hc_lam_tm hca_tm hca_tm hdc_lam hdca
  have hsub1 := BInhabT_EvalSub_eqN hΔc hc_lhs_tm hc_app_sub_tm hdc_lhs hd_app_sub heq_app
  have heq_lam := BInhabT_subCodeT_lam hΔc hρc hDc hbc Obj.zeroTy ev.hnc
  unfold lamE at heq_lam; rw [show S zero = lit 1 from rfl] at heq_lam
  have hsub2 := BInhabT_EvalSub_app_left hΔc hc_lam_sub_tm hc_lam_tm hca_tm hdc_lam_sub hdc_lam hdca
    (BInhabT_EvalSub_eqN hΔc hc_lam_sub_tm hc_lam_tm hdc_lam_sub hdc_lam heq_lam)
  have hsub3 := BInhabT_EvalSub_beta_bw hΔc hc_D0_tm hc_b1_tm hca_tm hdc_D0 hdc_b1 hdca
  have hsub_lhs := BInhabT_EvalSub_trans hΔc hc_lhs_tm hc_app_lam_tm hc_inst_tm
    hdc_lhs hd_app_lam hdc_inst
    (BInhabT_EvalSub_trans hΔc hc_lhs_tm hc_app_sub_tm hc_app_lam_tm
      hdc_lhs hd_app_sub hd_app_lam hsub1 hsub2) hsub3
  have hres1 := BInhabT_EvalSub_EvCasesOK hΔc hps_app_lba hps_inst_ba hps_inst_Ba hstc hc_lhs_tm hc_inst_tm
    hbInst hc4_inst hkr_beta hdc_lhs hdc_inst hsub_lhs hev_inst
  exact Thm.conjI (by otype) (by otype) hres1 hres2

/-- Universal target-code `EvalSub` for eta-expansion applied to any `natCode` argument `a`:
`appTT (subCodeT ρ 0 (litT (lamE D (appE (liftT 1 e 0) zero)))) a ≤_EvalSub appTT (subCodeT ρ 0 (litT e)) a`. -/
private theorem BInhabT_EvalSub_eta_app {Γ : List VExpr} {Δ ρ D e a : VExpr}
    (hΔ : Tm envM Γ Δ) (hρ : Tm envM Γ ρ) (hD : Tm envM Γ D) (he : Tm envM Γ e) (ha : Tm envM Γ a)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ))
    (hda : Thm envM Γ (BDeriv natT Δ a a natCode)) :
    Thm envM Γ (BInhabT Δ (EvalSubT
      (appTT (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))))) a)
      (appTT (subCodeT ρ zero (litT e)) a))) := by
  let cD := subCodeT ρ zero (litT D)
  let b_eta := tagT 7 3 (pair (liftT (lit 1) e zero) zero)
  let cb := subCodeT ρ (lit 1) (litT b_eta)
  let c_eta := subCodeT ρ zero (litT (tagT 7 4 (pair D b_eta)))
  let ce := subCodeT ρ zero (litT e)
  have hb_eta : Tm envM Γ b_eta := by dsimp only [b_eta]; otype
  have hcD : Tm envM Γ cD := subCodeTTy hρ Obj.zeroTy (litTTy hD)
  have hcb : Tm envM Γ cb := subCodeTTy hρ (litTy 1) (litTTy hb_eta)
  have hlam_code : Tm envM Γ (tagT 7 4 (pair D b_eta)) := by otype
  have hc_eta : Tm envM Γ c_eta := subCodeTTy hρ Obj.zeroTy (litTTy hlam_code)
  have hce : Tm envM Γ ce := subCodeTTy hρ Obj.zeroTy (litTTy he)
  have hlamTT : Tm envM Γ (lamTT cD cb) := lamTTTy hcD hcb
  have hinstTT : Tm envM Γ (instTT cb a (litT zero)) := instTTTy hcb ha (litTTy Obj.zeroTy)
  have hρa : Tm envM Γ (S (pair a ρ)) := STy (pairTy ha hρ)
  have hs1 : Tm envM Γ (subCodeT (S (pair a ρ)) zero (litT (liftT (lit 1) e zero))) :=
    subCodeTTy hρa Obj.zeroTy (litTTy (liftTTy (litTy 1) he Obj.zeroTy))
  have hs2 : Tm envM Γ (subCodeT (S (pair a ρ)) zero (litT zero)) :=
    subCodeTTy hρa Obj.zeroTy (litTTy Obj.zeroTy)
  have hdc_eta := BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy (litTTy hlam_code) hnc (BDeriv_litT_ty hΔ hlam_code)
  have hdcD := BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy (litTTy hD) hnc (BDeriv_litT_ty hΔ hD)
  have hdcb := BDeriv_subCodeT_ty hΔ hρ (litTy 1) (litTTy hb_eta) hnc (BDeriv_litT_ty hΔ hb_eta)
  have hdce := BDeriv_subCodeT_ty hΔ hρ Obj.zeroTy (litTTy he) hnc (BDeriv_litT_ty hΔ he)
  have hdlam := BDeriv_lamTT_defeq hΔ hcD hcD hcb hcb hdcD hdcb
  have heq_lam := BInhabT_subCodeT_lam hΔ hρ hD hb_eta Obj.zeroTy hnc
  unfold lamE at heq_lam; rw [show S zero = lit 1 from rfl] at heq_lam
  have hsub1 := BInhabT_EvalSub_app_left hΔ hc_eta hlamTT ha hdc_eta hdlam hda
    (BInhabT_EvalSub_eqN hΔ hc_eta hlamTT hdc_eta hdlam heq_lam)
  have hsub2 := BInhabT_EvalSub_beta_bw hΔ hcD hcb ha hdcD hdcb hda
  have hdinst := BDeriv_instTT_defeq hΔ hcb hcb ha ha (litTTy Obj.zeroTy) (litTTy Obj.zeroTy) hdcb hda (BDeriv_litT_ty hΔ Obj.zeroTy)
  -- `instTT cb a (litT 0) = subCodeT (S (pair a ρ)) 0 (litT b_eta) = appTT (subCodeT (S (pair a ρ)) 0 (litT (liftT 1 e 0))) (subCodeT (S (pair a ρ)) 0 (litT 0))`
  have hcons := subCodeT_cons ha hρ Obj.zeroTy (litTTy hb_eta)
  rw [show S zero = lit 1 from rfl] at hcons
  have hnc_a := CtxNatCodeT_cons hΔ ha hρ hda hnc
  have heq_app := BInhabT_subCodeT_app hΔ hρa (liftTTy (litTy 1) he Obj.zeroTy) Obj.zeroTy Obj.zeroTy hnc_a
  unfold appE at heq_app
  have heq_l1 := BInhabT_subCodeT_cons_lift1 hΔ ha hρ he hda hnc
  have heq_bv0 := BInhabT_subCodeT_bvar hΔ hρa Obj.zeroTy hnc_a
    (by orw_ [lenListT_cons ha hρ]; exact zero_lt_succ (lenListTTy hρ))
  have hbv0 : Thm envM Γ (bvarE zero =ₒ zero) := by
    unfold bvarE tagT; rw [lit_zero]; orw_ [mul_zero, add_zero]
  orw_ [hbv0, nthExprT_zero_cons ha hρ Obj.zeroTy] at heq_bv0
  have hd_s1 := BDeriv_subCodeT_ty hΔ hρa Obj.zeroTy (litTTy (liftTTy (litTy 1) he Obj.zeroTy)) hnc_a (BDeriv_litT_ty hΔ (liftTTy (litTy 1) he Obj.zeroTy))
  have hd_s2 := BDeriv_subCodeT_ty hΔ hρa Obj.zeroTy (litTTy Obj.zeroTy) hnc_a (BDeriv_litT_ty hΔ Obj.zeroTy)
  have heq_both := BInhabT_EqNT_appTT_congr hΔ hs1 hce hs2 ha hd_s1 hdce hd_s2 hda heq_l1 heq_bv0
  have heq_tot := BInhabT_EqNT_trans hΔ (subCodeTTy hρa Obj.zeroTy (litTTy hb_eta)) (appTTTy hs1 hs2) (appTTTy hce ha)
    (BDeriv_subCodeT_ty hΔ hρa Obj.zeroTy (litTTy hb_eta) hnc_a (BDeriv_litT_ty hΔ hb_eta))
    (BDeriv_appTT_defeq hΔ hs1 hs1 hs2 hs2 hd_s1 hd_s2)
    (BDeriv_appTT_defeq hΔ hce hce ha ha hdce hda) heq_app heq_both
  orw_ [hcons] at heq_tot
  have hsub3 := BInhabT_EvalSub_eqN hΔ hinstTT (appTTTy hce ha) hdinst
    (BDeriv_appTT_defeq hΔ hce hce ha ha hdce hda) heq_tot
  exact BInhabT_EvalSub_trans hΔ (appTTTy hc_eta ha) hinstTT (appTTTy hce ha)
    (BDeriv_appTT_defeq hΔ hc_eta hc_eta ha ha hdc_eta hda) hdinst
    (BDeriv_appTT_defeq hΔ hce hce ha ha hdce hda)
    (BInhabT_EvalSub_trans hΔ (appTTTy hc_eta ha) (appTTTy hlamTT ha) hinstTT
      (BDeriv_appTT_defeq hΔ hc_eta hc_eta ha ha hdc_eta hda)
      (BDeriv_appTT_defeq hΔ hlamTT hlamTT ha ha hdlam hda) hdinst hsub1 hsub2) hsub3

private theorem liftT_subCodeT_litT {Γ : List VExpr} {ρ m v : VExpr}
    (hρ : Tm envM Γ ρ) (hm : Tm envM Γ m) (hv : Tm envM Γ v) :
    Thm envM Γ (subCodeT (liftListT m zero ρ) zero (litT v) =ₒ liftT m (subCodeT ρ zero (litT v)) zero) := by
  have h := liftT_subCodeT hρ hm Obj.zeroTy Obj.zeroTy (litTTy hv)
  orw_ [Obj.liftT_litT hm Obj.zeroTy hv] at h
  exact osymmM h

private theorem ev_rule_eta_case1_d1 {Γ : List VExpr} {Δ θ sh st ρ e D B : VExpr}
    (hΔ : Tm envM Γ Δ) (hθ : Tm envM Γ θ) (hsh : Tm envM Γ sh) (hst : Tm envM Γ st)
    (hρ : Tm envM Γ ρ) (he : Tm envM Γ e) (hD : Tm envM Γ D) (hB : Tm envM Γ B)
    (hB1 : Thm envM Γ (flevelT (parSubT (extSubT θ) (S sh) B)
        (S (pair (sub (flevelT (parSubT θ sh D) (stγ st)) (lit 1)) (stγ st))) =ₒ lit 1))
    (hD1 : Thm envM Γ (flevelT (parSubT θ sh D) (stγ st) =ₒ lit 1))
    (hbD : Thm envM Γ (BaseTyOK Δ (parSubT θ sh D) st))
    (hbB : Thm envM Γ (BaseTyOK (S (pair (domT (parSubT θ sh D) st) Δ))
        (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D) st)))
    (hdc_eta : Thm envM Γ (BDeriv natT Δ
        (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero))))))
        (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))))) natCode))
    (hdce : Thm envM Γ (BDeriv natT Δ (subCodeT ρ zero (litT e)) (subCodeT ρ zero (litT e)) natCode))
    (heval_eta : Thm envM Γ (BInhabT Δ
        (EvalTT (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero))))))
                (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))))))))
    (heve1 : Thm envM Γ (BInhabT Δ (EvT (krT (tagT 7 5 (pair (parSubT θ sh D) (parSubT (extSubT θ) (S sh) B))) st)
        (subCodeT ρ zero (litT e)))))
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (BInhabT Δ (EvT (krT (tagT 7 5 (pair (parSubT θ sh D) (parSubT (extSubT θ) (S sh) B))) st)
        (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))))))) := by
  unfold BaseTyOK at hbD hbB
  have hdkD := (Thm.conjE1 (by otype) (by otype) hbD).mp hD1
  have hdom_eq : Thm envM Γ (domT (parSubT θ sh D) st =ₒ trueST) := by
    unfold domT; orw_ [hD1, lit_sub 1 1, ifzT_zero]
  have hB1' : Thm envM Γ (flevelT (parSubT (extSubT θ) (S sh) B) (stγ (extSt (parSubT θ sh D) st)) =ₒ lit 1) := by
    unfold extSt; orw_ [stγ_pack]; exact hB1
  have hdkB : Thm envM Γ (BDeriv natT (S (pair trueST Δ))
      (krT (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D) st))
      (krT (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D) st)) predTyCode) := by
    have h := (Thm.conjE1 (by otype) (by otype) hbB).mp hB1'; orw_ [hdom_eq] at h; exact h
  have hkr_pi : Thm envM Γ (krT (piE (parSubT θ sh D) (parSubT (extSubT θ) (S sh) B)) st =ₒ
      krPiPropSmallT (krT (parSubT θ sh D) st) (krT (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D) st))) := by
    orw_ [krT_pi (by otype) (by otype) hst, hB1, eqzT_refl (litTy 1), hD1, lit_sub 1 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_zero, ifzT_zero]
  unfold piE at hkr_pi; orw_ [hkr_pi] at heve1; orw_ [hkr_pi]
  have hkrD : Tm envM Γ (krT (parSubT θ sh D) st) := by otype
  have hkrB : Tm envM Γ (krT (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D) st)) := by otype
  have hce : Tm envM Γ (subCodeT ρ zero (litT e)) := by otype
  have heta : Tm envM Γ (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))) :=
    lamETy hD (appETy (liftTTy (litTy 1) he Obj.zeroTy) Obj.zeroTy)
  refine BInhabT_Ev_krPiPropSmallT_intro hΔ hkrD hkrB (by otype) hdkD hdkB hdc_eta heval_eta ?_
  have hEv : Tm envM Γ (EvT (liftT (lit 1) (krT (parSubT θ sh D) st) zero) (bvarE zero)) := by otype
  have hΔ2 : Tm envM Γ (S (pair (EvT (liftT (lit 1) (krT (parSubT θ sh D) st) zero) (bvarE zero)) (S (pair natCode Δ)))) := by otype
  have hctx2 := CtxExtRel_cons2 hΔ natCodeTy hEv
  have hdkD2 := bcongr_ty lift2_predTyCode (CtxExtRel_apply (litTy 2) hΔ hΔ2 hkrD hkrD predTyCodeTy hctx2 hdkD)
  have hdkB2 := by
    have h := bweak2_at1 hΔ trueSTTy natCodeTy hEv hkrB hkrB predTyCodeTy hdkB
    orw_ [liftT_trueST (litTy 2) Obj.zeroTy, lift2_predTyCode] at h; exact h
  have hdce2 := bcongr_ty lift2_natCode (CtxExtRel_apply (litTy 2) hΔ hΔ2 hce hce natCodeTy hctx2 hdce)
  have hdc_eta2 := bcongr_ty lift2_natCode (CtxExtRel_apply (litTy 2) hΔ hΔ2 (by otype) (by otype) natCodeTy hctx2 hdc_eta)
  have heve2 := BInhabT_weak_CtxExtRel (litTy 2) hΔ hΔ2 (by otype) hctx2 heve1
  orw_ [liftT_EvT (litTy 2) (krPiPropSmallTTy hkrD hkrB) hce Obj.zeroTy,
    liftT_krPiPropSmallT (litTy 2) hkrD hkrB Obj.zeroTy] at heve2
  have hda2 := bvar_nat1 Δ (EvT (liftT (lit 1) (krT (parSubT θ sh D) st) zero) (bvarE zero)) hΔ hEv
  have heva2 := bvar_hyp0_ (STy (pairTy natCodeTy hΔ)) hEv
  orw_ [liftT_EvT (litTy 1) (by otype) (bvarETy Obj.zeroTy) Obj.zeroTy, lift2_eq_lift11 hkrD,
    liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)] at heva2
  have hres_e := BInhabT_Ev_krPiPropSmallT_elim hΔ2 (liftTTy (litTy 2) hkrD Obj.zeroTy) (liftTTy (litTy 2) hkrB (litTy 1))
    (liftTTy (litTy 2) hce Obj.zeroTy) (bvarETy (litTy 1)) hdkD2 hdkB2 hdce2 hda2 heve2 heva2
  have hnc2 := CtxNatCodeT_weak2 hΔ natCodeTy hEv hρ hnc
  have hsub := BInhabT_EvalSub_eta_app hΔ2 (liftListTTy (litTy 2) Obj.zeroTy hρ) hD he (bvarETy (litTy 1)) hnc2 hda2
  orw_ [liftT_subCodeT_litT hρ (litTy 2) heta, liftT_subCodeT_litT hρ (litTy 2) he] at hsub
  have hdkB_i := bcongr_inst_predTy (bsubst0_nat hdkB2 (BDeriv_trueIT hΔ2))
  orw_ [liftT_instT_zero (litTy 2) hkrB trueITTy, liftT_trueIT (litTy 2) Obj.zeroTy]
  exact BInhabT_EvalSub_Ev (hdP := hdkB_i)
    (hd1 := BDeriv_appTT_defeq hΔ2 (by otype) (by otype) (bvarETy (litTy 1)) (bvarETy (litTy 1)) hdc_eta2 hda2)
    (hd2 := BDeriv_appTT_defeq hΔ2 (by otype) (by otype) (bvarETy (litTy 1)) (bvarETy (litTy 1)) hdce2 hda2)
    (hsub := hsub) (hev := hres_e) (by otype) (by otype) (by otype) (by otype)

private theorem ev_rule_eta_case1_d2 {Γ : List VExpr} {Δ θ sh st ρ e D B : VExpr}
    (hΔ : Tm envM Γ Δ) (hθ : Tm envM Γ θ) (hsh : Tm envM Γ sh) (hst : Tm envM Γ st)
    (hρ : Tm envM Γ ρ) (he : Tm envM Γ e) (hD : Tm envM Γ D) (hB : Tm envM Γ B)
    (hB1 : Thm envM Γ (flevelT (parSubT (extSubT θ) (S sh) B)
        (S (pair (sub (flevelT (parSubT θ sh D) (stγ st)) (lit 1)) (stγ st))) =ₒ lit 1))
    (hD2 : Thm envM Γ (flevelT (parSubT θ sh D) (stγ st) =ₒ lit 2))
    (hD'sm : Thm envM Γ (isLargeT (parSubT θ sh D) (stγ st) =ₒ zero))
    (hbD : Thm envM Γ (BaseTyOK Δ (parSubT θ sh D) st))
    (hbB : Thm envM Γ (BaseTyOK (S (pair (domT (parSubT θ sh D) st) Δ))
        (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D) st)))
    (hdc_eta : Thm envM Γ (BDeriv natT Δ
        (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero))))))
        (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))))) natCode))
    (hdce : Thm envM Γ (BDeriv natT Δ (subCodeT ρ zero (litT e)) (subCodeT ρ zero (litT e)) natCode))
    (heval_eta : Thm envM Γ (BInhabT Δ
        (EvalTT (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero))))))
                (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))))))))
    (heve1 : Thm envM Γ (BInhabT Δ (EvT (krT (tagT 7 5 (pair (parSubT θ sh D) (parSubT (extSubT θ) (S sh) B))) st)
        (subCodeT ρ zero (litT e)))))
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (BInhabT Δ (EvT (krT (tagT 7 5 (pair (parSubT θ sh D) (parSubT (extSubT θ) (S sh) B))) st)
        (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))))))) := by
  unfold BaseTyOK at hbD hbB
  have hB1' : Thm envM Γ (flevelT (parSubT (extSubT θ) (S sh) B) (stγ (extSt (parSubT θ sh D) st)) =ₒ lit 1) := by
    unfold extSt; orw_ [stγ_pack]; exact hB1
  have hdom_eq : Thm envM Γ (domT (parSubT θ sh D) st =ₒ krT (parSubT θ sh D) st) := by
    unfold domT; orw_ [hD2, lit_sub 2 1]; rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
  have hdkB : Thm envM Γ (BDeriv natT (S (pair (krT (parSubT θ sh D) st) Δ))
      (krT (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D) st))
      (krT (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D) st)) predTyCode) := by
    have h := (Thm.conjE1 (by otype) (by otype) hbB).mp hB1'; orw_ [hdom_eq] at h; exact h
  have hkr_pi : Thm envM Γ (krT (piE (parSubT θ sh D) (parSubT (extSubT θ) (S sh) B)) st =ₒ
      krPiPropLargeT (krT (parSubT θ sh D) st) (rzT (parSubT θ sh D) st)
        (krT (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D) st))) := by
    orw_ [krT_pi (by otype) (by otype) hst, hB1, eqzT_refl (litTy 1), hD2, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_zero, ifzT_succ]
  unfold piE at hkr_pi; orw_ [hkr_pi] at heve1; orw_ [hkr_pi]
  have hex := ((Thm.conjE2 (by otype) (by otype) hbD).mp hD2).mp hD'sm
  refine Thm.exEHT (by otype) (by otype) hex (fun _ hw => ?_)
  onorm_c at hw ⊢
  olift_c hdkB; olift_c hdkB; olift_c hdc_eta; olift_c hdc_eta; olift_c hdce; olift_c hdce
  olift_c heval_eta; olift_c heval_eta; olift_c heve1; olift_c heve1; olift_c hnc; olift_c hnc
  have hleu := Thm.conjE1 (by otype) (by otype) hw
  have hdkD := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw)
  have hdrD := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw)
  let Γ' := (fun {Γ} (_ : Thm envM Γ _) => Γ) hdkD
  have hΔ' : Tm envM Γ' Δ.lift.lift := by otype
  have hρ' : Tm envM Γ' ρ.lift.lift := by otype
  have hD' : Tm envM Γ' D.lift.lift := by otype
  have he' : Tm envM Γ' e.lift.lift := by otype
  have hkrD : Tm envM Γ' (krT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) := by otype
  have hrzD : Tm envM Γ' (rzT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) := by otype
  have hkrB : Tm envM Γ' (krT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift)
      (extSt (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift)) := by otype
  have hce : Tm envM Γ' (subCodeT ρ.lift.lift zero (litT e.lift.lift)) := by otype
  have heta : Tm envM Γ' (tagT 7 4 (pair D.lift.lift (tagT 7 3 (pair (liftT (lit 1) e.lift.lift zero) zero)))) :=
    lamETy hD' (appETy (liftTTy (litTy 1) he' Obj.zeroTy) Obj.zeroTy)
  refine BInhabT_Ev_krPiPropLargeT_intro hΔ' hkrD hrzD hkrB (by otype : Tm envM Γ' (.bvar 1)) (by otype)
    hleu hdkD hdrD hdkB hdc_eta heval_eta ?_
  have hEv : Tm envM Γ' (EvT (appE (liftT (lit 2) (rzT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) zero) (bvarE (lit 1))) (bvarE zero)) := by otype
  have hΔ3 : Tm envM Γ' (S (pair (EvT (appE (liftT (lit 2) (rzT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) zero) (bvarE (lit 1))) (bvarE zero)) (S (pair natCode (S (pair (krT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) Δ.lift.lift)))))) := by otype
  have hctx3 := CtxExtRel_cons3 hΔ' hkrD natCodeTy hEv
  have hdkD3 := bcongr_ty (liftT_sort (litTy 3) (by otype : Tm envM Γ' (.bvar 1)) Obj.zeroTy)
    (CtxExtRel_apply (litTy 3) hΔ' hΔ3 hkrD hkrD (by otype) hctx3 hdkD)
  have hdrD3 : Thm envM Γ' (BDeriv natT (S (pair (EvT (appE (liftT (lit 2) (rzT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) zero) (bvarE (lit 1))) (bvarE zero)) (S (pair natCode (S (pair (krT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) Δ.lift.lift))))))
      (liftT (lit 3) (rzT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) zero)
      (liftT (lit 3) (rzT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) zero)
      (piE (liftT (lit 3) (krT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) zero) predTyCode)) :=
    bcongr_ty (by unfold piE tagT; orw_ [liftT_forallE (litTy 3) (by otype) predTyCodeTy Obj.zeroTy]; rw [show S zero = lit 1 from rfl]; orw_ [liftT_predTyCode (litTy 3) (litTy 1)])
      (CtxExtRel_apply (litTy 3) hΔ' hΔ3 hrzD hrzD (by otype) hctx3 hdrD)
  have hdkB3 := bcongr_ty lift3_predTyCode (bweak3_at1 hΔ' hkrD hkrD natCodeTy hEv hkrB hkrB predTyCodeTy hdkB)
  have hdce3 := bcongr_ty lift3_natCode (CtxExtRel_apply (litTy 3) hΔ' hΔ3 hce hce natCodeTy hctx3 hdce)
  have hdc_eta3 := bcongr_ty lift3_natCode (CtxExtRel_apply (litTy 3) hΔ' hΔ3 (by otype) (by otype) natCodeTy hctx3 hdc_eta)
  have heve3 := BInhabT_weak_CtxExtRel (litTy 3) hΔ' hΔ3 (by otype) hctx3 heve1
  orw_ [liftT_EvT (litTy 3) (krPiPropLargeTTy hkrD hrzD hkrB) hce Obj.zeroTy,
    liftT_krPiPropLargeT (litTy 3) hkrD hrzD hkrB Obj.zeroTy] at heve3
  have hka3 : Thm envM Γ' (BDeriv natT (S (pair (EvT (appE (liftT (lit 2) (rzT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) zero) (bvarE (lit 1))) (bvarE zero)) (S (pair natCode (S (pair (krT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) Δ.lift.lift))))))
      (bvarE (lit 2)) (bvarE (lit 2)) (liftT (lit 3) (krT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) zero)) := by
    have hlk0 := lookT_cons_zero hkrD hΔ'
    have hlk1 := lookT_cons_succ_succ natCodeTy (by otype) Obj.zeroTy (by otype) hlk0
    rw [show S zero = lit 1 from rfl] at hlk1
    have hlk2 := lookT_cons_succ_succ hEv (by otype) (litTy 1) (by otype) hlk1
    rw [show S (lit 1) = lit 2 from rfl] at hlk2
    orw_ [lift2_eq_lift11 hkrD, lift3_eq_lift12 hkrD] at hlk2
    exact bbvar hlk2
  have hda3 := bvar_nat1 (S (pair (krT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) Δ.lift.lift))
    (EvT (appE (liftT (lit 2) (rzT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) zero) (bvarE (lit 1))) (bvarE zero)) (by otype) hEv
  have heva3 := bvar_hyp0_ (STy (pairTy natCodeTy (STy (pairTy hkrD hΔ')))) hEv
  orw_ [liftT_EvT (litTy 1) (by otype) (bvarETy Obj.zeroTy) Obj.zeroTy, liftT_appE (litTy 1) (by otype) (bvarETy (litTy 1)) Obj.zeroTy,
    lift3_eq_lift12 hrzD, liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1,
    liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)] at heva3
  have hres_e := BInhabT_Ev_krPiPropLargeT_elim hΔ3 (liftTTy (litTy 3) hkrD Obj.zeroTy) (liftTTy (litTy 3) hrzD Obj.zeroTy)
    (liftTTy (litTy 3) hkrB (litTy 1)) (by otype : Tm envM Γ' (.bvar 1)) (liftTTy (litTy 3) hce Obj.zeroTy)
    (bvarETy (litTy 2)) (bvarETy (litTy 1)) hleu hdkD3 hdrD3 hdkB3 hdce3 hka3 hda3 heve3 heva3
  have hnc3 := CtxNatCodeT_weak3 hΔ' hkrD natCodeTy hEv hρ' hnc
  have hsub := BInhabT_EvalSub_eta_app hΔ3 (liftListTTy (litTy 3) Obj.zeroTy hρ') hD' he' (bvarETy (litTy 1)) hnc3 hda3
  orw_ [liftT_subCodeT_litT hρ' (litTy 3) heta, liftT_subCodeT_litT hρ' (litTy 3) he'] at hsub
  have hdkB_i := bcongr_inst_predTy (bsubst0_nat hdkB3 hka3)
  orw_ [instT_lift3_at1_bvar2 hkrB] at hdkB_i
  orw_ [instT_lift3_at1_bvar2 hkrB] at hres_e
  exact BInhabT_EvalSub_Ev (hdP := hdkB_i)
    (hd1 := BDeriv_appTT_defeq hΔ3 (by otype) (by otype) (bvarETy (litTy 1)) (bvarETy (litTy 1)) hdc_eta3 hda3)
    (hd2 := BDeriv_appTT_defeq hΔ3 (by otype) (by otype) (bvarETy (litTy 1)) (bvarETy (litTy 1)) hdce3 hda3)
    (hsub := hsub) (hev := hres_e) (by otype) (by otype) (by otype) (by otype)

private theorem ev_rule_eta_case2_d1 {Γ : List VExpr} {Δ θ sh st ρ e D B : VExpr}
    (hΔ : Tm envM Γ Δ) (hθ : Tm envM Γ θ) (hsh : Tm envM Γ sh) (hst : Tm envM Γ st)
    (hρ : Tm envM Γ ρ) (he : Tm envM Γ e) (hD : Tm envM Γ D) (hB : Tm envM Γ B)
    (hB2 : Thm envM Γ (flevelT (parSubT (extSubT θ) (S sh) B)
        (S (pair (sub (flevelT (parSubT θ sh D) (stγ st)) (lit 1)) (stγ st))) =ₒ lit 2))
    (hBsm : Thm envM Γ (isLargeT (parSubT (extSubT θ) (S sh) B)
        (S (pair (sub (flevelT (parSubT θ sh D) (stγ st)) (lit 1)) (stγ st))) =ₒ zero))
    (hD1 : Thm envM Γ (flevelT (parSubT θ sh D) (stγ st) =ₒ lit 1))
    (hbD : Thm envM Γ (BaseTyOK Δ (parSubT θ sh D) st))
    (hbB : Thm envM Γ (BaseTyOK (S (pair (domT (parSubT θ sh D) st) Δ))
        (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D) st)))
    (hke_e : Thm envM Γ (BDeriv natT Δ (krT (parSubT θ sh e) st) (krT (parSubT θ sh e) st)
        (tagT 7 5 (pair (domT (parSubT θ sh D) st) (krT (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D) st))))))
    (hdc_eta : Thm envM Γ (BDeriv natT Δ
        (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero))))))
        (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))))) natCode))
    (hdce : Thm envM Γ (BDeriv natT Δ (subCodeT ρ zero (litT e)) (subCodeT ρ zero (litT e)) natCode))
    (heval_eta : Thm envM Γ (BInhabT Δ
        (EvalTT (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero))))))
                (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))))))))
    (heve2 : Thm envM Γ (BInhabT Δ (EvT (appE (rzT (tagT 7 5 (pair (parSubT θ sh D) (parSubT (extSubT θ) (S sh) B))) st)
        (krT (parSubT θ sh e) st)) (subCodeT ρ zero (litT e)))))
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (BInhabT Δ (EvT (appE (rzT (tagT 7 5 (pair (parSubT θ sh D) (parSubT (extSubT θ) (S sh) B))) st)
        (krT (parSubT θ sh e) st))
        (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))))))) := by
  unfold BaseTyOK at hbD hbB
  have hdkD := (Thm.conjE1 (by otype) (by otype) hbD).mp hD1
  have hdom_eq : Thm envM Γ (domT (parSubT θ sh D) st =ₒ trueST) := by
    unfold domT; orw_ [hD1, lit_sub 1 1, ifzT_zero]
  orw_ [hdom_eq] at hke_e
  have hB2' : Thm envM Γ (flevelT (parSubT (extSubT θ) (S sh) B) (stγ (extSt (parSubT θ sh D) st)) =ₒ lit 2) := by
    unfold extSt; orw_ [stγ_pack]; exact hB2
  have hBsm' : Thm envM Γ (isLargeT (parSubT (extSubT θ) (S sh) B) (stγ (extSt (parSubT θ sh D) st)) =ₒ zero) := by
    unfold extSt; orw_ [stγ_pack]; exact hBsm
  have hrz_pi : Thm envM Γ (rzT (piE (parSubT θ sh D) (parSubT (extSubT θ) (S sh) B)) st =ₒ
      rzPiSmallT (krT (parSubT θ sh D) st)
        (krT (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D) st))
        (rzT (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D) st))) := by
    orw_ [rzT_pi (by otype) (by otype) hst, hB2, hD1, lit_sub 2 1, lit_sub 1 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_zero]
  unfold piE at hrz_pi; orw_ [hrz_pi] at heve2; orw_ [hrz_pi]
  have hexB := ((Thm.conjE2 (by otype) (by otype) hbB).mp hB2').mp hBsm'
  refine Thm.exEHT (by otype) (by otype) hexB (fun _ hwB => ?_)
  onorm_c at hwB ⊢
  olift_c hdom_eq; olift_c hdom_eq
  orw_ [hdom_eq] at hwB
  olift_c hdkD; olift_c hdkD; olift_c hke_e; olift_c hke_e; olift_c hdc_eta; olift_c hdc_eta
  olift_c hdce; olift_c hdce; olift_c heval_eta; olift_c heval_eta; olift_c heve2; olift_c heve2; olift_c hnc; olift_c hnc
  have hleuB := Thm.conjE1 (by otype) (by otype) hwB
  have hdkB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwB)
  have hdrB := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwB)
  let Γ' := (fun {Γ} (_ : Thm envM Γ _) => Γ) hdkD
  have hΔ' : Tm envM Γ' Δ.lift.lift := by otype
  have hρ' : Tm envM Γ' ρ.lift.lift := by otype
  have hD' : Tm envM Γ' D.lift.lift := by otype
  have he' : Tm envM Γ' e.lift.lift := by otype
  have hkrD : Tm envM Γ' (krT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) := by otype
  have hkrB : Tm envM Γ' (krT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift)
      (extSt (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift)) := by otype
  have hrzB : Tm envM Γ' (rzT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift)
      (extSt (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift)) := by otype
  have hkre : Tm envM Γ' (krT (parSubT θ.lift.lift sh.lift.lift e.lift.lift) st.lift.lift) := by otype
  have hce : Tm envM Γ' (subCodeT ρ.lift.lift zero (litT e.lift.lift)) := by otype
  have heta : Tm envM Γ' (tagT 7 4 (pair D.lift.lift (tagT 7 3 (pair (liftT (lit 1) e.lift.lift zero) zero)))) :=
    lamETy hD' (appETy (liftTTy (litTy 1) he' Obj.zeroTy) Obj.zeroTy)
  refine BInhabT_Ev_rzPiSmallT_intro hΔ' hkrD hkrB hrzB (by otype : Tm envM Γ' (.bvar 1)) hkre (by otype)
    hleuB hdkD hdkB hdrB hke_e hdc_eta heval_eta ?_
  have hEv : Tm envM Γ' (EvT (liftT (lit 1) (krT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) zero) (bvarE zero)) := by otype
  have hΔ2 : Tm envM Γ' (S (pair (EvT (liftT (lit 1) (krT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) zero) (bvarE zero)) (S (pair natCode Δ.lift.lift)))) := by otype
  have hctx2 := CtxExtRel_cons2 hΔ' natCodeTy hEv
  have hdkD2 := bcongr_ty lift2_predTyCode (CtxExtRel_apply (litTy 2) hΔ' hΔ2 hkrD hkrD predTyCodeTy hctx2 hdkD)
  have hdkB2 := bcongr_ty (liftT_sort (litTy 2) (by otype : Tm envM Γ' (.bvar 1)) (litTy 1)) (by
    have h := bweak2_at1 hΔ' trueSTTy natCodeTy hEv hkrB hkrB (by otype) hdkB
    orw_ [liftT_trueST (litTy 2) Obj.zeroTy] at h; exact h)
  have hdrB2 : Thm envM Γ' (BDeriv natT (S (pair trueST (S (pair (EvT (liftT (lit 1) (krT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) zero) (bvarE zero)) (S (pair natCode Δ.lift.lift))))))
      (liftT (lit 2) (rzT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift)
        (extSt (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift)) (lit 1))
      (liftT (lit 2) (rzT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift)
        (extSt (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift)) (lit 1))
      (piE (liftT (lit 2) (krT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift)
        (extSt (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift)) (lit 1)) predTyCode)) :=
    bcongr_ty (by unfold piE tagT; orw_ [liftT_forallE (litTy 2) hkrB predTyCodeTy (litTy 1)]; rw [show S (lit 1) = lit 2 from rfl]; orw_ [liftT_predTyCode (litTy 2) (litTy 2)]) (by
      have h := bweak2_at1 hΔ' trueSTTy natCodeTy hEv hrzB hrzB (by otype) hdrB
      orw_ [liftT_trueST (litTy 2) Obj.zeroTy] at h; exact h)
  have hke_e2 : Thm envM Γ' (BDeriv natT (S (pair (EvT (liftT (lit 1) (krT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) zero) (bvarE zero)) (S (pair natCode Δ.lift.lift))))
      (liftT (lit 2) (krT (parSubT θ.lift.lift sh.lift.lift e.lift.lift) st.lift.lift) zero)
      (liftT (lit 2) (krT (parSubT θ.lift.lift sh.lift.lift e.lift.lift) st.lift.lift) zero)
      (piE trueST (liftT (lit 2) (krT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift)
        (extSt (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift)) (lit 1)))) :=
    bcongr_ty (by unfold piE tagT; orw_ [liftT_forallE (litTy 2) trueSTTy hkrB Obj.zeroTy, liftT_trueST (litTy 2) Obj.zeroTy]; rw [show S zero = lit 1 from rfl]; exact Thm.refl (by otype))
      (CtxExtRel_apply (litTy 2) hΔ' hΔ2 hkre hkre (by otype) hctx2 hke_e)
  have hdce2 := bcongr_ty lift2_natCode (CtxExtRel_apply (litTy 2) hΔ' hΔ2 hce hce natCodeTy hctx2 hdce)
  have hdc_eta2 := bcongr_ty lift2_natCode (CtxExtRel_apply (litTy 2) hΔ' hΔ2 (by otype) (by otype) natCodeTy hctx2 hdc_eta)
  have heve2' := BInhabT_weak_CtxExtRel (litTy 2) hΔ' hΔ2 (by otype) hctx2 heve2
  orw_ [liftT_EvT (litTy 2) (appETy (rzPiSmallTTy hkrD hkrB hrzB) hkre) hce Obj.zeroTy,
    liftT_appE (litTy 2) (rzPiSmallTTy hkrD hkrB hrzB) hkre Obj.zeroTy,
    liftT_rzPiSmallT (litTy 2) hkrD hkrB hrzB Obj.zeroTy] at heve2'
  have hda2 := bvar_nat1 Δ.lift.lift (EvT (liftT (lit 1) (krT (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift) zero) (bvarE zero)) hΔ' hEv
  have heva2 := bvar_hyp0_ (STy (pairTy natCodeTy hΔ')) hEv
  orw_ [liftT_EvT (litTy 1) (by otype) (bvarETy Obj.zeroTy) Obj.zeroTy, lift2_eq_lift11 hkrD,
    liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)] at heva2
  have hres_e := BInhabT_Ev_rzPiSmallT_elim hΔ2 (liftTTy (litTy 2) hkrD Obj.zeroTy) (liftTTy (litTy 2) hkrB (litTy 1))
    (liftTTy (litTy 2) hrzB (litTy 1)) (by otype : Tm envM Γ' (.bvar 1)) (liftTTy (litTy 2) hkre Obj.zeroTy)
    (liftTTy (litTy 2) hce Obj.zeroTy) (bvarETy (litTy 1))
    hleuB hdkD2 hdkB2 hdrB2 hke_e2 hdce2 hda2 heve2' heva2
  have hnc2 := CtxNatCodeT_weak2 hΔ' natCodeTy hEv hρ' hnc
  have hsub := BInhabT_EvalSub_eta_app hΔ2 (liftListTTy (litTy 2) Obj.zeroTy hρ') hD' he' (bvarETy (litTy 1)) hnc2 hda2
  orw_ [liftT_subCodeT_litT hρ' (litTy 2) heta, liftT_subCodeT_litT hρ' (litTy 2) he'] at hsub
  have hdrB_i := by
    have h1_ty : Thm envM Γ' (instT (piE (liftT (lit 2) (krT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift)
          (extSt (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift)) (lit 1)) predTyCode) trueIT zero =ₒ
        piE (instT (liftT (lit 2) (krT (parSubT (extSubT θ.lift.lift) (S sh.lift.lift) B.lift.lift)
          (extSt (parSubT θ.lift.lift sh.lift.lift D.lift.lift) st.lift.lift)) (lit 1)) trueIT zero) predTyCode) := by
      unfold piE tagT; orw_ [instT_forallE (liftTTy (litTy 2) hkrB (litTy 1)) predTyCodeTy trueITTy Obj.zeroTy]
      rw [show S zero = lit 1 from rfl]; orw_ [instT_predTyCode trueITTy (litTy 1)]
    have h1 := bcongr_ty h1_ty (bsubst0_nat hdrB2 (BDeriv_trueIT hΔ2))
    have h2 := BDeriv.appDF hΔ2 trueSTTy (by otype) (by otype) (by otype) trueITTy trueITTy hke_e2 (BDeriv_trueIT hΔ2)
    exact bcongr_inst_predTy (BDeriv.appDF hΔ2 (by otype) predTyCodeTy (by otype) (by otype) (by otype) (by otype) h1 h2)
  orw_ [liftT_appE (litTy 2) (instTTy hrzB trueITTy Obj.zeroTy) (appETy hkre trueITTy) Obj.zeroTy,
    liftT_instT_zero (litTy 2) hrzB trueITTy,
    liftT_appE (litTy 2) hkre trueITTy Obj.zeroTy,
    liftT_trueIT (litTy 2) Obj.zeroTy]
  exact BInhabT_EvalSub_Ev (hdP := hdrB_i)
    (hd1 := BDeriv_appTT_defeq hΔ2 (by otype) (by otype) (bvarETy (litTy 1)) (bvarETy (litTy 1)) hdc_eta2 hda2)
    (hd2 := BDeriv_appTT_defeq hΔ2 (by otype) (by otype) (bvarETy (litTy 1)) (bvarETy (litTy 1)) hdce2 hda2)
    (hsub := hsub) (hev := hres_e) (by otype) (by otype) (by otype) (by otype)

private theorem ev_rule_eta_case2_d2 {Γ : List VExpr} {Δ θ sh st ρ e D B : VExpr}
    (hΔ : Tm envM Γ Δ) (hθ : Tm envM Γ θ) (hsh : Tm envM Γ sh) (hst : Tm envM Γ st)
    (hρ : Tm envM Γ ρ) (he : Tm envM Γ e) (hD : Tm envM Γ D) (hB : Tm envM Γ B)
    (hB2 : Thm envM Γ (flevelT (parSubT (extSubT θ) (S sh) B)
        (S (pair (sub (flevelT (parSubT θ sh D) (stγ st)) (lit 1)) (stγ st))) =ₒ lit 2))
    (hBsm : Thm envM Γ (isLargeT (parSubT (extSubT θ) (S sh) B)
        (S (pair (sub (flevelT (parSubT θ sh D) (stγ st)) (lit 1)) (stγ st))) =ₒ zero))
    (hD2 : Thm envM Γ (flevelT (parSubT θ sh D) (stγ st) =ₒ lit 2))
    (hD'sm : Thm envM Γ (isLargeT (parSubT θ sh D) (stγ st) =ₒ zero))
    (hbD : Thm envM Γ (BaseTyOK Δ (parSubT θ sh D) st))
    (hbB : Thm envM Γ (BaseTyOK (S (pair (domT (parSubT θ sh D) st) Δ))
        (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D) st)))
    (hke_e : Thm envM Γ (BDeriv natT Δ (krT (parSubT θ sh e) st) (krT (parSubT θ sh e) st)
        (tagT 7 5 (pair (domT (parSubT θ sh D) st) (krT (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D) st))))))
    (hdc_eta : Thm envM Γ (BDeriv natT Δ
        (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero))))))
        (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))))) natCode))
    (hdce : Thm envM Γ (BDeriv natT Δ (subCodeT ρ zero (litT e)) (subCodeT ρ zero (litT e)) natCode))
    (heval_eta : Thm envM Γ (BInhabT Δ
        (EvalTT (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero))))))
                (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))))))))
    (heve2 : Thm envM Γ (BInhabT Δ (EvT (appE (rzT (tagT 7 5 (pair (parSubT θ sh D) (parSubT (extSubT θ) (S sh) B))) st)
        (krT (parSubT θ sh e) st)) (subCodeT ρ zero (litT e)))))
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (BInhabT Δ (EvT (appE (rzT (tagT 7 5 (pair (parSubT θ sh D) (parSubT (extSubT θ) (S sh) B))) st)
        (krT (parSubT θ sh e) st))
        (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))))))) := by
  unfold BaseTyOK at hbD hbB
  have hdom_eq : Thm envM Γ (domT (parSubT θ sh D) st =ₒ krT (parSubT θ sh D) st) := by
    unfold domT; orw_ [hD2, lit_sub 2 1]; rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
  orw_ [hdom_eq] at hke_e
  have hB2' : Thm envM Γ (flevelT (parSubT (extSubT θ) (S sh) B) (stγ (extSt (parSubT θ sh D) st)) =ₒ lit 2) := by
    unfold extSt; orw_ [stγ_pack]; exact hB2
  have hBsm' : Thm envM Γ (isLargeT (parSubT (extSubT θ) (S sh) B) (stγ (extSt (parSubT θ sh D) st)) =ₒ zero) := by
    unfold extSt; orw_ [stγ_pack]; exact hBsm
  have hrz_pi : Thm envM Γ (rzT (piE (parSubT θ sh D) (parSubT (extSubT θ) (S sh) B)) st =ₒ
      rzPiLargeT (krT (parSubT θ sh D) st) (rzT (parSubT θ sh D) st)
        (krT (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D) st))
        (rzT (parSubT (extSubT θ) (S sh) B) (extSt (parSubT θ sh D) st))) := by
    orw_ [rzT_pi (by otype) (by otype) hst, hB2, hD2, lit_sub 2 1]; rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
  unfold piE at hrz_pi; orw_ [hrz_pi] at heve2; orw_ [hrz_pi]
  have hexD := ((Thm.conjE2 (by otype) (by otype) hbD).mp hD2).mp hD'sm
  refine Thm.exEHT (by otype) (by otype) hexD (fun _ hwD => ?_)
  onorm_c at hwD ⊢
  olift_c hbB; olift_c hbB; olift_c hB2'; olift_c hB2'; olift_c hBsm'; olift_c hBsm'; olift_c hdom_eq; olift_c hdom_eq
  olift_c hke_e; olift_c hke_e; olift_c hdc_eta; olift_c hdc_eta; olift_c hdce; olift_c hdce
  olift_c heval_eta; olift_c heval_eta; olift_c heve2; olift_c heve2; olift_c hnc; olift_c hnc
  have hexB := ((Thm.conjE2 (by otype) (by otype) hbB).mp hB2').mp hBsm'
  refine Thm.exEHT (by otype) (by otype) hexB (fun _ hwB => ?_)
  onorm_c at hwB ⊢
  olift_c hdom_eq; olift_c hdom_eq
  orw_ [hdom_eq] at hwB
  olift_c hwD; olift_c hwD; olift_c hke_e; olift_c hke_e; olift_c hdc_eta; olift_c hdc_eta
  olift_c hdce; olift_c hdce; olift_c heval_eta; olift_c heval_eta; olift_c heve2; olift_c heve2; olift_c hnc; olift_c hnc
  have hleuD := Thm.conjE1 (by otype) (by otype) hwD
  have hdkD := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwD)
  have hdrD := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwD)
  have hleuB := Thm.conjE1 (by otype) (by otype) hwB
  have hdkB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwB)
  have hdrB := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwB)
  let Γ' := (fun {Γ} (_ : Thm envM Γ _) => Γ) hdkD
  have hΔ' : Tm envM Γ' Δ.lift.lift.lift.lift := by otype
  have hρ' : Tm envM Γ' ρ.lift.lift.lift.lift := by otype
  have hD' : Tm envM Γ' D.lift.lift.lift.lift := by otype
  have he' : Tm envM Γ' e.lift.lift.lift.lift := by otype
  have hkrD : Tm envM Γ' (krT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) := by otype
  have hrzD : Tm envM Γ' (rzT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) := by otype
  have hkrB : Tm envM Γ' (krT (parSubT (extSubT θ.lift.lift.lift.lift) (S sh.lift.lift.lift.lift) B.lift.lift.lift.lift)
      (extSt (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift)) := by otype
  have hrzB : Tm envM Γ' (rzT (parSubT (extSubT θ.lift.lift.lift.lift) (S sh.lift.lift.lift.lift) B.lift.lift.lift.lift)
      (extSt (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift)) := by otype
  have hkre : Tm envM Γ' (krT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift e.lift.lift.lift.lift) st.lift.lift.lift.lift) := by otype
  have hce : Tm envM Γ' (subCodeT ρ.lift.lift.lift.lift zero (litT e.lift.lift.lift.lift)) := by otype
  have heta : Tm envM Γ' (tagT 7 4 (pair D.lift.lift.lift.lift (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift zero) zero)))) :=
    lamETy hD' (appETy (liftTTy (litTy 1) he' Obj.zeroTy) Obj.zeroTy)
  refine BInhabT_Ev_rzPiLargeT_intro hΔ' hkrD hrzD hkrB hrzB (by otype : Tm envM Γ' (.bvar 3)) (by otype : Tm envM Γ' (.bvar 1)) hkre (by otype)
    hleuD hleuB hdkD hdrD hdkB hdrB hke_e hdc_eta heval_eta ?_
  have hEv : Tm envM Γ' (EvT (appE (liftT (lit 2) (rzT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) zero) (bvarE (lit 1))) (bvarE zero)) := by otype
  have hΔ3 : Tm envM Γ' (S (pair (EvT (appE (liftT (lit 2) (rzT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) zero) (bvarE (lit 1))) (bvarE zero)) (S (pair natCode (S (pair (krT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) Δ.lift.lift.lift.lift)))))) := by otype
  have hctx3 := CtxExtRel_cons3 hΔ' hkrD natCodeTy hEv
  have hdkD3 := bcongr_ty (liftT_sort (litTy 3) (by otype : Tm envM Γ' (.bvar 3)) Obj.zeroTy)
    (CtxExtRel_apply (litTy 3) hΔ' hΔ3 hkrD hkrD (by otype) hctx3 hdkD)
  have hdrD3 : Thm envM Γ' (BDeriv natT (S (pair (EvT (appE (liftT (lit 2) (rzT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) zero) (bvarE (lit 1))) (bvarE zero)) (S (pair natCode (S (pair (krT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) Δ.lift.lift.lift.lift))))))
      (liftT (lit 3) (rzT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) zero)
      (liftT (lit 3) (rzT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) zero)
      (piE (liftT (lit 3) (krT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) zero) predTyCode)) :=
    bcongr_ty (by unfold piE tagT; orw_ [liftT_forallE (litTy 3) (by otype) predTyCodeTy Obj.zeroTy]; rw [show S zero = lit 1 from rfl]; orw_ [liftT_predTyCode (litTy 3) (litTy 1)])
      (CtxExtRel_apply (litTy 3) hΔ' hΔ3 hrzD hrzD (by otype) hctx3 hdrD)
  have hdkB3 := bcongr_ty (liftT_sort (litTy 3) (by otype : Tm envM Γ' (.bvar 1)) (litTy 1))
    (bweak3_at1 hΔ' hkrD hkrD natCodeTy hEv hkrB hkrB (by otype) hdkB)
  have hdrB3 : Thm envM Γ' (BDeriv natT (S (pair (liftT (lit 3) (krT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) zero)
        (S (pair (EvT (appE (liftT (lit 2) (rzT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) zero) (bvarE (lit 1))) (bvarE zero)) (S (pair natCode (S (pair (krT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) Δ.lift.lift.lift.lift))))))))
      (liftT (lit 3) (rzT (parSubT (extSubT θ.lift.lift.lift.lift) (S sh.lift.lift.lift.lift) B.lift.lift.lift.lift)
        (extSt (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift)) (lit 1))
      (liftT (lit 3) (rzT (parSubT (extSubT θ.lift.lift.lift.lift) (S sh.lift.lift.lift.lift) B.lift.lift.lift.lift)
        (extSt (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift)) (lit 1))
      (piE (liftT (lit 3) (krT (parSubT (extSubT θ.lift.lift.lift.lift) (S sh.lift.lift.lift.lift) B.lift.lift.lift.lift)
        (extSt (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift)) (lit 1)) predTyCode)) :=
    bcongr_ty (by unfold piE tagT; orw_ [liftT_forallE (litTy 3) (by otype) predTyCodeTy (litTy 1)]; rw [show S (lit 1) = lit 2 from rfl]; orw_ [liftT_predTyCode (litTy 3) (litTy 2)])
      (bweak3_at1 hΔ' hkrD hkrD natCodeTy hEv hrzB hrzB (by otype) hdrB)
  have hke_e3 : Thm envM Γ' (BDeriv natT (S (pair (EvT (appE (liftT (lit 2) (rzT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) zero) (bvarE (lit 1))) (bvarE zero)) (S (pair natCode (S (pair (krT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) Δ.lift.lift.lift.lift))))))
      (liftT (lit 3) (krT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift e.lift.lift.lift.lift) st.lift.lift.lift.lift) zero)
      (liftT (lit 3) (krT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift e.lift.lift.lift.lift) st.lift.lift.lift.lift) zero)
      (piE (liftT (lit 3) (krT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) zero)
        (liftT (lit 3) (krT (parSubT (extSubT θ.lift.lift.lift.lift) (S sh.lift.lift.lift.lift) B.lift.lift.lift.lift)
          (extSt (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift)) (lit 1)))) :=
    bcongr_ty (by unfold piE; exact liftT_piE (litTy 3) (by otype) (by otype) Obj.zeroTy)
      (CtxExtRel_apply (litTy 3) hΔ' hΔ3 hkre hkre (by otype) hctx3 hke_e)
  have hdce3 := bcongr_ty lift3_natCode (CtxExtRel_apply (litTy 3) hΔ' hΔ3 hce hce natCodeTy hctx3 hdce)
  have hdc_eta3 := bcongr_ty lift3_natCode (CtxExtRel_apply (litTy 3) hΔ' hΔ3 (by otype) (by otype) natCodeTy hctx3 hdc_eta)
  have heve3 := BInhabT_weak_CtxExtRel (litTy 3) hΔ' hΔ3 (by otype) hctx3 heve2
  orw_ [liftT_EvT (litTy 3) (appETy (rzPiLargeTTy hkrD hrzD hkrB hrzB) hkre) hce Obj.zeroTy,
    liftT_appE (litTy 3) (rzPiLargeTTy hkrD hrzD hkrB hrzB) hkre Obj.zeroTy,
    liftT_rzPiLargeT (litTy 3) hkrD hrzD hkrB hrzB Obj.zeroTy] at heve3
  have hka3 : Thm envM Γ' (BDeriv natT (S (pair (EvT (appE (liftT (lit 2) (rzT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) zero) (bvarE (lit 1))) (bvarE zero)) (S (pair natCode (S (pair (krT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) Δ.lift.lift.lift.lift))))))
      (bvarE (lit 2)) (bvarE (lit 2)) (liftT (lit 3) (krT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) zero)) := by
    have hlk0 := lookT_cons_zero hkrD hΔ'
    have hlk1 := lookT_cons_succ_succ natCodeTy (by otype) Obj.zeroTy (by otype) hlk0
    rw [show S zero = lit 1 from rfl] at hlk1
    have hlk2 := lookT_cons_succ_succ hEv (by otype) (litTy 1) (by otype) hlk1
    rw [show S (lit 1) = lit 2 from rfl] at hlk2
    orw_ [lift2_eq_lift11 hkrD, lift3_eq_lift12 hkrD] at hlk2
    exact bbvar hlk2
  have hda3 := bvar_nat1 (S (pair (krT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) Δ.lift.lift.lift.lift))
    (EvT (appE (liftT (lit 2) (rzT (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift) zero) (bvarE (lit 1))) (bvarE zero)) (by otype) hEv
  have heva3 := bvar_hyp0_ (STy (pairTy natCodeTy (STy (pairTy hkrD hΔ')))) hEv
  orw_ [liftT_EvT (litTy 1) (by otype) (bvarETy Obj.zeroTy) Obj.zeroTy, liftT_appE (litTy 1) (by otype) (bvarETy (litTy 1)) Obj.zeroTy,
    lift3_eq_lift12 hrzD, liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1,
    liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)] at heva3
  have hres_e := BInhabT_Ev_rzPiLargeT_elim hΔ3 (liftTTy (litTy 3) hkrD Obj.zeroTy) (liftTTy (litTy 3) hrzD Obj.zeroTy)
    (liftTTy (litTy 3) hkrB (litTy 1)) (liftTTy (litTy 3) hrzB (litTy 1))
    (by otype : Tm envM Γ' (.bvar 3)) (by otype : Tm envM Γ' (.bvar 1)) (liftTTy (litTy 3) hkre Obj.zeroTy)
    (liftTTy (litTy 3) hce Obj.zeroTy) (bvarETy (litTy 2)) (bvarETy (litTy 1))
    hleuD hleuB hdkD3 hdrD3 hdkB3 hdrB3 hke_e3 hdce3 hka3 hda3 heve3 heva3
  have hnc3 := CtxNatCodeT_weak3 hΔ' hkrD natCodeTy hEv hρ' hnc
  have hsub := BInhabT_EvalSub_eta_app hΔ3 (liftListTTy (litTy 3) Obj.zeroTy hρ') hD' he' (bvarETy (litTy 1)) hnc3 hda3
  orw_ [liftT_subCodeT_litT hρ' (litTy 3) heta, liftT_subCodeT_litT hρ' (litTy 3) he'] at hsub
  have hdrB_i := by
    have h1_ty : Thm envM Γ' (instT (piE (liftT (lit 3) (krT (parSubT (extSubT θ.lift.lift.lift.lift) (S sh.lift.lift.lift.lift) B.lift.lift.lift.lift)
          (extSt (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift)) (lit 1)) predTyCode) (bvarE (lit 2)) zero =ₒ
        piE (instT (liftT (lit 3) (krT (parSubT (extSubT θ.lift.lift.lift.lift) (S sh.lift.lift.lift.lift) B.lift.lift.lift.lift)
          (extSt (parSubT θ.lift.lift.lift.lift sh.lift.lift.lift.lift D.lift.lift.lift.lift) st.lift.lift.lift.lift)) (lit 1)) (bvarE (lit 2)) zero) predTyCode) := by
      unfold piE tagT; orw_ [instT_forallE (liftTTy (litTy 3) hkrB (litTy 1)) predTyCodeTy (bvarETy (litTy 2)) Obj.zeroTy]
      rw [show S zero = lit 1 from rfl]; orw_ [instT_predTyCode (bvarETy (litTy 2)) (litTy 1)]
    have h1 := bcongr_ty h1_ty (bsubst0_nat hdrB3 hka3)
    have h2 := BDeriv.appDF hΔ3 (by otype) (by otype) (by otype) (by otype) (bvarETy (litTy 2)) (bvarETy (litTy 2)) hke_e3 hka3
    exact bcongr_inst_predTy (BDeriv.appDF hΔ3 (by otype) predTyCodeTy (by otype) (by otype) (by otype) (by otype) h1 h2)
  orw_ [instT_lift3_at1_bvar2 hrzB] at hdrB_i
  orw_ [instT_lift3_at1_bvar2 hrzB] at hres_e
  exact BInhabT_EvalSub_Ev (hdP := hdrB_i)
    (hd1 := BDeriv_appTT_defeq hΔ3 (by otype) (by otype) (bvarETy (litTy 1)) (bvarETy (litTy 1)) hdc_eta3 hda3)
    (hd2 := BDeriv_appTT_defeq hΔ3 (by otype) (by otype) (bvarETy (litTy 1)) (bvarETy (litTy 1)) hdce3 hda3)
    (hsub := hsub) (hev := hres_e) (by otype) (by otype) (by otype) (by otype)

private theorem ev_rule_eta_case4_zero {Γ : List VExpr} {Δ' st' A ke_eta ke_e c_eta ce P cP : VExpr}
    (hΔ' : Tm envM Γ Δ') (hst' : Tm envM Γ st') (hA : Tm envM Γ A)
    (hke_eta : Tm envM Γ ke_eta) (hke_e : Tm envM Γ ke_e)
    (hc_eta : Tm envM Γ c_eta) (hce : Tm envM Γ ce) (hP : Tm envM Γ P) (hcP : Tm envM Γ cP)
    (hc4 : Thm envM Γ (Case4HeadT A =ₒ zero))
    (hcb : Thm envM Γ (Case4BaseT A =ₒ zero))
    (hvm : Thm envM Γ (ValidMotive Δ' st' (fst (Obj.div 7 A)) P cP))
    (hkeq : Thm envM Γ (∀ₒ v, le1T v =ₒ zero →ₒ
        BDeriv natT Δ'.lift (instL1T ke_eta.lift v) (instL1T ke_e.lift v) (instL1T (krT A.lift st'.lift) v)))
    (hdc_eta : Thm envM Γ (BDeriv natT Δ' c_eta c_eta natCode))
    (hdce : Thm envM Γ (BDeriv natT Δ' ce ce natCode))
    (hsub : Thm envM Γ (BInhabT Δ' (EvalSubT (appTT c_eta cP) (appTT ce cP))))
    (he_m : Thm envM Γ
      ((flevelT (instT (snd (Obj.div 7 A)) P zero) (stγ st') =ₒ lit 1 →ₒ
          BInhabT Δ' (EvT (krT (instT (snd (Obj.div 7 A)) P zero) st') (appTT ce cP))) ∧ₒ
       (flevelT (instT (snd (Obj.div 7 A)) P zero) (stγ st') =ₒ lit 2 →ₒ
          BInhabT Δ' (EvT (appE (rzT (instT (snd (Obj.div 7 A)) P zero) st')
            (appE (instL1T ke_e (krLevelT P st')) (krT P st'))) (appTT ce cP))))) :
    Thm envM Γ
      ((flevelT (instT (snd (Obj.div 7 A)) P zero) (stγ st') =ₒ lit 1 →ₒ
          BInhabT Δ' (EvT (krT (instT (snd (Obj.div 7 A)) P zero) st') (appTT c_eta cP))) ∧ₒ
       (flevelT (instT (snd (Obj.div 7 A)) P zero) (stγ st') =ₒ lit 2 →ₒ
          BInhabT Δ' (EvT (appE (rzT (instT (snd (Obj.div 7 A)) P zero) st')
            (appE (instL1T ke_eta (krLevelT P st')) (krT P st'))) (appTT c_eta cP)))) := by
  have hvm' := ValidMotive_elim hvm
  have hPns := Thm.conjE1 (by otype) (by otype) hvm'
  have hvm1 := Thm.conjE2 (by otype) (by otype) hvm'
  have hPfl := Thm.conjE1 (by otype) (by otype) hvm1
  have hvm2 := Thm.conjE2 (by otype) (by otype) hvm1
  have hPok := Thm.conjE1 (by otype) (by otype) hvm2
  have hvm3 := Thm.conjE2 (by otype) (by otype) hvm2
  have hvm_cP := Thm.conjE2 (by otype) (by otype) hvm3
  have hPac := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hPok))
  obtain ⟨_, hu2cb, _⟩ := Case4BaseT_elim hA hcb
  have hpiA := Case4HeadT_is_pi hA hc4
  have hcb_pi : Thm envM Γ (Case4BaseT (piE (fst (Obj.div 7 A)) (snd (Obj.div 7 A))) =ₒ zero) := by
    orw_ [← hpiA]; exact hcb
  have hD_eq := Case4BaseT_dom_eq hA hcb
  have hu_tm : Tm envM Γ (Obj.div 7 (snd (Obj.div 7 (fst (Obj.div 7 A))))) := by otype
  have hD_fl3 : Thm envM Γ (flevelT (fst (Obj.div 7 A)) (stγ st') =ₒ lit 3) := by
    orw_ [hD_eq]; exact flevelT_motiveTyT_u2 hu_tm (stγTy hst') hu2cb
  have hk3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hPok)))).mp hD_fl3
  unfold KrCase3OK at hk3
  have hvl := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk3)
  have hkrP_raw := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk3)))
  have hrzP_raw := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk3)))
  have hdkP : Thm envM Γ (BDeriv natT Δ' (krT P st') (krT P st') (motiveTyT (krLevelT P st'))) :=
    bcongr_ty (by orw_ [hD_eq, krT_motiveTyT_u2 hu_tm hst' hu2cb, instL1T_motiveTyT_param0 (krLevelTTy hP hst')]) hkrP_raw
  have hdrP : Thm envM Γ (BDeriv natT Δ' (rzT P st') (rzT P st')
      (piE natCode (piE (appE (liftT (lit 1) (krT P st') zero) (bvarE zero)) predTyCode))) :=
    bcongr_ty (by orw_ [hD_eq]; exact rzFamTyT_motiveTyT hu_tm hst' (krTTy hP hst')) hrzP_raw
  have hbsB := BaseSmallTyOK_Case4BaseT_instP (by otype) (by otype) hP hΔ' hst' hcb_pi hPns hPfl hPac hvl hdkP hdrP
  have hbB := Thm.conjE1 (by otype) (by otype) hbsB
  unfold BaseTyOK at hbB
  have hdapp1 := BDeriv_appTT_defeq hΔ' hc_eta hc_eta hcP hcP hdc_eta hvm_cP
  have hdapp2 := BDeriv_appTT_defeq hΔ' hce hce hcP hcP hdce hvm_cP
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · ointro_c hf1
    olift_c he_m; olift_c hsub; olift_c hdapp1; olift_c hdapp2; olift_c hbB
    have hdP := (Thm.conjE1 (by otype) (by otype) hbB).mp hf1
    exact BInhabT_EvalSub_Ev (hdP := hdP) (hd1 := hdapp1) (hd2 := hdapp2)
      (hsub := hsub) (hev := (Thm.conjE1 (by otype) (by otype) he_m).mp hf1) (by otype) (by otype) (by otype) (by otype)
  · ointro_c hf2
    olift_c he_m; olift_c hsub; olift_c hdapp1; olift_c hdapp2; olift_c hbB; olift_c hkeq
    olift_c hvl; olift_c hdkP; olift_c hcb; olift_c hPfl; olift_c hPac
    have hinst := krT_inst_Case4BaseT_body (by otype) (by otype) (by otype) hcb hPfl hPac
    dsimp only at hinst
    have hsmB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hinst)
    have hkrB_eq := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hinst))
    have hex := ((Thm.conjE2 (by otype) (by otype) hbB).mp hf2).mp hsmB
    have hke_v0 := Thm.allE hkeq (by otype : Tm envM _ (krLevelT P.lift st'.lift)); onorm_c at hke_v0
    have hke_v := hke_v0.mp hvl
    have hA_v_pi := Case4BaseT_instL1T_krT_pi (by otype) (by otype : Tm envM _ st'.lift)
      (by otype : Tm envM _ (krLevelT P.lift st'.lift)) hcb
    have hke_app := BDeriv.appDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      (bcongr_ty hA_v_pi hke_v) hdkP
    have hke_app' := bcongr_ty (osymmM hkrB_eq) hke_app
    have hev := (Thm.conjE2 (by otype) (by otype) he_m).mp hf2
    refine Thm.exEHT (by otype) (by otype) hex (fun _ hw => ?_)
    onorm_c at hw ⊢; olift_c hke_app'; olift_c hke_app'; olift_c hdapp1; olift_c hdapp1
    olift_c hdapp2; olift_c hdapp2; olift_c hsub; olift_c hsub; olift_c hev; olift_c hev
    have hdr := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw)
    have happ12 := bcongr_inst_predTy
      (BDeriv.appDF (by otype) (by otype) predTyCodeTy (by otype) (by otype) (by otype) (by otype) hdr hke_app')
    have happ11 := BDeriv.trans (by otype) (by otype) (by otype) (by otype) predTyCodeTy happ12
      (BDeriv.symm (by otype) (by otype) (by otype) predTyCodeTy happ12)
    have hev' := BInhabT_Ev_defeq (by otype) (by otype) (by otype) (by otype) (by otype)
      (BDeriv.symm (by otype) (by otype) (by otype) predTyCodeTy happ12) hdapp2 hev
    exact BInhabT_EvalSub_Ev (hdP := happ11) (hd1 := hdapp1) (hd2 := hdapp2) (hsub := hsub) (hev := hev')
      (by otype) (by otype) (by otype) (by otype)

private theorem ev_rule_eta_case4_step {Γ : List VExpr} {Δ' st' A ke_eta ke_e c_eta ce a ca sp_tail : VExpr}
    (hΔ' : Tm envM Γ Δ') (hst' : Tm envM Γ st') (hA : Tm envM Γ A)
    (hke_eta : Tm envM Γ ke_eta) (hke_e : Tm envM Γ ke_e)
    (hc_eta : Tm envM Γ c_eta) (hce : Tm envM Γ ce)
    (ha : Tm envM Γ a) (hca : Tm envM Γ ca) (hsp_tail : Tm envM Γ sp_tail)
    (hch' : Thm envM Γ (CtxHygieneT Δ'))
    (hc4 : Thm envM Γ (Case4HeadT A =ₒ zero))
    (hnc4 : Thm envM Γ (¬ₒ (Case4BaseT A =ₒ zero)))
    (hva : Thm envM Γ (ValidSmallArg Δ' st' (fst (Obj.div 7 A)) a ca))
    (hkeq : Thm envM Γ (∀ₒ v, le1T v =ₒ zero →ₒ
      BDeriv natT Δ'.lift (instL1T ke_eta.lift v) (instL1T ke_e.lift v) (instL1T (krT A.lift st'.lift) v)))
    (hdc_eta : Thm envM Γ (BDeriv natT Δ' c_eta c_eta natCode))
    (hdce : Thm envM Γ (BDeriv natT Δ' ce ce natCode))
    (hsub : Thm envM Γ (BInhabT Δ' (EvalSubT (appTT c_eta ca) (appTT ce ca))))
    (he_rec : Thm envM Γ (EvCase4At sp_tail Δ' st' (instT (snd (Obj.div 7 A)) a zero)
      (appE ke_e (argT (fst (Obj.div 7 A)) a st')) (appTT ce ca))) :
    Thm envM Γ (EvCase4At sp_tail Δ' st' (instT (snd (Obj.div 7 A)) a zero)
      (appE ke_eta (argT (fst (Obj.div 7 A)) a st')) (appTT c_eta ca)) := by
  have hva' := ValidSmallArg_elim hva
  have hans := Thm.conjE1 (by otype) (by otype) hva'
  have hdca := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hva'))))
  obtain ⟨_, hBc4⟩ := Case4HeadT_nonbase_parts hA hc4 hnc4
  have hc4_inst := Case4HeadT_instT (by otype) ha Obj.zeroTy hBc4 hans
  have hkeq_inst : Thm envM Γ (∀ₒ v, le1T v =ₒ zero →ₒ
      BDeriv natT Δ'.lift
        (instL1T (appE ke_eta (argT (fst (Obj.div 7 A)) a st')).lift v)
        (instL1T (appE ke_e (argT (fst (Obj.div 7 A)) a st')).lift v)
        (instL1T (krT (instT (snd (Obj.div 7 A)) a zero).lift st'.lift) v)) := by
    have h := EvCase4At_step_keq hΔ' hst' hA hke_eta hke_e ha hca hch' hc4 hnc4 hkeq hva
    have hl : (krT (instT (snd (Obj.div 7 A)) a zero) st').lift =
        krT (instT (snd (Obj.div 7 A)) a zero).lift st'.lift := by
      simp only [VExpr.lift, krT_liftN]
    rw [hl] at h; exact h
  exact BInhabT_EvalSub_EvCase4At hsp_tail hΔ' hst' (instTTy (by otype) ha Obj.zeroTy)
    (appETy hke_eta (argTTy (by otype) ha hst'))
    (appETy hke_e (argTTy (by otype) ha hst'))
    (appTTTy hc_eta hca) (appTTTy hce hca)
    hch' hc4_inst hkeq_inst
    (BDeriv_appTT_defeq hΔ' hc_eta hc_eta hca hca hdc_eta hdca)
    (BDeriv_appTT_defeq hΔ' hce hce hca hca hdce hdca)
    hsub he_rec

private theorem ev_rule_eta_case4 {Γ : List VExpr} {Δ θ sh st ρ e D B : VExpr}
    (hΔ : Tm envM Γ Δ) (hθ : Tm envM Γ θ) (hsh : Tm envM Γ sh) (hst : Tm envM Γ st)
    (hρ : Tm envM Γ ρ) (he : Tm envM Γ e) (hD : Tm envM Γ D) (hB : Tm envM Γ B)
    (hc4_pi : Thm envM Γ (Case4HeadT (parSubT θ sh (tagT 7 5 (pair D B))) =ₒ zero))
    (hk4_bd : Thm envM Γ (∀ₒ v, le1T v =ₒ zero →ₒ
        BDeriv natT Δ.lift
          (instL1T (krT (parSubT θ.lift sh.lift (tagT 7 4 (pair D.lift (tagT 7 3 (pair (liftT (lit 1) e.lift zero) zero))))) st.lift) v)
          (instL1T (krT (parSubT θ.lift sh.lift e.lift) st.lift) v)
          (instL1T (krT (parSubT θ.lift sh.lift (tagT 7 5 (pair D.lift B.lift))) st.lift) v)))
    (hdc_eta : Thm envM Γ (BDeriv natT Δ
        (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero))))))
        (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))))) natCode))
    (hdce : Thm envM Γ (BDeriv natT Δ (subCodeT ρ zero (litT e)) (subCodeT ρ zero (litT e)) natCode))
    (hev4 : Thm envM Γ (EvCase4OK Δ (parSubT θ sh e) (parSubT θ sh (tagT 7 5 (pair D B))) st (subCodeT ρ zero (litT e))))
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (EvCase4OK Δ (parSubT θ sh (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))))
        (parSubT θ sh (tagT 7 5 (pair D B))) st
        (subCodeT ρ zero (litT (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero))))))) := by
  unfold EvCase4OK at hev4 ⊢
  ointro_c; ointro_c; ointro_c; ointro_c hpre; ointro_c hch'; ointro_c
  olift_c hc4_pi; olift_c hc4_pi; olift_c hc4_pi; olift_c hc4_pi; olift_c hc4_pi; olift_c hc4_pi
  olift_c hk4_bd; olift_c hk4_bd; olift_c hk4_bd; olift_c hk4_bd; olift_c hk4_bd; olift_c hk4_bd
  olift_c hdc_eta; olift_c hdc_eta; olift_c hdc_eta; olift_c hdc_eta; olift_c hdc_eta; olift_c hdc_eta
  olift_c hdce; olift_c hdce; olift_c hdce; olift_c hdce; olift_c hdce; olift_c hdce
  olift_c hev4; olift_c hev4; olift_c hev4; olift_c hev4; olift_c hev4; olift_c hev4
  olift_c hnc; olift_c hnc; olift_c hnc; olift_c hnc; olift_c hnc; olift_c hnc
  olift_c hpre; olift_c hpre; olift_c hch'
  let Γc := (fun {Γ} (_ : Thm envM Γ _) => Γ) hch'
  have hctx := PrefixLiftRel_to_CtxExtRel (by otype : Tm envM Γc (.bvar 5)) (by otype) (by otype) (by otype) (by otype) hpre
  have hlst := PrefixLiftRel_to_LiftStRel (by otype : Tm envM Γc (.bvar 5)) (by otype) (by otype) (by otype) (by otype) hpre
  have hev4_0 := Thm.allE (Thm.allE (Thm.allE hev4 (by otype : Tm envM Γc (.bvar 5)))
    (by otype : Tm envM Γc (.bvar 4))) (by otype : Tm envM Γc (.bvar 3))
  onorm_c at hev4_0
  have hev4_sp := Thm.allE ((hev4_0.mp hpre).mp hch') (by otype : Tm envM Γc (.bvar 0))
  onorm_c at hev4_sp
  have hsp : Tm envM Γc (.bvar 0) := by otype
  have hΔ' : Tm envM Γc (.bvar 4) := by otype
  have hst' : Tm envM Γc (.bvar 3) := by otype
  have hA' : Tm envM Γc (liftT (.bvar 5) (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift))) zero) := by otype
  have hke_e' : Tm envM Γc (liftT (.bvar 5) (krT (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift e.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift) zero) := by otype
  have hce' : Tm envM Γc (liftT (.bvar 5) (subCodeT ρ.lift.lift.lift.lift.lift.lift zero (litT e.lift.lift.lift.lift.lift.lift)) zero) := by otype
  have hke_eta' : Tm envM Γc (liftT (.bvar 5) (krT (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift zero) zero))))) st.lift.lift.lift.lift.lift.lift) zero) := by otype
  have hc_eta' : Tm envM Γc (liftT (.bvar 5) (subCodeT ρ.lift.lift.lift.lift.lift.lift zero (litT (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift zero) zero)))))) zero) := by otype
  have hu_e := (Thm.iffE1 (by otype) (by otype) (EvCase4At_unfold hsp hΔ' hst' hA' hke_e' hce')).mp hev4_sp
  refine (Thm.iffE2 (by otype) (by otype) (EvCase4At_unfold hsp hΔ' hst' hA' hke_eta' hc_eta')).mp ?_
  have hnatL : Thm envM Γc (liftT (.bvar 5) natCode zero =ₒ natCode) := by
    unfold natCode; exact liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (by otype : Tm envM Γc (.bvar 5)) Obj.zeroTy (le_refl Obj.zeroTy)
  have hdc_eta' := bcongr_ty hnatL (CtxExtRel_apply (by otype) (by otype) hΔ' (by otype) (by otype) natCodeTy hctx hdc_eta)
  have hdce' := bcongr_ty hnatL (CtxExtRel_apply (by otype) (by otype) hΔ' (by otype) (by otype) natCodeTy hctx hdce)
  have hnc' := CtxNatCodeT_weak_CtxExtRel (by otype) (by otype) hΔ' (by otype) hctx hnc
  have hc4_pi' := Case4HeadT_liftT (by otype) (by otype : Tm envM Γc (.bvar 5)) Obj.zeroTy hc4_pi
  let A_c := liftT (.bvar 5) (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift))) zero
  let ke_eta_c := liftT (.bvar 5) (krT (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift zero) zero))))) st.lift.lift.lift.lift.lift.lift) zero
  let ke_e_c := liftT (.bvar 5) (krT (parSubT θ.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift e.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift) zero
  have hkeq' : Thm envM Γc (∀ₒ v, le1T v =ₒ zero →ₒ
      BDeriv natT (VExpr.bvar 4).lift (instL1T ke_eta_c.lift v) (instL1T ke_e_c.lift v) (instL1T (krT A_c.lift (VExpr.bvar 3).lift) v)) := by
    dsimp only [Γc, A_c, ke_eta_c, ke_e_c] at hctx hlst ⊢
    ointro_c; ointro_c hlv; olift_c hk4_bd; olift_c hk4_bd; olift_c hctx; olift_c hctx; olift_c hlst; olift_c hlst
    have hbd0 := Thm.allE hk4_bd (by otype : Tm envM _ (.bvar 1)); onorm_c at hbd0
    have hbd := hbd0.mp hlv
    have hw := CtxExtRel_apply (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hctx hbd
    orw_ [LiftStRel_kr (by otype) (by otype) (by otype) (by otype) hlst,
      instL1T_liftT (by otype) (by otype) Obj.zeroTy (by otype),
      instL1T_liftT (by otype) (by otype) Obj.zeroTy (by otype),
      instL1T_liftT (by otype) (by otype) Obj.zeroTy (by otype)]
    exact hw
  dsimp only [Γc, A_c, ke_eta_c, ke_e_c] at hu_e hdc_eta' hdce' hnc' hc4_pi' hkeq' ⊢
  onorm_c at hkeq'
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · -- `sp = 0` (`Case4BaseT = 0`)
    ointro_c hsp0; ointro_c hcb; ointro_c; ointro_c; ointro_c hvm
    olift_c hu_e; olift_c hu_e; olift_c hu_e; olift_c hu_e; olift_c hu_e
    olift_c hch'; olift_c hch'; olift_c hch'; olift_c hch'; olift_c hch'
    olift_c hc4_pi'; olift_c hc4_pi'; olift_c hc4_pi'; olift_c hc4_pi'; olift_c hc4_pi'
    olift_c hkeq'; olift_c hkeq'; olift_c hkeq'; olift_c hkeq'; olift_c hkeq'
    olift_c hdc_eta'; olift_c hdc_eta'; olift_c hdc_eta'; olift_c hdc_eta'; olift_c hdc_eta'
    olift_c hdce'; olift_c hdce'; olift_c hdce'; olift_c hdce'; olift_c hdce'
    olift_c hnc'; olift_c hnc'; olift_c hnc'; olift_c hnc'; olift_c hnc'
    olift_c hsp0; olift_c hsp0; olift_c hsp0; olift_c hsp0
    olift_c hcb; olift_c hcb; olift_c hcb
    have he_m0 := Thm.allE (Thm.allE (((Thm.conjE1 (by otype) (by otype) hu_e).mp hsp0).mp hcb)
      (by otype : Tm envM _ (.bvar 2))) (by otype : Tm envM _ (.bvar 1)); onorm_c at he_m0
    have he_m := he_m0.mp hvm
    let Γvm := (fun {Γ} (_ : Thm envM Γ _) => Γ) hvm
    have hvm' := ValidMotive_elim hvm
    have hvm_cP := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hvm')))
    have hD_vm : Tm envM Γvm D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift := by otype
    have he_vm : Tm envM Γvm e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift := by otype
    have hρ_vm : Tm envM Γvm ρ.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift := by otype
    have hm_vm : Tm envM Γvm (.bvar 10) := by otype
    have heta_vm : Tm envM Γvm (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) zero)))) :=
      lamETy hD_vm (appETy (liftTTy (litTy 1) he_vm Obj.zeroTy) Obj.zeroTy)
    have hsub := BInhabT_EvalSub_eta_app (by otype : Tm envM Γvm (.bvar 9))
      (liftListTTy hm_vm Obj.zeroTy hρ_vm) hD_vm he_vm (by otype : Tm envM Γvm (.bvar 1)) hnc' hvm_cP
    orw_ [liftT_subCodeT_litT hρ_vm hm_vm heta_vm, liftT_subCodeT_litT hρ_vm hm_vm he_vm] at hsub
    let A_vm := liftT (.bvar 10) (parSubT θ.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) zero
    let ke_eta_vm := liftT (.bvar 10) (krT (parSubT θ.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) zero))))) st.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero
    let ke_e_vm := liftT (.bvar 10) (krT (parSubT θ.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero
    have hke_eta_vm : Tm envM Γvm ke_eta_vm := by otype
    have hke_e_vm : Tm envM Γvm ke_e_vm := by otype
    have hkeq_vm : Thm envM Γvm (∀ₒ v, le1T v =ₒ zero →ₒ
        BDeriv natT (VExpr.bvar 9).lift (instL1T ke_eta_vm.lift v) (instL1T ke_e_vm.lift v) (instL1T (krT A_vm.lift (VExpr.bvar 8).lift) v)) := by
      dsimp only [Γvm, A_vm, ke_eta_vm, ke_e_vm]; onorm_c; exact hkeq'
    dsimp only [Γvm, A_vm, ke_eta_vm, ke_e_vm] at hsub hke_eta_vm hke_e_vm hkeq_vm
    exact ev_rule_eta_case4_zero (hc4 := hc4_pi') (hcb := hcb) (hvm := hvm)
      (hke_eta := hke_eta_vm) (hke_e := hke_e_vm) (hkeq := hkeq_vm)
      (hdc_eta := hdc_eta') (hdce := hdce') (hsub := hsub) (he_m := he_m)
      (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
  · -- `sp = S (pair (pair a ca) sp_tail)`
    ointro_c; ointro_c; ointro_c; ointro_c hS; ointro_c hm5; ointro_c hnc4; ointro_c hva
    olift_c hu_e; olift_c hu_e; olift_c hu_e; olift_c hu_e; olift_c hu_e; olift_c hu_e; olift_c hu_e
    olift_c hch'; olift_c hch'; olift_c hch'; olift_c hch'; olift_c hch'; olift_c hch'; olift_c hch'
    olift_c hc4_pi'; olift_c hc4_pi'; olift_c hc4_pi'; olift_c hc4_pi'; olift_c hc4_pi'; olift_c hc4_pi'; olift_c hc4_pi'
    olift_c hkeq'; olift_c hkeq'; olift_c hkeq'; olift_c hkeq'; olift_c hkeq'; olift_c hkeq'; olift_c hkeq'
    olift_c hdc_eta'; olift_c hdc_eta'; olift_c hdc_eta'; olift_c hdc_eta'; olift_c hdc_eta'; olift_c hdc_eta'; olift_c hdc_eta'
    olift_c hdce'; olift_c hdce'; olift_c hdce'; olift_c hdce'; olift_c hdce'; olift_c hdce'; olift_c hdce'
    olift_c hnc'; olift_c hnc'; olift_c hnc'; olift_c hnc'; olift_c hnc'; olift_c hnc'; olift_c hnc'
    olift_c hS; olift_c hS; olift_c hS; olift_c hm5; olift_c hm5; olift_c hnc4
    have he_rec0 := Thm.allE (Thm.allE (Thm.allE (Thm.conjE2 (by otype) (by otype) hu_e)
      (by otype : Tm envM _ (.bvar 6))) (by otype : Tm envM _ (.bvar 5))) (by otype : Tm envM _ (.bvar 4))
    onorm_c at he_rec0
    have he_rec := (((he_rec0.mp hS).mp hm5).mp hnc4).mp hva
    have hva' := ValidSmallArg_elim hva
    have hdca := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hva'))))
    let Γva := (fun {Γ} (_ : Thm envM Γ _) => Γ) hva
    have hD_va : Tm envM Γva D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift := by otype
    have he_va : Tm envM Γva e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift := by otype
    have hρ_va : Tm envM Γva ρ.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift := by otype
    have hm_va : Tm envM Γva (.bvar 12) := by otype
    have heta_va : Tm envM Γva (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) zero)))) :=
      lamETy hD_va (appETy (liftTTy (litTy 1) he_va Obj.zeroTy) Obj.zeroTy)
    have hsub := BInhabT_EvalSub_eta_app (by otype : Tm envM Γva (.bvar 11))
      (liftListTTy hm_va Obj.zeroTy hρ_va) hD_va he_va (by otype : Tm envM Γva (.bvar 5)) hnc' hdca
    orw_ [liftT_subCodeT_litT hρ_va hm_va heta_va, liftT_subCodeT_litT hρ_va hm_va he_va] at hsub
    let A_va := liftT (.bvar 12) (parSubT θ.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) zero
    let ke_eta_va := liftT (.bvar 12) (krT (parSubT θ.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) zero))))) st.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero
    let ke_e_va := liftT (.bvar 12) (krT (parSubT θ.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero
    have hke_eta_va : Tm envM Γva ke_eta_va := by otype
    have hke_e_va : Tm envM Γva ke_e_va := by otype
    have hkeq_va : Thm envM Γva (∀ₒ v, le1T v =ₒ zero →ₒ
        BDeriv natT (VExpr.bvar 11).lift (instL1T ke_eta_va.lift v) (instL1T ke_e_va.lift v) (instL1T (krT A_va.lift (VExpr.bvar 10).lift) v)) := by
      dsimp only [Γva, A_va, ke_eta_va, ke_e_va]; onorm_c; exact hkeq'
    dsimp only [Γva, A_va, ke_eta_va, ke_e_va] at hsub hke_eta_va hke_e_va hkeq_va
    exact ev_rule_eta_case4_step (hch' := hch') (hc4 := hc4_pi') (hnc4 := hnc4) (hva := hva)
      (hke_eta := hke_eta_va) (hke_e := hke_e_va) (hkeq := hkeq_va)
      (hdc_eta := hdc_eta') (hdce := hdce') (hsub := hsub) (he_rec := he_rec)
      (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)

theorem ev_rule_eta {Γ : List VExpr} {g e D B : VExpr}
    (hg : Tm envM Γ g) (he : Tm envM Γ e) (hD : Tm envM Γ D) (hB : Tm envM Γ B)
    (hde : Thm envM Γ (BDeriv natT g e e (tagT 7 5 (pair D B))))
    (ihe : Thm envM Γ (evSoundP g e e (tagT 7 5 (pair D B)))) :
    Thm envM Γ (evSoundP g (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))) e (tagT 7 5 (pair D B))) := by
  unfold evSoundP at ihe ⊢
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hde; olift_c hde; olift_c hde; olift_c hde; olift_c hde; olift_c hde; olift_c hde
  olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe
  let Γc := (fun {Γ} (_ : Thm envM Γ _) => Γ) henv
  have ev := unpackEvEnv (by otype : Tm envM Γc (.bvar 6)) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henv
  have se0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihe
    (by otype : Tm envM Γc (.bvar 6))) (by otype : Tm envM Γc (.bvar 5))) (by otype : Tm envM Γc (.bvar 4)))
    (by otype : Tm envM Γc (.bvar 3))) (by otype : Tm envM Γc (.bvar 2))) (by otype : Tm envM Γc (.bvar 1))
  onorm_c at se0
  have se := se0.mp henv
  have heve := Thm.conjE1 (by otype) (by otype) se
  refine Thm.conjI (by otype) (by otype) ?_ heve
  have hd_eta := BDeriv.eta (by otype) (by otype) (by otype) (by otype) hde
  have hkr_eta := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype)
    (kr_sound_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      hd_eta (Thm.conjI (by otype) (by otype) ev.htf ev.hnbp)))
  have hwf_e := small_ty_wf_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hde (Thm.conjI (by otype) (by otype) ev.htf (Thm.conjI (by otype) (by otype) ev.hnbp ev.hest))
  have hbPi := Thm.conjE1 (by otype) (by otype) hwf_e
  have hsmPi := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwf_e)
  have hpsPi := parSubT_pi (by otype : Tm envM Γc (.bvar 4)) (by otype : Tm envM Γc (.bvar 3))
    (by otype : Tm envM Γc D.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm envM Γc B.lift.lift.lift.lift.lift.lift.lift)
  unfold piE at hpsPi
  have hok_ctx := CtxOkTyT_of_EnvData (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) ev.ed
  have hok_pi := bdefeq_okTyT_nat (by otype) (by otype) (by otype) (by otype) hde hok_ctx
  have hpi_cases := okTyT_pi_cases (by otype : Tm envM Γc D.lift.lift.lift.lift.lift.lift.lift)
    (by otype : Tm envM Γc B.lift.lift.lift.lift.lift.lift.lift) hok_pi
  have hΔc : Tm envM Γc (.bvar 6) := by otype
  have hρc : Tm envM Γc (.bvar 1) := by otype
  have hDc : Tm envM Γc D.lift.lift.lift.lift.lift.lift.lift := by otype
  have hec : Tm envM Γc e.lift.lift.lift.lift.lift.lift.lift := by otype
  have hb_etac : Tm envM Γc (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift.lift zero) zero)) := appETy (liftTTy (litTy 1) hec Obj.zeroTy) Obj.zeroTy
  have hlam_etac : Tm envM Γc (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift.lift zero) zero)))) := lamETy hDc hb_etac
  have hdc_eta := BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy hlam_etac) ev.hnc (BDeriv_litT_ty hΔc hlam_etac)
  have hdce := BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy hec) ev.hnc (BDeriv_litT_ty hΔc hec)
  have heval_eta : Thm envM Γc (BInhabT (.bvar 6)
      (EvalTT (subCodeT (.bvar 1) zero (litT (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift.lift zero) zero))))))
              (subCodeT (.bvar 1) zero (litT (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift.lift zero) zero)))))))) := by
    have hdcD := BDeriv_subCodeT_ty hΔc hρc Obj.zeroTy (litTTy hDc) ev.hnc (BDeriv_litT_ty hΔc hDc)
    have hdcb := BDeriv_subCodeT_ty hΔc hρc (litTy 1) (litTTy hb_etac) ev.hnc (BDeriv_litT_ty hΔc hb_etac)
    have hdlam := BDeriv_lamTT_defeq hΔc (by otype) (by otype) (by otype) (by otype) hdcD hdcb
    have heq := BInhabT_subCodeT_lam hΔc hρc hDc hb_etac Obj.zeroTy ev.hnc
    unfold lamE at heq; rw [show S zero = lit 1 from rfl] at heq
    have hlam_ev := BInhabT_EvalT_lam hΔc (by otype) (by otype) hdcD hdcb
    exact BInhabT_EvalT_congr hΔc (by otype) (by otype) (by otype) (by otype) hdlam hdc_eta hdlam hdc_eta
      (BInhabT_EqNT_symm hΔc (by otype) (by otype) hdc_eta hdlam heq)
      (BInhabT_EqNT_symm hΔc (by otype) (by otype) hdc_eta hdlam heq) hlam_ev
  have hnc := ev.hnc; have hcs := ev.ed.hcs; have hfl := ev.ed.hfl; have hle3 := ev.ed.hle3
  have hc3 := ev.ed.hc3; have hc4 := ev.ed.hc4; have hsn := ev.ed.hsn; have hfv := ev.ed.hfv; have hnsv := ev.ed.hnsv
  unfold EvCasesOK EvCasesSmallOK at heve ⊢
  have heve_sm := Thm.conjE1 (by otype) (by otype) heve
  have heve_1 := Thm.conjE1 (by otype) (by otype) heve_sm
  have heve_2 := Thm.conjE2 (by otype) (by otype) heve_sm
  have heve_4 := Thm.conjE2 (by otype) (by otype) heve
  refine Thm.conjI (by otype) (by otype) (Thm.conjI (by otype) (by otype) ?_ ?_) ?_
  · -- Case 1: `flevel (parSubT θ sh (piE D B)) = 1`
    dsimp only [Γc] at hde hsmPi hpsPi hpi_cases hdc_eta hdce heval_eta heve_1 hnc hcs hfl hle3 hc3 hc4 hsn hnsv ⊢
    ointro_c hf1
    olift_c hde; olift_c hsmPi; olift_c hpsPi; olift_c hpi_cases
    olift_c hdc_eta; olift_c hdce; olift_c heval_eta; olift_c heve_1; olift_c hnc; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn; olift_c hnsv
    have heve1 := heve_1.mp hf1
    orw_ [hpsPi] at hf1; orw_ [hpsPi] at hsmPi; orw_ [hpsPi] at heve1; orw_ [hpsPi]
    have hDns : Thm envM _ (NoLargeSortT D.lift.lift.lift.lift.lift.lift.lift.lift =ₒ zero) :=
      Thm.disjEH (by otype) (by otype) (by otype) hpi_cases
        (fun hA => by onorm_c at hA ⊢; exact Thm.conjE1 (by otype) (by otype) hA)
        (fun hB => by
          onorm_c at hB ⊢; olift_c hf1; olift_c hde
          olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn
          let ΓB := (fun {Γ} (_ : Thm envM Γ _) => Γ) hB
          have hcb := Case4BaseT_of_largeDom_pi (by otype) (by otype) (by otype) (by otype) (by otype) (by otype : Tm envM ΓB (.bvar 7))
            hde hcs hfl hle3 hc3 hc4 hsn (Thm.conjE1 (by otype) (by otype) hB)
          have hcb' : Thm envM ΓB (Case4BaseT (parSubT (.bvar 6) (.bvar 5) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift))) =ₒ zero) := by
            orw_ [Case4BaseT_closed_parSubT (by otype) (by otype) (by otype) hcb]; exact hcb
          have hps' := parSubT_pi (by otype : Tm envM ΓB (.bvar 6)) (by otype : Tm envM ΓB (.bvar 5))
            (by otype : Tm envM ΓB D.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (by otype : Tm envM ΓB B.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          unfold piE at hps'; orw_ [hps'] at hcb'
          have hf2 := Thm.conjE1 (by otype) (by otype) (Case4BaseT_flevel2_isLarge_pos (by otype) (by otype : Tm envM _ (stγ (.bvar 4))) hcb')
          orw_ [hf2] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype))
    let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hf1
    have hD'ns := NoLargeSortT_parSubT' (θ := .bvar 5) (sh := .bvar 4) hDns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
    have hD'sm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm envM Γ1 (stγ (.bvar 3))) hD'ns
    have hB1 : Thm envM Γ1 (flevelT (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)
        (S (pair (sub (flevelT (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3))) (lit 1)) (stγ (.bvar 3)))) =ₒ lit 1) := by
      have h := hf1; orw_ [flevelT_forallE (by otype) (by otype) (by otype)] at h; exact h
    dsimp only [Γ1] at hD'sm hB1 ⊢
    have hsm_pi := ((SmallTyOK_pi_mp
      (by otype : Tm envM _ (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
      (by otype : Tm envM _ (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift))
      (by otype : Tm envM _ (.bvar 7)) (by otype : Tm envM _ (.bvar 3)) hsmPi).mp hD'ns).mp (Thm.disjI1 (by otype) (by otype) hf1)
    have hbD := Thm.conjE1 (by otype) (by otype) hsm_pi
    have hbB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hsm_pi)
    have hD'1or2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hsm_pi))
    refine Thm.disjEH (by otype) (by otype) (by otype) hD'1or2 ?_ ?_
    · intro hD1
      olift_c hB1; olift_c hbD; olift_c hbB; olift_c hdc_eta; olift_c hdce; olift_c heval_eta; olift_c heve1; olift_c hnc
      onorm_c at hD1 ⊢
      exact ev_rule_eta_case1_d1 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        hB1 hD1 hbD hbB hdc_eta hdce heval_eta heve1 hnc
    · intro hD2
      olift_c hB1; olift_c hbD; olift_c hbB; olift_c hD'sm; olift_c hdc_eta; olift_c hdce; olift_c heval_eta; olift_c heve1; olift_c hnc
      onorm_c at hD2 ⊢
      exact ev_rule_eta_case1_d2 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        hB1 hD2 hD'sm hbD hbB hdc_eta hdce heval_eta heve1 hnc
  · -- Case 2: `flevel (parSubT θ sh (piE D B)) = 2 ∧ isLarge = 0`
    dsimp only [Γc] at hde hkr_eta hbPi hsmPi hpsPi hpi_cases hdc_eta hdce heval_eta heve_2 hnc hcs hfl hle3 hc3 hc4 hsn hnsv ⊢
    ointro_c hf2; ointro_c hsm
    olift_c hde; olift_c hde; olift_c hkr_eta; olift_c hkr_eta; olift_c hbPi; olift_c hbPi
    olift_c hsmPi; olift_c hsmPi; olift_c hpsPi; olift_c hpsPi; olift_c hpi_cases; olift_c hpi_cases
    olift_c hdc_eta; olift_c hdc_eta; olift_c hdce; olift_c hdce; olift_c heval_eta; olift_c heval_eta
    olift_c heve_2; olift_c heve_2; olift_c hnc; olift_c hnc
    olift_c hcs; olift_c hcs; olift_c hfl; olift_c hfl
    olift_c hle3; olift_c hle3; olift_c hc3; olift_c hc3; olift_c hc4; olift_c hc4; olift_c hsn; olift_c hsn
    olift_c hnsv; olift_c hnsv; olift_c hf2
    have heve2 := (heve_2.mp hf2).mp hsm
    unfold KrCasesOK at hkr_eta
    have hk2 := ((Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkr_eta)).mp hf2).mp hsm
    have hke_eq := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk2)
    unfold BaseTyOK at hbPi
    have hex_pi := ((Thm.conjE2 (by otype) (by otype) hbPi).mp hf2).mp hsm
    refine Thm.exEHT (by otype) (by otype) hex_pi (fun _ hwPi => ?_)
    onorm_c at hwPi ⊢
    olift_c hde; olift_c hde; olift_c hke_eq; olift_c hke_eq; olift_c hsmPi; olift_c hsmPi
    olift_c hpsPi; olift_c hpsPi; olift_c hpi_cases; olift_c hpi_cases
    olift_c hdc_eta; olift_c hdc_eta; olift_c hdce; olift_c hdce; olift_c heval_eta; olift_c heval_eta
    olift_c heve2; olift_c heve2; olift_c hnc; olift_c hnc
    olift_c hcs; olift_c hcs; olift_c hfl; olift_c hfl
    olift_c hle3; olift_c hle3; olift_c hc3; olift_c hc3; olift_c hc4; olift_c hc4; olift_c hsn; olift_c hsn
    olift_c hnsv; olift_c hnsv; olift_c hf2; olift_c hf2; olift_c hsm; olift_c hsm
    let Γ2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hwPi
    have hdrPi := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwPi)
    have hke_e := BDeriv.trans (by otype) (by otype) (by otype) (by otype) (by otype)
      (BDeriv.symm (by otype) (by otype) (by otype) (by otype) hke_eq) hke_eq
    have hdP_eq : Thm envM Γ2 (BDeriv natT (.bvar 10) (appE (rzT (parSubT (.bvar 8) (.bvar 7) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 6))
          (krT (parSubT (.bvar 8) (.bvar 7) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 6)))
        (appE (rzT (parSubT (.bvar 8) (.bvar 7) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 6))
          (krT (parSubT (.bvar 8) (.bvar 7) (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) zero))))) (.bvar 6))) predTyCode) :=
      bcongr_inst_predTy
        (BDeriv.appDF (by otype) (by otype) predTyCodeTy (by otype) (by otype) (by otype) (by otype) hdrPi
          (BDeriv.symm (by otype) (by otype) (by otype) (by otype) hke_eq))
    refine BInhabT_Ev_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hdP_eq hdc_eta ?_
    orw_ [hpsPi] at hf2; orw_ [hpsPi] at hsm; orw_ [hpsPi] at hsmPi; orw_ [hpsPi] at hke_e; orw_ [hpsPi] at heve2; orw_ [hpsPi]
    have hDns : Thm envM Γ2 (NoLargeSortT D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift =ₒ zero) :=
      Thm.disjEH (by otype) (by otype) (by otype) hpi_cases
        (fun hA => by onorm_c at hA ⊢; exact Thm.conjE1 (by otype) (by otype) hA)
        (fun hB => by
          dsimp only [Γ2] at hB ⊢
          onorm_c at hB ⊢; olift_c hsm; olift_c hde
          olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn
          let ΓB2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hB
          have hcb := Case4BaseT_of_largeDom_pi (by otype) (by otype) (by otype) (by otype) (by otype) (by otype : Tm envM ΓB2 (.bvar 10))
            hde hcs hfl hle3 hc3 hc4 hsn (Thm.conjE1 (by otype) (by otype) hB)
          have hcb' : Thm envM ΓB2 (Case4BaseT (parSubT (.bvar 9) (.bvar 8) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))) =ₒ zero) := by
            orw_ [Case4BaseT_closed_parSubT (by otype) (by otype) (by otype) hcb]; exact hcb
          have hps' := parSubT_pi (by otype : Tm envM ΓB2 (.bvar 9)) (by otype : Tm envM ΓB2 (.bvar 8))
            (by otype : Tm envM ΓB2 D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (by otype : Tm envM ΓB2 B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          unfold piE at hps'; orw_ [hps'] at hcb'
          have hlg := Thm.conjE2 (by otype) (by otype) (Case4BaseT_flevel2_isLarge_pos (by otype) (by otype : Tm envM ΓB2 (stγ (.bvar 7))) hcb')
          orw_ [hsm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
    have hD'ns := NoLargeSortT_parSubT' (θ := .bvar 8) (sh := .bvar 7) hDns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
    have hD'sm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm envM Γ2 (stγ (.bvar 6))) hD'ns
    have hB2 : Thm envM Γ2 (flevelT (parSubT (extSubT (.bvar 8)) (S (.bvar 7)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (S (pair (sub (flevelT (parSubT (.bvar 8) (.bvar 7) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 6))) (lit 1)) (stγ (.bvar 6)))) =ₒ lit 2) := by
      have h := hf2; orw_ [flevelT_forallE (by otype) (by otype) (by otype)] at h; exact h
    have hBsm : Thm envM Γ2 (isLargeT (parSubT (extSubT (.bvar 8)) (S (.bvar 7)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (S (pair (sub (flevelT (parSubT (.bvar 8) (.bvar 7) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 6))) (lit 1)) (stγ (.bvar 6)))) =ₒ zero) := by
      have h : Thm envM Γ2 (isLargeT (piE (parSubT (.bvar 8) (.bvar 7) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
          (parSubT (extSubT (.bvar 8)) (S (.bvar 7)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 6)) =ₒ zero) := hsm
      orw_ [isLargeT_pi (by otype) (by otype) (by otype), hB2, lit_sub 2 1, hD'sm, ifzT_zero] at h
      rw [show lit 1 = S zero from rfl] at h; orw_ [ifzT_succ] at h; exact h
    dsimp only [Γ2] at hdP_eq hDns hD'sm hB2 hBsm ⊢
    have hsm_pi := ((SmallTyOK_pi_mp
      (by otype : Tm envM _ (parSubT (.bvar 8) (.bvar 7) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
      (by otype : Tm envM _ (parSubT (extSubT (.bvar 8)) (S (.bvar 7)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
      (by otype : Tm envM _ (.bvar 10)) (by otype : Tm envM _ (.bvar 6)) hsmPi).mp hD'ns).mp (Thm.disjI2 (by otype) (by otype) (Thm.conjI (by otype) (by otype) hf2 hsm))
    have hbD := Thm.conjE1 (by otype) (by otype) hsm_pi
    have hbB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hsm_pi)
    have hD'1or2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hsm_pi))
    have hkr_pi : Thm envM Γ2 (krT (piE (parSubT (.bvar 8) (.bvar 7) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
        (parSubT (extSubT (.bvar 8)) (S (.bvar 7)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 6) =ₒ
        piE (domT (parSubT (.bvar 8) (.bvar 7) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 6))
          (krT (parSubT (extSubT (.bvar 8)) (S (.bvar 7)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)
            (extSt (parSubT (.bvar 8) (.bvar 7) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 6)))) := by
      have hne21 : Thm envM Γ2 (zero <ₒ eqzT (lit 2) (lit 1)) := eqzT_pos_of_ne (litTy 2) (litTy 1) (lit_ne (by decide))
      orw_ [krT_pi (by otype) (by otype) (by otype), hB2]
      rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ]
      rw [show S (lit 1) = lit 2 from rfl]; orw_ [ifzT_of_pos (hpos := hne21)]
      unfold domT; orefl
    dsimp only [Γ2] at hkr_pi
    unfold piE at hkr_pi; orw_ [hkr_pi] at hke_e
    refine Thm.disjEH (by otype) (by otype) (by otype) hD'1or2 ?_ ?_
    · intro hD1
      olift_c hB2; olift_c hBsm; olift_c hbD; olift_c hbB; olift_c hke_e; olift_c hdc_eta; olift_c hdce; olift_c heval_eta; olift_c heve2; olift_c hnc
      onorm_c at hD1 ⊢
      exact ev_rule_eta_case2_d1 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        hB2 hBsm hD1 hbD hbB hke_e hdc_eta hdce heval_eta heve2 hnc
    · intro hD2
      olift_c hB2; olift_c hBsm; olift_c hbD; olift_c hbB; olift_c hD'sm; olift_c hke_e; olift_c hdc_eta; olift_c hdce; olift_c heval_eta; olift_c heve2; olift_c hnc
      onorm_c at hD2 ⊢
      exact ev_rule_eta_case2_d2 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        hB2 hBsm hD2 hD'sm hbD hbB hke_e hdc_eta hdce heval_eta heve2 hnc
  · -- Case 4: `flevel (parSubT θ sh (piE D B)) = 2 ∧ 0 < isLarge`
    dsimp only [Γc] at hde hkr_eta hdc_eta hdce heve_4 hnc hcs hfl hc4 hfv hnsv ⊢
    ointro_c hf2; ointro_c hlg
    olift_c hde; olift_c hde; olift_c hkr_eta; olift_c hkr_eta; olift_c hdc_eta; olift_c hdc_eta
    olift_c hdce; olift_c hdce; olift_c heve_4; olift_c heve_4
    olift_c hnc; olift_c hnc; olift_c hcs; olift_c hcs; olift_c hfl; olift_c hfl
    olift_c hc4; olift_c hc4
    olift_c hfv; olift_c hfv; olift_c hnsv; olift_c hnsv; olift_c hf2
    let Γe4_0 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hlg
    have hc4_pi : Thm envM Γe4_0 (Case4HeadT (parSubT (.bvar 6) (.bvar 5) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift.lift.lift))) =ₒ zero) := by
      have hf2' := hf2; have hlg' := hlg
      orw_ [flevelT_parSubT_st (θ := .bvar 6) (sh := .bvar 5) (γ := .bvar 7) (st := .bvar 4) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hf2'
      orw_ [isLargeT_parSubT_st (θ := .bvar 6) (sh := .bvar 5) (γ := .bvar 7) (st := .bvar 4) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])) (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hlg'
      exact Case4HeadT_parSubT' (θ := .bvar 6) (sh := .bvar 5)
        (bdefeq_Case4HeadT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hde hcs hfl hc4 hlg' hf2')
        (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
    dsimp only [Γe4_0] at hc4_pi ⊢
    unfold KrCasesOK at hkr_eta
    have hk4 := ((Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkr_eta))).mp hf2).mp hlg
    have hk4_bd := Thm.conjE1 (by otype) (by otype) hk4
    onorm_c at hk4_bd
    have hev4 := (heve_4.mp hf2).mp hlg
    exact ev_rule_eta_case4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      hc4_pi hk4_bd hdc_eta hdce hev4 hnc

end RealizeRulesSec

end Incomplete.RealizeObj
