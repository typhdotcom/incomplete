module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.RealizeRules

/-!
# Recursor Core Lemmas (`RealizeRecCore`)

Shared `BDeriv`/`BInhabT`/`krT`/`rzT` helper lemmas for `Nat.rec`, `recTyT`, `iotaZeroTyT`,
and `iotaSuccTyT`, supporting `ev_rec_u1`, `ev_rec_u2`, and `ev_rule_constDF` in `RealizeRec.lean`.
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

section RealizeRecCoreSec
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


/-! #### 3.10 `constDF` (`Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec.{u}`) -/

noncomputable def rM_u1 : VExpr :=
  rzPiLargeT natCode rzNatCode predTyCode (lamE predTyCode truePredCode)

noncomputable def kS_u1 : VExpr :=
  krPiPropLargeT natCode rzNatCode
    (krPiPropSmallT (appE (bvarE (lit 2)) (bvarE zero))
      (appE (bvarE (lit 3)) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))

noncomputable def kRec_u1 : VExpr :=
  krPiPropLargeT relTyCode rM_u1
    (krPiPropSmallT (appE (bvarE zero) (numT (encExpr Incomplete.zero)))
      (krPiPropSmallT kS_u1
        (krPiPropLargeT natCode rzNatCode (appE (bvarE (lit 3)) (bvarE zero)))))

noncomputable def kIz_u1 : VExpr :=
  krPiPropLargeT relTyCode rM_u1
    (krPiPropSmallT (appE (bvarE zero) (numT (encExpr Incomplete.zero)))
      (krPiPropSmallT kS_u1 (appE (bvarE (lit 2)) (numT (encExpr Incomplete.zero)))))

noncomputable def kIs_u1 : VExpr :=
  krPiPropLargeT relTyCode rM_u1
    (krPiPropSmallT (appE (bvarE zero) (numT (encExpr Incomplete.zero)))
      (krPiPropSmallT kS_u1
        (krPiPropLargeT natCode rzNatCode
          (appE (bvarE (lit 3)) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))))

@[obj_simp] theorem rM_u1_liftN {m k : Nat} : rM_u1.liftN m k = rM_u1 := by
  simp only [rM_u1, obj_simp]
@[obj_simp] theorem rM_u1_inst {x : VExpr} {k : Nat} : rM_u1.inst x k = rM_u1 := by
  simp only [rM_u1, obj_simp]
@[obj_simp] theorem kS_u1_liftN {m k : Nat} : kS_u1.liftN m k = kS_u1 := by
  simp only [kS_u1, obj_simp]
@[obj_simp] theorem kS_u1_inst {x : VExpr} {k : Nat} : kS_u1.inst x k = kS_u1 := by
  simp only [kS_u1, obj_simp]
@[obj_simp] theorem kRec_u1_liftN {m k : Nat} : kRec_u1.liftN m k = kRec_u1 := by
  simp only [kRec_u1, obj_simp]
@[obj_simp] theorem kRec_u1_inst {x : VExpr} {k : Nat} : kRec_u1.inst x k = kRec_u1 := by
  simp only [kRec_u1, obj_simp]
@[obj_simp] theorem kIz_u1_liftN {m k : Nat} : kIz_u1.liftN m k = kIz_u1 := by
  simp only [kIz_u1, obj_simp]
@[obj_simp] theorem kIz_u1_inst {x : VExpr} {k : Nat} : kIz_u1.inst x k = kIz_u1 := by
  simp only [kIz_u1, obj_simp]
@[obj_simp] theorem kIs_u1_liftN {m k : Nat} : kIs_u1.liftN m k = kIs_u1 := by
  simp only [kIs_u1, obj_simp]
@[obj_simp] theorem kIs_u1_inst {x : VExpr} {k : Nat} : kIs_u1.inst x k = kIs_u1 := by
  simp only [kIs_u1, obj_simp]

theorem rM_u1Ty {Γ : List VExpr} : Tm envM Γ rM_u1 := by unfold rM_u1; otype
theorem kS_u1Ty {Γ : List VExpr} : Tm envM Γ kS_u1 := by unfold kS_u1; otype

local macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact rM_u1Ty)
local macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact kS_u1Ty)

theorem kRec_u1Ty {Γ : List VExpr} : Tm envM Γ kRec_u1 := by unfold kRec_u1; otype
theorem kIz_u1Ty {Γ : List VExpr} : Tm envM Γ kIz_u1 := by unfold kIz_u1; otype
theorem kIs_u1Ty {Γ : List VExpr} : Tm envM Γ kIs_u1 := by unfold kIs_u1; otype

local macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact kRec_u1Ty)
local macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact kIz_u1Ty)
local macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact kIs_u1Ty)

theorem instT_appE {Γ : List VExpr} {f a x k : VExpr}
    (hf : Tm envM Γ f) (ha : Tm envM Γ a) (hx : Tm envM Γ x) (hk : Tm envM Γ k) :
    Thm envM Γ (instT (appE f a) x k =ₒ appE (instT f x k) (instT a x k)) := by
  unfold appE; exact instT_app hf ha hx hk

theorem instT_natCode {Γ : List VExpr} {x k : VExpr} (hx : Tm envM Γ x) (hk : Tm envM Γ k) :
    Thm envM Γ (instT natCode x k =ₒ natCode) := by
  unfold natCode; exact instT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) hx hk (zero_le hk)

theorem instT_rzNatCode {Γ : List VExpr} {x k : VExpr} (hx : Tm envM Γ x) (hk : Tm envM Γ k) :
    Thm envM Γ (instT rzNatCode x k =ₒ rzNatCode) := by
  unfold rzNatCode
  have hcl : rzNat.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) (rzNatTy (env := bounded natEnv) (Γ := []))).1
  exact instT_closed_expr rzNat 0 hcl hx hk (zero_le hk)

theorem recConstTTy {Γ : List VExpr} {l : VExpr} (hl : Tm envM Γ l) :
    Tm envM Γ (recConstT l) := by unfold recConstT; otype

theorem liftT_recConstT {Γ : List VExpr} {m u k : VExpr}
    (hm : Tm envM Γ m) (hu : Tm envM Γ u) (hk : Tm envM Γ k) :
    Thm envM Γ (liftT m (recConstT u) k =ₒ recConstT u) := liftT_recConstT' hm hu hk

theorem instT_recConstT {Γ : List VExpr} {u a k : VExpr}
    (hu : Tm envM Γ u) (ha : Tm envM Γ a) (hk : Tm envM Γ k) :
    Thm envM Γ (instT (recConstT u) a k =ₒ recConstT u) := by
  unfold recConstT tagT; exact instT_const (by otype) ha hk

theorem bapp {Γ : List VExpr} {g D B f1 f2 a1 a2 : VExpr}
    (hf : Thm envM Γ (BDeriv natT g f1 f2 (piE D B)))
    (ha : Thm envM Γ (BDeriv natT g a1 a2 D))
    (hg : Tm envM Γ g := by otype) (hD : Tm envM Γ D := by otype) (hB : Tm envM Γ B := by otype)
    (hf1 : Tm envM Γ f1 := by otype) (hf2 : Tm envM Γ f2 := by otype)
    (ha1 : Tm envM Γ a1 := by otype) (ha2 : Tm envM Γ a2 := by otype) :
    Thm envM Γ (BDeriv natT g (appE f1 a1) (appE f2 a2) (instT B a1 zero)) :=
  BDeriv.appDF hg hD hB hf1 hf2 ha1 ha2 hf ha

theorem btrans {Γ : List VExpr} {g e1 m e2 A : VExpr}
    (h1 : Thm envM Γ (BDeriv natT g e1 m A))
    (h2 : Thm envM Γ (BDeriv natT g m e2 A))
    (hg : Tm envM Γ g := by otype) (he1 : Tm envM Γ e1 := by otype)
    (hm : Tm envM Γ m := by otype) (he2 : Tm envM Γ e2 := by otype) (hA : Tm envM Γ A := by otype) :
    Thm envM Γ (BDeriv natT g e1 e2 A) :=
  BDeriv.trans hg he1 hm he2 hA h1 h2

theorem bsymm {Γ : List VExpr} {g e1 e2 A : VExpr}
    (h : Thm envM Γ (BDeriv natT g e1 e2 A))
    (hg : Tm envM Γ g := by otype) (he1 : Tm envM Γ e1 := by otype)
    (he2 : Tm envM Γ e2 := by otype) (hA : Tm envM Γ A := by otype) :
    Thm envM Γ (BDeriv natT g e2 e1 A) :=
  BDeriv.symm hg he2 he1 hA h

theorem bbeta {Γ : List VExpr} {g D b B a : VExpr}
    (hb : Thm envM Γ (BDeriv natT (S (pair D g)) b b B))
    (ha : Thm envM Γ (BDeriv natT g a a D))
    (hg : Tm envM Γ g := by otype) (hD : Tm envM Γ D := by otype)
    (hbT : Tm envM Γ b := by otype) (hBT : Tm envM Γ B := by otype) (haT : Tm envM Γ a := by otype) :
    Thm envM Γ (BDeriv natT g (appE (lamE D b) a) (instT b a zero) (instT B a zero)) :=
  BDeriv.beta hg hD hbT hBT haT hb ha

theorem blam {Γ : List VExpr} {g u D1 D2 b1 b2 B : VExpr}
    (hD : Thm envM Γ (BDeriv natT g D1 D2 (sortE u)))
    (hb : Thm envM Γ (BDeriv natT (S (pair D1 g)) b1 b2 B))
    (hg : Tm envM Γ g := by otype) (hu : Tm envM Γ u := by otype)
    (hD1 : Tm envM Γ D1 := by otype) (hD2 : Tm envM Γ D2 := by otype)
    (hb1 : Tm envM Γ b1 := by otype) (hb2 : Tm envM Γ b2 := by otype) (hB : Tm envM Γ B := by otype) :
    Thm envM Γ (BDeriv natT g (lamE D1 b1) (lamE D2 b2) (piE D1 B)) :=
  BDeriv.lamDF hg hu hD1 hD2 hb1 hb2 hB hD hb

theorem bappTT {Γ : List VExpr} {g f1 f2 a1 a2 : VExpr}
    (hf : Thm envM Γ (BDeriv natT g f1 f2 natCode))
    (ha : Thm envM Γ (BDeriv natT g a1 a2 natCode))
    (hg : Tm envM Γ g := by otype) (hf1 : Tm envM Γ f1 := by otype) (hf2 : Tm envM Γ f2 := by otype)
    (ha1 : Tm envM Γ a1 := by otype) (ha2 : Tm envM Γ a2 := by otype) :
    Thm envM Γ (BDeriv natT g (appTT f1 a1) (appTT f2 a2) natCode) :=
  BDeriv_appTT_defeq hg hf1 hf2 ha1 ha2 hf ha

theorem bev_ty {Γ : List VExpr} {g P1 P2 c1 c2 : VExpr}
    (hp : Thm envM Γ (BDeriv natT g P1 P2 predTyCode))
    (hc : Thm envM Γ (BDeriv natT g c1 c2 natCode))
    (hg : Tm envM Γ g := by otype) (hP1 : Tm envM Γ P1 := by otype) (hP2 : Tm envM Γ P2 := by otype)
    (hc1 : Tm envM Γ c1 := by otype) (hc2 : Tm envM Γ c2 := by otype) :
    Thm envM Γ (BDeriv natT g (EvT P1 c1) (EvT P2 c2) (lit 1)) :=
  BDeriv_EvT_defeq hg hP1 hP2 hc1 hc2 hp hc

theorem bev_defeq {Γ : List VExpr} {g P1 P2 c1 c2 : VExpr}
    (hp : Thm envM Γ (BDeriv natT g P1 P2 predTyCode))
    (hc : Thm envM Γ (BDeriv natT g c1 c2 natCode))
    (h : Thm envM Γ (BInhabT g (EvT P1 c1)))
    (hg : Tm envM Γ g := by otype) (hP1 : Tm envM Γ P1 := by otype) (hP2 : Tm envM Γ P2 := by otype)
    (hc1 : Tm envM Γ c1 := by otype) (hc2 : Tm envM Γ c2 := by otype) :
    Thm envM Γ (BInhabT g (EvT P2 c2)) :=
  BInhabT_Ev_defeq hg hP1 hP2 hc1 hc2 hp hc h

theorem bweak1 {Γ : List VExpr} (D : VExpr) {g e1 e2 A : VExpr}
    (h : Thm envM Γ (BDeriv natT g e1 e2 A))
    (hg : Tm envM Γ g := by otype) (hD : Tm envM Γ D := by otype)
    (he1 : Tm envM Γ e1 := by otype) (he2 : Tm envM Γ e2 := by otype) (hA : Tm envM Γ A := by otype) :
    Thm envM Γ (BDeriv natT (S (pair D g)) (liftT (lit 1) e1 zero) (liftT (lit 1) e2 zero) (liftT (lit 1) A zero)) :=
  bweak1_cons D hg hD he1 he2 hA h

theorem bweak_ext {Γ : List VExpr} {m g1 g2 e1 e2 A : VExpr}
    (hctx : Thm envM Γ (CtxExtRel m g1 g2))
    (h : Thm envM Γ (BDeriv natT g1 e1 e2 A))
    (hm : Tm envM Γ m := by otype) (hg1 : Tm envM Γ g1 := by otype) (hg2 : Tm envM Γ g2 := by otype)
    (he1 : Tm envM Γ e1 := by otype) (he2 : Tm envM Γ e2 := by otype) (hA : Tm envM Γ A := by otype) :
    Thm envM Γ (BDeriv natT g2 (liftT m e1 zero) (liftT m e2 zero) (liftT m A zero)) :=
  CtxExtRel_apply hm hg1 hg2 he1 he2 hA hctx h

theorem binhab_weak_ext {Γ : List VExpr} {m g1 g2 P : VExpr}
    (hctx : Thm envM Γ (CtxExtRel m g1 g2))
    (h : Thm envM Γ (BInhabT g1 P))
    (hm : Tm envM Γ m := by otype) (hg1 : Tm envM Γ g1 := by otype)
    (hg2 : Tm envM Γ g2 := by otype) (hP : Tm envM Γ P := by otype) :
    Thm envM Γ (BInhabT g2 (liftT m P zero)) :=
  BInhabT_weak_CtxExtRel hm hg1 hg2 hP hctx h

theorem liftT_nat_c {Γ : List VExpr} {m k : VExpr} (hm : Tm envM Γ m) (hk : Tm envM Γ k) :
    Thm envM Γ (liftT m (numT (encExpr nat)) k =ₒ natCode) := liftT_natCode hm hk

theorem instT_nat_c {Γ : List VExpr} {x k : VExpr} (hx : Tm envM Γ x) (hk : Tm envM Γ k) :
    Thm envM Γ (instT (numT (encExpr nat)) x k =ₒ natCode) := instT_natCode hx hk

theorem S0_1 {Γ : List VExpr} : Thm envM Γ (S zero =ₒ lit 1) := Thm.refl (litTy 1)
theorem S1_2 {Γ : List VExpr} : Thm envM Γ (S (lit 1) =ₒ lit 2) := Thm.refl (litTy 2)
theorem S2_3 {Γ : List VExpr} : Thm envM Γ (S (lit 2) =ₒ lit 3) := Thm.refl (litTy 3)

theorem instT_recTy_body' {Γ : List VExpr} {K : VExpr} (hK : Tm envM Γ K) :
    Thm envM Γ (instT (piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy))
        (piE natCode (numT (encExpr (.app (.bvar 3) (.bvar 0))))))) K zero =ₒ
      piE (krZeroTyT K) (piE (krSuccTyT K) (piE natCode (appE (liftT (lit 3) K zero) (bvarE zero))))) := by
  have ht := instT_recTy_body Obj.zeroTy hK
  unfold recTyT at ht; orw_ [snd_div7_tag5] at ht; exact ht

theorem instT_iotaZeroTy_body' {Γ : List VExpr} {K : VExpr} (hK : Tm envM Γ K) :
    Thm envM Γ (instT (piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy))
        (numT (encExpr (.app (.bvar 2) Incomplete.zero))))) K zero =ₒ
      piE (krZeroTyT K) (piE (krSuccTyT K) (appE (liftT (lit 2) K zero) (numT (encExpr Incomplete.zero))))) := by
  have ht := instT_iotaZeroTy_body Obj.zeroTy hK
  unfold iotaZeroTyT at ht; orw_ [snd_div7_tag5] at ht; exact ht

theorem instT_iotaSuccTy_body' {Γ : List VExpr} {K : VExpr} (hK : Tm envM Γ K) :
    Thm envM Γ (instT (piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy))
        (piE natCode (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0)))))))) K zero =ₒ
      piE (krZeroTyT K) (piE (krSuccTyT K) (piE natCode
        (appE (liftT (lit 3) K zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) := by
  have ht := instT_iotaSuccTy_body Obj.zeroTy hK
  unfold iotaSuccTyT at ht; orw_ [snd_div7_tag5] at ht; exact ht

private theorem liftT_liftT_absorb_gen_c :
    Thm envM [] (∀ₒ m2, ∀ₒ m1, ∀ₒ e, ∀ₒ k, k ≤ₒ m1 →ₒ liftT m2 (liftT m1 e zero) k =ₒ liftT (add m2 m1) e zero) := by
  refine Thm.ind (Γ := [])
    (P := ∀ₒ m1, ∀ₒ e, ∀ₒ k, k ≤ₒ m1 →ₒ liftT (.bvar 3) (liftT m1 e zero) k =ₒ liftT (add (.bvar 3) m1) e zero)
    (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h_
    orw_ [liftT_zero_n, zero_add (by otype)]
  · ointro_c ih; ointro_c; ointro_c; ointro_c; olift_c ih; olift_c ih; olift_c ih
    have s := Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm envM _ (.bvar 2))) (by otype : Tm envM _ (.bvar 1))) (by otype : Tm envM _ (.bvar 0))
    onorm_c at s
    ointro_c hkm; olift_c s
    have hs := s.mp hkm
    let Γc := (fun {Γ} (_ : Thm envM Γ _) => Γ) hs
    have hkk : Thm envM Γc (.bvar 1 ≤ₒ .bvar 1) := le_refl (by otype)
    have hk_add : Thm envM Γc (.bvar 1 ≤ₒ add (.bvar 1) (.bvar 5)) := le_add_right (by otype) (by otype)
    have hab1 := ExprComm.liftT_liftT_absorb (by otype : Tm envM Γc (.bvar 5))
      (by otype : Tm envM Γc (liftT (.bvar 3) (.bvar 2) zero)) (by otype : Tm envM Γc (.bvar 1)) (by otype : Tm envM Γc (.bvar 1)) hkk hk_add
    have hk_add2 : Thm envM Γc (.bvar 1 ≤ₒ add zero (add (.bvar 5) (.bvar 3))) := by
      orw_ [zero_add (by otype)]
      exact le_trans (by otype) (by otype) (by otype) hkm (le_add_left (by otype) (by otype))
    have hab2 := ExprComm.liftT_liftT_absorb (by otype : Tm envM Γc (add (.bvar 5) (.bvar 3)))
      (by otype : Tm envM Γc (.bvar 2)) Obj.zeroTy (by otype : Tm envM Γc (.bvar 1)) (zero_le (by otype)) hk_add2
    orw_ [← hab1, hs, hab2, succ_add]

theorem liftT_liftT_absorb {Γ : List VExpr} {m2 e m1 k : VExpr}
    (hm2 : Tm envM Γ m2) (he : Tm envM Γ e) (hm1 : Tm envM Γ m1) (_hj : Tm envM Γ zero)
    (_h1 : Thm envM Γ (zero ≤ₒ k)) (h2 : Thm envM Γ (k ≤ₒ m1)) (hk : Tm envM Γ k := by otype) :
    Thm envM Γ (liftT m2 (liftT m1 e zero) k =ₒ liftT (add m2 m1) e zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (liftT_liftT_absorb_gen_c).weak0 hm2) hm1) he) hk
  onorm_c at s; exact s.mp h2

theorem instT_liftT_succ_le {Γ : List VExpr} (m k : Nat) (hkm : k ≤ m) {x y : VExpr}
    (hx : Tm envM Γ x) (hy : Tm envM Γ y) :
    Thm envM Γ (instT (liftT (lit (m + 1)) x zero) y (lit k) =ₒ liftT (lit m) x zero) := by
  have h1 : Thm envM Γ (liftT (lit 1) (liftT (lit m) x zero) (lit k) =ₒ liftT (lit (m + 1)) x zero) := by
    have h := ExprComm.liftT_liftT_absorb (litTy m) hx Obj.zeroTy (litTy k) (zero_le (litTy k))
      (by orw_ [zero_add (litTy m)]; exact lit_le hkm)
    simpa only [lit_eq_succ] using h
  orw_ [← h1, instT_liftT_self]

theorem instT_liftT_succ_zero {Γ : List VExpr} (m : Nat) {x y : VExpr}
    (hx : Tm envM Γ x) (hy : Tm envM Γ y) :
    Thm envM Γ (instT (liftT (lit (m + 1)) x zero) y zero =ₒ liftT (lit m) x zero) :=
  instT_liftT_succ_le m 0 (Nat.zero_le m) hx hy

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

private theorem flevelT_natCode {Γ : List VExpr} {γ : VExpr} (hγ : Tm envM Γ γ) :
    Thm envM Γ (flevelT natCode γ =ₒ lit 2) := flevelT_nat_c hγ
private theorem krT_natCode {Γ : List VExpr} {st' : VExpr} (hst' : Tm envM Γ st') :
    Thm envM Γ (krT natCode st' =ₒ natCode) := krT_nat_c hst'
private theorem rzT_natCode {Γ : List VExpr} {st' : VExpr} (hst' : Tm envM Γ st') :
    Thm envM Γ (rzT natCode st' =ₒ rzNatCode) := rzT_nat_c hst'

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

private theorem nthLvlT_1_cons {Γ : List VExpr} {a l : VExpr} (ha : Tm envM Γ a) (hl : Tm envM Γ l) :
    Thm envM Γ (nthLvlT (lit 1) (S (pair a l)) =ₒ nthLvlT zero l) := by
  rw [show lit 1 = S zero from rfl]; exact nthLvlT_succ_cons Obj.zeroTy ha hl

private theorem nthLvlT_2_cons {Γ : List VExpr} {a l : VExpr} (ha : Tm envM Γ a) (hl : Tm envM Γ l) :
    Thm envM Γ (nthLvlT (lit 2) (S (pair a l)) =ₒ nthLvlT (lit 1) l) := by
  rw [show lit 2 = S (lit 1) from rfl]; exact nthLvlT_succ_cons (litTy 1) ha hl

private theorem nthLvlT_3_cons {Γ : List VExpr} {a l : VExpr} (ha : Tm envM Γ a) (hl : Tm envM Γ l) :
    Thm envM Γ (nthLvlT (lit 3) (S (pair a l)) =ₒ nthLvlT (lit 2) l) := by
  rw [show lit 3 = S (lit 2) from rfl]; exact nthLvlT_succ_cons (litTy 2) ha hl

/-- `rzT` of `krSuccTyT P` (sitting under `hz : krZeroTyT P`). -/
noncomputable def rzSuccTyT (kP rP : VExpr) : VExpr :=
  rzPiLargeT natCode rzNatCode
    (piE (appE (liftT (lit 2) kP zero) (bvarE zero))
         (appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))
    (rzPiLargeT
      (appE (liftT (lit 2) kP zero) (bvarE zero))
      (appE (liftT (lit 2) rP zero) (bvarE zero))
      (appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))
      (appE (liftT (lit 3) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))

/-- Un-lifted `rzT` of `krSuccTy0T P` (at depth 0). -/
noncomputable def rzSuccTy0T (kP rP : VExpr) : VExpr :=
  rzPiLargeT natCode rzNatCode
    (piE (appE (liftT (lit 1) kP zero) (bvarE zero))
         (appE (liftT (lit 2) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))
    (rzPiLargeT
      (appE (liftT (lit 1) kP zero) (bvarE zero))
      (appE (liftT (lit 1) rP zero) (bvarE zero))
      (appE (liftT (lit 2) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))
      (appE (liftT (lit 2) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))

@[obj_simp] theorem rzSuccTyT_liftN {kP rP : VExpr} {m k : Nat} :
    (rzSuccTyT kP rP).liftN m k = rzSuccTyT (kP.liftN m k) (rP.liftN m k) := by
  simp only [rzSuccTyT, obj_simp]
@[obj_simp] theorem rzSuccTyT_inst {kP rP x : VExpr} {k : Nat} :
    (rzSuccTyT kP rP).inst x k = rzSuccTyT (kP.inst x k) (rP.inst x k) := by
  simp only [rzSuccTyT, obj_simp]
@[obj_simp] theorem rzSuccTy0T_liftN {kP rP : VExpr} {m k : Nat} :
    (rzSuccTy0T kP rP).liftN m k = rzSuccTy0T (kP.liftN m k) (rP.liftN m k) := by
  simp only [rzSuccTy0T, obj_simp]
@[obj_simp] theorem rzSuccTy0T_inst {kP rP x : VExpr} {k : Nat} :
    (rzSuccTy0T kP rP).inst x k = rzSuccTy0T (kP.inst x k) (rP.inst x k) := by
  simp only [rzSuccTy0T, obj_simp]

theorem rzSuccTyTTy {Γ : List VExpr} {kP rP : VExpr} (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP) :
    Tm envM Γ (rzSuccTyT kP rP) := by unfold rzSuccTyT; otype
theorem rzSuccTy0TTy {Γ : List VExpr} {kP rP : VExpr} (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP) :
    Tm envM Γ (rzSuccTy0T kP rP) := by unfold rzSuccTy0T; otype

local macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine rzSuccTyTTy ?_ ?_) <;> otype))
local macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine rzSuccTy0TTy ?_ ?_) <;> otype))

theorem relTyCode_eq_pi {Γ : List VExpr} :
    Thm envM Γ (relTyCode =ₒ piE natCode predTyCode) := by
  unfold relTyCode relTy piE natCode predTyCode; exact numT_enc_forallE nat predTy

theorem liftT_app_b0_eq {Γ : List VExpr} {m X : VExpr} {n : Nat}
    (hm : Tm envM Γ m) (hX : Tm envM Γ X) (hn : 1 ≤ n) :
    Thm envM Γ (liftT m (appE (liftT (lit n) X zero) (bvarE zero)) (lit 1) =ₒ
      appE (liftT (add m (lit n)) X zero) (bvarE zero)) := by
  orw_ [liftT_appE,
    liftT_liftT_absorb hm hX (litTy n) Obj.zeroTy (zero_le (litTy 1)) (lit_le hn),
    liftT_bvarE_lt hm Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy)]

theorem liftT_app_succ_eq {Γ : List VExpr} {m X : VExpr} {n : Nat}
    (hm : Tm envM Γ m) (hX : Tm envM Γ X) (hn : 2 ≤ n) :
    Thm envM Γ (liftT m (appE (liftT (lit n) X zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))) (lit 2) =ₒ
      appE (liftT (add m (lit n)) X zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))) := by
  orw_ [liftT_appE,
    liftT_liftT_absorb hm hX (litTy n) Obj.zeroTy (zero_le (litTy 2)) (lit_le hn),
    liftT_appE,
    liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hm (litTy 2) (zero_le (litTy 2)),
    liftT_bvarE_lt hm (litTy 1) (litTy 2) (lit_lt (by decide : 1 < 2))]

theorem liftT_rzSuccTy0T_eq {Γ : List VExpr} {m kP rP : VExpr}
    (hm : Tm envM Γ m) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP) :
    Thm envM Γ (liftT m (rzSuccTy0T kP rP) zero =ₒ
      rzSuccTy0T (liftT m kP zero) (liftT m rP zero)) := by
  unfold rzSuccTy0T
  have hpi : Thm envM Γ (liftT m (piE (appE (liftT (lit 1) kP zero) (bvarE zero))
        (appE (liftT (lit 2) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) (lit 1) =ₒ
      piE (appE (liftT (lit 1) (liftT m kP zero) zero) (bvarE zero))
        (appE (liftT (lit 2) (liftT m kP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) := by
    orw_ [liftT_piE, S1_2,
      liftT_app_b0_eq hm hkP (by decide), liftT_app_succ_eq hm hkP (by decide),
      add_comm hm (litTy 1), ← liftT_add_zero (litTy 1) hm hkP,
      add_comm hm (litTy 2), ← liftT_add_zero (litTy 2) hm hkP]
  have hrz : Thm envM Γ (liftT m (rzPiLargeT (appE (liftT (lit 1) kP zero) (bvarE zero))
        (appE (liftT (lit 1) rP zero) (bvarE zero))
        (appE (liftT (lit 2) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))
        (appE (liftT (lit 2) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) (lit 1) =ₒ
      rzPiLargeT (appE (liftT (lit 1) (liftT m kP zero) zero) (bvarE zero))
        (appE (liftT (lit 1) (liftT m rP zero) zero) (bvarE zero))
        (appE (liftT (lit 2) (liftT m kP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))
        (appE (liftT (lit 2) (liftT m rP zero) zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) := by
    orw_ [liftT_rzPiLargeT, S1_2,
      liftT_app_b0_eq hm hkP (by decide), liftT_app_b0_eq hm hrP (by decide),
      liftT_app_succ_eq hm hkP (by decide), liftT_app_succ_eq hm hrP (by decide),
      add_comm hm (litTy 1), ← liftT_add_zero (litTy 1) hm hkP, ← liftT_add_zero (litTy 1) hm hrP,
      add_comm hm (litTy 2), ← liftT_add_zero (litTy 2) hm hkP, ← liftT_add_zero (litTy 2) hm hrP]
  orw_ [liftT_rzPiLargeT, S0_1,
    liftT_natCode hm Obj.zeroTy, liftT_rzNatCode hm Obj.zeroTy, hpi, hrz]

private theorem krT_app_bvar_u1 {Γ : List VExpr} {st' arg karg : VExpr}
    (hst' : Tm envM Γ st') (harg : Tm envM Γ arg) (hkarg : Tm envM Γ karg) (k : Nat)
    (hflb : Thm envM Γ (flevelT (numT (encExpr (.bvar k))) (stγ st') =ₒ lit 1))
    (hfla : Thm envM Γ (flevelT arg (stγ st') =ₒ lit 1))
    (hkrb : Thm envM Γ (krT (numT (encExpr (.bvar k))) st' =ₒ bvarE (lit k)))
    (hkra : Thm envM Γ (krT arg st' =ₒ karg)) :
    Thm envM Γ (krT (appE (numT (encExpr (.bvar k))) arg) st' =ₒ appE (bvarE (lit k)) karg) := by
  have hne4 : Thm envM Γ (¬ₒ (mod 7 (numT (encExpr (.bvar k))) =ₒ lit 4)) := by
    orw_ [numT_enc_bvar_mul k, numT_lit k]
    have hm0 : Thm envM Γ (mod 7 (tagT 7 0 (lit k)) =ₒ zero) :=
      mod_tag (k := 7) (by decide) (litTy k) Obj.zeroTy (lit_lt (by decide : 0 < 7))
    unfold tagT at hm0; rw [lit_zero] at hm0; orw_ [add_zero] at hm0
    ointro_c h4; olift_c hm0; orw_ [hm0] at h4; exact (lit_ne (by decide : 0 ≠ 4)).mp h4
  have hk := krT_app_ne4 (numTTy (encExpr (.bvar k))) harg hst' hne4
  orw_ [hflb, hfla, lit_sub 2 1, hkrb, hkra] at hk
  rw [show lit 1 = S zero from rfl] at hk; orw_ [ifzT_succ, ifzT_succ] at hk; exact hk

private theorem krT_succTy_u1 {Γ : List VExpr} {st st1 st2 : VExpr}
    (hst : Tm envM Γ st) (hst1 : Tm envM Γ st1) (hst2 : Tm envM Γ st2)
    (hγ1 : Thm envM Γ (stγ st1 =ₒ S (pair (lit 1) (stγ st))))
    (hγ2 : Thm envM Γ (stγ st2 =ₒ S (pair zero (stγ st1))))
    (hkr_b1_st2 : Thm envM Γ (krT (numT (encExpr (.bvar 1))) st2 =ₒ bvarE (lit 1))) :
    Thm envM Γ (krT (numT (encExpr succTy)) st2 =ₒ kS_u1) := by
  have hfl_s : ∀ {γ' : VExpr}, Tm envM Γ γ' → Thm envM Γ (flevelT (numT (encExpr Incomplete.succ)) γ' =ₒ lit 1) := fun hγ' => by
    have h := flevelT_of_expr (env := envM) (Γ := Γ) Incomplete.succ [] (by simp [Incomplete.succ, VExpr.ClosedN]) (by simp [Incomplete.succ, ConstLevelsWF]) hγ'
    simpa [consLits, Friedman.flevel, Incomplete.succ] using h
  let st2a := extSt (numT (encExpr nat)) st2
  let st2b := extSt (numT (encExpr (.app (.bvar 2) (.bvar 0)))) st2a
  have hγ2a : Thm envM Γ (stγ st2a =ₒ S (pair (lit 1) (stγ st2))) := by dsimp only [st2a]; unfold extSt; orw_ [stγ_pack, flevelT_nat_c, lit_sub 2 1]
  have hfl_ih : Thm envM Γ (flevelT (numT (encExpr (.app (.bvar 2) (.bvar 0)))) (stγ st2a) =ₒ lit 1) := by
    orw_ [numT_enc_app (.bvar 2) (.bvar 0), flevelT_app,
      numT_enc_bvar_mul 2, numT_lit 2, flevelT_bvar0, hγ2a, nthLvlT_2_cons, hγ2, nthLvlT_1_cons, hγ1, nthLvlT_zero_cons]
  have hγ2b : Thm envM Γ (stγ st2b =ₒ S (pair zero (stγ st2a))) := by dsimp only [st2b]; unfold extSt; orw_ [stγ_pack, hfl_ih, lit_sub 1 1]
  have hkr_b2_2a : Thm envM Γ (krT (numT (encExpr (.bvar 2))) st2a =ₒ bvarE (lit 2)) := by
    have h1 : Thm envM Γ (numT (encExpr (.bvar 2)) =ₒ liftT (lit 1) (numT (encExpr (.bvar 1))) zero) := by
      orw_ [numT_bvar_eq 2, numT_bvar_eq 1, liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1]
    orw_ [h1, krT_lift1_ext, hkr_b1_st2,
      liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1]
  have hkr_b0_2a : Thm envM Γ (krT (numT (encExpr (.bvar 0))) st2a =ₒ bvarE zero) := by
    orw_ [numT_bvar_eq 0, krT_bvar, hγ2a, nthLvlT_zero_cons]
    dsimp only [st2a]; unfold extSt; orw_ [stK_pack, stSh_pack, nthBvarT_zero_cons]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
  have hkr_b3_2b : Thm envM Γ (krT (numT (encExpr (.bvar 3))) st2b =ₒ bvarE (lit 3)) := by
    have h1 : Thm envM Γ (numT (encExpr (.bvar 3)) =ₒ liftT (lit 1) (numT (encExpr (.bvar 2))) zero) := by
      orw_ [numT_bvar_eq 3, numT_bvar_eq 2, liftT_bvarE_ge (litTy 1) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 1 2]
    orw_ [h1, krT_lift1_ext, hkr_b2_2a,
      liftT_bvarE_ge (litTy 1) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 1 2]
  have hkr_b1_2b : Thm envM Γ (krT (numT (encExpr (.bvar 1))) st2b =ₒ bvarE (lit 1)) := by
    have h1 : Thm envM Γ (numT (encExpr (.bvar 1)) =ₒ liftT (lit 1) (numT (encExpr (.bvar 0))) zero) := by
      orw_ [numT_bvar_eq 1, numT_bvar_eq 0, liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
    orw_ [h1, krT_lift1_ext, hkr_b0_2a,
      liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
  have hkr_ih : Thm envM Γ (krT (numT (encExpr (.app (.bvar 2) (.bvar 0)))) st2a =ₒ appE (bvarE (lit 2)) (bvarE zero)) := by
    orw_ [numT_enc_app (.bvar 2) (.bvar 0)]
    exact krT_app_bvar_u1 (by otype : Tm envM Γ st2a) (numTTy _) (bvarETy Obj.zeroTy) 2
      (by orw_ [numT_enc_bvar_mul 2, numT_lit 2, flevelT_bvar0, hγ2a, nthLvlT_2_cons, hγ2, nthLvlT_1_cons, hγ1, nthLvlT_zero_cons])
      (by orw_ [numT_enc_bvar_mul 0, numT_lit 0, flevelT_bvar0, hγ2a, nthLvlT_zero_cons]) hkr_b2_2a hkr_b0_2a
  have hkr_sb1 : Thm envM Γ (krT (numT (encExpr (.app Incomplete.succ (.bvar 1)))) st2b =ₒ appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) := by
    have hne4 : Thm envM Γ (¬ₒ (mod 7 (numT (encExpr Incomplete.succ)) =ₒ lit 4)) := by
      unfold Incomplete.succ; orw_ [numT_enc_const ``Nat.succ []]; exact mod7_tag_ne4 2 (by decide) (by decide) (by otype)
    have hfl_b1 : Thm envM Γ (flevelT (numT (encExpr (.bvar 1))) (stγ st2b) =ₒ lit 1) := by
      orw_ [numT_enc_bvar_mul 1, numT_lit 1, flevelT_bvar0, hγ2b, nthLvlT_1_cons, hγ2a, nthLvlT_zero_cons]
    orw_ [numT_enc_app Incomplete.succ (.bvar 1)]
    have hk := krT_app_ne4 (numTTy (encExpr Incomplete.succ)) (numTTy (encExpr (.bvar 1))) (by otype : Tm envM Γ st2b) hne4
    orw_ [hfl_s (stγTy (by otype : Tm envM Γ st2b)), hfl_b1, lit_sub 2 1, krT_succ_c (by otype : Tm envM Γ st2b), hkr_b1_2b] at hk
    rw [show lit 1 = S zero from rfl] at hk; orw_ [ifzT_succ, ifzT_succ] at hk; exact hk
  have hkr_out : Thm envM Γ (krT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))) st2b =ₒ
      appE (bvarE (lit 3)) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))) := by
    orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1))]
    exact krT_app_bvar_u1 (by otype : Tm envM Γ st2b) (numTTy _) (by otype) 3
      (by orw_ [numT_enc_bvar_mul 3, numT_lit 3, flevelT_bvar0, hγ2b, nthLvlT_3_cons, hγ2a, nthLvlT_2_cons, hγ2, nthLvlT_1_cons, hγ1, nthLvlT_zero_cons])
      (by orw_ [numT_enc_app Incomplete.succ (.bvar 1), flevelT_app, hfl_s (stγTy (by otype : Tm envM Γ st2b))])
      hkr_b3_2b hkr_sb1
  have hfl_out : Thm envM Γ (flevelT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))) (stγ st2b) =ₒ lit 1) := by
    orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1)), flevelT_app,
      numT_enc_bvar_mul 3, numT_lit 3, flevelT_bvar0, hγ2b, nthLvlT_3_cons, hγ2a, nthLvlT_2_cons, hγ2, nthLvlT_1_cons, hγ1, nthLvlT_zero_cons]
  have hkr_inner : Thm envM Γ (krT (numT (encExpr (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))))) st2a =ₒ
      krPiPropSmallT (appE (bvarE (lit 2)) (bvarE zero)) (appE (bvarE (lit 3)) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) := by
    orw_ [numT_enc_forallE (.app (.bvar 2) (.bvar 0)) _]
    have h := krT_pi (numTTy (encExpr (.app (.bvar 2) (.bvar 0)))) (numTTy (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))) (by otype : Tm envM Γ st2a)
    have hfl_out' : Thm envM Γ (flevelT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))))
        (S (pair (sub (flevelT (numT (encExpr (.app (.bvar 2) (.bvar 0)))) (stγ st2a)) (lit 1)) (stγ st2a))) =ₒ lit 1) := by
      orw_ [hfl_ih, lit_sub 1 1, ← hγ2b]; exact hfl_out
    orw_ [hfl_out', eqzT_refl (litTy 1), hfl_ih, lit_sub 1 1, hkr_ih, hkr_out] at h
    rw [show lit 1 = S zero from rfl] at h; orw_ [ifzT_succ, ifzT_zero, ifzT_zero] at h; exact h
  have hfl_inner : Thm envM Γ (flevelT (numT (encExpr (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))))) (stγ st2a) =ₒ lit 1) := by
    orw_ [numT_enc_forallE (.app (.bvar 2) (.bvar 0)) _, flevelT_forallE, hfl_ih, lit_sub 1 1, ← hγ2b]; exact hfl_out
  have heq : succTy = .forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))) := rfl
  rw [heq]; orw_ [numT_enc_forallE nat _]; unfold kS_u1
  have h := krT_pi (numTTy (encExpr nat)) (numTTy (encExpr (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))))) hst2
  unfold piE at h
  have hfl_in' : Thm envM Γ (flevelT (numT (encExpr (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))))
      (S (pair (sub (flevelT (numT (encExpr nat)) (stγ st2)) (lit 1)) (stγ st2))) =ₒ lit 1) := by
    orw_ [flevelT_nat_c, lit_sub 2 1, ← hγ2a]; exact hfl_inner
  orw_ [hfl_in', eqzT_refl (litTy 1), flevelT_nat_c, lit_sub 2 1, krT_nat_c hst2, rzT_nat_c hst2, hkr_inner] at h
  rw [show lit 1 = S zero from rfl] at h; orw_ [ifzT_succ, ifzT_zero, ifzT_succ] at h; exact h

theorem krT_rec_parts_u1 {Γ : List VExpr} {u st : VExpr}
    (hu : Tm envM Γ u) (hst : Tm envM Γ st) (hu1 : Thm envM Γ (levT u =ₒ lit 1)) :
    Thm envM Γ (krT (recTyT u) st =ₒ kRec_u1) ∧
    Thm envM Γ (krT (iotaZeroTyT u) st =ₒ kIz_u1) ∧
    Thm envM Γ (krT (iotaSuccTyT u) st =ₒ kIs_u1) := by
  let st1 := extSt (motiveTyT u) st
  let st2 := extSt (numT (encExpr zeroTy)) st1
  let st3 := extSt (numT (encExpr succTy)) st2
  let st4 := extSt (numT (encExpr nat)) st3
  have hst1 : Tm envM Γ st1 := by otype
  have hst2 : Tm envM Γ st2 := by otype
  have hst3 : Tm envM Γ st3 := by otype
  have hst4 : Tm envM Γ st4 := by otype
  have hflM : Thm envM Γ (flevelT (motiveTyT u) (stγ st) =ₒ lit 2) := by
    unfold motiveTyT; orw_ [flevelT_forallE, flevelT_sort, hu1, lit_sub 1 1, zero_add (litTy 2)]
  have hkrN : ∀ {st' : VExpr}, Tm envM Γ st' → Thm envM Γ (krT (numT (encExpr nat)) st' =ₒ natCode) := fun hst' => krT_nat_c hst'
  have hrzN : ∀ {st' : VExpr}, Tm envM Γ st' → Thm envM Γ (rzT (numT (encExpr nat)) st' =ₒ rzNatCode) := fun hst' => rzT_nat_c hst'
  have hkrM : Thm envM Γ (krT (motiveTyT u) st =ₒ relTyCode) := by
    unfold motiveTyT
    have hflS : Thm envM Γ (flevelT (sortE u) (S (pair (sub (flevelT (numT (encExpr nat)) (stγ st)) (lit 1)) (stγ st))) =ₒ lit 2) := by
      unfold sortE; orw_ [flevelT_sort, hu1, lit_sub 1 1, zero_add (litTy 2)]
    have hne21 : Thm envM Γ (zero <ₒ eqzT (lit 2) (lit 1)) := eqzT_pos_of_ne (litTy 2) (litTy 1) (lit_ne (by decide))
    have h := krT_pi (numTTy (encExpr nat)) (sortETy hu) hst
    orw_ [hflS, ifzT_of_pos (hpos := lit_lt (by decide : 0 < 2)), ifzT_of_pos (hpos := hne21),
      flevelT_nat_c, lit_sub 2 1, hkrN hst, krT_sort, hu1, lit_sub 1 1, ifzT_zero] at h
    rw [show lit 1 = S zero from rfl] at h; orw_ [ifzT_succ, ← relTyCode_eq_pi] at h; exact h
  have hrzM : Thm envM Γ (rzT (motiveTyT u) st =ₒ rM_u1) := by
    unfold motiveTyT rM_u1
    have hflS : Thm envM Γ (flevelT (sortE u) (S (pair (sub (flevelT (numT (encExpr nat)) (stγ st)) (lit 1)) (stγ st))) =ₒ lit 2) := by
      unfold sortE; orw_ [flevelT_sort, hu1, lit_sub 1 1, zero_add (litTy 2)]
    have h := rzT_pi (numTTy (encExpr nat)) (sortETy hu) hst
    orw_ [hflS, flevelT_nat_c, lit_sub 2 1, hkrN hst, hrzN hst, krT_sort, hu1, lit_sub 1 1, ifzT_zero, rzT_sort] at h
    rw [show lit 1 = S zero from rfl] at h; orw_ [ifzT_succ, ifzT_succ] at h; exact h
  have hγ1 : Thm envM Γ (stγ st1 =ₒ S (pair (lit 1) (stγ st))) := by dsimp only [st1]; unfold extSt; orw_ [stγ_pack, hflM, lit_sub 2 1]
  have hflZ : Thm envM Γ (flevelT (numT (encExpr zeroTy)) (stγ st1) =ₒ lit 1) := by
    unfold zeroTy; orw_ [numT_enc_app (.bvar 0) Incomplete.zero, flevelT_app,
      numT_enc_bvar_mul 0, numT_lit 0, flevelT_bvar0, hγ1, nthLvlT_zero_cons]
  have hγ2 : Thm envM Γ (stγ st2 =ₒ S (pair zero (stγ st1))) := by dsimp only [st2]; unfold extSt; orw_ [stγ_pack, hflZ, lit_sub 1 1]
  have hflSc : Thm envM Γ (flevelT (numT (encExpr succTy)) (stγ st2) =ₒ lit 1) := by
    have heq : succTy = .forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))) := rfl
    rw [heq]
    orw_ [numT_enc_forallE nat _, flevelT_forallE,
      numT_enc_forallE (.app (.bvar 2) (.bvar 0)) _, flevelT_forallE,
      numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1)), flevelT_app,
      numT_enc_bvar_mul 3, numT_lit 3, flevelT_bvar0,
      nthLvlT_3_cons, nthLvlT_2_cons, hγ2, nthLvlT_1_cons, hγ1, nthLvlT_zero_cons]
  have hγ3 : Thm envM Γ (stγ st3 =ₒ S (pair zero (stγ st2))) := by dsimp only [st3]; unfold extSt; orw_ [stγ_pack, hflSc, lit_sub 1 1]
  have hγ4 : Thm envM Γ (stγ st4 =ₒ S (pair (lit 1) (stγ st3))) := by dsimp only [st4]; unfold extSt; orw_ [stγ_pack, flevelT_nat_c, lit_sub 2 1]
  have hkr_z : ∀ {st' : VExpr}, Tm envM Γ st' → Thm envM Γ (krT (numT (encExpr Incomplete.zero)) st' =ₒ numT (encExpr Incomplete.zero)) := fun hst' => krT_zero_c hst'
  have hkr_s : ∀ {st' : VExpr}, Tm envM Γ st' → Thm envM Γ (krT (numT (encExpr Incomplete.succ)) st' =ₒ numT (encExpr Incomplete.succ)) := fun hst' => krT_succ_c hst'
  have hfl_z : ∀ {γ' : VExpr}, Tm envM Γ γ' → Thm envM Γ (flevelT (numT (encExpr Incomplete.zero)) γ' =ₒ lit 1) := fun hγ' => by
    have h := flevelT_of_expr (env := envM) (Γ := Γ) Incomplete.zero [] (by simp [Incomplete.zero, VExpr.ClosedN]) (by simp [Incomplete.zero, ConstLevelsWF]) hγ'
    simpa [consLits, Friedman.flevel, Incomplete.zero] using h
  have hfl_s : ∀ {γ' : VExpr}, Tm envM Γ γ' → Thm envM Γ (flevelT (numT (encExpr Incomplete.succ)) γ' =ₒ lit 1) := fun hγ' => by
    have h := flevelT_of_expr (env := envM) (Γ := Γ) Incomplete.succ [] (by simp [Incomplete.succ, VExpr.ClosedN]) (by simp [Incomplete.succ, ConstLevelsWF]) hγ'
    simpa [consLits, Friedman.flevel, Incomplete.succ] using h
  have hkr_b0_st1 : Thm envM Γ (krT (numT (encExpr (.bvar 0))) st1 =ₒ bvarE zero) := by
    orw_ [numT_bvar_eq 0, krT_bvar, hγ1, nthLvlT_zero_cons]
    dsimp only [st1]; unfold extSt; orw_ [stK_pack, stSh_pack, nthBvarT_zero_cons]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
  have hkr_b1_st2 : Thm envM Γ (krT (numT (encExpr (.bvar 1))) st2 =ₒ bvarE (lit 1)) := by
    have h1 : Thm envM Γ (numT (encExpr (.bvar 1)) =ₒ liftT (lit 1) (numT (encExpr (.bvar 0))) zero) := by
      orw_ [numT_bvar_eq 1, numT_bvar_eq 0, liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
    orw_ [h1, krT_lift1_ext, hkr_b0_st1,
      liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
  have hkr_b2_st3 : Thm envM Γ (krT (numT (encExpr (.bvar 2))) st3 =ₒ bvarE (lit 2)) := by
    have h1 : Thm envM Γ (numT (encExpr (.bvar 2)) =ₒ liftT (lit 1) (numT (encExpr (.bvar 1))) zero) := by
      orw_ [numT_bvar_eq 2, numT_bvar_eq 1, liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1]
    orw_ [h1, krT_lift1_ext, hkr_b1_st2,
      liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1]
  have hkr_b3_st4 : Thm envM Γ (krT (numT (encExpr (.bvar 3))) st4 =ₒ bvarE (lit 3)) := by
    have h1 : Thm envM Γ (numT (encExpr (.bvar 3)) =ₒ liftT (lit 1) (numT (encExpr (.bvar 2))) zero) := by
      orw_ [numT_bvar_eq 3, numT_bvar_eq 2, liftT_bvarE_ge (litTy 1) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 1 2]
    orw_ [h1, krT_lift1_ext, hkr_b2_st3,
      liftT_bvarE_ge (litTy 1) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 1 2]
  have hkr_b0_st4 : Thm envM Γ (krT (numT (encExpr (.bvar 0))) st4 =ₒ bvarE zero) := by
    orw_ [numT_bvar_eq 0, krT_bvar, hγ4, nthLvlT_zero_cons]
    dsimp only [st4]; unfold extSt; orw_ [stK_pack, stSh_pack, nthBvarT_zero_cons]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
  have hkrZ : Thm envM Γ (krT (numT (encExpr zeroTy)) st1 =ₒ appE (bvarE zero) (numT (encExpr Incomplete.zero))) := by
    unfold zeroTy; orw_ [numT_enc_app (.bvar 0) Incomplete.zero]
    exact krT_app_bvar_u1 hst1 (numTTy _) (numTTy _) 0
      (by orw_ [numT_enc_bvar_mul 0, numT_lit 0, flevelT_bvar0, hγ1, nthLvlT_zero_cons]) (hfl_z (stγTy hst1)) hkr_b0_st1 (hkr_z hst1)
  have hkrSc : Thm envM Γ (krT (numT (encExpr succTy)) st2 =ₒ kS_u1) :=
    krT_succTy_u1 hst hst1 hst2 hγ1 hγ2 hkr_b1_st2
  have hfl_rec_b4 : Thm envM Γ (flevelT (numT (encExpr (.app (.bvar 3) (.bvar 0)))) (stγ st4) =ₒ lit 1) := by
    orw_ [numT_enc_app (.bvar 3) (.bvar 0), flevelT_app,
      numT_enc_bvar_mul 3, numT_lit 3, flevelT_bvar0, hγ4, nthLvlT_3_cons, hγ3, nthLvlT_2_cons, hγ2, nthLvlT_1_cons, hγ1, nthLvlT_zero_cons]
  have hkr_rec_b4 : Thm envM Γ (krT (numT (encExpr (.app (.bvar 3) (.bvar 0)))) st4 =ₒ appE (bvarE (lit 3)) (bvarE zero)) := by
    orw_ [numT_enc_app (.bvar 3) (.bvar 0)]
    exact krT_app_bvar_u1 hst4 (numTTy _) (bvarETy Obj.zeroTy) 3
      (by orw_ [numT_enc_bvar_mul 3, numT_lit 3, flevelT_bvar0, hγ4, nthLvlT_3_cons, hγ3, nthLvlT_2_cons, hγ2, nthLvlT_1_cons, hγ1, nthLvlT_zero_cons])
      (by orw_ [numT_enc_bvar_mul 0, numT_lit 0, flevelT_bvar0, hγ4, nthLvlT_zero_cons]) hkr_b3_st4 hkr_b0_st4
  have hkr_iz_b3 : Thm envM Γ (krT (numT (encExpr (.app (.bvar 2) Incomplete.zero))) st3 =ₒ appE (bvarE (lit 2)) (numT (encExpr Incomplete.zero))) := by
    orw_ [numT_enc_app (.bvar 2) Incomplete.zero]
    exact krT_app_bvar_u1 hst3 (numTTy _) (numTTy _) 2
      (by orw_ [numT_enc_bvar_mul 2, numT_lit 2, flevelT_bvar0, hγ3, nthLvlT_2_cons, hγ2, nthLvlT_1_cons, hγ1, nthLvlT_zero_cons])
      (hfl_z (stγTy hst3)) hkr_b2_st3 (hkr_z hst3)
  have hkr_sb0_st4 : Thm envM Γ (krT (numT (encExpr (.app Incomplete.succ (.bvar 0)))) st4 =ₒ appE (numT (encExpr Incomplete.succ)) (bvarE zero)) := by
    have hne4 : Thm envM Γ (¬ₒ (mod 7 (numT (encExpr Incomplete.succ)) =ₒ lit 4)) := by
      unfold Incomplete.succ; orw_ [numT_enc_const ``Nat.succ []]; exact mod7_tag_ne4 2 (by decide) (by decide) (by otype)
    have hfl_b0 : Thm envM Γ (flevelT (numT (encExpr (.bvar 0))) (stγ st4) =ₒ lit 1) := by
      orw_ [numT_enc_bvar_mul 0, numT_lit 0, flevelT_bvar0, hγ4, nthLvlT_zero_cons]
    orw_ [numT_enc_app Incomplete.succ (.bvar 0)]
    have hk := krT_app_ne4 (numTTy (encExpr Incomplete.succ)) (numTTy (encExpr (.bvar 0))) hst4 hne4
    orw_ [hfl_s (stγTy hst4), hfl_b0, lit_sub 2 1, hkr_s hst4, hkr_b0_st4] at hk
    rw [show lit 1 = S zero from rfl] at hk; orw_ [ifzT_succ, ifzT_succ] at hk; exact hk
  have hkr_is_b4 : Thm envM Γ (krT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) st4 =ₒ
      appE (bvarE (lit 3)) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) := by
    orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0))]
    exact krT_app_bvar_u1 hst4 (numTTy _) (by otype) 3
      (by orw_ [numT_enc_bvar_mul 3, numT_lit 3, flevelT_bvar0, hγ4, nthLvlT_3_cons, hγ3, nthLvlT_2_cons, hγ2, nthLvlT_1_cons, hγ1, nthLvlT_zero_cons])
      (by orw_ [numT_enc_app Incomplete.succ (.bvar 0), flevelT_app, hfl_s (stγTy hst4)])
      hkr_b3_st4 hkr_sb0_st4
  -- Assemble the 3 outer `krT_pi` chains!
  have mk_chain : ∀ {body kbody : VExpr} (hbody : Tm envM Γ body) (hkbody : Tm envM Γ kbody),
      Thm envM Γ (flevelT body (stγ st3) =ₒ lit 1) →
      Thm envM Γ (krT body st3 =ₒ kbody) →
      Thm envM Γ (krT (tagT 7 5 (pair (motiveTyT u) (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) body)))))) st =ₒ
        krPiPropLargeT relTyCode rM_u1 (krPiPropSmallT (appE (bvarE zero) (numT (encExpr Incomplete.zero))) (krPiPropSmallT kS_u1 kbody))) :=
      fun {body kbody} hbody hkbody hflb hkrb => by
    have hfl2 : Thm envM Γ (flevelT (tagT 7 5 (pair (numT (encExpr succTy)) body)) (stγ st2) =ₒ lit 1) := by
      orw_ [flevelT_forallE, hflSc, lit_sub 1 1, ← hγ3]; exact hflb
    have hfl1 : Thm envM Γ (flevelT (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) body)))) (stγ st1) =ₒ lit 1) := by
      orw_ [flevelT_forallE, hflZ, lit_sub 1 1, ← hγ2]; exact hfl2
    have h3 := krT_pi (numTTy (encExpr succTy)) hbody hst2
    unfold piE at h3; orw_ [hflSc, lit_sub 1 1, ← hγ3, hflb, eqzT_refl (litTy 1), hkrSc, hkrb] at h3
    rw [show lit 1 = S zero from rfl] at h3; orw_ [ifzT_succ, ifzT_zero, ifzT_zero] at h3
    have h2 := krT_pi (numTTy (encExpr zeroTy)) (by otype : Tm envM Γ (tagT 7 5 (pair (numT (encExpr succTy)) body))) hst1
    unfold piE at h2; orw_ [hflZ, lit_sub 1 1, ← hγ2, hfl2, eqzT_refl (litTy 1), hkrZ, h3] at h2
    rw [show lit 1 = S zero from rfl] at h2; orw_ [ifzT_succ, ifzT_zero, ifzT_zero] at h2
    have h1 := krT_pi (by otype : Tm envM Γ (motiveTyT u)) (by otype : Tm envM Γ (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) body))))) hst
    unfold piE at h1; orw_ [hflM, lit_sub 2 1, ← hγ1, hfl1, eqzT_refl (litTy 1), hkrM, hrzM, h2] at h1
    rw [show lit 1 = S zero from rfl] at h1; orw_ [ifzT_succ, ifzT_zero, ifzT_succ] at h1; exact h1
  refine ⟨?_, ?_, ?_⟩
  · unfold recTyT kRec_u1
    refine mk_chain (by otype) (by otype)
      (by orw_ [flevelT_forallE, flevelT_nat_c, lit_sub 2 1, ← hγ4]; exact hfl_rec_b4) ?_
    have h := krT_pi (numTTy (encExpr nat)) (numTTy (encExpr (.app (.bvar 3) (.bvar 0)))) hst3
    unfold piE at h; orw_ [flevelT_nat_c, lit_sub 2 1, ← hγ4, hfl_rec_b4, eqzT_refl (litTy 1), hkrN hst3, hrzN hst3, hkr_rec_b4] at h
    rw [show lit 1 = S zero from rfl] at h; orw_ [ifzT_succ, ifzT_zero, ifzT_succ] at h; exact h
  · unfold iotaZeroTyT kIz_u1
    exact mk_chain (by otype) (by otype)
      (by orw_ [numT_enc_app (.bvar 2) Incomplete.zero, flevelT_app,
        numT_enc_bvar_mul 2, numT_lit 2, flevelT_bvar0, hγ3, nthLvlT_2_cons, hγ2, nthLvlT_1_cons, hγ1, nthLvlT_zero_cons]) hkr_iz_b3
  · unfold iotaSuccTyT kIs_u1
    have hfl_is_b4 : Thm envM Γ (flevelT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) (stγ st4) =ₒ lit 1) := by
      orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0)), flevelT_app,
        numT_enc_bvar_mul 3, numT_lit 3, flevelT_bvar0, hγ4, nthLvlT_3_cons, hγ3, nthLvlT_2_cons, hγ2, nthLvlT_1_cons, hγ1, nthLvlT_zero_cons]
    refine mk_chain (by otype) (by otype)
      (by orw_ [flevelT_forallE, flevelT_nat_c, lit_sub 2 1, ← hγ4]; exact hfl_is_b4) ?_
    have h := krT_pi (numTTy (encExpr nat)) (numTTy (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) hst3
    unfold piE at h; orw_ [flevelT_nat_c, lit_sub 2 1, ← hγ4, hfl_is_b4, eqzT_refl (litTy 1), hkrN hst3, hrzN hst3, hkr_is_b4] at h
    rw [show lit 1 = S zero from rfl] at h; orw_ [ifzT_succ, ifzT_zero, ifzT_succ] at h; exact h

private theorem rzT_krSuccTyT_inst {Γ : List VExpr} {P st : VExpr}
    (hP : Tm envM Γ P) (hst : Tm envM Γ st)
    (hflP : Thm envM Γ (flevelT P (stγ st) =ₒ lit 2))
    (hac : Thm envM Γ (AppCompatAll P)) :
    Thm envM Γ (rzT (krSuccTyT P) (extSt (krZeroTyT P) st) =ₒ rzSuccTyT (krT P st) (rzT P st)) := by
  let kP := krT P st
  let rP := rzT P st
  let st1 := extSt (krZeroTyT P) st
  let st1a := extSt (numT (encExpr nat)) st1
  let st1b := extSt (appE (liftT (lit 2) P zero) (bvarE zero)) st1a
  have hst1T : Tm envM Γ st1 := by otype
  have hst1aT : Tm envM Γ st1a := by otype
  have hst1bT : Tm envM Γ st1b := by otype
  have hrz_app : ∀ {a st' m : VExpr} (ha : Tm envM Γ a) (hst' : Tm envM Γ st') (hm : Tm envM Γ m),
      Thm envM Γ (flevelT (liftT m P zero) (stγ st') =ₒ lit 2) →
      Thm envM Γ (rzT (appE (liftT m P zero) a) st' =ₒ appE (rzT (liftT m P zero) st') (krT a st')) := fun ha hst' hm hflPm => by
    unfold AppCompatAll at hac
    have s := Thm.allE (Thm.allE (Thm.allE hac hm) hst') ha; onorm_c at s
    have hr := rzT_of_krRzT_app_norm (by otype) ha hst' (by otype) s
    orw_ [hr, hflPm, lit_sub 2 1]; rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
  have hflP2 : Thm envM Γ (flevelT (liftT (lit 2) P zero) (stγ st1a) =ₒ lit 2) := by
    have hpre := LiftStRel_ext2 (krZeroTyTTy hP) (numTTy (encExpr nat)) hst
    orw_ [LiftStRel_flevel (litTy 2) hst hst1aT hP hpre]; exact hflP
  have hflP3 : Thm envM Γ (flevelT (liftT (lit 3) P zero) (stγ st1b) =ₒ lit 2) := by
    have hpre := LiftStRel_ext3 (krZeroTyTTy hP) (numTTy (encExpr nat)) (by otype : Tm envM Γ (appE (liftT (lit 2) P zero) (bvarE zero))) hst
    orw_ [LiftStRel_flevel (litTy 3) hst hst1bT hP hpre]; exact hflP
  have hfl_a : Thm envM Γ (flevelT (appE (liftT (lit 2) P zero) (bvarE zero)) (stγ st1a) =ₒ lit 2) := by
    unfold appE tagT; orw_ [flevelT_app, hflP2]
  have hfl_b : Thm envM Γ (flevelT (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))) (stγ st1b) =ₒ lit 2) := by
    unfold appE tagT; orw_ [flevelT_app, hflP3]
  have hγ1a : Thm envM Γ (stγ st1a =ₒ S (pair (lit 1) (stγ st1))) := by
    dsimp only [st1a]; unfold extSt; orw_ [stγ_pack, flevelT_nat_c, lit_sub 2 1]
  have hγ1b : Thm envM Γ (stγ st1b =ₒ S (pair (lit 1) (stγ st1a))) := by
    dsimp only [st1b]; unfold extSt; orw_ [stγ_pack, hfl_a, lit_sub 2 1]
  have hkr_b0 : Thm envM Γ (krT (bvarE zero) st1a =ₒ bvarE zero) := by
    dsimp only [st1a]; unfold extSt
    orw_ [krT_bvar, stγ_pack, stK_pack, stSh_pack, nthLvlT_zero_cons, nthBvarT_zero_cons,
      flevelT_nat_c, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
  have hkr_sb1 : Thm envM Γ (krT (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) st1b =ₒ
      appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) := by
    have hne4 : Thm envM Γ (¬ₒ (mod 7 (numT (encExpr Incomplete.succ)) =ₒ lit 4)) := by
      unfold Incomplete.succ; orw_ [numT_enc_const ``Nat.succ []]; exact mod7_tag_ne4 2 (by decide) (by decide) (by otype)
    have hfl_s : Thm envM Γ (flevelT (numT (encExpr Incomplete.succ)) (stγ st1b) =ₒ lit 1) :=
      flevelT_succ_c (stγTy hst1bT)
    have hkr_s : Thm envM Γ (krT (numT (encExpr Incomplete.succ)) st1b =ₒ numT (encExpr Incomplete.succ)) :=
      krT_succ_c hst1bT
    have hkr_b1 : Thm envM Γ (krT (bvarE (lit 1)) st1b =ₒ bvarE (lit 1)) := by
      have h1 : Thm envM Γ (bvarE (lit 1) =ₒ liftT (lit 1) (bvarE zero) zero) := by
        orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
      orw_ [h1, krT_lift1_ext, hkr_b0,
        liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
    have hfl_b1 : Thm envM Γ (flevelT (bvarE (lit 1)) (stγ st1b) =ₒ lit 1) := by
      dsimp only [st1b, st1a]; unfold bvarE tagT extSt; rw [lit_zero]
      orw_ [add_zero, stγ_pack, flevelT_bvar0, nthLvlT_1_cons, stγ_pack, nthLvlT_zero_cons, flevelT_nat_c, lit_sub 2 1]
    have hk := krT_app_ne4 (numTTy (encExpr Incomplete.succ)) (bvarETy (litTy 1)) hst1bT hne4
    orw_ [hfl_s, hfl_b1, lit_sub 2 1, hkr_s, hkr_b1] at hk
    rw [show lit 1 = S zero from rfl] at hk; orw_ [ifzT_succ, ifzT_succ] at hk; exact hk
  have hpre2 := LiftStRel_ext2 (krZeroTyTTy hP) (numTTy (encExpr nat)) hst
  have hpre3 := LiftStRel_ext3 (krZeroTyTTy hP) (numTTy (encExpr nat)) (by otype : Tm envM Γ (appE (liftT (lit 2) P zero) (bvarE zero))) hst
  have hkr_a : Thm envM Γ (krT (appE (liftT (lit 2) P zero) (bvarE zero)) st1a =ₒ appE (liftT (lit 2) kP zero) (bvarE zero)) := by
    have hfl_b0 : Thm envM Γ (flevelT (bvarE zero) (stγ st1a) =ₒ lit 1) := by
      dsimp only [st1a]; unfold bvarE tagT extSt; rw [lit_zero]
      orw_ [add_zero, stγ_pack, flevelT_bvar0, nthLvlT_zero_cons, flevelT_nat_c, lit_sub 2 1]
    unfold AppCompatAll at hac
    have s := Thm.allE (Thm.allE (Thm.allE hac (litTy 2)) hst1aT) (bvarETy Obj.zeroTy); onorm_c at s
    have hk := krT_of_krRzT_app_norm (by otype) (bvarETy Obj.zeroTy) hst1aT (by otype) s
    orw_ [hk, hflP2, hfl_b0, lit_sub 2 1, LiftStRel_kr (litTy 2) hst hst1aT hP hpre2, hkr_b0]
    rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
  have hrz_a : Thm envM Γ (rzT (appE (liftT (lit 2) P zero) (bvarE zero)) st1a =ₒ appE (liftT (lit 2) rP zero) (bvarE zero)) := by
    orw_ [hrz_app (bvarETy Obj.zeroTy) hst1aT (litTy 2) hflP2, LiftStRel_rz (litTy 2) hst hst1aT hP hpre2, hkr_b0]
  have hkr_b : Thm envM Γ (krT (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))) st1b =ₒ
      appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))) := by
    have hfl_sb1 : Thm envM Γ (flevelT (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) (stγ st1b) =ₒ lit 1) := by
      unfold appE tagT; orw_ [flevelT_app]; exact flevelT_succ_c (stγTy hst1bT)
    unfold AppCompatAll at hac
    have s := Thm.allE (Thm.allE (Thm.allE hac (litTy 3)) hst1bT) (by otype : Tm envM Γ (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))); onorm_c at s
    have hk := krT_of_krRzT_app_norm (by otype) (by otype) hst1bT (by otype) s
    orw_ [hk, hflP3, hfl_sb1, lit_sub 2 1, LiftStRel_kr (litTy 3) hst hst1bT hP hpre3, hkr_sb1]
    rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
  have hrz_b : Thm envM Γ (rzT (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))) st1b =ₒ
      appE (liftT (lit 3) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))) := by
    orw_ [hrz_app (by otype : Tm envM Γ (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))) hst1bT (litTy 3) hflP3, LiftStRel_rz (litTy 3) hst hst1bT hP hpre3, hkr_sb1]
  have hfl_in : Thm envM Γ (flevelT (piE (appE (liftT (lit 2) P zero) (bvarE zero))
      (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) (stγ st1a) =ₒ lit 2) := by
    unfold piE tagT; orw_ [flevelT_forallE, hfl_a, lit_sub 2 1, ← hγ1b]; exact hfl_b
  have hkr_in : Thm envM Γ (krT (piE (appE (liftT (lit 2) P zero) (bvarE zero))
      (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) st1a =ₒ
      piE (appE (liftT (lit 2) kP zero) (bvarE zero))
        (appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) := by
    orw_ [krT_pi_22 (by otype : Tm envM Γ (appE (liftT (lit 2) P zero) (bvarE zero)))
        (by otype : Tm envM Γ (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) hst1aT hfl_a hfl_b,
      hkr_a, hkr_b]
  have hrz_in : Thm envM Γ (rzT (piE (appE (liftT (lit 2) P zero) (bvarE zero))
      (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) st1a =ₒ
      rzPiLargeT (appE (liftT (lit 2) kP zero) (bvarE zero)) (appE (liftT (lit 2) rP zero) (bvarE zero))
        (appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))
        (appE (liftT (lit 3) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) := by
    orw_ [rzT_pi, hfl_a, lit_sub 2 1, ← hγ1b, hfl_b, lit_sub 2 1, hkr_a, hrz_a, hkr_b, hrz_b]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
  unfold krSuccTyT rzSuccTyT
  orw_ [rzT_pi, flevelT_nat_c, lit_sub 2 1, ← hγ1a, hfl_in, lit_sub 2 1,
    krT_nat_c hst1T, rzT_nat_c hst1T, hkr_in, hrz_in]
  rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]

/-- Shared `rzT` computation for `Case4BaseT` bodies (`recTyT`, `iotaZeroTyT`, `iotaSuccTyT`) instantiated at a large motive `P`. -/
theorem rzT_rec_parts_u2 {Γ : List VExpr} {P st : VExpr}
    (hP : Tm envM Γ P) (hst : Tm envM Γ st)
    (hflP : Thm envM Γ (flevelT P (stγ st) =ₒ lit 2))
    (hac : Thm envM Γ (AppCompatAll P)) :
    let kP := krT P st
    let rP := rzT P st
    Thm envM Γ (rzT (piE (krZeroTyT P) (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (bvarE zero))))) st =ₒ
      rzPiLargeT (krZeroTyT kP) (appE rP (numT (encExpr Incomplete.zero)))
        (piE (krSuccTyT kP) (piE natCode (appE (liftT (lit 3) kP zero) (bvarE zero))))
        (rzPiLargeT (krSuccTyT kP) (rzSuccTyT kP rP)
          (piE natCode (appE (liftT (lit 3) kP zero) (bvarE zero)))
          (rzPiLargeT natCode rzNatCode (appE (liftT (lit 3) kP zero) (bvarE zero)) (appE (liftT (lit 3) rP zero) (bvarE zero))))) ∧
    Thm envM Γ (rzT (piE (krZeroTyT P) (piE (krSuccTyT P) (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero))))) st =ₒ
      rzPiLargeT (krZeroTyT kP) (appE rP (numT (encExpr Incomplete.zero)))
        (piE (krSuccTyT kP) (appE (liftT (lit 2) kP zero) (numT (encExpr Incomplete.zero))))
        (rzPiLargeT (krSuccTyT kP) (rzSuccTyT kP rP)
          (appE (liftT (lit 2) kP zero) (numT (encExpr Incomplete.zero)))
          (appE (liftT (lit 2) rP zero) (numT (encExpr Incomplete.zero))))) ∧
    Thm envM Γ (rzT (piE (krZeroTyT P) (piE (krSuccTyT P) (piE natCode (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) st =ₒ
      rzPiLargeT (krZeroTyT kP) (appE rP (numT (encExpr Incomplete.zero)))
        (piE (krSuccTyT kP) (piE natCode (appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))
        (rzPiLargeT (krSuccTyT kP) (rzSuccTyT kP rP)
          (piE natCode (appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))
          (rzPiLargeT natCode rzNatCode
            (appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))
            (appE (liftT (lit 3) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) := by
  intro kP rP
  have hrz_app : ∀ {a st' m : VExpr} (ha : Tm envM Γ a) (hst' : Tm envM Γ st') (hm : Tm envM Γ m),
      Thm envM Γ (flevelT (liftT m P zero) (stγ st') =ₒ lit 2) →
      Thm envM Γ (rzT (appE (liftT m P zero) a) st' =ₒ appE (rzT (liftT m P zero) st') (krT a st')) := fun ha hst' hm hflPm => by
    unfold AppCompatAll at hac
    have s := Thm.allE (Thm.allE (Thm.allE hac hm) hst') ha; onorm_c at s
    have hr := rzT_of_krRzT_app_norm (by otype) ha hst' (by otype) s
    orw_ [hr, hflPm, lit_sub 2 1]; rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
  have ⟨hflz, _, hkrz⟩ := krT_krZeroTyT_inst hP hst hflP hac
  have ⟨hfls, _, hkrs⟩ := krT_krSuccTyT_inst hP hst hflP hac
  have hkr_z : ∀ {st' : VExpr}, Tm envM Γ st' → Thm envM Γ (krT (numT (encExpr Incomplete.zero)) st' =ₒ numT (encExpr Incomplete.zero)) := fun hst' => krT_zero_c hst'
  have hrzZ : Thm envM Γ (rzT (krZeroTyT P) st =ₒ appE rP (numT (encExpr Incomplete.zero))) := by
    unfold krZeroTyT
    have h := hrz_app (numTTy (encExpr Incomplete.zero)) hst Obj.zeroTy (by orw_ [liftT_zero_n hP Obj.zeroTy]; exact hflP)
    orw_ [liftT_zero_n hP Obj.zeroTy, hkr_z hst] at h; exact h
  let st1 := extSt (krZeroTyT P) st
  let st2 := extSt (krSuccTyT P) st1
  let st3 := extSt natCode st2
  have hst1T : Tm envM Γ st1 := by otype
  have hst2T : Tm envM Γ st2 := by otype
  have hst3T : Tm envM Γ st3 := by otype
  have hγ1_eq : Thm envM Γ (stγ st1 =ₒ S (pair (lit 1) (stγ st))) := by
    dsimp only [st1]; unfold extSt; orw_ [stγ_pack, hflz, lit_sub 2 1]
  have hγ2_eq : Thm envM Γ (stγ st2 =ₒ S (pair (lit 1) (stγ st1))) := by
    dsimp only [st2]; unfold extSt; orw_ [stγ_pack, hfls, lit_sub 2 1]
  have hγ3_eq : Thm envM Γ (stγ st3 =ₒ S (pair (lit 1) (stγ st2))) := by
    dsimp only [st3]; unfold extSt; orw_ [stγ_pack, flevelT_natCode (stγTy hst2T), lit_sub 2 1]
  have hkrS_eq : Thm envM Γ (krT (krSuccTyT P) st1 =ₒ krSuccTyT kP) := hkrs
  have hrzS : Thm envM Γ (rzT (krSuccTyT P) st1 =ₒ rzSuccTyT kP rP) := rzT_krSuccTyT_inst hP hst hflP hac
  -- Now assemble the 3 outer `rzT_pi` chains!
  have hpre2 := LiftStRel_ext2 (krZeroTyTTy hP) (krSuccTyTTy hP) hst
  have hpre3 := LiftStRel_ext3 (krZeroTyTTy hP) (krSuccTyTTy hP) natCodeTy hst
  have hflP2_st2 : Thm envM Γ (flevelT (liftT (lit 2) P zero) (stγ st2) =ₒ lit 2) := by
    orw_ [LiftStRel_flevel (litTy 2) hst hst2T hP hpre2]; exact hflP
  have hflP3_st3 : Thm envM Γ (flevelT (liftT (lit 3) P zero) (stγ st3) =ₒ lit 2) := by
    orw_ [LiftStRel_flevel (litTy 3) hst hst3T hP hpre3]; exact hflP
  have hkr_b0_st3 : Thm envM Γ (krT (bvarE zero) st3 =ₒ bvarE zero) := by
    dsimp only [st3]; unfold extSt
    orw_ [krT_bvar, stγ_pack, stK_pack, stSh_pack, nthLvlT_zero_cons, nthBvarT_zero_cons,
      flevelT_natCode, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
  have hkr_sb0_st3 : Thm envM Γ (krT (appE (numT (encExpr Incomplete.succ)) (bvarE zero)) st3 =ₒ
      appE (numT (encExpr Incomplete.succ)) (bvarE zero)) := by
    have hne4 : Thm envM Γ (¬ₒ (mod 7 (numT (encExpr Incomplete.succ)) =ₒ lit 4)) := by
      unfold Incomplete.succ; orw_ [numT_enc_const ``Nat.succ []]; exact mod7_tag_ne4 2 (by decide) (by decide) (by otype)
    have hfl_s : Thm envM Γ (flevelT (numT (encExpr Incomplete.succ)) (stγ st3) =ₒ lit 1) :=
      flevelT_succ_c (stγTy hst3T)
    have hkr_s : Thm envM Γ (krT (numT (encExpr Incomplete.succ)) st3 =ₒ numT (encExpr Incomplete.succ)) :=
      krT_succ_c hst3T
    have hfl_b0 : Thm envM Γ (flevelT (bvarE zero) (stγ st3) =ₒ lit 1) := by
      dsimp only [st3]; unfold bvarE tagT extSt; rw [lit_zero]
      orw_ [add_zero, stγ_pack, flevelT_bvar0, nthLvlT_zero_cons, flevelT_natCode, lit_sub 2 1]
    have hk := krT_app_ne4 (numTTy (encExpr Incomplete.succ)) (bvarETy Obj.zeroTy) hst3T hne4
    orw_ [hfl_s, hfl_b0, lit_sub 2 1, hkr_s, hkr_b0_st3] at hk
    rw [show lit 1 = S zero from rfl] at hk; orw_ [ifzT_succ, ifzT_succ] at hk; exact hk
  have mk_rz_chain : ∀ {tail ktail rtail : VExpr} (htail : Tm envM Γ tail) (hkt : Tm envM Γ ktail) (hrt : Tm envM Γ rtail),
      Thm envM Γ (flevelT tail (stγ st2) =ₒ lit 2) →
      Thm envM Γ (krT tail st2 =ₒ ktail) →
      Thm envM Γ (rzT tail st2 =ₒ rtail) →
      Thm envM Γ (rzT (piE (krZeroTyT P) (piE (krSuccTyT P) tail)) st =ₒ
        rzPiLargeT (krZeroTyT kP) (appE rP (numT (encExpr Incomplete.zero))) (piE (krSuccTyT kP) ktail)
          (rzPiLargeT (krSuccTyT kP) (rzSuccTyT kP rP) ktail rtail)) := fun {tail ktail rtail} htail hkt hrt hflt hkrt hrzt => by
    have hfl_1 : Thm envM Γ (flevelT (piE (krSuccTyT P) tail) (stγ st1) =ₒ lit 2) := by
      unfold piE tagT; orw_ [flevelT_forallE, hfls, lit_sub 2 1, ← hγ2_eq]; exact hflt
    have hkr_1 : Thm envM Γ (krT (piE (krSuccTyT P) tail) st1 =ₒ piE (krSuccTyT kP) ktail) := by
      orw_ [krT_pi_22 (krSuccTyTTy hP) htail hst1T hfls hflt, hkrS_eq, hkrt]
    have hrz_1 : Thm envM Γ (rzT (piE (krSuccTyT P) tail) st1 =ₒ rzPiLargeT (krSuccTyT kP) (rzSuccTyT kP rP) ktail rtail) := by
      orw_ [rzT_pi, hfls, lit_sub 2 1, ← hγ2_eq, hflt, lit_sub 2 1, hkrS_eq, hrzS, hkrt, hrzt]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
    orw_ [rzT_pi, hflz, lit_sub 2 1, ← hγ1_eq, hfl_1, lit_sub 2 1, hkrz, hrzZ, hkr_1, hrz_1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
  refine ⟨?_, ?_, ?_⟩
  · -- rec
    have hfl3 : Thm envM Γ (flevelT (appE (liftT (lit 3) P zero) (bvarE zero)) (stγ st3) =ₒ lit 2) := by
      unfold appE tagT; orw_ [flevelT_app, hflP3_st3]
    have hkr3 : Thm envM Γ (krT (appE (liftT (lit 3) P zero) (bvarE zero)) st3 =ₒ appE (liftT (lit 3) kP zero) (bvarE zero)) := by
      have hfl_b0 : Thm envM Γ (flevelT (bvarE zero) (stγ st3) =ₒ lit 1) := by
        dsimp only [st3]; unfold bvarE tagT extSt; rw [lit_zero]
        orw_ [add_zero, stγ_pack, flevelT_bvar0, nthLvlT_zero_cons, flevelT_natCode, lit_sub 2 1]
      unfold AppCompatAll at hac
      have s := Thm.allE (Thm.allE (Thm.allE hac (litTy 3)) hst3T) (bvarETy Obj.zeroTy); onorm_c at s
      have hk := krT_of_krRzT_app_norm (by otype) (bvarETy Obj.zeroTy) hst3T (by otype) s
      orw_ [hk, hflP3_st3, hfl_b0, lit_sub 2 1, LiftStRel_kr (litTy 3) hst hst3T hP hpre3, hkr_b0_st3]
      rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
    have hrz3 : Thm envM Γ (rzT (appE (liftT (lit 3) P zero) (bvarE zero)) st3 =ₒ appE (liftT (lit 3) rP zero) (bvarE zero)) := by
      orw_ [hrz_app (bvarETy Obj.zeroTy) hst3T (litTy 3) hflP3_st3, LiftStRel_rz (litTy 3) hst hst3T hP hpre3, hkr_b0_st3]
    refine mk_rz_chain (by otype) (by otype) (by otype)
      (by unfold piE tagT; orw_ [flevelT_forallE, flevelT_natCode, lit_sub 2 1, ← hγ3_eq]; exact hfl3)
      (by orw_ [krT_pi_22 natCodeTy (by otype : Tm envM Γ (appE (liftT (lit 3) P zero) (bvarE zero))) hst2T (flevelT_natCode (stγTy hst2T)) hfl3, krT_natCode hst2T, hkr3])
      (by orw_ [rzT_pi, flevelT_natCode, lit_sub 2 1, ← hγ3_eq, hfl3, lit_sub 2 1, krT_natCode hst2T, rzT_natCode hst2T, hkr3, hrz3]; rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ])
  · -- iotaZero
    have hfl2 : Thm envM Γ (flevelT (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero))) (stγ st2) =ₒ lit 2) := by
      unfold appE tagT; orw_ [flevelT_app, hflP2_st2]
    have hkr2 : Thm envM Γ (krT (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero))) st2 =ₒ
        appE (liftT (lit 2) kP zero) (numT (encExpr Incomplete.zero))) := by
      have hfl_z : Thm envM Γ (flevelT (numT (encExpr Incomplete.zero)) (stγ st2) =ₒ lit 1) :=
        flevelT_zero_c (stγTy hst2T)
      unfold AppCompatAll at hac
      have s := Thm.allE (Thm.allE (Thm.allE hac (litTy 2)) hst2T) (numTTy (encExpr Incomplete.zero)); onorm_c at s
      have hk := krT_of_krRzT_app_norm (by otype) (numTTy (encExpr Incomplete.zero)) hst2T (by otype) s
      orw_ [hk, hflP2_st2, hfl_z, lit_sub 2 1, LiftStRel_kr (litTy 2) hst hst2T hP hpre2, hkr_z hst2T]
      rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
    have hrz2 : Thm envM Γ (rzT (appE (liftT (lit 2) P zero) (numT (encExpr Incomplete.zero))) st2 =ₒ
        appE (liftT (lit 2) rP zero) (numT (encExpr Incomplete.zero))) := by
      orw_ [hrz_app (numTTy (encExpr Incomplete.zero)) hst2T (litTy 2) hflP2_st2, LiftStRel_rz (litTy 2) hst hst2T hP hpre2, hkr_z hst2T]
    exact mk_rz_chain (by otype) (by otype) (by otype) hfl2 hkr2 hrz2
  · -- iotaSucc
    have hfl3 : Thm envM Γ (flevelT (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) (stγ st3) =ₒ lit 2) := by
      unfold appE tagT; orw_ [flevelT_app, hflP3_st3]
    have hkr3 : Thm envM Γ (krT (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) st3 =ₒ
        appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) := by
      have hfl_sb0 : Thm envM Γ (flevelT (appE (numT (encExpr Incomplete.succ)) (bvarE zero)) (stγ st3) =ₒ lit 1) := by
        unfold appE tagT; orw_ [flevelT_app]; exact flevelT_succ_c (stγTy hst3T)
      unfold AppCompatAll at hac
      have s := Thm.allE (Thm.allE (Thm.allE hac (litTy 3)) hst3T) (by otype : Tm envM Γ (appE (numT (encExpr Incomplete.succ)) (bvarE zero))); onorm_c at s
      have hk := krT_of_krRzT_app_norm (by otype) (by otype) hst3T (by otype) s
      orw_ [hk, hflP3_st3, hfl_sb0, lit_sub 2 1, LiftStRel_kr (litTy 3) hst hst3T hP hpre3, hkr_sb0_st3]
      rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
    have hrz3 : Thm envM Γ (rzT (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) st3 =ₒ
        appE (liftT (lit 3) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) := by
      orw_ [hrz_app (by otype : Tm envM Γ (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) hst3T (litTy 3) hflP3_st3, LiftStRel_rz (litTy 3) hst hst3T hP hpre3, hkr_sb0_st3]
    refine mk_rz_chain (by otype) (by otype) (by otype)
      (by unfold piE tagT; orw_ [flevelT_forallE, flevelT_natCode, lit_sub 2 1, ← hγ3_eq]; exact hfl3)
      (by orw_ [krT_pi_22 natCodeTy (by otype : Tm envM Γ (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) hst2T (flevelT_natCode (stγTy hst2T)) hfl3, krT_natCode hst2T, hkr3])
      (by orw_ [rzT_pi, flevelT_natCode, lit_sub 2 1, ← hγ3_eq, hfl3, lit_sub 2 1, krT_natCode hst2T, rzT_natCode hst2T, hkr3, hrz3]; rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ])

theorem BDeriv_krPiPropSmallT_ty {Γ : List VExpr} {g kD kB : VExpr}
    (hg : Tm envM Γ g) (hkD : Tm envM Γ kD) (hkB : Tm envM Γ kB)
    (hdD : Thm envM Γ (BDeriv natT g kD kD predTyCode))
    (hdB : Thm envM Γ (BDeriv natT (S (pair trueST g)) kB kB predTyCode)) :
    Thm envM Γ (BDeriv natT g (krPiPropSmallT kD kB) (krPiPropSmallT kD kB) predTyCode) :=
  BDeriv_krPiPropSmallT_defeq hg hkD hkD hkB hkB hdD hdB

theorem BDeriv_krPiPropLargeT_ty {Γ : List VExpr} {g kD rD kB u : VExpr}
    (hg : Tm envM Γ g) (hkD : Tm envM Γ kD) (hrD : Tm envM Γ rD) (hkB : Tm envM Γ kB) (hu : Tm envM Γ u)
    (hlu : Thm envM Γ (le1T u =ₒ zero))
    (hdD : Thm envM Γ (BDeriv natT g kD kD (sortE u)))
    (hdrD : Thm envM Γ (BDeriv natT g rD rD (piE kD predTyCode)))
    (hdB : Thm envM Γ (BDeriv natT (S (pair kD g)) kB kB predTyCode)) :
    Thm envM Γ (BDeriv natT g (krPiPropLargeT kD rD kB) (krPiPropLargeT kD rD kB) predTyCode) :=
  BDeriv_krPiPropLargeT_defeq hg hu hlu hkD hkD hrD hrD hkB hkB hdD hdrD hdB

theorem BDeriv_rzPiLargeT_ty {Γ : List VExpr} {g kD rD kB rB uD uB : VExpr}
    (hg : Tm envM Γ g) (hkD : Tm envM Γ kD) (hrD : Tm envM Γ rD) (hkB : Tm envM Γ kB) (hrB : Tm envM Γ rB)
    (huD : Tm envM Γ uD) (huB : Tm envM Γ uB)
    (hluD : Thm envM Γ (le1T uD =ₒ zero)) (hluB : Thm envM Γ (le1T uB =ₒ zero))
    (hdD : Thm envM Γ (BDeriv natT g kD kD (sortE uD)))
    (hdrD : Thm envM Γ (BDeriv natT g rD rD (piE kD predTyCode)))
    (hdB : Thm envM Γ (BDeriv natT (S (pair kD g)) kB kB (sortE uB)))
    (hdrB : Thm envM Γ (BDeriv natT (S (pair kD g)) rB rB (piE kB predTyCode))) :
    Thm envM Γ (BDeriv natT g (rzPiLargeT kD rD kB rB) (rzPiLargeT kD rD kB rB) (piE (piE kD kB) predTyCode)) :=
  BDeriv_rzPiLargeT_defeq hg huD huB hluD hluB hkD hkD hrD hrD hkB hkB hrB hrB hdD hdrD hdB hdrB

theorem BDeriv_lam_truePred_ty {Γ : List VExpr} {g : VExpr} (hg : Tm envM Γ g) :
    Thm envM Γ (BDeriv natT g (lamE predTyCode truePredCode) (lamE predTyCode truePredCode) (piE predTyCode predTyCode)) :=
  BDeriv.lamDF hg lvlImax11CodeTy predTyCodeTy predTyCodeTy truePredCodeTy truePredCodeTy predTyCodeTy
    (BDeriv_predTyCode_ty hg) (BDeriv_truePredCode_ty (by otype))

theorem liftT_relTyCode {Γ : List VExpr} {m k : VExpr} (hm : Tm envM Γ m) (hk : Tm envM Γ k) :
    Thm envM Γ (liftT m relTyCode k =ₒ relTyCode) := by
  unfold relTyCode; exact liftT_closed_expr relTy 0 (by simp [relTy, nat, predTy, VExpr.ClosedN]) hm hk (zero_le hk)

theorem lift1_relTyCode {Γ : List VExpr} : Thm envM Γ (liftT (lit 1) relTyCode zero =ₒ relTyCode) :=
  liftT_relTyCode (litTy 1) Obj.zeroTy
theorem lift2_relTyCode {Γ : List VExpr} : Thm envM Γ (liftT (lit 2) relTyCode zero =ₒ relTyCode) :=
  liftT_relTyCode (litTy 2) Obj.zeroTy
theorem lift3_relTyCode {Γ : List VExpr} : Thm envM Γ (liftT (lit 3) relTyCode zero =ₒ relTyCode) :=
  liftT_relTyCode (litTy 3) Obj.zeroTy
theorem lift5_natCode {Γ : List VExpr} : Thm envM Γ (liftT (lit 5) natCode zero =ₒ natCode) :=
  liftT_natCode (litTy 5) Obj.zeroTy

theorem lift_add_lit {Γ : List VExpr} (a b : Nat) {e : VExpr} (he : Tm envM Γ e) :
    Thm envM Γ (liftT (lit a) (liftT (lit b) e zero) zero =ₒ liftT (lit (a + b)) e zero) := by
  orw_ [liftT_add_zero (litTy a) (litTy b) he, add_lit a b]

theorem lift3_eq_lift21 {Γ : List VExpr} {e : VExpr} (he : Tm envM Γ e) :
    Thm envM Γ (liftT (lit 2) (liftT (lit 1) e zero) zero =ₒ liftT (lit 3) e zero) := lift_add_lit 2 1 he
theorem lift5_eq_lift14 {Γ : List VExpr} {e : VExpr} (he : Tm envM Γ e) :
    Thm envM Γ (liftT (lit 1) (liftT (lit 4) e zero) zero =ₒ liftT (lit 5) e zero) := lift_add_lit 1 4 he
theorem lift5_eq_lift23 {Γ : List VExpr} {e : VExpr} (he : Tm envM Γ e) :
    Thm envM Γ (liftT (lit 2) (liftT (lit 3) e zero) zero =ₒ liftT (lit 5) e zero) := lift_add_lit 2 3 he
theorem lift6_eq_lift15 {Γ : List VExpr} {e : VExpr} (he : Tm envM Γ e) :
    Thm envM Γ (liftT (lit 1) (liftT (lit 5) e zero) zero =ₒ liftT (lit 6) e zero) := lift_add_lit 1 5 he
theorem lift6_eq_lift33 {Γ : List VExpr} {e : VExpr} (he : Tm envM Γ e) :
    Thm envM Γ (liftT (lit 3) (liftT (lit 3) e zero) zero =ₒ liftT (lit 6) e zero) := lift_add_lit 3 3 he
theorem lift7_eq_lift25 {Γ : List VExpr} {e : VExpr} (he : Tm envM Γ e) :
    Thm envM Γ (liftT (lit 2) (liftT (lit 5) e zero) zero =ₒ liftT (lit 7) e zero) := lift_add_lit 2 5 he
theorem lift9_eq_lift36 {Γ : List VExpr} {e : VExpr} (he : Tm envM Γ e) :
    Thm envM Γ (liftT (lit 3) (liftT (lit 6) e zero) zero =ₒ liftT (lit 9) e zero) := lift_add_lit 3 6 he
theorem lift10_eq_lift37 {Γ : List VExpr} {e : VExpr} (he : Tm envM Γ e) :
    Thm envM Γ (liftT (lit 3) (liftT (lit 7) e zero) zero =ₒ liftT (lit 10) e zero) := lift_add_lit 3 7 he

private theorem instT_liftT_add1 {Γ : List VExpr} {m e a : VExpr}
    (hm : Tm envM Γ m) (he : Tm envM Γ e) (ha : Tm envM Γ a) :
    Thm envM Γ (instT (liftT (add m (lit 1)) e zero) a zero =ₒ liftT m e zero) := by
  have h1 : Thm envM Γ (liftT (add m (lit 1)) e zero =ₒ liftT (lit 1) (liftT m e zero) zero) := by
    orw_ [add_comm hm (litTy 1), ← liftT_add_zero (litTy 1) hm he]
  orw_ [h1, instT_liftT_self]

private theorem bvar_nat3 {Γ : List VExpr} (g D1 D2 D3 : VExpr)
    (hg : Tm envM Γ g) (h1 : Tm envM Γ D1) (h2 : Tm envM Γ D2) (h3 : Tm envM Γ D3) :
    Thm envM Γ (BDeriv natT (S (pair D3 (S (pair D2 (S (pair D1 (S (pair natCode g)))))))) (bvarE (lit 3)) (bvarE (lit 3)) natCode) := by
  have hw := bweak1_cons D3 (by otype) h3 (bvarETy (litTy 2)) (bvarETy (litTy 2)) natCodeTy (bvar_nat2 g D2 D1 hg h2 h1)
  have hl : Thm envM Γ (liftT (lit 1) (bvarE (lit 2)) zero =ₒ bvarE (lit 3)) := by
    orw_ [liftT_bvarE_ge (litTy 1) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 1 2]
  exact bcongr_ty lift1_natCode (bcongr_lr hl hl hw)

private theorem bvar_nat4 {Γ : List VExpr} (g D1 D2 D3 D4 : VExpr)
    (hg : Tm envM Γ g) (h1 : Tm envM Γ D1) (h2 : Tm envM Γ D2) (h3 : Tm envM Γ D3) (h4 : Tm envM Γ D4) :
    Thm envM Γ (BDeriv natT (S (pair D4 (S (pair D3 (S (pair D2 (S (pair D1 (S (pair natCode g)))))))))) (bvarE (lit 4)) (bvarE (lit 4)) natCode) := by
  have hw := bweak1_cons D4 (by otype) h4 (bvarETy (litTy 3)) (bvarETy (litTy 3)) natCodeTy (bvar_nat3 g D1 D2 D3 hg h1 h2 h3)
  have hl : Thm envM Γ (liftT (lit 1) (bvarE (lit 3)) zero =ₒ bvarE (lit 4)) := by
    orw_ [liftT_bvarE_ge (litTy 1) (litTy 3) Obj.zeroTy (zero_le (litTy 3)), add_lit 1 3]
  exact bcongr_ty lift1_natCode (bcongr_lr hl hl hw)

private theorem liftT1_natRec_step {Γ : List VExpr} {P s : VExpr}
    (hP : Tm envM Γ P) (hs : Tm envM Γ s) :
    Thm envM Γ (liftT (lit 1)
      (allE (impE (EvT (appE (liftT (lit 3) P zero) (bvarE (lit 2))) (bvarE zero))
        (EvT (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 2))))
             (appTT (appTT (liftT (lit 3) s zero) (bvarE (lit 1))) (bvarE zero))))) zero =ₒ
      allE (impE (EvT (appE (liftT (lit 4) P zero) (bvarE (lit 3))) (bvarE zero))
        (EvT (appE (liftT (lit 4) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 3))))
             (appTT (appTT (liftT (lit 4) s zero) (bvarE (lit 2))) (bvarE zero))))) := by
  orw_ [liftT_allE, S0_1, liftT_impE, liftT_EvT, liftT_EvT,
    liftT_appE, liftT_appE, liftT_appE, liftT_appTT, liftT_appTT,
    liftT_liftT_absorb (litTy 1) hP (litTy 3) Obj.zeroTy (zero_le (litTy 1)) (lit_le (by decide : 1 ≤ 3)),
    liftT_liftT_absorb (litTy 1) hs (litTy 3) Obj.zeroTy (zero_le (litTy 1)) (lit_le (by decide : 1 ≤ 3)),
    liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 1) (litTy 1) (zero_le (litTy 1)),
    liftT_bvarE_ge (litTy 1) (litTy 2) (litTy 1) (lit_le (by decide : 1 ≤ 2)),
    liftT_bvarE_ge (litTy 1) (litTy 1) (litTy 1) (le_refl (litTy 1)),
    liftT_bvarE_lt (litTy 1) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy)]
  orw_ [add_lit 1 3, add_lit 1 2, add_lit 1 1]

private theorem liftT1_natRec_body {Γ : List VExpr} {P s : VExpr}
    (hP : Tm envM Γ P) (hs : Tm envM Γ s) :
    Thm envM Γ (liftT (lit 1)
      (EvT (appE (liftT (lit 4) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 3))))
           (appTT (appTT (liftT (lit 4) s zero) (bvarE (lit 2))) (bvarE zero))) zero =ₒ
      EvT (appE (liftT (lit 5) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 4))))
          (appTT (appTT (liftT (lit 5) s zero) (bvarE (lit 3))) (bvarE (lit 1)))) := by
  orw_ [liftT_EvT, liftT_appE, lift5_eq_lift14 hP, liftT_appE,
    liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy),
    liftT_bvarE_ge (litTy 1) (litTy 3) Obj.zeroTy (zero_le (litTy 3)),
    liftT_appTT, liftT_appTT, lift5_eq_lift14 hs,
    liftT_bvarE_ge (litTy 1) (litTy 2) Obj.zeroTy (zero_le (litTy 2)),
    liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy)]
  orw_ [add_lit 1 3, add_lit 1 2, add_zero (litTy 1)]

/-- Shared inductive core for `Nat.rec.{u}` / `iotaSucc.{u}` when `levT u = 1` (`Prop` motive `P : relTyCode`). -/
theorem BInhabT_rec_u1_body {Γ : List VExpr} {Δ P ls cP cz cs n cn : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P) (hls : Tm envM Γ ls) (hcP : Tm envM Γ cP)
    (hcz : Tm envM Γ cz) (hcs : Tm envM Γ cs) (hn : Tm envM Γ n) (hcn : Tm envM Γ cn)
    (hdP : Thm envM Γ (BDeriv natT Δ P P relTyCode))
    (hdls : Thm envM Γ (BDeriv natT Δ ls ls natCode)) (hdcP : Thm envM Γ (BDeriv natT Δ cP cP natCode))
    (hdcz : Thm envM Γ (BDeriv natT Δ cz cz natCode)) (hdcs : Thm envM Γ (BDeriv natT Δ cs cs natCode))
    (hdn : Thm envM Γ (BDeriv natT Δ n n natCode)) (hdcn : Thm envM Γ (BDeriv natT Δ cn cn natCode))
    (hBase : Thm envM Γ (BInhabT Δ (EvT (appE P (numT (encExpr Incomplete.zero))) cz)))
    (hStep : Thm envM Γ (BInhabT Δ (EvT (krPiPropLargeT natCode rzNatCode
      (krPiPropSmallT (appE (liftT (lit 1) P zero) (bvarE zero))
        (appE (liftT (lit 2) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))) cs)))
    (hN : Thm envM Γ (BInhabT Δ (EvT (appE rzNatCode n) cn))) :
    Thm envM Γ (BInhabT Δ (EvT (appE P n) (appTT (appTT (appTT (appTT (recCodeTT ls) cP) cz) cs) cn))) := by
  refine BInhabT_natRec_ev_ind hΔ hP hls hcP hcz hcs hn hcn hdP hdls hdcP hdcz hdcs hdn hdcn hBase ?_ hN
  -- Build the step hypothesis for `BInhabT_natRec_ev_ind` by eliminating `hStep` with `krPiPropLargeT_elim` + `krPiPropSmallT_elim`!
  refine BInhabT_all_intro hΔ (by otype) (BInhabT_all_intro (by otype) (by otype) ?_)
  let evRz := EvT (appE rzNatCode (bvarE (lit 1))) (bvarE zero)
  let Δ2 := S (pair natCode (S (pair natCode Δ)))
  have hEv_rz_ty : Thm envM Γ (BDeriv natT Δ2 evRz evRz (lit 1)) := by
    have hrz := bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty (by otype : Tm envM Γ Δ2))
    have hp := bcongr_inst_predTy
      (BDeriv.appDF (by otype) natCodeTy predTyCodeTy (by otype) (by otype) (by otype) (by otype) hrz (bvar_nat1 Δ natCode hΔ natCodeTy))
    exact BDeriv_EvT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hp (bvar_nat0 (S (pair natCode Δ)) (by otype))
  refine BInhabT_imp_intro (by otype) (by otype) (by otype) hEv_rz_ty ?_
  orw_ [liftT1_natRec_step hP hcs]
  let Δ3 := S (pair evRz Δ2)
  have hctx3 := CtxExtRel_cons3 hΔ natCodeTy natCodeTy (by otype : Tm envM Γ evRz)
  have hP3 := bcongr_ty lift3_relTyCode (CtxExtRel_apply (litTy 3) hΔ (by otype) hP hP relTyCodeTy hctx3 hdP)
  have hcs3 := bcongr_ty lift3_natCode (CtxExtRel_apply (litTy 3) hΔ (by otype) hcs hcs natCodeTy hctx3 hdcs)
  have hStep3 := BInhabT_weak_CtxExtRel (litTy 3) hΔ (by otype : Tm envM Γ Δ3) (by otype) hctx3 hStep
  have hStep3_eq : Thm envM Γ (liftT (lit 3) (EvT (krPiPropLargeT natCode rzNatCode
      (krPiPropSmallT (appE (liftT (lit 1) P zero) (bvarE zero))
        (appE (liftT (lit 2) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))) cs) zero =ₒ
      EvT (krPiPropLargeT natCode rzNatCode
        (krPiPropSmallT (appE (liftT (lit 4) P zero) (bvarE zero))
          (appE (liftT (lit 5) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
        (liftT (lit 3) cs zero)) := by
    have hlift_kS : Thm envM Γ (liftT (lit 3) (krPiPropSmallT (appE (liftT (lit 1) P zero) (bvarE zero))
        (appE (liftT (lit 2) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) (lit 1) =ₒ
        krPiPropSmallT (appE (liftT (lit 4) P zero) (bvarE zero))
          (appE (liftT (lit 5) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) := by
      orw_ [liftT_krPiPropSmallT, S1_2,
        liftT_appE,
        liftT_liftT_absorb (litTy 3) hP (litTy 1) Obj.zeroTy (zero_le (litTy 1)) (le_refl (litTy 1)),
        liftT_bvarE_lt (litTy 3) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy),
        liftT_appE,
        liftT_liftT_absorb (litTy 3) hP (litTy 2) Obj.zeroTy (zero_le (litTy 2)) (le_refl (litTy 2)),
        liftT_appE,
        liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 3) (litTy 2) (zero_le (litTy 2)),
        liftT_bvarE_lt (litTy 3) (litTy 1) (litTy 2) (lit_lt (by decide : 1 < 2))]
      orw_ [add_lit 3 1, add_lit 3 2]
    orw_ [liftT_EvT, liftT_krPiPropLargeT, S0_1,
      liftT_natCode (litTy 3) Obj.zeroTy, liftT_rzNatCode (litTy 3) Obj.zeroTy, hlift_kS]
  orw_ [hStep3_eq] at hStep3
  -- Eliminate outer `krPiPropLargeT` at `m := bvar 2`, `cm := bvar 1`, `hEv_m := bvar 0`!
  have hdm3 := bvar_nat2 Δ evRz natCode hΔ (by otype) natCodeTy
  have hdcm3 := bvar_nat1 (S (pair natCode Δ)) evRz (STy (pairTy natCodeTy hΔ)) (by otype : Tm envM Γ evRz)
  have hEvm3 := bvar_hyp0_ (by otype : Tm envM Γ Δ2) (by otype : Tm envM Γ evRz)
  have hEvm3_eq : Thm envM Γ (liftT (lit 1) evRz zero =ₒ EvT (appE rzNatCode (bvarE (lit 2))) (bvarE (lit 1))) := by
    dsimp only [evRz]
    orw_ [liftT_EvT, liftT_appE (litTy 1) rzNatCodeTy (bvarETy (litTy 1)) Obj.zeroTy,
      liftT_rzNatCode (litTy 1) Obj.zeroTy, liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1,
      liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
  orw_ [hEvm3_eq] at hEvm3
  have hP4 : Thm envM Γ (BDeriv natT (S (pair natCode Δ3))
      (liftT (lit 4) P zero) (liftT (lit 4) P zero) relTyCode) :=
    bcongr_ty lift1_relTyCode (bcongr_lr (lift4_eq_lift13 hP) (lift4_eq_lift13 hP) (bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) relTyCodeTy hP3))
  have hP5 : Thm envM Γ (BDeriv natT (S (pair trueST (S (pair natCode Δ3))))
      (liftT (lit 5) P zero) (liftT (lit 5) P zero) relTyCode) :=
    bcongr_ty lift1_relTyCode (bcongr_lr (lift5_eq_lift14 hP) (lift5_eq_lift14 hP) (bweak1_cons trueST (by otype) trueSTTy (by otype) (by otype) relTyCodeTy hP4))
  have hdkS3 : Thm envM Γ (BDeriv natT (S (pair natCode Δ3))
      (krPiPropSmallT (appE (liftT (lit 4) P zero) (bvarE zero)) (appE (liftT (lit 5) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))
      (krPiPropSmallT (appE (liftT (lit 4) P zero) (bvarE zero)) (appE (liftT (lit 5) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) predTyCode) := by
    have hdD := bcongr_inst_predTy
      (BDeriv.appDF (by otype) natCodeTy predTyCodeTy (by otype) (by otype) (by otype) (by otype) (bcongr_ty relTyCode_eq_pi hP4) (bvar_nat0 Δ3 (by otype)))
    have hdB := bcongr_inst_predTy
      (BDeriv.appDF (by otype) natCodeTy predTyCodeTy (by otype) (by otype) (by otype) (by otype) (bcongr_ty relTyCode_eq_pi hP5)
        (BDeriv_succ_app (by otype) (bvarETy (litTy 1)) (bvar_nat1 Δ3 trueST (by otype) trueSTTy)))
    exact BDeriv_krPiPropSmallT_ty (by otype) (by otype) (by otype) hdD hdB
  have hEv_sm3 := BInhabT_Ev_krPiPropLargeT_elim (by otype) natCodeTy rzNatCodeTy (by otype) lvl1CodeTy (by otype) (by otype) (by otype)
    le1T_lvl1 (BDeriv_natCode_ty (by otype)) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty (by otype))) hdkS3 hcs3 hdm3 hdcm3 hStep3 hEvm3
  have hinst_kS : Thm envM Γ (instT (krPiPropSmallT (appE (liftT (lit 4) P zero) (bvarE zero))
      (appE (liftT (lit 5) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) (bvarE (lit 2)) zero =ₒ
      krPiPropSmallT (appE (liftT (lit 3) P zero) (bvarE (lit 2)))
        (appE (liftT (lit 4) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 3))))) := by
    orw_ [instT_krPiPropSmallT, S0_1,
      instT_appE,
      instT_liftT_succ_zero 3 hP (bvarETy (litTy 2)),
      instT_bvarE_eq (bvarETy (litTy 2)) Obj.zeroTy, liftT_zero_n (bvarETy (litTy 2)) Obj.zeroTy,
      instT_appE,
      instT_liftT_succ_le 4 1 (by decide) hP (bvarETy (litTy 2)),
      instT_appE,
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (bvarETy (litTy 2)) (litTy 1) (zero_le (litTy 1)),
      instT_bvarE_eq (bvarETy (litTy 2)) (litTy 1),
      liftT_bvarE_ge (litTy 1) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 1 2]
  orw_ [hinst_kS] at hEv_sm3
  -- Now intro `cy : natCode` and `hEv_y : EvT (appE (lift 4 P 0) (bvar 3)) (bvar 0)` and eliminate `hEv_sm3`!
  refine BInhabT_all_intro (by otype) (by otype) ?_
  let Δ4 := S (pair natCode Δ3)
  let evY := EvT (appE (liftT (lit 4) P zero) (bvarE (lit 3))) (bvarE zero)
  have hEv_y_ty : Thm envM Γ (BDeriv natT Δ4 evY evY (lit 1)) := by
    have hp := bcongr_inst_predTy
      (BDeriv.appDF (by otype) natCodeTy predTyCodeTy (by otype) (by otype) (by otype) (by otype) (bcongr_ty relTyCode_eq_pi hP4)
        (bvar_nat3 Δ natCode evRz natCode hΔ natCodeTy (by otype) natCodeTy))
    exact BDeriv_EvT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hp (bvar_nat0 Δ3 (by otype))
  refine BInhabT_imp_intro (by otype) (by otype) (by otype) hEv_y_ty ?_
  orw_ [liftT1_natRec_body hP hcs]
  let Δ5 := S (pair evY Δ4)
  have hctx2 := CtxExtRel_cons2 (by otype : Tm envM Γ Δ3) natCodeTy (by otype : Tm envM Γ evY)
  have hP5' := bcongr_ty lift2_relTyCode (bcongr_lr (lift5_eq_lift23 hP) (lift5_eq_lift23 hP)
    (CtxExtRel_apply (litTy 2) (by otype) (by otype) (by otype) (by otype) relTyCodeTy hctx2 hP3))
  have hP6' := bcongr_ty lift1_relTyCode (bcongr_lr (lift6_eq_lift15 hP) (lift6_eq_lift15 hP)
    (bweak1_cons trueST (by otype) trueSTTy (by otype) (by otype) relTyCodeTy hP5'))
  have hdm5 := bvar_nat4 Δ natCode evRz natCode evY hΔ natCodeTy (by otype) natCodeTy (by otype)
  have hdcm5 := bvar_nat3 (S (pair natCode Δ)) evRz natCode evY (by otype) (by otype) natCodeTy (by otype)
  have hdcy5 := bvar_nat1 Δ3 evY (by otype : Tm envM Γ Δ3) (by otype : Tm envM Γ evY)
  have hcs5 := bcongr_ty lift2_natCode (bcongr_lr (lift5_eq_lift23 hcs) (lift5_eq_lift23 hcs)
    (CtxExtRel_apply (litTy 2) (by otype) (by otype) (by otype) (by otype) natCodeTy hctx2 hcs3))
  have hEv_sm5 := BInhabT_weak_CtxExtRel (litTy 2) (by otype) (by otype) (by otype) hctx2 hEv_sm3
  have hEv_sm5_eq : Thm envM Γ (liftT (lit 2) (EvT (krPiPropSmallT (appE (liftT (lit 3) P zero) (bvarE (lit 2)))
      (appE (liftT (lit 4) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 3)))))
      (appTT (liftT (lit 3) cs zero) (bvarE (lit 1)))) zero =ₒ
      EvT (krPiPropSmallT (appE (liftT (lit 5) P zero) (bvarE (lit 4)))
        (appE (liftT (lit 6) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 5)))))
        (appTT (liftT (lit 5) cs zero) (bvarE (lit 3)))) := by
    orw_ [liftT_EvT, liftT_appTT,
      lift5_eq_lift23 hcs, liftT_bvarE_ge (litTy 2) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 2 1,
      liftT_krPiPropSmallT, S0_1,
      liftT_appE, lift5_eq_lift23 hP,
      liftT_bvarE_ge (litTy 2) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 2 2,
      liftT_appE,
      liftT_liftT_absorb (litTy 2) hP (litTy 4) Obj.zeroTy (zero_le (litTy 1)) (lit_le (by decide : 1 ≤ 4)),
      liftT_appE,
      liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 2) (litTy 1) (zero_le (litTy 1)),
      liftT_bvarE_ge (litTy 2) (litTy 3) (litTy 1) (lit_le (by decide : 1 ≤ 3)), add_lit 2 3, add_lit 2 4]
  orw_ [hEv_sm5_eq] at hEv_sm5
  have hEv_y5 := bvar_hyp0_ (by otype : Tm envM Γ Δ4) (by otype : Tm envM Γ evY)
  have hEv_y5_eq : Thm envM Γ (liftT (lit 1) evY zero =ₒ EvT (appE (liftT (lit 5) P zero) (bvarE (lit 4))) (bvarE (lit 1))) := by
    dsimp only [evY]
    orw_ [liftT_EvT, liftT_appE,
      lift5_eq_lift14 hP, liftT_bvarE_ge (litTy 1) (litTy 3) Obj.zeroTy (zero_le (litTy 3)), add_lit 1 3,
      liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
  orw_ [hEv_y5_eq] at hEv_y5
  have hdkD5 := bcongr_inst_predTy
    (BDeriv.appDF (by otype) natCodeTy predTyCodeTy (by otype) (by otype) (by otype) (by otype) (bcongr_ty relTyCode_eq_pi hP5') hdm5)
  have hdkB5 := bcongr_inst_predTy
    (BDeriv.appDF (by otype) natCodeTy predTyCodeTy (by otype) (by otype) (by otype) (by otype) (bcongr_ty relTyCode_eq_pi hP6')
      (BDeriv_succ_app (by otype) (bvarETy (litTy 5)) (by
        have hw := bweak1_cons trueST (by otype) trueSTTy (bvarETy (litTy 4)) (bvarETy (litTy 4)) natCodeTy hdm5
        have hl : Thm envM Γ (liftT (lit 1) (bvarE (lit 4)) zero =ₒ bvarE (lit 5)) := by
          orw_ [liftT_bvarE_ge (litTy 1) (litTy 4) Obj.zeroTy (zero_le (litTy 4)), add_lit 1 4]
        exact bcongr_ty lift1_natCode (bcongr_lr hl hl hw))))
  have hres := BInhabT_Ev_krPiPropSmallT_elim (by otype) (by otype) (by otype) (by otype) (by otype)
    hdkD5 hdkB5 (BDeriv_appTT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hcs5 hdcm5) hdcy5 hEv_sm5 hEv_y5
  have hinst_res : Thm envM Γ (instT (appE (liftT (lit 6) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 5)))) trueIT zero =ₒ
      appE (liftT (lit 5) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 4)))) := by
    orw_ [instT_appE, instT_liftT_succ_zero 5 hP trueITTy,
      instT_appE,
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) trueITTy Obj.zeroTy (le_refl Obj.zeroTy),
      instT_bvarE_gt (litTy 5) trueITTy Obj.zeroTy (lit_lt (by decide : 0 < 5)), lit_sub 5 1]
  change Thm envM Γ (BInhabT _ (EvT (instT (appE (liftT (lit 6) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 5)))) trueIT zero) _)) at hres
  orw_ [hinst_res] at hres; exact hres

/-- Outer elimination of `EvT (appE (rzSuccTy0T kP rP) hs) chs` at `(m, cm, hEv_m)`. -/
private theorem BInhabT_Ev_rzSuccTy0T_elim1 {Γ : List VExpr} {Δ v kP rP hs chs m cm : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP)
    (hhs : Tm envM Γ hs) (hchs : Tm envM Γ chs) (hm : Tm envM Γ m) (hcm : Tm envM Γ cm)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode))))
    (hdhs : Thm envM Γ (BDeriv natT Δ hs hs (krSuccTy0T kP)))
    (hdchs : Thm envM Γ (BDeriv natT Δ chs chs natCode))
    (hdm : Thm envM Γ (BDeriv natT Δ m m natCode))
    (hdcm : Thm envM Γ (BDeriv natT Δ cm cm natCode))
    (hStep : Thm envM Γ (BInhabT Δ (EvT (appE (rzSuccTy0T kP rP) hs) chs)))
    (hEvm : Thm envM Γ (BInhabT Δ (EvT (appE rzNatCode m) cm))) :
    Thm envM Γ (BInhabT Δ (EvT (appE (rzPiLargeT (appE kP m) (appE rP m)
      (appE (liftT (lit 1) kP zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) m zero)))
      (appE (liftT (lit 1) rP zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) m zero))))
      (appE hs m)) (appTT chs cm))) := by
  let Δ1 := S (pair natCode Δ)
  let Δ2 := S (pair (appE (liftT (lit 1) kP zero) (bvarE zero)) Δ1)
  have hΔ1 : Tm envM Γ Δ1 := by otype
  have hΔ2 : Tm envM Γ Δ2 := by otype
  have hkP1T : Tm envM Γ (liftT (lit 1) kP zero) := by otype
  have hkP2T : Tm envM Γ (liftT (lit 2) kP zero) := by otype
  have hrP1T : Tm envM Γ (liftT (lit 1) rP zero) := by otype
  have hrP2T : Tm envM Γ (liftT (lit 2) rP zero) := by otype
  have hdkP1 := BDeriv_motive_weak hΔ natCodeTy hkP hkP hv hdkP
  have hdkP2 := BDeriv_motive_weak hΔ1 (by otype : Tm envM Γ (appE (liftT (lit 1) kP zero) (bvarE zero))) hkP1T hkP1T hv hdkP1
  orw_ [lift2_eq_lift11 hkP] at hdkP2
  have hPm1 := BDeriv_motive_app hΔ1 hkP1T hkP1T (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) hv hdkP1 (bvar_nat0 Δ hΔ)
  have hsb1T : Tm envM Γ (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) := by otype
  have hPsm2 := BDeriv_motive_app hΔ2 hkP2T hkP2T hsb1T hsb1T hv hdkP2
    (BDeriv_succ_app hΔ2 (bvarETy (litTy 1)) (bvar_nat1 Δ (appE (liftT (lit 1) kP zero) (bvarE zero)) hΔ (by otype)))
  have hpi_in_ty := BDeriv.forallEDF hΔ1 hv hv (by otype) (by otype) (by otype) (by otype) hle1 hle1 hPm1 hPsm2
  have hdrP1 : Thm envM Γ (BDeriv natT Δ1 (liftT (lit 1) rP zero) (liftT (lit 1) rP zero)
      (piE natCode (piE (appE (liftT (lit 2) kP zero) (bvarE zero)) predTyCode))) := by
    have hw := bweak1_cons natCode hΔ natCodeTy hrP hrP (by otype) hdrP
    have hty : Thm envM Γ (liftT (lit 1) (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode)) zero =ₒ
        piE natCode (piE (appE (liftT (lit 2) kP zero) (bvarE zero)) predTyCode)) := by
      orw_ [liftT_piE, S0_1, liftT_natCode (litTy 1) Obj.zeroTy,
        liftT_piE, S1_2, liftT_appE,
        liftT_liftT_absorb (litTy 1) hkP (litTy 1) Obj.zeroTy (zero_le (litTy 1)) (le_refl (litTy 1)),
        liftT_bvarE_lt (litTy 1) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy), liftT_predTyCode (litTy 1) (litTy 2)]
      orw_ [add_lit 1 1]
    exact bcongr_ty hty hw
  have hdrP2 : Thm envM Γ (BDeriv natT Δ2 (liftT (lit 2) rP zero) (liftT (lit 2) rP zero)
      (piE natCode (piE (appE (liftT (lit 3) kP zero) (bvarE zero)) predTyCode))) := by
    have hw := bweak1_cons (appE (liftT (lit 1) kP zero) (bvarE zero)) hΔ1 (by otype) hrP1T hrP1T (by otype) hdrP1
    have hty : Thm envM Γ (liftT (lit 1) (piE natCode (piE (appE (liftT (lit 2) kP zero) (bvarE zero)) predTyCode)) zero =ₒ
        piE natCode (piE (appE (liftT (lit 3) kP zero) (bvarE zero)) predTyCode)) := by
      orw_ [liftT_piE, S0_1, liftT_natCode (litTy 1) Obj.zeroTy,
        liftT_piE, S1_2, liftT_appE,
        liftT_liftT_absorb (litTy 1) hkP (litTy 2) Obj.zeroTy (zero_le (litTy 1)) (lit_le (by decide : 1 ≤ 2)),
        liftT_bvarE_lt (litTy 1) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy), liftT_predTyCode (litTy 1) (litTy 2)]
      orw_ [add_lit 1 2]
    exact bcongr_ty hty (bcongr_lr (lift2_eq_lift11 hrP) (lift2_eq_lift11 hrP) hw)
  have hdr_a1 : Thm envM Γ (BDeriv natT Δ1 (appE (liftT (lit 1) rP zero) (bvarE zero)) (appE (liftT (lit 1) rP zero) (bvarE zero))
      (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode)) := by
    have h := bapp hdrP1 (bvar_nat0 Δ hΔ)
    have hty : Thm envM Γ (instT (piE (appE (liftT (lit 2) kP zero) (bvarE zero)) predTyCode) (bvarE zero) zero =ₒ
        piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode) := by
      orw_ [instT_piE, S0_1, instT_appE,
        instT_liftT_succ_zero 1 hkP (bvarETy Obj.zeroTy), instT_bvarE_eq (bvarETy Obj.zeroTy) Obj.zeroTy,
        liftT_zero_n (bvarETy Obj.zeroTy) Obj.zeroTy, instT_predTyCode (bvarETy Obj.zeroTy) (litTy 1)]
    exact bcongr_ty hty h
  have hdr_b2 : Thm envM Γ (BDeriv natT Δ2 (appE (liftT (lit 2) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))
      (appE (liftT (lit 2) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))
      (piE (appE (liftT (lit 2) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))) predTyCode)) := by
    have hsb1 := BDeriv_succ_app hΔ2 (bvarETy (litTy 1)) (bvar_nat1 Δ (appE (liftT (lit 1) kP zero) (bvarE zero)) hΔ (by otype))
    have h := bapp hdrP2 hsb1
    have hty : Thm envM Γ (instT (piE (appE (liftT (lit 3) kP zero) (bvarE zero)) predTyCode) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) zero =ₒ
        piE (appE (liftT (lit 2) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))) predTyCode) := by
      orw_ [instT_piE, S0_1, instT_appE, instT_liftT_succ_zero 2, instT_bvarE_eq, liftT_zero_n, instT_predTyCode]
    exact bcongr_ty hty h
  have hdr_in1 := BDeriv_rzPiLargeT_ty hΔ1 (by otype : Tm envM Γ (appE (liftT (lit 1) kP zero) (bvarE zero)))
    (by otype : Tm envM Γ (appE (liftT (lit 1) rP zero) (bvarE zero)))
    (by otype : Tm envM Γ (appE (liftT (lit 2) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))
    (by otype : Tm envM Γ (appE (liftT (lit 2) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))
    hv hv hle1 hle1 hPm1 hdr_a1 hPsm2 hdr_b2
  have hle_vv := le1T_imax_of_le1 hv hv hle1 hle1
  unfold rzSuccTy0T at hStep
  have h1 := BInhabT_Ev_rzPiLargeT_elim hΔ natCodeTy rzNatCodeTy
    (by otype : Tm envM Γ (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) (appE (liftT (lit 2) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
    (by otype : Tm envM Γ (rzPiLargeT (appE (liftT (lit 1) kP zero) (bvarE zero)) (appE (liftT (lit 1) rP zero) (bvarE zero)) (appE (liftT (lit 2) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))) (appE (liftT (lit 2) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))))
    lvl1CodeTy (by otype : Tm envM Γ (imaxLT v v)) hhs hchs hm hcm
    le1T_lvl1 hle_vv (BDeriv_natCode_ty hΔ) (bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty hΔ)) hpi_in_ty hdr_in1 hdhs hdchs hdm hdcm hStep hEvm
  have hinst_rz : Thm envM Γ (instT (rzPiLargeT (appE (liftT (lit 1) kP zero) (bvarE zero)) (appE (liftT (lit 1) rP zero) (bvarE zero))
        (appE (liftT (lit 2) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))
        (appE (liftT (lit 2) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) m zero =ₒ
      rzPiLargeT (appE kP m) (appE rP m)
        (appE (liftT (lit 1) kP zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) m zero)))
        (appE (liftT (lit 1) rP zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) m zero)))) := by
    orw_ [instT_rzPiLargeT, S0_1,
      instT_appE, instT_appE, instT_appE, instT_appE, instT_appE, instT_appE,
      instT_liftT_self hkP hm Obj.zeroTy, instT_liftT_self hrP hm Obj.zeroTy,
      instT_bvarE_eq hm Obj.zeroTy, liftT_zero_n hm Obj.zeroTy,
      instT_liftT_succ_at 1 hkP hm, instT_liftT_succ_at 1 hrP hm,
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hm (litTy 1) (zero_le (litTy 1)),
      instT_bvarE_eq hm (litTy 1)]
  orw_ [hinst_rz] at h1; exact h1

/-- Eliminate `EvT (appE (rzSuccTy0T kP rP) hs) chs` at `(m, cm, hEv_m)` and `(y, cy, hEv_y)`. -/
theorem BInhabT_Ev_rzSuccTy0T_elim2 {Γ : List VExpr} {Δ v kP rP hs chs m cm y cy : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP)
    (hhs : Tm envM Γ hs) (hchs : Tm envM Γ chs) (hm : Tm envM Γ m) (hcm : Tm envM Γ cm) (hy : Tm envM Γ y) (hcy : Tm envM Γ cy)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode))))
    (hdhs : Thm envM Γ (BDeriv natT Δ hs hs (krSuccTy0T kP)))
    (hdchs : Thm envM Γ (BDeriv natT Δ chs chs natCode))
    (hdm : Thm envM Γ (BDeriv natT Δ m m natCode))
    (hdcm : Thm envM Γ (BDeriv natT Δ cm cm natCode))
    (hdy : Thm envM Γ (BDeriv natT Δ y y (appE kP m)))
    (hdcy : Thm envM Γ (BDeriv natT Δ cy cy natCode))
    (hStep : Thm envM Γ (BInhabT Δ (EvT (appE (rzSuccTy0T kP rP) hs) chs)))
    (hEvm : Thm envM Γ (BInhabT Δ (EvT (appE rzNatCode m) cm)))
    (hEvy : Thm envM Γ (BInhabT Δ (EvT (appE (appE rP m) y) cy))) :
    Thm envM Γ (BInhabT Δ (EvT (appE (appE rP (appE (numT (encExpr Incomplete.succ)) m)) (appE (appE hs m) y)) (appTT (appTT chs cm) cy))) := by
  have h1 := BInhabT_Ev_rzSuccTy0T_elim1 hΔ hv hkP hrP hhs hchs hm hcm hle1 hdkP hdrP hdhs hdchs hdm hdcm hStep hEvm
  -- Now eliminate the inner `rzPiLargeT` at `(y, cy, hEvy)`!
  have hPm0 := BDeriv_motive_app hΔ hkP hkP hm hm hv hdkP hdm
  have hdr_a0 : Thm envM Γ (BDeriv natT Δ (appE rP m) (appE rP m) (piE (appE kP m) predTyCode)) :=
    bcongr_ty (by
        orw_ [instT_piE, S0_1, instT_appE,
          instT_liftT_self hkP hm Obj.zeroTy, instT_bvarE_eq hm Obj.zeroTy, liftT_zero_n hm Obj.zeroTy, instT_predTyCode hm (litTy 1)])
      (bapp hdrP hdm)
  let Δy := S (pair (appE kP m) Δ)
  have hΔy : Tm envM Γ Δy := by otype
  have hdkPy := BDeriv_motive_weak hΔ (appETy hkP hm) hkP hkP hv hdkP
  have hdmy := bcongr_ty lift1_natCode (bweak1_cons (appE kP m) hΔ (appETy hkP hm) hm hm natCodeTy hdm)
  have hsm_yT : Tm envM Γ (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) m zero)) := by otype
  have hPsm_y := BDeriv_motive_app hΔy (by otype : Tm envM Γ (liftT (lit 1) kP zero)) (by otype : Tm envM Γ (liftT (lit 1) kP zero)) hsm_yT hsm_yT hv hdkPy
    (BDeriv_succ_app hΔy (by otype : Tm envM Γ (liftT (lit 1) m zero)) hdmy)
  have hdrPy : Thm envM Γ (BDeriv natT Δy (liftT (lit 1) rP zero) (liftT (lit 1) rP zero)
      (piE natCode (piE (appE (liftT (lit 2) kP zero) (bvarE zero)) predTyCode))) := by
    have hw := bweak1_cons (appE kP m) hΔ (appETy hkP hm) hrP hrP (by otype) hdrP
    have hty : Thm envM Γ (liftT (lit 1) (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode)) zero =ₒ
        piE natCode (piE (appE (liftT (lit 2) kP zero) (bvarE zero)) predTyCode)) := by
      orw_ [liftT_piE, S0_1, liftT_natCode (litTy 1) Obj.zeroTy,
        liftT_piE, S1_2, liftT_appE,
        liftT_liftT_absorb (litTy 1) hkP (litTy 1) Obj.zeroTy (zero_le (litTy 1)) (le_refl (litTy 1)),
        liftT_bvarE_lt (litTy 1) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy), liftT_predTyCode (litTy 1) (litTy 2)]
      orw_ [add_lit 1 1]
    exact bcongr_ty hty hw
  have hdr_by : Thm envM Γ (BDeriv natT Δy (appE (liftT (lit 1) rP zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) m zero)))
      (appE (liftT (lit 1) rP zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) m zero)))
      (piE (appE (liftT (lit 1) kP zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) m zero))) predTyCode)) :=
    bcongr_ty (by
        orw_ [instT_piE, S0_1, instT_appE, instT_liftT_succ_zero 1,
          instT_bvarE_eq, liftT_zero_n, instT_predTyCode])
      (bapp hdrPy (BDeriv_succ_app hΔy (by otype : Tm envM Γ (liftT (lit 1) m zero)) hdmy))
  have hdhs_m : Thm envM Γ (BDeriv natT Δ (appE hs m) (appE hs m)
      (piE (appE kP m) (appE (liftT (lit 1) kP zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) m zero))))) := by
    have h := bapp hdhs hdm
    have hty : Thm envM Γ (instT (piE (appE (liftT (lit 1) kP zero) (bvarE zero))
          (appE (liftT (lit 2) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) m zero =ₒ
        piE (appE kP m) (appE (liftT (lit 1) kP zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) m zero)))) := by
      orw_ [instT_piE, S0_1, instT_appE, instT_liftT_self hkP hm Obj.zeroTy,
        instT_bvarE_eq hm Obj.zeroTy, liftT_zero_n hm Obj.zeroTy,
        instT_appE, instT_liftT_succ_at 1 hkP hm,
        instT_appE,
        instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hm (litTy 1) (zero_le (litTy 1)),
        instT_bvarE_eq hm (litTy 1)]
    exact bcongr_ty hty h
  have h2 := BInhabT_Ev_rzPiLargeT_elim hΔ (appETy hkP hm) (appETy hrP hm)
    (by otype : Tm envM Γ (appE (liftT (lit 1) kP zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) m zero))))
    (by otype : Tm envM Γ (appE (liftT (lit 1) rP zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) m zero))))
    hv hv (appETy hhs hm) (appTTTy hchs hcm) hy hcy
    hle1 hle1 hPm0 hdr_a0 hPsm_y hdr_by hdhs_m (BDeriv_appTT_defeq hΔ hchs hchs hcm hcm hdchs hdcm) hdy hdcy h1 hEvy
  have hinst_out : Thm envM Γ (instT (appE (liftT (lit 1) rP zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) m zero))) y zero =ₒ
      appE rP (appE (numT (encExpr Incomplete.succ)) m)) := by
    orw_ [instT_appE, instT_liftT_self hrP hy Obj.zeroTy, instT_appE,
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hy Obj.zeroTy (le_refl Obj.zeroTy),
      instT_liftT_self hm hy Obj.zeroTy]
  orw_ [hinst_out] at h2; exact h2

theorem instT_krSuccTyT_to_0 {Γ : List VExpr} {kP x : VExpr}
    (hkP : Tm envM Γ kP) (hx : Tm envM Γ x) :
    Thm envM Γ (instT (krSuccTyT kP) x zero =ₒ krSuccTy0T kP) := by
  unfold krSuccTyT krSuccTy0T
  orw_ [instT_piE, S0_1, instT_nat_c hx Obj.zeroTy,
    instT_piE, S1_2,
    instT_appE,
    instT_liftT_succ_at 1 hkP hx, instT_bvarE_lt Obj.zeroTy hx (litTy 1) (zero_lt_succ Obj.zeroTy),
    instT_appE, instT_liftT_succ_at 2 hkP hx,
    instT_appE,
    instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hx (litTy 2) (zero_le (litTy 2)),
    instT_bvarE_lt (litTy 1) hx (litTy 2) (lit_lt (by decide : 1 < 2))]

theorem liftT_krSuccTy0T_eq {Γ : List VExpr} {kP : VExpr} (hkP : Tm envM Γ kP) :
    Thm envM Γ (liftT (lit 1) (krSuccTy0T kP) zero =ₒ krSuccTy0T (liftT (lit 1) kP zero)) := by
  unfold krSuccTy0T
  orw_ [liftT_piE, S0_1, liftT_natCode (litTy 1) Obj.zeroTy,
    liftT_piE, S1_2,
    liftT_appE,
    liftT_liftT_absorb (litTy 1) hkP (litTy 1) Obj.zeroTy (zero_le (litTy 1)) (le_refl (litTy 1)),
    liftT_bvarE_lt (litTy 1) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy),
    liftT_appE,
    liftT_liftT_absorb (litTy 1) hkP (litTy 2) Obj.zeroTy (zero_le (litTy 2)) (le_refl (litTy 2)),
    liftT_appE,
    liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 1) (litTy 2) (zero_le (litTy 2)),
    liftT_bvarE_lt (litTy 1) (litTy 1) (litTy 2) (lit_lt (by decide : 1 < 2))]
  orw_ [add_lit 1 1, add_lit 1 2]
  orw_ [← lift2_eq_lift11 hkP, ← lift3_eq_lift21 hkP]

theorem instT_succTy_eq {Γ : List VExpr} {kP : VExpr} (hkP : Tm envM Γ kP) :
    Thm envM Γ (instT (numT (encExpr succTy)) kP (lit 1) =ₒ krSuccTyT kP) := by
  have heq : succTy = .forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))) := rfl
  rw [heq]; unfold krSuccTyT piE appE
  orw_ [numT_enc_forallE nat _, instT_forallE, S1_2,
    instT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) hkP (litTy 1) (zero_le (litTy 1)),
    numT_enc_forallE (.app (.bvar 2) (.bvar 0)) _, instT_forallE, S2_3,
    numT_enc_app (.bvar 2) (.bvar 0), instT_app,
    numT_bvar_eq 2, instT_bvarE_eq hkP (litTy 2),
    numT_bvar_eq 0, instT_bvarE_lt Obj.zeroTy hkP (litTy 2) (lit_lt (by decide : 0 < 2)),
    numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1)), instT_app,
    numT_bvar_eq 3, instT_bvarE_eq hkP (litTy 3),
    numT_enc_app Incomplete.succ (.bvar 1), instT_app,
    instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hkP (litTy 3) (zero_le (litTy 3)),
    numT_bvar_eq 1, instT_bvarE_lt (litTy 1) hkP (litTy 3) (lit_lt (by decide : 1 < 3))]

private theorem instT_iotaSuccTy_steps {Γ : List VExpr} {kP hz hs m : VExpr}
    (hkP : Tm envM Γ kP) (hhz : Tm envM Γ hz) (hhs : Tm envM Γ hs) (hm : Tm envM Γ m) :
    Thm envM Γ (instT (piE (krSuccTyT kP) (piE natCode (appE (liftT (lit 3) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) hz zero =ₒ
      piE (krSuccTy0T kP) (piE natCode (appE (liftT (lit 2) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) ∧
    Thm envM Γ (instT (piE natCode (appE (liftT (lit 2) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) hs zero =ₒ
      piE natCode (appE (liftT (lit 1) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) ∧
    Thm envM Γ (instT (appE (liftT (lit 1) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) m zero =ₒ
      appE kP (appE (numT (encExpr Incomplete.succ)) m)) := by
  refine ⟨?_, ?_, ?_⟩
  · orw_ [instT_piE, S0_1, instT_krSuccTyT_to_0 hkP hhz,
      instT_piE, S1_2, instT_natCode hhz (litTy 1),
      instT_appE, instT_liftT_succ_at 2 hkP hhz,
      instT_appE,
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hhz (litTy 2) (zero_le (litTy 2)),
      instT_bvarE_lt Obj.zeroTy hhz (litTy 2) (lit_lt (by decide : 0 < 2))]
  · orw_ [instT_piE, S0_1, instT_natCode hhs Obj.zeroTy,
      instT_appE, instT_liftT_succ_at 1 hkP hhs,
      instT_appE,
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hhs (litTy 1) (zero_le (litTy 1)),
      instT_bvarE_lt Obj.zeroTy hhs (litTy 1) (zero_lt_succ Obj.zeroTy)]
  · orw_ [instT_appE, instT_liftT_self hkP hm Obj.zeroTy,
      instT_appE,
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hm Obj.zeroTy (le_refl Obj.zeroTy),
      instT_bvarE_eq hm Obj.zeroTy, liftT_zero_n hm Obj.zeroTy]

private theorem instT_iotaSuccLhs_steps {Γ : List VExpr} {v kP hz hs m : VExpr}
    (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hhz : Tm envM Γ hz) (hhs : Tm envM Γ hs) (hm : Tm envM Γ m) :
    Thm envM Γ (instT (snd (div 7 (iotaSuccLhsT v))) kP zero =ₒ
      lamE (krZeroTyT kP) (lamE (krSuccTyT kP) (lamE natCode
        (appE (appE (appE (appE (recConstT v) (liftT (lit 3) kP zero)) (bvarE (lit 2))) (bvarE (lit 1))) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))) ∧
    Thm envM Γ (instT (lamE (krSuccTyT kP) (lamE natCode (appE (appE (appE (appE (recConstT v) (liftT (lit 3) kP zero)) (bvarE (lit 2))) (bvarE (lit 1))) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) hz zero =ₒ
      lamE (krSuccTy0T kP) (lamE natCode (appE (appE (appE (appE (recConstT v) (liftT (lit 2) kP zero)) (liftT (lit 2) hz zero)) (bvarE (lit 1))) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) ∧
    Thm envM Γ (instT (lamE natCode (appE (appE (appE (appE (recConstT v) (liftT (lit 2) kP zero)) (liftT (lit 2) hz zero)) (bvarE (lit 1))) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) hs zero =ₒ
      lamE natCode (appE (appE (appE (appE (recConstT v) (liftT (lit 1) kP zero)) (liftT (lit 1) hz zero)) (liftT (lit 1) hs zero)) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) ∧
    Thm envM Γ (instT (appE (appE (appE (appE (recConstT v) (liftT (lit 1) kP zero)) (liftT (lit 1) hz zero)) (liftT (lit 1) hs zero)) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) m zero =ₒ
      appE (appE (appE (appE (recConstT v) kP) hz) hs) (appE (numT (encExpr Incomplete.succ)) m)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold iotaSuccLhsT krZeroTyT zeroTy; unfold lamE appE
    orw_ [snd_div7_tag4, instT_lam, S0_1,
      numT_enc_app (.bvar 0) Incomplete.zero, instT_app,
      numT_bvar_eq 0, instT_bvarE_eq hkP Obj.zeroTy, liftT_zero_n hkP Obj.zeroTy,
      instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) hkP Obj.zeroTy (le_refl Obj.zeroTy),
      instT_lam, S1_2, instT_succTy_eq hkP,
      instT_lam, S2_3, instT_nat_c hkP (litTy 2),
      instT_app, instT_app, instT_app, instT_app,
      instT_recConstT hv hkP (litTy 3),
      numT_bvar_eq 3, instT_bvarE_eq hkP (litTy 3),
      numT_bvar_eq 2, instT_bvarE_lt (litTy 2) hkP (litTy 3) (lit_lt (by decide : 2 < 3)),
      numT_bvar_eq 1, instT_bvarE_lt (litTy 1) hkP (litTy 3) (lit_lt (by decide : 1 < 3)),
      numT_enc_app Incomplete.succ (.bvar 0), instT_app,
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hkP (litTy 3) (zero_le (litTy 3)),
      numT_bvar_eq 0, instT_bvarE_lt Obj.zeroTy hkP (litTy 3) (lit_lt (by decide : 0 < 3))]
  · unfold lamE appE; orw_ [instT_lam, S0_1, instT_krSuccTyT_to_0 hkP hhz,
      instT_lam, S1_2, instT_natCode hhz (litTy 1),
      instT_app, instT_app, instT_app, instT_app,
      instT_recConstT hv hhz (litTy 2), instT_liftT_succ_at 2 hkP hhz, instT_bvarE_eq hhz (litTy 2),
      instT_bvarE_lt (litTy 1) hhz (litTy 2) (lit_lt (by decide : 1 < 2)),
      instT_app,
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hhz (litTy 2) (zero_le (litTy 2)),
      instT_bvarE_lt Obj.zeroTy hhz (litTy 2) (lit_lt (by decide : 0 < 2))]
  · unfold lamE appE; orw_ [instT_lam, S0_1, instT_natCode hhs Obj.zeroTy,
      instT_app, instT_app, instT_app, instT_app,
      instT_recConstT hv hhs (litTy 1), instT_liftT_succ_at 1 hkP hhs, instT_liftT_succ_at 1 hhz hhs,
      instT_bvarE_eq hhs (litTy 1), instT_app,
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hhs (litTy 1) (zero_le (litTy 1)),
      instT_bvarE_lt Obj.zeroTy hhs (litTy 1) (zero_lt_succ Obj.zeroTy)]
  · orw_ [instT_appE, instT_appE, instT_appE, instT_appE,
      instT_recConstT hv hm Obj.zeroTy, instT_liftT_self hkP hm Obj.zeroTy, instT_liftT_self hhz hm Obj.zeroTy,
      instT_liftT_self hhs hm Obj.zeroTy, instT_appE,
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hm Obj.zeroTy (le_refl Obj.zeroTy),
      instT_bvarE_eq hm Obj.zeroTy, liftT_zero_n hm Obj.zeroTy]

/-- 4-argument β-reduction of `iotaSuccLhsT v` applied to `(kP, hz, hs, m)`. -/
theorem BDeriv_iotaSuccLhs_app4_beta {Γ : List VExpr} {Δ v kP hz hs m : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hhz : Tm envM Γ hz) (hhs : Tm envM Γ hs) (hm : Tm envM Γ m)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdhz : Thm envM Γ (BDeriv natT Δ hz hz (krZeroTyT kP)))
    (hdhs : Thm envM Γ (BDeriv natT Δ hs hs (krSuccTy0T kP)))
    (hdm : Thm envM Γ (BDeriv natT Δ m m natCode)) :
    Thm envM Γ (BDeriv natT Δ
      (appE (appE (appE (appE (iotaSuccLhsT v) kP) hz) hs) m)
      (appE (appE (appE (appE (recConstT v) kP) hz) hs) (appE (numT (encExpr Incomplete.succ)) m))
      (appE kP (appE (numT (encExpr Incomplete.succ)) m))) := by
  have hty1 := instT_iotaSuccTy_body hv hkP
  have ⟨hty2, hty3, hty4⟩ := instT_iotaSuccTy_steps hkP hhz hhs hm
  have ⟨hlam_eq, hinst1, hinst2, hinst3⟩ := instT_iotaSuccLhs_steps hv hkP hhz hhs hm
  have hb1 := bcongr_ty hty1 (BDeriv_iotaSuccLhs_beta hΔ hv hkP hle1 hdkP)
  let Δz := S (pair (krZeroTyT kP) Δ)
  let Δs := S (pair (krSuccTyT kP) Δz)
  let Δn := S (pair natCode Δs)
  have hksT : Tm envM Γ (krSuccTyT kP) := krSuccTyTTy hkP
  have hks0T : Tm envM Γ (krSuccTy0T kP) := by otype
  have hΔz : Tm envM Γ Δz := STy (pairTy (krZeroTyTTy hkP) hΔ)
  have hΔs : Tm envM Γ Δs := STy (pairTy hksT hΔz)
  have hΔn : Tm envM Γ Δn := STy (pairTy natCodeTy hΔs)
  have hkP1T : Tm envM Γ (liftT (lit 1) kP zero) := liftTTy (litTy 1) hkP Obj.zeroTy
  have hkP2T : Tm envM Γ (liftT (lit 2) kP zero) := liftTTy (litTy 2) hkP Obj.zeroTy
  have hkP3T : Tm envM Γ (liftT (lit 3) kP zero) := liftTTy (litTy 3) hkP Obj.zeroTy
  have hhz1T : Tm envM Γ (liftT (lit 1) hz zero) := liftTTy (litTy 1) hhz Obj.zeroTy
  have hhz2T : Tm envM Γ (liftT (lit 2) hz zero) := liftTTy (litTy 2) hhz Obj.zeroTy
  have hhs1T : Tm envM Γ (liftT (lit 1) hs zero) := liftTTy (litTy 1) hhs Obj.zeroTy
  have hsb0T : Tm envM Γ (appE (numT (encExpr Incomplete.succ)) (bvarE zero)) := by otype
  have hdkPz := BDeriv_motive_weak hΔ (krZeroTyTTy hkP) hkP hkP hv hdkP
  have hdkPs := BDeriv_motive_weak hΔz hksT hkP1T hkP1T hv hdkPz
  orw_ [lift2_eq_lift11 hkP] at hdkPs
  have hdkPn := BDeriv_motive_weak hΔs natCodeTy hkP2T hkP2T hv hdkPs
  orw_ [lift3_eq_lift12 hkP] at hdkPn
  have hbz_n : Thm envM Γ (BDeriv natT Δn (bvarE (lit 2)) (bvarE (lit 2)) (krZeroTyT (liftT (lit 3) kP zero))) := by
    have h0 := bbvar (T := natT) (lookT_cons_zero (krZeroTyTTy hkP) hΔ)
    have h1 := bweak1_cons (krSuccTyT kP) hΔz hksT (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) (liftTTy (litTy 1) (krZeroTyTTy hkP) Obj.zeroTy) h0
    have h2 := bweak1_cons natCode hΔs natCodeTy (liftTTy (litTy 1) (bvarETy Obj.zeroTy) Obj.zeroTy) (liftTTy (litTy 1) (bvarETy Obj.zeroTy) Obj.zeroTy) (liftTTy (litTy 1) (liftTTy (litTy 1) (krZeroTyTTy hkP) Obj.zeroTy) Obj.zeroTy) h1
    have hb2 : Thm envM Γ (liftT (lit 1) (liftT (lit 1) (bvarE zero) zero) zero =ₒ bvarE (lit 2)) := by
      orw_ [lift2_eq_lift11 (bvarETy Obj.zeroTy), liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
    have hty : Thm envM Γ (liftT (lit 1) (liftT (lit 1) (liftT (lit 1) (krZeroTyT kP) zero) zero) zero =ₒ krZeroTyT (liftT (lit 3) kP zero)) := by
      unfold krZeroTyT; orw_ [lift2_eq_lift11, lift3_eq_lift21, liftT_appE,
        liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 3) Obj.zeroTy (le_refl Obj.zeroTy)]
    exact bcongr_ty hty (bcongr_lr hb2 hb2 h2)
  have hbs_n : Thm envM Γ (BDeriv natT Δn (bvarE (lit 1)) (bvarE (lit 1)) (krSuccTy0T (liftT (lit 3) kP zero))) := by
    have h0 := bbvar (T := natT) (lookT_cons_zero hksT hΔz)
    have h1 := bweak1_cons natCode hΔs natCodeTy (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) (liftTTy (litTy 1) hksT Obj.zeroTy) h0
    have hb1 : Thm envM Γ (liftT (lit 1) (bvarE zero) zero =ₒ bvarE (lit 1)) := by
      orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
    have hty : Thm envM Γ (liftT (lit 1) (liftT (lit 1) (krSuccTyT kP) zero) zero =ₒ krSuccTy0T (liftT (lit 3) kP zero)) := by
      orw_ [lift2_eq_lift11 hksT]; unfold krSuccTyT krSuccTy0T
      orw_ [liftT_piE, S0_1, liftT_nat_c (litTy 2) Obj.zeroTy,
        liftT_piE, S1_2,
        liftT_appE,
        liftT_liftT_absorb (litTy 2) hkP (litTy 2) Obj.zeroTy (zero_le (litTy 1)) (lit_le (by decide : 1 ≤ 2)),
        liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy),
        liftT_appE,
        liftT_liftT_absorb (litTy 2) hkP (litTy 3) Obj.zeroTy (zero_le (litTy 2)) (lit_le (by decide : 2 ≤ 3)),
        liftT_appE,
        liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 2) (litTy 2) (zero_le (litTy 2)),
        liftT_bvarE_lt (litTy 2) (litTy 1) (litTy 2) (lit_lt (by decide : 1 < 2))]
      orw_ [add_lit 2 2, add_lit 2 3]
      orw_ [← lift4_eq_lift13 hkP, ← lift5_eq_lift23 hkP]
    exact bcongr_ty hty (bcongr_lr hb1 hb1 h1)
  have hrec_n := BDeriv_rec_apply4 hΔn hv hkP3T (bvarETy (litTy 2)) (bvarETy (litTy 1)) hsb0T
    hle1 hdkPn hbz_n hbs_n (BDeriv_succ_app hΔn (bvarETy Obj.zeroTy) (bvar_nat0 Δs hΔs))
  have hlam_n := blam (BDeriv_natCode_ty hΔs) hrec_n
  have hlam_s := blam (BDeriv_krSuccTyT_defeq hΔ (krZeroTyTTy hkP) hkP hkP hv hle1 hdkP) hlam_n
  have ha2 := btrans
    (bcongr_ty hty2 (bapp (bcongr_r hlam_eq hb1) hdhz))
    (bcongr_ty hty2 (bbeta hlam_s hdhz))
  let Δs' := S (pair (krSuccTy0T kP) Δ)
  let Δn' := S (pair natCode Δs')
  have hΔs' : Tm envM Γ Δs' := STy (pairTy hks0T hΔ)
  have hΔn' : Tm envM Γ Δn' := STy (pairTy natCodeTy hΔs')
  have hdkPn' : Thm envM Γ (BDeriv natT Δn' (liftT (lit 2) kP zero) (liftT (lit 2) kP zero) (motiveTyT v)) := by
    have h1 := BDeriv_motive_weak hΔ hks0T hkP hkP hv hdkP
    have h2 := BDeriv_motive_weak hΔs' natCodeTy hkP1T hkP1T hv h1
    orw_ [lift2_eq_lift11 hkP] at h2; exact h2
  have hdhz_n' : Thm envM Γ (BDeriv natT Δn' (liftT (lit 2) hz zero) (liftT (lit 2) hz zero) (krZeroTyT (liftT (lit 2) kP zero))) := by
    have h1 := bweak1_cons (krSuccTy0T kP) hΔ hks0T hhz hhz (krZeroTyTTy hkP) hdhz
    have h2 := bweak1_cons natCode hΔs' natCodeTy hhz1T hhz1T (liftTTy (litTy 1) (krZeroTyTTy hkP) Obj.zeroTy) h1
    have hty : Thm envM Γ (liftT (lit 1) (liftT (lit 1) (krZeroTyT kP) zero) zero =ₒ krZeroTyT (liftT (lit 2) kP zero)) := by
      unfold krZeroTyT; orw_ [lift2_eq_lift11, liftT_appE,
        liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 2) Obj.zeroTy (le_refl Obj.zeroTy)]
    exact bcongr_ty hty (bcongr_lr (lift2_eq_lift11 hhz) (lift2_eq_lift11 hhz) h2)
  have hbs_n' : Thm envM Γ (BDeriv natT Δn' (bvarE (lit 1)) (bvarE (lit 1)) (krSuccTy0T (liftT (lit 2) kP zero))) := by
    have h0 := bcongr_ty (liftT_krSuccTy0T_eq hkP) (bbvar (T := natT) (lookT_cons_zero hks0T hΔ))
    have h1 := bweak1_cons natCode hΔs' natCodeTy (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) (by otype : Tm envM Γ (krSuccTy0T (liftT (lit 1) kP zero))) h0
    have hb1' : Thm envM Γ (liftT (lit 1) (bvarE zero) zero =ₒ bvarE (lit 1)) := by
      orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
    have hty : Thm envM Γ (liftT (lit 1) (krSuccTy0T (liftT (lit 1) kP zero)) zero =ₒ krSuccTy0T (liftT (lit 2) kP zero)) := by
      orw_ [liftT_krSuccTy0T_eq, lift2_eq_lift11 hkP]
    exact bcongr_ty hty (bcongr_lr hb1' hb1' h1)
  have hrec_n' := BDeriv_rec_apply4 hΔn' hv hkP2T hhz2T (bvarETy (litTy 1)) hsb0T
    hle1 hdkPn' hdhz_n' hbs_n' (BDeriv_succ_app hΔn' (bvarETy Obj.zeroTy) (bvar_nat0 Δs' hΔs'))
  have hlam_n' := blam (BDeriv_natCode_ty hΔs') hrec_n'
  have ha3 := btrans
    (bcongr_ty hty3 (bapp (bcongr_r hinst1 ha2) hdhs))
    (bcongr_ty hty3 (bbeta hlam_n' hdhs))
  let Δm' := S (pair natCode Δ)
  have hΔm' : Tm envM Γ Δm' := STy (pairTy natCodeTy hΔ)
  have hdkPm' := BDeriv_motive_weak hΔ natCodeTy hkP hkP hv hdkP
  have hdhz_m' : Thm envM Γ (BDeriv natT Δm' (liftT (lit 1) hz zero) (liftT (lit 1) hz zero) (krZeroTyT (liftT (lit 1) kP zero))) :=
    bcongr_ty (by unfold krZeroTyT; orw_ [liftT_appE,
      liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)])
      (bweak1_cons natCode hΔ natCodeTy hhz hhz (krZeroTyTTy hkP) hdhz)
  have hdhs_m' : Thm envM Γ (BDeriv natT Δm' (liftT (lit 1) hs zero) (liftT (lit 1) hs zero) (krSuccTy0T (liftT (lit 1) kP zero))) :=
    bcongr_ty (liftT_krSuccTy0T_eq hkP) (bweak1_cons natCode hΔ natCodeTy hhs hhs hks0T hdhs)
  have hrec_m' := BDeriv_rec_apply4 hΔm' hv hkP1T hhz1T hhs1T hsb0T
    hle1 hdkPm' hdhz_m' hdhs_m' (BDeriv_succ_app hΔm' (bvarETy Obj.zeroTy) (bvar_nat0 Δ hΔ))
  have ha4 := btrans
    (bcongr_ty hty4 (bapp (bcongr_r hinst2 ha3) hdm))
    (bcongr_ty hty4 (bbeta hrec_m' hdm))
  exact bcongr_r hinst3 ha4

private theorem BDeriv_iotaSucc_rhs_body {Γ : List VExpr} {Δ' v kP' hz' hs' n' : VExpr}
    (hΔ' : Tm envM Γ Δ') (hv : Tm envM Γ v) (hkP' : Tm envM Γ kP') (hhz' : Tm envM Γ hz') (hhs' : Tm envM Γ hs') (hn' : Tm envM Γ n')
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (dk : Thm envM Γ (BDeriv natT Δ' kP' kP' (motiveTyT v)))
    (dz : Thm envM Γ (BDeriv natT Δ' hz' hz' (krZeroTyT kP')))
    (ds : Thm envM Γ (BDeriv natT Δ' hs' hs' (krSuccTy0T kP')))
    (dn : Thm envM Γ (BDeriv natT Δ' n' n' natCode)) :
    Thm envM Γ (BDeriv natT Δ' (appE (appE hs' n') (appE (appE (appE (appE (recConstT v) kP') hz') hs') n'))
      (appE (appE hs' n') (appE (appE (appE (appE (recConstT v) kP') hz') hs') n'))
      (appE kP' (appE (numT (encExpr Incomplete.succ)) n'))) := by
  have hrec := BDeriv_rec_apply4 hΔ' hv hkP' hhz' hhs' hn' hle1 dk dz ds dn
  have hs1 := bapp ds dn
  have hs1_ty : Thm envM Γ (instT (piE (appE (liftT (lit 1) kP' zero) (bvarE zero))
        (appE (liftT (lit 2) kP' zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) n' zero =ₒ
      piE (appE kP' n') (appE (liftT (lit 1) kP' zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) n' zero)))) := by
    orw_ [instT_piE, S0_1,
      instT_appE, instT_liftT_self hkP' hn' Obj.zeroTy,
      instT_bvarE_eq hn' Obj.zeroTy, liftT_zero_n hn' Obj.zeroTy,
      instT_appE, instT_liftT_succ_at 1 hkP' hn',
      instT_appE,
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hn' (litTy 1) (zero_le (litTy 1)),
      instT_bvarE_eq hn' (litTy 1)]
  have hs2 := bapp (bcongr_ty hs1_ty hs1) hrec
  have hs2_ty : Thm envM Γ (instT (appE (liftT (lit 1) kP' zero) (appE (numT (encExpr Incomplete.succ)) (liftT (lit 1) n' zero)))
        (appE (appE (appE (appE (recConstT v) kP') hz') hs') n') zero =ₒ
      appE kP' (appE (numT (encExpr Incomplete.succ)) n')) := by
    orw_ [instT_appE, instT_liftT_self, instT_appE,
      instT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (by otype : Tm envM Γ (appE (appE (appE (appE (recConstT v) kP') hz') hs') n')) Obj.zeroTy (le_refl Obj.zeroTy),
      instT_liftT_self]
  exact bcongr_ty hs2_ty hs2

private theorem instT_iotaSuccRhs_steps {Γ : List VExpr} {v kP hz hs m : VExpr}
    (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hhz : Tm envM Γ hz) (hhs : Tm envM Γ hs) (hm : Tm envM Γ m) :
    Thm envM Γ (instT (snd (div 7 (iotaSuccRhsT v))) kP zero =ₒ
      lamE (krZeroTyT kP) (lamE (krSuccTyT kP) (lamE natCode
        (appE (appE (bvarE (lit 1)) (bvarE zero)) (appE (appE (appE (appE (recConstT v) (liftT (lit 3) kP zero)) (bvarE (lit 2))) (bvarE (lit 1))) (bvarE zero)))))) ∧
    Thm envM Γ (instT (lamE (krSuccTyT kP) (lamE natCode
        (appE (appE (bvarE (lit 1)) (bvarE zero)) (appE (appE (appE (appE (recConstT v) (liftT (lit 3) kP zero)) (bvarE (lit 2))) (bvarE (lit 1))) (bvarE zero))))) hz zero =ₒ
      lamE (krSuccTy0T kP) (lamE natCode
        (appE (appE (bvarE (lit 1)) (bvarE zero)) (appE (appE (appE (appE (recConstT v) (liftT (lit 2) kP zero)) (liftT (lit 2) hz zero)) (bvarE (lit 1))) (bvarE zero))))) ∧
    Thm envM Γ (instT (lamE natCode
        (appE (appE (bvarE (lit 1)) (bvarE zero)) (appE (appE (appE (appE (recConstT v) (liftT (lit 2) kP zero)) (liftT (lit 2) hz zero)) (bvarE (lit 1))) (bvarE zero)))) hs zero =ₒ
      lamE natCode
        (appE (appE (liftT (lit 1) hs zero) (bvarE zero)) (appE (appE (appE (appE (recConstT v) (liftT (lit 1) kP zero)) (liftT (lit 1) hz zero)) (liftT (lit 1) hs zero)) (bvarE zero)))) ∧
    Thm envM Γ (instT (appE (appE (liftT (lit 1) hs zero) (bvarE zero))
        (appE (appE (appE (appE (recConstT v) (liftT (lit 1) kP zero)) (liftT (lit 1) hz zero)) (liftT (lit 1) hs zero)) (bvarE zero))) m zero =ₒ
      appE (appE hs m) (appE (appE (appE (appE (recConstT v) kP) hz) hs) m)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold iotaSuccRhsT krZeroTyT zeroTy; unfold lamE appE
    orw_ [snd_div7_tag4, instT_lam, S0_1,
      numT_enc_app (.bvar 0) Incomplete.zero, instT_app,
      numT_bvar_eq 0, instT_bvarE_eq hkP Obj.zeroTy, liftT_zero_n hkP Obj.zeroTy,
      instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) hkP Obj.zeroTy (le_refl Obj.zeroTy),
      instT_lam, S1_2, instT_succTy_eq hkP,
      instT_lam, S2_3, instT_nat_c hkP (litTy 2),
      instT_app,
      numT_enc_app (.bvar 1) (.bvar 0), instT_app, instT_app, instT_app, instT_app, instT_app,
      instT_recConstT hv hkP (litTy 3),
      numT_bvar_eq 3, instT_bvarE_eq hkP (litTy 3),
      numT_bvar_eq 2, instT_bvarE_lt (litTy 2) hkP (litTy 3) (lit_lt (by decide : 2 < 3)),
      numT_bvar_eq 1, instT_bvarE_lt (litTy 1) hkP (litTy 3) (lit_lt (by decide : 1 < 3)),
      numT_bvar_eq 0, instT_bvarE_lt Obj.zeroTy hkP (litTy 3) (lit_lt (by decide : 0 < 3))]
  · unfold lamE appE; orw_ [instT_lam, S0_1, instT_krSuccTyT_to_0 hkP hhz,
      instT_lam, S1_2, instT_natCode hhz (litTy 1),
      instT_app, instT_app, instT_app, instT_app, instT_app, instT_app,
      instT_recConstT hv hhz (litTy 2), instT_liftT_succ_at 2 hkP hhz, instT_bvarE_eq hhz (litTy 2),
      instT_bvarE_lt (litTy 1) hhz (litTy 2) (lit_lt (by decide : 1 < 2)),
      instT_bvarE_lt Obj.zeroTy hhz (litTy 2) (lit_lt (by decide : 0 < 2))]
  · unfold lamE appE; orw_ [instT_lam, S0_1, instT_natCode hhs Obj.zeroTy,
      instT_app, instT_app, instT_app, instT_app, instT_app, instT_app,
      instT_recConstT hv hhs (litTy 1), instT_liftT_succ_at 1 hkP hhs, instT_liftT_succ_at 1 hhz hhs,
      instT_bvarE_eq hhs (litTy 1), instT_bvarE_lt Obj.zeroTy hhs (litTy 1) (zero_lt_succ Obj.zeroTy)]
  · orw_ [instT_appE, instT_appE, instT_appE, instT_appE, instT_appE, instT_appE,
      instT_recConstT hv hm Obj.zeroTy, instT_liftT_self hkP hm Obj.zeroTy, instT_liftT_self hhz hm Obj.zeroTy,
      instT_liftT_self hhs hm Obj.zeroTy, instT_bvarE_eq hm Obj.zeroTy, liftT_zero_n hm Obj.zeroTy]

/-- 4-argument β-reduction of `iotaSuccRhsT v` applied to `(kP, hz, hs, m)`. -/
theorem BDeriv_iotaSuccRhs_app4_beta {Γ : List VExpr} {Δ v kP hz hs m : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hhz : Tm envM Γ hz) (hhs : Tm envM Γ hs) (hm : Tm envM Γ m)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdhz : Thm envM Γ (BDeriv natT Δ hz hz (krZeroTyT kP)))
    (hdhs : Thm envM Γ (BDeriv natT Δ hs hs (krSuccTy0T kP)))
    (hdm : Thm envM Γ (BDeriv natT Δ m m natCode)) :
    Thm envM Γ (BDeriv natT Δ
      (appE (appE (appE (appE (iotaSuccRhsT v) kP) hz) hs) m)
      (appE (appE hs m) (appE (appE (appE (appE (recConstT v) kP) hz) hs) m))
      (appE kP (appE (numT (encExpr Incomplete.succ)) m))) := by
  have hty1 := instT_iotaSuccTy_body hv hkP
  have ⟨hty2, hty3, hty4⟩ := instT_iotaSuccTy_steps hkP hhz hhs hm
  have ⟨hlam_eq, hinst1, hinst2, hinst3⟩ := instT_iotaSuccRhs_steps hv hkP hhz hhs hm
  have hb1 := bcongr_ty hty1 (BDeriv_iotaSuccRhs_beta hΔ hv hkP hle1 hdkP)
  let Δz := S (pair (krZeroTyT kP) Δ)
  let Δs := S (pair (krSuccTyT kP) Δz)
  let Δn := S (pair natCode Δs)
  have hksT : Tm envM Γ (krSuccTyT kP) := krSuccTyTTy hkP
  have hks0T : Tm envM Γ (krSuccTy0T kP) := by otype
  have hΔz : Tm envM Γ Δz := STy (pairTy (krZeroTyTTy hkP) hΔ)
  have hΔs : Tm envM Γ Δs := STy (pairTy hksT hΔz)
  have hΔn : Tm envM Γ Δn := STy (pairTy natCodeTy hΔs)
  have hkP1T : Tm envM Γ (liftT (lit 1) kP zero) := liftTTy (litTy 1) hkP Obj.zeroTy
  have hkP2T : Tm envM Γ (liftT (lit 2) kP zero) := liftTTy (litTy 2) hkP Obj.zeroTy
  have hkP3T : Tm envM Γ (liftT (lit 3) kP zero) := liftTTy (litTy 3) hkP Obj.zeroTy
  have hhz1T : Tm envM Γ (liftT (lit 1) hz zero) := liftTTy (litTy 1) hhz Obj.zeroTy
  have hhz2T : Tm envM Γ (liftT (lit 2) hz zero) := liftTTy (litTy 2) hhz Obj.zeroTy
  have hhs1T : Tm envM Γ (liftT (lit 1) hs zero) := liftTTy (litTy 1) hhs Obj.zeroTy
  have hdkPz := BDeriv_motive_weak hΔ (krZeroTyTTy hkP) hkP hkP hv hdkP
  have hdkPs := BDeriv_motive_weak hΔz hksT hkP1T hkP1T hv hdkPz
  orw_ [lift2_eq_lift11 hkP] at hdkPs
  have hdkPn := BDeriv_motive_weak hΔs natCodeTy hkP2T hkP2T hv hdkPs
  orw_ [lift3_eq_lift12 hkP] at hdkPn
  have hbz_n : Thm envM Γ (BDeriv natT Δn (bvarE (lit 2)) (bvarE (lit 2)) (krZeroTyT (liftT (lit 3) kP zero))) := by
    have h0 := bbvar (T := natT) (lookT_cons_zero (krZeroTyTTy hkP) hΔ)
    have h1 := bweak1_cons (krSuccTyT kP) hΔz hksT (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) (liftTTy (litTy 1) (krZeroTyTTy hkP) Obj.zeroTy) h0
    have h2 := bweak1_cons natCode hΔs natCodeTy (liftTTy (litTy 1) (bvarETy Obj.zeroTy) Obj.zeroTy) (liftTTy (litTy 1) (bvarETy Obj.zeroTy) Obj.zeroTy) (liftTTy (litTy 1) (liftTTy (litTy 1) (krZeroTyTTy hkP) Obj.zeroTy) Obj.zeroTy) h1
    have hb2 : Thm envM Γ (liftT (lit 1) (liftT (lit 1) (bvarE zero) zero) zero =ₒ bvarE (lit 2)) := by
      orw_ [lift2_eq_lift11 (bvarETy Obj.zeroTy), liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
    have hty : Thm envM Γ (liftT (lit 1) (liftT (lit 1) (liftT (lit 1) (krZeroTyT kP) zero) zero) zero =ₒ krZeroTyT (liftT (lit 3) kP zero)) := by
      unfold krZeroTyT; orw_ [lift2_eq_lift11, lift3_eq_lift21, liftT_appE,
        liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 3) Obj.zeroTy (le_refl Obj.zeroTy)]
    exact bcongr_ty hty (bcongr_lr hb2 hb2 h2)
  have hbs_n : Thm envM Γ (BDeriv natT Δn (bvarE (lit 1)) (bvarE (lit 1)) (krSuccTy0T (liftT (lit 3) kP zero))) := by
    have h0 := bbvar (T := natT) (lookT_cons_zero hksT hΔz)
    have h1 := bweak1_cons natCode hΔs natCodeTy (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) (liftTTy (litTy 1) hksT Obj.zeroTy) h0
    have hb1' : Thm envM Γ (liftT (lit 1) (bvarE zero) zero =ₒ bvarE (lit 1)) := by
      orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
    have hty : Thm envM Γ (liftT (lit 1) (liftT (lit 1) (krSuccTyT kP) zero) zero =ₒ krSuccTy0T (liftT (lit 3) kP zero)) := by
      orw_ [lift2_eq_lift11 hksT]; unfold krSuccTyT krSuccTy0T
      orw_ [liftT_piE, S0_1, liftT_nat_c (litTy 2) Obj.zeroTy,
        liftT_piE, S1_2,
        liftT_appE,
        liftT_liftT_absorb (litTy 2) hkP (litTy 2) Obj.zeroTy (zero_le (litTy 1)) (lit_le (by decide : 1 ≤ 2)),
        liftT_bvarE_lt (litTy 2) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy),
        liftT_appE,
        liftT_liftT_absorb (litTy 2) hkP (litTy 3) Obj.zeroTy (zero_le (litTy 2)) (lit_le (by decide : 2 ≤ 3)),
        liftT_appE,
        liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 2) (litTy 2) (zero_le (litTy 2)),
        liftT_bvarE_lt (litTy 2) (litTy 1) (litTy 2) (lit_lt (by decide : 1 < 2))]
      orw_ [add_lit 2 2, add_lit 2 3]
      orw_ [← lift4_eq_lift13 hkP, ← lift5_eq_lift23 hkP]
    exact bcongr_ty hty (bcongr_lr hb1' hb1' h1)
  have hbody_n := BDeriv_iotaSucc_rhs_body hΔn hv hkP3T (bvarETy (litTy 2)) (bvarETy (litTy 1)) (bvarETy Obj.zeroTy)
    hle1 hdkPn hbz_n hbs_n (bvar_nat0 Δs hΔs)
  have hlam_n := blam (BDeriv_natCode_ty hΔs) hbody_n
  have hlam_s := blam (BDeriv_krSuccTyT_defeq hΔ (krZeroTyTTy hkP) hkP hkP hv hle1 hdkP) hlam_n
  have ha2 := btrans
    (bcongr_ty hty2 (bapp (bcongr_r hlam_eq hb1) hdhz))
    (bcongr_ty hty2 (bbeta hlam_s hdhz))
  let Δs' := S (pair (krSuccTy0T kP) Δ)
  let Δn' := S (pair natCode Δs')
  have hΔs' : Tm envM Γ Δs' := STy (pairTy hks0T hΔ)
  have hΔn' : Tm envM Γ Δn' := STy (pairTy natCodeTy hΔs')
  have hdkPn' : Thm envM Γ (BDeriv natT Δn' (liftT (lit 2) kP zero) (liftT (lit 2) kP zero) (motiveTyT v)) := by
    have h1 := BDeriv_motive_weak hΔ hks0T hkP hkP hv hdkP
    have h2 := BDeriv_motive_weak hΔs' natCodeTy hkP1T hkP1T hv h1
    orw_ [lift2_eq_lift11 hkP] at h2; exact h2
  have hdhz_n' : Thm envM Γ (BDeriv natT Δn' (liftT (lit 2) hz zero) (liftT (lit 2) hz zero) (krZeroTyT (liftT (lit 2) kP zero))) := by
    have h1 := bweak1_cons (krSuccTy0T kP) hΔ hks0T hhz hhz (krZeroTyTTy hkP) hdhz
    have h2 := bweak1_cons natCode hΔs' natCodeTy hhz1T hhz1T (liftTTy (litTy 1) (krZeroTyTTy hkP) Obj.zeroTy) h1
    have hty : Thm envM Γ (liftT (lit 1) (liftT (lit 1) (krZeroTyT kP) zero) zero =ₒ krZeroTyT (liftT (lit 2) kP zero)) := by
      unfold krZeroTyT; orw_ [lift2_eq_lift11, liftT_appE,
        liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 2) Obj.zeroTy (le_refl Obj.zeroTy)]
    exact bcongr_ty hty (bcongr_lr (lift2_eq_lift11 hhz) (lift2_eq_lift11 hhz) h2)
  have hbs_n' : Thm envM Γ (BDeriv natT Δn' (bvarE (lit 1)) (bvarE (lit 1)) (krSuccTy0T (liftT (lit 2) kP zero))) := by
    have h0 := bcongr_ty (liftT_krSuccTy0T_eq hkP) (bbvar (T := natT) (lookT_cons_zero hks0T hΔ))
    have h1 := bweak1_cons natCode hΔs' natCodeTy (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) (by otype : Tm envM Γ (krSuccTy0T (liftT (lit 1) kP zero))) h0
    have hb1' : Thm envM Γ (liftT (lit 1) (bvarE zero) zero =ₒ bvarE (lit 1)) := by
      orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
    have hty : Thm envM Γ (liftT (lit 1) (krSuccTy0T (liftT (lit 1) kP zero)) zero =ₒ krSuccTy0T (liftT (lit 2) kP zero)) := by
      orw_ [liftT_krSuccTy0T_eq, lift2_eq_lift11 hkP]
    exact bcongr_ty hty (bcongr_lr hb1' hb1' h1)
  have hbody_n' := BDeriv_iotaSucc_rhs_body hΔn' hv hkP2T hhz2T (bvarETy (litTy 1)) (bvarETy Obj.zeroTy)
    hle1 hdkPn' hdhz_n' hbs_n' (bvar_nat0 Δs' hΔs')
  have hlam_n' := blam (BDeriv_natCode_ty hΔs') hbody_n'
  have ha3 := btrans
    (bcongr_ty hty3 (bapp (bcongr_r hinst1 ha2) hdhs))
    (bcongr_ty hty3 (bbeta hlam_n' hdhs))
  let Δm' := S (pair natCode Δ)
  have hΔm' : Tm envM Γ Δm' := STy (pairTy natCodeTy hΔ)
  have hdkPm' := BDeriv_motive_weak hΔ natCodeTy hkP hkP hv hdkP
  have hdhz_m' : Thm envM Γ (BDeriv natT Δm' (liftT (lit 1) hz zero) (liftT (lit 1) hz zero) (krZeroTyT (liftT (lit 1) kP zero))) :=
    bcongr_ty (by unfold krZeroTyT; orw_ [liftT_appE,
      liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)])
      (bweak1_cons natCode hΔ natCodeTy hhz hhz (krZeroTyTTy hkP) hdhz)
  have hdhs_m' : Thm envM Γ (BDeriv natT Δm' (liftT (lit 1) hs zero) (liftT (lit 1) hs zero) (krSuccTy0T (liftT (lit 1) kP zero))) :=
    bcongr_ty (liftT_krSuccTy0T_eq hkP) (bweak1_cons natCode hΔ natCodeTy hhs hhs hks0T hdhs)
  have hbody_m' := BDeriv_iotaSucc_rhs_body hΔm' hv hkP1T hhz1T hhs1T (bvarETy Obj.zeroTy)
    hle1 hdkPm' hdhz_m' hdhs_m' (bvar_nat0 Δ hΔ)
  have ha4 := btrans
    (bcongr_ty hty4 (bapp (bcongr_r hinst2 ha3) hdm))
    (bcongr_ty hty4 (bbeta hbody_m' hdm))
  exact bcongr_r hinst3 ha4

private theorem instT_iotaZeroTy_steps {Γ : List VExpr} {kP hz hs : VExpr}
    (hkP : Tm envM Γ kP) (hhz : Tm envM Γ hz) (hhs : Tm envM Γ hs) :
    Thm envM Γ (instT (piE (krSuccTyT kP) (appE (liftT (lit 2) kP zero) (numT (encExpr Incomplete.zero)))) hz zero =ₒ
      piE (krSuccTy0T kP) (appE (liftT (lit 1) kP zero) (numT (encExpr Incomplete.zero)))) ∧
    Thm envM Γ (instT (appE (liftT (lit 1) kP zero) (numT (encExpr Incomplete.zero))) hs zero =ₒ krZeroTyT kP) := by
  refine ⟨?_, ?_⟩
  · orw_ [instT_piE, S0_1, instT_krSuccTyT_to_0 hkP hhz,
      instT_appE, instT_liftT_succ_at 1 hkP hhz,
      instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) hhz (litTy 1) (zero_le (litTy 1))]
  · unfold krZeroTyT; orw_ [instT_appE, instT_liftT_self hkP hhs Obj.zeroTy,
      instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) hhs Obj.zeroTy (le_refl Obj.zeroTy)]

private theorem BDeriv_iotaZeroLhs_app3_beta {Γ : List VExpr} {Δ v kP hz hs : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hhz : Tm envM Γ hz) (hhs : Tm envM Γ hs)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdhz : Thm envM Γ (BDeriv natT Δ hz hz (krZeroTyT kP)))
    (hdhs : Thm envM Γ (BDeriv natT Δ hs hs (krSuccTy0T kP))) :
    Thm envM Γ (BDeriv natT Δ (appE (appE (appE (iotaZeroLhsT v) kP) hz) hs)
      (appE (appE (appE (appE (recConstT v) kP) hz) hs) (numT (encExpr Incomplete.zero))) (krZeroTyT kP)) := by
  have hty1 := instT_iotaZeroTy_body hv hkP
  have ⟨hty2, hty3⟩ := instT_iotaZeroTy_steps hkP hhz hhs
  have hl1 := bcongr_ty hty1 (BDeriv_iotaZeroLhs_beta hΔ hv hkP hle1 hdkP)
  let Δz := S (pair (krZeroTyT kP) Δ)
  let Δs := S (pair (krSuccTyT kP) Δz)
  have hksT : Tm envM Γ (krSuccTyT kP) := krSuccTyTTy hkP
  have hks0T : Tm envM Γ (krSuccTy0T kP) := by otype
  have hΔz : Tm envM Γ Δz := STy (pairTy (krZeroTyTTy hkP) hΔ)
  have hΔs : Tm envM Γ Δs := STy (pairTy hksT hΔz)
  have hkP1T : Tm envM Γ (liftT (lit 1) kP zero) := liftTTy (litTy 1) hkP Obj.zeroTy
  have hkP2T : Tm envM Γ (liftT (lit 2) kP zero) := liftTTy (litTy 2) hkP Obj.zeroTy
  have hhz1T : Tm envM Γ (liftT (lit 1) hz zero) := liftTTy (litTy 1) hhz Obj.zeroTy
  have hdkPz := BDeriv_motive_weak hΔ (krZeroTyTTy hkP) hkP hkP hv hdkP
  have hdkPs := BDeriv_motive_weak hΔz hksT hkP1T hkP1T hv hdkPz
  orw_ [lift2_eq_lift11 hkP] at hdkPs
  have hbz_s : Thm envM Γ (BDeriv natT Δs (bvarE (lit 1)) (bvarE (lit 1)) (krZeroTyT (liftT (lit 2) kP zero))) := by
    have h0 := bbvar (T := natT) (lookT_cons_zero (krZeroTyTTy hkP) hΔ)
    have hw := bweak1_cons (krSuccTyT kP) hΔz hksT (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) (liftTTy (litTy 1) (krZeroTyTTy hkP) Obj.zeroTy) h0
    have hb1 : Thm envM Γ (liftT (lit 1) (bvarE zero) zero =ₒ bvarE (lit 1)) := by
      orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
    have hty : Thm envM Γ (liftT (lit 1) (liftT (lit 1) (krZeroTyT kP) zero) zero =ₒ krZeroTyT (liftT (lit 2) kP zero)) := by
      unfold krZeroTyT; orw_ [lift2_eq_lift11, liftT_appE,
        liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 2) Obj.zeroTy (le_refl Obj.zeroTy)]
    exact bcongr_ty hty (bcongr_lr hb1 hb1 hw)
  have hbs_s : Thm envM Γ (BDeriv natT Δs (bvarE zero) (bvarE zero) (krSuccTy0T (liftT (lit 2) kP zero))) := by
    have h0 := bbvar (T := natT) (lookT_cons_zero hksT hΔz)
    have hty : Thm envM Γ (liftT (lit 1) (krSuccTyT kP) zero =ₒ krSuccTy0T (liftT (lit 2) kP zero)) := by
      unfold krSuccTyT krSuccTy0T
      orw_ [liftT_piE, S0_1, liftT_nat_c (litTy 1) Obj.zeroTy,
        liftT_piE, S1_2,
        liftT_appE,
        liftT_liftT_absorb (litTy 1) hkP (litTy 2) Obj.zeroTy (zero_le (litTy 1)) (lit_le (by decide : 1 ≤ 2)),
        liftT_bvarE_lt (litTy 1) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy),
        liftT_appE,
        liftT_liftT_absorb (litTy 1) hkP (litTy 3) Obj.zeroTy (zero_le (litTy 2)) (lit_le (by decide : 2 ≤ 3)),
        liftT_appE,
        liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 1) (litTy 2) (zero_le (litTy 2)),
        liftT_bvarE_lt (litTy 1) (litTy 1) (litTy 2) (lit_lt (by decide : 1 < 2))]
      orw_ [add_lit 1 2, add_lit 1 3]
      orw_ [← lift3_eq_lift12 hkP, ← lift_add_lit 2 2 hkP]
    exact bcongr_ty hty h0
  have hrec_s := BDeriv_rec_apply4 hΔs hv hkP2T (bvarETy (litTy 1)) (bvarETy Obj.zeroTy) (numTTy (encExpr Incomplete.zero))
    hle1 hdkPs hbz_s hbs_s (BDeriv_zero_ty hΔs)
  have hlam_s := blam (BDeriv_krSuccTyT_defeq hΔ (krZeroTyTTy hkP) hkP hkP hv hle1 hdkP) hrec_s
  have hlam_eq : Thm envM Γ (instT (snd (div 7 (iotaZeroLhsT v))) kP zero =ₒ
      lamE (krZeroTyT kP) (lamE (krSuccTyT kP) (appE (appE (appE (appE (recConstT v) (liftT (lit 2) kP zero)) (bvarE (lit 1))) (bvarE zero)) (numT (encExpr Incomplete.zero))))) := by
    unfold iotaZeroLhsT krZeroTyT zeroTy; unfold lamE appE
    orw_ [snd_div7_tag4, instT_lam, S0_1,
      numT_enc_app (.bvar 0) Incomplete.zero, instT_app,
      numT_bvar_eq 0, instT_bvarE_eq hkP Obj.zeroTy, liftT_zero_n hkP Obj.zeroTy,
      instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) hkP Obj.zeroTy (le_refl Obj.zeroTy),
      instT_lam, S1_2,
      instT_succTy_eq hkP,
      instT_app, instT_app, instT_app, instT_app,
      instT_recConstT hv hkP (litTy 2),
      numT_bvar_eq 2, instT_bvarE_eq hkP (litTy 2),
      numT_bvar_eq 1, instT_bvarE_lt (litTy 1) hkP (litTy 2) (lit_lt (by decide : 1 < 2)),
      instT_bvarE_lt Obj.zeroTy hkP (litTy 2) (lit_lt (by decide : 0 < 2)),
      instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) hkP (litTy 2) (zero_le (litTy 2))]
  have hl2 := bcongr_ty hty2 (bapp (bcongr_r hlam_eq hl1) hdhz)
  have hbeta1 := bcongr_ty hty2 (bbeta hlam_s hdhz)
  have hl2' := btrans hl2 hbeta1
  have hbody_z : Thm envM Γ (BDeriv natT (S (pair (krSuccTy0T kP) Δ))
      (appE (appE (appE (appE (recConstT v) (liftT (lit 1) kP zero)) (liftT (lit 1) hz zero)) (bvarE zero)) (numT (encExpr Incomplete.zero)))
      (appE (appE (appE (appE (recConstT v) (liftT (lit 1) kP zero)) (liftT (lit 1) hz zero)) (bvarE zero)) (numT (encExpr Incomplete.zero)))
      (appE (liftT (lit 1) kP zero) (numT (encExpr Incomplete.zero)))) := by
    have hΔs' : Tm envM Γ (S (pair (krSuccTy0T kP) Δ)) := STy (pairTy hks0T hΔ)
    have hdkP1 := BDeriv_motive_weak hΔ hks0T hkP hkP hv hdkP
    have hdhz1 : Thm envM Γ (BDeriv natT (S (pair (krSuccTy0T kP) Δ)) (liftT (lit 1) hz zero) (liftT (lit 1) hz zero) (krZeroTyT (liftT (lit 1) kP zero))) :=
      bcongr_ty (by unfold krZeroTyT; orw_ [liftT_appE,
        liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)])
        (bweak1_cons (krSuccTy0T kP) hΔ hks0T hhz hhz (krZeroTyTTy hkP) hdhz)
    have hbs1 : Thm envM Γ (BDeriv natT (S (pair (krSuccTy0T kP) Δ)) (bvarE zero) (bvarE zero) (krSuccTy0T (liftT (lit 1) kP zero))) :=
      bcongr_ty (liftT_krSuccTy0T_eq hkP) (bbvar (lookT_cons_zero hks0T hΔ))
    exact BDeriv_rec_apply4 hΔs' hv hkP1T hhz1T (bvarETy Obj.zeroTy) (numTTy (encExpr Incomplete.zero)) hle1 hdkP1 hdhz1 hbs1 (BDeriv_zero_ty hΔs')
  have hinst_lam1 : Thm envM Γ (instT (lamE (krSuccTyT kP) (appE (appE (appE (appE (recConstT v) (liftT (lit 2) kP zero)) (bvarE (lit 1))) (bvarE zero)) (numT (encExpr Incomplete.zero)))) hz zero =ₒ
      lamE (krSuccTy0T kP) (appE (appE (appE (appE (recConstT v) (liftT (lit 1) kP zero)) (liftT (lit 1) hz zero)) (bvarE zero)) (numT (encExpr Incomplete.zero)))) := by
    unfold lamE appE; orw_ [instT_lam, S0_1, instT_krSuccTyT_to_0 hkP hhz,
      instT_app, instT_app, instT_app, instT_app,
      instT_recConstT hv hhz (litTy 1), instT_liftT_succ_at 1 hkP hhz,
      instT_bvarE_eq hhz (litTy 1), instT_bvarE_lt Obj.zeroTy hhz (litTy 1) (zero_lt_succ Obj.zeroTy),
      instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) hhz (litTy 1) (zero_le (litTy 1))]
  have hl3 := bcongr_ty hty3 (bapp (bcongr_r hinst_lam1 hl2') hdhs)
  have hbeta2 := bcongr_ty hty3 (bbeta hbody_z hdhs)
  have hinst_res : Thm envM Γ (instT (appE (appE (appE (appE (recConstT v) (liftT (lit 1) kP zero)) (liftT (lit 1) hz zero)) (bvarE zero)) (numT (encExpr Incomplete.zero))) hs zero =ₒ
      appE (appE (appE (appE (recConstT v) kP) hz) hs) (numT (encExpr Incomplete.zero))) := by
    orw_ [instT_appE, instT_appE, instT_appE, instT_appE,
      instT_recConstT hv hhs Obj.zeroTy, instT_liftT_self hkP hhs Obj.zeroTy, instT_liftT_self hhz hhs Obj.zeroTy,
      instT_bvarE_eq hhs Obj.zeroTy, liftT_zero_n hhs Obj.zeroTy,
      instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) hhs Obj.zeroTy (le_refl Obj.zeroTy)]
  exact btrans hl3 (bcongr_r hinst_res hbeta2)

theorem BDeriv_iotaZeroRhs_app3_beta {Γ : List VExpr} {Δ v kP hz hs : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hhz : Tm envM Γ hz) (hhs : Tm envM Γ hs)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdhz : Thm envM Γ (BDeriv natT Δ hz hz (krZeroTyT kP)))
    (hdhs : Thm envM Γ (BDeriv natT Δ hs hs (krSuccTy0T kP))) :
    Thm envM Γ (BDeriv natT Δ (appE (appE (appE (iotaZeroRhsT v) kP) hz) hs) hz (krZeroTyT kP)) := by
  have hty1 := instT_iotaZeroTy_body hv hkP
  have ⟨hty2, hty3⟩ := instT_iotaZeroTy_steps hkP hhz hhs
  have hr1 := bcongr_ty hty1 (BDeriv_iotaZeroRhs_beta hΔ hv hkP hle1 hdkP)
  let Δz := S (pair (krZeroTyT kP) Δ)
  let Δs := S (pair (krSuccTyT kP) Δz)
  have hbz_s : Thm envM Γ (BDeriv natT Δs (bvarE (lit 1)) (bvarE (lit 1)) (krZeroTyT (liftT (lit 2) kP zero))) := by
    have h0 := bbvar (T := natT) (lookT_cons_zero (krZeroTyTTy hkP) hΔ)
    have hw := bweak1 (krSuccTyT kP) h0
    have hb1 : Thm envM Γ (liftT (lit 1) (bvarE zero) zero =ₒ bvarE (lit 1)) := by
      orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
    have hty : Thm envM Γ (liftT (lit 1) (liftT (lit 1) (krZeroTyT kP) zero) zero =ₒ krZeroTyT (liftT (lit 2) kP zero)) := by
      unfold krZeroTyT; orw_ [lift2_eq_lift11, liftT_appE,
        liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 2) Obj.zeroTy (le_refl Obj.zeroTy)]
    exact bcongr_ty hty (bcongr_lr hb1 hb1 hw)
  have hlam_s := blam (BDeriv_krSuccTyT_defeq hΔ (krZeroTyTTy hkP) hkP hkP hv hle1 hdkP) hbz_s
  have hlam_eq : Thm envM Γ (instT (snd (div 7 (iotaZeroRhsT v))) kP zero =ₒ lamE (krZeroTyT kP) (lamE (krSuccTyT kP) (bvarE (lit 1)))) := by
    unfold iotaZeroRhsT krZeroTyT zeroTy; unfold lamE appE
    orw_ [snd_div7_tag4, instT_lam, S0_1,
      numT_enc_app (.bvar 0) Incomplete.zero, instT_app,
      numT_bvar_eq 0, instT_bvarE_eq hkP Obj.zeroTy, liftT_zero_n hkP Obj.zeroTy,
      instT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) hkP Obj.zeroTy (le_refl Obj.zeroTy),
      instT_lam, S1_2, instT_succTy_eq hkP,
      numT_bvar_eq 1, instT_bvarE_lt (litTy 1) hkP (litTy 2) (lit_lt (by decide : 1 < 2))]
  have hr2 := bcongr_ty hty2 (bapp (bcongr_r hlam_eq hr1) hdhz)
  have hbeta1 := bcongr_ty hty2 (bbeta hlam_s hdhz)
  have hr2' := btrans hr2 hbeta1
  have hinst_lam1 : Thm envM Γ (instT (lamE (krSuccTyT kP) (bvarE (lit 1))) hz zero =ₒ lamE (krSuccTy0T kP) (liftT (lit 1) hz zero)) := by
    unfold lamE; orw_ [instT_lam (krSuccTyTTy hkP) (bvarETy (litTy 1)) hhz Obj.zeroTy, S0_1, instT_krSuccTyT_to_0 hkP hhz, instT_bvarE_eq hhz (litTy 1)]
  have hdhz1 : Thm envM Γ (BDeriv natT (S (pair (krSuccTy0T kP) Δ)) (liftT (lit 1) hz zero) (liftT (lit 1) hz zero) (appE (liftT (lit 1) kP zero) (numT (encExpr Incomplete.zero)))) :=
    bcongr_ty (by unfold krZeroTyT; orw_ [liftT_appE,
      liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)])
      (bweak1 (krSuccTy0T kP) hdhz)
  have hr3 := bcongr_ty hty3 (bapp (bcongr_r hinst_lam1 hr2') hdhs)
  have hbeta2 := bcongr_ty hty3 (bbeta hdhz1 hdhs)
  exact btrans hr3 (bcongr_r (instT_liftT_self hhz hhs Obj.zeroTy) hbeta2)

/-- Applied `iotaZero` definitional equality in `BDeriv natT Δ`: `rec.{v} kP hz hs 0 ≡ hz : kP 0`. -/
private theorem BDeriv_iotaZero_apply3 {Γ : List VExpr} {Δ v kP hz hs : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hhz : Tm envM Γ hz) (hhs : Tm envM Γ hs)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdhz : Thm envM Γ (BDeriv natT Δ hz hz (krZeroTyT kP)))
    (hdhs : Thm envM Γ (BDeriv natT Δ hs hs (krSuccTy0T kP))) :
    Thm envM Γ (BDeriv natT Δ
      (appE (appE (appE (appE (recConstT v) kP) hz) hs) (numT (encExpr Incomplete.zero))) hz (krZeroTyT kP)) := by
  have hi := BDeriv_iotaZero_extra hΔ hv hle1
  have ha1' := bcongr_ty (instT_iotaZeroTy_body' hkP) (bapp hi hdkP)
  have ⟨hty2, hty3⟩ := instT_iotaZeroTy_steps hkP hhz hhs
  have ha2 := bapp ha1' hdhz
  have ha3' := bcongr_ty hty3 (bapp (bcongr_ty hty2 ha2) hdhs)
  have hl_red := BDeriv_iotaZeroLhs_app3_beta hΔ hv hkP hhz hhs hle1 hdkP hdhz hdhs
  have hr_red := BDeriv_iotaZeroRhs_app3_beta hΔ hv hkP hhz hhs hle1 hdkP hdhz hdhs
  exact btrans (bsymm hl_red) (btrans ha3' hr_red)

/-- Applied `iotaSucc` definitional equality in `BDeriv natT Δ`: `rec.{v} kP hz hs (S m) ≡ hs m (rec.{v} kP hz hs m) : kP (S m)`. -/
theorem BDeriv_iotaSucc_apply4 {Γ : List VExpr} {Δ v kP hz hs m : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hhz : Tm envM Γ hz) (hhs : Tm envM Γ hs) (hm : Tm envM Γ m)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdhz : Thm envM Γ (BDeriv natT Δ hz hz (krZeroTyT kP)))
    (hdhs : Thm envM Γ (BDeriv natT Δ hs hs (krSuccTy0T kP)))
    (hdm : Thm envM Γ (BDeriv natT Δ m m natCode)) :
    Thm envM Γ (BDeriv natT Δ
      (appE (appE (appE (appE (recConstT v) kP) hz) hs) (appE (numT (encExpr Incomplete.succ)) m))
      (appE (appE hs m) (appE (appE (appE (appE (recConstT v) kP) hz) hs) m))
      (appE kP (appE (numT (encExpr Incomplete.succ)) m))) := by
  have hi := BDeriv_iotaSucc_extra hΔ hv hle1
  have ⟨hty2, hty3, hty4⟩ := instT_iotaSuccTy_steps hkP hhz hhs hm
  have ha1 := bcongr_ty (instT_iotaSuccTy_body' hkP) (bapp hi hdkP)
  have ha2 := bcongr_ty hty2 (bapp ha1 hdhz)
  have ha3 := bcongr_ty hty3 (bapp ha2 hdhs)
  have ha4 := bcongr_ty hty4 (bapp ha3 hdm)
  have hl_red := BDeriv_iotaSuccLhs_app4_beta hΔ hv hkP hhz hhs hm hle1 hdkP hdhz hdhs hdm
  have hr_red := BDeriv_iotaSuccRhs_app4_beta hΔ hv hkP hhz hhs hm hle1 hdkP hdhz hdhs hdm
  exact btrans (bsymm hl_red) (btrans ha4 hr_red)

private theorem BDeriv_rec_u2_Prel_ty {Γ : List VExpr} {Δ v kP rP hz hs : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP) (hhz : Tm envM Γ hz) (hhs : Tm envM Γ hs)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode))))
    (hdhz : Thm envM Γ (BDeriv natT Δ hz hz (krZeroTyT kP)))
    (hdhs : Thm envM Γ (BDeriv natT Δ hs hs (krSuccTy0T kP))) :
    let rec4_b0 := appE (appE (appE (appE (recConstT v) (liftT (lit 1) kP zero)) (liftT (lit 1) hz zero)) (liftT (lit 1) hs zero)) (bvarE zero)
    let P_rel := lamE natCode (appE (appE (liftT (lit 1) rP zero) (bvarE zero)) rec4_b0)
    Thm envM Γ (BDeriv natT Δ P_rel P_rel relTyCode) := by
  intro rec4_b0 P_rel
  let Δ1 := S (pair natCode Δ)
  have hΔ1 : Tm envM Γ Δ1 := STy (pairTy natCodeTy hΔ)
  have hdkP1 := BDeriv_motive_weak hΔ natCodeTy hkP hkP hv hdkP
  have hdrP1 : Thm envM Γ (BDeriv natT Δ1 (liftT (lit 1) rP zero) (liftT (lit 1) rP zero)
      (piE natCode (piE (appE (liftT (lit 2) kP zero) (bvarE zero)) predTyCode))) := by
    have hw := bweak1 natCode hdrP
    have hty : Thm envM Γ (liftT (lit 1) (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode)) zero =ₒ
        piE natCode (piE (appE (liftT (lit 2) kP zero) (bvarE zero)) predTyCode)) := by
      orw_ [liftT_piE, S0_1, liftT_natCode (litTy 1) Obj.zeroTy,
        liftT_piE, S1_2, liftT_appE,
        liftT_liftT_absorb (litTy 1) hkP (litTy 1) Obj.zeroTy (zero_le (litTy 1)) (le_refl (litTy 1)),
        liftT_bvarE_lt (litTy 1) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy), liftT_predTyCode (litTy 1) (litTy 2)]
      orw_ [add_lit 1 1]
    exact bcongr_ty hty hw
  have hdhz1 : Thm envM Γ (BDeriv natT Δ1 (liftT (lit 1) hz zero) (liftT (lit 1) hz zero) (krZeroTyT (liftT (lit 1) kP zero))) := by
    have hw := bweak1 natCode hdhz
    have hty : Thm envM Γ (liftT (lit 1) (krZeroTyT kP) zero =ₒ krZeroTyT (liftT (lit 1) kP zero)) := by
      unfold krZeroTyT; orw_ [liftT_appE,
        liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)]
    exact bcongr_ty hty hw
  have hdhs1 : Thm envM Γ (BDeriv natT Δ1 (liftT (lit 1) hs zero) (liftT (lit 1) hs zero) (krSuccTy0T (liftT (lit 1) kP zero))) :=
    bcongr_ty (liftT_krSuccTy0T_eq hkP) (bweak1 natCode hdhs)
  have hb0 := bvar_nat0 Δ hΔ
  have hr4 := BDeriv_rec_apply4 hΔ1 hv (liftTTy (litTy 1) hkP Obj.zeroTy) (liftTTy (litTy 1) hhz Obj.zeroTy) (liftTTy (litTy 1) hhs Obj.zeroTy) (bvarETy Obj.zeroTy) hle1 hdkP1 hdhz1 hdhs1 hb0
  have hrp_b0 := bapp hdrP1 hb0
  have hty_b0 : Thm envM Γ (instT (piE (appE (liftT (lit 2) kP zero) (bvarE zero)) predTyCode) (bvarE zero) zero =ₒ
      piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode) := by
    orw_ [instT_piE, S0_1,
      instT_appE,
      instT_liftT_succ_zero 1 hkP (bvarETy Obj.zeroTy),
      instT_bvarE_eq (bvarETy Obj.zeroTy) Obj.zeroTy, liftT_zero_n (bvarETy Obj.zeroTy) Obj.zeroTy,
      instT_predTyCode (bvarETy Obj.zeroTy) (litTy 1)]
  have hbody := bcongr_inst_predTy (bapp (bcongr_ty hty_b0 hrp_b0) hr4)
  have hlam := blam (BDeriv_natCode_ty hΔ) hbody
  exact bcongr_ty (osymmM relTyCode_eq_pi) hlam

private theorem BDeriv_rec_u2_Prel_beta {Γ : List VExpr} {Δ Δ' m' a' v kP rP hz hs : VExpr}
    (hΔ : Tm envM Γ Δ) (hΔ' : Tm envM Γ Δ') (hm' : Tm envM Γ m') (ha' : Tm envM Γ a')
    (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP) (hhz : Tm envM Γ hz) (hhs : Tm envM Γ hs)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hctx : Thm envM Γ (CtxExtRel m' Δ Δ'))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode))))
    (hdhz : Thm envM Γ (BDeriv natT Δ hz hz (krZeroTyT kP)))
    (hdhs : Thm envM Γ (BDeriv natT Δ hs hs (krSuccTy0T kP)))
    (hda' : Thm envM Γ (BDeriv natT Δ' a' a' natCode)) :
    let rec4_b0 := appE (appE (appE (appE (recConstT v) (liftT (lit 1) kP zero)) (liftT (lit 1) hz zero)) (liftT (lit 1) hs zero)) (bvarE zero)
    let P_rel := lamE natCode (appE (appE (liftT (lit 1) rP zero) (bvarE zero)) rec4_b0)
    Thm envM Γ (BDeriv natT Δ' (appE (liftT m' P_rel zero) a')
      (appE (appE (liftT m' rP zero) a')
        (appE (appE (appE (appE (recConstT v) (liftT m' kP zero)) (liftT m' hz zero)) (liftT m' hs zero)) a')) predTyCode) := by
  intro rec4_b0 P_rel
  let kP' := liftT m' kP zero
  let rP' := liftT m' rP zero
  let hz' := liftT m' hz zero
  let hs' := liftT m' hs zero
  have hkP' : Tm envM Γ kP' := liftTTy hm' hkP Obj.zeroTy
  have hrP' : Tm envM Γ rP' := liftTTy hm' hrP Obj.zeroTy
  have hhz' : Tm envM Γ hz' := liftTTy hm' hhz Obj.zeroTy
  have hhs' : Tm envM Γ hs' := liftTTy hm' hhs Obj.zeroTy
  have hlP : Thm envM Γ (liftT m' P_rel zero =ₒ lamE natCode (liftT m' (appE (appE (liftT (lit 1) rP zero) (bvarE zero)) rec4_b0) (lit 1))) := by
    dsimp only [P_rel]; unfold lamE; orw_ [liftT_lam, S0_1, liftT_natCode hm' Obj.zeroTy]
  have hdkP' := bcongr_ty (liftT_motiveTyT hm' hv Obj.zeroTy)
    (CtxExtRel_apply hm' hΔ hΔ' hkP hkP (by otype) hctx hdkP)
  have hdrP' : Thm envM Γ (BDeriv natT Δ' rP' rP'
      (piE natCode (piE (appE (liftT (lit 1) kP' zero) (bvarE zero)) predTyCode))) := by
    have hw := CtxExtRel_apply hm' hΔ hΔ' hrP hrP (by otype) hctx hdrP
    have hty : Thm envM Γ (liftT m' (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode)) zero =ₒ
        piE natCode (piE (appE (liftT (lit 1) kP' zero) (bvarE zero)) predTyCode)) := by
      dsimp only [kP']
      orw_ [liftT_piE, S0_1, liftT_natCode hm' Obj.zeroTy,
        liftT_piE, S1_2, liftT_appE,
        liftT_liftT_absorb hm' hkP (litTy 1) Obj.zeroTy (zero_le (litTy 1)) (le_refl (litTy 1)),
        liftT_bvarE_lt hm' Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy), liftT_predTyCode hm' (litTy 2),
        add_comm hm' (litTy 1), ← liftT_add_zero (litTy 1) hm' hkP]
    exact bcongr_ty hty hw
  have hdhz' : Thm envM Γ (BDeriv natT Δ' hz' hz' (krZeroTyT kP')) := by
    have hw := CtxExtRel_apply hm' hΔ hΔ' hhz hhz (krZeroTyTTy hkP) hctx hdhz
    have hty : Thm envM Γ (liftT m' (krZeroTyT kP) zero =ₒ krZeroTyT kP') := by
      dsimp only [kP']; unfold krZeroTyT; orw_ [liftT_appE,
        liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) hm' Obj.zeroTy (le_refl Obj.zeroTy)]
    exact bcongr_ty hty hw
  have hdhs' : Thm envM Γ (BDeriv natT Δ' hs' hs' (krSuccTy0T kP')) := by
    have hw := CtxExtRel_apply hm' hΔ hΔ' hhs hhs (by otype) hctx hdhs
    have hty : Thm envM Γ (liftT m' (krSuccTy0T kP) zero =ₒ krSuccTy0T kP') := by
      dsimp only [kP']; unfold krSuccTy0T; orw_ [liftT_piE, S0_1, liftT_natCode hm' Obj.zeroTy,
        liftT_piE, S1_2, liftT_appE,
        liftT_liftT_absorb hm' hkP (litTy 1) Obj.zeroTy (zero_le (litTy 1)) (le_refl (litTy 1)),
        liftT_bvarE_lt hm' Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy),
        liftT_appE,
        liftT_liftT_absorb hm' hkP (litTy 2) Obj.zeroTy (zero_le (litTy 2)) (le_refl (litTy 2)),
        liftT_appE,
        liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) hm' (litTy 2) (zero_le (litTy 2)),
        liftT_bvarE_lt hm' (litTy 1) (litTy 2) (lit_lt (by decide : 1 < 2)),
        add_comm hm' (litTy 1), ← liftT_add_zero (litTy 1) hm' hkP,
        add_comm hm' (litTy 2), ← liftT_add_zero (litTy 2) hm' hkP]
    exact bcongr_ty hty hw
  have heq_b : Thm envM Γ (liftT m' (appE (appE (liftT (lit 1) rP zero) (bvarE zero)) rec4_b0) (lit 1) =ₒ
      appE (appE (liftT (lit 1) rP' zero) (bvarE zero))
        (appE (appE (appE (appE (recConstT v) (liftT (lit 1) kP' zero)) (liftT (lit 1) hz' zero)) (liftT (lit 1) hs' zero)) (bvarE zero))) := by
    dsimp only [rec4_b0, kP', rP', hz', hs']
    orw_ [liftT_appE, liftT_appE, liftT_appE, liftT_appE, liftT_appE, liftT_appE,
      liftT_recConstT hm' hv (litTy 1),
      liftT_liftT_absorb hm' hrP (litTy 1) Obj.zeroTy (zero_le (litTy 1)) (le_refl (litTy 1)),
      liftT_liftT_absorb hm' hkP (litTy 1) Obj.zeroTy (zero_le (litTy 1)) (le_refl (litTy 1)),
      liftT_liftT_absorb hm' hhz (litTy 1) Obj.zeroTy (zero_le (litTy 1)) (le_refl (litTy 1)),
      liftT_liftT_absorb hm' hhs (litTy 1) Obj.zeroTy (zero_le (litTy 1)) (le_refl (litTy 1)),
      liftT_bvarE_lt hm' Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy),
      add_comm hm' (litTy 1), ← liftT_add_zero (litTy 1) hm' hrP,
      ← liftT_add_zero (litTy 1) hm' hkP,
      ← liftT_add_zero (litTy 1) hm' hhz,
      ← liftT_add_zero (litTy 1) hm' hhs]
  have hP'_eq : Thm envM Γ (liftT m' P_rel zero =ₒ
      lamE natCode (appE (appE (liftT (lit 1) rP' zero) (bvarE zero))
        (appE (appE (appE (appE (recConstT v) (liftT (lit 1) kP' zero)) (liftT (lit 1) hz' zero)) (liftT (lit 1) hs' zero)) (bvarE zero)))) := by
    orw_ [hlP, heq_b]
  have hbd_body : Thm envM Γ (BDeriv natT (S (pair natCode Δ'))
      (appE (appE (liftT (lit 1) rP' zero) (bvarE zero))
        (appE (appE (appE (appE (recConstT v) (liftT (lit 1) kP' zero)) (liftT (lit 1) hz' zero)) (liftT (lit 1) hs' zero)) (bvarE zero)))
      (appE (appE (liftT (lit 1) rP' zero) (bvarE zero))
        (appE (appE (appE (appE (recConstT v) (liftT (lit 1) kP' zero)) (liftT (lit 1) hz' zero)) (liftT (lit 1) hs' zero)) (bvarE zero))) predTyCode) := by
    let Δ1' := S (pair natCode Δ')
    have hΔ1' : Tm envM Γ Δ1' := STy (pairTy natCodeTy hΔ')
    have hdkP1 := BDeriv_motive_weak hΔ' natCodeTy hkP' hkP' hv hdkP'
    have hdrP1 : Thm envM Γ (BDeriv natT Δ1' (liftT (lit 1) rP' zero) (liftT (lit 1) rP' zero)
        (piE natCode (piE (appE (liftT (lit 2) kP' zero) (bvarE zero)) predTyCode))) := by
      have hw := bweak1_cons natCode hΔ' natCodeTy hrP' hrP' (by otype) hdrP'
      have hty : Thm envM Γ (liftT (lit 1) (piE natCode (piE (appE (liftT (lit 1) kP' zero) (bvarE zero)) predTyCode)) zero =ₒ
          piE natCode (piE (appE (liftT (lit 2) kP' zero) (bvarE zero)) predTyCode)) := by
        orw_ [liftT_piE, S0_1, liftT_natCode (litTy 1) Obj.zeroTy,
          liftT_piE, S1_2, liftT_appE,
          liftT_liftT_absorb (litTy 1) hkP' (litTy 1) Obj.zeroTy (zero_le (litTy 1)) (le_refl (litTy 1)),
          liftT_bvarE_lt (litTy 1) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy), liftT_predTyCode (litTy 1) (litTy 2), add_lit 1 1]
      exact bcongr_ty hty hw
    have hdhz1 : Thm envM Γ (BDeriv natT Δ1' (liftT (lit 1) hz' zero) (liftT (lit 1) hz' zero) (krZeroTyT (liftT (lit 1) kP' zero))) := by
      have hw := bweak1_cons natCode hΔ' natCodeTy hhz' hhz' (krZeroTyTTy hkP') hdhz'
      have hty : Thm envM Γ (liftT (lit 1) (krZeroTyT kP') zero =ₒ krZeroTyT (liftT (lit 1) kP' zero)) := by
        unfold krZeroTyT; orw_ [liftT_appE,
          liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)]
      exact bcongr_ty hty hw
    have hdhs1 : Thm envM Γ (BDeriv natT Δ1' (liftT (lit 1) hs' zero) (liftT (lit 1) hs' zero) (krSuccTy0T (liftT (lit 1) kP' zero))) :=
      bcongr_ty (liftT_krSuccTy0T_eq hkP') (bweak1_cons natCode hΔ' natCodeTy hhs' hhs' (by otype) hdhs')
    have hb0 := bvar_nat0 Δ' hΔ'
    have hr4 := BDeriv_rec_apply4 hΔ1' hv (liftTTy (litTy 1) hkP' Obj.zeroTy) (liftTTy (litTy 1) hhz' Obj.zeroTy) (liftTTy (litTy 1) hhs' Obj.zeroTy) (bvarETy Obj.zeroTy) hle1 hdkP1 hdhz1 hdhs1 hb0
    have hrp_b0 := bapp hdrP1 hb0
    have hty_b0 : Thm envM Γ (instT (piE (appE (liftT (lit 2) kP' zero) (bvarE zero)) predTyCode) (bvarE zero) zero =ₒ
        piE (appE (liftT (lit 1) kP' zero) (bvarE zero)) predTyCode) := by
      orw_ [instT_piE, S0_1, instT_appE,
        instT_liftT_succ_zero 1 hkP' (bvarETy Obj.zeroTy),
        instT_bvarE_eq (bvarETy Obj.zeroTy) Obj.zeroTy, liftT_zero_n (bvarETy Obj.zeroTy) Obj.zeroTy,
        instT_predTyCode (bvarETy Obj.zeroTy) (litTy 1)]
    exact bcongr_inst_predTy (bapp (bcongr_ty hty_b0 hrp_b0) hr4)
  have hbeta := bbeta hbd_body hda'
  have hinst_body : Thm envM Γ (instT (appE (appE (liftT (lit 1) rP' zero) (bvarE zero))
      (appE (appE (appE (appE (recConstT v) (liftT (lit 1) kP' zero)) (liftT (lit 1) hz' zero)) (liftT (lit 1) hs' zero)) (bvarE zero))) a' zero =ₒ
      appE (appE rP' a') (appE (appE (appE (appE (recConstT v) kP') hz') hs') a')) := by
    orw_ [instT_appE, instT_appE, instT_appE, instT_appE, instT_appE, instT_appE,
      instT_recConstT hv ha' Obj.zeroTy,
      instT_liftT_self hrP' ha' Obj.zeroTy,
      instT_liftT_self hkP' ha' Obj.zeroTy,
      instT_liftT_self hhz' ha' Obj.zeroTy,
      instT_liftT_self hhs' ha' Obj.zeroTy,
      instT_bvarE_eq ha' Obj.zeroTy, liftT_zero_n ha' Obj.zeroTy]
  exact bcongr_ty (instT_predTyCode ha' Obj.zeroTy) (bcongr_lr (by orw_ [hP'_eq]) hinst_body hbeta)

private theorem BInhabT_rec_u2_body_core {Γ : List VExpr} {Δ v kP rP hz hs n ls cP chz chs cn P_rel : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP)
    (hhz : Tm envM Γ hz) (hhs : Tm envM Γ hs) (hn : Tm envM Γ n)
    (hls : Tm envM Γ ls) (hcP : Tm envM Γ cP) (hchz : Tm envM Γ chz) (hchs : Tm envM Γ chs) (hcn : Tm envM Γ cn)
    (hPrelT : Tm envM Γ P_rel)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode))))
    (hdhz : Thm envM Γ (BDeriv natT Δ hz hz (krZeroTyT kP)))
    (hdhs : Thm envM Γ (BDeriv natT Δ hs hs (krSuccTy0T kP)))
    (hdn : Thm envM Γ (BDeriv natT Δ n n natCode))
    (hdls : Thm envM Γ (BDeriv natT Δ ls ls natCode)) (hdcP : Thm envM Γ (BDeriv natT Δ cP cP natCode))
    (hdchz : Thm envM Γ (BDeriv natT Δ chz chz natCode)) (hdchs : Thm envM Γ (BDeriv natT Δ chs chs natCode))
    (hdcn : Thm envM Γ (BDeriv natT Δ cn cn natCode))
    (hBase : Thm envM Γ (BInhabT Δ (EvT (appE (appE rP (numT (encExpr Incomplete.zero))) hz) chz)))
    (hStep : Thm envM Γ (BInhabT Δ (EvT (appE (rzSuccTy0T kP rP) hs) chs)))
    (hN : Thm envM Γ (BInhabT Δ (EvT (appE rzNatCode n) cn)))
    (hPrel_ty : Thm envM Γ (BDeriv natT Δ P_rel P_rel relTyCode))
    (hPrel_beta : ∀ {Δ' m' a' : VExpr}, Tm envM Γ Δ' → Tm envM Γ m' → Tm envM Γ a' →
      Thm envM Γ (CtxExtRel m' Δ Δ') →
      Thm envM Γ (BDeriv natT Δ' a' a' natCode) →
      Thm envM Γ (BDeriv natT Δ' (appE (liftT m' P_rel zero) a')
        (appE (appE (liftT m' rP zero) a')
          (appE (appE (appE (appE (recConstT v) (liftT m' kP zero)) (liftT m' hz zero)) (liftT m' hs zero)) a')) predTyCode)) :
    Thm envM Γ (BInhabT Δ (EvT (appE (appE rP n) (appE (appE (appE (appE (recConstT v) kP) hz) hs) n))
      (appTT (appTT (appTT (appTT (recCodeTT ls) cP) chz) chs) cn))) := by
  have hrec4_ty : ∀ {Δ' kP' hz' hs' m' : VExpr} (hΔ' : Tm envM Γ Δ') (hkP' : Tm envM Γ kP') (hhz' : Tm envM Γ hz') (hhs' : Tm envM Γ hs') (hm' : Tm envM Γ m'),
      Thm envM Γ (BDeriv natT Δ' kP' kP' (motiveTyT v)) →
      Thm envM Γ (BDeriv natT Δ' hz' hz' (krZeroTyT kP')) →
      Thm envM Γ (BDeriv natT Δ' hs' hs' (krSuccTy0T kP')) →
      Thm envM Γ (BDeriv natT Δ' m' m' natCode) →
      Thm envM Γ (BDeriv natT Δ' (appE (appE (appE (appE (recConstT v) kP') hz') hs') m')
        (appE (appE (appE (appE (recConstT v) kP') hz') hs') m') (appE kP' m')) :=
    fun hΔ' hkP' hhz' hhs' hm' dk dz ds dm => BDeriv_rec_apply4 hΔ' hv hkP' hhz' hhs' hm' hle1 dk dz ds dm
  -- Apply `BInhabT_natRec_ev_ind` at `P_rel`!
  have hBase_Prel : Thm envM Γ (BInhabT Δ (EvT (appE P_rel (numT (encExpr Incomplete.zero))) chz)) := by
    have hb0 := hPrel_beta hΔ Obj.zeroTy (numTTy (encExpr Incomplete.zero)) (CtxExtRel_zero hΔ) (BDeriv_zero_ty hΔ)
    orw_ [liftT_zero_n hPrelT Obj.zeroTy, liftT_zero_n hrP Obj.zeroTy, liftT_zero_n hkP Obj.zeroTy,
      liftT_zero_n hhz Obj.zeroTy, liftT_zero_n hhs Obj.zeroTy] at hb0
    have hi0 := BDeriv_iotaZero_apply3 hΔ hv hkP hhz hhs hle1 hdkP hdhz hdhs
    unfold krZeroTyT at hi0
    have hrp0 : Thm envM Γ (BDeriv natT Δ (appE rP (numT (encExpr Incomplete.zero))) (appE rP (numT (encExpr Incomplete.zero)))
        (piE (appE kP (numT (encExpr Incomplete.zero))) predTyCode)) := bcongr_ty (by
        orw_ [instT_piE, S0_1, instT_appE, instT_liftT_self, instT_bvarE_eq, liftT_zero_n, instT_predTyCode])
      (bapp hdrP (BDeriv_zero_ty hΔ))
    have hdeq_z := bcongr_inst_predTy (bapp hrp0 hi0)
    exact bev_defeq (bsymm (btrans hb0 hdeq_z)) hdchz hBase
  have hStep_Prel : Thm envM Γ (BInhabT Δ
      (allE (allE (impE (EvT (appE rzNatCode (bvarE (lit 1))) (bvarE zero))
        (allE (impE (EvT (appE (liftT (lit 3) P_rel zero) (bvarE (lit 2))) (bvarE zero))
          (EvT (appE (liftT (lit 3) P_rel zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 2))))
               (appTT (appTT (liftT (lit 3) chs zero) (bvarE (lit 1))) (bvarE zero))))))))) := by
    refine BInhabT_all_intro hΔ (by otype) (BInhabT_all_intro (by otype) (by otype) ?_)
    let evRz := EvT (appE rzNatCode (bvarE (lit 1))) (bvarE zero)
    let Δ2 := S (pair natCode (S (pair natCode Δ)))
    have hevRzT : Tm envM Γ evRz := EvTTy (appETy rzNatCodeTy (bvarETy (litTy 1))) (bvarETy Obj.zeroTy)
    have hΔ2 : Tm envM Γ Δ2 := STy (pairTy natCodeTy (STy (pairTy natCodeTy hΔ)))
    have hEv_rz_ty : Thm envM Γ (BDeriv natT Δ2 evRz evRz (lit 1)) := by
      have hrz := bcongr_ty relTyCode_eq_pi (BDeriv_rzNatCode_ty hΔ2)
      have hp := bcongr_inst_predTy (bapp hrz (bvar_nat1 Δ natCode hΔ natCodeTy))
      exact bev_ty hp (bvar_nat0 (S (pair natCode Δ)) (STy (pairTy natCodeTy hΔ)))
    refine BInhabT_imp_intro hΔ2 hevRzT (by otype) hEv_rz_ty ?_
    orw_ [liftT1_natRec_step hPrelT hchs]
    -- Inside `Δ5 = hEv_y :: natCode :: Δ3`: eliminate inner `rzPiLargeT` on `(rec4 m, cy, hEv_y')` and use `BDeriv_iotaSucc_apply4`!
    -- Build via `BInhabT_all_intro` + `BInhabT_imp_intro`!
    let Δ3 := S (pair evRz Δ2)
    have hΔ3 : Tm envM Γ Δ3 := STy (pairTy hevRzT hΔ2)
    refine BInhabT_all_intro hΔ3 (by otype) ?_
    let evY := EvT (appE (liftT (lit 4) P_rel zero) (bvarE (lit 3))) (bvarE zero)
    let Δ4 := S (pair natCode Δ3)
    have hevYT : Tm envM Γ evY := EvTTy (appETy (liftTTy (litTy 4) hPrelT Obj.zeroTy) (bvarETy (litTy 3))) (bvarETy Obj.zeroTy)
    have hΔ4 : Tm envM Γ Δ4 := STy (pairTy natCodeTy hΔ3)
    have hctx4 := CtxExtRel_cons4 hΔ natCodeTy natCodeTy hevRzT natCodeTy
    have hdm4 := bvar_nat3 Δ natCode evRz natCode hΔ natCodeTy hevRzT natCodeTy
    have hPrel4 := bcongr_ty (liftT_relTyCode (litTy 4) Obj.zeroTy) (bweak_ext hctx4 hPrel_ty)
    have hEv_y_ty : Thm envM Γ (BDeriv natT Δ4 evY evY (lit 1)) := by
      have hp := bcongr_inst_predTy (bapp (bcongr_ty relTyCode_eq_pi hPrel4) hdm4)
      exact bev_ty hp (bvar_nat0 Δ3 hΔ3)
    refine BInhabT_imp_intro hΔ4 hevYT (by otype) hEv_y_ty ?_
    orw_ [liftT1_natRec_body hPrelT hchs]
    -- Context `Δ5` (5 binders above `Δ`: `0: hEv_y, 1: cy, 2: hEv_m, 3: cm, 4: m`)
    let Δ5 := S (pair evY Δ4)
    have hΔ5 : Tm envM Γ Δ5 := STy (pairTy hevYT hΔ4)
    have hctx5 := CtxExtRel_cons5 hΔ natCodeTy natCodeTy hevRzT natCodeTy hevYT
    have hdkP5 := bcongr_ty (liftT_motiveTyT (litTy 5) hv Obj.zeroTy) (bweak_ext hctx5 hdkP)
    have hdrP5 : Thm envM Γ (BDeriv natT Δ5 (liftT (lit 5) rP zero) (liftT (lit 5) rP zero)
        (piE natCode (piE (appE (liftT (lit 1) (liftT (lit 5) kP zero) zero) (bvarE zero)) predTyCode))) := by
      have hw := bweak_ext hctx5 hdrP
      have hty : Thm envM Γ (liftT (lit 5) (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode)) zero =ₒ
          piE natCode (piE (appE (liftT (lit 1) (liftT (lit 5) kP zero) zero) (bvarE zero)) predTyCode)) := by
        orw_ [liftT_piE, S0_1, liftT_natCode (litTy 5) Obj.zeroTy,
          liftT_piE, S1_2, liftT_appE,
          liftT_liftT_absorb (litTy 5) hkP (litTy 1) Obj.zeroTy (zero_le (litTy 1)) (le_refl (litTy 1)),
          liftT_bvarE_lt (litTy 5) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy), liftT_predTyCode (litTy 5) (litTy 2)]
        orw_ [add_lit 5 1, ← lift6_eq_lift15 hkP]
      exact bcongr_ty hty hw
    have hdhz5 : Thm envM Γ (BDeriv natT Δ5 (liftT (lit 5) hz zero) (liftT (lit 5) hz zero) (krZeroTyT (liftT (lit 5) kP zero))) := by
      have hw := bweak_ext hctx5 hdhz
      have hty : Thm envM Γ (liftT (lit 5) (krZeroTyT kP) zero =ₒ krZeroTyT (liftT (lit 5) kP zero)) := by
        unfold krZeroTyT; orw_ [liftT_appE,
          liftT_closed_expr Incomplete.zero 0 (by simp [Incomplete.zero, VExpr.ClosedN]) (litTy 5) Obj.zeroTy (le_refl Obj.zeroTy)]
      exact bcongr_ty hty hw
    have hdhs5 : Thm envM Γ (BDeriv natT Δ5 (liftT (lit 5) hs zero) (liftT (lit 5) hs zero) (krSuccTy0T (liftT (lit 5) kP zero))) := by
      have hw := bweak_ext hctx5 hdhs
      have hty : Thm envM Γ (liftT (lit 5) (krSuccTy0T kP) zero =ₒ krSuccTy0T (liftT (lit 5) kP zero)) := by
        unfold krSuccTy0T; orw_ [liftT_piE, S0_1, liftT_natCode (litTy 5) Obj.zeroTy,
          liftT_piE, S1_2, liftT_appE,
          liftT_liftT_absorb (litTy 5) hkP (litTy 1) Obj.zeroTy (zero_le (litTy 1)) (le_refl (litTy 1)),
          liftT_bvarE_lt (litTy 5) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy),
          liftT_appE,
          liftT_liftT_absorb (litTy 5) hkP (litTy 2) Obj.zeroTy (zero_le (litTy 2)) (le_refl (litTy 2)),
          liftT_appE,
          liftT_closed_expr Incomplete.succ 0 (by simp [Incomplete.succ, VExpr.ClosedN]) (litTy 5) (litTy 2) (zero_le (litTy 2)),
          liftT_bvarE_lt (litTy 5) (litTy 1) (litTy 2) (lit_lt (by decide : 1 < 2))]
        orw_ [add_lit 5 1, add_lit 5 2]
        orw_ [← lift6_eq_lift15 hkP, ← lift7_eq_lift25 hkP]
      exact bcongr_ty hty hw
    have hdchs5 := bcongr_ty lift5_natCode (bweak_ext hctx5 hdchs)
    have hdm5 := bvar_nat4 Δ natCode evRz natCode evY hΔ natCodeTy hevRzT natCodeTy hevYT
    have hdcm5 := bvar_nat3 (S (pair natCode Δ)) evRz natCode evY (STy (pairTy natCodeTy hΔ)) hevRzT natCodeTy hevYT
    have hdcy5 := bvar_nat1 Δ3 evY hΔ3 hevYT
    have hEvm5 : Thm envM Γ (BInhabT Δ5 (EvT (appE rzNatCode (bvarE (lit 4))) (bvarE (lit 3)))) := by
      have h0 := bvar_hyp0_ hΔ2 hevRzT
      have hctx2 := CtxExtRel_cons2 hΔ3 natCodeTy hevYT
      have hw := binhab_weak_ext hctx2 h0
      have heq : Thm envM Γ (liftT (lit 2) (liftT (lit 1) evRz zero) zero =ₒ EvT (appE rzNatCode (bvarE (lit 4))) (bvarE (lit 3))) := by
        dsimp only [evRz]
        orw_ [liftT_add_zero, add_lit 2 1,
          liftT_EvT, liftT_appE (litTy 3) rzNatCodeTy (bvarETy (litTy 1)) Obj.zeroTy,
          liftT_rzNatCode (litTy 3) Obj.zeroTy, liftT_bvarE_ge (litTy 3) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 3 1,
          liftT_bvarE_ge (litTy 3) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 3)]
      orw_ [heq] at hw; exact hw
    have hEvy5_raw := bvar_hyp0_ hΔ4 hevYT
    have hEvy5_eq : Thm envM Γ (liftT (lit 1) evY zero =ₒ EvT (appE (liftT (lit 5) P_rel zero) (bvarE (lit 4))) (bvarE (lit 1))) := by
      dsimp only [evY]
      orw_ [liftT_EvT, liftT_appE,
        lift5_eq_lift14, liftT_bvarE_ge (litTy 1) (litTy 3) Obj.zeroTy (zero_le (litTy 3)), add_lit 1 3,
        liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
    orw_ [hEvy5_eq] at hEvy5_raw
    have hkP5T : Tm envM Γ (liftT (lit 5) kP zero) := liftTTy (litTy 5) hkP Obj.zeroTy
    have hrP5T : Tm envM Γ (liftT (lit 5) rP zero) := liftTTy (litTy 5) hrP Obj.zeroTy
    have hhz5T : Tm envM Γ (liftT (lit 5) hz zero) := liftTTy (litTy 5) hhz Obj.zeroTy
    have hhs5T : Tm envM Γ (liftT (lit 5) hs zero) := liftTTy (litTy 5) hhs Obj.zeroTy
    have hchs5T : Tm envM Γ (liftT (lit 5) chs zero) := liftTTy (litTy 5) hchs Obj.zeroTy
    -- Convert `hEvy5_raw` via `hPrel_beta` to `EvT (appE (appE (lift 5 rP 0) (bvar 4)) (rec4_m)) (bvar 1)`!
    have hbeta_m := hPrel_beta hΔ5 (litTy 5) (bvarETy (litTy 4)) hctx5 hdm5
    have hEvy5 := bev_defeq hbeta_m hdcy5 hEvy5_raw
    -- Lift `hStep` to `Δ5` and eliminate twice with `BInhabT_Ev_rzPiLargeT_elim`!
    have hStep5 := binhab_weak_ext hctx5 hStep
    have hStep5_eq : Thm envM Γ (liftT (lit 5) (EvT (appE (rzSuccTy0T kP rP) hs) chs) zero =ₒ
        EvT (appE (rzSuccTy0T (liftT (lit 5) kP zero) (liftT (lit 5) rP zero)) (liftT (lit 5) hs zero)) (liftT (lit 5) chs zero)) := by
      orw_ [liftT_EvT, liftT_appE,
        liftT_rzSuccTy0T_eq (litTy 5) hkP hrP]
    orw_ [hStep5_eq] at hStep5
    have hrec4_mT : Tm envM Γ (appE (appE (appE (appE (recConstT v) (liftT (lit 5) kP zero)) (liftT (lit 5) hz zero)) (liftT (lit 5) hs zero)) (bvarE (lit 4))) :=
      appETy (appETy (appETy (appETy (recConstTTy hv) hkP5T) hhz5T) hhs5T) (bvarETy (litTy 4))
    have hEv_hs_m := BInhabT_Ev_rzSuccTy0T_elim2 hΔ5 hv hkP5T hrP5T hhs5T hchs5T
      (bvarETy (litTy 4)) (bvarETy (litTy 3)) hrec4_mT (bvarETy (litTy 1))
      hle1 hdkP5 hdrP5 hdhs5 hdchs5 hdm5 hdcm5
      (hrec4_ty hΔ5 hkP5T hhz5T hhs5T (bvarETy (litTy 4)) hdkP5 hdhz5 hdhs5 hdm5) hdcy5 hStep5 hEvm5 hEvy5
    -- Use `BDeriv_iotaSucc_apply4` + `hPrel_beta` at `S m` to convert `EvT` to `P_rel (S m)`!
    have hsm5 := BDeriv_succ_app hΔ5 (bvarETy (litTy 4)) hdm5
    have his4 := BDeriv_iotaSucc_apply4 hΔ5 hv hkP5T hhz5T hhs5T (bvarETy (litTy 4)) hle1 hdkP5 hdhz5 hdhs5 hdm5
    have hrp_sm : Thm envM Γ (BDeriv natT Δ5
        (appE (liftT (lit 5) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 4))))
        (appE (liftT (lit 5) rP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 4))))
        (piE (appE (liftT (lit 5) kP zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 4)))) predTyCode)) := bcongr_ty (by
        orw_ [instT_piE, S0_1, instT_appE, instT_liftT_self, instT_bvarE_eq, liftT_zero_n, instT_predTyCode])
      (bapp hdrP5 hsm5)
    have hdeq_s := bcongr_inst_predTy (bapp hrp_sm his4)
    have hbeta_sm := hPrel_beta hΔ5 (litTy 5) (by otype : Tm envM Γ (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 4)))) hctx5 hsm5
    exact bev_defeq (bsymm (btrans hbeta_sm hdeq_s)) (bappTT (bappTT hdchs5 hdcm5) hdcy5) hEv_hs_m
  have hres := BInhabT_natRec_ev_ind hΔ hPrelT hls hcP hchz hchs hn hcn hPrel_ty hdls hdcP hdchz hdchs hdn hdcn hBase_Prel hStep_Prel hN
  have hbeta_n := hPrel_beta hΔ Obj.zeroTy hn (CtxExtRel_zero hΔ) hdn
  orw_ [liftT_zero_n hPrelT Obj.zeroTy, liftT_zero_n hrP Obj.zeroTy, liftT_zero_n hkP Obj.zeroTy,
    liftT_zero_n hhz Obj.zeroTy, liftT_zero_n hhs Obj.zeroTy] at hbeta_n
  exact bev_defeq hbeta_n (bappTT (bappTT (bappTT (bappTT (BDeriv_recCodeTT_defeq hΔ hls hls hdls) hdcP) hdchz) hdchs) hdcn) hres

/-- Shared inductive core for `Nat.rec.{u}` / `iotaSucc.{u}` when `levT u = 2` (Case 4: polymorphic motive `kP : motiveTyT v`, `rP : piE natCode (piE (appE (lift 1 kP 0) 0) predTyCode)`). -/
theorem BInhabT_rec_u2_body {Γ : List VExpr} {Δ v kP rP hz hs n ls cP chz chs cn : VExpr}
    (hΔ : Tm envM Γ Δ) (hv : Tm envM Γ v) (hkP : Tm envM Γ kP) (hrP : Tm envM Γ rP)
    (hhz : Tm envM Γ hz) (hhs : Tm envM Γ hs) (hn : Tm envM Γ n)
    (hls : Tm envM Γ ls) (hcP : Tm envM Γ cP) (hchz : Tm envM Γ chz) (hchs : Tm envM Γ chs) (hcn : Tm envM Γ cn)
    (hle1 : Thm envM Γ (le1T v =ₒ zero))
    (hdkP : Thm envM Γ (BDeriv natT Δ kP kP (motiveTyT v)))
    (hdrP : Thm envM Γ (BDeriv natT Δ rP rP (piE natCode (piE (appE (liftT (lit 1) kP zero) (bvarE zero)) predTyCode))))
    (hdhz : Thm envM Γ (BDeriv natT Δ hz hz (krZeroTyT kP)))
    (hdhs : Thm envM Γ (BDeriv natT Δ hs hs (krSuccTy0T kP)))
    (hdn : Thm envM Γ (BDeriv natT Δ n n natCode))
    (hdls : Thm envM Γ (BDeriv natT Δ ls ls natCode)) (hdcP : Thm envM Γ (BDeriv natT Δ cP cP natCode))
    (hdchz : Thm envM Γ (BDeriv natT Δ chz chz natCode)) (hdchs : Thm envM Γ (BDeriv natT Δ chs chs natCode))
    (hdcn : Thm envM Γ (BDeriv natT Δ cn cn natCode))
    (hBase : Thm envM Γ (BInhabT Δ (EvT (appE (appE rP (numT (encExpr Incomplete.zero))) hz) chz)))
    (hStep : Thm envM Γ (BInhabT Δ (EvT (appE (rzSuccTy0T kP rP) hs) chs)))
    (hN : Thm envM Γ (BInhabT Δ (EvT (appE rzNatCode n) cn))) :
    Thm envM Γ (BInhabT Δ (EvT (appE (appE rP n) (appE (appE (appE (appE (recConstT v) kP) hz) hs) n))
      (appTT (appTT (appTT (appTT (recCodeTT ls) cP) chz) chs) cn))) := by
  let rec4_b0 := appE (appE (appE (appE (recConstT v) (liftT (lit 1) kP zero)) (liftT (lit 1) hz zero)) (liftT (lit 1) hs zero)) (bvarE zero)
  let P_rel := lamE natCode (appE (appE (liftT (lit 1) rP zero) (bvarE zero)) rec4_b0)
  have hrec4T : Tm envM Γ rec4_b0 :=
    appETy (appETy (appETy (appETy (recConstTTy hv) (liftTTy (litTy 1) hkP Obj.zeroTy))
      (liftTTy (litTy 1) hhz Obj.zeroTy)) (liftTTy (litTy 1) hhs Obj.zeroTy)) (bvarETy Obj.zeroTy)
  have hPrelT : Tm envM Γ P_rel :=
    lamETy natCodeTy (appETy (appETy (liftTTy (litTy 1) hrP Obj.zeroTy) (bvarETy Obj.zeroTy)) hrec4T)
  exact BInhabT_rec_u2_body_core hΔ hv hkP hrP hhz hhs hn hls hcP hchz hchs hcn hPrelT
    hle1 hdkP hdrP hdhz hdhs hdn hdls hdcP hdchz hdchs hdcn hBase hStep hN
    (BDeriv_rec_u2_Prel_ty hΔ hv hkP hrP hhz hhs hle1 hdkP hdrP hdhz hdhs)
    (fun hΔ' hm' ha' hctx hda' => BDeriv_rec_u2_Prel_beta hΔ hΔ' hm' ha' hv hkP hrP hhz hhs hle1 hctx hdkP hdrP hdhz hdhs hda')


end RealizeRecCoreSec

end Incomplete.RealizeObj
