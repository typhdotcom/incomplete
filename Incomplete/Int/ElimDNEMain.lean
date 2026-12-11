module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.ElimDNEPrefix

/-!
# Internalized Friedman Theorem B (`friedman_main_obj`)

Main structural induction over `BDeriv clT` lifting bounded classical derivations into
constructive `natT`-derivations of their Friedman $A$-translation `ElT (encExpr A) (erT ...)`.
-/

@[expose] public section

namespace Incomplete.ElimDNE
open Lean4Lean
open Obj hiding tlL
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct
open FriedmanObj FriedmanEr FriedmanCtx FriedmanTyOK FriedmanSound


/-! ### Section 3: Context Well-Formedness `FCtxWF2T` and Theorem B (`friedman_main_obj`) -/

/-- Full object-level context well-formedness for Theorem B (`friedman_main_obj`):
`FCtxWFT`, `CtxSortsOKT`, and Prop-typing of `erT T γ` for every Prop-level binding `T`. -/
noncomputable def FCtxWF2T (encA : Nat) (g γ : VExpr) : VExpr :=
  FCtxWFT encA g γ ∧ₒ CtxSortsOKT g ∧ₒ
  (∀ₒ i, ∀ₒ T, lookT g.lift.lift i =ₒ S T →ₒ nthLvlT i γ.lift.lift =ₒ zero →ₒ
    BDeriv natT (fCtxT encA g.lift.lift γ.lift.lift) (erT encA T γ.lift.lift) (erT encA T γ.lift.lift) (lit 1))

@[obj_simp] theorem FCtxWF2T_liftN {encA : Nat} {g γ : VExpr} {n k : Nat} :
    (FCtxWF2T encA g γ).liftN n k = FCtxWF2T encA (g.liftN n k) (γ.liftN n k) := by
  simp only [FCtxWF2T, conj_liftN, FCtxWFT_liftN, CtxSortsOKT_liftN, all_liftN_nr, imp_liftN,
    EqN_liftN, lookT_liftN, S_liftN_nr, nthLvlT_liftN, zero_liftN, BDeriv_liftN, fCtxT_liftN,
    erT_liftN, lit_liftN, VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar,
    Nat.zero_lt_succ, show 1 < k + 1 + 1 by omega, ite_true]

@[obj_simp] theorem FCtxWF2T_inst {encA : Nat} {g γ x : VExpr} {k : Nat} :
    (FCtxWF2T encA g γ).inst x k = FCtxWF2T encA (g.inst x k) (γ.inst x k) := by
  simp only [FCtxWF2T, conj_inst, FCtxWFT_inst, CtxSortsOKT_inst, all_inst_nr, imp_inst,
    EqN_inst, lookT_inst, S_inst_nr, nthLvlT_inst, zero_inst, BDeriv_inst, fCtxT_inst,
    erT_inst, lit_inst, VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar,
    Nat.zero_lt_succ, show 1 < k + 1 + 1 by omega, ite_true]

section MainObjTy
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem FCtxWF2TTy {encA : Nat} {g γ : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    env.HasType Γ (FCtxWF2T encA g γ) (.sort .zero) := by
  unfold FCtxWF2T; otype

end MainObjTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine FCtxWF2TTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| otype_int_head)

section MainObjProof
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 600000

private theorem bcongr2 {T : Tables} {g g' e1 e1' e2 e2' A A' : VExpr}
    (eg : Thm env Γ (g =ₒ g')) (ee1 : Thm env Γ (e1 =ₒ e1'))
    (ee2 : Thm env Γ (e2 =ₒ e2')) (eA : Thm env Γ (A =ₒ A'))
    (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (hg' : Tm env Γ g' := by otype)
    (he1 : Tm env Γ e1 := by otype) (he1' : Tm env Γ e1' := by otype)
    (he2 : Tm env Γ e2 := by otype) (he2' : Tm env Γ e2' := by otype)
    (hA : Tm env Γ A := by otype) (hA' : Tm env Γ A' := by otype) :
    Thm env Γ (BDeriv T g' e1' e2' A') :=
  BDeriv.congr hg hg' he1 he1' he2 he2' hA hA' eg ee1 ee2 eA h

private theorem bcongr2_ctx {T : Tables} {g g' e1 e2 A : VExpr}
    (eg : Thm env Γ (g =ₒ g')) (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (hg' : Tm env Γ g' := by otype)
    (he1 : Tm env Γ e1 := by otype) (he2 : Tm env Γ e2 := by otype)
    (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv T g' e1 e2 A) :=
  BDeriv.congr hg hg' he1 he1 he2 he2 hA hA eg (Thm.refl he1) (Thm.refl he2) (Thm.refl hA) h

private theorem bcongr2_ty {T : Tables} {g e1 e2 A A' : VExpr}
    (eA : Thm env Γ (A =ₒ A')) (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (he1 : Tm env Γ e1 := by otype)
    (he2 : Tm env Γ e2 := by otype) (hA : Tm env Γ A := by otype)
    (hA' : Tm env Γ A' := by otype) :
    Thm env Γ (BDeriv T g e1 e2 A') :=
  BDeriv.congr hg hg he1 he1 he2 he2 hA hA' (Thm.refl hg) (Thm.refl he1) (Thm.refl he2) eA h

private theorem bcongr2_tmt {T : Tables} {g e1 e1' e2 e2' A A' : VExpr}
    (ee1 : Thm env Γ (e1 =ₒ e1')) (ee2 : Thm env Γ (e2 =ₒ e2')) (eA : Thm env Γ (A =ₒ A'))
    (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype)
    (he1 : Tm env Γ e1 := by otype) (he1' : Tm env Γ e1' := by otype)
    (he2 : Tm env Γ e2 := by otype) (he2' : Tm env Γ e2' := by otype)
    (hA : Tm env Γ A := by otype) (hA' : Tm env Γ A' := by otype) :
    Thm env Γ (BDeriv T g e1' e2' A') :=
  BDeriv.congr hg hg he1 he1' he2 he2' hA hA' (Thm.refl hg) ee1 ee2 eA h

private theorem bsymm2 {T : Tables} {g e1 e2 A : VExpr}
    (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (he1 : Tm env Γ e1 := by otype)
    (he2 : Tm env Γ e2 := by otype) (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv T g e2 e1 A) :=
  BDeriv.symm hg he2 he1 hA h

private theorem btrans2 {T : Tables} {g e1 e2 e3 A : VExpr}
    (h1 : Thm env Γ (BDeriv T g e1 e2 A)) (h2 : Thm env Γ (BDeriv T g e2 e3 A))
    (hg : Tm env Γ g := by otype) (he1 : Tm env Γ e1 := by otype)
    (he2 : Tm env Γ e2 := by otype) (he3 : Tm env Γ e3 := by otype)
    (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv T g e1 e3 A) :=
  BDeriv.trans hg he1 he2 he3 hA h1 h2

private theorem bweak1_2 {g e1 e2 A D k : VExpr}
    (hD : Tm env Γ D) (hk : Tm env Γ k)
    (hd : Thm env Γ (BDeriv natT g e1 e2 A))
    (hg : Tm env Γ g := by otype) (he1 : Tm env Γ e1 := by otype)
    (he2 : Tm env Γ e2 := by otype) (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv natT (insCtxT D g k) (liftT (lit 1) e1 k) (liftT (lit 1) e2 k) (liftT (lit 1) A k)) :=
  BDeriv.weak1 natT_consts_closed natT_rules_closed hg he1 he2 hA hD hk hd

private theorem binst0_2 {g D e1 e2 B a : VExpr}
    (h1 : Thm env Γ (BDeriv natT (S (pair D g)) e1 e2 B))
    (h2 : Thm env Γ (BDeriv natT g a a D))
    (hg : Tm env Γ g := by otype) (hD : Tm env Γ D := by otype)
    (he1 : Tm env Γ e1 := by otype) (he2 : Tm env Γ e2 := by otype)
    (hB : Tm env Γ B := by otype) (ha : Tm env Γ a := by otype) :
    Thm env Γ (BDeriv natT g (instT e1 a zero) (instT e2 a zero) (instT B a zero)) :=
  BDeriv.inst0 natT_consts_closed natT_rules_closed hg hD he1 he2 hB ha h1 h2

private theorem bbvar2 {T : Tables} {g i A : VExpr}
    (hlook : Thm env Γ (lookT g i =ₒ S A))
    (hg : Tm env Γ g := by otype) (hi : Tm env Γ i := by otype) (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv T g (tagT 7 0 i) (tagT 7 0 i) A) :=
  BDeriv.bvar hg hi hA hlook

private theorem lift1_lit1 : Thm env Γ (liftT (lit 1) (lit 1) zero =ₒ lit 1) := by
  orw_ [← tag7_1_zero, liftT_sort]

private theorem inst0_lit1 {a : VExpr} (ha : Tm env Γ a) : Thm env Γ (instT (lit 1) a zero =ₒ lit 1) := by
  orw_ [← tag7_1_zero, instT_sort]

theorem FCtxWF2T_zero {encA : Nat} : Thm env Γ (FCtxWF2T encA zero zero) := by
  refine Thm.conjI (by otype) (by otype) FCtxWFT_zero (Thm.conjI (by otype) (by otype) CtxSortsOKT_zero ?_)
  ointro_c; ointro_c; ointro_c hlk; ointro_c _h1
  olift_c hlk
  orw_ [lookT_zero (by otype)] at hlk
  exact Thm.exfalso ((succ_ne_zero (by otype : Tm env _ (.bvar 2))).mp (osymm hlk)) (by otype)

/-- Extend `FCtxWF2T` by a binding `(D, sub (flevelT D γ) 1)` given `sortsOKT D = 0`, `TyOKT D`,
`lit 1 ≤ flevelT D γ`, and `sub (flevelT D γ) 1 = 0 → erT D γ : Prop`. -/
theorem FCtxWF2T_cons {A : VExpr} (hAc : A.ClosedN 0) {g γ D : VExpr}
    (hg : Tm env Γ g) (hγ : Tm env Γ γ) (hD : Tm env Γ D)
    (hwf : Thm env Γ (FCtxWF2T (encExpr A) g γ))
    (hD1 : Thm env Γ (lit 1 ≤ₒ flevelT D γ))
    (hDs : Thm env Γ (sortsOKT D =ₒ zero))
    (hDok : Thm env Γ (TyOKT (encExpr A) D g γ))
    (hDprop : Thm env Γ (sub (flevelT D γ) (lit 1) =ₒ zero →ₒ
      BDeriv natT (fCtxT (encExpr A) g γ) (erT (encExpr A) D γ) (erT (encExpr A) D γ) (lit 1))) :
    Thm env Γ (FCtxWF2T (encExpr A) (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))) := by
  have hwf1 := Thm.conjE1 (by otype) (by otype) hwf
  have hwf23 := Thm.conjE2 (by otype) (by otype) hwf
  have hcs := Thm.conjE1 (by otype) (by otype) hwf23
  have hprop := Thm.conjE2 (by otype) (by otype) hwf23
  refine Thm.conjI (by otype) (by otype) (FCtxWFT_cons hAc hg hγ hD hwf1 hD1 hDok)
    (Thm.conjI (by otype) (by otype) (CtxSortsOKT_cons hg hD hcs hDs) ?_)
  ointro_c; ointro_c; ointro_c hlk; ointro_c hnth
  olift_c hlk
  refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
  · ointro_c hi0
    olift_c hlk; olift_c hnth; olift_c hDprop
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hi0
    orw_ [hi0, lookT_cons_zero] at hlk
    orw_ [hi0, nthLvlT_zero_cons] at hnth
    have hTeq := (succ_inj (by otype) (by otype)).mp hlk
    have hD0 := hDprop.mp hnth
    let X := ifzT (sub (flevelT (D.lift.lift.lift.lift.lift) (γ.lift.lift.lift.lift.lift)) (lit 1))
      (ElT (encExpr A) (erT (encExpr A) (D.lift.lift.lift.lift.lift) (γ.lift.lift.lift.lift.lift))) (erT (encExpr A) (D.lift.lift.lift.lift.lift) (γ.lift.lift.lift.lift.lift))
    have hw := bweak1_2 (by otype : Tm env Γc X) Obj.zeroTy hD0
    have hctx : Thm env Γc (insCtxT X (fCtxT (encExpr A) (g.lift.lift.lift.lift.lift) (γ.lift.lift.lift.lift.lift)) zero =ₒ
        fCtxT (encExpr A) (S (pair (D.lift.lift.lift.lift.lift) (g.lift.lift.lift.lift.lift))) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift) (γ.lift.lift.lift.lift.lift)) (lit 1)) (γ.lift.lift.lift.lift.lift)))) := by
      orw_ [insCtxT_zero, fCtxT_cons]
    have htm : Thm env Γc (liftT (lit 1) (erT (encExpr A) (D.lift.lift.lift.lift.lift) (γ.lift.lift.lift.lift.lift)) zero =ₒ
        erT (encExpr A) (.bvar 3) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift) (γ.lift.lift.lift.lift.lift)) (lit 1)) (γ.lift.lift.lift.lift.lift)))) := by
      orw_ [← hTeq, erT_lift1_zero hAc]
    exact bcongr2 hctx htm htm lift1_lit1 hw
  · ointro_c; ointro_c hiS
    olift_c hlk; olift_c hnth; olift_c hprop
    orw_ [hiS] at hlk; orw_ [hiS] at hnth
    orw_ [nthLvlT_succ_cons] at hnth
    refine cases_zero_succ (by otype : Tm env _ (lookT (g.lift.lift.lift.lift.lift.lift) (.bvar 1))) (by otype) ?_ ?_
    · ointro_c hv0
      olift_c hlk
      have hz := lookT_cons_succ_zero (by otype : Tm env _ (D.lift.lift.lift.lift.lift.lift.lift)) (by otype) (by otype) hv0
      exact Thm.exfalso ((succ_ne_zero (by otype : Tm env _ (.bvar 5))).mp (otrans (osymm hlk) hz)) (by otype)
    · ointro_c; ointro_c hvS
      olift_c hlk; olift_c hnth; olift_c hprop
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hvS
      have hcs' := lookT_cons_succ_succ (by otype : Tm env Γc (D.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype) (by otype) (by otype) hvS
      have hTeq := (succ_inj (by otype) (by otype)).mp (otrans (osymm hcs') hlk)
      have s := Thm.allE (Thm.allE hprop (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 1))
      simp only [obj_simp] at s
      have hU := (s.mp hvS).mp hnth
      let X := ifzT (sub (flevelT (D.lift.lift.lift.lift.lift.lift.lift.lift) (γ.lift.lift.lift.lift.lift.lift.lift.lift)) (lit 1))
        (ElT (encExpr A) (erT (encExpr A) (D.lift.lift.lift.lift.lift.lift.lift.lift) (γ.lift.lift.lift.lift.lift.lift.lift.lift))) (erT (encExpr A) (D.lift.lift.lift.lift.lift.lift.lift.lift) (γ.lift.lift.lift.lift.lift.lift.lift.lift))
      have hw := bweak1_2 (by otype : Tm env Γc X) Obj.zeroTy hU
      have hctx : Thm env Γc (insCtxT X (fCtxT (encExpr A) (g.lift.lift.lift.lift.lift.lift.lift.lift) (γ.lift.lift.lift.lift.lift.lift.lift.lift)) zero =ₒ
          fCtxT (encExpr A) (S (pair (D.lift.lift.lift.lift.lift.lift.lift.lift) (g.lift.lift.lift.lift.lift.lift.lift.lift))) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift.lift.lift.lift) (γ.lift.lift.lift.lift.lift.lift.lift.lift)) (lit 1)) (γ.lift.lift.lift.lift.lift.lift.lift.lift)))) := by
        orw_ [insCtxT_zero, fCtxT_cons]
      have htm : Thm env Γc (liftT (lit 1) (erT (encExpr A) (.bvar 1) (γ.lift.lift.lift.lift.lift.lift.lift.lift)) zero =ₒ
          erT (encExpr A) (.bvar 6) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift.lift.lift.lift) (γ.lift.lift.lift.lift.lift.lift.lift.lift)) (lit 1)) (γ.lift.lift.lift.lift.lift.lift.lift.lift)))) := by
        orw_ [← hTeq, erT_lift1_zero hAc]
      exact bcongr2 hctx htm htm lift1_lit1 hw

private noncomputable def mainP (encA : Nat) (g e1 e2 T : VExpr) : VExpr :=
  ∀ₒ γ, FCtxWF2T encA g.lift γ →ₒ
    TyOKT encA e1.lift g.lift γ ∧ₒ TyOKT encA e2.lift g.lift γ ∧ₒ TyOKT encA T.lift g.lift γ ∧ₒ
    (flevelT e1.lift γ =ₒ zero →ₒ
      BInhabT (fCtxT encA g.lift γ) (ElT encA (erT encA T.lift γ)) ∧ₒ
      BDeriv natT (fCtxT encA g.lift γ) (erT encA T.lift γ) (erT encA T.lift γ) (lit 1))

@[obj_simp] private theorem mainP_liftN (encA : Nat) (g e1 e2 T : VExpr) (n k : Nat) :
    (mainP encA g e1 e2 T).liftN n k = mainP encA (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (T.liftN n k) := by
  simp only [mainP, all_liftN_nr, imp_liftN, conj_liftN, FCtxWF2T_liftN, TyOKT_liftN,
    EqN_liftN, flevelT_liftN, zero_liftN, BInhabT_liftN, fCtxT_liftN, ElT_liftN, erT_liftN,
    BDeriv_liftN, lit_liftN, VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] private theorem mainP_inst (encA : Nat) (g e1 e2 T x : VExpr) (k : Nat) :
    (mainP encA g e1 e2 T).inst x k = mainP encA (g.inst x k) (e1.inst x k) (e2.inst x k) (T.inst x k) := by
  simp only [mainP, all_inst_nr, imp_inst, conj_inst, FCtxWF2T_inst, TyOKT_inst,
    EqN_inst, flevelT_inst, zero_inst, BInhabT_inst, fCtxT_inst, ElT_inst, erT_inst,
    BDeriv_inst, lit_inst, VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ, ite_true]

private theorem main_split {Δ : List VExpr} {encA : Nat} {g γ e1 e2 T : VExpr}
    (hg : Tm env Δ g) (hγ : Tm env Δ γ) (he1 : Tm env Δ e1) (he2 : Tm env Δ e2) (hT : Tm env Δ T)
    (h : Thm env Δ (mainP encA g e1 e2 T)) (hwf : Thm env Δ (FCtxWF2T encA g γ)) :
    Thm env Δ (TyOKT encA e1 g γ) ∧ Thm env Δ (TyOKT encA e2 g γ) ∧ Thm env Δ (TyOKT encA T g γ) ∧
    Thm env Δ (flevelT e1 γ =ₒ zero →ₒ
      BInhabT (fCtxT encA g γ) (ElT encA (erT encA T γ)) ∧ₒ
      BDeriv natT (fCtxT encA g γ) (erT encA T γ) (erT encA T γ) (lit 1)) := by
  have s := Thm.allE h hγ; simp only [VExpr_lift_nr, obj_simp] at s
  have r := s.mp hwf
  exact ⟨Thm.conjE1 (by otype) (by otype) r,
         Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) r),
         Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) r)),
         Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) r))⟩

private theorem main_pack {Δ : List VExpr} {encA : Nat} {g γ e1 e2 T : VExpr}
    (h1 : Thm env Δ (TyOKT encA e1 g γ)) (h2 : Thm env Δ (TyOKT encA e2 g γ))
    (hT : Thm env Δ (TyOKT encA T g γ))
    (hp : Thm env Δ (flevelT e1 γ =ₒ zero →ₒ
      BInhabT (fCtxT encA g γ) (ElT encA (erT encA T γ)) ∧ₒ
      BDeriv natT (fCtxT encA g γ) (erT encA T γ) (erT encA T γ) (lit 1)))
    (hg : Tm env Δ g := by otype) (hγ : Tm env Δ γ := by otype)
    (he1 : Tm env Δ e1 := by otype) (he2 : Tm env Δ e2 := by otype)
    (hTT : Tm env Δ T := by otype) :
    Thm env Δ (TyOKT encA e1 g γ ∧ₒ TyOKT encA e2 g γ ∧ₒ TyOKT encA T g γ ∧ₒ
      (flevelT e1 γ =ₒ zero →ₒ
        BInhabT (fCtxT encA g γ) (ElT encA (erT encA T γ)) ∧ₒ
        BDeriv natT (fCtxT encA g γ) (erT encA T γ) (erT encA T γ) (lit 1))) :=
  Thm.conjI (by otype) (by otype) h1 (Thm.conjI (by otype) (by otype) h2 (Thm.conjI (by otype) (by otype) hT hp))

private theorem wf_fl {Δ : List VExpr} {encA : Nat} {g γ : VExpr}
    (h : Thm env Δ (FCtxWF2T encA g γ))
    (hg : Tm env Δ g := by otype) (hγ : Tm env Δ γ := by otype) : Thm env Δ (FLevelOKT g γ) :=
  Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) h)

private theorem wf_len {Δ : List VExpr} {encA : Nat} {g γ : VExpr}
    (h : Thm env Δ (FCtxWF2T encA g γ))
    (hg : Tm env Δ g := by otype) (hγ : Tm env Δ γ := by otype) : Thm env Δ (lenListT g =ₒ lenListT γ) :=
  Thm.conjE1 (by otype) (by otype) (wf_fl h hg hγ)

private theorem wf_sorts {Δ : List VExpr} {encA : Nat} {g γ : VExpr}
    (h : Thm env Δ (FCtxWF2T encA g γ))
    (hg : Tm env Δ g := by otype) (hγ : Tm env Δ γ := by otype) : Thm env Δ (CtxSortsOKT g) :=
  Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h)

private theorem wf_tyok {Δ : List VExpr} {encA : Nat} {g γ i T : VExpr}
    (h : Thm env Δ (FCtxWF2T encA g γ))
    (hlk : Thm env Δ (lookT g i =ₒ S T))
    (hi : Tm env Δ i := by otype) (hT : Tm env Δ T := by otype)
    (hg : Tm env Δ g := by otype) (hγ : Tm env Δ γ := by otype) : Thm env Δ (TyOKT encA T g γ) := by
  have hall := oconjE2 (oconjE1 h)
  have s := Thm.allE (Thm.allE hall hi) hT; simp only [VExpr_lift_nr, obj_simp] at s
  exact s.mp hlk

private theorem wf_prop {Δ : List VExpr} {encA : Nat} {g γ i T : VExpr}
    (h : Thm env Δ (FCtxWF2T encA g γ))
    (hlk : Thm env Δ (lookT g i =ₒ S T)) (hz : Thm env Δ (nthLvlT i γ =ₒ zero))
    (hi : Tm env Δ i := by otype) (hT : Tm env Δ T := by otype)
    (hg : Tm env Δ g := by otype) (hγ : Tm env Δ γ := by otype) :
    Thm env Δ (BDeriv natT (fCtxT encA g γ) (erT encA T γ) (erT encA T γ) (lit 1)) := by
  have hall := oconjE2 (oconjE2 h)
  have s := Thm.allE (Thm.allE hall hi) hT; simp only [VExpr_lift_nr, obj_simp] at s
  exact (s.mp hlk).mp hz

private theorem eq_one_of_ge1_sub0' {Δ : List VExpr} {x : VExpr} (hx : Tm env Δ x)
    (hge : Thm env Δ (lit 1 ≤ₒ x)) (hs0 : Thm env Δ (sub x (lit 1) =ₒ zero)) :
    Thm env Δ (x =ₒ lit 1) := by
  have h1 := succ_sub_one_of_pos hx hge
  orw_ [hs0] at h1
  exact osymm h1

private theorem levT_ge1_of_le1'' {Δ : List VExpr} {u : VExpr} (hu : Tm env Δ u)
    (hle : Thm env Δ (le1T u =ₒ zero)) : Thm env Δ (lit 1 ≤ₒ levT u) := by
  have hd := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp hle
  refine Thm.disjEH (by otype) (by otype) (by otype) hd
    (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact le_refl (litTy 1))
    (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact le_succ (litTy 1))

private theorem tag7_0_zero {Δ : List VExpr} : Thm env Δ (tagT 7 0 zero =ₒ zero) := by
  unfold tagT; rw [lit_zero]; orw_ [mul_zero, add_zero]

private theorem TyOKT_zero_bvar {Δ : List VExpr} {encA : Nat} {g γ : VExpr}
    (hg : Tm env Δ g) (hγ : Tm env Δ γ) : Thm env Δ (TyOKT encA zero g γ) := by
  have h0 : Thm env Δ (TyOKT encA (tagT 7 0 zero) g γ) := TyOKT_bvar Obj.zeroTy hg hγ
  have h1 := Thm.subst (M := TyOKT encA (.bvar 0) g.lift γ.lift) (by otype)
    (tag7_0_zero (Δ := Δ)) (by otype) Obj.zeroTy (h0.cast (by simp only [tagT, lit_zero, obj_simp]))
  exact h1.cast (by simp only [obj_simp])

private theorem mainP_ty (encA : Nat) {Δ : List VExpr} {g e1 e2 T : VExpr}
    (hg : Tm env Δ g) (he1 : Tm env Δ e1) (he2 : Tm env Δ e2) (hT : Tm env Δ T) :
    env.HasType Δ (mainP encA g e1 e2 T) (.sort .zero) := by
  unfold mainP; otype

private theorem main_constDF {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {Δ : List VExpr} {c g e1 e2 B : VExpr}
    (hc : Tm env Δ c) (hg : Tm env Δ g) (he1 : Tm env Δ e1) (he2 : Tm env Δ e2) (hB : Tm env Δ B)
    (htag : Thm env Δ (mod 16 c =ₒ lit 4)) (hcert : Thm env Δ (certT clT (fun _ => true) c =ₒ zero))
    (hleaf : Thm env Δ (leafT c =ₒ zero)) (hj : Thm env Δ (jT c =ₒ judgT g e1 e2 B)) :
    Thm env Δ (mainP (encExpr A) g e1 e2 B) := by
  refine cl_constDF_elim hc hg he1 he2 hB (mainP_ty (encExpr A) hg he1 he2 hB) htag hcert hleaf hj
    -- dneName
    (fun Δ' k he1' he2' hB' wkT _ => by
      have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hB := wkT hB
      rw [mainP_liftN]; unfold mainP; ointro_c; ointro_c _hwf
      olift_c he1'; olift_c he2'; olift_c hB'
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _hwf
      obtain ⟨hok, hinh, hty⟩ := dneS_friedman_obj hA (by otype : Tm env Γc ((g.liftN k 0).lift.lift)) (by otype : Tm env Γc (.bvar 1))
      have hok1 : Thm env Γc (TyOKT (encExpr A) ((e1.liftN k 0).lift.lift) ((g.liftN k 0).lift.lift) (.bvar 1)) := by
        orw_ [he1', numT_enc_const dneName []]; exact TyOKT_const (by otype) (by otype) (by otype) (by otype)
      have hok2 : Thm env Γc (TyOKT (encExpr A) ((e2.liftN k 0).lift.lift) ((g.liftN k 0).lift.lift) (.bvar 1)) := by
        orw_ [he2', numT_enc_const dneName []]; exact TyOKT_const (by otype) (by otype) (by otype) (by otype)
      refine main_pack hok1 hok2 (by orw_ [hB']; exact hok) ?_
      ointro_c _h1; dsimp only [Γc] at hB' hinh hty ⊢; olift_c hB'; olift_c hinh; olift_c hty
      orw_ [hB']; exact Thm.conjI (by otype) (by otype) hinh hty)
    -- Nat.rec
    (fun Δ' k l1 l2 hl1 hl2 hle1 _ he1' he2' hB' _ wkT _ => by
      have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hB := wkT hB
      rw [mainP_liftN]; unfold mainP; ointro_c; ointro_c hwf
      olift_c hle1; olift_c he1'; olift_c he2'; olift_c hB'
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hwf
      obtain ⟨hokR, hprfR⟩ := recTyT_friedman_obj hA (by otype : Tm env Γc (l1.lift.lift))
        (by otype : Tm env Γc ((g.liftN k 0).lift.lift)) (by otype : Tm env Γc (.bvar 1)) (wf_len hwf) hle1
      have hok1 : Thm env Γc (TyOKT (encExpr A) ((e1.liftN k 0).lift.lift) ((g.liftN k 0).lift.lift) (.bvar 1)) := by
        orw_ [he1']; unfold recConstT; exact TyOKT_const (by otype) (by otype) (by otype) (by otype)
      have hok2 : Thm env Γc (TyOKT (encExpr A) ((e2.liftN k 0).lift.lift) ((g.liftN k 0).lift.lift) (.bvar 1)) := by
        orw_ [he2']; unfold recConstT; exact TyOKT_const (by otype) (by otype) (by otype) (by otype)
      refine main_pack hok1 hok2 (by orw_ [hB']; exact hokR) ?_
      ointro_c h0
      dsimp only [Γc] at he1' hB' hle1 hprfR ⊢
      olift_c he1'; olift_c hB'; olift_c hle1; olift_c hprfR
      orw_ [he1'] at h0; unfold recConstT at h0; orw_ [flevelT_const, flevelConstT_rec] at h0
      have hl1_eq := eq_one_of_ge1_sub0' (by otype) (levT_ge1_of_le1'' (by otype) hle1) h0
      orw_ [hB']; exact hprfR.mp hl1_eq)
    -- Nat.succ
    (fun Δ' k he1' he2' hB' _ wkT _ => by
      have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hB := wkT hB
      rw [mainP_liftN]; unfold mainP; ointro_c; ointro_c _hwf
      olift_c he1'; olift_c he2'; olift_c hB'
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _hwf
      have hok1 : Thm env Γc (TyOKT (encExpr A) ((e1.liftN k 0).lift.lift) ((g.liftN k 0).lift.lift) (.bvar 1)) := by
        orw_ [he1']; exact TyOKT_succ (by otype) (by otype)
      have hok2 : Thm env Γc (TyOKT (encExpr A) ((e2.liftN k 0).lift.lift) ((g.liftN k 0).lift.lift) (.bvar 1)) := by
        orw_ [he2']; exact TyOKT_succ (by otype) (by otype)
      have hokB : Thm env Γc (TyOKT (encExpr A) ((B.liftN k 0).lift.lift) ((g.liftN k 0).lift.lift) (.bvar 1)) := by
        have hflN := flevelT_of_expr nat [] trivial (.inl rfl) (by otype : Tm env Γc (S (pair (sub (flevelT (numT (encExpr nat)) (.bvar 1)) (lit 1)) (.bvar 1))))
        have hvN : Friedman.flevel [] nat = 2 := rfl
        rw [hvN] at hflN; simp only [consLits, numT] at hflN
        orw_ [hB', numT_enc_forallE nat nat]
        exact TyOKT_forallE_vac2 (by otype) (by otype) (by otype) (by otype)
          (TyOKT_nat (by otype) (by otype)) (TyOKT_nat (by otype) (by otype)) hflN
      refine main_pack hok1 hok2 hokB ?_
      ointro_c h0; olift_c he1'
      let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
      have hfl1 := flevelT_of_expr (env := env) (Γ := Γ0) Incomplete.succ [] trivial (by simp [Incomplete.succ, ConstLevelsWF]) (by otype : Tm env Γ0 (.bvar 2))
      have hv1 : Friedman.flevel [] Incomplete.succ = 1 := rfl
      rw [hv1] at hfl1; simp only [consLits, numT] at hfl1
      orw_ [he1', hfl1] at h0
      exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype))
    -- Nat.zero
    (fun Δ' k he1' he2' hB' _ wkT _ => by
      have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hB := wkT hB
      rw [mainP_liftN]; unfold mainP; ointro_c; ointro_c _hwf
      olift_c he1'; olift_c he2'; olift_c hB'
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _hwf
      have hok1 : Thm env Γc (TyOKT (encExpr A) ((e1.liftN k 0).lift.lift) ((g.liftN k 0).lift.lift) (.bvar 1)) := by
        orw_ [he1']; exact TyOKT_zero (by otype) (by otype)
      have hok2 : Thm env Γc (TyOKT (encExpr A) ((e2.liftN k 0).lift.lift) ((g.liftN k 0).lift.lift) (.bvar 1)) := by
        orw_ [he2']; exact TyOKT_zero (by otype) (by otype)
      have hokB : Thm env Γc (TyOKT (encExpr A) ((B.liftN k 0).lift.lift) ((g.liftN k 0).lift.lift) (.bvar 1)) := by
        orw_ [hB']; exact TyOKT_nat (by otype) (by otype)
      refine main_pack hok1 hok2 hokB ?_
      ointro_c h0; olift_c he1'
      let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
      have hfl1 := flevelT_of_expr (env := env) (Γ := Γ0) Incomplete.zero [] trivial (by simp [Incomplete.zero, ConstLevelsWF]) (by otype : Tm env Γ0 (.bvar 2))
      have hv1 : Friedman.flevel [] Incomplete.zero = 1 := rfl
      rw [hv1] at hfl1; simp only [consLits, numT] at hfl1
      orw_ [he1', hfl1] at h0
      exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype))
    -- Nat
    (fun Δ' k he1' he2' hB' _ wkT _ => by
      have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hB := wkT hB
      rw [mainP_liftN]; unfold mainP; ointro_c; ointro_c _hwf
      olift_c he1'; olift_c he2'; olift_c hB'
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _hwf
      have hok1 : Thm env Γc (TyOKT (encExpr A) ((e1.liftN k 0).lift.lift) ((g.liftN k 0).lift.lift) (.bvar 1)) := by
        orw_ [he1']; exact TyOKT_nat (by otype) (by otype)
      have hok2 : Thm env Γc (TyOKT (encExpr A) ((e2.liftN k 0).lift.lift) ((g.liftN k 0).lift.lift) (.bvar 1)) := by
        orw_ [he2']; exact TyOKT_nat (by otype) (by otype)
      have hokB : Thm env Γc (TyOKT (encExpr A) ((B.liftN k 0).lift.lift) ((g.liftN k 0).lift.lift) (.bvar 1)) := by
        orw_ [hB', numT_enc_sort (.succ .zero)]; exact TyOKT_sort (by otype) (by otype) (by otype)
      refine main_pack hok1 hok2 hokB ?_
      ointro_c h0; olift_c he1'
      let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
      have hfl1 := flevelT_of_expr (env := env) (Γ := Γ0) nat [] trivial (.inl rfl) (by otype : Tm env Γ0 (.bvar 2))
      have hv1 : Friedman.flevel [] nat = 2 := rfl
      rw [hv1] at hfl1; simp only [consLits, numT] at hfl1
      orw_ [he1', hfl1] at h0
      exact Thm.exfalso ((succ_ne_zero (litTy 1)).mp h0) (by otype))

private theorem main_appDF {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) (hAc : A.ClosedN 0)
    {Δ : List VExpr} {g D B f1 f2 a1 a2 : VExpr}
    (hg : Tm env Δ g) (hD : Tm env Δ D) (hB : Tm env Δ B) (hf1 : Tm env Δ f1) (hf2 : Tm env Δ f2)
    (ha1 : Tm env Δ a1) (ha2 : Tm env Δ a2)
    (hdf : Thm env Δ (BDeriv clT g f1 f2 (tagT 7 5 (pair D B))))
    (hda : Thm env Δ (BDeriv clT g a1 a2 D))
    (ihf : Thm env Δ (mainP (encExpr A) g f1 f2 (tagT 7 5 (pair D B))))
    (iha : Thm env Δ (mainP (encExpr A) g a1 a2 D)) :
    Thm env Δ (mainP (encExpr A) g (tagT 7 3 (pair f1 a1)) (tagT 7 3 (pair f2 a2)) (instT B a1 zero)) := by
  unfold mainP; ointro_c; ointro_c hwf
  olift_c hdf; olift_c hda; olift_c ihf; olift_c iha
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hwf
  have hγc : Tm env Γc (.bvar 1) := by otype
  obtain ⟨hf1_ok, hf2_ok, hFor_ok, hf_p⟩ := main_split (by otype) hγc (by otype) (by otype) (by otype) ihf hwf
  obtain ⟨ha1_ok, ha2_ok, _, ha_p⟩ := main_split (by otype) hγc (by otype) (by otype) (by otype) iha hwf
  have hFor_sp := (Thm.iffE1 (by otype) (by otype) (TyOKT_forallE_iff (by otype) (by otype) (by otype) hγc)).mp hFor_ok
  have hB_ok := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hFor_sp)
  have hB_ty := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hFor_sp)
  obtain ⟨_, hf_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) hγc hdf (wf_sorts hwf) (wf_fl hwf)
  obtain ⟨_, ha_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) hγc hda (wf_sorts hwf) (wf_fl hwf)
  orw_ [flevelT_forallE] at hf_ty
  have ha_sub : Thm env Γc (flevelT (a1.lift.lift) (.bvar 1) =ₒ sub (flevelT (D.lift.lift) (.bvar 1)) (lit 1)) := by
    orw_ [← ha_ty, sub_one_succ]
  -- Produce `∃ ea, hea_spec ∧ BDeriv natT (fCtxT g γ) ea ea (ifzT kD (ElT (erT D γ)) (erT D γ))`:
  let kD := sub (flevelT (D.lift.lift) (.bvar 1)) (lit 1)
  have hea_ex : Thm env Γc (ex (
      ((kD.lift =ₒ zero ∧ₒ flevelT (a1.lift.lift.lift) (.bvar 2) =ₒ zero) ∨ₒ
        ex (kD.lift.lift =ₒ S (.bvar 0) ∧ₒ flevelT (a1.lift.lift.lift.lift) (.bvar 3) =ₒ S (.bvar 0) ∧ₒ
          .bvar 1 =ₒ erT (encExpr A) (a1.lift.lift.lift.lift) (.bvar 3))) ∧ₒ
      BDeriv natT (fCtxT (encExpr A) (g.lift.lift.lift) (.bvar 2)) (.bvar 0) (.bvar 0)
        (ifzT kD.lift (ElT (encExpr A) (erT (encExpr A) (D.lift.lift.lift) (.bvar 2))) (erT (encExpr A) (D.lift.lift.lift) (.bvar 2))))) := by
    refine cases_zero_succ (by otype : Tm env Γc kD) (by otype) ?_ ?_
    · ointro_c hk0
      dsimp only [Γc, kD] at ha_sub ha_p hk0 ⊢
      onorm_c at hk0 ⊢
      olift_c ha_sub; olift_c ha_p
      have ha0 := otrans ha_sub hk0
      have hinh := Thm.conjE1 (by otype) (by otype) (ha_p.mp ha0)
      unfold BInhabT at hinh
      refine Thm.exEHT (by otype) (by otype) hinh fun _ hdb => ?_
      onorm_c at hdb ⊢
      olift_c hk0; olift_c ha0
      let Γd := (fun {Γ} (_ : Thm env Γ _) => Γ) hdb
      refine Thm.exI (by otype) (by otype : Tm env Γd (.bvar 1)) ?_
      onorm_c
      have hty_eq : Thm env Γd (ElT (encExpr A) (erT (encExpr A) (D.lift.lift.lift.lift.lift) (.bvar 4)) =ₒ
          ifzT (sub (flevelT (D.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D.lift.lift.lift.lift.lift) (.bvar 4))) (erT (encExpr A) (D.lift.lift.lift.lift.lift) (.bvar 4))) := by
        orw_ [hk0, ifzT_zero]
      exact oconjI (Thm.disjI1 (by otype) (by otype) (oconjI hk0 ha0)) (bcongr2_ty hty_eq hdb)
    · ointro_c; ointro_c hkS
      dsimp only [Γc, kD] at ha_sub hda hwf hkS ⊢
      onorm_c at hkS ⊢
      olift_c ha_sub; olift_c hda; olift_c hwf
      let ΓS := (fun {Γ} (_ : Thm env Γ _) => Γ) hkS
      have haS := otrans ha_sub hkS
      have hge_a : Thm env ΓS (lit 1 ≤ₒ flevelT (a1.lift.lift.lift.lift) (.bvar 3)) := by
        orw_ [haS]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
      have hea_er := BDeriv.erCtx_to_fCtx hAc (by otype) (by otype : Tm env ΓS (.bvar 3)) (by otype) (by otype) (by otype) (wf_len hwf)
        (er_sound_obj hA (by otype) (by otype : Tm env ΓS (.bvar 3)) (by otype) (by otype) (by otype) hda (wf_sorts hwf) (wf_fl hwf) hge_a)
      have hea_refl := btrans2 hea_er (bsymm2 hea_er)
      refine Thm.exI (by otype) (by otype : Tm env ΓS (erT (encExpr A) (a1.lift.lift.lift.lift) (.bvar 3))) ?_
      onorm_c
      have hty_eq : Thm env ΓS (erT (encExpr A) (D.lift.lift.lift.lift) (.bvar 3) =ₒ
          ifzT (sub (flevelT (D.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D.lift.lift.lift.lift) (.bvar 3))) (erT (encExpr A) (D.lift.lift.lift.lift) (.bvar 3))) := by
        orw_ [hkS, ifzT_succ]
      refine oconjI (Thm.disjI2 (by otype) (by otype) (Thm.exI (by otype) (by otype : Tm env ΓS (.bvar 1)) ?_)) (bcongr2_ty hty_eq hea_refl)
      onorm_c
      exact oconjI hkS (oconjI haS (Thm.refl (by otype : Tm env ΓS (erT (encExpr A) (a1.lift.lift.lift.lift) (.bvar 3)))))
  refine Thm.exEHT (by otype) (by otype) hea_ex fun _ hea_pair => ?_
  dsimp only [Γc, kD] at hwf hf1_ok hf2_ok ha1_ok ha2_ok hB_ok hB_ty hf_p hf_ty ha_sub hea_pair ⊢
  onorm_c at hea_pair ⊢
  olift_c hwf; olift_c hf1_ok; olift_c hf2_ok; olift_c ha1_ok; olift_c ha2_ok; olift_c hB_ok; olift_c hB_ty; olift_c hf_p; olift_c hf_ty; olift_c ha_sub
  let Γe := (fun {Γ} (_ : Thm env Γ _) => Γ) hea_pair
  have hea_spec := Thm.conjE1 (by otype) (by otype) hea_pair
  have hea_ty := Thm.conjE2 (by otype) (by otype) hea_pair
  let kDe := sub (flevelT (D.lift.lift.lift.lift) (.bvar 3)) (lit 1)
  have hea_spec' : Thm env Γe ((kDe =ₒ zero ∧ₒ flevelT (a1.lift.lift.lift.lift) (.bvar 3) =ₒ zero) ∨ₒ
      (∃ₒ k', kDe.lift =ₒ S k' ∧ₒ flevelT (a1.lift.lift.lift.lift).lift (.bvar 3 : VExpr).lift =ₒ S k' ∧ₒ
        (.bvar 1 : VExpr).lift =ₒ erT (encExpr A) (a1.lift.lift.lift.lift).lift (.bvar 3 : VExpr).lift)) :=
    hea_spec.cast (by simp only [kDe, VExpr_lift_nr, obj_simp])
  have hBa_ok := TyOKT_inst_zero hAc (by otype : Tm env Γe (B.lift.lift.lift.lift)) (by otype : Tm env Γe (D.lift.lift.lift.lift))
    (by otype : Tm env Γe kDe) (by otype : Tm env Γe (a1.lift.lift.lift.lift)) (by otype : Tm env Γe (.bvar 1))
    (by otype : Tm env Γe (g.lift.lift.lift.lift)) (by otype : Tm env Γe (.bvar 3)) (wf_len hwf) hea_spec' ha1_ok hea_ty hB_ok
  refine main_pack (tyOK_app hf1_ok ha1_ok)
    (tyOK_app hf2_ok ha2_ok) hBa_ok ?_
  ointro_c h0
  olift_c hwf; olift_c hB_ty; olift_c hf_p; olift_c hf_ty; olift_c hea_spec; olift_c hea_ty
  orw_ [flevelT_app] at h0
  let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
  have hB1 : Thm env Γ0 (flevelT (B.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4))) =ₒ S zero) := by
    orw_ [← hf_ty, h0]
  change Thm env Γ0 (flevelT (B.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4))) =ₒ lit 1) at hB1
  have hfp := hf_p.mp h0
  have hf_inh := oconjE1 hfp
  have hf_prop := oconjE2 hfp
  have hB_prop := hB_ty.mp hB1
  -- Show `instT (erT B (kD :: γ)) ea 0 = erT (instT B a1 0) γ`:
  have her_eq : Thm env Γ0 (instT (erT (encExpr A) (B.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4)))) (.bvar 2) zero =ₒ
      erT (encExpr A) (instT (B.lift.lift.lift.lift.lift) (a1.lift.lift.lift.lift.lift) zero) (.bvar 4)) := by
    refine Thm.disjEH (by otype) (by otype) (by otype) hea_spec
      (fun hc => by
        onorm_c at hc ⊢
        let Γc' := (fun {Γ} (_ : Thm env Γ _) => Γ) hc
        have hk0 := oconjE1 hc
        have ha0 := oconjE2 hc
        have hcomm := erT_inst_zero hAc (by otype : Tm env Γc' (B.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γc' (a1.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γc' (.bvar 5))
        have hir := (erT_inst_zero_irrel (env := env) hAc).weak0 (Γ := Γc')
        have sir := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE hir (by otype : Tm env Γc' (B.lift.lift.lift.lift.lift.lift)))
          (by otype : Tm env Γc' (.bvar 3))) (by otype : Tm env Γc' (erT (encExpr A) (a1.lift.lift.lift.lift.lift.lift) (.bvar 5)))) Obj.zeroTy)
          (by otype : Tm env Γc' (S (pair zero (.bvar 5))))
        onorm_c at sir
        orw_ [ha0] at hcomm
        orw_ [hk0]
        exact otrans (sir.mp (nthLvlT_zero_cons Obj.zeroTy (by otype : Tm env Γc' (.bvar 5)))) (osymm hcomm))
      (fun hex => by
        onorm_c at hex ⊢
        refine Thm.exEHT (by otype) (by otype) hex fun _ hw => ?_
        onorm_c at hw ⊢
        let Γw := (fun {Γ} (_ : Thm env Γ _) => Γ) hw
        have h1 := oconjE1 hw
        have h23 := oconjE2 hw
        have h2 := oconjE1 h23
        have h3 := oconjE2 h23
        have hcomm := erT_inst_zero hAc (by otype : Tm env Γw (B.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γw (a1.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γw (.bvar 7))
        orw_ [h3, otrans h1 (osymm h2)]
        exact osymm hcomm)
  have hB_prop' := bcongr2_ctx (fCtxT_cons (by otype) (by otype) (by otype) (by otype)) hB_prop
  have hBa_prop := bcongr2_tmt her_eq her_eq (inst0_lit1 (by otype)) (binst0_2 hB_prop' hea_ty)
  have hfor : Thm env Γ0 (erT (encExpr A) (tagT 7 5 (pair (D.lift.lift.lift.lift.lift) (B.lift.lift.lift.lift.lift))) (.bvar 4) =ₒ
      tagT 7 5 (pair (ifzT (sub (flevelT (D.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D.lift.lift.lift.lift.lift) (.bvar 4))) (erT (encExpr A) (D.lift.lift.lift.lift.lift) (.bvar 4)))
        (ElT (encExpr A) (erT (encExpr A) (B.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4))))))) := by
    refine cases_zero_succ (by otype : Tm env Γ0 (sub (flevelT (D.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1))) (by otype) ?_ ?_
    · ointro_c hk0; dsimp only [Γ0] at hB1 hk0 ⊢; olift_c hB1
      let Γk0 := (fun {Γ} (_ : Thm env Γ _) => Γ) hk0
      have h1 := erT_forallE_11 (encA := encExpr A) (by otype : Tm env Γk0 (D.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γk0 (B.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γk0 (.bvar 5)) hk0 (by orw_ [hk0] at hB1; exact hB1)
      orw_ [h1, hk0, ifzT_zero]
    · ointro_c; ointro_c hkS; dsimp only [Γ0] at hB1 hkS ⊢; olift_c hB1
      have h1 := erT_forallE_21' (encA := encExpr A) hkS hB1
      orw_ [h1, hkS, ifzT_succ]
  have hf_inh' := BInhabT_congr (by otype) (by otype) (by otype) (by otype) (Thm.refl (by otype))
    (ElT_congr (encExpr A) (by otype) (by otype) hfor) hf_inh
  have hf_prop' := bcongr2_tmt hfor hfor (Thm.refl (litTy 1)) hf_prop
  have hres := BInhabT_ElT_app hA (by otype) (by otype) (by otype) (by otype : Tm env _ (.bvar 2))
    hf_prop' hea_ty (bcongr2_tmt (osymm her_eq) (osymm her_eq) (Thm.refl (litTy 1)) hBa_prop) hf_inh'
  exact Thm.conjI (by otype) (by otype)
    (BInhabT_congr (by otype) (by otype) (by otype) (by otype) (Thm.refl (by otype))
      (ElT_congr (encExpr A) (by otype) (by otype) her_eq) hres) hBa_prop

private theorem main_lamDF {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) (hAc : A.ClosedN 0)
    {Δ : List VExpr} {g u D1 D2 b1 b2 B : VExpr}
    (hg : Tm env Δ g) (hu : Tm env Δ u) (hD1 : Tm env Δ D1) (hD2 : Tm env Δ D2)
    (hb1 : Tm env Δ b1) (hb2 : Tm env Δ b2) (hB : Tm env Δ B)
    (hdD : Thm env Δ (BDeriv clT g D1 D2 (tagT 7 1 u)))
    (hdb : Thm env Δ (BDeriv clT (S (pair D1 g)) b1 b2 B))
    (ihD : Thm env Δ (mainP (encExpr A) g D1 D2 (tagT 7 1 u)))
    (ihb : Thm env Δ (mainP (encExpr A) (S (pair D1 g)) b1 b2 B)) :
    Thm env Δ (mainP (encExpr A) g (tagT 7 4 (pair D1 b1)) (tagT 7 4 (pair D2 b2)) (tagT 7 5 (pair D1 B))) := by
  unfold mainP; ointro_c; ointro_c hwf
  olift_c hdD; olift_c hdb; olift_c ihD; olift_c ihb
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hwf
  have hγc : Tm env Γc (.bvar 1) := by otype
  obtain ⟨hD1_ok, hD2_ok, _, _⟩ := main_split (by otype) hγc (by otype) (by otype) (by otype) ihD hwf
  have hsD := bdefeq_sorts_ok_obj (by otype) (by otype) (by otype) (by otype) hdD (wf_sorts hwf)
  have hD1s := Thm.conjE1 (by otype) (by otype) hsD
  have hus := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hsD)
  orw_ [sortsOKT_sort] at hus
  obtain ⟨hD_eq, hD_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) hγc hdD (wf_sorts hwf) (wf_fl hwf)
  orw_ [flevelT_sort_eq_succ (by otype) hγc hus] at hD_ty
  have hD_lev := (succ_inj (by otype) (by otype)).mp hD_ty
  have hD1_ge : Thm env Γc (lit 1 ≤ₒ flevelT (D1.lift.lift) (.bvar 1)) := by
    orw_ [hD_lev]; exact levT_ge1_of_le1'' (by otype) hus
  have hD_er := bcongr2_ty (erT_sort (encA := encExpr A) (by otype) hγc)
    (BDeriv.erCtx_to_fCtx hAc (by otype) hγc (by otype) (by otype) (by otype) (wf_len hwf)
      (er_sound_obj hA (by otype) hγc (by otype) (by otype) (by otype) hdD (wf_sorts hwf) (wf_fl hwf) hD1_ge))
  have hD_refl := btrans2 hD_er (bsymm2 hD_er)
  have hDprop : Thm env Γc (sub (flevelT (D1.lift.lift) (.bvar 1)) (lit 1) =ₒ zero →ₒ
      BDeriv natT (fCtxT (encExpr A) (g.lift.lift) (.bvar 1)) (erT (encExpr A) (D1.lift.lift) (.bvar 1)) (erT (encExpr A) (D1.lift.lift) (.bvar 1)) (lit 1)) := by
    ointro_c h0; dsimp only [Γc] at hD_lev hD1_ge hD_refl ⊢; olift_c hD_lev; olift_c hD1_ge; olift_c hD_refl
    have hu1 := otrans (osymm hD_lev) (eq_one_of_ge1_sub0' (by otype) hD1_ge h0)
    exact BDeriv_sort_zero_of (by otype) (by otype) (by otype) (by otype) hu1 hD_refl
  have hwf' := FCtxWF2T_cons hAc (by otype) hγc (by otype) hwf hD1_ge hD1s hD1_ok hDprop
  obtain ⟨hb1_ok, hb2_ok, hB_ok, hb_p⟩ := main_split (by otype) (by otype) (by otype) (by otype) (by otype) ihb hwf'
  obtain ⟨_, hb_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype)
    (by otype : Tm env Γc (S (pair (sub (flevelT (D1.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1)))) hdb (wf_sorts hwf') (wf_fl hwf')
  -- Context-convert `hb2_ok` from `D1` to `D2`:
  have hb2_conv : Thm env Γc (TyOKT (encExpr A) (b2.lift.lift) (S (pair (D2.lift.lift) (g.lift.lift)))
      (S (pair (sub (flevelT (D2.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1)))) := by
    orw_ [← hD_eq]
    refine cases_zero_succ (by otype : Tm env Γc (sub (flevelT (D1.lift.lift) (.bvar 1)) (lit 1))) (by otype) ?_ ?_
    · ointro_c hk0
      dsimp only [Γc] at hD_lev hD1_ge hD_er hb2_ok hwf hk0 ⊢
      olift_c hD_lev; olift_c hD1_ge; olift_c hD_er; olift_c hb2_ok; olift_c hwf
      let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) hk0
      have hu1 := otrans (osymm hD_lev) (eq_one_of_ge1_sub0' (by otype) hD1_ge hk0)
      have hElD := BDeriv_ElT_defeq hA (by otype) (by otype) (by otype)
        (BDeriv_sort_zero_of (by otype) (by otype) (by otype) (by otype) hu1 hD_er)
      have he1 : Thm env Γ0 (ElT (encExpr A) (erT (encExpr A) (D1.lift.lift.lift) (.bvar 2)) =ₒ
          ifzT (sub (flevelT (D1.lift.lift.lift) (.bvar 2)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D1.lift.lift.lift) (.bvar 2))) (erT (encExpr A) (D1.lift.lift.lift) (.bvar 2))) := by
        orw_ [hk0, ifzT_zero]
      have he2 : Thm env Γ0 (ElT (encExpr A) (erT (encExpr A) (D2.lift.lift.lift) (.bvar 2)) =ₒ
          ifzT (sub (flevelT (D1.lift.lift.lift) (.bvar 2)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D2.lift.lift.lift) (.bvar 2))) (erT (encExpr A) (D2.lift.lift.lift) (.bvar 2))) := by
        orw_ [hk0, ifzT_zero]
      have hXeq := bcongr2_tmt he1 he2 (osymm tag7_1_zero) hElD
      exact TyOKT_ctx_conv_zero hAc (by otype) (by otype) (by otype) (by otype) Obj.zeroTy (by otype) (by otype) (wf_len hwf) hXeq hb2_ok
    · ointro_c; ointro_c hkS
      dsimp only [Γc] at hD_er hb2_ok hwf hkS ⊢
      olift_c hD_er; olift_c hb2_ok; olift_c hwf
      let ΓS := (fun {Γ} (_ : Thm env Γ _) => Γ) hkS
      have he1 : Thm env ΓS (erT (encExpr A) (D1.lift.lift.lift.lift) (.bvar 3) =ₒ
          ifzT (sub (flevelT (D1.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D1.lift.lift.lift.lift) (.bvar 3))) (erT (encExpr A) (D1.lift.lift.lift.lift) (.bvar 3))) := by
        orw_ [hkS, ifzT_succ]
      have he2 : Thm env ΓS (erT (encExpr A) (D2.lift.lift.lift.lift) (.bvar 3) =ₒ
          ifzT (sub (flevelT (D1.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D2.lift.lift.lift.lift) (.bvar 3))) (erT (encExpr A) (D2.lift.lift.lift.lift) (.bvar 3))) := by
        orw_ [hkS, ifzT_succ]
      have hXeq := bcongr2_tmt he1 he2 (Thm.refl (by otype : Tm env ΓS (tagT 7 1 (u.lift.lift.lift.lift)))) hD_er
      exact TyOKT_ctx_conv_zero hAc (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (wf_len hwf) hXeq hb2_ok
  have hFor_ty : Thm env Γc (flevelT (B.lift.lift) (S (pair (sub (flevelT (D1.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1))) =ₒ lit 1 →ₒ
      BDeriv natT (fCtxT (encExpr A) (S (pair (D1.lift.lift) (g.lift.lift))) (S (pair (sub (flevelT (D1.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1))))
        (erT (encExpr A) (B.lift.lift) (S (pair (sub (flevelT (D1.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1))))
        (erT (encExpr A) (B.lift.lift) (S (pair (sub (flevelT (D1.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1)))) (lit 1)) := by
    ointro_c hB1; dsimp only [Γc] at hb_ty hb_p ⊢; olift_c hb_ty; olift_c hb_p
    have hb0 := (succ_inj (by otype) Obj.zeroTy).mp (otrans hb_ty hB1)
    exact Thm.conjE2 (by otype) (by otype) (hb_p.mp hb0)
  have hFor_ok := (Thm.iffE2 (by otype) (by otype) (TyOKT_forallE_iff (by otype) (by otype) (by otype) hγc)).mp
    (Thm.conjI (by otype) (by otype) hD1_ok (Thm.conjI (by otype) (by otype) hB_ok hFor_ty))
  refine main_pack (TyOKT_lam_mk (by otype) (by otype) (by otype) hγc hD1_ok hb1_ok)
    (TyOKT_lam_mk (by otype) (by otype) (by otype) hγc hD2_ok hb2_conv) hFor_ok ?_
  ointro_c h0
  dsimp only [Γc] at hb_ty hb_p hD_lev hD1_ge hD_refl hus h0 ⊢
  olift_c hb_ty; olift_c hb_p; olift_c hD_lev; olift_c hD1_ge; olift_c hD_refl; olift_c hus
  orw_ [flevelT_lam] at h0
  let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
  have hB1 : Thm env Γ0 (flevelT (B.lift.lift.lift) (S (pair (sub (flevelT (D1.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2))) =ₒ S zero) := by
    orw_ [← hb_ty, h0]
  change Thm env Γ0 (flevelT (B.lift.lift.lift) (S (pair (sub (flevelT (D1.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2))) =ₒ lit 1) at hB1
  dsimp only [Γ0] at hB1
  have hbp := hb_p.mp h0
  have hb_inh := BInhabT_congr (by otype) (by otype) (by otype) (by otype) (fCtxT_cons (by otype) (by otype) (by otype) (by otype)) (Thm.refl (by otype))
    (oconjE1 hbp)
  have hB_prop := bcongr2_ctx (fCtxT_cons (by otype) (by otype) (by otype) (by otype)) (oconjE2 hbp)
  refine cases_zero_succ (by otype : Tm env _ (sub (flevelT (D1.lift.lift.lift) (.bvar 2)) (lit 1))) (by otype) ?_ ?_
  · ointro_c hk0
    olift_c hD_lev; olift_c hD1_ge; olift_c hD_refl; olift_c hb_inh; olift_c hB_prop; olift_c hB1
    have hu1 := otrans (osymm hD_lev) (eq_one_of_ge1_sub0' (by otype) hD1_ge hk0)
    have hElD := bcongr2_ty (osymm tag7_1_zero) (bEl_ty hA
      (BDeriv_sort_zero_of (by otype) (by otype) (by otype) (by otype) hu1 hD_refl))
    orw_ [hk0, ifzT_zero] at hb_inh
    orw_ [hk0, ifzT_zero] at hB_prop
    have hfor := erT_forallE_11 (encA := encExpr A) (by otype : Tm env _ (D1.lift.lift.lift.lift)) (by otype : Tm env _ (B.lift.lift.lift.lift)) (by otype : Tm env _ (.bvar 3)) hk0 (by orw_ [hk0] at hB1; exact hB1)
    have hres := BInhabT_ElT_lam hA (by otype) (by otype) (by otype) Obj.zeroTy le1T_zero hElD hB_prop hb_inh
    have hpi := bpi_prop le1T_zero hElD (bEl_ty hA hB_prop)
    exact oconjI
      (BInhabT_congr (by otype) (by otype) (by otype) (by otype) (Thm.refl (by otype))
        (ElT_congr (encExpr A) (by otype) (by otype) (osymm hfor)) hres)
      (bcongr2_tmt (osymm hfor) (osymm hfor) (Thm.refl (litTy 1)) hpi)
  · ointro_c; ointro_c hkS
    olift_c hD_refl; olift_c hus; olift_c hb_inh; olift_c hB_prop; olift_c hB1
    orw_ [hkS, ifzT_succ] at hb_inh
    orw_ [hkS, ifzT_succ] at hB_prop
    have hfor := erT_forallE_21' (encA := encExpr A) hkS hB1
    orw_ [hkS] at hfor
    have hres := BInhabT_ElT_lam hA (by otype) (by otype) (by otype) (by otype) hus hD_refl hB_prop hb_inh
    have hpi := bpi_prop hus hD_refl (bEl_ty hA hB_prop)
    exact oconjI
      (BInhabT_congr (by otype) (by otype) (by otype) (by otype) (Thm.refl (by otype))
        (ElT_congr (encExpr A) (by otype) (by otype) (osymm hfor)) hres)
      (bcongr2_tmt (osymm hfor) (osymm hfor) (Thm.refl (litTy 1)) hpi)

private theorem main_forallEDF {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) (hAc : A.ClosedN 0)
    {Δ : List VExpr} {g u v D1 D2 B1 B2 : VExpr}
    (hg : Tm env Δ g) (hu : Tm env Δ u) (hv : Tm env Δ v) (hD1 : Tm env Δ D1) (hD2 : Tm env Δ D2)
    (hB1 : Tm env Δ B1) (hB2 : Tm env Δ B2)
    (hlu : Thm env Δ (le1T u =ₒ zero)) (hlv : Thm env Δ (le1T v =ₒ zero))
    (hdD : Thm env Δ (BDeriv clT g D1 D2 (tagT 7 1 u)))
    (hdB : Thm env Δ (BDeriv clT (S (pair D1 g)) B1 B2 (tagT 7 1 v)))
    (ihD : Thm env Δ (mainP (encExpr A) g D1 D2 (tagT 7 1 u)))
    (ihB : Thm env Δ (mainP (encExpr A) (S (pair D1 g)) B1 B2 (tagT 7 1 v))) :
    Thm env Δ (mainP (encExpr A) g (tagT 7 5 (pair D1 B1)) (tagT 7 5 (pair D2 B2)) (tagT 7 1 (tagT 4 3 (pair u v)))) := by
  unfold mainP; ointro_c; ointro_c hwf
  olift_c hlu; olift_c hlv; olift_c hdD; olift_c hdB; olift_c ihD; olift_c ihB
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hwf
  have hγc : Tm env Γc (.bvar 1) := by otype
  obtain ⟨hD1_ok, hD2_ok, _, _⟩ := main_split (by otype) hγc (by otype) (by otype) (by otype) ihD hwf
  have hD1s := Thm.conjE1 (by otype) (by otype) (bdefeq_sorts_ok_obj (by otype) (by otype) (by otype) (by otype) hdD (wf_sorts hwf))
  obtain ⟨hD_eq, hD_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) hγc hdD (wf_sorts hwf) (wf_fl hwf)
  orw_ [flevelT_sort_eq_succ (by otype) hγc hlu] at hD_ty
  have hD_lev := (succ_inj (by otype) (by otype)).mp hD_ty
  have hD1_ge : Thm env Γc (lit 1 ≤ₒ flevelT (D1.lift.lift) (.bvar 1)) := by
    orw_ [hD_lev]; exact levT_ge1_of_le1'' (by otype) hlu
  have hD_er := bcongr2_ty (erT_sort (encA := encExpr A) (by otype) hγc)
    (BDeriv.erCtx_to_fCtx hAc (by otype) hγc (by otype) (by otype) (by otype) (wf_len hwf)
      (er_sound_obj hA (by otype) hγc (by otype) (by otype) (by otype) hdD (wf_sorts hwf) (wf_fl hwf) hD1_ge))
  have hD_refl := btrans2 hD_er (bsymm2 hD_er)
  have hDprop : Thm env Γc (sub (flevelT (D1.lift.lift) (.bvar 1)) (lit 1) =ₒ zero →ₒ
      BDeriv natT (fCtxT (encExpr A) (g.lift.lift) (.bvar 1)) (erT (encExpr A) (D1.lift.lift) (.bvar 1)) (erT (encExpr A) (D1.lift.lift) (.bvar 1)) (lit 1)) := by
    ointro_c h0; dsimp only [Γc] at hD_lev hD1_ge hD_refl ⊢; olift_c hD_lev; olift_c hD1_ge; olift_c hD_refl
    have hu1 := otrans (osymm hD_lev) (eq_one_of_ge1_sub0' (by otype) hD1_ge h0)
    exact BDeriv_sort_zero_of (by otype) (by otype) (by otype) (by otype) hu1 hD_refl
  have hwf' := FCtxWF2T_cons hAc (by otype) hγc (by otype) hwf hD1_ge hD1s hD1_ok hDprop
  obtain ⟨hB1_ok, hB2_ok, _, _⟩ := main_split (by otype) (by otype) (by otype) (by otype) (by otype) ihB hwf'
  obtain ⟨hB_eq, hB_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype)
    (by otype : Tm env Γc (S (pair (sub (flevelT (D1.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1)))) hdB (wf_sorts hwf') (wf_fl hwf')
  orw_ [flevelT_sort_eq_succ (by otype) (by otype) hlv] at hB_ty
  have hB_lev := (succ_inj (by otype) (by otype)).mp hB_ty
  have hB1_ge : Thm env Γc (lit 1 ≤ₒ flevelT (B1.lift.lift) (S (pair (sub (flevelT (D1.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1)))) := by
    orw_ [hB_lev]; exact levT_ge1_of_le1'' (by otype) hlv
  have hB_er := bcongr2_ty (erT_sort (encA := encExpr A) (by otype) (by otype))
    (BDeriv.erCtx_to_fCtx hAc (by otype) (by otype) (by otype) (by otype) (by otype) (wf_len hwf')
      (er_sound_obj hA (by otype) (by otype) (by otype) (by otype) (by otype) hdB (wf_sorts hwf') (wf_fl hwf') hB1_ge))
  have hB1_prop : Thm env Γc (flevelT (B1.lift.lift) (S (pair (sub (flevelT (D1.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1))) =ₒ lit 1 →ₒ
      BDeriv natT (fCtxT (encExpr A) (S (pair (D1.lift.lift) (g.lift.lift))) (S (pair (sub (flevelT (D1.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1))))
        (erT (encExpr A) (B1.lift.lift) (S (pair (sub (flevelT (D1.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1))))
        (erT (encExpr A) (B1.lift.lift) (S (pair (sub (flevelT (D1.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1)))) (lit 1)) := by
    ointro_c h1; dsimp only [Γc] at hB_lev hB_er ⊢; olift_c hB_lev; olift_c hB_er
    have hv1 := otrans (osymm hB_lev) h1
    exact BDeriv_sort_zero_of (by otype) (by otype) (by otype) (by otype) hv1 (btrans2 hB_er (bsymm2 hB_er))
  have hB2_conv : Thm env Γc (TyOKT (encExpr A) (B2.lift.lift) (S (pair (D2.lift.lift) (g.lift.lift)))
      (S (pair (sub (flevelT (D2.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1)))) := by
    orw_ [← hD_eq]
    refine cases_zero_succ (by otype : Tm env Γc (sub (flevelT (D1.lift.lift) (.bvar 1)) (lit 1))) (by otype) ?_ ?_
    · ointro_c hk0
      dsimp only [Γc] at hD_lev hD1_ge hD_er hB2_ok hwf hk0 ⊢
      olift_c hD_lev; olift_c hD1_ge; olift_c hD_er; olift_c hB2_ok; olift_c hwf
      let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) hk0
      have hu1 := otrans (osymm hD_lev) (eq_one_of_ge1_sub0' (by otype) hD1_ge hk0)
      have hElD := BDeriv_ElT_defeq hA (by otype) (by otype) (by otype)
        (BDeriv_sort_zero_of (by otype) (by otype) (by otype) (by otype) hu1 hD_er)
      have he1 : Thm env Γ0 (ElT (encExpr A) (erT (encExpr A) (D1.lift.lift.lift) (.bvar 2)) =ₒ
          ifzT (sub (flevelT (D1.lift.lift.lift) (.bvar 2)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D1.lift.lift.lift) (.bvar 2))) (erT (encExpr A) (D1.lift.lift.lift) (.bvar 2))) := by
        orw_ [hk0, ifzT_zero]
      have he2 : Thm env Γ0 (ElT (encExpr A) (erT (encExpr A) (D2.lift.lift.lift) (.bvar 2)) =ₒ
          ifzT (sub (flevelT (D1.lift.lift.lift) (.bvar 2)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D2.lift.lift.lift) (.bvar 2))) (erT (encExpr A) (D2.lift.lift.lift) (.bvar 2))) := by
        orw_ [hk0, ifzT_zero]
      have hXeq := bcongr2_tmt he1 he2 (osymm tag7_1_zero) hElD
      exact TyOKT_ctx_conv_zero hAc (by otype) (by otype) (by otype) (by otype) Obj.zeroTy (by otype) (by otype) (wf_len hwf) hXeq hB2_ok
    · ointro_c; ointro_c hkS
      dsimp only [Γc] at hD_er hB2_ok hwf hkS ⊢
      olift_c hD_er; olift_c hB2_ok; olift_c hwf
      let ΓS := (fun {Γ} (_ : Thm env Γ _) => Γ) hkS
      have he1 : Thm env ΓS (erT (encExpr A) (D1.lift.lift.lift.lift) (.bvar 3) =ₒ
          ifzT (sub (flevelT (D1.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D1.lift.lift.lift.lift) (.bvar 3))) (erT (encExpr A) (D1.lift.lift.lift.lift) (.bvar 3))) := by
        orw_ [hkS, ifzT_succ]
      have he2 : Thm env ΓS (erT (encExpr A) (D2.lift.lift.lift.lift) (.bvar 3) =ₒ
          ifzT (sub (flevelT (D1.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D2.lift.lift.lift.lift) (.bvar 3))) (erT (encExpr A) (D2.lift.lift.lift.lift) (.bvar 3))) := by
        orw_ [hkS, ifzT_succ]
      have hXeq := bcongr2_tmt he1 he2 (Thm.refl (by otype : Tm env ΓS (tagT 7 1 (u.lift.lift.lift.lift)))) hD_er
      exact TyOKT_ctx_conv_zero hAc (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (wf_len hwf) hXeq hB2_ok
  have hB2_prop : Thm env Γc (flevelT (B2.lift.lift) (S (pair (sub (flevelT (D2.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1))) =ₒ lit 1 →ₒ
      BDeriv natT (fCtxT (encExpr A) (S (pair (D2.lift.lift) (g.lift.lift))) (S (pair (sub (flevelT (D2.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1))))
        (erT (encExpr A) (B2.lift.lift) (S (pair (sub (flevelT (D2.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1))))
        (erT (encExpr A) (B2.lift.lift) (S (pair (sub (flevelT (D2.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1)))) (lit 1)) := by
    ointro_c h1
    dsimp only [Γc] at hD_eq hB_eq hB_lev hD_lev hD1_ge hD_er hB_er h1 ⊢
    olift_c hD_eq; olift_c hB_eq; olift_c hB_lev; olift_c hD_lev; olift_c hD1_ge; olift_c hD_er; olift_c hB_er
    let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) h1
    orw_ [← hD_eq] at h1
    orw_ [← hD_eq]
    have hv1 := otrans (osymm hB_lev) (otrans hB_eq h1)
    have hB2_0 := BDeriv_sort_zero_of (by otype) (by otype) (by otype) (by otype) hv1 (btrans2 (bsymm2 hB_er) hB_er)
    have hctx1 : Thm env Γ1 (fCtxT (encExpr A) (S (pair (D1.lift.lift.lift) (g.lift.lift.lift))) (S (pair (sub (flevelT (D1.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2))) =ₒ
        insCtxT (ifzT (sub (flevelT (D1.lift.lift.lift) (.bvar 2)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D1.lift.lift.lift) (.bvar 2))) (erT (encExpr A) (D1.lift.lift.lift) (.bvar 2)))
          (fCtxT (encExpr A) (g.lift.lift.lift) (.bvar 2)) zero) := by
      orw_ [fCtxT_cons, insCtxT_zero]
    have hB2_0' := bcongr2_ctx hctx1 hB2_0
    refine cases_zero_succ (by otype : Tm env Γ1 (sub (flevelT (D1.lift.lift.lift) (.bvar 2)) (lit 1))) (by otype) ?_ ?_
    · ointro_c hk0; dsimp only [Γ1] at hD_lev hD1_ge hD_er hB2_0' hk0 ⊢
      olift_c hD_lev; olift_c hD1_ge; olift_c hD_er; olift_c hB2_0'
      let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) hk0
      have hu1 := otrans (osymm hD_lev) (eq_one_of_ge1_sub0' (by otype) hD1_ge hk0)
      have hElD := bcongr2_ty (osymm tag7_1_zero) (BDeriv_ElT_defeq hA (by otype) (by otype) (by otype)
        (BDeriv_sort_zero_of (by otype) (by otype) (by otype) (by otype) hu1 hD_er))
      have he1 : Thm env Γ0 (ElT (encExpr A) (erT (encExpr A) (D1.lift.lift.lift.lift) (.bvar 3)) =ₒ
          ifzT (sub (flevelT (D1.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D1.lift.lift.lift.lift) (.bvar 3))) (erT (encExpr A) (D1.lift.lift.lift.lift) (.bvar 3))) := by
        orw_ [hk0, ifzT_zero]
      have he2 : Thm env Γ0 (ElT (encExpr A) (erT (encExpr A) (D2.lift.lift.lift.lift) (.bvar 3)) =ₒ
          ifzT (sub (flevelT (D1.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D2.lift.lift.lift.lift) (.bvar 3))) (erT (encExpr A) (D2.lift.lift.lift.lift) (.bvar 3))) := by
        orw_ [hk0, ifzT_zero]
      have hXeq := bcongr2_tmt he1 he2 (Thm.refl (by otype : Tm env Γ0 (tagT 7 1 zero))) hElD
      have hcv := bctx_conv0 hXeq hB2_0'
      have hctx2 : Thm env Γ0 (insCtxT (ifzT (sub (flevelT (D1.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D2.lift.lift.lift.lift) (.bvar 3))) (erT (encExpr A) (D2.lift.lift.lift.lift) (.bvar 3)))
          (fCtxT (encExpr A) (g.lift.lift.lift.lift) (.bvar 3)) zero =ₒ
          fCtxT (encExpr A) (S (pair (D2.lift.lift.lift.lift) (g.lift.lift.lift.lift))) (S (pair (sub (flevelT (D1.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (.bvar 3)))) := by
        orw_ [insCtxT_zero, fCtxT_cons]
      exact bcongr2_ctx hctx2 hcv
    · ointro_c; ointro_c hkS; dsimp only [Γ1] at hD_er hB2_0' hkS ⊢
      olift_c hD_er; olift_c hB2_0'
      let ΓS := (fun {Γ} (_ : Thm env Γ _) => Γ) hkS
      have he1 : Thm env ΓS (erT (encExpr A) (D1.lift.lift.lift.lift.lift) (.bvar 4) =ₒ
          ifzT (sub (flevelT (D1.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D1.lift.lift.lift.lift.lift) (.bvar 4))) (erT (encExpr A) (D1.lift.lift.lift.lift.lift) (.bvar 4))) := by
        orw_ [hkS, ifzT_succ]
      have he2 : Thm env ΓS (erT (encExpr A) (D2.lift.lift.lift.lift.lift) (.bvar 4) =ₒ
          ifzT (sub (flevelT (D1.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D2.lift.lift.lift.lift.lift) (.bvar 4))) (erT (encExpr A) (D2.lift.lift.lift.lift.lift) (.bvar 4))) := by
        orw_ [hkS, ifzT_succ]
      have hXeq := bcongr2_tmt he1 he2 (Thm.refl (by otype : Tm env ΓS (tagT 7 1 (u.lift.lift.lift.lift.lift)))) hD_er
      have hcv := bctx_conv0 hXeq hB2_0'
      have hctx2 : Thm env ΓS (insCtxT (ifzT (sub (flevelT (D1.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D2.lift.lift.lift.lift.lift) (.bvar 4))) (erT (encExpr A) (D2.lift.lift.lift.lift.lift) (.bvar 4)))
          (fCtxT (encExpr A) (g.lift.lift.lift.lift.lift) (.bvar 4)) zero =ₒ
          fCtxT (encExpr A) (S (pair (D2.lift.lift.lift.lift.lift) (g.lift.lift.lift.lift.lift))) (S (pair (sub (flevelT (D1.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4)))) := by
        orw_ [insCtxT_zero, fCtxT_cons]
      exact bcongr2_ctx hctx2 hcv
  have hok1 := TyOKT_forallE_intro hD1_ok hB1_ok hB1_prop
  have hok2 := TyOKT_forallE_intro hD2_ok hB2_conv hB2_prop
  refine main_pack hok1 hok2 (TyOKT_sort (by otype) (by otype) hγc) ?_
  ointro_c h0; dsimp only [Γc] at hB1_ge ⊢; olift_c hB1_ge
  orw_ [flevelT_forallE] at h0; orw_ [h0] at hB1_ge
  exact Thm.exfalso (not_lt_zero Obj.zeroTy hB1_ge) (by otype)

private theorem main_defeqDF {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) (hAc : A.ClosedN 0)
    {Δ : List VExpr} {g u T1 T2 e1 e2 : VExpr}
    (hg : Tm env Δ g) (hu : Tm env Δ u) (hT1 : Tm env Δ T1) (hT2 : Tm env Δ T2)
    (he1 : Tm env Δ e1) (he2 : Tm env Δ e2)
    (hdT : Thm env Δ (BDeriv clT g T1 T2 (tagT 7 1 u)))
    (hde : Thm env Δ (BDeriv clT g e1 e2 T1))
    (ihT : Thm env Δ (mainP (encExpr A) g T1 T2 (tagT 7 1 u)))
    (ihe : Thm env Δ (mainP (encExpr A) g e1 e2 T1)) :
    Thm env Δ (mainP (encExpr A) g e1 e2 T2) := by
  unfold mainP; ointro_c; ointro_c hwf
  olift_c hdT; olift_c hde; olift_c ihT; olift_c ihe
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hwf
  have hγc : Tm env Γc (.bvar 1) := by otype
  obtain ⟨_, hT2_ok, _, _⟩ := main_split (by otype) hγc (by otype) (by otype) (by otype) ihT hwf
  obtain ⟨he1_ok, he2_ok, _, he_p⟩ := main_split (by otype) hγc (by otype) (by otype) (by otype) ihe hwf
  refine main_pack he1_ok he2_ok hT2_ok ?_
  ointro_c h0
  dsimp only [Γc] at hwf hdT hde he_p h0 ⊢
  olift_c hwf; olift_c hdT; olift_c hde; olift_c he_p
  let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
  have hep := he_p.mp h0
  have he_inh := Thm.conjE1 (by otype) (by otype) hep
  have hus := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
    (bdefeq_sorts_ok_obj (by otype) (by otype) (by otype) (by otype) hdT (wf_sorts hwf)))
  orw_ [sortsOKT_sort] at hus
  obtain ⟨_, he_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γ0 (.bvar 2)) hde (wf_sorts hwf) (wf_fl hwf)
  obtain ⟨_, hT_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γ0 (.bvar 2)) hdT (wf_sorts hwf) (wf_fl hwf)
  orw_ [h0] at he_ty
  orw_ [flevelT_sort_eq_succ (by otype) (by otype) hus] at hT_ty
  have hu1 := otrans (osymm ((succ_inj (by otype) (by otype)).mp hT_ty)) (osymm he_ty)
  have hT1_ge : Thm env Γ0 (lit 1 ≤ₒ flevelT (T1.lift.lift.lift) (.bvar 2)) := by orw_ [← he_ty]; exact le_refl (litTy 1)
  have hT_er := bcongr2_ty (erT_sort (encA := encExpr A) (by otype) (by otype))
    (BDeriv.erCtx_to_fCtx hAc (by otype) (by otype) (by otype) (by otype) (by otype) (wf_len hwf)
      (er_sound_obj hA (by otype) (by otype) (by otype) (by otype) (by otype) hdT (wf_sorts hwf) (wf_fl hwf) hT1_ge))
  have hT0 := BDeriv_sort_zero_of (by otype) (by otype) (by otype) (by otype) hu1 hT_er
  have hEl_eq := bcongr2_ty (osymm tag7_1_zero) (BDeriv_ElT_defeq hA (by otype) (by otype) (by otype) hT0)
  exact Thm.conjI (by otype) (by otype) (BInhabT_defeq (by otype) Obj.zeroTy (by otype) (by otype) hEl_eq he_inh)
    (btrans2 (bsymm2 hT0) hT0)

private theorem main_beta {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) (hAc : A.ClosedN 0)
    {Δ : List VExpr} {g D b B a : VExpr}
    (hg : Tm env Δ g) (hD : Tm env Δ D) (hb : Tm env Δ b) (hB : Tm env Δ B) (ha : Tm env Δ a)
    (_hdb : Thm env Δ (BDeriv clT (S (pair D g)) b b B))
    (hda : Thm env Δ (BDeriv clT g a a D))
    (ihb : Thm env Δ (mainP (encExpr A) (S (pair D g)) b b B))
    (iha : Thm env Δ (mainP (encExpr A) g a a D)) :
    Thm env Δ (mainP (encExpr A) g (tagT 7 3 (pair (tagT 7 4 (pair D b)) a)) (instT b a zero) (instT B a zero)) := by
  unfold mainP; ointro_c; ointro_c hwf
  olift_c hda; olift_c ihb; olift_c iha
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hwf
  have hγc : Tm env Γc (.bvar 1) := by otype
  obtain ⟨ha_ok, _, hD_ok, ha_p⟩ := main_split (by otype) hγc (by otype) (by otype) (by otype) iha hwf
  have hDs := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
    (bdefeq_sorts_ok_obj (by otype) (by otype) (by otype) (by otype) hda (wf_sorts hwf)))
  obtain ⟨_, ha_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) hγc hda (wf_sorts hwf) (wf_fl hwf)
  have hD_ge : Thm env Γc (lit 1 ≤ₒ flevelT (D.lift.lift) (.bvar 1)) := by
    orw_ [← ha_ty]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
  have ha_sub : Thm env Γc (flevelT (a.lift.lift) (.bvar 1) =ₒ sub (flevelT (D.lift.lift) (.bvar 1)) (lit 1)) := by
    orw_ [← ha_ty, sub_one_succ]
  have hDprop : Thm env Γc (sub (flevelT (D.lift.lift) (.bvar 1)) (lit 1) =ₒ zero →ₒ
      BDeriv natT (fCtxT (encExpr A) (g.lift.lift) (.bvar 1)) (erT (encExpr A) (D.lift.lift) (.bvar 1)) (erT (encExpr A) (D.lift.lift) (.bvar 1)) (lit 1)) := by
    ointro_c h0; dsimp only [Γc] at ha_sub ha_p ⊢; olift_c ha_sub; olift_c ha_p
    exact Thm.conjE2 (by otype) (by otype) (ha_p.mp (otrans ha_sub h0))
  have hwf' := FCtxWF2T_cons hAc (by otype) hγc (by otype) hwf hD_ge hDs hD_ok hDprop
  obtain ⟨hb_ok, _, hB_ok, hb_p⟩ := main_split (by otype) (by otype) (by otype) (by otype) (by otype) ihb hwf'
  -- Produce `ea` witness (identical to `appDF`):
  let kD := sub (flevelT (D.lift.lift) (.bvar 1)) (lit 1)
  have hea_ex : Thm env Γc (ex (
      ((kD.lift =ₒ zero ∧ₒ flevelT (a.lift.lift.lift) (.bvar 2) =ₒ zero) ∨ₒ
        ex (kD.lift.lift =ₒ S (.bvar 0) ∧ₒ flevelT (a.lift.lift.lift.lift) (.bvar 3) =ₒ S (.bvar 0) ∧ₒ
          .bvar 1 =ₒ erT (encExpr A) (a.lift.lift.lift.lift) (.bvar 3))) ∧ₒ
      BDeriv natT (fCtxT (encExpr A) (g.lift.lift.lift) (.bvar 2)) (.bvar 0) (.bvar 0)
        (ifzT kD.lift (ElT (encExpr A) (erT (encExpr A) (D.lift.lift.lift) (.bvar 2))) (erT (encExpr A) (D.lift.lift.lift) (.bvar 2))))) := by
    refine cases_zero_succ (by otype : Tm env Γc kD) (by otype) ?_ ?_
    · ointro_c hk0
      dsimp only [Γc, kD] at ha_sub ha_p hk0 ⊢
      onorm_c at hk0 ⊢
      olift_c ha_sub; olift_c ha_p
      have ha0 := otrans ha_sub hk0
      have hinh := Thm.conjE1 (by otype) (by otype) (ha_p.mp ha0)
      unfold BInhabT at hinh
      refine Thm.exEHT (by otype) (by otype) hinh fun _ hdb' => ?_
      onorm_c at hdb' ⊢
      olift_c hk0; olift_c ha0
      let Γd := (fun {Γ} (_ : Thm env Γ _) => Γ) hdb'
      refine Thm.exI (by otype) (by otype : Tm env Γd (.bvar 1)) ?_
      onorm_c
      have hty_eq : Thm env Γd (ElT (encExpr A) (erT (encExpr A) (D.lift.lift.lift.lift.lift) (.bvar 4)) =ₒ
          ifzT (sub (flevelT (D.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D.lift.lift.lift.lift.lift) (.bvar 4))) (erT (encExpr A) (D.lift.lift.lift.lift.lift) (.bvar 4))) := by
        orw_ [hk0, ifzT_zero]
      exact oconjI (Thm.disjI1 (by otype) (by otype) (oconjI hk0 ha0)) (bcongr2_ty hty_eq hdb')
    · ointro_c; ointro_c hkS
      dsimp only [Γc, kD] at ha_sub hda hwf hkS ⊢
      onorm_c at hkS ⊢
      olift_c ha_sub; olift_c hda; olift_c hwf
      let ΓS := (fun {Γ} (_ : Thm env Γ _) => Γ) hkS
      have haS := otrans ha_sub hkS
      have hge_a : Thm env ΓS (lit 1 ≤ₒ flevelT (a.lift.lift.lift.lift) (.bvar 3)) := by
        orw_ [haS]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
      have hea_er := BDeriv.erCtx_to_fCtx hAc (by otype) (by otype : Tm env ΓS (.bvar 3)) (by otype) (by otype) (by otype) (wf_len hwf)
        (er_sound_obj hA (by otype) (by otype : Tm env ΓS (.bvar 3)) (by otype) (by otype) (by otype) hda (wf_sorts hwf) (wf_fl hwf) hge_a)
      have hea_refl := btrans2 hea_er (bsymm2 hea_er)
      refine Thm.exI (by otype) (by otype : Tm env ΓS (erT (encExpr A) (a.lift.lift.lift.lift) (.bvar 3))) ?_
      onorm_c
      have hty_eq : Thm env ΓS (erT (encExpr A) (D.lift.lift.lift.lift) (.bvar 3) =ₒ
          ifzT (sub (flevelT (D.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (ElT (encExpr A) (erT (encExpr A) (D.lift.lift.lift.lift) (.bvar 3))) (erT (encExpr A) (D.lift.lift.lift.lift) (.bvar 3))) := by
        orw_ [hkS, ifzT_succ]
      refine oconjI (Thm.disjI2 (by otype) (by otype) (Thm.exI (by otype) (by otype : Tm env ΓS (.bvar 1)) ?_)) (bcongr2_ty hty_eq hea_refl)
      onorm_c
      exact oconjI hkS (oconjI haS (Thm.refl (by otype : Tm env ΓS (erT (encExpr A) (a.lift.lift.lift.lift) (.bvar 3)))))
  refine Thm.exEHT (by otype) (by otype) hea_ex fun _ hea_pair => ?_
  dsimp only [Γc, kD] at hwf hD_ok hb_ok hB_ok ha_ok hb_p hea_pair ⊢
  onorm_c at hea_pair ⊢
  olift_c hwf; olift_c hD_ok; olift_c hb_ok; olift_c hB_ok; olift_c ha_ok; olift_c hb_p
  let Γe := (fun {Γ} (_ : Thm env Γ _) => Γ) hea_pair
  have hea_spec := Thm.conjE1 (by otype) (by otype) hea_pair
  have hea_ty := Thm.conjE2 (by otype) (by otype) hea_pair
  let kDe := sub (flevelT (D.lift.lift.lift.lift) (.bvar 3)) (lit 1)
  have hea_spec' : Thm env Γe ((kDe =ₒ zero ∧ₒ flevelT (a.lift.lift.lift.lift) (.bvar 3) =ₒ zero) ∨ₒ
      (∃ₒ k', kDe.lift =ₒ S k' ∧ₒ flevelT (a.lift.lift.lift.lift).lift (.bvar 3 : VExpr).lift =ₒ S k' ∧ₒ
        (.bvar 1 : VExpr).lift =ₒ erT (encExpr A) (a.lift.lift.lift.lift).lift (.bvar 3 : VExpr).lift)) :=
    hea_spec.cast (by simp only [kDe, VExpr_lift_nr, obj_simp])
  have hba_ok := TyOKT_inst_zero hAc (by otype : Tm env Γe (b.lift.lift.lift.lift)) (by otype : Tm env Γe (D.lift.lift.lift.lift))
    (by otype : Tm env Γe kDe) (by otype : Tm env Γe (a.lift.lift.lift.lift)) (by otype : Tm env Γe (.bvar 1))
    (by otype : Tm env Γe (g.lift.lift.lift.lift)) (by otype : Tm env Γe (.bvar 3)) (wf_len hwf) hea_spec' ha_ok hea_ty hb_ok
  have hBa_ok := TyOKT_inst_zero hAc (by otype : Tm env Γe (B.lift.lift.lift.lift)) (by otype : Tm env Γe (D.lift.lift.lift.lift))
    (by otype : Tm env Γe kDe) (by otype : Tm env Γe (a.lift.lift.lift.lift)) (by otype : Tm env Γe (.bvar 1))
    (by otype : Tm env Γe (g.lift.lift.lift.lift)) (by otype : Tm env Γe (.bvar 3)) (wf_len hwf) hea_spec' ha_ok hea_ty hB_ok
  refine main_pack
    (tyOK_app (tyOK_lam hD_ok hb_ok) ha_ok)
    hba_ok hBa_ok ?_
  ointro_c h0
  olift_c hb_p; olift_c hea_spec; olift_c hea_ty
  orw_ [flevelT_app, flevelT_lam] at h0
  let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
  have hbp := hb_p.mp h0
  have hb_inh := BInhabT_congr (by otype) (by otype) (by otype) (by otype) (fCtxT_cons (by otype) (by otype) (by otype) (by otype)) (Thm.refl (by otype))
    (oconjE1 hbp)
  have hB_prop := bcongr2_ctx (fCtxT_cons (by otype) (by otype) (by otype) (by otype)) (oconjE2 hbp)
  have her_eq : Thm env Γ0 (instT (erT (encExpr A) (B.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4)))) (.bvar 2) zero =ₒ
      erT (encExpr A) (instT (B.lift.lift.lift.lift.lift) (a.lift.lift.lift.lift.lift) zero) (.bvar 4)) := by
    refine Thm.disjEH (by otype) (by otype) (by otype) hea_spec
      (fun hc => by
        onorm_c at hc ⊢
        let Γc' := (fun {Γ} (_ : Thm env Γ _) => Γ) hc
        have hk0 := oconjE1 hc
        have ha0 := oconjE2 hc
        have hcomm := erT_inst_zero hAc (by otype : Tm env Γc' (B.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γc' (a.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γc' (.bvar 5))
        have hir := (erT_inst_zero_irrel (env := env) hAc).weak0 (Γ := Γc')
        have sir := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE hir (by otype : Tm env Γc' (B.lift.lift.lift.lift.lift.lift)))
          (by otype : Tm env Γc' (.bvar 3))) (by otype : Tm env Γc' (erT (encExpr A) (a.lift.lift.lift.lift.lift.lift) (.bvar 5)))) Obj.zeroTy)
          (by otype : Tm env Γc' (S (pair zero (.bvar 5))))
        onorm_c at sir
        orw_ [ha0] at hcomm
        orw_ [hk0]
        exact otrans (sir.mp (nthLvlT_zero_cons Obj.zeroTy (by otype : Tm env Γc' (.bvar 5)))) (osymm hcomm))
      (fun hex => by
        onorm_c at hex ⊢
        refine Thm.exEHT (by otype) (by otype) hex fun _ hw => ?_
        onorm_c at hw ⊢
        let Γw := (fun {Γ} (_ : Thm env Γ _) => Γ) hw
        have h1 := oconjE1 hw
        have h23 := oconjE2 hw
        have h2 := oconjE1 h23
        have h3 := oconjE2 h23
        have hcomm := erT_inst_zero hAc (by otype : Tm env Γw (B.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γw (a.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γw (.bvar 7))
        orw_ [h3, otrans h1 (osymm h2)]
        exact osymm hcomm)
  dsimp only [Γ0] at her_eq
  have hBa_prop := bcongr2_tmt her_eq her_eq (inst0_lit1 (by otype)) (binst0_2 hB_prop hea_ty)
  unfold BInhabT at hb_inh
  refine Thm.exEHT (by otype) (by otype) hb_inh fun _ heb => ?_
  onorm_c at heb ⊢
  olift_c hea_ty; olift_c her_eq; olift_c hBa_prop
  let Γb := (fun {Γ} (_ : Thm env Γ _) => Γ) heb
  have hsub := binst0_2 heb hea_ty
  have hsub_eq : Thm env Γb (instT (ElT (encExpr A) (erT (encExpr A) (B.lift.lift.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift.lift.lift) (.bvar 6)) (lit 1)) (.bvar 6))))) (.bvar 4) zero =ₒ
      ElT (encExpr A) (erT (encExpr A) (instT (B.lift.lift.lift.lift.lift.lift.lift) (a.lift.lift.lift.lift.lift.lift.lift) zero) (.bvar 6))) := by
    orw_ [instT_ElT hAc, her_eq]
  have hsub' := bcongr2_ty hsub_eq hsub
  exact oconjI (binhab_intro hsub') hBa_prop

private theorem main_extra {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {Δ : List VExpr} {c g e1 e2 B : VExpr}
    (hc : Tm env Δ c) (hg : Tm env Δ g) (he1 : Tm env Δ e1) (he2 : Tm env Δ e2) (hB : Tm env Δ B)
    (htag : Thm env Δ (mod 16 c =ₒ lit 12)) (hcert : Thm env Δ (certT clT (fun _ => true) c =ₒ zero))
    (hleaf : Thm env Δ (leafT c =ₒ zero)) (hj : Thm env Δ (jT c =ₒ judgT g e1 e2 B)) :
    Thm env Δ (mainP (encExpr A) g e1 e2 B) := by
  refine cl_extra_elim hc hg he1 he2 hB (mainP_ty (encExpr A) hg he1 he2 hB) htag hcert hleaf hj
    -- iotaSucc
    (fun Δ' k u hu hle1 he1' he2' hB' _ wkT _ => by
      have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hB := wkT hB
      rw [mainP_liftN]; unfold mainP; ointro_c; ointro_c hwf
      olift_c hle1; olift_c he1'; olift_c he2'; olift_c hB'
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hwf
      obtain ⟨hoks, hprf⟩ := iotaSuccT_friedman_obj hA (by otype : Tm env Γc (u.lift.lift))
        (by otype : Tm env Γc ((g.liftN k 0).lift.lift)) (by otype : Tm env Γc (.bvar 1)) (wf_len hwf) hle1
      have hokL := Thm.conjE1 (by otype) (by otype) hoks
      have hokR := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hoks)
      have hokT := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hoks)
      refine main_pack (by orw_ [he1']; exact hokL) (by orw_ [he2']; exact hokR) (by orw_ [hB']; exact hokT) ?_
      ointro_c h0; dsimp only [Γc] at he1' hB' hle1 hprf ⊢; olift_c he1'; olift_c hB'; olift_c hle1; olift_c hprf
      obtain ⟨hflL, _, _⟩ := flevelT_iotaSuccT (by otype : Tm env _ (u.lift.lift.lift)) (by otype : Tm env _ (.bvar 2)) hle1
      orw_ [he1', hflL] at h0
      have hu1 := eq_one_of_ge1_sub0' (by otype) (levT_ge1_of_le1'' (by otype) hle1) h0
      orw_ [hB']; exact hprf.mp hu1)
    -- iotaZero
    (fun Δ' k u hu hle1 he1' he2' hB' _ wkT _ => by
      have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hB := wkT hB
      rw [mainP_liftN]; unfold mainP; ointro_c; ointro_c hwf
      olift_c hle1; olift_c he1'; olift_c he2'; olift_c hB'
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hwf
      obtain ⟨hoks, hprf⟩ := iotaZeroT_friedman_obj hA (by otype : Tm env Γc (u.lift.lift))
        (by otype : Tm env Γc ((g.liftN k 0).lift.lift)) (by otype : Tm env Γc (.bvar 1)) (wf_len hwf) hle1
      have hokL := Thm.conjE1 (by otype) (by otype) hoks
      have hokR := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hoks)
      have hokT := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hoks)
      refine main_pack (by orw_ [he1']; exact hokL) (by orw_ [he2']; exact hokR) (by orw_ [hB']; exact hokT) ?_
      ointro_c h0; dsimp only [Γc] at he1' hB' hle1 hprf ⊢; olift_c he1'; olift_c hB'; olift_c hle1; olift_c hprf
      obtain ⟨hflL, _, _⟩ := flevelT_iotaZeroT (by otype : Tm env _ (u.lift.lift.lift)) (by otype : Tm env _ (.bvar 2)) hle1
      orw_ [he1', hflL] at h0
      have hu1 := eq_one_of_ge1_sub0' (by otype) (levT_ge1_of_le1'' (by otype) hle1) h0
      orw_ [hB']; exact hprf.mp hu1)

private theorem main_bvar {A : VExpr} (hAc : A.ClosedN 0)
    {Δ : List VExpr} {g i B : VExpr}
    (hg : Tm env Δ g) (hi : Tm env Δ i) (hB : Tm env Δ B)
    (hlk : Thm env Δ (lookT g i =ₒ S B)) :
    Thm env Δ (mainP (encExpr A) g (tagT 7 0 i) (tagT 7 0 i) B) := by
  unfold mainP; ointro_c; olift_c hlk; ointro_c hwf; olift_c hlk
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hwf
  have hokB := wf_tyok hwf hlk
  have hbv : Thm env Γc (TyOKT (encExpr A) (add (mul (lit 7) (i.lift.lift)) zero) (g.lift.lift) (.bvar 1)) := by
    have h := TyOKT_bvar (encA := encExpr A) (by otype : Tm env Γc (i.lift.lift)) (by otype : Tm env Γc (g.lift.lift)) (by otype : Tm env Γc (.bvar 1))
    simp only [tagT, lit_zero] at h
    exact h
  refine main_pack hbv hbv hokB ?_
  ointro_c h0
  olift_c hwf; olift_c hlk
  let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
  have hfl := flevelT_bvar (by otype : Tm env Γ0 (i.lift.lift.lift)) (by otype : Tm env Γ0 (.bvar 2))
  simp only [tagT, lit_zero] at hfl
  have h0' : Thm env Γ0 (nthLvlT (i.lift.lift.lift) (.bvar 2) =ₒ zero) := otrans (osymm hfl) h0
  have hpropB := wf_prop hwf hlk h0'
  have hlf := (lookT_fCtxT (env := env) hAc).weak0 (Γ := Γ0)
  have slf := Thm.allE (Thm.allE (Thm.allE (Thm.allE hlf
    (by otype : Tm env Γ0 (liftN 1 (liftN 1 (liftN 1 i)))))
    (by otype : Tm env Γ0 (liftN 1 (liftN 1 (liftN 1 g)))))
    (by otype : Tm env Γ0 (.bvar 2)))
    (by otype : Tm env Γ0 (liftN 1 (liftN 1 (liftN 1 B))))
  simp only [obj_simp] at slf
  have hlkf := (slf.mp (wf_len hwf)).mp hlk
  orw_ [h0', ifzT_zero] at hlkf
  exact oconjI (binhab_intro (bbvar2 hlkf)) hpropB

private theorem main_eta {A : VExpr} (hAc : A.ClosedN 0)
    {Δ : List VExpr} {g e D B : VExpr}
    (hg : Tm env Δ g) (he : Tm env Δ e) (hD : Tm env Δ D) (hB : Tm env Δ B)
    (ihe : Thm env Δ (mainP (encExpr A) g e e (tagT 7 5 (pair D B)))) :
    Thm env Δ (mainP (encExpr A) g (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))) e (tagT 7 5 (pair D B))) := by
  unfold mainP; ointro_c; ointro_c hwf
  olift_c ihe
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hwf
  have hγc : Tm env Γc (.bvar 1) := by otype
  obtain ⟨he_ok, _, hFor_ok, he_p⟩ := main_split (by otype) hγc (by otype) (by otype) (by otype) ihe hwf
  have hD_ok := (TyOKT_forallE_elim hFor_ok).1
  have hl_ok := TyOKT_lift1_zero hAc (by otype : Tm env Γc (e.lift.lift)) (by otype : Tm env Γc (D.lift.lift))
    (by otype : Tm env Γc (sub (flevelT (D.lift.lift) (.bvar 1)) (lit 1))) (by otype : Tm env Γc (g.lift.lift)) hγc (wf_len hwf) he_ok
  have hb0_ok := TyOKT_zero_bvar (encA := encExpr A) (by otype : Tm env Γc (S (pair (D.lift.lift) (g.lift.lift))))
    (by otype : Tm env Γc (S (pair (sub (flevelT (D.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1))))
  refine main_pack (tyOK_lam hD_ok (tyOK_app hl_ok hb0_ok)) he_ok hFor_ok ?_
  ointro_c h0; dsimp only [Γc] at he_p ⊢; olift_c he_p
  orw_ [flevelT_lam, flevelT_app, flevelT_lift1_zero] at h0
  exact he_p.mp h0

set_option maxHeartbeats 400000 in
/-- **Theorem B (`friedman_main_obj`)**: inside any `ObjEnv env` (in particular `bounded natEnv`),
every bounded `clT`-derivation `BDeriv clT g e1 e2 T` under a well-formed `(g, γ)` satisfies
`TyOKT` and (whenever `flevelT e1 γ = 0`) inhabits `ElT (encExpr A) (erT (encExpr A) T γ)`
with `erT (encExpr A) T γ : Prop` inside `BDeriv natT (fCtxT (encExpr A) g γ)`.
Purely syntactic (`ZFSet`-free, constructive object-level output). -/
theorem friedman_main_obj {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {g γ e1 e2 T : VExpr}
    (hg : Tm env Γ g) (hγ : Tm env Γ γ) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hT : Tm env Γ T)
    (hd : Thm env Γ (BDeriv clT g e1 e2 T))
    (hwf : Thm env Γ (FCtxWF2T (encExpr A) g γ)) :
    Thm env Γ (TyOKT (encExpr A) e1 g γ) ∧
    Thm env Γ (TyOKT (encExpr A) e2 g γ) ∧
    Thm env Γ (TyOKT (encExpr A) T g γ) ∧
    Thm env Γ (flevelT e1 γ =ₒ zero →ₒ
      BInhabT (fCtxT (encExpr A) g γ) (ElT (encExpr A) (erT (encExpr A) T γ)) ∧ₒ
      BDeriv natT (fCtxT (encExpr A) g γ) (erT (encExpr A) T γ) (erT (encExpr A) T γ) (lit 1)) := by
  have hAc : A.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have hP := BDeriv.ind (mainP (encExpr A)) (fun hg he1 he2 hT => mainP_ty (encExpr A) hg he1 he2 hT)
    (mainP_liftN (encExpr A)) (mainP_inst (encExpr A))
    -- 0: bvar
    (fun hg hi hB hlk => main_bvar hAc hg hi hB hlk)
    -- 1: symm
    (fun {Δ g e1 e2 B} hg he1 he2 hB hd ih => by
      unfold mainP; ointro_c; ointro_c hwf
      olift_c hd; olift_c ih
      obtain ⟨h1, h2, hB', hp⟩ := main_split (by otype) (by otype : Tm env _ (.bvar 1)) (by otype) (by otype) (by otype) ih hwf
      obtain ⟨heq, _⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) (by otype : Tm env _ (.bvar 1)) hd (wf_sorts hwf) (wf_fl hwf)
      refine main_pack h2 h1 hB' ?_
      ointro_c h0; olift_c hp; olift_c heq
      exact hp.mp (otrans heq h0))
    -- 2: trans
    (fun {Δ g e1 e2 e3 B} hg he1 he2 he3 hB _ _ ih1 ih2 => by
      unfold mainP; ointro_c; ointro_c hwf
      olift_c ih1; olift_c ih2
      obtain ⟨h1, _, hB', hp1⟩ := main_split (by otype) (by otype : Tm env _ (.bvar 1)) (by otype) (by otype) (by otype) ih1 hwf
      obtain ⟨_, h3, _, _⟩ := main_split (by otype) (by otype : Tm env _ (.bvar 1)) (by otype) (by otype) (by otype) ih2 hwf
      exact main_pack h1 h3 hB' hp1)
    -- 3: sortDF
    (fun {Δ g l1 l2} hg hl1 hl2 _ _ => by
      unfold mainP; ointro_c; ointro_c _hwf
      refine main_pack (TyOKT_sort (by otype) (by otype) (by otype)) (TyOKT_sort (by otype) (by otype) (by otype)) (TyOKT_sort (by otype) (by otype) (by otype)) ?_
      ointro_c h0
      orw_ [flevelT_sort] at h0
      rw [show lit 2 = S (lit 1) from rfl] at h0
      orw_ [add_succ] at h0
      exact Thm.exfalso ((succ_ne_zero (by otype)).mp h0) (by otype))
    -- 4: constDF
    (fun hc hg he1 he2 hB htag hcert hleaf hj => main_constDF hA hc hg he1 he2 hB htag hcert hleaf hj)
    -- 5: appDF
    (fun hg hD hB hf1 hf2 ha1 ha2 hdf hda ihf iha => main_appDF hA hAc hg hD hB hf1 hf2 ha1 ha2 hdf hda ihf iha)
    -- 6: lamDF
    (fun hg hu hD1 hD2 hb1 hb2 hB hdD hdb ihD ihb => main_lamDF hA hAc hg hu hD1 hD2 hb1 hb2 hB hdD hdb ihD ihb)
    -- 7: forallEDF
    (fun hg hu hv hD1 hD2 hB1 hB2 hlu hlv hdD hdB ihD ihB => main_forallEDF hA hAc hg hu hv hD1 hD2 hB1 hB2 hlu hlv hdD hdB ihD ihB)
    -- 8: defeqDF
    (fun hg hu hT1 hT2 he1 he2 hdT hde ihT ihe => main_defeqDF hA hAc hg hu hT1 hT2 he1 he2 hdT hde ihT ihe)
    -- 9: beta
    (fun hg hD hb hB ha hdb hda ihb iha => main_beta hA hAc hg hD hb hB ha hdb hda ihb iha)
    -- 10: eta
    (fun hg he hD hB _ ihe => main_eta hAc hg he hD hB ihe)
    -- 11: proofIrrel
    (fun {Δ g p h1 h2} hg hp hh1 hh2 _ _ _ ihp ih1 ih2 => by
      unfold mainP; ointro_c; ointro_c hwf
      olift_c ihp; olift_c ih1; olift_c ih2
      obtain ⟨hp_ok, _, _, _⟩ := main_split (by otype) (by otype : Tm env _ (.bvar 1)) (by otype) (by otype) (by otype) ihp hwf
      obtain ⟨h1_ok, _, _, h1_p⟩ := main_split (by otype) (by otype : Tm env _ (.bvar 1)) (by otype) (by otype) (by otype) ih1 hwf
      obtain ⟨h2_ok, _, _, _⟩ := main_split (by otype) (by otype : Tm env _ (.bvar 1)) (by otype) (by otype) (by otype) ih2 hwf
      exact main_pack h1_ok h2_ok hp_ok h1_p)
    -- 12: extra
    (fun hc hg he1 he2 hB htag hcert hleaf hj => main_extra hA hc hg he1 he2 hB htag hcert hleaf hj)
    hg he1 he2 hT hd
  exact main_split hg hγ he1 he2 hT hP hwf

end MainObjProof


end Incomplete.ElimDNE
