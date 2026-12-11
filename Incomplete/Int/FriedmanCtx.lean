module
import all Lean.Level

public import Incomplete.Int.FriedmanCtxCore

/-!
# Context transport and conversion (`erCtx_to_fCtx`, `ctx_conv`, `replaceCtxT`, `ctx_conv_replace`)
-/

@[expose] public section

namespace Incomplete.FriedmanCtx
open Lean4Lean
open Obj hiding tlL
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct FriedmanObj FriedmanEr

section CtxUnfold
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

private theorem ocongr {a b : VExpr} (f : VExpr) (h : Thm env Γ (a =ₒ b))
    (ha : Tm env Γ a := by otype) (hb : Tm env Γ b := by otype)
    (hf : Tm env (nat :: Γ) f := by otype) :
    Thm env Γ (f.inst a 0 =ₒ f.inst b 0) :=
  Thm.congr hf ha hb h

theorem bcongr {T : Tables} {g g' e1 e1' e2 e2' A A' : VExpr}
    (eg : Thm env Γ (g =ₒ g')) (ee1 : Thm env Γ (e1 =ₒ e1'))
    (ee2 : Thm env Γ (e2 =ₒ e2')) (eA : Thm env Γ (A =ₒ A'))
    (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (hg' : Tm env Γ g' := by otype)
    (he1 : Tm env Γ e1 := by otype) (he1' : Tm env Γ e1' := by otype)
    (he2 : Tm env Γ e2 := by otype) (he2' : Tm env Γ e2' := by otype)
    (hA : Tm env Γ A := by otype) (hA' : Tm env Γ A' := by otype) :
    Thm env Γ (BDeriv T g' e1' e2' A') :=
  BDeriv.congr hg hg' he1 he1' he2 he2' hA hA' eg ee1 ee2 eA h

theorem bcongr_ctx {T : Tables} {g g' e1 e2 A : VExpr}
    (eg : Thm env Γ (g =ₒ g')) (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (hg' : Tm env Γ g' := by otype)
    (he1 : Tm env Γ e1 := by otype) (he2 : Tm env Γ e2 := by otype)
    (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv T g' e1 e2 A) :=
  BDeriv.congr hg hg' he1 he1 he2 he2 hA hA eg (Thm.refl he1) (Thm.refl he2) (Thm.refl hA) h

theorem bcongr_ty {T : Tables} {g e1 e2 A A' : VExpr}
    (eA : Thm env Γ (A =ₒ A')) (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (he1 : Tm env Γ e1 := by otype)
    (he2 : Tm env Γ e2 := by otype) (hA : Tm env Γ A := by otype)
    (hA' : Tm env Γ A' := by otype) :
    Thm env Γ (BDeriv T g e1 e2 A') :=
  BDeriv.congr hg hg he1 he1 he2 he2 hA hA' (Thm.refl hg) (Thm.refl he1) (Thm.refl he2) eA h

theorem bweak1 {g e1 e2 A D k : VExpr}
    (hD : Tm env Γ D) (hk : Tm env Γ k)
    (hd : Thm env Γ (BDeriv natT g e1 e2 A))
    (hg : Tm env Γ g := by otype) (he1 : Tm env Γ e1 := by otype)
    (he2 : Tm env Γ e2 := by otype) (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv natT (insCtxT D g k) (liftT (lit 1) e1 k) (liftT (lit 1) e2 k) (liftT (lit 1) A k)) :=
  BDeriv.weak1 natT_consts_closed natT_rules_closed hg he1 he2 hA hD hk hd

theorem binst1 {g e1 e2 A a k : VExpr}
    (ha : Tm env Γ a) (hk : Tm env Γ k)
    (hd : Thm env Γ (BDeriv natT g e1 e2 A))
    (hsub : Thm env Γ (∀ₒ B, lookT g.lift k.lift =ₒ S B →ₒ
      BDeriv natT (delCtxT a.lift g.lift k.lift) (liftT k.lift a.lift zero) (liftT k.lift a.lift zero)
        (instT B a.lift k.lift)))
    (hg : Tm env Γ g := by otype) (he1 : Tm env Γ e1 := by otype)
    (he2 : Tm env Γ e2 := by otype) (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv natT (delCtxT a g k) (instT e1 a k) (instT e2 a k) (instT A a k)) :=
  BDeriv.inst1 natT_consts_closed natT_rules_closed hg he1 he2 hA ha hk hd hsub

theorem bsymm {T : Tables} {g e1 e2 A : VExpr}
    (h : Thm env Γ (BDeriv T g e2 e1 A))
    (hg : Tm env Γ g := by otype) (he1 : Tm env Γ e1 := by otype)
    (he2 : Tm env Γ e2 := by otype) (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv T g e1 e2 A) :=
  BDeriv.symm hg he1 he2 hA h

theorem bbvar {T : Tables} {g i A : VExpr}
    (hlook : Thm env Γ (lookT g i =ₒ S A))
    (hg : Tm env Γ g := by otype) (hi : Tm env Γ i := by otype) (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv T g (tagT 7 0 i) (tagT 7 0 i) A) :=
  BDeriv.bvar hg hi hA hlook

theorem bdefeqDF {T : Tables} {g u A B e1 e2 : VExpr}
    (h1 : Thm env Γ (BDeriv T g A B (tagT 7 1 u)))
    (h2 : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (hu : Tm env Γ u := by otype)
    (hA : Tm env Γ A := by otype) (hB : Tm env Γ B := by otype)
    (he1 : Tm env Γ e1 := by otype) (he2 : Tm env Γ e2 := by otype) :
    Thm env Γ (BDeriv T g e1 e2 B) :=
  BDeriv.defeqDF hg hu hA hB he1 he2 h1 h2

/-- **Transport `BDeriv` from `erCtxT` to `fCtxT`**: any `natT`-derivation between `erT`-translated
terms in `erCtxT g γ` holds verbatim in `fCtxT g γ` whenever `lenListT g = lenListT γ`. -/
theorem BDeriv.erCtx_to_fCtx {A : VExpr} (hAc : A.ClosedN 0) {g γ e1 e2 T : VExpr}
    (hg : Tm env Γ g) (hγ : Tm env Γ γ) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hT : Tm env Γ T)
    (hlen : Thm env Γ (lenListT g =ₒ lenListT γ))
    (hd : Thm env Γ (BDeriv natT (erCtxT (encExpr A) g γ) (erT (encExpr A) e1 γ) (erT (encExpr A) e2 γ) (erT (encExpr A) T γ))) :
    Thm env Γ (BDeriv natT (fCtxT (encExpr A) g γ) (erT (encExpr A) e1 γ) (erT (encExpr A) e2 γ) (erT (encExpr A) T γ)) := by
  have hstep_all : Thm env Γ (∀ₒ m, m ≤ₒ lenListT g.lift →ₒ
      BDeriv natT (mixCtxT (encExpr A) m g.lift γ.lift) (erT (encExpr A) e1.lift γ.lift)
        (erT (encExpr A) e2.lift γ.lift) (erT (encExpr A) T.lift γ.lift)) := by
    refine Thm.ind (P := .bvar 0 ≤ₒ lenListT g.lift →ₒ
        BDeriv natT (mixCtxT (encExpr A) (.bvar 0) g.lift γ.lift) (erT (encExpr A) e1.lift γ.lift)
          (erT (encExpr A) e2.lift γ.lift) (erT (encExpr A) T.lift γ.lift))
      (by otype) ?_ ?_
    · onorm_c; refine Thm.introH (by otype) fun _ => ?_
      have hdw := hd.weak (A := zero ≤ₒ lenListT g)
      simp only [VExpr_lift_nr, obj_simp] at hdw ⊢
      let Γ1 := (zero ≤ₒ lenListT g) :: Γ
      have hg1 : Tm env Γ1 g.lift := weakNat hg
      have hγ1 : Tm env Γ1 γ.lift := weakNat hγ
      exact bcongr_ctx (osymm (mixCtxT_zero hg1 hγ1)) hdw
    · onorm_c; refine Thm.introH (by otype) fun ih => ?_
      simp only [VExpr_lift_nr, obj_simp]; try simp only [VExpr.liftN_liftN, Nat.reduceAdd]
      let ihTy := (.bvar 0 ≤ₒ lenListT (g.liftN 1 0) →ₒ BDeriv natT (mixCtxT (encExpr A) (.bvar 0) (g.liftN 1 0) (γ.liftN 1 0))
          (erT (encExpr A) (e1.liftN 1 0) (γ.liftN 1 0)) (erT (encExpr A) (e2.liftN 1 0) (γ.liftN 1 0)) (erT (encExpr A) (T.liftN 1 0) (γ.liftN 1 0)))
      let hleTy := S (.bvar 1) ≤ₒ lenListT (g.liftN 2 0)
      have h1_ty : env.HasType (ihTy :: nat :: Γ) hleTy (.sort .zero) := by
        have hg2 : Tm env (ihTy :: nat :: Γ) (g.liftN 2 0) := by
          simpa only [VExpr.lift, VExpr.liftN_liftN] using weakNat (B := ihTy) (weakNat (B := nat) hg)
        unfold hleTy; otype
      refine Thm.introH h1_ty fun hle => ?_
      let Δ := hleTy :: ihTy :: nat :: Γ
      have wkT : ∀ {X : VExpr}, Tm env Γ X → Tm env Δ (X.liftN 3 0) := fun hX => by
        have h := weakNat (B := hleTy) (weakNat (B := ihTy) (weakNat (B := nat) hX))
        simpa only [VExpr.lift, VExpr.liftN_liftN] using h
      have wkP : ∀ {P : VExpr}, Thm env Γ P → Thm env Δ (P.liftN 3 0) := fun hP => by
        have h := ((hP.weak (A := nat)).weak (A := ihTy)).weak (A := hleTy)
        simpa only [VExpr.lift, VExpr.liftN_liftN] using h
      have hg3 := wkT hg; have hγ3 := wkT hγ; have he13 := wkT he1; have he23 := wkT he2; have hT3 := wkT hT
      have hlen3 := wkP hlen; simp only [obj_simp] at hlen3; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hlen3
      have hlt : Thm env Δ (.bvar 2 <ₒ lenListT (g.liftN 3 0)) := by
        have _h := hle; simp only [Δ, hleTy, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
      have hprev : Thm env Δ (BDeriv natT (mixCtxT (encExpr A) (.bvar 2) (g.liftN 3 0) (γ.liftN 3 0))
          (erT (encExpr A) (e1.liftN 3 0) (γ.liftN 3 0))
          (erT (encExpr A) (e2.liftN 3 0) (γ.liftN 3 0))
          (erT (encExpr A) (T.liftN 3 0) (γ.liftN 3 0))) := by
        have ih3 := ih.weak (A := hleTy)
        have ih3' : Thm env Δ (.bvar 2 ≤ₒ lenListT (g.liftN 3 0) →ₒ
            BDeriv natT (mixCtxT (encExpr A) (.bvar 2) (g.liftN 3 0) (γ.liftN 3 0))
              (erT (encExpr A) (e1.liftN 3 0) (γ.liftN 3 0))
              (erT (encExpr A) (e2.liftN 3 0) (γ.liftN 3 0))
              (erT (encExpr A) (T.liftN 3 0) (γ.liftN 3 0))) :=
          ih3.cast (by simp only [VExpr_lift_nr, obj_simp])
        exact ih3'.mp (le_of_lt (by otype) (by otype) hlt)
      simp only [VExpr_lift_nr, obj_simp]; try simp only [VExpr.liftN_liftN, Nat.reduceAdd]
      change Thm env Δ _
      refine cases_zero_succ (Γ := Δ) (by otype : Tm env Δ (nthLvlT (.bvar 2) (γ.liftN 3 0))) (by otype) ?_ ?_
      · -- nthLvlT m γ = 0: apply BDeriv.inst1 (trueIT) then BDeriv.weak1 (ElT ...)
        refine Thm.introH (by otype) fun hz => ?_
        let Δ4 := (nthLvlT (.bvar 2) (γ.liftN 3 0) =ₒ zero) :: Δ
        have wkT4 : ∀ {X : VExpr}, Tm env Γ X → Tm env Δ4 (X.liftN 4 0) := fun hX => by
          simpa only [Δ4, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := nthLvlT (.bvar 2) (γ.liftN 3 0) =ₒ zero) (wkT hX)
        have hg4 := wkT4 hg; have hγ4 := wkT4 hγ; have he14 := wkT4 he1; have he24 := wkT4 he2; have hT4 := wkT4 hT
        have hz4 : Thm env Δ4 (nthLvlT (.bvar 3) (γ.liftN 4 0) =ₒ zero) := by
          have _h := hz; simp only [Δ4, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
        have hlen4 := hlen3.weak (A := nthLvlT (.bvar 2) (γ.liftN 3 0) =ₒ zero)
        simp only [VExpr_lift_nr, obj_simp] at hlen4; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hlen4
        have hlt4 := hlt.weak (A := nthLvlT (.bvar 2) (γ.liftN 3 0) =ₒ zero)
        simp only [VExpr_lift_nr, obj_simp] at hlt4; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hlt4
        have hprev4 := hprev.weak (A := nthLvlT (.bvar 2) (γ.liftN 3 0) =ₒ zero)
        simp only [VExpr_lift_nr, obj_simp] at hprev4; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hprev4
        have hst := (mixCtxT_step_zero (env := env) hAc).weak0 (Γ := Δ4)
        have hst' := Thm.allE (Thm.allE (Thm.allE hst (by otype : Tm env Δ4 (.bvar 3))) hg4) hγ4
        simp only [obj_simp] at hst'; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hst'
        have hconj := ((hst'.mp hlen4).mp hlt4).mp hz4
        have hlk_true := Thm.conjE1 (by otype) (by otype) hconj
        have hctx_eq := Thm.conjE2 (by otype) (by otype) hconj
        have hsub : Thm env Δ4 (∀ₒ B, lookT (mixCtxT (encExpr A) (.bvar 3) (g.liftN 4 0) (γ.liftN 4 0)).lift (VExpr.bvar 3).lift =ₒ S B →ₒ
            BDeriv natT (delCtxT trueIT.lift (mixCtxT (encExpr A) (.bvar 3) (g.liftN 4 0) (γ.liftN 4 0)).lift (VExpr.bvar 3).lift)
              (liftT (VExpr.bvar 3).lift trueIT.lift zero) (liftT (VExpr.bvar 3).lift trueIT.lift zero)
              (instT B trueIT.lift (VExpr.bvar 3).lift)) := by
          refine Thm.allI (Thm.introH (by otype) fun hlkB => ?_)
          let hyp6 := lookT (mixCtxT (encExpr A) (.bvar 3) (g.liftN 4 0) (γ.liftN 4 0)).lift (VExpr.bvar 3).lift =ₒ S (.bvar 0)
          let Δ6 := hyp6 :: nat :: Δ4
          have hlkB' : Thm env Δ6 (lookT (mixCtxT (encExpr A) (.bvar 5) (g.liftN 6 0) (γ.liftN 6 0)) (.bvar 5) =ₒ S (.bvar 1)) := by
            have _h := hlkB; simp only [Δ6, hyp6, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
          have hlk_t6 := (hlk_true.weak (A := nat)).weak (A := hyp6)
          simp only [VExpr_lift_nr, obj_simp] at hlk_t6; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hlk_t6
          have hg6 : Tm env Δ6 (g.liftN 6 0) := by
            simpa only [Δ6, hyp6, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := hyp6) (weakNat (B := nat) hg4)
          have hγ6 : Tm env Δ6 (γ.liftN 6 0) := by
            simpa only [Δ6, hyp6, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := hyp6) (weakNat (B := nat) hγ4)
          have hBeq : Thm env Δ6 (trueST =ₒ .bvar 1) :=
            (succ_inj trueSTTy (by otype)).mp (otrans (osymm hlk_t6) hlkB')
          have hti := BDeriv_trueI (by otype : Tm env Δ6 (delCtxT trueIT (mixCtxT (encExpr A) (.bvar 5) (g.liftN 6 0) (γ.liftN 6 0)) (.bvar 5)))
          have hlti := osymm (liftT_trueIT (by otype : Tm env Δ6 (.bvar 5)) Obj.zeroTy)
          have hist : Thm env Δ6 (trueST =ₒ instT (.bvar 1) trueIT (.bvar 5)) := by
            have h1 := osymm (instT_trueST trueITTy (by otype : Tm env Δ6 (.bvar 5)))
            have h2 : Thm env Δ6 (instT trueST trueIT (.bvar 5) =ₒ instT (.bvar 1) trueIT (.bvar 5)) := by orw_ [hBeq]
            exact otrans h1 h2
          have hres := bcongr (Thm.refl (by otype : Tm env Δ6 (delCtxT trueIT (mixCtxT (encExpr A) (.bvar 5) (g.liftN 6 0) (γ.liftN 6 0)) (.bvar 5)))) hlti hlti hist hti
          have _h := hres; simp only [Δ6, hyp6, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
        have hdel := binst1 trueITTy (by otype : Tm env Δ4 (.bvar 3)) hprev4 hsub
        have hwk := bweak1
          (by otype : Tm env Δ4 (ElT (encExpr A) (erT (encExpr A) (hdL (dropLvlT (.bvar 3) (g.liftN 4 0))) (tlL (dropLvlT (.bvar 3) (γ.liftN 4 0))))))
          (by otype : Tm env Δ4 (.bvar 3)) hdel
        have hfix : ∀ {e : VExpr}, Tm env Δ4 e →
            Thm env Δ4 (liftT (lit 1) (instT (erT (encExpr A) e (γ.liftN 4 0)) trueIT (.bvar 3)) (.bvar 3) =ₒ
              erT (encExpr A) e (γ.liftN 4 0)) := fun he => by
          have h := (erT_lift1_inst_zero (env := env) hAc).weak0 (Γ := Δ4)
          have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE h he) trueITTy) (by otype : Tm env Δ4 (.bvar 3))) hγ4
          simp only [obj_simp] at s; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at s
          exact s.mp hz4
        have hres := bcongr hctx_eq (hfix he14) (hfix he24) (hfix hT4) hwk
        have _h := hres; simp only [Δ4, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
      · -- nthLvlT m γ = S k: mixCtxT (S m) = mixCtxT m directly!
        refine Thm.allI (Thm.introH (by otype) fun hs => ?_)
        let hyp5 := nthLvlT (.bvar 3) (γ.liftN 4 0) =ₒ S (.bvar 0)
        let Δ5 := hyp5 :: nat :: Δ
        have wkT5 : ∀ {X : VExpr}, Tm env Γ X → Tm env Δ5 (X.liftN 5 0) := fun hX => by
          simpa only [Δ5, hyp5, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := hyp5) (weakNat (B := nat) (wkT hX))
        have hg5 := wkT5 hg; have hγ5 := wkT5 hγ; have he15 := wkT5 he1; have he25 := wkT5 he2; have hT5 := wkT5 hT
        have hs5 : Thm env Δ5 (nthLvlT (.bvar 4) (γ.liftN 5 0) =ₒ S (.bvar 1)) := by
          have _h := hs; simp only [Δ5, hyp5, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
        have hprev5 := (hprev.weak (A := nat)).weak (A := hyp5)
        simp only [VExpr_lift_nr, obj_simp] at hprev5; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hprev5
        have hpos := (mixCtxT_step_pos (env := env) (encExpr A)).weak0 (Γ := Δ5)
        have hpos' := Thm.allE (Thm.allE (Thm.allE (Thm.allE hpos (by otype : Tm env Δ5 (.bvar 4))) hg5) hγ5) (by otype : Tm env Δ5 (.bvar 1))
        simp only [obj_simp] at hpos'; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hpos'
        have hres := bcongr_ctx (osymm (hpos'.mp hs5)) hprev5
        have _h := hres; simp only [Δ5, hyp5, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have s := Thm.allE hstep_all (by otype : Tm env Γ (lenListT g))
  simp only [VExpr_lift_nr, obj_simp] at s
  have hmix := s.mp (le_refl (by otype))
  have hml := (mixCtxT_len (env := env) (encExpr A)).weak0 (Γ := Γ)
  have hml' := Thm.allE (Thm.allE hml hg) hγ; onorm_c at hml'
  exact bcongr_ctx hml' hmix

/-! ### Context conversion `BDeriv.ctx_conv` at arbitrary depth `k` -/

/-- `instT (liftT 1 e (S k)) (tagT 7 0 zero) k = e` for all `e, k`! -/
theorem instT_liftT_bvar0 :
    Thm env [] (∀ₒ e, ∀ₒ k, instT (liftT (lit 1) e (S k)) (tagT 7 0 zero) k =ₒ e) := by
  refine expr_ind (P := ∀ₒ k, instT (liftT (lit 1) (.bvar 1) (S k)) (tagT 7 0 zero) k =ₒ .bvar 1)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- bvar
    onorm_c; ointro_c; ointro_c
    refine Thm.disjEH (by otype) (by otype) (by otype)
      (trichotomy (by otype : Tm env _ (.bvar 1)) (by otype : Tm env _ (.bvar 0)))
      (fun hlt => by
        onorm_c at hlt ⊢
        have hltS : Thm env _ (.bvar 2 <ₒ S (.bvar 1)) := lt_of_lt_of_le (by otype) (by otype) (by otype) hlt (le_succ (by otype))
        orw_ [liftT_bvar_lt (h := hltS), instT_bvar_lt (h := hlt)])
      (fun hdisj => by
        onorm_c at hdisj ⊢
        refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
          (fun heq => by
            onorm_c at heq ⊢
            let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) heq
            have hltS : Thm env Γc (.bvar 2 <ₒ S (.bvar 2)) := lt_succ (by otype : Tm env Γc (.bvar 2))
            have hz0 : Thm env Γc (add (mul (lit 7) zero) zero =ₒ mul (lit 7) zero) := add_zero (by otype : Tm env Γc (mul (lit 7) zero))
            orw_ [heq, liftT_bvar_lt (h := hltS), instT_bvar_eq,
                  hz0, liftT_bvar_ge (h := le_refl Obj.zeroTy), add_zero])
          (fun hgt => by
            onorm_c at hgt ⊢
            have hleS : Thm env _ (S (.bvar 2) ≤ₒ .bvar 3) := hgt
            have hgtS : Thm env _ (.bvar 2 <ₒ S (.bvar 3)) := lt_of_lt_of_le (by otype) (by otype) (by otype) hgt (le_succ (by otype))
            orw_ [liftT_bvar_ge (h := hleS), add_one_eq_succ, instT_bvar_gt (h := hgtS), sub_succ_one]))
  · onorm_c; ointro_c; ointro_c
    orw_ [liftT_sort, instT_sort]
  · onorm_c; ointro_c; ointro_c
    orw_ [liftT_const, instT_const]
  · onorm_c; ointro_c; ointro_c; ointro_c ihf; ointro_c iha; ointro_c
    olift_c ihf; olift_c iha
    have sf := Thm.allE ihf (by otype : Tm env _ (.bvar 0)); onorm_c at sf
    have sa := Thm.allE iha (by otype : Tm env _ (.bvar 0)); onorm_c at sa
    orw_ [liftT_app, instT_app, sf, sa]
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihb; ointro_c
    olift_c ihD; olift_c ihb
    have sD := Thm.allE ihD (by otype : Tm env _ (.bvar 0)); onorm_c at sD
    have sb := Thm.allE ihb (by otype : Tm env _ (S (.bvar 0))); onorm_c at sb
    orw_ [liftT_lam, instT_lam, sD, sb]
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c
    olift_c ihD; olift_c ihB
    have sD := Thm.allE ihD (by otype : Tm env _ (.bvar 0)); onorm_c at sD
    have sB := Thm.allE ihB (by otype : Tm env _ (S (.bvar 0))); onorm_c at sB
    orw_ [liftT_forallE, instT_forallE, sD, sB]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ihe; ointro_c
    have se := Thm.allE (ihe.weak (A := nat)) (by otype : Tm env _ (.bvar 0)); onorm_c at se
    orw_ [liftT_proj, instT_proj, se]

/-- Inserting `X2` right below slot `k` (`X1`) and deleting slot `k` with `bvar 0` replaces `X1` by `X2`! -/
theorem delCtxT_insCtxT_swap :
    Thm env [] (∀ₒ k, ∀ₒ X1, ∀ₒ X2, ∀ₒ g,
      delCtxT (tagT 7 0 zero) (insCtxT X2 (insCtxT X1 g k) (S k)) k =ₒ insCtxT X2 g k) := by
  refine Thm.ind (P := ∀ₒ X1, ∀ₒ X2, ∀ₒ g,
      delCtxT (tagT 7 0 zero) (insCtxT X2 (insCtxT X1 g (.bvar 3)) (S (.bvar 3))) (.bvar 3) =ₒ insCtxT X2 g (.bvar 3))
    (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c
    orw_ [insCtxT_zero, insCtxT_cons_succ, delCtxT_cons_zero]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c
    refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
    · ointro_c hg0
      orw_ [hg0, insCtxT_nil_succ, insCtxT_nil_succ, delCtxT_nil, insCtxT_nil_succ]
    · ointro_c; ointro_c hgS
      have ih2 := (((((ih.weak (A := nat)).weak (A := nat)).weak (A := nat)).weak (A := nat)).weak (A := .bvar 1 =ₒ S (.bvar 0)))
      onorm_c at ih2
      have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
      have s := Thm.allE (Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (snd (.bvar 1)))
      onorm_c at s
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hgS
      have hb0 := (instT_liftT_bvar0 (env := env)).weak0 (Γ := Γc)
      have sb0 := Thm.allE (Thm.allE hb0 (by otype : Tm env Γc (liftT (lit 1) (fst (.bvar 1)) (.bvar 6)))) (by otype : Tm env Γc (.bvar 6))
      onorm_c at sb0
      orw_ [hgp, insCtxT_cons_succ, insCtxT_cons_succ, delCtxT_cons_succ, sb0, s, insCtxT_cons_succ]

/-- Looking up slot `k` in `insCtxT X2 (insCtxT X1 g k) (S k)` returns `S (liftT (S k) (liftT 1 X1 0) 0)`. -/
theorem lookT_insCtxT_swap :
    Thm env [] (∀ₒ k, ∀ₒ X1, ∀ₒ X2, ∀ₒ g,
      k ≤ₒ lenListT g →ₒ
      lookT (insCtxT X2 (insCtxT X1 g k) (S k)) k =ₒ S (liftT (S (S k)) X1 zero)) := by
  refine Thm.ind (P := ∀ₒ X1, ∀ₒ X2, ∀ₒ g,
      (.bvar 3) ≤ₒ lenListT g →ₒ
      lookT (insCtxT X2 (insCtxT X1 g (.bvar 3)) (S (.bvar 3))) (.bvar 3) =ₒ S (liftT (S (S (.bvar 3))) X1 zero))
    (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c hle
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hle
    have habs := liftT_liftT_absorb (litTy 1) (by otype : Tm env Γc (.bvar 3)) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype : Tm env Γc (add zero (lit 1))))
    orw_ [insCtxT_zero, insCtxT_cons_succ, lookT_cons_zero, habs]
    exact Thm.refl (by otype)
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hle
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hg0
      have hle1 := hle.weak (A := .bvar 1 =ₒ zero); onorm_c at hle1
      orw_ [hg0, lenListT_zero] at hle1
      exact Thm.exfalso (not_lt_zero (by otype) hle1) (by otype)
    · ointro_c; ointro_c hgS
      have hle2 := (hle.weak (A := nat)).weak (A := .bvar 2 =ₒ S (.bvar 0)); onorm_c at hle2
      have ih2 := ((((((ih.weak (A := nat)).weak (A := nat)).weak (A := nat)).weak (A := S (.bvar 4) ≤ₒ lenListT (.bvar 0))).weak (A := nat)).weak (A := .bvar 2 =ₒ S (.bvar 0)))
      onorm_c at ih2
      have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
      orw_ [hgp, lenListT_cons] at hle2
      have hle_t := le_of_succ_le_succ (by otype) (by otype) hle2
      have s := Thm.allE (Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (snd (.bvar 1)))
      onorm_c at s
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hgS
      have habs := liftT_liftT_absorb (by otype : Tm env Γc (S (S (.bvar 7)))) (by otype : Tm env Γc (.bvar 5)) Obj.zeroTy Obj.zeroTy
        (le_refl Obj.zeroTy) (zero_le (by otype : Tm env Γc (add zero (S (S (.bvar 7))))))
      have hlk_s := lookT_cons_succ_succ (by otype : Tm env Γc (liftT (lit 1) (liftT (lit 1) (fst (.bvar 1)) (.bvar 7)) (S (.bvar 7)))) (by otype) (by otype) (by otype) (s.mp hle_t)
      orw_ [hgp, insCtxT_cons_succ, insCtxT_cons_succ, hlk_s, habs]

theorem lookT_insCtxT_eq_c :
    Thm env [] (∀ₒ k, ∀ₒ X, ∀ₒ g,
      k ≤ₒ lenListT g →ₒ lookT (insCtxT X g k) k =ₒ S (liftT (S k) X zero)) := by
  refine Thm.ind (Γ := [])
    (P := ∀ₒ X, ∀ₒ g, .bvar 2 ≤ₒ lenListT g →ₒ lookT (insCtxT X g (.bvar 2)) (.bvar 2) =ₒ S (liftT (S (.bvar 2)) X zero))
    (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c _h0
    rw [show S zero = lit 1 from rfl]
    orw_ [insCtxT_zero, lookT_cons_zero]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c hle
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hg0
      olift_c hle; orw_ [hg0, lenListT_zero] at hle
      exact Thm.exfalso (not_lt_zero (by otype) hle) (by otype)
    · ointro_c; ointro_c hgS
      olift_c hle; olift_c ih
      have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
      orw_ [hgp, lenListT_cons] at hle
      have hle_t := le_of_succ_le_succ (by otype) (by otype) hle
      have s := Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (snd (.bvar 1)))
      simp only [obj_simp] at s
      have hlk_prev := s.mp hle_t
      orw_ [hgp, insCtxT_cons_succ, lookT_cons_succ_succ (hS := hlk_prev),
        liftT_liftT_absorb (STy (by otype)) (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (addTy Obj.zeroTy (STy (by otype))))]

theorem lookT_insCtxT_eq {X g k : VExpr} (hX : Tm env Γ X) (hg : Tm env Γ g) (hk : Tm env Γ k)
    (hle : Thm env Γ (k ≤ₒ lenListT g)) :
    Thm env Γ (lookT (insCtxT X g k) k =ₒ S (liftT (S k) X zero)) := by
  have h := (lookT_insCtxT_eq_c (env := env)).weak0 (Γ := Γ)
  have s := Thm.allE (Thm.allE (Thm.allE h hk) hX) hg; onorm_c at s
  exact s.mp hle

/-- **Context conversion `BDeriv.ctx_conv` at arbitrary depth `k`**:
replacing slot `k` of `insCtxT X1 g k` with `X2` preserves `BDeriv natT` whenever `X1 ≡ X2 : sort u`
at the tail context `dropLvlT k g` (for `k ≤ lenListT g`). -/
theorem BDeriv.ctx_conv {g X1 X2 u k e1 e2 A : VExpr}
    (hg : Tm env Γ g) (hX1 : Tm env Γ X1) (hX2 : Tm env Γ X2) (hu : Tm env Γ u) (hk : Tm env Γ k)
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hk_le : Thm env Γ (k ≤ₒ lenListT g))
    (hXeq : Thm env Γ (BDeriv natT (dropLvlT k g) X1 X2 (tagT 7 1 u)))
    (hd : Thm env Γ (BDeriv natT (insCtxT X1 g k) e1 e2 A)) :
    Thm env Γ (BDeriv natT (insCtxT X2 g k) e1 e2 A) := by
  have hwk := bweak1 hX2 (STy hk) hd
  -- Build the substitution invariant at depth k for a := tagT 7 0 zero:
  -- in insCtxT X2 g k, liftT k (bvar 0) 0 = bvar k has type liftT (S k) X2 0 ≡ liftT (S k) X1 0 = instT B (bvar 0) k!
  have hsub : Thm env Γ (∀ₒ B, lookT (insCtxT X2 (insCtxT X1 g k) (S k)).lift k.lift =ₒ S B →ₒ
      BDeriv natT (delCtxT (tagT 7 0 zero).lift (insCtxT X2 (insCtxT X1 g k) (S k)).lift k.lift)
        (liftT k.lift (tagT 7 0 zero).lift zero) (liftT k.lift (tagT 7 0 zero).lift zero)
        (instT B (tagT 7 0 zero).lift k.lift)) := by
    refine Thm.allI (Thm.introH (by otype) fun hlkB => ?_)
    let hyp2 := lookT (insCtxT X2 (insCtxT X1 g k) (S k)).lift k.lift =ₒ S (.bvar 0)
    let Δ2 := hyp2 :: nat :: Γ
    have wkT2 : ∀ {X : VExpr}, Tm env Γ X → Tm env Δ2 (X.liftN 2 0) := fun hX => by
      simpa only [Δ2, hyp2, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := hyp2) (weakNat (B := nat) hX)
    have wkP2 : ∀ {P : VExpr}, Thm env Γ P → Thm env Δ2 (P.liftN 2 0) := fun hP => by
      simpa only [Δ2, hyp2, VExpr.lift, VExpr.liftN_liftN] using (hP.weak (A := nat)).weak (A := hyp2)
    have hg2 := wkT2 hg; have hX12 := wkT2 hX1; have hX22 := wkT2 hX2; have hu2 := wkT2 hu; have hk2 := wkT2 hk
    have hkle2 := wkP2 hk_le; simp only [obj_simp] at hkle2; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hkle2
    have hXeq2 := wkP2 hXeq; simp only [obj_simp] at hXeq2; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hXeq2
    have hlkB' : Thm env Δ2 (lookT (insCtxT (X2.liftN 2 0) (insCtxT (X1.liftN 2 0) (g.liftN 2 0) (k.liftN 2 0)) (S (k.liftN 2 0))) (k.liftN 2 0) =ₒ S (.bvar 1)) :=
      hlkB.cast (by simp only [VExpr_lift_nr, obj_simp])
    have hlkS := (lookT_insCtxT_swap (env := env)).weak0 (Γ := Δ2)
    have hlkS' := Thm.allE (Thm.allE (Thm.allE (Thm.allE hlkS hk2) hX12) hX22) hg2
    simp only [obj_simp] at hlkS'; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hlkS'
    have hBeq : Thm env Δ2 (liftT (S (S (k.liftN 2 0))) (X1.liftN 2 0) zero =ₒ .bvar 1) :=
      (succ_inj (by otype) (by otype)).mp (otrans (osymm (hlkS'.mp hkle2)) hlkB')
    -- Weakening `X2 ≡ X1 : sort u` from `dropLvlT k g` up to `insCtxT X2 g k`:
    have hweak_tail : Thm env Δ2 (∀ₒ j, ∀ₒ X2', ∀ₒ g', ∀ₒ u1, ∀ₒ u2, ∀ₒ U,
        j ≤ₒ lenListT g' →ₒ
        BDeriv natT (dropLvlT j g') u1 u2 U →ₒ
        BDeriv natT (insCtxT X2' g' j)
          (liftT (S j) u1 zero) (liftT (S j) u2 zero) (liftT (S j) U zero)) := by
      refine Thm.ind (P := ∀ₒ X2', ∀ₒ g', ∀ₒ u1, ∀ₒ u2, ∀ₒ U,
          (.bvar 5) ≤ₒ lenListT g' →ₒ
          BDeriv natT (dropLvlT (.bvar 5) g') u1 u2 U →ₒ
          BDeriv natT (insCtxT X2' g' (.bvar 5))
            (liftT (S (.bvar 5)) u1 zero) (liftT (S (.bvar 5)) u2 zero) (liftT (S (.bvar 5)) U zero))
        (by otype) ?_ ?_
      · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _h0; ointro_c hd0
        have hd0' := bcongr_ctx (dropLvlT_zero (by otype : Tm env _ (.bvar 5))) hd0
        have hw0 := bweak1 (by otype : Tm env _ (.bvar 6)) Obj.zeroTy hd0'
        exact hw0
      · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hjle; ointro_c hdj
        refine cases_zero_succ (by otype : Tm env _ (.bvar 5)) (by otype) ?_ ?_
        · ointro_c hg0
          olift_c hjle
          orw_ [hg0, lenListT_zero] at hjle
          exact Thm.exfalso (not_lt_zero (by otype) hjle) (by otype)
        · ointro_c; ointro_c hgS
          olift_c hjle; olift_c hdj; olift_c ih
          have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
          orw_ [hgp, lenListT_cons] at hjle
          have hj_t := le_of_succ_le_succ (by otype) (by otype) hjle
          have hdj_t := bcongr_ctx (by orw_ [hgp, dropLvlT_succ_cons] : Thm env _ (dropLvlT (S (.bvar 10)) (.bvar 7) =ₒ dropLvlT (.bvar 10) (snd (.bvar 1)))) hdj
          have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (snd (.bvar 1)))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))
          simp only [obj_simp] at s; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at s
          have hprev := (s.mp hj_t).mp hdj_t
          have hw := bweak1 (by otype : Tm env _ (liftT (lit 1) (fst (.bvar 1)) (.bvar 10))) Obj.zeroTy hprev
          have hres := bcongr
            (by orw_ [hgp, insCtxT_zero, insCtxT_cons_succ] : Thm env _ (insCtxT (liftT (lit 1) (fst (.bvar 1)) (.bvar 10)) (insCtxT (.bvar 8) (snd (.bvar 1)) (.bvar 10)) zero =ₒ insCtxT (.bvar 8) (.bvar 7) (S (.bvar 10))))
            (liftT_liftT_absorb (STy (by otype)) (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (addTy Obj.zeroTy (STy (by otype)))))
            (liftT_liftT_absorb (STy (by otype)) (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (addTy Obj.zeroTy (STy (by otype)))))
            (liftT_liftT_absorb (STy (by otype)) (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (addTy Obj.zeroTy (STy (by otype)))))
            hw
          exact hres
    have hw_s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE hweak_tail hk2) hX22) hg2) hX22) hX12) (by otype : Tm env Δ2 (tagT 7 1 (u.liftN 2 0)))
    try simp only [obj_simp] at hw_s; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hw_s
    have hX21_w := (hw_s.mp hkle2).mp (bsymm hXeq2)
    have hX21_w' := bcongr_ty (liftT_sort (STy hk2) hu2 Obj.zeroTy) hX21_w
    -- Now bvar k in `insCtxT X2 g k` has type `liftT (S k) X2 0`:
    have hlkX2 : Thm env Δ2 (lookT (insCtxT (X2.liftN 2 0) (g.liftN 2 0) (k.liftN 2 0)) (k.liftN 2 0) =ₒ S (liftT (S (k.liftN 2 0)) (X2.liftN 2 0) zero)) :=
      lookT_insCtxT_eq hX22 hg2 hk2 hkle2
    have hbvar_k := bbvar (T := natT) hlkX2
    have hbvar_X1 := bdefeqDF hX21_w' hbvar_k
    -- Transport context to `delCtxT (tagT 7 0 zero) ...`, term to `liftT k (tagT 7 0 zero) 0`, type to `instT B (tagT 7 0 zero) k`:
    have hsw := (delCtxT_insCtxT_swap (env := env)).weak0 (Γ := Δ2)
    have hsw' := Thm.allE (Thm.allE (Thm.allE (Thm.allE hsw hk2) hX12) hX22) hg2
    simp only [obj_simp] at hsw'; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hsw'
    have htm_eq : Thm env Δ2 (tagT 7 0 (k.liftN 2 0) =ₒ liftT (k.liftN 2 0) (tagT 7 0 zero) zero) := by
      have htk : Thm env Δ2 (tagT 7 0 (k.liftN 2 0) =ₒ mul (lit 7) (k.liftN 2 0)) := add_zero (by otype : Tm env Δ2 (mul (lit 7) (k.liftN 2 0)))
      have ht0 : Thm env Δ2 (tagT 7 0 zero =ₒ mul (lit 7) zero) := add_zero (by otype : Tm env Δ2 (mul (lit 7) zero))
      have hl0 : Thm env Δ2 (liftT (k.liftN 2 0) (mul (lit 7) zero) zero =ₒ mul (lit 7) (add (k.liftN 2 0) zero)) :=
        liftT_bvar_ge hk2 Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy)
      have hz0 : Thm env Δ2 (add (k.liftN 2 0) zero =ₒ k.liftN 2 0) := add_zero hk2
      simp only [tagT, lit_zero, obj_simp] at htk ht0 hl0 hz0 ⊢
      orw_ [htk, ht0, hl0, hz0]
    have hty_eq : Thm env Δ2 (liftT (S (k.liftN 2 0)) (X1.liftN 2 0) zero =ₒ instT (.bvar 1) (tagT 7 0 zero) (k.liftN 2 0)) := by
      have hi_l := instT_liftT_self (by otype : Tm env Δ2 (liftT (S (k.liftN 2 0)) (X1.liftN 2 0) zero)) (by otype : Tm env Δ2 (tagT 7 0 zero)) hk2
      have hle_k : Thm env Δ2 (k.liftN 2 0 ≤ₒ add zero (S (k.liftN 2 0))) := by
        have hza := zero_add (STy hk2); simp only [obj_simp] at hza
        orw_ [hza]; simpa only [obj_simp] using le_succ hk2
      have hcomm' : Thm env Δ2 (liftT (lit 1) (liftT (S (k.liftN 2 0)) (X1.liftN 2 0) zero) (k.liftN 2 0) =ₒ liftT (S (S (k.liftN 2 0))) (X1.liftN 2 0) zero) :=
        liftT_liftT_absorb (STy hk2) hX12 Obj.zeroTy hk2 (zero_le hk2) hle_k
      have h12 : Thm env Δ2 (liftT (lit 1) (liftT (S (k.liftN 2 0)) (X1.liftN 2 0) zero) (k.liftN 2 0) =ₒ .bvar 1) :=
        otrans hcomm' hBeq
      have h23 : Thm env Δ2 (instT (liftT (lit 1) (liftT (S (k.liftN 2 0)) (X1.liftN 2 0) zero) (k.liftN 2 0)) (tagT 7 0 zero) (k.liftN 2 0) =ₒ
          instT (.bvar 1) (tagT 7 0 zero) (k.liftN 2 0)) := by
        have hc := Thm.congr (f := instT (.bvar 0) (tagT 7 0 zero) (k.liftN 2 0).lift)
          (by otype) (by otype) (by otype) h12
        exact hc.cast (by simp only [instT_inst, tagT, add_inst, mul_inst, lit_inst, zero_inst, VExpr.inst_lift, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero])
      exact otrans (osymm hi_l) h23
    have hres := bcongr (osymm hsw') htm_eq htm_eq hty_eq hbvar_X1
    exact hres.cast (by simp only [liftT, instT, tagT, lit_zero, VExpr_lift_nr, obj_simp])
  have hinst := binst1 (by otype : Tm env Γ (tagT 7 0 zero)) hk hwk hsub
  have hsw := (delCtxT_insCtxT_swap (env := env)).weak0 (Γ := Γ)
  have hsw' := Thm.allE (Thm.allE (Thm.allE (Thm.allE hsw hk) hX1) hX2) hg; onorm_c at hsw'
  have hb0 := (instT_liftT_bvar0 (env := env)).weak0 (Γ := Γ)
  have he1_eq := Thm.allE (Thm.allE hb0 he1) hk; onorm_c at he1_eq
  have he2_eq := Thm.allE (Thm.allE hb0 he2) hk; onorm_c at he2_eq
  have hA_eq := Thm.allE (Thm.allE hb0 hA) hk; onorm_c at hA_eq
  exact bcongr hsw' he1_eq he2_eq hA_eq hinst

/-! ### In-place context replacement `replaceCtxT` and `BDeriv.ctx_conv_replace` -/

theorem replaceCtxT_zero_eq {X g : VExpr} (hX : Tm env Γ X) (hg : Tm env Γ g) :
    Thm env Γ (replaceCtxT X g zero =ₒ ifzT g zero (S (pair X (tlL g)))) := by
  have h1 := primFn2_zero replaceCtxZ_ty replaceCtxS_ty hX hg
  have h2 := beta2_nat (ifzTTy (by otype : Tm env (nat :: nat :: Γ) (.bvar 0)) Obj.zeroTy
    (by otype : Tm env (nat :: nat :: Γ) (S (pair (.bvar 1) (tlL (.bvar 0)))))) hX hg
  simp only [ifzT_inst, zero_inst, S_inst_nr, pair_inst_nr, tlL_inst, VExpr.inst, instVar,
    Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift] at h2
  have t1 := HasType.app (replaceCtxZ_ty.weak0 (Γ := Γ)) hX
  rw [inert_fn1Ty.inst] at t1
  have hmid := HasType.app t1 hg
  rw [nat_inst] at hmid
  exact Thm.trans (by otype) hmid (by otype) h1 h2

theorem replaceCtxT_succ_eq {X g k : VExpr} (hX : Tm env Γ X) (hg : Tm env Γ g) (hk : Tm env Γ k) :
    Thm env Γ (replaceCtxT X g (S k) =ₒ ifzT g zero (S (pair (hdL g) (replaceCtxT X (tlL g) k)))) := by
  have h1 := primFn2_succ replaceCtxZ_ty replaceCtxS_ty hk hX hg
  have hrec := natRecU_ty inert_fn2Ty (by decide) (by decide) (fun _ => fn2Ty_ty)
    (replaceCtxZ_ty.weak0 (Γ := Γ)) (replaceCtxS_ty.weak0 (Γ := Γ)) hk
  have hbody : Tm env (nat :: nat :: fn2Ty :: nat :: Γ)
      (ifzT (.bvar 0) zero (S (pair (hdL (.bvar 0)) (.app (.app (.bvar 2) (.bvar 1)) (tlL (.bvar 0)))))) := by
    refine ifzTTy (by otype) Obj.zeroTy ?_
    have a1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType (nat :: nat :: fn2Ty :: nat :: Γ) (.bvar 2) fn2Ty)
      (by otype : Tm env (nat :: nat :: fn2Ty :: nat :: Γ) (.bvar 1))
    rw [inert_fn1Ty.inst] at a1
    have a2 := HasType.app a1 (by otype : Tm env (nat :: nat :: fn2Ty :: nat :: Γ) (tlL (.bvar 0))); rw [nat_inst] at a2
    exact STy (app2Ty (fnTy _) a2 (by otype))
  have h2 := beta4_fn2 hbody hk hrec hX hg
  simp only [ifzT_inst, zero_inst, S_inst_nr, pair_inst_nr, hdL_inst, tlL_inst,
    VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
    VExpr.liftN_zero] at h2
  rw [inst_liftN_hi_eq_c _ X 1 0 1 (Nat.zero_le _) (by omega), inst_lift, show (X.liftN 1 0).inst g 0 = X from inst_lift X g] at h2
  have t1 := HasType.app (replaceCtxS_ty.weak0 (Γ := Γ)) hk
  rw [VExpr.inst, inert_fn2Ty.inst, inert_fn2Ty.inst] at t1
  have t2 := HasType.app t1 hrec
  rw [inert_fn2Ty.inst] at t2
  have t3 := HasType.app t2 hX
  rw [inert_fn1Ty.inst] at t3
  have hmid := HasType.app t3 hg
  rw [nat_inst] at hmid
  exact Thm.trans (by otype) hmid (by otype) h1 h2

theorem replaceCtxT_cons_zero {X D g : VExpr} (hX : Tm env Γ X) (hD : Tm env Γ D) (hg : Tm env Γ g) :
    Thm env Γ (replaceCtxT X (S (pair D g)) zero =ₒ S (pair X g)) := by
  orw_ [replaceCtxT_zero_eq, ifzT_succ, tlL_cons]

theorem replaceCtxT_cons_succ {X D g k : VExpr}
    (hX : Tm env Γ X) (hD : Tm env Γ D) (hg : Tm env Γ g) (hk : Tm env Γ k) :
    Thm env Γ (replaceCtxT X (S (pair D g)) (S k) =ₒ S (pair D (replaceCtxT X g k))) := by
  orw_ [replaceCtxT_succ_eq, ifzT_succ, hdL_cons, tlL_cons]

theorem replaceCtxT_nil {X k : VExpr} (hX : Tm env Γ X) (hk : Tm env Γ k) :
    Thm env Γ (replaceCtxT X zero k =ₒ zero) := by
  refine cases_zero_succ hk (by otype) ?_ ?_
  · ointro_c hk0
    orw_ [hk0, replaceCtxT_zero_eq, ifzT_zero]
  · ointro_c; ointro_c hkS
    orw_ [hkS, replaceCtxT_succ_eq, ifzT_zero]

theorem lenListT_fCtxT (encA : Nat) :
    Thm env [] (∀ₒ g, ∀ₒ γ, lenListT g =ₒ lenListT γ →ₒ lenListT (fCtxT encA g γ) =ₒ lenListT g) := by
  refine Thm.sind (P := ∀ₒ γ, lenListT (.bvar 1) =ₒ lenListT γ →ₒ lenListT (fCtxT encA (.bvar 1) γ) =ₒ lenListT (.bvar 1))
    (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c hlen
  refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
  · ointro_c hg0
    orw_ [hg0, fCtxT_zero]
  · ointro_c; ointro_c hgS
    olift_c hlen
    refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
    · ointro_c hγ0
      olift_c hlen; olift_c hgS
      have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
      orw_ [hgp, hγ0, lenListT_cons, lenListT_zero] at hlen
      exact Thm.exfalso ((succ_ne_zero (by otype)).mp hlen) (by otype)
    · ointro_c; ointro_c hγS
      olift_c hlen; olift_c hgS; olift_c ih
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hγS
      have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
      have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
      orw_ [hgp, hγp, lenListT_cons, lenListT_cons] at hlen
      have hlen_t := (succ_inj (by otype) (by otype)).mp hlen
      have hlt : Thm env Γc (snd (.bvar 3) <ₒ .bvar 7) := by
        orw_ [hgp]; exact lt_succ_pair_right (by otype) (by otype)
      have s1 := Thm.allE ih (by otype : Tm env Γc (snd (.bvar 3))); onorm_c at s1
      have s2 := Thm.allE (s1.mp hlt) (by otype : Tm env Γc (snd (.bvar 1))); onorm_c at s2
      orw_ [hgp, hγp, fCtxT_cons, lenListT_cons, lenListT_cons, s2.mp hlen_t]

theorem dropLvlT_fCtxT (encA : Nat) :
    Thm env [] (∀ₒ k, ∀ₒ g, ∀ₒ γ, lenListT g =ₒ lenListT γ →ₒ
      dropLvlT k (fCtxT encA g γ) =ₒ fCtxT encA (dropLvlT k g) (dropLvlT k γ)) := by
  refine Thm.ind (P := ∀ₒ g, ∀ₒ γ, lenListT g =ₒ lenListT γ →ₒ
      dropLvlT (.bvar 2) (fCtxT encA g γ) =ₒ fCtxT encA (dropLvlT (.bvar 2) g) (dropLvlT (.bvar 2) γ))
    (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c _h
    orw_ [dropLvlT_zero, dropLvlT_zero, dropLvlT_zero]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c hlen
    refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
    · ointro_c hg0
      orw_ [hg0, fCtxT_zero, dropLvlT_succ_zero, fCtxT_zero]
    · ointro_c; ointro_c hgS
      have hlen2 := (hlen.weak (A := nat)).weak (A := .bvar 3 =ₒ S (.bvar 0)); onorm_c at hlen2
      have ih2 := ((((ih.weak (A := nat)).weak (A := nat)).weak (A := lenListT (.bvar 1) =ₒ lenListT (.bvar 0))).weak (A := nat)).weak (A := .bvar 3 =ₒ S (.bvar 0)); onorm_c at ih2
      refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
      · ointro_c hγ0
        have hlen3 := hlen2.weak (A := .bvar 3 =ₒ zero); onorm_c at hlen3
        have hgS3 := hgS.weak (A := .bvar 3 =ₒ zero); onorm_c at hgS3
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS3
        orw_ [hgp, hγ0, lenListT_cons, lenListT_zero] at hlen3
        exact Thm.exfalso ((succ_ne_zero (by otype)).mp hlen3) (by otype)
      · ointro_c; ointro_c hγS
        have hlen4 := (hlen2.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)); onorm_c at hlen4
        have hgS4 := (hgS.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)); onorm_c at hgS4
        have ih4 := (ih2.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)); onorm_c at ih4
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS4
        have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
        orw_ [hgp, hγp, lenListT_cons, lenListT_cons] at hlen4
        have hlen_t := (succ_inj (by otype) (by otype)).mp hlen4
        have s := Thm.allE (Thm.allE ih4 (by otype : Tm env _ (snd (.bvar 3)))) (by otype : Tm env _ (snd (.bvar 1))); onorm_c at s
        orw_ [hgp, hγp, fCtxT_cons, dropLvlT_succ_cons, dropLvlT_succ_cons, dropLvlT_succ_cons, s.mp hlen_t]

theorem fCtxT_replaceCtxT (encA : Nat) :
    Thm env [] (∀ₒ k, ∀ₒ X, ∀ₒ g, ∀ₒ γ,
      lenListT g =ₒ lenListT γ →ₒ k <ₒ lenListT g →ₒ
      fCtxT encA (replaceCtxT X g k) γ =ₒ
        replaceCtxT
          (ifzT (nthLvlT k γ) (ElT encA (erT encA X (dropLvlT (S k) γ))) (erT encA X (dropLvlT (S k) γ)))
          (fCtxT encA g γ) k) := by
  refine Thm.ind (P := ∀ₒ X, ∀ₒ g, ∀ₒ γ,
      lenListT g =ₒ lenListT γ →ₒ (.bvar 3) <ₒ lenListT g →ₒ
      fCtxT encA (replaceCtxT X g (.bvar 3)) γ =ₒ
        replaceCtxT
          (ifzT (nthLvlT (.bvar 3) γ) (ElT encA (erT encA X (dropLvlT (S (.bvar 3)) γ))) (erT encA X (dropLvlT (S (.bvar 3)) γ)))
          (fCtxT encA g γ) (.bvar 3))
    (by otype) ?_ ?_
  · -- k = 0
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c hlen; ointro_c hlt
    olift_c hlen
    refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
    · ointro_c hg0
      have hlt1 := hlt.weak (A := .bvar 3 =ₒ zero); onorm_c at hlt1
      orw_ [hg0, lenListT_zero] at hlt1
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hlt1) (by otype)
    · ointro_c; ointro_c hgS
      have hlen2 := (hlen.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)); onorm_c at hlen2
      refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
      · ointro_c hγ0
        have hlen3 := hlen2.weak (A := .bvar 4 =ₒ zero); onorm_c at hlen3
        have hgS3 := hgS.weak (A := .bvar 4 =ₒ zero); onorm_c at hgS3
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS3
        orw_ [hgp, hγ0, lenListT_cons (by otype) (by otype), lenListT_zero] at hlen3
        exact Thm.exfalso ((succ_ne_zero (by otype)).mp hlen3) (by otype)
      · ointro_c; ointro_c hγS
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hγS
        have hgS4 := (hgS.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hgS4
        have hgp := eq_succ_pair_of_eq_succ (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 3)) hgS4
        have hγp := eq_succ_pair_of_eq_succ (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 1)) hγS
        have hr1 := replaceCtxT_cons_zero (by otype : Tm env Γc (.bvar 8)) (by otype : Tm env Γc (fst (.bvar 3))) (by otype : Tm env Γc (snd (.bvar 3)))
        have hf1 := fCtxT_cons (encA := encA) (by otype : Tm env Γc (.bvar 8)) (by otype : Tm env Γc (snd (.bvar 3))) (by otype : Tm env Γc (fst (.bvar 1))) (by otype : Tm env Γc (snd (.bvar 1)))
        have hf2 := fCtxT_cons (encA := encA) (by otype : Tm env Γc (fst (.bvar 3))) (by otype : Tm env Γc (snd (.bvar 3))) (by otype : Tm env Γc (fst (.bvar 1))) (by otype : Tm env Γc (snd (.bvar 1)))
        have hr2 := replaceCtxT_cons_zero
          (by otype : Tm env Γc (ifzT (fst (.bvar 1)) (ElT encA (erT encA (.bvar 8) (snd (.bvar 1)))) (erT encA (.bvar 8) (snd (.bvar 1)))))
          (by otype : Tm env Γc (ifzT (fst (.bvar 1)) (ElT encA (erT encA (fst (.bvar 3)) (snd (.bvar 1)))) (erT encA (fst (.bvar 3)) (snd (.bvar 1)))))
          (by otype : Tm env Γc (fCtxT encA (snd (.bvar 3)) (snd (.bvar 1))))
        orw_ [hgp, hγp, hr1, hf1, hf2,
              nthLvlT_zero_cons (by otype : Tm env Γc (fst (.bvar 1))) (by otype : Tm env Γc (snd (.bvar 1))),
              dropLvlT_succ_cons Obj.zeroTy (by otype : Tm env Γc (fst (.bvar 1))) (by otype : Tm env Γc (snd (.bvar 1))),
              dropLvlT_zero (by otype : Tm env Γc (snd (.bvar 1))), hr2]
  · -- k = S k'
    onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hlen; ointro_c hlt
    olift_c hlen
    refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
    · ointro_c hg0
      have hlt1 := hlt.weak (A := .bvar 3 =ₒ zero); onorm_c at hlt1
      orw_ [hg0, lenListT_zero] at hlt1
      exact Thm.exfalso (not_lt_zero (by otype) hlt1) (by otype)
    · ointro_c; ointro_c hgS
      have hlen2 := (hlen.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)); onorm_c at hlen2
      have hlt2 := (hlt.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)); onorm_c at hlt2
      have ih2 := ((((((ih.weak (A := nat)).weak (A := nat)).weak (A := nat)).weak (A := lenListT (.bvar 1) =ₒ lenListT (.bvar 0))).weak (A := S (.bvar 5) <ₒ lenListT (.bvar 2))).weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)); onorm_c at ih2
      refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
      · ointro_c hγ0
        have hlen3 := hlen2.weak (A := .bvar 4 =ₒ zero); onorm_c at hlen3
        have hgS3 := hgS.weak (A := .bvar 4 =ₒ zero); onorm_c at hgS3
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS3
        orw_ [hgp, hγ0, lenListT_cons, lenListT_zero] at hlen3
        exact Thm.exfalso ((succ_ne_zero (by otype)).mp hlen3) (by otype)
      · ointro_c; ointro_c hγS
        have hlen4 := (hlen2.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hlen4
        have hlt4 := (hlt2.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hlt4
        have hgS4 := (hgS.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hgS4
        have ih4 := (ih2.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at ih4
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS4
        have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
        orw_ [hgp, hγp, lenListT_cons, lenListT_cons] at hlen4
        have hlen_t := (succ_inj (by otype) (by otype)).mp hlen4
        orw_ [hgp, lenListT_cons] at hlt4
        have hlt_t := le_of_succ_le_succ (by otype) (by otype) hlt4
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hγS
        have s := Thm.allE (Thm.allE (Thm.allE ih4 (by otype : Tm env Γc (.bvar 8))) (by otype : Tm env Γc (snd (.bvar 3)))) (by otype : Tm env Γc (snd (.bvar 1))); onorm_c at s
        have hstep := (s.mp hlen_t).mp hlt_t
        orw_ [hgp, hγp, replaceCtxT_cons_succ, fCtxT_cons, fCtxT_cons, replaceCtxT_cons_succ,
              nthLvlT_succ_cons, dropLvlT_succ_cons, hstep]

theorem lookT_replaceCtxT_eq :
    Thm env [] (∀ₒ k, ∀ₒ X, ∀ₒ g,
      k <ₒ lenListT g →ₒ lookT (replaceCtxT X g k) k =ₒ S (liftT (S k) X zero)) := by
  refine Thm.ind (P := ∀ₒ X, ∀ₒ g,
      (.bvar 2) <ₒ lenListT g →ₒ lookT (replaceCtxT X g (.bvar 2)) (.bvar 2) =ₒ S (liftT (S (.bvar 2)) X zero))
    (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c hlt
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hg0
      have hlt1 := hlt.weak (A := .bvar 1 =ₒ zero); onorm_c at hlt1
      orw_ [hg0, lenListT_zero] at hlt1
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hlt1) (by otype)
    · ointro_c; ointro_c hgS
      have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
      orw_ [hgp, replaceCtxT_cons_zero, lookT_cons_zero]; orefl
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c hlt
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hg0
      have hlt1 := hlt.weak (A := .bvar 1 =ₒ zero); onorm_c at hlt1
      orw_ [hg0, lenListT_zero] at hlt1
      exact Thm.exfalso (not_lt_zero (by otype) hlt1) (by otype)
    · ointro_c; ointro_c hgS
      have hlt2 := (hlt.weak (A := nat)).weak (A := .bvar 2 =ₒ S (.bvar 0)); onorm_c at hlt2
      have ih2 := ((((ih.weak (A := nat)).weak (A := nat)).weak (A := S (.bvar 3) <ₒ lenListT (.bvar 0))).weak (A := nat)).weak (A := .bvar 2 =ₒ S (.bvar 0)); onorm_c at ih2
      have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
      orw_ [hgp, lenListT_cons] at hlt2
      have hlt_t := le_of_succ_le_succ (by otype) (by otype) hlt2
      have s := Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (snd (.bvar 1))); onorm_c at s
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hgS
      have habs := liftT_liftT_absorb (by otype : Tm env Γc (S (.bvar 6))) (by otype : Tm env Γc (.bvar 4)) Obj.zeroTy Obj.zeroTy
        (le_refl Obj.zeroTy) (zero_le (by otype : Tm env Γc (add zero (S (.bvar 6)))))
      have hlk_s := lookT_cons_succ_succ (by otype : Tm env Γc (fst (.bvar 1))) (by otype) (by otype) (by otype) (s.mp hlt_t)
      orw_ [hgp, replaceCtxT_cons_succ, hlk_s, habs]

theorem delCtxT_insCtxT_replaceCtxT :
    Thm env [] (∀ₒ k, ∀ₒ X1, ∀ₒ X2, ∀ₒ g,
      k <ₒ lenListT g →ₒ
      delCtxT (tagT 7 0 zero) (insCtxT X2 (replaceCtxT X1 g k) (S k)) k =ₒ replaceCtxT X2 g k) := by
  refine Thm.ind (P := ∀ₒ X1, ∀ₒ X2, ∀ₒ g,
      (.bvar 3) <ₒ lenListT g →ₒ
      delCtxT (tagT 7 0 zero) (insCtxT X2 (replaceCtxT X1 g (.bvar 3)) (S (.bvar 3))) (.bvar 3) =ₒ replaceCtxT X2 g (.bvar 3))
    (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c hlt
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hg0
      have hlt1 := hlt.weak (A := .bvar 1 =ₒ zero); onorm_c at hlt1
      orw_ [hg0, lenListT_zero] at hlt1
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hlt1) (by otype)
    · ointro_c; ointro_c hgS
      have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
      orw_ [hgp, replaceCtxT_cons_zero, insCtxT_cons_succ, insCtxT_zero, delCtxT_cons_zero, replaceCtxT_cons_zero]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hlt
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hg0
      have hlt1 := hlt.weak (A := .bvar 1 =ₒ zero); onorm_c at hlt1
      orw_ [hg0, lenListT_zero] at hlt1
      exact Thm.exfalso (not_lt_zero (by otype) hlt1) (by otype)
    · ointro_c; ointro_c hgS
      have hlt2 := (hlt.weak (A := nat)).weak (A := .bvar 2 =ₒ S (.bvar 0)); onorm_c at hlt2
      have ih2 := (((((ih.weak (A := nat)).weak (A := nat)).weak (A := nat)).weak (A := S (.bvar 4) <ₒ lenListT (.bvar 0))).weak (A := nat)).weak (A := .bvar 2 =ₒ S (.bvar 0)); onorm_c at ih2
      have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
      orw_ [hgp, lenListT_cons] at hlt2
      have hlt_t := le_of_succ_le_succ (by otype) (by otype) hlt2
      have s := Thm.allE (Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (snd (.bvar 1))); onorm_c at s
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hgS
      have hb0 := (instT_liftT_bvar0 (env := env)).weak0 (Γ := Γc)
      have sb0 := Thm.allE (Thm.allE hb0 (by otype : Tm env Γc (fst (.bvar 1)))) (by otype : Tm env Γc (.bvar 7)); onorm_c at sb0
      orw_ [hgp, replaceCtxT_cons_succ, insCtxT_cons_succ, delCtxT_cons_succ, sb0, s.mp hlt_t, replaceCtxT_cons_succ]

theorem lookT_insCtxT_replaceCtxT :
    Thm env [] (∀ₒ k, ∀ₒ X1, ∀ₒ X2, ∀ₒ g,
      k <ₒ lenListT g →ₒ
      lookT (insCtxT X2 (replaceCtxT X1 g k) (S k)) k =ₒ S (liftT (S (S k)) X1 zero)) := by
  refine Thm.ind (P := ∀ₒ X1, ∀ₒ X2, ∀ₒ g,
      (.bvar 3) <ₒ lenListT g →ₒ
      lookT (insCtxT X2 (replaceCtxT X1 g (.bvar 3)) (S (.bvar 3))) (.bvar 3) =ₒ S (liftT (S (S (.bvar 3))) X1 zero))
    (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c hlt
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hg0
      have hlt1 := hlt.weak (A := .bvar 1 =ₒ zero); onorm_c at hlt1
      orw_ [hg0, lenListT_zero] at hlt1
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hlt1) (by otype)
    · ointro_c; ointro_c hgS
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hgS
      have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
      have habs := liftT_liftT_absorb (litTy 1) (by otype : Tm env Γc (.bvar 5)) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype : Tm env Γc (add zero (lit 1))))
      orw_ [hgp, replaceCtxT_cons_zero, insCtxT_cons_succ, lookT_cons_zero, habs]
      exact Thm.refl (by otype)
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hlt
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hg0
      have hlt1 := hlt.weak (A := .bvar 1 =ₒ zero); onorm_c at hlt1
      orw_ [hg0, lenListT_zero] at hlt1
      exact Thm.exfalso (not_lt_zero (by otype) hlt1) (by otype)
    · ointro_c; ointro_c hgS
      have hlt2 := (hlt.weak (A := nat)).weak (A := .bvar 2 =ₒ S (.bvar 0)); onorm_c at hlt2
      have ih2 := (((((ih.weak (A := nat)).weak (A := nat)).weak (A := nat)).weak (A := S (.bvar 4) <ₒ lenListT (.bvar 0))).weak (A := nat)).weak (A := .bvar 2 =ₒ S (.bvar 0)); onorm_c at ih2
      have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
      orw_ [hgp, lenListT_cons] at hlt2
      have hlt_t := le_of_succ_le_succ (by otype) (by otype) hlt2
      have s := Thm.allE (Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (snd (.bvar 1))); onorm_c at s
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hgS
      have habs := liftT_liftT_absorb (by otype : Tm env Γc (S (S (.bvar 7)))) (by otype : Tm env Γc (.bvar 5)) Obj.zeroTy Obj.zeroTy
        (le_refl Obj.zeroTy) (zero_le (by otype : Tm env Γc (add zero (S (S (.bvar 7))))))
      have hlk_s := lookT_cons_succ_succ (by otype : Tm env Γc (liftT (lit 1) (fst (.bvar 1)) (S (.bvar 7)))) (by otype) (by otype) (by otype) (s.mp hlt_t)
      orw_ [hgp, replaceCtxT_cons_succ, insCtxT_cons_succ, hlk_s, habs]

/-- **In-place context conversion `BDeriv.ctx_conv_replace` at arbitrary depth `k`**:
replacing slot `k` (`k < lenListT g`) of `g` from `X1` to `X2` without modifying slots `< k`
preserves `BDeriv natT` whenever `X1 ≡ X2 : sort u` in the tail context `dropLvlT (S k) g`. -/
theorem BDeriv.ctx_conv_replace {g X1 X2 u k e1 e2 A : VExpr}
    (hg : Tm env Γ g) (hX1 : Tm env Γ X1) (hX2 : Tm env Γ X2) (hu : Tm env Γ u) (hk : Tm env Γ k)
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hk_lt : Thm env Γ (k <ₒ lenListT g))
    (hXeq : Thm env Γ (BDeriv natT (dropLvlT (S k) g) X1 X2 (tagT 7 1 u)))
    (hd : Thm env Γ (BDeriv natT (replaceCtxT X1 g k) e1 e2 A)) :
    Thm env Γ (BDeriv natT (replaceCtxT X2 g k) e1 e2 A) := by
  have hwk := bweak1 hX2 (STy hk) hd
  have hsub : Thm env Γ (∀ₒ B, lookT (insCtxT X2 (replaceCtxT X1 g k) (S k)).lift k.lift =ₒ S B →ₒ
      BDeriv natT (delCtxT (tagT 7 0 zero).lift (insCtxT X2 (replaceCtxT X1 g k) (S k)).lift k.lift)
        (liftT k.lift (tagT 7 0 zero).lift zero) (liftT k.lift (tagT 7 0 zero).lift zero)
        (instT B (tagT 7 0 zero).lift k.lift)) := by
    refine Thm.allI (Thm.introH (by otype) fun hlkB => ?_)
    let hyp2 := lookT (insCtxT X2 (replaceCtxT X1 g k) (S k)).lift k.lift =ₒ S (.bvar 0)
    let Δ2 := hyp2 :: nat :: Γ
    have wkT2 : ∀ {X : VExpr}, Tm env Γ X → Tm env Δ2 (X.liftN 2 0) := fun hX => by
      simpa only [Δ2, hyp2, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := hyp2) (weakNat (B := nat) hX)
    have wkP2 : ∀ {P : VExpr}, Thm env Γ P → Thm env Δ2 (P.liftN 2 0) := fun hP => by
      simpa only [Δ2, hyp2, VExpr.lift, VExpr.liftN_liftN] using (hP.weak (A := nat)).weak (A := hyp2)
    have hg2 := wkT2 hg; have hX12 := wkT2 hX1; have hX22 := wkT2 hX2; have hu2 := wkT2 hu; have hk2 := wkT2 hk
    have hklt2 := wkP2 hk_lt; simp only [obj_simp] at hklt2; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hklt2
    have hXeq2 := wkP2 hXeq; simp only [obj_simp] at hXeq2; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hXeq2
    have hlkB' : Thm env Δ2 (lookT (insCtxT (X2.liftN 2 0) (replaceCtxT (X1.liftN 2 0) (g.liftN 2 0) (k.liftN 2 0)) (S (k.liftN 2 0))) (k.liftN 2 0) =ₒ S (.bvar 1)) :=
      hlkB.cast (by simp only [VExpr_lift_nr, obj_simp])
    have hlkS := (lookT_insCtxT_replaceCtxT (env := env)).weak0 (Γ := Δ2)
    have hlkS' := Thm.allE (Thm.allE (Thm.allE (Thm.allE hlkS hk2) hX12) hX22) hg2
    simp only [obj_simp] at hlkS'; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hlkS'
    have hBeq : Thm env Δ2 (liftT (S (S (k.liftN 2 0))) (X1.liftN 2 0) zero =ₒ .bvar 1) :=
      (succ_inj (by otype) (by otype)).mp (otrans (osymm (hlkS'.mp hklt2)) hlkB')
    have hweak_tail : Thm env Δ2 (∀ₒ j, ∀ₒ X2', ∀ₒ g', ∀ₒ u1, ∀ₒ u2, ∀ₒ U,
        j <ₒ lenListT g' →ₒ
        BDeriv natT (dropLvlT (S j) g') u1 u2 U →ₒ
        BDeriv natT (replaceCtxT X2' g' j)
          (liftT (S j) u1 zero) (liftT (S j) u2 zero) (liftT (S j) U zero)) := by
      refine Thm.ind (P := ∀ₒ X2', ∀ₒ g', ∀ₒ u1, ∀ₒ u2, ∀ₒ U,
          (.bvar 5) <ₒ lenListT g' →ₒ
          BDeriv natT (dropLvlT (S (.bvar 5)) g') u1 u2 U →ₒ
          BDeriv natT (replaceCtxT X2' g' (.bvar 5))
            (liftT (S (.bvar 5)) u1 zero) (liftT (S (.bvar 5)) u2 zero) (liftT (S (.bvar 5)) U zero))
        (by otype) ?_ ?_
      · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hlt0; ointro_c hd0
        olift_c hlt0
        refine cases_zero_succ (by otype : Tm env _ (.bvar 5)) (by otype) ?_ ?_
        · ointro_c hg0
          olift_c hlt0
          orw_ [hg0, lenListT_zero] at hlt0
          exact Thm.exfalso (not_lt_zero Obj.zeroTy hlt0) (by otype)
        · ointro_c; ointro_c hgS
          olift_c hd0
          have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
          have hd0'' := bcongr_ctx (by orw_ [hgp, dropLvlT_succ_cons, dropLvlT_zero] : Thm env _ (dropLvlT (S zero) (.bvar 7) =ₒ snd (.bvar 1))) hd0
          have hw0 := bweak1 (by otype : Tm env _ (.bvar 8)) Obj.zeroTy hd0''
          exact bcongr_ctx (by orw_ [hgp, insCtxT_zero, replaceCtxT_cons_zero] : Thm env _ (insCtxT (.bvar 8) (snd (.bvar 1)) zero =ₒ replaceCtxT (.bvar 8) (.bvar 7) zero)) hw0
      · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hjlt; ointro_c hdj
        olift_c hjlt
        refine cases_zero_succ (by otype : Tm env _ (.bvar 5)) (by otype) ?_ ?_
        · ointro_c hg0
          olift_c hjlt
          orw_ [hg0, lenListT_zero] at hjlt
          exact Thm.exfalso (not_lt_zero (by otype) hjlt) (by otype)
        · ointro_c; ointro_c hgS
          olift_c hjlt; olift_c hdj; olift_c ih
          have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
          orw_ [hgp, lenListT_cons] at hjlt
          have hj_t := le_of_succ_le_succ (by otype) (by otype) hjlt
          have hdj_t := bcongr_ctx (by orw_ [hgp, dropLvlT_succ_cons] : Thm env _ (dropLvlT (S (S (.bvar 10))) (.bvar 7) =ₒ dropLvlT (S (.bvar 10)) (snd (.bvar 1)))) hdj
          have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (snd (.bvar 1)))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))
          simp only [obj_simp] at s; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at s
          have hprev := (s.mp hj_t).mp hdj_t
          have hw := bweak1 (by otype : Tm env _ (fst (.bvar 1))) Obj.zeroTy hprev
          exact bcongr
            (by orw_ [hgp, insCtxT_zero, replaceCtxT_cons_succ] : Thm env _ (insCtxT (fst (.bvar 1)) (replaceCtxT (.bvar 8) (snd (.bvar 1)) (.bvar 10)) zero =ₒ replaceCtxT (.bvar 8) (.bvar 7) (S (.bvar 10))))
            (liftT_liftT_absorb (STy (by otype)) (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (addTy Obj.zeroTy (STy (by otype)))))
            (liftT_liftT_absorb (STy (by otype)) (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (addTy Obj.zeroTy (STy (by otype)))))
            (liftT_liftT_absorb (STy (by otype)) (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (addTy Obj.zeroTy (STy (by otype)))))
            hw
    have hw_s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE hweak_tail hk2) hX22) hg2) hX22) hX12) (by otype : Tm env Δ2 (tagT 7 1 (u.liftN 2 0)))
    simp only [obj_simp] at hw_s; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hw_s
    have hX21_w := (hw_s.mp hklt2).mp (bsymm hXeq2)
    have hX21_w' := bcongr_ty (liftT_sort (STy hk2) hu2 Obj.zeroTy) hX21_w
    have hlkX2 := (lookT_replaceCtxT_eq (env := env)).weak0 (Γ := Δ2)
    have hlkX2' := (Thm.allE (Thm.allE (Thm.allE hlkX2 hk2) hX22) hg2)
    simp only [obj_simp] at hlkX2'; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hlkX2'
    have hbvar_k := bbvar (T := natT) (hlkX2'.mp hklt2)
    have hbvar_X1 := bdefeqDF hX21_w' hbvar_k
    have hsw := (delCtxT_insCtxT_replaceCtxT (env := env)).weak0 (Γ := Δ2)
    have hsw' := (Thm.allE (Thm.allE (Thm.allE (Thm.allE hsw hk2) hX12) hX22) hg2)
    simp only [obj_simp] at hsw'; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at hsw'
    have htm_eq : Thm env Δ2 (tagT 7 0 (k.liftN 2 0) =ₒ liftT (k.liftN 2 0) (tagT 7 0 zero) zero) := by
      have htk : Thm env Δ2 (tagT 7 0 (k.liftN 2 0) =ₒ mul (lit 7) (k.liftN 2 0)) := add_zero (by otype : Tm env Δ2 (mul (lit 7) (k.liftN 2 0)))
      have ht0 : Thm env Δ2 (tagT 7 0 zero =ₒ mul (lit 7) zero) := add_zero (by otype : Tm env Δ2 (mul (lit 7) zero))
      have hl0 : Thm env Δ2 (liftT (k.liftN 2 0) (mul (lit 7) zero) zero =ₒ mul (lit 7) (add (k.liftN 2 0) zero)) :=
        liftT_bvar_ge hk2 Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy)
      have hz0 : Thm env Δ2 (add (k.liftN 2 0) zero =ₒ k.liftN 2 0) := add_zero hk2
      simp only [tagT, lit_zero, obj_simp] at htk ht0 hl0 hz0 ⊢
      orw_ [htk, ht0, hl0, hz0]
    have hty_eq : Thm env Δ2 (liftT (S (k.liftN 2 0)) (X1.liftN 2 0) zero =ₒ instT (.bvar 1) (tagT 7 0 zero) (k.liftN 2 0)) := by
      have hi_l := instT_liftT_self (by otype : Tm env Δ2 (liftT (S (k.liftN 2 0)) (X1.liftN 2 0) zero)) (by otype : Tm env Δ2 (tagT 7 0 zero)) hk2
      have hle_k : Thm env Δ2 (k.liftN 2 0 ≤ₒ add zero (S (k.liftN 2 0))) := by
        have hza := zero_add (STy hk2); simp only [obj_simp] at hza
        orw_ [hza]; simpa only [obj_simp] using le_succ hk2
      have hcomm' : Thm env Δ2 (liftT (lit 1) (liftT (S (k.liftN 2 0)) (X1.liftN 2 0) zero) (k.liftN 2 0) =ₒ liftT (S (S (k.liftN 2 0))) (X1.liftN 2 0) zero) :=
        liftT_liftT_absorb (STy hk2) hX12 Obj.zeroTy hk2 (zero_le hk2) hle_k
      have h12 : Thm env Δ2 (liftT (lit 1) (liftT (S (k.liftN 2 0)) (X1.liftN 2 0) zero) (k.liftN 2 0) =ₒ .bvar 1) :=
        otrans hcomm' hBeq
      have h23 : Thm env Δ2 (instT (liftT (lit 1) (liftT (S (k.liftN 2 0)) (X1.liftN 2 0) zero) (k.liftN 2 0)) (tagT 7 0 zero) (k.liftN 2 0) =ₒ
          instT (.bvar 1) (tagT 7 0 zero) (k.liftN 2 0)) := by
        have hc := Thm.congr (f := instT (.bvar 0) (tagT 7 0 zero) (k.liftN 2 0).lift)
          (by otype) (by otype) (by otype) h12
        exact hc.cast (by simp only [instT_inst, tagT, add_inst, mul_inst, lit_inst, zero_inst, VExpr.inst_lift, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero])
      exact otrans (osymm hi_l) h23
    have hres := bcongr (osymm (hsw'.mp hklt2)) htm_eq htm_eq hty_eq hbvar_X1
    exact hres.cast (by simp only [liftT, instT, tagT, lit_zero, VExpr_lift_nr, obj_simp])
  have hinst := binst1 (by otype : Tm env Γ (tagT 7 0 zero)) hk hwk hsub
  have hsw := (delCtxT_insCtxT_replaceCtxT (env := env)).weak0 (Γ := Γ)
  have hsw' := (Thm.allE (Thm.allE (Thm.allE (Thm.allE hsw hk) hX1) hX2) hg)
  onorm_c at hsw'
  have hb0 := (instT_liftT_bvar0 (env := env)).weak0 (Γ := Γ)
  have he1_eq := Thm.allE (Thm.allE hb0 he1) hk; onorm_c at he1_eq
  have he2_eq := Thm.allE (Thm.allE hb0 he2) hk; onorm_c at he2_eq
  have hA_eq := Thm.allE (Thm.allE hb0 hA) hk; onorm_c at hA_eq
  exact bcongr (hsw'.mp hk_lt) he1_eq he2_eq hA_eq hinst

end CtxUnfold

end Incomplete.FriedmanCtx
