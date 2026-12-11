module
import all Init.Prelude
import all Lean.Level

public import Incomplete.Int.FriedmanSoundCore

/-!
# Internalized Friedman Soundness (Theorems 1, 2, and A)

Continues `FriedmanSoundCore` inside any `ObjEnv env` (in particular `bounded natEnv`):
- **Theorem 1 (`bdefeq_sorts_ok_obj`)**: every `BDeriv clT` judgment in a `CtxSortsOKT` context
  preserves `sortsOKT = 0`;
- **Theorem 2 (`bdefeq_flevel_obj`)**: every `BDeriv clT` judgment under `FLevelOKT g γ` preserves
  `flevelT` and satisfies `S (flevelT e1 γ) = flevelT T γ`;
- **Theorem A (`er_sound_obj`)**: every `BDeriv clT` judgment with `1 ≤ flevelT e1 γ` translates
  under `erT` to a `BDeriv natT` judgment in `erCtxT`.
-/

@[expose] public section

namespace Incomplete.FriedmanSound
open Lean4Lean
open Obj hiding tlL
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct FriedmanObj FriedmanEr FriedmanCtx

/-! ### Part 3: Theorem 1 (`bdefeq_sorts_ok_obj`) -/

/-- Context-level `SortsOK`: every looked-up binding in `g` satisfies `sortsOKT U = 0`. -/
def CtxSortsOKT (g : VExpr) : VExpr :=
  ∀ₒ i, ∀ₒ U, lookT g.lift.lift i =ₒ S U →ₒ sortsOKT U =ₒ zero

@[obj_simp] theorem CtxSortsOKT_liftN {g : VExpr} {n k : Nat} :
    (CtxSortsOKT g).liftN n k = CtxSortsOKT (g.liftN n k) := by
  simp only [CtxSortsOKT, all_liftN_nr, imp_liftN, EqN_liftN, lookT_liftN, S_liftN_nr,
    sortsOKT_liftN, zero_liftN, VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar,
    Nat.zero_lt_succ, show 1 < k + 1 + 1 by omega, ite_true]

@[obj_simp] theorem CtxSortsOKT_inst {g x : VExpr} {k : Nat} :
    (CtxSortsOKT g).inst x k = CtxSortsOKT (g.inst x k) := by
  simp only [CtxSortsOKT, all_inst_nr, imp_inst, EqN_inst, lookT_inst, S_inst_nr,
    sortsOKT_inst, zero_inst, VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar,
    Nat.zero_lt_succ, show 1 < k + 1 + 1 by omega, ite_true]

section SortsOKObj
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

theorem CtxSortsOKTTy {g : VExpr} (hg : Tm env Γ g) :
    env.HasType Γ (CtxSortsOKT g) (.sort .zero) := by
  unfold CtxSortsOKT; otype

end SortsOKObj

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine CtxSortsOKTTy ?_) <;> otype))

section SortsOKProof
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

theorem CtxSortsOKT_zero : Thm env Γ (CtxSortsOKT zero) := by
  unfold CtxSortsOKT
  ointro_c; ointro_c; ointro_c hlk
  orw_ [lookT_zero (by otype)] at hlk
  exact Thm.exfalso ((succ_ne_zero (by otype : Tm env _ (.bvar 1))).mp (Thm.symm Obj.zeroTy (by otype) hlk)) (by otype)

theorem CtxSortsOKT_cons {g D : VExpr} (hg : Tm env Γ g) (hD : Tm env Γ D)
    (hctx : Thm env Γ (CtxSortsOKT g)) (hD0 : Thm env Γ (sortsOKT D =ₒ zero)) :
    Thm env Γ (CtxSortsOKT (S (pair D g))) := by
  unfold CtxSortsOKT at hctx ⊢
  ointro_c; ointro_c; ointro_c hlk
  refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
  · ointro_c hi0
    olift_c hlk; olift_c hD0
    orw_ [hi0, lookT_cons_zero (by otype) (by otype)] at hlk
    have hU := (succ_inj (by otype) (by otype)).mp hlk
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hi0
    have hl := Thm.allE (Thm.allE (Thm.allE (sortsOKT_liftT (env := env)).weak0 (by otype : Tm env Γc D.lift.lift.lift.lift)) (litTy 1)) Obj.zeroTy
    onorm_c at hl
    orw_ [← hU, hl, hD0]
  · ointro_c; ointro_c hiS
    olift_c hlk; olift_c hctx
    orw_ [hiS] at hlk
    refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
    · ointro_c hv0
      olift_c hlk
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hv0
      have hD6 : Tm env Γc D.lift.lift.lift.lift.lift.lift :=
        weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hD)))))
      have hz := lookT_cons_succ_zero hD6 (by otype) (by otype) hv0
      have hbot := (succ_ne_zero (by otype : Tm env Γc (.bvar 4))).mp
        (Thm.trans (by otype) (by otype) Obj.zeroTy (Thm.symm (by otype) (by otype) hlk) hz)
      exact Thm.exfalso hbot (by otype)
    · ointro_c; ointro_c hvS
      olift_c hlk; olift_c hctx
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hvS
      have hD7 : Tm env Γc D.lift.lift.lift.lift.lift.lift.lift :=
        weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hD))))))
      have hcs := lookT_cons_succ_succ hD7 (by otype) (by otype) (by otype) hvS
      have hU := (succ_inj (by otype) (by otype)).mp (otrans (osymm hcs) hlk)
      have s := Thm.allE (Thm.allE hctx (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 1)); onorm_c at s
      have hl := Thm.allE (Thm.allE (Thm.allE (sortsOKT_liftT (env := env)).weak0 (by otype : Tm env Γc (.bvar 1))) (litTy 1)) Obj.zeroTy
      onorm_c at hl
      orw_ [← hU, hl, s.mp hvS]

private def sortsOKP (g e1 e2 T : VExpr) : VExpr :=
  CtxSortsOKT g →ₒ (sortsOKT e1 =ₒ zero ∧ₒ sortsOKT e2 =ₒ zero ∧ₒ sortsOKT T =ₒ zero)

private theorem sortsOKP_liftN (g e1 e2 T : VExpr) (n k : Nat) :
    (sortsOKP g e1 e2 T).liftN n k = sortsOKP (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (T.liftN n k) := by
  simp only [sortsOKP, obj_simp]

private theorem sortsOKP_inst (g e1 e2 T x : VExpr) (k : Nat) :
    (sortsOKP g e1 e2 T).inst x k = sortsOKP (g.inst x k) (e1.inst x k) (e2.inst x k) (T.inst x k) := by
  simp only [sortsOKP, obj_simp]

private theorem sortsOK_triple {Δ : List VExpr} {e1 e2 T : VExpr}
    (he1 : Tm env Δ e1) (he2 : Tm env Δ e2) (hT : Tm env Δ T)
    (h1 : Thm env Δ (sortsOKT e1 =ₒ zero)) (h2 : Thm env Δ (sortsOKT e2 =ₒ zero)) (h3 : Thm env Δ (sortsOKT T =ₒ zero)) :
    Thm env Δ (sortsOKT e1 =ₒ zero ∧ₒ sortsOKT e2 =ₒ zero ∧ₒ sortsOKT T =ₒ zero) :=
  Thm.conjI (by otype) (by otype) h1 (Thm.conjI (by otype) (by otype) h2 h3)

private theorem sortsOK_split {Δ : List VExpr} {e1 e2 T : VExpr}
    (he1 : Tm env Δ e1) (he2 : Tm env Δ e2) (hT : Tm env Δ T)
    (h : Thm env Δ (sortsOKT e1 =ₒ zero ∧ₒ sortsOKT e2 =ₒ zero ∧ₒ sortsOKT T =ₒ zero)) :
    Thm env Δ (sortsOKT e1 =ₒ zero) ∧ Thm env Δ (sortsOKT e2 =ₒ zero) ∧ Thm env Δ (sortsOKT T =ₒ zero) :=
  ⟨Thm.conjE1 (by otype) (by otype) h,
   Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h),
   Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h)⟩

private theorem sortsOKT_add_zero {Δ : List VExpr} {a b : VExpr} (ha : Tm env Δ a) (hb : Tm env Δ b)
    (h1 : Thm env Δ (sortsOKT a =ₒ zero)) (h2 : Thm env Δ (sortsOKT b =ₒ zero)) :
    Thm env Δ (add (sortsOKT a) (sortsOKT b) =ₒ zero) := by
  orw_ [h1, h2, add_zero Obj.zeroTy]

private theorem sortsOKT_inst_zero {Δ : List VExpr} {e a : VExpr} (he : Tm env Δ e) (ha : Tm env Δ a)
    (he0 : Thm env Δ (sortsOKT e =ₒ zero)) (ha0 : Thm env Δ (sortsOKT a =ₒ zero)) :
    Thm env Δ (sortsOKT (instT e a zero) =ₒ zero) := by
  have h := (sortsOKT_instT (env := env)).weak0 (Γ := Δ)
  have s := Thm.allE (Thm.allE (Thm.allE h he) ha) Obj.zeroTy; onorm_c at s
  exact (s.mp he0).mp ha0

/-- **Theorem 1 (`bdefeq_sorts_ok_obj`)**: every `BDeriv clT` judgment in a `CtxSortsOKT` context
has `sortsOKT = 0` on both sides and on the type. -/
theorem bdefeq_sorts_ok_obj {g e1 e2 T : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hT : Tm env Γ T)
    (hd : Thm env Γ (BDeriv clT g e1 e2 T)) (hctx : Thm env Γ (CtxSortsOKT g)) :
    Thm env Γ (sortsOKT e1 =ₒ zero ∧ₒ sortsOKT e2 =ₒ zero ∧ₒ sortsOKT T =ₒ zero) := by
  have hPty : ∀ {Δ g e1 e2 T}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ T →
      env.HasType Δ (sortsOKP g e1 e2 T) (.sort .zero) := fun _ _ _ _ => by unfold sortsOKP; otype
  have hP := BDeriv.ind sortsOKP hPty sortsOKP_liftN sortsOKP_inst
    -- 0: bvar
    (fun {Δ g i A} hg hi hA hlk => by
      unfold sortsOKP; ointro_c hc
      olift_c hlk
      have s := Thm.allE (Thm.allE hc (weakNat hi)) (weakNat hA); onorm_c at s
      exact sortsOK_triple (by otype) (by otype) (weakNat hA) (sortsOKT_bvar (weakNat hi)) (sortsOKT_bvar (weakNat hi)) (s.mp hlk))
    -- 1: symm
    (fun {Δ g e1 e2 A} hg he1 he2 hA _ ih => by
      unfold sortsOKP at ih ⊢; ointro_c hc
      olift_c ih
      obtain ⟨h2, h1, hT⟩ := sortsOK_split (weakNat he2) (weakNat he1) (weakNat hA) (ih.mp hc)
      exact sortsOK_triple (weakNat he1) (weakNat he2) (weakNat hA) h1 h2 hT)
    -- 2: trans
    (fun {Δ g e1 m e2 A} hg he1 hm he2 hA _ _ ih1 ih2 => by
      unfold sortsOKP at ih1 ih2 ⊢; ointro_c hc
      olift_c ih1; olift_c ih2
      obtain ⟨h1, _, hT⟩ := sortsOK_split (weakNat he1) (weakNat hm) (weakNat hA) (ih1.mp hc)
      obtain ⟨_, h2, _⟩ := sortsOK_split (weakNat hm) (weakNat he2) (weakNat hA) (ih2.mp hc)
      exact sortsOK_triple (weakNat he1) (weakNat he2) (weakNat hA) h1 h2 hT)
    -- 3: sortDF
    (fun {Δ g l1 l2} hg hl1 hl2 h1 h2 => by
      unfold sortsOKP; ointro_c _hc
      olift_c h1; olift_c h2
      have hle1 := (Thm.iffE2 (by otype) (by otype) (le1T_iff_levT (weakNat hl1))).mp (Thm.disjI1 (by otype) (by otype) h1)
      have hle2 := (Thm.iffE2 (by otype) (by otype) (le1T_iff_levT (weakNat hl2))).mp (Thm.disjI1 (by otype) (by otype) h2)
      have hles := le1T_succ_of_lev1 (weakNat hl1) h1
      exact sortsOK_triple (by otype) (by otype) (by otype)
        (by orw_ [sortsOKT_sort (weakNat hl1), hle1])
        (by orw_ [sortsOKT_sort (weakNat hl2), hle2])
        (by orw_ [sortsOKT_sort (by otype), hles]))
    -- 4: constDF
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj => by
      refine cl_constDF_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k he1' he2' hA' wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [sortsOKP_liftN]; unfold sortsOKP; ointro_c _h1
          olift_c he1'; olift_c he2'; olift_c hA'
          have hdne : Friedman.SortsOK dneS := by
            simp [dneS, Obj.imp, Obj.neg, falseS, VExpr.lift, VExpr.liftN, Friedman.SortsOK, VLevel.WF, VLevel.eval]
          exact sortsOK_triple (weakNat _he1) (weakNat _he2) (weakNat _hA)
            (by orw_ [he1', sortsOKT_of_expr (.const dneName []) trivial])
            (by orw_ [he2', sortsOKT_of_expr (.const dneName []) trivial])
            (by orw_ [hA', sortsOKT_of_expr dneS hdne]))
        (fun Δ' k l1 l2 hl1 hl2 hle1 _ he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [sortsOKP_liftN]; unfold sortsOKP; ointro_c _h1
          olift_c he1'; olift_c he2'; olift_c hA'; olift_c hle1
          exact sortsOK_triple (weakNat _he1) (weakNat _he2) (weakNat _hA)
            (by orw_ [he1']; unfold recConstT; exact sortsOKT_const (by otype) (by otype))
            (by orw_ [he2']; unfold recConstT; exact sortsOKT_const (by otype) (by otype))
            (by orw_ [hA']; exact sortsOKT_recTyT (weakNat hl1) hle1))
        (fun Δ' k he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [sortsOKP_liftN]; unfold sortsOKP; ointro_c _h1
          olift_c he1'; olift_c he2'; olift_c hA'
          exact sortsOK_triple (weakNat _he1) (weakNat _he2) (weakNat _hA)
            (by orw_ [he1', sortsOKT_of_expr Incomplete.succ trivial])
            (by orw_ [he2', sortsOKT_of_expr Incomplete.succ trivial])
            (by orw_ [hA', sortsOKT_of_expr (.forallE nat nat) (by simp [nat, Friedman.SortsOK])]))
        (fun Δ' k he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [sortsOKP_liftN]; unfold sortsOKP; ointro_c _h1
          olift_c he1'; olift_c he2'; olift_c hA'
          exact sortsOK_triple (weakNat _he1) (weakNat _he2) (weakNat _hA)
            (by orw_ [he1', sortsOKT_of_expr Incomplete.zero trivial])
            (by orw_ [he2', sortsOKT_of_expr Incomplete.zero trivial])
            (by orw_ [hA', sortsOKT_of_expr nat trivial]))
        (fun Δ' k he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [sortsOKP_liftN]; unfold sortsOKP; ointro_c _h1
          olift_c he1'; olift_c he2'; olift_c hA'
          exact sortsOK_triple (weakNat _he1) (weakNat _he2) (weakNat _hA)
            (by orw_ [he1', sortsOKT_of_expr nat trivial])
            (by orw_ [he2', sortsOKT_of_expr nat trivial])
            (by orw_ [hA', sortsOKT_of_expr (.sort (.succ .zero)) (by simp [Friedman.SortsOK, VLevel.WF, VLevel.eval])])))
    -- 5: appDF
    (fun {Δ g D B f1 f2 a1 a2} hg hD hB hf1 hf2 ha1 ha2 _ _ ih1 ih2 => by
      unfold sortsOKP at ih1 ih2 ⊢; ointro_c hc
      olift_c ih1; olift_c ih2
      obtain ⟨hf10, hf20, hfor0⟩ := sortsOK_split (weakNat hf1) (weakNat hf2) (by otype) (ih1.mp hc)
      obtain ⟨ha10, ha20, _⟩ := sortsOK_split (weakNat ha1) (weakNat ha2) (weakNat hD) (ih2.mp hc)
      orw_ [sortsOKT_forallE (weakNat hD) (weakNat hB)] at hfor0
      have hB0 := ((add_eq_zero_iff (by otype) (by otype)).1 hfor0).2
      exact sortsOK_triple (by otype) (by otype) (by otype)
        (by orw_ [sortsOKT_app (weakNat hf1) (weakNat ha1), sortsOKT_add_zero (weakNat hf1) (weakNat ha1) hf10 ha10])
        (by orw_ [sortsOKT_app (weakNat hf2) (weakNat ha2), sortsOKT_add_zero (weakNat hf2) (weakNat ha2) hf20 ha20])
        (sortsOKT_inst_zero (weakNat hB) (weakNat ha1) hB0 ha10))
    -- 6: lamDF
    (fun {Δ g u D1 D2 b1 b2 B} hg hu hD1 hD2 hb1 hb2 hB _ _ ih1 ih2 => by
      unfold sortsOKP at ih1 ih2 ⊢; ointro_c hc
      olift_c ih1; olift_c ih2
      obtain ⟨hD10, hD20, _⟩ := sortsOK_split (weakNat hD1) (weakNat hD2) (by otype) (ih1.mp hc)
      have hc' := CtxSortsOKT_cons (weakNat hg) (weakNat hD1) hc hD10
      obtain ⟨hb10, hb20, hB0⟩ := sortsOK_split (weakNat hb1) (weakNat hb2) (weakNat hB) (ih2.mp hc')
      exact sortsOK_triple (by otype) (by otype) (by otype)
        (by orw_ [sortsOKT_lam (weakNat hD1) (weakNat hb1), sortsOKT_add_zero (weakNat hD1) (weakNat hb1) hD10 hb10])
        (by orw_ [sortsOKT_lam (weakNat hD2) (weakNat hb2), sortsOKT_add_zero (weakNat hD2) (weakNat hb2) hD20 hb20])
        (by orw_ [sortsOKT_forallE (weakNat hD1) (weakNat hB), sortsOKT_add_zero (weakNat hD1) (weakNat hB) hD10 hB0]))
    -- 7: forallEDF
    (fun {Δ g u v D1 D2 B1 B2} hg hu hv hD1 hD2 hB1 hB2 hlu hlv _ _ ih1 ih2 => by
      unfold sortsOKP at ih1 ih2 ⊢; ointro_c hc
      olift_c ih1; olift_c ih2; olift_c hlu; olift_c hlv
      obtain ⟨hD10, hD20, _⟩ := sortsOK_split (weakNat hD1) (weakNat hD2) (by otype) (ih1.mp hc)
      have hc' := CtxSortsOKT_cons (weakNat hg) (weakNat hD1) hc hD10
      obtain ⟨hB10, hB20, _⟩ := sortsOK_split (weakNat hB1) (weakNat hB2) (by otype) (ih2.mp hc')
      have him := le1T_imax_of_le1 (weakNat hu) (weakNat hv) hlu hlv
      exact sortsOK_triple (by otype) (by otype) (by otype)
        (by orw_ [sortsOKT_forallE (weakNat hD1) (weakNat hB1), sortsOKT_add_zero (weakNat hD1) (weakNat hB1) hD10 hB10])
        (by orw_ [sortsOKT_forallE (weakNat hD2) (weakNat hB2), sortsOKT_add_zero (weakNat hD2) (weakNat hB2) hD20 hB20])
        (by orw_ [sortsOKT_sort (by otype), him]))
    -- 8: defeqDF
    (fun {Δ g u A1 A2 e1 e2} hg hu hA1 hA2 he1 he2 _ _ ih1 ih2 => by
      unfold sortsOKP at ih1 ih2 ⊢; ointro_c hc
      olift_c ih1; olift_c ih2
      obtain ⟨_, hA20, _⟩ := sortsOK_split (weakNat hA1) (weakNat hA2) (by otype) (ih1.mp hc)
      obtain ⟨he10, he20, _⟩ := sortsOK_split (weakNat he1) (weakNat he2) (weakNat hA1) (ih2.mp hc)
      exact sortsOK_triple (weakNat he1) (weakNat he2) (weakNat hA2) he10 he20 hA20)
    -- 9: beta
    (fun {Δ g D b B a} hg hD hb hB ha _ _ ih1 ih2 => by
      unfold sortsOKP at ih1 ih2 ⊢; ointro_c hc
      olift_c ih1; olift_c ih2
      obtain ⟨ha0, _, hD0⟩ := sortsOK_split (weakNat ha) (weakNat ha) (weakNat hD) (ih2.mp hc)
      have hc' := CtxSortsOKT_cons (weakNat hg) (weakNat hD) hc hD0
      obtain ⟨hb0, _, hB0⟩ := sortsOK_split (weakNat hb) (weakNat hb) (weakNat hB) (ih1.mp hc')
      exact sortsOK_triple (by otype) (by otype) (by otype)
        (by orw_ [sortsOKT_app (by otype) (weakNat ha), sortsOKT_lam (weakNat hD) (weakNat hb),
                  sortsOKT_add_zero (weakNat hD) (weakNat hb) hD0 hb0, ha0, add_zero Obj.zeroTy])
        (sortsOKT_inst_zero (weakNat hb) (weakNat ha) hb0 ha0)
        (sortsOKT_inst_zero (weakNat hB) (weakNat ha) hB0 ha0))
    -- 10: eta
    (fun {Δ g e D B} hg he hD hB _ ih => by
      unfold sortsOKP at ih ⊢; ointro_c hc
      olift_c ih
      let Γc := CtxSortsOKT g :: Δ
      obtain ⟨he0, _, hfor0⟩ := sortsOK_split (weakNat he) (weakNat he) (by otype) (ih.mp hc)
      orw_ [sortsOKT_forallE (weakNat hD) (weakNat hB)] at hfor0
      obtain ⟨hD0, hB0⟩ := (add_eq_zero_iff (by otype) (by otype)).1 hfor0
      have hl := Thm.allE (Thm.allE (Thm.allE ((sortsOKT_liftT (env := env)).weak0 (Γ := Γc)) (weakNat he)) (litTy 1)) Obj.zeroTy
      onorm_c at hl
      have hz0 : Thm env Γc (sortsOKT zero =ₒ zero) := by
        have h0 := sortsOKT_bvar (env := env) (Γ := Γc) Obj.zeroTy
        simp only [tagT] at h0; orw_ [mul_zero (litTy 7), zero_add Obj.zeroTy] at h0; exact h0
      exact sortsOK_triple (by otype) (weakNat he) (by otype)
        (by orw_ [sortsOKT_lam (weakNat hD) (by otype), sortsOKT_app (by otype) Obj.zeroTy,
                  hD0, hl, he0, hz0, add_zero Obj.zeroTy, add_zero Obj.zeroTy])
        he0
        (by orw_ [sortsOKT_forallE (weakNat hD) (weakNat hB), sortsOKT_add_zero (weakNat hD) (weakNat hB) hD0 hB0]))
    -- 11: proofIrrel
    (fun {Δ g p h1 h2} hg hp hh1 hh2 _ _ _ ih1 ih2 ih3 => by
      unfold sortsOKP at ih1 ih2 ih3 ⊢; ointro_c hc
      olift_c ih1; olift_c ih2; olift_c ih3
      obtain ⟨hp0, _, _⟩ := sortsOK_split (weakNat hp) (weakNat hp) (litTy 1) (ih1.mp hc)
      obtain ⟨h10, _, _⟩ := sortsOK_split (weakNat hh1) (weakNat hh1) (weakNat hp) (ih2.mp hc)
      obtain ⟨h20, _, _⟩ := sortsOK_split (weakNat hh2) (weakNat hh2) (weakNat hp) (ih3.mp hc)
      exact sortsOK_triple (weakNat hh1) (weakNat hh2) (weakNat hp) h10 h20 hp0)
    -- 12: extra
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj => by
      refine cl_extra_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k u hu hle1 he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [sortsOKP_liftN]; unfold sortsOKP; ointro_c _h1
          olift_c he1'; olift_c he2'; olift_c hA'; olift_c hle1
          obtain ⟨h1, h2, h3⟩ := sortsOKT_iotaSuccT (weakNat hu) hle1
          exact sortsOK_triple (weakNat _he1) (weakNat _he2) (weakNat _hA)
            (by orw_ [he1', h1]) (by orw_ [he2', h2]) (by orw_ [hA', h3]))
        (fun Δ' k u hu hle1 he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [sortsOKP_liftN]; unfold sortsOKP; ointro_c _h1
          olift_c he1'; olift_c he2'; olift_c hA'; olift_c hle1
          obtain ⟨h1, h2, h3⟩ := sortsOKT_iotaZeroT (weakNat hu) hle1
          exact sortsOK_triple (weakNat _he1) (weakNat _he2) (weakNat _hA)
            (by orw_ [he1', h1]) (by orw_ [he2', h2]) (by orw_ [hA', h3])))
    hg he1 he2 hT hd
  exact hP.mp hctx

end SortsOKProof

/-! ### Part 4: Theorem 2 (`bdefeq_flevel_obj`) -/

section FLevelProof
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

private def flevelP (g e1 e2 T : VExpr) : VExpr :=
  CtxSortsOKT g →ₒ ∀ₒ γ, FLevelOKT g.lift γ →ₒ
    (flevelT e1.lift γ =ₒ flevelT e2.lift γ ∧ₒ S (flevelT e1.lift γ) =ₒ flevelT T.lift γ)

@[obj_simp] private theorem flevelP_liftN (g e1 e2 T : VExpr) (n k : Nat) :
    (flevelP g e1 e2 T).liftN n k = flevelP (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (T.liftN n k) := by
  simp only [flevelP, imp_liftN, CtxSortsOKT_liftN, all_liftN_nr, FLevelOKT_liftN, conj_liftN,
    EqN_liftN, flevelT_liftN, S_liftN_nr, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] private theorem flevelP_inst (g e1 e2 T x : VExpr) (k : Nat) :
    (flevelP g e1 e2 T).inst x k = flevelP (g.inst x k) (e1.inst x k) (e2.inst x k) (T.inst x k) := by
  simp only [flevelP, imp_inst, CtxSortsOKT_inst, all_inst_nr, FLevelOKT_inst, conj_inst,
    EqN_inst, flevelT_inst, S_inst_nr, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, ite_true]

private theorem levT_ge1_of_le1 {Δ : List VExpr} {u : VExpr} (hu : Tm env Δ u)
    (hle : Thm env Δ (le1T u =ₒ zero)) : Thm env Δ (lit 1 ≤ₒ levT u) := by
  have hd := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp hle
  refine Thm.disjEH (by otype) (by otype) (by otype) hd
    (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact le_refl (litTy 1))
    (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact le_succ (litTy 1))

private theorem succ_sub_one_of_le1 {Δ : List VExpr} {u : VExpr} (hu : Tm env Δ u)
    (hle : Thm env Δ (le1T u =ₒ zero)) : Thm env Δ (S (sub (levT u) (lit 1)) =ₒ levT u) :=
  succ_sub_one_of_pos (by otype) (levT_ge1_of_le1 hu hle)

private theorem flevelT_sort_eq_succ {Δ : List VExpr} {u γ : VExpr}
    (hu : Tm env Δ u) (hγ : Tm env Δ γ) (hle : Thm env Δ (le1T u =ₒ zero)) :
    Thm env Δ (flevelT (tagT 7 1 u) γ =ₒ S (levT u)) := by
  have hadd2 : Thm env Δ (add (sub (levT u) (lit 1)) (lit 2) =ₒ S (S (sub (levT u) (lit 1)))) := by
    show Thm env Δ (add (sub (levT u) (lit 1)) (S (S zero)) =ₒ S (S (sub (levT u) (lit 1))))
    orw_ [add_succ (by otype) (STy Obj.zeroTy), add_succ (by otype) Obj.zeroTy, add_zero (by otype)]
  orw_ [flevelT_sort hu hγ, hadd2, succ_sub_one_of_le1 hu hle]

private theorem specF {Δ : List VExpr} {g e1 e2 T γ : VExpr}
    (hγ : Tm env Δ γ) (hp : Thm env Δ (flevelP g e1 e2 T))
    (hcs : Thm env Δ (CtxSortsOKT g)) (hfl : Thm env Δ (FLevelOKT g γ))
    (he1 : Tm env Δ e1 := by otype) (he2 : Tm env Δ e2 := by otype) (hT : Tm env Δ T := by otype) :
    Thm env Δ (flevelT e1 γ =ₒ flevelT e2 γ) ∧ Thm env Δ (S (flevelT e1 γ) =ₒ flevelT T γ) := by
  have s1 := Thm.allE (hp.mp hcs) hγ
  simp only [VExpr_lift_nr, obj_simp] at s1
  have hc := s1.mp hfl
  exact ⟨Thm.conjE1 (by otype) (by otype) hc, Thm.conjE2 (by otype) (by otype) hc⟩

private theorem flevelT_inst_zero_eq {Δ : List VExpr} {B a γ : VExpr}
    (hB : Tm env Δ B) (ha : Tm env Δ a) (hγ : Tm env Δ γ) :
    Thm env Δ (flevelT (instT B a zero) γ =ₒ flevelT B (S (pair (flevelT a γ) γ))) := by
  have h := (flevelT_instT (env := env)).weak0 (Γ := Δ)
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE h hB) ha) Obj.zeroTy)
    (by otype : Tm env Δ (S (pair (flevelT a γ) γ)))
  onorm_c at s
  have hprem : Thm env Δ (nthLvlT zero (S (pair (flevelT a γ) γ)) =ₒ flevelT a (tlL (dropLvlT zero (S (pair (flevelT a γ) γ))))) := by
    orw_ [nthLvlT_zero_cons (by otype) hγ, dropLvlT_zero (by otype), tlL_cons (by otype) hγ]
  have res := s.mp hprem
  orw_ [delLvlT_zero_cons (by otype) hγ] at res
  exact res

/-- **Theorem 2 (`bdefeq_flevel_obj`)**: every `BDeriv clT` judgment under `CtxSortsOKT g` and
`FLevelOKT g γ` preserves `flevelT` and satisfies `S (flevelT e1 γ) = flevelT T γ`. -/
theorem bdefeq_flevel_obj {g e1 e2 T γ : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hT : Tm env Γ T) (hγ : Tm env Γ γ)
    (hd : Thm env Γ (BDeriv clT g e1 e2 T))
    (hcs : Thm env Γ (CtxSortsOKT g)) (hfl : Thm env Γ (FLevelOKT g γ)) :
    Thm env Γ (flevelT e1 γ =ₒ flevelT e2 γ) ∧ Thm env Γ (S (flevelT e1 γ) =ₒ flevelT T γ) := by
  have hPty : ∀ {Δ g e1 e2 T}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ T →
      env.HasType Δ (flevelP g e1 e2 T) (.sort .zero) := fun _ _ _ _ => by unfold flevelP; otype
  have hP := BDeriv.ind flevelP hPty flevelP_liftN flevelP_inst
    -- 0: bvar
    (fun {Δ g i A} hg hi hA hlk => by
      unfold flevelP; ointro_c _hcs; ointro_c; ointro_c hfl
      olift_c hlk
      have hall := Thm.conjE2 (by otype) (by otype) hfl
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hfl
      have s := Thm.allE (Thm.allE hall (by otype : Tm env Γc (i.lift.lift.lift))) (by otype : Tm env Γc (A.lift.lift.lift)); onorm_c at s
      have hflb : Thm env Γc (flevelT (add (mul (lit 7) (i.lift.lift.lift)) zero) (.bvar 1) =ₒ nthLvlT (i.lift.lift.lift) (.bvar 1)) :=
        flevelT_bvar (by otype) (by otype)
      refine Thm.conjI (by otype) (by otype) (Thm.refl (by otype)) ?_
      orw_ [hflb, s.mp hlk])
    -- 1: symm
    (fun {Δ g e1 e2 A} hg he1 he2 hA _ ih => by
      unfold flevelP; ointro_c hcs; ointro_c; ointro_c hfl
      olift_c ih; olift_c hcs
      obtain ⟨h21, h2A⟩ := specF (by otype : Tm env _ (.bvar 1)) ih hcs hfl
      refine Thm.conjI (by otype) (by otype) (osymm h21) ?_
      orw_ [← h21]; exact h2A)
    -- 2: trans
    (fun {Δ g e1 m e2 A} hg he1 hm he2 hA _ _ ih1 ih2 => by
      unfold flevelP; ointro_c hcs; ointro_c; ointro_c hfl
      olift_c ih1; olift_c ih2; olift_c hcs
      obtain ⟨h1m, h1A⟩ := specF (by otype : Tm env _ (.bvar 1)) ih1 hcs hfl
      obtain ⟨hm2, _⟩ := specF (by otype : Tm env _ (.bvar 1)) ih2 hcs hfl
      exact Thm.conjI (by otype) (by otype) (otrans h1m hm2) h1A)
    -- 3: sortDF
    (fun {Δ g l1 l2} hg hl1 hl2 h1 h2 => by
      unfold flevelP; ointro_c _hcs; ointro_c; ointro_c _hfl
      olift_c h1; olift_c h2
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _hfl
      have hsucc : Thm env Γc (levT (tagT 4 1 (l1.lift.lift.lift)) =ₒ lit 2) := by
        orw_ [levT_succ (by otype), h1, ifzT_eq_succ (litTy 1) Obj.zeroTy Obj.zeroTy (STy (litTy 1)) (Thm.refl (litTy 1))]
        exact Thm.refl (litTy 2)
      refine Thm.conjI (by otype) (by otype) ?_ ?_
      · orw_ [flevelT_sort (by otype) (by otype), flevelT_sort (by otype) (by otype), h1, h2]
      · orw_ [flevelT_sort (by otype) (by otype), flevelT_sort (by otype) (by otype), h1, hsucc,
              lit_sub 1 1, zero_add (litTy 2), lit_sub 2 1, add_lit 1 2]
        exact Thm.refl (litTy 3))
    -- 4: constDF
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj => by
      refine cl_constDF_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k he1' he2' hA' wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [flevelP_liftN]; unfold flevelP; ointro_c _h1; ointro_c; ointro_c _h2
          olift_c he1'; olift_c he2'; olift_c hA'
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _h2
          have hdne_cl : dneS.ClosedN 0 := by simp [dneS, Obj.imp, Obj.neg, falseS, VExpr.lift, VExpr.liftN, liftVar, VExpr.ClosedN]
          have hdne_wf : ConstLevelsWF dneS := by simp [dneS, Obj.imp, Obj.neg, falseS, VExpr.lift, VExpr.liftN, liftVar, ConstLevelsWF, VLevel.WF]
          have h1 := flevelT_of_expr (.const dneName []) [] trivial (by simp [ConstLevelsWF]) (by otype : Tm env Γc (.bvar 1))
          have hT := flevelT_of_expr dneS [] hdne_cl hdne_wf (by otype : Tm env Γc (.bvar 1))
          have hv1 : Friedman.flevel [] (.const dneName []) = 0 := by simp [Friedman.flevel, dneName]
          have hvT : Friedman.flevel [] dneS = 1 := by simp [Friedman.flevel, dneS, Obj.imp, Obj.neg, falseS, VExpr.lift, VExpr.liftN, liftVar, VLevel.eval]
          rw [hv1] at h1; rw [hvT] at hT
          simp only [consLits, numT] at h1 hT
          refine Thm.conjI (by otype) (by otype) (by orw_ [he1', he2']) (by orw_ [he1', hA', h1, hT]; exact Thm.refl (litTy 1)))
        (fun Δ' k l1 l2 hl1 hl2 hle1 hlev he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [flevelP_liftN]; unfold flevelP; ointro_c _h1; ointro_c; ointro_c _h2
          olift_c he1'; olift_c he2'; olift_c hA'; olift_c hle1; olift_c hlev
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _h2
          have hfl1 : Thm env Γc (flevelT (recConstT (l1.lift.lift.lift)) (.bvar 1) =ₒ sub (levT (l1.lift.lift.lift)) (lit 1)) := by
            unfold recConstT; orw_ [flevelT_const (by otype) (by otype) (by otype), flevelConstT_rec (by otype)]
          have hfl2 : Thm env Γc (flevelT (recConstT (l2.lift.lift.lift)) (.bvar 1) =ₒ sub (levT (l2.lift.lift.lift)) (lit 1)) := by
            unfold recConstT; orw_ [flevelT_const (by otype) (by otype) (by otype), flevelConstT_rec (by otype)]
          have hflT : Thm env Γc (flevelT (recTyT (l1.lift.lift.lift)) (.bvar 1) =ₒ levT (l1.lift.lift.lift)) :=
            flevelT_recTyT (by otype) (by otype) hle1
          refine Thm.conjI (by otype) (by otype) ?_ ?_
          · orw_ [he1', he2', hfl1, hfl2, hlev]
          · orw_ [he1', hA', hfl1, hflT, succ_sub_one_of_le1 (by otype) hle1])
        (fun Δ' k he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [flevelP_liftN]; unfold flevelP; ointro_c _h1; ointro_c; ointro_c _h2
          olift_c he1'; olift_c he2'; olift_c hA'
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _h2
          have h1 := flevelT_of_expr Incomplete.succ [] trivial (by simp [Incomplete.succ, ConstLevelsWF]) (by otype : Tm env Γc (.bvar 1))
          have hT := flevelT_of_expr (.forallE nat nat) [] (by simp [nat, VExpr.ClosedN]) (by simp [nat, ConstLevelsWF]) (by otype : Tm env Γc (.bvar 1))
          have hv1 : Friedman.flevel [] Incomplete.succ = 1 := rfl
          have hvT : Friedman.flevel [] (.forallE nat nat) = 2 := rfl
          rw [hv1] at h1; rw [hvT] at hT; simp only [consLits, numT] at h1 hT
          refine Thm.conjI (by otype) (by otype) (by orw_ [he1', he2']) (by orw_ [he1', hA', h1, hT]; exact Thm.refl (litTy 2)))
        (fun Δ' k he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [flevelP_liftN]; unfold flevelP; ointro_c _h1; ointro_c; ointro_c _h2
          olift_c he1'; olift_c he2'; olift_c hA'
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _h2
          have h1 := flevelT_of_expr Incomplete.zero [] trivial (by simp [Incomplete.zero, ConstLevelsWF]) (by otype : Tm env Γc (.bvar 1))
          have hT := flevelT_of_expr nat [] trivial (by simp [nat, ConstLevelsWF]) (by otype : Tm env Γc (.bvar 1))
          have hv1 : Friedman.flevel [] Incomplete.zero = 1 := rfl
          have hvT : Friedman.flevel [] nat = 2 := rfl
          rw [hv1] at h1; rw [hvT] at hT; simp only [consLits, numT] at h1 hT
          refine Thm.conjI (by otype) (by otype) (by orw_ [he1', he2']) (by orw_ [he1', hA', h1, hT]; exact Thm.refl (litTy 2)))
        (fun Δ' k he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [flevelP_liftN]; unfold flevelP; ointro_c _h1; ointro_c; ointro_c _h2
          olift_c he1'; olift_c he2'; olift_c hA'
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _h2
          have h1 := flevelT_of_expr nat [] trivial (by simp [nat, ConstLevelsWF]) (by otype : Tm env Γc (.bvar 1))
          have hT := flevelT_of_expr (.sort (.succ .zero)) [] trivial (by simp [ConstLevelsWF, VLevel.WF]) (by otype : Tm env Γc (.bvar 1))
          have hv1 : Friedman.flevel [] nat = 2 := rfl
          have hvT : Friedman.flevel [] (.sort (.succ .zero)) = 3 := rfl
          rw [hv1] at h1; rw [hvT] at hT; simp only [consLits, numT] at h1 hT
          refine Thm.conjI (by otype) (by otype) (by orw_ [he1', he2']) (by orw_ [he1', hA', h1, hT]; exact Thm.refl (litTy 3))))
    -- 5: appDF
    (fun {Δ g D B f1 f2 a1 a2} hg hD hB hf1 hf2 ha1 ha2 _ _ ih1 ih2 => by
      unfold flevelP; ointro_c hcs; ointro_c; ointro_c hfl
      olift_c ih1; olift_c ih2; olift_c hcs
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hfl
      obtain ⟨hf_eq, hf_ty⟩ := specF (by otype : Tm env Γc (.bvar 1)) ih1 hcs hfl
      obtain ⟨_, ha_ty⟩ := specF (by otype : Tm env Γc (.bvar 1)) ih2 hcs hfl
      orw_ [flevelT_forallE (by otype) (by otype) (by otype)] at hf_ty
      have ha_sub : Thm env Γc (flevelT (a1.lift.lift.lift) (.bvar 1) =ₒ sub (flevelT (D.lift.lift.lift) (.bvar 1)) (lit 1)) := by
        orw_ [← ha_ty, sub_one_succ (by otype)]
      refine Thm.conjI (by otype) (by otype) ?_ ?_
      · orw_ [flevelT_app (by otype) (by otype) (by otype), flevelT_app (by otype) (by otype) (by otype), hf_eq]
      · orw_ [flevelT_app (by otype) (by otype) (by otype), flevelT_inst_zero_eq (by otype) (by otype) (by otype), ha_sub, hf_ty])
    -- 6: lamDF
    (fun {Δ g u D1 D2 b1 b2 B} hg hu hD1 hD2 hb1 hb2 hB hdD _ ih1 ih2 => by
      unfold flevelP; ointro_c hcs; ointro_c; ointro_c hfl
      olift_c ih1; olift_c ih2; olift_c hcs; olift_c hdD
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hfl
      obtain ⟨hD_eq, hD_ty⟩ := specF (by otype : Tm env Γc (.bvar 1)) ih1 hcs hfl
      obtain ⟨hD1s, _, hus⟩ := sortsOK_split (by otype) (by otype) (by otype)
        (bdefeq_sorts_ok_obj (by otype) (by otype) (by otype) (by otype) hdD hcs)
      orw_ [sortsOKT_sort (by otype)] at hus
      orw_ [flevelT_sort_eq_succ (by otype) (by otype) hus] at hD_ty
      have hD_lev := (succ_inj (by otype) (by otype)).mp hD_ty
      have hD1_ge : Thm env Γc (lit 1 ≤ₒ flevelT (D1.lift.lift.lift) (.bvar 1)) := by
        orw_ [hD_lev]; exact levT_ge1_of_le1 (by otype) hus
      have hcs' := CtxSortsOKT_cons (by otype) (by otype) hcs hD1s
      have hfl' := FLevelOKT_cons (by otype) (by otype) (by otype) hfl hD1_ge
      obtain ⟨hb_eq, hb_ty⟩ := specF (by otype : Tm env Γc (S (pair (sub (flevelT (D1.lift.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1)))) ih2 hcs' hfl'
      refine Thm.conjI (by otype) (by otype) ?_ ?_
      · orw_ [flevelT_lam (by otype) (by otype) (by otype), flevelT_lam (by otype) (by otype) (by otype), hb_eq, hD_eq]
      · orw_ [flevelT_lam (by otype) (by otype) (by otype), flevelT_forallE (by otype) (by otype) (by otype), hb_ty])
    -- 7: forallEDF
    (fun {Δ g u v D1 D2 B1 B2} hg hu hv hD1 hD2 hB1 hB2 hlu hlv hdD _ ih1 ih2 => by
      unfold flevelP; ointro_c hcs; ointro_c; ointro_c hfl
      olift_c ih1; olift_c ih2; olift_c hcs; olift_c hlu; olift_c hlv; olift_c hdD
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hfl
      obtain ⟨hD_eq, hD_ty⟩ := specF (by otype : Tm env Γc (.bvar 1)) ih1 hcs hfl
      obtain ⟨hD1s, _, _⟩ := sortsOK_split (by otype) (by otype) (by otype)
        (bdefeq_sorts_ok_obj (by otype) (by otype) (by otype) (by otype) hdD hcs)
      orw_ [flevelT_sort_eq_succ (by otype) (by otype) hlu] at hD_ty
      have hD_lev := (succ_inj (by otype) (by otype)).mp hD_ty
      have hD1_ge : Thm env Γc (lit 1 ≤ₒ flevelT (D1.lift.lift.lift) (.bvar 1)) := by
        orw_ [hD_lev]; exact levT_ge1_of_le1 (by otype) hlu
      have hcs' := CtxSortsOKT_cons (by otype) (by otype) hcs hD1s
      have hfl' := FLevelOKT_cons (by otype) (by otype) (by otype) hfl hD1_ge
      obtain ⟨hB_eq, hB_ty⟩ := specF (by otype : Tm env Γc (S (pair (sub (flevelT (D1.lift.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1)))) ih2 hcs' hfl'
      have him := levT_imax_of_le1 (by otype) (by otype) hlu hlv
      refine Thm.conjI (by otype) (by otype) ?_ ?_
      · orw_ [flevelT_forallE (by otype) (by otype) (by otype), flevelT_forallE (by otype) (by otype) (by otype), hB_eq, hD_eq]
      · orw_ [flevelT_forallE (by otype) (by otype) (by otype), flevelT_sort (by otype) (by otype), him,
              ← flevelT_sort (by otype) (by otype : Tm env Γc (S (pair (sub (flevelT (D1.lift.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1)))), hB_ty])
    -- 8: defeqDF
    (fun {Δ g u A1 A2 e1 e2} hg hu hA1 hA2 he1 he2 _ _ ih1 ih2 => by
      unfold flevelP; ointro_c hcs; ointro_c; ointro_c hfl
      olift_c ih1; olift_c ih2; olift_c hcs
      obtain ⟨hA_eq, _⟩ := specF (by otype : Tm env _ (.bvar 1)) ih1 hcs hfl
      obtain ⟨he_eq, he_ty⟩ := specF (by otype : Tm env _ (.bvar 1)) ih2 hcs hfl
      exact Thm.conjI (by otype) (by otype) he_eq (otrans he_ty hA_eq))
    -- 9: beta
    (fun {Δ g D b B a} hg hD hb hB ha _ hda ih1 ih2 => by
      unfold flevelP; ointro_c hcs; ointro_c; ointro_c hfl
      olift_c ih1; olift_c ih2; olift_c hcs; olift_c hda
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hfl
      obtain ⟨_, ha_ty⟩ := specF (by otype : Tm env Γc (.bvar 1)) ih2 hcs hfl
      obtain ⟨_, _, hDs⟩ := sortsOK_split (by otype) (by otype) (by otype)
        (bdefeq_sorts_ok_obj (by otype) (by otype) (by otype) (by otype) hda hcs)
      have hD1_ge : Thm env Γc (lit 1 ≤ₒ flevelT (D.lift.lift.lift) (.bvar 1)) := by
        orw_ [← ha_ty]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
      have ha_sub : Thm env Γc (flevelT (a.lift.lift.lift) (.bvar 1) =ₒ sub (flevelT (D.lift.lift.lift) (.bvar 1)) (lit 1)) := by
        orw_ [← ha_ty, sub_one_succ (by otype)]
      have hcs' := CtxSortsOKT_cons (by otype) (by otype) hcs hDs
      have hfl' := FLevelOKT_cons (by otype) (by otype) (by otype) hfl hD1_ge
      obtain ⟨_, hb_ty⟩ := specF (by otype : Tm env Γc (S (pair (sub (flevelT (D.lift.lift.lift) (.bvar 1)) (lit 1)) (.bvar 1)))) ih1 hcs' hfl'
      refine Thm.conjI (by otype) (by otype) ?_ ?_
      · orw_ [flevelT_app (by otype) (by otype) (by otype), flevelT_lam (by otype) (by otype) (by otype),
              flevelT_inst_zero_eq (by otype) (by otype) (by otype), ha_sub]
      · orw_ [flevelT_app (by otype) (by otype) (by otype), flevelT_lam (by otype) (by otype) (by otype),
              flevelT_inst_zero_eq (by otype) (by otype) (by otype), ha_sub, hb_ty])
    -- 10: eta
    (fun {Δ g e D B} hg he hD hB _ ih => by
      unfold flevelP; ointro_c hcs; ointro_c; ointro_c hfl
      olift_c ih; olift_c hcs
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hfl
      obtain ⟨_, he_ty⟩ := specF (by otype : Tm env Γc (.bvar 1)) ih hcs hfl
      have hl : Thm env Γc (flevelT (tagT 7 4 (pair (D.lift.lift.lift) (tagT 7 3 (pair (liftT (lit 1) (e.lift.lift.lift) zero) zero)))) (.bvar 1) =ₒ flevelT (e.lift.lift.lift) (.bvar 1)) := by
        orw_ [flevelT_lam (by otype) (by otype) (by otype), flevelT_app (by otype) Obj.zeroTy (by otype),
              flevelT_lift1_zero (by otype) (by otype) (by otype)]
      refine Thm.conjI (by otype) (by otype) hl ?_
      orw_ [hl]; exact he_ty)
    -- 11: proofIrrel
    (fun {Δ g p h1 h2} hg hp hh1 hh2 _ _ _ ih1 ih2 ih3 => by
      unfold flevelP; ointro_c hcs; ointro_c; ointro_c hfl
      olift_c ih1; olift_c ih2; olift_c ih3; olift_c hcs
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hfl
      obtain ⟨_, hp_ty⟩ := specF (by otype : Tm env Γc (.bvar 1)) ih1 hcs hfl
      obtain ⟨_, hh1_ty⟩ := specF (by otype : Tm env Γc (.bvar 1)) ih2 hcs hfl
      obtain ⟨_, hh2_ty⟩ := specF (by otype : Tm env Γc (.bvar 1)) ih3 hcs hfl
      have hfl1 : Thm env Γc (flevelT (lit 1) (.bvar 1) =ₒ lit 2) := by
        orw_ [← tag7_1_zero, flevelT_sort Obj.zeroTy (by otype), levT_zero, lit_sub 1 1, zero_add (litTy 2)]
      orw_ [hfl1] at hp_ty
      have hp1 := (succ_inj (by otype) (litTy 1)).mp hp_ty
      orw_ [hp1] at hh1_ty
      orw_ [hp1] at hh2_ty
      have h10 := (succ_inj (by otype) Obj.zeroTy).mp hh1_ty
      have h20 := (succ_inj (by otype) Obj.zeroTy).mp hh2_ty
      refine Thm.conjI (by otype) (by otype) (by orw_ [h10, h20]) ?_
      orw_ [h10, hp1]; exact Thm.refl (litTy 1))
    -- 12: extra
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj => by
      refine cl_extra_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k u hu hle1 he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [flevelP_liftN]; unfold flevelP; ointro_c _h1; ointro_c; ointro_c _h2
          olift_c he1'; olift_c he2'; olift_c hA'; olift_c hle1
          obtain ⟨h1, h2, h3⟩ := flevelT_iotaSuccT (by otype) (by otype : Tm env _ (.bvar 1)) hle1
          refine Thm.conjI (by otype) (by otype) (by orw_ [he1', he2', h1, h2]) ?_
          orw_ [he1', hA', h1, h3, succ_sub_one_of_le1 (by otype) hle1])
        (fun Δ' k u hu hle1 he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [flevelP_liftN]; unfold flevelP; ointro_c _h1; ointro_c; ointro_c _h2
          olift_c he1'; olift_c he2'; olift_c hA'; olift_c hle1
          obtain ⟨h1, h2, h3⟩ := flevelT_iotaZeroT (by otype) (by otype : Tm env _ (.bvar 1)) hle1
          refine Thm.conjI (by otype) (by otype) (by orw_ [he1', he2', h1, h2]) ?_
          orw_ [he1', hA', h1, h3, succ_sub_one_of_le1 (by otype) hle1]))
    hg he1 he2 hT hd
  exact specF hγ hP hcs hfl

end FLevelProof

/-! ### Part 5: Theorem A (`er_sound_obj`) -/

section ErSoundProof
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

private theorem bcongr {Δ : List VExpr} {T : Tables} {g g' e1 e1' e2 e2' A A' : VExpr}
    (eg : Thm env Δ (g =ₒ g')) (ee1 : Thm env Δ (e1 =ₒ e1'))
    (ee2 : Thm env Δ (e2 =ₒ e2')) (eA : Thm env Δ (A =ₒ A'))
    (h : Thm env Δ (BDeriv T g e1 e2 A))
    (hg : Tm env Δ g := by otype) (hg' : Tm env Δ g' := by otype)
    (he1 : Tm env Δ e1 := by otype) (he1' : Tm env Δ e1' := by otype)
    (he2 : Tm env Δ e2 := by otype) (he2' : Tm env Δ e2' := by otype)
    (hA : Tm env Δ A := by otype) (hA' : Tm env Δ A' := by otype) :
    Thm env Δ (BDeriv T g' e1' e2' A') :=
  BDeriv.congr hg hg' he1 he1' he2 he2' hA hA' eg ee1 ee2 eA h

private theorem bcongr_ctx {Δ : List VExpr} {T : Tables} {g g' e1 e2 A : VExpr}
    (eg : Thm env Δ (g =ₒ g')) (h : Thm env Δ (BDeriv T g e1 e2 A))
    (hg : Tm env Δ g := by otype) (hg' : Tm env Δ g' := by otype)
    (he1 : Tm env Δ e1 := by otype) (he2 : Tm env Δ e2 := by otype) (hA : Tm env Δ A := by otype) :
    Thm env Δ (BDeriv T g' e1 e2 A) :=
  BDeriv.congr hg hg' he1 he1 he2 he2 hA hA eg (Thm.refl he1) (Thm.refl he2) (Thm.refl hA) h

private theorem bcongr_ty {Δ : List VExpr} {T : Tables} {g e1 e2 A A' : VExpr}
    (eA : Thm env Δ (A =ₒ A')) (h : Thm env Δ (BDeriv T g e1 e2 A))
    (hg : Tm env Δ g := by otype) (he1 : Tm env Δ e1 := by otype) (he2 : Tm env Δ e2 := by otype)
    (hA : Tm env Δ A := by otype) (hA' : Tm env Δ A' := by otype) :
    Thm env Δ (BDeriv T g e1 e2 A') :=
  BDeriv.congr hg hg he1 he1 he2 he2 hA hA' (Thm.refl hg) (Thm.refl he1) (Thm.refl he2) eA h

private theorem bcongr_tmt {Δ : List VExpr} {T : Tables} {g e1 e1' e2 e2' A A' : VExpr}
    (ee1 : Thm env Δ (e1 =ₒ e1')) (ee2 : Thm env Δ (e2 =ₒ e2')) (eA : Thm env Δ (A =ₒ A'))
    (h : Thm env Δ (BDeriv T g e1 e2 A))
    (hg : Tm env Δ g := by otype) (he1 : Tm env Δ e1 := by otype) (he1' : Tm env Δ e1' := by otype)
    (he2 : Tm env Δ e2 := by otype) (he2' : Tm env Δ e2' := by otype)
    (hA : Tm env Δ A := by otype) (hA' : Tm env Δ A' := by otype) :
    Thm env Δ (BDeriv T g e1' e2' A') :=
  BDeriv.congr hg hg he1 he1' he2 he2' hA hA' (Thm.refl hg) ee1 ee2 eA h

private theorem bsymm {Δ : List VExpr} {T : Tables} {g e1 e2 A : VExpr}
    (h : Thm env Δ (BDeriv T g e1 e2 A))
    (hg : Tm env Δ g := by otype) (he1 : Tm env Δ e1 := by otype)
    (he2 : Tm env Δ e2 := by otype) (hA : Tm env Δ A := by otype) :
    Thm env Δ (BDeriv T g e2 e1 A) :=
  BDeriv.symm hg he2 he1 hA h

private theorem btrans {Δ : List VExpr} {T : Tables} {g e1 m e2 A : VExpr}
    (h1 : Thm env Δ (BDeriv T g e1 m A)) (h2 : Thm env Δ (BDeriv T g m e2 A))
    (hg : Tm env Δ g := by otype) (he1 : Tm env Δ e1 := by otype)
    (hm : Tm env Δ m := by otype) (he2 : Tm env Δ e2 := by otype) (hA : Tm env Δ A := by otype) :
    Thm env Δ (BDeriv T g e1 e2 A) :=
  BDeriv.trans hg he1 hm he2 hA h1 h2

private theorem bweak1 {Δ : List VExpr} {g e1 e2 A D k : VExpr}
    (hD : Tm env Δ D) (hk : Tm env Δ k) (hd : Thm env Δ (BDeriv natT g e1 e2 A))
    (hg : Tm env Δ g := by otype) (he1 : Tm env Δ e1 := by otype)
    (he2 : Tm env Δ e2 := by otype) (hA : Tm env Δ A := by otype) :
    Thm env Δ (BDeriv natT (insCtxT D g k) (liftT (lit 1) e1 k) (liftT (lit 1) e2 k) (liftT (lit 1) A k)) :=
  BDeriv.weak1 natT_consts_closed natT_rules_closed hg he1 he2 hA hD hk hd

private theorem binst0 {Δ : List VExpr} {g D e1 e2 A a : VExpr}
    (hd : Thm env Δ (BDeriv natT (S (pair D g)) e1 e2 A))
    (ha : Thm env Δ (BDeriv natT g a a D))
    (hg : Tm env Δ g := by otype) (hD : Tm env Δ D := by otype)
    (he1 : Tm env Δ e1 := by otype) (he2 : Tm env Δ e2 := by otype)
    (hA : Tm env Δ A := by otype) (haT : Tm env Δ a := by otype) :
    Thm env Δ (BDeriv natT g (instT e1 a zero) (instT e2 a zero) (instT A a zero)) :=
  BDeriv.inst0 natT_consts_closed natT_rules_closed hg hD he1 he2 hA haT hd ha

private theorem bbvar {Δ : List VExpr} {T : Tables} {g i A : VExpr}
    (hlook : Thm env Δ (lookT g i =ₒ S A))
    (hg : Tm env Δ g := by otype) (hi : Tm env Δ i := by otype) (hA : Tm env Δ A := by otype) :
    Thm env Δ (BDeriv T g (tagT 7 0 i) (tagT 7 0 i) A) :=
  BDeriv.bvar hg hi hA hlook

private theorem bdefeqDF {Δ : List VExpr} {T : Tables} {g u A B e1 e2 : VExpr}
    (h1 : Thm env Δ (BDeriv T g A B (tagT 7 1 u)))
    (h2 : Thm env Δ (BDeriv T g e1 e2 A))
    (hg : Tm env Δ g := by otype) (hu : Tm env Δ u := by otype)
    (hA : Tm env Δ A := by otype) (hB : Tm env Δ B := by otype)
    (he1 : Tm env Δ e1 := by otype) (he2 : Tm env Δ e2 := by otype) :
    Thm env Δ (BDeriv T g e1 e2 B) :=
  BDeriv.defeqDF hg hu hA hB he1 he2 h1 h2

private theorem bappDF {Δ : List VExpr} {T : Tables} {g A B f f' a a' : VExpr}
    (h1 : Thm env Δ (BDeriv T g f f' (tagT 7 5 (pair A B))))
    (h2 : Thm env Δ (BDeriv T g a a' A))
    (hg : Tm env Δ g := by otype) (hA : Tm env Δ A := by otype) (hB : Tm env Δ B := by otype)
    (hf : Tm env Δ f := by otype) (hf' : Tm env Δ f' := by otype)
    (ha : Tm env Δ a := by otype) (ha' : Tm env Δ a' := by otype) :
    Thm env Δ (BDeriv T g (tagT 7 3 (pair f a)) (tagT 7 3 (pair f' a')) (instT B a zero)) :=
  BDeriv.appDF hg hA hB hf hf' ha ha' h1 h2

private theorem blamDF {Δ : List VExpr} {T : Tables} {g u A A' b b' B : VExpr}
    (h1 : Thm env Δ (BDeriv T g A A' (tagT 7 1 u)))
    (h2 : Thm env Δ (BDeriv T (S (pair A g)) b b' B))
    (hg : Tm env Δ g := by otype) (hu : Tm env Δ u := by otype)
    (hA : Tm env Δ A := by otype) (hA' : Tm env Δ A' := by otype)
    (hb : Tm env Δ b := by otype) (hb' : Tm env Δ b' := by otype) (hB : Tm env Δ B := by otype) :
    Thm env Δ (BDeriv T g (tagT 7 4 (pair A b)) (tagT 7 4 (pair A' b')) (tagT 7 5 (pair A B))) :=
  BDeriv.lamDF hg hu hA hA' hb hb' hB h1 h2

private theorem bforallEDF {Δ : List VExpr} {T : Tables} {g u v A A' B B' : VExpr}
    (hu0 : Thm env Δ (le1T u =ₒ zero)) (hv0 : Thm env Δ (le1T v =ₒ zero))
    (h1 : Thm env Δ (BDeriv T g A A' (tagT 7 1 u)))
    (h2 : Thm env Δ (BDeriv T (S (pair A g)) B B' (tagT 7 1 v)))
    (hg : Tm env Δ g := by otype) (hu : Tm env Δ u := by otype) (hv : Tm env Δ v := by otype)
    (hA : Tm env Δ A := by otype) (hA' : Tm env Δ A' := by otype)
    (hB : Tm env Δ B := by otype) (hB' : Tm env Δ B' := by otype) :
    Thm env Δ (BDeriv T g (tagT 7 5 (pair A B)) (tagT 7 5 (pair A' B')) (tagT 7 1 (tagT 4 3 (pair u v)))) :=
  BDeriv.forallEDF hg hu hv hA hA' hB hB' hu0 hv0 h1 h2

private theorem bbeta {Δ : List VExpr} {T : Tables} {g D b B a : VExpr}
    (h1 : Thm env Δ (BDeriv T (S (pair D g)) b b B))
    (h2 : Thm env Δ (BDeriv T g a a D))
    (hg : Tm env Δ g := by otype) (hD : Tm env Δ D := by otype)
    (hb : Tm env Δ b := by otype) (hB : Tm env Δ B := by otype) (ha : Tm env Δ a := by otype) :
    Thm env Δ (BDeriv T g (tagT 7 3 (pair (tagT 7 4 (pair D b)) a)) (instT b a zero) (instT B a zero)) :=
  BDeriv.beta hg hD hb hB ha h1 h2

private theorem betaDF {Δ : List VExpr} {T : Tables} {g e D B : VExpr}
    (h : Thm env Δ (BDeriv T g e e (tagT 7 5 (pair D B))))
    (hg : Tm env Δ g := by otype) (he : Tm env Δ e := by otype)
    (hD : Tm env Δ D := by otype) (hB : Tm env Δ B := by otype) :
    Thm env Δ (BDeriv T g (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))) e (tagT 7 5 (pair D B))) :=
  BDeriv.eta hg he hD hB h

private theorem bproofIrrel {Δ : List VExpr} {T : Tables} {g p h1 h2 : VExpr}
    (hp : Thm env Δ (BDeriv T g p p (lit 1)))
    (hd1 : Thm env Δ (BDeriv T g h1 h1 p)) (hd2 : Thm env Δ (BDeriv T g h2 h2 p))
    (hg : Tm env Δ g := by otype) (hpT : Tm env Δ p := by otype)
    (hh1 : Tm env Δ h1 := by otype) (hh2 : Tm env Δ h2 := by otype) :
    Thm env Δ (BDeriv T g h1 h2 p) :=
  BDeriv.proofIrrel hg hpT hh1 hh2 hp hd1 hd2

private noncomputable def erSoundP (encA : Nat) (g e1 e2 T : VExpr) : VExpr :=
  CtxSortsOKT g →ₒ ∀ₒ γ, FLevelOKT g.lift γ →ₒ lit 1 ≤ₒ flevelT e1.lift γ →ₒ
    BDeriv natT (erCtxT encA g.lift γ) (erT encA e1.lift γ) (erT encA e2.lift γ) (erT encA T.lift γ)

@[obj_simp] private theorem erSoundP_liftN (encA : Nat) (g e1 e2 T : VExpr) (n k : Nat) :
    (erSoundP encA g e1 e2 T).liftN n k = erSoundP encA (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (T.liftN n k) := by
  simp only [erSoundP, imp_liftN, CtxSortsOKT_liftN, all_liftN_nr, FLevelOKT_liftN,
    EqN_liftN, sub_liftN, zero_liftN, lit_liftN, flevelT_liftN, BDeriv_liftN, erCtxT_liftN, erT_liftN,
    VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] private theorem erSoundP_inst (encA : Nat) (g e1 e2 T x : VExpr) (k : Nat) :
    (erSoundP encA g e1 e2 T).inst x k = erSoundP encA (g.inst x k) (e1.inst x k) (e2.inst x k) (T.inst x k) := by
  simp only [erSoundP, imp_inst, CtxSortsOKT_inst, all_inst_nr, FLevelOKT_inst,
    EqN_inst, sub_inst, zero_inst, lit_inst, flevelT_inst, BDeriv_inst, erCtxT_inst, erT_inst,
    VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ, ite_true]

private theorem specEr {encA : Nat} {Δ : List VExpr} {g e1 e2 T γ : VExpr}
    (hγ : Tm env Δ γ) (hp : Thm env Δ (erSoundP encA g e1 e2 T))
    (hcs : Thm env Δ (CtxSortsOKT g)) (hfl : Thm env Δ (FLevelOKT g γ))
    (hge : Thm env Δ (lit 1 ≤ₒ flevelT e1 γ)) :
    Thm env Δ (BDeriv natT (erCtxT encA g γ) (erT encA e1 γ) (erT encA e2 γ) (erT encA T γ)) := by
  have s1 := Thm.allE (hp.mp hcs) hγ
  simp only [VExpr_lift_nr, obj_simp] at s1
  exact (s1.mp hfl).mp hge

private theorem levT_ge1_of_le1' {Δ : List VExpr} {u : VExpr} (hu : Tm env Δ u)
    (hle : Thm env Δ (le1T u =ₒ zero)) : Thm env Δ (lit 1 ≤ₒ levT u) := by
  have hd := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp hle
  refine Thm.disjEH (by otype) (by otype) (by otype) hd
    (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact le_refl (litTy 1))
    (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact le_succ (litTy 1))

private theorem sub_pos_of_ge2 {Δ : List VExpr} {x : VExpr} (hx : Tm env Δ x)
    (h : Thm env Δ (lit 2 ≤ₒ x)) : Thm env Δ (S (sub (sub x (lit 1)) (lit 1)) =ₒ sub x (lit 1)) := by
  have hpos : Thm env Δ (lit 1 ≤ₒ x) := le_trans (litTy 1) (litTy 2) hx (le_succ (litTy 1)) h
  have hge1 : Thm env Δ (lit 1 ≤ₒ sub x (lit 1)) := by
    refine le_of_succ_le_succ (litTy 1) (by otype) ?_
    orw_ [succ_sub_one_of_pos hx hpos]; exact h
  exact succ_sub_one_of_pos (by otype) hge1

private theorem eq_one_of_ge1_sub0 {Δ : List VExpr} {x : VExpr} (hx : Tm env Δ x)
    (hge : Thm env Δ (lit 1 ≤ₒ x)) (hsub0 : Thm env Δ (sub x (lit 1) =ₒ zero)) :
    Thm env Δ (x =ₒ lit 1) := by
  have h1 := succ_sub_one_of_pos hx hge
  orw_ [hsub0] at h1
  exact osymm h1

private theorem erT_forallE_11 {encA : Nat} {Δ : List VExpr} {D B γ : VExpr}
    (hD : Tm env Δ D) (hB : Tm env Δ B) (hγ : Tm env Δ γ)
    (hD0 : Thm env Δ (sub (flevelT D γ) (lit 1) =ₒ zero))
    (hB1 : Thm env Δ (flevelT B (S (pair zero γ)) =ₒ lit 1)) :
    Thm env Δ (erT encA (tagT 7 5 (pair D B)) γ =ₒ
      tagT 7 5 (pair (ElT encA (erT encA D γ)) (ElT encA (erT encA B (S (pair zero γ)))))) := by
  have hB1' : Thm env Δ (flevelT B (S (pair (sub (flevelT D γ) (lit 1)) γ)) =ₒ lit 1) := by
    orw_ [hD0]; exact hB1
  orw_ [erT_forallE hD hB hγ, hB1', ifzT_eq_succ (litTy 1) Obj.zeroTy trueITTy (by otype) (Thm.refl (litTy 1)),
        lit_sub 1 1, ifzT_zero (by otype) (by otype), hD0, ifzT_zero (by otype) (by otype)]

private theorem erT_forallE_21 {encA : Nat} {Δ : List VExpr} {D B γ k : VExpr}
    (hD : Tm env Δ D) (hB : Tm env Δ B) (hγ : Tm env Δ γ) (hk : Tm env Δ k)
    (hDk : Thm env Δ (sub (flevelT D γ) (lit 1) =ₒ S k))
    (hB1 : Thm env Δ (flevelT B (S (pair (sub (flevelT D γ) (lit 1)) γ)) =ₒ lit 1)) :
    Thm env Δ (erT encA (tagT 7 5 (pair D B)) γ =ₒ
      tagT 7 5 (pair (erT encA D γ) (ElT encA (erT encA B (S (pair (sub (flevelT D γ) (lit 1)) γ)))))) := by
  orw_ [erT_forallE hD hB hγ, hB1, ifzT_eq_succ (litTy 1) Obj.zeroTy trueITTy (by otype) (Thm.refl (litTy 1)),
        lit_sub 1 1, ifzT_zero (by otype) (by otype),
        ifzT_eq_succ (by otype) hk (by otype) (by otype) hDk]

private theorem erT_forallE_12 {encA : Nat} {Δ : List VExpr} {D B γ : VExpr}
    (hD : Tm env Δ D) (hB : Tm env Δ B) (hγ : Tm env Δ γ)
    (hD0 : Thm env Δ (sub (flevelT D γ) (lit 1) =ₒ zero))
    (hB2 : Thm env Δ (lit 2 ≤ₒ flevelT B (S (pair zero γ)))) :
    Thm env Δ (erT encA (tagT 7 5 (pair D B)) γ =ₒ
      tagT 7 5 (pair trueST (erT encA B (S (pair zero γ))))) := by
  have hB2' : Thm env Δ (lit 2 ≤ₒ flevelT B (S (pair (sub (flevelT D γ) (lit 1)) γ))) := by
    orw_ [hD0]; exact hB2
  have hB_pos : Thm env Δ (lit 1 ≤ₒ flevelT B (S (pair (sub (flevelT D γ) (lit 1)) γ))) :=
    le_trans (litTy 1) (litTy 2) (by otype) (le_succ (litTy 1)) hB2'
  have hBs := succ_sub_one_of_pos (by otype) hB_pos
  have hBss := sub_pos_of_ge2 (by otype) hB2'
  orw_ [erT_forallE hD hB hγ, ← hBs, ifzT_succ (by otype) trueITTy (by otype),
        sub_one_succ (by otype), ← hBss, ifzT_succ (by otype) (by otype) (by otype),
        hD0, ifzT_zero (by otype) (by otype)]

private theorem erT_forallE_22 {encA : Nat} {Δ : List VExpr} {D B γ k : VExpr}
    (hD : Tm env Δ D) (hB : Tm env Δ B) (hγ : Tm env Δ γ) (hk : Tm env Δ k)
    (hDk : Thm env Δ (sub (flevelT D γ) (lit 1) =ₒ S k))
    (hB2 : Thm env Δ (lit 2 ≤ₒ flevelT B (S (pair (sub (flevelT D γ) (lit 1)) γ)))) :
    Thm env Δ (erT encA (tagT 7 5 (pair D B)) γ =ₒ
      tagT 7 5 (pair (erT encA D γ) (erT encA B (S (pair (sub (flevelT D γ) (lit 1)) γ))))) := by
  have hB_pos : Thm env Δ (lit 1 ≤ₒ flevelT B (S (pair (sub (flevelT D γ) (lit 1)) γ))) :=
    le_trans (litTy 1) (litTy 2) (by otype) (le_succ (litTy 1)) hB2
  have hBs := succ_sub_one_of_pos (by otype) hB_pos
  have hBss := sub_pos_of_ge2 (by otype) hB2
  orw_ [erT_forallE hD hB hγ, ← hBs, ifzT_succ (by otype) trueITTy (by otype),
        sub_one_succ (by otype), ← hBss, ifzT_succ (by otype) (by otype) (by otype),
        ifzT_eq_succ (by otype) hk (by otype) (by otype) hDk]

private theorem erT_lam_0 {encA : Nat} {Δ : List VExpr} {D b γ : VExpr}
    (hD : Tm env Δ D) (hb : Tm env Δ b) (hγ : Tm env Δ γ)
    (hD0 : Thm env Δ (sub (flevelT D γ) (lit 1) =ₒ zero))
    (hb1 : Thm env Δ (lit 1 ≤ₒ flevelT b (S (pair zero γ)))) :
    Thm env Δ (erT encA (tagT 7 4 (pair D b)) γ =ₒ
      tagT 7 4 (pair trueST (erT encA b (S (pair zero γ))))) := by
  have hb1' : Thm env Δ (lit 1 ≤ₒ flevelT b (S (pair (sub (flevelT D γ) (lit 1)) γ))) := by
    orw_ [hD0]; exact hb1
  have hbs := succ_sub_one_of_pos (by otype) hb1'
  orw_ [erT_lam hD hb hγ, ← hbs, ifzT_succ (by otype) trueITTy (by otype),
        hD0, ifzT_zero (by otype) (by otype)]

private theorem erT_lam_S {encA : Nat} {Δ : List VExpr} {D b γ k : VExpr}
    (hD : Tm env Δ D) (hb : Tm env Δ b) (hγ : Tm env Δ γ) (hk : Tm env Δ k)
    (hDk : Thm env Δ (sub (flevelT D γ) (lit 1) =ₒ S k))
    (hb1 : Thm env Δ (lit 1 ≤ₒ flevelT b (S (pair (sub (flevelT D γ) (lit 1)) γ)))) :
    Thm env Δ (erT encA (tagT 7 4 (pair D b)) γ =ₒ
      tagT 7 4 (pair (erT encA D γ) (erT encA b (S (pair (sub (flevelT D γ) (lit 1)) γ))))) := by
  have hbs := succ_sub_one_of_pos (by otype) hb1
  orw_ [erT_lam hD hb hγ, ← hbs, ifzT_succ (by otype) trueITTy (by otype),
        ifzT_eq_succ (by otype) hk (by otype) (by otype) hDk]

private theorem erT_app_pos {encA : Nat} {Δ : List VExpr} {f a γ : VExpr}
    (hf : Tm env Δ f) (ha : Tm env Δ a) (hγ : Tm env Δ γ)
    (hf1 : Thm env Δ (lit 1 ≤ₒ flevelT f γ)) :
    Thm env Δ (erT encA (tagT 7 3 (pair f a)) γ =ₒ
      tagT 7 3 (pair (erT encA f γ) (erT encA a γ))) := by
  have hfs := succ_sub_one_of_pos (by otype) hf1
  orw_ [erT_app hf ha hγ, ← hfs, ifzT_succ (by otype) trueITTy (by otype)]

private theorem erT_lift1_zero_inst_trueI {A : VExpr} (hAc : A.ClosedN 0) {Δ : List VExpr} {B γ : VExpr}
    (hB : Tm env Δ B) (hγ : Tm env Δ γ) :
    Thm env Δ (instT (liftT (lit 1) (erT (encExpr A) B (S (pair zero γ))) (lit 1)) trueIT zero =ₒ
      erT (encExpr A) B (S (pair zero γ))) := by
  have hli := liftT_instT (by otype : Tm env Δ (erT (encExpr A) B (S (pair zero γ)))) trueITTy
    Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy)
  have hfix : Thm env Δ (liftT (lit 1) (instT (erT (encExpr A) B (S (pair zero γ))) trueIT zero) zero =ₒ
      erT (encExpr A) B (S (pair zero γ))) := by
    have h := (erT_lift1_inst_zero (env := env) hAc).weak0 (Γ := Δ)
    have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE h hB) trueITTy) Obj.zeroTy)
      (by otype : Tm env Δ (S (pair zero γ)))
    onorm_c at s
    exact s.mp (nthLvlT_zero_cons Obj.zeroTy hγ)
  orw_ [sub_zero Obj.zeroTy, liftT_trueIT (litTy 1) Obj.zeroTy] at hli
  exact otrans (osymm hli) hfix

private theorem liftN4_inst_cancel (e x : VExpr) (k : Nat) :
    (VExpr.liftN 4 (VExpr.liftN (k + 1) e 0) 1).inst x 0 = (e.liftN k 0).lift.lift.lift.lift := by
  have h1 : VExpr.liftN (k + 1) e 0 = VExpr.liftN 1 (VExpr.liftN k e 0) 0 := by
    rw [VExpr.liftN_liftN, Nat.add_comm]
  rw [h1, liftN_lift_succ, ← VExpr.lift, inst_lift]
  simp only [VExpr.lift, VExpr.liftN_liftN]

private theorem mkNat_spec4 {Δ : List VExpr} {e1 e2 B g' : VExpr} {k : Nat}
    (hmk : Thm env Δ (∀ₒ g, BDeriv natT g (VExpr.liftN 4 (e1.liftN (k + 1) 0) 1) (VExpr.liftN 4 (e2.liftN (k + 1) 0) 1) (VExpr.liftN 4 (B.liftN (k + 1) 0) 1)))
    (hg' : Tm env Δ g') :
    Thm env Δ (BDeriv natT g' (e1.liftN k 0).lift.lift.lift.lift (e2.liftN k 0).lift.lift.lift.lift (B.liftN k 0).lift.lift.lift.lift) := by
  have h := Thm.allE hmk hg'
  simp only [BDeriv_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_true, ite_false, VExpr.liftN_zero, liftN4_inst_cancel] at h
  exact h

private theorem tag7_0_zero {Δ : List VExpr} : Thm env Δ (tagT 7 0 zero =ₒ zero) := by
  unfold tagT; rw [lit_zero]; orw_ [mul_zero, add_zero]

private theorem erT_zero_bvar {encA : Nat} {Δ : List VExpr} {γ : VExpr} (hγ : Tm env Δ γ) :
    Thm env Δ (erT encA zero γ =ₒ ifzT (nthLvlT zero γ) trueIT zero) := by
  have h1 := Thm.congr (f := erT encA (.bvar 0) γ.lift) (by otype) Obj.zeroTy
    (by otype : Tm env Δ (tagT 7 0 zero)) (osymm tag7_0_zero)
  simp only [erT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_true, ite_false, VExpr.liftN_zero, inst_lift] at h1
  have h2 := erT_bvar (encA := encA) Obj.zeroTy hγ
  have h3 := ifzT_congr_b (by otype : Tm env Δ (nthLvlT zero γ)) trueITTy
    (by otype : Tm env Δ (tagT 7 0 zero)) Obj.zeroTy tag7_0_zero
  exact otrans h1 (otrans h2 h3)

private theorem erSoundP_ty (encA : Nat) {Δ : List VExpr} {g e1 e2 T : VExpr}
    (hg : Tm env Δ g) (he1 : Tm env Δ e1) (he2 : Tm env Δ e2) (hT : Tm env Δ T) :
    env.HasType Δ (erSoundP encA g e1 e2 T) (.sort .zero) := by
  unfold erSoundP; otype

private theorem er_sound_constDF {A : VExpr} (hAc : A.ClosedN 0) {Δ : List VExpr} {c g e1 e2 B : VExpr}
    (hc : Tm env Δ c) (hg : Tm env Δ g) (he1 : Tm env Δ e1) (he2 : Tm env Δ e2) (hB : Tm env Δ B)
    (htag : Thm env Δ (mod 16 c =ₒ lit 4)) (hcert : Thm env Δ (certT clT (fun _ => true) c =ₒ zero))
    (hleaf : Thm env Δ (leafT c =ₒ zero)) (hj : Thm env Δ (jT c =ₒ judgT g e1 e2 B)) :
    Thm env Δ (erSoundP (encExpr A) g e1 e2 B) := by
  refine cl_constDF_elim hc hg he1 he2 hB (erSoundP_ty (encExpr A) hg he1 he2 hB) htag hcert hleaf hj
    -- dne: flevel = 0, impossible
    (fun Δ' k he1' _ _ wkT _ => by
      have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hB := wkT hB
      rw [erSoundP_liftN]; unfold erSoundP; ointro_c _h1; ointro_c; ointro_c _h2; ointro_c hge
      olift_c he1'
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hge
      have h1 := flevelT_of_expr (.const dneName []) [] trivial (by simp [ConstLevelsWF]) (by otype : Tm env Γc (.bvar 2))
      have hv : Friedman.flevel [] (.const dneName []) = 0 := by simp [Friedman.flevel, dneName]
      rw [hv] at h1
      simp only [consLits, numT] at h1
      orw_ [he1', h1] at hge
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hge) (by otype))
    -- Nat.rec
    (fun Δ' k l1 l2 hl1 hl2 hle1 hlev he1' he2' hB' mkNat wkT _ => by
      have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hB := wkT hB
      rw [erSoundP_liftN]; unfold erSoundP; ointro_c _h1; ointro_c; ointro_c _h2; ointro_c hge
      olift_c he1'; olift_c he2'; olift_c hB'; olift_c hle1; olift_c hlev; olift_c mkNat
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hge
      have hnat0 := mkNat_spec4 mkNat (by otype : Tm env Γc (erCtxT (encExpr A) ((g.liftN k 0).lift.lift.lift.lift) (.bvar 2)))
      have hl1' : Tm env Γc (l1.lift.lift.lift.lift) := by otype
      have hd := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hl1')).mp hle1
      refine Thm.disjEH (by otype) (by otype) (by otype) hd
        (fun h1 => by
          onorm_c at h1 ⊢
          olift_c hge; olift_c he1'
          let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) h1
          have hfl0 : Thm env Γc1 (flevelT (recConstT (l1.lift.lift.lift.lift.lift)) (.bvar 3) =ₒ zero) := by
            unfold recConstT
            orw_ [flevelT_const, flevelConstT_rec, h1, lit_sub 1 1]
          orw_ [he1', hfl0] at hge
          exact Thm.exfalso (not_lt_zero Obj.zeroTy hge) (by otype))
        (fun h2 => by
          onorm_c at h2 ⊢
          olift_c he1'; olift_c he2'; olift_c hB'; olift_c hlev; olift_c hnat0
          let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
          have h2b : Thm env Γc1 (levT (l2.lift.lift.lift.lift.lift) =ₒ lit 2) := otrans (osymm hlev) h2
          have her1 : Thm env Γc1 (erT (encExpr A) (recConstT (l1.lift.lift.lift.lift.lift)) (.bvar 3) =ₒ recConstT (l1.lift.lift.lift.lift.lift)) := by
            unfold recConstT
            orw_ [erT_const, flevelConstT_rec, h2, lit_sub 2 1, ifzT_eq_succ (litTy 1) Obj.zeroTy trueITTy (by otype) (Thm.refl (litTy 1))]
          have her2 : Thm env Γc1 (erT (encExpr A) (recConstT (l2.lift.lift.lift.lift.lift)) (.bvar 3) =ₒ recConstT (l2.lift.lift.lift.lift.lift)) := by
            unfold recConstT
            orw_ [erT_const, flevelConstT_rec, h2b, lit_sub 2 1, ifzT_eq_succ (litTy 1) Obj.zeroTy trueITTy (by otype) (Thm.refl (litTy 1))]
          have herT := erT_recTyT_two hAc (by otype : Tm env Γc1 (l1.lift.lift.lift.lift.lift)) (by otype : Tm env Γc1 (.bvar 3)) h2
          exact bcongr_tmt (by orw_ [he1', her1]) (by orw_ [he2', her2]) (by orw_ [hB', herT]) hnat0))
    -- Nat.succ
    (fun Δ' k he1' he2' hB' mkNat wkT _ => by
      have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hB := wkT hB
      rw [erSoundP_liftN]; unfold erSoundP; ointro_c _h1; ointro_c; ointro_c _h2; ointro_c _h3
      olift_c he1'; olift_c he2'; olift_c hB'; olift_c mkNat
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _h3
      have hnat := mkNat_spec4 mkNat (by otype : Tm env Γc (erCtxT (encExpr A) ((g.liftN k 0).lift.lift.lift.lift) (.bvar 2)))
      have her1 := erT_of_expr hAc Incomplete.succ [] trivial (by simp [Incomplete.succ, ConstLevelsWF]) (by otype : Tm env Γc (.bvar 2))
      have herT := erT_of_expr hAc (.forallE nat nat) [] (by simp [nat, VExpr.ClosedN]) (by simp [nat, ConstLevelsWF]) (by otype : Tm env Γc (.bvar 2))
      have hv1 : Friedman.er A [] Incomplete.succ = Incomplete.succ := rfl
      have hvT : Friedman.er A [] (.forallE nat nat) = .forallE nat nat := rfl
      rw [hv1] at her1; rw [hvT] at herT; simp only [consLits, numT] at her1 herT
      exact bcongr_tmt (by orw_ [he1', her1]) (by orw_ [he2', her1]) (by orw_ [hB', herT]) hnat)
    -- Nat.zero
    (fun Δ' k he1' he2' hB' mkNat wkT _ => by
      have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hB := wkT hB
      rw [erSoundP_liftN]; unfold erSoundP; ointro_c _h1; ointro_c; ointro_c _h2; ointro_c _h3
      olift_c he1'; olift_c he2'; olift_c hB'; olift_c mkNat
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _h3
      have hnat := mkNat_spec4 mkNat (by otype : Tm env Γc (erCtxT (encExpr A) ((g.liftN k 0).lift.lift.lift.lift) (.bvar 2)))
      have her1 := erT_of_expr hAc Incomplete.zero [] trivial (by simp [Incomplete.zero, ConstLevelsWF]) (by otype : Tm env Γc (.bvar 2))
      have herT := erT_of_expr hAc nat [] trivial (by simp [nat, ConstLevelsWF]) (by otype : Tm env Γc (.bvar 2))
      have hv1 : Friedman.er A [] Incomplete.zero = Incomplete.zero := rfl
      have hvT : Friedman.er A [] nat = nat := rfl
      rw [hv1] at her1; rw [hvT] at herT; simp only [consLits, numT] at her1 herT
      exact bcongr_tmt (by orw_ [he1', her1]) (by orw_ [he2', her1]) (by orw_ [hB', herT]) hnat)
    -- Nat
    (fun Δ' k he1' he2' hB' mkNat wkT _ => by
      have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hB := wkT hB
      rw [erSoundP_liftN]; unfold erSoundP; ointro_c _h1; ointro_c; ointro_c _h2; ointro_c _h3
      olift_c he1'; olift_c he2'; olift_c hB'; olift_c mkNat
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) _h3
      have hnat := mkNat_spec4 mkNat (by otype : Tm env Γc (erCtxT (encExpr A) ((g.liftN k 0).lift.lift.lift.lift) (.bvar 2)))
      have her1 := erT_of_expr hAc nat [] trivial (by simp [nat, ConstLevelsWF]) (by otype : Tm env Γc (.bvar 2))
      have herT := erT_of_expr hAc (.sort (.succ .zero)) [] trivial (by simp [ConstLevelsWF, VLevel.WF]) (by otype : Tm env Γc (.bvar 2))
      have hv1 : Friedman.er A [] nat = nat := rfl
      have hvT : Friedman.er A [] (.sort (.succ .zero)) = .sort (.succ .zero) := rfl
      rw [hv1] at her1; rw [hvT] at herT; simp only [consLits, numT] at her1 herT
      exact bcongr_tmt (by orw_ [he1', her1]) (by orw_ [he2', her1]) (by orw_ [hB', herT]) hnat)

private theorem er_sound_appDF {A : VExpr} (hAc : A.ClosedN 0) {Δ : List VExpr} {g D B f1 f2 a1 a2 : VExpr}
    (hg : Tm env Δ g) (hD : Tm env Δ D) (hB : Tm env Δ B) (hf1 : Tm env Δ f1) (hf2 : Tm env Δ f2)
    (ha1 : Tm env Δ a1) (ha2 : Tm env Δ a2)
    (hd1 : Thm env Δ (BDeriv clT g f1 f2 (tagT 7 5 (pair D B))))
    (hd2 : Thm env Δ (BDeriv clT g a1 a2 D))
    (ih1 : Thm env Δ (erSoundP (encExpr A) g f1 f2 (tagT 7 5 (pair D B))))
    (ih2 : Thm env Δ (erSoundP (encExpr A) g a1 a2 D)) :
    Thm env Δ (erSoundP (encExpr A) g (tagT 7 3 (pair f1 a1)) (tagT 7 3 (pair f2 a2)) (instT B a1 zero)) := by
  unfold erSoundP; ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hge
  olift_c hcs; olift_c hfl; olift_c hd1; olift_c hd2; olift_c ih1; olift_c ih2
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hge
  have hγc : Tm env Γc (.bvar 2) := by otype
  have hge_f : Thm env Γc (lit 1 ≤ₒ flevelT (f1.lift.lift.lift.lift) (.bvar 2)) := by
    orw_ [flevelT_app] at hge; exact hge
  obtain ⟨hf_eq, hf_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) hγc hd1 hcs hfl
  obtain ⟨ha_eq, ha_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) hγc hd2 hcs hfl
  have hge_f2 : Thm env Γc (lit 1 ≤ₒ flevelT (f2.lift.lift.lift.lift) (.bvar 2)) := by orw_ [← hf_eq]; exact hge_f
  orw_ [flevelT_forallE] at hf_ty
  have hB_ge2 : Thm env Γc (lit 2 ≤ₒ flevelT (B.lift.lift.lift.lift) (S (pair (sub (flevelT (D.lift.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2)))) := by
    orw_ [← hf_ty]; exact succ_le_succ (litTy 1) (by otype) hge_f
  have ha_sub : Thm env Γc (flevelT (a1.lift.lift.lift.lift) (.bvar 2) =ₒ sub (flevelT (D.lift.lift.lift.lift) (.bvar 2)) (lit 1)) := by
    orw_ [← ha_ty, sub_one_succ]
  have hf_er := specEr hγc ih1 hcs hfl hge_f
  refine cases_zero_succ (by otype : Tm env Γc (flevelT (a1.lift.lift.lift.lift) (.bvar 2))) (by otype) ?_ ?_
  · ointro_c ha0
    dsimp only [Γc] at hf_er hB_ge2 ha_sub ha_eq hge_f hge_f2
    olift_c hf_er; olift_c hB_ge2; olift_c ha_sub; olift_c ha_eq; olift_c hge_f; olift_c hge_f2
    let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) ha0
    have hD0 : Thm env Γc1 (sub (flevelT (D.lift.lift.lift.lift.lift) (.bvar 3)) (lit 1) =ₒ zero) := otrans (osymm ha_sub) ha0
    have hB2_0 : Thm env Γc1 (lit 2 ≤ₒ flevelT (B.lift.lift.lift.lift.lift) (S (pair zero (.bvar 3)))) := by
      orw_ [hD0] at hB_ge2; exact hB_ge2
    have hPi := erT_forallE_12 (encA := encExpr A) (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 3)) hD0 hB2_0
    have hf_er' := bcongr_ty hPi hf_er
    have happ := bappDF hf_er' (BDeriv_trueI (by otype))
    have hea1 := erT_eq_trueI_of_zero (encA := encExpr A) (by otype) (by otype : Tm env Γc1 (.bvar 3)) ha0
    have hea2 := erT_eq_trueI_of_zero (encA := encExpr A) (by otype) (by otype : Tm env Γc1 (.bvar 3)) (otrans (osymm ha_eq) ha0)
    have he1_eq : Thm env Γc1 (tagT 7 3 (pair (erT (encExpr A) (f1.lift.lift.lift.lift.lift) (.bvar 3)) trueIT) =ₒ
        erT (encExpr A) (tagT 7 3 (pair (f1.lift.lift.lift.lift.lift) (a1.lift.lift.lift.lift.lift))) (.bvar 3)) := by
      orw_ [erT_app_pos (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 3)) hge_f, hea1]
    have he2_eq : Thm env Γc1 (tagT 7 3 (pair (erT (encExpr A) (f2.lift.lift.lift.lift.lift) (.bvar 3)) trueIT) =ₒ
        erT (encExpr A) (tagT 7 3 (pair (f2.lift.lift.lift.lift.lift) (a2.lift.lift.lift.lift.lift))) (.bvar 3)) := by
      orw_ [erT_app_pos (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 3)) hge_f2, hea2]
    have hT_eq : Thm env Γc1 (instT (erT (encExpr A) (B.lift.lift.lift.lift.lift) (S (pair zero (.bvar 3)))) trueIT zero =ₒ
        erT (encExpr A) (instT (B.lift.lift.lift.lift.lift) (a1.lift.lift.lift.lift.lift) zero) (.bvar 3)) := by
      orw_ [erT_inst_zero hAc (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 3)), ha0, hea1]
    exact bcongr_tmt he1_eq he2_eq hT_eq happ
  · ointro_c; ointro_c haS
    dsimp only [Γc] at hf_er hB_ge2 ha_sub hcs hfl ih2 hge_f hge_f2
    olift_c hf_er; olift_c hB_ge2; olift_c ha_sub; olift_c hcs; olift_c hfl; olift_c ih2; olift_c hge_f; olift_c hge_f2
    let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) haS
    have hDk : Thm env Γc1 (sub (flevelT (D.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1) =ₒ S (.bvar 1)) := otrans (osymm ha_sub) haS
    have hge_a : Thm env Γc1 (lit 1 ≤ₒ flevelT (a1.lift.lift.lift.lift.lift.lift) (.bvar 4)) := by
      orw_ [haS]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
    have ha_er := specEr (by otype : Tm env Γc1 (.bvar 4)) ih2 hcs hfl hge_a
    have hPi := erT_forallE_22 (encA := encExpr A) (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 4)) (by otype : Tm env Γc1 (.bvar 1)) hDk hB_ge2
    have hf_er' := bcongr_ty hPi hf_er
    have happ := bappDF hf_er' ha_er
    have hT_eq : Thm env Γc1 (instT (erT (encExpr A) (B.lift.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4)))) (erT (encExpr A) (a1.lift.lift.lift.lift.lift.lift) (.bvar 4)) zero =ₒ
        erT (encExpr A) (instT (B.lift.lift.lift.lift.lift.lift) (a1.lift.lift.lift.lift.lift.lift) zero) (.bvar 4)) := by
      orw_ [erT_inst_zero hAc (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 4)), ha_sub]
    exact bcongr_tmt
      (osymm (erT_app_pos (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 4)) hge_f))
      (osymm (erT_app_pos (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 4)) hge_f2))
      hT_eq happ

private theorem er_sound_lamDF {A : VExpr} {Δ : List VExpr} {g u D1 D2 b1 b2 B : VExpr}
    (hg : Tm env Δ g) (hu : Tm env Δ u) (hD1 : Tm env Δ D1) (hD2 : Tm env Δ D2)
    (hb1 : Tm env Δ b1) (hb2 : Tm env Δ b2) (hB : Tm env Δ B)
    (hdD : Thm env Δ (BDeriv clT g D1 D2 (tagT 7 1 u)))
    (hdb : Thm env Δ (BDeriv clT (S (pair D1 g)) b1 b2 B))
    (ihD : Thm env Δ (erSoundP (encExpr A) g D1 D2 (tagT 7 1 u)))
    (ihb : Thm env Δ (erSoundP (encExpr A) (S (pair D1 g)) b1 b2 B)) :
    Thm env Δ (erSoundP (encExpr A) g (tagT 7 4 (pair D1 b1)) (tagT 7 4 (pair D2 b2)) (tagT 7 5 (pair D1 B))) := by
  unfold erSoundP; ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hge
  olift_c hcs; olift_c hfl; olift_c hdD; olift_c hdb; olift_c ihD; olift_c ihb
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hge
  have hγc : Tm env Γc (.bvar 2) := by otype
  obtain ⟨hD1s, _, hus⟩ := sortsOK_split (by otype) (by otype) (by otype)
    (bdefeq_sorts_ok_obj (by otype) (by otype) (by otype) (by otype) hdD hcs)
  orw_ [sortsOKT_sort] at hus
  obtain ⟨hD_eq, hD_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) hγc hdD hcs hfl
  orw_ [flevelT_sort_eq_succ (by otype) hγc hus] at hD_ty
  have hD_lev := (succ_inj (by otype) (by otype)).mp hD_ty
  have hD1_ge : Thm env Γc (lit 1 ≤ₒ flevelT (D1.lift.lift.lift.lift) (.bvar 2)) := by
    orw_ [hD_lev]; exact levT_ge1_of_le1' (by otype) hus
  have hcs' := CtxSortsOKT_cons (by otype) (by otype) hcs hD1s
  have hfl' := FLevelOKT_cons (by otype) hγc (by otype) hfl hD1_ge
  have hge_b : Thm env Γc (lit 1 ≤ₒ flevelT (b1.lift.lift.lift.lift) (S (pair (sub (flevelT (D1.lift.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2)))) := by
    orw_ [flevelT_lam] at hge; exact hge
  obtain ⟨hb_eq, hb_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (S (pair (sub (flevelT (D1.lift.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2)))) hdb hcs' hfl'
  have hge_b2 : Thm env Γc (lit 1 ≤ₒ flevelT (b2.lift.lift.lift.lift) (S (pair (sub (flevelT (D1.lift.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2)))) := by
    orw_ [← hb_eq]; exact hge_b
  have hB_ge2 : Thm env Γc (lit 2 ≤ₒ flevelT (B.lift.lift.lift.lift) (S (pair (sub (flevelT (D1.lift.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2)))) := by
    orw_ [← hb_ty]; exact succ_le_succ (litTy 1) (by otype) hge_b
  have hb_er := specEr (by otype : Tm env Γc (S (pair (sub (flevelT (D1.lift.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2)))) ihb hcs' hfl' hge_b
  refine cases_zero_succ (by otype : Tm env Γc (sub (flevelT (D1.lift.lift.lift.lift) (.bvar 2)) (lit 1))) (by otype) ?_ ?_
  · ointro_c hD0
    dsimp only [Γc] at hb_er hD_eq hge_b hge_b2 hB_ge2
    olift_c hb_er; olift_c hD_eq; olift_c hge_b; olift_c hge_b2; olift_c hB_ge2
    let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hD0
    have hD20 : Thm env Γc1 (sub (flevelT (D2.lift.lift.lift.lift.lift) (.bvar 3)) (lit 1) =ₒ zero) := by orw_ [← hD_eq]; exact hD0
    have hgb1 : Thm env Γc1 (lit 1 ≤ₒ flevelT (b1.lift.lift.lift.lift.lift) (S (pair zero (.bvar 3)))) := by orw_ [hD0] at hge_b; exact hge_b
    have hgb2 : Thm env Γc1 (lit 1 ≤ₒ flevelT (b2.lift.lift.lift.lift.lift) (S (pair zero (.bvar 3)))) := by orw_ [hD0] at hge_b2; exact hge_b2
    have hB2_0 : Thm env Γc1 (lit 2 ≤ₒ flevelT (B.lift.lift.lift.lift.lift) (S (pair zero (.bvar 3)))) := by orw_ [hD0] at hB_ge2; exact hB_ge2
    have hctx : Thm env Γc1 (erCtxT (encExpr A) (S (pair (D1.lift.lift.lift.lift.lift) (g.lift.lift.lift.lift.lift))) (S (pair (sub (flevelT (D1.lift.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (.bvar 3))) =ₒ
        S (pair trueST (erCtxT (encExpr A) (g.lift.lift.lift.lift.lift) (.bvar 3)))) := by
      orw_ [erCtxT_cons, hD0, ifzT_zero]
    have hb_er' := bcongr_ctx hctx hb_er
    orw_ [hD0] at hb_er'
    have htrueS0 := bcongr_ty (osymm tag7_1_zero) (BDeriv_trueS_ty (by otype : Tm env Γc1 (erCtxT (encExpr A) (g.lift.lift.lift.lift.lift) (.bvar 3))))
    have hlam := blamDF htrueS0 hb_er'
    exact bcongr_tmt
      (osymm (erT_lam_0 (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 3)) hD0 hgb1))
      (osymm (erT_lam_0 (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 3)) hD20 hgb2))
      (osymm (erT_forallE_12 (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 3)) hD0 hB2_0)) hlam
  · ointro_c; ointro_c hDS
    dsimp only [Γc] at hb_er hD_eq hge_b hge_b2 hB_ge2 hcs hfl hD1_ge ihD
    olift_c hb_er; olift_c hD_eq; olift_c hge_b; olift_c hge_b2; olift_c hB_ge2; olift_c hcs; olift_c hfl; olift_c hD1_ge; olift_c ihD
    let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hDS
    have hD_er := specEr (by otype : Tm env Γc1 (.bvar 4)) ihD hcs hfl hD1_ge
    have hD_er' := bcongr_ty (erT_sort (encA := encExpr A) (by otype) (by otype : Tm env Γc1 (.bvar 4))) hD_er
    have hctx : Thm env Γc1 (erCtxT (encExpr A) (S (pair (D1.lift.lift.lift.lift.lift.lift) (g.lift.lift.lift.lift.lift.lift))) (S (pair (sub (flevelT (D1.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4))) =ₒ
        S (pair (erT (encExpr A) (D1.lift.lift.lift.lift.lift.lift) (.bvar 4)) (erCtxT (encExpr A) (g.lift.lift.lift.lift.lift.lift) (.bvar 4)))) := by
      orw_ [erCtxT_cons, ifzT_eq_succ (h := hDS)]
    have hb_er' := bcongr_ctx hctx hb_er
    have hlam := blamDF hD_er' hb_er'
    have hD2S : Thm env Γc1 (sub (flevelT (D2.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1) =ₒ S (.bvar 1)) := by orw_ [← hD_eq]; exact hDS
    have hgb2_2 : Thm env Γc1 (lit 1 ≤ₒ flevelT (b2.lift.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D2.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4)))) := by
      orw_ [← hD_eq]; exact hge_b2
    have her_l2 : Thm env Γc1 (tagT 7 4 (pair (erT (encExpr A) (D2.lift.lift.lift.lift.lift.lift) (.bvar 4)) (erT (encExpr A) (b2.lift.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D1.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4))))) =ₒ
        erT (encExpr A) (tagT 7 4 (pair (D2.lift.lift.lift.lift.lift.lift) (b2.lift.lift.lift.lift.lift.lift))) (.bvar 4)) := by
      have h := erT_lam_S (encA := encExpr A) (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 4)) (by otype : Tm env Γc1 (.bvar 1)) hD2S hgb2_2
      orw_ [← hD_eq] at h; exact osymm h
    exact bcongr_tmt
      (osymm (erT_lam_S (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 4)) (by otype : Tm env Γc1 (.bvar 1)) hDS hge_b))
      her_l2
      (osymm (erT_forallE_22 (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 4)) (by otype : Tm env Γc1 (.bvar 1)) hDS hB_ge2)) hlam

private theorem er_sound_forallEDF {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) (hAc : A.ClosedN 0)
    {Δ : List VExpr} {g u v D1 D2 B1 B2 : VExpr}
    (hg : Tm env Δ g) (hu : Tm env Δ u) (hv : Tm env Δ v) (hD1 : Tm env Δ D1) (hD2 : Tm env Δ D2)
    (hB1 : Tm env Δ B1) (hB2 : Tm env Δ B2)
    (hlu : Thm env Δ (le1T u =ₒ zero)) (hlv : Thm env Δ (le1T v =ₒ zero))
    (hdD : Thm env Δ (BDeriv clT g D1 D2 (tagT 7 1 u)))
    (hdB : Thm env Δ (BDeriv clT (S (pair D1 g)) B1 B2 (tagT 7 1 v)))
    (ihD : Thm env Δ (erSoundP (encExpr A) g D1 D2 (tagT 7 1 u)))
    (ihB : Thm env Δ (erSoundP (encExpr A) (S (pair D1 g)) B1 B2 (tagT 7 1 v))) :
    Thm env Δ (erSoundP (encExpr A) g (tagT 7 5 (pair D1 B1)) (tagT 7 5 (pair D2 B2)) (tagT 7 1 (tagT 4 3 (pair u v)))) := by
  unfold erSoundP; ointro_c hcs; ointro_c; ointro_c hfl; ointro_c _hge
  olift_c hcs; olift_c hfl; olift_c hlu; olift_c hlv; olift_c hdD; olift_c hdB; olift_c ihD; olift_c ihB
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hfl
  have hγc : Tm env Γc (.bvar 2) := by otype
  obtain ⟨hD1s, _, _⟩ := sortsOK_split (by otype) (by otype) (by otype)
    (bdefeq_sorts_ok_obj (by otype) (by otype) (by otype) (by otype) hdD hcs)
  obtain ⟨hD_eq, hD_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) hγc hdD hcs hfl
  orw_ [flevelT_sort_eq_succ (by otype) hγc hlu] at hD_ty
  have hD_lev := (succ_inj (by otype) (by otype)).mp hD_ty
  have hD1_ge : Thm env Γc (lit 1 ≤ₒ flevelT (D1.lift.lift.lift.lift) (.bvar 2)) := by
    orw_ [hD_lev]; exact levT_ge1_of_le1' (by otype) hlu
  have hcs' := CtxSortsOKT_cons (by otype) (by otype) hcs hD1s
  have hfl' := FLevelOKT_cons (by otype) hγc (by otype) hfl hD1_ge
  obtain ⟨hB_eq, hB_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype)
    (by otype : Tm env Γc (S (pair (sub (flevelT (D1.lift.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2)))) hdB hcs' hfl'
  orw_ [flevelT_sort_eq_succ (by otype) (by otype) hlv] at hB_ty
  have hB_lev := (succ_inj (by otype) (by otype)).mp hB_ty
  have hB1_ge : Thm env Γc (lit 1 ≤ₒ flevelT (B1.lift.lift.lift.lift) (S (pair (sub (flevelT (D1.lift.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2)))) := by
    orw_ [hB_lev]; exact levT_ge1_of_le1' (by otype) hlv
  have hD_er := bcongr_ty (erT_sort (encA := encExpr A) (by otype) hγc) (specEr hγc ihD hcs hfl hD1_ge)
  have hB_er := bcongr_ty (erT_sort (encA := encExpr A) (by otype) (by otype))
    (specEr (by otype : Tm env Γc (S (pair (sub (flevelT (D1.lift.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2)))) ihB hcs' hfl' hB1_ge)
  have hdv := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT (by otype : Tm env Γc (v.lift.lift.lift.lift)))).mp hlv
  refine Thm.disjEH (by otype) (by otype) (by otype) hdv ?_ ?_
  · -- levT v = 1
    intro hv1; onorm_c at hv1 ⊢
    dsimp only [Γc] at hD_er hB_er hD_eq hB_eq hD_lev hB_lev hD1_ge hlu hlv
    olift_c hD_er; olift_c hB_er; olift_c hD_eq; olift_c hB_eq; olift_c hD_lev; olift_c hB_lev; olift_c hD1_ge; olift_c hlu; olift_c hlv
    let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hv1
    have hB1_1 : Thm env Γc1 (flevelT (B1.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D1.lift.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (.bvar 3))) =ₒ lit 1) :=
      otrans hB_lev hv1
    have hB2_1 : Thm env Γc1 (flevelT (B2.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D1.lift.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (.bvar 3))) =ₒ lit 1) :=
      otrans (osymm hB_eq) hB1_1
    refine cases_zero_succ (by otype : Tm env Γc1 (sub (flevelT (D1.lift.lift.lift.lift.lift) (.bvar 3)) (lit 1))) (by otype) ?_ ?_
    · -- (1, 1): Prop → Prop
      ointro_c hD0
      dsimp only [Γc1] at hD_er hB_er hD_eq hD_lev hD1_ge hB1_1 hB2_1 hlu hlv hv1
      olift_c hD_er; olift_c hB_er; olift_c hD_eq; olift_c hD_lev; olift_c hD1_ge; olift_c hB1_1; olift_c hB2_1; olift_c hlu; olift_c hlv; olift_c hv1
      let Γc2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hD0
      have hu1 : Thm env Γc2 (levT (u.lift.lift.lift.lift.lift.lift) =ₒ lit 1) :=
        otrans (osymm hD_lev) (eq_one_of_ge1_sub0 (by otype) hD1_ge hD0)
      have hD_p := BDeriv_sort_zero_of (by otype) (by otype) (by otype) (by otype) hu1 hD_er
      have hElD := BDeriv_ElT_defeq hA (by otype) (by otype) (by otype) hD_p
      have hElD_u := BDeriv_to_sort_zero (by otype) (by otype) (by otype) (by otype) hu1 hElD
      have hctx : Thm env Γc2 (erCtxT (encExpr A) (S (pair (D1.lift.lift.lift.lift.lift.lift) (g.lift.lift.lift.lift.lift.lift))) (S (pair (sub (flevelT (D1.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4))) =ₒ
          S (pair trueST (erCtxT (encExpr A) (g.lift.lift.lift.lift.lift.lift) (.bvar 4)))) := by
        orw_ [erCtxT_cons, hD0, ifzT_zero]
      have hB_0 := bcongr_ctx hctx hB_er
      orw_ [hD0] at hB_0
      have hB_p := BDeriv_sort_zero_of (by otype) (by otype) (by otype) (by otype) hv1 hB_0
      have hB_inst := binst0 hB_p (BDeriv_trueI (by otype))
      have hB_wk := bweak1 (by otype : Tm env Γc2 (ElT (encExpr A) (erT (encExpr A) (D1.lift.lift.lift.lift.lift.lift) (.bvar 4)))) Obj.zeroTy hB_inst
      have hfix1 : Thm env Γc2 (liftT (lit 1) (instT (erT (encExpr A) (B1.lift.lift.lift.lift.lift.lift) (S (pair zero (.bvar 4)))) trueIT zero) zero =ₒ
          erT (encExpr A) (B1.lift.lift.lift.lift.lift.lift) (S (pair zero (.bvar 4)))) := by
        have h := (erT_lift1_inst_zero (env := env) hAc).weak0 (Γ := Γc2)
        have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE h (by otype : Tm env Γc2 (B1.lift.lift.lift.lift.lift.lift))) trueITTy) Obj.zeroTy)
          (by otype : Tm env Γc2 (S (pair zero (.bvar 4))))
        onorm_c at s; exact s.mp (nthLvlT_zero_cons Obj.zeroTy (by otype))
      have hfix2 : Thm env Γc2 (liftT (lit 1) (instT (erT (encExpr A) (B2.lift.lift.lift.lift.lift.lift) (S (pair zero (.bvar 4)))) trueIT zero) zero =ₒ
          erT (encExpr A) (B2.lift.lift.lift.lift.lift.lift) (S (pair zero (.bvar 4)))) := by
        have h := (erT_lift1_inst_zero (env := env) hAc).weak0 (Γ := Γc2)
        have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE h (by otype : Tm env Γc2 (B2.lift.lift.lift.lift.lift.lift))) trueITTy) Obj.zeroTy)
          (by otype : Tm env Γc2 (S (pair zero (.bvar 4))))
        onorm_c at s; exact s.mp (nthLvlT_zero_cons Obj.zeroTy (by otype))
      have h1eq : Thm env Γc2 (liftT (lit 1) (instT (lit 1) trueIT zero) zero =ₒ lit 1) := by
        orw_ [← tag7_1_zero, instT_sort, liftT_sort]
      have hB_tr := bcongr (insCtxT_zero (by otype) (by otype)) hfix1 hfix2 h1eq hB_wk
      have hElB := BDeriv_ElT_defeq hA (by otype) (by otype) (by otype) hB_tr
      have hElB_v := BDeriv_to_sort_zero (by otype) (by otype) (by otype) (by otype) hv1 hElB
      have hfor := bforallEDF hlu hlv hElD_u hElB_v
      have hD20 : Thm env Γc2 (sub (flevelT (D2.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1) =ₒ zero) := by orw_ [← hD_eq]; exact hD0
      have hB1_0 : Thm env Γc2 (flevelT (B1.lift.lift.lift.lift.lift.lift) (S (pair zero (.bvar 4))) =ₒ lit 1) := by orw_ [hD0] at hB1_1; exact hB1_1
      have hB2_0 : Thm env Γc2 (flevelT (B2.lift.lift.lift.lift.lift.lift) (S (pair zero (.bvar 4))) =ₒ lit 1) := by orw_ [hD0] at hB2_1; exact hB2_1
      exact bcongr_tmt
        (osymm (erT_forallE_11 (by otype) (by otype) (by otype : Tm env Γc2 (.bvar 4)) hD0 hB1_0))
        (osymm (erT_forallE_11 (by otype) (by otype) (by otype : Tm env Γc2 (.bvar 4)) hD20 hB2_0))
        (osymm (erT_sort (by otype) (by otype : Tm env Γc2 (.bvar 4)))) hfor
    · -- (2, 1): Type → Prop
      ointro_c; ointro_c hDS
      dsimp only [Γc1] at hD_er hB_er hD_eq hB1_1 hB2_1 hlu hlv hv1
      olift_c hD_er; olift_c hB_er; olift_c hD_eq; olift_c hB1_1; olift_c hB2_1; olift_c hlu; olift_c hlv; olift_c hv1
      let Γc2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hDS
      have hctx : Thm env Γc2 (erCtxT (encExpr A) (S (pair (D1.lift.lift.lift.lift.lift.lift.lift) (g.lift.lift.lift.lift.lift.lift.lift))) (S (pair (sub (flevelT (D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) (lit 1)) (.bvar 5))) =ₒ
          S (pair (erT (encExpr A) (D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) (erCtxT (encExpr A) (g.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)))) := by
        orw_ [erCtxT_cons, ifzT_eq_succ (h := hDS)]
      have hB_c := bcongr_ctx hctx hB_er
      have hB_p := BDeriv_sort_zero_of (by otype) (by otype) (by otype) (by otype) hv1 hB_c
      have hElB := BDeriv_ElT_defeq hA (by otype) (by otype) (by otype) hB_p
      have hElB_v := BDeriv_to_sort_zero (by otype) (by otype) (by otype) (by otype) hv1 hElB
      have hfor := bforallEDF hlu hlv hD_er hElB_v
      have hD2S : Thm env Γc2 (sub (flevelT (D2.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) (lit 1) =ₒ S (.bvar 1)) := by orw_ [← hD_eq]; exact hDS
      have hB2_12' : Thm env Γc2 (flevelT (B2.lift.lift.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D2.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) (lit 1)) (.bvar 5))) =ₒ lit 1) := by
        orw_ [← hD_eq]; exact hB2_1
      have her2 : Thm env Γc2 (tagT 7 5 (pair (erT (encExpr A) (D2.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) (ElT (encExpr A) (erT (encExpr A) (B2.lift.lift.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) (lit 1)) (.bvar 5)))))) =ₒ
          erT (encExpr A) (tagT 7 5 (pair (D2.lift.lift.lift.lift.lift.lift.lift) (B2.lift.lift.lift.lift.lift.lift.lift))) (.bvar 5)) := by
        have h := erT_forallE_21 (encA := encExpr A) (by otype) (by otype) (by otype : Tm env Γc2 (.bvar 5)) (by otype : Tm env Γc2 (.bvar 1)) hD2S hB2_12'
        orw_ [← hD_eq] at h; exact osymm h
      exact bcongr_tmt
        (osymm (erT_forallE_21 (by otype) (by otype) (by otype : Tm env Γc2 (.bvar 5)) (by otype : Tm env Γc2 (.bvar 1)) hDS hB1_1))
        her2 (osymm (erT_sort (by otype) (by otype : Tm env Γc2 (.bvar 5)))) hfor
  · -- levT v = 2
    intro hv2; onorm_c at hv2 ⊢
    dsimp only [Γc] at hD_er hB_er hD_eq hB_eq hD_lev hB_lev hD1_ge hlu hlv
    olift_c hD_er; olift_c hB_er; olift_c hD_eq; olift_c hB_eq; olift_c hD_lev; olift_c hB_lev; olift_c hD1_ge; olift_c hlu; olift_c hlv
    let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hv2
    have hB1_ge2 : Thm env Γc1 (lit 2 ≤ₒ flevelT (B1.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D1.lift.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (.bvar 3)))) := by
      orw_ [hB_lev, hv2]; exact le_refl (litTy 2)
    have hB2_ge2 : Thm env Γc1 (lit 2 ≤ₒ flevelT (B2.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D1.lift.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (.bvar 3)))) := by
      orw_ [← hB_eq]; exact hB1_ge2
    refine cases_zero_succ (by otype : Tm env Γc1 (sub (flevelT (D1.lift.lift.lift.lift.lift) (.bvar 3)) (lit 1))) (by otype) ?_ ?_
    · -- (1, 2): Prop → Type
      ointro_c hD0
      dsimp only [Γc1] at hB_er hD_eq hD_lev hD1_ge hB1_ge2 hB2_ge2 hlu hlv
      olift_c hB_er; olift_c hD_eq; olift_c hD_lev; olift_c hD1_ge; olift_c hB1_ge2; olift_c hB2_ge2; olift_c hlu; olift_c hlv
      let Γc2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hD0
      have hu1 : Thm env Γc2 (levT (u.lift.lift.lift.lift.lift.lift) =ₒ lit 1) :=
        otrans (osymm hD_lev) (eq_one_of_ge1_sub0 (by otype) hD1_ge hD0)
      have htrueS_u := BDeriv_to_sort_zero (by otype) trueSTTy trueSTTy (by otype) hu1 (BDeriv_trueS_ty (by otype : Tm env Γc2 (erCtxT (encExpr A) (g.lift.lift.lift.lift.lift.lift) (.bvar 4))))
      have hctx : Thm env Γc2 (erCtxT (encExpr A) (S (pair (D1.lift.lift.lift.lift.lift.lift) (g.lift.lift.lift.lift.lift.lift))) (S (pair (sub (flevelT (D1.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4))) =ₒ
          S (pair trueST (erCtxT (encExpr A) (g.lift.lift.lift.lift.lift.lift) (.bvar 4)))) := by
        orw_ [erCtxT_cons, hD0, ifzT_zero]
      have hB_0 := bcongr_ctx hctx hB_er
      orw_ [hD0] at hB_0
      have hfor := bforallEDF hlu hlv htrueS_u hB_0
      have hD20 : Thm env Γc2 (sub (flevelT (D2.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1) =ₒ zero) := by orw_ [← hD_eq]; exact hD0
      have hB1_0 : Thm env Γc2 (lit 2 ≤ₒ flevelT (B1.lift.lift.lift.lift.lift.lift) (S (pair zero (.bvar 4)))) := by orw_ [hD0] at hB1_ge2; exact hB1_ge2
      have hB2_0 : Thm env Γc2 (lit 2 ≤ₒ flevelT (B2.lift.lift.lift.lift.lift.lift) (S (pair zero (.bvar 4)))) := by orw_ [hD0] at hB2_ge2; exact hB2_ge2
      exact bcongr_tmt
        (osymm (erT_forallE_12 (by otype) (by otype) (by otype : Tm env Γc2 (.bvar 4)) hD0 hB1_0))
        (osymm (erT_forallE_12 (by otype) (by otype) (by otype : Tm env Γc2 (.bvar 4)) hD20 hB2_0))
        (osymm (erT_sort (by otype) (by otype : Tm env Γc2 (.bvar 4)))) hfor
    · -- (2, 2): Type → Type
      ointro_c; ointro_c hDS
      dsimp only [Γc1] at hD_er hB_er hD_eq hB1_ge2 hB2_ge2 hlu hlv
      olift_c hD_er; olift_c hB_er; olift_c hD_eq; olift_c hB1_ge2; olift_c hB2_ge2; olift_c hlu; olift_c hlv
      let Γc2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hDS
      have hctx : Thm env Γc2 (erCtxT (encExpr A) (S (pair (D1.lift.lift.lift.lift.lift.lift.lift) (g.lift.lift.lift.lift.lift.lift.lift))) (S (pair (sub (flevelT (D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) (lit 1)) (.bvar 5))) =ₒ
          S (pair (erT (encExpr A) (D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) (erCtxT (encExpr A) (g.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)))) := by
        orw_ [erCtxT_cons, ifzT_eq_succ (h := hDS)]
      have hB_c := bcongr_ctx hctx hB_er
      have hfor := bforallEDF hlu hlv hD_er hB_c
      have hD2S : Thm env Γc2 (sub (flevelT (D2.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) (lit 1) =ₒ S (.bvar 1)) := by orw_ [← hD_eq]; exact hDS
      have hB2_ge22' : Thm env Γc2 (lit 2 ≤ₒ flevelT (B2.lift.lift.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D2.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) (lit 1)) (.bvar 5)))) := by
        orw_ [← hD_eq]; exact hB2_ge2
      have her2 : Thm env Γc2 (tagT 7 5 (pair (erT (encExpr A) (D2.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) (erT (encExpr A) (B2.lift.lift.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)) (lit 1)) (.bvar 5))))) =ₒ
          erT (encExpr A) (tagT 7 5 (pair (D2.lift.lift.lift.lift.lift.lift.lift) (B2.lift.lift.lift.lift.lift.lift.lift))) (.bvar 5)) := by
        have h := erT_forallE_22 (encA := encExpr A) (by otype) (by otype) (by otype : Tm env Γc2 (.bvar 5)) (by otype : Tm env Γc2 (.bvar 1)) hD2S hB2_ge22'
        orw_ [← hD_eq] at h; exact osymm h
      exact bcongr_tmt
        (osymm (erT_forallE_22 (by otype) (by otype) (by otype : Tm env Γc2 (.bvar 5)) (by otype : Tm env Γc2 (.bvar 1)) hDS hB1_ge2))
        her2 (osymm (erT_sort (by otype) (by otype : Tm env Γc2 (.bvar 5)))) hfor

private theorem er_sound_beta {A : VExpr} (hAc : A.ClosedN 0) {Δ : List VExpr} {g D b B a : VExpr}
    (hg : Tm env Δ g) (hD : Tm env Δ D) (hb : Tm env Δ b) (hB : Tm env Δ B) (ha : Tm env Δ a)
    (hda : Thm env Δ (BDeriv clT g a a D))
    (ihb : Thm env Δ (erSoundP (encExpr A) (S (pair D g)) b b B))
    (iha : Thm env Δ (erSoundP (encExpr A) g a a D)) :
    Thm env Δ (erSoundP (encExpr A) g (tagT 7 3 (pair (tagT 7 4 (pair D b)) a)) (instT b a zero) (instT B a zero)) := by
  unfold erSoundP; ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hge
  olift_c hcs; olift_c hfl; olift_c hda; olift_c ihb; olift_c iha
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hge
  have hγc : Tm env Γc (.bvar 2) := by otype
  obtain ⟨_, _, hDs⟩ := sortsOK_split (by otype) (by otype) (by otype)
    (bdefeq_sorts_ok_obj (by otype) (by otype) (by otype) (by otype) hda hcs)
  obtain ⟨_, ha_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) hγc hda hcs hfl
  have hD_ge : Thm env Γc (lit 1 ≤ₒ flevelT (D.lift.lift.lift.lift) (.bvar 2)) := by
    orw_ [← ha_ty]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
  have ha_sub : Thm env Γc (flevelT (a.lift.lift.lift.lift) (.bvar 2) =ₒ sub (flevelT (D.lift.lift.lift.lift) (.bvar 2)) (lit 1)) := by
    orw_ [← ha_ty, sub_one_succ]
  have hcs' := CtxSortsOKT_cons (by otype) (by otype) hcs hDs
  have hfl' := FLevelOKT_cons (by otype) hγc (by otype) hfl hD_ge
  have hge_l : Thm env Γc (lit 1 ≤ₒ flevelT (tagT 7 4 (pair (D.lift.lift.lift.lift) (b.lift.lift.lift.lift))) (.bvar 2)) := by
    orw_ [flevelT_app] at hge; exact hge
  have hge_b : Thm env Γc (lit 1 ≤ₒ flevelT (b.lift.lift.lift.lift) (S (pair (sub (flevelT (D.lift.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2)))) := by
    orw_ [flevelT_lam] at hge_l; exact hge_l
  have hb_er := specEr (by otype : Tm env Γc (S (pair (sub (flevelT (D.lift.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2)))) ihb hcs' hfl' hge_b
  refine cases_zero_succ (by otype : Tm env Γc (flevelT (a.lift.lift.lift.lift) (.bvar 2))) (by otype) ?_ ?_
  · ointro_c ha0
    dsimp only [Γc] at hb_er ha_sub hge_l hge_b
    olift_c hb_er; olift_c ha_sub; olift_c hge_l; olift_c hge_b
    let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) ha0
    have hD0 : Thm env Γc1 (sub (flevelT (D.lift.lift.lift.lift.lift) (.bvar 3)) (lit 1) =ₒ zero) := otrans (osymm ha_sub) ha0
    have hgb0 : Thm env Γc1 (lit 1 ≤ₒ flevelT (b.lift.lift.lift.lift.lift) (S (pair zero (.bvar 3)))) := by orw_ [hD0] at hge_b; exact hge_b
    have hctx : Thm env Γc1 (erCtxT (encExpr A) (S (pair (D.lift.lift.lift.lift.lift) (g.lift.lift.lift.lift.lift))) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (.bvar 3))) =ₒ
        S (pair trueST (erCtxT (encExpr A) (g.lift.lift.lift.lift.lift) (.bvar 3)))) := by
      orw_ [erCtxT_cons, hD0, ifzT_zero]
    have hb_er' := bcongr_ctx hctx hb_er
    orw_ [hD0] at hb_er'
    have hbt := bbeta hb_er' (BDeriv_trueI (by otype))
    have hea := erT_eq_trueI_of_zero (encA := encExpr A) (by otype) (by otype : Tm env Γc1 (.bvar 3)) ha0
    have he1_eq : Thm env Γc1 (tagT 7 3 (pair (tagT 7 4 (pair trueST (erT (encExpr A) (b.lift.lift.lift.lift.lift) (S (pair zero (.bvar 3)))))) trueIT) =ₒ
        erT (encExpr A) (tagT 7 3 (pair (tagT 7 4 (pair (D.lift.lift.lift.lift.lift) (b.lift.lift.lift.lift.lift))) (a.lift.lift.lift.lift.lift))) (.bvar 3)) := by
      have happ_p := erT_app_pos (encA := encExpr A) (by otype) (by otype : Tm env Γc1 (a.lift.lift.lift.lift.lift)) (by otype : Tm env Γc1 (.bvar 3)) hge_l
      have hlam_p := erT_lam_0 (encA := encExpr A) (by otype : Tm env Γc1 (D.lift.lift.lift.lift.lift)) (by otype : Tm env Γc1 (b.lift.lift.lift.lift.lift)) (by otype : Tm env Γc1 (.bvar 3)) hD0 hgb0
      have h1 := tagT7_congr 3 (by otype) (by otype)
        (pair_congr (by otype) (by otype) trueITTy (by otype) (osymm hlam_p) (osymm hea))
      exact otrans h1 (osymm happ_p)
    have he2_eq : Thm env Γc1 (instT (erT (encExpr A) (b.lift.lift.lift.lift.lift) (S (pair zero (.bvar 3)))) trueIT zero =ₒ
        erT (encExpr A) (instT (b.lift.lift.lift.lift.lift) (a.lift.lift.lift.lift.lift) zero) (.bvar 3)) := by
      orw_ [erT_inst_zero hAc (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 3)), ha0, hea]
    have hT_eq : Thm env Γc1 (instT (erT (encExpr A) (B.lift.lift.lift.lift.lift) (S (pair zero (.bvar 3)))) trueIT zero =ₒ
        erT (encExpr A) (instT (B.lift.lift.lift.lift.lift) (a.lift.lift.lift.lift.lift) zero) (.bvar 3)) := by
      orw_ [erT_inst_zero hAc (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 3)), ha0, hea]
    exact bcongr_tmt he1_eq he2_eq hT_eq hbt
  · ointro_c; ointro_c haS
    dsimp only [Γc] at hb_er ha_sub hge_l hge_b hcs hfl iha
    olift_c hb_er; olift_c ha_sub; olift_c hge_l; olift_c hge_b; olift_c hcs; olift_c hfl; olift_c iha
    let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) haS
    have hDS : Thm env Γc1 (sub (flevelT (D.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1) =ₒ S (.bvar 1)) := otrans (osymm ha_sub) haS
    have hge_a : Thm env Γc1 (lit 1 ≤ₒ flevelT (a.lift.lift.lift.lift.lift.lift) (.bvar 4)) := by
      orw_ [haS]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
    have ha_er := specEr (by otype : Tm env Γc1 (.bvar 4)) iha hcs hfl hge_a
    have hctx : Thm env Γc1 (erCtxT (encExpr A) (S (pair (D.lift.lift.lift.lift.lift.lift) (g.lift.lift.lift.lift.lift.lift))) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4))) =ₒ
        S (pair (erT (encExpr A) (D.lift.lift.lift.lift.lift.lift) (.bvar 4)) (erCtxT (encExpr A) (g.lift.lift.lift.lift.lift.lift) (.bvar 4)))) := by
      orw_ [erCtxT_cons, ifzT_eq_succ (h := hDS)]
    have hb_er' := bcongr_ctx hctx hb_er
    have hbt := bbeta hb_er' ha_er
    have he1_eq : Thm env Γc1 (tagT 7 3 (pair (tagT 7 4 (pair (erT (encExpr A) (D.lift.lift.lift.lift.lift.lift) (.bvar 4)) (erT (encExpr A) (b.lift.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4)))))) (erT (encExpr A) (a.lift.lift.lift.lift.lift.lift) (.bvar 4))) =ₒ
        erT (encExpr A) (tagT 7 3 (pair (tagT 7 4 (pair (D.lift.lift.lift.lift.lift.lift) (b.lift.lift.lift.lift.lift.lift))) (a.lift.lift.lift.lift.lift.lift))) (.bvar 4)) := by
      have happ_p := erT_app_pos (encA := encExpr A) (by otype) (by otype : Tm env Γc1 (a.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γc1 (.bvar 4)) hge_l
      have hlam_p := erT_lam_S (encA := encExpr A) (by otype : Tm env Γc1 (D.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γc1 (b.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γc1 (.bvar 4)) (by otype : Tm env Γc1 (.bvar 1)) hDS hge_b
      have h1 := tagT7_congr 3 (by otype) (by otype)
        (pair_congr (by otype) (by otype) (by otype) (by otype) (osymm hlam_p)
          (Thm.refl (by otype : Tm env Γc1 (erT (encExpr A) (a.lift.lift.lift.lift.lift.lift) (.bvar 4)))))
      exact otrans h1 (osymm happ_p)
    have he2_eq : Thm env Γc1 (instT (erT (encExpr A) (b.lift.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4)))) (erT (encExpr A) (a.lift.lift.lift.lift.lift.lift) (.bvar 4)) zero =ₒ
        erT (encExpr A) (instT (b.lift.lift.lift.lift.lift.lift) (a.lift.lift.lift.lift.lift.lift) zero) (.bvar 4)) := by
      orw_ [erT_inst_zero hAc (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 4)), ha_sub]
    have hT_eq : Thm env Γc1 (instT (erT (encExpr A) (B.lift.lift.lift.lift.lift.lift) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4)))) (erT (encExpr A) (a.lift.lift.lift.lift.lift.lift) (.bvar 4)) zero =ₒ
        erT (encExpr A) (instT (B.lift.lift.lift.lift.lift.lift) (a.lift.lift.lift.lift.lift.lift) zero) (.bvar 4)) := by
      orw_ [erT_inst_zero hAc (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 4)), ha_sub]
    exact bcongr_tmt he1_eq he2_eq hT_eq hbt

private theorem er_sound_eta {A : VExpr} (hAc : A.ClosedN 0) {Δ : List VExpr} {g e D B : VExpr}
    (hg : Tm env Δ g) (he : Tm env Δ e) (hD : Tm env Δ D) (hB : Tm env Δ B)
    (hde : Thm env Δ (BDeriv clT g e e (tagT 7 5 (pair D B))))
    (ihe : Thm env Δ (erSoundP (encExpr A) g e e (tagT 7 5 (pair D B)))) :
    Thm env Δ (erSoundP (encExpr A) g (tagT 7 4 (pair D (tagT 7 3 (pair (liftT (lit 1) e zero) zero)))) e (tagT 7 5 (pair D B))) := by
  unfold erSoundP; ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hge
  olift_c hcs; olift_c hfl; olift_c hde; olift_c ihe
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hge
  have hγc : Tm env Γc (.bvar 2) := by otype
  have hge_e : Thm env Γc (lit 1 ≤ₒ flevelT (e.lift.lift.lift.lift) (.bvar 2)) := by
    orw_ [flevelT_lam, flevelT_app, flevelT_lift1_zero] at hge
    exact hge
  obtain ⟨_, he_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) hγc hde hcs hfl
  orw_ [flevelT_forallE] at he_ty
  have hB_ge2 : Thm env Γc (lit 2 ≤ₒ flevelT (B.lift.lift.lift.lift) (S (pair (sub (flevelT (D.lift.lift.lift.lift) (.bvar 2)) (lit 1)) (.bvar 2)))) := by
    orw_ [← he_ty]; exact succ_le_succ (litTy 1) (by otype) hge_e
  have he_er := specEr hγc ihe hcs hfl hge_e
  refine cases_zero_succ (by otype : Tm env Γc (sub (flevelT (D.lift.lift.lift.lift) (.bvar 2)) (lit 1))) (by otype) ?_ ?_
  · ointro_c hD0
    dsimp only [Γc] at he_er hB_ge2 hge_e
    olift_c he_er; olift_c hB_ge2; olift_c hge_e
    let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hD0
    have hB2_0 : Thm env Γc1 (lit 2 ≤ₒ flevelT (B.lift.lift.lift.lift.lift) (S (pair zero (.bvar 3)))) := by orw_ [hD0] at hB_ge2; exact hB_ge2
    have hPi := erT_forallE_12 (encA := encExpr A) (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 3)) hD0 hB2_0
    have he_er' := bcongr_ty hPi he_er
    have heta := betaDF he_er'
    have hg1_lk : Thm env Γc1 (lookT (S (pair trueST (erCtxT (encExpr A) (g.lift.lift.lift.lift.lift) (.bvar 3)))) zero =ₒ S trueST) := by
      orw_ [lookT_cons_zero, liftT_trueST]
    have hb0 := bbvar (T := natT) hg1_lk
    have hb0' := bcongr_tmt tag7_0_zero tag7_0_zero (Thm.refl trueSTTy) hb0
    have hpi := bproofIrrel (BDeriv_trueS_ty (by otype)) (BDeriv_trueI (by otype)) hb0'
    have he_wk := bweak1 trueSTTy Obj.zeroTy he_er'
    have hPi_wk : Thm env Γc1 (liftT (lit 1) (tagT 7 5 (pair trueST (erT (encExpr A) (B.lift.lift.lift.lift.lift) (S (pair zero (.bvar 3)))))) zero =ₒ
        tagT 7 5 (pair trueST (liftT (lit 1) (erT (encExpr A) (B.lift.lift.lift.lift.lift) (S (pair zero (.bvar 3)))) (lit 1)))) := by
      orw_ [liftT_forallE, liftT_trueST]; orefl
    have he_wk' := bcongr (insCtxT_zero trueSTTy (by otype)) (Thm.refl (by otype)) (Thm.refl (by otype)) hPi_wk he_wk
    have happ := bappDF he_wk' hpi
    have happ' := bcongr_ty (erT_lift1_zero_inst_trueI hAc (by otype) (by otype : Tm env Γc1 (.bvar 3))) happ
    have htrueS0 := bcongr_ty (osymm tag7_1_zero) (BDeriv_trueS_ty (by otype : Tm env Γc1 (erCtxT (encExpr A) (g.lift.lift.lift.lift.lift) (.bvar 3))))
    have hlam_eq := blamDF htrueS0 happ'
    have hfull := btrans hlam_eq heta
    have hge_l1 : Thm env Γc1 (lit 1 ≤ₒ flevelT (liftT (lit 1) (e.lift.lift.lift.lift.lift) zero) (S (pair zero (.bvar 3)))) := by
      orw_ [flevelT_lift1_zero]; exact hge_e
    have hge_app : Thm env Γc1 (lit 1 ≤ₒ flevelT (tagT 7 3 (pair (liftT (lit 1) (e.lift.lift.lift.lift.lift) zero) zero)) (S (pair zero (.bvar 3)))) := by
      orw_ [flevelT_app]; exact hge_l1
    have her_b0 : Thm env Γc1 (erT (encExpr A) zero (S (pair zero (.bvar 3))) =ₒ trueIT) := by
      orw_ [erT_zero_bvar (encA := encExpr A) (by otype : Tm env Γc1 (S (pair zero (.bvar 3)))),
            nthLvlT_zero_cons Obj.zeroTy (by otype : Tm env Γc1 (.bvar 3)), ifzT_zero trueITTy Obj.zeroTy]
    have hlhs : Thm env Γc1 (tagT 7 4 (pair trueST (tagT 7 3 (pair (liftT (lit 1) (erT (encExpr A) (e.lift.lift.lift.lift.lift) (.bvar 3)) zero) trueIT))) =ₒ
        erT (encExpr A) (tagT 7 4 (pair (D.lift.lift.lift.lift.lift) (tagT 7 3 (pair (liftT (lit 1) (e.lift.lift.lift.lift.lift) zero) zero)))) (.bvar 3)) := by
      have hlam_p := erT_lam_0 (encA := encExpr A) (by otype : Tm env Γc1 (D.lift.lift.lift.lift.lift)) (by otype) (by otype : Tm env Γc1 (.bvar 3)) hD0 hge_app
      have happ_p := erT_app_pos (encA := encExpr A) (by otype) Obj.zeroTy (by otype : Tm env Γc1 (S (pair zero (.bvar 3)))) hge_l1
      have hlif_p := erT_lift1_zero hAc (by otype : Tm env Γc1 (e.lift.lift.lift.lift.lift)) Obj.zeroTy (by otype : Tm env Γc1 (.bvar 3))
      have h1 := tagT7_congr 3 (by otype) (by otype) (pair_congr (by otype) (by otype) trueITTy (by otype) (osymm hlif_p) (osymm her_b0))
      have h2 := otrans h1 (osymm happ_p)
      have h3 := tagT7_congr 4 (by otype) (by otype) (pair_congr trueSTTy trueSTTy (by otype) (by otype) (Thm.refl trueSTTy) h2)
      exact otrans h3 (osymm hlam_p)
    exact bcongr_tmt hlhs (Thm.refl (by otype)) (osymm hPi) hfull
  · ointro_c; ointro_c hDS
    dsimp only [Γc] at he_er hB_ge2 hge_e
    olift_c he_er; olift_c hB_ge2; olift_c hge_e
    let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hDS
    have hPi := erT_forallE_22 (encA := encExpr A) (by otype) (by otype) (by otype : Tm env Γc1 (.bvar 4)) (by otype : Tm env Γc1 (.bvar 1)) hDS hB_ge2
    have he_er' := bcongr_ty hPi he_er
    have heta := betaDF he_er'
    have hge_l1 : Thm env Γc1 (lit 1 ≤ₒ flevelT (liftT (lit 1) (e.lift.lift.lift.lift.lift.lift) zero) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4)))) := by
      orw_ [flevelT_lift1_zero]; exact hge_e
    have hge_app : Thm env Γc1 (lit 1 ≤ₒ flevelT (tagT 7 3 (pair (liftT (lit 1) (e.lift.lift.lift.lift.lift.lift) zero) zero)) (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4)))) := by
      orw_ [flevelT_app]; exact hge_l1
    have her_b0 : Thm env Γc1 (erT (encExpr A) zero (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4))) =ₒ zero) := by
      orw_ [erT_zero_bvar (encA := encExpr A) (by otype : Tm env Γc1 (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4)))),
            nthLvlT_zero_cons (by otype) (by otype : Tm env Γc1 (.bvar 4)),
            ifzT_eq_succ (by otype) (by otype : Tm env Γc1 (.bvar 1)) trueITTy Obj.zeroTy hDS]
    have hlhs : Thm env Γc1 (tagT 7 4 (pair (erT (encExpr A) (D.lift.lift.lift.lift.lift.lift) (.bvar 4)) (tagT 7 3 (pair (liftT (lit 1) (erT (encExpr A) (e.lift.lift.lift.lift.lift.lift) (.bvar 4)) zero) zero))) =ₒ
        erT (encExpr A) (tagT 7 4 (pair (D.lift.lift.lift.lift.lift.lift) (tagT 7 3 (pair (liftT (lit 1) (e.lift.lift.lift.lift.lift.lift) zero) zero)))) (.bvar 4)) := by
      have hlam_p := erT_lam_S (encA := encExpr A) (by otype : Tm env Γc1 (D.lift.lift.lift.lift.lift.lift)) (by otype) (by otype : Tm env Γc1 (.bvar 4)) (by otype : Tm env Γc1 (.bvar 1)) hDS hge_app
      have happ_p := erT_app_pos (encA := encExpr A) (by otype) Obj.zeroTy (by otype : Tm env Γc1 (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1)) (.bvar 4)))) hge_l1
      have hlif_p := erT_lift1_zero hAc (by otype : Tm env Γc1 (e.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γc1 (sub (flevelT (D.lift.lift.lift.lift.lift.lift) (.bvar 4)) (lit 1))) (by otype : Tm env Γc1 (.bvar 4))
      have h1 := tagT7_congr 3 (by otype) (by otype) (pair_congr (by otype) (by otype) Obj.zeroTy (by otype) (osymm hlif_p) (osymm her_b0))
      have h2 := otrans h1 (osymm happ_p)
      have h3 := tagT7_congr 4 (by otype) (by otype)
        (pair_congr (by otype) (by otype) (by otype) (by otype)
          (Thm.refl (by otype : Tm env Γc1 (erT (encExpr A) (D.lift.lift.lift.lift.lift.lift) (.bvar 4)))) h2)
      exact otrans h3 (osymm hlam_p)
    exact bcongr_tmt hlhs (Thm.refl (by otype)) (osymm hPi) heta

private theorem er_sound_extra {A : VExpr} (hAc : A.ClosedN 0) {Δ : List VExpr} {c g e1 e2 B : VExpr}
    (hc : Tm env Δ c) (hg : Tm env Δ g) (he1 : Tm env Δ e1) (he2 : Tm env Δ e2) (hB : Tm env Δ B)
    (htag : Thm env Δ (mod 16 c =ₒ lit 12)) (hcert : Thm env Δ (certT clT (fun _ => true) c =ₒ zero))
    (hleaf : Thm env Δ (leafT c =ₒ zero)) (hj : Thm env Δ (jT c =ₒ judgT g e1 e2 B)) :
    Thm env Δ (erSoundP (encExpr A) g e1 e2 B) := by
  refine cl_extra_elim hc hg he1 he2 hB (erSoundP_ty (encExpr A) hg he1 he2 hB) htag hcert hleaf hj
    -- iotaSucc
    (fun Δ' k u hu hle1 he1' he2' hB' mkNat wkT _ => by
      have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hB := wkT hB
      rw [erSoundP_liftN]; unfold erSoundP; ointro_c _h1; ointro_c; ointro_c _h2; ointro_c hge
      olift_c he1'; olift_c he2'; olift_c hB'; olift_c hle1; olift_c mkNat
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hge
      have hnat0 := mkNat_spec4 mkNat (by otype : Tm env Γc (erCtxT (encExpr A) ((g.liftN k 0).lift.lift.lift.lift) (.bvar 2)))
      have hd := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT (by otype : Tm env Γc (u.lift.lift.lift.lift)))).mp hle1
      refine Thm.disjEH (by otype) (by otype) (by otype) hd
        (fun h1 => by
          onorm_c at h1 ⊢
          olift_c hge; olift_c he1'; olift_c hle1
          obtain ⟨hfl1, _, _⟩ := flevelT_iotaSuccT (by otype : Tm env _ (u.lift.lift.lift.lift.lift)) (by otype : Tm env _ (.bvar 3)) hle1
          orw_ [he1', hfl1, h1, lit_sub 1 1] at hge
          exact Thm.exfalso (not_lt_zero Obj.zeroTy hge) (by otype))
        (fun h2 => by
          onorm_c at h2 ⊢
          olift_c he1'; olift_c he2'; olift_c hB'; olift_c hnat0
          let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
          obtain ⟨her1, her2, herT⟩ := erT_iotaSuccT_two hAc (by otype : Tm env Γc1 (u.lift.lift.lift.lift.lift)) (by otype : Tm env Γc1 (.bvar 3)) h2
          exact bcongr_tmt (by orw_ [he1', her1]) (by orw_ [he2', her2]) (by orw_ [hB', herT]) hnat0))
    -- iotaZero
    (fun Δ' k u hu hle1 he1' he2' hB' mkNat wkT _ => by
      have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hB := wkT hB
      rw [erSoundP_liftN]; unfold erSoundP; ointro_c _h1; ointro_c; ointro_c _h2; ointro_c hge
      olift_c he1'; olift_c he2'; olift_c hB'; olift_c hle1; olift_c mkNat
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hge
      have hnat0 := mkNat_spec4 mkNat (by otype : Tm env Γc (erCtxT (encExpr A) ((g.liftN k 0).lift.lift.lift.lift) (.bvar 2)))
      have hd := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT (by otype : Tm env Γc (u.lift.lift.lift.lift)))).mp hle1
      refine Thm.disjEH (by otype) (by otype) (by otype) hd
        (fun h1 => by
          onorm_c at h1 ⊢
          olift_c hge; olift_c he1'; olift_c hle1
          obtain ⟨hfl1, _, _⟩ := flevelT_iotaZeroT (by otype : Tm env _ (u.lift.lift.lift.lift.lift)) (by otype : Tm env _ (.bvar 3)) hle1
          orw_ [he1', hfl1, h1, lit_sub 1 1] at hge
          exact Thm.exfalso (not_lt_zero Obj.zeroTy hge) (by otype))
        (fun h2 => by
          onorm_c at h2 ⊢
          olift_c he1'; olift_c he2'; olift_c hB'; olift_c hnat0
          let Γc1 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
          obtain ⟨her1, her2, herT⟩ := erT_iotaZeroT_two hAc (by otype : Tm env Γc1 (u.lift.lift.lift.lift.lift)) (by otype : Tm env Γc1 (.bvar 3)) h2
          exact bcongr_tmt (by orw_ [he1', her1]) (by orw_ [he2', her2]) (by orw_ [hB', herT]) hnat0))

/-- **Theorem A (`er_sound_obj`)**: every `BDeriv clT` judgment at `flevelT e1 γ ≥ 1` under
`CtxSortsOKT g` and `FLevelOKT g γ` translates via `erT` into a `BDeriv natT` judgment in
`erCtxT (encExpr A) g γ`! -/
theorem er_sound_obj {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {g γ e1 e2 T : VExpr}
    (hg : Tm env Γ g) (hγ : Tm env Γ γ) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hT : Tm env Γ T)
    (hd : Thm env Γ (BDeriv clT g e1 e2 T))
    (hcs : Thm env Γ (CtxSortsOKT g))
    (hfl : Thm env Γ (FLevelOKT g γ))
    (hge : Thm env Γ (lit 1 ≤ₒ flevelT e1 γ)) :
    Thm env Γ (BDeriv natT (erCtxT (encExpr A) g γ) (erT (encExpr A) e1 γ) (erT (encExpr A) e2 γ) (erT (encExpr A) T γ)) := by
  have hAc : A.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  refine specEr hγ ?_ hcs hfl hge
  exact BDeriv.ind (erSoundP (encExpr A)) (fun hg he1 he2 hT => erSoundP_ty (encExpr A) hg he1 he2 hT)
    (erSoundP_liftN (encExpr A)) (erSoundP_inst (encExpr A))
    -- 0: bvar
    (fun {Δ g i B} hg hi hB hlk => by
      unfold erSoundP; ointro_c _hcs; ointro_c; ointro_c hfl; ointro_c hge
      olift_c hfl; olift_c hlk
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hge
      have hg4 : Tm env Γc (g.lift.lift.lift.lift) := by otype
      have hi4 : Tm env Γc (i.lift.lift.lift.lift) := by otype
      have hB4 : Tm env Γc (B.lift.lift.lift.lift) := by otype
      have hγ4 : Tm env Γc (.bvar 2) := by otype
      have hflb : Thm env Γc (flevelT (add (mul (lit 7) (i.lift.lift.lift.lift)) zero) (.bvar 2) =ₒ nthLvlT (i.lift.lift.lift.lift) (.bvar 2)) :=
        flevelT_bvar hi4 hγ4
      orw_ [hflb] at hge
      have hns := succ_sub_one_of_pos (by otype) hge
      have hlen := Thm.conjE1 (by otype) (by otype) hfl
      have hlkE : Thm env Γc (lookT (erCtxT (encExpr A) (g.lift.lift.lift.lift) (.bvar 2)) (i.lift.lift.lift.lift) =ₒ
          S (erT (encExpr A) (B.lift.lift.lift.lift) (.bvar 2))) := by
        have h := (lookT_erCtxT (env := env) hAc).weak0 (Γ := Γc)
        have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE h hi4) hg4) hγ4) hB4; onorm_c at s
        have r := (s.mp hlen).mp hlk
        orw_ [← hns, ifzT_succ (by otype) trueSTTy (by otype)] at r
        exact r
      have hb := bbvar (T := natT) hlkE
      have her_i : Thm env Γc (tagT 7 0 (i.lift.lift.lift.lift) =ₒ erT (encExpr A) (tagT 7 0 (i.lift.lift.lift.lift)) (.bvar 2)) := by
        have h1 := erT_bvar (encA := encExpr A) hi4 hγ4
        have h2 := ifzT_congr_c (by otype) (by otype) trueITTy (by otype : Tm env Γc (tagT 7 0 (i.lift.lift.lift.lift))) (osymm hns)
        have h3 := ifzT_succ (by otype : Tm env Γc (sub (nthLvlT (i.lift.lift.lift.lift) (.bvar 2)) (lit 1))) trueITTy (by otype : Tm env Γc (tagT 7 0 (i.lift.lift.lift.lift)))
        exact osymm (otrans h1 (otrans h2 h3))
      exact bcongr_tmt her_i her_i (Thm.refl (by otype : Tm env Γc (erT (encExpr A) (B.lift.lift.lift.lift) (.bvar 2)))) hb)
    -- 1: symm
    (fun {Δ g e1 e2 B} hg he1 he2 hB hd ih => by
      unfold erSoundP; ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hge
      olift_c hcs; olift_c hfl; olift_c hd; olift_c ih
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hge
      obtain ⟨hfeq, _⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 2)) hd hcs hfl
      have hge2 : Thm env Γc (lit 1 ≤ₒ flevelT (e2.lift.lift.lift.lift) (.bvar 2)) := by orw_ [hfeq]; exact hge
      exact bsymm (specEr (by otype : Tm env Γc (.bvar 2)) ih hcs hfl hge2))
    -- 2: trans
    (fun {Δ g e1 m e2 B} hg he1 hm he2 hB hd1 _ ih1 ih2 => by
      unfold erSoundP; ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hge
      olift_c hcs; olift_c hfl; olift_c hd1; olift_c ih1; olift_c ih2
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hge
      obtain ⟨hfeq, _⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 2)) hd1 hcs hfl
      have hgem : Thm env Γc (lit 1 ≤ₒ flevelT (m.lift.lift.lift.lift) (.bvar 2)) := by orw_ [← hfeq]; exact hge
      have d1 := specEr (by otype : Tm env Γc (.bvar 2)) ih1 hcs hfl hge
      have d2 := specEr (by otype : Tm env Γc (.bvar 2)) ih2 hcs hfl hgem
      exact btrans d1 d2)
    -- 3: sortDF
    (fun {Δ g l1 l2} hg hl1 hl2 h1 h2 => by
      unfold erSoundP; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hge
      olift_c h1; olift_c h2
      have ds := BDeriv.sortDF (T := natT) (by otype : Tm env _ (erCtxT (encExpr A) (g.lift.lift.lift.lift) (.bvar 2))) (by otype) (by otype) h1 h2
      exact bcongr_tmt
        (osymm (erT_sort (encA := encExpr A) (by otype) (by otype : Tm env _ (.bvar 2))))
        (osymm (erT_sort (encA := encExpr A) (by otype) (by otype : Tm env _ (.bvar 2))))
        (osymm (erT_sort (encA := encExpr A) (by otype) (by otype : Tm env _ (.bvar 2)))) ds)
    -- 4: constDF
    (fun hc hg he1 he2 hB htag hcert hleaf hj => er_sound_constDF hAc hc hg he1 he2 hB htag hcert hleaf hj)
    -- 5: appDF
    (fun hg hD hB hf1 hf2 ha1 ha2 hd1 hd2 ih1 ih2 => er_sound_appDF hAc hg hD hB hf1 hf2 ha1 ha2 hd1 hd2 ih1 ih2)
    -- 6: lamDF
    (fun hg hu hD1 hD2 hb1 hb2 hB hdD hdb ihD ihb => er_sound_lamDF (A := A) hg hu hD1 hD2 hb1 hb2 hB hdD hdb ihD ihb)
    -- 7: forallEDF
    (fun hg hu hv hD1 hD2 hB1 hB2 hlu hlv hdD hdB ihD ihB => er_sound_forallEDF hA hAc hg hu hv hD1 hD2 hB1 hB2 hlu hlv hdD hdB ihD ihB)
    -- 8: defeqDF
    (fun {Δ g u A1 A2 e1 e2} hg hu hA1 hA2 he1 he2 _ hde ihA ihe => by
      unfold erSoundP; ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hge
      olift_c hcs; olift_c hfl; olift_c hde; olift_c ihA; olift_c ihe
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hge
      have hγc : Tm env Γc (.bvar 2) := by otype
      obtain ⟨_, he_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) hγc hde hcs hfl
      have hA_ge : Thm env Γc (lit 1 ≤ₒ flevelT (A1.lift.lift.lift.lift) (.bvar 2)) := by
        orw_ [← he_ty]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
      have hA_er := bcongr_ty (erT_sort (encA := encExpr A) (by otype) hγc) (specEr hγc ihA hcs hfl hA_ge)
      have he_er := specEr hγc ihe hcs hfl hge
      exact bdefeqDF hA_er he_er)
    -- 9: beta
    (fun hg hD hb hB ha _ hda ihb iha => er_sound_beta hAc hg hD hb hB ha hda ihb iha)
    -- 10: eta
    (fun hg he hD hB hde ihe => er_sound_eta hAc hg he hD hB hde ihe)
    -- 11: proofIrrel
    (fun {Δ g p h1 h2} hg hp hh1 hh2 hdp hd1 _ _ _ _ => by
      unfold erSoundP; ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hge
      olift_c hcs; olift_c hfl; olift_c hdp; olift_c hd1
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hge
      have hγc : Tm env Γc (.bvar 2) := by otype
      obtain ⟨_, hp_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (litTy 1) hγc hdp hcs hfl
      obtain ⟨_, hh1_ty⟩ := bdefeq_flevel_obj (by otype) (by otype) (by otype) (by otype) hγc hd1 hcs hfl
      have hfl1 : Thm env Γc (flevelT (lit 1) (.bvar 2) =ₒ lit 2) := by
        orw_ [← tag7_1_zero, flevelT_sort Obj.zeroTy hγc, levT_zero, lit_sub 1 1, zero_add (litTy 2)]
      orw_ [hfl1] at hp_ty
      have hp1 := (succ_inj (by otype) (litTy 1)).mp hp_ty
      orw_ [hp1] at hh1_ty
      have h10 := (succ_inj (by otype) Obj.zeroTy).mp hh1_ty
      orw_ [h10] at hge
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hge) (by otype))
    -- 12: extra
    (fun hc hg he1 he2 hB htag hcert hleaf hj => er_sound_extra hAc hc hg he1 he2 hB htag hcert hleaf hj)
    hg he1 he2 hT hd

end ErSoundProof

end Incomplete.FriedmanSound
