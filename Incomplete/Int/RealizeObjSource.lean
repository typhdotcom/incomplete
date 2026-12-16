module
import all Init.Prelude
import all Lean.Level

public import Incomplete.Int.RealizeObjLaws

/-!
# Source `liftT`/`instT` commutation and closed exactness for `krRzT` (`RealizeObjSource`)

Proves:
- **Part 0**: `packSt_zero`, `instL1T_param0`, `instT_liftT1_bvar0`;
- **Part 1**: Source `liftT (lit 1) e j` invariance (`krRzT_lift1_c`, `krRzT_lift1_zero`,
  `krT_lift1_ext`, `rzT_lift1_ext`, `krLevelT_lift1_ext`);
- **Part 2**: `AppCompat` / `AppCompatAll` (with introductions for non-lambdas, small-domain
  lambdas, and large-domain eta-expansions) and source `instT e a j` commutation
  (`krRzT_inst_c`, `krRzT_inst_zero`, `krT_inst_zero_small`, `rzT_inst_zero_small`,
  `krLevelT_inst_zero_small`);
- **Part 3**: Closed exactness (`SmallExpr`, `instL1T_of_expr`, `krRzT_of_smallExpr`)
  yielding `krT_X0_eq : krT (numT (encExpr X₀)) zero =ₒ numT (encExpr (Realize.kr [] [] X₀))`.
-/

@[expose] public section

namespace Incomplete.RealizeObj
open Lean4Lean
open Obj hiding tlL appT appT_liftN appT_inst
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct FriedmanObj FriedmanSound Realize

attribute [local irreducible] krRzT flevelT nthLvlT nthExprT nthBvarT instL1T extSt liftListT instListT isLargeT krPiPropSmallT krPiPropLargeT rzPiSmallT rzPiLargeT

/-! ### Part 0: `packSt_zero`, `instL1T_param0`, and sentinel/lift identities -/

def maxLT (u v : VExpr) : VExpr := tagT 4 2 (pair u v)

section Helpers
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

private theorem krT_congr_krRzT {e1 s1 e2 s2 : VExpr}
    (he1 : Tm env Γ e1) (hs1 : Tm env Γ s1) (he2 : Tm env Γ e2) (hs2 : Tm env Γ s2)
    (h : Thm env Γ (krRzT e1 s1 =ₒ krRzT e2 s2)) :
    Thm env Γ (krT e1 s1 =ₒ krT e2 s2) := by
  unfold krT; orw_ [h]

private theorem rzT_congr_krRzT {e1 s1 e2 s2 : VExpr}
    (he1 : Tm env Γ e1) (hs1 : Tm env Γ s1) (he2 : Tm env Γ e2) (hs2 : Tm env Γ s2)
    (h : Thm env Γ (krRzT e1 s1 =ₒ krRzT e2 s2)) :
    Thm env Γ (rzT e1 s1 =ₒ rzT e2 s2) := by
  unfold rzT; orw_ [h]

private theorem krLevelT_congr_krRzT {e1 s1 e2 s2 : VExpr}
    (he1 : Tm env Γ e1) (hs1 : Tm env Γ s1) (he2 : Tm env Γ e2) (hs2 : Tm env Γ s2)
    (h : Thm env Γ (krRzT e1 s1 =ₒ krRzT e2 s2)) :
    Thm env Γ (krLevelT e1 s1 =ₒ krLevelT e2 s2) := by
  unfold krLevelT; orw_ [h]

private theorem le_zero_eq {x : VExpr} (hx : Tm env Γ x) (hle : Thm env Γ (x ≤ₒ zero)) :
    Thm env Γ (x =ₒ zero) := by
  refine cases_zero_succ hx (by otype) ?_ ?_
  · ointro_c hz; exact hz
  · ointro_c; ointro_c hS; olift_c hle; orw_ [hS, sub_zero] at hle
    exact Thm.exfalso ((succ_ne_zero (by otype)).mp hle) (by otype)

theorem pair_zero_zero : Thm env Γ (pair zero zero =ₒ zero) := by
  have hf : Thm env Γ (fst zero =ₒ zero) := le_zero_eq (by otype) (Obj.fst_le Obj.zeroTy)
  have hs : Thm env Γ (snd zero =ₒ zero) := le_zero_eq (by otype) (Obj.snd_le Obj.zeroTy)
  have hp := Obj.pair_fst_snd (env := env) (Γ := Γ) Obj.zeroTy
  orw_ [hf, hs] at hp; exact hp

theorem packSt_zero : Thm env Γ (packSt zero zero zero zero zero =ₒ zero) := by
  unfold packSt; orw_ [pair_zero_zero, pair_zero_zero, pair_zero_zero, pair_zero_zero]

theorem packSt_eta {st : VExpr} (hst : Tm env Γ st) :
    Thm env Γ (st =ₒ packSt (stγ st) (stK st) (stR st) (stV st) (stSh st)) := by
  unfold packSt stγ stK stR stV stSh
  have h4 := Obj.pair_fst_snd (by otype : Tm env Γ (snd (snd (snd st))))
  have h3 := Obj.pair_fst_snd (by otype : Tm env Γ (snd (snd st)))
  have h2 := Obj.pair_fst_snd (by otype : Tm env Γ (snd st))
  have h1 := Obj.pair_fst_snd hst
  orw_ [h4, h3, h2, h1]

private theorem cases_lt4_h {r P : VExpr} (hr : Tm env Γ r) (hlt : Thm env Γ (r <ₒ lit 4))
    (hP : env.HasType Γ P (.sort .zero))
    (h0 : Thm env ((r =ₒ lit 0) :: Γ) (r.lift =ₒ lit 0) → Thm env ((r =ₒ lit 0) :: Γ) P.lift)
    (h1 : Thm env ((r =ₒ lit 1) :: Γ) (r.lift =ₒ lit 1) → Thm env ((r =ₒ lit 1) :: Γ) P.lift)
    (h2 : Thm env ((r =ₒ lit 2) :: Γ) (r.lift =ₒ lit 2) → Thm env ((r =ₒ lit 2) :: Γ) P.lift)
    (h3 : Thm env ((r =ₒ lit 3) :: Γ) (r.lift =ₒ lit 3) → Thm env ((r =ₒ lit 3) :: Γ) P.lift) :
    Thm env Γ P := by
  have step : ∀ (k : Nat),
      Thm env Γ (r =ₒ lit k →ₒ P) →
      Thm env Γ (r <ₒ lit k →ₒ P) → Thm env Γ (r <ₒ lit (k + 1) →ₒ P) := fun k heq' hltprev =>
    Thm.introH (by otype) fun hlt' =>
      let hlt'' : Thm env ((r <ₒ lit (k + 1)) :: Γ) (r.lift <ₒ S (lit k)) :=
        by simpa only [VExpr_lift_nr, obj_simp, lit_eq_succ (j := k)] using hlt'
      Thm.disjEH (by otype) (by otype) hP.weak
        (eq_or_lt_of_le (weakNat hr) (litTy k) (le_of_succ_le_succ (weakNat hr) (litTy k) hlt''))
        (fun he => (by simpa only [VExpr_lift_nr, obj_simp] using heq'.weak.weak : Thm env _ (r.lift.lift =ₒ lit k →ₒ P.lift.lift)).mp (by simpa only [VExpr_lift_nr, obj_simp] using he))
        (fun hl => (by simpa only [VExpr_lift_nr, obj_simp] using hltprev.weak.weak : Thm env _ (r.lift.lift <ₒ lit k →ₒ P.lift.lift)).mp (by simpa only [VExpr_lift_nr, obj_simp] using hl))
  have mkImp : ∀ (k : Nat),
      (Thm env ((r =ₒ lit k) :: Γ) (r.lift =ₒ lit k) → Thm env ((r =ₒ lit k) :: Γ) P.lift) →
      Thm env Γ (r =ₒ lit k →ₒ P) := fun k f =>
    Thm.introH (EqNTy hr (litTy k)) fun hk => f (by simpa only [VExpr_lift_nr, obj_simp] using hk)
  have hlt0 : Thm env Γ (r <ₒ lit 0 →ₒ P) :=
    Thm.introH (by otype) fun h => Thm.exfalso (not_lt_zero (weakNat hr) (by simpa only [VExpr_lift_nr, obj_simp] using h)) hP.weak
  exact (step 3 (mkImp 3 h3) (step 2 (mkImp 2 h2) (step 1 (mkImp 1 h1) (step 0 (mkImp 0 h0) hlt0)))).mp hlt

private theorem div_mod_spec4 {P x : VExpr} (_ : Thm env Γ P) (hx : Tm env Γ x) :
    Thm env Γ (x =ₒ add (mul (lit 4) (div 4 x)) (mod 4 x) ∧ₒ mod 4 x <ₒ lit 4) :=
  div_mod_spec (by decide : 0 < 4) hx

theorem instL1LvlT_self_param0_c :
    Thm env [] (∀ₒ l, instL1LvlT l param0Code =ₒ l) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih
  refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
  · ointro_c h0; orw_ [h0, instL1LvlT_zero]
  · ointro_c; ointro_c hS; olift_c ih
    have hspec := div_mod_spec4 hS (by otype : Tm env _ (.bvar 1))
    have hdiv := Thm.conjE1 (by otype) (by otype) hspec
    have hlt4 := Thm.conjE2 (by otype) (by otype) hspec
    ohave hq_lt : (div 4 (.bvar 1) <ₒ .bvar 3) := by
      ohave h1 : (mul (lit 4) (div 4 (.bvar 1)) ≤ₒ .bvar 1) := by
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hdiv
        generalize hq : div 4 (.bvar 1) = q at hdiv ⊢
        generalize hr : mod 4 (.bvar 1) = r at hdiv ⊢
        have hqT : Tm env Γc q := by subst hq; otype
        have hrT : Tm env Γc r := by subst hr; otype
        orw_ [hdiv]; exact le_add_right (by otype) hrT
      ohave hle0 : (div 4 (.bvar 1) ≤ₒ mul (lit 4) (div 4 (.bvar 1))) := by
        ohave hm : (mul (lit 4) (div 4 (.bvar 1)) =ₒ add (mul (div 4 (.bvar 1)) (lit 3)) (div 4 (.bvar 1))) := by
          orw_ [mul_comm (litTy 4) (by otype)]
          rw [show lit 4 = S (lit 3) from rfl]
          exact mul_succ (by otype) (litTy 3)
        ohave hl : (div 4 (.bvar 1) ≤ₒ add (mul (div 4 (.bvar 1)) (lit 3)) (div 4 (.bvar 1))) :=
          le_add_left (by otype) (by otype)
        orw_ [hm]; exact hl
      ohave hle : (div 4 (.bvar 1) ≤ₒ .bvar 1) :=
        le_trans (by otype) (by otype) (by otype) hle0 h1
      orw_ [hS]; exact succ_le_succ (by otype) (by otype) hle
    refine cases_lt4_h (by otype) hlt4 (by otype)
      (fun r0 => by
        olift_c hdiv; olift_c hS; olift_c hq_lt; olift_c ih; onorm_c at r0 ⊢
        ohave hl_eq : (.bvar 4 =ₒ tagT 4 1 (div 4 (.bvar 2))) := by
          unfold tagT; orw_ [r0, add_zero] at hdiv
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hdiv
          unfold div; generalize hq : app2 (fn (divC 4 (var 0))) zero (.bvar 2) = q at hdiv ⊢
          have _hqT : Tm env Γc q := by subst hq; exact (by otype : Tm env Γc (div 4 (.bvar 2)))
          rw [show lit 1 = S zero from rfl]; orw_ [hS, hdiv, add_succ, add_zero]
        have sih0 := Thm.allE ih (by otype : Tm env _ (div 4 (.bvar 2))); onorm_c at sih0
        have sih := sih0.mp hq_lt
        orw_ [hl_eq, instL1LvlT_succ, sih])
      (fun r1 => by
        olift_c hdiv; olift_c hS; olift_c hq_lt; olift_c ih; onorm_c at r1 ⊢
        ohave hl_eq : (.bvar 4 =ₒ maxLT (fst (div 4 (.bvar 2))) (snd (div 4 (.bvar 2)))) := by
          unfold maxLT tagT; orw_ [r1, ← Obj.pair_fst_snd (by otype : Tm env _ (div 4 (.bvar 2)))] at hdiv
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hdiv
          unfold div fst snd; generalize hq : app2 (fn (divC 4 (var 0))) zero (.bvar 2) = q at hdiv ⊢
          have _hqT : Tm env Γc q := by subst hq; exact (by otype : Tm env Γc (div 4 (.bvar 2)))
          rw [show lit 2 = S (lit 1) from rfl]; orw_ [hS, hdiv, ← add_succ]
        have ha_lt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hq_lt
        have hb_lt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hq_lt
        have iha0 := Thm.allE ih (by otype : Tm env _ (fst (div 4 (.bvar 2)))); onorm_c at iha0
        have iha := iha0.mp ha_lt
        have ihb0 := Thm.allE ih (by otype : Tm env _ (snd (div 4 (.bvar 2)))); onorm_c at ihb0
        have ihb := ihb0.mp hb_lt
        unfold maxLT at hl_eq; orw_ [hl_eq, instL1LvlT_max, iha, ihb])
      (fun r2 => by
        olift_c hdiv; olift_c hS; olift_c hq_lt; olift_c ih; onorm_c at r2 ⊢
        ohave hl_eq : (.bvar 4 =ₒ imaxLT (fst (div 4 (.bvar 2))) (snd (div 4 (.bvar 2)))) := by
          unfold imaxLT tagT; orw_ [r2, ← Obj.pair_fst_snd (by otype : Tm env _ (div 4 (.bvar 2)))] at hdiv
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hdiv
          unfold div fst snd; generalize hq : app2 (fn (divC 4 (var 0))) zero (.bvar 2) = q at hdiv ⊢
          have _hqT : Tm env Γc q := by subst hq; exact (by otype : Tm env Γc (div 4 (.bvar 2)))
          rw [show lit 3 = S (lit 2) from rfl]; orw_ [hS, hdiv, ← add_succ]
        have ha_lt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hq_lt
        have hb_lt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hq_lt
        have iha0 := Thm.allE ih (by otype : Tm env _ (fst (div 4 (.bvar 2)))); onorm_c at iha0
        have iha := iha0.mp ha_lt
        have ihb0 := Thm.allE ih (by otype : Tm env _ (snd (div 4 (.bvar 2)))); onorm_c at ihb0
        have ihb := ihb0.mp hb_lt
        orw_ [hl_eq, instL1LvlT_imax, iha, ihb])
      (fun r3 => by
        olift_c hdiv; olift_c hS; onorm_c at r3 ⊢
        refine cases_zero_succ (by otype : Tm env _ (div 4 (.bvar 2))) (by otype) ?_ ?_
        · ointro_c hq0; olift_c hdiv; olift_c hS; olift_c r3
          ohave hl4 : (.bvar 5 =ₒ param0Code) := by
            unfold param0Code; orw_ [r3, hq0, mul_zero, zero_add] at hdiv
            rw [show lit 4 = S (lit 3) from rfl]; orw_ [hS, hdiv]
          orw_ [hl4, instL1LvlT_param0]
        · ointro_c; ointro_c hqS; olift_c hS; olift_c r3
          ohave hsub : (sub (.bvar 6) (lit 1) =ₒ .bvar 4) := by orw_ [hS, sub_one_succ]
          ohave h3S : (lit 3 =ₒ S (lit 2)) := Thm.refl (litTy 3)
          ohave h2S : (lit 2 =ₒ S (lit 1)) := Thm.refl (litTy 2)
          ohave h1S : (lit 1 =ₒ S zero) := Thm.refl (litTy 1)
          orw_ [instL1LvlT_unfold (by otype) param0CodeTy, ifzT_eq_succ (by otype) (by otype) Obj.zeroTy (by otype) hS,
            hsub, r3, hqS,
            ifzT_eq_succ (litTy 3) (litTy 2) (by otype) (by otype) h3S, lit_sub 3 1,
            ifzT_eq_succ (litTy 2) (litTy 1) (by otype) (by otype) h2S, lit_sub 3 2,
            ifzT_eq_succ (litTy 1) Obj.zeroTy (by otype) (by otype) h1S, ifzT_succ])

theorem instL1LvlT_self_param0 {l : VExpr} (hl : Tm env Γ l) :
    Thm env Γ (instL1LvlT l param0Code =ₒ l) := by
  have s := Thm.allE (instL1LvlT_self_param0_c (env := env)).weak0 hl
  onorm_c at s; exact s

theorem instL1LsT_self_param0_c :
    Thm env [] (∀ₒ ls, instL1LsT ls param0Code =ₒ ls) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih
  refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
  · ointro_c h0; orw_ [h0, instL1LsT_zero]
  · ointro_c; ointro_c hS; olift_c ih
    have hp := eq_succ_pair_of_eq_succ (by otype) (by otype) hS
    ohave hlt : (snd (.bvar 1) <ₒ .bvar 3) :=
      lt_of_le_of_lt (by otype) (by otype) (by otype)
        (Obj.snd_le (by otype)) (by orw_ [hS]; exact le_refl (STy (by otype)))
    have sih0 := Thm.allE ih (by otype : Tm env _ (snd (.bvar 1))); onorm_c at sih0
    have sih := sih0.mp hlt
    orw_ [hp, instL1LsT_cons, instL1LvlT_self_param0, sih]

theorem instL1LsT_self_param0 {ls : VExpr} (hls : Tm env Γ ls) :
    Thm env Γ (instL1LsT ls param0Code =ₒ ls) := by
  have s := Thm.allE (instL1LsT_self_param0_c (env := env)).weak0 hls
  onorm_c at s; exact s

theorem instL1T_param0_c :
    Thm env [] (∀ₒ e, instL1T e param0Code =ₒ e) := by
  refine expr_ind (Γ := []) (P := instL1T (.bvar 0) param0Code =ₒ .bvar 0) (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c
    have h0 := instL1T_bvar (env := env) (Γ := [nat]) (by otype : Tm env _ (.bvar 0)) param0CodeTy
    unfold bvarE tagT at h0; rw [lit_zero] at h0; orw_ [add_zero] at h0; exact h0
  · onorm_c; ointro_c
    have h1 := instL1T_sort (env := env) (Γ := [nat]) (by otype : Tm env _ (.bvar 0)) param0CodeTy
    unfold sortE tagT at h1; orw_ [h1, instL1LvlT_self_param0]
  · onorm_c; ointro_c
    have h2 := instL1T_const (env := env) (Γ := [nat]) (by otype : Tm env _ (fst (.bvar 0))) (by otype : Tm env _ (snd (.bvar 0))) param0CodeTy
    unfold constE tagT at h2; orw_ [Obj.pair_fst_snd] at h2
    orw_ [h2, instL1LsT_self_param0, Obj.pair_fst_snd]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2
    olift_c ih1
    ohave h3 : (instL1T (appE (.bvar 3) (.bvar 2)) param0Code =ₒ appE (instL1T (.bvar 3) param0Code) (instL1T (.bvar 2) param0Code)) :=
      instL1T_app (by otype) (by otype) param0CodeTy
    unfold appE tagT at h3; orw_ [h3, ih1, ih2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2
    olift_c ih1
    ohave h4 : (instL1T (lamE (.bvar 3) (.bvar 2)) param0Code =ₒ lamE (instL1T (.bvar 3) param0Code) (instL1T (.bvar 2) param0Code)) :=
      instL1T_lam (by otype) (by otype) param0CodeTy
    unfold lamE tagT at h4; orw_ [h4, ih1, ih2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2
    olift_c ih1
    ohave h5 : (instL1T (piE (.bvar 3) (.bvar 2)) param0Code =ₒ piE (instL1T (.bvar 3) param0Code) (instL1T (.bvar 2) param0Code)) :=
      instL1T_pi (by otype) (by otype) param0CodeTy
    unfold piE tagT at h5; orw_ [h5, ih1, ih2]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih
    ohave h6 : (instL1T (projE (.bvar 3) (.bvar 2) (.bvar 1)) param0Code =ₒ projE (.bvar 3) (.bvar 2) (instL1T (.bvar 1) param0Code)) :=
      instL1T_proj (by otype) (by otype) (by otype) param0CodeTy
    unfold projE tagT at h6; orw_ [h6, ih]

theorem instL1T_param0 {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (instL1T e param0Code =ₒ e) := by
  have s := Thm.allE (instL1T_param0_c (env := env)).weak0 he
  onorm_c at s; exact s

/-- `instT (liftT 1 e (S k)) (bvarE zero) k =ₒ e`. -/
theorem instT_liftT1_bvar0_c :
    Thm env [] (∀ₒ e, ∀ₒ k, instT (liftT (lit 1) e (S k)) (bvarE zero) k =ₒ e) := by
  refine expr_ind (Γ := []) (P := ∀ₒ k, instT (liftT (lit 1) (.bvar 1) (S k)) (bvarE zero) k =ₒ .bvar 1)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c
    refine Thm.disjEH (by otype) (by otype) (by otype)
      (lt_or_ge (by otype : Tm env _ (.bvar 1)) (by otype : Tm env _ (.bvar 0)))
      (fun hl => by
        onorm_c at hl ⊢
        ohave hlS : (.bvar 2 <ₒ S (.bvar 1)) :=
          lt_trans (by otype) (by otype) (STy (by otype)) hl (le_refl (STy (by otype)))
        orw_ [liftT_bvar_lt (litTy 1) (by otype) (STy (by otype)) hlS, instT_bvar_lt (by otype) (by otype) (by otype) hl])
      (fun hg => by
        onorm_c at hg ⊢
        refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (by otype) hg)
          (fun heq => by
            onorm_c at heq ⊢
            ohave hlS : (.bvar 3 <ₒ S (.bvar 2)) := by orw_ [heq]; exact le_refl (STy (by otype))
            orw_ [liftT_bvar_lt (litTy 1) (by otype) (STy (by otype)) hlS, ← heq, instT_bvar_eq,
              liftT_bvarE_ge (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero]
            unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero])
          (fun hgt => by
            onorm_c at hgt ⊢
            ohave hgeS : (S (.bvar 2) ≤ₒ .bvar 3) := hgt
            ohave hgt2 : (.bvar 2 <ₒ add (.bvar 3) (lit 1)) :=
              lt_of_lt_of_le (by otype) (by otype) (by otype) hgt (le_add_right (by otype) (litTy 1))
            orw_ [liftT_bvar_ge (litTy 1) (by otype) (STy (by otype)) hgeS, add_comm (litTy 1) (by otype),
              instT_bvar_gt (by otype) (by otype) (by otype) hgt2, add_lit_one, sub_one_succ]))
  · onorm_c; ointro_c; ointro_c; orw_ [liftT_sort, instT_sort]
  · onorm_c; ointro_c; ointro_c; orw_ [liftT_const, instT_const]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c
    olift_c ih1; olift_c ih2
    have h1 := Thm.allE ih1 (by otype : Tm env _ (.bvar 0)); onorm_c at h1
    have h2 := Thm.allE ih2 (by otype : Tm env _ (.bvar 0)); onorm_c at h2
    orw_ [liftT_app, instT_app, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c
    olift_c ih1; olift_c ih2
    have h1 := Thm.allE ih1 (by otype : Tm env _ (.bvar 0)); onorm_c at h1
    have h2 := Thm.allE ih2 (STy (by otype : Tm env _ (.bvar 0))); onorm_c at h2
    orw_ [liftT_lam, instT_lam, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c
    olift_c ih1; olift_c ih2
    have h1 := Thm.allE ih1 (by otype : Tm env _ (.bvar 0)); onorm_c at h1
    have h2 := Thm.allE ih2 (STy (by otype : Tm env _ (.bvar 0))); onorm_c at h2
    orw_ [liftT_forallE, instT_forallE, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih; ointro_c
    olift_c ih
    have h1 := Thm.allE ih (by otype : Tm env _ (.bvar 0)); onorm_c at h1
    orw_ [liftT_proj, instT_proj, h1]

theorem instT_liftT1_bvar0 {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (instT (liftT (lit 1) e (lit 1)) (bvarE zero) zero =ₒ e) := by
  have s := Thm.allE (Thm.allE (instT_liftT1_bvar0_c (env := env)).weak0 he) Obj.zeroTy
  onorm_c at s; exact s

theorem mod7_instL1T_c :
    Thm env [] (∀ₒ e, ∀ₒ v, mod 7 (instL1T e v) =ₒ mod 7 e) := by
  refine expr_ind (Γ := []) (P := ∀ₒ v, mod 7 (instL1T (.bvar 1) v) =ₒ mod 7 (.bvar 1))
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c
    have h0 := instL1T_bvar (env := env) (Γ := [nat, nat]) (by otype : Tm env _ (.bvar 1)) (by otype : Tm env _ (.bvar 0))
    unfold bvarE tagT at h0; rw [lit_zero] at h0; orw_ [add_zero] at h0; orw_ [h0]
  · onorm_c; ointro_c; ointro_c
    have h1 := instL1T_sort (env := env) (Γ := [nat, nat]) (by otype : Tm env _ (.bvar 1)) (by otype : Tm env _ (.bvar 0))
    unfold sortE tagT at h1
    have m1 := mod_tag (env := env) (Γ := [nat, nat]) (k := 7) (by decide) (by otype : Tm env _ (instL1LvlT (.bvar 1) (.bvar 0))) (litTy 1) (lit_lt (by decide : 1 < 7))
    have m2 := mod_tag (env := env) (Γ := [nat, nat]) (k := 7) (by decide) (by otype : Tm env _ (.bvar 1)) (litTy 1) (lit_lt (by decide : 1 < 7))
    orw_ [h1, m1, m2]
  · onorm_c; ointro_c; ointro_c
    have h2 := instL1T_const (env := env) (Γ := [nat, nat]) (by otype : Tm env _ (fst (.bvar 1))) (by otype : Tm env _ (snd (.bvar 1))) (by otype : Tm env _ (.bvar 0))
    unfold constE tagT at h2; orw_ [Obj.pair_fst_snd] at h2
    have m1 := mod_tag (env := env) (Γ := [nat, nat]) (k := 7) (by decide) (by otype : Tm env _ (pair (fst (.bvar 1)) (instL1LsT (snd (.bvar 1)) (.bvar 0)))) (litTy 2) (lit_lt (by decide : 2 < 7))
    have m2 := mod_tag (env := env) (Γ := [nat, nat]) (k := 7) (by decide) (by otype : Tm env _ (.bvar 1)) (litTy 2) (lit_lt (by decide : 2 < 7))
    orw_ [h2, m1, m2]
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c
    ohave h3 : (instL1T (appE (.bvar 4) (.bvar 3)) (.bvar 0) =ₒ appE (instL1T (.bvar 4) (.bvar 0)) (instL1T (.bvar 3) (.bvar 0))) :=
      instL1T_app (by otype) (by otype) (by otype)
    unfold appE tagT at h3
    ohave m1 : (mod 7 (tagT 7 3 (pair (instL1T (.bvar 4) (.bvar 0)) (instL1T (.bvar 3) (.bvar 0)))) =ₒ lit 3) :=
      mod_tag (k := 7) (by decide) (by otype) (litTy 3) (lit_lt (by decide : 3 < 7))
    ohave m2 : (mod 7 (tagT 7 3 (pair (.bvar 4) (.bvar 3))) =ₒ lit 3) :=
      mod_tag (k := 7) (by decide) (by otype) (litTy 3) (lit_lt (by decide : 3 < 7))
    unfold tagT at m1 m2; orw_ [h3, m1, m2]
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c
    ohave h4 : (instL1T (lamE (.bvar 4) (.bvar 3)) (.bvar 0) =ₒ lamE (instL1T (.bvar 4) (.bvar 0)) (instL1T (.bvar 3) (.bvar 0))) :=
      instL1T_lam (by otype) (by otype) (by otype)
    unfold lamE tagT at h4
    ohave m1 : (mod 7 (tagT 7 4 (pair (instL1T (.bvar 4) (.bvar 0)) (instL1T (.bvar 3) (.bvar 0)))) =ₒ lit 4) :=
      mod_tag (k := 7) (by decide) (by otype) (litTy 4) (lit_lt (by decide : 4 < 7))
    ohave m2 : (mod 7 (tagT 7 4 (pair (.bvar 4) (.bvar 3))) =ₒ lit 4) :=
      mod_tag (k := 7) (by decide) (by otype) (litTy 4) (lit_lt (by decide : 4 < 7))
    unfold tagT at m1 m2; orw_ [h4, m1, m2]
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c
    ohave h5 : (instL1T (piE (.bvar 4) (.bvar 3)) (.bvar 0) =ₒ piE (instL1T (.bvar 4) (.bvar 0)) (instL1T (.bvar 3) (.bvar 0))) :=
      instL1T_pi (by otype) (by otype) (by otype)
    unfold piE tagT at h5
    ohave m1 : (mod 7 (tagT 7 5 (pair (instL1T (.bvar 4) (.bvar 0)) (instL1T (.bvar 3) (.bvar 0)))) =ₒ lit 5) :=
      mod_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide : 5 < 7))
    ohave m2 : (mod 7 (tagT 7 5 (pair (.bvar 4) (.bvar 3))) =ₒ lit 5) :=
      mod_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide : 5 < 7))
    unfold tagT at m1 m2; orw_ [h5, m1, m2]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ih; ointro_c
    ohave h6 : (instL1T (projE (.bvar 4) (.bvar 3) (.bvar 2)) (.bvar 0) =ₒ projE (.bvar 4) (.bvar 3) (instL1T (.bvar 2) (.bvar 0))) :=
      instL1T_proj (by otype) (by otype) (by otype) (by otype)
    unfold projE tagT at h6
    ohave m1 : (mod 7 (tagT 7 6 (pair (.bvar 4) (pair (.bvar 3) (instL1T (.bvar 2) (.bvar 0))))) =ₒ lit 6) :=
      mod_tag (k := 7) (by decide) (by otype) (litTy 6) (lit_lt (by decide : 6 < 7))
    ohave m2 : (mod 7 (tagT 7 6 (pair (.bvar 4) (pair (.bvar 3) (.bvar 2)))) =ₒ lit 6) :=
      mod_tag (k := 7) (by decide) (by otype) (litTy 6) (lit_lt (by decide : 6 < 7))
    unfold tagT at m1 m2; orw_ [h6, m1, m2]

theorem mod7_instL1T {e v : VExpr} (he : Tm env Γ e) (hv : Tm env Γ v) :
    Thm env Γ (mod 7 (instL1T e v) =ₒ mod 7 e) := by
  have s := Thm.allE (Thm.allE (mod7_instL1T_c (env := env)).weak0 he) hv
  onorm_c at s; exact s

private theorem mod_tag_ne4 {k : Nat} (hk : k < 7) (hne : k ≠ 4) {x : VExpr} (hx : Tm env Γ x) :
    Thm env Γ (¬ₒ (mod 7 (tagT 7 k x) =ₒ lit 4)) := by
  ointro_c hc
  ohave hm : (mod 7 (tagT 7 k x.lift) =ₒ lit k) :=
    mod_tag (k := 7) (by decide) (by otype) (litTy k) (lit_lt hk)
  orw_ [hm] at hc
  exact (lit_ne hne).mp hc

private theorem mod_mul7_ne4 {x : VExpr} (hx : Tm env Γ x) :
    Thm env Γ (¬ₒ (mod 7 (mul (lit 7) x) =ₒ lit 4)) := by
  ointro_c hc
  ohave hm : (mod 7 (tagT 7 0 x.lift) =ₒ lit 0) :=
    mod_tag (k := 7) (by decide) (by otype) (litTy 0) (lit_lt (by decide : 0 < 7))
  unfold tagT at hm; rw [lit_zero] at hm; orw_ [add_zero] at hm
  orw_ [hm] at hc
  exact (lit_ne (i := 0) (j := 4) (by decide)).mp hc

theorem extSt_eta {D st : VExpr} (hD : Tm env Γ D) (hst : Tm env Γ st) :
    Thm env Γ (extSt D st =ₒ packSt (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))
      (S (pair (bvarE zero) (liftListT (lit 1) zero (stK st))))
      (S (pair truePredCode (liftListT (lit 1) zero (stR st))))
      (S (pair param0Code (stV st))) (S (stSh st))) := by
  unfold extSt; orefl

end Helpers

attribute [local irreducible] krT rzT krLevelT packSt stγ stK stR stV stSh

/-! ### Part 1: Source `liftT (lit 1) e j` invariance for `krRzT` -/

section SourceLift
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 2400000

private theorem lift1_src_bvar {i j k tk tr tv γ σk σr σv sh : VExpr}
    (hi : Tm env Γ i) (hj : Tm env Γ j) (hk : Tm env Γ k)
    (htk : Tm env Γ tk) (htr : Tm env Γ tr) (htv : Tm env Γ tv)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (hlek : Thm env Γ (j ≤ₒ lenListT σk)) (hler : Thm env Γ (j ≤ₒ lenListT σr)) (hlev : Thm env Γ (j ≤ₒ lenListT σv)) :
    Thm env Γ (krRzT (liftT (lit 1) (bvarE i) j)
      (packSt (insLvlT k j γ) (insExprT j tk σk) (insExprT j tr σr) (insExprT j tv σv) sh) =ₒ
      krRzT (bvarE i) (packSt γ σk σr σv sh)) := by
  refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge hi hj)
    (fun hilt => by
      olift_c hlek; olift_c hler; olift_c hlev; onorm_c at hilt ⊢
      ohave hlb : (liftT (lit 1) (bvarE i.lift) j.lift =ₒ bvarE i.lift) := by
        unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, liftT_bvar_lt (litTy 1) (by otype) (by otype) hilt]
      have hlv0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hilt nthLvlT_insLvlT_lt)
        (weakNat hj)) (weakNat hi)) (weakNat hk)) (weakNat hγ)
      onorm_c at hlv0; have hlv := hlv0.mp hilt
      have hbk0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hilt nthBvarT_lift_ins_c)
        (weakNat hj)) (weakNat hi)) (weakNat htk)) (weakNat hσk)) (weakNat hsh)
      onorm_c at hbk0; have hbk := (Thm.conjE1 (by otype) (by otype) (hbk0.mp hlek)).mp hilt
      have hbr0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hilt nthExprT_lift_ins_c)
        (weakNat hj)) (weakNat hi)) (weakNat htr)) (weakNat hσr)) truePredCodeTy
      onorm_c at hbr0; have hbr := (Thm.conjE1 (by otype) (by otype) (hbr0.mp hler)).mp hilt
      have hbv0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hilt nthExprT_lift_ins_c)
        (weakNat hj)) (weakNat hi)) (weakNat htv)) (weakNat hσv)) param0CodeTy
      onorm_c at hbv0; have hbv := (Thm.conjE1 (by otype) (by otype) (hbv0.mp hlev)).mp hilt
      orw_ [hlb, krRzT_bvar, krRzT_bvar, stγ_pack, stγ_pack, stK_pack, stK_pack, stR_pack, stR_pack,
        stV_pack, stV_pack, stSh_pack, stSh_pack, hlv, hbk, hbr, hbv])
    (fun hige => by
      olift_c hlek; olift_c hler; olift_c hlev; onorm_c at hige ⊢
      ohave hlb : (liftT (lit 1) (bvarE i.lift) j.lift =ₒ bvarE (S i.lift)) := by
        orw_ [liftT_bvarE_ge (litTy 1) (by otype) (by otype) hige, add_comm (litTy 1) (by otype), add_lit_one]
      have hlv0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hige nthLvlT_insLvlT_ge)
        (weakNat hj)) (weakNat hi)) (weakNat hk)) (weakNat hγ)
      onorm_c at hlv0; have hlv := hlv0.mp hige
      have hbk0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hige nthBvarT_lift_ins_c)
        (weakNat hj)) (weakNat hi)) (weakNat htk)) (weakNat hσk)) (weakNat hsh)
      onorm_c at hbk0; have hbk := (Thm.conjE2 (by otype) (by otype) (hbk0.mp hlek)).mp hige
      have hbr0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hige nthExprT_lift_ins_c)
        (weakNat hj)) (weakNat hi)) (weakNat htr)) (weakNat hσr)) truePredCodeTy
      onorm_c at hbr0; have hbr := (Thm.conjE2 (by otype) (by otype) (hbr0.mp hler)).mp hige
      have hbv0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hige nthExprT_lift_ins_c)
        (weakNat hj)) (weakNat hi)) (weakNat htv)) (weakNat hσv)) param0CodeTy
      onorm_c at hbv0; have hbv := (Thm.conjE2 (by otype) (by otype) (hbv0.mp hlev)).mp hige
      orw_ [hlb, krRzT_bvar, krRzT_bvar, stγ_pack, stγ_pack, stK_pack, stK_pack, stR_pack, stR_pack,
        stV_pack, stV_pack, stSh_pack, stSh_pack, hlv, hbk, hbr, hbv])

private theorem lift1_src_app_ne4 {f a j k tk tr tv γ σk σr σv sh : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hj : Tm env Γ j) (hk : Tm env Γ k)
    (htk : Tm env Γ tk) (htr : Tm env Γ tr) (htv : Tm env Γ tv)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (ef : Thm env Γ (krRzT (liftT (lit 1) f j) (packSt (insLvlT k j γ) (insExprT j tk σk) (insExprT j tr σr) (insExprT j tv σv) sh) =ₒ
      krRzT f (packSt γ σk σr σv sh)))
    (ea : Thm env Γ (krRzT (liftT (lit 1) a j) (packSt (insLvlT k j γ) (insExprT j tk σk) (insExprT j tr σr) (insExprT j tv σv) sh) =ₒ
      krRzT a (packSt γ σk σr σv sh)))
    (hne : Thm env Γ (¬ₒ (mod 7 f =ₒ lit 4))) :
    Thm env Γ (krRzT (appE (liftT (lit 1) f j) (liftT (lit 1) a j))
      (packSt (insLvlT k j γ) (insExprT j tk σk) (insExprT j tr σr) (insExprT j tv σv) sh) =ₒ
      krRzT (appE f a) (packSt γ σk σr σv sh)) := by
  have hneL : Thm env Γ (¬ₒ (mod 7 (liftT (lit 1) f j) =ₒ lit 4)) := by
    ointro_c hc; olift_c hne; orw_ [mod7_liftT (litTy 1) (weakNat hf) (weakNat hj)] at hc; exact hne.mp hc
  have hflf := flevelT_lift1_at hf hk hj hγ
  have hfla := flevelT_lift1_at ha hk hj hγ
  orw_ [krRzT_app_of_mod_ne4 (by otype) (by otype) (by otype) hneL,
    krRzT_app_of_mod_ne4 hf ha (by otype) hne, stγ_pack, stγ_pack, hflf, hfla]
  unfold krT rzT krLevelT
  orw_ [ef, ea]

private theorem isLargeBetaT_lift1_at {D a k j γ : VExpr}
    (hD : Tm env Γ D) (ha : Tm env Γ a) (hk : Tm env Γ k) (hj : Tm env Γ j) (hγ : Tm env Γ γ) :
    Thm env Γ (isLargeBetaT (liftT (lit 1) D j) (liftT (lit 1) a j) (insLvlT k j γ) =ₒ isLargeBetaT D a γ) := by
  have hisl := Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_lift1_c (env := env)).weak0 hD) hk) hj) hγ
  onorm_c at hisl
  have hflD := flevelT_lift1_at hD hk hj hγ
  have hfla := flevelT_lift1_at ha hk hj hγ
  unfold isLargeBetaT; orw_ [hisl, hflD, hfla]

private theorem lift1_src_app_lam_small {D b a j k tk tr tv γ σk σr σv sh : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a) (hj : Tm env Γ j) (hk : Tm env Γ k)
    (htk : Tm env Γ tk) (htr : Tm env Γ tr) (htv : Tm env Γ tv)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (hsm : Thm env Γ (isLargeBetaT D a γ =ₒ zero))
    (ef : Thm env Γ (krRzT (liftT (lit 1) (lamE D b) j) (packSt (insLvlT k j γ) (insExprT j tk σk) (insExprT j tr σr) (insExprT j tv σv) sh) =ₒ
      krRzT (lamE D b) (packSt γ σk σr σv sh)))
    (ea : Thm env Γ (krRzT (liftT (lit 1) a j) (packSt (insLvlT k j γ) (insExprT j tk σk) (insExprT j tr σr) (insExprT j tv σv) sh) =ₒ
      krRzT a (packSt γ σk σr σv sh))) :
    Thm env Γ (krRzT (appE (liftT (lit 1) (lamE D b) j) (liftT (lit 1) a j))
      (packSt (insLvlT k j γ) (insExprT j tk σk) (insExprT j tr σr) (insExprT j tv σv) sh) =ₒ
      krRzT (appE (lamE D b) a) (packSt γ σk σr σv sh)) := by
  have hfl_l : Thm env Γ (liftT (lit 1) (lamE D b) j =ₒ lamE (liftT (lit 1) D j) (liftT (lit 1) b (S j))) := by
    unfold lamE tagT; exact liftT_lam (litTy 1) hD hb hj
  have hisl := isLargeBetaT_lift1_at hD ha hk hj hγ
  orw_ [hfl_l] at ef; orw_ [hfl_l]
  have hsm1 : Thm env Γ (isLargeBetaT (liftT (lit 1) D j) (liftT (lit 1) a j) (stγ (packSt (insLvlT k j γ) (insExprT j tk σk) (insExprT j tr σr) (insExprT j tv σv) sh)) =ₒ zero) := by
    orw_ [stγ_pack, hisl, hsm]
  have hsm2 : Thm env Γ (isLargeBetaT D a (stγ (packSt γ σk σr σv sh)) =ₒ zero) := by
    orw_ [stγ_pack, hsm]
  have hflf := flevelT_lift1_at (lamETy hD hb) hk hj hγ
  orw_ [hfl_l] at hflf
  have hfla := flevelT_lift1_at ha hk hj hγ
  orw_ [krRzT_app_lam_normal (h0 := hsm1), krRzT_app_lam_normal (h0 := hsm2),
    stγ_pack, stγ_pack, hflf, hfla]
  unfold krT rzT krLevelT
  orw_ [ef, ea]

private theorem lift1_src_app_lam_large {D b a j k tk tr tv γ σk σr σv sh : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a) (hj : Tm env Γ j) (hk : Tm env Γ k)
    (htk : Tm env Γ tk) (htr : Tm env Γ tr) (htv : Tm env Γ tv)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (hlg : Thm env Γ (zero <ₒ isLargeBetaT D a γ))
    (ea : Thm env Γ (krRzT (liftT (lit 1) a j) (packSt (insLvlT k j γ) (insExprT j tk σk) (insExprT j tr σr) (insExprT j tv σv) sh) =ₒ
      krRzT a (packSt γ σk σr σv sh)))
    (eb : Thm env Γ (krRzT (liftT (lit 1) b (S j))
      (packSt (insLvlT k (S j) (S (pair (sub (flevelT D γ) (lit 1)) γ)))
        (insExprT (S j) tk (S (pair (krT a (packSt γ σk σr σv sh)) σk)))
        (insExprT (S j) tr (S (pair (rzT a (packSt γ σk σr σv sh)) σr)))
        (insExprT (S j) tv (S (pair (krLevelT a (packSt γ σk σr σv sh)) σv))) sh) =ₒ
      krRzT b (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (krT a (packSt γ σk σr σv sh)) σk))
        (S (pair (rzT a (packSt γ σk σr σv sh)) σr))
        (S (pair (krLevelT a (packSt γ σk σr σv sh)) σv)) sh))) :
    Thm env Γ (krRzT (appE (liftT (lit 1) (lamE D b) j) (liftT (lit 1) a j))
      (packSt (insLvlT k j γ) (insExprT j tk σk) (insExprT j tr σr) (insExprT j tv σv) sh) =ₒ
      krRzT (appE (lamE D b) a) (packSt γ σk σr σv sh)) := by
  have hfl_l : Thm env Γ (liftT (lit 1) (lamE D b) j =ₒ lamE (liftT (lit 1) D j) (liftT (lit 1) b (S j))) := by
    unfold lamE tagT; exact liftT_lam (litTy 1) hD hb hj
  have hisl := isLargeBetaT_lift1_at hD ha hk hj hγ
  have hlg1 : Thm env Γ (zero <ₒ isLargeBetaT (liftT (lit 1) D j) (liftT (lit 1) a j) (stγ (packSt (insLvlT k j γ) (insExprT j tk σk) (insExprT j tr σr) (insExprT j tv σv) sh))) := by
    orw_ [stγ_pack, hisl]; exact hlg
  have hlg2 : Thm env Γ (zero <ₒ isLargeBetaT D a (stγ (packSt γ σk σr σv sh))) := by
    orw_ [stγ_pack]; exact hlg
  have hflD := flevelT_lift1_at hD hk hj hγ
  orw_ [insLvlT_succ_cons, insExprT_succ_cons, insExprT_succ_cons, insExprT_succ_cons] at eb
  orw_ [hfl_l, krRzT_app_largeBeta (hlg := hlg1), krRzT_app_largeBeta (hlg := hlg2),
    stγ_pack, stγ_pack, stK_pack, stK_pack, stR_pack, stR_pack, stV_pack, stV_pack, stSh_pack, stSh_pack, hflD]
  unfold krT rzT krLevelT at eb ⊢
  orw_ [ea]
  exact eb

private theorem lift1_src_lam {D b j k tk tr tv γ σk σr σv sh : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (hj : Tm env Γ j) (hk : Tm env Γ k)
    (htk : Tm env Γ tk) (htr : Tm env Γ tr) (htv : Tm env Γ tv)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (eD : Thm env Γ (krRzT (liftT (lit 1) D j) (packSt (insLvlT k j γ) (insExprT j tk σk) (insExprT j tr σr) (insExprT j tv σv) sh) =ₒ
      krRzT D (packSt γ σk σr σv sh)))
    (eb : Thm env Γ (krRzT (liftT (lit 1) b (S j))
      (packSt (insLvlT k (S j) (S (pair (sub (flevelT D γ) (lit 1)) γ)))
        (insExprT (S j) (liftT (lit 1) tk zero) (S (pair (bvarE zero) (liftListT (lit 1) zero σk))))
        (insExprT (S j) (liftT (lit 1) tr zero) (S (pair truePredCode (liftListT (lit 1) zero σr))))
        (insExprT (S j) tv (S (pair param0Code σv))) (S sh)) =ₒ
      krRzT b (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
        (S (pair truePredCode (liftListT (lit 1) zero σr)))
        (S (pair param0Code σv)) (S sh)))) :
    Thm env Γ (krRzT (liftT (lit 1) (lamE D b) j)
      (packSt (insLvlT k j γ) (insExprT j tk σk) (insExprT j tr σr) (insExprT j tv σv) sh) =ₒ
      krRzT (lamE D b) (packSt γ σk σr σv sh)) := by
  have hll : Thm env Γ (liftT (lit 1) (lamE D b) j =ₒ lamE (liftT (lit 1) D j) (liftT (lit 1) b (S j))) := by
    unfold lamE tagT; exact liftT_lam (litTy 1) hD hb hj
  orw_ [insLvlT_succ_cons, insExprT_succ_cons, insExprT_succ_cons, insExprT_succ_cons,
    ← liftListT_insExprT, ← liftListT_insExprT] at eb
  have hflD := flevelT_lift1_at hD hk hj hγ
  have hflb := flevelT_lift1_at hb hk (STy hj) (by otype : Tm env Γ (S (pair (sub (flevelT D γ) (lit 1)) γ)))
  orw_ [insLvlT_succ_cons] at hflb
  orw_ [hll, krRzT_lam, krRzT_lam, stγ_pack, stγ_pack, extSt_pack, extSt_pack, hflD, hflb]
  unfold krT rzT krLevelT
  orw_ [eD, eb]

private theorem lift1_src_pi {D B j k tk tr tv γ σk σr σv sh : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hj : Tm env Γ j) (hk : Tm env Γ k)
    (htk : Tm env Γ tk) (htr : Tm env Γ tr) (htv : Tm env Γ tv)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (eD : Thm env Γ (krRzT (liftT (lit 1) D j) (packSt (insLvlT k j γ) (insExprT j tk σk) (insExprT j tr σr) (insExprT j tv σv) sh) =ₒ
      krRzT D (packSt γ σk σr σv sh)))
    (eB : Thm env Γ (krRzT (liftT (lit 1) B (S j))
      (packSt (insLvlT k (S j) (S (pair (sub (flevelT D γ) (lit 1)) γ)))
        (insExprT (S j) (liftT (lit 1) tk zero) (S (pair (bvarE zero) (liftListT (lit 1) zero σk))))
        (insExprT (S j) (liftT (lit 1) tr zero) (S (pair truePredCode (liftListT (lit 1) zero σr))))
        (insExprT (S j) tv (S (pair param0Code σv))) (S sh)) =ₒ
      krRzT B (packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
        (S (pair truePredCode (liftListT (lit 1) zero σr)))
        (S (pair param0Code σv)) (S sh)))) :
    Thm env Γ (krRzT (liftT (lit 1) (piE D B) j)
      (packSt (insLvlT k j γ) (insExprT j tk σk) (insExprT j tr σr) (insExprT j tv σv) sh) =ₒ
      krRzT (piE D B) (packSt γ σk σr σv sh)) := by
  have hlp : Thm env Γ (liftT (lit 1) (piE D B) j =ₒ piE (liftT (lit 1) D j) (liftT (lit 1) B (S j))) := by
    unfold piE tagT; exact liftT_forallE (litTy 1) hD hB hj
  orw_ [insLvlT_succ_cons, insExprT_succ_cons, insExprT_succ_cons, insExprT_succ_cons,
    ← liftListT_insExprT, ← liftListT_insExprT] at eB
  have hflD := flevelT_lift1_at hD hk hj hγ
  have hflB := flevelT_lift1_at hB hk (STy hj) (by otype : Tm env Γ (S (pair (sub (flevelT D γ) (lit 1)) γ)))
  orw_ [insLvlT_succ_cons] at hflB
  orw_ [hlp, krRzT_pi, krRzT_pi, stγ_pack, stγ_pack, extSt_pack, extSt_pack, hflD, hflB]
  unfold krT rzT krLevelT
  orw_ [eD, eB]

theorem krRzT_lift1_c :
    Thm env [] (∀ₒ e, ∀ₒ j, ∀ₒ k, ∀ₒ tk, ∀ₒ tr, ∀ₒ tv, ∀ₒ γ, ∀ₒ σk, ∀ₒ σr, ∀ₒ σv, ∀ₒ sh,
      j ≤ₒ lenListT σk →ₒ j ≤ₒ lenListT σr →ₒ j ≤ₒ lenListT σv →ₒ
      krRzT (liftT (lit 1) e j)
        (packSt (insLvlT k j γ) (insExprT j tk σk) (insExprT j tr σr) (insExprT j tv σv) sh) =ₒ
      krRzT e (packSt γ σk σr σv sh)) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c
  ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
  ointro_c hlek; ointro_c hler; ointro_c hlev
  -- ctx: 0:hlev, 1:hler, 2:hlek, 3:sh, 4:σv, 5:σr, 6:σk, 7:γ, 8:tv, 9:tr, 10:tk, 11:k, 12:j, 13:ih, 14:e
  have hspec := div_mod_spec7 hlev (by otype : Tm env _ (.bvar 14))
  have hdiv := Thm.conjE1 (by otype) (by otype) hspec
  have hlt := Thm.conjE2 (by otype) (by otype) hspec
  refine cases_lt7_h (by otype) hlt (by otype)
    (fun h0 => by
      olift_c hdiv; olift_c hlek; olift_c hler; olift_c hlev; onorm_c at h0 ⊢
      ohave heq : (.bvar 15 =ₒ bvarE (div 7 (.bvar 15))) := by
        unfold bvarE tagT; rw [lit_zero]; orw_ [h0, add_zero] at hdiv; orw_ [add_zero]; exact hdiv
      orw_ [heq]
      refine lift1_src_bvar ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hlek hler hlev <;> otype)
    (fun h1 => by
      olift_c hdiv; onorm_c at h1 ⊢
      ohave heq : (.bvar 15 =ₒ sortE (div 7 (.bvar 15))) := by
        unfold sortE tagT; orw_ [h1] at hdiv; exact hdiv
      ohave hls : (liftT (lit 1) (sortE (div 7 (.bvar 15))) (.bvar 13) =ₒ sortE (div 7 (.bvar 15))) := by
        unfold sortE tagT; exact liftT_sort (litTy 1) (by otype) (by otype)
      orw_ [heq, hls, krRzT_sort, krRzT_sort])
    (fun h2 => by
      olift_c hdiv; onorm_c at h2 ⊢
      ohave heq : (.bvar 15 =ₒ constE (fst (div 7 (.bvar 15))) (snd (div 7 (.bvar 15)))) := by
        unfold constE tagT; orw_ [h2, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 15)))] at hdiv; exact hdiv
      ohave hlc : (liftT (lit 1) (constE (fst (div 7 (.bvar 15))) (snd (div 7 (.bvar 15)))) (.bvar 13) =ₒ
          constE (fst (div 7 (.bvar 15))) (snd (div 7 (.bvar 15)))) := by
        unfold constE tagT; exact liftT_const (litTy 1) (by otype) (by otype)
      ohave hfl : (flevelT (liftT (lit 1) (constE (fst (div 7 (.bvar 15))) (snd (div 7 (.bvar 15)))) (.bvar 13))
          (insLvlT (.bvar 12) (.bvar 13) (.bvar 8)) =ₒ
          flevelT (constE (fst (div 7 (.bvar 15))) (snd (div 7 (.bvar 15)))) (.bvar 8)) :=
        flevelT_lift1_at (by otype) (by otype) (by otype) (by otype)
      orw_ [hlc] at hfl
      orw_ [heq, hlc, krRzT_const, krRzT_const, stγ_pack, stγ_pack, hfl])
    (fun h3 => by
      olift_c hdiv; olift_c hlek; olift_c hler; olift_c hlev; olift_c ih; onorm_c at h3 ⊢
      ohave heq : (.bvar 15 =ₒ appE (fst (div 7 (.bvar 15))) (snd (div 7 (.bvar 15)))) := by
        unfold appE tagT; orw_ [h3, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 15)))] at hdiv; exact hdiv
      ohave hla : (liftT (lit 1) (appE (fst (div 7 (.bvar 15))) (snd (div 7 (.bvar 15)))) (.bvar 13) =ₒ
          appE (liftT (lit 1) (fst (div 7 (.bvar 15))) (.bvar 13)) (liftT (lit 1) (snd (div 7 (.bvar 15))) (.bvar 13))) := by
        unfold appE tagT; exact liftT_app (litTy 1) (by otype) (by otype) (by otype)
      orw_ [heq, hla]
      have hdiv3 := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 15)) h3
      have hlt_f := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv3
      have hlt_a := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv3
      have ihf0 := Thm.allE ih (by otype : Tm env _ (fst (div 7 (.bvar 15)))); onorm_c at ihf0
      have ihf1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihf0.mp hlt_f)
        (by otype : Tm env _ (.bvar 13))) (by otype : Tm env _ (.bvar 12))) (by otype : Tm env _ (.bvar 11)))
        (by otype : Tm env _ (.bvar 10))) (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8)))
        (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))
      onorm_c at ihf1; have ihf := ((ihf1.mp hlek).mp hler).mp hlev
      have iha0 := Thm.allE ih (by otype : Tm env _ (snd (div 7 (.bvar 15)))); onorm_c at iha0
      have iha1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (iha0.mp hlt_a)
        (by otype : Tm env _ (.bvar 13))) (by otype : Tm env _ (.bvar 12))) (by otype : Tm env _ (.bvar 11)))
        (by otype : Tm env _ (.bvar 10))) (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8)))
        (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))
      onorm_c at iha1; have iha := ((iha1.mp hlek).mp hler).mp hlev
      have hspecf := div_mod_spec7 h3 (by otype : Tm env _ (fst (div 7 (.bvar 15))))
      have hdivf := Thm.conjE1 (by otype) (by otype) hspecf
      have hltf := Thm.conjE2 (by otype) (by otype) hspecf
      refine cases_lt7_h (by otype) hltf (by otype)
        (fun c0 => by olift_c ihf; olift_c iha; onorm_c at c0 ⊢; refine lift1_src_app_ne4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ihf iha (by ointro_c hc; olift_c c0; orw_ [c0] at hc; exact (lit_ne (i := 0) (j := 4) (by decide)).mp hc) <;> otype)
        (fun c1 => by olift_c ihf; olift_c iha; onorm_c at c1 ⊢; refine lift1_src_app_ne4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ihf iha (by ointro_c hc; olift_c c1; orw_ [c1] at hc; exact (lit_ne (by decide)).mp hc) <;> otype)
        (fun c2 => by olift_c ihf; olift_c iha; onorm_c at c2 ⊢; refine lift1_src_app_ne4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ihf iha (by ointro_c hc; olift_c c2; orw_ [c2] at hc; exact (lit_ne (by decide)).mp hc) <;> otype)
        (fun c3 => by olift_c ihf; olift_c iha; onorm_c at c3 ⊢; refine lift1_src_app_ne4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ihf iha (by ointro_c hc; olift_c c3; orw_ [c3] at hc; exact (lit_ne (by decide)).mp hc) <;> otype)
        (fun c4 => by
          olift_c hdivf; olift_c hlek; olift_c hler; olift_c hlev; olift_c ihf; olift_c iha; olift_c ih; olift_c hlt_f; onorm_c at c4 ⊢
          ohave hfeq : (fst (div 7 (.bvar 16)) =ₒ lamE (fst (div 7 (fst (div 7 (.bvar 16))))) (snd (div 7 (fst (div 7 (.bvar 16)))))) := by
            unfold lamE tagT; orw_ [c4, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (fst (div 7 (.bvar 16)))))] at hdivf; exact hdivf
          orw_ [hfeq] at ihf; orw_ [hfeq]
          refine cases_zero_succ (by otype : Tm env _ (isLargeBetaT (fst (div 7 (fst (div 7 (.bvar 16))))) (snd (div 7 (.bvar 16))) (.bvar 9))) (by otype) ?_ ?_
          · ointro_c hsm; olift_c ihf; olift_c iha
            refine lift1_src_app_lam_small ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hsm ihf iha <;> otype
          · ointro_c; ointro_c hlgS; olift_c iha; olift_c ih; olift_c hlt_f; olift_c hlek; olift_c hler; olift_c hlev; olift_c c4
            ohave hlg : (zero <ₒ isLargeBetaT (fst (div 7 (fst (div 7 (.bvar 18))))) (snd (div 7 (.bvar 18))) (.bvar 11)) := by
              orw_ [hlgS]; exact zero_lt_succ (by otype)
            have hlt_bf := lt_trans (by otype) (by otype) (by otype)
              (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (tag7_sub_lt (by decide) (by decide) (by otype) c4)) hlt_f
            have ihb0 := Thm.allE ih (by otype : Tm env _ (snd (div 7 (fst (div 7 (.bvar 18)))))); onorm_c at ihb0
            have ihb1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihb0.mp hlt_bf)
              (STy (by otype : Tm env _ (.bvar 16)))) (by otype : Tm env _ (.bvar 15))) (by otype : Tm env _ (.bvar 14)))
              (by otype : Tm env _ (.bvar 13))) (by otype : Tm env _ (.bvar 12)))
              (by otype : Tm env _ (S (pair (sub (flevelT (fst (div 7 (fst (div 7 (.bvar 18))))) (.bvar 11)) (lit 1)) (.bvar 11)))))
              (by otype : Tm env _ (S (pair (krT (snd (div 7 (.bvar 18))) (packSt (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8) (.bvar 7))) (.bvar 10)))))
              (by otype : Tm env _ (S (pair (rzT (snd (div 7 (.bvar 18))) (packSt (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8) (.bvar 7))) (.bvar 9)))))
              (by otype : Tm env _ (S (pair (krLevelT (snd (div 7 (.bvar 18))) (packSt (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8) (.bvar 7))) (.bvar 8)))))
              (by otype : Tm env _ (.bvar 7))
            onorm_c at ihb1
            ohave hlek' : (S (.bvar 16) ≤ₒ lenListT (S (pair (krT (snd (div 7 (.bvar 18))) (packSt (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8) (.bvar 7))) (.bvar 10)))) := by
              orw_ [lenListT_cons]; exact succ_le_succ (by otype) (by otype) hlek
            ohave hler' : (S (.bvar 16) ≤ₒ lenListT (S (pair (rzT (snd (div 7 (.bvar 18))) (packSt (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8) (.bvar 7))) (.bvar 9)))) := by
              orw_ [lenListT_cons]; exact succ_le_succ (by otype) (by otype) hler
            ohave hlev' : (S (.bvar 16) ≤ₒ lenListT (S (pair (krLevelT (snd (div 7 (.bvar 18))) (packSt (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8) (.bvar 7))) (.bvar 8)))) := by
              orw_ [lenListT_cons]; exact succ_le_succ (by otype) (by otype) hlev
            refine lift1_src_app_lam_large ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hlg iha (((ihb1.mp hlek').mp hler').mp hlev') <;> otype)
        (fun c5 => by olift_c ihf; olift_c iha; onorm_c at c5 ⊢; refine lift1_src_app_ne4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ihf iha (by ointro_c hc; olift_c c5; orw_ [c5] at hc; exact (lit_ne (by decide)).mp hc) <;> otype)
        (fun c6 => by olift_c ihf; olift_c iha; onorm_c at c6 ⊢; refine lift1_src_app_ne4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ihf iha (by ointro_c hc; olift_c c6; orw_ [c6] at hc; exact (lit_ne (by decide)).mp hc) <;> otype))
    (fun h4 => by
      olift_c hdiv; olift_c hlek; olift_c hler; olift_c hlev; olift_c ih; onorm_c at h4 ⊢
      ohave heq : (.bvar 15 =ₒ lamE (fst (div 7 (.bvar 15))) (snd (div 7 (.bvar 15)))) := by
        unfold lamE tagT; orw_ [h4, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 15)))] at hdiv; exact hdiv
      orw_ [heq]
      have hdiv4 := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 15)) h4
      have hlt_D := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv4
      have hlt_b := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv4
      have ihD0 := Thm.allE ih (by otype : Tm env _ (fst (div 7 (.bvar 15)))); onorm_c at ihD0
      have ihD1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihD0.mp hlt_D)
        (by otype : Tm env _ (.bvar 13))) (by otype : Tm env _ (.bvar 12))) (by otype : Tm env _ (.bvar 11)))
        (by otype : Tm env _ (.bvar 10))) (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8)))
        (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))
      onorm_c at ihD1; have ihD := ((ihD1.mp hlek).mp hler).mp hlev
      have ihb0 := Thm.allE ih (by otype : Tm env _ (snd (div 7 (.bvar 15)))); onorm_c at ihb0
      have ihb1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihb0.mp hlt_b)
        (STy (by otype : Tm env _ (.bvar 13)))) (by otype : Tm env _ (.bvar 12))) (by otype : Tm env _ (liftT (lit 1) (.bvar 11) zero)))
        (by otype : Tm env _ (liftT (lit 1) (.bvar 10) zero))) (by otype : Tm env _ (.bvar 9)))
        (by otype : Tm env _ (S (pair (sub (flevelT (fst (div 7 (.bvar 15))) (.bvar 8)) (lit 1)) (.bvar 8)))))
        (by otype : Tm env _ (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 7))))))
        (by otype : Tm env _ (S (pair truePredCode (liftListT (lit 1) zero (.bvar 6))))))
        (by otype : Tm env _ (S (pair param0Code (.bvar 5))))) (STy (by otype : Tm env _ (.bvar 4)))
      onorm_c at ihb1
      ohave hlek' : (S (.bvar 13) ≤ₒ lenListT (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 7))))) := by
        orw_ [lenListT_cons, lenListT_liftListT]; exact succ_le_succ (by otype) (by otype) hlek
      ohave hler' : (S (.bvar 13) ≤ₒ lenListT (S (pair truePredCode (liftListT (lit 1) zero (.bvar 6))))) := by
        orw_ [lenListT_cons, lenListT_liftListT]; exact succ_le_succ (by otype) (by otype) hler
      ohave hlev' : (S (.bvar 13) ≤ₒ lenListT (S (pair param0Code (.bvar 5)))) := by
        orw_ [lenListT_cons]; exact succ_le_succ (by otype) (by otype) hlev
      refine lift1_src_lam ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ihD (((ihb1.mp hlek').mp hler').mp hlev') <;> otype)
    (fun h5 => by
      olift_c hdiv; olift_c hlek; olift_c hler; olift_c hlev; olift_c ih; onorm_c at h5 ⊢
      ohave heq : (.bvar 15 =ₒ piE (fst (div 7 (.bvar 15))) (snd (div 7 (.bvar 15)))) := by
        unfold piE tagT; orw_ [h5, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 15)))] at hdiv; exact hdiv
      orw_ [heq]
      have hdiv5 := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 15)) h5
      have hlt_D := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv5
      have hlt_B := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv5
      have ihD0 := Thm.allE ih (by otype : Tm env _ (fst (div 7 (.bvar 15)))); onorm_c at ihD0
      have ihD1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihD0.mp hlt_D)
        (by otype : Tm env _ (.bvar 13))) (by otype : Tm env _ (.bvar 12))) (by otype : Tm env _ (.bvar 11)))
        (by otype : Tm env _ (.bvar 10))) (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8)))
        (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))
      onorm_c at ihD1; have ihD := ((ihD1.mp hlek).mp hler).mp hlev
      have ihB0 := Thm.allE ih (by otype : Tm env _ (snd (div 7 (.bvar 15)))); onorm_c at ihB0
      have ihB1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihB0.mp hlt_B)
        (STy (by otype : Tm env _ (.bvar 13)))) (by otype : Tm env _ (.bvar 12))) (by otype : Tm env _ (liftT (lit 1) (.bvar 11) zero)))
        (by otype : Tm env _ (liftT (lit 1) (.bvar 10) zero))) (by otype : Tm env _ (.bvar 9)))
        (by otype : Tm env _ (S (pair (sub (flevelT (fst (div 7 (.bvar 15))) (.bvar 8)) (lit 1)) (.bvar 8)))))
        (by otype : Tm env _ (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 7))))))
        (by otype : Tm env _ (S (pair truePredCode (liftListT (lit 1) zero (.bvar 6))))))
        (by otype : Tm env _ (S (pair param0Code (.bvar 5))))) (STy (by otype : Tm env _ (.bvar 4)))
      onorm_c at ihB1
      ohave hlek' : (S (.bvar 13) ≤ₒ lenListT (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 7))))) := by
        orw_ [lenListT_cons, lenListT_liftListT]; exact succ_le_succ (by otype) (by otype) hlek
      ohave hler' : (S (.bvar 13) ≤ₒ lenListT (S (pair truePredCode (liftListT (lit 1) zero (.bvar 6))))) := by
        orw_ [lenListT_cons, lenListT_liftListT]; exact succ_le_succ (by otype) (by otype) hler
      ohave hlev' : (S (.bvar 13) ≤ₒ lenListT (S (pair param0Code (.bvar 5)))) := by
        orw_ [lenListT_cons]; exact succ_le_succ (by otype) (by otype) hlev
      refine lift1_src_pi ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ihD (((ihB1.mp hlek').mp hler').mp hlev') <;> otype)
    (fun h6 => by
      olift_c hdiv; olift_c hlek; olift_c hler; olift_c hlev; olift_c ih; onorm_c at h6 ⊢
      ohave heq : (.bvar 15 =ₒ projE (fst (div 7 (.bvar 15))) (fst (snd (div 7 (.bvar 15)))) (snd (snd (div 7 (.bvar 15))))) := by
        unfold projE tagT
        orw_ [h6, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 15))),
          ← Obj.pair_fst_snd (by otype : Tm env _ (snd (div 7 (.bvar 15))))] at hdiv; exact hdiv
      ohave hlp : (liftT (lit 1) (projE (fst (div 7 (.bvar 15))) (fst (snd (div 7 (.bvar 15)))) (snd (snd (div 7 (.bvar 15))))) (.bvar 13) =ₒ
          projE (fst (div 7 (.bvar 15))) (fst (snd (div 7 (.bvar 15)))) (liftT (lit 1) (snd (snd (div 7 (.bvar 15)))) (.bvar 13))) := by
        unfold projE tagT; exact liftT_proj (litTy 1) (by otype) (by otype) (by otype) (by otype)
      orw_ [heq, hlp]
      have hlt_e := lt_of_le_of_lt (by otype) (by otype) (by otype : Tm env _ (.bvar 15))
        (le_trans (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (Obj.snd_le (by otype)))
        (tag7_sub_lt (by decide) (by decide) (by otype) h6)
      have ihe0 := Thm.allE ih (by otype : Tm env _ (snd (snd (div 7 (.bvar 15))))); onorm_c at ihe0
      have ihe1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihe0.mp hlt_e)
        (by otype : Tm env _ (.bvar 13))) (by otype : Tm env _ (.bvar 12))) (by otype : Tm env _ (.bvar 11)))
        (by otype : Tm env _ (.bvar 10))) (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8)))
        (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))) (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))
      onorm_c at ihe1; have ihe := ((ihe1.mp hlek).mp hler).mp hlev
      ohave hfle : (flevelT (liftT (lit 1) (snd (snd (div 7 (.bvar 15)))) (.bvar 13))
          (insLvlT (.bvar 12) (.bvar 13) (.bvar 8)) =ₒ
          flevelT (snd (snd (div 7 (.bvar 15)))) (.bvar 8)) :=
        flevelT_lift1_at (by otype) (by otype) (by otype) (by otype)
      orw_ [krRzT_proj, krRzT_proj, stγ_pack, stγ_pack, hfle]
      have ihev := krLevelT_congr_krRzT (by otype) (by otype) (by otype) (by otype) ihe
      orw_ [ihev])

theorem krRzT_lift1_zero {e k tk tr tv γ σk σr σv sh : VExpr}
    (he : Tm env Γ e) (hk : Tm env Γ k) (htk : Tm env Γ tk) (htr : Tm env Γ tr) (htv : Tm env Γ tv)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) :
    Thm env Γ (krRzT (liftT (lit 1) e zero) (packSt (S (pair k γ)) (S (pair tk σk)) (S (pair tr σr)) (S (pair tv σv)) sh) =ₒ
      krRzT e (packSt γ σk σr σv sh)) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
    (krRzT_lift1_c (env := env)).weak0 he) Obj.zeroTy) hk) htk) htr) htv) hγ) hσk) hσr) hσv) hsh
  onorm_c at s
  have hres := ((s.mp (zero_le (by otype))).mp (zero_le (by otype))).mp (zero_le (by otype))
  orw_ [insLvlT_zero hk hγ, insExprT_zero htk hσk, insExprT_zero htr hσr, insExprT_zero htv hσv] at hres
  exact hres

theorem krT_lift1_ext {e D st : VExpr} (he : Tm env Γ e) (hD : Tm env Γ D) (hst : Tm env Γ st) :
    Thm env Γ (krT (liftT (lit 1) e zero) (extSt D st) =ₒ liftT (lit 1) (krT e st) zero) := by
  have hst_eq := packSt_eta hst
  have hl1 := liftT1_krT he (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (stK st))
    (by otype : Tm env Γ (stR st)) (by otype : Tm env Γ (stV st)) (by otype : Tm env Γ (stSh st))
  have hkz := krRzT_lift1_zero he (by otype : Tm env Γ (sub (flevelT D (stγ st)) (lit 1)))
    (by otype : Tm env Γ (bvarE zero)) truePredCodeTy param0CodeTy
    (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (liftListT (lit 1) zero (stK st)))
    (by otype : Tm env Γ (liftListT (lit 1) zero (stR st))) (by otype : Tm env Γ (stV st)) (STy (by otype : Tm env Γ (stSh st)))
  have h1 : Thm env Γ (krT (liftT (lit 1) e zero) (extSt D st) =ₒ
      krT e (packSt (stγ st) (liftListT (lit 1) zero (stK st)) (liftListT (lit 1) zero (stR st)) (stV st) (S (stSh st)))) := by
    orw_ [extSt_eta hD hst]; unfold krT; orw_ [hkz]
  orw_ [h1, ← hl1, ← hst_eq]

theorem rzT_lift1_ext {e D st : VExpr} (he : Tm env Γ e) (hD : Tm env Γ D) (hst : Tm env Γ st) :
    Thm env Γ (rzT (liftT (lit 1) e zero) (extSt D st) =ₒ liftT (lit 1) (rzT e st) zero) := by
  have hst_eq := packSt_eta hst
  have hl1 := liftT1_rzT he (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (stK st))
    (by otype : Tm env Γ (stR st)) (by otype : Tm env Γ (stV st)) (by otype : Tm env Γ (stSh st))
  have hkz := krRzT_lift1_zero he (by otype : Tm env Γ (sub (flevelT D (stγ st)) (lit 1)))
    (by otype : Tm env Γ (bvarE zero)) truePredCodeTy param0CodeTy
    (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (liftListT (lit 1) zero (stK st)))
    (by otype : Tm env Γ (liftListT (lit 1) zero (stR st))) (by otype : Tm env Γ (stV st)) (STy (by otype : Tm env Γ (stSh st)))
  have h1 : Thm env Γ (rzT (liftT (lit 1) e zero) (extSt D st) =ₒ
      rzT e (packSt (stγ st) (liftListT (lit 1) zero (stK st)) (liftListT (lit 1) zero (stR st)) (stV st) (S (stSh st)))) := by
    orw_ [extSt_eta hD hst]; unfold rzT; orw_ [hkz]
  orw_ [h1, ← hl1, ← hst_eq]

theorem krLevelT_lift1_ext {e D st : VExpr} (he : Tm env Γ e) (hD : Tm env Γ D) (hst : Tm env Γ st) :
    Thm env Γ (krLevelT (liftT (lit 1) e zero) (extSt D st) =ₒ krLevelT e st) := by
  have hst_eq := packSt_eta hst
  have hl1 := liftT1_krLevelT he (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (stK st))
    (by otype : Tm env Γ (stR st)) (by otype : Tm env Γ (stV st)) (by otype : Tm env Γ (stSh st))
  have hkz := krRzT_lift1_zero he (by otype : Tm env Γ (sub (flevelT D (stγ st)) (lit 1)))
    (by otype : Tm env Γ (bvarE zero)) truePredCodeTy param0CodeTy
    (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (liftListT (lit 1) zero (stK st)))
    (by otype : Tm env Γ (liftListT (lit 1) zero (stR st))) (by otype : Tm env Γ (stV st)) (STy (by otype : Tm env Γ (stSh st)))
  have h1 : Thm env Γ (krLevelT (liftT (lit 1) e zero) (extSt D st) =ₒ
      krLevelT e (packSt (stγ st) (liftListT (lit 1) zero (stK st)) (liftListT (lit 1) zero (stR st)) (stV st) (S (stSh st)))) := by
    orw_ [extSt_eta hD hst]; unfold krLevelT; orw_ [hkz]
  orw_ [h1, hl1, ← hst_eq]

end SourceLift

/-! ### Part 2: `AppCompat`, `AppCompatAll`, and source `instT` commutation -/

/-- `a` behaves like `normalApp` when applied to any `x` in state `st`. -/
noncomputable def AppCompat (a st : VExpr) : VExpr :=
  ∀ₒ x, krRzT (appE a.lift x) st.lift =ₒ
    ifzT (flevelT a.lift (stγ st.lift))
      (pair (pair trueIT truePredCode) param0Code)
      (pair (pair (ifzT (sub (lit 2) (flevelT x (stγ st.lift)))
                      (applyLargeT (krT a.lift st.lift) (krLevelT x st.lift) (krT x st.lift))
                      (appE (krT a.lift st.lift) (krT x st.lift)))
                  (ifzT (sub (flevelT a.lift (stγ st.lift)) (lit 1)) truePredCode
                    (appE (rzT a.lift st.lift) (krT x st.lift))))
            (ifzT (sub (flevelT a.lift (stγ st.lift)) (lit 1)) param0Code (krLevelT a.lift st.lift)))

/-- Every 0-anchored lift `liftT m a zero` satisfies `AppCompat` in every state `st`. -/
noncomputable def AppCompatAll (a : VExpr) : VExpr :=
  ∀ₒ m, ∀ₒ st, AppCompat (liftT m a.lift.lift zero) st

section AppCompatSimpTy
variable {n k : Nat} {a st x : VExpr}

@[obj_simp] theorem AppCompat_liftN : (AppCompat a st).liftN n k = AppCompat (a.liftN n k) (st.liftN n k) := by
  simp only [AppCompat, all_liftN_nr, EqN_liftN, krRzT_liftN, appE_liftN, stγ_liftN, krT_liftN,
    rzT_liftN, krLevelT_liftN, flevelT_liftN, ifzT_liftN, sub_liftN, lit_liftN, applyLargeT_liftN,
    pair_liftN_nr, trueIT_liftN, truePredCode_liftN, param0Code_liftN,
    VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem AppCompat_inst : (AppCompat a st).inst x k = AppCompat (a.inst x k) (st.inst x k) := by
  simp only [AppCompat, all_inst_nr, EqN_inst, krRzT_inst, appE_inst, stγ_inst, krT_inst,
    rzT_inst, krLevelT_inst, flevelT_inst, ifzT_inst, sub_inst, lit_inst, applyLargeT_inst,
    pair_inst_nr, trueIT_inst, truePredCode_inst, param0Code_inst,
    VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem AppCompatAll_liftN : (AppCompatAll a).liftN n k = AppCompatAll (a.liftN n k) := by
  simp only [AppCompatAll, all_liftN_nr, AppCompat_liftN, liftT_liftN, zero_liftN, VExpr_lift_nr,
    liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ, show 1 < k + 1 + 1 by omega, ite_true]

@[obj_simp] theorem AppCompatAll_inst : (AppCompatAll a).inst x k = AppCompatAll (a.inst x k) := by
  simp only [AppCompatAll, all_inst_nr, AppCompat_inst, liftT_inst, zero_inst, VExpr_lift_nr,
    inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ, show 1 < k + 1 + 1 by omega, ite_true]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem AppCompatTy (ha : Tm env Γ a) (hst : Tm env Γ st) :
    env.HasType Γ (AppCompat a st) (.sort .zero) := by unfold AppCompat; otype

theorem AppCompatAllTy (ha : Tm env Γ a) :
    env.HasType Γ (AppCompatAll a) (.sort .zero) := by
  unfold AppCompatAll; exact allTy (allTy (AppCompatTy (by otype) (by otype)))

end Ty
end AppCompatSimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine AppCompatTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine AppCompatAllTy ?_) <;> otype))

attribute [local irreducible] AppCompat

section SourceInst
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 2400000

theorem AppCompatAll_of_mod_ne4 {a : VExpr} (ha : Tm env Γ a)
    (hne : Thm env Γ (¬ₒ (mod 7 a =ₒ lit 4))) : Thm env Γ (AppCompatAll a) := by
  unfold AppCompatAll AppCompat; refine Thm.allI (Thm.allI (Thm.allI ?_))
  onorm_c
  olift_c hne
  ohave hneL : (¬ₒ (mod 7 (liftT (.bvar 2) a.lift.lift.lift zero) =ₒ lit 4)) := by
    ointro_c hc; olift_c hne; orw_ [mod7_liftT (by otype) (by otype) Obj.zeroTy] at hc; exact hne.mp hc
  exact krRzT_app_of_mod_ne4 (by otype : Tm env _ (liftT (.bvar 2) a.lift.lift.lift zero))
    (by otype : Tm env _ (.bvar 0)) (by otype : Tm env _ (.bvar 1)) hneL

theorem AppCompatAll_of_lam_small {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b)
    (hsm : Thm env Γ (∀ₒ m, ∀ₒ γ, isLargeT (liftT m D.lift.lift zero) γ =ₒ zero)) :
    Thm env Γ (AppCompatAll (lamE D b)) := by
  unfold AppCompatAll AppCompat; refine Thm.allI (Thm.allI (Thm.allI ?_))
  onorm_c
  olift_c hsm
  ohave hl : (liftT (.bvar 2) (lamE D.lift.lift.lift b.lift.lift.lift) zero =ₒ
      lamE (liftT (.bvar 2) D.lift.lift.lift zero) (liftT (.bvar 2) b.lift.lift.lift (lit 1))) := by
    unfold lamE tagT; exact liftT_lam (by otype) (by otype) (by otype) Obj.zeroTy
  have hsm' := Thm.allE (Thm.allE hsm (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (stγ (.bvar 1)))
  onorm_c at hsm'
  orw_ [hl]
  exact krRzT_app_lam_small (by otype) (by otype) (by otype) (by otype) hsm'

private theorem liftT_m_liftT1_zero_c :
    Thm env [] (∀ₒ m, ∀ₒ a, liftT m (liftT (lit 1) a zero) zero =ₒ liftT (S m) a zero) := by
  refine Thm.ind (env := env) (Γ := [])
    (P := ∀ₒ a, liftT (.bvar 1) (liftT (lit 1) a zero) zero =ₒ liftT (S (.bvar 1)) a zero) (by otype) ?_ ?_
  · onorm_c; refine Thm.allI ?_
    rw [show S zero = lit 1 from rfl]
    exact liftT_zero_n (by otype) Obj.zeroTy
  · onorm_c
    refine Thm.introH (by otype) fun ih => Thm.allI ?_
    olift_c ih; onorm_c at ih ⊢
    have sih := Thm.allE ih (by otype : Tm env _ (.bvar 0)); onorm_c at sih
    ohave h1 : (liftT (S (.bvar 2)) (liftT (lit 1) (.bvar 0) zero) zero =ₒ
        liftT (lit 1) (liftT (.bvar 2) (liftT (lit 1) (.bvar 0) zero) zero) zero) :=
      Thm.symm (by otype) (by otype) (liftT_liftT_absorb (by otype) (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype)))
    ohave h2 : (liftT (lit 1) (liftT (S (.bvar 2)) (.bvar 0) zero) zero =ₒ liftT (S (S (.bvar 2))) (.bvar 0) zero) :=
      liftT_liftT_absorb (STy (by otype)) (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
    orw_ [h1, sih, h2]

private theorem liftT_m_liftT1_zero {m a : VExpr} (hm : Tm env Γ m) (ha : Tm env Γ a) :
    Thm env Γ (liftT m (liftT (lit 1) a zero) zero =ₒ liftT (S m) a zero) := by
  ospec liftT_m_liftT1_zero_c hm ha

private theorem AppCompat_congr {a1 a2 st : VExpr} (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hst : Tm env Γ st)
    (heq : Thm env Γ (a1 =ₒ a2)) (h : Thm env Γ (AppCompat a1 st)) :
    Thm env Γ (AppCompat a2 st) := by
  unfold AppCompat at h ⊢; refine Thm.allI ?_
  have s := Thm.allE (h.weak (A := nat)) (by otype : Tm env _ (.bvar 0))
  have heq' := heq.weak (A := nat)
  onorm_c at s heq' ⊢
  orw_ [← heq']; exact s

theorem AppCompatAll_lift1 {a : VExpr} (ha : Tm env Γ a) (h : Thm env Γ (AppCompatAll a)) :
    Thm env Γ (AppCompatAll (liftT (lit 1) a zero)) := by
  unfold AppCompatAll at h ⊢; refine Thm.allI (Thm.allI ?_)
  have hw := (h.weak (A := nat)).weak (A := nat)
  onorm_c at hw ⊢
  have s := Thm.allE (Thm.allE hw (STy (by otype : Tm env _ (.bvar 1)))) (by otype : Tm env _ (.bvar 0))
  onorm_c at s
  have hstep := liftT_m_liftT1_zero (by otype : Tm env (nat :: nat :: Γ) (.bvar 1))
    (by otype : Tm env (nat :: nat :: Γ) a.lift.lift)
  exact AppCompat_congr (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) hstep) s

private theorem inst_src_bvar {i a j γ σk σr σv sh : VExpr}
    (hi : Tm env Γ i) (ha : Tm env Γ a) (hj : Tm env Γ j)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (hlek : Thm env Γ (j ≤ₒ lenListT σk)) (hler : Thm env Γ (j ≤ₒ lenListT σr)) (hlev : Thm env Γ (j ≤ₒ lenListT σv)) :
    Thm env Γ (krRzT (instT (bvarE i) a j) (packSt γ σk σr σv sh) =ₒ
      krRzT (bvarE i) (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)) := by
  refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge hi hj)
    (fun hilt => by
      olift_c hlek; olift_c hler; olift_c hlev; onorm_c at hilt ⊢
      ohave hib : (instT (bvarE i.lift) a.lift j.lift =ₒ bvarE i.lift) := by
        unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, instT_bvar_lt (by otype) (by otype) (by otype) hilt]
      have hlv0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hilt nthLvlT_insLvlT_lt)
        (weakNat hj)) (weakNat hi)) (by otype : Tm env _ (flevelT (liftT j.lift a.lift zero) γ.lift))) (weakNat hγ)
      onorm_c at hlv0; have hlv := hlv0.mp hilt
      have hbk0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hilt nthBvarT_inst_ins_c)
        (weakNat hj)) (weakNat hi))
        (by otype : Tm env _ (krT (liftT j.lift a.lift zero) (packSt γ.lift σk.lift σr.lift σv.lift sh.lift))))
        (weakNat hσk)) (weakNat hsh)
      onorm_c at hbk0; have hbk := (Thm.conjE1 (by otype) (by otype) (hbk0.mp hlek)).mp hilt
      have hbr0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hilt nthExprT_inst_ins_c)
        (weakNat hj)) (weakNat hi))
        (by otype : Tm env _ (rzT (liftT j.lift a.lift zero) (packSt γ.lift σk.lift σr.lift σv.lift sh.lift))))
        (weakNat hσr)) truePredCodeTy
      onorm_c at hbr0; have hbr := (Thm.conjE1 (by otype) (by otype) (hbr0.mp hler)).mp hilt
      have hbv0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hilt nthExprT_inst_ins_c)
        (weakNat hj)) (weakNat hi))
        (by otype : Tm env _ (krLevelT (liftT j.lift a.lift zero) (packSt γ.lift σk.lift σr.lift σv.lift sh.lift))))
        (weakNat hσv)) param0CodeTy
      onorm_c at hbv0; have hbv := (Thm.conjE1 (by otype) (by otype) (hbv0.mp hlev)).mp hilt
      orw_ [hib, krRzT_bvar, krRzT_bvar, stγ_pack, stγ_pack, stK_pack, stK_pack, stR_pack, stR_pack,
        stV_pack, stV_pack, stSh_pack, stSh_pack, hlv, hbk, hbr, hbv])
    (fun hige => by
      olift_c hlek; olift_c hler; olift_c hlev; onorm_c at hige ⊢
      refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (by otype) hige)
        (fun hieq => by
          olift_c hlek; olift_c hler; olift_c hlev; onorm_c at hieq ⊢
          have hieq' := Thm.symm (by otype) (by otype) hieq
          ohave hib : (instT (bvarE i.lift.lift) a.lift.lift j.lift.lift =ₒ liftT j.lift.lift a.lift.lift zero) := by
            unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hieq', instT_bvar_eq]
          have hlv := Thm.allE (Thm.allE (Thm.allE (atCtx hieq nthLvlT_insLvlT_eq)
            (weakNat (weakNat hj)))
            (by otype : Tm env _ (flevelT (liftT j.lift.lift a.lift.lift zero) γ.lift.lift))) (weakNat (weakNat hγ))
          onorm_c at hlv
          have hbk0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hieq nthBvarT_inst_ins_c)
            (weakNat (weakNat hj))) (weakNat (weakNat hi)))
            (by otype : Tm env _ (krT (liftT j.lift.lift a.lift.lift zero) (packSt γ.lift.lift σk.lift.lift σr.lift.lift σv.lift.lift sh.lift.lift))))
            (weakNat (weakNat hσk))) (weakNat (weakNat hsh))
          onorm_c at hbk0; have hbk := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (hbk0.mp hlek))).mp hieq'
          have hbr0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hieq nthExprT_inst_ins_c)
            (weakNat (weakNat hj))) (weakNat (weakNat hi)))
            (by otype : Tm env _ (rzT (liftT j.lift.lift a.lift.lift zero) (packSt γ.lift.lift σk.lift.lift σr.lift.lift σv.lift.lift sh.lift.lift))))
            (weakNat (weakNat hσr))) truePredCodeTy
          onorm_c at hbr0; have hbr := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (hbr0.mp hler))).mp hieq'
          have hbv0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx hieq nthExprT_inst_ins_c)
            (weakNat (weakNat hj))) (weakNat (weakNat hi)))
            (by otype : Tm env _ (krLevelT (liftT j.lift.lift a.lift.lift zero) (packSt γ.lift.lift σk.lift.lift σr.lift.lift σv.lift.lift sh.lift.lift))))
            (weakNat (weakNat hσv))) param0CodeTy
          onorm_c at hbv0; have hbv := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (hbv0.mp hlev))).mp hieq'
          orw_ [hib, krRzT_bvar, stγ_pack, stK_pack, stR_pack, stV_pack, stSh_pack, hbk, hbr, hbv, hieq', hlv]
          let aj := liftT j.lift.lift a.lift.lift zero
          let st0 := packSt γ.lift.lift σk.lift.lift σr.lift.lift σv.lift.lift sh.lift.lift
          ohave hdecomp : (krRzT aj st0 =ₒ pair (pair (krT aj st0) (rzT aj st0)) (krLevelT aj st0)) := by
            unfold krT rzT krLevelT
            orw_ [Obj.pair_fst_snd (by otype : Tm env _ (fst (krRzT aj st0))), Obj.pair_fst_snd (by otype : Tm env _ (krRzT aj st0))]
          ohave hck : (krT aj st0 =ₒ ifzT (flevelT aj γ.lift.lift) trueIT (krT aj st0)) := by
            refine cases_zero_succ (by otype : Tm env _ (flevelT aj γ.lift.lift)) (by otype) ?_ ?_
            · ointro_c hz
              ohave hz' : (flevelT aj.lift (stγ st0.lift) =ₒ zero) := by
                dsimp only [st0]; orw_ [stγ_pack]; exact hz
              orw_ [hz, ifzT_zero, krT_eq_trueI_of_flevel_zero (by otype) (by otype) hz']
            · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]
          ohave hcr : (rzT aj st0 =ₒ ifzT (sub (flevelT aj γ.lift.lift) (lit 1)) truePredCode (rzT aj st0)) := by
            refine cases_zero_succ (by otype : Tm env _ (sub (flevelT aj γ.lift.lift) (lit 1))) (by otype) ?_ ?_
            · ointro_c hz
              ohave hz' : (sub (flevelT aj.lift (stγ st0.lift)) (lit 1) =ₒ zero) := by
                dsimp only [st0]; orw_ [stγ_pack]; exact hz
              orw_ [hz, ifzT_zero, rzT_eq_truePred_of_flevel_le1 (by otype) (by otype) hz']
            · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]
          ohave hcv : (krLevelT aj st0 =ₒ ifzT (sub (flevelT aj γ.lift.lift) (lit 1)) param0Code (krLevelT aj st0)) := by
            refine cases_zero_succ (by otype : Tm env _ (sub (flevelT aj γ.lift.lift) (lit 1))) (by otype) ?_ ?_
            · ointro_c hz
              ohave hz' : (sub (flevelT aj.lift (stγ st0.lift)) (lit 1) =ₒ zero) := by
                dsimp only [st0]; orw_ [stγ_pack]; exact hz
              orw_ [hz, ifzT_zero, krLevelT_eq_param0_of_flevel_le1 (by otype) (by otype) hz']
            · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]
          dsimp only [aj, st0] at hdecomp hck hcr hcv
          orw_ [hdecomp, ← hck, ← hcr, ← hcv])
        (fun higt => by
          olift_c hlek; olift_c hler; olift_c hlev; onorm_c at higt ⊢
          ohave hib : (instT (bvarE i.lift.lift) a.lift.lift j.lift.lift =ₒ bvarE (sub i.lift.lift (lit 1))) := by
            unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, add_zero, instT_bvar_gt (by otype) (by otype) (by otype) higt]
          have hpos := succ_sub_one_of_pos (by otype) (lt_of_le_of_lt Obj.zeroTy (by otype) (by otype) (zero_le (by otype)) higt)
          have hlv0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx higt nthLvlT_insLvlT_ge)
            (weakNat (weakNat hj))) (by otype : Tm env _ (sub i.lift.lift (lit 1))))
            (by otype : Tm env _ (flevelT (liftT j.lift.lift a.lift.lift zero) γ.lift.lift))) (weakNat (weakNat hγ))
          onorm_c at hlv0
          have hlv := hlv0.mp (le_of_succ_le_succ (by otype) (by otype) (by orw_ [hpos]; exact higt))
          orw_ [hpos] at hlv
          have hbk0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx higt nthBvarT_inst_ins_c)
            (weakNat (weakNat hj))) (weakNat (weakNat hi)))
            (by otype : Tm env _ (krT (liftT j.lift.lift a.lift.lift zero) (packSt γ.lift.lift σk.lift.lift σr.lift.lift σv.lift.lift sh.lift.lift))))
            (weakNat (weakNat hσk))) (weakNat (weakNat hsh))
          onorm_c at hbk0; have hbk := (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (hbk0.mp hlek))).mp higt
          have hbr0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx higt nthExprT_inst_ins_c)
            (weakNat (weakNat hj))) (weakNat (weakNat hi)))
            (by otype : Tm env _ (rzT (liftT j.lift.lift a.lift.lift zero) (packSt γ.lift.lift σk.lift.lift σr.lift.lift σv.lift.lift sh.lift.lift))))
            (weakNat (weakNat hσr))) truePredCodeTy
          onorm_c at hbr0; have hbr := (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (hbr0.mp hler))).mp higt
          have hbv0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (atCtx higt nthExprT_inst_ins_c)
            (weakNat (weakNat hj))) (weakNat (weakNat hi)))
            (by otype : Tm env _ (krLevelT (liftT j.lift.lift a.lift.lift zero) (packSt γ.lift.lift σk.lift.lift σr.lift.lift σv.lift.lift sh.lift.lift))))
            (weakNat (weakNat hσv))) param0CodeTy
          onorm_c at hbv0; have hbv := (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (hbv0.mp hlev))).mp higt
          orw_ [hib, krRzT_bvar, krRzT_bvar, stγ_pack, stγ_pack, stK_pack, stK_pack, stR_pack, stR_pack,
            stV_pack, stV_pack, stSh_pack, stSh_pack, hlv, hbk, hbr, hbv]))

private theorem inst_src_app_bothNormal {f b a j γ σk σr σv sh : VExpr}
    (hf : Tm env Γ f) (hb : Tm env Γ b) (ha : Tm env Γ a) (hj : Tm env Γ j)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (ef : Thm env Γ (krRzT (instT f a j) (packSt γ σk σr σv sh) =ₒ
      krRzT f (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)))
    (eb : Thm env Γ (krRzT (instT b a j) (packSt γ σk σr σv sh) =ₒ
      krRzT b (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)))
    (hAppL : Thm env Γ (AppCompat (instT f a j) (packSt γ σk σr σv sh)))
    (hneR : Thm env Γ (¬ₒ (mod 7 f =ₒ lit 4))) :
    Thm env Γ (krRzT (appE (instT f a j) (instT b a j)) (packSt γ σk σr σv sh) =ₒ
      krRzT (appE f b) (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)) := by
  unfold AppCompat at hAppL
  have hL := Thm.allE hAppL (by otype : Tm env Γ (instT b a j)); onorm_c at hL
  have hR := krRzT_app_of_mod_ne4 hf hb (by otype : Tm env Γ (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
    (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
    (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
    (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)) hneR
  have hflf := flevelT_inst_ins_at hf ha hj hγ
  have hflb := flevelT_inst_ins_at hb ha hj hγ
  orw_ [hL, hR, stγ_pack, stγ_pack, hflf, hflb]
  have efk := krT_congr_krRzT (by otype) (by otype) (by otype) (by otype) ef
  have efr := rzT_congr_krRzT (by otype) (by otype) (by otype) (by otype) ef
  have efv := krLevelT_congr_krRzT (by otype) (by otype) (by otype) (by otype) ef
  have ebk := krT_congr_krRzT (by otype) (by otype) (by otype) (by otype) eb
  have ebv := krLevelT_congr_krRzT (by otype) (by otype) (by otype) (by otype) eb
  orw_ [efk, efr, efv, ebk, ebv]

private theorem inst_src_app_tagNe04 {f b a j γ σk σr σv sh : VExpr}
    (hf : Tm env Γ f) (hb : Tm env Γ b) (ha : Tm env Γ a) (hj : Tm env Γ j)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (ef : Thm env Γ (krRzT (instT f a j) (packSt γ σk σr σv sh) =ₒ
      krRzT f (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)))
    (eb : Thm env Γ (krRzT (instT b a j) (packSt γ σk σr σv sh) =ₒ
      krRzT b (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)))
    (hneL : Thm env Γ (¬ₒ (mod 7 (instT f a j) =ₒ lit 4)))
    (hneR : Thm env Γ (¬ₒ (mod 7 f =ₒ lit 4))) :
    Thm env Γ (krRzT (appE (instT f a j) (instT b a j)) (packSt γ σk σr σv sh) =ₒ
      krRzT (appE f b) (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)) := by
  have hAppL : Thm env Γ (AppCompat (instT f a j) (packSt γ σk σr σv sh)) := by
    unfold AppCompat; refine Thm.allI ?_; onorm_c; olift_c hneL
    exact krRzT_app_of_mod_ne4 (by otype) (by otype) (by otype) hneL
  exact inst_src_app_bothNormal hf hb ha hj hγ hσk hσr hσv hsh ef eb hAppL hneR

private theorem inst_src_app_bvar {i b a j γ σk σr σv sh : VExpr}
    (hi : Tm env Γ i) (hb : Tm env Γ b) (ha : Tm env Γ a) (hj : Tm env Γ j)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (hac : Thm env Γ (AppCompatAll a))
    (ef : Thm env Γ (krRzT (instT (bvarE i) a j) (packSt γ σk σr σv sh) =ₒ
      krRzT (bvarE i) (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)))
    (eb : Thm env Γ (krRzT (instT b a j) (packSt γ σk σr σv sh) =ₒ
      krRzT b (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh))) :
    Thm env Γ (krRzT (appE (instT (bvarE i) a j) (instT b a j)) (packSt γ σk σr σv sh) =ₒ
      krRzT (appE (bvarE i) b) (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)) := by
  have hneR : Thm env Γ (¬ₒ (mod 7 (bvarE i) =ₒ lit 4)) := mod_tag_ne4 (k := 0) (by decide) (by decide) hi
  have hAppL : Thm env Γ (AppCompat (instT (bvarE i) a j) (packSt γ σk σr σv sh)) := by
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge hi hj)
      (fun hl => by
        onorm_c at hl ⊢
        ohave hi' : (instT (bvarE i.lift) a.lift j.lift =ₒ bvarE i.lift) := by
          unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, instT_bvar_lt (by otype) (by otype) (by otype) hl]
        orw_ [hi']; unfold AppCompat; refine Thm.allI ?_; onorm_c
        exact krRzT_app_of_mod_ne4 (by otype) (by otype) (by otype) (mod_tag_ne4 (k := 0) (by decide) (by decide) (by otype)))
      (fun hg => by
        olift_c hac; onorm_c at hg ⊢
        refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (by otype) hg)
          (fun he => by
            olift_c hac; onorm_c at he ⊢
            ohave hi' : (instT (bvarE i.lift.lift) a.lift.lift j.lift.lift =ₒ liftT j.lift.lift a.lift.lift zero) := by
              unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, ← he, instT_bvar_eq]
            orw_ [hi']
            have s := Thm.allE (Thm.allE hac (weakNat (weakNat hj))) (by otype : Tm env _ (packSt γ.lift.lift σk.lift.lift σr.lift.lift σv.lift.lift sh.lift.lift))
            onorm_c at s; exact s)
          (fun hgt => by
            onorm_c at hgt ⊢
            ohave hi' : (instT (bvarE i.lift.lift) a.lift.lift j.lift.lift =ₒ bvarE (sub i.lift.lift (lit 1))) := by
              unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, add_zero, instT_bvar_gt (by otype) (by otype) (by otype) hgt]
            orw_ [hi']; unfold AppCompat; refine Thm.allI ?_; onorm_c
            exact krRzT_app_of_mod_ne4 (by otype) (by otype) (by otype) (mod_tag_ne4 (k := 0) (by decide) (by decide) (by otype))))
  exact inst_src_app_bothNormal (by otype) hb ha hj hγ hσk hσr hσv hsh ef eb hAppL hneR

private theorem isLargeBetaT_inst_ins_at {D x a j γ : VExpr}
    (hD : Tm env Γ D) (hx : Tm env Γ x) (ha : Tm env Γ a) (hj : Tm env Γ j) (hγ : Tm env Γ γ)
    (hsm : Thm env Γ (isLargeT (liftT j a zero) γ =ₒ zero)) :
    Thm env Γ (isLargeBetaT (instT D a j) (instT x a j) γ =ₒ
      isLargeBetaT D x (insLvlT (flevelT (liftT j a zero) γ) j γ)) := by
  have hisl0 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_inst_c (env := env)).weak0 hD) ha) hj) hγ
  onorm_c at hisl0; have hisl := hisl0.mp hsm
  have hflD := flevelT_inst_ins_at hD ha hj hγ
  have hflx := flevelT_inst_ins_at hx ha hj hγ
  unfold isLargeBetaT; orw_ [hisl, hflD, hflx]

private theorem inst_src_app_lam_small {D b x a j γ σk σr σv sh : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (hx : Tm env Γ x) (ha : Tm env Γ a) (hj : Tm env Γ j)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (hsm : Thm env Γ (isLargeT (liftT j a zero) γ =ₒ zero))
    (hsmD : Thm env Γ (isLargeBetaT D x (insLvlT (flevelT (liftT j a zero) γ) j γ) =ₒ zero))
    (ef : Thm env Γ (krRzT (instT (lamE D b) a j) (packSt γ σk σr σv sh) =ₒ
      krRzT (lamE D b) (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)))
    (ex : Thm env Γ (krRzT (instT x a j) (packSt γ σk σr σv sh) =ₒ
      krRzT x (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh))) :
    Thm env Γ (krRzT (appE (instT (lamE D b) a j) (instT x a j)) (packSt γ σk σr σv sh) =ₒ
      krRzT (appE (lamE D b) x) (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)) := by
  have hfi : Thm env Γ (instT (lamE D b) a j =ₒ lamE (instT D a j) (instT b a (S j))) := by
    unfold lamE tagT; exact instT_lam hD hb ha hj
  have hisl := isLargeBetaT_inst_ins_at hD hx ha hj hγ hsm
  orw_ [hfi] at ef; orw_ [hfi]
  have hsm1 : Thm env Γ (isLargeBetaT (instT D a j) (instT x a j) (stγ (packSt γ σk σr σv sh)) =ₒ zero) := by
    orw_ [stγ_pack, hisl, hsmD]
  have hsm2 : Thm env Γ (isLargeBetaT D x (stγ (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
      (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
      (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
      (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)) =ₒ zero) := by
    orw_ [stγ_pack, hsmD]
  have hflf := flevelT_inst_ins_at (lamETy hD hb) ha hj hγ
  orw_ [hfi] at hflf
  have hflx := flevelT_inst_ins_at hx ha hj hγ
  have hL := krRzT_app_lam_normal (by otype : Tm env Γ (instT D a j)) (by otype : Tm env Γ (instT b a (S j)))
    (by otype : Tm env Γ (instT x a j)) (by otype : Tm env Γ (packSt γ σk σr σv sh)) hsm1
  have hR := krRzT_app_lam_normal hD hb hx (by otype : Tm env Γ (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
    (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
    (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
    (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)) hsm2
  orw_ [hL, hR, stγ_pack, stγ_pack, hflf, hflx]
  have efk := krT_congr_krRzT (by otype) (by otype) (by otype) (by otype) ef
  have efr := rzT_congr_krRzT (by otype) (by otype) (by otype) (by otype) ef
  have efv := krLevelT_congr_krRzT (by otype) (by otype) (by otype) (by otype) ef
  have exk := krT_congr_krRzT (by otype) (by otype) (by otype) (by otype) ex
  have exv := krLevelT_congr_krRzT (by otype) (by otype) (by otype) (by otype) ex
  orw_ [efk, efr, efv, exk, exv]

private theorem inst_src_app_lam_large {D b x a j γ σk σr σv sh : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (hx : Tm env Γ x) (ha : Tm env Γ a) (hj : Tm env Γ j)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (hsm : Thm env Γ (isLargeT (liftT j a zero) γ =ₒ zero))
    (hlgD : Thm env Γ (zero <ₒ isLargeBetaT D x (insLvlT (flevelT (liftT j a zero) γ) j γ)))
    (ex : Thm env Γ (krRzT (instT x a j) (packSt γ σk σr σv sh) =ₒ
      krRzT x (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)))
    (eb : Thm env Γ (krRzT (instT b a (S j))
      (packSt (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ))
        (S (pair (krT (instT x a j) (packSt γ σk σr σv sh)) σk))
        (S (pair (rzT (instT x a j) (packSt γ σk σr σv sh)) σr))
        (S (pair (krLevelT (instT x a j) (packSt γ σk σr σv sh)) σv)) sh) =ₒ
      krRzT b (packSt
        (insLvlT (flevelT (liftT (S j) a zero) (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ))) (S j)
          (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ)))
        (insExprT (S j) (krT (liftT (S j) a zero)
          (packSt (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ))
            (S (pair (krT (instT x a j) (packSt γ σk σr σv sh)) σk))
            (S (pair (rzT (instT x a j) (packSt γ σk σr σv sh)) σr))
            (S (pair (krLevelT (instT x a j) (packSt γ σk σr σv sh)) σv)) sh))
          (S (pair (krT (instT x a j) (packSt γ σk σr σv sh)) σk)))
        (insExprT (S j) (rzT (liftT (S j) a zero)
          (packSt (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ))
            (S (pair (krT (instT x a j) (packSt γ σk σr σv sh)) σk))
            (S (pair (rzT (instT x a j) (packSt γ σk σr σv sh)) σr))
            (S (pair (krLevelT (instT x a j) (packSt γ σk σr σv sh)) σv)) sh))
          (S (pair (rzT (instT x a j) (packSt γ σk σr σv sh)) σr)))
        (insExprT (S j) (krLevelT (liftT (S j) a zero)
          (packSt (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ))
            (S (pair (krT (instT x a j) (packSt γ σk σr σv sh)) σk))
            (S (pair (rzT (instT x a j) (packSt γ σk σr σv sh)) σr))
            (S (pair (krLevelT (instT x a j) (packSt γ σk σr σv sh)) σv)) sh))
          (S (pair (krLevelT (instT x a j) (packSt γ σk σr σv sh)) σv))) sh))) :
    Thm env Γ (krRzT (appE (instT (lamE D b) a j) (instT x a j)) (packSt γ σk σr σv sh) =ₒ
      krRzT (appE (lamE D b) x) (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)) := by
  have hfi : Thm env Γ (instT (lamE D b) a j =ₒ lamE (instT D a j) (instT b a (S j))) := by
    unfold lamE tagT; exact instT_lam hD hb ha hj
  have hisl := isLargeBetaT_inst_ins_at hD hx ha hj hγ hsm
  have hlg1 : Thm env Γ (zero <ₒ isLargeBetaT (instT D a j) (instT x a j) (stγ (packSt γ σk σr σv sh))) := by
    orw_ [stγ_pack, hisl]; exact hlgD
  have hlg2 : Thm env Γ (zero <ₒ isLargeBetaT D x (stγ (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
      (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
      (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
      (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh))) := by
    orw_ [stγ_pack]; exact hlgD
  have habs := liftT_liftT_absorb hj ha Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
  have hfl_a_ext : Thm env Γ (flevelT (liftT (S j) a zero) (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ)) =ₒ flevelT (liftT j a zero) γ) := by
    have h := flevelT_lift1_at (by otype : Tm env Γ (liftT j a zero)) (by otype : Tm env Γ (sub (flevelT (instT D a j) γ) (lit 1))) Obj.zeroTy hγ
    orw_ [insLvlT_zero, habs] at h; exact h
  have hkr_a_ext : Thm env Γ (krRzT (liftT (S j) a zero)
      (packSt (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ))
        (S (pair (krT (instT x a j) (packSt γ σk σr σv sh)) σk))
        (S (pair (rzT (instT x a j) (packSt γ σk σr σv sh)) σr))
        (S (pair (krLevelT (instT x a j) (packSt γ σk σr σv sh)) σv)) sh) =ₒ
      krRzT (liftT j a zero) (packSt γ σk σr σv sh)) := by
    orw_ [← habs]; exact krRzT_lift1_zero (by otype) (by otype) (by otype) (by otype) (by otype) hγ hσk hσr hσv hsh
  have hflD := flevelT_inst_ins_at hD ha hj hγ
  orw_ [hfl_a_ext, insLvlT_succ_cons, insExprT_succ_cons, insExprT_succ_cons, insExprT_succ_cons] at eb
  orw_ [hfi, krRzT_app_largeBeta (hlg := hlg1), krRzT_app_largeBeta (hlg := hlg2),
    stγ_pack, stγ_pack, stK_pack, stK_pack, stR_pack, stR_pack, stV_pack, stV_pack, stSh_pack, stSh_pack]
  have hka := krT_congr_krRzT (by otype) (by otype) (by otype) (by otype) hkr_a_ext
  have hra := rzT_congr_krRzT (by otype) (by otype) (by otype) (by otype) hkr_a_ext
  have hva := krLevelT_congr_krRzT (by otype) (by otype) (by otype) (by otype) hkr_a_ext
  have exk := krT_congr_krRzT (by otype) (by otype) (by otype) (by otype) ex
  have exr := rzT_congr_krRzT (by otype) (by otype) (by otype) (by otype) ex
  have exv := krLevelT_congr_krRzT (by otype) (by otype) (by otype) (by otype) ex
  orw_ [hka, hra, hva, hflD, exk, exr, exv] at eb
  orw_ [hflD, exk, exr, exv]
  exact eb

private theorem inst_src_lam {D b a j γ σk σr σv sh : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a) (hj : Tm env Γ j)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (_hsm : Thm env Γ (isLargeT (liftT j a zero) γ =ₒ zero))
    (eD : Thm env Γ (krRzT (instT D a j) (packSt γ σk σr σv sh) =ₒ
      krRzT D (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)))
    (eb : Thm env Γ (krRzT (instT b a (S j))
      (packSt (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
        (S (pair truePredCode (liftListT (lit 1) zero σr)))
        (S (pair param0Code σv)) (S sh)) =ₒ
      krRzT b (packSt
        (insLvlT (flevelT (liftT (S j) a zero) (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ))) (S j)
          (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ)))
        (insExprT (S j) (krT (liftT (S j) a zero)
          (packSt (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
            (S (pair truePredCode (liftListT (lit 1) zero σr)))
            (S (pair param0Code σv)) (S sh)))
          (S (pair (bvarE zero) (liftListT (lit 1) zero σk))))
        (insExprT (S j) (rzT (liftT (S j) a zero)
          (packSt (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
            (S (pair truePredCode (liftListT (lit 1) zero σr)))
            (S (pair param0Code σv)) (S sh)))
          (S (pair truePredCode (liftListT (lit 1) zero σr))))
        (insExprT (S j) (krLevelT (liftT (S j) a zero)
          (packSt (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
            (S (pair truePredCode (liftListT (lit 1) zero σr)))
            (S (pair param0Code σv)) (S sh)))
          (S (pair param0Code σv))) (S sh)))) :
    Thm env Γ (krRzT (instT (lamE D b) a j) (packSt γ σk σr σv sh) =ₒ
      krRzT (lamE D b) (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)) := by
  have hil : Thm env Γ (instT (lamE D b) a j =ₒ lamE (instT D a j) (instT b a (S j))) := by
    unfold lamE tagT; exact instT_lam hD hb ha hj
  have habs := liftT_liftT_absorb hj ha Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
  have hfl_a_ext : Thm env Γ (flevelT (liftT (S j) a zero) (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ)) =ₒ flevelT (liftT j a zero) γ) := by
    have h := flevelT_lift1_at (by otype : Tm env Γ (liftT j a zero)) (by otype : Tm env Γ (sub (flevelT (instT D a j) γ) (lit 1))) Obj.zeroTy hγ
    orw_ [insLvlT_zero, habs] at h; exact h
  have hst_ext_eq := extSt_pack (by otype : Tm env Γ (instT D a j)) hγ hσk hσr hσv hsh
  have hkr_a_ext : Thm env Γ (krT (liftT (S j) a zero) (extSt (instT D a j) (packSt γ σk σr σv sh)) =ₒ liftT (lit 1) (krT (liftT j a zero) (packSt γ σk σr σv sh)) zero) := by
    orw_ [← habs]; exact krT_lift1_ext (by otype) (by otype) (by otype)
  have hrz_a_ext : Thm env Γ (rzT (liftT (S j) a zero) (extSt (instT D a j) (packSt γ σk σr σv sh)) =ₒ liftT (lit 1) (rzT (liftT j a zero) (packSt γ σk σr σv sh)) zero) := by
    orw_ [← habs]; exact rzT_lift1_ext (by otype) (by otype) (by otype)
  have hvl_a_ext : Thm env Γ (krLevelT (liftT (S j) a zero) (extSt (instT D a j) (packSt γ σk σr σv sh)) =ₒ krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) := by
    orw_ [← habs]; exact krLevelT_lift1_ext (by otype) (by otype) (by otype)
  orw_ [hst_ext_eq] at hkr_a_ext
  orw_ [hst_ext_eq] at hrz_a_ext
  orw_ [hst_ext_eq] at hvl_a_ext
  orw_ [hfl_a_ext, hkr_a_ext, hrz_a_ext, hvl_a_ext,
    insLvlT_succ_cons, insExprT_succ_cons, insExprT_succ_cons, insExprT_succ_cons,
    ← liftListT_insExprT, ← liftListT_insExprT] at eb
  have hflD := flevelT_inst_ins_at hD ha hj hγ
  have hflb := flevelT_inst_ins_at hb ha (STy hj) (by otype : Tm env Γ (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ)))
  orw_ [hfl_a_ext, insLvlT_succ_cons] at hflb
  orw_ [hflD] at eb
  orw_ [hflD] at hflb
  orw_ [hil, krRzT_lam, krRzT_lam, stγ_pack, stγ_pack, extSt_pack, extSt_pack, hflD, hflb]
  have eDk := krT_congr_krRzT (by otype) (by otype) (by otype) (by otype) eD
  have ebk := krT_congr_krRzT (by otype) (by otype) (by otype) (by otype) eb
  have ebr := rzT_congr_krRzT (by otype) (by otype) (by otype) (by otype) eb
  have ebv := krLevelT_congr_krRzT (by otype) (by otype) (by otype) (by otype) eb
  orw_ [eDk, ebk, ebr, ebv]

private theorem krRzT_pi_congr
    {kD1 kD2 flB1 flB2 kDk1 kDk2 rD1 rD2 vD1 vD2 kB1 kB2 rB1 rB2 vB1 vB2 : VExpr}
    (hkD1 : Tm env Γ kD1) (hkD2 : Tm env Γ kD2) (hflB1 : Tm env Γ flB1) (hflB2 : Tm env Γ flB2)
    (hkDk1 : Tm env Γ kDk1) (hkDk2 : Tm env Γ kDk2) (hrD1 : Tm env Γ rD1) (hrD2 : Tm env Γ rD2)
    (hvD1 : Tm env Γ vD1) (hvD2 : Tm env Γ vD2) (hkB1 : Tm env Γ kB1) (hkB2 : Tm env Γ kB2)
    (hrB1 : Tm env Γ rB1) (hrB2 : Tm env Γ rB2) (hvB1 : Tm env Γ vB1) (hvB2 : Tm env Γ vB2)
    (ekD : Thm env Γ (kD1 =ₒ kD2)) (eflB : Thm env Γ (flB1 =ₒ flB2))
    (ekDk : Thm env Γ (kDk1 =ₒ kDk2)) (erD : Thm env Γ (rD1 =ₒ rD2)) (evD : Thm env Γ (vD1 =ₒ vD2))
    (ekB : Thm env Γ (kB1 =ₒ kB2)) (erB : Thm env Γ (rB1 =ₒ rB2)) (evB : Thm env Γ (vB1 =ₒ vB2)) :
    Thm env Γ (
      pair (pair
        (ifzT flB1 trueIT (ifzT (eqzT flB1 (lit 1))
          (ifzT kD1 (krPiPropSmallT kDk1 kB1) (krPiPropLargeT kDk1 rD1 kB1))
          (piE (ifzT kD1 trueST kDk1) kB1)))
        (ifzT (sub flB1 (lit 1)) truePredCode
          (ifzT kD1 (rzPiSmallT kDk1 kB1 rB1) (rzPiLargeT kDk1 rD1 kB1 rB1))))
        (ifzT (sub flB1 (lit 1)) param0Code (imaxLT (ifzT kD1 zero vD1) vB1)) =ₒ
      pair (pair
        (ifzT flB2 trueIT (ifzT (eqzT flB2 (lit 1))
          (ifzT kD2 (krPiPropSmallT kDk2 kB2) (krPiPropLargeT kDk2 rD2 kB2))
          (piE (ifzT kD2 trueST kDk2) kB2)))
        (ifzT (sub flB2 (lit 1)) truePredCode
          (ifzT kD2 (rzPiSmallT kDk2 kB2 rB2) (rzPiLargeT kDk2 rD2 kB2 rB2))))
        (ifzT (sub flB2 (lit 1)) param0Code (imaxLT (ifzT kD2 zero vD2) vB2))) := by
  orw_ [ekD, eflB, ekDk, erD, evD, ekB, erB, evB]

private theorem inst_src_pi {D B a j γ σk σr σv sh : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (ha : Tm env Γ a) (hj : Tm env Γ j)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (eD : Thm env Γ (krRzT (instT D a j) (packSt γ σk σr σv sh) =ₒ
      krRzT D (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)))
    (eB : Thm env Γ (krRzT (instT B a (S j))
      (packSt (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
        (S (pair truePredCode (liftListT (lit 1) zero σr)))
        (S (pair param0Code σv)) (S sh)) =ₒ
      krRzT B (packSt
        (insLvlT (flevelT (liftT (S j) a zero) (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ))) (S j)
          (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ)))
        (insExprT (S j) (krT (liftT (S j) a zero)
          (packSt (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
            (S (pair truePredCode (liftListT (lit 1) zero σr)))
            (S (pair param0Code σv)) (S sh)))
          (S (pair (bvarE zero) (liftListT (lit 1) zero σk))))
        (insExprT (S j) (rzT (liftT (S j) a zero)
          (packSt (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
            (S (pair truePredCode (liftListT (lit 1) zero σr)))
            (S (pair param0Code σv)) (S sh)))
          (S (pair truePredCode (liftListT (lit 1) zero σr))))
        (insExprT (S j) (krLevelT (liftT (S j) a zero)
          (packSt (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ))
            (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
            (S (pair truePredCode (liftListT (lit 1) zero σr)))
            (S (pair param0Code σv)) (S sh)))
          (S (pair param0Code σv))) (S sh)))) :
    Thm env Γ (krRzT (instT (piE D B) a j) (packSt γ σk σr σv sh) =ₒ
      krRzT (piE D B) (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)) := by
  have hip : Thm env Γ (instT (piE D B) a j =ₒ piE (instT D a j) (instT B a (S j))) := by
    unfold piE tagT; exact instT_forallE hD hB ha hj
  have habs := liftT_liftT_absorb hj ha Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
  have hfl_a_ext : Thm env Γ (flevelT (liftT (S j) a zero) (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ)) =ₒ flevelT (liftT j a zero) γ) := by
    have h := flevelT_lift1_at (by otype : Tm env Γ (liftT j a zero)) (by otype : Tm env Γ (sub (flevelT (instT D a j) γ) (lit 1))) Obj.zeroTy hγ
    orw_ [insLvlT_zero, habs] at h; exact h
  have hst_ext_eq := extSt_pack (by otype : Tm env Γ (instT D a j)) hγ hσk hσr hσv hsh
  have hkr_a_ext : Thm env Γ (krT (liftT (S j) a zero) (extSt (instT D a j) (packSt γ σk σr σv sh)) =ₒ liftT (lit 1) (krT (liftT j a zero) (packSt γ σk σr σv sh)) zero) := by
    orw_ [← habs]; exact krT_lift1_ext (by otype) (by otype) (by otype)
  have hrz_a_ext : Thm env Γ (rzT (liftT (S j) a zero) (extSt (instT D a j) (packSt γ σk σr σv sh)) =ₒ liftT (lit 1) (rzT (liftT j a zero) (packSt γ σk σr σv sh)) zero) := by
    orw_ [← habs]; exact rzT_lift1_ext (by otype) (by otype) (by otype)
  have hvl_a_ext : Thm env Γ (krLevelT (liftT (S j) a zero) (extSt (instT D a j) (packSt γ σk σr σv sh)) =ₒ krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) := by
    orw_ [← habs]; exact krLevelT_lift1_ext (by otype) (by otype) (by otype)
  orw_ [hst_ext_eq] at hkr_a_ext
  orw_ [hst_ext_eq] at hrz_a_ext
  orw_ [hst_ext_eq] at hvl_a_ext
  orw_ [hfl_a_ext, hkr_a_ext, hrz_a_ext, hvl_a_ext,
    insLvlT_succ_cons, insExprT_succ_cons, insExprT_succ_cons, insExprT_succ_cons,
    ← liftListT_insExprT, ← liftListT_insExprT] at eB
  have hflD := flevelT_inst_ins_at hD ha hj hγ
  have hflB := flevelT_inst_ins_at hB ha (STy hj) (by otype : Tm env Γ (S (pair (sub (flevelT (instT D a j) γ) (lit 1)) γ)))
  orw_ [hfl_a_ext, insLvlT_succ_cons] at hflB
  orw_ [hflD] at eB
  orw_ [hflD] at hflB
  let st1 := packSt γ σk σr σv sh
  let st2 := packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
    (insExprT j (krT (liftT j a zero) st1) σk)
    (insExprT j (rzT (liftT j a zero) st1) σr)
    (insExprT j (krLevelT (liftT j a zero) st1) σv) sh
  have hL1 : Thm env Γ (krRzT (instT (piE D B) a j) st1 =ₒ krRzT (piE (instT D a j) (instT B a (S j))) st1) := by
    orw_ [hip]
  have hL2 := krRzT_pi (by otype : Tm env Γ (instT D a j)) (by otype : Tm env Γ (instT B a (S j))) (by otype : Tm env Γ st1)
  have hR := krRzT_pi hD hB (by otype : Tm env Γ st2)
  have ekD : Thm env Γ (sub (flevelT (instT D a j) (stγ st1)) (lit 1) =ₒ sub (flevelT D (stγ st2)) (lit 1)) := by
    dsimp only [st1, st2]; orw_ [stγ_pack, stγ_pack, hflD]
  have eflB : Thm env Γ (flevelT (instT B a (S j)) (S (pair (sub (flevelT (instT D a j) (stγ st1)) (lit 1)) (stγ st1))) =ₒ
      flevelT B (S (pair (sub (flevelT D (stγ st2)) (lit 1)) (stγ st2)))) := by
    dsimp only [st1, st2]; orw_ [stγ_pack, stγ_pack, hflD, hflB]
  have eDk := krT_congr_krRzT (by otype) (by otype) (by otype) (by otype) eD
  have eDr := rzT_congr_krRzT (by otype) (by otype) (by otype) (by otype) eD
  have eDv := krLevelT_congr_krRzT (by otype) (by otype) (by otype) (by otype) eD
  have eB' : Thm env Γ (krRzT (instT B a (S j)) (extSt (instT D a j) st1) =ₒ krRzT B (extSt D st2)) := by
    dsimp only [st1, st2]; orw_ [extSt_pack, extSt_pack, hflD]; exact eB
  have eBk := krT_congr_krRzT (by otype) (by otype) (by otype) (by otype) eB'
  have eBr := rzT_congr_krRzT (by otype) (by otype) (by otype) (by otype) eB'
  have eBv := krLevelT_congr_krRzT (by otype) (by otype) (by otype) (by otype) eB'
  have hMid := krRzT_pi_congr (by otype) (by otype) (by otype) (by otype)
    (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    ekD eflB eDk eDr eDv eBk eBr eBv
  exact Thm.trans (by otype) (by otype) (by otype) hL1
    (Thm.trans (by otype) (by otype) (by otype) hL2
      (Thm.trans (by otype) (by otype) (by otype) hMid (Thm.symm (by otype) (by otype) hR)))

private theorem inst_src_app_dispatch {f x a j γ σk σr σv sh : VExpr}
    (hf : Tm env Γ f) (hx : Tm env Γ x) (ha : Tm env Γ a) (hj : Tm env Γ j)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (hlek : Thm env Γ (j ≤ₒ lenListT σk)) (hler : Thm env Γ (j ≤ₒ lenListT σr)) (hlev : Thm env Γ (j ≤ₒ lenListT σv))
    (hsm : Thm env Γ (isLargeT (liftT j a zero) γ =ₒ zero)) (hac : Thm env Γ (AppCompatAll a))
    (ihf : Thm env Γ (krRzT (instT f a j) (packSt γ σk σr σv sh) =ₒ
      krRzT f (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)))
    (iha : Thm env Γ (krRzT (instT x a j) (packSt γ σk σr σv sh) =ₒ
      krRzT x (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)))
    (ih_sub : Thm env Γ (∀ₒ e', e' <ₒ f.lift →ₒ
      ∀ₒ a', ∀ₒ j', ∀ₒ γ', ∀ₒ σk', ∀ₒ σr', ∀ₒ σv', ∀ₒ sh',
        j' ≤ₒ lenListT σk' →ₒ j' ≤ₒ lenListT σr' →ₒ j' ≤ₒ lenListT σv' →ₒ
        isLargeT (liftT j' a' zero) γ' =ₒ zero →ₒ AppCompatAll a' →ₒ
        krRzT (instT e' a' j') (packSt γ' σk' σr' σv' sh') =ₒ
        krRzT e' (packSt (insLvlT (flevelT (liftT j' a' zero) γ') j' γ')
          (insExprT j' (krT (liftT j' a' zero) (packSt γ' σk' σr' σv' sh')) σk')
          (insExprT j' (rzT (liftT j' a' zero) (packSt γ' σk' σr' σv' sh')) σr')
          (insExprT j' (krLevelT (liftT j' a' zero) (packSt γ' σk' σr' σv' sh')) σv') sh'))) :
    Thm env Γ (krRzT (appE (instT f a j) (instT x a j)) (packSt γ σk σr σv sh) =ₒ
      krRzT (appE f x) (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)) := by
  have hspecf := div_mod_spec7 hsm hf
  have hdivf := Thm.conjE1 (by otype) (by otype) hspecf
  have hltf := Thm.conjE2 (by otype) (by otype) hspecf
  refine cases_lt7_h (by otype) hltf (by otype)
    (fun c0 => by
      olift_c hdivf; olift_c ihf; olift_c iha; olift_c hac; onorm_c at c0 ⊢
      ohave hfeq : (f.lift =ₒ bvarE (div 7 f.lift)) := by
        unfold bvarE tagT; rw [lit_zero]; orw_ [c0, add_zero] at hdivf; orw_ [add_zero]; exact hdivf
      orw_ [hfeq] at ihf; orw_ [hfeq]
      refine inst_src_app_bvar ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hac ihf iha <;> otype)
    (fun c1 => by
      olift_c hdivf; olift_c ihf; olift_c iha; onorm_c at c1 ⊢
      ohave hfeq : (f.lift =ₒ sortE (div 7 f.lift)) := by
        unfold sortE tagT; orw_ [c1] at hdivf; exact hdivf
      ohave hneL : (¬ₒ (mod 7 (instT f.lift a.lift j.lift) =ₒ lit 4)) := by
        ointro_c hc; olift_c hfeq; olift_c c1
        ohave hi : (instT (sortE (div 7 f.lift.lift)) a.lift.lift j.lift.lift =ₒ sortE (div 7 f.lift.lift)) := by
          unfold sortE tagT; exact instT_sort (by otype) (by otype) (by otype)
        orw_ [hfeq, hi, ← hfeq, c1] at hc; exact (lit_ne (by decide)).mp hc
      refine inst_src_app_tagNe04 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ihf iha hneL
        (by ointro_c hc; olift_c c1; orw_ [c1] at hc; exact (lit_ne (by decide)).mp hc) <;> otype)
    (fun c2 => by
      olift_c hdivf; olift_c ihf; olift_c iha; onorm_c at c2 ⊢
      ohave hfeq : (f.lift =ₒ constE (fst (div 7 f.lift)) (snd (div 7 f.lift))) := by
        unfold constE tagT; orw_ [c2, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 f.lift))] at hdivf; exact hdivf
      ohave hneL : (¬ₒ (mod 7 (instT f.lift a.lift j.lift) =ₒ lit 4)) := by
        ointro_c hc; olift_c hfeq; olift_c c2
        ohave hi : (instT (constE (fst (div 7 f.lift.lift)) (snd (div 7 f.lift.lift))) a.lift.lift j.lift.lift =ₒ
            constE (fst (div 7 f.lift.lift)) (snd (div 7 f.lift.lift))) := by
          unfold constE tagT; exact instT_const (by otype) (by otype) (by otype)
        orw_ [hfeq, hi, ← hfeq, c2] at hc; exact (lit_ne (by decide)).mp hc
      refine inst_src_app_tagNe04 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ihf iha hneL
        (by ointro_c hc; olift_c c2; orw_ [c2] at hc; exact (lit_ne (by decide)).mp hc) <;> otype)
    (fun c3 => by
      olift_c hdivf; olift_c ihf; olift_c iha; onorm_c at c3 ⊢
      ohave hfeq : (f.lift =ₒ appE (fst (div 7 f.lift)) (snd (div 7 f.lift))) := by
        unfold appE tagT; orw_ [c3, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 f.lift))] at hdivf; exact hdivf
      ohave hneL : (¬ₒ (mod 7 (instT f.lift a.lift j.lift) =ₒ lit 4)) := by
        ohave hi : (instT (appE (fst (div 7 f.lift)) (snd (div 7 f.lift))) a.lift j.lift =ₒ
            appE (instT (fst (div 7 f.lift)) a.lift j.lift) (instT (snd (div 7 f.lift)) a.lift j.lift)) := by
          unfold appE tagT; exact instT_app (by otype) (by otype) (by otype) (by otype)
        orw_ [hfeq, hi]; exact mod_tag_ne4 (k := 3) (by decide) (by decide) (by otype)
      refine inst_src_app_tagNe04 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ihf iha hneL
        (by ointro_c hc; olift_c c3; orw_ [c3] at hc; exact (lit_ne (by decide)).mp hc) <;> otype)
    (fun c4 => by
      olift_c hdivf; olift_c hlek; olift_c hler; olift_c hlev; olift_c hsm; olift_c hac; olift_c ihf; olift_c iha; olift_c ih_sub; onorm_c at c4 ⊢
      ohave hfeq : (f.lift =ₒ lamE (fst (div 7 f.lift)) (snd (div 7 f.lift))) := by
        unfold lamE tagT; orw_ [c4, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 f.lift))] at hdivf; exact hdivf
      orw_ [hfeq] at ihf; orw_ [hfeq]
      refine cases_zero_succ (by otype : Tm env _ (isLargeBetaT (fst (div 7 f.lift)) x.lift (insLvlT (flevelT (liftT j.lift a.lift zero) γ.lift) j.lift γ.lift))) (by otype) ?_ ?_
      · ointro_c hsmD; olift_c hsm; olift_c ihf; olift_c iha
        refine inst_src_app_lam_small ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hsm hsmD ihf iha <;> otype
      · ointro_c; ointro_c hlgS; olift_c iha; olift_c ih_sub; olift_c hlek; olift_c hler; olift_c hlev; olift_c hsm; olift_c hac; olift_c c4
        ohave hlgD : (zero <ₒ isLargeBetaT (fst (div 7 f.lift.lift.lift)) x.lift.lift.lift (insLvlT (flevelT (liftT j.lift.lift.lift a.lift.lift.lift zero) γ.lift.lift.lift) j.lift.lift.lift γ.lift.lift.lift)) := by
          orw_ [hlgS]; exact zero_lt_succ (by otype)
        have hlt_bf := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (tag7_sub_lt (by decide) (by decide) (by otype) c4)
        let kD' := sub (flevelT (instT (fst (div 7 f.lift.lift.lift)) a.lift.lift.lift j.lift.lift.lift) γ.lift.lift.lift) (lit 1)
        let st0 := packSt γ.lift.lift.lift σk.lift.lift.lift σr.lift.lift.lift σv.lift.lift.lift sh.lift.lift.lift
        let kb' := krT (instT x.lift.lift.lift a.lift.lift.lift j.lift.lift.lift) st0
        let rb' := rzT (instT x.lift.lift.lift a.lift.lift.lift j.lift.lift.lift) st0
        let vb' := krLevelT (instT x.lift.lift.lift a.lift.lift.lift j.lift.lift.lift) st0
        ohave habs : (liftT (lit 1) (liftT j.lift.lift.lift a.lift.lift.lift zero) zero =ₒ liftT (S j.lift.lift.lift) a.lift.lift.lift zero) :=
          liftT_liftT_absorb (by otype) (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
        ohave hsm_ext : (isLargeT (liftT (S j.lift.lift.lift) a.lift.lift.lift zero) (S (pair kD' γ.lift.lift.lift)) =ₒ zero) := by
          orw_ [← habs, isLargeT_lift1_zero, hsm]
        have ihb0 := Thm.allE ih_sub (by otype : Tm env _ (snd (div 7 f.lift.lift.lift))); onorm_c at ihb0
        have ihb1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihb0.mp hlt_bf)
          (by otype : Tm env _ a.lift.lift.lift)) (STy (by otype : Tm env _ j.lift.lift.lift)))
          (by otype : Tm env _ (S (pair kD' γ.lift.lift.lift))))
          (by otype : Tm env _ (S (pair kb' σk.lift.lift.lift))))
          (by otype : Tm env _ (S (pair rb' σr.lift.lift.lift))))
          (by otype : Tm env _ (S (pair vb' σv.lift.lift.lift))))
          (by otype : Tm env _ sh.lift.lift.lift)
        onorm_c at ihb1
        ohave hlek' : (S j.lift.lift.lift ≤ₒ lenListT (S (pair kb' σk.lift.lift.lift))) := by
          orw_ [lenListT_cons]; exact succ_le_succ (by otype) (by otype) hlek
        ohave hler' : (S j.lift.lift.lift ≤ₒ lenListT (S (pair rb' σr.lift.lift.lift))) := by
          orw_ [lenListT_cons]; exact succ_le_succ (by otype) (by otype) hler
        ohave hlev' : (S j.lift.lift.lift ≤ₒ lenListT (S (pair vb' σv.lift.lift.lift))) := by
          orw_ [lenListT_cons]; exact succ_le_succ (by otype) (by otype) hlev
        refine inst_src_app_lam_large ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hsm hlgD iha (((((ihb1.mp hlek').mp hler').mp hlev').mp hsm_ext).mp hac) <;> otype)
    (fun c5 => by
      olift_c hdivf; olift_c ihf; olift_c iha; onorm_c at c5 ⊢
      ohave hfeq : (f.lift =ₒ piE (fst (div 7 f.lift)) (snd (div 7 f.lift))) := by
        unfold piE tagT; orw_ [c5, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 f.lift))] at hdivf; exact hdivf
      ohave hneL : (¬ₒ (mod 7 (instT f.lift a.lift j.lift) =ₒ lit 4)) := by
        ohave hi : (instT (piE (fst (div 7 f.lift)) (snd (div 7 f.lift))) a.lift j.lift =ₒ
            piE (instT (fst (div 7 f.lift)) a.lift j.lift) (instT (snd (div 7 f.lift)) a.lift (S j.lift))) := by
          unfold piE tagT; exact instT_forallE (by otype) (by otype) (by otype) (by otype)
        orw_ [hfeq, hi]; exact mod_tag_ne4 (k := 5) (by decide) (by decide) (by otype)
      refine inst_src_app_tagNe04 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ihf iha hneL
        (by ointro_c hc; olift_c c5; orw_ [c5] at hc; exact (lit_ne (by decide)).mp hc) <;> otype)
    (fun c6 => by
      olift_c hdivf; olift_c ihf; olift_c iha; onorm_c at c6 ⊢
      ohave hfeq : (f.lift =ₒ projE (fst (div 7 f.lift)) (fst (snd (div 7 f.lift))) (snd (snd (div 7 f.lift)))) := by
        unfold projE tagT; orw_ [c6, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 f.lift)),
          ← Obj.pair_fst_snd (by otype : Tm env _ (snd (div 7 f.lift)))] at hdivf; exact hdivf
      ohave hneL : (¬ₒ (mod 7 (instT f.lift a.lift j.lift) =ₒ lit 4)) := by
        ohave hi : (instT (projE (fst (div 7 f.lift)) (fst (snd (div 7 f.lift))) (snd (snd (div 7 f.lift)))) a.lift j.lift =ₒ
            projE (fst (div 7 f.lift)) (fst (snd (div 7 f.lift))) (instT (snd (snd (div 7 f.lift))) a.lift j.lift)) := by
          unfold projE tagT; exact instT_proj (by otype) (by otype) (by otype) (by otype) (by otype)
        orw_ [hfeq, hi]; exact mod_tag_ne4 (k := 6) (by decide) (by decide) (by otype)
      refine inst_src_app_tagNe04 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ihf iha hneL
        (by ointro_c hc; olift_c c6; orw_ [c6] at hc; exact (lit_ne (by decide)).mp hc) <;> otype)

/-- Source `instT e a j` commutation for `krRzT` when `isLargeT (liftT j a 0) γ = 0` and
`AppCompatAll a`. -/
theorem krRzT_inst_c :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ j, ∀ₒ γ, ∀ₒ σk, ∀ₒ σr, ∀ₒ σv, ∀ₒ sh,
      j ≤ₒ lenListT σk →ₒ j ≤ₒ lenListT σr →ₒ j ≤ₒ lenListT σv →ₒ
      isLargeT (liftT j a zero) γ =ₒ zero →ₒ AppCompatAll a →ₒ
      krRzT (instT e a j) (packSt γ σk σr σv sh) =ₒ
      krRzT e (packSt (insLvlT (flevelT (liftT j a zero) γ) j γ)
        (insExprT j (krT (liftT j a zero) (packSt γ σk σr σv sh)) σk)
        (insExprT j (rzT (liftT j a zero) (packSt γ σk σr σv sh)) σr)
        (insExprT j (krLevelT (liftT j a zero) (packSt γ σk σr σv sh)) σv) sh)) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c
  ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
  ointro_c hlek; ointro_c hler; ointro_c hlev; ointro_c hsm; ointro_c hac
  -- ctx: 0:hac, 1:hsm, 2:hlev, 3:hler, 4:hlek, 5:sh, 6:σv, 7:σr, 8:σk, 9:γ, 10:j, 11:a, 12:ih, 13:e
  have hspec := div_mod_spec7 hac (by otype : Tm env _ (.bvar 13))
  have hdiv := Thm.conjE1 (by otype) (by otype) hspec
  have hlt := Thm.conjE2 (by otype) (by otype) hspec
  refine cases_lt7_h (by otype) hlt (by otype)
    (fun h0 => by
      olift_c hdiv; olift_c hlek; olift_c hler; olift_c hlev; onorm_c at h0 ⊢
      ohave heq : (.bvar 14 =ₒ bvarE (div 7 (.bvar 14))) := by
        unfold bvarE tagT; rw [lit_zero]; orw_ [h0, add_zero] at hdiv; orw_ [add_zero]; exact hdiv
      orw_ [heq]
      refine inst_src_bvar ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hlek hler hlev <;> otype)
    (fun h1 => by
      olift_c hdiv; onorm_c at h1 ⊢
      ohave heq : (.bvar 14 =ₒ sortE (div 7 (.bvar 14))) := by
        unfold sortE tagT; orw_ [h1] at hdiv; exact hdiv
      ohave his : (instT (sortE (div 7 (.bvar 14))) (.bvar 12) (.bvar 11) =ₒ sortE (div 7 (.bvar 14))) := by
        unfold sortE tagT; exact instT_sort (by otype) (by otype) (by otype)
      orw_ [heq, his, krRzT_sort, krRzT_sort])
    (fun h2 => by
      olift_c hdiv; onorm_c at h2 ⊢
      ohave heq : (.bvar 14 =ₒ constE (fst (div 7 (.bvar 14))) (snd (div 7 (.bvar 14)))) := by
        unfold constE tagT; orw_ [h2, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 14)))] at hdiv; exact hdiv
      ohave hic : (instT (constE (fst (div 7 (.bvar 14))) (snd (div 7 (.bvar 14)))) (.bvar 12) (.bvar 11) =ₒ
          constE (fst (div 7 (.bvar 14))) (snd (div 7 (.bvar 14)))) := by
        unfold constE tagT; exact instT_const (by otype) (by otype) (by otype)
      ohave hfl : (flevelT (instT (constE (fst (div 7 (.bvar 14))) (snd (div 7 (.bvar 14)))) (.bvar 12) (.bvar 11)) (.bvar 10) =ₒ
          flevelT (constE (fst (div 7 (.bvar 14))) (snd (div 7 (.bvar 14)))) (insLvlT (flevelT (liftT (.bvar 11) (.bvar 12) zero) (.bvar 10)) (.bvar 11) (.bvar 10))) :=
        flevelT_inst_ins_at (by otype) (by otype) (by otype) (by otype)
      orw_ [hic] at hfl
      orw_ [heq, hic, krRzT_const, krRzT_const, stγ_pack, stγ_pack, hfl])
    (fun h3 => by
      olift_c hdiv; olift_c hlek; olift_c hler; olift_c hlev; olift_c hsm; olift_c hac; olift_c ih; onorm_c at h3 ⊢
      ohave heq : (.bvar 14 =ₒ appE (fst (div 7 (.bvar 14))) (snd (div 7 (.bvar 14)))) := by
        unfold appE tagT; orw_ [h3, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 14)))] at hdiv; exact hdiv
      ohave hia : (instT (appE (fst (div 7 (.bvar 14))) (snd (div 7 (.bvar 14)))) (.bvar 12) (.bvar 11) =ₒ
          appE (instT (fst (div 7 (.bvar 14))) (.bvar 12) (.bvar 11)) (instT (snd (div 7 (.bvar 14))) (.bvar 12) (.bvar 11))) := by
        unfold appE tagT; exact instT_app (by otype) (by otype) (by otype) (by otype)
      orw_ [heq, hia]
      have hdiv3 := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 14)) h3
      have hlt_f := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv3
      have hlt_a := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv3
      have ihf0 := Thm.allE ih (by otype : Tm env _ (fst (div 7 (.bvar 14)))); onorm_c at ihf0
      have ihf1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihf0.mp hlt_f)
        (by otype : Tm env _ (.bvar 12))) (by otype : Tm env _ (.bvar 11))) (by otype : Tm env _ (.bvar 10)))
        (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))
      onorm_c at ihf1; have ihf := ((((ihf1.mp hlek).mp hler).mp hlev).mp hsm).mp hac
      have iha0 := Thm.allE ih (by otype : Tm env _ (snd (div 7 (.bvar 14)))); onorm_c at iha0
      have iha1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (iha0.mp hlt_a)
        (by otype : Tm env _ (.bvar 12))) (by otype : Tm env _ (.bvar 11))) (by otype : Tm env _ (.bvar 10)))
        (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))
      onorm_c at iha1; have iha := ((((iha1.mp hlek).mp hler).mp hlev).mp hsm).mp hac
      ohave ih_sub : (∀ₒ e', e' <ₒ (fst (div 7 (.bvar 14))).lift →ₒ
          ∀ₒ a', ∀ₒ j', ∀ₒ γ', ∀ₒ σk', ∀ₒ σr', ∀ₒ σv', ∀ₒ sh',
            j' ≤ₒ lenListT σk' →ₒ j' ≤ₒ lenListT σr' →ₒ j' ≤ₒ lenListT σv' →ₒ
            isLargeT (liftT j' a' zero) γ' =ₒ zero →ₒ AppCompatAll a' →ₒ
            krRzT (instT e' a' j') (packSt γ' σk' σr' σv' sh') =ₒ
            krRzT e' (packSt (insLvlT (flevelT (liftT j' a' zero) γ') j' γ')
              (insExprT j' (krT (liftT j' a' zero) (packSt γ' σk' σr' σv' sh')) σk')
              (insExprT j' (rzT (liftT j' a' zero) (packSt γ' σk' σr' σv' sh')) σr')
              (insExprT j' (krLevelT (liftT j' a' zero) (packSt γ' σk' σr' σv' sh')) σv') sh')) := by
        ointro_c; ointro_c hlt_e'
        olift_c ih; olift_c hlt_f
        have s := Thm.allE ih (by otype : Tm env _ (.bvar 1)); onorm_c at s
        exact s.mp (lt_trans (by otype) (by otype) (by otype) hlt_e' hlt_f)
      refine inst_src_app_dispatch ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hlek hler hlev hsm hac ihf iha ih_sub <;> otype)
    (fun h4 => by
      olift_c hdiv; olift_c hlek; olift_c hler; olift_c hlev; olift_c hsm; olift_c hac; olift_c ih; onorm_c at h4 ⊢
      ohave heq : (.bvar 14 =ₒ lamE (fst (div 7 (.bvar 14))) (snd (div 7 (.bvar 14)))) := by
        unfold lamE tagT; orw_ [h4, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 14)))] at hdiv; exact hdiv
      orw_ [heq]
      have hdiv4 := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 14)) h4
      have hlt_D := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv4
      have hlt_b := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv4
      have ihD0 := Thm.allE ih (by otype : Tm env _ (fst (div 7 (.bvar 14)))); onorm_c at ihD0
      have ihD1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihD0.mp hlt_D)
        (by otype : Tm env _ (.bvar 12))) (by otype : Tm env _ (.bvar 11))) (by otype : Tm env _ (.bvar 10)))
        (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))
      onorm_c at ihD1; have ihD := ((((ihD1.mp hlek).mp hler).mp hlev).mp hsm).mp hac
      let kD' := sub (flevelT (instT (fst (div 7 (.bvar 14))) (.bvar 12) (.bvar 11)) (.bvar 10)) (lit 1)
      ohave habs : (liftT (lit 1) (liftT (.bvar 11) (.bvar 12) zero) zero =ₒ liftT (S (.bvar 11)) (.bvar 12) zero) :=
        liftT_liftT_absorb (by otype) (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
      ohave hsm_ext : (isLargeT (liftT (S (.bvar 11)) (.bvar 12) zero) (S (pair kD' (.bvar 10))) =ₒ zero) := by
        orw_ [← habs, isLargeT_lift1_zero, hsm]
      have ihb0 := Thm.allE ih (by otype : Tm env _ (snd (div 7 (.bvar 14)))); onorm_c at ihb0
      have ihb1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihb0.mp hlt_b)
        (by otype : Tm env _ (.bvar 12))) (STy (by otype : Tm env _ (.bvar 11))))
        (by otype : Tm env _ (S (pair kD' (.bvar 10)))))
        (by otype : Tm env _ (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 9))))))
        (by otype : Tm env _ (S (pair truePredCode (liftListT (lit 1) zero (.bvar 8))))))
        (by otype : Tm env _ (S (pair param0Code (.bvar 7))))) (STy (by otype : Tm env _ (.bvar 6)))
      onorm_c at ihb1
      ohave hlek' : (S (.bvar 11) ≤ₒ lenListT (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 9))))) := by
        orw_ [lenListT_cons, lenListT_liftListT]; exact succ_le_succ (by otype) (by otype) hlek
      ohave hler' : (S (.bvar 11) ≤ₒ lenListT (S (pair truePredCode (liftListT (lit 1) zero (.bvar 8))))) := by
        orw_ [lenListT_cons, lenListT_liftListT]; exact succ_le_succ (by otype) (by otype) hler
      ohave hlev' : (S (.bvar 11) ≤ₒ lenListT (S (pair param0Code (.bvar 7)))) := by
        orw_ [lenListT_cons]; exact succ_le_succ (by otype) (by otype) hlev
      refine inst_src_lam ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hsm ihD (((((ihb1.mp hlek').mp hler').mp hlev').mp hsm_ext).mp hac) <;> otype)
    (fun h5 => by
      olift_c hdiv; olift_c hlek; olift_c hler; olift_c hlev; olift_c hsm; olift_c hac; olift_c ih; onorm_c at h5 ⊢
      ohave heq : (.bvar 14 =ₒ piE (fst (div 7 (.bvar 14))) (snd (div 7 (.bvar 14)))) := by
        unfold piE tagT; orw_ [h5, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 14)))] at hdiv; exact hdiv
      orw_ [heq]
      have hdiv5 := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 14)) h5
      have hlt_D := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv5
      have hlt_B := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv5
      have ihD0 := Thm.allE ih (by otype : Tm env _ (fst (div 7 (.bvar 14)))); onorm_c at ihD0
      have ihD1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihD0.mp hlt_D)
        (by otype : Tm env _ (.bvar 12))) (by otype : Tm env _ (.bvar 11))) (by otype : Tm env _ (.bvar 10)))
        (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))
      onorm_c at ihD1; have ihD := ((((ihD1.mp hlek).mp hler).mp hlev).mp hsm).mp hac
      let kD' := sub (flevelT (instT (fst (div 7 (.bvar 14))) (.bvar 12) (.bvar 11)) (.bvar 10)) (lit 1)
      ohave habs : (liftT (lit 1) (liftT (.bvar 11) (.bvar 12) zero) zero =ₒ liftT (S (.bvar 11)) (.bvar 12) zero) :=
        liftT_liftT_absorb (by otype) (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
      ohave hsm_ext : (isLargeT (liftT (S (.bvar 11)) (.bvar 12) zero) (S (pair kD' (.bvar 10))) =ₒ zero) := by
        orw_ [← habs, isLargeT_lift1_zero, hsm]
      have ihB0 := Thm.allE ih (by otype : Tm env _ (snd (div 7 (.bvar 14)))); onorm_c at ihB0
      have ihB1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihB0.mp hlt_B)
        (by otype : Tm env _ (.bvar 12))) (STy (by otype : Tm env _ (.bvar 11))))
        (by otype : Tm env _ (S (pair kD' (.bvar 10)))))
        (by otype : Tm env _ (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 9))))))
        (by otype : Tm env _ (S (pair truePredCode (liftListT (lit 1) zero (.bvar 8))))))
        (by otype : Tm env _ (S (pair param0Code (.bvar 7))))) (STy (by otype : Tm env _ (.bvar 6)))
      onorm_c at ihB1
      ohave hlek' : (S (.bvar 11) ≤ₒ lenListT (S (pair (bvarE zero) (liftListT (lit 1) zero (.bvar 9))))) := by
        orw_ [lenListT_cons, lenListT_liftListT]; exact succ_le_succ (by otype) (by otype) hlek
      ohave hler' : (S (.bvar 11) ≤ₒ lenListT (S (pair truePredCode (liftListT (lit 1) zero (.bvar 8))))) := by
        orw_ [lenListT_cons, lenListT_liftListT]; exact succ_le_succ (by otype) (by otype) hler
      ohave hlev' : (S (.bvar 11) ≤ₒ lenListT (S (pair param0Code (.bvar 7)))) := by
        orw_ [lenListT_cons]; exact succ_le_succ (by otype) (by otype) hlev
      refine inst_src_pi ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ihD (((((ihB1.mp hlek').mp hler').mp hlev').mp hsm_ext).mp hac) <;> otype)
    (fun h6 => by
      olift_c hdiv; olift_c hlek; olift_c hler; olift_c hlev; olift_c hsm; olift_c hac; olift_c ih; onorm_c at h6 ⊢
      ohave heq : (.bvar 14 =ₒ projE (fst (div 7 (.bvar 14))) (fst (snd (div 7 (.bvar 14)))) (snd (snd (div 7 (.bvar 14))))) := by
        unfold projE tagT
        orw_ [h6, ← Obj.pair_fst_snd (by otype : Tm env _ (div 7 (.bvar 14))),
          ← Obj.pair_fst_snd (by otype : Tm env _ (snd (div 7 (.bvar 14))))] at hdiv; exact hdiv
      ohave hip : (instT (projE (fst (div 7 (.bvar 14))) (fst (snd (div 7 (.bvar 14)))) (snd (snd (div 7 (.bvar 14))))) (.bvar 12) (.bvar 11) =ₒ
          projE (fst (div 7 (.bvar 14))) (fst (snd (div 7 (.bvar 14)))) (instT (snd (snd (div 7 (.bvar 14)))) (.bvar 12) (.bvar 11))) := by
        unfold projE tagT; exact instT_proj (by otype) (by otype) (by otype) (by otype) (by otype)
      orw_ [heq, hip]
      have hlt_e := lt_of_le_of_lt (by otype) (by otype) (by otype : Tm env _ (.bvar 14))
        (le_trans (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (Obj.snd_le (by otype)))
        (tag7_sub_lt (by decide) (by decide) (by otype) h6)
      have ihe0 := Thm.allE ih (by otype : Tm env _ (snd (snd (div 7 (.bvar 14))))); onorm_c at ihe0
      have ihe1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (ihe0.mp hlt_e)
        (by otype : Tm env _ (.bvar 12))) (by otype : Tm env _ (.bvar 11))) (by otype : Tm env _ (.bvar 10)))
        (by otype : Tm env _ (.bvar 9))) (by otype : Tm env _ (.bvar 8))) (by otype : Tm env _ (.bvar 7))) (by otype : Tm env _ (.bvar 6))
      onorm_c at ihe1; have ihe := ((((ihe1.mp hlek).mp hler).mp hlev).mp hsm).mp hac
      ohave hfle : (flevelT (instT (snd (snd (div 7 (.bvar 14)))) (.bvar 12) (.bvar 11)) (.bvar 10) =ₒ
          flevelT (snd (snd (div 7 (.bvar 14)))) (insLvlT (flevelT (liftT (.bvar 11) (.bvar 12) zero) (.bvar 10)) (.bvar 11) (.bvar 10))) :=
        flevelT_inst_ins_at (by otype) (by otype) (by otype) (by otype)
      orw_ [krRzT_proj, krRzT_proj, stγ_pack, stγ_pack, hfle]
      have ihev := krLevelT_congr_krRzT (by otype) (by otype) (by otype) (by otype) ihe
      orw_ [ihev])

theorem krRzT_inst_zero {e a st : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hsm : Thm env Γ (isLargeT a (stγ st) =ₒ zero))
    (hac : Thm env Γ (AppCompatAll a)) :
    Thm env Γ (krRzT (instT e a zero) st =ₒ
      krRzT e (packSt (S (pair (flevelT a (stγ st)) (stγ st)))
        (S (pair (krT a st) (stK st))) (S (pair (rzT a st) (stR st)))
        (S (pair (krLevelT a st) (stV st))) (stSh st))) := by
  have hst_eq := packSt_eta hst
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
    (krRzT_inst_c (env := env)).weak0 he) ha) Obj.zeroTy) (by otype : Tm env Γ (stγ st)))
    (by otype : Tm env Γ (stK st))) (by otype : Tm env Γ (stR st))) (by otype : Tm env Γ (stV st))) (by otype : Tm env Γ (stSh st))
  onorm_c at s
  have hsm' : Thm env Γ (isLargeT (liftT zero a zero) (stγ st) =ₒ zero) := by
    orw_ [liftT_zero_n ha Obj.zeroTy]; exact hsm
  have hres := ((((s.mp (zero_le (by otype))).mp (zero_le (by otype))).mp (zero_le (by otype))).mp hsm').mp hac
  orw_ [liftT_zero_n ha Obj.zeroTy, ← hst_eq, insLvlT_zero, insExprT_zero, insExprT_zero, insExprT_zero] at hres
  exact hres

theorem krT_inst_zero_small {B D a st : VExpr}
    (hB : Tm env Γ B) (hD : Tm env Γ D) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hfl : Thm env Γ (flevelT a (stγ st) =ₒ sub (flevelT D (stγ st)) (lit 1)))
    (hle1 : Thm env Γ (sub (flevelT a (stγ st)) (lit 1) =ₒ zero))
    (hsm : Thm env Γ (isLargeT a (stγ st) =ₒ zero))
    (hac : Thm env Γ (AppCompatAll a))
    (hwf : Thm env Γ (∀ₒ v, instL1T (krT a st).lift v =ₒ (krT a st).lift)) :
    Thm env Γ (krT (instT B a zero) st =ₒ instT (krT B (extSt D st)) (krT a st) zero) := by
  have hst_eq := packSt_eta hst
  have h1 := krRzT_inst_zero hB ha hst hsm hac
  have h1k := krT_congr_krRzT (by otype) hst hB (by otype) h1
  have hr := rzT_eq_truePred_of_flevel_le1 ha hst hle1
  have hv := krLevelT_eq_param0_of_flevel_le1 ha hst hle1
  have h2 := instT0_krT_ext hB hD (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (stK st))
    (by otype : Tm env Γ (stR st)) (by otype : Tm env Γ (stV st)) (by otype : Tm env Γ (stSh st))
    (by otype : Tm env Γ (krT a st)) hwf
  orw_ [← hst_eq] at h2
  orw_ [h1k, hfl, hr, hv, ← h2]

theorem rzT_inst_zero_small {B D a st : VExpr}
    (hB : Tm env Γ B) (hD : Tm env Γ D) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hfl : Thm env Γ (flevelT a (stγ st) =ₒ sub (flevelT D (stγ st)) (lit 1)))
    (hle1 : Thm env Γ (sub (flevelT a (stγ st)) (lit 1) =ₒ zero))
    (hsm : Thm env Γ (isLargeT a (stγ st) =ₒ zero))
    (hac : Thm env Γ (AppCompatAll a))
    (hwf : Thm env Γ (∀ₒ v, instL1T (krT a st).lift v =ₒ (krT a st).lift)) :
    Thm env Γ (rzT (instT B a zero) st =ₒ instT (rzT B (extSt D st)) (krT a st) zero) := by
  have hst_eq := packSt_eta hst
  have h1 := krRzT_inst_zero hB ha hst hsm hac
  have h1r := rzT_congr_krRzT (by otype) hst hB (by otype) h1
  have hr := rzT_eq_truePred_of_flevel_le1 ha hst hle1
  have hv := krLevelT_eq_param0_of_flevel_le1 ha hst hle1
  have h2 := instT0_rzT_ext hB hD (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (stK st))
    (by otype : Tm env Γ (stR st)) (by otype : Tm env Γ (stV st)) (by otype : Tm env Γ (stSh st))
    (by otype : Tm env Γ (krT a st)) hwf
  orw_ [← hst_eq] at h2
  orw_ [h1r, hfl, hr, hv, ← h2]

theorem krLevelT_inst_zero_small {B D a st : VExpr}
    (hB : Tm env Γ B) (hD : Tm env Γ D) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hfl : Thm env Γ (flevelT a (stγ st) =ₒ sub (flevelT D (stγ st)) (lit 1)))
    (hle1 : Thm env Γ (sub (flevelT a (stγ st)) (lit 1) =ₒ zero))
    (hsm : Thm env Γ (isLargeT a (stγ st) =ₒ zero))
    (hac : Thm env Γ (AppCompatAll a))
    (hwf : Thm env Γ (∀ₒ v, instL1T (krT a st).lift v =ₒ (krT a st).lift)) :
    Thm env Γ (krLevelT (instT B a zero) st =ₒ krLevelT B (extSt D st)) := by
  have hst_eq := packSt_eta hst
  have h1 := krRzT_inst_zero hB ha hst hsm hac
  have h1v := krLevelT_congr_krRzT (by otype) hst hB (by otype) h1
  have hr := rzT_eq_truePred_of_flevel_le1 ha hst hle1
  have hv := krLevelT_eq_param0_of_flevel_le1 ha hst hle1
  have h2 := instT0_krLevelT_ext hB hD (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (stK st))
    (by otype : Tm env Γ (stR st)) (by otype : Tm env Γ (stV st)) (by otype : Tm env Γ (stSh st))
    (by otype : Tm env Γ (krT a st)) hwf
  orw_ [← hst_eq] at h2
  orw_ [h1v, hfl, hr, hv, h2]

end SourceInst

/-! ### Part 3: Closed exactness (`SmallExpr`, `instL1T_of_expr`, `krT_X0_eq`) -/

/-- Expression whose universe levels only mention `.param 0` (at most 1 universe param). -/
def ExprLevelsWF1 : VExpr → Prop
  | .bvar _ => True
  | .sort l => l.WF 1
  | .const _ ls => ∀ l ∈ ls, l.WF 1
  | .app f a => ExprLevelsWF1 f ∧ ExprLevelsWF1 a
  | .lam D b => ExprLevelsWF1 D ∧ ExprLevelsWF1 b
  | .forallE D B => ExprLevelsWF1 D ∧ ExprLevelsWF1 B
  | .proj _ _ e => ExprLevelsWF1 e

/-- Expressions with no `Type 0`-level sorts, no large binders (`flevel D ≤ 2`), no projections,
and closed under `γ`. -/
def SmallExpr : List Nat → VExpr → Prop
  | γ, .bvar i => i < γ.length ∧ γ.getD i 0 ≤ 1
  | _, .sort l => l.WF 0 ∧ l.eval [] = 0
  | _, .const c ls => ConstLevelsWF (.const c ls) ∧ (c == ``Nat.rec → ls = [.succ .zero]) ∧ (c ≠ ``Nat.rec → ls = [])
  | γ, .app f a => SmallExpr γ f ∧ SmallExpr γ a
  | γ, .lam D b => SmallExpr γ D ∧ SmallExpr ((Friedman.flevel γ D - 1) :: γ) b
  | γ, .forallE D B => SmallExpr γ D ∧ SmallExpr ((Friedman.flevel γ D - 1) :: γ) B
  | _, .proj _ _ _ => False

theorem SmallExpr.closedN : ∀ {γ : List Nat} {e : VExpr}, SmallExpr γ e → e.ClosedN γ.length
  | _, .bvar _, h => h.1
  | _, .sort _, _ => trivial
  | _, .const _ _, _ => trivial
  | _, .app _ _, ⟨hf, ha⟩ => ⟨hf.closedN, ha.closedN⟩
  | _, .lam _ _, ⟨hD, hb⟩ => ⟨hD.closedN, hb.closedN⟩
  | _, .forallE _ _, ⟨hD, hB⟩ => ⟨hD.closedN, hB.closedN⟩
  | _, .proj _ _ _, h => nomatch h

theorem SmallExpr.constLevelsWF : ∀ {γ : List Nat} {e : VExpr}, SmallExpr γ e → ConstLevelsWF e
  | _, .bvar _, _ => trivial
  | _, .sort _, h => h.1
  | _, .const _ _, h => h.1
  | _, .app _ _, ⟨hf, ha⟩ => ⟨hf.constLevelsWF, ha.constLevelsWF⟩
  | _, .lam _ _, ⟨hD, hb⟩ => ⟨hD.constLevelsWF, hb.constLevelsWF⟩
  | _, .forallE _ _, ⟨hD, hB⟩ => ⟨hD.constLevelsWF, hB.constLevelsWF⟩
  | _, .proj _ _ _, h => nomatch h

theorem SmallExpr.flevel_le2 : ∀ {γ : List Nat} {e : VExpr}, SmallExpr γ e → Friedman.flevel γ e ≤ 2
  | _, .bvar _, h => Nat.le_trans h.2 (by decide)
  | _, .sort l, ⟨_, hl0⟩ => by simp [Friedman.flevel, hl0]
  | _, .const c ls, ⟨hw, hrec, hnonrec⟩ => by
    simp only [Friedman.flevel]
    rcases hw with rfl | rfl | rfl | rfl | ⟨rfl, l, rfl, _⟩
    · have := hnonrec (by decide); subst this; decide
    · have := hnonrec (by decide); subst this; decide
    · have := hnonrec (by decide); subst this; decide
    · have := hnonrec (by decide); subst this; decide
    · have hls := hrec (by decide)
      cases hls; decide
  | _, .app _ _, ⟨hf, _⟩ => hf.flevel_le2
  | _, .lam _ _, ⟨_, hb⟩ => hb.flevel_le2
  | _, .forallE _ _, ⟨_, hB⟩ => hB.flevel_le2
  | _, .proj _ _ _, h => nomatch h

private theorem exprLevelsWF1_liftN : ∀ (e : VExpr), ExprLevelsWF1 e → ∀ n k, ExprLevelsWF1 (e.liftN n k)
  | .bvar _, _, _, _ => trivial
  | .sort _, h, _, _ => h
  | .const _ _, h, _, _ => h
  | .app f a, ⟨hf, ha⟩, n, k => ⟨exprLevelsWF1_liftN f hf n k, exprLevelsWF1_liftN a ha n k⟩
  | .lam D b, ⟨hD, hb⟩, n, k => ⟨exprLevelsWF1_liftN D hD n k, exprLevelsWF1_liftN b hb n (k + 1)⟩
  | .forallE D B, ⟨hD, hB⟩, n, k => ⟨exprLevelsWF1_liftN D hD n k, exprLevelsWF1_liftN B hB n (k + 1)⟩
  | .proj _ _ e, h, n, k => exprLevelsWF1_liftN e h n k

private theorem exprLevelsWF1_inst : ∀ (e : VExpr) {a : VExpr}, ExprLevelsWF1 e → ExprLevelsWF1 a → ∀ k, ExprLevelsWF1 (e.inst a k)
  | .bvar i, _, _, ha, k => by
    simp only [VExpr.inst, instVar]
    split
    · exact trivial
    · split
      · exact exprLevelsWF1_liftN _ ha k 0
      · exact trivial
  | .sort _, _, h, _, _ => h
  | .const _ _, _, h, _, _ => h
  | .app f b, _, ⟨hf, hb⟩, ha, k => ⟨exprLevelsWF1_inst f hf ha k, exprLevelsWF1_inst b hb ha k⟩
  | .lam D b, _, ⟨hD, hb⟩, ha, k => ⟨exprLevelsWF1_inst D hD ha k, exprLevelsWF1_inst b hb ha (k + 1)⟩
  | .forallE D B, _, ⟨hD, hB⟩, ha, k => ⟨exprLevelsWF1_inst D hD ha k, exprLevelsWF1_inst B hB ha (k + 1)⟩
  | .proj _ _ e, _, h, ha, k => exprLevelsWF1_inst e h ha k

private theorem exprLevelsWF1_of_wf : ∀ (e : VExpr), ExprLevelsWF e → ExprLevelsWF1 e
  | .bvar _, _ => trivial
  | .sort l, h => by
    have mono : ∀ {l : VLevel}, l.WF 0 → l.WF 1 := by
      intro l; induction l with
      | zero => intro _; trivial
      | succ l ih => exact ih
      | max a b iha ihb => intro ⟨ha, hb⟩; exact ⟨iha ha, ihb hb⟩
      | imax a b iha ihb => intro ⟨ha, hb⟩; exact ⟨iha ha, ihb hb⟩
      | param i => intro h; exact absurd h (Nat.not_lt_zero i)
    exact mono h
  | .const _ ls, h => fun l hl => by
    have mono : ∀ {l : VLevel}, l.WF 0 → l.WF 1 := by
      intro l; induction l with
      | zero => intro _; trivial
      | succ l ih => exact ih
      | max a b iha ihb => intro ⟨ha, hb⟩; exact ⟨iha ha, ihb hb⟩
      | imax a b iha ihb => intro ⟨ha, hb⟩; exact ⟨iha ha, ihb hb⟩
      | param i => intro h; exact absurd h (Nat.not_lt_zero i)
    exact mono (h l hl)
  | .app f a, ⟨hf, ha⟩ => ⟨exprLevelsWF1_of_wf f hf, exprLevelsWF1_of_wf a ha⟩
  | .lam D b, ⟨hD, hb⟩ => ⟨exprLevelsWF1_of_wf D hD, exprLevelsWF1_of_wf b hb⟩
  | .forallE D B, ⟨hD, hB⟩ => ⟨exprLevelsWF1_of_wf D hD, exprLevelsWF1_of_wf B hB⟩
  | .proj _ _ e, h => exprLevelsWF1_of_wf e h

private theorem krLevel_wf1 : ∀ (γ : List Nat) (e : VExpr), (Realize.krLevel γ e).WF 1
  | _, .bvar _ => Nat.zero_lt_one
  | _, .sort _ => ⟨trivial, trivial⟩
  | _, .const _ _ => trivial
  | γ, .app f _ => krLevel_wf1 γ f
  | γ, .lam D b => krLevel_wf1 ((Friedman.flevel γ D - 1) :: γ) b
  | γ, .forallE D B => by
    simp only [Realize.krLevel]
    refine ⟨?_, krLevel_wf1 _ B⟩
    split
    · trivial
    · exact krLevel_wf1 γ D
  | γ, .proj _ _ e => krLevel_wf1 γ e

private theorem exprLevelsWF1_subst {e : VExpr} (he : ExprLevelsWF1 e) :
    ∀ {σ : Subst}, (∀ i, ExprLevelsWF1 (σ i)) → ExprLevelsWF1 (e.subst σ) := by
  induction e with
  | bvar i => intro σ hσ; exact hσ i
  | sort _ => intros; exact he
  | const _ _ => intros; exact he
  | app _ _ i1 i2 => intro σ hσ; exact ⟨i1 he.1 hσ, i2 he.2 hσ⟩
  | lam _ _ i1 i2 | forallE _ _ i1 i2 =>
    intro σ hσ
    refine ⟨i1 he.1 hσ, i2 he.2 fun k => ?_⟩
    cases k with
    | zero => exact trivial
    | succ j => exact exprLevelsWF1_liftN _ (hσ j) 1 0
  | proj _ _ _ i1 => intro σ hσ; exact i1 he hσ

private theorem exprLevelsWF1_lit : ∀ n, ExprLevelsWF1 (lit n)
  | 0 => by simp [lit, Incomplete.zero, ExprLevelsWF1]
  | n + 1 => ⟨by simp [Incomplete.succ, ExprLevelsWF1], exprLevelsWF1_lit n⟩

private theorem exprLevelsWF1_appN {f : VExpr} {args : List VExpr}
    (hf : ExprLevelsWF1 f) (ha : ∀ a ∈ args, ExprLevelsWF1 a) : ExprLevelsWF1 (f.appN args) := by
  induction args generalizing f with
  | nil => exact hf
  | cons a as ih => exact ih ⟨hf, ha a (List.Mem.head _)⟩ (fun x hx => ha x (List.Mem.tail _ hx))

private theorem exprLevelsWF1_PR_tr : ∀ (f : PR), ExprLevelsWF1 (PR.tr f)
  | .zero => by simp [PR.tr, Incomplete.zero, ExprLevelsWF1]
  | .var _ => trivial
  | .succ f => ⟨by simp [Incomplete.succ, ExprLevelsWF1], exprLevelsWF1_PR_tr f⟩
  | .push h g => ⟨⟨by simp [nat, ExprLevelsWF1], exprLevelsWF1_PR_tr g⟩, exprLevelsWF1_PR_tr h⟩
  | .prec g h =>
    exprLevelsWF1_appN (by simp [ExprLevelsWF1, VLevel.WF]) (by
      intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨by simp [nat, ExprLevelsWF1], by simp [nat, ExprLevelsWF1]⟩
      · exact exprLevelsWF1_liftN _ (exprLevelsWF1_PR_tr g) 1 0
      · exact ⟨by simp [nat, ExprLevelsWF1], ⟨by simp [nat, ExprLevelsWF1], exprLevelsWF1_liftN _ (exprLevelsWF1_PR_tr h) 1 2⟩⟩
      · exact trivial)

private theorem exprLevelsWF1_ev {f : PR} {l : List VExpr} (hl : ∀ x ∈ l, ExprLevelsWF1 x) :
    ExprLevelsWF1 (ev f l) := by
  refine exprLevelsWF1_subst (exprLevelsWF1_PR_tr f) fun i => ?_
  unfold valS
  induction l generalizing i with
  | nil => simp [Incomplete.zero, ExprLevelsWF1]
  | cons x xs ih =>
    cases i with
    | zero => exact hl x (List.Mem.head _)
    | succ j => exact ih (fun y hy => hl y (List.Mem.tail _ hy)) j

private theorem exprLevelsWF1_fn (f : PR) : ExprLevelsWF1 (fn f) := by
  unfold fn fnBody
  refine ⟨by simp [nat, ExprLevelsWF1], ⟨by simp [nat, ExprLevelsWF1], exprLevelsWF1_subst (exprLevelsWF1_PR_tr f) fun i => ?_⟩⟩
  rcases i with _ | _ | i
  · exact trivial
  · exact trivial
  · exact exprLevelsWF1_liftN _ (exprLevelsWF1_liftN _ (exprLevelsWF1_lit 0) 1 0) 1 0

private theorem exprLevelsWF1_EqN {a b : VExpr} (ha : ExprLevelsWF1 a) (hb : ExprLevelsWF1 b) :
    ExprLevelsWF1 (a =ₒ b) := by
  unfold EqN
  exact ⟨by simp [predTy, nat, ExprLevelsWF1, VLevel.WF],
    ⟨⟨trivial, exprLevelsWF1_liftN _ ha 1 0⟩, ⟨trivial, exprLevelsWF1_liftN _ (exprLevelsWF1_liftN _ hb 1 0) 1 0⟩⟩⟩

private theorem exprLevelsWF1_imp {P Q : VExpr} (hP : ExprLevelsWF1 P) (hQ : ExprLevelsWF1 Q) :
    ExprLevelsWF1 (imp P Q) := ⟨hP, exprLevelsWF1_liftN _ hQ 1 0⟩

private theorem exprLevelsWF1_all {P : VExpr} (hP : ExprLevelsWF1 P) : ExprLevelsWF1 (all P) :=
  ⟨by simp [nat, ExprLevelsWF1], hP⟩

private theorem exprLevelsWF1_conj {P Q : VExpr} (hP : ExprLevelsWF1 P) (hQ : ExprLevelsWF1 Q) :
    ExprLevelsWF1 (conj P Q) :=
  ⟨by simp [ExprLevelsWF1, VLevel.WF], exprLevelsWF1_imp (exprLevelsWF1_imp (exprLevelsWF1_liftN _ hP 1 0)
    (exprLevelsWF1_imp (exprLevelsWF1_liftN _ hQ 1 0) trivial)) trivial⟩

private theorem exprLevelsWF1_ex {P : VExpr} (hP : ExprLevelsWF1 P) : ExprLevelsWF1 (ex P) :=
  ⟨by simp [ExprLevelsWF1, VLevel.WF], exprLevelsWF1_imp (exprLevelsWF1_all (exprLevelsWF1_imp (exprLevelsWF1_liftN _ hP 1 1) trivial)) trivial⟩

private theorem exprLevelsWF1_pair {a b : VExpr} (ha : ExprLevelsWF1 a) (hb : ExprLevelsWF1 b) :
    ExprLevelsWF1 (Obj.pair a b) := ⟨⟨exprLevelsWF1_fn _, hb⟩, ha⟩

private theorem exprLevelsWF1_EvalT {a b : VExpr} (ha : ExprLevelsWF1 a) (hb : ExprLevelsWF1 b) :
    ExprLevelsWF1 (EvalPR.EvalT a b) :=
  exprLevelsWF1_ex (exprLevelsWF1_EqN (exprLevelsWF1_ev fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact exprLevelsWF1_pair (exprLevelsWF1_liftN _ ha 1 0) (exprLevelsWF1_liftN _ hb 1 0)
    · exact trivial) (exprLevelsWF1_lit 0))

private theorem exprLevelsWF1_Ev {P e : VExpr} (hP : ExprLevelsWF1 P) (he : ExprLevelsWF1 e) :
    ExprLevelsWF1 (Ev P e) :=
  exprLevelsWF1_ex (exprLevelsWF1_conj (exprLevelsWF1_EvalT (exprLevelsWF1_liftN _ he 1 0) trivial)
    ⟨exprLevelsWF1_liftN _ hP 1 0, trivial⟩)

private theorem exprLevelsWF1_appT {a b : VExpr} (ha : ExprLevelsWF1 a) (hb : ExprLevelsWF1 b) :
    ExprLevelsWF1 (EvalPR.appT a b) := by
  have hrec2 : ∀ {z s : VExpr}, ExprLevelsWF1 z → ExprLevelsWF1 s → ExprLevelsWF1 (rec2 z s) := fun hz hs => by
    unfold rec2 natRec motive
    exact ⟨by simp [nat, ExprLevelsWF1], ⟨by simp [nat, ExprLevelsWF1],
      ⟨⟨⟨⟨by simp [ExprLevelsWF1, VLevel.WF], ⟨by simp [nat, ExprLevelsWF1], by simp [nat, ExprLevelsWF1]⟩⟩,
        exprLevelsWF1_liftN _ hz 1 0⟩,
        ⟨by simp [nat, ExprLevelsWF1], ⟨by simp [nat, ExprLevelsWF1], exprLevelsWF1_liftN _ hs 1 2⟩⟩⟩, trivial⟩⟩⟩
  have haddF : ExprLevelsWF1 addF := hrec2 trivial (by simp [S, Incomplete.succ, ExprLevelsWF1])
  have hmulF : ExprLevelsWF1 mulF := hrec2 (by simp [Incomplete.zero, ExprLevelsWF1]) ⟨⟨haddF, trivial⟩, trivial⟩
  unfold EvalPR.appT tagT add mul
  exact ⟨⟨haddF, ⟨⟨hmulF, exprLevelsWF1_lit 7⟩, exprLevelsWF1_pair ha hb⟩⟩, exprLevelsWF1_lit 3⟩

private theorem exprLevelsWF1_rzNat : ExprLevelsWF1 rzNat := by
  have hnum : ∀ n, ExprLevelsWF1 (numT n) := fun n => exprLevelsWF1_ev (fun _ h => nomatch h)
  have happ2 : ∀ {f a b : VExpr}, ExprLevelsWF1 f → ExprLevelsWF1 a → ExprLevelsWF1 b → ExprLevelsWF1 (app2 f a b) :=
    fun hf ha hb => ⟨⟨hf, ha⟩, hb⟩
  have hrel : ExprLevelsWF1 relTy := by simp [relTy, predTy, nat, ExprLevelsWF1, VLevel.WF]
  have hstep : ExprLevelsWF1 rzNatStep :=
    exprLevelsWF1_all (exprLevelsWF1_all (exprLevelsWF1_imp
      (exprLevelsWF1_ex (exprLevelsWF1_conj (exprLevelsWF1_EvalT trivial trivial) (happ2 trivial trivial trivial)))
      (happ2 trivial ⟨by simp [Incomplete.succ, ExprLevelsWF1], trivial⟩ (exprLevelsWF1_appT (hnum EvalPR.succCode) trivial))))
  exact ⟨by simp [nat, ExprLevelsWF1], ⟨by simp [nat, ExprLevelsWF1], ⟨hrel,
    exprLevelsWF1_imp (happ2 trivial (by simp [Incomplete.zero, ExprLevelsWF1]) (hnum EvalPR.zeroCode))
      (exprLevelsWF1_imp hstep (happ2 trivial trivial trivial))⟩⟩⟩

private theorem exprLevelsWF1_instL : ∀ {e : VExpr} {v : VLevel}, ExprLevelsWF1 e → v.WF 1 → ExprLevelsWF1 (e.instL [v]) := by
  have lvl : ∀ {l v : VLevel}, l.WF 1 → v.WF 1 → (l.inst [v]).WF 1 := by
    intro l v hl hv
    induction l with
    | zero => trivial
    | succ l ih => exact ih hl
    | max a b iha ihb => exact ⟨iha hl.1, ihb hl.2⟩
    | imax a b iha ihb => exact ⟨iha hl.1, ihb hl.2⟩
    | param i =>
      cases i with
      | zero => simpa [VLevel.inst] using hv
      | succ j => simp only [VLevel.WF] at hl; omega
  intro e v he hv
  induction e with
  | bvar _ => trivial
  | sort l => exact lvl he hv
  | const c ls =>
    intro l' hl'
    simp only [List.mem_map] at hl'
    rcases hl' with ⟨l, hl, rfl⟩
    exact lvl (he l hl) hv
  | app _ _ i1 i2 => exact ⟨i1 he.1, i2 he.2⟩
  | lam _ _ i1 i2 | forallE _ _ i1 i2 => exact ⟨i1 he.1, i2 he.2⟩
  | proj _ _ _ i1 => exact i1 he

private theorem allTruePred_ext {σ : List VExpr} (hσ : ∀ i, σ.getD i truePred = truePred) :
    ∀ i, (truePred :: Realize.liftList 1 0 σ).getD i truePred = truePred
  | 0 => rfl
  | j + 1 => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, Realize.liftList, List.getElem?_map]
    cases h : σ[j]? with
    | none => rfl
    | some x =>
      have hx := hσ j
      simp only [List.getD_eq_getElem?_getD, h, Option.getD_some] at hx
      subst hx; exact truePred_liftN

private theorem kr_rz_wf1_and_ne_sentinel :
    ∀ (e : VExpr) (γ : List Nat) (σ : List VExpr), SmallExpr γ e → (∀ i, σ.getD i truePred = truePred) →
      ExprLevelsWF1 (Realize.kr γ σ e) ∧ ExprLevelsWF1 (Realize.rz γ σ e) ∧
      (∀ b, Realize.kr γ σ e ≠ .lam (.const .anonymous []) b) ∧
      (∀ b, Realize.rz γ σ e ≠ .lam (.const .anonymous []) b) := by
  have htrueI : ExprLevelsWF1 trueI := by simp [trueI, ExprLevelsWF1, VLevel.WF]
  have htrueS : ExprLevelsWF1 trueS := by simp [trueS, ExprLevelsWF1, VLevel.WF]
  have hpred : ExprLevelsWF1 predTy := by simp [predTy, nat, ExprLevelsWF1, VLevel.WF]
  have htrueP : ExprLevelsWF1 truePred := ⟨by simp [nat, ExprLevelsWF1], htrueS⟩
  have htrueS_ne : trueS ≠ .const .anonymous [] := by decide
  have hnat_ne : nat ≠ .const .anonymous [] := by decide
  have hpred_ne : predTy ≠ .const .anonymous [] := by decide
  intro e
  induction e with
  | bvar i =>
    intro γ σ _ hσ
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [kr_bvar]; split <;> [exact htrueI; exact trivial]
    · rw [rz_bvar, hσ i]; exact htrueP
    · intro b; rw [kr_bvar]; split
      · simp [trueI]
      · exact VExpr.noConfusion
    · intro b; rw [rz_bvar, hσ i]; simp [truePred, nat]
  | sort l =>
    intro γ σ ⟨_, hl0⟩ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [kr_sort, hl0]; exact hpred
    · rw [rz_sort]; exact ⟨hpred, htrueP⟩
    · intro b; rw [kr_sort, hl0]; simp [predTy]
    · intro b; rw [rz_sort]; intro h; exact hpred_ne (VExpr.lam.inj h).1
  | const c ls =>
    intro γ σ ⟨hw, _, hnonrec⟩ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [kr_const]
      split
      · exact htrueI
      · split
        · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact Nat.zero_lt_one
        · intro l hl
          rcases hw with rfl | rfl | rfl | rfl | ⟨rfl, l0, rfl, hlw⟩
          · rw [hnonrec (by decide)] at hl; exact nomatch hl
          · rw [hnonrec (by decide)] at hl; exact nomatch hl
          · rw [hnonrec (by decide)] at hl; exact nomatch hl
          · rw [hnonrec (by decide)] at hl; exact nomatch hl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl
            exact exprLevelsWF1_of_wf (.sort l) hlw
    · rw [rz_const]; split <;> [exact exprLevelsWF1_rzNat; exact htrueP]
    · intro b; rw [kr_const]; split
      · simp [trueI]
      · split <;> exact VExpr.noConfusion
    · intro b; rw [rz_const]; split
      · simp [rzNat, nat]
      · simp [truePred, nat]
  | app f a ihf iha =>
    intro γ σ ⟨hf, ha⟩ hσ
    have ⟨hfk, hfr, _, _⟩ := ihf γ σ hf hσ
    have ⟨hak, _, _, _⟩ := iha γ σ ha hσ
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [kr_app]; split
      · exact htrueI
      · split
        · exact ⟨exprLevelsWF1_instL hfk (krLevel_wf1 γ a), hak⟩
        · exact ⟨hfk, hak⟩
    · rw [rz_app]; exact ⟨hfr, hak⟩
    · intro b; rw [kr_app]; split
      · simp [trueI]
      · split <;> exact VExpr.noConfusion
    · intro b; rw [rz_app]; exact VExpr.noConfusion
  | lam D b ihD ihb =>
    intro γ σ ⟨hD, hb⟩ hσ
    have ⟨hDk, _, _, _⟩ := ihD γ σ hD hσ
    have ⟨hbk, hbr, _, _⟩ := ihb _ _ hb (allTruePred_ext hσ)
    have hD_ne : Realize.kr γ σ D ≠ .const .anonymous [] := by
      cases D with
      | bvar i => rw [kr_bvar]; split <;> simp [trueI]
      | sort l => rw [kr_sort]; split <;> simp [predTy]
      | const c ls =>
        rw [kr_const]
        rcases hD.1 with rfl | rfl | rfl | rfl | ⟨rfl, l0, rfl, _⟩
        · simp [Friedman.flevel]
        · simp [Friedman.flevel]
        · simp [Friedman.flevel]
        · simp [Friedman.flevel, trueI, dneName]
        · simp only [Friedman.flevel, trueI, beq_self_eq_true, ↓reduceIte,
            show (``Nat.rec == ``Nat) = false from rfl,
            show (``Nat.rec == ``Nat.zero) = false from rfl,
            show (``Nat.rec == ``Nat.succ) = false from rfl, Bool.false_eq_true]
          split <;> (intro h; cases h)
      | app _ _ => rw [kr_app]; split <;> [simp [trueI]; (split <;> exact VExpr.noConfusion)]
      | lam _ _ => rw [kr_lam]; dsimp only; split <;> [simp [trueI]; exact VExpr.noConfusion]
      | forallE _ _ =>
        rw [kr_forallE]; dsimp only
        split
        · simp [trueI]
        · split
          · split <;> exact VExpr.noConfusion
          · exact VExpr.noConfusion
      | proj _ _ _ => exact nomatch hD
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [kr_lam]; dsimp only; split
      · exact htrueI
      · refine ⟨?_, hbk⟩; split <;> [exact htrueS; exact hDk]
    · rw [rz_lam]; dsimp only
      refine ⟨?_, hbr⟩; split <;> [exact htrueS; exact hDk]
    · intro b'; rw [kr_lam]; dsimp only; split
      · simp [trueI]
      · intro h; have hd := (VExpr.lam.inj h).1; split at hd <;> [exact htrueS_ne hd; exact hD_ne hd]
    · intro b'; rw [rz_lam]; dsimp only
      intro h; have hd := (VExpr.lam.inj h).1; split at hd <;> [exact htrueS_ne hd; exact hD_ne hd]
  | forallE D B ihD ihB =>
    intro γ σ ⟨hD, hB⟩ hσ
    have ⟨hDk, hDr, _, _⟩ := ihD γ σ hD hσ
    have ⟨hBk, hBr, _, _⟩ := ihB _ _ hB (allTruePred_ext hσ)
    have hDle : Friedman.flevel γ D ≤ 2 := hD.flevel_le2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [kr_forallE]; dsimp only
      split
      · exact htrueI
      · split
        · split
          · rename_i hle
            have hk0 : Friedman.flevel γ D - 1 = 0 := by omega
            rw [hk0] at hBk
            exact ⟨by simp [nat, ExprLevelsWF1], exprLevelsWF1_all (exprLevelsWF1_imp
              (exprLevelsWF1_Ev (exprLevelsWF1_liftN _ (exprLevelsWF1_liftN _ hDk 1 0) 1 0) trivial)
              (exprLevelsWF1_Ev (exprLevelsWF1_liftN _ (exprLevelsWF1_liftN _ (exprLevelsWF1_inst _ hBk htrueI 0) 1 0) 1 0)
                (exprLevelsWF1_appT trivial trivial)))⟩
          · rename_i hgt
            have hk1 : Friedman.flevel γ D - 1 = 1 := by omega
            rw [hk1] at hBk
            exact ⟨by simp [nat, ExprLevelsWF1], ⟨exprLevelsWF1_liftN _ hDk 1 0, exprLevelsWF1_all (exprLevelsWF1_imp
              (exprLevelsWF1_Ev ⟨exprLevelsWF1_liftN _ (exprLevelsWF1_liftN _ (exprLevelsWF1_liftN _ hDr 1 0) 1 0) 1 0, trivial⟩ trivial)
              (exprLevelsWF1_Ev (exprLevelsWF1_liftN _ (exprLevelsWF1_liftN _ hBk 1 1) 1 0)
                (exprLevelsWF1_appT trivial trivial)))⟩⟩
        · refine ⟨?_, hBk⟩; split <;> [exact htrueS; exact hDk]
    · rw [rz_forallE]
      split
      · rename_i hle
        have hk0 : Friedman.flevel γ D - 1 = 0 := by omega
        rw [hk0] at hBk hBr
        exact ⟨⟨htrueS, hBk⟩, ⟨by simp [nat, ExprLevelsWF1], exprLevelsWF1_all (exprLevelsWF1_imp
          (exprLevelsWF1_Ev (exprLevelsWF1_liftN _ (exprLevelsWF1_liftN _ (exprLevelsWF1_liftN _ hDk 1 0) 1 0) 1 0) trivial)
          (exprLevelsWF1_Ev ⟨exprLevelsWF1_liftN _ (exprLevelsWF1_liftN _ (exprLevelsWF1_liftN _ (exprLevelsWF1_inst _ hBr htrueI 0) 1 0) 1 0) 1 0, ⟨trivial, htrueI⟩⟩
            (exprLevelsWF1_appT trivial trivial)))⟩⟩
      · rename_i hgt
        have hk1 : Friedman.flevel γ D - 1 = 1 := by omega
        rw [hk1] at hBk hBr
        exact ⟨⟨hDk, hBk⟩, ⟨by simp [nat, ExprLevelsWF1], ⟨exprLevelsWF1_liftN _ (exprLevelsWF1_liftN _ hDk 1 0) 1 0, exprLevelsWF1_all (exprLevelsWF1_imp
          (exprLevelsWF1_Ev ⟨exprLevelsWF1_liftN _ (exprLevelsWF1_liftN _ (exprLevelsWF1_liftN _ (exprLevelsWF1_liftN _ hDr 1 0) 1 0) 1 0) 1 0, trivial⟩ trivial)
          (exprLevelsWF1_Ev ⟨exprLevelsWF1_liftN _ (exprLevelsWF1_liftN _ hBr 2 1) 1 0, ⟨trivial, trivial⟩⟩
            (exprLevelsWF1_appT trivial trivial)))⟩⟩⟩
    · intro b'; rw [kr_forallE]; dsimp only; split
      · simp [trueI]
      · split
        · split <;> (intro h; exact hnat_ne (VExpr.lam.inj h).1)
        · exact VExpr.noConfusion
    · intro b'; rw [rz_forallE]; split <;> (intro h; exact VExpr.noConfusion (VExpr.lam.inj h).1)
  | proj _ _ _ => intro _ _ h; exact nomatch h

section Exactness
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

private theorem lit_mul_nat (a : Nat) : ∀ b : Nat, Thm env Γ (mul (lit a) (lit b) =ₒ lit (a * b))
  | 0 => by rw [Nat.mul_zero, lit_zero]; exact mul_zero (litTy a)
  | b + 1 => by
    rw [Nat.mul_succ, lit_eq_succ (j := b)]
    orw_ [mul_succ, lit_mul_nat a b, add_lit (a * b) a]

private theorem numT_tag4 (t x : Nat) : Thm env Γ (numT (4 * x + t) =ₒ tagT 4 t (numT x)) := by
  unfold tagT
  orw_ [numT_lit, numT_lit, lit_mul_nat 4 x, add_lit (4 * x) t]

theorem instL1LvlT_of_level : ∀ {l : VLevel}, l.WF 1 → ∀ (v : VLevel),
    Thm env Γ (instL1LvlT (numT (encLevel l)) (numT (encLevel v)) =ₒ numT (encLevel (l.inst [v])))
  | .zero, _, _ => by
    simp only [encLevel, VLevel.inst]
    have h0 := numT_lit (env := env) (Γ := Γ) 0; rw [lit_zero] at h0
    orw_ [h0, instL1LvlT_zero]
  | .succ l, hl, v => by
    have h1 : encLevel (.succ l) = 4 * encLevel l + 1 := rfl
    simp only [VLevel.inst]
    have htag : Thm env Γ (numT (encLevel (.succ l)) =ₒ tagT 4 1 (numT (encLevel l))) := by
      rw [h1]; exact numT_tag4 1 (encLevel l)
    have htagR : Thm env Γ (numT (encLevel (.succ (l.inst [v]))) =ₒ tagT 4 1 (numT (encLevel (l.inst [v])))) :=
      numT_tag4 1 (encLevel (l.inst [v]))
    have ih := instL1LvlT_of_level (l := l) hl v
    orw_ [htag, htagR, instL1LvlT_succ]
    unfold numT at ih; orw_ [ih]
  | .max a b, ⟨ha, hb⟩, v => by
    have h1 : encLevel (.max a b) = 4 * PR.pair (encLevel a) (encLevel b) + 2 := rfl
    have h2 : encLevel (.max (a.inst [v]) (b.inst [v])) = 4 * PR.pair (encLevel (a.inst [v])) (encLevel (b.inst [v])) + 2 := rfl
    simp only [VLevel.inst]
    have htag : Thm env Γ (numT (encLevel (.max a b)) =ₒ tagT 4 2 (Obj.pair (numT (encLevel a)) (numT (encLevel b)))) := by
      rw [h1]; orw_ [numT_tag4 2 _, Obj.numT_pair]
    have htagR : Thm env Γ (numT (encLevel (.max (a.inst [v]) (b.inst [v]))) =ₒ
        tagT 4 2 (Obj.pair (numT (encLevel (a.inst [v]))) (numT (encLevel (b.inst [v]))))) := by
      rw [h2]; orw_ [numT_tag4 2 _, Obj.numT_pair]
    have iha := instL1LvlT_of_level ha v
    have ihb := instL1LvlT_of_level hb v
    orw_ [htag, htagR, instL1LvlT_max]
    unfold numT at iha ihb; orw_ [iha, ihb]
  | .imax a b, ⟨ha, hb⟩, v => by
    have h1 : encLevel (.imax a b) = 4 * PR.pair (encLevel a) (encLevel b) + 3 := rfl
    have h2 : encLevel (.imax (a.inst [v]) (b.inst [v])) = 4 * PR.pair (encLevel (a.inst [v])) (encLevel (b.inst [v])) + 3 := rfl
    simp only [VLevel.inst]
    have htag : Thm env Γ (numT (encLevel (.imax a b)) =ₒ imaxLT (numT (encLevel a)) (numT (encLevel b))) := by
      unfold imaxLT; rw [h1]; orw_ [numT_tag4 3 _, Obj.numT_pair]
    have htagR : Thm env Γ (numT (encLevel (.imax (a.inst [v]) (b.inst [v]))) =ₒ
        imaxLT (numT (encLevel (a.inst [v]))) (numT (encLevel (b.inst [v])))) := by
      unfold imaxLT; rw [h2]; orw_ [numT_tag4 3 _, Obj.numT_pair]
    have iha := instL1LvlT_of_level ha v
    have ihb := instL1LvlT_of_level hb v
    orw_ [htag, htagR, instL1LvlT_imax]
    unfold numT at iha ihb; orw_ [iha, ihb]
  | .param 0, _, v => by
    have h1 : encLevel (.param 0) = 4 := rfl
    simp only [VLevel.inst, List.getOr_cons_zero]
    rw [h1]; have h4 := numT_lit (env := env) (Γ := Γ) 4
    have hp : lit 4 = param0Code := rfl
    rw [hp] at h4; orw_ [h4, instL1LvlT_param0]
  | .param (i + 1), h, _ => by simp only [VLevel.WF] at h; omega

theorem instL1LsT_of_levels : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF 1) → ∀ (v : VLevel),
    Thm env Γ (instL1LsT (numT (encList encLevel ls)) (numT (encLevel v)) =ₒ numT (encList encLevel (ls.map (·.inst [v]))))
  | [], _, _ => by
    simp only [List.map_nil]
    orw_ [numT_encList_nil encLevel, instL1LsT_zero]
  | l :: ls, h, v => by
    simp only [List.map_cons]
    orw_ [numT_encList_cons encLevel l ls, numT_encList_cons encLevel (l.inst [v]) (ls.map (·.inst [v])),
      instL1LsT_cons, instL1LvlT_of_level (h l (List.Mem.head _)) v,
      instL1LsT_of_levels (fun x hx => h x (List.Mem.tail _ hx)) v]

theorem instL1T_of_expr : ∀ {e : VExpr}, ExprLevelsWF1 e → ∀ (v : VLevel),
    Thm env Γ (instL1T (numT (encExpr e)) (numT (encLevel v)) =ₒ numT (encExpr (e.instL [v])))
  | .bvar i, _, v => by
    simp only [VExpr.instL]
    have h := instL1T_bvar (env := env) (Γ := Γ) (by otype : Tm env Γ (numT i)) (by otype : Tm env Γ (numT (encLevel v)))
    unfold bvarE tagT at h; rw [lit_zero] at h; orw_ [add_zero] at h
    orw_ [numT_enc_bvar_mul i, h]
  | .sort l, hl, v => by
    simp only [VExpr.instL]
    have h := instL1T_sort (env := env) (Γ := Γ) (by otype : Tm env Γ (numT (encLevel l))) (by otype : Tm env Γ (numT (encLevel v)))
    unfold sortE at h
    have ih := instL1LvlT_of_level (env := env) (Γ := Γ) hl v
    orw_ [numT_enc_sort l, numT_enc_sort (l.inst [v]), h]
    unfold numT at ih; orw_ [ih]
  | .const c ls, hls, v => by
    simp only [VExpr.instL]
    have h := instL1T_const (env := env) (Γ := Γ) (by otype : Tm env Γ (numT (encName c)))
      (by otype : Tm env Γ (numT (encList encLevel ls))) (by otype : Tm env Γ (numT (encLevel v)))
    unfold constE at h
    have ih := instL1LsT_of_levels (env := env) (Γ := Γ) hls v
    orw_ [numT_enc_const c ls, numT_enc_const c (ls.map (·.inst [v])), h]
    unfold numT at ih; orw_ [ih]
  | .app f a, ⟨hf, ha⟩, v => by
    simp only [VExpr.instL]
    have h := instL1T_app (env := env) (Γ := Γ) (by otype : Tm env Γ (numT (encExpr f)))
      (by otype : Tm env Γ (numT (encExpr a))) (by otype : Tm env Γ (numT (encLevel v)))
    unfold appE at h
    have ihf := instL1T_of_expr hf v
    have iha := instL1T_of_expr ha v
    orw_ [numT_enc_app f a, numT_enc_app (f.instL [v]) (a.instL [v]), h]
    unfold numT at ihf iha; orw_ [ihf, iha]
  | .lam D b, ⟨hD, hb⟩, v => by
    simp only [VExpr.instL]
    have h := instL1T_lam (env := env) (Γ := Γ) (by otype : Tm env Γ (numT (encExpr D)))
      (by otype : Tm env Γ (numT (encExpr b))) (by otype : Tm env Γ (numT (encLevel v)))
    unfold lamE at h
    have ihD := instL1T_of_expr hD v
    have ihb := instL1T_of_expr hb v
    orw_ [numT_enc_lam D b, numT_enc_lam (D.instL [v]) (b.instL [v]), h]
    unfold numT at ihD ihb; orw_ [ihD, ihb]
  | .forallE D B, ⟨hD, hB⟩, v => by
    simp only [VExpr.instL]
    have h := instL1T_pi (env := env) (Γ := Γ) (by otype : Tm env Γ (numT (encExpr D)))
      (by otype : Tm env Γ (numT (encExpr B))) (by otype : Tm env Γ (numT (encLevel v)))
    unfold piE at h
    have ihD := instL1T_of_expr hD v
    have ihB := instL1T_of_expr hB v
    orw_ [numT_enc_forallE D B, numT_enc_forallE (D.instL [v]) (B.instL [v]), h]
    unfold numT at ihD ihB; orw_ [ihD, ihB]
  | .proj s i e, he, v => by
    simp only [VExpr.instL]
    have h := instL1T_proj (env := env) (Γ := Γ) (by otype : Tm env Γ (numT (encName s))) (by otype : Tm env Γ (numT i))
      (by otype : Tm env Γ (numT (encExpr e))) (by otype : Tm env Γ (numT (encLevel v)))
    unfold projE at h
    have ihe := instL1T_of_expr (e := e) he v
    orw_ [numT_enc_proj s i e, numT_enc_proj s i (e.instL [v]), h]
    unfold numT at ihe; orw_ [ihe]

private theorem isLargeT_of_smallExpr :
    ∀ {e : VExpr} {γ : List Nat}, SmallExpr γ e →
      Thm env Γ (isLargeT (numT (encExpr e)) (consLits γ zero) =ₒ zero)
  | .bvar i, γ, _ => by orw_ [numT_enc_bvar_mul i, isLargeT_bvar_mul]
  | .sort l, γ, ⟨hw, hl0⟩ => by
    have hs := isLargeT_sort (by otype : Tm env Γ (numT (encLevel l))) (by otype : Tm env Γ (consLits γ zero))
    unfold sortE at hs
    have hlv := levT_numT_encLevel (env := env) (Γ := Γ) hw; rw [hl0] at hlv
    orw_ [numT_enc_sort l, hs, hlv, lit_sub 1 1, ifzT_zero]
  | .const c ls, γ, _ => by
    have hc := isLargeT_const (by otype : Tm env Γ (numT (encName c))) (by otype : Tm env Γ (numT (encList encLevel ls))) (by otype : Tm env Γ (consLits γ zero))
    unfold constE at hc; orw_ [numT_enc_const c ls, hc]
  | .app f a, γ, _ => by
    have ha := isLargeT_app (by otype : Tm env Γ (numT (encExpr f))) (by otype : Tm env Γ (numT (encExpr a))) (by otype : Tm env Γ (consLits γ zero))
    unfold appE at ha; orw_ [numT_enc_app f a, ha]
  | .lam D b, γ, _ => by
    have hl := isLargeT_lam (by otype : Tm env Γ (numT (encExpr D))) (by otype : Tm env Γ (numT (encExpr b))) (by otype : Tm env Γ (consLits γ zero))
    unfold lamE at hl; orw_ [numT_enc_lam D b, hl]
  | .forallE D B, γ, ⟨hD, hB⟩ => by
    have hflD := flevelT_of_expr D γ hD.closedN hD.constLevelsWF Obj.zeroTy (env := env) (Γ := Γ)
    have ihD := isLargeT_of_smallExpr hD
    have ihB := isLargeT_of_smallExpr hB
    simp only [consLits] at ihB
    have hp := isLargeT_pi (by otype : Tm env Γ (numT (encExpr D))) (by otype : Tm env Γ (numT (encExpr B))) (by otype : Tm env Γ (consLits γ zero))
    unfold piE at hp
    orw_ [numT_enc_forallE D B, hp, hflD, lit_sub (Friedman.flevel γ D) 1, ihD, ifzT_zero, ihB]
    refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT (numT (encExpr B)) (S (pair (lit (Friedman.flevel γ D - 1)) (consLits γ zero)))) (lit 1))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero]
    · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]
  | .proj _ _ _, _, h => nomatch h

structure IdSt (env : Typing) [ObjEnv env] (Γ : List VExpr) (γ : List Nat) (st : VExpr) : Prop where
  stT : Tm env Γ st
  hγ : Thm env Γ (stγ st =ₒ consLits γ zero)
  hK : ∀ i, i < γ.length → Thm env Γ (nthBvarT (lit i) (stK st) (stSh st) =ₒ bvarE (lit i))
  hR : ∀ i, i < γ.length → Thm env Γ (nthExprT (lit i) (stR st) truePredCode =ₒ truePredCode)
  hV : ∀ i, i < γ.length → Thm env Γ (nthExprT (lit i) (stV st) param0Code =ₒ param0Code)

private theorem IdSt.zero_nil : IdSt env Γ [] zero :=
  { stT := Obj.zeroTy
    hγ := by unfold stγ consLits; exact le_zero_eq (by otype) (Obj.fst_le Obj.zeroTy)
    hK := fun _ h => nomatch h
    hR := fun _ h => nomatch h
    hV := fun _ h => nomatch h }

private theorem IdSt.ext {γ : List Nat} {st : VExpr} {D : VExpr} (hst : IdSt env Γ γ st) (hD : SmallExpr γ D) :
    IdSt env Γ ((Friedman.flevel γ D - 1) :: γ) (extSt (numT (encExpr D)) st) := by
  have _ := hst.stT
  have hst_eq := packSt_eta hst.stT
  have hflD : Thm env Γ (flevelT (numT (encExpr D)) (stγ st) =ₒ lit (Friedman.flevel γ D)) := by
    orw_ [hst.hγ]; exact flevelT_of_expr D γ hD.closedN hD.constLevelsWF Obj.zeroTy
  refine
    { stT := by otype
      hγ := by
        simp only [consLits]
        orw_ [hst_eq, extSt_pack, stγ_pack, hflD, lit_sub (Friedman.flevel γ D) 1, hst.hγ]
      hK := fun i hi => by
        cases i with
        | zero =>
          rw [lit_zero]
          orw_ [hst_eq, extSt_pack, stK_pack, stSh_pack, nthBvarT_zero_cons]
        | succ j =>
          have hj : j < γ.length := Nat.lt_of_succ_lt_succ hi
          rw [lit_eq_succ (j := j)]
          have hlift := liftT1_nthBvarT_ge (litTy j) (by otype : Tm env Γ (stK st)) (by otype : Tm env Γ (stSh st)) Obj.zeroTy (zero_le (by otype))
          have hbv : Thm env Γ (liftT (lit 1) (bvarE (lit j)) zero =ₒ bvarE (S (lit j))) := by
            orw_ [liftT_bvarE_ge (litTy 1) (litTy j) Obj.zeroTy (zero_le (litTy j)), add_comm (litTy 1) (litTy j), add_lit_one]
          orw_ [hst_eq, extSt_pack, stK_pack, stSh_pack, nthBvarT_succ_cons, ← hlift, hst.hK j hj, hbv]
      hR := fun i hi => by
        cases i with
        | zero =>
          rw [lit_zero]; orw_ [hst_eq, extSt_pack, stR_pack, nthExprT_zero_cons]
        | succ j =>
          have hj : j < γ.length := Nat.lt_of_succ_lt_succ hi
          rw [lit_eq_succ (j := j)]
          have hlift := nthExprT_liftListT (litTy j) (by otype : Tm env Γ (stR st)) (litTy 1) Obj.zeroTy truePredCodeTy
          have htp : Thm env Γ (liftT (lit 1) truePredCode zero =ₒ truePredCode) := by
            unfold truePredCode
            exact liftT_closed_expr truePred 0 (by simp [truePred, nat, trueS, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)
          orw_ [htp] at hlift
          orw_ [hst_eq, extSt_pack, stR_pack, nthExprT_succ_cons, hlift, hst.hR j hj, htp]
      hV := fun i hi => by
        cases i with
        | zero =>
          rw [lit_zero]; orw_ [hst_eq, extSt_pack, stV_pack, nthExprT_zero_cons]
        | succ j =>
          have hj : j < γ.length := Nat.lt_of_succ_lt_succ hi
          rw [lit_eq_succ (j := j)]
          orw_ [hst_eq, extSt_pack, stV_pack, nthExprT_succ_cons, hst.hV j hj] }

private theorem bvarE_lit_eq_numT (i : Nat) :
    Thm env Γ (bvarE (lit i) =ₒ numT (encExpr (.bvar i))) := by
  unfold bvarE tagT; rw [lit_zero]; orw_ [numT_enc_bvar_mul i, numT_lit i, add_zero]

private theorem bvarE_zero_eq_numT :
    Thm env Γ (bvarE zero =ₒ numT (encExpr (.bvar 0))) := by
  simpa only [lit_zero] using bvarE_lit_eq_numT (env := env) (Γ := Γ) 0

private theorem krPiPropSmallT_numT (kD kB : VExpr) :
    Thm env Γ (krPiPropSmallT (numT (encExpr kD)) (numT (encExpr kB)) =ₒ
      numT (encExpr (.lam nat (all (imp (Ev kD.lift.lift (.bvar 0))
        (Ev (kB.inst trueI 0).lift.lift (EvalPR.appT (.bvar 1) (.bvar 0)))))))) := by
  unfold krPiPropSmallT allE impE natCode lamE piE
  have h1 : kD.lift.lift = kD.liftN 2 0 := by simp [VExpr.lift, VExpr.liftN_liftN]
  have h2 : (kB.inst trueI 0).lift.lift = (kB.inst trueI 0).liftN 2 0 := by simp [VExpr.lift, VExpr.liftN_liftN]
  have hb0 := bvarE_zero_eq_numT (env := env) (Γ := Γ)
  have hb1 := bvarE_lit_eq_numT (env := env) (Γ := Γ) 1
  have hl_kD : Thm env Γ (liftT (lit 2) (numT (encExpr kD)) zero =ₒ numT (encExpr kD.lift.lift)) := by
    rw [h1]; simpa only [lit_zero] using liftT_numT (env := env) (Γ := Γ) 2 0 kD
  have hi_kB : Thm env Γ (instT (numT (encExpr kB)) trueIT zero =ₒ numT (encExpr (kB.inst trueI 0))) :=
    instT_numT0 kB trueI
  have hl_kB : Thm env Γ (liftT (lit 2) (numT (encExpr (kB.inst trueI 0))) zero =ₒ numT (encExpr (kB.inst trueI 0).lift.lift)) := by
    rw [h2]; simpa only [lit_zero] using liftT_numT (env := env) (Γ := Γ) 2 0 (kB.inst trueI 0)
  orw_ [hl_kD, hi_kB, hl_kB, hb0, hb1, appTT_numT, EvT_numT, EvT_numT]
  have hlift_ev : Thm env Γ (liftT (lit 1) (numT (encExpr (Ev (kB.inst trueI 0).lift.lift (EvalPR.appT (.bvar 1) (.bvar 0))))) zero =ₒ
      numT (encExpr (Ev (kB.inst trueI 0).lift.lift (EvalPR.appT (.bvar 1) (.bvar 0))).lift)) := by
    simpa only [lit_zero, VExpr.lift] using liftT_numT (env := env) (Γ := Γ) 1 0 (Ev (kB.inst trueI 0).lift.lift (EvalPR.appT (.bvar 1) (.bvar 0)))
  orw_ [hlift_ev]
  unfold all imp
  orw_ [← numT_enc_forallE, ← numT_enc_forallE, ← numT_enc_lam]

private theorem krPiPropLargeT_numT (kD rD kB : VExpr) :
    Thm env Γ (krPiPropLargeT (numT (encExpr kD)) (numT (encExpr rD)) (numT (encExpr kB)) =ₒ
      numT (encExpr (.lam nat (.forallE kD.lift (all (imp (Ev (.app rD.lift.lift.lift (.bvar 1)) (.bvar 0))
        (Ev ((kB.liftN 1 1).liftN 1 0) (EvalPR.appT (.bvar 2) (.bvar 0))))))))) := by
  unfold krPiPropLargeT allE impE natCode lamE piE appE
  have h3 : rD.lift.lift.lift = rD.liftN 3 0 := by simp [VExpr.lift, VExpr.liftN_liftN]
  rw [h3]
  have hb0 := bvarE_zero_eq_numT (env := env) (Γ := Γ)
  have hb1 := bvarE_lit_eq_numT (env := env) (Γ := Γ) 1
  have hb2 := bvarE_lit_eq_numT (env := env) (Γ := Γ) 2
  have hl_kD : Thm env Γ (liftT (lit 1) (numT (encExpr kD)) zero =ₒ numT (encExpr kD.lift)) := by
    simpa only [lit_zero, VExpr.lift] using liftT_numT (env := env) (Γ := Γ) 1 0 kD
  have hl_rD : Thm env Γ (liftT (lit 3) (numT (encExpr rD)) zero =ₒ numT (encExpr (rD.liftN 3 0))) := by
    simpa only [lit_zero] using liftT_numT (env := env) (Γ := Γ) 3 0 rD
  have hl_kB1 : Thm env Γ (liftT (lit 1) (numT (encExpr kB)) (lit 1) =ₒ numT (encExpr (kB.liftN 1 1))) :=
    liftT_numT 1 1 kB
  have hl_kB2 : Thm env Γ (liftT (lit 1) (numT (encExpr (kB.liftN 1 1))) zero =ₒ numT (encExpr ((kB.liftN 1 1).liftN 1 0))) := by
    simpa only [lit_zero] using liftT_numT (env := env) (Γ := Γ) 1 0 (kB.liftN 1 1)
  orw_ [hl_kD, hl_rD, hl_kB1, hl_kB2, hb0, hb1, hb2, ← numT_enc_app, appTT_numT, EvT_numT, EvT_numT]
  have hlift_ev : Thm env Γ (liftT (lit 1) (numT (encExpr (Ev ((kB.liftN 1 1).liftN 1 0) (EvalPR.appT (.bvar 2) (.bvar 0))))) zero =ₒ
      numT (encExpr (Ev ((kB.liftN 1 1).liftN 1 0) (EvalPR.appT (.bvar 2) (.bvar 0))).lift)) := by
    simpa only [lit_zero, VExpr.lift] using liftT_numT (env := env) (Γ := Γ) 1 0 (Ev ((kB.liftN 1 1).liftN 1 0) (EvalPR.appT (.bvar 2) (.bvar 0)))
  orw_ [hlift_ev]
  unfold all imp
  orw_ [← numT_enc_forallE, ← numT_enc_forallE, ← numT_enc_forallE, ← numT_enc_lam]

private theorem rzPiSmallT_numT (kD kB rB : VExpr) :
    Thm env Γ (rzPiSmallT (numT (encExpr kD)) (numT (encExpr kB)) (numT (encExpr rB)) =ₒ
      numT (encExpr (.lam (.forallE trueS kB) (.lam nat (all (imp (Ev kD.lift.lift.lift (.bvar 0))
        (Ev (.app (rB.inst trueI 0).lift.lift.lift (.app (.bvar 2) trueI)) (EvalPR.appT (.bvar 1) (.bvar 0))))))))) := by
  unfold rzPiSmallT allE impE natCode trueST trueIT lamE piE appE
  have h3a : kD.lift.lift.lift = kD.liftN 3 0 := by simp [VExpr.lift, VExpr.liftN_liftN]
  have h3b : (rB.inst trueI 0).lift.lift.lift = (rB.inst trueI 0).liftN 3 0 := by simp [VExpr.lift, VExpr.liftN_liftN]
  have hb0 := bvarE_zero_eq_numT (env := env) (Γ := Γ)
  have hb1 := bvarE_lit_eq_numT (env := env) (Γ := Γ) 1
  have hb2 := bvarE_lit_eq_numT (env := env) (Γ := Γ) 2
  have hl_kD : Thm env Γ (liftT (lit 3) (numT (encExpr kD)) zero =ₒ numT (encExpr kD.lift.lift.lift)) := by
    rw [h3a]; simpa only [lit_zero] using liftT_numT (env := env) (Γ := Γ) 3 0 kD
  have hi_rB : Thm env Γ (instT (numT (encExpr rB)) (numT (encExpr trueI)) zero =ₒ numT (encExpr (rB.inst trueI 0))) :=
    instT_numT0 rB trueI
  have hl_rB : Thm env Γ (liftT (lit 3) (numT (encExpr (rB.inst trueI 0))) zero =ₒ numT (encExpr (rB.inst trueI 0).lift.lift.lift)) := by
    rw [h3b]; simpa only [lit_zero] using liftT_numT (env := env) (Γ := Γ) 3 0 (rB.inst trueI 0)
  orw_ [hl_kD, hi_rB, hl_rB, hb0, hb1, hb2, ← numT_enc_app, ← numT_enc_app, appTT_numT, EvT_numT, EvT_numT]
  have hlift_ev : Thm env Γ (liftT (lit 1) (numT (encExpr (Ev (.app (rB.inst trueI 0).lift.lift.lift (.app (.bvar 2) trueI)) (EvalPR.appT (.bvar 1) (.bvar 0))))) zero =ₒ
      numT (encExpr (Ev (.app (rB.inst trueI 0).lift.lift.lift (.app (.bvar 2) trueI)) (EvalPR.appT (.bvar 1) (.bvar 0))).lift)) := by
    simpa only [lit_zero, VExpr.lift] using liftT_numT (env := env) (Γ := Γ) 1 0 (Ev (.app (rB.inst trueI 0).lift.lift.lift (.app (.bvar 2) trueI)) (EvalPR.appT (.bvar 1) (.bvar 0)))
  orw_ [hlift_ev]
  unfold all imp
  orw_ [← numT_enc_forallE, ← numT_enc_forallE, ← numT_enc_forallE, ← numT_enc_lam, ← numT_enc_lam]

private theorem rzPiLargeT_numT (kD rD kB rB : VExpr) :
    Thm env Γ (rzPiLargeT (numT (encExpr kD)) (numT (encExpr rD)) (numT (encExpr kB)) (numT (encExpr rB)) =ₒ
      numT (encExpr (.lam (.forallE kD kB) (.lam nat (.forallE kD.lift.lift (all (imp (Ev (.app rD.lift.lift.lift.lift (.bvar 1)) (.bvar 0))
        (Ev (.app ((rB.liftN 2 1).liftN 1 0) (.app (.bvar 3) (.bvar 1))) (EvalPR.appT (.bvar 2) (.bvar 0)))))))))) := by
  unfold rzPiLargeT allE impE natCode lamE piE appE
  have h2 : kD.lift.lift = kD.liftN 2 0 := by simp [VExpr.lift, VExpr.liftN_liftN]
  have h4 : rD.lift.lift.lift.lift = rD.liftN 4 0 := by simp [VExpr.lift, VExpr.liftN_liftN]
  rw [h2, h4]
  have hb0 := bvarE_zero_eq_numT (env := env) (Γ := Γ)
  have hb1 := bvarE_lit_eq_numT (env := env) (Γ := Γ) 1
  have hb2 := bvarE_lit_eq_numT (env := env) (Γ := Γ) 2
  have hb3 := bvarE_lit_eq_numT (env := env) (Γ := Γ) 3
  have hl_kD : Thm env Γ (liftT (lit 2) (numT (encExpr kD)) zero =ₒ numT (encExpr (kD.liftN 2 0))) := by
    simpa only [lit_zero] using liftT_numT (env := env) (Γ := Γ) 2 0 kD
  have hl_rD : Thm env Γ (liftT (lit 4) (numT (encExpr rD)) zero =ₒ numT (encExpr (rD.liftN 4 0))) := by
    simpa only [lit_zero] using liftT_numT (env := env) (Γ := Γ) 4 0 rD
  have hl_rB1 : Thm env Γ (liftT (lit 2) (numT (encExpr rB)) (lit 1) =ₒ numT (encExpr (rB.liftN 2 1))) :=
    liftT_numT 2 1 rB
  have hl_rB2 : Thm env Γ (liftT (lit 1) (numT (encExpr (rB.liftN 2 1))) zero =ₒ numT (encExpr ((rB.liftN 2 1).liftN 1 0))) := by
    simpa only [lit_zero] using liftT_numT (env := env) (Γ := Γ) 1 0 (rB.liftN 2 1)
  orw_ [hl_kD, hl_rD, hl_rB1, hl_rB2, hb0, hb1, hb2, hb3, ← numT_enc_app, ← numT_enc_app, ← numT_enc_app, appTT_numT, EvT_numT, EvT_numT]
  have hlift_ev : Thm env Γ (liftT (lit 1) (numT (encExpr (Ev (.app ((rB.liftN 2 1).liftN 1 0) (.app (.bvar 3) (.bvar 1))) (EvalPR.appT (.bvar 2) (.bvar 0))))) zero =ₒ
      numT (encExpr (Ev (.app ((rB.liftN 2 1).liftN 1 0) (.app (.bvar 3) (.bvar 1))) (EvalPR.appT (.bvar 2) (.bvar 0))).lift)) := by
    simpa only [lit_zero, VExpr.lift] using liftT_numT (env := env) (Γ := Γ) 1 0 (Ev (.app ((rB.liftN 2 1).liftN 1 0) (.app (.bvar 3) (.bvar 1))) (EvalPR.appT (.bvar 2) (.bvar 0)))
  orw_ [hlift_ev]
  unfold all imp
  orw_ [← numT_enc_forallE, ← numT_enc_forallE, ← numT_enc_forallE, ← numT_enc_forallE, ← numT_enc_lam, ← numT_enc_lam]

private theorem kr_ne_sort_param0 {f : VExpr} {γ : List Nat} {σ : List VExpr}
    (hf : SmallExpr γ f) : Realize.kr γ σ f ≠ .sort (.param 0) := by
  cases f with
  | bvar i => rw [kr_bvar]; split <;> simp [trueI]
  | sort l =>
    rw [kr_sort]
    simp [hf.2, predTy]
  | const c ls =>
    rw [kr_const]
    rcases hf.1 with rfl | rfl | rfl | rfl | ⟨rfl, l0, rfl, _⟩
    · simp [Friedman.flevel]
    · simp [Friedman.flevel]
    · simp [Friedman.flevel]
    · simp [Friedman.flevel, trueI, dneName]
    · simp only [Friedman.flevel, trueI, beq_self_eq_true, ↓reduceIte,
        show (``Nat.rec == ``Nat) = false from rfl,
        show (``Nat.rec == ``Nat.zero) = false from rfl,
        show (``Nat.rec == ``Nat.succ) = false from rfl, Bool.false_eq_true]
      split <;> intro h <;> cases h
  | app _ _ => rw [kr_app]; split <;> [simp [trueI]; (split <;> exact VExpr.noConfusion)]
  | lam _ _ => rw [kr_lam]; dsimp only; split <;> [simp [trueI]; exact VExpr.noConfusion]
  | forallE _ _ =>
    rw [kr_forallE]; dsimp only
    split
    · simp [trueI]
    · split
      · split <;> exact VExpr.noConfusion
      · exact VExpr.noConfusion
  | proj _ _ _ => exact nomatch hf

private theorem kr_not_paramMotiveLam {f : VExpr} {γ : List Nat} {σ : List VExpr}
    (hf : SmallExpr γ f) :
    ∀ X b, Realize.kr γ σ f ≠ .lam (.forallE X (.sort (.param 0))) b := by
  intro X b h
  cases f with
  | bvar i => rw [kr_bvar] at h; split at h <;> simp [trueI] at h
  | sort l => rw [kr_sort] at h; split at h <;> cases h
  | const c ls =>
    rw [kr_const] at h
    rcases hf.1 with rfl | rfl | rfl | rfl | ⟨rfl, l0, rfl, _⟩
    · simp [Friedman.flevel] at h
    · simp [Friedman.flevel] at h
    · simp [Friedman.flevel] at h
    · simp [Friedman.flevel, trueI, dneName] at h
    · simp only [Friedman.flevel, trueI, beq_self_eq_true, ↓reduceIte,
        show (``Nat.rec == ``Nat) = false from rfl,
        show (``Nat.rec == ``Nat.zero) = false from rfl,
        show (``Nat.rec == ``Nat.succ) = false from rfl, Bool.false_eq_true] at h
      split at h <;> cases h
  | app _ _ => rw [kr_app] at h; split at h <;> [simp [trueI] at h; (split at h <;> cases h)]
  | lam D b' =>
    rw [kr_lam] at h; dsimp only at h; split at h
    · simp [trueI] at h
    · have hD := (VExpr.lam.inj h).1
      split at hD
      · simp [trueS] at hD
      · cases D with
        | forallE D1 B1 =>
          rw [kr_forallE] at hD; dsimp only at hD
          split at hD
          · simp [trueI] at hD
          · split at hD
            · split at hD <;> cases hD
            · have hB := (VExpr.forallE.inj hD).2
              exact kr_ne_sort_param0 hf.1.2 hB
        | bvar i => rw [kr_bvar] at hD; split at hD <;> simp [trueI] at hD
        | sort l => rw [kr_sort] at hD; simp [hf.1.2, predTy] at hD
        | const c ls =>
          rw [kr_const] at hD
          rcases hf.1.1 with rfl | rfl | rfl | rfl | ⟨rfl, l0, rfl, _⟩
          · simp [Friedman.flevel] at hD
          · simp [Friedman.flevel] at hD
          · simp [Friedman.flevel] at hD
          · simp [Friedman.flevel, trueI, dneName] at hD
          · simp only [Friedman.flevel, trueI, beq_self_eq_true, ↓reduceIte,
              show (``Nat.rec == ``Nat) = false from rfl,
              show (``Nat.rec == ``Nat.zero) = false from rfl,
              show (``Nat.rec == ``Nat.succ) = false from rfl, Bool.false_eq_true] at hD
            split at hD <;> cases hD
        | app _ _ => rw [kr_app] at hD; split at hD <;> [simp [trueI] at hD; (split at hD <;> cases hD)]
        | lam _ _ => rw [kr_lam] at hD; dsimp only at hD; split at hD <;> [simp [trueI] at hD; cases hD]
        | proj _ _ _ => exact nomatch hf.1
  | forallE _ _ =>
    rw [kr_forallE] at h; dsimp only at h
    split at h
    · simp [trueI] at h
    · split at h <;> [split at h <;> cases h; cases h]
  | proj _ _ _ => exact nomatch hf

private theorem isParamMotiveLamT_pos_of_expr (e : VExpr)
    (hne : ∀ X b, e ≠ .lam (.forallE X (.sort (.param 0))) b) :
    Thm env Γ (zero <ₒ isParamMotiveLamT (numT (encExpr e))) := by
  cases e with
  | bvar i =>
    refine isParamMotiveLamT_pos_of_mod_ne4 (by otype) ?_
    orw_ [numT_enc_bvar_mul i]; exact mod_mul7_ne4 (by otype)
  | sort l =>
    refine isParamMotiveLamT_pos_of_mod_ne4 (by otype) ?_
    orw_ [numT_enc_sort l]; exact mod_tag_ne4 (k := 1) (by decide) (by decide) (by otype)
  | const c ls =>
    refine isParamMotiveLamT_pos_of_mod_ne4 (by otype) ?_
    orw_ [numT_enc_const c ls]; exact mod_tag_ne4 (k := 2) (by decide) (by decide) (by otype)
  | app f a =>
    refine isParamMotiveLamT_pos_of_mod_ne4 (by otype) ?_
    orw_ [numT_enc_app f a]; exact mod_tag_ne4 (k := 3) (by decide) (by decide) (by otype)
  | forallE D B =>
    refine isParamMotiveLamT_pos_of_mod_ne4 (by otype) ?_
    orw_ [numT_enc_forallE D B]; exact mod_tag_ne4 (k := 5) (by decide) (by decide) (by otype)
  | proj s i e' =>
    refine isParamMotiveLamT_pos_of_mod_ne4 (by otype) ?_
    orw_ [numT_enc_proj s i e']; exact mod_tag_ne4 (k := 6) (by decide) (by decide) (by otype)
  | lam D b =>
    have hfd : Thm env Γ (fst (div 7 (numT (encExpr (.lam D b)))) =ₒ numT (encExpr D)) := by
      orw_ [numT_enc_lam D b, div_tag (k := 7) (by decide) (by otype) (litTy 4) (lit_lt (by decide)), fst_pair (by otype) (by otype)]
    cases D with
    | forallE X B =>
      have hBne : B ≠ .sort (.param 0) := fun h => hne X b (by rw [h])
      have hBcode : encExpr B ≠ 29 := by
        cases B with
        | bvar i => simp [encExpr]; omega
        | sort l =>
          simp only [encExpr]; intro h
          have hl4 : encLevel l = 4 := by omega
          cases l with
          | zero => simp [encLevel] at hl4
          | succ _ => simp [encLevel] at hl4; omega
          | max _ _ => simp [encLevel] at hl4; omega
          | imax _ _ => simp [encLevel] at hl4; omega
          | param n => simp [encLevel] at hl4; cases n with | zero => exact hBne rfl | succ _ => omega
        | const _ _ => simp [encExpr]; omega
        | app _ _ => simp [encExpr]; omega
        | lam _ _ => simp [encExpr]; omega
        | forallE _ _ => simp [encExpr]; omega
        | proj _ _ _ => simp [encExpr]; omega
      have hsd : Thm env Γ (snd (div 7 (fst (div 7 (numT (encExpr (.lam (.forallE X B) b)))))) =ₒ numT (encExpr B)) := by
        orw_ [hfd, numT_enc_forallE X B, div_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide)), snd_pair (by otype) (by otype)]
      have hsp29 : Thm env Γ (sortE param0Code =ₒ lit 29) := by
        unfold sortE tagT param0Code
        orw_ [lit_mul_nat 7 4, add_lit 28 1]
      have hne_s : Thm env Γ (¬ₒ (numT (encExpr B) =ₒ sortE param0Code)) := by
        orw_ [numT_lit (encExpr B), hsp29]; exact lit_ne hBcode
      have hp := eqzT_pos_of_ne (by otype : Tm env Γ (numT (encExpr B))) (sortETy param0CodeTy) hne_s
      unfold isParamMotiveLamT
      orw_ [hsd]
      exact lt_of_lt_of_le Obj.zeroTy (by otype) (by otype) hp
        (le_trans (by otype) (by otype) (by otype) (le_add_left (by otype) (by otype)) (le_add_left (by otype) (by otype)))
    | bvar i =>
      have hne5 : Thm env Γ (¬ₒ (mod 7 (numT (encExpr (.bvar i))) =ₒ lit 5)) := by
        orw_ [numT_enc_bvar_mul i]; ointro_c h
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h
        have hm0 : Thm env Γc (mod 7 (mul (lit 7) (numT i)) =ₒ zero) := by
          have hm := mod_tag (env := env) (Γ := Γc) (k := 7) (by decide) (by otype : Tm env Γc (numT i)) Obj.zeroTy (lit_lt (by decide : 0 < 7))
          orw_ [add_zero] at hm; exact hm
        orw_ [hm0] at h; exact (lit_ne (by decide : 0 ≠ 5)).mp h
      have hp := eqzT_pos_of_ne (by otype : Tm env Γ (mod 7 (numT (encExpr (.bvar i))))) (litTy 5) hne5
      unfold isParamMotiveLamT; orw_ [hfd]
      exact lt_of_lt_of_le Obj.zeroTy (by otype) (by otype) hp
        (le_trans (by otype) (by otype) (by otype) (le_add_right (by otype) (by otype)) (le_add_left (by otype) (by otype)))
    | sort l =>
      have hne5 : Thm env Γ (¬ₒ (mod 7 (numT (encExpr (.sort l))) =ₒ lit 5)) := by
        orw_ [numT_enc_sort l]; ointro_c h; orw_ [mod_tag (k := 7) (by decide) (by otype) (litTy 1) (lit_lt (by decide))] at h; exact (lit_ne (by decide : 1 ≠ 5)).mp h
      have hp := eqzT_pos_of_ne (by otype) (litTy 5) hne5
      unfold isParamMotiveLamT; orw_ [hfd]
      exact lt_of_lt_of_le Obj.zeroTy (by otype) (by otype) hp
        (le_trans (by otype) (by otype) (by otype) (le_add_right (by otype) (by otype)) (le_add_left (by otype) (by otype)))
    | const c ls =>
      have hne5 : Thm env Γ (¬ₒ (mod 7 (numT (encExpr (.const c ls))) =ₒ lit 5)) := by
        orw_ [numT_enc_const c ls]; ointro_c h; orw_ [mod_tag (k := 7) (by decide) (by otype) (litTy 2) (lit_lt (by decide))] at h; exact (lit_ne (by decide : 2 ≠ 5)).mp h
      have hp := eqzT_pos_of_ne (by otype) (litTy 5) hne5
      unfold isParamMotiveLamT; orw_ [hfd]
      exact lt_of_lt_of_le Obj.zeroTy (by otype) (by otype) hp
        (le_trans (by otype) (by otype) (by otype) (le_add_right (by otype) (by otype)) (le_add_left (by otype) (by otype)))
    | app f' a' =>
      have hne5 : Thm env Γ (¬ₒ (mod 7 (numT (encExpr (.app f' a'))) =ₒ lit 5)) := by
        orw_ [numT_enc_app f' a']; ointro_c h; orw_ [mod_tag (k := 7) (by decide) (by otype) (litTy 3) (lit_lt (by decide))] at h; exact (lit_ne (by decide : 3 ≠ 5)).mp h
      have hp := eqzT_pos_of_ne (by otype) (litTy 5) hne5
      unfold isParamMotiveLamT; orw_ [hfd]
      exact lt_of_lt_of_le Obj.zeroTy (by otype) (by otype) hp
        (le_trans (by otype) (by otype) (by otype) (le_add_right (by otype) (by otype)) (le_add_left (by otype) (by otype)))
    | lam D' b' =>
      have hne5 : Thm env Γ (¬ₒ (mod 7 (numT (encExpr (.lam D' b'))) =ₒ lit 5)) := by
        orw_ [numT_enc_lam D' b']; ointro_c h; orw_ [mod_tag (k := 7) (by decide) (by otype) (litTy 4) (lit_lt (by decide))] at h; exact (lit_ne (by decide : 4 ≠ 5)).mp h
      have hp := eqzT_pos_of_ne (by otype) (litTy 5) hne5
      unfold isParamMotiveLamT; orw_ [hfd]
      exact lt_of_lt_of_le Obj.zeroTy (by otype) (by otype) hp
        (le_trans (by otype) (by otype) (by otype) (le_add_right (by otype) (by otype)) (le_add_left (by otype) (by otype)))
    | proj s i e' =>
      have hne5 : Thm env Γ (¬ₒ (mod 7 (numT (encExpr (.proj s i e'))) =ₒ lit 5)) := by
        orw_ [numT_enc_proj s i e']; ointro_c h; orw_ [mod_tag (k := 7) (by decide) (by otype) (litTy 6) (lit_lt (by decide))] at h; exact (lit_ne (by decide : 6 ≠ 5)).mp h
      have hp := eqzT_pos_of_ne (by otype) (litTy 5) hne5
      unfold isParamMotiveLamT; orw_ [hfd]
      exact lt_of_lt_of_le Obj.zeroTy (by otype) (by otype) hp
        (le_trans (by otype) (by otype) (by otype) (le_add_right (by otype) (by otype)) (le_add_left (by otype) (by otype)))

private theorem krRzT_small_app {f a : VExpr} {γ : List Nat} {σ : List VExpr} {st : VExpr}
    (hf : SmallExpr γ f) (ha : SmallExpr γ a) (hσ : ∀ i, σ.getD i truePred = truePred) (hst : IdSt env Γ γ st)
    (ihfk : Thm env Γ (krT (numT (encExpr f)) st =ₒ numT (encExpr (Realize.kr γ σ f))))
    (ihfr : 2 ≤ Friedman.flevel γ f → Thm env Γ (rzT (numT (encExpr f)) st =ₒ numT (encExpr (Realize.rz γ σ f))))
    (ihfv : 2 ≤ Friedman.flevel γ f → Thm env Γ (krLevelT (numT (encExpr f)) st =ₒ numT (encLevel (Realize.krLevel γ f))))
    (ihak : Thm env Γ (krT (numT (encExpr a)) st =ₒ numT (encExpr (Realize.kr γ σ a))))
    (ihav : 2 ≤ Friedman.flevel γ a → Thm env Γ (krLevelT (numT (encExpr a)) st =ₒ numT (encLevel (Realize.krLevel γ a)))) :
    Thm env Γ (krT (numT (encExpr (.app f a))) st =ₒ numT (encExpr (Realize.kr γ σ (.app f a)))) ∧
    (2 ≤ Friedman.flevel γ (.app f a) → Thm env Γ (rzT (numT (encExpr (.app f a))) st =ₒ numT (encExpr (Realize.rz γ σ (.app f a))))) ∧
    (2 ≤ Friedman.flevel γ (.app f a) → Thm env Γ (krLevelT (numT (encExpr (.app f a))) st =ₒ numT (encLevel (Realize.krLevel γ (.app f a))))) := by
  have _ := hst.stT
  have hflf : Thm env Γ (flevelT (numT (encExpr f)) (stγ st) =ₒ lit (Friedman.flevel γ f)) := by
    orw_ [hst.hγ]; exact flevelT_of_expr f γ hf.closedN hf.constLevelsWF Obj.zeroTy
  have hfla : Thm env Γ (flevelT (numT (encExpr a)) (stγ st) =ₒ lit (Friedman.flevel γ a)) := by
    orw_ [hst.hγ]; exact flevelT_of_expr a γ ha.closedN ha.constLevelsWF Obj.zeroTy
  have hnorm : Thm env Γ (krRzT (numT (encExpr (.app f a))) st =ₒ
      let γ' := stγ st
      let ka := krT (numT (encExpr a)) st; let va := krLevelT (numT (encExpr a)) st
      let kf := krT (numT (encExpr f)) st; let rf := rzT (numT (encExpr f)) st; let vf := krLevelT (numT (encExpr f)) st
      let flf := flevelT (numT (encExpr f)) γ'
      ifzT flf
        (pair (pair trueIT truePredCode) param0Code)
        (pair (pair (ifzT (sub (lit 2) (flevelT (numT (encExpr a)) γ')) (applyLargeT kf va ka) (appE kf ka))
                    (ifzT (sub flf (lit 1)) truePredCode (appE rf ka)))
              (ifzT (sub flf (lit 1)) param0Code vf))) := by
    orw_ [numT_enc_app f a]
    cases f with
    | bvar i =>
      have hne4 : Thm env Γ (¬ₒ (mod 7 (numT (encExpr (.bvar i))) =ₒ lit 4)) := by
        orw_ [numT_enc_bvar_mul i]; exact mod_mul7_ne4 (by otype : Tm env Γ (numT i))
      have h := krRzT_app_of_mod_ne4 (by otype : Tm env Γ (numT (encExpr (.bvar i)))) (by otype : Tm env Γ (numT (encExpr a))) hst.stT hne4
      unfold appE at h; exact h
    | sort l =>
      have hne4 : Thm env Γ (¬ₒ (mod 7 (numT (encExpr (.sort l))) =ₒ lit 4)) := by
        orw_ [numT_enc_sort l]; exact mod_tag_ne4 (k := 1) (by decide) (by decide) (by otype)
      have h := krRzT_app_of_mod_ne4 (by otype : Tm env Γ (numT (encExpr (.sort l)))) (by otype : Tm env Γ (numT (encExpr a))) hst.stT hne4
      unfold appE at h; exact h
    | const c ls =>
      have hne4 : Thm env Γ (¬ₒ (mod 7 (numT (encExpr (.const c ls))) =ₒ lit 4)) := by
        orw_ [numT_enc_const c ls]; exact mod_tag_ne4 (k := 2) (by decide) (by decide) (by otype)
      have h := krRzT_app_of_mod_ne4 (by otype : Tm env Γ (numT (encExpr (.const c ls)))) (by otype : Tm env Γ (numT (encExpr a))) hst.stT hne4
      unfold appE at h; exact h
    | app f' a' =>
      have hne4 : Thm env Γ (¬ₒ (mod 7 (numT (encExpr (.app f' a'))) =ₒ lit 4)) := by
        orw_ [numT_enc_app f' a']; exact mod_tag_ne4 (k := 3) (by decide) (by decide) (by otype)
      have h := krRzT_app_of_mod_ne4 (by otype : Tm env Γ (numT (encExpr (.app f' a')))) (by otype : Tm env Γ (numT (encExpr a))) hst.stT hne4
      unfold appE at h; exact h
    | lam D b =>
      have hsmD : Thm env Γ (isLargeT (numT (encExpr D)) (stγ st) =ₒ zero) := by
        orw_ [hst.hγ]; exact isLargeT_of_smallExpr hf.1
      have h := krRzT_app_lam_small (by otype : Tm env Γ (numT (encExpr D))) (by otype : Tm env Γ (numT (encExpr b)))
        (by otype : Tm env Γ (numT (encExpr a))) hst.stT hsmD
      orw_ [numT_enc_lam (env := env) (Γ := Γ) D b]
      unfold appE at h; exact h
    | forallE D B =>
      have hne4 : Thm env Γ (¬ₒ (mod 7 (numT (encExpr (.forallE D B))) =ₒ lit 4)) := by
        orw_ [numT_enc_forallE D B]; exact mod_tag_ne4 (k := 5) (by decide) (by decide) (by otype)
      have h := krRzT_app_of_mod_ne4 (by otype : Tm env Γ (numT (encExpr (.forallE D B)))) (by otype : Tm env Γ (numT (encExpr a))) hst.stT hne4
      unfold appE at h; exact h
    | proj _ _ _ => exact nomatch hf
  have ⟨hfk_wf1, _, _, _⟩ := kr_rz_wf1_and_ne_sentinel f γ σ hf hσ
  have hpos_f : Thm env Γ (zero <ₒ isParamMotiveLamT (numT (encExpr (Realize.kr γ σ f)))) :=
    isParamMotiveLamT_pos_of_expr (Realize.kr γ σ f) (kr_not_paramMotiveLam hf)
  refine ⟨?_, fun hge2 => ?_, fun hge2 => ?_⟩
  · rw [kr_app]; unfold krT
    orw_ [hnorm, hflf, hfla, lit_sub 2 (Friedman.flevel γ a)]
    rcases Nat.eq_zero_or_pos (Friedman.flevel γ f) with hf0 | hfp
    · simp only [hf0, ↓reduceIte, lit_zero]; orw_ [ifzT_zero, fst_pair, fst_pair]; orefl
    · obtain ⟨mf, hmf⟩ : ∃ m, Friedman.flevel γ f = m + 1 := ⟨Friedman.flevel γ f - 1, by omega⟩
      simp only [hmf, Nat.succ_ne_zero, ↓reduceIte]; rw [lit_eq_succ (j := mf)]
      orw_ [ifzT_succ, fst_pair, fst_pair]
      have hale2 := ha.flevel_le2
      by_cases ha2 : Friedman.flevel γ a = 2
      · simp only [ha2, ↓reduceIte, Nat.sub_self, lit_zero]
        orw_ [ifzT_zero, ihfk, applyLargeT_of_pos (by otype) (by otype) (by otype) hpos_f,
          ihav (by omega), instL1T_of_expr hfk_wf1 (Realize.krLevel γ a), ihak]
        unfold appE; orw_ [← numT_enc_app]
      · simp only [ha2, ↓reduceIte]
        obtain ⟨ma, hma⟩ : ∃ m, 2 - Friedman.flevel γ a = m + 1 := ⟨1 - Friedman.flevel γ a, by omega⟩
        rw [hma, lit_eq_succ (j := ma)]
        unfold appE
        orw_ [ifzT_succ, ihfk, ihak, ← numT_enc_app]
  · rw [rz_app]; unfold rzT
    have hge2' : 2 ≤ Friedman.flevel γ f := hge2
    obtain ⟨mf, hmf⟩ : ∃ m, Friedman.flevel γ f = m + 1 := ⟨Friedman.flevel γ f - 1, by omega⟩
    obtain ⟨mf2, hmf2⟩ : ∃ m, Friedman.flevel γ f - 1 = m + 1 := ⟨Friedman.flevel γ f - 2, by omega⟩
    orw_ [hnorm, hflf]
    have hfl_eq : lit (Friedman.flevel γ f) = S (lit mf) := by rw [hmf, lit_eq_succ (j := mf)]
    have hsub_eq : Thm env Γ (sub (lit (Friedman.flevel γ f)) (lit 1) =ₒ S (lit mf2)) := by
      orw_ [lit_sub (Friedman.flevel γ f) 1]; rw [hmf2, lit_eq_succ (j := mf2)]; orefl
    rw [hfl_eq]; orw_ [ifzT_succ, fst_pair, snd_pair]
    rw [← hfl_eq]; unfold appE; orw_ [hsub_eq, ifzT_succ, ihfr hge2', ihak, ← numT_enc_app]
  · simp only [Realize.krLevel]; unfold krLevelT
    have hge2' : 2 ≤ Friedman.flevel γ f := hge2
    obtain ⟨mf, hmf⟩ : ∃ m, Friedman.flevel γ f = m + 1 := ⟨Friedman.flevel γ f - 1, by omega⟩
    obtain ⟨mf2, hmf2⟩ : ∃ m, Friedman.flevel γ f - 1 = m + 1 := ⟨Friedman.flevel γ f - 2, by omega⟩
    orw_ [hnorm, hflf]
    have hfl_eq : lit (Friedman.flevel γ f) = S (lit mf) := by rw [hmf, lit_eq_succ (j := mf)]
    have hsub_eq : Thm env Γ (sub (lit (Friedman.flevel γ f)) (lit 1) =ₒ S (lit mf2)) := by
      orw_ [lit_sub (Friedman.flevel γ f) 1]; rw [hmf2, lit_eq_succ (j := mf2)]; orefl
    rw [hfl_eq]; orw_ [ifzT_succ, snd_pair]
    rw [← hfl_eq]; orw_ [hsub_eq, ifzT_succ, ihfv hge2']

private theorem krRzT_small_lam {D b : VExpr} {γ : List Nat} {σ : List VExpr} {st : VExpr}
    (hD : SmallExpr γ D) (hb : SmallExpr ((Friedman.flevel γ D - 1) :: γ) b) (hst : IdSt env Γ γ st)
    (ihDk : Thm env Γ (krT (numT (encExpr D)) st =ₒ numT (encExpr (Realize.kr γ σ D))))
    (ihbk : Thm env Γ (krT (numT (encExpr b)) (extSt (numT (encExpr D)) st) =ₒ
      numT (encExpr (Realize.kr ((Friedman.flevel γ D - 1) :: γ) (truePred :: Realize.liftList 1 0 σ) b))))
    (ihbr : 2 ≤ Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) b →
      Thm env Γ (rzT (numT (encExpr b)) (extSt (numT (encExpr D)) st) =ₒ
        numT (encExpr (Realize.rz ((Friedman.flevel γ D - 1) :: γ) (truePred :: Realize.liftList 1 0 σ) b))))
    (ihbv : 2 ≤ Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) b →
      Thm env Γ (krLevelT (numT (encExpr b)) (extSt (numT (encExpr D)) st) =ₒ
        numT (encLevel (Realize.krLevel ((Friedman.flevel γ D - 1) :: γ) b)))) :
    Thm env Γ (krT (numT (encExpr (.lam D b))) st =ₒ numT (encExpr (Realize.kr γ σ (.lam D b)))) ∧
    (2 ≤ Friedman.flevel γ (.lam D b) → Thm env Γ (rzT (numT (encExpr (.lam D b))) st =ₒ numT (encExpr (Realize.rz γ σ (.lam D b))))) ∧
    (2 ≤ Friedman.flevel γ (.lam D b) → Thm env Γ (krLevelT (numT (encExpr (.lam D b))) st =ₒ numT (encLevel (Realize.krLevel γ (.lam D b))))) := by
  have _ := hst.stT
  have hflD : Thm env Γ (flevelT (numT (encExpr D)) (stγ st) =ₒ lit (Friedman.flevel γ D)) := by
    orw_ [hst.hγ]; exact flevelT_of_expr D γ hD.closedN hD.constLevelsWF Obj.zeroTy
  have hflb : Thm env Γ (flevelT (numT (encExpr b)) (S (pair (lit (Friedman.flevel γ D - 1)) (stγ st))) =ₒ
      lit (Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) b)) := by
    orw_ [hst.hγ]; exact flevelT_of_expr b ((Friedman.flevel γ D - 1) :: γ) hb.closedN hb.constLevelsWF Obj.zeroTy
  have hdom : Thm env Γ (ifzT (sub (lit (Friedman.flevel γ D)) (lit 1)) trueST (krT (numT (encExpr D)) st) =ₒ
      numT (encExpr (if Friedman.flevel γ D ≤ 1 then trueS else Realize.kr γ σ D))) := by
    orw_ [lit_sub (Friedman.flevel γ D) 1]
    by_cases hle : Friedman.flevel γ D ≤ 1
    · simp only [hle, ↓reduceIte, show Friedman.flevel γ D - 1 = 0 by omega, lit_zero]
      orw_ [ifzT_zero]; orefl
    · simp only [hle, ↓reduceIte]
      obtain ⟨m, hm⟩ : ∃ m, Friedman.flevel γ D - 1 = m + 1 := ⟨Friedman.flevel γ D - 2, by omega⟩
      rw [hm, lit_eq_succ (j := m)]; orw_ [ifzT_succ, ihDk]
  have hkl := krT_lam (by otype : Tm env Γ (numT (encExpr D))) (by otype : Tm env Γ (numT (encExpr b))) hst.stT; unfold lamE at hkl
  have hrl := rzT_lam (by otype : Tm env Γ (numT (encExpr D))) (by otype : Tm env Γ (numT (encExpr b))) hst.stT; unfold lamE at hrl
  have hvl := krLevelT_lam (by otype : Tm env Γ (numT (encExpr D))) (by otype : Tm env Γ (numT (encExpr b))) hst.stT; unfold lamE at hvl
  refine ⟨?_, fun hge2 => ?_, fun hge2 => ?_⟩
  · rw [kr_lam]; dsimp only
    orw_ [numT_enc_lam D b, hkl, hflD]
    orw_ [lit_sub (Friedman.flevel γ D) 1]
    orw_ [hflb]
    rcases Nat.eq_zero_or_pos (Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) b) with hb0 | hbp
    · simp only [hb0, ↓reduceIte, lit_zero]; orw_ [ifzT_zero]; orefl
    · obtain ⟨mb, hmb⟩ : ∃ m, Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) b = m + 1 :=
        ⟨Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) b - 1, by omega⟩
      simp only [hmb, Nat.succ_ne_zero, ↓reduceIte]; rw [lit_eq_succ (j := mb)]
      orw_ [ifzT_succ, ← lit_sub (Friedman.flevel γ D) 1, hdom, ihbk, ← numT_enc_lam]
  · rw [rz_lam]; dsimp only
    have hge2' : 2 ≤ Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) b := hge2
    orw_ [numT_enc_lam D b, hrl, hflD]
    orw_ [lit_sub (Friedman.flevel γ D) 1]
    orw_ [hflb, lit_sub (Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) b) 1]
    obtain ⟨mb, hmb⟩ : ∃ m, Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) b - 1 = m + 1 :=
      ⟨Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) b - 2, by omega⟩
    rw [hmb, lit_eq_succ (j := mb)]
    orw_ [ifzT_succ, ← lit_sub (Friedman.flevel γ D) 1, hdom, ihbr hge2', ← numT_enc_lam]
  · simp only [Realize.krLevel]
    have hge2' : 2 ≤ Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) b := hge2
    orw_ [numT_enc_lam D b, hvl, hflD, lit_sub (Friedman.flevel γ D) 1, hflb,
      lit_sub (Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) b) 1]
    obtain ⟨mb, hmb⟩ : ∃ m, Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) b - 1 = m + 1 :=
      ⟨Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) b - 2, by omega⟩
    rw [hmb, lit_eq_succ (j := mb)]
    orw_ [ifzT_succ, ihbv hge2']

private theorem krRzT_small_pi {D B : VExpr} {γ : List Nat} {σ : List VExpr} {st : VExpr}
    (hD : SmallExpr γ D) (hB : SmallExpr ((Friedman.flevel γ D - 1) :: γ) B) (hst : IdSt env Γ γ st)
    (ihDk : Thm env Γ (krT (numT (encExpr D)) st =ₒ numT (encExpr (Realize.kr γ σ D))))
    (ihDr : 2 ≤ Friedman.flevel γ D → Thm env Γ (rzT (numT (encExpr D)) st =ₒ numT (encExpr (Realize.rz γ σ D))))
    (ihDv : 2 ≤ Friedman.flevel γ D → Thm env Γ (krLevelT (numT (encExpr D)) st =ₒ numT (encLevel (Realize.krLevel γ D))))
    (ihBk : Thm env Γ (krT (numT (encExpr B)) (extSt (numT (encExpr D)) st) =ₒ
      numT (encExpr (Realize.kr ((Friedman.flevel γ D - 1) :: γ) (truePred :: Realize.liftList 1 0 σ) B))))
    (ihBr : 2 ≤ Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) B →
      Thm env Γ (rzT (numT (encExpr B)) (extSt (numT (encExpr D)) st) =ₒ
        numT (encExpr (Realize.rz ((Friedman.flevel γ D - 1) :: γ) (truePred :: Realize.liftList 1 0 σ) B))))
    (ihBv : 2 ≤ Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) B →
      Thm env Γ (krLevelT (numT (encExpr B)) (extSt (numT (encExpr D)) st) =ₒ
        numT (encLevel (Realize.krLevel ((Friedman.flevel γ D - 1) :: γ) B)))) :
    Thm env Γ (krT (numT (encExpr (.forallE D B))) st =ₒ numT (encExpr (Realize.kr γ σ (.forallE D B)))) ∧
    (2 ≤ Friedman.flevel γ (.forallE D B) → Thm env Γ (rzT (numT (encExpr (.forallE D B))) st =ₒ numT (encExpr (Realize.rz γ σ (.forallE D B))))) ∧
    (2 ≤ Friedman.flevel γ (.forallE D B) → Thm env Γ (krLevelT (numT (encExpr (.forallE D B))) st =ₒ numT (encLevel (Realize.krLevel γ (.forallE D B))))) := by
  have _ := hst.stT
  have hDle2 := hD.flevel_le2
  have hflD : Thm env Γ (flevelT (numT (encExpr D)) (stγ st) =ₒ lit (Friedman.flevel γ D)) := by
    orw_ [hst.hγ]; exact flevelT_of_expr D γ hD.closedN hD.constLevelsWF Obj.zeroTy
  have hflB : Thm env Γ (flevelT (numT (encExpr B)) (S (pair (lit (Friedman.flevel γ D - 1)) (stγ st))) =ₒ
      lit (Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) B)) := by
    orw_ [hst.hγ]; exact flevelT_of_expr B ((Friedman.flevel γ D - 1) :: γ) hB.closedN hB.constLevelsWF Obj.zeroTy
  have hkp := krT_pi (by otype : Tm env Γ (numT (encExpr D))) (by otype : Tm env Γ (numT (encExpr B))) hst.stT; unfold piE at hkp
  have hrp := rzT_pi (by otype : Tm env Γ (numT (encExpr D))) (by otype : Tm env Γ (numT (encExpr B))) hst.stT; unfold piE at hrp
  have hvp := krLevelT_pi (by otype : Tm env Γ (numT (encExpr D))) (by otype : Tm env Γ (numT (encExpr B))) hst.stT; unfold piE at hvp
  refine ⟨?_, fun hge2 => ?_, fun hge2 => ?_⟩
  · rw [kr_forallE]; dsimp only
    orw_ [numT_enc_forallE D B, hkp, hflD, lit_sub (Friedman.flevel γ D) 1, hflB]
    rcases Nat.eq_zero_or_pos (Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) B) with hB0 | hBp
    · simp only [hB0, ↓reduceIte, lit_zero]; orw_ [ifzT_zero]; orefl
    · by_cases hB1 : Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) B = 1
      · simp only [hB1, Nat.reduceEqDiff, ↓reduceIte]
        rw [lit_eq_succ (j := 0)]; orw_ [ifzT_succ, eqzT_eq_zero_of_eq (STy Obj.zeroTy) (STy Obj.zeroTy) (Thm.refl (STy Obj.zeroTy)), ifzT_zero]
        by_cases hDle1 : Friedman.flevel γ D ≤ 1
        · simp only [hDle1, ↓reduceIte]
          have hk0 : Friedman.flevel γ D - 1 = 0 := by omega
          rw [hk0] at ihBk ⊢; rw [lit_zero]
          orw_ [ifzT_zero, ihDk, ihBk, krPiPropSmallT_numT]
        · simp only [hDle1, ↓reduceIte]
          have hk1 : Friedman.flevel γ D - 1 = 1 := by omega
          rw [hk1] at ihBk ⊢; rw [lit_eq_succ (j := 0)]
          orw_ [ifzT_succ, ihDk, ihDr (by omega), ihBk, krPiPropLargeT_numT]
      · obtain ⟨mB, hmB⟩ : ∃ m, Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) B = m + 1 :=
          ⟨Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) B - 1, by omega⟩
        simp only [hB1, ↓reduceIte]
        rw [hmB]; simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [← hmB]
        have hne1 : Thm env Γ (zero <ₒ eqzT (lit (Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) B)) (lit 1)) :=
          eqzT_pos_of_ne (litTy _) (litTy 1) (lit_ne hB1)
        have hlS : lit (Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) B) = S (lit mB) := by
          rw [hmB, lit_eq_succ (j := mB)]
        orw_ [ifzT_of_pos (hpos := hne1)]
        rw [hlS]; orw_ [ifzT_succ, ihBk]
        by_cases hDle1 : Friedman.flevel γ D ≤ 1
        · simp only [hDle1, ↓reduceIte, show Friedman.flevel γ D - 1 = 0 by omega, lit_zero]
          orw_ [ifzT_zero]; unfold trueST; orw_ [← numT_enc_forallE]
        · simp only [hDle1, ↓reduceIte, show Friedman.flevel γ D - 1 = 1 by omega]
          rw [lit_eq_succ (j := 0)]; orw_ [ifzT_succ, ihDk, ← numT_enc_forallE]
  · rw [rz_forallE]
    have hge2' : 2 ≤ Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) B := hge2
    orw_ [numT_enc_forallE D B, hrp, hflD, lit_sub (Friedman.flevel γ D) 1, hflB,
      lit_sub (Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) B) 1]
    obtain ⟨mB, hmB⟩ : ∃ m, Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) B - 1 = m + 1 :=
      ⟨Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) B - 2, by omega⟩
    rw [hmB, lit_eq_succ (j := mB)]; orw_ [ifzT_succ]
    by_cases hDle1 : Friedman.flevel γ D ≤ 1
    · simp only [hDle1, ↓reduceIte]
      have hk0 : Friedman.flevel γ D - 1 = 0 := by omega
      rw [hk0] at ihBk ihBr hge2' ⊢; rw [lit_zero]
      orw_ [ifzT_zero, ihDk, ihBk, ihBr hge2', rzPiSmallT_numT]
    · simp only [hDle1, ↓reduceIte]
      have hk1 : Friedman.flevel γ D - 1 = 1 := by omega
      rw [hk1] at ihBk ihBr hge2' ⊢; rw [lit_eq_succ (j := 0)]
      orw_ [ifzT_succ, ihDk, ihDr (by omega), ihBk, ihBr hge2', rzPiLargeT_numT]
  · simp only [Realize.krLevel]
    have hge2' : 2 ≤ Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) B := hge2
    orw_ [numT_enc_forallE D B, hvp, hflD, lit_sub (Friedman.flevel γ D) 1, hflB,
      lit_sub (Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) B) 1]
    obtain ⟨mB, hmB⟩ : ∃ m, Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) B - 1 = m + 1 :=
      ⟨Friedman.flevel ((Friedman.flevel γ D - 1) :: γ) B - 2, by omega⟩
    rw [hmB, lit_eq_succ (j := mB)]; orw_ [ifzT_succ, ihBv hge2']
    by_cases hDle1 : Friedman.flevel γ D ≤ 1
    · simp only [hDle1, ↓reduceIte, show Friedman.flevel γ D - 1 = 0 by omega, lit_zero]
      orw_ [ifzT_zero]
      have h1 : encLevel (.imax .zero (Realize.krLevel (0 :: γ) B)) = 4 * PR.pair 0 (encLevel (Realize.krLevel (0 :: γ) B)) + 3 := rfl
      have hz := numT_lit (env := env) (Γ := Γ) 0; rw [lit_zero] at hz
      unfold imaxLT; rw [h1]; orw_ [numT_tag4 3 _, Obj.numT_pair, hz]
    · simp only [hDle1, ↓reduceIte, show Friedman.flevel γ D - 1 = 1 by omega]
      rw [lit_eq_succ (j := 0)]; orw_ [ifzT_succ, ihDv (by omega)]
      have h1 : encLevel (.imax (Realize.krLevel γ D) (Realize.krLevel (1 :: γ) B)) =
          4 * PR.pair (encLevel (Realize.krLevel γ D)) (encLevel (Realize.krLevel (1 :: γ) B)) + 3 := rfl
      unfold imaxLT; rw [h1]; orw_ [numT_tag4 3 _, Obj.numT_pair]

/-- Exact agreement between `krRzT` and `Realize.kr`/`rz`/`krLevel` on any `SmallExpr`. -/
theorem krRzT_of_smallExpr : ∀ {e : VExpr} {γ : List Nat} {σ : List VExpr},
    SmallExpr γ e → (∀ i, σ.getD i truePred = truePred) →
    ∀ {st : VExpr}, IdSt env Γ γ st →
      Thm env Γ (krT (numT (encExpr e)) st =ₒ numT (encExpr (Realize.kr γ σ e))) ∧
      (2 ≤ Friedman.flevel γ e → Thm env Γ (rzT (numT (encExpr e)) st =ₒ numT (encExpr (Realize.rz γ σ e)))) ∧
      (2 ≤ Friedman.flevel γ e → Thm env Γ (krLevelT (numT (encExpr e)) st =ₒ numT (encLevel (Realize.krLevel γ e))))
  | .bvar i, γ, σ, ⟨hi, hle1⟩, _, st, hst => by
    have _ := hst.stT
    have hbv : Thm env Γ (numT (encExpr (.bvar i)) =ₒ bvarE (lit i)) :=
      Thm.symm (by otype) (by otype) (bvarE_lit_eq_numT (env := env) (Γ := Γ) i)
    have hnth : Thm env Γ (nthLvlT (lit i) (stγ st) =ₒ lit (γ.getD i 0)) := by
      orw_ [hst.hγ, ← numT_lit i]; exact nthLvlT_consLits (env := env) (Γ := Γ) Obj.zeroTy γ i hi
    refine ⟨?_, fun hge2 => absurd hge2 (by simp only [Friedman.flevel]; omega),
      fun hge2 => absurd hge2 (by simp only [Friedman.flevel]; omega)⟩
    rw [kr_bvar]
    orw_ [hbv, krT_bvar, hnth]
    rcases Nat.eq_zero_or_pos (γ.getD i 0) with h0 | hp
    · simp only [h0, ↓reduceIte, lit_zero]; exact ifzT_zero trueITTy (by otype)
    · obtain ⟨m, hm⟩ : ∃ m, γ.getD i 0 = m + 1 := ⟨γ.getD i 0 - 1, by omega⟩
      simp only [hm, Nat.succ_ne_zero, ↓reduceIte]; rw [lit_eq_succ (j := m)]
      orw_ [ifzT_succ, hst.hK i hi, ← hbv]
  | .sort l, γ, σ, ⟨hw, hl0⟩, _, st, hst => by
    have _ := hst.stT
    have hlv : Thm env Γ (levT (numT (encLevel l)) =ₒ lit 1) := by
      have h := levT_numT_encLevel (env := env) (Γ := Γ) hw; rw [hl0] at h; exact h
    have hks := krT_sort (by otype : Tm env Γ (numT (encLevel l))) hst.stT; unfold sortE at hks
    have hrs := rzT_sort (by otype : Tm env Γ (numT (encLevel l))) hst.stT; unfold sortE at hrs
    have hvs := krLevelT_sort (by otype : Tm env Γ (numT (encLevel l))) hst.stT; unfold sortE at hvs
    refine ⟨?_, fun _ => ?_, fun _ => ?_⟩
    · rw [kr_sort, hl0]; simp only [↓reduceIte]
      orw_ [numT_enc_sort l, hks, hlv, lit_sub 1 1, ifzT_zero]; orefl
    · rw [rz_sort]
      orw_ [numT_enc_sort l, hrs]; unfold predTyCode truePredCode lamE; orw_ [← numT_enc_lam]
    · simp only [Realize.krLevel]
      orw_ [numT_enc_sort l, hvs]; orefl
  | .const c ls, γ, σ, ⟨hw, hrec, hnonrec⟩, _, st, hst => by
    have _ := hst.stT
    have hfl_eq : Thm env Γ (flevelT (numT (encExpr (.const c ls))) (stγ st) =ₒ lit (Friedman.flevel γ (.const c ls))) := by
      orw_ [hst.hγ]; exact flevelT_of_expr (.const c ls) γ trivial hw Obj.zeroTy
    have hkc := krT_const (by otype : Tm env Γ (numT (encName c))) (by otype : Tm env Γ (numT (encList encLevel ls))) hst.stT; unfold constE at hkc
    have hrc := rzT_const (by otype : Tm env Γ (numT (encName c))) (by otype : Tm env Γ (numT (encList encLevel ls))) hst.stT; unfold constE at hrc
    have hvc := krLevelT_const (by otype : Tm env Γ (numT (encName c))) (by otype : Tm env Γ (numT (encList encLevel ls))) hst.stT; unfold constE at hvc
    refine ⟨?_, fun _ => ?_, fun hge2 => ?_⟩
    · rw [kr_const]
      orw_ [numT_enc_const c ls, hkc, ← numT_enc_const c ls, hfl_eq]
      rcases hw with rfl | rfl | rfl | rfl | ⟨rfl, l0, rfl, hlw⟩
      · have hls := hnonrec (by decide); subst hls
        have hflN : Friedman.flevel γ (.const ``Nat []) = 2 := rfl
        rw [hflN]; simp only [Nat.reduceEqDiff, ↓reduceIte, show (``Nat == ``Nat.rec) = false from rfl, Bool.false_eq_true]
        rw [lit_eq_succ (j := 1)]; orw_ [ifzT_succ]
        have hne : Thm env Γ (zero <ₒ eqzT (numT (encName ``Nat)) (numT (encName ``Nat.rec))) :=
          eqzT_pos_of_ne (by otype) (by otype) (Bimodal.numT_ne (by decide))
        orw_ [ifzT_of_pos (hpos := hne)]
      · have hls := hnonrec (by decide); subst hls
        have hflZ : Friedman.flevel γ (.const ``Nat.zero []) = 1 := rfl
        rw [hflZ]; simp only [Nat.reduceEqDiff, show (``Nat.zero == ``Nat.rec) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [lit_eq_succ (j := 0)]; orw_ [ifzT_succ]
        have hne : Thm env Γ (zero <ₒ eqzT (numT (encName ``Nat.zero)) (numT (encName ``Nat.rec))) :=
          eqzT_pos_of_ne (by otype) (by otype) (Bimodal.numT_ne (by decide))
        orw_ [ifzT_of_pos (hpos := hne)]
      · have hls := hnonrec (by decide); subst hls
        have hflS : Friedman.flevel γ (.const ``Nat.succ []) = 1 := rfl
        rw [hflS]; simp only [Nat.reduceEqDiff, show (``Nat.succ == ``Nat.rec) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [lit_eq_succ (j := 0)]; orw_ [ifzT_succ]
        have hne : Thm env Γ (zero <ₒ eqzT (numT (encName ``Nat.succ)) (numT (encName ``Nat.rec))) :=
          eqzT_pos_of_ne (by otype) (by otype) (Bimodal.numT_ne (by decide))
        orw_ [ifzT_of_pos (hpos := hne)]
      · have hls := hnonrec (by decide); subst hls
        have hflD : Friedman.flevel γ (.const dneName []) = 0 := by simp [Friedman.flevel, dneName]
        rw [hflD]; simp only [↓reduceIte, lit_zero]; exact ifzT_zero trueITTy (by otype)
      · have hls := hrec (by decide); cases hls
        have hflR : Friedman.flevel γ (.const ``Nat.rec [.succ .zero]) = 1 := rfl
        rw [hflR]; simp only [Nat.reduceEqDiff, beq_self_eq_true, ↓reduceIte]
        rw [lit_eq_succ (j := 0)]; orw_ [ifzT_succ, eqzT_eq_zero_of_eq (by otype) (by otype) (Thm.refl (by otype)), ifzT_zero]
        unfold recConstT param0Code
        have hp0 : encLevel (.param 0) = 4 := rfl
        orw_ [numT_enc_const ``Nat.rec [.param 0], numT_encList_cons encLevel (.param 0) [], numT_encList_nil encLevel]
        rw [hp0]; orw_ [numT_lit 4]
    · rw [rz_const]
      orw_ [numT_enc_const c ls, hrc]
      by_cases hcn : c = ``Nat
      · subst hcn; simp only [beq_self_eq_true, ↓reduceIte]
        orw_ [eqzT_eq_zero_of_eq (by otype) (by otype) (Thm.refl (by otype)), ifzT_zero]; orefl
      · have hne : (c == ``Nat) = false := beq_false_of_ne hcn
        rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hpos : Thm env Γ (zero <ₒ eqzT (numT (encName c)) (numT (encName ``Nat))) :=
          eqzT_pos_of_ne (by otype) (by otype) (Bimodal.numT_ne (fun h => hcn (by have := congrArg decName h; simpa [decName_enc] using this)))
        orw_ [ifzT_of_pos (hpos := hpos)]; orefl
    · simp only [Realize.krLevel]
      orw_ [numT_enc_const c ls, hvc, ← numT_enc_const c ls, hfl_eq, lit_sub (Friedman.flevel γ (.const c ls)) 1]
      obtain ⟨m, hm⟩ : ∃ m, Friedman.flevel γ (.const c ls) - 1 = m + 1 := ⟨Friedman.flevel γ (.const c ls) - 2, by omega⟩
      rw [hm, lit_eq_succ (j := m)]; orw_ [ifzT_succ]
      have h1 : encLevel (.succ .zero) = 1 := rfl
      unfold lvl1Code; rw [h1]; exact Thm.symm (by otype) (by otype) (numT_lit 1)
  | .app f a, γ, σ, ⟨hf, ha⟩, hσ, st, hst =>
    let ⟨ihfk, ihfr, ihfv⟩ := krRzT_of_smallExpr hf hσ hst
    let ⟨ihak, _, ihav⟩ := krRzT_of_smallExpr ha hσ hst
    krRzT_small_app hf ha hσ hst ihfk ihfr ihfv ihak ihav
  | .lam D b, γ, σ, ⟨hD, hb⟩, hσ, st, hst =>
    let ⟨ihDk, _, _⟩ := krRzT_of_smallExpr hD hσ hst
    let ⟨ihbk, ihbr, ihbv⟩ := krRzT_of_smallExpr hb (allTruePred_ext hσ) (hst.ext hD)
    krRzT_small_lam hD hb hst ihDk ihbk ihbr ihbv
  | .forallE D B, γ, σ, ⟨hD, hB⟩, hσ, st, hst =>
    let ⟨ihDk, ihDr, ihDv⟩ := krRzT_of_smallExpr hD hσ hst
    let ⟨ihBk, ihBr, ihBv⟩ := krRzT_of_smallExpr hB (allTruePred_ext hσ) (hst.ext hD)
    krRzT_small_pi hD hB hst ihDk ihDr ihDv ihBk ihBr ihBv
  | .proj _ _ _, _, _, h, _, _, _ => nomatch h

theorem SmallExpr.of_pureNat : ∀ {γ : List Nat} {e : VExpr}, PureNat γ e → SmallExpr γ e
  | γ, .bvar i, .bvar hi => by
    have hlt : i < γ.length := Nat.lt_of_not_le fun hge => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hi
      exact absurd hi (by decide)
    exact ⟨hlt, by omega⟩
  | _, _, .zero => ⟨.inr (.inl rfl), fun h => Bool.noConfusion h, fun _ => rfl⟩
  | _, _, .succ ha => ⟨⟨.inr (.inr (.inl rfl)), fun h => Bool.noConfusion h, fun _ => rfl⟩, SmallExpr.of_pureNat ha⟩
  | _, _, .letNat hg hh =>
    ⟨⟨⟨.inl rfl, fun h => Bool.noConfusion h, fun _ => rfl⟩, SmallExpr.of_pureNat hg⟩, SmallExpr.of_pureNat hh⟩
  | _, _, .natRec hz hs hn =>
    have hnat : SmallExpr _ nat := ⟨.inl rfl, fun h => Bool.noConfusion h, fun _ => rfl⟩
    have hrec : SmallExpr _ (.const ``Nat.rec [.succ .zero]) :=
      ⟨.inr (.inr (.inr (.inr ⟨rfl, .succ .zero, rfl, trivial⟩))), fun _ => rfl, fun h => absurd rfl h⟩
    ⟨⟨⟨⟨hrec, ⟨hnat, hnat⟩⟩, SmallExpr.of_pureNat hz⟩, ⟨hnat, ⟨hnat, SmallExpr.of_pureNat hs⟩⟩⟩,
      SmallExpr.of_pureNat hn⟩

theorem SmallExpr.liftN : ∀ {e : VExpr} {γ₁ γ₂ γm : List Nat},
    SmallExpr (γ₁ ++ γ₂) e → SmallExpr (γ₁ ++ γm ++ γ₂) (e.liftN γm.length γ₁.length)
  | .bvar i, γ₁, γ₂, γm, ⟨hlt, hle⟩ => by
    simp only [VExpr.liftN, liftVar]
    split
    · rename_i hi
      refine ⟨by simp; omega, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left hi]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi] using hle
    · rename_i hge
      have h2 : γ₁.length ≤ i := Nat.le_of_not_lt hge
      refine ⟨by simp at hlt ⊢; omega, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega)]
      have hsub : γm.length + i - γ₁.length - γm.length = i - γ₁.length := by omega
      rw [hsub]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right h2] using hle
  | .sort _, _, _, _, h => h
  | .const _ _, _, _, _, h => h
  | .app _ _, _, _, _, ⟨hf, ha⟩ => ⟨hf.liftN, ha.liftN⟩
  | .lam D b, γ₁, γ₂, γm, ⟨hD, hb⟩ => by
    refine ⟨hD.liftN, ?_⟩
    rw [Friedman.flevel_liftN γm.length D γ₁ γ₂ γm rfl]
    exact hb.liftN (γ₁ := (Friedman.flevel (γ₁ ++ γ₂) D - 1) :: γ₁) (γ₂ := γ₂) (γm := γm)
  | .forallE D B, γ₁, γ₂, γm, ⟨hD, hB⟩ => by
    refine ⟨hD.liftN, ?_⟩
    rw [Friedman.flevel_liftN γm.length D γ₁ γ₂ γm rfl]
    exact hB.liftN (γ₁ := (Friedman.flevel (γ₁ ++ γ₂) D - 1) :: γ₁) (γ₂ := γ₂) (γm := γm)
  | .proj _ _ _, _, _, _, h => nomatch h

theorem smallExpr_X0 : SmallExpr [] X₀ := by
  have hnat : ∀ γ, SmallExpr γ nat := fun _ => ⟨.inl rfl, fun h => Bool.noConfusion h, fun _ => rfl⟩
  have hprop : ∀ γ, SmallExpr γ (.sort .zero) := fun _ => ⟨trivial, rfl⟩
  have hpred : ∀ γ, SmallExpr γ predTy := fun γ => ⟨hnat γ, hprop _⟩
  have hfalse : ∀ γ, SmallExpr γ falseS := fun γ => ⟨hprop γ, ⟨Nat.zero_lt_succ _, by simp [Friedman.flevel, VLevel.eval]⟩⟩
  have himp : ∀ {γ P Q}, SmallExpr γ P → SmallExpr γ Q → SmallExpr γ (imp P Q) := fun {γ P Q} hP hQ =>
    ⟨hP, SmallExpr.liftN (γ₁ := []) (γ₂ := γ) (γm := [Friedman.flevel γ P - 1]) hQ⟩
  have hneg : ∀ {γ P}, SmallExpr γ P → SmallExpr γ (neg P) := fun hP => himp hP (hfalse _)
  have hall : ∀ {γ P}, SmallExpr (1 :: γ) P → SmallExpr γ (all P) := fun hP => ⟨hnat _, hP⟩
  have hEqN : ∀ {γ a b}, SmallExpr γ a → SmallExpr γ b → SmallExpr γ (EqN a b) := fun {γ a b} ha hb => by
    refine ⟨hpred γ, himp ⟨⟨Nat.zero_lt_succ _, by simp [Friedman.flevel, predTy, VLevel.eval]⟩, ?_⟩ ⟨⟨Nat.zero_lt_succ _, by simp [Friedman.flevel, predTy, VLevel.eval]⟩, ?_⟩⟩
    · exact SmallExpr.liftN (γ₁ := []) (γ₂ := γ) (γm := [1]) ha
    · exact SmallExpr.liftN (γ₁ := []) (γ₂ := γ) (γm := [1]) hb
  have hex : ∀ {γ P}, SmallExpr (1 :: γ) P → SmallExpr γ (ex P) := fun {γ P} hP =>
    ⟨hprop γ, himp (hall (himp (SmallExpr.liftN (γ₁ := [1]) (γ₂ := γ) (γm := [1]) hP)
      ⟨Nat.succ_lt_succ (Nat.zero_lt_succ _), by simp [Friedman.flevel, VLevel.eval]⟩)) ⟨Nat.zero_lt_succ _, by simp [Friedman.flevel, VLevel.eval]⟩⟩
  have hdisj : ∀ {γ P Q}, SmallExpr γ P → SmallExpr γ Q → SmallExpr γ (disj P Q) := fun {γ P Q} hP hQ =>
    ⟨hprop γ, himp (himp (SmallExpr.liftN (γ₁ := []) (γ₂ := γ) (γm := [1]) hP) ⟨Nat.zero_lt_succ _, by simp [Friedman.flevel, VLevel.eval]⟩)
      (himp (himp (SmallExpr.liftN (γ₁ := []) (γ₂ := γ) (γm := [1]) hQ) ⟨Nat.zero_lt_succ _, by simp [Friedman.flevel, VLevel.eval]⟩)
        ⟨Nat.zero_lt_succ _, by simp [Friedman.flevel, VLevel.eval]⟩)⟩
  have hprf : PureNat [1] (prf (bchkT natT) (numT (encExpr falseS)) (.bvar 0)) := by
    refine pureNat_ev (bchkT natT) [numT (encExpr falseS), .bvar 0] [1] ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact pureNat_numT _ _
    · exact .bvar rfl
  have hBProv : SmallExpr [] (BProvN falseS) :=
    hex (hEqN (SmallExpr.of_pureNat hprf) (SmallExpr.of_pureNat .zero))
  exact hdisj hBProv (hneg hBProv)

/-- **Headline closed exactness**: `krT ⌜X₀⌝ 0 =ₒ ⌜Realize.kr [] [] X₀⌝`. -/
theorem krT_X0_eq : Thm env Γ (krT (numT (encExpr X₀)) zero =ₒ numT (encExpr (Realize.kr [] [] X₀))) :=
  (krRzT_of_smallExpr smallExpr_X0 (fun _ => List.getD_nil) IdSt.zero_nil).1

end Exactness

end Incomplete.RealizeObj
