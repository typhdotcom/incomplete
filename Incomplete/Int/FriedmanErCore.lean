import Incomplete.Int.FriedmanObj

/-!
# Object-level proof-erasing Friedman $A$-translation `erT`

Defines `erT (encA : Nat) (e γ : VExpr)` via `SRec.srecFn` mirroring `Friedman.er` inside any
`ObjEnv env` (in particular `bounded natEnv`), and proves:
- Constructor unfolding equations (`erT_bvar`, `erT_sort`, `erT_const`, `erT_app`, `erT_lam`,
  `erT_forallE`, `erT_proj`);
- `erT_eq_trueI_of_zero`: `flevelT e γ =ₒ zero → erT encA e γ =ₒ trueIT`;
- `erT_ext` & `erT_zero_pad`: extensionality in `γ`;
- `erT_lift1`, `erT_lift1_zero`, `erT_lift_zero`: commutation with `liftT`;
- `erT_inst`, `erT_inst_zero`: commutation with `instT`;
- `erT_inst_zero_irrel` & `erT_lift1_inst_zero`: proof-slot irrelevance (`nthLvlT j γ =ₒ zero`).
-/

namespace Incomplete.FriedmanEr
open Lean4Lean
open VExpr Typing Obj PR CertRules ExprPR ExprComm CtxPR SRec CertStruct FriedmanObj

/-! ### Definition, `Inert`, `liftN`/`inst`, and typing of `erT` -/

/-- Step functional for `erT encA`. -/
private def erStep (encA : Nat) : VExpr :=
  .lam fn2Ty (.lam nat (.lam nat (
    let e := VExpr.bvar 1
    let γ := VExpr.bvar 0
    let x := div 7 e
    let r := mod 7 e
    let rc := fun a b => VExpr.app (.app (.bvar 2) a) b
    let kD := sub (flevelT (fst x) γ) (lit 1)
    let γD := S (pair kD γ)
    let γ0 := S (pair zero γ)
    let flB := flevelT (snd x) γD
    disp7 r
      -- 0: bvar
      (ifzT (nthLvlT x γ) trueIT e)
      -- 1: sort
      e
      -- 2: const
      (ifzT (flevelConstT (fst x) (snd x)) trueIT e)
      -- 3: app
      (ifzT (flevelT (fst x) γ) trueIT (tagT 7 3 (pair (rc (fst x) γ) (rc (snd x) γ))))
      -- 4: lam
      (ifzT flB trueIT
        (ifzT kD
          (tagT 7 4 (pair trueST (rc (snd x) γ0)))
          (tagT 7 4 (pair (rc (fst x) γ) (rc (snd x) γD)))))
      -- 5: forallE
      (ifzT flB trueIT
        (ifzT (sub flB (lit 1))
          (ifzT kD
            (tagT 7 5 (pair (ElT encA (rc (fst x) γ)) (ElT encA (rc (snd x) γ0))))
            (tagT 7 5 (pair (rc (fst x) γ) (ElT encA (rc (snd x) γD)))))
          (ifzT kD
            (tagT 7 5 (pair trueST (rc (snd x) γ0)))
            (tagT 7 5 (pair (rc (fst x) γ) (rc (snd x) γD))))))
      -- 6: proj
      (ifzT (flevelT (snd (snd x)) γ) trueIT
        (tagT 7 6 (pair (fst x) (pair (fst (snd x)) (rc (snd (snd x)) γ))))))))

/-- Object-level proof-erasing Friedman $A$-translation `erT encA e γ`. -/
def erT (encA : Nat) (e γ : VExpr) : VExpr := srecFn (erStep encA) e γ

private theorem inert_erStep (encA : Nat) : Inert (erStep encA) :=
  inert_of_lift1_eq (by
    simp only [erStep, div, mod, tagT, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, disp7_liftN,
      ifzT_liftN, nthLvlT_liftN, flevelT_liftN, flevelConstT_liftN, ElT_liftN, trueST_liftN,
      trueIT_liftN, add_liftN, mul_liftN, app2_liftN, fn_liftN, lit_liftN, zero_liftN,
      S_liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem erT_liftN {encA : Nat} {e γ : VExpr} {m k : Nat} :
    (erT encA e γ).liftN m k = erT encA (e.liftN m k) (γ.liftN m k) :=
  srecFn_liftN (inert_erStep encA) m k

@[obj_simp] theorem erT_inst {encA : Nat} {e γ x : VExpr} {k : Nat} :
    (erT encA e γ).inst x k = erT encA (e.inst x k) (γ.inst x k) :=
  srecFn_inst (inert_erStep encA) k

private theorem erStep_body_ty {env : Typing} [ObjEnv env] {encA : Nat} {Δ : List VExpr} :
    Tm env (nat :: nat :: fn2Ty :: Δ) (
      let e := VExpr.bvar 1
      let γ := VExpr.bvar 0
      let x := div 7 e
      let r := mod 7 e
      let rc := fun a b => VExpr.app (.app (.bvar 2) a) b
      let kD := sub (flevelT (fst x) γ) (lit 1)
      let γD := S (pair kD γ)
      let γ0 := S (pair zero γ)
      let flB := flevelT (snd x) γD
      disp7 r
        (ifzT (nthLvlT x γ) trueIT e)
        e
        (ifzT (flevelConstT (fst x) (snd x)) trueIT e)
        (ifzT (flevelT (fst x) γ) trueIT (tagT 7 3 (pair (rc (fst x) γ) (rc (snd x) γ))))
        (ifzT flB trueIT
          (ifzT kD
            (tagT 7 4 (pair trueST (rc (snd x) γ0)))
            (tagT 7 4 (pair (rc (fst x) γ) (rc (snd x) γD)))))
        (ifzT flB trueIT
          (ifzT (sub flB (lit 1))
            (ifzT kD
              (tagT 7 5 (pair (ElT encA (rc (fst x) γ)) (ElT encA (rc (snd x) γ0))))
              (tagT 7 5 (pair (rc (fst x) γ) (ElT encA (rc (snd x) γD)))))
            (ifzT kD
              (tagT 7 5 (pair trueST (rc (snd x) γ0)))
              (tagT 7 5 (pair (rc (fst x) γ) (rc (snd x) γD))))))
        (ifzT (flevelT (snd (snd x)) γ) trueIT
          (tagT 7 6 (pair (fst x) (pair (fst (snd x)) (rc (snd (snd x)) γ)))))) := by
  have hrec : ∀ {a b : VExpr}, Tm env (nat :: nat :: fn2Ty :: Δ) a → Tm env (nat :: nat :: fn2Ty :: Δ) b →
      Tm env (nat :: nat :: fn2Ty :: Δ) (.app (.app (.bvar 2) a) b) := fun ha hb => by
    have h1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType (nat :: nat :: fn2Ty :: Δ) (.bvar 2) fn2Ty) ha
    rw [inert_fn1Ty.inst] at h1
    have h2 := HasType.app h1 hb; rwa [nat_inst] at h2
  have htag : ∀ (t : Nat) {u : VExpr}, Tm env (nat :: nat :: fn2Ty :: Δ) u →
      Tm env (nat :: nat :: fn2Ty :: Δ) (tagT 7 t u) := fun t {_} hu => by
    unfold tagT; exact addTy (mulTy (litTy 7) hu) (litTy t)
  have hpair : ∀ {a b : VExpr}, Tm env (nat :: nat :: fn2Ty :: Δ) a → Tm env (nat :: nat :: fn2Ty :: Δ) b →
      Tm env (nat :: nat :: fn2Ty :: Δ) (pair a b) := fun ha hb => app2Ty (fnTy _) hb ha
  refine disp7Ty (by otype) (by otype) (by otype) (by otype) ?_ ?_ ?_ ?_
  · exact ifzTTy (by otype) trueITTy (htag 3 (hpair (hrec (by otype) (by otype)) (hrec (by otype) (by otype))))
  · exact ifzTTy (by otype) trueITTy
      (ifzTTy (by otype)
        (htag 4 (hpair trueSTTy (hrec (by otype) (by otype))))
        (htag 4 (hpair (hrec (by otype) (by otype)) (hrec (by otype) (by otype)))))
  · exact ifzTTy (by otype) trueITTy
      (ifzTTy (by otype)
        (ifzTTy (by otype)
          (htag 5 (hpair (ElTTy (hrec (by otype) (by otype))) (ElTTy (hrec (by otype) (by otype)))))
          (htag 5 (hpair (hrec (by otype) (by otype)) (ElTTy (hrec (by otype) (by otype))))))
        (ifzTTy (by otype)
          (htag 5 (hpair trueSTTy (hrec (by otype) (by otype))))
          (htag 5 (hpair (hrec (by otype) (by otype)) (hrec (by otype) (by otype))))))
  · exact ifzTTy (by otype) trueITTy (htag 6 (hpair (by otype) (hpair (by otype) (hrec (by otype) (by otype)))))

private theorem erStep_ty {env : Typing} [ObjEnv env] (encA : Nat) :
    env.HasType [] (erStep encA) (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT (erStep_body_ty (encA := encA))))

theorem erTTy {env : Typing} [ObjEnv env] {Γ : List VExpr} {encA : Nat} {e γ : VExpr}
    (he : Tm env Γ e) (hγ : Tm env Γ γ) : Tm env Γ (erT encA e γ) :=
  srecFn_ty (erStep_ty encA) he hγ

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine erTTy ?_ ?_) <;> otype))

/-! ### Unfolding and constructor equations for `erT` -/

section ErUnfold
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 800000

private theorem erStep_inst_red {encA : Nat} {h e γ : VExpr} :
    ((((let e0 := VExpr.bvar 1
        let γ0 := VExpr.bvar 0
        let x := div 7 e0
        let r := mod 7 e0
        let rc := fun a b => VExpr.app (.app (.bvar 2) a) b
        let kD := sub (flevelT (fst x) γ0) (lit 1)
        let γD := S (pair kD γ0)
        let γZ := S (pair zero γ0)
        let flB := flevelT (snd x) γD
        disp7 r
          (ifzT (nthLvlT x γ0) trueIT e0)
          e0
          (ifzT (flevelConstT (fst x) (snd x)) trueIT e0)
          (ifzT (flevelT (fst x) γ0) trueIT (tagT 7 3 (pair (rc (fst x) γ0) (rc (snd x) γ0))))
          (ifzT flB trueIT
            (ifzT kD
              (tagT 7 4 (pair trueST (rc (snd x) γZ)))
              (tagT 7 4 (pair (rc (fst x) γ0) (rc (snd x) γD)))))
          (ifzT flB trueIT
            (ifzT (sub flB (lit 1))
              (ifzT kD
                (tagT 7 5 (pair (ElT encA (rc (fst x) γ0)) (ElT encA (rc (snd x) γZ))))
                (tagT 7 5 (pair (rc (fst x) γ0) (ElT encA (rc (snd x) γD)))))
              (ifzT kD
                (tagT 7 5 (pair trueST (rc (snd x) γZ)))
                (tagT 7 5 (pair (rc (fst x) γ0) (rc (snd x) γD))))))
          (ifzT (flevelT (snd (snd x)) γ0) trueIT
            (tagT 7 6 (pair (fst x) (pair (fst (snd x)) (rc (snd (snd x)) γ0)))))).inst h 2).inst e 1).inst γ 0) =
    (let x := div 7 e
     let r := mod 7 e
     let rc := fun a b => VExpr.app (.app h a) b
     let kD := sub (flevelT (fst x) γ) (lit 1)
     let γD := S (pair kD γ)
     let γZ := S (pair zero γ)
     let flB := flevelT (snd x) γD
     disp7 r
       (ifzT (nthLvlT x γ) trueIT e)
       e
       (ifzT (flevelConstT (fst x) (snd x)) trueIT e)
       (ifzT (flevelT (fst x) γ) trueIT (tagT 7 3 (pair (rc (fst x) γ) (rc (snd x) γ))))
       (ifzT flB trueIT
         (ifzT kD
           (tagT 7 4 (pair trueST (rc (snd x) γZ)))
           (tagT 7 4 (pair (rc (fst x) γ) (rc (snd x) γD)))))
       (ifzT flB trueIT
         (ifzT (sub flB (lit 1))
           (ifzT kD
             (tagT 7 5 (pair (ElT encA (rc (fst x) γ)) (ElT encA (rc (snd x) γZ))))
             (tagT 7 5 (pair (rc (fst x) γ) (ElT encA (rc (snd x) γD)))))
           (ifzT kD
             (tagT 7 5 (pair trueST (rc (snd x) γZ)))
             (tagT 7 5 (pair (rc (fst x) γ) (rc (snd x) γD))))))
       (ifzT (flevelT (snd (snd x)) γ) trueIT
         (tagT 7 6 (pair (fst x) (pair (fst (snd x)) (rc (snd (snd x)) γ)))))) := by
  simp only [div, mod, disp7_inst, ifzT_inst, nthLvlT_inst, flevelT_inst, flevelConstT_inst,
    ElT_inst, trueST_inst, trueIT_inst, tagT, add_inst, mul_inst, app2_inst, fn_inst,
    lit_inst, zero_inst, S_inst_nr, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift, inst_inst_liftN2]

theorem pair_congr {a1 a2 b1 b2 : VExpr}
    (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2)
    (ha : Thm env Γ (a1 =ₒ a2)) (hb : Thm env Γ (b1 =ₒ b2)) :
    Thm env Γ (pair a1 b1 =ₒ pair a2 b2) := by
  have h1 := Thm.congr (f := pair (.bvar 0) b1.lift) (app2Ty (fnTy _) (weakNat hb1) (.bvar .zero)) ha1 ha2 ha
  simp only [app2_inst, fn_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at h1
  have h2 := Thm.congr (f := pair a2.lift (.bvar 0)) (app2Ty (fnTy _) (.bvar .zero) (weakNat ha2)) hb1 hb2 hb
  simp only [app2_inst, fn_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at h2
  exact Thm.trans (app2Ty (fnTy _) hb1 ha1) (app2Ty (fnTy _) hb1 ha2) (app2Ty (fnTy _) hb2 ha2) h1 h2

theorem tagT7_congr (t : Nat) {u1 u2 : VExpr} (hu1 : Tm env Γ u1) (hu2 : Tm env Γ u2)
    (hu : Thm env Γ (u1 =ₒ u2)) : Thm env Γ (tagT 7 t u1 =ₒ tagT 7 t u2) := by
  have h := Thm.congr (f := tagT 7 t (.bvar 0)) (by unfold tagT; exact addTy (mulTy (litTy 7) (.bvar .zero)) (litTy t)) hu1 hu2 hu
  simpa only [tagT, add_inst, mul_inst, lit_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] using h

theorem ElT_congr (encA : Nat) {p1 p2 : VExpr} (hp1 : Tm env Γ p1) (hp2 : Tm env Γ p2)
    (hp : Thm env Γ (p1 =ₒ p2)) : Thm env Γ (ElT encA p1 =ₒ ElT encA p2) := by
  have h := Thm.congr (f := ElT encA (.bvar 0)) (ElTTy (.bvar .zero)) hp1 hp2 hp
  simpa only [ElT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] using h

private theorem ifzT_congr3 {c1 c2 a1 a2 b1 b2 : VExpr}
    (hc1 : Tm env Γ c1) (hc2 : Tm env Γ c2) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2)
    (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2)
    (ec : Thm env Γ (c1 =ₒ c2)) (ea : Thm env Γ (a1 =ₒ a2)) (eb : Thm env Γ (b1 =ₒ b2)) :
    Thm env Γ (ifzT c1 a1 b1 =ₒ ifzT c2 a2 b2) :=
  Thm.trans (ifzTTy hc1 ha1 hb1) (ifzTTy hc2 ha1 hb1) (ifzTTy hc2 ha2 hb2)
    (ifzT_congr_c hc1 hc2 ha1 hb1 ec) (ifzT_congr hc2 ha1 ha2 hb1 hb2 ea eb)

private theorem fst_congr {a1 a2 : VExpr} (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2)
    (ha : Thm env Γ (a1 =ₒ a2)) : Thm env Γ (fst a1 =ₒ fst a2) := by
  have h := Thm.congr (f := fst (.bvar 0)) (by otype) ha1 ha2 ha
  simpa only [fst, app2_inst, fn_inst, zero_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] using h

private theorem snd_congr {a1 a2 : VExpr} (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2)
    (ha : Thm env Γ (a1 =ₒ a2)) : Thm env Γ (snd a1 =ₒ snd a2) := by
  have h := Thm.congr (f := snd (.bvar 0)) (by otype) ha1 ha2 ha
  simpa only [snd, app2_inst, fn_inst, zero_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] using h

private theorem sub1_congr {a1 a2 : VExpr} (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2)
    (ha : Thm env Γ (a1 =ₒ a2)) : Thm env Γ (sub a1 (lit 1) =ₒ sub a2 (lit 1)) := by
  have h := Thm.congr (f := sub (.bvar 0) (lit 1)) (by otype) ha1 ha2 ha
  simpa only [sub_inst_nr, lit_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] using h

private theorem S_congr {a1 a2 : VExpr} (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2)
    (ha : Thm env Γ (a1 =ₒ a2)) : Thm env Γ (S a1 =ₒ S a2) := by
  have h := Thm.congr (f := S (.bvar 0)) (STy (.bvar .zero)) ha1 ha2 ha
  simpa only [S_inst_nr, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] using h

private theorem flevelT_congr {e1 e2 γ1 γ2 : VExpr}
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hγ1 : Tm env Γ γ1) (hγ2 : Tm env Γ γ2)
    (he : Thm env Γ (e1 =ₒ e2)) (hγ : Thm env Γ (γ1 =ₒ γ2)) :
    Thm env Γ (flevelT e1 γ1 =ₒ flevelT e2 γ2) := by
  have h1 := Thm.congr (f := flevelT (.bvar 0) γ1.lift) (by otype) he1 he2 he
  simp only [flevelT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at h1
  have h2 := Thm.congr (f := flevelT e2.lift (.bvar 0)) (by otype) hγ1 hγ2 hγ
  simp only [flevelT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at h2
  exact Thm.trans (by otype) (by otype) (by otype) h1 h2

private theorem erT_congr (encA : Nat) {e1 e2 γ1 γ2 : VExpr}
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hγ1 : Tm env Γ γ1) (hγ2 : Tm env Γ γ2)
    (he : Thm env Γ (e1 =ₒ e2)) (hγ : Thm env Γ (γ1 =ₒ γ2)) :
    Thm env Γ (erT encA e1 γ1 =ₒ erT encA e2 γ2) := by
  have h1 := Thm.congr (f := erT encA (.bvar 0) γ1.lift) (by otype) he1 he2 he
  simp only [erT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at h1
  have h2 := Thm.congr (f := erT encA e2.lift (.bvar 0)) (by otype) hγ1 hγ2 hγ
  simp only [erT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at h2
  exact Thm.trans (by otype) (by otype) (by otype) h1 h2

theorem erT_app_congr {fl1 fl2 ef1 ef2 ea1 ea2 : VExpr}
    (hfl1 : Tm env Γ fl1) (hfl2 : Tm env Γ fl2) (hef1 : Tm env Γ ef1) (hef2 : Tm env Γ ef2)
    (hea1 : Tm env Γ ea1) (hea2 : Tm env Γ ea2)
    (efl : Thm env Γ (fl1 =ₒ fl2)) (eef : Thm env Γ (ef1 =ₒ ef2)) (eea : Thm env Γ (ea1 =ₒ ea2)) :
    Thm env Γ (ifzT fl1 trueIT (tagT 7 3 (pair ef1 ea1)) =ₒ
      ifzT fl2 trueIT (tagT 7 3 (pair ef2 ea2))) :=
  ifzT_congr3 hfl1 hfl2 trueITTy trueITTy (by otype) (by otype) efl (Thm.refl trueITTy)
    (tagT7_congr 3 (by otype) (by otype) (pair_congr hef1 hef2 hea1 hea2 eef eea))

theorem erT_proj_congr {s i fl1 fl2 ee1 ee2 : VExpr}
    (hs : Tm env Γ s) (hi : Tm env Γ i)
    (hfl1 : Tm env Γ fl1) (hfl2 : Tm env Γ fl2) (hee1 : Tm env Γ ee1) (hee2 : Tm env Γ ee2)
    (efl : Thm env Γ (fl1 =ₒ fl2)) (eee : Thm env Γ (ee1 =ₒ ee2)) :
    Thm env Γ (ifzT fl1 trueIT (tagT 7 6 (pair s (pair i ee1))) =ₒ
      ifzT fl2 trueIT (tagT 7 6 (pair s (pair i ee2)))) :=
  ifzT_congr3 hfl1 hfl2 trueITTy trueITTy (by otype) (by otype) efl (Thm.refl trueITTy)
    (tagT7_congr 6 (by otype) (by otype) (pair_congr hs hs (by otype) (by otype) (Thm.refl hs)
      (pair_congr hi hi hee1 hee2 (Thm.refl hi) eee)))

theorem erT_lam_congr {flb1 flb2 kD1 kD2 eD1 eD2 eb01 eb02 ebD1 ebD2 : VExpr}
    (hflb1 : Tm env Γ flb1) (hflb2 : Tm env Γ flb2) (hkD1 : Tm env Γ kD1) (hkD2 : Tm env Γ kD2)
    (heD1 : Tm env Γ eD1) (heD2 : Tm env Γ eD2) (heb01 : Tm env Γ eb01) (heb02 : Tm env Γ eb02)
    (hebD1 : Tm env Γ ebD1) (hebD2 : Tm env Γ ebD2)
    (eflb : Thm env Γ (flb1 =ₒ flb2)) (ekD : Thm env Γ (kD1 =ₒ kD2))
    (eeD : Thm env Γ (eD1 =ₒ eD2)) (eeb0 : Thm env Γ (eb01 =ₒ eb02)) (eebD : Thm env Γ (ebD1 =ₒ ebD2)) :
    Thm env Γ (ifzT flb1 trueIT (ifzT kD1 (tagT 7 4 (pair trueST eb01)) (tagT 7 4 (pair eD1 ebD1))) =ₒ
      ifzT flb2 trueIT (ifzT kD2 (tagT 7 4 (pair trueST eb02)) (tagT 7 4 (pair eD2 ebD2)))) :=
  ifzT_congr3 hflb1 hflb2 trueITTy trueITTy (by otype) (by otype) eflb (Thm.refl trueITTy)
    (ifzT_congr3 hkD1 hkD2 (by otype) (by otype) (by otype) (by otype) ekD
      (tagT7_congr 4 (by otype) (by otype) (pair_congr trueSTTy trueSTTy heb01 heb02 (Thm.refl trueSTTy) eeb0))
      (tagT7_congr 4 (by otype) (by otype) (pair_congr heD1 heD2 hebD1 hebD2 eeD eebD)))

theorem erT_forallE_congr {encA : Nat} {flB1 flB2 kD1 kD2 eD1 eD2 eB01 eB02 eBD1 eBD2 : VExpr}
    (hflB1 : Tm env Γ flB1) (hflB2 : Tm env Γ flB2) (hkD1 : Tm env Γ kD1) (hkD2 : Tm env Γ kD2)
    (heD1 : Tm env Γ eD1) (heD2 : Tm env Γ eD2) (heB01 : Tm env Γ eB01) (heB02 : Tm env Γ eB02)
    (heBD1 : Tm env Γ eBD1) (heBD2 : Tm env Γ eBD2)
    (eflB : Thm env Γ (flB1 =ₒ flB2)) (ekD : Thm env Γ (kD1 =ₒ kD2))
    (eeD : Thm env Γ (eD1 =ₒ eD2)) (eeB0 : Thm env Γ (eB01 =ₒ eB02)) (eeBD : Thm env Γ (eBD1 =ₒ eBD2)) :
    Thm env Γ (ifzT flB1 trueIT
        (ifzT (sub flB1 (lit 1))
          (ifzT kD1 (tagT 7 5 (pair (ElT encA eD1) (ElT encA eB01))) (tagT 7 5 (pair eD1 (ElT encA eBD1))))
          (ifzT kD1 (tagT 7 5 (pair trueST eB01)) (tagT 7 5 (pair eD1 eBD1)))) =ₒ
      ifzT flB2 trueIT
        (ifzT (sub flB2 (lit 1))
          (ifzT kD2 (tagT 7 5 (pair (ElT encA eD2) (ElT encA eB02))) (tagT 7 5 (pair eD2 (ElT encA eBD2))))
          (ifzT kD2 (tagT 7 5 (pair trueST eB02)) (tagT 7 5 (pair eD2 eBD2))))) :=
  ifzT_congr3 hflB1 hflB2 trueITTy trueITTy (by otype) (by otype) eflB (Thm.refl trueITTy)
    (ifzT_congr3 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      (sub1_congr hflB1 hflB2 eflB)
      (ifzT_congr3 hkD1 hkD2 (by otype) (by otype) (by otype) (by otype) ekD
        (tagT7_congr 5 (by otype) (by otype) (pair_congr (ElTTy heD1) (ElTTy heD2) (ElTTy heB01) (ElTTy heB02)
          (ElT_congr encA heD1 heD2 eeD) (ElT_congr encA heB01 heB02 eeB0)))
        (tagT7_congr 5 (by otype) (by otype) (pair_congr heD1 heD2 (ElTTy heBD1) (ElTTy heBD2)
          eeD (ElT_congr encA heBD1 heBD2 eeBD))))
      (ifzT_congr3 hkD1 hkD2 (by otype) (by otype) (by otype) (by otype) ekD
        (tagT7_congr 5 (by otype) (by otype) (pair_congr trueSTTy trueSTTy heB01 heB02 (Thm.refl trueSTTy) eeB0))
        (tagT7_congr 5 (by otype) (by otype) (pair_congr heD1 heD2 heBD1 heBD2 eeD eeBD))))

private theorem erStep_hty_b {encA : Nat} {Δ' : List VExpr} {h e' γ' : VExpr}
    (he' : Tm env Δ' e') (hγ' : Tm env Δ' γ')
    (hh : ∀ {a b}, Tm env Δ' a → Tm env Δ' b → Tm env Δ' (.app (.app h a) b)) :
    (Tm env Δ' (ifzT (flevelT (fst (div 7 e')) γ') trueIT
      (tagT 7 3 (pair (.app (.app h (fst (div 7 e'))) γ') (.app (.app h (snd (div 7 e'))) γ'))))) ∧
    (Tm env Δ' (ifzT (flevelT (snd (div 7 e')) (S (pair (sub (flevelT (fst (div 7 e')) γ') (lit 1)) γ'))) trueIT
      (ifzT (sub (flevelT (fst (div 7 e')) γ') (lit 1))
        (tagT 7 4 (pair trueST (.app (.app h (snd (div 7 e'))) (S (pair zero γ')))))
        (tagT 7 4 (pair (.app (.app h (fst (div 7 e'))) γ') (.app (.app h (snd (div 7 e'))) (S (pair (sub (flevelT (fst (div 7 e')) γ') (lit 1)) γ')))))))) ∧
    (Tm env Δ' (ifzT (flevelT (snd (div 7 e')) (S (pair (sub (flevelT (fst (div 7 e')) γ') (lit 1)) γ'))) trueIT
      (ifzT (sub (flevelT (snd (div 7 e')) (S (pair (sub (flevelT (fst (div 7 e')) γ') (lit 1)) γ'))) (lit 1))
        (ifzT (sub (flevelT (fst (div 7 e')) γ') (lit 1))
          (tagT 7 5 (pair (ElT encA (.app (.app h (fst (div 7 e'))) γ')) (ElT encA (.app (.app h (snd (div 7 e'))) (S (pair zero γ'))))))
          (tagT 7 5 (pair (.app (.app h (fst (div 7 e'))) γ') (ElT encA (.app (.app h (snd (div 7 e'))) (S (pair (sub (flevelT (fst (div 7 e')) γ') (lit 1)) γ')))))))
        (ifzT (sub (flevelT (fst (div 7 e')) γ') (lit 1))
          (tagT 7 5 (pair trueST (.app (.app h (snd (div 7 e'))) (S (pair zero γ')))))
          (tagT 7 5 (pair (.app (.app h (fst (div 7 e'))) γ') (.app (.app h (snd (div 7 e'))) (S (pair (sub (flevelT (fst (div 7 e')) γ') (lit 1)) γ'))))))))) ∧
    (Tm env Δ' (ifzT (flevelT (snd (snd (div 7 e'))) γ') trueIT
      (tagT 7 6 (pair (fst (div 7 e')) (pair (fst (snd (div 7 e'))) (.app (.app h (snd (snd (div 7 e')))) γ')))))) := by
  have htg' : ∀ (k : Nat) {u : VExpr}, Tm env Δ' u → Tm env Δ' (tagT 7 k u) := fun k {_} hu => by
    unfold tagT; exact addTy (mulTy (litTy 7) hu) (litTy k)
  have hpr : ∀ {a b : VExpr}, Tm env Δ' a → Tm env Δ' b → Tm env Δ' (pair a b) := fun ha hb => app2Ty (fnTy _) hb ha
  refine ⟨ifzTTy (by otype) trueITTy (htg' 3 (hpr (hh (by otype) hγ') (hh (by otype) hγ'))),
    ifzTTy (by otype) trueITTy (ifzTTy (by otype)
      (htg' 4 (hpr trueSTTy (hh (by otype) (by otype))))
      (htg' 4 (hpr (hh (by otype) hγ') (hh (by otype) (by otype))))),
    ifzTTy (by otype) trueITTy (ifzTTy (by otype)
      (ifzTTy (by otype)
        (htg' 5 (hpr (ElTTy (hh (by otype) hγ')) (ElTTy (hh (by otype) (by otype)))))
        (htg' 5 (hpr (hh (by otype) hγ') (ElTTy (hh (by otype) (by otype))))))
      (ifzTTy (by otype)
        (htg' 5 (hpr trueSTTy (hh (by otype) (by otype))))
        (htg' 5 (hpr (hh (by otype) hγ') (hh (by otype) (by otype)))))),
    ifzTTy (by otype) trueITTy (htg' 6 (hpr (by otype) (hpr (by otype) (hh (by otype) hγ'))))⟩

private theorem erStep_hbr_congr {encA : Nat} {Δ' : List VExpr} {e' γ' : VExpr}
    (he' : Tm env Δ' e') (hγ' : Tm env Δ' γ')
    {f1 f2 g1 g2 b0_1 b0_2 bD_1 bD_2 e6_1 e6_2 : VExpr}
    (hf1 : Tm env Δ' f1) (hf2 : Tm env Δ' f2) (hg1 : Tm env Δ' g1) (hg2 : Tm env Δ' g2)
    (hb01 : Tm env Δ' b0_1) (hb02 : Tm env Δ' b0_2) (hbD1 : Tm env Δ' bD_1) (hbD2 : Tm env Δ' bD_2)
    (he61 : Tm env Δ' e6_1) (he62 : Tm env Δ' e6_2)
    (ef : Thm env Δ' (f1 =ₒ f2)) (eg : Thm env Δ' (g1 =ₒ g2)) (eb0 : Thm env Δ' (b0_1 =ₒ b0_2))
    (ebD : Thm env Δ' (bD_1 =ₒ bD_2)) (ee6 : Thm env Δ' (e6_1 =ₒ e6_2)) :
    (Thm env Δ' (ifzT (flevelT (fst (div 7 e')) γ') trueIT (tagT 7 3 (pair f1 g1)) =ₒ
        ifzT (flevelT (fst (div 7 e')) γ') trueIT (tagT 7 3 (pair f2 g2)))) ∧
    (Thm env Δ' (ifzT (flevelT (snd (div 7 e')) (S (pair (sub (flevelT (fst (div 7 e')) γ') (lit 1)) γ'))) trueIT
          (ifzT (sub (flevelT (fst (div 7 e')) γ') (lit 1)) (tagT 7 4 (pair trueST b0_1)) (tagT 7 4 (pair f1 bD_1))) =ₒ
        ifzT (flevelT (snd (div 7 e')) (S (pair (sub (flevelT (fst (div 7 e')) γ') (lit 1)) γ'))) trueIT
          (ifzT (sub (flevelT (fst (div 7 e')) γ') (lit 1)) (tagT 7 4 (pair trueST b0_2)) (tagT 7 4 (pair f2 bD_2))))) ∧
    (Thm env Δ' (ifzT (flevelT (snd (div 7 e')) (S (pair (sub (flevelT (fst (div 7 e')) γ') (lit 1)) γ'))) trueIT
          (ifzT (sub (flevelT (snd (div 7 e')) (S (pair (sub (flevelT (fst (div 7 e')) γ') (lit 1)) γ'))) (lit 1))
            (ifzT (sub (flevelT (fst (div 7 e')) γ') (lit 1))
              (tagT 7 5 (pair (ElT encA f1) (ElT encA b0_1))) (tagT 7 5 (pair f1 (ElT encA bD_1))))
            (ifzT (sub (flevelT (fst (div 7 e')) γ') (lit 1))
              (tagT 7 5 (pair trueST b0_1)) (tagT 7 5 (pair f1 bD_1)))) =ₒ
        ifzT (flevelT (snd (div 7 e')) (S (pair (sub (flevelT (fst (div 7 e')) γ') (lit 1)) γ'))) trueIT
          (ifzT (sub (flevelT (snd (div 7 e')) (S (pair (sub (flevelT (fst (div 7 e')) γ') (lit 1)) γ'))) (lit 1))
            (ifzT (sub (flevelT (fst (div 7 e')) γ') (lit 1))
              (tagT 7 5 (pair (ElT encA f2) (ElT encA b0_2))) (tagT 7 5 (pair f2 (ElT encA bD_2))))
            (ifzT (sub (flevelT (fst (div 7 e')) γ') (lit 1))
              (tagT 7 5 (pair trueST b0_2)) (tagT 7 5 (pair f2 bD_2)))))) ∧
    (Thm env Δ' (ifzT (flevelT (snd (snd (div 7 e'))) γ') trueIT (tagT 7 6 (pair (fst (div 7 e')) (pair (fst (snd (div 7 e'))) e6_1))) =ₒ
        ifzT (flevelT (snd (snd (div 7 e'))) γ') trueIT (tagT 7 6 (pair (fst (div 7 e')) (pair (fst (snd (div 7 e'))) e6_2))))) := by
  have htg' : ∀ (k : Nat) {u : VExpr}, Tm env Δ' u → Tm env Δ' (tagT 7 k u) := fun k {_} hu => by
    unfold tagT; exact addTy (mulTy (litTy 7) hu) (litTy k)
  have hpr : ∀ {a b : VExpr}, Tm env Δ' a → Tm env Δ' b → Tm env Δ' (pair a b) := fun ha hb => app2Ty (fnTy _) hb ha
  have hkD : Tm env Δ' (sub (flevelT (fst (div 7 e')) γ') (lit 1)) := by otype
  have hflB : Tm env Δ' (flevelT (snd (div 7 e')) (S (pair (sub (flevelT (fst (div 7 e')) γ') (lit 1)) γ'))) := by otype
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ifzT_congr_b (by otype) trueITTy (htg' 3 (hpr hf1 hg1)) (htg' 3 (hpr hf2 hg2))
      (tagT7_congr 3 (hpr hf1 hg1) (hpr hf2 hg2) (pair_congr hf1 hf2 hg1 hg2 ef eg))
  · exact ifzT_congr_b hflB trueITTy
      (ifzTTy hkD (htg' 4 (hpr trueSTTy hb01)) (htg' 4 (hpr hf1 hbD1)))
      (ifzTTy hkD (htg' 4 (hpr trueSTTy hb02)) (htg' 4 (hpr hf2 hbD2)))
      (ifzT_congr hkD (htg' 4 (hpr trueSTTy hb01)) (htg' 4 (hpr trueSTTy hb02))
        (htg' 4 (hpr hf1 hbD1)) (htg' 4 (hpr hf2 hbD2))
        (tagT7_congr 4 (hpr trueSTTy hb01) (hpr trueSTTy hb02) (pair_congr trueSTTy trueSTTy hb01 hb02 (Thm.refl trueSTTy) eb0))
        (tagT7_congr 4 (hpr hf1 hbD1) (hpr hf2 hbD2) (pair_congr hf1 hf2 hbD1 hbD2 ef ebD)))
  · have h5a := ifzT_congr hkD
      (htg' 5 (hpr (ElTTy hf1) (ElTTy hb01))) (htg' 5 (hpr (ElTTy hf2) (ElTTy hb02)))
      (htg' 5 (hpr hf1 (ElTTy hbD1))) (htg' 5 (hpr hf2 (ElTTy hbD2)))
      (tagT7_congr 5 (hpr (ElTTy hf1) (ElTTy hb01)) (hpr (ElTTy hf2) (ElTTy hb02))
        (pair_congr (ElTTy hf1) (ElTTy hf2) (ElTTy hb01) (ElTTy hb02) (ElT_congr encA hf1 hf2 ef) (ElT_congr encA hb01 hb02 eb0)))
      (tagT7_congr 5 (hpr hf1 (ElTTy hbD1)) (hpr hf2 (ElTTy hbD2))
        (pair_congr hf1 hf2 (ElTTy hbD1) (ElTTy hbD2) ef (ElT_congr encA hbD1 hbD2 ebD)))
    have h5b := ifzT_congr hkD
      (htg' 5 (hpr trueSTTy hb01)) (htg' 5 (hpr trueSTTy hb02))
      (htg' 5 (hpr hf1 hbD1)) (htg' 5 (hpr hf2 hbD2))
      (tagT7_congr 5 (hpr trueSTTy hb01) (hpr trueSTTy hb02) (pair_congr trueSTTy trueSTTy hb01 hb02 (Thm.refl trueSTTy) eb0))
      (tagT7_congr 5 (hpr hf1 hbD1) (hpr hf2 hbD2) (pair_congr hf1 hf2 hbD1 hbD2 ef ebD))
    have h5ab := ifzT_congr (by otype : Tm env Δ' (sub (flevelT (snd (div 7 e')) (S (pair (sub (flevelT (fst (div 7 e')) γ') (lit 1)) γ'))) (lit 1)))
      (ifzTTy hkD (htg' 5 (hpr (ElTTy hf1) (ElTTy hb01))) (htg' 5 (hpr hf1 (ElTTy hbD1))))
      (ifzTTy hkD (htg' 5 (hpr (ElTTy hf2) (ElTTy hb02))) (htg' 5 (hpr hf2 (ElTTy hbD2))))
      (ifzTTy hkD (htg' 5 (hpr trueSTTy hb01)) (htg' 5 (hpr hf1 hbD1)))
      (ifzTTy hkD (htg' 5 (hpr trueSTTy hb02)) (htg' 5 (hpr hf2 hbD2)))
      h5a h5b
    exact ifzT_congr_b hflB trueITTy
      (ifzTTy (by otype) (ifzTTy hkD (htg' 5 (hpr (ElTTy hf1) (ElTTy hb01))) (htg' 5 (hpr hf1 (ElTTy hbD1))))
        (ifzTTy hkD (htg' 5 (hpr trueSTTy hb01)) (htg' 5 (hpr hf1 hbD1))))
      (ifzTTy (by otype) (ifzTTy hkD (htg' 5 (hpr (ElTTy hf2) (ElTTy hb02))) (htg' 5 (hpr hf2 (ElTTy hbD2))))
        (ifzTTy hkD (htg' 5 (hpr trueSTTy hb02)) (htg' 5 (hpr hf2 hbD2))))
      h5ab
  · exact ifzT_congr_b (by otype) trueITTy
      (htg' 6 (hpr (by otype) (hpr (by otype) he61))) (htg' 6 (hpr (by otype) (hpr (by otype) he62)))
      (tagT7_congr 6 (hpr (by otype) (hpr (by otype) he61)) (hpr (by otype) (hpr (by otype) he62))
        (pair_congr (by otype) (by otype) (hpr (by otype) he61) (hpr (by otype) he62) (Thm.refl (by otype))
          (pair_congr (by otype) (by otype) he61 he62 (Thm.refl (by otype)) ee6)))

private theorem erStep_ext {encA : Nat} {Δ : List VExpr} {f g e γ : VExpr}
    (hf : env.HasType Δ f fn2Ty) (hg : env.HasType Δ g fn2Ty) (he : Tm env Δ e) (hγ : Tm env Δ γ)
    (hagree : Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ γ', .app (.app f.lift.lift e') γ' =ₒ .app (.app g.lift.lift e') γ')) :
    Thm env Δ (.app (.app (.app (erStep encA) f) e) γ =ₒ .app (.app (.app (erStep encA) g) e) γ) := by
  have app_ty : ∀ {Δ' : List VExpr} {h a b : VExpr}, env.HasType Δ' h fn2Ty → Tm env Δ' a → Tm env Δ' b →
      Tm env Δ' (.app (.app h a) b) := fun hh ha hb => by
    have t1 := HasType.app hh ha; rw [inert_fn1Ty.inst] at t1
    have t2 := HasType.app t1 hb; rwa [nat_inst] at t2
  have bf := beta_srecFn (erStep_body_ty (encA := encA)) hf he hγ
  have bg := beta_srecFn (erStep_body_ty (encA := encA)) hg he hγ
  rw [erStep_inst_red] at bf bg
  obtain ⟨tf3d, tf4d, tf5d, tf6d⟩ := erStep_hty_b (encA := encA) he hγ (fun ha hb => app_ty hf ha hb)
  obtain ⟨tg3d, tg4d, tg5d, tg6d⟩ := erStep_hty_b (encA := encA) he hγ (fun ha hb => app_ty hg ha hb)
  have h0d : Tm env Δ (ifzT (nthLvlT (div 7 e) γ) trueIT e) := by otype
  have h2d : Tm env Δ (ifzT (flevelConstT (fst (div 7 e)) (snd (div 7 e))) trueIT e) := by otype
  have hdf := disp7Ty (by otype : Tm env Δ (mod 7 e)) h0d he h2d tf3d tf4d tf5d tf6d
  have hdg := disp7Ty (by otype : Tm env Δ (mod 7 e)) h0d he h2d tg3d tg4d tg5d tg6d
  have hmid : Thm env Δ (
      (let x := div 7 e; let r := mod 7 e; let rc := fun a b => VExpr.app (.app f a) b
       let kD := sub (flevelT (fst x) γ) (lit 1); let γD := S (pair kD γ); let γZ := S (pair zero γ); let flB := flevelT (snd x) γD
       disp7 r (ifzT (nthLvlT x γ) trueIT e) e (ifzT (flevelConstT (fst x) (snd x)) trueIT e)
         (ifzT (flevelT (fst x) γ) trueIT (tagT 7 3 (pair (rc (fst x) γ) (rc (snd x) γ))))
         (ifzT flB trueIT (ifzT kD (tagT 7 4 (pair trueST (rc (snd x) γZ))) (tagT 7 4 (pair (rc (fst x) γ) (rc (snd x) γD)))))
         (ifzT flB trueIT (ifzT (sub flB (lit 1))
           (ifzT kD (tagT 7 5 (pair (ElT encA (rc (fst x) γ)) (ElT encA (rc (snd x) γZ)))) (tagT 7 5 (pair (rc (fst x) γ) (ElT encA (rc (snd x) γD)))))
           (ifzT kD (tagT 7 5 (pair trueST (rc (snd x) γZ))) (tagT 7 5 (pair (rc (fst x) γ) (rc (snd x) γD))))))
         (ifzT (flevelT (snd (snd x)) γ) trueIT (tagT 7 6 (pair (fst x) (pair (fst (snd x)) (rc (snd (snd x)) γ)))))) =ₒ
      (let x := div 7 e; let r := mod 7 e; let rc := fun a b => VExpr.app (.app g a) b
       let kD := sub (flevelT (fst x) γ) (lit 1); let γD := S (pair kD γ); let γZ := S (pair zero γ); let flB := flevelT (snd x) γD
       disp7 r (ifzT (nthLvlT x γ) trueIT e) e (ifzT (flevelConstT (fst x) (snd x)) trueIT e)
         (ifzT (flevelT (fst x) γ) trueIT (tagT 7 3 (pair (rc (fst x) γ) (rc (snd x) γ))))
         (ifzT flB trueIT (ifzT kD (tagT 7 4 (pair trueST (rc (snd x) γZ))) (tagT 7 4 (pair (rc (fst x) γ) (rc (snd x) γD)))))
         (ifzT flB trueIT (ifzT (sub flB (lit 1))
           (ifzT kD (tagT 7 5 (pair (ElT encA (rc (fst x) γ)) (ElT encA (rc (snd x) γZ)))) (tagT 7 5 (pair (rc (fst x) γ) (ElT encA (rc (snd x) γD)))))
           (ifzT kD (tagT 7 5 (pair trueST (rc (snd x) γZ))) (tagT 7 5 (pair (rc (fst x) γ) (rc (snd x) γD))))))
         (ifzT (flevelT (snd (snd x)) γ) trueIT (tagT 7 6 (pair (fst x) (pair (fst (snd x)) (rc (snd (snd x)) γ))))))) := by
    have hmod_lt : Thm env Δ (mod 7 e <ₒ lit 7) :=
      Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
    refine Bimodal.cases_lt_lit 7 (by otype : Tm env Δ (mod 7 e)) (EqNTy hdf hdg) hmod_lt fun t ht => ?_
    refine Thm.introH (by otype) fun htag => ?_
    onorm_c at htag
    simp only [VExpr_lift_nr, obj_simp]
    have hf1 : env.HasType ((mod 7 e =ₒ lit t) :: Δ) f.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf.weak (B := mod 7 e =ₒ lit t)
    have hg1 : env.HasType ((mod 7 e =ₒ lit t) :: Δ) g.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hg.weak (B := mod 7 e =ₒ lit t)
    have he1 : Tm env ((mod 7 e =ₒ lit t) :: Δ) e.lift := weakNat he
    have hγ1 : Tm env ((mod 7 e =ₒ lit t) :: Δ) γ.lift := weakNat hγ
    have useAg : ∀ {a b : VExpr}, Tm env ((mod 7 e =ₒ lit t) :: Δ) a → Tm env ((mod 7 e =ₒ lit t) :: Δ) b →
        Thm env ((mod 7 e =ₒ lit t) :: Δ) (a <ₒ e.lift) →
        Thm env ((mod 7 e =ₒ lit t) :: Δ) (.app (.app f.lift a) b =ₒ .app (.app g.lift a) b) := fun {a b} ha hb hlt => by
      have ha1 := hagree.weak (A := mod 7 e =ₒ lit t)
      have s1 := Thm.allE ha1 ha
      have s1' : Thm env ((mod 7 e =ₒ lit t) :: Δ) (a <ₒ e.lift →ₒ ∀ₒ γ', .app (.app f.lift.lift a.lift) γ' =ₒ .app (.app g.lift.lift a.lift) γ') := by
        simpa only [obj_simp, inst_lift_succ, liftN_lift_succ, inst_lift] using s1
      have s2 := Thm.allE (s1'.mp hlt) hb
      simpa only [obj_simp, inst_lift] using s2
    have htf : ∀ {a b : VExpr}, Tm env ((mod 7 e =ₒ lit t) :: Δ) a → Tm env ((mod 7 e =ₒ lit t) :: Δ) b →
        Tm env ((mod 7 e =ₒ lit t) :: Δ) (.app (.app f.lift a) b) := fun ha hb => app_ty hf1 ha hb
    have htg : ∀ {a b : VExpr}, Tm env ((mod 7 e =ₒ lit t) :: Δ) a → Tm env ((mod 7 e =ₒ lit t) :: Δ) b →
        Tm env ((mod 7 e =ₒ lit t) :: Δ) (.app (.app g.lift a) b) := fun ha hb => app_ty hg1 ha hb
    obtain ⟨tf3, tf4, tf5, tf6⟩ := erStep_hty_b (encA := encA) he1 hγ1 htf
    obtain ⟨tg3, tg4, tg5, tg6⟩ := erStep_hty_b (encA := encA) he1 hγ1 htg
    have hmod_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (mod 7 e.lift) := by otype
    have h0_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (ifzT (nthLvlT (div 7 e.lift) γ.lift) trueIT e.lift) := by otype
    have h2_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (ifzT (flevelConstT (fst (div 7 e.lift)) (snd (div 7 e.lift))) trueIT e.lift) := by otype
    have hdisp_f := disp7Ty hmod_ty h0_ty he1 h2_ty tf3 tf4 tf5 tf6
    have hdisp_g := disp7Ty hmod_ty h0_ty he1 h2_ty tg3 tg4 tg5 tg6
    have htag1 : Thm env ((mod 7 e =ₒ lit t) :: Δ) (mod 7 e.lift =ₒ lit t) := by simpa only [VExpr_lift_nr, obj_simp] using htag
    have hfst_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (fst (div 7 e.lift)) := by otype
    have hsnd_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (snd (div 7 e.lift)) := by otype
    have hss_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (snd (snd (div 7 e.lift))) := by otype
    have hγZ_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (S (pair zero γ.lift)) := by otype
    have hγD_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (S (pair (sub (flevelT (fst (div 7 e.lift)) γ.lift) (lit 1)) γ.lift)) := by otype
    match t, ht with
    | 0, _ =>
      have df := disp7_0 hmod_ty h0_ty he1 h2_ty tf3 tf4 tf5 tf6 htag1
      have dg := disp7_0 hmod_ty h0_ty he1 h2_ty tg3 tg4 tg5 tg6 htag1
      exact Thm.trans hdisp_f h0_ty hdisp_g df (Thm.symm hdisp_g h0_ty dg)
    | 1, _ =>
      have df := disp7_1 hmod_ty h0_ty he1 h2_ty tf3 tf4 tf5 tf6 htag1
      have dg := disp7_1 hmod_ty h0_ty he1 h2_ty tg3 tg4 tg5 tg6 htag1
      exact Thm.trans hdisp_f he1 hdisp_g df (Thm.symm hdisp_g he1 dg)
    | 2, _ =>
      have df := disp7_2 hmod_ty h0_ty he1 h2_ty tf3 tf4 tf5 tf6 htag1
      have dg := disp7_2 hmod_ty h0_ty he1 h2_ty tg3 tg4 tg5 tg6 htag1
      exact Thm.trans hdisp_f h2_ty hdisp_g df (Thm.symm hdisp_g h2_ty dg)
    | 3, _ =>
      have hlt_x := tag7_sub_lt (by decide) (by decide) he1 htag1
      have ef := useAg hfst_ty hγ1 (lt_of_le_of_lt hfst_ty (by otype) he1 (Obj.fst_le (by otype)) hlt_x)
      have eg := useAg hsnd_ty hγ1 (lt_of_le_of_lt hsnd_ty (by otype) he1 (Obj.snd_le (by otype)) hlt_x)
      have hbr := (erStep_hbr_congr (encA := encA) he1 hγ1 (htf hfst_ty hγ1) (htg hfst_ty hγ1) (htf hsnd_ty hγ1) (htg hsnd_ty hγ1)
        Obj.zeroTy Obj.zeroTy Obj.zeroTy Obj.zeroTy Obj.zeroTy Obj.zeroTy
        ef eg (Thm.refl Obj.zeroTy) (Thm.refl Obj.zeroTy) (Thm.refl Obj.zeroTy)).1
      have df := disp7_3 hmod_ty h0_ty he1 h2_ty tf3 tf4 tf5 tf6 htag1
      have dg := disp7_3 hmod_ty h0_ty he1 h2_ty tg3 tg4 tg5 tg6 htag1
      exact Thm.trans hdisp_f tf3 hdisp_g df (Thm.trans tf3 tg3 hdisp_g hbr (Thm.symm hdisp_g tg3 dg))
    | 4, _ =>
      have hlt_x := tag7_sub_lt (by decide) (by decide) he1 htag1
      have hlt_D := lt_of_le_of_lt hfst_ty (by otype) he1 (Obj.fst_le (by otype)) hlt_x
      have hlt_b := lt_of_le_of_lt hsnd_ty (by otype) he1 (Obj.snd_le (by otype)) hlt_x
      have ef := useAg hfst_ty hγ1 hlt_D
      have eb0 := useAg hsnd_ty hγZ_ty hlt_b
      have ebD := useAg hsnd_ty hγD_ty hlt_b
      have hbr := (erStep_hbr_congr (encA := encA) he1 hγ1 (htf hfst_ty hγ1) (htg hfst_ty hγ1) Obj.zeroTy Obj.zeroTy
        (htf hsnd_ty hγZ_ty) (htg hsnd_ty hγZ_ty) (htf hsnd_ty hγD_ty) (htg hsnd_ty hγD_ty) Obj.zeroTy Obj.zeroTy
        ef (Thm.refl Obj.zeroTy) eb0 ebD (Thm.refl Obj.zeroTy)).2.1
      have df := disp7_4 hmod_ty h0_ty he1 h2_ty tf3 tf4 tf5 tf6 htag1
      have dg := disp7_4 hmod_ty h0_ty he1 h2_ty tg3 tg4 tg5 tg6 htag1
      exact Thm.trans hdisp_f tf4 hdisp_g df (Thm.trans tf4 tg4 hdisp_g hbr (Thm.symm hdisp_g tg4 dg))
    | 5, _ =>
      have hlt_x := tag7_sub_lt (by decide) (by decide) he1 htag1
      have hlt_D := lt_of_le_of_lt hfst_ty (by otype) he1 (Obj.fst_le (by otype)) hlt_x
      have hlt_B := lt_of_le_of_lt hsnd_ty (by otype) he1 (Obj.snd_le (by otype)) hlt_x
      have ef := useAg hfst_ty hγ1 hlt_D
      have eb0 := useAg hsnd_ty hγZ_ty hlt_B
      have ebD := useAg hsnd_ty hγD_ty hlt_B
      have hbr := (erStep_hbr_congr (encA := encA) he1 hγ1 (htf hfst_ty hγ1) (htg hfst_ty hγ1) Obj.zeroTy Obj.zeroTy
        (htf hsnd_ty hγZ_ty) (htg hsnd_ty hγZ_ty) (htf hsnd_ty hγD_ty) (htg hsnd_ty hγD_ty) Obj.zeroTy Obj.zeroTy
        ef (Thm.refl Obj.zeroTy) eb0 ebD (Thm.refl Obj.zeroTy)).2.2.1
      have df := disp7_5 hmod_ty h0_ty he1 h2_ty tf3 tf4 tf5 tf6 htag1
      have dg := disp7_5 hmod_ty h0_ty he1 h2_ty tg3 tg4 tg5 tg6 htag1
      exact Thm.trans hdisp_f tf5 hdisp_g df (Thm.trans tf5 tg5 hdisp_g hbr (Thm.symm hdisp_g tg5 dg))
    | 6, _ =>
      have hlt_x := tag7_sub_lt (by decide) (by decide) he1 htag1
      have hlt_e := lt_of_le_of_lt hss_ty (by otype) he1 (le_trans hss_ty hsnd_ty (by otype) (Obj.snd_le hsnd_ty) (Obj.snd_le (by otype))) hlt_x
      have ee6 := useAg hss_ty hγ1 hlt_e
      have hbr := (erStep_hbr_congr (encA := encA) he1 hγ1 Obj.zeroTy Obj.zeroTy Obj.zeroTy Obj.zeroTy Obj.zeroTy Obj.zeroTy Obj.zeroTy Obj.zeroTy
        (htf hss_ty hγ1) (htg hss_ty hγ1) (Thm.refl Obj.zeroTy) (Thm.refl Obj.zeroTy) (Thm.refl Obj.zeroTy) (Thm.refl Obj.zeroTy) ee6).2.2.2
      have df := disp7_6 hmod_ty h0_ty he1 h2_ty tf3 tf4 tf5 tf6 htag1
      have dg := disp7_6 hmod_ty h0_ty he1 h2_ty tg3 tg4 tg5 tg6 htag1
      exact Thm.trans hdisp_f tf6 hdisp_g df (Thm.trans tf6 tg6 hdisp_g hbr (Thm.symm hdisp_g tg6 dg))
  exact Thm.trans (srecStep_app_ty (erStep_ty encA) hf he hγ) hdf (srecStep_app_ty (erStep_ty encA) hg he hγ) bf
    (Thm.trans hdf hdg (srecStep_app_ty (erStep_ty encA) hg he hγ) hmid
      (Thm.symm (srecStep_app_ty (erStep_ty encA) hg he hγ) hdg bg))

theorem erT_unfold {encA : Nat} {e γ : VExpr} (he : Tm env Γ e) (hγ : Tm env Γ γ) :
    Thm env Γ (erT encA e γ =ₒ
      let x := div 7 e
      let r := mod 7 e
      let kD := sub (flevelT (fst x) γ) (lit 1)
      let γD := S (pair kD γ)
      let γ0 := S (pair zero γ)
      let flB := flevelT (snd x) γD
      disp7 r
        (ifzT (nthLvlT x γ) trueIT e)
        e
        (ifzT (flevelConstT (fst x) (snd x)) trueIT e)
        (ifzT (flevelT (fst x) γ) trueIT (tagT 7 3 (pair (erT encA (fst x) γ) (erT encA (snd x) γ))))
        (ifzT flB trueIT
          (ifzT kD
            (tagT 7 4 (pair trueST (erT encA (snd x) γ0)))
            (tagT 7 4 (pair (erT encA (fst x) γ) (erT encA (snd x) γD)))))
        (ifzT flB trueIT
          (ifzT (sub flB (lit 1))
            (ifzT kD
              (tagT 7 5 (pair (ElT encA (erT encA (fst x) γ)) (ElT encA (erT encA (snd x) γ0))))
              (tagT 7 5 (pair (erT encA (fst x) γ) (ElT encA (erT encA (snd x) γD)))))
            (ifzT kD
              (tagT 7 5 (pair trueST (erT encA (snd x) γ0)))
              (tagT 7 5 (pair (erT encA (fst x) γ) (erT encA (snd x) γD))))))
        (ifzT (flevelT (snd (snd x)) γ) trueIT
          (tagT 7 6 (pair (fst x) (pair (fst (snd x)) (erT encA (snd (snd x)) γ)))))) := by
  have app_ty : ∀ {Δ' : List VExpr} {h a b : VExpr}, env.HasType Δ' h fn2Ty → Tm env Δ' a → Tm env Δ' b →
      Tm env Δ' (.app (.app h a) b) := fun hh ha hb => by
    have t1 := HasType.app hh ha; rw [inert_fn1Ty.inst] at t1
    have t2 := HasType.app t1 hb; rwa [nat_inst] at t2
  have hu := srecFn_unfold (inert_erStep encA) (erStep_ty encA) (erStep_ext (encA := encA)) he hγ
  have hb := beta_srecFn (erStep_body_ty (encA := encA)) (srecFnLam_ty (erStep_ty encA)) he hγ
  rw [erStep_inst_red] at hb
  have hlam : ∀ {a b : VExpr}, Tm env Γ a → Tm env Γ b →
      Thm env Γ (.app (.app (srecFnLam (erStep encA)) a) b =ₒ erT encA a b) := fun ha hb' => by
    have h := beta2_nat (srecFn_ty (erStep_ty encA) (.bvar (.succ .zero) : Tm env (nat :: nat :: Γ) (.bvar 1))
      (.bvar .zero : Tm env (nat :: nat :: Γ) (.bvar 0))) ha hb'
    simp only [srecFn_inst (inert_erStep encA), VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
      Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift] at h
    exact h
  have hlam_ty := fun {a b : VExpr} (ha : Tm env Γ a) (hb' : Tm env Γ b) => app_ty (srecFnLam_ty (erStep_ty encA) (Γ := Γ)) ha hb'
  obtain ⟨tl3, tl4, tl5, tl6⟩ := erStep_hty_b (encA := encA) he hγ hlam_ty
  have hfst_g : Tm env Γ (fst (div 7 e)) := by otype
  have hsnd_g : Tm env Γ (snd (div 7 e)) := by otype
  have hss_g : Tm env Γ (snd (snd (div 7 e))) := by otype
  have hγZ_g : Tm env Γ (S (pair zero γ)) := by otype
  have hγD_g : Tm env Γ (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) := by otype
  obtain ⟨c3, c4, c5, c6⟩ := erStep_hbr_congr (encA := encA) he hγ
    (hlam_ty hfst_g hγ) (erTTy hfst_g hγ)
    (hlam_ty hsnd_g hγ) (erTTy hsnd_g hγ)
    (hlam_ty hsnd_g hγZ_g) (erTTy hsnd_g hγZ_g)
    (hlam_ty hsnd_g hγD_g) (erTTy hsnd_g hγD_g)
    (hlam_ty hss_g hγ) (erTTy hss_g hγ)
    (hlam hfst_g hγ) (hlam hsnd_g hγ) (hlam hsnd_g hγZ_g) (hlam hsnd_g hγD_g) (hlam hss_g hγ)
  have h0_g : Tm env Γ (ifzT (nthLvlT (div 7 e) γ) trueIT e) := by otype
  have h2_g : Tm env Γ (ifzT (flevelConstT (fst (div 7 e)) (snd (div 7 e))) trueIT e) := by otype
  have hc := disp7_congr (by otype : Tm env Γ (mod 7 e))
    h0_g he h2_g tl3 tl4 tl5 tl6
    h0_g he h2_g (by otype) (by otype) (by otype) (by otype)
    (Thm.refl h0_g) (Thm.refl he) (Thm.refl h2_g) c3 c4 c5 c6
  have hm1 := srecStep_app_ty (erStep_ty encA) (srecFnLam_ty (erStep_ty encA)) he hγ
  have hm2 := disp7Ty (by otype : Tm env Γ (mod 7 e)) h0_g he h2_g tl3 tl4 tl5 tl6
  exact Thm.trans (by otype) hm1 (by otype) hu (Thm.trans hm1 hm2 (by otype) hb hc)

theorem erT_bvar {encA : Nat} {i γ : VExpr} (hi : Tm env Γ i) (hγ : Tm env Γ γ) :
    Thm env Γ (erT encA (tagT 7 0 i) γ =ₒ ifzT (nthLvlT i γ) trueIT (tagT 7 0 i)) := by
  have ht : Tm env Γ (tagT 7 0 i) := by otype
  have hm : Thm env Γ (mod 7 (tagT 7 0 i) =ₒ lit 0) :=
    mod_tag (by decide) hi (litTy 0) (lit_lt (by decide))
  have hd : Thm env Γ (div 7 (tagT 7 0 i) =ₒ i) :=
    div_tag (by decide) hi (litTy 0) (lit_lt (by decide))
  have hu := erT_unfold (encA := encA) ht hγ
  have h1 : Thm env Γ (erT encA (tagT 7 0 i) γ =ₒ ifzT (nthLvlT (div 7 (tagT 7 0 i)) γ) trueIT (tagT 7 0 i)) :=
    Thm.trans (by otype) (by otype) (by otype) hu
      (disp7_0 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm)
  have h2 : Thm env Γ (ifzT (nthLvlT (div 7 (tagT 7 0 i)) γ) trueIT (tagT 7 0 i) =ₒ ifzT (nthLvlT i γ) trueIT (tagT 7 0 i)) := by
    have hn := Thm.congr (f := nthLvlT (.bvar 0) γ.lift) (by otype) (by otype : Tm env Γ (div 7 (tagT 7 0 i))) hi hd
    simp only [nthLvlT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at hn
    exact ifzT_congr_c (by otype) (by otype) trueITTy ht hn
  exact Thm.trans (by otype) (by otype) (by otype) h1 h2

theorem erT_bvar_mul {encA : Nat} {i γ : VExpr} (hi : Tm env Γ i) (hγ : Tm env Γ γ) :
    Thm env Γ (erT encA (mul (lit 7) i) γ =ₒ ifzT (nthLvlT i γ) trueIT (mul (lit 7) i)) := by
  have hz : Thm env Γ (tagT 7 0 i =ₒ mul (lit 7) i) := add_zero (by otype : Tm env Γ (mul (lit 7) i))
  have h1 := Thm.congr (f := erT encA (.bvar 0) γ.lift) (by otype)
    (by otype : Tm env Γ (tagT 7 0 i)) (by otype : Tm env Γ (mul (lit 7) i)) hz
  simp only [erT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at h1
  have h2 := ifzT_congr_b (by otype : Tm env Γ (nthLvlT i γ)) trueITTy
    (by otype : Tm env Γ (tagT 7 0 i)) (by otype : Tm env Γ (mul (lit 7) i)) hz
  exact Thm.trans (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) h1)
    (Thm.trans (by otype) (by otype) (by otype) (erT_bvar hi hγ) h2)

theorem erT_sort {encA : Nat} {l γ : VExpr} (hl : Tm env Γ l) (hγ : Tm env Γ γ) :
    Thm env Γ (erT encA (tagT 7 1 l) γ =ₒ tagT 7 1 l) := by
  orw_ [erT_unfold (by otype) hγ,
        disp7_1 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
          (mod_tag (by decide) hl (litTy 1) (lit_lt (by decide)))]

theorem erT_const {encA : Nat} {c ls γ : VExpr} (hc : Tm env Γ c) (hls : Tm env Γ ls) (hγ : Tm env Γ γ) :
    Thm env Γ (erT encA (tagT 7 2 (pair c ls)) γ =ₒ
      ifzT (flevelConstT c ls) trueIT (tagT 7 2 (pair c ls))) := by
  orw_ [erT_unfold (by otype) hγ,
        disp7_2 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
          (mod_tag (by decide) (by otype) (litTy 2) (lit_lt (by decide))),
        div_tag (by decide) (by otype) (litTy 2) (lit_lt (by decide)),
        fst_pair hc hls, snd_pair hc hls]

theorem erT_const_raw {encA : Nat} {p γ : VExpr} (hp : Tm env Γ p) (hγ : Tm env Γ γ) :
    Thm env Γ (erT encA (tagT 7 2 p) γ =ₒ
      ifzT (flevelConstT (fst p) (snd p)) trueIT (tagT 7 2 p)) := by
  orw_ [erT_unfold (by otype) hγ,
        disp7_2 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
          (mod_tag (by decide) hp (litTy 2) (lit_lt (by decide))),
        div_tag (by decide) hp (litTy 2) (lit_lt (by decide))]

theorem erT_app {encA : Nat} {f a γ : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hγ : Tm env Γ γ) :
    Thm env Γ (erT encA (tagT 7 3 (pair f a)) γ =ₒ
      ifzT (flevelT f γ) trueIT (tagT 7 3 (pair (erT encA f γ) (erT encA a γ)))) := by
  orw_ [erT_unfold (by otype) hγ,
        disp7_3 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
          (mod_tag (by decide) (by otype) (litTy 3) (lit_lt (by decide))),
        div_tag (by decide) (by otype) (litTy 3) (lit_lt (by decide)),
        fst_pair hf ha, snd_pair hf ha]

theorem erT_lam {encA : Nat} {D b γ : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (hγ : Tm env Γ γ) :
    Thm env Γ (erT encA (tagT 7 4 (pair D b)) γ =ₒ
      let kD := sub (flevelT D γ) (lit 1)
      let γD := S (pair kD γ)
      let γ0 := S (pair zero γ)
      ifzT (flevelT b γD) trueIT
        (ifzT kD
          (tagT 7 4 (pair trueST (erT encA b γ0)))
          (tagT 7 4 (pair (erT encA D γ) (erT encA b γD))))) := by
  have hu := erT_unfold (encA := encA) (by otype : Tm env Γ (tagT 7 4 (pair D b))) hγ
  have h1 : Thm env Γ (erT encA (tagT 7 4 (pair D b)) γ =ₒ
      let x := div 7 (tagT 7 4 (pair D b))
      let kD := sub (flevelT (fst x) γ) (lit 1)
      let γD := S (pair kD γ)
      let γ0 := S (pair zero γ)
      ifzT (flevelT (snd x) γD) trueIT
        (ifzT kD
          (tagT 7 4 (pair trueST (erT encA (snd x) γ0)))
          (tagT 7 4 (pair (erT encA (fst x) γ) (erT encA (snd x) γD))))) :=
    Thm.trans (by otype) (by otype) (by otype) hu
      (disp7_4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        (mod_tag (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide))))
  have hdiv : Thm env Γ (div 7 (tagT 7 4 (pair D b)) =ₒ pair D b) :=
    div_tag (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide))
  have hf : Thm env Γ (fst (div 7 (tagT 7 4 (pair D b))) =ₒ D) :=
    Thm.trans (by otype) (by otype) hD (fst_congr (by otype) (by otype) hdiv) (fst_pair hD hb)
  have hs : Thm env Γ (snd (div 7 (tagT 7 4 (pair D b))) =ₒ b) :=
    Thm.trans (by otype) (by otype) hb (snd_congr (by otype) (by otype) hdiv) (snd_pair hD hb)
  have hflD := flevelT_congr (by otype) hD hγ hγ hf (Thm.refl hγ)
  have hkD := sub1_congr (by otype) (by otype) hflD
  have hγD := S_congr (by otype) (by otype) (pair_congr (by otype) (by otype) hγ hγ hkD (Thm.refl hγ))
  have hflb := flevelT_congr (by otype) hb (by otype) (by otype) hs hγD
  have heD := erT_congr encA (by otype) hD hγ hγ hf (Thm.refl hγ)
  have heb0 := erT_congr encA (by otype) hb (by otype : Tm env Γ (S (pair zero γ))) (by otype) hs (Thm.refl (by otype : Tm env Γ (S (pair zero γ))))
  have hebD := erT_congr encA (by otype) hb (by otype) (by otype) hs hγD
  have hmid := erT_lam_congr (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (by otype) (by otype) (by otype) (by otype) hflb hkD heD heb0 hebD
  exact Thm.trans (by otype) (by otype) (by otype) h1 hmid

theorem erT_forallE {encA : Nat} {D B γ : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) :
    Thm env Γ (erT encA (tagT 7 5 (pair D B)) γ =ₒ
      let kD := sub (flevelT D γ) (lit 1)
      let γD := S (pair kD γ)
      let γ0 := S (pair zero γ)
      let flB := flevelT B γD
      ifzT flB trueIT
        (ifzT (sub flB (lit 1))
          (ifzT kD
            (tagT 7 5 (pair (ElT encA (erT encA D γ)) (ElT encA (erT encA B γ0))))
            (tagT 7 5 (pair (erT encA D γ) (ElT encA (erT encA B γD)))))
          (ifzT kD
            (tagT 7 5 (pair trueST (erT encA B γ0)))
            (tagT 7 5 (pair (erT encA D γ) (erT encA B γD)))))) := by
  have hu := erT_unfold (encA := encA) (by otype : Tm env Γ (tagT 7 5 (pair D B))) hγ
  have h1 : Thm env Γ (erT encA (tagT 7 5 (pair D B)) γ =ₒ
      let x := div 7 (tagT 7 5 (pair D B))
      let kD := sub (flevelT (fst x) γ) (lit 1)
      let γD := S (pair kD γ)
      let γ0 := S (pair zero γ)
      let flB := flevelT (snd x) γD
      ifzT flB trueIT
        (ifzT (sub flB (lit 1))
          (ifzT kD
            (tagT 7 5 (pair (ElT encA (erT encA (fst x) γ)) (ElT encA (erT encA (snd x) γ0))))
            (tagT 7 5 (pair (erT encA (fst x) γ) (ElT encA (erT encA (snd x) γD)))))
          (ifzT kD
            (tagT 7 5 (pair trueST (erT encA (snd x) γ0)))
            (tagT 7 5 (pair (erT encA (fst x) γ) (erT encA (snd x) γD)))))) :=
    Thm.trans (by otype) (by otype) (by otype) hu
      (disp7_5 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        (mod_tag (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))))
  have hdiv : Thm env Γ (div 7 (tagT 7 5 (pair D B)) =ₒ pair D B) :=
    div_tag (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  have hf : Thm env Γ (fst (div 7 (tagT 7 5 (pair D B))) =ₒ D) :=
    Thm.trans (by otype) (by otype) hD (fst_congr (by otype) (by otype) hdiv) (fst_pair hD hB)
  have hs : Thm env Γ (snd (div 7 (tagT 7 5 (pair D B))) =ₒ B) :=
    Thm.trans (by otype) (by otype) hB (snd_congr (by otype) (by otype) hdiv) (snd_pair hD hB)
  have hflD := flevelT_congr (by otype) hD hγ hγ hf (Thm.refl hγ)
  have hkD := sub1_congr (by otype) (by otype) hflD
  have hγD := S_congr (by otype) (by otype) (pair_congr (by otype) (by otype) hγ hγ hkD (Thm.refl hγ))
  have hflB := flevelT_congr (by otype) hB (by otype) (by otype) hs hγD
  have heD := erT_congr encA (by otype) hD hγ hγ hf (Thm.refl hγ)
  have heB0 := erT_congr encA (by otype) hB (by otype : Tm env Γ (S (pair zero γ))) (by otype) hs (Thm.refl (by otype : Tm env Γ (S (pair zero γ))))
  have heBD := erT_congr encA (by otype) hB (by otype) (by otype) hs hγD
  have hmid := erT_forallE_congr (encA := encA) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (by otype) (by otype) (by otype) (by otype) hflB hkD heD heB0 heBD
  exact Thm.trans (by otype) (by otype) (by otype) h1 hmid

theorem erT_proj {encA : Nat} {s i e γ : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i)
    (he : Tm env Γ e) (hγ : Tm env Γ γ) :
    Thm env Γ (erT encA (tagT 7 6 (pair s (pair i e))) γ =ₒ
      ifzT (flevelT e γ) trueIT (tagT 7 6 (pair s (pair i (erT encA e γ))))) := by
  have hu := erT_unfold (encA := encA) (by otype : Tm env Γ (tagT 7 6 (pair s (pair i e)))) hγ
  have h1 : Thm env Γ (erT encA (tagT 7 6 (pair s (pair i e))) γ =ₒ
      let x := div 7 (tagT 7 6 (pair s (pair i e)))
      ifzT (flevelT (snd (snd x)) γ) trueIT
        (tagT 7 6 (pair (fst x) (pair (fst (snd x)) (erT encA (snd (snd x)) γ))))) :=
    Thm.trans (by otype) (by otype) (by otype) hu
      (disp7_6 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
        (mod_tag (k := 7) (by decide) (by otype : Tm env Γ (pair s (pair i e))) (litTy 6) (lit_lt (by decide))))
  have hdiv : Thm env Γ (div 7 (tagT 7 6 (pair s (pair i e))) =ₒ pair s (pair i e)) :=
    div_tag (k := 7) (by decide) (by otype : Tm env Γ (pair s (pair i e))) (litTy 6) (lit_lt (by decide))
  have hs1 : Thm env Γ (fst (div 7 (tagT 7 6 (pair s (pair i e)))) =ₒ s) :=
    Thm.trans (by otype) (by otype) hs (fst_congr (by otype) (by otype) hdiv) (fst_pair hs (by otype))
  have hpie : Thm env Γ (snd (div 7 (tagT 7 6 (pair s (pair i e)))) =ₒ pair i e) :=
    Thm.trans (by otype) (by otype) (by otype) (snd_congr (by otype) (by otype) hdiv) (snd_pair hs (by otype))
  have hi1 : Thm env Γ (fst (snd (div 7 (tagT 7 6 (pair s (pair i e))))) =ₒ i) :=
    Thm.trans (by otype) (by otype) hi (fst_congr (by otype) (by otype) hpie) (fst_pair hi he)
  have he1 : Thm env Γ (snd (snd (div 7 (tagT 7 6 (pair s (pair i e))))) =ₒ e) :=
    Thm.trans (by otype) (by otype) he (snd_congr (by otype) (by otype) hpie) (snd_pair hi he)
  have hfl := flevelT_congr (by otype) he hγ hγ he1 (Thm.refl hγ)
  have hee := erT_congr encA (by otype) he hγ hγ he1 (Thm.refl hγ)
  have hmid := ifzT_congr3 (by otype) (by otype) trueITTy trueITTy (by otype) (by otype) hfl (Thm.refl trueITTy)
    (tagT7_congr 6 (by otype) (by otype) (pair_congr (by otype) hs (by otype) (by otype) hs1
      (pair_congr (by otype) hi (by otype) (by otype) hi1 hee)))
  exact Thm.trans (by otype) (by otype) (by otype) h1 hmid

/-! ### Proof-erasure property `erT_eq_trueI_of_zero` and extensionality `erT_ext` -/

theorem erT_eq_trueI_of_zero {encA : Nat} {e γ : VExpr} (he : Tm env Γ e) (hγ : Tm env Γ γ)
    (h0 : Thm env Γ (flevelT e γ =ₒ zero)) :
    Thm env Γ (erT encA e γ =ₒ trueIT) := by
  have hmod_lt : Thm env Γ (mod 7 e <ₒ lit 7) :=
    Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env Γ (mod 7 e)) (by otype) hmod_lt fun t ht => ?_
  refine Thm.introH (by otype) fun htag => ?_
  onorm_c at htag ⊢
  have he1 : Tm env ((mod 7 e =ₒ lit t) :: Γ) e.lift := weakNat he
  have hγ1 : Tm env ((mod 7 e =ₒ lit t) :: Γ) γ.lift := weakNat hγ
  have h01 := h0.weak (A := mod 7 e =ₒ lit t); onorm_c at h01
  have htag1 : Thm env ((mod 7 e =ₒ lit t) :: Γ) (mod 7 e.lift =ₒ lit t) := htag
  have hu_er := erT_unfold (encA := encA) he1 hγ1
  have hu_fl := flevelT_unfold he1 hγ1
  have hfl_disp : Thm env ((mod 7 e =ₒ lit t) :: Γ)
      (disp7 (mod 7 e.lift) (nthLvlT (div 7 e.lift) γ.lift)
        (add (sub (levT (div 7 e.lift)) (lit 1)) (lit 2))
        (flevelConstT (fst (div 7 e.lift)) (snd (div 7 e.lift)))
        (flevelT (fst (div 7 e.lift)) γ.lift)
        (flevelT (snd (div 7 e.lift)) (S (pair (sub (flevelT (fst (div 7 e.lift)) γ.lift) (lit 1)) γ.lift)))
        (flevelT (snd (div 7 e.lift)) (S (pair (sub (flevelT (fst (div 7 e.lift)) γ.lift) (lit 1)) γ.lift)))
        (flevelT (snd (snd (div 7 e.lift))) γ.lift) =ₒ zero) :=
    Thm.trans (by otype) (by otype) Obj.zeroTy (Thm.symm (by otype) (by otype) hu_fl) h01
  have hmt : Tm env ((mod 7 e =ₒ lit t) :: Γ) (mod 7 e.lift) := by otype
  have hf0 : Tm env ((mod 7 e =ₒ lit t) :: Γ) (nthLvlT (div 7 e.lift) γ.lift) := by otype
  have hf1 : Tm env ((mod 7 e =ₒ lit t) :: Γ) (add (sub (levT (div 7 e.lift)) (lit 1)) (lit 2)) := by otype
  have hf2 : Tm env ((mod 7 e =ₒ lit t) :: Γ) (flevelConstT (fst (div 7 e.lift)) (snd (div 7 e.lift))) := by otype
  have hf3 : Tm env ((mod 7 e =ₒ lit t) :: Γ) (flevelT (fst (div 7 e.lift)) γ.lift) := by otype
  have hf4 : Tm env ((mod 7 e =ₒ lit t) :: Γ) (flevelT (snd (div 7 e.lift)) (S (pair (sub (flevelT (fst (div 7 e.lift)) γ.lift) (lit 1)) γ.lift))) := by otype
  have hf6 : Tm env ((mod 7 e =ₒ lit t) :: Γ) (flevelT (snd (snd (div 7 e.lift))) γ.lift) := by otype
  have hr0 : Tm env ((mod 7 e =ₒ lit t) :: Γ) (ifzT (nthLvlT (div 7 e.lift) γ.lift) trueIT e.lift) := by otype
  have hr2 : Tm env ((mod 7 e =ₒ lit t) :: Γ) (ifzT (flevelConstT (fst (div 7 e.lift)) (snd (div 7 e.lift))) trueIT e.lift) := by otype
  have hr3 : Tm env ((mod 7 e =ₒ lit t) :: Γ) (ifzT (flevelT (fst (div 7 e.lift)) γ.lift) trueIT
      (tagT 7 3 (pair (erT encA (fst (div 7 e.lift)) γ.lift) (erT encA (snd (div 7 e.lift)) γ.lift)))) := by otype
  have hr4 : Tm env ((mod 7 e =ₒ lit t) :: Γ) (ifzT (flevelT (snd (div 7 e.lift)) (S (pair (sub (flevelT (fst (div 7 e.lift)) γ.lift) (lit 1)) γ.lift))) trueIT
      (ifzT (sub (flevelT (fst (div 7 e.lift)) γ.lift) (lit 1))
        (tagT 7 4 (pair trueST (erT encA (snd (div 7 e.lift)) (S (pair zero γ.lift)))))
        (tagT 7 4 (pair (erT encA (fst (div 7 e.lift)) γ.lift)
          (erT encA (snd (div 7 e.lift)) (S (pair (sub (flevelT (fst (div 7 e.lift)) γ.lift) (lit 1)) γ.lift))))))) := by otype
  have hr5 : Tm env ((mod 7 e =ₒ lit t) :: Γ) (ifzT (flevelT (snd (div 7 e.lift)) (S (pair (sub (flevelT (fst (div 7 e.lift)) γ.lift) (lit 1)) γ.lift))) trueIT
      (ifzT (sub (flevelT (snd (div 7 e.lift)) (S (pair (sub (flevelT (fst (div 7 e.lift)) γ.lift) (lit 1)) γ.lift))) (lit 1))
        (ifzT (sub (flevelT (fst (div 7 e.lift)) γ.lift) (lit 1))
          (tagT 7 5 (pair (ElT encA (erT encA (fst (div 7 e.lift)) γ.lift)) (ElT encA (erT encA (snd (div 7 e.lift)) (S (pair zero γ.lift))))))
          (tagT 7 5 (pair (erT encA (fst (div 7 e.lift)) γ.lift) (ElT encA (erT encA (snd (div 7 e.lift)) (S (pair (sub (flevelT (fst (div 7 e.lift)) γ.lift) (lit 1)) γ.lift)))))))
        (ifzT (sub (flevelT (fst (div 7 e.lift)) γ.lift) (lit 1))
          (tagT 7 5 (pair trueST (erT encA (snd (div 7 e.lift)) (S (pair zero γ.lift)))))
          (tagT 7 5 (pair (erT encA (fst (div 7 e.lift)) γ.lift) (erT encA (snd (div 7 e.lift)) (S (pair (sub (flevelT (fst (div 7 e.lift)) γ.lift) (lit 1)) γ.lift)))))))) := by otype
  have hr6 : Tm env ((mod 7 e =ₒ lit t) :: Γ) (ifzT (flevelT (snd (snd (div 7 e.lift))) γ.lift) trueIT
      (tagT 7 6 (pair (fst (div 7 e.lift)) (pair (fst (snd (div 7 e.lift))) (erT encA (snd (snd (div 7 e.lift))) γ.lift))))) := by otype
  match t, ht with
  | 0, _ =>
    have hfl0 := Thm.trans hf0 (by otype) Obj.zeroTy (Thm.symm (by otype) hf0 (disp7_0 hmt hf0 hf1 hf2 hf3 hf4 hf4 hf6 htag1)) hfl_disp
    exact Thm.trans (by otype) hr0 trueITTy (Thm.trans (by otype) (by otype) hr0 hu_er (disp7_0 hmt hr0 he1 hr2 hr3 hr4 hr5 hr6 htag1)) (ifzT_eq_zero hf0 trueITTy he1 hfl0)
  | 1, _ =>
    have hfl1 := Thm.trans hf1 (by otype) Obj.zeroTy (Thm.symm (by otype) hf1 (disp7_1 hmt hf0 hf1 hf2 hf3 hf4 hf4 hf6 htag1)) hfl_disp
    have hge : Thm env ((mod 7 e =ₒ lit 1) :: Γ) (lit 2 ≤ₒ add (sub (levT (div 7 e.lift)) (lit 1)) (lit 2)) :=
      le_add_left (litTy 2) (by otype)
    orw_ [hfl1] at hge
    exact Thm.exfalso (not_lt_zero (litTy 1) (lt_of_lt_of_le (litTy 1) (litTy 2) Obj.zeroTy (lit_lt (by decide)) hge)) (by otype)
  | 2, _ =>
    have hfl2 := Thm.trans hf2 (by otype) Obj.zeroTy (Thm.symm (by otype) hf2 (disp7_2 hmt hf0 hf1 hf2 hf3 hf4 hf4 hf6 htag1)) hfl_disp
    exact Thm.trans (by otype) hr2 trueITTy (Thm.trans (by otype) (by otype) hr2 hu_er (disp7_2 hmt hr0 he1 hr2 hr3 hr4 hr5 hr6 htag1)) (ifzT_eq_zero hf2 trueITTy he1 hfl2)
  | 3, _ =>
    have hfl3 := Thm.trans hf3 (by otype) Obj.zeroTy (Thm.symm (by otype) hf3 (disp7_3 hmt hf0 hf1 hf2 hf3 hf4 hf4 hf6 htag1)) hfl_disp
    exact Thm.trans (by otype) hr3 trueITTy (Thm.trans (by otype) (by otype) hr3 hu_er (disp7_3 hmt hr0 he1 hr2 hr3 hr4 hr5 hr6 htag1)) (ifzT_eq_zero hf3 trueITTy (by otype) hfl3)
  | 4, _ =>
    have hfl4 := Thm.trans hf4 (by otype) Obj.zeroTy (Thm.symm (by otype) hf4 (disp7_4 hmt hf0 hf1 hf2 hf3 hf4 hf4 hf6 htag1)) hfl_disp
    exact Thm.trans (by otype) hr4 trueITTy (Thm.trans (by otype) (by otype) hr4 hu_er (disp7_4 hmt hr0 he1 hr2 hr3 hr4 hr5 hr6 htag1)) (ifzT_eq_zero hf4 trueITTy (by otype) hfl4)
  | 5, _ =>
    have hfl5 := Thm.trans hf4 (by otype) Obj.zeroTy (Thm.symm (by otype) hf4 (disp7_5 hmt hf0 hf1 hf2 hf3 hf4 hf4 hf6 htag1)) hfl_disp
    exact Thm.trans (by otype) hr5 trueITTy (Thm.trans (by otype) (by otype) hr5 hu_er (disp7_5 hmt hr0 he1 hr2 hr3 hr4 hr5 hr6 htag1)) (ifzT_eq_zero hf4 trueITTy (by otype) hfl5)
  | 6, _ =>
    have hfl6 := Thm.trans hf6 (by otype) Obj.zeroTy (Thm.symm (by otype) hf6 (disp7_6 hmt hf0 hf1 hf2 hf3 hf4 hf4 hf6 htag1)) hfl_disp
    exact Thm.trans (by otype) hr6 trueITTy (Thm.trans (by otype) (by otype) hr6 hu_er (disp7_6 hmt hr0 he1 hr2 hr3 hr4 hr5 hr6 htag1)) (ifzT_eq_zero hf6 trueITTy (by otype) hfl6)

/-- Helper: `ifzT` congruence when the condition is `=ₒ`-equal and branches match. -/
theorem ifzT_congr_cond {c1 c2 a1 a2 b1 b2 : VExpr}
    (hc1 : Tm env Γ c1) (hc2 : Tm env Γ c2)
    (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2)
    (ec : Thm env Γ (c1 =ₒ c2))
    (ea : Thm env Γ (c1 =ₒ zero →ₒ a1 =ₒ a2))
    (eb : Thm env Γ (∀ₒ m, c1.lift =ₒ S m →ₒ b1.lift =ₒ b2.lift)) :
    Thm env Γ (ifzT c1 a1 b1 =ₒ ifzT c2 a2 b2) := by
  refine cases_zero_succ hc1 (by otype) ?_ ?_
  · ointro_c hz
    have ec1 := ec.weak (A := c1 =ₒ zero); onorm_c at ec1
    have ea1 := ea.weak (A := c1 =ₒ zero); onorm_c at ea1
    have hc2z : Thm env _ (c2.lift =ₒ zero) := Thm.trans (by otype) (by otype) Obj.zeroTy (Thm.symm (by otype) (by otype) ec1) hz
    orw_ [ifzT_eq_zero (by otype) (by otype) (by otype) hz,
          ifzT_eq_zero (by otype) (by otype) (by otype) hc2z, ea1.mp hz]
  · ointro_c; ointro_c hs
    have ec2 := (ec.weak (A := nat)).weak (A := c1.lift =ₒ S (.bvar 0)); onorm_c at ec2
    have eb2 := (eb.weak (A := nat)).weak (A := c1.lift =ₒ S (.bvar 0)); onorm_c at eb2
    have hsb := Thm.allE eb2 (by otype : Tm env _ (.bvar 1)); onorm_c at hsb
    have hc2s : Thm env _ (c2.lift.lift =ₒ S (.bvar 1)) :=
      Thm.trans (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) ec2) hs
    orw_ [ifzT_eq_succ (by otype) (by otype) (by otype) (by otype) hs,
          ifzT_eq_succ (by otype) (by otype) (by otype) (by otype) hc2s, hsb.mp hs]

/-- Helper: `ifzT` distributes over any function `F` (special case `liftT` / `instT`). -/
theorem liftT_ifzT {n c a b k : VExpr}
    (hn : Tm env Γ n) (hc : Tm env Γ c) (ha : Tm env Γ a) (hb : Tm env Γ b) (hk : Tm env Γ k) :
    Thm env Γ (liftT n (ifzT c a b) k =ₒ ifzT c (liftT n a k) (liftT n b k)) := by
  refine cases_zero_succ hc (by otype) ?_ ?_
  · ointro_c hz
    orw_ [ifzT_eq_zero (by otype) (by otype) (by otype) hz,
          ifzT_eq_zero (by otype) (by otype) (by otype) hz]
  · ointro_c; ointro_c hs
    orw_ [ifzT_eq_succ (by otype) (by otype) (by otype) (by otype) hs,
          ifzT_eq_succ (by otype) (by otype) (by otype) (by otype) hs]

theorem instT_ifzT {c a b x k : VExpr}
    (hc : Tm env Γ c) (ha : Tm env Γ a) (hb : Tm env Γ b) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (ifzT c a b) x k =ₒ ifzT c (instT a x k) (instT b x k)) := by
  refine cases_zero_succ hc (by otype) ?_ ?_
  · ointro_c hz
    orw_ [ifzT_eq_zero (by otype) (by otype) (by otype) hz,
          ifzT_eq_zero (by otype) (by otype) (by otype) hz]
  · ointro_c; ointro_c hs
    orw_ [ifzT_eq_succ (by otype) (by otype) (by otype) (by otype) hs,
          ifzT_eq_succ (by otype) (by otype) (by otype) (by otype) hs]

theorem liftT_erT_lam_rhs {flb kD eD eb0 ebD j : VExpr}
    (hflb : Tm env Γ flb) (hkD : Tm env Γ kD) (heD : Tm env Γ eD) (heb0 : Tm env Γ eb0) (hebD : Tm env Γ ebD) (hj : Tm env Γ j) :
    Thm env Γ (liftT (lit 1) (ifzT flb trueIT (ifzT kD (tagT 7 4 (pair trueST eb0)) (tagT 7 4 (pair eD ebD)))) j =ₒ
      ifzT flb trueIT (ifzT kD (tagT 7 4 (pair trueST (liftT (lit 1) eb0 (S j)))) (tagT 7 4 (pair (liftT (lit 1) eD j) (liftT (lit 1) ebD (S j)))))) := by
  have h1 := liftT_ifzT (litTy 1) hflb trueITTy (by otype : Tm env Γ (ifzT kD (tagT 7 4 (pair trueST eb0)) (tagT 7 4 (pair eD ebD)))) hj
  have h2 := liftT_ifzT (litTy 1) hkD (by otype : Tm env Γ (tagT 7 4 (pair trueST eb0))) (by otype : Tm env Γ (tagT 7 4 (pair eD ebD))) hj
  have h3a := Thm.trans (by otype) (by otype) (by otype) (liftT_lam (litTy 1) trueSTTy heb0 hj)
    (tagT7_congr 4 (by otype) (by otype) (pair_congr (by otype) trueSTTy (by otype) (by otype) (liftT_trueST (litTy 1) hj) (Thm.refl (by otype))))
  have h3b := liftT_lam (litTy 1) heD hebD hj
  have h23 := Thm.trans (by otype) (by otype) (by otype) h2 (ifzT_congr hkD (by otype) (by otype) (by otype) (by otype) h3a h3b)
  exact Thm.trans (by otype) (by otype) (by otype) h1
    (ifzT_congr hflb (by otype) trueITTy (by otype) (by otype) (liftT_trueIT (litTy 1) hj) h23)

theorem liftT_erT_forallE_rhs {A : VExpr} (hAc : A.ClosedN 0) {flB kD eD eB0 eBD j : VExpr}
    (hflB : Tm env Γ flB) (hkD : Tm env Γ kD) (heD : Tm env Γ eD) (heB0 : Tm env Γ eB0) (heBD : Tm env Γ eBD) (hj : Tm env Γ j) :
    Thm env Γ (liftT (lit 1) (ifzT flB trueIT
        (ifzT (sub flB (lit 1))
          (ifzT kD (tagT 7 5 (pair (ElT (encExpr A) eD) (ElT (encExpr A) eB0))) (tagT 7 5 (pair eD (ElT (encExpr A) eBD))))
          (ifzT kD (tagT 7 5 (pair trueST eB0)) (tagT 7 5 (pair eD eBD))))) j =ₒ
      ifzT flB trueIT
        (ifzT (sub flB (lit 1))
          (ifzT kD (tagT 7 5 (pair (ElT (encExpr A) (liftT (lit 1) eD j)) (ElT (encExpr A) (liftT (lit 1) eB0 (S j)))))
                   (tagT 7 5 (pair (liftT (lit 1) eD j) (ElT (encExpr A) (liftT (lit 1) eBD (S j))))))
          (ifzT kD (tagT 7 5 (pair trueST (liftT (lit 1) eB0 (S j)))) (tagT 7 5 (pair (liftT (lit 1) eD j) (liftT (lit 1) eBD (S j))))))) := by
  have ha1 := Thm.trans (by otype) (by otype) (by otype) (liftT_forallE (litTy 1) (ElTTy heD) (ElTTy heB0) hj)
    (tagT7_congr 5 (by otype) (by otype) (pair_congr (by otype) (by otype) (by otype) (by otype)
      (liftT_ElT hAc (litTy 1) heD hj) (liftT_ElT hAc (litTy 1) heB0 (STy hj))))
  have ha2 := Thm.trans (by otype) (by otype) (by otype) (liftT_forallE (litTy 1) heD (ElTTy heBD) hj)
    (tagT7_congr 5 (by otype) (by otype) (pair_congr (by otype) (by otype) (by otype) (by otype)
      (Thm.refl (by otype)) (liftT_ElT hAc (litTy 1) heBD (STy hj))))
  have ha := Thm.trans (by otype) (by otype) (by otype)
    (liftT_ifzT (litTy 1) hkD (by otype : Tm env Γ (tagT 7 5 (pair (ElT (encExpr A) eD) (ElT (encExpr A) eB0))))
      (by otype : Tm env Γ (tagT 7 5 (pair eD (ElT (encExpr A) eBD)))) hj)
    (ifzT_congr hkD (by otype) (by otype) (by otype) (by otype) ha1 ha2)
  have hb1 := Thm.trans (by otype) (by otype) (by otype) (liftT_forallE (litTy 1) trueSTTy heB0 hj)
    (tagT7_congr 5 (by otype) (by otype) (pair_congr (by otype) trueSTTy (by otype) (by otype)
      (liftT_trueST (litTy 1) hj) (Thm.refl (by otype))))
  have hb2 := liftT_forallE (litTy 1) heD heBD hj
  have hb := Thm.trans (by otype) (by otype) (by otype)
    (liftT_ifzT (litTy 1) hkD (by otype : Tm env Γ (tagT 7 5 (pair trueST eB0)))
      (by otype : Tm env Γ (tagT 7 5 (pair eD eBD))) hj)
    (ifzT_congr hkD (by otype) (by otype) (by otype) (by otype) hb1 hb2)
  have hmid := Thm.trans (by otype) (by otype) (by otype)
    (liftT_ifzT (litTy 1) (by otype : Tm env Γ (sub flB (lit 1))) (by otype) (by otype) hj)
    (ifzT_congr (by otype) (by otype) (by otype) (by otype) (by otype) ha hb)
  exact Thm.trans (by otype) (by otype) (by otype)
    (liftT_ifzT (litTy 1) hflB trueITTy (by otype) hj)
    (ifzT_congr hflB (by otype) trueITTy (by otype) (by otype) (liftT_trueIT (litTy 1) hj) hmid)

theorem instT_erT_lam_rhs {flb kD eD eb0 ebD a j : VExpr}
    (hflb : Tm env Γ flb) (hkD : Tm env Γ kD) (heD : Tm env Γ eD) (heb0 : Tm env Γ eb0) (hebD : Tm env Γ ebD) (ha : Tm env Γ a) (hj : Tm env Γ j) :
    Thm env Γ (instT (ifzT flb trueIT (ifzT kD (tagT 7 4 (pair trueST eb0)) (tagT 7 4 (pair eD ebD)))) a j =ₒ
      ifzT flb trueIT (ifzT kD (tagT 7 4 (pair trueST (instT eb0 a (S j)))) (tagT 7 4 (pair (instT eD a j) (instT ebD a (S j)))))) := by
  have h1 := instT_ifzT hflb trueITTy (by otype : Tm env Γ (ifzT kD (tagT 7 4 (pair trueST eb0)) (tagT 7 4 (pair eD ebD)))) ha hj
  have h2 := instT_ifzT hkD (by otype : Tm env Γ (tagT 7 4 (pair trueST eb0))) (by otype : Tm env Γ (tagT 7 4 (pair eD ebD))) ha hj
  have h3a := Thm.trans (by otype) (by otype) (by otype) (instT_lam trueSTTy heb0 ha hj)
    (tagT7_congr 4 (by otype) (by otype) (pair_congr (by otype) trueSTTy (by otype) (by otype) (instT_trueST ha hj) (Thm.refl (by otype))))
  have h3b := instT_lam heD hebD ha hj
  have h23 := Thm.trans (by otype) (by otype) (by otype) h2 (ifzT_congr hkD (by otype) (by otype) (by otype) (by otype) h3a h3b)
  exact Thm.trans (by otype) (by otype) (by otype) h1
    (ifzT_congr hflb (by otype) trueITTy (by otype) (by otype) (instT_trueIT ha hj) h23)

theorem instT_erT_forallE_rhs {A : VExpr} (hAc : A.ClosedN 0) {flB kD eD eB0 eBD a j : VExpr}
    (hflB : Tm env Γ flB) (hkD : Tm env Γ kD) (heD : Tm env Γ eD) (heB0 : Tm env Γ eB0) (heBD : Tm env Γ eBD) (ha : Tm env Γ a) (hj : Tm env Γ j) :
    Thm env Γ (instT (ifzT flB trueIT
        (ifzT (sub flB (lit 1))
          (ifzT kD (tagT 7 5 (pair (ElT (encExpr A) eD) (ElT (encExpr A) eB0))) (tagT 7 5 (pair eD (ElT (encExpr A) eBD))))
          (ifzT kD (tagT 7 5 (pair trueST eB0)) (tagT 7 5 (pair eD eBD))))) a j =ₒ
      ifzT flB trueIT
        (ifzT (sub flB (lit 1))
          (ifzT kD (tagT 7 5 (pair (ElT (encExpr A) (instT eD a j)) (ElT (encExpr A) (instT eB0 a (S j)))))
                   (tagT 7 5 (pair (instT eD a j) (ElT (encExpr A) (instT eBD a (S j))))))
          (ifzT kD (tagT 7 5 (pair trueST (instT eB0 a (S j)))) (tagT 7 5 (pair (instT eD a j) (instT eBD a (S j))))))) := by
  have ha1 := Thm.trans (by otype) (by otype) (by otype) (instT_forallE (ElTTy heD) (ElTTy heB0) ha hj)
    (tagT7_congr 5 (by otype) (by otype) (pair_congr (by otype) (by otype) (by otype) (by otype)
      (instT_ElT hAc heD ha hj) (instT_ElT hAc heB0 ha (STy hj))))
  have ha2 := Thm.trans (by otype) (by otype) (by otype) (instT_forallE heD (ElTTy heBD) ha hj)
    (tagT7_congr 5 (by otype) (by otype) (pair_congr (by otype) (by otype) (by otype) (by otype)
      (Thm.refl (by otype)) (instT_ElT hAc heBD ha (STy hj))))
  have ha_ := Thm.trans (by otype) (by otype) (by otype)
    (instT_ifzT hkD (by otype : Tm env Γ (tagT 7 5 (pair (ElT (encExpr A) eD) (ElT (encExpr A) eB0))))
      (by otype : Tm env Γ (tagT 7 5 (pair eD (ElT (encExpr A) eBD)))) ha hj)
    (ifzT_congr hkD (by otype) (by otype) (by otype) (by otype) ha1 ha2)
  have hb1 := Thm.trans (by otype) (by otype) (by otype) (instT_forallE trueSTTy heB0 ha hj)
    (tagT7_congr 5 (by otype) (by otype) (pair_congr (by otype) trueSTTy (by otype) (by otype)
      (instT_trueST ha hj) (Thm.refl (by otype))))
  have hb2 := instT_forallE heD heBD ha hj
  have hb_ := Thm.trans (by otype) (by otype) (by otype)
    (instT_ifzT hkD (by otype : Tm env Γ (tagT 7 5 (pair trueST eB0)))
      (by otype : Tm env Γ (tagT 7 5 (pair eD eBD))) ha hj)
    (ifzT_congr hkD (by otype) (by otype) (by otype) (by otype) hb1 hb2)
  have hmid := Thm.trans (by otype) (by otype) (by otype)
    (instT_ifzT (by otype : Tm env Γ (sub flB (lit 1))) (by otype) (by otype) ha hj)
    (ifzT_congr (by otype) (by otype) (by otype) (by otype) (by otype) ha_ hb_)
  exact Thm.trans (by otype) (by otype) (by otype)
    (instT_ifzT hflB trueITTy (by otype) ha hj)
    (ifzT_congr hflB (by otype) trueITTy (by otype) (by otype) (instT_trueIT ha hj) hmid)


theorem otrans {a b c : VExpr}
    (h1 : Thm env Γ (a =ₒ b)) (h2 : Thm env Γ (b =ₒ c))
    (ha : Tm env Γ a := by otype) (hb : Tm env Γ b := by otype) (hc : Tm env Γ c := by otype) :
    Thm env Γ (a =ₒ c) := Thm.trans ha hb hc h1 h2

theorem osymm {a b : VExpr}
    (h : Thm env Γ (a =ₒ b)) (ha : Tm env Γ a := by otype) (hb : Tm env Γ b := by otype) :
    Thm env Γ (b =ₒ a) := Thm.symm ha hb h

end ErUnfold

end Incomplete.FriedmanEr
