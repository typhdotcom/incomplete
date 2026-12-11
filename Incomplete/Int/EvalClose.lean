module

public import Incomplete.Int.EvalLaws
public import Incomplete.Int.Modal

/-!
# Closing lemma: internalized `ProvSymT e → BProvN (BProvN ⊥)`

Defines the Kleene-realizability extraction proposition at letterless LEM
`X₀ := BProvN ⊥ ∨ ¬BProvN ⊥`:
- `LemEvalProp e := (EvalT e ⌜0⌝ ∧ BProvN ⊥) ∨ (EvalT e ⌜1⌝ ∧ ¬BProvN ⊥)`
- `ProvSymT e := ∃ c, Prf_nat(⌜LemEvalProp (lit e)⌝, c) = 0`

Using internal Σ₁-completeness (`ok_exists`) for `EvalT` and `ProvSymT`, `EvalT_det`,
`zeroCode_ne_oneCode`, and internalized Löb's theorem (`loeb_int bchkNat_isChecker`),
this module proves:
- `blem_of_prov_lemEval : Thm (bounded natEnv) [] (∀ₒ e, ProvSymT e →ₒ BProvN (BProvN falseS))`.
-/

@[expose] public section

namespace Incomplete.EvalClose
open Lean4Lean
open Obj hiding appT appT_liftN appT_inst lt_of_le_of_lt
open VExpr Typing PR EvalPR EvalLaws

/-! ### `LemEvalProp`, `tmplHC`, and `ProvSymT` -/

/-- Extraction proposition for a realizer code `e` of `BProvN ⊥ ∨ ¬BProvN ⊥`. -/
noncomputable def LemEvalProp (e : VExpr) : VExpr :=
  disj (conj (EvalT e (numT zeroCode)) (BProvN falseS))
       (conj (EvalT e (numT oneCode)) (neg (BProvN falseS)))

/-- Internalized provability of `LemEvalProp (lit e)` in `bchkT natT`. -/
noncomputable def ProvSymT (e : VExpr) : VExpr :=
  ∃ₒ c, prf (bchkT natT) (tmplH [litT e.lift] (LemEvalProp (.bvar 0)) 0) c =ₒ zero

/-- PR code mirroring `tmplH hs B j`: computes the template Gödel number from PR hole codes `hs`. -/
def tmplHC (hs : List PR) : VExpr → Nat → PR
  | .bvar i, j =>
    if i < j then numC (encExpr (.bvar i))
    else if i - j < hs.length then hs.getD (i - j) .zero
    else numC (encExpr (.bvar (i - hs.length)))
  | .sort u, _ => numC (encExpr (.sort u))
  | .const c ls, _ => numC (encExpr (.const c ls))
  | .app f a, j => tagC 7 3 (cpair (tmplHC hs f j) (tmplHC hs a j))
  | .lam A b, j => tagC 7 4 (cpair (tmplHC hs A j) (tmplHC hs b (j + 1)))
  | .forallE A b, j => tagC 7 5 (cpair (tmplHC hs A j) (tmplHC hs b (j + 1)))
  | .proj s i e, j => tagC 7 6 (cpair (numC (encName s)) (cpair (numC i) (tmplHC hs e j)))

@[obj_simp] theorem BProvN_liftN {P : VExpr} {n k : Nat} : (BProvN P).liftN n k = BProvN P :=
  (Prov_closed (bchkT natT) P).liftN_eq (Nat.zero_le _)

@[obj_simp] theorem BProvN_inst {P x : VExpr} {k : Nat} : (BProvN P).inst x k = BProvN P := by
  unfold BProvN ProvC prf numT; simp only [obj_simp, Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem LemEvalProp_liftN {e : VExpr} {n k : Nat} :
    (LemEvalProp e).liftN n k = LemEvalProp (e.liftN n k) := by
  simp only [LemEvalProp, obj_simp]

@[obj_simp] theorem LemEvalProp_inst {e x : VExpr} {k : Nat} :
    (LemEvalProp e).inst x k = LemEvalProp (e.inst x k) := by
  simp only [LemEvalProp, obj_simp]

@[obj_simp] theorem ProvSymT_liftN {e : VExpr} {n k : Nat} :
    (ProvSymT e).liftN n k = ProvSymT (e.liftN n k) := by
  simp only [ProvSymT, obj_simp, VExpr.lift, ← VExpr.lift_liftN', Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem ProvSymT_inst {e x : VExpr} {k : Nat} :
    (ProvSymT e).inst x k = ProvSymT (e.inst x k) := by
  simp only [ProvSymT, obj_simp, VExpr.lift, Nat.zero_lt_succ, ite_true]

section Typing
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem BProvNTy (P : VExpr) : env.HasType Γ (BProvN P) (.sort .zero) :=
  ProvTy (bchkT natT) P

theorem LemEvalPropTy {e : VExpr} (he : Tm env Γ e) :
    env.HasType Γ (LemEvalProp e) (.sort .zero) := by
  unfold LemEvalProp BProvN; otype

theorem ProvSymTTy {e : VExpr} (he : Tm env Γ e) :
    env.HasType Γ (ProvSymT e) (.sort .zero) := by
  unfold ProvSymT; otype

end Typing

macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact BProvNTy _)
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine LemEvalPropTy ?_); otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine ProvSymTTy ?_); otype))

/-! ### `ev_tmplHC` and generic unary existential Σ₁-completeness -/

section Helpers
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

private theorem getD_map_ev {hs : List PR} {l : List VExpr} {i : Nat} (hi : i < hs.length) :
    (hs.map (ev · l)).getD i zero = ev (hs.getD i .zero) l := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]

private theorem tagT_congr {k t : Nat} {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (h : Thm env Γ (a =ₒ b)) : Thm env Γ (tagT k t a =ₒ tagT k t b) := by
  unfold tagT; orw [h]

private theorem pair_congr {a1 a2 b1 b2 : VExpr}
    (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2)
    (ea : Thm env Γ (a1 =ₒ a2)) (eb : Thm env Γ (b1 =ₒ b2)) :
    Thm env Γ (pair a1 b1 =ₒ pair a2 b2) := by
  orw [ea, eb]

theorem ev_tmplHC {l : List VExpr} (hl : Tms env Γ l) (hs : List PR) :
    ∀ (B : VExpr) (j : Nat), Thm env Γ (ev (tmplHC hs B j) l =ₒ tmplH (hs.map (ev · l)) B j)
  | .bvar i, j => by
    simp only [tmplHC, tmplH, List.length_map]
    split
    · rw [ev_numC_ctx]; exact Thm.refl (by otype)
    · split
      · rename_i hlt; rw [getD_map_ev hlt]; exact Thm.refl (evTy hl)
      · rw [ev_numC_ctx]; exact Thm.refl (by otype)
  | .sort u, _ => by simp only [tmplHC, tmplH]; rw [ev_numC_ctx]; exact Thm.refl (by otype)
  | .const c ls, _ => by simp only [tmplHC, tmplH]; rw [ev_numC_ctx]; exact Thm.refl (by otype)
  | .app f a, j => by
    simp only [tmplHC, tmplH]
    have ihf := ev_tmplHC hl hs f j
    have iha := ev_tmplHC hl hs a j
    have h1 := ev_tagC (k := 7) (t := 3) (f := cpair (tmplHC hs f j) (tmplHC hs a j)) hl
    have h2 := ev_cpair (p := tmplHC hs f j) (q := tmplHC hs a j) hl
    have h3 : Thm env Γ (ev (tmplHC hs (.app f a) j) l =ₒ
        tagT 7 3 (pair (ev (tmplHC hs f j) l) (ev (tmplHC hs a j) l))) :=
      Thm.trans (evTy hl) (by otype) (by otype) h1 (tagT_congr (evTy hl) (by otype) h2)
    exact Thm.trans (evTy hl) (by otype) (by otype) h3
      (tagT_congr (by otype) (by otype) (pair_congr (evTy hl) (by otype) (evTy hl) (by otype) ihf iha))
  | .lam A b, j => by
    simp only [tmplHC, tmplH]
    have ihA := ev_tmplHC hl hs A j
    have ihb := ev_tmplHC hl hs b (j + 1)
    have h1 := ev_tagC (k := 7) (t := 4) (f := cpair (tmplHC hs A j) (tmplHC hs b (j + 1))) hl
    have h2 := ev_cpair (p := tmplHC hs A j) (q := tmplHC hs b (j + 1)) hl
    have h3 : Thm env Γ (ev (tmplHC hs (.lam A b) j) l =ₒ
        tagT 7 4 (pair (ev (tmplHC hs A j) l) (ev (tmplHC hs b (j + 1)) l))) :=
      Thm.trans (evTy hl) (by otype) (by otype) h1 (tagT_congr (evTy hl) (by otype) h2)
    exact Thm.trans (evTy hl) (by otype) (by otype) h3
      (tagT_congr (by otype) (by otype) (pair_congr (evTy hl) (by otype) (evTy hl) (by otype) ihA ihb))
  | .forallE A b, j => by
    simp only [tmplHC, tmplH]
    have ihA := ev_tmplHC hl hs A j
    have ihb := ev_tmplHC hl hs b (j + 1)
    have h1 := ev_tagC (k := 7) (t := 5) (f := cpair (tmplHC hs A j) (tmplHC hs b (j + 1))) hl
    have h2 := ev_cpair (p := tmplHC hs A j) (q := tmplHC hs b (j + 1)) hl
    have h3 : Thm env Γ (ev (tmplHC hs (.forallE A b) j) l =ₒ
        tagT 7 5 (pair (ev (tmplHC hs A j) l) (ev (tmplHC hs b (j + 1)) l))) :=
      Thm.trans (evTy hl) (by otype) (by otype) h1 (tagT_congr (evTy hl) (by otype) h2)
    exact Thm.trans (evTy hl) (by otype) (by otype) h3
      (tagT_congr (by otype) (by otype) (pair_congr (evTy hl) (by otype) (evTy hl) (by otype) ihA ihb))
  | .proj s i e, j => by
    simp only [tmplHC, tmplH]
    have ihe := ev_tmplHC hl hs e j
    have h1 := ev_tagC (k := 7) (t := 6) (f := cpair (numC (encName s)) (cpair (numC i) (tmplHC hs e j))) hl
    have h2 := ev_cpair (p := numC (encName s)) (q := cpair (numC i) (tmplHC hs e j)) hl
    have h3 := ev_cpair (p := numC i) (q := tmplHC hs e j) hl
    rw [ev_numC_ctx] at h2 h3
    have h23 : Thm env Γ (ev (cpair (numC (encName s)) (cpair (numC i) (tmplHC hs e j))) l =ₒ
        pair (numT (encName s)) (pair (numT i) (tmplH (hs.map (ev · l)) e j))) :=
      Thm.trans (evTy hl) (by otype) (by otype) h2
        (pair_congr (by otype) (by otype) (evTy hl) (by otype) (Thm.refl (by otype))
          (Thm.trans (evTy hl) (by otype) (by otype) h3
            (pair_congr (by otype) (by otype) (evTy hl) (by otype) (Thm.refl (by otype)) ihe)))
    exact Thm.trans (evTy hl) (by otype) (by otype) h1 (tagT_congr (evTy hl) (by otype) h23)

/-- Generic internal Σ₁-completeness for a unary predicate `Q` witnessed by `ev f [e, w] = 0`. -/
theorem sigma1_ex_unary {T f : PR} (hT : IsChecker env T) {Q : VExpr}
    (hG : Thm env [] (allN 2 (imp ((valF f 2).inst zero 0) (Q.liftN 1 1))))
    {e w : VExpr} (he : Tm env Γ e) (hw : Tm env Γ w)
    (h0 : Thm env Γ (ev f [e, w] =ₒ zero)) :
    Thm env Γ (∃ₒ c, prf T (tmplH [litT e.lift] Q 0) c =ₒ zero) := by
  obtain ⟨z, s, hA⟩ := hT.allH
  obtain ⟨τ, hτ⟩ := ok_exists hA hT f 2
  obtain ⟨c, hc⟩ := hT.closed_prf hG
  have hl : Tms env Γ [e, w] := .cons he (.cons hw .nil)
  have p := hτ (Γ := Γ) hl rfl
  unfold okF at p
  simp only [List.map_cons, List.map_nil] at p
  have E1 : Thm env Γ (tmplH [litT (ev f [e, w]), litT e, litT w] (valF f 2) 0 =ₒ
      tmplH [numT (encExpr zero), litT e, litT w] (valF f 2) 0) :=
    tmplH_congr1 (hs₁ := []) .nil (.cons (by otype) (.cons (by otype) .nil)) (by otype) (by otype)
      (Thm.trans (by otype) (by otype) (by otype) (litT_congr (evTy hl) Obj.zeroTy h0) litT_zero) _ 0
  have e2 : tmplH [litT e, litT w] ((valF f 2).inst zero 0) 0 =
      tmplH [numT (encExpr zero), litT e, litT w] (valF f 2) 0 := by
    rw [← tmplH_zero [litT e, litT w]]
    exact tmplH_inst_insert [] [litT e, litT w] (e := zero) trivial _ 0
  have p2 := prf_congr (by otype) (by otype) (by otype) E1 p
  rw [← e2] at p2
  have h1 := prf_instC hA [var 1, var 0] (Γ := Γ) (l := [e, w]) hl hc
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, ev_var, List.getD_cons_zero, List.getD_cons_succ] at h1
  have h3 := hT.mpH (ys := [e, w]) hl (by otype) (by otype) h1 p2
  simp only [List.map_cons, List.map_nil] at h3
  have e3 : tmplH [litT e, litT w] (Q.liftN 1 1) 0 = tmplH [litT e] Q 0 :=
    tmplH_liftN_erase [litT e] [] (litT w) Q 0
  rw [e3] at h3
  exact Thm.exI (by otype) (by otype : Tm env Γ (mpX (ev (Obj.instC z s c [var 1, var 0]) [e, w]) (ev τ [e, w])))
    (h3.cast (by simp only [VExpr.lift, obj_simp]))

end Helpers

/-! ### Four-step proof of `blem_of_prov_lemEval` -/

/-- Step 1: `∀ e, LemEvalProp e → EvalT e ⌜1⌝ → ¬BProvN ⊥`. -/
theorem lemEval_one_imp_not_bprov :
    Thm (bounded natEnv) [] (∀ₒ e, LemEvalProp e →ₒ EvalT e (numT oneCode) →ₒ neg (BProvN falseS)) := by
  refine Thm.allI (Thm.introH (LemEvalPropTy (by otype)) fun hlem => ?_)
  rw [VExpr.lift, imp_liftN, EvalT_liftN, numT_liftN, neg_liftN, BProvN_liftN]
  refine Thm.introH (EvalTTy (by otype) (by otype)) fun hev1 => ?_
  let Δ := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) hev1
  have hlem' : Thm (bounded natEnv) Δ (LemEvalProp (.bvar 2)) :=
    hlem.weak.cast (by simp only [VExpr.lift, obj_simp])
  have hev1_n : Thm (bounded natEnv) Δ (EvalT (.bvar 2) (numT oneCode)) :=
    hev1.cast (by simp only [VExpr.lift, obj_simp])
  have hAty : (bounded natEnv).HasType Δ (EvalT (.bvar 2) (numT zeroCode) ∧ₒ BProvN falseS) (.sort .zero) := by otype
  have hBty : (bounded natEnv).HasType Δ (EvalT (.bvar 2) (numT oneCode) ∧ₒ neg (BProvN falseS)) (.sort .zero) := by otype
  refine (Thm.disjE hAty hBty (negTy (BProvNTy falseS)) hlem' ?_ ?_).cast (by simp only [VExpr.lift, obj_simp])
  · have hL : Thm (bounded natEnv) ((EvalT (.bvar 2) (numT zeroCode) ∧ₒ BProvN falseS) :: Δ)
        (EvalT (.bvar 3) (numT zeroCode) ∧ₒ BProvN falseS) :=
      (Thm.hyp .zero).cast (by simp only [VExpr.lift, obj_simp])
    have hev0 := Thm.conjE1 (by otype) (by otype) hL
    have hev1' : Thm (bounded natEnv) ((EvalT (.bvar 2) (numT zeroCode) ∧ₒ BProvN falseS) :: Δ)
        (EvalT (.bvar 3) (numT oneCode)) :=
      hev1_n.weak.cast (by simp only [VExpr.lift, obj_simp])
    have heq := EvalT_det (by otype) (by otype) (by otype) hev0 hev1'
    exact Thm.exfalso (zeroCode_ne_oneCode.mp heq) (by otype)
  · have hR : Thm (bounded natEnv) ((EvalT (.bvar 2) (numT oneCode) ∧ₒ neg (BProvN falseS)) :: Δ)
        (EvalT (.bvar 3) (numT oneCode) ∧ₒ neg (BProvN falseS)) :=
      (Thm.hyp .zero).cast (by simp only [VExpr.lift, obj_simp])
    exact (Thm.conjE2 (by otype) (by otype) hR).cast (by simp only [VExpr.lift, obj_simp])

/-- PR checker for `EvalT e ⌜1⌝` witnessed by trace `t`: takes `[e, t]` and runs
`evalChk2C [pair e oneCode, t]`. -/
def evalOneChkC : PR :=
  PR.push (var 1) (PR.push (cpair (var 1) (numC oneCode)) evalChk2C)

private theorem ev_evalOneChkC {env : Typing} [ObjEnv env] {Γ : List VExpr} {e t : VExpr}
    (he : Tm env Γ e) (ht : Tm env Γ t) :
    Thm env Γ (ev evalOneChkC [e, t] =ₒ evalChk2T e (numT oneCode) t) := by
  have hl : Tms env Γ [e, t] := .cons he (.cons ht .nil)
  have h1 := ev_push (f := evalOneChkC) rfl hl
  have h2 := ev_push (f := PR.push (cpair (var 1) (numC oneCode)) evalChk2C) rfl (.cons ht hl)
  have h3 := ev_cpair (p := var 1) (q := numC oneCode) (.cons ht hl)
  simp only [ev_var, List.getD_cons_zero, List.getD_cons_succ, ev_numC_ctx] at h1 h2 h3
  have h4 : Thm env Γ (ev evalChk2C [ev (cpair (var 1) (numC oneCode)) [t, e, t], t, e, t] =ₒ
      evalChk2T e (numT oneCode) t) := by
    have heq : ev evalChk2C [pair e (numT oneCode), t, e, t] = evalChk2T e (numT oneCode) t := by
      unfold evalChk2T ev
      exact (tr_closed evalChk2C).subst_congr fun i hi => by
        have := bnd_evalChk2C
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
    rw [← heq]
    exact (Thm.congr (f := ev evalChk2C [.bvar 0, t.lift, e.lift, t.lift])
      (by otype) (by otype) (by otype) h3).cast (by simp only [VExpr.lift, obj_simp])
  exact Thm.trans (evTy hl) (by otype) (by otype) h1
    (Thm.trans (by otype) (by otype) (by otype) h2 h4)

/-- Step 2: internal Σ₁-completeness for `EvalT e ⌜1⌝`. -/
theorem eval_one_sigma1 {Γ : List VExpr} {e : VExpr}
    (he : Tm (bounded natEnv) Γ e) (hev : Thm (bounded natEnv) Γ (EvalT e (numT oneCode))) :
    Thm (bounded natEnv) Γ (∃ₒ c, prf (bchkT natT) (tmplH [litT e.lift] (EvalT (.bvar 0) (numT oneCode)) 0) c =ₒ zero) := by
  have hG : Thm (bounded natEnv) []
      (allN 2 (imp ((valF evalOneChkC 2).inst zero 0) ((EvalT (.bvar 0) (numT oneCode)).liftN 1 1))) := by
    rw [valF_fin_eq, EvalT_liftN]
    refine allN_intro 2 (Γ := []) ?_
    refine Thm.introH (by otype) fun h0 => ?_
    let Δ0 := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) h0
    have h0' : Thm (bounded natEnv) Δ0 (ev evalOneChkC [.bvar 1, .bvar 2] =ₒ zero) :=
      h0.cast (by simp only [VExpr.lift, obj_simp])
    have heq := ev_evalOneChkC (env := bounded natEnv)
      (by otype : Tm (bounded natEnv) Δ0 (.bvar 1)) (by otype : Tm (bounded natEnv) Δ0 (.bvar 2))
    have hchk2 : Thm (bounded natEnv) Δ0 (evalChk2T (.bvar 1) (numT oneCode) (.bvar 2) =ₒ zero) :=
      Thm.trans (by otype) (by otype) Obj.zeroTy (Thm.symm (by otype) (by otype) heq) h0'
    have hex : Thm (bounded natEnv) Δ0 (EvalT (.bvar 1) (numT oneCode)) :=
      Thm.exI (by otype) (by otype : Tm (bounded natEnv) Δ0 (.bvar 2))
        (hchk2.cast (by unfold evalChk2T; simp only [VExpr.lift, obj_simp]))
    exact hex.cast (by simp only [VExpr.lift, obj_simp])
  refine Thm.exEHT (by otype) (by otype) hev fun ht hchk2 => ?_
  let Δ1 := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) hchk2
  have he' : Tm (bounded natEnv) Δ1 e.lift.lift := weakNat (weakNat he)
  have hchk2' : Thm (bounded natEnv) Δ1 (evalChk2T e.lift.lift (numT oneCode) (.bvar 1) =ₒ zero) :=
    hchk2.cast (by unfold evalChk2T; simp only [VExpr.lift, obj_simp])
  have h0 : Thm (bounded natEnv) Δ1 (ev evalOneChkC [e.lift.lift, .bvar 1] =ₒ zero) :=
    Thm.trans (by otype) (by otype) Obj.zeroTy (ev_evalOneChkC he' ht) hchk2'
  exact (sigma1_ex_unary bchkNat_isChecker hG he' ht h0).cast (by simp only [VExpr.lift, obj_simp])

/-- Step 3: `∀ e, LemEvalProp e → ProvSymT e → BProvN ⊥` (via internalized Löb). -/
theorem lemEval_provSym_imp_bprov :
    Thm (bounded natEnv) [] (∀ₒ e, LemEvalProp e →ₒ ProvSymT e →ₒ BProvN falseS) := by
  obtain ⟨z, s, hA⟩ := bchkNat_isChecker.allH
  obtain ⟨cL, hcL⟩ := bchkNat_isChecker.closed_prf lemEval_one_imp_not_bprov
  refine Thm.allI (Thm.introH (LemEvalPropTy (by otype)) fun hlem => ?_)
  rw [VExpr.lift, imp_liftN, ProvSymT_liftN, BProvN_liftN]
  refine Thm.introH (ProvSymTTy (by otype)) fun hps => ?_
  let Δ := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) hps
  have hlem' : Thm (bounded natEnv) Δ (LemEvalProp (.bvar 2)) :=
    hlem.weak.cast (by simp only [VExpr.lift, obj_simp])
  have hps_n : Thm (bounded natEnv) Δ (ProvSymT (.bvar 2)) :=
    hps.cast (by simp only [VExpr.lift, obj_simp])
  have hAty : (bounded natEnv).HasType Δ (EvalT (.bvar 2) (numT zeroCode) ∧ₒ BProvN falseS) (.sort .zero) := by otype
  have hBty : (bounded natEnv).HasType Δ (EvalT (.bvar 2) (numT oneCode) ∧ₒ neg (BProvN falseS)) (.sort .zero) := by otype
  refine (Thm.disjE hAty hBty (BProvNTy falseS) hlem' ?_ ?_).cast (by simp only [VExpr.lift, obj_simp])
  · have hL : Thm (bounded natEnv) ((EvalT (.bvar 2) (numT zeroCode) ∧ₒ BProvN falseS) :: Δ)
        (EvalT (.bvar 3) (numT zeroCode) ∧ₒ BProvN falseS) :=
      (Thm.hyp .zero).cast (by simp only [VExpr.lift, obj_simp])
    exact (Thm.conjE2 (by otype) (by otype) hL).cast (by simp only [VExpr.lift, obj_simp])
  · let ΔR := (EvalT (.bvar 2) (numT oneCode) ∧ₒ neg (BProvN falseS)) :: Δ
    have hR : Thm (bounded natEnv) ΔR (EvalT (.bvar 3) (numT oneCode) ∧ₒ neg (BProvN falseS)) :=
      (Thm.hyp .zero).cast (by simp only [VExpr.lift, obj_simp])
    have hev1 : Thm (bounded natEnv) ΔR (EvalT (.bvar 3) (numT oneCode)) := Thm.conjE1 (by otype) (by otype) hR
    have hps' : Thm (bounded natEnv) ΔR (ProvSymT (.bvar 3)) :=
      hps_n.weak.cast (by simp only [VExpr.lift, obj_simp])
    have hbox1 : Thm (bounded natEnv) ΔR
        (∃ₒ c, prf (bchkT natT) (tmplH [litT (VExpr.bvar 3).lift] (EvalT (.bvar 0) (numT oneCode)) 0) c =ₒ zero) :=
      eval_one_sigma1 (by otype) hev1
    refine (Thm.exEHT (by otype) (BProvNTy falseS) hps' fun hc1T hc1 => ?_).cast (by simp only [VExpr.lift, obj_simp])
    let Δ1 := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) hc1
    have hbox1' : Thm (bounded natEnv) Δ1
        (∃ₒ c, prf (bchkT natT) (tmplH [litT (VExpr.bvar 5).lift] (EvalT (.bvar 0) (numT oneCode)) 0) c =ₒ zero) :=
      hbox1.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
    refine (Thm.exEHT (by otype) (BProvNTy falseS) hbox1' fun hc2T hc2 => ?_).cast (by simp only [VExpr.lift, obj_simp])
    let Δ2 := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) hc2
    have he2 : Tm (bounded natEnv) Δ2 (.bvar 7) := by otype
    have hc1' : Thm (bounded natEnv) Δ2 (prf (bchkT natT) (tmplH [litT (.bvar 7)] (LemEvalProp (.bvar 0)) 0) (.bvar 3) =ₒ zero) :=
      hc1.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
    have hc2' : Thm (bounded natEnv) Δ2 (prf (bchkT natT) (tmplH [litT (.bvar 7)] (EvalT (.bvar 0) (numT oneCode)) 0) (.bvar 1) =ₒ zero) :=
      hc2.cast (by simp only [VExpr.lift, obj_simp])
    have hinst := prf_instC hA [var 0] (Γ := Δ2) (l := [.bvar 7]) (.cons he2 .nil)
      (hcL (Γ := Δ2))
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      ev_var, List.getD_cons_zero] at hinst
    have hmp1 := bchkNat_isChecker.mpH (ys := [.bvar 7]) (.cons he2 .nil) (by otype) (by otype) hinst hc1'
    have hmp2 := bchkNat_isChecker.mpH (ys := [.bvar 7]) (.cons he2 .nil) (by otype) hc2T hmp1 hc2'
    simp only [List.map_cons, List.map_nil] at hmp2
    have hneg_cl : (neg (BProvN falseS)).ClosedN :=
      (negTy (ProvTy (env := bounded natEnv) (bchkT natT) falseS)).closedN.1
    rw [tmplH_closed [litT (.bvar 7)] (neg (BProvN falseS)) 0 hneg_cl] at hmp2
    have hmp3 := prf_congr (by otype) (by otype) (by otype) (tmplH_nil (neg (BProvN falseS)) 0) hmp2
    have hboxNeg : Thm (bounded natEnv) Δ2 (BProvN (neg (BProvN falseS))) :=
      Thm.exI (by otype) (by otype : Tm (bounded natEnv) Δ2 (mpX (mpX (ev (Obj.instC z s cL [var 0]) [.bvar 7]) (.bvar 3)) (.bvar 1)))
        (hmp3.cast (by simp only [obj_simp]))
    have hloeb : Thm (bounded natEnv) Δ2 (imp (BProvN (neg (BProvN falseS))) (BProvN falseS)) :=
      (loeb_int bchkNat_isChecker falseS_closed).weak0
    exact (hloeb.mp hboxNeg).cast (by simp only [VExpr.lift, obj_simp])

/-- PR code computing `tmplH [litT e] (LemEvalProp (.bvar 0)) 0` from `e` in slot `0`. -/
noncomputable def lemTmplC : PR := tmplHC [litC] (LemEvalProp (.bvar 0)) 0

/-- PR checker for `ProvSymT e` witnessed by certificate `c`: takes `[e, c]` and runs
`bchkT natT` on `[ev lemTmplC [e], c]`. -/
noncomputable def provLemChkC : PR :=
  PR.push (var 1) (PR.push (ren Nat.succ lemTmplC) (bchkT natT))

private theorem ev_provLemChkC {env : Typing} [ObjEnv env] {Γ : List VExpr} {e c : VExpr}
    (he : Tm env Γ e) (hc : Tm env Γ c) :
    Thm env Γ (ev provLemChkC [e, c] =ₒ prf (bchkT natT) (tmplH [litT e] (LemEvalProp (.bvar 0)) 0) c) := by
  have hl : Tms env Γ [e, c] := .cons he (.cons hc .nil)
  have h1 := ev_push (f := provLemChkC) rfl hl
  have h2 := ev_push (f := PR.push (ren Nat.succ lemTmplC) (bchkT natT)) rfl (.cons hc hl)
  simp only [ev_var, List.getD_cons_zero, List.getD_cons_succ] at h1 h2
  have hren : Thm env Γ (ev (ren Nat.succ lemTmplC) [c, e, c] =ₒ ev lemTmplC [e, c]) :=
    ev_ren_eq Nat.succ (.cons hc hl) (valS_succ c [e, c])
  have htmpl : Thm env Γ (ev lemTmplC [e, c] =ₒ tmplH [litT e] (LemEvalProp (.bvar 0)) 0) := by
    have h := ev_tmplHC hl [litC] (LemEvalProp (.bvar 0)) 0
    simp only [List.map_cons, List.map_nil] at h
    have hlit : Thm env Γ (ev litC [e, c] =ₒ litT e) := by
      have heq : ev litC [e, c] = litT e := by
        unfold litT ev
        exact (tr_closed litC).subst_congr fun i hi => by
          have := bnd_litC
          rcases (by omega : i = 0) with rfl; rfl
      rw [heq]; exact Thm.refl (by otype)
    exact Thm.trans (evTy hl) (by otype) (by otype) h
      (tmplH_congr1 (hs₁ := []) .nil .nil (evTy hl) (by otype) hlit _ 0)
  have hs : Thm env Γ (ev (ren Nat.succ lemTmplC) [c, e, c] =ₒ tmplH [litT e] (LemEvalProp (.bvar 0)) 0) :=
    Thm.trans (by otype) (evTy hl) (by otype) hren htmpl
  have h4 : Thm env Γ (ev (bchkT natT) [ev (ren Nat.succ lemTmplC) [c, e, c], c, e, c] =ₒ
      prf (bchkT natT) (tmplH [litT e] (LemEvalProp (.bvar 0)) 0) c) := by
    have heq : ev (bchkT natT) [tmplH [litT e] (LemEvalProp (.bvar 0)) 0, c, e, c] =
        prf (bchkT natT) (tmplH [litT e] (LemEvalProp (.bvar 0)) 0) c := by
      unfold prf ev
      exact (tr_closed (bchkT natT)).subst_congr fun i hi => by
        have := bnd_bchkT natT
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
    rw [← heq]
    exact (Thm.congr (f := ev (bchkT natT) [.bvar 0, c.lift, e.lift, c.lift])
      (by otype) (by otype) (by otype) hs).cast (by simp only [VExpr.lift, obj_simp])
  exact Thm.trans (evTy hl) (by otype) (by otype) h1
    (Thm.trans (by otype) (by otype) (by otype) h2 h4)

/-- Step 4: internal Σ₁-completeness for `ProvSymT e`. -/
theorem provSym_sigma1 {Γ : List VExpr} {e : VExpr}
    (he : Tm (bounded natEnv) Γ e) (hps : Thm (bounded natEnv) Γ (ProvSymT e)) :
    Thm (bounded natEnv) Γ (∃ₒ c, prf (bchkT natT) (tmplH [litT e.lift] (ProvSymT (.bvar 0)) 0) c =ₒ zero) := by
  have hG : Thm (bounded natEnv) []
      (allN 2 (imp ((valF provLemChkC 2).inst zero 0) ((ProvSymT (.bvar 0)).liftN 1 1))) := by
    rw [valF_fin_eq, ProvSymT_liftN]
    refine allN_intro 2 (Γ := []) ?_
    refine Thm.introH (by otype) fun h0 => ?_
    let Δ0 := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) h0
    have h0' : Thm (bounded natEnv) Δ0 (ev provLemChkC [.bvar 1, .bvar 2] =ₒ zero) :=
      h0.cast (by simp only [VExpr.lift, obj_simp])
    have heq := ev_provLemChkC (env := bounded natEnv)
      (by otype : Tm (bounded natEnv) Δ0 (.bvar 1)) (by otype : Tm (bounded natEnv) Δ0 (.bvar 2))
    have hprf : Thm (bounded natEnv) Δ0
        (prf (bchkT natT) (tmplH [litT (.bvar 1)] (LemEvalProp (.bvar 0)) 0) (.bvar 2) =ₒ zero) :=
      Thm.trans (by otype) (by otype) Obj.zeroTy (Thm.symm (by otype) (by otype) heq) h0'
    have hex : Thm (bounded natEnv) Δ0 (ProvSymT (.bvar 1)) :=
      Thm.exI (by otype) (by otype : Tm (bounded natEnv) Δ0 (.bvar 2))
        (hprf.cast (by simp only [VExpr.lift, obj_simp]))
    exact hex.cast (by simp only [VExpr.lift, obj_simp])
  refine Thm.exEHT (by otype) (by otype) hps fun hcT hprf => ?_
  let Δ1 := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) hprf
  have he' : Tm (bounded natEnv) Δ1 e.lift.lift := weakNat (weakNat he)
  have hprf' : Thm (bounded natEnv) Δ1
      (prf (bchkT natT) (tmplH [litT e.lift.lift] (LemEvalProp (.bvar 0)) 0) (.bvar 1) =ₒ zero) :=
    hprf.cast (by simp only [VExpr.lift, obj_simp])
  have h0 : Thm (bounded natEnv) Δ1 (ev provLemChkC [e.lift.lift, .bvar 1] =ₒ zero) :=
    Thm.trans (by otype) (by otype) Obj.zeroTy (ev_provLemChkC he' hcT) hprf'
  exact (sigma1_ex_unary bchkNat_isChecker hG he' hcT h0).cast (by simp only [VExpr.lift, obj_simp])

/-- **Closing lemma**: inside `bounded natEnv`, if `e` provably satisfies `LemEvalProp (lit e)`
in `bchkT natT`, then `BProvN (BProvN ⊥)` holds. -/
theorem blem_of_prov_lemEval :
    Thm (bounded natEnv) [] (∀ₒ e, ProvSymT e →ₒ BProvN (BProvN falseS)) := by
  obtain ⟨z, s, hA⟩ := bchkNat_isChecker.allH
  obtain ⟨cM, hcM⟩ := bchkNat_isChecker.closed_prf lemEval_provSym_imp_bprov
  refine Thm.allI (Thm.introH (ProvSymTTy (by otype)) fun hps => ?_)
  let Δ := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) hps
  have hps_n : Thm (bounded natEnv) Δ (ProvSymT (.bvar 1)) :=
    hps.cast (by simp only [VExpr.lift, obj_simp])
  have hboxPS : Thm (bounded natEnv) Δ
      (∃ₒ c, prf (bchkT natT) (tmplH [litT (VExpr.bvar 1).lift] (ProvSymT (.bvar 0)) 0) c =ₒ zero) :=
    provSym_sigma1 (by otype) hps_n
  refine (Thm.exEHT (by otype) (BProvNTy (BProvN falseS)) hps_n fun hc1T hc1 => ?_).cast (by simp only [VExpr.lift, obj_simp])
  let Δ1 := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) hc1
  have hboxPS' : Thm (bounded natEnv) Δ1
      (∃ₒ c, prf (bchkT natT) (tmplH [litT (VExpr.bvar 3).lift] (ProvSymT (.bvar 0)) 0) c =ₒ zero) :=
    hboxPS.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
  refine (Thm.exEHT (by otype) (BProvNTy (BProvN falseS)) hboxPS' fun hc2T hc2 => ?_).cast (by simp only [VExpr.lift, obj_simp])
  let Δ2 := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) hc2
  have he2 : Tm (bounded natEnv) Δ2 (.bvar 5) := by otype
  have hc1' : Thm (bounded natEnv) Δ2
      (prf (bchkT natT) (tmplH [litT (.bvar 5)] (LemEvalProp (.bvar 0)) 0) (.bvar 3) =ₒ zero) :=
    hc1.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
  have hc2' : Thm (bounded natEnv) Δ2
      (prf (bchkT natT) (tmplH [litT (.bvar 5)] (ProvSymT (.bvar 0)) 0) (.bvar 1) =ₒ zero) :=
    hc2.cast (by simp only [VExpr.lift, obj_simp])
  have hinst := prf_instC hA [var 0] (Γ := Δ2) (l := [.bvar 5]) (.cons he2 .nil)
    (hcM (Γ := Δ2))
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    ev_var, List.getD_cons_zero] at hinst
  have hmp1 := bchkNat_isChecker.mpH (ys := [.bvar 5]) (.cons he2 .nil) (by otype) (by otype) hinst hc1'
  have hmp2 := bchkNat_isChecker.mpH (ys := [.bvar 5]) (.cons he2 .nil) (by otype) hc2T hmp1 hc2'
  simp only [List.map_cons, List.map_nil] at hmp2
  rw [tmplH_closed [litT (.bvar 5)] (BProvN falseS) 0 (Prov_closed (bchkT natT) falseS)] at hmp2
  have hmp3 := prf_congr (by otype) (by otype) (by otype) (tmplH_nil (BProvN falseS) 0) hmp2
  have hbox2 : Thm (bounded natEnv) Δ2 (BProvN (BProvN falseS)) :=
    Thm.exI (by otype) (by otype : Tm (bounded natEnv) Δ2 (mpX (mpX (ev (Obj.instC z s cM [var 0]) [.bvar 5]) (.bvar 3)) (.bvar 1)))
      (hmp3.cast (by simp only [obj_simp]))
  exact hbox2.cast (by simp only [VExpr.lift, obj_simp])

end Incomplete.EvalClose
