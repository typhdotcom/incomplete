module

public import Incomplete.Int.ExprPR
public meta import Lean

/-!
# Commutation identities for `liftT`, `instT`, `tmplE`, `insCtxT`, `delCtxT`

All proofs run inside any `ObjEnv env` (in particular `bounded natEnv`) using `expr_ind` and
`onorm_c`, never unfolding `liftC`/`instC` during simplification.
-/

@[expose] public section

namespace Incomplete.ExprComm
open Lean4Lean
open VExpr Typing Obj PR CertRules ExprPR

/-- Fast `orw` without the 20M-heartbeat `orefl` fallback. -/
syntax "orw_ " "[" Lean.Parser.Tactic.rwRule,* "]" (" at " ident)? : tactic

elab_rules : tactic
  | `(tactic| orw_ [$rs,*] $[at $x]?) => do
    for r in rs.getElems do
      let loc ← x.mapM fun x => Lean.Elab.Tactic.withMainContext do
        return (← Lean.Meta.getLocalDeclFromUserName x.getId).fvarId
      match r with
      | `(Lean.Parser.Tactic.rwRule| ← $t:term) => Incomplete.Obj.orwCore t true loc
      | `(Lean.Parser.Tactic.rwRule| $t:term) => Incomplete.Obj.orwCore t false loc
      | _ => Lean.Elab.throwUnsupportedSyntax
    if x.isNone then
      let s ← Lean.saveState
      try
        Lean.Elab.Tactic.withMainContext do
          let tgt ← Lean.instantiateMVars (← (← Lean.Elab.Tactic.getMainGoal).getType)
          let_expr Incomplete.Obj.Thm _ _ eq := tgt | s.restore; return
          let_expr Incomplete.Obj.EqN lhs rhs := eq | s.restore; return
          if ← Lean.Meta.withReducible (Lean.Meta.isDefEq lhs rhs) then
            Lean.Elab.Tactic.evalTactic (← `(tactic| orefl))
          else
            s.restore
      catch _ => s.restore

/-- Non-`rfl` versions of `all`/`S`/`lift` normalization so `simp` never drops them and triggers
kernel WHNF unfolding of `ev` terms under nested binders. -/
@[obj_simp high] theorem all_liftN_nr {P : VExpr} {n k : Nat} : (all P).liftN n k = all (P.liftN n (k + 1)) := by
  cases P <;> rfl
@[obj_simp high] theorem all_inst_nr {P e : VExpr} {k : Nat} : (all P).inst e k = all (P.inst e (k + 1)) := by
  cases P <;> rfl
@[obj_simp high] theorem S_liftN_nr {a : VExpr} {n k : Nat} : (S a).liftN n k = S (a.liftN n k) := by
  cases a <;> rfl
@[obj_simp high] theorem S_inst_nr {a e : VExpr} {k : Nat} : (S a).inst e k = S (a.inst e k) := by
  cases a <;> rfl
theorem VExpr_lift_nr {e : VExpr} : e.lift = e.liftN 1 0 := by
  cases e <;> rfl

macro "onorm_c" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [VExpr_lift_nr, List.cons_append, List.nil_append, List.length_cons,
    List.length_nil, List.map_cons, List.map_nil, obj_simp] $[$loc]?)

/-- Non-unfolding `olift`: weakens `h` to the goal's context and normalizes via `onorm_c`. -/
elab "olift_c " h:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let rec consDepth : Lean.Expr → Nat
    | .app (.app (.app (.const ``List.cons _) _) _) tail => consDepth tail + 1
    | _ => 0
  let goal ← Lean.Elab.Tactic.getMainGoal
  let_expr Incomplete.Obj.Thm env Γ _ := ← Lean.instantiateMVars (← goal.getType)
    | throwError "olift_c: goal is not `Thm env Γ P`"
  let d ← Lean.Meta.getLocalDeclFromUserName h.getId
  let_expr Incomplete.Obj.Thm _ Γ₀ P := ← Lean.instantiateMVars d.type
    | throwError "olift_c: {h} is not `Thm env Γ P`"
  let d₀ := consDepth Γ₀
  let mut cur := Γ
  let mut pre := #[]
  while true do
    if cur == Γ₀ then break
    if consDepth cur == d₀ then
      if ← Lean.Meta.withReducible (Lean.Meta.isDefEq cur Γ₀) then break
    let cur' ← match cur with
      | .app (.app (.app (.const ``List.cons _) _) _) _ => pure cur
      | _ => Lean.Meta.whnfR cur
    let_expr List.cons _ A rest := cur' | throwError "olift_c: {Γ₀} is not a suffix of {Γ}"
    pre := pre.push A
    cur := rest
  let Δ ← Lean.Meta.mkListLit (Lean.mkConst ``Lean4Lean.VExpr) pre.toList
  let pf ← Lean.Meta.mkAppM ``Incomplete.Obj.Thm.weakL #[Δ, d.toExpr]
  let ty ← Lean.Meta.mkAppM ``Incomplete.Obj.Thm
    #[env, Γ, Lean.mkApp3 (Lean.mkConst ``Lean4Lean.VExpr.liftN) (Lean.toExpr pre.size) P (Lean.toExpr 0)]
  let (_, g) ← (← goal.assert d.userName ty (← Lean.Meta.mkExpectedTypeHint pf ty)).intro1P
  Lean.Elab.Tactic.replaceMainGoal [← g.tryClear d.fvarId]
  Lean.Elab.Tactic.evalTactic (← `(tactic| try onorm_c at $h:ident))

macro "ointro_c" : tactic => `(tactic|
  first
  | refine Thm.allI ?_
  | (refine Thm.intro ?_ ?_; otype; try onorm_c))

macro "ointro_c " colGt h:ident : tactic => `(tactic|
  (refine Thm.introH ?_ fun $h => ?_; otype; try onorm_c at $h:ident ⊢))

section
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 500000

private theorem allAt {P : VExpr} (h : Thm env Γ (all P)) (a : VExpr) (ha : Tm env Γ a) :
    Thm env Γ (P.inst a) := Thm.allE h ha

private theorem succ_le_add_succ {a b c : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c)
    (h : Thm env Γ (a ≤ₒ add b c)) : Thm env Γ (S a ≤ₒ add (S b) c) := by
  orw_ [succ_add]; exact succ_le_succ ha (by otype) h

private theorem add_succ_le_succ {a b c : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c)
    (h : Thm env Γ (add a b ≤ₒ c)) : Thm env Γ (add (S a) b ≤ₒ S c) := by
  orw_ [succ_add]; exact succ_le_succ (by otype) hc h

private theorem sub_succ_of_le {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k)
    (hmk : Thm env Γ (m ≤ₒ k)) : Thm env Γ (sub (S k) m =ₒ S (sub k m)) := by
  have h1 := add_sub_of_le hm hk hmk
  have h2 : Thm env Γ (add (S (sub k m)) m =ₒ S k) := by
    orw_ [succ_add, add_comm (a := sub k m), h1]
  orw_ [← h2, add_sub_cancel]

private theorem le_sub_one_of_succ_le {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k)
    (h : Thm env Γ (S m ≤ₒ k)) : Thm env Γ (m ≤ₒ sub k (lit 1)) := by
  have hpos : Thm env Γ (zero <ₒ k) := lt_of_le_of_lt Obj.zeroTy hm hk (zero_le hm) h
  refine le_of_succ_le_succ hm (by otype) ?_
  orw_ [succ_sub_one_of_pos hk hpos]; exact h

private theorem sub_sub_one_eq_sub_succ {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k)
    (h : Thm env Γ (S m ≤ₒ k)) : Thm env Γ (sub (sub k (lit 1)) m =ₒ sub k (S m)) := by
  have h1 : Thm env Γ (add (lit 1) m ≤ₒ k) := by orw_ [add_one_eq_succ]; exact h
  orw_ [sub_add_sub_comm hk (litTy 1) hm h1, add_one_eq_succ]

/-! ### `liftT` / `liftT` commutations -/

/-- `k ≤ₒ j → liftT (lit 1) (liftT m e j) k =ₒ liftT m (liftT (lit 1) e k) (S j)`. -/
theorem liftT_liftT_comm_c :
    Thm env [] (∀ₒ e, ∀ₒ m, ∀ₒ k, ∀ₒ j, k ≤ₒ j →ₒ
      liftT (lit 1) (liftT m e j) k =ₒ liftT m (liftT (lit 1) e k) (S j)) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ m, ∀ₒ k, ∀ₒ j, k ≤ₒ j →ₒ liftT (lit 1) (liftT m (.bvar 3) j) k =ₒ liftT m (liftT (lit 1) (.bvar 3) k) (S j))
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hkj
    let Δ := [(.bvar 1 ≤ₒ .bvar 0), nat, nat, nat, nat]
    have hi : Tm env Δ (.bvar 4) := by otype
    have hm : Tm env Δ (.bvar 3) := by otype
    have hk : Tm env Δ (.bvar 2) := by otype
    have hj : Tm env Δ (.bvar 1) := by otype
    have hkj' : Thm env Δ (.bvar 2 ≤ₒ .bvar 1) := hkj
    refine Thm.disjE (by otype) (by otype) (by otype) (lt_or_ge hi hk) ?_ ?_
    · onorm_c
      have hik : Thm env ((.bvar 4 <ₒ .bvar 2) :: Δ) (.bvar 5 <ₒ .bvar 3) := by
        have h := Thm.hyp (env := env) (Γ := (.bvar 4 <ₒ .bvar 2) :: Δ) .zero; onorm_c at h; exact h
      have hkj1 : Thm env ((.bvar 4 <ₒ .bvar 2) :: Δ) (.bvar 3 ≤ₒ .bvar 2) := by
        have h := hkj'.weak (A := .bvar 4 <ₒ .bvar 2); onorm_c at h; exact h
      have hij : Thm env ((.bvar 4 <ₒ .bvar 2) :: Δ) (.bvar 5 <ₒ .bvar 2) :=
        lt_of_lt_of_le (by otype) (by otype) (by otype) hik hkj1
      have hiSj : Thm env ((.bvar 4 <ₒ .bvar 2) :: Δ) (.bvar 5 <ₒ S (.bvar 2)) :=
        lt_trans (by otype) (by otype) (by otype) hij (lt_succ (by otype))
      orw_ [liftT_bvar_lt (h := hij),
        liftT_bvar_lt (h := hik),
        liftT_bvar_lt (h := hiSj)]
    · onorm_c
      have hki : Thm env ((.bvar 2 ≤ₒ .bvar 4) :: Δ) (.bvar 3 ≤ₒ .bvar 5) := by
        have h := Thm.hyp (env := env) (Γ := (.bvar 2 ≤ₒ .bvar 4) :: Δ) .zero; onorm_c at h; exact h
      have hkj1 : Thm env ((.bvar 2 ≤ₒ .bvar 4) :: Δ) (.bvar 3 ≤ₒ .bvar 2) := by
        have h := hkj'.weak (A := .bvar 2 ≤ₒ .bvar 4); onorm_c at h; exact h
      let Δ1 := (.bvar 2 ≤ₒ .bvar 4) :: Δ
      refine Thm.disjE (by otype) (by otype) (by otype)
        (lt_or_ge (Γ := Δ1) (by otype : Tm env Δ1 (.bvar 5)) (by otype : Tm env Δ1 (.bvar 2))) ?_ ?_
      · onorm_c
        have hij : Thm env ((.bvar 5 <ₒ .bvar 2) :: Δ1) (.bvar 6 <ₒ .bvar 3) := by
          have h := Thm.hyp (env := env) (Γ := (.bvar 5 <ₒ .bvar 2) :: Δ1) .zero; onorm_c at h; exact h
        have hki2 : Thm env ((.bvar 5 <ₒ .bvar 2) :: Δ1) (.bvar 4 ≤ₒ .bvar 6) := by
          have h := hki.weak (A := .bvar 5 <ₒ .bvar 2); onorm_c at h; exact h
        have hSi : Thm env ((.bvar 5 <ₒ .bvar 2) :: Δ1) (add (lit 1) (.bvar 6) <ₒ S (.bvar 3)) := by
          orw_ [add_one_eq_succ]
          exact succ_le_succ (by otype) (by otype) hij
        orw_ [liftT_bvar_lt (h := hij),
          liftT_bvar_ge (h := hki2),
          liftT_bvar_lt (h := hSi)]
      · onorm_c
        have hji : Thm env ((.bvar 2 ≤ₒ .bvar 5) :: Δ1) (.bvar 3 ≤ₒ .bvar 6) := by
          have h := Thm.hyp (env := env) (Γ := (.bvar 2 ≤ₒ .bvar 5) :: Δ1) .zero; onorm_c at h; exact h
        have hki2 : Thm env ((.bvar 2 ≤ₒ .bvar 5) :: Δ1) (.bvar 4 ≤ₒ .bvar 6) := by
          have h := hki.weak (A := .bvar 2 ≤ₒ .bvar 5); onorm_c at h; exact h
        have hkmi : Thm env ((.bvar 2 ≤ₒ .bvar 5) :: Δ1) (.bvar 4 ≤ₒ add (.bvar 5) (.bvar 6)) :=
          le_trans (by otype) (by otype) (by otype) hki2 (le_add_left (by otype) (by otype))
        have hSj : Thm env ((.bvar 2 ≤ₒ .bvar 5) :: Δ1) (S (.bvar 3) ≤ₒ add (lit 1) (.bvar 6)) := by
          orw_ [add_one_eq_succ]
          exact succ_le_succ (by otype) (by otype) hji
        orw_ [liftT_bvar_ge (h := hji),
          liftT_bvar_ge (h := hkmi),
          liftT_bvar_ge (h := hki2),
          liftT_bvar_ge (h := hSj)]
        have hcomm : Thm env ((.bvar 2 ≤ₒ .bvar 5) :: Δ1)
            (add (lit 1) (add (.bvar 5) (.bvar 6)) =ₒ add (.bvar 5) (add (lit 1) (.bvar 6))) := by
          orw_ [← add_assoc, add_comm (a := lit 1) (b := .bvar 5), add_assoc]
        orw_ [hcomm]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_sort, liftT_sort, liftT_sort]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_const, liftT_const, liftT_const]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c hkj
    olift_c ih1
    olift_c ih2
    have hkj' := hkj
    have h1 := by
      have s1 := allAt ih1 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hkj'
    have h2 := by
      have s1 := allAt ih2 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hkj'
    orw_ [liftT_app,
      liftT_app,
      liftT_app,
      liftT_app, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c hkj
    olift_c ih1
    olift_c ih2
    have hkj' := hkj
    have h1 := by
      have s1 := allAt ih1 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hkj'
    have h2 := by
      have s1 := allAt ih2 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (S (.bvar 2)) (by otype); onorm_c at s2
      have s3 := allAt s2 (S (.bvar 1)) (by otype); onorm_c at s3
      exact s3.mp (succ_le_succ (by otype) (by otype) hkj')
    orw_ [liftT_lam,
      liftT_lam,
      liftT_lam,
      liftT_lam, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c hkj
    olift_c ih1
    olift_c ih2
    have hkj' := hkj
    have h1 := by
      have s1 := allAt ih1 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hkj'
    have h2 := by
      have s1 := allAt ih2 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (S (.bvar 2)) (by otype); onorm_c at s2
      have s3 := allAt s2 (S (.bvar 1)) (by otype); onorm_c at s3
      exact s3.mp (succ_le_succ (by otype) (by otype) hkj')
    orw_ [liftT_forallE,
      liftT_forallE,
      liftT_forallE,
      liftT_forallE, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hkj
    olift_c ih
    have hkj' := hkj
    have h1 := by
      have s1 := allAt ih (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hkj'
    orw_ [liftT_proj,
      liftT_proj,
      liftT_proj,
      liftT_proj, h1]

theorem liftT_liftT_comm {m e k j : VExpr}
    (hm : Tm env Γ m) (he : Tm env Γ e) (hk : Tm env Γ k) (hj : Tm env Γ j)
    (hkj : Thm env Γ (k ≤ₒ j)) :
    Thm env Γ (liftT (lit 1) (liftT m e j) k =ₒ liftT m (liftT (lit 1) e k) (S j)) := by
  have h := (liftT_liftT_comm_c (env := env)).weak0 (Γ := Γ)
  have h1 := Thm.allE h he; onorm_c at h1
  have h2 := Thm.allE h1 hm; onorm_c at h2
  have h3 := Thm.allE h2 hk; onorm_c at h3
  have h4 := Thm.allE h3 hj; onorm_c at h4
  exact h4.mp hkj

/-- `j ≤ₒ k → k ≤ₒ add j m → liftT (lit 1) (liftT m e j) k =ₒ liftT (S m) e j`. -/
theorem liftT_liftT_absorb_c :
    Thm env [] (∀ₒ e, ∀ₒ m, ∀ₒ j, ∀ₒ k, j ≤ₒ k →ₒ k ≤ₒ add j m →ₒ
      liftT (lit 1) (liftT m e j) k =ₒ liftT (S m) e j) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ m, ∀ₒ j, ∀ₒ k, j ≤ₒ k →ₒ k ≤ₒ add j m →ₒ liftT (lit 1) (liftT m (.bvar 3) j) k =ₒ liftT (S m) (.bvar 3) j)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hjk; ointro_c hkjm
    let Δ := [(.bvar 1 ≤ₒ add (.bvar 2) (.bvar 3)), (.bvar 1 ≤ₒ .bvar 0), nat, nat, nat, nat]
    have hi : Tm env Δ (.bvar 5) := by otype
    have hm : Tm env Δ (.bvar 4) := by otype
    have hj : Tm env Δ (.bvar 3) := by otype
    have hk : Tm env Δ (.bvar 2) := by otype
    have hjk' : Thm env Δ (.bvar 3 ≤ₒ .bvar 2) := by
      have h := hjk.weak (A := .bvar 1 ≤ₒ add (.bvar 2) (.bvar 3)); onorm_c at h; exact h
    have hkjm' : Thm env Δ (.bvar 2 ≤ₒ add (.bvar 3) (.bvar 4)) := hkjm
    refine Thm.disjE (by otype) (by otype) (by otype) (lt_or_ge hi hj) ?_ ?_
    · onorm_c
      have hij : Thm env ((.bvar 5 <ₒ .bvar 3) :: Δ) (.bvar 6 <ₒ .bvar 4) := by
        have h := Thm.hyp (env := env) (Γ := (.bvar 5 <ₒ .bvar 3) :: Δ) .zero; onorm_c at h; exact h
      have hjk1 : Thm env ((.bvar 5 <ₒ .bvar 3) :: Δ) (.bvar 4 ≤ₒ .bvar 3) := by
        have h := hjk'.weak (A := .bvar 5 <ₒ .bvar 3); onorm_c at h; exact h
      have hik : Thm env ((.bvar 5 <ₒ .bvar 3) :: Δ) (.bvar 6 <ₒ .bvar 3) :=
        lt_of_lt_of_le (by otype) (by otype) (by otype) hij hjk1
      orw_ [liftT_bvar_lt (h := hij),
        liftT_bvar_lt (h := hik),
        liftT_bvar_lt (h := hij)]
    · onorm_c
      have hji : Thm env ((.bvar 3 ≤ₒ .bvar 5) :: Δ) (.bvar 4 ≤ₒ .bvar 6) := by
        have h := Thm.hyp (env := env) (Γ := (.bvar 3 ≤ₒ .bvar 5) :: Δ) .zero; onorm_c at h; exact h
      have hkjm1 : Thm env ((.bvar 3 ≤ₒ .bvar 5) :: Δ) (.bvar 3 ≤ₒ add (.bvar 4) (.bvar 5)) := by
        have h := hkjm'.weak (A := .bvar 3 ≤ₒ .bvar 5); onorm_c at h; exact h
      have hkle : Thm env ((.bvar 3 ≤ₒ .bvar 5) :: Δ) (.bvar 3 ≤ₒ add (.bvar 5) (.bvar 6)) := by
        have h1 := add_le_add_right (by otype) (by otype) (by otype : Tm env ((.bvar 3 ≤ₒ .bvar 5) :: Δ) (.bvar 5)) hji
        have h2 : Thm env ((.bvar 3 ≤ₒ .bvar 5) :: Δ) (add (.bvar 4) (.bvar 5) ≤ₒ add (.bvar 5) (.bvar 6)) := by
          orw_ [add_comm (a := .bvar 5) (b := .bvar 6)]; exact h1
        exact le_trans (by otype) (by otype) (by otype) hkjm1 h2
      orw_ [liftT_bvar_ge (h := hji),
        liftT_bvar_ge (h := hkle),
        liftT_bvar_ge (h := hji)]
      have heq : Thm env ((.bvar 3 ≤ₒ .bvar 5) :: Δ)
          (add (lit 1) (add (.bvar 5) (.bvar 6)) =ₒ add (S (.bvar 5)) (.bvar 6)) := by
        orw_ [add_one_eq_succ, succ_add]
      orw_ [heq]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_sort, liftT_sort,
      liftT_sort]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_const, liftT_const,
      liftT_const]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c hjk; ointro_c hkjm
    olift_c ih1
    olift_c ih2
    olift_c hjk; have hjk' := hjk
    have hkjm' := hkjm
    have h1 := by
      have s1 := allAt ih1 (.bvar 4) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 3) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 2) (by otype); onorm_c at s3
      exact (s3.mp hjk').mp hkjm'
    have h2 := by
      have s1 := allAt ih2 (.bvar 4) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 3) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 2) (by otype); onorm_c at s3
      exact (s3.mp hjk').mp hkjm'
    orw_ [liftT_app,
      liftT_app,
      liftT_app, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c hjk; ointro_c hkjm
    olift_c ih1
    olift_c ih2
    olift_c hjk; have hjk' := hjk
    have hkjm' := hkjm
    have h1 := by
      have s1 := allAt ih1 (.bvar 4) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 3) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 2) (by otype); onorm_c at s3
      exact (s3.mp hjk').mp hkjm'
    have h2 := by
      have s1 := allAt ih2 (.bvar 4) (by otype); onorm_c at s1
      have s2 := allAt s1 (S (.bvar 3)) (by otype); onorm_c at s2
      have s3 := allAt s2 (S (.bvar 2)) (by otype); onorm_c at s3
      have hS1 := succ_le_succ (by otype) (by otype) hjk'
      have hS2 := succ_le_add_succ (by otype) (by otype) (by otype) hkjm'
      exact (s3.mp hS1).mp hS2
    orw_ [liftT_lam,
      liftT_lam,
      liftT_lam, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c hjk; ointro_c hkjm
    olift_c ih1
    olift_c ih2
    olift_c hjk; have hjk' := hjk
    have hkjm' := hkjm
    have h1 := by
      have s1 := allAt ih1 (.bvar 4) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 3) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 2) (by otype); onorm_c at s3
      exact (s3.mp hjk').mp hkjm'
    have h2 := by
      have s1 := allAt ih2 (.bvar 4) (by otype); onorm_c at s1
      have s2 := allAt s1 (S (.bvar 3)) (by otype); onorm_c at s2
      have s3 := allAt s2 (S (.bvar 2)) (by otype); onorm_c at s3
      have hS1 := succ_le_succ (by otype) (by otype) hjk'
      have hS2 := succ_le_add_succ (by otype) (by otype) (by otype) hkjm'
      exact (s3.mp hS1).mp hS2
    orw_ [liftT_forallE,
      liftT_forallE,
      liftT_forallE, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hjk; ointro_c hkjm
    olift_c ih
    olift_c hjk; have hjk' := hjk
    have hkjm' := hkjm
    have h1 := by
      have s1 := allAt ih (.bvar 4) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 3) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 2) (by otype); onorm_c at s3
      exact (s3.mp hjk').mp hkjm'
    orw_ [liftT_proj,
      liftT_proj,
      liftT_proj, h1]

theorem liftT_liftT_absorb {m e j k : VExpr}
    (hm : Tm env Γ m) (he : Tm env Γ e) (hj : Tm env Γ j) (hk : Tm env Γ k)
    (h1 : Thm env Γ (j ≤ₒ k)) (h2 : Thm env Γ (k ≤ₒ add j m)) :
    Thm env Γ (liftT (lit 1) (liftT m e j) k =ₒ liftT (S m) e j) := by
  have h := (liftT_liftT_absorb_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h he; onorm_c at s1
  have s2 := Thm.allE s1 hm; onorm_c at s2
  have s3 := Thm.allE s2 hj; onorm_c at s3
  have s4 := Thm.allE s3 hk; onorm_c at s4
  exact (s4.mp h1).mp h2

/-- `add j m ≤ₒ k → liftT (lit 1) (liftT m e j) k =ₒ liftT m (liftT (lit 1) e (sub k m)) j`. -/
theorem liftT_liftT_above_c :
    Thm env [] (∀ₒ e, ∀ₒ m, ∀ₒ j, ∀ₒ k, add j m ≤ₒ k →ₒ
      liftT (lit 1) (liftT m e j) k =ₒ liftT m (liftT (lit 1) e (sub k m)) j) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ m, ∀ₒ j, ∀ₒ k, add j m ≤ₒ k →ₒ liftT (lit 1) (liftT m (.bvar 3) j) k =ₒ liftT m (liftT (lit 1) (.bvar 3) (sub k m)) j)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hjm
    let Δ := [(add (.bvar 1) (.bvar 2) ≤ₒ .bvar 0), nat, nat, nat, nat]
    have hi : Tm env Δ (.bvar 4) := by otype
    have hm : Tm env Δ (.bvar 3) := by otype
    have hj : Tm env Δ (.bvar 2) := by otype
    have hk : Tm env Δ (.bvar 1) := by otype
    have hjm' : Thm env Δ (add (.bvar 2) (.bvar 3) ≤ₒ .bvar 1) := hjm
    have hmk : Thm env Δ (.bvar 3 ≤ₒ .bvar 1) :=
      le_trans hm (by otype) hk (le_add_left hm hj) hjm'
    have hjk : Thm env Δ (.bvar 2 ≤ₒ sub (.bvar 1) (.bvar 3)) := by
      have := (le_sub_iff_add_le (by otype) hm hk hmk)
      -- `j ≤ k - m` from `j + m ≤ k`
      refine le_of_add_le_add_left hj (by otype) hm ?_
      orw_ [add_sub_of_le hm hk hmk, add_comm (a := .bvar 3) (b := .bvar 2)]
      exact hjm'
    refine Thm.disjE (by otype) (by otype) (by otype) (lt_or_ge hi hj) ?_ ?_
    · onorm_c
      have hij : Thm env ((.bvar 4 <ₒ .bvar 2) :: Δ) (.bvar 5 <ₒ .bvar 3) := by
        have h := Thm.hyp (env := env) (Γ := (.bvar 4 <ₒ .bvar 2) :: Δ) .zero; onorm_c at h; exact h
      have hjk1 := hjk.weak (A := .bvar 4 <ₒ .bvar 2); onorm_c at hjk1
      have hjm1 := hjm'.weak (A := .bvar 4 <ₒ .bvar 2); onorm_c at hjm1
      have hisub : Thm env ((.bvar 4 <ₒ .bvar 2) :: Δ) (.bvar 5 <ₒ sub (.bvar 2) (.bvar 4)) :=
        lt_of_lt_of_le (by otype) (by otype) (by otype) hij hjk1
      have hik : Thm env ((.bvar 4 <ₒ .bvar 2) :: Δ) (.bvar 5 <ₒ .bvar 2) :=
        lt_of_lt_of_le (by otype) (by otype) (by otype) hij
          (le_trans (by otype) (by otype) (by otype) (le_add_right (by otype) (by otype)) hjm1)
      orw_ [liftT_bvar_lt (h := hij),
        liftT_bvar_lt (h := hik),
        liftT_bvar_lt (h := hisub),
        liftT_bvar_lt (h := hij)]
    · onorm_c
      let Δ1 := (.bvar 2 ≤ₒ .bvar 4) :: Δ
      have hji : Thm env Δ1 (.bvar 3 ≤ₒ .bvar 5) := by
        have h := Thm.hyp (env := env) (Γ := Δ1) .zero; onorm_c at h; exact h
      have hmk1 : Thm env Δ1 (.bvar 4 ≤ₒ .bvar 2) := by
        have h := hmk.weak (A := .bvar 2 ≤ₒ .bvar 4); onorm_c at h; exact h
      refine Thm.disjE (by otype) (by otype) (by otype)
        (lt_or_ge (Γ := Δ1) (by otype : Tm env Δ1 (.bvar 5)) (by otype : Tm env Δ1 (sub (.bvar 2) (.bvar 4)))) ?_ ?_
      · onorm_c
        let Δ2 := (.bvar 5 <ₒ sub (.bvar 2) (.bvar 4)) :: Δ1
        have hisub : Thm env Δ2 (.bvar 6 <ₒ sub (.bvar 3) (.bvar 5)) := by
          have h := Thm.hyp (env := env) (Γ := Δ2) .zero; onorm_c at h; exact h
        have hji2 : Thm env Δ2 (.bvar 4 ≤ₒ .bvar 6) := by
          have h := hji.weak (A := .bvar 5 <ₒ sub (.bvar 2) (.bvar 4)); onorm_c at h; exact h
        have hmk2 : Thm env Δ2 (.bvar 5 ≤ₒ .bvar 3) := by
          have h := hmk1.weak (A := .bvar 5 <ₒ sub (.bvar 2) (.bvar 4)); onorm_c at h; exact h
        have hmik : Thm env Δ2 (add (.bvar 5) (.bvar 6) <ₒ .bvar 3) :=
          (lt_sub_iff_add_lt (by otype) (by otype) (by otype) hmk2).1 hisub
        orw_ [liftT_bvar_ge (h := hji2),
          liftT_bvar_lt (h := hmik),
          liftT_bvar_lt (h := hisub),
          liftT_bvar_ge (h := hji2)]
      · onorm_c
        let Δ2 := (sub (.bvar 2) (.bvar 4) ≤ₒ .bvar 5) :: Δ1
        have hsubi : Thm env Δ2 (sub (.bvar 3) (.bvar 5) ≤ₒ .bvar 6) := by
          have h := Thm.hyp (env := env) (Γ := Δ2) .zero; onorm_c at h; exact h
        have hji2 : Thm env Δ2 (.bvar 4 ≤ₒ .bvar 6) := by
          have h := hji.weak (A := sub (.bvar 2) (.bvar 4) ≤ₒ .bvar 5); onorm_c at h; exact h
        have hmk2 : Thm env Δ2 (.bvar 5 ≤ₒ .bvar 3) := by
          have h := hmk1.weak (A := sub (.bvar 2) (.bvar 4) ≤ₒ .bvar 5); onorm_c at h; exact h
        have hkmi : Thm env Δ2 (.bvar 3 ≤ₒ add (.bvar 5) (.bvar 6)) :=
          (le_sub_iff_add_le (by otype) (by otype) (by otype) hmk2).1 hsubi
        have hj1i : Thm env Δ2 (.bvar 4 ≤ₒ add (lit 1) (.bvar 6)) :=
          le_trans (by otype) (by otype) (by otype) hji2 (le_add_left (by otype) (litTy 1))
        orw_ [liftT_bvar_ge (h := hji2),
          liftT_bvar_ge (h := hkmi),
          liftT_bvar_ge (h := hsubi),
          liftT_bvar_ge (h := hj1i)]
        have heq : Thm env Δ2 (add (lit 1) (add (.bvar 5) (.bvar 6)) =ₒ add (.bvar 5) (add (lit 1) (.bvar 6))) := by
          orw_ [← add_assoc, add_comm (a := lit 1) (b := .bvar 5), add_assoc]
        orw_ [heq]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_sort, liftT_sort, liftT_sort, liftT_sort]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_const, liftT_const, liftT_const, liftT_const]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c hjm
    olift_c ih1
    olift_c ih2
    have hjm' := hjm
    have h1 := by
      have s1 := allAt ih1 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hjm'
    have h2 := by
      have s1 := allAt ih2 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hjm'
    orw_ [liftT_app,
      liftT_app,
      liftT_app,
      liftT_app, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c hjm
    olift_c ih1
    olift_c ih2
    have hjm' := hjm
    have hmk :=
      le_trans (by otype) (by otype) (by otype) (le_add_left (by otype) (by otype)) hjm'
    have hsubS := sub_succ_of_le (by otype) (by otype) hmk
    have h1 := by
      have s1 := allAt ih1 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hjm'
    have h2 := by
      have s1 := allAt ih2 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (S (.bvar 2)) (by otype); onorm_c at s2
      have s3 := allAt s2 (S (.bvar 1)) (by otype); onorm_c at s3
      have hSjm := add_succ_le_succ (by otype) (by otype) (by otype) hjm'
      have r := s3.mp hSjm
      orw_ [hsubS] at r; exact r
    orw_ [liftT_lam,
      liftT_lam,
      liftT_lam,
      liftT_lam, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c hjm
    olift_c ih1
    olift_c ih2
    have hjm' := hjm
    have hmk :=
      le_trans (by otype) (by otype) (by otype) (le_add_left (by otype) (by otype)) hjm'
    have hsubS := sub_succ_of_le (by otype) (by otype) hmk
    have h1 := by
      have s1 := allAt ih1 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hjm'
    have h2 := by
      have s1 := allAt ih2 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (S (.bvar 2)) (by otype); onorm_c at s2
      have s3 := allAt s2 (S (.bvar 1)) (by otype); onorm_c at s3
      have hSjm := add_succ_le_succ (by otype) (by otype) (by otype) hjm'
      have r := s3.mp hSjm
      orw_ [hsubS] at r; exact r
    orw_ [liftT_forallE,
      liftT_forallE,
      liftT_forallE,
      liftT_forallE, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hjm
    olift_c ih
    have hjm' := hjm
    have h1 := by
      have s1 := allAt ih (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hjm'
    orw_ [liftT_proj,
      liftT_proj,
      liftT_proj,
      liftT_proj, h1]

theorem liftT_liftT_above {m e j k : VExpr}
    (hm : Tm env Γ m) (he : Tm env Γ e) (hj : Tm env Γ j) (hk : Tm env Γ k)
    (h : Thm env Γ (add j m ≤ₒ k)) :
    Thm env Γ (liftT (lit 1) (liftT m e j) k =ₒ liftT m (liftT (lit 1) e (sub k m)) j) := by
  have h0 := (liftT_liftT_above_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h0 he; onorm_c at s1
  have s2 := Thm.allE s1 hm; onorm_c at s2
  have s3 := Thm.allE s2 hj; onorm_c at s3
  have s4 := Thm.allE s3 hk; onorm_c at s4
  exact s4.mp h

/-! ### `liftT` / `instT` commutations -/

/-- `j ≤ₒ k → liftT (lit 1) (instT e a j) k =ₒ instT (liftT (lit 1) e (S k)) (liftT (lit 1) a (sub k j)) j`. -/
theorem liftT_instT_c :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ j, ∀ₒ k, j ≤ₒ k →ₒ
      liftT (lit 1) (instT e a j) k =ₒ instT (liftT (lit 1) e (S k)) (liftT (lit 1) a (sub k j)) j) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ a, ∀ₒ j, ∀ₒ k, j ≤ₒ k →ₒ
      liftT (lit 1) (instT (.bvar 3) a j) k =ₒ instT (liftT (lit 1) (.bvar 3) (S k)) (liftT (lit 1) a (sub k j)) j)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hjk
    let Δ := [(.bvar 1 ≤ₒ .bvar 0), nat, nat, nat, nat]
    have hi : Tm env Δ (.bvar 4) := by otype
    have ha : Tm env Δ (.bvar 3) := by otype
    have hj : Tm env Δ (.bvar 2) := by otype
    have hk : Tm env Δ (.bvar 1) := by otype
    have hjk' : Thm env Δ (.bvar 2 ≤ₒ .bvar 1) := hjk
    refine Thm.disjE (by otype) (by otype) (by otype) (trichotomy hi hj) ?_ ?_
    · onorm_c
      let Δ1 := (.bvar 4 <ₒ .bvar 2) :: Δ
      have hij : Thm env Δ1 (.bvar 5 <ₒ .bvar 3) := by
        have h := Thm.hyp (env := env) (Γ := Δ1) .zero; onorm_c at h; exact h
      have hjk1 := hjk'.weak (A := .bvar 4 <ₒ .bvar 2); onorm_c at hjk1
      have hik : Thm env Δ1 (.bvar 5 <ₒ .bvar 2) := lt_of_lt_of_le (by otype) (by otype) (by otype) hij hjk1
      have hiSk : Thm env Δ1 (.bvar 5 <ₒ S (.bvar 2)) := lt_trans (by otype) (by otype) (by otype) hik (lt_succ (by otype))
      orw_ [instT_bvar_lt (h := hij),
        liftT_bvar_lt (h := hik),
        liftT_bvar_lt (h := hiSk),
        instT_bvar_lt (h := hij)]
    · onorm_c
      let Δ1 := (.bvar 4 =ₒ .bvar 2 ∨ₒ .bvar 2 <ₒ .bvar 4) :: Δ
      have hjk1 := hjk'.weak (A := .bvar 4 =ₒ .bvar 2 ∨ₒ .bvar 2 <ₒ .bvar 4); onorm_c at hjk1
      have hdisj : Thm env Δ1 (.bvar 5 =ₒ .bvar 3 ∨ₒ .bvar 3 <ₒ .bvar 5) := by
        have h := Thm.hyp (env := env) (Γ := Δ1) .zero; onorm_c at h; exact h
      refine Thm.disjE (by otype) (by otype) (by otype) hdisj ?_ ?_
      · onorm_c
        let Δ2 := (.bvar 5 =ₒ .bvar 3) :: Δ1
        have heq : Thm env Δ2 (.bvar 6 =ₒ .bvar 4) := by
          have h := Thm.hyp (env := env) (Γ := Δ2) .zero; onorm_c at h; exact h
        have hjk2 := hjk1.weak (A := .bvar 5 =ₒ .bvar 3); onorm_c at hjk2
        have hjSk : Thm env Δ2 (.bvar 4 <ₒ S (.bvar 3)) := lt_succ_of_le (by otype) (by otype) hjk2
        have h0j : Thm env Δ2 (add zero (.bvar 4) ≤ₒ .bvar 3) := by
          orw_ [zero_add]; exact hjk2
        orw_ [heq, instT_bvar_eq,
          liftT_bvar_lt (h := hjSk),
          instT_bvar_eq,
          liftT_liftT_above (h := h0j)]
      · onorm_c
        let Δ2 := (.bvar 3 <ₒ .bvar 5) :: Δ1
        have hji : Thm env Δ2 (.bvar 4 <ₒ .bvar 6) := by
          have h := Thm.hyp (env := env) (Γ := Δ2) .zero; onorm_c at h; exact h
        have hjk2 := hjk1.weak (A := .bvar 3 <ₒ .bvar 5); onorm_c at hjk2
        refine Thm.disjE (by otype) (by otype) (by otype)
          (lt_or_ge (Γ := Δ2) (by otype : Tm env Δ2 (.bvar 6)) (by otype : Tm env Δ2 (S (.bvar 3)))) ?_ ?_
        · onorm_c
          let Δ3 := (.bvar 6 <ₒ S (.bvar 3)) :: Δ2
          have hiSk : Thm env Δ3 (.bvar 7 <ₒ S (.bvar 4)) := by
            have h := Thm.hyp (env := env) (Γ := Δ3) .zero; onorm_c at h; exact h
          have hji3 := hji.weak (A := .bvar 6 <ₒ S (.bvar 3)); onorm_c at hji3
          have hpos : Thm env Δ3 (zero <ₒ .bvar 7) :=
            lt_of_le_of_lt Obj.zeroTy (by otype) (by otype) (zero_le (by otype)) hji3
          have hsubk : Thm env Δ3 (sub (.bvar 7) (lit 1) <ₒ .bvar 4) := by
            have h1 : Thm env Δ3 (S (sub (.bvar 7) (lit 1)) <ₒ S (.bvar 4)) := by
              orw_ [succ_sub_one_of_pos (h := hpos)]; exact hiSk
            exact le_of_succ_le_succ (by otype) (by otype) h1
          orw_ [instT_bvar_gt (h := hji3),
            liftT_bvar_lt (h := hsubk),
            liftT_bvar_lt (h := hiSk),
            instT_bvar_gt (h := hji3)]
        · onorm_c
          let Δ3 := (S (.bvar 3) ≤ₒ .bvar 6) :: Δ2
          have hSki : Thm env Δ3 (S (.bvar 4) ≤ₒ .bvar 7) := by
            have h := Thm.hyp (env := env) (Γ := Δ3) .zero; onorm_c at h; exact h
          have hji3 := hji.weak (A := S (.bvar 3) ≤ₒ .bvar 6); onorm_c at hji3
          have hpos : Thm env Δ3 (zero <ₒ .bvar 7) :=
            lt_of_le_of_lt Obj.zeroTy (by otype) (by otype) (zero_le (by otype)) hji3
          have hksub : Thm env Δ3 (.bvar 4 ≤ₒ sub (.bvar 7) (lit 1)) := by
            refine le_of_succ_le_succ (by otype) (by otype) ?_
            orw_ [succ_sub_one_of_pos (h := hpos)]; exact hSki
          have hj1i : Thm env Δ3 (.bvar 5 <ₒ add (lit 1) (.bvar 7)) :=
            lt_of_lt_of_le (by otype) (by otype) (by otype) hji3 (le_add_left (by otype) (litTy 1))
          orw_ [instT_bvar_gt (h := hji3),
            liftT_bvar_ge (h := hksub),
            liftT_bvar_ge (h := hSki),
            instT_bvar_gt (h := hj1i),
            add_one_eq_succ, add_one_eq_succ,
            succ_sub_one_of_pos (h := hpos), sub_one_succ]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [instT_sort, liftT_sort,
      liftT_sort, instT_sort]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [instT_const, liftT_const,
      liftT_const, instT_const]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c hjk
    olift_c ih1
    olift_c ih2
    have hjk' := hjk
    have h1 := by
      have s1 := allAt ih1 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hjk'
    have h2 := by
      have s1 := allAt ih2 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hjk'
    orw_ [instT_app,
      liftT_app,
      liftT_app,
      instT_app, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c hjk
    olift_c ih1
    olift_c ih2
    have hjk' := hjk
    have h1 := by
      have s1 := allAt ih1 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hjk'
    have h2 := by
      have s1 := allAt ih2 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (S (.bvar 2)) (by otype); onorm_c at s2
      have s3 := allAt s2 (S (.bvar 1)) (by otype); onorm_c at s3
      have r := s3.mp (succ_le_succ (by otype) (by otype) hjk')
      orw_ [succ_sub_succ] at r; exact r
    orw_ [instT_lam,
      liftT_lam,
      liftT_lam,
      instT_lam, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c hjk
    olift_c ih1
    olift_c ih2
    have hjk' := hjk
    have h1 := by
      have s1 := allAt ih1 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hjk'
    have h2 := by
      have s1 := allAt ih2 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (S (.bvar 2)) (by otype); onorm_c at s2
      have s3 := allAt s2 (S (.bvar 1)) (by otype); onorm_c at s3
      have r := s3.mp (succ_le_succ (by otype) (by otype) hjk')
      orw_ [succ_sub_succ] at r; exact r
    orw_ [instT_forallE,
      liftT_forallE,
      liftT_forallE,
      instT_forallE, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hjk
    olift_c ih
    have hjk' := hjk
    have h1 := by
      have s1 := allAt ih (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hjk'
    orw_ [instT_proj,
      liftT_proj,
      liftT_proj,
      instT_proj, h1]

theorem liftT_instT {e a j k : VExpr}
    (he : Tm env Γ e) (ha : Tm env Γ a) (hj : Tm env Γ j) (hk : Tm env Γ k)
    (hjk : Thm env Γ (j ≤ₒ k)) :
    Thm env Γ (liftT (lit 1) (instT e a j) k =ₒ
      instT (liftT (lit 1) e (S k)) (liftT (lit 1) a (sub k j)) j) := by
  have h := (liftT_instT_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h he; onorm_c at s1
  have s2 := Thm.allE s1 ha; onorm_c at s2
  have s3 := Thm.allE s2 hj; onorm_c at s3
  have s4 := Thm.allE s3 hk; onorm_c at s4
  exact s4.mp hjk

/-- `instT (liftT (lit 1) e k) a k =ₒ e`. -/
theorem instT_liftT_self_c :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ k, instT (liftT (lit 1) e k) a k =ₒ e) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ a, ∀ₒ k, instT (liftT (lit 1) (.bvar 2) k) a k =ₒ .bvar 2)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c
    let Δ := [nat, nat, nat]
    refine Thm.disjE (by otype) (by otype) (by otype)
      (lt_or_ge (Γ := Δ) (by otype : Tm env Δ (.bvar 2)) (by otype : Tm env Δ (.bvar 0))) ?_ ?_
    · onorm_c
      have hik : Thm env ((.bvar 2 <ₒ .bvar 0) :: Δ) (.bvar 3 <ₒ .bvar 1) := by
        have h := Thm.hyp (env := env) (Γ := (.bvar 2 <ₒ .bvar 0) :: Δ) .zero; onorm_c at h; exact h
      orw_ [liftT_bvar_lt (h := hik),
        instT_bvar_lt (h := hik)]
    · onorm_c
      have hki : Thm env ((.bvar 0 ≤ₒ .bvar 2) :: Δ) (.bvar 1 ≤ₒ .bvar 3) := by
        have h := Thm.hyp (env := env) (Γ := (.bvar 0 ≤ₒ .bvar 2) :: Δ) .zero; onorm_c at h; exact h
      have hk1i : Thm env ((.bvar 0 ≤ₒ .bvar 2) :: Δ) (.bvar 1 <ₒ add (lit 1) (.bvar 3)) := by
        orw_ [add_one_eq_succ]; exact lt_succ_of_le (by otype) (by otype) hki
      orw_ [liftT_bvar_ge (h := hki),
        instT_bvar_gt (h := hk1i),
        add_one_eq_succ, sub_one_succ]
  · onorm_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_sort, instT_sort]
  · onorm_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_const, instT_const]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c
    olift_c ih1
    olift_c ih2
    let Δ := [nat, nat, (∀ₒ a, ∀ₒ k, instT (liftT (lit 1) (.bvar 3) k) a k =ₒ .bvar 3),
      (∀ₒ a, ∀ₒ k, instT (liftT (lit 1) (.bvar 3) k) a k =ₒ .bvar 3), nat, nat]
    have h1 : Thm env Δ (instT (liftT (lit 1) (.bvar 5) (.bvar 0)) (.bvar 1) (.bvar 0) =ₒ .bvar 5) := by
      have s1 := Thm.allE ih1 (by otype : Tm env Δ (.bvar 1)); onorm_c at s1
      have s2 := Thm.allE s1 (by otype : Tm env Δ (.bvar 0)); onorm_c at s2; exact s2
    have h2 : Thm env Δ (instT (liftT (lit 1) (.bvar 4) (.bvar 0)) (.bvar 1) (.bvar 0) =ₒ .bvar 4) := by
      have s1 := Thm.allE ih2 (by otype : Tm env Δ (.bvar 1)); onorm_c at s1
      have s2 := Thm.allE s1 (by otype : Tm env Δ (.bvar 0)); onorm_c at s2; exact s2
    orw_ [liftT_app,
      instT_app, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c
    olift_c ih1
    olift_c ih2
    have h1 := by
      have s1 := allAt ih1 (.bvar 1) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 0) (by otype); onorm_c at s2; exact s2
    have h2 := by
      have s1 := allAt ih2 (.bvar 1) (by otype); onorm_c at s1
      have s2 := allAt s1 (S (.bvar 0)) (by otype); onorm_c at s2; exact s2
    orw_ [liftT_lam,
      instT_lam, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c
    olift_c ih1
    olift_c ih2
    have h1 := by
      have s1 := allAt ih1 (.bvar 1) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 0) (by otype); onorm_c at s2; exact s2
    have h2 := by
      have s1 := allAt ih2 (.bvar 1) (by otype); onorm_c at s1
      have s2 := allAt s1 (S (.bvar 0)) (by otype); onorm_c at s2; exact s2
    orw_ [liftT_forallE,
      instT_forallE, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih; ointro_c; ointro_c
    olift_c ih
    have h1 := by
      have s1 := allAt ih (.bvar 1) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 0) (by otype); onorm_c at s2; exact s2
    orw_ [liftT_proj,
      instT_proj, h1]

theorem instT_liftT_self {e a k : VExpr}
    (he : Tm env Γ e) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (liftT (lit 1) e k) a k =ₒ e) := by
  have h := (instT_liftT_self_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h he; onorm_c at s1
  have s2 := Thm.allE s1 ha; onorm_c at s2
  have s3 := Thm.allE s2 hk; onorm_c at s3
  exact s3

/-- `j ≤ₒ k → instT (liftT (lit 1) e j) a (S k) =ₒ liftT (lit 1) (instT e a k) j`. -/
theorem instT_liftT_lo_c :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ j, ∀ₒ k, j ≤ₒ k →ₒ
      instT (liftT (lit 1) e j) a (S k) =ₒ liftT (lit 1) (instT e a k) j) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ a, ∀ₒ j, ∀ₒ k, j ≤ₒ k →ₒ
      instT (liftT (lit 1) (.bvar 3) j) a (S k) =ₒ liftT (lit 1) (instT (.bvar 3) a k) j)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hjk
    let Δ := [(.bvar 1 ≤ₒ .bvar 0), nat, nat, nat, nat]
    have hi : Tm env Δ (.bvar 4) := by otype
    have ha : Tm env Δ (.bvar 3) := by otype
    have hj : Tm env Δ (.bvar 2) := by otype
    have hk : Tm env Δ (.bvar 1) := by otype
    have hjk' : Thm env Δ (.bvar 2 ≤ₒ .bvar 1) := hjk
    refine Thm.disjE (by otype) (by otype) (by otype) (lt_or_ge hi hj) ?_ ?_
    · onorm_c
      let Δ1 := (.bvar 4 <ₒ .bvar 2) :: Δ
      have hij : Thm env Δ1 (.bvar 5 <ₒ .bvar 3) := by
        have h := Thm.hyp (env := env) (Γ := Δ1) .zero; onorm_c at h; exact h
      have hjk1 := hjk'.weak (A := .bvar 4 <ₒ .bvar 2); onorm_c at hjk1
      have hik : Thm env Δ1 (.bvar 5 <ₒ .bvar 2) := lt_of_lt_of_le (by otype) (by otype) (by otype) hij hjk1
      have hiSk : Thm env Δ1 (.bvar 5 <ₒ S (.bvar 2)) := lt_trans (by otype) (by otype) (by otype) hik (lt_succ (by otype))
      orw_ [liftT_bvar_lt (h := hij),
        instT_bvar_lt (h := hiSk),
        instT_bvar_lt (h := hik),
        liftT_bvar_lt (h := hij)]
    · onorm_c
      let Δ1 := (.bvar 2 ≤ₒ .bvar 4) :: Δ
      have hji : Thm env Δ1 (.bvar 3 ≤ₒ .bvar 5) := by
        have h := Thm.hyp (env := env) (Γ := Δ1) .zero; onorm_c at h; exact h
      have hjk1 := hjk'.weak (A := .bvar 2 ≤ₒ .bvar 4); onorm_c at hjk1
      refine Thm.disjE (by otype) (by otype) (by otype)
        (trichotomy (Γ := Δ1) (by otype : Tm env Δ1 (.bvar 5)) (by otype : Tm env Δ1 (.bvar 2))) ?_ ?_
      · onorm_c
        let Δ2 := (.bvar 5 <ₒ .bvar 2) :: Δ1
        have hik : Thm env Δ2 (.bvar 6 <ₒ .bvar 3) := by
          have h := Thm.hyp (env := env) (Γ := Δ2) .zero; onorm_c at h; exact h
        have hji2 := hji.weak (A := .bvar 5 <ₒ .bvar 2); onorm_c at hji2
        have h1ik : Thm env Δ2 (add (lit 1) (.bvar 6) <ₒ S (.bvar 3)) := by
          orw_ [add_one_eq_succ]; exact succ_le_succ (by otype) (by otype) hik
        orw_ [liftT_bvar_ge (h := hji2),
          instT_bvar_lt (h := h1ik),
          instT_bvar_lt (h := hik),
          liftT_bvar_ge (h := hji2)]
      · onorm_c
        let Δ2 := (.bvar 5 =ₒ .bvar 2 ∨ₒ .bvar 2 <ₒ .bvar 5) :: Δ1
        have hji2 := hji.weak (A := .bvar 5 =ₒ .bvar 2 ∨ₒ .bvar 2 <ₒ .bvar 5); onorm_c at hji2
        have hjk2 := hjk1.weak (A := .bvar 5 =ₒ .bvar 2 ∨ₒ .bvar 2 <ₒ .bvar 5); onorm_c at hjk2
        have hdisj : Thm env Δ2 (.bvar 6 =ₒ .bvar 3 ∨ₒ .bvar 3 <ₒ .bvar 6) := by
          have h := Thm.hyp (env := env) (Γ := Δ2) .zero; onorm_c at h; exact h
        refine Thm.disjE (by otype) (by otype) (by otype) hdisj ?_ ?_
        · onorm_c
          let Δ3 := (.bvar 6 =ₒ .bvar 3) :: Δ2
          have heq : Thm env Δ3 (.bvar 7 =ₒ .bvar 4) := by
            have h := Thm.hyp (env := env) (Γ := Δ3) .zero; onorm_c at h; exact h
          have hjk3 := hjk2.weak (A := .bvar 6 =ₒ .bvar 3); onorm_c at hjk3
          have h0k : Thm env Δ3 (.bvar 5 ≤ₒ add zero (.bvar 4)) := by
            orw_ [zero_add]; exact hjk3
          orw_ [heq, liftT_bvar_ge (h := hjk3),
            add_one_eq_succ,
            instT_bvar_eq,
            instT_bvar_eq,
            liftT_liftT_absorb (h1 := zero_le (by otype)) (h2 := h0k)]
        · onorm_c
          let Δ3 := (.bvar 3 <ₒ .bvar 6) :: Δ2
          have hki : Thm env Δ3 (.bvar 4 <ₒ .bvar 7) := by
            have h := Thm.hyp (env := env) (Γ := Δ3) .zero; onorm_c at h; exact h
          have hji3 := hji2.weak (A := .bvar 3 <ₒ .bvar 6); onorm_c at hji3
          have hjk3 := hjk2.weak (A := .bvar 3 <ₒ .bvar 6); onorm_c at hjk3
          have hpos : Thm env Δ3 (zero <ₒ .bvar 7) :=
            lt_of_le_of_lt Obj.zeroTy (by otype) (by otype) (zero_le (by otype)) hki
          have hSk1i : Thm env Δ3 (S (.bvar 4) <ₒ add (lit 1) (.bvar 7)) := by
            orw_ [add_one_eq_succ]; exact succ_le_succ (by otype) (by otype) hki
          have hjsub : Thm env Δ3 (.bvar 5 ≤ₒ sub (.bvar 7) (lit 1)) := by
            refine le_trans (by otype) (by otype) (by otype) hjk3 ?_
            refine le_of_succ_le_succ (by otype) (by otype) ?_
            orw_ [succ_sub_one_of_pos (h := hpos)]; exact hki
          orw_ [liftT_bvar_ge (h := hji3),
            instT_bvar_gt (h := hSk1i),
            instT_bvar_gt (h := hki),
            liftT_bvar_ge (h := hjsub),
            add_one_eq_succ, add_one_eq_succ,
            sub_one_succ, succ_sub_one_of_pos (h := hpos)]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_sort, instT_sort,
      instT_sort, liftT_sort]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_const, instT_const,
      instT_const, liftT_const]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c hjk
    olift_c ih1
    olift_c ih2
    have hjk' := hjk
    have h1 := by
      have s1 := allAt ih1 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hjk'
    have h2 := by
      have s1 := allAt ih2 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hjk'
    orw_ [liftT_app,
      instT_app,
      instT_app,
      liftT_app, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c hjk
    olift_c ih1
    olift_c ih2
    have hjk' := hjk
    have h1 := by
      have s1 := allAt ih1 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hjk'
    have h2 := by
      have s1 := allAt ih2 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (S (.bvar 2)) (by otype); onorm_c at s2
      have s3 := allAt s2 (S (.bvar 1)) (by otype); onorm_c at s3
      exact s3.mp (succ_le_succ (by otype) (by otype) hjk')
    orw_ [liftT_lam,
      instT_lam,
      instT_lam,
      liftT_lam, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c hjk
    olift_c ih1
    olift_c ih2
    have hjk' := hjk
    have h1 := by
      have s1 := allAt ih1 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hjk'
    have h2 := by
      have s1 := allAt ih2 (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (S (.bvar 2)) (by otype); onorm_c at s2
      have s3 := allAt s2 (S (.bvar 1)) (by otype); onorm_c at s3
      exact s3.mp (succ_le_succ (by otype) (by otype) hjk')
    orw_ [liftT_forallE,
      instT_forallE,
      instT_forallE,
      liftT_forallE, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hjk
    olift_c ih
    have hjk' := hjk
    have h1 := by
      have s1 := allAt ih (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 1) (by otype); onorm_c at s3
      exact s3.mp hjk'
    orw_ [liftT_proj,
      instT_proj,
      instT_proj,
      liftT_proj, h1]

theorem instT_liftT_lo {e a j k : VExpr}
    (he : Tm env Γ e) (ha : Tm env Γ a) (hj : Tm env Γ j) (hk : Tm env Γ k)
    (hjk : Thm env Γ (j ≤ₒ k)) :
    Thm env Γ (instT (liftT (lit 1) e j) a (S k) =ₒ liftT (lit 1) (instT e a k) j) := by
  have h := (instT_liftT_lo_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h he; onorm_c at s1
  have s2 := Thm.allE s1 ha; onorm_c at s2
  have s3 := Thm.allE s2 hj; onorm_c at s3
  have s4 := Thm.allE s3 hk; onorm_c at s4
  exact s4.mp hjk

/-- `m ≤ₒ k → instT (liftT m e zero) a k =ₒ liftT m (instT e a (sub k m)) zero`. -/
theorem instT_liftT_zero_c :
    Thm env [] (∀ₒ m, ∀ₒ e, ∀ₒ a, ∀ₒ k, m ≤ₒ k →ₒ
      instT (liftT m e zero) a k =ₒ liftT m (instT e a (sub k m)) zero) := by
  refine Thm.ind (Γ := [])
    (P := ∀ₒ e, ∀ₒ a, ∀ₒ k, .bvar 3 ≤ₒ k →ₒ
      instT (liftT (.bvar 3) e zero) a k =ₒ liftT (.bvar 3) (instT e a (sub k (.bvar 3))) zero)
    (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_zero_n, liftT_zero_n, sub_zero]
  · ointro_c ih
    ointro_c; ointro_c; ointro_c; ointro_c hSmk
    olift_c ih
    have hSmk' := hSmk
    have hpos :=
      lt_of_le_of_lt Obj.zeroTy (by otype) (by otype) (zero_le (by otype)) hSmk'
    have hmk1 := le_sub_one_of_succ_le (by otype) (by otype) hSmk'
    have hsub := sub_sub_one_eq_sub_succ (by otype) (by otype) hSmk'
    have hih := by
      have s1 := allAt ih (.bvar 3) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 2) (by otype); onorm_c at s2
      have s3 := allAt s2 (sub (.bvar 1) (lit 1)) (by otype); onorm_c at s3
      have r := s3.mp hmk1
      orw_ [hsub] at r; exact r
    let Δ := (.bvar 4 <ₒ .bvar 0) :: nat :: nat :: nat ::
      (∀ₒ e, ∀ₒ a, ∀ₒ k, .bvar 3 ≤ₒ k →ₒ
        instT (liftT (.bvar 3) e zero) a k =ₒ liftT (.bvar 3) (instT e a (sub k (.bvar 3))) zero) :: [nat]
    have hzero : Thm env Δ (zero ≤ₒ sub (.bvar 1) (lit 1)) := zero_le (by otype)
    have h0le0 : Thm env Δ (zero ≤ₒ zero) := le_refl Obj.zeroTy
    have h0le : Thm env Δ (zero ≤ₒ add zero (.bvar 5)) := zero_le (by otype)
    orw_ [← liftT_liftT_absorb (h1 := h0le0) (h2 := h0le),
      ← succ_sub_one_of_pos (h := hpos),
      instT_liftT_lo (hjk := hzero), hih,
      liftT_liftT_absorb (h1 := h0le0) (h2 := h0le),
      succ_sub_one_of_pos (h := hpos)]

theorem instT_liftT_zero {m e a k : VExpr}
    (hm : Tm env Γ m) (he : Tm env Γ e) (ha : Tm env Γ a) (hk : Tm env Γ k)
    (hmk : Thm env Γ (m ≤ₒ k)) :
    Thm env Γ (instT (liftT m e zero) a k =ₒ liftT m (instT e a (sub k m)) zero) := by
  have h := (instT_liftT_zero_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h hm; onorm_c at s1
  have s2 := Thm.allE s1 he; onorm_c at s2
  have s3 := Thm.allE s2 ha; onorm_c at s3
  have s4 := Thm.allE s3 hk; onorm_c at s4
  exact s4.mp hmk

/-- `j ≤ₒ k → instT (instT e b j) a k =ₒ instT (instT e a (S k)) (instT b a (sub k j)) j`. -/
theorem instT_instT_c :
    Thm env [] (∀ₒ e, ∀ₒ b, ∀ₒ a, ∀ₒ j, ∀ₒ k, j ≤ₒ k →ₒ
      instT (instT e b j) a k =ₒ instT (instT e a (S k)) (instT b a (sub k j)) j) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ b, ∀ₒ a, ∀ₒ j, ∀ₒ k, j ≤ₒ k →ₒ
      instT (instT (.bvar 4) b j) a k =ₒ instT (instT (.bvar 4) a (S k)) (instT b a (sub k j)) j)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hjk
    let Δ := [(.bvar 1 ≤ₒ .bvar 0), nat, nat, nat, nat, nat]
    have hi : Tm env Δ (.bvar 5) := by otype
    have hj : Tm env Δ (.bvar 2) := by otype
    have hjk' : Thm env Δ (.bvar 2 ≤ₒ .bvar 1) := hjk
    refine Thm.disjE (by otype) (by otype) (by otype) (trichotomy hi hj) ?_ ?_
    · onorm_c
      let Δ1 := (.bvar 5 <ₒ .bvar 2) :: Δ
      have hij : Thm env Δ1 (.bvar 6 <ₒ .bvar 3) := by
        have h := Thm.hyp (env := env) (Γ := Δ1) .zero; onorm_c at h; exact h
      have hjk1 := hjk'.weak (A := .bvar 5 <ₒ .bvar 2); onorm_c at hjk1
      have hik : Thm env Δ1 (.bvar 6 <ₒ .bvar 2) := lt_of_lt_of_le (by otype) (by otype) (by otype) hij hjk1
      have hiSk : Thm env Δ1 (.bvar 6 <ₒ S (.bvar 2)) := lt_trans (by otype) (by otype) (by otype) hik (lt_succ (by otype))
      orw_ [instT_bvar_lt (h := hij),
        instT_bvar_lt (h := hik),
        instT_bvar_lt (h := hiSk),
        instT_bvar_lt (h := hij)]
    · onorm_c
      let Δ1 := (.bvar 5 =ₒ .bvar 2 ∨ₒ .bvar 2 <ₒ .bvar 5) :: Δ
      have hjk1 := hjk'.weak (A := .bvar 5 =ₒ .bvar 2 ∨ₒ .bvar 2 <ₒ .bvar 5); onorm_c at hjk1
      have hdisj : Thm env Δ1 (.bvar 6 =ₒ .bvar 3 ∨ₒ .bvar 3 <ₒ .bvar 6) := by
        have h := Thm.hyp (env := env) (Γ := Δ1) .zero; onorm_c at h; exact h
      refine Thm.disjE (by otype) (by otype) (by otype) hdisj ?_ ?_
      · onorm_c
        let Δ2 := (.bvar 6 =ₒ .bvar 3) :: Δ1
        have heq : Thm env Δ2 (.bvar 7 =ₒ .bvar 4) := by
          have h := Thm.hyp (env := env) (Γ := Δ2) .zero; onorm_c at h; exact h
        have hjk2 := hjk1.weak (A := .bvar 6 =ₒ .bvar 3); onorm_c at hjk2
        have hjSk : Thm env Δ2 (.bvar 4 <ₒ S (.bvar 3)) := lt_succ_of_le (by otype) (by otype) hjk2
        orw_ [heq, instT_bvar_eq,
          instT_bvar_lt (h := hjSk),
          instT_bvar_eq,
          instT_liftT_zero (hmk := hjk2)]
      · onorm_c
        let Δ2 := (.bvar 3 <ₒ .bvar 6) :: Δ1
        have hji : Thm env Δ2 (.bvar 4 <ₒ .bvar 7) := by
          have h := Thm.hyp (env := env) (Γ := Δ2) .zero; onorm_c at h; exact h
        have hjk2 := hjk1.weak (A := .bvar 3 <ₒ .bvar 6); onorm_c at hjk2
        refine Thm.disjE (by otype) (by otype) (by otype)
          (trichotomy (Γ := Δ2) (by otype : Tm env Δ2 (.bvar 7)) (by otype : Tm env Δ2 (S (.bvar 3)))) ?_ ?_
        · onorm_c
          let Δ3 := (.bvar 7 <ₒ S (.bvar 3)) :: Δ2
          have hiSk : Thm env Δ3 (.bvar 8 <ₒ S (.bvar 4)) := by
            have h := Thm.hyp (env := env) (Γ := Δ3) .zero; onorm_c at h; exact h
          have hji3 := hji.weak (A := .bvar 7 <ₒ S (.bvar 3)); onorm_c at hji3
          have hpos : Thm env Δ3 (zero <ₒ .bvar 8) :=
            lt_of_le_of_lt Obj.zeroTy (by otype) (by otype) (zero_le (by otype)) hji3
          have hsubk : Thm env Δ3 (sub (.bvar 8) (lit 1) <ₒ .bvar 4) := by
            refine le_of_succ_le_succ (by otype) (by otype) ?_
            orw_ [succ_sub_one_of_pos (h := hpos)]; exact hiSk
          orw_ [instT_bvar_gt (h := hji3),
            instT_bvar_lt (h := hsubk),
            instT_bvar_lt (h := hiSk),
            instT_bvar_gt (h := hji3)]
        · onorm_c
          let Δ3 := (.bvar 7 =ₒ S (.bvar 3) ∨ₒ S (.bvar 3) <ₒ .bvar 7) :: Δ2
          have hji3 := hji.weak (A := .bvar 7 =ₒ S (.bvar 3) ∨ₒ S (.bvar 3) <ₒ .bvar 7); onorm_c at hji3
          have hjk3 := hjk2.weak (A := .bvar 7 =ₒ S (.bvar 3) ∨ₒ S (.bvar 3) <ₒ .bvar 7); onorm_c at hjk3
          have hdisj2 : Thm env Δ3 (.bvar 8 =ₒ S (.bvar 4) ∨ₒ S (.bvar 4) <ₒ .bvar 8) := by
            have h := Thm.hyp (env := env) (Γ := Δ3) .zero; onorm_c at h; exact h
          refine Thm.disjE (by otype) (by otype) (by otype) hdisj2 ?_ ?_
          · onorm_c
            let Δ4 := (.bvar 8 =ₒ S (.bvar 4)) :: Δ3
            have heq : Thm env Δ4 (.bvar 9 =ₒ S (.bvar 5)) := by
              have h := Thm.hyp (env := env) (Γ := Δ4) .zero; onorm_c at h; exact h
            have hjk4 := hjk3.weak (A := .bvar 8 =ₒ S (.bvar 4)); onorm_c at hjk4
            have hjSk : Thm env Δ4 (.bvar 6 <ₒ S (.bvar 5)) := lt_succ_of_le (by otype) (by otype) hjk4
            have h0k : Thm env Δ4 (.bvar 6 ≤ₒ add zero (.bvar 5)) := by
              orw_ [zero_add]; exact hjk4
            have hab := liftT_liftT_absorb (by otype : Tm env Δ4 (.bvar 5)) (by otype : Tm env Δ4 (.bvar 7))
              Obj.zeroTy (by otype : Tm env Δ4 (.bvar 6)) (zero_le (by otype)) h0k
            orw_ [heq, instT_bvar_gt (h := hjSk),
              sub_one_succ, instT_bvar_eq,
              instT_bvar_eq, ← hab,
              instT_liftT_self]
          · onorm_c
            let Δ4 := (S (.bvar 4) <ₒ .bvar 8) :: Δ3
            have hSki : Thm env Δ4 (S (.bvar 5) <ₒ .bvar 9) := by
              have h := Thm.hyp (env := env) (Γ := Δ4) .zero; onorm_c at h; exact h
            have hji4 := hji3.weak (A := S (.bvar 4) <ₒ .bvar 8); onorm_c at hji4
            have hjk4 := hjk3.weak (A := S (.bvar 4) <ₒ .bvar 8); onorm_c at hjk4
            have hpos : Thm env Δ4 (zero <ₒ .bvar 9) :=
              lt_of_le_of_lt Obj.zeroTy (by otype) (by otype) (zero_le (by otype)) hji4
            have hksub : Thm env Δ4 (.bvar 5 <ₒ sub (.bvar 9) (lit 1)) := by
              refine le_of_succ_le_succ (by otype) (by otype) ?_
              orw_ [succ_sub_one_of_pos (h := hpos)]; exact hSki
            have hjsub : Thm env Δ4 (.bvar 6 <ₒ sub (.bvar 9) (lit 1)) :=
              lt_of_le_of_lt (by otype) (by otype) (by otype) hjk4 hksub
            orw_ [instT_bvar_gt (h := hji4),
              instT_bvar_gt (h := hksub),
              instT_bvar_gt (h := hSki),
              instT_bvar_gt (h := hjsub)]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [instT_sort, instT_sort,
      instT_sort, instT_sort]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [instT_const, instT_const,
      instT_const, instT_const]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hjk
    olift_c ih1
    olift_c ih2
    have hjk' := hjk
    have h1 := by
      have s1 := allAt ih1 (.bvar 4) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 3) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 2) (by otype); onorm_c at s3
      have s4 := allAt s3 (.bvar 1) (by otype); onorm_c at s4
      exact s4.mp hjk'
    have h2 := by
      have s1 := allAt ih2 (.bvar 4) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 3) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 2) (by otype); onorm_c at s3
      have s4 := allAt s3 (.bvar 1) (by otype); onorm_c at s4
      exact s4.mp hjk'
    orw_ [instT_app,
      instT_app,
      instT_app,
      instT_app, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hjk
    olift_c ih1
    olift_c ih2
    have hjk' := hjk
    have h1 := by
      have s1 := allAt ih1 (.bvar 4) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 3) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 2) (by otype); onorm_c at s3
      have s4 := allAt s3 (.bvar 1) (by otype); onorm_c at s4
      exact s4.mp hjk'
    have h2 := by
      have s1 := allAt ih2 (.bvar 4) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 3) (by otype); onorm_c at s2
      have s3 := allAt s2 (S (.bvar 2)) (by otype); onorm_c at s3
      have s4 := allAt s3 (S (.bvar 1)) (by otype); onorm_c at s4
      have r := s4.mp (succ_le_succ (by otype) (by otype) hjk')
      orw_ [succ_sub_succ] at r; exact r
    orw_ [instT_lam,
      instT_lam,
      instT_lam,
      instT_lam, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hjk
    olift_c ih1
    olift_c ih2
    have hjk' := hjk
    have h1 := by
      have s1 := allAt ih1 (.bvar 4) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 3) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 2) (by otype); onorm_c at s3
      have s4 := allAt s3 (.bvar 1) (by otype); onorm_c at s4
      exact s4.mp hjk'
    have h2 := by
      have s1 := allAt ih2 (.bvar 4) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 3) (by otype); onorm_c at s2
      have s3 := allAt s2 (S (.bvar 2)) (by otype); onorm_c at s3
      have s4 := allAt s3 (S (.bvar 1)) (by otype); onorm_c at s4
      have r := s4.mp (succ_le_succ (by otype) (by otype) hjk')
      orw_ [succ_sub_succ] at r; exact r
    orw_ [instT_forallE,
      instT_forallE,
      instT_forallE,
      instT_forallE, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hjk
    olift_c ih
    have hjk' := hjk
    have h1 := by
      have s1 := allAt ih (.bvar 4) (by otype); onorm_c at s1
      have s2 := allAt s1 (.bvar 3) (by otype); onorm_c at s2
      have s3 := allAt s2 (.bvar 2) (by otype); onorm_c at s3
      have s4 := allAt s3 (.bvar 1) (by otype); onorm_c at s4
      exact s4.mp hjk'
    orw_ [instT_proj,
      instT_proj,
      instT_proj,
      instT_proj, h1]

theorem instT_instT {e b a j k : VExpr}
    (he : Tm env Γ e) (hb : Tm env Γ b) (ha : Tm env Γ a) (hj : Tm env Γ j) (hk : Tm env Γ k)
    (hjk : Thm env Γ (j ≤ₒ k)) :
    Thm env Γ (instT (instT e b j) a k =ₒ
      instT (instT e a (S k)) (instT b a (sub k j)) j) := by
  have h := (instT_instT_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h he; onorm_c at s1
  have s2 := Thm.allE s1 hb; onorm_c at s2
  have s3 := Thm.allE s2 ha; onorm_c at s3
  have s4 := Thm.allE s3 hj; onorm_c at s4
  have s5 := Thm.allE s4 hk; onorm_c at s5
  exact s5.mp hjk

end
end Incomplete.ExprComm
