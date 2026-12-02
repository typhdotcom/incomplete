import Incomplete.Int.FriedmanEr

/-!
# Object-level Friedman context translations `erCtxT`, `fCtxT`, `FLevelOKT`, `erCtx_to_fCtx`, `ctx_conv`

Defines inside any `ObjEnv env` (in particular `bounded natEnv`):
- `erCtxT encA g γ` and `fCtxT encA g γ` via `SRec.srecFn` (mirroring `Friedman.erCtx` / `Friedman.fCtx`);
- `FLevelOKT g γ` (object-level `Friedman.FLevelOK`) with `FLevelOKT_zero` / `FLevelOKT_cons`;
- `lookT_erCtxT` and `lookT_fCtxT`;
- `mixCtxT encA m g γ` and `BDeriv.erCtx_to_fCtx`: transports any `BDeriv natT` between `erT`-terms
  from `erCtxT` to `fCtxT` via `BDeriv.inst1` + `BDeriv.weak1` + `erT_lift1_inst_zero`;
- `instT_liftT_bvar0` and `BDeriv.ctx_conv`: single-slot context conversion at arbitrary depth `k`
  via `BDeriv.weak1` + `BDeriv.inst1` + `BDeriv.defeqDF`.
-/

namespace Incomplete.FriedmanCtx
open Lean4Lean
open Obj hiding tlL
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct FriedmanObj FriedmanEr

private theorem closedN_of_liftN1_eq : ∀ (e : VExpr) (k : Nat), e.liftN 1 k = e → e.ClosedN k
  | .bvar i, k, h => by
    simp only [VExpr.liftN, liftVar] at h
    by_cases hi : i < k
    · exact hi
    · rw [ite_eq_right hi] at h; injection h with h'; omega
  | .sort _, _, _ => trivial
  | .const _ _, _, _ => trivial
  | .app f a, k, h => by
    simp only [VExpr.liftN] at h; injection h with h1 h2
    exact ⟨closedN_of_liftN1_eq f k h1, closedN_of_liftN1_eq a k h2⟩
  | .lam A b, k, h => by
    simp only [VExpr.liftN] at h; injection h with h1 h2
    exact ⟨closedN_of_liftN1_eq A k h1, closedN_of_liftN1_eq b (k + 1) h2⟩
  | .forallE A b, k, h => by
    simp only [VExpr.liftN] at h; injection h with h1 h2
    exact ⟨closedN_of_liftN1_eq A k h1, closedN_of_liftN1_eq b (k + 1) h2⟩
  | .proj _ _ e, k, h => by
    simp only [VExpr.liftN] at h; injection h with _ _ h1
    exact closedN_of_liftN1_eq e k h1

private theorem inert_of_lift1_eq {e : VExpr} (h : e.liftN 1 0 = e) : Inert e := by
  have hcl : e.ClosedN 0 := closedN_of_liftN1_eq e 0 h
  exact ⟨fun _ _ => hcl.liftN_eq (Nat.zero_le _),
         fun _ _ => hcl.instN_eq (Nat.zero_le _),
         fun _ => hcl.subst_eq fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem inst_liftN_hi_eq_c : ∀ (e a : VExpr) (m k j : Nat), k ≤ j → j ≤ k + m →
    (e.liftN (m + 1) k).inst a j = e.liftN m k
  | .bvar i, _, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, liftVar, instVar]
    by_cases h1 : i < k
    · have h2 : i < j := by omega
      simp [h1, h2]
    · have h2 : ¬ (m + 1 + i < j) := by omega
      have h3 : m + 1 + i ≠ j := by omega
      simp only [h1, h2, h3, ite_false]; congr 1; omega
  | .sort _, _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _, _ => rfl
  | .app f b, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_c f a m k j hkj hjm,
      inst_liftN_hi_eq_c b a m k j hkj hjm]
  | .lam A b, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_c A a m k j hkj hjm,
      inst_liftN_hi_eq_c b a m (k + 1) (j + 1) (by omega) (by omega)]
  | .forallE A b, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_c A a m k j hkj hjm,
      inst_liftN_hi_eq_c b a m (k + 1) (j + 1) (by omega) (by omega)]
  | .proj _ _ e, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_c e a m k j hkj hjm]

/-! ### `erCtxT`, `fCtxT`, `mixCtxT` definitions and typing -/

private def erCtxStep (encA : Nat) : VExpr :=
  .lam fn2Ty (.lam nat (.lam nat (
    let g := VExpr.bvar 1
    let γ := VExpr.bvar 0
    ifzT g zero
      (ifzT γ zero
        (S (pair (ifzT (hdL γ) trueST (erT encA (hdL g) (tlL γ)))
                 (.app (.app (.bvar 2) (tlL g)) (tlL γ))))))))

private def fCtxStep (encA : Nat) : VExpr :=
  .lam fn2Ty (.lam nat (.lam nat (
    let g := VExpr.bvar 1
    let γ := VExpr.bvar 0
    ifzT g zero
      (ifzT γ zero
        (S (pair (ifzT (hdL γ) (ElT encA (erT encA (hdL g) (tlL γ))) (erT encA (hdL g) (tlL γ)))
                 (.app (.app (.bvar 2) (tlL g)) (tlL γ))))))))

/-- Object-level `erCtx`: proof slots (`hdL γ = 0`) become `trueST`, non-proof slots become `erT`. -/
def erCtxT (encA : Nat) (g γ : VExpr) : VExpr := srecFn (erCtxStep encA) g γ

/-- Object-level `fCtx`: proof slots (`hdL γ = 0`) become `ElT encA (erT ...)`, non-proof slots become `erT`. -/
def fCtxT (encA : Nat) (g γ : VExpr) : VExpr := srecFn (fCtxStep encA) g γ

private def mixCtxZ (encA : Nat) : VExpr :=
  .lam nat (.lam nat (erCtxT encA (.bvar 1) (.bvar 0)))

private def mixCtxS (encA : Nat) : VExpr :=
  .lam nat (.lam fn2Ty (.lam nat (.lam nat (
    let g := VExpr.bvar 1
    let γ := VExpr.bvar 0
    ifzT g zero
      (ifzT γ zero
        (S (pair (ifzT (hdL γ) (ElT encA (erT encA (hdL g) (tlL γ))) (erT encA (hdL g) (tlL γ)))
                 (.app (.app (.bvar 2) (tlL g)) (tlL γ)))))))))

/-- Hybrid context `mixCtxT encA m g γ`: first `m` slots use `fCtxT`, remaining slots use `erCtxT`. -/
def mixCtxT (encA : Nat) (m g γ : VExpr) : VExpr := primFn2 (mixCtxZ encA) (mixCtxS encA) m g γ

private def replaceCtxZ : VExpr :=
  .lam nat (.lam nat (ifzT (.bvar 0) zero (S (pair (.bvar 1) (tlL (.bvar 0))))))

private def replaceCtxS : VExpr :=
  .lam nat (.lam fn2Ty (.lam nat (.lam nat
    (ifzT (.bvar 0) zero (S (pair (hdL (.bvar 0)) (.app (.app (.bvar 2) (.bvar 1)) (tlL (.bvar 0)))))))))

/-- Replace slot `k` of context `g` with `X` without lifting slots `< k` (returns `0` if `g = 0`). -/
def replaceCtxT (X g k : VExpr) : VExpr := primFn2 replaceCtxZ replaceCtxS k X g

private theorem inert_erCtxStep (encA : Nat) : Inert (erCtxStep encA) :=
  inert_of_lift1_eq (by
    simp only [erCtxStep, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, ifzT_liftN, zero_liftN,
      S_liftN_nr, app2_liftN, fn_liftN, hdL_liftN, tlL_liftN, trueST_liftN, erT_liftN, liftVar,
      Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem inert_fCtxStep (encA : Nat) : Inert (fCtxStep encA) :=
  inert_of_lift1_eq (by
    simp only [fCtxStep, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, ifzT_liftN, zero_liftN,
      S_liftN_nr, app2_liftN, fn_liftN, hdL_liftN, tlL_liftN, ElT_liftN, erT_liftN, liftVar,
      Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem inert_mixCtxZ (encA : Nat) : Inert (mixCtxZ encA) :=
  inert_of_lift1_eq (by
    simp only [mixCtxZ, VExpr.liftN, nat_liftN, erCtxT, srecFn_liftN (inert_erCtxStep encA),
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem inert_mixCtxS (encA : Nat) : Inert (mixCtxS encA) :=
  inert_of_lift1_eq (by
    simp only [mixCtxS, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, ifzT_liftN, zero_liftN,
      S_liftN_nr, app2_liftN, fn_liftN, hdL_liftN, tlL_liftN, ElT_liftN, erT_liftN, liftVar,
      Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem inert_replaceCtxZ : Inert replaceCtxZ :=
  inert_of_lift1_eq (by
    simp only [replaceCtxZ, VExpr.liftN, nat_liftN, ifzT_liftN, zero_liftN, S_liftN_nr,
      app2_liftN, fn_liftN, tlL_liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem inert_replaceCtxS : Inert replaceCtxS :=
  inert_of_lift1_eq (by
    simp only [replaceCtxS, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, ifzT_liftN, zero_liftN,
      S_liftN_nr, app2_liftN, fn_liftN, hdL_liftN, tlL_liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem erCtxT_liftN {encA : Nat} {g γ : VExpr} {m k : Nat} :
    (erCtxT encA g γ).liftN m k = erCtxT encA (g.liftN m k) (γ.liftN m k) :=
  srecFn_liftN (inert_erCtxStep encA) m k

@[obj_simp] theorem erCtxT_inst {encA : Nat} {g γ x : VExpr} {k : Nat} :
    (erCtxT encA g γ).inst x k = erCtxT encA (g.inst x k) (γ.inst x k) :=
  srecFn_inst (inert_erCtxStep encA) k

@[obj_simp] theorem fCtxT_liftN {encA : Nat} {g γ : VExpr} {m k : Nat} :
    (fCtxT encA g γ).liftN m k = fCtxT encA (g.liftN m k) (γ.liftN m k) :=
  srecFn_liftN (inert_fCtxStep encA) m k

@[obj_simp] theorem fCtxT_inst {encA : Nat} {g γ x : VExpr} {k : Nat} :
    (fCtxT encA g γ).inst x k = fCtxT encA (g.inst x k) (γ.inst x k) :=
  srecFn_inst (inert_fCtxStep encA) k

@[obj_simp] theorem mixCtxT_liftN {encA : Nat} {m g γ : VExpr} {n k : Nat} :
    (mixCtxT encA m g γ).liftN n k = mixCtxT encA (m.liftN n k) (g.liftN n k) (γ.liftN n k) :=
  primFn2_liftN (inert_mixCtxZ encA) (inert_mixCtxS encA) n k

@[obj_simp] theorem mixCtxT_inst {encA : Nat} {m g γ x : VExpr} {k : Nat} :
    (mixCtxT encA m g γ).inst x k = mixCtxT encA (m.inst x k) (g.inst x k) (γ.inst x k) :=
  primFn2_inst (inert_mixCtxZ encA) (inert_mixCtxS encA) k

@[obj_simp] theorem replaceCtxT_liftN {X g j : VExpr} {n k : Nat} :
    (replaceCtxT X g j).liftN n k = replaceCtxT (X.liftN n k) (g.liftN n k) (j.liftN n k) :=
  primFn2_liftN inert_replaceCtxZ inert_replaceCtxS n k

@[obj_simp] theorem replaceCtxT_inst {X g j x : VExpr} {k : Nat} :
    (replaceCtxT X g j).inst x k = replaceCtxT (X.inst x k) (g.inst x k) (j.inst x k) :=
  primFn2_inst inert_replaceCtxZ inert_replaceCtxS k

section CtxTyping
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

private theorem erCtxStep_ty (encA : Nat) : env.HasType [] (erCtxStep encA) (.forallE fn2Ty fn2Ty) := by
  refine .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT (ifzTTy (by otype) Obj.zeroTy (ifzTTy (by otype) Obj.zeroTy ?_))))
  have h1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType [nat, nat, fn2Ty] (.bvar 2) fn2Ty) (by otype : Tm env _ (tlL (.bvar 1)))
  rw [inert_fn1Ty.inst] at h1
  have h2 := HasType.app h1 (by otype : Tm env _ (tlL (.bvar 0))); rw [nat_inst] at h2
  exact STy (app2Ty (fnTy _) h2 (by otype))

private theorem fCtxStep_ty (encA : Nat) : env.HasType [] (fCtxStep encA) (.forallE fn2Ty fn2Ty) := by
  refine .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT (ifzTTy (by otype) Obj.zeroTy (ifzTTy (by otype) Obj.zeroTy ?_))))
  have h1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType [nat, nat, fn2Ty] (.bvar 2) fn2Ty) (by otype : Tm env _ (tlL (.bvar 1)))
  rw [inert_fn1Ty.inst] at h1
  have h2 := HasType.app h1 (by otype : Tm env _ (tlL (.bvar 0))); rw [nat_inst] at h2
  exact STy (app2Ty (fnTy _) h2 (by otype))

theorem erCtxTTy {encA : Nat} {g γ : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Tm env Γ (erCtxT encA g γ) := srecFn_ty (erCtxStep_ty encA) hg hγ

theorem fCtxTTy {encA : Nat} {g γ : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Tm env Γ (fCtxT encA g γ) := srecFn_ty (fCtxStep_ty encA) hg hγ

private theorem mixCtxZ_ty (encA : Nat) : env.HasType [] (mixCtxZ encA) fn2Ty :=
  .lam Obj.natT (.lam Obj.natT (erCtxTTy (by otype) (by otype)))

private theorem mixCtxS_ty (encA : Nat) : env.HasType [] (mixCtxS encA) (.forallE nat (.forallE fn2Ty fn2Ty)) := by
  refine .lam Obj.natT (.lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT (ifzTTy (by otype) Obj.zeroTy (ifzTTy (by otype) Obj.zeroTy ?_)))))
  have h1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType [nat, nat, fn2Ty, nat] (.bvar 2) fn2Ty) (by otype : Tm env _ (tlL (.bvar 1)))
  rw [inert_fn1Ty.inst] at h1
  have h2 := HasType.app h1 (by otype : Tm env _ (tlL (.bvar 0))); rw [nat_inst] at h2
  exact STy (app2Ty (fnTy _) h2 (by otype))

theorem mixCtxTTy {encA : Nat} {m g γ : VExpr} (hm : Tm env Γ m) (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Tm env Γ (mixCtxT encA m g γ) := primFn2_ty (mixCtxZ_ty encA) (mixCtxS_ty encA) hm hg hγ

theorem replaceCtxZ_ty : env.HasType [] replaceCtxZ fn2Ty :=
  .lam Obj.natT (.lam Obj.natT (ifzTTy (by otype) Obj.zeroTy (by otype)))

theorem replaceCtxS_ty : env.HasType [] replaceCtxS (.forallE nat (.forallE fn2Ty fn2Ty)) := by
  refine .lam Obj.natT (.lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT (ifzTTy (by otype) Obj.zeroTy ?_))))
  have h1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType [nat, nat, fn2Ty, nat] (.bvar 2) fn2Ty) (by otype : Tm env _ (.bvar 1))
  rw [inert_fn1Ty.inst] at h1
  have h2 := HasType.app h1 (by otype : Tm env _ (tlL (.bvar 0))); rw [nat_inst] at h2
  exact STy (app2Ty (fnTy _) h2 (by otype))

theorem replaceCtxTTy {X g k : VExpr} (hX : Tm env Γ X) (hg : Tm env Γ g) (hk : Tm env Γ k) :
    Tm env Γ (replaceCtxT X g k) := primFn2_ty replaceCtxZ_ty replaceCtxS_ty hk hX hg

end CtxTyping

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine erCtxTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine fCtxTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine mixCtxTTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine replaceCtxTTy ?_ ?_ ?_) <;> otype))

/-! ### Unfolding equations for `erCtxT`, `fCtxT`, `mixCtxT` -/

section CtxUnfold
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

private theorem ocongr {a b : VExpr} (f : VExpr) (h : Thm env Γ (a =ₒ b))
    (ha : Tm env Γ a := by otype) (hb : Tm env Γ b := by otype)
    (hf : Tm env (nat :: Γ) f := by otype) :
    Thm env Γ (f.inst a 0 =ₒ f.inst b 0) :=
  Thm.congr hf ha hb h

theorem erCtxT_unfold {encA : Nat} {g γ : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (erCtxT encA g γ =ₒ
      ifzT g zero
        (ifzT γ zero
          (S (pair (ifzT (hdL γ) trueST (erT encA (hdL g) (tlL γ)))
                   (erCtxT encA (tlL g) (tlL γ)))))) := by
  have hbody : ∀ {Δ : List VExpr}, Tm env (nat :: nat :: fn2Ty :: Δ)
      (ifzT (.bvar 1) zero (ifzT (.bvar 0) zero
        (S (pair (ifzT (hdL (.bvar 0)) trueST (erT encA (hdL (.bvar 1)) (tlL (.bvar 0))))
                 (.app (.app (.bvar 2) (tlL (.bvar 1))) (tlL (.bvar 0))))))) := by
    intro Δ
    refine ifzTTy (by otype) Obj.zeroTy (ifzTTy (by otype) Obj.zeroTy ?_)
    have h1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType (nat :: nat :: fn2Ty :: Δ) (.bvar 2) fn2Ty) (by otype : Tm env (nat :: nat :: fn2Ty :: Δ) (tlL (.bvar 1)))
    rw [inert_fn1Ty.inst] at h1
    have h2 := HasType.app h1 (by otype : Tm env (nat :: nat :: fn2Ty :: Δ) (tlL (.bvar 0))); rw [nat_inst] at h2
    exact STy (app2Ty (fnTy _) h2 (by otype))
  have inst_red : ∀ {h g γ : VExpr},
      ((((ifzT (.bvar 1) zero (ifzT (.bvar 0) zero
        (S (pair (ifzT (hdL (.bvar 0)) trueST (erT encA (hdL (.bvar 1)) (tlL (.bvar 0))))
                 (.app (.app (.bvar 2) (tlL (.bvar 1))) (tlL (.bvar 0))))))).inst h 2).inst g 1).inst γ 0) =
      ifzT g zero (ifzT γ zero
        (S (pair (ifzT (hdL γ) trueST (erT encA (hdL g) (tlL γ)))
                 (.app (.app h (tlL g)) (tlL γ))))) := fun {h g γ} => by
    simp only [ifzT_inst, zero_inst, S_inst_nr, app2_inst, fn_inst, hdL_inst, tlL_inst,
      trueST_inst, erT_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
      Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift, inst_inst_liftN2]
  have htf : ∀ {Δ' : List VExpr} {f a b : VExpr}, env.HasType Δ' f fn2Ty → Tm env Δ' a → Tm env Δ' b →
      Tm env Δ' (.app (.app f a) b) := fun hf ha hb => by
    have t1 := HasType.app hf ha; rw [inert_fn1Ty.inst] at t1; have t2 := HasType.app t1 hb; rwa [nat_inst] at t2
  have hwrap : ∀ {Δ' : List VExpr} {g' γ' r1 r2 : VExpr},
      Tm env Δ' g' → Tm env Δ' γ' → Tm env Δ' r1 → Tm env Δ' r2 →
      Thm env Δ' (r1 =ₒ r2) →
      Thm env Δ' (ifzT g' zero (ifzT γ' zero (S (pair (ifzT (hdL γ') trueST (erT encA (hdL g') (tlL γ'))) r1))) =ₒ
                  ifzT g' zero (ifzT γ' zero (S (pair (ifzT (hdL γ') trueST (erT encA (hdL g') (tlL γ'))) r2)))) := by
    intro Δ' g' γ' r1 r2 hg' hγ' hr1 hr2 hr
    have hc := Thm.congr (f := S (pair (ifzT (hdL γ'.lift) trueST (erT encA (hdL g'.lift) (tlL γ'.lift))) (.bvar 0)))
      (by otype) hr1 hr2 hr
    simp only [S_inst_nr, app2_inst, fn_inst, ifzT_inst, hdL_inst, tlL_inst, trueST_inst, erT_inst,
      VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at hc
    exact ifzT_congr_b hg' Obj.zeroTy (ifzTTy hγ' Obj.zeroTy (STy (app2Ty (fnTy _) hr1 (by otype))))
      (ifzTTy hγ' Obj.zeroTy (STy (app2Ty (fnTy _) hr2 (by otype))))
      (ifzT_congr_b hγ' Obj.zeroTy (STy (app2Ty (fnTy _) hr1 (by otype))) (STy (app2Ty (fnTy _) hr2 (by otype))) hc)
  have hext : ∀ {Δ : List VExpr} {f1 f2 g γ : VExpr},
      env.HasType Δ f1 fn2Ty → env.HasType Δ f2 fn2Ty → Tm env Δ g → Tm env Δ γ →
      Thm env Δ (∀ₒ g', g' <ₒ g.lift →ₒ ∀ₒ γ', .app (.app f1.lift.lift g') γ' =ₒ .app (.app f2.lift.lift g') γ') →
      Thm env Δ (.app (.app (.app (erCtxStep encA) f1) g) γ =ₒ .app (.app (.app (erCtxStep encA) f2) g) γ) := by
    intro Δ f1 f2 g γ hf1 hf2 hg hγ hag
    have b1 := beta_srecFn hbody hf1 hg hγ; rw [inst_red] at b1
    have b2 := beta_srecFn hbody hf2 hg hγ; rw [inst_red] at b2
    have hm1 : Tm env Δ (ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) trueST (erT encA (hdL g) (tlL γ))) (.app (.app f1 (tlL g)) (tlL γ)))))) :=
      ifzTTy hg Obj.zeroTy (ifzTTy hγ Obj.zeroTy (STy (app2Ty (fnTy _) (htf hf1 (by otype) (by otype)) (by otype))))
    have hm2 : Tm env Δ (ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) trueST (erT encA (hdL g) (tlL γ))) (.app (.app f2 (tlL g)) (tlL γ)))))) :=
      ifzTTy hg Obj.zeroTy (ifzTTy hγ Obj.zeroTy (STy (app2Ty (fnTy _) (htf hf2 (by otype) (by otype)) (by otype))))
    have hmid : Thm env Δ (ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) trueST (erT encA (hdL g) (tlL γ))) (.app (.app f1 (tlL g)) (tlL γ))))) =ₒ
        ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) trueST (erT encA (hdL g) (tlL γ))) (.app (.app f2 (tlL g)) (tlL γ)))))) := by
      refine cases_zero_succ hg (EqNTy hm1 hm2) ?_ ?_
      · refine Thm.introH (by otype) fun hz => ?_
        have hgoal_eq : (ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) trueST (erT encA (hdL g) (tlL γ))) (.app (.app f1 (tlL g)) (tlL γ))))) =ₒ
            ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) trueST (erT encA (hdL g) (tlL γ))) (.app (.app f2 (tlL g)) (tlL γ)))))).lift =
            (ifzT g.lift zero (ifzT γ.lift zero (S (pair (ifzT (hdL γ.lift) trueST (erT encA (hdL g.lift) (tlL γ.lift))) (.app (.app f1.lift (tlL g.lift)) (tlL γ.lift))))) =ₒ
            ifzT g.lift zero (ifzT γ.lift zero (S (pair (ifzT (hdL γ.lift) trueST (erT encA (hdL g.lift) (tlL γ.lift))) (.app (.app f2.lift (tlL g.lift)) (tlL γ.lift)))))) := by
          simp only [VExpr_lift_nr, obj_simp]
        rw [hgoal_eq]
        have hz' : Thm env ((g =ₒ zero) :: Δ) (g.lift =ₒ zero) := by simpa only [VExpr_lift_nr, obj_simp] using hz
        have hf1w : env.HasType ((g =ₒ zero) :: Δ) f1.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf1.weak (B := g =ₒ zero)
        have hf2w : env.HasType ((g =ₒ zero) :: Δ) f2.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf2.weak (B := g =ₒ zero)
        have hm1w : Tm env ((g =ₒ zero) :: Δ) (ifzT g.lift zero (ifzT γ.lift zero (S (pair (ifzT (hdL γ.lift) trueST (erT encA (hdL g.lift) (tlL γ.lift))) (.app (.app f1.lift (tlL g.lift)) (tlL γ.lift)))))) :=
          ifzTTy (weakNat hg) Obj.zeroTy (ifzTTy (weakNat hγ) Obj.zeroTy (STy (app2Ty (fnTy _) (htf hf1w (by otype) (by otype)) (by otype))))
        have hm2w : Tm env ((g =ₒ zero) :: Δ) (ifzT g.lift zero (ifzT γ.lift zero (S (pair (ifzT (hdL γ.lift) trueST (erT encA (hdL g.lift) (tlL γ.lift))) (.app (.app f2.lift (tlL g.lift)) (tlL γ.lift)))))) :=
          ifzTTy (weakNat hg) Obj.zeroTy (ifzTTy (weakNat hγ) Obj.zeroTy (STy (app2Ty (fnTy _) (htf hf2w (by otype) (by otype)) (by otype))))
        exact Thm.trans hm1w Obj.zeroTy hm2w
          (ifzT_eq_zero (weakNat hg) Obj.zeroTy (ifzTTy (weakNat hγ) Obj.zeroTy (STy (app2Ty (fnTy _) (htf hf1w (by otype) (by otype)) (by otype)))) hz')
          (Thm.symm hm2w Obj.zeroTy (ifzT_eq_zero (weakNat hg) Obj.zeroTy (ifzTTy (weakNat hγ) Obj.zeroTy (STy (app2Ty (fnTy _) (htf hf2w (by otype) (by otype)) (by otype)))) hz'))
      · refine Thm.allI (Thm.introH (by otype) fun hs => ?_)
        let Δ2 := (g.lift =ₒ S (.bvar 0)) :: nat :: Δ
        have hgoal_eq : (ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) trueST (erT encA (hdL g) (tlL γ))) (.app (.app f1 (tlL g)) (tlL γ))))) =ₒ
            ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) trueST (erT encA (hdL g) (tlL γ))) (.app (.app f2 (tlL g)) (tlL γ)))))).lift.lift =
            (ifzT g.lift.lift zero (ifzT γ.lift.lift zero (S (pair (ifzT (hdL γ.lift.lift) trueST (erT encA (hdL g.lift.lift) (tlL γ.lift.lift))) (.app (.app f1.lift.lift (tlL g.lift.lift)) (tlL γ.lift.lift))))) =ₒ
            ifzT g.lift.lift zero (ifzT γ.lift.lift zero (S (pair (ifzT (hdL γ.lift.lift) trueST (erT encA (hdL g.lift.lift) (tlL γ.lift.lift))) (.app (.app f2.lift.lift (tlL g.lift.lift)) (tlL γ.lift.lift)))))) := by
          simp only [VExpr_lift_nr, obj_simp]
        rw [hgoal_eq]
        have hs' : Thm env Δ2 (g.lift.lift =ₒ S (.bvar 1)) := by simpa only [Δ2, VExpr_lift_nr, obj_simp] using hs
        have hf1w : env.HasType Δ2 f1.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hf1.weak (B := nat)).weak (B := g.lift =ₒ S (.bvar 0))
        have hf2w : env.HasType Δ2 f2.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hf2.weak (B := nat)).weak (B := g.lift =ₒ S (.bvar 0))
        have hg2 : Tm env Δ2 g.lift.lift := weakNat (weakNat hg)
        have hγ2 : Tm env Δ2 γ.lift.lift := weakNat (weakNat hγ)
        have htl_lt : Thm env Δ2 (tlL g.lift.lift <ₒ g.lift.lift) := by
          have hgp := eq_succ_pair_of_eq_succ hg2 (by otype : Tm env Δ2 (.bvar 1)) hs'
          have hlt := lt_succ_pair_right (by otype : Tm env Δ2 (fst (.bvar 1))) (by otype : Tm env Δ2 (snd (.bvar 1)))
          orw_ [hgp, tlL_cons (by otype) (by otype)]; exact hlt
        have hag2 := (hag.weak (A := nat)).weak (A := g.lift =ₒ S (.bvar 0))
        have s1 := Thm.allE hag2 (by otype : Tm env Δ2 (tlL g.lift.lift))
        simp only [VExpr_lift_nr, obj_simp, inst_lift_succ, liftN_lift_succ, inst_lift] at s1
        have s2 := Thm.allE (s1.mp htl_lt) (by otype : Tm env Δ2 (tlL γ.lift.lift))
        simp only [VExpr_lift_nr, obj_simp, inst_lift] at s2
        exact hwrap hg2 hγ2 (htf hf1w (by otype) (by otype)) (htf hf2w (by otype) (by otype)) s2
    exact Thm.trans (srecStep_app_ty (erCtxStep_ty encA) hf1 hg hγ) hm1 (srecStep_app_ty (erCtxStep_ty encA) hf2 hg hγ) b1
      (Thm.trans hm1 hm2 (srecStep_app_ty (erCtxStep_ty encA) hf2 hg hγ) hmid
        (Thm.symm (srecStep_app_ty (erCtxStep_ty encA) hf2 hg hγ) hm2 b2))
  have hu := srecFn_unfold (inert_erCtxStep encA) (erCtxStep_ty encA) hext hg hγ
  have hb := beta_srecFn hbody (srecFnLam_ty (erCtxStep_ty encA)) hg hγ; rw [inst_red] at hb
  have hlam : Thm env Γ (.app (.app (srecFnLam (erCtxStep encA)) (tlL g)) (tlL γ) =ₒ erCtxT encA (tlL g) (tlL γ)) := by
    have h := beta2_nat (srecFn_ty (erCtxStep_ty encA) (by otype : Tm env (nat :: nat :: Γ) (.bvar 1)) (by otype : Tm env (nat :: nat :: Γ) (.bvar 0))) (by otype : Tm env Γ (tlL g)) (by otype : Tm env Γ (tlL γ))
    simp only [srecFn_inst (inert_erCtxStep encA), VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
      Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift] at h
    exact h
  have hc := hwrap hg hγ (htf (srecFnLam_ty (erCtxStep_ty encA)) (by otype) (by otype)) (by otype) hlam
  have hm1 := srecStep_app_ty (erCtxStep_ty encA) (srecFnLam_ty (erCtxStep_ty encA)) hg hγ
  have hm2 : Tm env Γ (ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) trueST (erT encA (hdL g) (tlL γ))) (.app (.app (srecFnLam (erCtxStep encA)) (tlL g)) (tlL γ)))))) :=
    ifzTTy hg Obj.zeroTy (ifzTTy hγ Obj.zeroTy (STy (app2Ty (fnTy _) (htf (srecFnLam_ty (erCtxStep_ty encA)) (by otype) (by otype)) (by otype))))
  exact Thm.trans (by otype) hm1 (by otype) hu (Thm.trans hm1 hm2 (by otype) hb hc)

theorem erCtxT_zero {encA : Nat} {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (erCtxT encA zero γ =ₒ zero) := by
  orw_ [erCtxT_unfold Obj.zeroTy hγ, ifzT_zero Obj.zeroTy (by otype)]

theorem erCtxT_cons {encA : Nat} {T g k γ : VExpr}
    (hT : Tm env Γ T) (hg : Tm env Γ g) (hk : Tm env Γ k) (hγ : Tm env Γ γ) :
    Thm env Γ (erCtxT encA (S (pair T g)) (S (pair k γ)) =ₒ
      S (pair (ifzT k trueST (erT encA T γ)) (erCtxT encA g γ))) := by
  orw_ [erCtxT_unfold (by otype) (by otype),
        ifzT_succ (by otype) Obj.zeroTy (by otype),
        ifzT_succ (by otype) Obj.zeroTy (by otype),
        hdL_cons hk hγ, hdL_cons hT hg, tlL_cons hk hγ, tlL_cons hT hg]

theorem fCtxT_unfold {encA : Nat} {g γ : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (fCtxT encA g γ =ₒ
      ifzT g zero
        (ifzT γ zero
          (S (pair (ifzT (hdL γ) (ElT encA (erT encA (hdL g) (tlL γ))) (erT encA (hdL g) (tlL γ)))
                   (fCtxT encA (tlL g) (tlL γ)))))) := by
  have hbody : ∀ {Δ : List VExpr}, Tm env (nat :: nat :: fn2Ty :: Δ)
      (ifzT (.bvar 1) zero (ifzT (.bvar 0) zero
        (S (pair (ifzT (hdL (.bvar 0)) (ElT encA (erT encA (hdL (.bvar 1)) (tlL (.bvar 0)))) (erT encA (hdL (.bvar 1)) (tlL (.bvar 0))))
                 (.app (.app (.bvar 2) (tlL (.bvar 1))) (tlL (.bvar 0))))))) := by
    intro Δ
    refine ifzTTy (by otype) Obj.zeroTy (ifzTTy (by otype) Obj.zeroTy ?_)
    have h1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType (nat :: nat :: fn2Ty :: Δ) (.bvar 2) fn2Ty) (by otype : Tm env (nat :: nat :: fn2Ty :: Δ) (tlL (.bvar 1)))
    rw [inert_fn1Ty.inst] at h1
    have h2 := HasType.app h1 (by otype : Tm env (nat :: nat :: fn2Ty :: Δ) (tlL (.bvar 0))); rw [nat_inst] at h2
    exact STy (app2Ty (fnTy _) h2 (by otype))
  have inst_red : ∀ {h g γ : VExpr},
      ((((ifzT (.bvar 1) zero (ifzT (.bvar 0) zero
        (S (pair (ifzT (hdL (.bvar 0)) (ElT encA (erT encA (hdL (.bvar 1)) (tlL (.bvar 0)))) (erT encA (hdL (.bvar 1)) (tlL (.bvar 0))))
                 (.app (.app (.bvar 2) (tlL (.bvar 1))) (tlL (.bvar 0))))))).inst h 2).inst g 1).inst γ 0) =
      ifzT g zero (ifzT γ zero
        (S (pair (ifzT (hdL γ) (ElT encA (erT encA (hdL g) (tlL γ))) (erT encA (hdL g) (tlL γ)))
                 (.app (.app h (tlL g)) (tlL γ))))) := fun {h g γ} => by
    simp only [ifzT_inst, zero_inst, S_inst_nr, app2_inst, fn_inst, hdL_inst, tlL_inst,
      ElT_inst, erT_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
      Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift, inst_inst_liftN2]
  have htf : ∀ {Δ' : List VExpr} {f a b : VExpr}, env.HasType Δ' f fn2Ty → Tm env Δ' a → Tm env Δ' b →
      Tm env Δ' (.app (.app f a) b) := fun hf ha hb => by
    have t1 := HasType.app hf ha; rw [inert_fn1Ty.inst] at t1; have t2 := HasType.app t1 hb; rwa [nat_inst] at t2
  have hwrap : ∀ {Δ' : List VExpr} {g' γ' r1 r2 : VExpr},
      Tm env Δ' g' → Tm env Δ' γ' → Tm env Δ' r1 → Tm env Δ' r2 →
      Thm env Δ' (r1 =ₒ r2) →
      Thm env Δ' (ifzT g' zero (ifzT γ' zero (S (pair (ifzT (hdL γ') (ElT encA (erT encA (hdL g') (tlL γ'))) (erT encA (hdL g') (tlL γ'))) r1))) =ₒ
                  ifzT g' zero (ifzT γ' zero (S (pair (ifzT (hdL γ') (ElT encA (erT encA (hdL g') (tlL γ'))) (erT encA (hdL g') (tlL γ'))) r2)))) := by
    intro Δ' g' γ' r1 r2 hg' hγ' hr1 hr2 hr
    have hc := Thm.congr (f := S (pair (ifzT (hdL γ'.lift) (ElT encA (erT encA (hdL g'.lift) (tlL γ'.lift))) (erT encA (hdL g'.lift) (tlL γ'.lift))) (.bvar 0)))
      (by otype) hr1 hr2 hr
    simp only [S_inst_nr, app2_inst, fn_inst, ifzT_inst, hdL_inst, tlL_inst, ElT_inst, erT_inst,
      VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at hc
    exact ifzT_congr_b hg' Obj.zeroTy (ifzTTy hγ' Obj.zeroTy (STy (app2Ty (fnTy _) hr1 (by otype))))
      (ifzTTy hγ' Obj.zeroTy (STy (app2Ty (fnTy _) hr2 (by otype))))
      (ifzT_congr_b hγ' Obj.zeroTy (STy (app2Ty (fnTy _) hr1 (by otype))) (STy (app2Ty (fnTy _) hr2 (by otype))) hc)
  have hext : ∀ {Δ : List VExpr} {f1 f2 g γ : VExpr},
      env.HasType Δ f1 fn2Ty → env.HasType Δ f2 fn2Ty → Tm env Δ g → Tm env Δ γ →
      Thm env Δ (∀ₒ g', g' <ₒ g.lift →ₒ ∀ₒ γ', .app (.app f1.lift.lift g') γ' =ₒ .app (.app f2.lift.lift g') γ') →
      Thm env Δ (.app (.app (.app (fCtxStep encA) f1) g) γ =ₒ .app (.app (.app (fCtxStep encA) f2) g) γ) := by
    intro Δ f1 f2 g γ hf1 hf2 hg hγ hag
    have b1 := beta_srecFn hbody hf1 hg hγ; rw [inst_red] at b1
    have b2 := beta_srecFn hbody hf2 hg hγ; rw [inst_red] at b2
    have hm1 : Tm env Δ (ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) (ElT encA (erT encA (hdL g) (tlL γ))) (erT encA (hdL g) (tlL γ))) (.app (.app f1 (tlL g)) (tlL γ)))))) :=
      ifzTTy hg Obj.zeroTy (ifzTTy hγ Obj.zeroTy (STy (app2Ty (fnTy _) (htf hf1 (by otype) (by otype)) (by otype))))
    have hm2 : Tm env Δ (ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) (ElT encA (erT encA (hdL g) (tlL γ))) (erT encA (hdL g) (tlL γ))) (.app (.app f2 (tlL g)) (tlL γ)))))) :=
      ifzTTy hg Obj.zeroTy (ifzTTy hγ Obj.zeroTy (STy (app2Ty (fnTy _) (htf hf2 (by otype) (by otype)) (by otype))))
    have hmid : Thm env Δ (ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) (ElT encA (erT encA (hdL g) (tlL γ))) (erT encA (hdL g) (tlL γ))) (.app (.app f1 (tlL g)) (tlL γ))))) =ₒ
        ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) (ElT encA (erT encA (hdL g) (tlL γ))) (erT encA (hdL g) (tlL γ))) (.app (.app f2 (tlL g)) (tlL γ)))))) := by
      refine cases_zero_succ hg (EqNTy hm1 hm2) ?_ ?_
      · refine Thm.introH (by otype) fun hz => ?_
        have hgoal_eq : (ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) (ElT encA (erT encA (hdL g) (tlL γ))) (erT encA (hdL g) (tlL γ))) (.app (.app f1 (tlL g)) (tlL γ))))) =ₒ
            ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) (ElT encA (erT encA (hdL g) (tlL γ))) (erT encA (hdL g) (tlL γ))) (.app (.app f2 (tlL g)) (tlL γ)))))).lift =
            (ifzT g.lift zero (ifzT γ.lift zero (S (pair (ifzT (hdL γ.lift) (ElT encA (erT encA (hdL g.lift) (tlL γ.lift))) (erT encA (hdL g.lift) (tlL γ.lift))) (.app (.app f1.lift (tlL g.lift)) (tlL γ.lift))))) =ₒ
            ifzT g.lift zero (ifzT γ.lift zero (S (pair (ifzT (hdL γ.lift) (ElT encA (erT encA (hdL g.lift) (tlL γ.lift))) (erT encA (hdL g.lift) (tlL γ.lift))) (.app (.app f2.lift (tlL g.lift)) (tlL γ.lift)))))) := by
          simp only [VExpr_lift_nr, obj_simp]
        rw [hgoal_eq]
        have hz' : Thm env ((g =ₒ zero) :: Δ) (g.lift =ₒ zero) := by simpa only [VExpr_lift_nr, obj_simp] using hz
        have hf1w : env.HasType ((g =ₒ zero) :: Δ) f1.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf1.weak (B := g =ₒ zero)
        have hf2w : env.HasType ((g =ₒ zero) :: Δ) f2.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf2.weak (B := g =ₒ zero)
        have hm1w : Tm env ((g =ₒ zero) :: Δ) (ifzT g.lift zero (ifzT γ.lift zero (S (pair (ifzT (hdL γ.lift) (ElT encA (erT encA (hdL g.lift) (tlL γ.lift))) (erT encA (hdL g.lift) (tlL γ.lift))) (.app (.app f1.lift (tlL g.lift)) (tlL γ.lift)))))) :=
          ifzTTy (weakNat hg) Obj.zeroTy (ifzTTy (weakNat hγ) Obj.zeroTy (STy (app2Ty (fnTy _) (htf hf1w (by otype) (by otype)) (by otype))))
        have hm2w : Tm env ((g =ₒ zero) :: Δ) (ifzT g.lift zero (ifzT γ.lift zero (S (pair (ifzT (hdL γ.lift) (ElT encA (erT encA (hdL g.lift) (tlL γ.lift))) (erT encA (hdL g.lift) (tlL γ.lift))) (.app (.app f2.lift (tlL g.lift)) (tlL γ.lift)))))) :=
          ifzTTy (weakNat hg) Obj.zeroTy (ifzTTy (weakNat hγ) Obj.zeroTy (STy (app2Ty (fnTy _) (htf hf2w (by otype) (by otype)) (by otype))))
        exact Thm.trans hm1w Obj.zeroTy hm2w
          (ifzT_eq_zero (weakNat hg) Obj.zeroTy (ifzTTy (weakNat hγ) Obj.zeroTy (STy (app2Ty (fnTy _) (htf hf1w (by otype) (by otype)) (by otype)))) hz')
          (Thm.symm hm2w Obj.zeroTy (ifzT_eq_zero (weakNat hg) Obj.zeroTy (ifzTTy (weakNat hγ) Obj.zeroTy (STy (app2Ty (fnTy _) (htf hf2w (by otype) (by otype)) (by otype)))) hz'))
      · refine Thm.allI (Thm.introH (by otype) fun hs => ?_)
        let Δ2 := (g.lift =ₒ S (.bvar 0)) :: nat :: Δ
        have hgoal_eq : (ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) (ElT encA (erT encA (hdL g) (tlL γ))) (erT encA (hdL g) (tlL γ))) (.app (.app f1 (tlL g)) (tlL γ))))) =ₒ
            ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) (ElT encA (erT encA (hdL g) (tlL γ))) (erT encA (hdL g) (tlL γ))) (.app (.app f2 (tlL g)) (tlL γ)))))).lift.lift =
            (ifzT g.lift.lift zero (ifzT γ.lift.lift zero (S (pair (ifzT (hdL γ.lift.lift) (ElT encA (erT encA (hdL g.lift.lift) (tlL γ.lift.lift))) (erT encA (hdL g.lift.lift) (tlL γ.lift.lift))) (.app (.app f1.lift.lift (tlL g.lift.lift)) (tlL γ.lift.lift))))) =ₒ
            ifzT g.lift.lift zero (ifzT γ.lift.lift zero (S (pair (ifzT (hdL γ.lift.lift) (ElT encA (erT encA (hdL g.lift.lift) (tlL γ.lift.lift))) (erT encA (hdL g.lift.lift) (tlL γ.lift.lift))) (.app (.app f2.lift.lift (tlL g.lift.lift)) (tlL γ.lift.lift)))))) := by
          simp only [VExpr_lift_nr, obj_simp]
        rw [hgoal_eq]
        have hs' : Thm env Δ2 (g.lift.lift =ₒ S (.bvar 1)) := by simpa only [Δ2, VExpr_lift_nr, obj_simp] using hs
        have hf1w : env.HasType Δ2 f1.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hf1.weak (B := nat)).weak (B := g.lift =ₒ S (.bvar 0))
        have hf2w : env.HasType Δ2 f2.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hf2.weak (B := nat)).weak (B := g.lift =ₒ S (.bvar 0))
        have hg2 : Tm env Δ2 g.lift.lift := weakNat (weakNat hg)
        have hγ2 : Tm env Δ2 γ.lift.lift := weakNat (weakNat hγ)
        have htl_lt : Thm env Δ2 (tlL g.lift.lift <ₒ g.lift.lift) := by
          have hgp := eq_succ_pair_of_eq_succ hg2 (by otype : Tm env Δ2 (.bvar 1)) hs'
          have hlt := lt_succ_pair_right (by otype : Tm env Δ2 (fst (.bvar 1))) (by otype : Tm env Δ2 (snd (.bvar 1)))
          orw_ [hgp, tlL_cons (by otype) (by otype)]; exact hlt
        have hag2 := (hag.weak (A := nat)).weak (A := g.lift =ₒ S (.bvar 0))
        have s1 := Thm.allE hag2 (by otype : Tm env Δ2 (tlL g.lift.lift))
        simp only [VExpr_lift_nr, obj_simp, inst_lift_succ, liftN_lift_succ, inst_lift] at s1
        have s2 := Thm.allE (s1.mp htl_lt) (by otype : Tm env Δ2 (tlL γ.lift.lift))
        simp only [VExpr_lift_nr, obj_simp, inst_lift] at s2
        exact hwrap hg2 hγ2 (htf hf1w (by otype) (by otype)) (htf hf2w (by otype) (by otype)) s2
    exact Thm.trans (srecStep_app_ty (fCtxStep_ty encA) hf1 hg hγ) hm1 (srecStep_app_ty (fCtxStep_ty encA) hf2 hg hγ) b1
      (Thm.trans hm1 hm2 (srecStep_app_ty (fCtxStep_ty encA) hf2 hg hγ) hmid
        (Thm.symm (srecStep_app_ty (fCtxStep_ty encA) hf2 hg hγ) hm2 b2))
  have hu := srecFn_unfold (inert_fCtxStep encA) (fCtxStep_ty encA) hext hg hγ
  have hb := beta_srecFn hbody (srecFnLam_ty (fCtxStep_ty encA)) hg hγ; rw [inst_red] at hb
  have hlam : Thm env Γ (.app (.app (srecFnLam (fCtxStep encA)) (tlL g)) (tlL γ) =ₒ fCtxT encA (tlL g) (tlL γ)) := by
    have h := beta2_nat (srecFn_ty (fCtxStep_ty encA) (by otype : Tm env (nat :: nat :: Γ) (.bvar 1)) (by otype : Tm env (nat :: nat :: Γ) (.bvar 0))) (by otype : Tm env Γ (tlL g)) (by otype : Tm env Γ (tlL γ))
    simp only [srecFn_inst (inert_fCtxStep encA), VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
      Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift] at h
    exact h
  have hc := hwrap hg hγ (htf (srecFnLam_ty (fCtxStep_ty encA)) (by otype) (by otype)) (by otype) hlam
  have hm1 := srecStep_app_ty (fCtxStep_ty encA) (srecFnLam_ty (fCtxStep_ty encA)) hg hγ
  have hm2 : Tm env Γ (ifzT g zero (ifzT γ zero (S (pair (ifzT (hdL γ) (ElT encA (erT encA (hdL g) (tlL γ))) (erT encA (hdL g) (tlL γ))) (.app (.app (srecFnLam (fCtxStep encA)) (tlL g)) (tlL γ)))))) :=
    ifzTTy hg Obj.zeroTy (ifzTTy hγ Obj.zeroTy (STy (app2Ty (fnTy _) (htf (srecFnLam_ty (fCtxStep_ty encA)) (by otype) (by otype)) (by otype))))
  exact Thm.trans (by otype) hm1 (by otype) hu (Thm.trans hm1 hm2 (by otype) hb hc)

theorem fCtxT_zero {encA : Nat} {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (fCtxT encA zero γ =ₒ zero) := by
  orw_ [fCtxT_unfold Obj.zeroTy hγ, ifzT_zero Obj.zeroTy (by otype)]

theorem fCtxT_cons {encA : Nat} {T g k γ : VExpr}
    (hT : Tm env Γ T) (hg : Tm env Γ g) (hk : Tm env Γ k) (hγ : Tm env Γ γ) :
    Thm env Γ (fCtxT encA (S (pair T g)) (S (pair k γ)) =ₒ
      S (pair (ifzT k (ElT encA (erT encA T γ)) (erT encA T γ)) (fCtxT encA g γ))) := by
  orw_ [fCtxT_unfold (by otype) (by otype),
        ifzT_succ (by otype) Obj.zeroTy (by otype),
        ifzT_succ (by otype) Obj.zeroTy (by otype),
        hdL_cons hk hγ, hdL_cons hT hg, tlL_cons hk hγ, tlL_cons hT hg]

theorem mixCtxT_zero {encA : Nat} {g γ : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (mixCtxT encA zero g γ =ₒ erCtxT encA g γ) := by
  have h1 := primFn2_zero (mixCtxZ_ty encA) (mixCtxS_ty encA) hg hγ
  have h2 := beta2_nat (erCtxTTy (encA := encA) (by otype : Tm env (nat :: nat :: Γ) (.bvar 1)) (by otype : Tm env (nat :: nat :: Γ) (.bvar 0))) hg hγ
  simp only [erCtxT_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
    ite_true, ite_false, VExpr.liftN_zero, inst_lift] at h2
  have hm : Tm env Γ (.app (.app (mixCtxZ encA) g) γ) := by
    have t1 := HasType.app ((mixCtxZ_ty encA).weak0 (Γ := Γ)) hg
    rw [inert_fn1Ty.inst] at t1
    have t2 := HasType.app t1 hγ
    rwa [nat_inst] at t2
  exact Thm.trans (by otype) hm (by otype) h1 h2

theorem mixCtxT_succ {encA : Nat} {m g γ : VExpr} (hm : Tm env Γ m) (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    Thm env Γ (mixCtxT encA (S m) g γ =ₒ
      ifzT g zero
        (ifzT γ zero
          (S (pair (ifzT (hdL γ) (ElT encA (erT encA (hdL g) (tlL γ))) (erT encA (hdL g) (tlL γ)))
                   (mixCtxT encA m (tlL g) (tlL γ)))))) := by
  have h1 := primFn2_succ (mixCtxZ_ty encA) (mixCtxS_ty encA) hm hg hγ
  have hrec := natRecU_ty inert_fn2Ty (by decide) (by decide) (fun _ => fn2Ty_ty)
    ((mixCtxZ_ty encA).weak0 (Γ := Γ)) ((mixCtxS_ty encA).weak0 (Γ := Γ)) hm
  have hbody : Tm env (nat :: nat :: fn2Ty :: nat :: Γ)
      (ifzT (.bvar 1) zero (ifzT (.bvar 0) zero
        (S (pair (ifzT (hdL (.bvar 0)) (ElT encA (erT encA (hdL (.bvar 1)) (tlL (.bvar 0)))) (erT encA (hdL (.bvar 1)) (tlL (.bvar 0))))
                 (.app (.app (.bvar 2) (tlL (.bvar 1))) (tlL (.bvar 0))))))) := by
    refine ifzTTy (by otype) Obj.zeroTy (ifzTTy (by otype) Obj.zeroTy ?_)
    have a1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType (nat :: nat :: fn2Ty :: nat :: Γ) (.bvar 2) fn2Ty)
      (by otype : Tm env (nat :: nat :: fn2Ty :: nat :: Γ) (tlL (.bvar 1)))
    rw [inert_fn1Ty.inst] at a1
    have a2 := HasType.app a1 (by otype : Tm env (nat :: nat :: fn2Ty :: nat :: Γ) (tlL (.bvar 0))); rw [nat_inst] at a2
    exact STy (app2Ty (fnTy _) a2 (by otype))
  have h2 := beta4_fn2 hbody hm hrec hg hγ
  simp only [ifzT_inst, zero_inst, S_inst_nr, pair_inst_nr, hdL_inst, tlL_inst,
    ElT_inst, erT_inst, VExpr.inst, instVar, natRecU_liftN inert_fn2Ty, (inert_mixCtxZ encA).liftN,
    (inert_mixCtxS encA).liftN, natRecU_inst inert_fn2Ty, (inert_mixCtxZ encA).inst,
    (inert_mixCtxS encA).inst, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
    VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at h2
  have hmid : Tm env Γ (.app (.app (.app (.app (mixCtxS encA) m) (natRecU u2 fn2Ty (mixCtxZ encA) (mixCtxS encA) m)) g) γ) := by
    have t1 := HasType.app ((mixCtxS_ty encA).weak0 (Γ := Γ)) hm
    rw [VExpr.inst, inert_fn2Ty.inst, inert_fn2Ty.inst] at t1
    have t2 := HasType.app t1 hrec
    rw [inert_fn2Ty.inst] at t2
    have t3 := HasType.app t2 hg
    rw [inert_fn1Ty.inst] at t3
    have t4 := HasType.app t3 hγ
    rwa [nat_inst] at t4
  exact Thm.trans (by otype) hmid (by otype) h1 h2

theorem mixCtxT_succ_zero {encA : Nat} {m γ : VExpr} (hm : Tm env Γ m) (hγ : Tm env Γ γ) :
    Thm env Γ (mixCtxT encA (S m) zero γ =ₒ zero) := by
  orw_ [mixCtxT_succ hm Obj.zeroTy hγ, ifzT_zero Obj.zeroTy (by otype)]

theorem mixCtxT_succ_cons {encA : Nat} {m T g k γ : VExpr}
    (hm : Tm env Γ m) (hT : Tm env Γ T) (hg : Tm env Γ g) (hk : Tm env Γ k) (hγ : Tm env Γ γ) :
    Thm env Γ (mixCtxT encA (S m) (S (pair T g)) (S (pair k γ)) =ₒ
      S (pair (ifzT k (ElT encA (erT encA T γ)) (erT encA T γ)) (mixCtxT encA m g γ))) := by
  orw_ [mixCtxT_succ hm (by otype) (by otype),
        ifzT_succ (by otype) Obj.zeroTy (by otype),
        ifzT_succ (by otype) Obj.zeroTy (by otype),
        hdL_cons hk hγ, hdL_cons hT hg, tlL_cons hk hγ, tlL_cons hT hg]

theorem mixCtxT_len (encA : Nat) :
    Thm env [] (∀ₒ g, ∀ₒ γ, mixCtxT encA (lenListT g) g γ =ₒ fCtxT encA g γ) := by
  refine Thm.sind (P := ∀ₒ γ, mixCtxT encA (lenListT (.bvar 1)) (.bvar 1) γ =ₒ fCtxT encA (.bvar 1) γ)
    (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c
  refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
  · ointro_c hg0
    orw_ [hg0, lenListT_zero, mixCtxT_zero Obj.zeroTy (by otype), erCtxT_zero (by otype), fCtxT_zero (by otype)]
  · ointro_c; ointro_c hgS
    refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
    · ointro_c hγ0
      olift_c hgS
      have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
      orw_ [hgp, hγ0, lenListT_cons (by otype) (by otype),
            mixCtxT_succ (by otype) (by otype) Obj.zeroTy,
            ifzT_succ (by otype) Obj.zeroTy (by otype), ifzT_zero Obj.zeroTy (by otype),
            fCtxT_unfold (by otype) Obj.zeroTy,
            ifzT_succ (by otype) Obj.zeroTy (by otype), ifzT_zero Obj.zeroTy (by otype)]
    · ointro_c; ointro_c hγS
      olift_c hgS; olift_c ih
      have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS
      have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hγS
      have hlt : Thm env Γc (snd (.bvar 3) <ₒ .bvar 6) := by
        orw_ [hgp]
        exact lt_succ_pair_right (by otype) (by otype)
      have s1 := Thm.allE ih (by otype : Tm env Γc (snd (.bvar 3))); onorm_c at s1
      have s2 := Thm.allE (s1.mp hlt) (by otype : Tm env Γc (snd (.bvar 1))); onorm_c at s2
      orw_ [hgp, hγp, lenListT_cons (by otype) (by otype),
            mixCtxT_succ_cons (by otype) (by otype) (by otype) (by otype) (by otype),
            fCtxT_cons (by otype) (by otype) (by otype) (by otype), s2]

/-! ### `FLevelOKT`, `lookT_erCtxT`, `lookT_fCtxT` -/

/-- Object-level `FLevelOK g γ`: `lenListT g = lenListT γ` and every binding `(i, T)` in `g`
satisfies `S (nthLvlT i γ) = flevelT T γ`. -/
def FLevelOKT (g γ : VExpr) : VExpr :=
  lenListT g =ₒ lenListT γ ∧ₒ
  ∀ₒ i, ∀ₒ T, lookT g.lift.lift i =ₒ S T →ₒ S (nthLvlT i γ.lift.lift) =ₒ flevelT T γ.lift.lift

@[obj_simp] theorem FLevelOKT_liftN {g γ : VExpr} {n k : Nat} :
    (FLevelOKT g γ).liftN n k = FLevelOKT (g.liftN n k) (γ.liftN n k) := by
  simp only [FLevelOKT, conj_liftN, EqN_liftN, lenListT_liftN, all_liftN_nr, imp_liftN,
    lookT_liftN, S_liftN_nr, nthLvlT_liftN, flevelT_liftN, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, show 1 < k + 1 + 1 by omega, ite_true]

@[obj_simp] theorem FLevelOKT_inst {g γ x : VExpr} {k : Nat} :
    (FLevelOKT g γ).inst x k = FLevelOKT (g.inst x k) (γ.inst x k) := by
  simp only [FLevelOKT, conj_inst, EqN_inst, lenListT_inst, all_inst_nr, imp_inst,
    lookT_inst, S_inst_nr, nthLvlT_inst, flevelT_inst, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, show 1 < k + 1 + 1 by omega, ite_true]

theorem FLevelOKTTy {g γ : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    env.HasType Γ (FLevelOKT g γ) (.sort .zero) := by
  unfold FLevelOKT; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine FLevelOKTTy ?_ ?_) <;> otype))

theorem FLevelOKT_zero : Thm env Γ (FLevelOKT zero zero) := by
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · orw_ [lenListT_zero]
  · ointro_c; ointro_c; ointro_c hlk
    orw_ [lookT_zero (by otype)] at hlk
    exact Thm.exfalso ((succ_ne_zero (by otype : Tm env _ (.bvar 1))).mp (Thm.symm Obj.zeroTy (by otype) hlk)) (by otype)

theorem FLevelOKT_cons {g γ D : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) (hD : Tm env Γ D)
    (hok : Thm env Γ (FLevelOKT g γ)) (hD1 : Thm env Γ (lit 1 ≤ₒ flevelT D γ)) :
    Thm env Γ (FLevelOKT (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))) := by
  have hlen := Thm.conjE1 (by otype) (by otype) hok
  have hall := Thm.conjE2 (by otype) (by otype) hok
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · orw_ [lenListT_cons hD hg, lenListT_cons (by otype) hγ, hlen]
  · ointro_c; ointro_c; ointro_c hlk
    -- ctx: 0: hlk, 1: T, 2: i
    refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
    · ointro_c hi0
      olift_c hlk; olift_c hD1
      orw_ [hi0, lookT_cons_zero (by otype) (by otype)] at hlk
      have hTeq := (succ_inj (by otype) (by otype)).mp hlk
      have hpos : Thm env _ (zero <ₒ flevelT D.lift.lift.lift.lift γ.lift.lift.lift.lift) := hD1
      orw_ [hi0, ← hTeq, nthLvlT_zero_cons (by otype) (by otype),
            flevelT_lift1_zero (by otype) (by otype) (by otype),
            succ_sub_one_of_pos (by otype : Tm env _ (flevelT D.lift.lift.lift.lift γ.lift.lift.lift.lift)) hpos]
    · ointro_c; ointro_c hiS
      olift_c hlk; olift_c hall
      orw_ [hiS] at hlk
      refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
      · ointro_c hv0
        olift_c hlk
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hv0
        have hD6 : Tm env Γc (D.lift.lift.lift.lift.lift.lift) :=
          weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hD)))))
        have hz := lookT_cons_succ_zero hD6 (by otype) (by otype) hv0
        have hbot := (succ_ne_zero (by otype : Tm env Γc (.bvar 4))).mp
          (Thm.trans (by otype) (by otype) Obj.zeroTy (Thm.symm (by otype) (by otype) hlk) hz)
        exact Thm.exfalso hbot (by otype)
      · ointro_c; ointro_c hvS
        olift_c hlk; olift_c hall; olift_c hiS
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hvS
        have hD7 : Tm env Γc D.lift.lift.lift.lift.lift.lift.lift :=
          weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hD))))))
        have hcs := lookT_cons_succ_succ hD7 (by otype) (by otype) (by otype) hvS
        have hTeq := (succ_inj (by otype) (by otype)).mp (otrans (osymm hcs) hlk)
        have s := Thm.allE (Thm.allE hall (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 1)); onorm_c at s
        orw_ [hiS, ← hTeq, nthLvlT_succ_cons (by otype) (by otype) (by otype),
              flevelT_lift1_zero (by otype) (by otype) (by otype), s.mp hvS]

theorem lookT_erCtxT {A : VExpr} (hAc : A.ClosedN 0) :
    Thm env [] (∀ₒ i, ∀ₒ g, ∀ₒ γ, ∀ₒ T,
      lenListT g =ₒ lenListT γ →ₒ lookT g i =ₒ S T →ₒ
      lookT (erCtxT (encExpr A) g γ) i =ₒ S (ifzT (nthLvlT i γ) trueST (erT (encExpr A) T γ))) := by
  refine Thm.ind (P := ∀ₒ g, ∀ₒ γ, ∀ₒ T,
      lenListT g =ₒ lenListT γ →ₒ lookT g (.bvar 3) =ₒ S T →ₒ
      lookT (erCtxT (encExpr A) g γ) (.bvar 3) =ₒ S (ifzT (nthLvlT (.bvar 3) γ) trueST (erT (encExpr A) T γ)))
    (by otype) ?_ ?_
  · -- i = 0
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c hlen; ointro_c hlk
    olift_c hlen
    refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
    · ointro_c hg0
      have hlk1 := hlk.weak (A := .bvar 4 =ₒ zero); onorm_c at hlk1
      orw_ [hg0, lookT_zero Obj.zeroTy] at hlk1
      exact Thm.exfalso ((succ_ne_zero (by otype : Tm env _ (.bvar 3))).mp (Thm.symm Obj.zeroTy (by otype) hlk1)) (by otype)
    · ointro_c; ointro_c hgS
      have hlen2 := (hlen.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hlen2
      have hlk2 := (hlk.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hlk2
      refine cases_zero_succ (by otype : Tm env _ (.bvar 5)) (by otype) ?_ ?_
      · ointro_c hγ0
        have hlen3 := hlen2.weak (A := .bvar 5 =ₒ zero); onorm_c at hlen3
        have hgS3 := hgS.weak (A := .bvar 5 =ₒ zero); onorm_c at hgS3
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS3
        orw_ [hgp, hγ0, lenListT_cons (by otype) (by otype), lenListT_zero] at hlen3
        exact Thm.exfalso ((succ_ne_zero (by otype)).mp hlen3) (by otype)
      · ointro_c; ointro_c hγS
        have hlk4 := (hlk2.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at hlk4
        have hgS4 := (hgS.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at hgS4
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS4
        have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
        orw_ [hgp, lookT_cons_zero (by otype) (by otype)] at hlk4
        have hTeq := (succ_inj (by otype) (by otype)).mp hlk4
        orw_ [hgp, hγp, ← hTeq, erCtxT_cons (by otype) (by otype) (by otype) (by otype),
              lookT_cons_zero (by otype) (by otype), nthLvlT_zero_cons (by otype) (by otype),
              liftT_ifzT (litTy 1) (by otype) trueSTTy (by otype) Obj.zeroTy,
              liftT_trueST (litTy 1) Obj.zeroTy, erT_lift1_zero hAc (by otype) (by otype) (by otype)]
  · -- i = S i'
    onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hlen; ointro_c hlk
    olift_c hlen
    refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
    · ointro_c hg0
      have hlk1 := hlk.weak (A := .bvar 4 =ₒ zero); onorm_c at hlk1
      orw_ [hg0, lookT_zero (by otype)] at hlk1
      exact Thm.exfalso ((succ_ne_zero (by otype : Tm env _ (.bvar 3))).mp (Thm.symm Obj.zeroTy (by otype) hlk1)) (by otype)
    · ointro_c; ointro_c hgS
      have hlen2 := (hlen.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hlen2
      have hlk2 := (hlk.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hlk2
      have ih2 := (((((ih.weak (A := nat)).weak (A := nat)).weak (A := nat)).weak (A := lenListT (.bvar 2) =ₒ lenListT (.bvar 1))).weak (A := lookT (.bvar 3) (S (.bvar 5)) =ₒ S (.bvar 1))).weak (A := nat)
      have ih2' := ih2.weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at ih2'
      refine cases_zero_succ (by otype : Tm env _ (.bvar 5)) (by otype) ?_ ?_
      · ointro_c hγ0
        have hlen3 := hlen2.weak (A := .bvar 5 =ₒ zero); onorm_c at hlen3
        have hgS3 := hgS.weak (A := .bvar 5 =ₒ zero); onorm_c at hgS3
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS3
        orw_ [hgp, hγ0, lenListT_cons (by otype) (by otype), lenListT_zero] at hlen3
        exact Thm.exfalso ((succ_ne_zero (by otype)).mp hlen3) (by otype)
      · ointro_c; ointro_c hγS
        have hlen4 := (hlen2.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at hlen4
        have hlk4 := (hlk2.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at hlk4
        have hgS4 := (hgS.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at hgS4
        have ih4 := (ih2'.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at ih4
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS4
        have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
        orw_ [hgp, hγp, lenListT_cons (by otype) (by otype), lenListT_cons (by otype) (by otype)] at hlen4
        have hlen_t := (succ_inj (by otype) (by otype)).mp hlen4
        orw_ [hgp] at hlk4
        refine cases_zero_succ (by otype : Tm env _ (lookT (snd (.bvar 3)) (.bvar 10))) (by otype) ?_ ?_
        · ointro_c hv0
          have hlk5 := hlk4.weak (A := lookT (snd (.bvar 3)) (.bvar 10) =ₒ zero); onorm_c at hlk5
          have hz := lookT_cons_succ_zero (by otype : Tm env _ (fst (.bvar 4))) (by otype) (by otype) hv0
          have hbot := (succ_ne_zero (by otype : Tm env _ (.bvar 7))).mp
            (Thm.trans (by otype) (by otype) Obj.zeroTy (Thm.symm (by otype) (by otype) hlk5) hz)
          exact Thm.exfalso hbot (by otype)
        · ointro_c; ointro_c hvS
          have hlk6 := (hlk4.weak (A := nat)).weak (A := lookT (snd (.bvar 4)) (.bvar 11) =ₒ S (.bvar 0)); onorm_c at hlk6
          have hlen_t6 := (hlen_t.weak (A := nat)).weak (A := lookT (snd (.bvar 4)) (.bvar 11) =ₒ S (.bvar 0)); onorm_c at hlen_t6
          have ih6 := (ih4.weak (A := nat)).weak (A := lookT (snd (.bvar 4)) (.bvar 11) =ₒ S (.bvar 0)); onorm_c at ih6
          have hgp6 := (hgp.weak (A := nat)).weak (A := lookT (snd (.bvar 4)) (.bvar 11) =ₒ S (.bvar 0)); onorm_c at hgp6
          have hγp6 := (hγp.weak (A := nat)).weak (A := lookT (snd (.bvar 4)) (.bvar 11) =ₒ S (.bvar 0)); onorm_c at hγp6
          have hcs := lookT_cons_succ_succ (by otype : Tm env _ (fst (.bvar 5))) (by otype) (by otype) (by otype) hvS
          have hTeq := (succ_inj (by otype) (by otype)).mp
            (Thm.trans (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) hcs) hlk6)
          have s := Thm.allE (Thm.allE (Thm.allE ih6 (by otype : Tm env _ (snd (.bvar 5)))) (by otype : Tm env _ (snd (.bvar 3)))) (by otype : Tm env _ (.bvar 1))
          onorm_c at s
          have hprev := (s.mp hlen_t6).mp hvS
          have hcs_er := lookT_cons_succ_succ (by otype : Tm env _ (ifzT (fst (.bvar 3)) trueST (erT (encExpr A) (fst (.bvar 5)) (snd (.bvar 3))))) (by otype) (by otype) (by otype) hprev
          orw_ [hgp6, hγp6, ← hTeq, erCtxT_cons (by otype) (by otype) (by otype) (by otype),
                hcs_er, nthLvlT_succ_cons (by otype) (by otype) (by otype),
                liftT_ifzT (litTy 1) (by otype) trueSTTy (by otype) Obj.zeroTy,
                liftT_trueST (litTy 1) Obj.zeroTy, erT_lift1_zero hAc (by otype) (by otype) (by otype)]

theorem lookT_fCtxT {A : VExpr} (hAc : A.ClosedN 0) :
    Thm env [] (∀ₒ i, ∀ₒ g, ∀ₒ γ, ∀ₒ T,
      lenListT g =ₒ lenListT γ →ₒ lookT g i =ₒ S T →ₒ
      lookT (fCtxT (encExpr A) g γ) i =ₒ S (ifzT (nthLvlT i γ) (ElT (encExpr A) (erT (encExpr A) T γ)) (erT (encExpr A) T γ))) := by
  refine Thm.ind (P := ∀ₒ g, ∀ₒ γ, ∀ₒ T,
      lenListT g =ₒ lenListT γ →ₒ lookT g (.bvar 3) =ₒ S T →ₒ
      lookT (fCtxT (encExpr A) g γ) (.bvar 3) =ₒ S (ifzT (nthLvlT (.bvar 3) γ) (ElT (encExpr A) (erT (encExpr A) T γ)) (erT (encExpr A) T γ)))
    (by otype) ?_ ?_
  · -- i = 0
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c hlen; ointro_c hlk
    olift_c hlen
    refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
    · ointro_c hg0
      have hlk1 := hlk.weak (A := .bvar 4 =ₒ zero); onorm_c at hlk1
      orw_ [hg0, lookT_zero Obj.zeroTy] at hlk1
      exact Thm.exfalso ((succ_ne_zero (by otype : Tm env _ (.bvar 3))).mp (Thm.symm Obj.zeroTy (by otype) hlk1)) (by otype)
    · ointro_c; ointro_c hgS
      have hlen2 := (hlen.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hlen2
      have hlk2 := (hlk.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hlk2
      refine cases_zero_succ (by otype : Tm env _ (.bvar 5)) (by otype) ?_ ?_
      · ointro_c hγ0
        have hlen3 := hlen2.weak (A := .bvar 5 =ₒ zero); onorm_c at hlen3
        have hgS3 := hgS.weak (A := .bvar 5 =ₒ zero); onorm_c at hgS3
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS3
        orw_ [hgp, hγ0, lenListT_cons (by otype) (by otype), lenListT_zero] at hlen3
        exact Thm.exfalso ((succ_ne_zero (by otype)).mp hlen3) (by otype)
      · ointro_c; ointro_c hγS
        have hlk4 := (hlk2.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at hlk4
        have hgS4 := (hgS.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at hgS4
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS4
        have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
        orw_ [hgp, lookT_cons_zero (by otype) (by otype)] at hlk4
        have hTeq := (succ_inj (by otype) (by otype)).mp hlk4
        orw_ [hgp, hγp, ← hTeq, fCtxT_cons (by otype) (by otype) (by otype) (by otype),
              lookT_cons_zero (by otype) (by otype), nthLvlT_zero_cons (by otype) (by otype),
              liftT_ifzT (litTy 1) (by otype) (by otype) (by otype) Obj.zeroTy,
              liftT_ElT hAc (litTy 1) (by otype) Obj.zeroTy, erT_lift1_zero hAc (by otype) (by otype) (by otype)]
  · -- i = S i'
    onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hlen; ointro_c hlk
    olift_c hlen
    refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
    · ointro_c hg0
      have hlk1 := hlk.weak (A := .bvar 4 =ₒ zero); onorm_c at hlk1
      orw_ [hg0, lookT_zero (by otype)] at hlk1
      exact Thm.exfalso ((succ_ne_zero (by otype : Tm env _ (.bvar 3))).mp (Thm.symm Obj.zeroTy (by otype) hlk1)) (by otype)
    · ointro_c; ointro_c hgS
      have hlen2 := (hlen.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hlen2
      have hlk2 := (hlk.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hlk2
      have ih2 := (((((ih.weak (A := nat)).weak (A := nat)).weak (A := nat)).weak (A := lenListT (.bvar 2) =ₒ lenListT (.bvar 1))).weak (A := lookT (.bvar 3) (S (.bvar 5)) =ₒ S (.bvar 1))).weak (A := nat)
      have ih2' := ih2.weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at ih2'
      refine cases_zero_succ (by otype : Tm env _ (.bvar 5)) (by otype) ?_ ?_
      · ointro_c hγ0
        have hlen3 := hlen2.weak (A := .bvar 5 =ₒ zero); onorm_c at hlen3
        have hgS3 := hgS.weak (A := .bvar 5 =ₒ zero); onorm_c at hgS3
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS3
        orw_ [hgp, hγ0, lenListT_cons (by otype) (by otype), lenListT_zero] at hlen3
        exact Thm.exfalso ((succ_ne_zero (by otype)).mp hlen3) (by otype)
      · ointro_c; ointro_c hγS
        have hlen4 := (hlen2.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at hlen4
        have hlk4 := (hlk2.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at hlk4
        have hgS4 := (hgS.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at hgS4
        have ih4 := (ih2'.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at ih4
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS4
        have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
        orw_ [hgp, hγp, lenListT_cons (by otype) (by otype), lenListT_cons (by otype) (by otype)] at hlen4
        have hlen_t := (succ_inj (by otype) (by otype)).mp hlen4
        orw_ [hgp] at hlk4
        refine cases_zero_succ (by otype : Tm env _ (lookT (snd (.bvar 3)) (.bvar 10))) (by otype) ?_ ?_
        · ointro_c hv0
          have hlk5 := hlk4.weak (A := lookT (snd (.bvar 3)) (.bvar 10) =ₒ zero); onorm_c at hlk5
          have hz := lookT_cons_succ_zero (by otype : Tm env _ (fst (.bvar 4))) (by otype) (by otype) hv0
          have hbot := (succ_ne_zero (by otype : Tm env _ (.bvar 7))).mp
            (Thm.trans (by otype) (by otype) Obj.zeroTy (Thm.symm (by otype) (by otype) hlk5) hz)
          exact Thm.exfalso hbot (by otype)
        · ointro_c; ointro_c hvS
          have hlk6 := (hlk4.weak (A := nat)).weak (A := lookT (snd (.bvar 4)) (.bvar 11) =ₒ S (.bvar 0)); onorm_c at hlk6
          have hlen_t6 := (hlen_t.weak (A := nat)).weak (A := lookT (snd (.bvar 4)) (.bvar 11) =ₒ S (.bvar 0)); onorm_c at hlen_t6
          have ih6 := (ih4.weak (A := nat)).weak (A := lookT (snd (.bvar 4)) (.bvar 11) =ₒ S (.bvar 0)); onorm_c at ih6
          have hgp6 := (hgp.weak (A := nat)).weak (A := lookT (snd (.bvar 4)) (.bvar 11) =ₒ S (.bvar 0)); onorm_c at hgp6
          have hγp6 := (hγp.weak (A := nat)).weak (A := lookT (snd (.bvar 4)) (.bvar 11) =ₒ S (.bvar 0)); onorm_c at hγp6
          have hcs := lookT_cons_succ_succ (by otype : Tm env _ (fst (.bvar 5))) (by otype) (by otype) (by otype) hvS
          have hTeq := (succ_inj (by otype) (by otype)).mp
            (Thm.trans (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) hcs) hlk6)
          have s := Thm.allE (Thm.allE (Thm.allE ih6 (by otype : Tm env _ (snd (.bvar 5)))) (by otype : Tm env _ (snd (.bvar 3)))) (by otype : Tm env _ (.bvar 1))
          onorm_c at s
          have hprev := (s.mp hlen_t6).mp hvS
          have hcs_f := lookT_cons_succ_succ (by otype : Tm env _ (ifzT (fst (.bvar 3)) (ElT (encExpr A) (erT (encExpr A) (fst (.bvar 5)) (snd (.bvar 3)))) (erT (encExpr A) (fst (.bvar 5)) (snd (.bvar 3))))) (by otype) (by otype) (by otype) hprev
          orw_ [hgp6, hγp6, ← hTeq, fCtxT_cons (by otype) (by otype) (by otype) (by otype),
                hcs_f, nthLvlT_succ_cons (by otype) (by otype) (by otype),
                liftT_ifzT (litTy 1) (by otype) (by otype) (by otype) Obj.zeroTy,
                liftT_ElT hAc (litTy 1) (by otype) Obj.zeroTy, erT_lift1_zero hAc (by otype) (by otype) (by otype)]

/-! ### Transport `BDeriv.erCtx_to_fCtx` via `mixCtxT`, `BDeriv.inst1`, and `BDeriv.weak1` -/

private theorem trueI_bdefeq_empty : BDefEq natEnv [] trueI trueI trueS := by
  have h0 : BDefEq natEnv [.sort .zero] (.bvar 0) (.bvar 0) (.sort .zero) := .bvar .zero
  have h1 : BDefEq natEnv [.bvar 0, .sort .zero] (.bvar 0) (.bvar 0) (.bvar 1) := .bvar .zero
  exact .lamDF (.sortDF (l := .zero) (l' := .zero) trivial trivial rfl rfl) (.lamDF h0 h1)

theorem BDeriv_trueI {g : VExpr} (hg : Tm env Γ g) :
    Thm env Γ (BDeriv natT g trueIT trueIT trueST) :=
  BDeriv.of_closed (by simp [trueI, VExpr.ClosedN]) (by simp [trueI, VExpr.ClosedN])
    (by simp [trueS, VExpr.ClosedN]) trueI_bdefeq_empty hg

/-- Step lemma for `mixCtxT`: if `nthLvlT m γ ≠ 0`, `mixCtxT (S m)` equals `mixCtxT m`. -/
theorem mixCtxT_step_pos (encA : Nat) :
    Thm env [] (∀ₒ m, ∀ₒ g, ∀ₒ γ, ∀ₒ k,
      nthLvlT m γ =ₒ S k →ₒ mixCtxT encA (S m) g γ =ₒ mixCtxT encA m g γ) := by
  refine Thm.ind (P := ∀ₒ g, ∀ₒ γ, ∀ₒ k,
      nthLvlT (.bvar 3) γ =ₒ S k →ₒ mixCtxT encA (S (.bvar 3)) g γ =ₒ mixCtxT encA (.bvar 3) g γ)
    (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c hk
    refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
    · ointro_c hg0
      orw_ [hg0, mixCtxT_succ_zero Obj.zeroTy (by otype), mixCtxT_zero Obj.zeroTy (by otype), erCtxT_zero (by otype)]
    · ointro_c; ointro_c hgS
      have hk2 := (hk.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)); onorm_c at hk2
      refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
      · ointro_c hγ0
        have hk3 := hk2.weak (A := .bvar 4 =ₒ zero); onorm_c at hk3
        orw_ [hγ0, nthLvlT_zero_zero] at hk3
        exact Thm.exfalso ((succ_ne_zero (by otype)).mp (Thm.symm Obj.zeroTy (by otype) hk3)) (by otype)
      · ointro_c; ointro_c hγS
        have hk4 := (hk2.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hk4
        have hgS4 := (hgS.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hgS4
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS4
        have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
        orw_ [hγp, nthLvlT_zero_cons (by otype) (by otype)] at hk4
        orw_ [hgp, hγp, mixCtxT_succ_cons Obj.zeroTy (by otype) (by otype) (by otype) (by otype),
              mixCtxT_zero (by otype) (by otype), mixCtxT_zero (by otype) (by otype),
              erCtxT_cons (by otype) (by otype) (by otype) (by otype),
              ifzT_eq_succ (by otype) (by otype) (by otype) (by otype) hk4,
              ifzT_eq_succ (by otype) (by otype) trueSTTy (by otype) hk4]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hk
    refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
    · ointro_c hg0
      orw_ [hg0, mixCtxT_succ_zero (by otype) (by otype), mixCtxT_succ_zero (by otype) (by otype)]
    · ointro_c; ointro_c hgS
      have hk2 := (hk.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)); onorm_c at hk2
      have ih2 := (((((ih.weak (A := nat)).weak (A := nat)).weak (A := nat)).weak (A := nthLvlT (S (.bvar 4)) (.bvar 1) =ₒ S (.bvar 0))).weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0))
      onorm_c at ih2
      refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
      · ointro_c hγ0
        have hk3 := hk2.weak (A := .bvar 4 =ₒ zero); onorm_c at hk3
        orw_ [hγ0, nthLvlT_succ_zero (by otype)] at hk3
        exact Thm.exfalso ((succ_ne_zero (by otype)).mp (Thm.symm Obj.zeroTy (by otype) hk3)) (by otype)
      · ointro_c; ointro_c hγS
        have hk4 := (hk2.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hk4
        have hgS4 := (hgS.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hgS4
        have ih4 := (ih2.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at ih4
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS4
        have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
        orw_ [hγp, nthLvlT_succ_cons (by otype) (by otype) (by otype)] at hk4
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hγS
        have s := Thm.allE (Thm.allE (Thm.allE ih4 (by otype : Tm env Γc (snd (.bvar 3)))) (by otype : Tm env Γc (snd (.bvar 1)))) (by otype : Tm env Γc (.bvar 5))
        onorm_c at s
        have hmc1 := mixCtxT_succ_cons (encA := encA) (by otype : Tm env Γc (S (.bvar 9))) (by otype : Tm env Γc (fst (.bvar 3))) (by otype : Tm env Γc (snd (.bvar 3))) (by otype : Tm env Γc (fst (.bvar 1))) (by otype : Tm env Γc (snd (.bvar 1)))
        have hmc2 := mixCtxT_succ_cons (encA := encA) (by otype : Tm env Γc (.bvar 9)) (by otype : Tm env Γc (fst (.bvar 3))) (by otype : Tm env Γc (snd (.bvar 3))) (by otype : Tm env Γc (fst (.bvar 1))) (by otype : Tm env Γc (snd (.bvar 1)))
        orw_ [hgp, hγp, hmc1, hmc2, s.mp hk4]

/-- Step lemma for `mixCtxT`: if `m < lenListT g = lenListT γ` and `nthLvlT m γ = 0`,
then slot `m` of `mixCtxT m g γ` is `trueST`, and deleting slot `m` with `trueIT` then
reinserting `D_m := ElT (erT (hdL (dropLvlT m g)) (tlL (dropLvlT m γ)))` yields `mixCtxT (S m) g γ`! -/
theorem mixCtxT_step_zero {A : VExpr} (hAc : A.ClosedN 0) :
    Thm env [] (∀ₒ m, ∀ₒ g, ∀ₒ γ,
      lenListT g =ₒ lenListT γ →ₒ m <ₒ lenListT g →ₒ nthLvlT m γ =ₒ zero →ₒ
      lookT (mixCtxT (encExpr A) m g γ) m =ₒ S trueST ∧ₒ
      insCtxT (ElT (encExpr A) (erT (encExpr A) (hdL (dropLvlT m g)) (tlL (dropLvlT m γ))))
        (delCtxT trueIT (mixCtxT (encExpr A) m g γ) m) m =ₒ mixCtxT (encExpr A) (S m) g γ) := by
  refine Thm.ind (P := ∀ₒ g, ∀ₒ γ,
      lenListT g =ₒ lenListT γ →ₒ (.bvar 2) <ₒ lenListT g →ₒ nthLvlT (.bvar 2) γ =ₒ zero →ₒ
      lookT (mixCtxT (encExpr A) (.bvar 2) g γ) (.bvar 2) =ₒ S trueST ∧ₒ
      insCtxT (ElT (encExpr A) (erT (encExpr A) (hdL (dropLvlT (.bvar 2) g)) (tlL (dropLvlT (.bvar 2) γ))))
        (delCtxT trueIT (mixCtxT (encExpr A) (.bvar 2) g γ) (.bvar 2)) (.bvar 2) =ₒ mixCtxT (encExpr A) (S (.bvar 2)) g γ)
    (by otype) ?_ ?_
  · -- m = 0
    onorm_c; ointro_c; ointro_c; ointro_c hlen; ointro_c hlt; ointro_c h0
    olift_c hlen; olift_c hlt
    refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
    · ointro_c hg0
      have hlt1 := hlt.weak (A := .bvar 4 =ₒ zero); onorm_c at hlt1
      orw_ [hg0, lenListT_zero] at hlt1
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hlt1) (by otype)
    · ointro_c; ointro_c hgS
      have hlen2 := (hlen.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hlen2
      have h02 := (h0.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at h02
      refine cases_zero_succ (by otype : Tm env _ (.bvar 5)) (by otype) ?_ ?_
      · ointro_c hγ0
        have hlen3 := hlen2.weak (A := .bvar 5 =ₒ zero); onorm_c at hlen3
        have hgS3 := hgS.weak (A := .bvar 5 =ₒ zero); onorm_c at hgS3
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS3
        orw_ [hgp, hγ0, lenListT_cons (by otype : Tm env _ (fst (.bvar 2))) (by otype : Tm env _ (snd (.bvar 2))), lenListT_zero] at hlen3
        exact Thm.exfalso ((succ_ne_zero (by otype)).mp hlen3) (by otype)
      · ointro_c; ointro_c hγS
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hγS
        have h04 := (h02.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at h04
        have hgS4 := (hgS.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at hgS4
        have hf3 : Tm env Γc (fst (.bvar 3)) := by otype
        have hs3 : Tm env Γc (snd (.bvar 3)) := by otype
        have hf1 : Tm env Γc (fst (.bvar 1)) := by otype
        have hs1 : Tm env Γc (snd (.bvar 1)) := by otype
        have hgp := eq_succ_pair_of_eq_succ (by otype : Tm env Γc (.bvar 8)) (by otype : Tm env Γc (.bvar 3)) hgS4
        have hγp := eq_succ_pair_of_eq_succ (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 1)) hγS
        orw_ [hγp, nthLvlT_zero_cons hf1 hs1] at h04
        have her : Tm env Γc (erT (encExpr A) (fst (.bvar 3)) (snd (.bvar 1))) := by otype
        have hel : Tm env Γc (ElT (encExpr A) (erT (encExpr A) (fst (.bvar 3)) (snd (.bvar 1)))) := by otype
        have herC : Tm env Γc (erCtxT (encExpr A) (snd (.bvar 3)) (snd (.bvar 1))) := by otype
        have hgP : Tm env Γc (S (pair (fst (.bvar 3)) (snd (.bvar 3)))) := by otype
        have hγP : Tm env Γc (S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by otype
        have hmix0 := mixCtxT_zero (encA := encExpr A) hgP hγP
        have herCons := erCtxT_cons (encA := encExpr A) hf3 hs3 hf1 hs1
        have hifzT := ifzT_eq_zero hf1 trueSTTy her h04
        refine Thm.conjI (by otype) (by otype) ?_ ?_
        · orw_ [hgp, hγp, hmix0, herCons, hifzT,
                lookT_cons_zero trueSTTy herC, liftT_trueST (litTy 1) Obj.zeroTy]
        · have hmix1 := mixCtxT_succ_cons (encA := encExpr A) Obj.zeroTy hf3 hs3 hf1 hs1
          have hifzE := ifzT_eq_zero hf1 hel her h04
          have hmix0s := mixCtxT_zero (encA := encExpr A) hs3 hs1
          orw_ [hgp, hγp, hmix0, herCons, hifzT,
                delCtxT_cons_zero trueITTy trueSTTy herC,
                dropLvlT_zero hgP, dropLvlT_zero hγP,
                hdL_cons hf3 hs3, tlL_cons hf1 hs1,
                insCtxT_zero hel herC,
                hmix1, hifzE, hmix0s]
  · -- m = S m'
    onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c hlen; ointro_c hlt; ointro_c h0
    olift_c hlen; olift_c hlt
    refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
    · ointro_c hg0
      have hlt1 := hlt.weak (A := .bvar 4 =ₒ zero); onorm_c at hlt1
      orw_ [hg0, lenListT_zero] at hlt1
      exact Thm.exfalso (not_lt_zero (by otype) hlt1) (by otype)
    · ointro_c; ointro_c hgS
      have hlen2 := (hlen.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hlen2
      have hlt2 := (hlt.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hlt2
      have h02 := (h0.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at h02
      have ih2 := ((((((ih.weak (A := nat)).weak (A := nat)).weak (A := lenListT (.bvar 1) =ₒ lenListT (.bvar 0))).weak (A := S (.bvar 4) <ₒ lenListT (.bvar 2))).weak (A := nthLvlT (S (.bvar 5)) (.bvar 2) =ₒ zero)).weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0))
      onorm_c at ih2
      refine cases_zero_succ (by otype : Tm env _ (.bvar 5)) (by otype) ?_ ?_
      · ointro_c hγ0
        have hlen3 := hlen2.weak (A := .bvar 5 =ₒ zero); onorm_c at hlen3
        have hgS3 := hgS.weak (A := .bvar 5 =ₒ zero); onorm_c at hgS3
        have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hgS3
        orw_ [hgp, hγ0, lenListT_cons (by otype : Tm env _ (fst (.bvar 2))) (by otype : Tm env _ (snd (.bvar 2))), lenListT_zero] at hlen3
        exact Thm.exfalso ((succ_ne_zero (by otype)).mp hlen3) (by otype)
      · ointro_c; ointro_c hγS
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hγS
        have hlen4 := (hlen2.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at hlen4
        have hlt4 := (hlt2.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at hlt4
        have h04 := (h02.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at h04
        have hgS4 := (hgS.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at hgS4
        have ih4 := (ih2.weak (A := nat)).weak (A := .bvar 6 =ₒ S (.bvar 0)); onorm_c at ih4
        have hm10 : Tm env Γc (.bvar 10) := by otype
        have hf3 : Tm env Γc (fst (.bvar 3)) := by otype
        have hs3 : Tm env Γc (snd (.bvar 3)) := by otype
        have hf1 : Tm env Γc (fst (.bvar 1)) := by otype
        have hs1 : Tm env Γc (snd (.bvar 1)) := by otype
        have hgp := eq_succ_pair_of_eq_succ (by otype : Tm env Γc (.bvar 8)) (by otype : Tm env Γc (.bvar 3)) hgS4
        have hγp := eq_succ_pair_of_eq_succ (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 1)) hγS
        orw_ [hgp, hγp, lenListT_cons hf3 hs3, lenListT_cons hf1 hs1] at hlen4
        have hlen_t := (succ_inj (by otype) (by otype)).mp hlen4
        orw_ [hgp, lenListT_cons hf3 hs3] at hlt4
        have hlt_t := le_of_succ_le_succ (by otype) (by otype) hlt4
        orw_ [hγp, nthLvlT_succ_cons hm10 hf1 hs1] at h04
        have s := Thm.allE (Thm.allE ih4 hs3) hs1
        onorm_c at s
        have hprev := ((s.mp hlen_t).mp hlt_t).mp h04
        have hprev1 := Thm.conjE1 (by otype) (by otype) hprev
        have hprev2 := Thm.conjE2 (by otype) (by otype) hprev
        have her : Tm env Γc (erT (encExpr A) (fst (.bvar 3)) (snd (.bvar 1))) := by otype
        have hel : Tm env Γc (ElT (encExpr A) (erT (encExpr A) (fst (.bvar 3)) (snd (.bvar 1)))) := by otype
        have hfix_er : Thm env Γc
            (liftT (lit 1) (instT (erT (encExpr A) (fst (.bvar 3)) (snd (.bvar 1))) trueIT (.bvar 10)) (.bvar 10) =ₒ
              erT (encExpr A) (fst (.bvar 3)) (snd (.bvar 1))) := by
          have h := (erT_lift1_inst_zero (env := env) hAc).weak0 (Γ := Γc)
          have se := Thm.allE (Thm.allE (Thm.allE (Thm.allE h hf3) trueITTy) hm10) hs1
          onorm_c at se; exact se.mp h04
        have hfix_hd : Thm env Γc
            (liftT (lit 1) (instT (ifzT (fst (.bvar 1)) (ElT (encExpr A) (erT (encExpr A) (fst (.bvar 3)) (snd (.bvar 1))))
                (erT (encExpr A) (fst (.bvar 3)) (snd (.bvar 1)))) trueIT (.bvar 10)) (.bvar 10) =ₒ
              ifzT (fst (.bvar 1)) (ElT (encExpr A) (erT (encExpr A) (fst (.bvar 3)) (snd (.bvar 1))))
                (erT (encExpr A) (fst (.bvar 3)) (snd (.bvar 1)))) := by
          have hinstE : Tm env Γc (instT (erT (encExpr A) (fst (.bvar 3)) (snd (.bvar 1))) trueIT (.bvar 10)) := by otype
          have hinstEl : Tm env Γc (ElT (encExpr A) (instT (erT (encExpr A) (fst (.bvar 3)) (snd (.bvar 1))) trueIT (.bvar 10))) := by otype
          orw_ [instT_ifzT hf1 hel her trueITTy hm10,
                instT_ElT hAc her trueITTy hm10,
                liftT_ifzT (litTy 1) hf1 hinstEl hinstE hm10,
                liftT_ElT hAc (litTy 1) hinstE hm10, hfix_er]
        have hhdE : Tm env Γc (ifzT (fst (.bvar 1)) (ElT (encExpr A) (erT (encExpr A) (fst (.bvar 3)) (snd (.bvar 1)))) (erT (encExpr A) (fst (.bvar 3)) (snd (.bvar 1)))) := by otype
        have hmx : Tm env Γc (mixCtxT (encExpr A) (.bvar 10) (snd (.bvar 3)) (snd (.bvar 1))) := by otype
        have hm1 := mixCtxT_succ_cons (encA := encExpr A) hm10 hf3 hs3 hf1 hs1
        refine Thm.conjI (by otype) (by otype) ?_ ?_
        · have hlk0 := lookT_cons_succ_succ hhdE hmx hm10 trueSTTy hprev1
          orw_ [hgp, hγp, hm1, hlk0, liftT_trueST (litTy 1) Obj.zeroTy]
        · have hm2 := mixCtxT_succ_cons (encA := encExpr A) (STy hm10) hf3 hs3 hf1 hs1
          have helS : Tm env Γc (ElT (encExpr A) (erT (encExpr A) (hdL (dropLvlT (.bvar 10) (snd (.bvar 3)))) (tlL (dropLvlT (.bvar 10) (snd (.bvar 1)))))) := by otype
          have hdel := delCtxT_cons_succ trueITTy hhdE hmx hm10
          have hins := insCtxT_cons_succ helS (by otype : Tm env Γc (instT (ifzT (fst (.bvar 1)) (ElT (encExpr A) (erT (encExpr A) (fst (.bvar 3)) (snd (.bvar 1)))) (erT (encExpr A) (fst (.bvar 3)) (snd (.bvar 1)))) trueIT (.bvar 10)))
            (by otype : Tm env Γc (delCtxT trueIT (mixCtxT (encExpr A) (.bvar 10) (snd (.bvar 3)) (snd (.bvar 1))) (.bvar 10))) hm10
          orw_ [hgp, hγp, dropLvlT_succ_cons hm10 hf3 hs3, dropLvlT_succ_cons hm10 hf1 hs1,
                hm1, hdel, hins, hfix_hd, hprev2, hm2]


end CtxUnfold

end Incomplete.FriedmanCtx
