import Incomplete.Int.ExprPR

/-!
# Higher-order strong recursion inside `bounded natEnv` (`ObjEnv`)

Because `bounded natEnv` (`ObjEnv`) has `Nat.rec.{u}` and its iota rules for **every** closed
level expression `u` with `u.eval [] ≤ 1` — including `imax 1 1`, `imax 1 (imax 1 1)`, etc. —
we can define structurally recursive functions of type `Nat → Nat → Nat` (such as `flevel`, `er`,
`erCtx`, `fCtx`) and structurally recursive predicates of type `Nat → Nat → Nat → Prop` (such as
`SortsOK`, `TyOK`) directly inside `bounded natEnv`, with zero `PR` course-of-values encoding or
context-capping overhead.

This module provides:
- `natRecU u A z s n`: `Nat.rec.{u}` at a constant `Inert` motive `A : Sort u` for any `u` with
  `u.WF 0` and `u.eval [] ≤ 1`, with `natRecU_ty`, `natRecU_zero`, `natRecU_succ`;
- `ifzB`: branch on `c : Nat` returning any `Inert` type `B : Sort u`;
- `srecFn`: bounded strong recursion for `Nat → Nat → Nat` (`iterFn_stable`, `srecFn_unfold`);
- `srecProp`: bounded strong recursion for `Nat → Nat → Nat → Prop` (`iterProp_stable`,
  `srecProp_unfold`).
-/

namespace Incomplete.SRec
open Lean4Lean
open VExpr Typing Obj PR ExprPR

/-! ### Universe levels (`eval [] = 1`) and function/relation types -/

/-- Level of `Nat → Nat` and `Nat → Prop` (`imax 1 1`, evaluates to `1`). -/
def u1 : VLevel := .imax (.succ .zero) (.succ .zero)

/-- Level of `Nat → Nat → Nat` and `Nat → Nat → Prop` (`imax 1 (imax 1 1)`, evaluates to `1`). -/
def u2 : VLevel := .imax (.succ .zero) u1

/-- Level of `Nat → Nat → Nat → Prop` (`imax 1 (imax 1 (imax 1 1))`, evaluates to `1`). -/
def u3 : VLevel := .imax (.succ .zero) u2

/-- `Nat → Nat : Sort u1`. -/
def fn1Ty : VExpr := .forallE nat nat

/-- `Nat → Nat → Nat : Sort u2`. -/
def fn2Ty : VExpr := .forallE nat fn1Ty

/-- `Nat → Nat → Prop : Sort u2`. -/
def rel2Ty : VExpr := .forallE nat (.forallE nat (.sort .zero))

/-- `Nat → Nat → Nat → Prop : Sort u3`. -/
def rel3Ty : VExpr := .forallE nat rel2Ty

theorem inert_fn1Ty : Inert fn1Ty :=
  ⟨fun _ _ => by simp [fn1Ty, VExpr.liftN, nat_liftN],
   fun _ _ => by simp [fn1Ty, VExpr.inst, nat_inst],
   fun _ => by simp [fn1Ty, VExpr.subst, Inert.nat.subst]⟩

theorem inert_fn2Ty : Inert fn2Ty :=
  ⟨fun _ _ => by simp [fn2Ty, VExpr.liftN, nat_liftN, inert_fn1Ty.liftN],
   fun _ _ => by simp [fn2Ty, VExpr.inst, nat_inst, inert_fn1Ty.inst],
   fun _ => by simp [fn2Ty, VExpr.subst, Inert.nat.subst, inert_fn1Ty.subst]⟩

theorem inert_rel2Ty : Inert rel2Ty :=
  ⟨fun _ _ => by simp [rel2Ty, VExpr.liftN, nat_liftN],
   fun _ _ => by simp [rel2Ty, VExpr.inst, nat_inst],
   fun _ => by simp [rel2Ty, VExpr.subst, Inert.nat.subst]⟩

theorem inert_rel3Ty : Inert rel3Ty :=
  ⟨fun _ _ => by simp [rel3Ty, VExpr.liftN, nat_liftN, inert_rel2Ty.liftN],
   fun _ _ => by simp [rel3Ty, VExpr.inst, nat_inst, inert_rel2Ty.inst],
   fun _ => by simp [rel3Ty, VExpr.subst, Inert.nat.subst, inert_rel2Ty.subst]⟩

/-! ### Level-general `Nat.rec.{u}` at a constant `Inert` motive -/

/-- `Nat → Sort u`. -/
def motiveTyU (u : VLevel) : VExpr := .forallE nat (.sort u)

/-- `Nat.rec.{u} (fun _ => A) z s n`. -/
def natRecU (u : VLevel) (A z s n : VExpr) : VExpr :=
  .appN (.const ``Nat.rec [u]) [motive A, z, s, n]

private def bzBodyU (u : VLevel) : VExpr :=
  .appN (.const ``Nat.rec [u]) [.bvar 2, .bvar 1, .bvar 0, zero]

private def bsBodyLU (u : VLevel) : VExpr :=
  .appN (.const ``Nat.rec [u]) [.bvar 3, .bvar 2, .bvar 1, .app succ (.bvar 0)]

private def bsBodyRU (u : VLevel) : VExpr :=
  .appN (.bvar 1) [.bvar 0, .appN (.const ``Nat.rec [u]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]]

theorem natRecU_liftN {u : VLevel} {A z s n : VExpr} (hA : Inert A) (m k : Nat) :
    (natRecU u A z s n).liftN m k =
      natRecU u A (z.liftN m k) (s.liftN m k) (n.liftN m k) := by
  simp only [natRecU, VExpr.appN, VExpr.liftN, (Inert.motive hA).liftN]

theorem natRecU_inst {u : VLevel} {A z s n x : VExpr} (hA : Inert A) (k : Nat) :
    (natRecU u A z s n).inst x k =
      natRecU u A (z.inst x k) (s.inst x k) (n.inst x k) := by
  simp only [natRecU, VExpr.appN, VExpr.inst, (Inert.motive hA).inst]

private theorem liftN_liftN_ge_s : ∀ (e : VExpr) (m n k j : Nat), k ≤ j → j ≤ k + m →
    (e.liftN m k).liftN n j = e.liftN (m + n) k
  | .bvar i, m, n, k, j, hkj, hjm => by
    simp only [VExpr.liftN, liftVar]
    by_cases h1 : i < k
    · have h2 : i < j := by omega
      simp [h1, h2]
    · have h2 : ¬ (m + i < j) := by omega
      simp [h1, h2]; omega
  | .sort _, _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _, _ => rfl
  | .app f a, m, n, k, j, hkj, hjm => by
    simp only [VExpr.liftN, liftN_liftN_ge_s f m n k j hkj hjm, liftN_liftN_ge_s a m n k j hkj hjm]
  | .lam A b, m, n, k, j, hkj, hjm => by
    simp only [VExpr.liftN, liftN_liftN_ge_s A m n k j hkj hjm,
      liftN_liftN_ge_s b m n (k + 1) (j + 1) (by omega) (by omega)]
  | .forallE A b, m, n, k, j, hkj, hjm => by
    simp only [VExpr.liftN, liftN_liftN_ge_s A m n k j hkj hjm,
      liftN_liftN_ge_s b m n (k + 1) (j + 1) (by omega) (by omega)]
  | .proj _ _ e, m, n, k, j, hkj, hjm => by
    simp only [VExpr.liftN, liftN_liftN_ge_s e m n k j hkj hjm]

private theorem liftN_liftN_comm_le_s : ∀ (e : VExpr) (m n k j : Nat), k ≤ j →
    (e.liftN m k).liftN n (j + m) = (e.liftN n j).liftN m k
  | .bvar i, m, n, k, j, hkj => by
    simp only [VExpr.liftN, liftVar]
    by_cases h1 : i < k
    · have h2 : i < j := by omega
      have h3 : i < j + m := by omega
      simp [h1, h2, h3]
    · by_cases h2 : i < j
      · have h3 : m + i < j + m := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ (m + i < j + m) := by omega
        have h4 : ¬ (n + i < k) := by omega
        simp only [h1, h2, h3, h4, ite_false]; congr 1; omega
  | .sort _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _ => rfl
  | .app f a, m, n, k, j, hkj => by
    simp only [VExpr.liftN, liftN_liftN_comm_le_s f m n k j hkj, liftN_liftN_comm_le_s a m n k j hkj]
  | .lam A b, m, n, k, j, hkj => by
    simp only [VExpr.liftN, liftN_liftN_comm_le_s A m n k j hkj,
      show j + m + 1 = (j + 1) + m by omega, liftN_liftN_comm_le_s b m n (k + 1) (j + 1) (by omega)]
  | .forallE A b, m, n, k, j, hkj => by
    simp only [VExpr.liftN, liftN_liftN_comm_le_s A m n k j hkj,
      show j + m + 1 = (j + 1) + m by omega, liftN_liftN_comm_le_s b m n (k + 1) (j + 1) (by omega)]
  | .proj _ _ e, m, n, k, j, hkj => by
    simp only [VExpr.liftN, liftN_liftN_comm_le_s e m n k j hkj]

private theorem inst_liftN_hi_eq_s : ∀ (e a : VExpr) (m k j : Nat), k ≤ j → j ≤ k + m →
    (e.liftN (m + 1) k).inst a j = e.liftN m k
  | .bvar i, a, m, k, j, hkj, hjm => by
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
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_s f a m k j hkj hjm,
      inst_liftN_hi_eq_s b a m k j hkj hjm]
  | .lam A b, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_s A a m k j hkj hjm,
      inst_liftN_hi_eq_s b a m (k + 1) (j + 1) (by omega) (by omega)]
  | .forallE A b, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_s A a m k j hkj hjm,
      inst_liftN_hi_eq_s b a m (k + 1) (j + 1) (by omega) (by omega)]
  | .proj _ _ e, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_s e a m k j hkj hjm]

private theorem liftN_inst_ge_s : ∀ (e a : VExpr) (m k j : Nat), j ≤ k →
    (e.inst a k).liftN m j = (e.liftN m j).inst a (k + m)
  | .bvar i, a, m, k, j, hjk => by
    simp only [VExpr.liftN, VExpr.inst, liftVar, instVar]
    by_cases h1 : i < k
    · by_cases h2 : i < j
      · have h3 : i < k + m := by omega
        simp [VExpr.liftN, liftVar, h1, h2, h3]
      · have h3 : m + i < k + m := by omega
        simp [VExpr.liftN, liftVar, h1, h2, h3]
    · by_cases h2 : i = k
      · subst h2
        have h3 : ¬ (i < j) := by omega
        have h4 : ¬ (m + i < i + m) := by omega
        have h5 : m + i = i + m := by omega
        simp only [h1, h3, h4, h5, ite_true, ite_false]
        have h6 := liftN_liftN_ge_s a i m 0 j (Nat.zero_le j) (by omega)
        simpa [Nat.add_comm] using h6
      · have h3 : ¬ (i < j) := by omega
        have h4 : ¬ (m + i < k + m) := by omega
        have h5 : m + i ≠ k + m := by omega
        have h6 : ¬ (i - 1 < j) := by omega
        simp only [VExpr.liftN, liftVar, h1, h2, h3, h4, h5, h6, ite_false]
        congr 1; omega
  | .sort _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _ => rfl
  | .app f b, a, m, k, j, hjk => by
    simp only [VExpr.liftN, VExpr.inst, liftN_inst_ge_s f a m k j hjk, liftN_inst_ge_s b a m k j hjk]
  | .lam A b, a, m, k, j, hjk => by
    simp only [VExpr.liftN, VExpr.inst, liftN_inst_ge_s A a m k j hjk,
      show k + 1 + m = (k + m) + 1 by omega, liftN_inst_ge_s b a m (k + 1) (j + 1) (by omega)]
  | .forallE A b, a, m, k, j, hjk => by
    simp only [VExpr.liftN, VExpr.inst, liftN_inst_ge_s A a m k j hjk,
      show k + 1 + m = (k + m) + 1 by omega, liftN_inst_ge_s b a m (k + 1) (j + 1) (by omega)]
  | .proj _ _ e, a, m, k, j, hjk => by
    simp only [VExpr.liftN, VExpr.inst, liftN_inst_ge_s e a m k j hjk]

section
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem fn1Ty_ty : env.HasType Γ fn1Ty (.sort u1) :=
  HasType.forallE Obj.natT Obj.natT

theorem fn2Ty_ty : env.HasType Γ fn2Ty (.sort u2) :=
  HasType.forallE Obj.natT fn1Ty_ty (by decide) (by decide) (by decide) (by decide)

theorem rel2Ty_ty : env.HasType Γ rel2Ty (.sort u2) := by
  have h1 : env.HasType (nat :: Γ) (.forallE nat (.sort .zero)) (.sort u1) :=
    HasType.forallE Obj.natT HasType.sort0
  exact HasType.forallE Obj.natT h1 (by decide) (by decide) (by decide) (by decide)

theorem rel3Ty_ty : env.HasType Γ rel3Ty (.sort u3) :=
  HasType.forallE Obj.natT rel2Ty_ty (by decide) (by decide) (by decide) (by decide)

private theorem motive_appU {u : VLevel} {A n : VExpr} (hI : Inert A)
    (hA : ∀ Δ, env.HasType Δ A (.sort u)) (hn : env.HasType Γ n nat) :
    env.IsDefEq Γ (.app (motive A) n) A (.sort u) := by
  have := IsDefEq.beta (hA (nat :: Γ)) hn
  rwa [hI.inst] at this

private theorem succMinor_convU {u : VLevel} {A : VExpr} (hI : Inert A)
    (huW : u.WF 0) (huE : u.eval [] ≤ 1)
    (hA : ∀ Δ, env.HasType Δ A (.sort u)) :
    env.IsDefEq Γ (.forallE nat (.forallE A A))
      (.forallE nat (.forallE (.app (motive A) (.bvar 0)) (.app (motive A) (.app succ (.bvar 1)))))
      (.sort (.imax (.succ .zero) (.imax u u))) := by
  have himaxW : (VLevel.imax u u).WF 0 := ⟨huW, huW⟩
  have himaxE : (VLevel.imax u u).eval [] ≤ 1 := by
    simp only [VLevel.eval, Lean.Nat.imax]; split
    · exact Nat.zero_le _
    · exact Nat.max_le.2 ⟨huE, huE⟩
  exact IsDefEq.forallEDF Obj.natT
    (IsDefEq.forallEDF (motive_appU hI hA (.bvar .zero)).symm
      (motive_appU hI hA (.app' succT (.bvar (.succ .zero)) rfl)).symm
      huW huW huE huE)
    (by decide) himaxW (by decide) himaxE

theorem natRecU_ty {u : VLevel} {A z s n : VExpr} (hI : Inert A)
    (huW : u.WF 0) (huE : u.eval [] ≤ 1)
    (hA : ∀ Δ, env.HasType Δ A (.sort u))
    (hz : env.HasType Γ z A) (hs : env.HasType Γ s (.forallE nat (.forallE A A)))
    (hn : Tm env Γ n) :
    env.HasType Γ (natRecU u A z s n) A := by
  have hM : env.HasType Γ (motive A) (motiveTyU u) := .lam Obj.natT (hA _)
  have h0 : env.HasType Γ (.const ``Nat.rec [u]) (recTy.instL [u]) :=
    .const' E.hasNat.hRec (by simp [huW]) rfl (by simp [huE]) rfl
  have h1 := HasType.app h0 hM
  have e1 : (VExpr.instL [u] (.forallE Incomplete.zeroTy (.forallE succTy
      (.forallE nat (.app (.bvar 3) (.bvar 0)))))).inst (motive A) =
      .forallE (.app (motive A) zero) (.forallE
        (.forallE nat (.forallE (.app (motive A) (.bvar 0))
          (.app (motive A) (.app succ (.bvar 1)))))
        (.forallE nat (.app (motive A) (.bvar 0)))) := by
    simp [Incomplete.zeroTy, succTy, VExpr.instL, VExpr.inst, instVar, (Inert.motive hI).liftN]
  rw [e1] at h1
  have h2 := HasType.app h1 ((motive_appU hI hA Obj.zeroT).symm.defeq hz)
  simp only [VExpr.inst, (Inert.motive hI).inst, instVar, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceEqDiff, Nat.reduceSub, reduceIte, ite_true, ite_false] at h2
  have h3 := HasType.app h2 ((succMinor_convU hI huW huE hA).defeq hs)
  simp only [VExpr.inst, (Inert.motive hI).inst, instVar, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceEqDiff, Nat.reduceSub, reduceIte, ite_true, ite_false] at h3
  have h4 := HasType.app h3 hn
  simp only [VExpr.inst, instVar, (Inert.motive hI).inst, VExpr.liftN_zero, Nat.reduceAdd,
    Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, reduceIte, ite_true, ite_false] at h4
  exact (motive_appU hI hA hn).defeq h4

/-- `Nat.rec.{u} (fun _ => A) z s zero ≡ z` for any `u` with `u.WF 0` and `u.eval [] ≤ 1`. -/
theorem natRecU_zero {u : VLevel} {A z s : VExpr} (hI : Inert A)
    (huW : u.WF 0) (huE : u.eval [] ≤ 1)
    (hA : ∀ Δ, env.HasType Δ A (.sort u))
    (hz : env.HasType Γ z A) (hs : env.HasType Γ s (.forallE nat (.forallE A A))) :
    env.IsDefEq Γ (natRecU u A z s zero) z A := by
  have hmI := Inert.motive hI
  have himaxW : (VLevel.imax u u).WF 0 := ⟨huW, huW⟩
  have himaxE : (VLevel.imax u u).eval [] ≤ 1 := by
    simp only [VLevel.eval, Lean.Nat.imax]; split
    · exact Nat.zero_le _
    · exact Nat.max_le.2 ⟨huE, huE⟩
  have Ex : env.IsDefEq Γ
      (.lam (motiveTyU u) (.lam Incomplete.zeroTy (.lam succTy (bzBodyU u))))
      (.lam (motiveTyU u) (.lam Incomplete.zeroTy (.lam succTy (.bvar 1))))
      (.forallE (motiveTyU u) (.forallE Incomplete.zeroTy (.forallE succTy (.app (.bvar 2) zero)))) := by
    have h := E.extra E.hasNat.hIotaZero (Γ := Γ) (ls := [u]) (by simp [huW]) rfl (by simp [huE])
    simpa [iotaZero, VExpr.lams, VExpr.foralls, motiveTy, motiveTyU, Incomplete.zeroTy, succTy,
      recC, bzBodyU, VExpr.appN, VExpr.instL, VLevel.inst, nat_instL, zero_instL, succ_instL] using h
  have hZeroTy : env.HasType (motiveTyU u :: Γ) Incomplete.zeroTy (.sort u) := by
    have := HasType.app (HasType.bvar (env := env) (Lookup.zero (Γ := Γ) (ty := motiveTyU u))) Obj.zeroT
    simpa only [motiveTyU, Incomplete.zeroTy, VExpr.lift, VExpr.liftN, nat_liftN, VExpr.inst] using this
  have hSuccTy : env.HasType (Incomplete.zeroTy :: motiveTyU u :: Γ) succTy
      (.sort (.imax (.succ .zero) (.imax u u))) := by
    have hM1 : env.HasType (nat :: Incomplete.zeroTy :: motiveTyU u :: Γ) (.bvar 2) (motiveTyU u) := by
      have : Lookup (nat :: Incomplete.zeroTy :: motiveTyU u :: Γ) 2 (motiveTyU u) := by
        simpa [motiveTyU, VExpr.lift, VExpr.liftN, nat_liftN] using
          (Lookup.succ (Lookup.succ (Lookup.zero (Γ := Γ) (ty := motiveTyU u))))
      exact .bvar this
    have ha1 : env.HasType (nat :: Incomplete.zeroTy :: motiveTyU u :: Γ)
        (.app (.bvar 2) (.bvar 0)) (.sort u) := by
      simpa only [VExpr.inst] using HasType.app hM1 (.bvar .zero)
    have hM2 : env.HasType ((.app (.bvar 2) (.bvar 0)) :: nat :: Incomplete.zeroTy :: motiveTyU u :: Γ)
        (.bvar 3) (motiveTyU u) := by
      have : Lookup ((.app (.bvar 2) (.bvar 0)) :: nat :: Incomplete.zeroTy :: motiveTyU u :: Γ)
          3 (motiveTyU u) := by
        simpa [motiveTyU, VExpr.lift, VExpr.liftN, nat_liftN] using
          (Lookup.succ (Lookup.succ (Lookup.succ (Lookup.zero (Γ := Γ) (ty := motiveTyU u)))))
      exact .bvar this
    have ha2 : env.HasType ((.app (.bvar 2) (.bvar 0)) :: nat :: Incomplete.zeroTy :: motiveTyU u :: Γ)
        (.app (.bvar 3) (.app succ (.bvar 1))) (.sort u) := by
      simpa only [VExpr.inst] using HasType.app hM2 (.app' succT (.bvar (.succ .zero)) rfl)
    exact HasType.forallE Obj.natT (HasType.forallE ha1 ha2 huW huW huE huE)
      (by decide) himaxW (by decide) himaxE
  have tL3 : env.HasType (succTy :: Incomplete.zeroTy :: motiveTyU u :: Γ) (bzBodyU u)
      (.app (.bvar 2) zero) := by
    have hRec : env.HasType (succTy :: Incomplete.zeroTy :: motiveTyU u :: Γ)
        (.const ``Nat.rec [u]) (recTy.instL [u]) :=
      .const' E.hasNat.hRec (by simp [huW]) rfl (by simp [huE]) rfl
    have hM : env.HasType (succTy :: Incomplete.zeroTy :: motiveTyU u :: Γ) (.bvar 2) (motiveTyU u) := by
      have : Lookup (succTy :: Incomplete.zeroTy :: motiveTyU u :: Γ) 2 (motiveTyU u) := by
        simpa [motiveTyU, VExpr.lift, VExpr.liftN, nat_liftN] using
          (Lookup.succ (Lookup.succ (Lookup.zero (Γ := Γ) (ty := motiveTyU u))))
      exact .bvar this
    have hZ : env.HasType (succTy :: Incomplete.zeroTy :: motiveTyU u :: Γ) (.bvar 1)
        (.app (.bvar 2) zero) := by
      have : Lookup (succTy :: Incomplete.zeroTy :: motiveTyU u :: Γ) 1 (.app (.bvar 2) zero) := by
        simpa [Incomplete.zeroTy, VExpr.lift, VExpr.liftN, liftVar, zero_liftN] using
          (Lookup.succ (Lookup.zero (Γ := motiveTyU u :: Γ) (ty := Incomplete.zeroTy)))
      exact .bvar this
    have hS : env.HasType (succTy :: Incomplete.zeroTy :: motiveTyU u :: Γ) (.bvar 0)
        (.forallE nat (.forallE (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4) (.app succ (.bvar 1))))) := by
      have : Lookup (succTy :: Incomplete.zeroTy :: motiveTyU u :: Γ) 0
          (.forallE nat (.forallE (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4) (.app succ (.bvar 1))))) := by
        simpa [succTy, VExpr.lift, VExpr.liftN, liftVar, nat_liftN, succ_liftN] using
          (Lookup.zero (Γ := Incomplete.zeroTy :: motiveTyU u :: Γ) (ty := succTy))
      exact .bvar this
    have a1 := HasType.app hRec hM
    simp [Incomplete.zeroTy, succTy, VExpr.instL, VExpr.inst, instVar,
      nat_instL, zero_instL, succ_instL, nat_inst, zero_inst, succ_inst, VExpr.liftN, liftVar] at a1
    have a2 := HasType.app a1 hZ
    simp [VExpr.inst, instVar, nat_inst, succ_inst] at a2
    have a3 := HasType.app a2 hS
    simp [VExpr.inst, instVar, nat_inst] at a3
    have a4 := HasType.app a3 Obj.zeroT
    simpa [bzBodyU, VExpr.appN, VExpr.inst, instVar, zero_inst, Incomplete.zeroTy, succTy] using a4
  have tL2 : env.HasType (Incomplete.zeroTy :: motiveTyU u :: Γ) (.lam succTy (bzBodyU u))
      (.forallE succTy (.app (.bvar 2) zero)) := .lam hSuccTy tL3
  have tL1 : env.HasType (motiveTyU u :: Γ) (.lam Incomplete.zeroTy (.lam succTy (bzBodyU u)))
      (.forallE Incomplete.zeroTy (.forallE succTy (.app (.bvar 2) zero))) := .lam hZeroTy tL2
  have tR3 : env.HasType (succTy :: Incomplete.zeroTy :: motiveTyU u :: Γ) (.bvar 1)
      (.app (.bvar 2) zero) := by
    have : Lookup (succTy :: Incomplete.zeroTy :: motiveTyU u :: Γ) 1 (.app (.bvar 2) zero) := by
      simpa [Incomplete.zeroTy, VExpr.lift, VExpr.liftN, liftVar, zero_liftN] using
        (Lookup.succ (Lookup.zero (Γ := motiveTyU u :: Γ) (ty := Incomplete.zeroTy)))
    exact .bvar this
  have tR2 : env.HasType (Incomplete.zeroTy :: motiveTyU u :: Γ) (.lam succTy (.bvar 1))
      (.forallE succTy (.app (.bvar 2) zero)) := .lam hSuccTy tR3
  have tR1 : env.HasType (motiveTyU u :: Γ) (.lam Incomplete.zeroTy (.lam succTy (.bvar 1)))
      (.forallE Incomplete.zeroTy (.forallE succTy (.app (.bvar 2) zero))) := .lam hZeroTy tR2
  have hm : env.HasType Γ (motive A) (motiveTyU u) := .lam Obj.natT (hA _)
  have ez : Incomplete.zeroTy.inst (motive A) = .app (motive A) zero := by
    simp [Incomplete.zeroTy, VExpr.inst]
  have hz' : env.HasType Γ z (Incomplete.zeroTy.inst (motive A)) := by
    rw [ez]; exact (motive_appU hI hA Obj.zeroT).defeq' hz
  have es : (succTy.inst (motive A) 1).inst z = .forallE nat (.forallE (.app (motive A) (.bvar 0))
      (.app (motive A) (.app succ (.bvar 1)))) := by
    simp [succTy, VExpr.inst, instVar, hmI.liftN, hmI.inst]
  have hs' : env.HasType Γ s ((succTy.inst (motive A) 1).inst z) := by
    rw [es]; exact (succMinor_convU hI huW huE hA).defeq hs
  have W1 : Ctx.InstN Γ (motive A) (motiveTyU u) 1 (Incomplete.zeroTy :: motiveTyU u :: Γ)
      (Incomplete.zeroTy.inst (motive A) :: Γ) := .succ .zero
  have W2 : Ctx.InstN Γ (motive A) (motiveTyU u) 2 (succTy :: Incomplete.zeroTy :: motiveTyU u :: Γ)
      (succTy.inst (motive A) 1 :: Incomplete.zeroTy.inst (motive A) :: Γ) := .succ (.succ .zero)
  have W2' : Ctx.InstN Γ z (Incomplete.zeroTy.inst (motive A)) 1
      (succTy.inst (motive A) 1 :: Incomplete.zeroTy.inst (motive A) :: Γ)
      ((succTy.inst (motive A) 1).inst z :: Γ) := .succ .zero
  have l1 := beta_step (Ex.trans Ex.symm) tL1 hm
  have l2 := beta_step l1 (IsDefEq.instN hm W1 tL2) hz'
  have l3 := beta_step l2 (IsDefEq.instN hz' W2' (IsDefEq.instN hm W2 tL3)) hs'
  have r1 := beta_step (Ex.symm.trans Ex) tR1 hm
  have r2 := beta_step r1 (IsDefEq.instN hm W1 tR2) hz'
  have r3 := beta_step r2 (IsDefEq.instN hz' W2' (IsDefEq.instN hm W2 tR3)) hs'
  have e3 := IsDefEq.appDF (IsDefEq.appDF (IsDefEq.appDF Ex hm) hz') hs'
  have h := l3.symm.trans (e3.trans r3)
  simp [bzBodyU, VExpr.appN, VExpr.inst, instVar, hmI.liftN, hmI.inst, inst_lift] at h
  exact .defeqDF (motive_appU hI hA Obj.zeroT) h

/-- `Nat.rec.{u} (fun _ => A) z s (S n) ≡ s n (Nat.rec.{u} (fun _ => A) z s n)`. -/
theorem natRecU_succ {u : VLevel} {A z s n : VExpr} (hI : Inert A)
    (huW : u.WF 0) (huE : u.eval [] ≤ 1)
    (hA : ∀ Δ, env.HasType Δ A (.sort u))
    (hz : env.HasType Γ z A) (hs : env.HasType Γ s (.forallE nat (.forallE A A)))
    (hn : Tm env Γ n) :
    env.IsDefEq Γ (natRecU u A z s (S n)) (.app (.app s n) (natRecU u A z s n)) A := by
  have hmI := Inert.motive hI
  have himaxW : (VLevel.imax u u).WF 0 := ⟨huW, huW⟩
  have himaxE : (VLevel.imax u u).eval [] ≤ 1 := by
    simp only [VLevel.eval, Lean.Nat.imax]; split
    · exact Nat.zero_le _
    · exact Nat.max_le.2 ⟨huE, huE⟩
  have Ex : env.IsDefEq Γ
      (.lam (motiveTyU u) (.lam Incomplete.zeroTy (.lam succTy (.lam nat (bsBodyLU u)))))
      (.lam (motiveTyU u) (.lam Incomplete.zeroTy (.lam succTy (.lam nat (bsBodyRU u)))))
      (.forallE (motiveTyU u) (.forallE Incomplete.zeroTy (.forallE succTy (.forallE nat
        (.app (.bvar 3) (.app succ (.bvar 0))))))) := by
    have h := E.extra E.hasNat.hIotaSucc (Γ := Γ) (ls := [u]) (by simp [huW]) rfl (by simp [huE])
    simpa [iotaSucc, VExpr.lams, VExpr.foralls, motiveTy, motiveTyU, Incomplete.zeroTy, succTy,
      recC, bsBodyLU, bsBodyRU, VExpr.appN, VExpr.instL, VLevel.inst,
      nat_instL, zero_instL, succ_instL] using h
  have hZeroTy : env.HasType (motiveTyU u :: Γ) Incomplete.zeroTy (.sort u) := by
    have := HasType.app (HasType.bvar (env := env) (Lookup.zero (Γ := Γ) (ty := motiveTyU u))) Obj.zeroT
    simpa only [motiveTyU, Incomplete.zeroTy, VExpr.lift, VExpr.liftN, nat_liftN, VExpr.inst] using this
  have hSuccTy : env.HasType (Incomplete.zeroTy :: motiveTyU u :: Γ) succTy
      (.sort (.imax (.succ .zero) (.imax u u))) := by
    have hM1 : env.HasType (nat :: Incomplete.zeroTy :: motiveTyU u :: Γ) (.bvar 2) (motiveTyU u) := by
      have : Lookup (nat :: Incomplete.zeroTy :: motiveTyU u :: Γ) 2 (motiveTyU u) := by
        simpa [motiveTyU, VExpr.lift, VExpr.liftN, nat_liftN] using
          (Lookup.succ (Lookup.succ (Lookup.zero (Γ := Γ) (ty := motiveTyU u))))
      exact .bvar this
    have ha1 : env.HasType (nat :: Incomplete.zeroTy :: motiveTyU u :: Γ)
        (.app (.bvar 2) (.bvar 0)) (.sort u) := by
      simpa only [VExpr.inst] using HasType.app hM1 (.bvar .zero)
    have hM2 : env.HasType ((.app (.bvar 2) (.bvar 0)) :: nat :: Incomplete.zeroTy :: motiveTyU u :: Γ)
        (.bvar 3) (motiveTyU u) := by
      have : Lookup ((.app (.bvar 2) (.bvar 0)) :: nat :: Incomplete.zeroTy :: motiveTyU u :: Γ)
          3 (motiveTyU u) := by
        simpa [motiveTyU, VExpr.lift, VExpr.liftN, nat_liftN] using
          (Lookup.succ (Lookup.succ (Lookup.succ (Lookup.zero (Γ := Γ) (ty := motiveTyU u)))))
      exact .bvar this
    have ha2 : env.HasType ((.app (.bvar 2) (.bvar 0)) :: nat :: Incomplete.zeroTy :: motiveTyU u :: Γ)
        (.app (.bvar 3) (.app succ (.bvar 1))) (.sort u) := by
      simpa only [VExpr.inst] using HasType.app hM2 (.app' succT (.bvar (.succ .zero)) rfl)
    exact HasType.forallE Obj.natT (HasType.forallE ha1 ha2 huW huW huE huE)
      (by decide) himaxW (by decide) himaxE
  let Δ := nat :: succTy :: Incomplete.zeroTy :: motiveTyU u :: Γ
  have hRec3 : env.HasType Δ (.appN (.const ``Nat.rec [u]) [.bvar 3, .bvar 2, .bvar 1])
      (.forallE nat (.app (.bvar 4) (.bvar 0))) := by
    have hRec : env.HasType Δ (.const ``Nat.rec [u]) (recTy.instL [u]) :=
      .const' E.hasNat.hRec (by simp [huW]) rfl (by simp [huE]) rfl
    have hM : env.HasType Δ (.bvar 3) (motiveTyU u) := by
      have : Lookup Δ 3 (motiveTyU u) := by
        simpa [Δ, motiveTyU, VExpr.lift, VExpr.liftN, nat_liftN] using
          (Lookup.succ (Lookup.succ (Lookup.succ (Lookup.zero (Γ := Γ) (ty := motiveTyU u)))))
      exact .bvar this
    have hZ : env.HasType Δ (.bvar 2) (.app (.bvar 3) zero) := by
      have : Lookup Δ 2 (.app (.bvar 3) zero) := by
        simpa [Δ, Incomplete.zeroTy, VExpr.lift, VExpr.liftN, liftVar, zero_liftN] using
          (Lookup.succ (Lookup.succ (Lookup.zero (Γ := motiveTyU u :: Γ) (ty := Incomplete.zeroTy))))
      exact .bvar this
    have hS : env.HasType Δ (.bvar 1)
        (.forallE nat (.forallE (.app (.bvar 4) (.bvar 0)) (.app (.bvar 5) (.app succ (.bvar 1))))) := by
      have : Lookup Δ 1
          (.forallE nat (.forallE (.app (.bvar 4) (.bvar 0)) (.app (.bvar 5) (.app succ (.bvar 1))))) := by
        simpa [Δ, succTy, VExpr.lift, VExpr.liftN, liftVar, nat_liftN, succ_liftN] using
          (Lookup.succ (Lookup.zero (Γ := Incomplete.zeroTy :: motiveTyU u :: Γ) (ty := succTy)))
      exact .bvar this
    have a1 := HasType.app hRec hM
    simp [motiveTy, Incomplete.zeroTy, succTy, VExpr.instL, VExpr.inst, instVar, VLevel.inst,
      nat_instL, zero_instL, succ_instL, nat_inst, zero_inst, succ_inst, VExpr.liftN, liftVar] at a1
    have a2 := HasType.app a1 hZ
    simp [VExpr.inst, instVar, nat_inst, succ_inst] at a2
    have a3 := HasType.app a2 hS
    simpa [VExpr.appN, VExpr.inst, instVar, nat_inst] using a3
  have tL4 : env.HasType Δ (bsBodyLU u) (.app (.bvar 3) (.app succ (.bvar 0))) := by
    have a4 := HasType.app hRec3 (.app' succT (.bvar .zero) rfl)
    simpa [bsBodyLU, VExpr.appN, VExpr.inst, instVar, succ_inst] using a4
  have tL3 : env.HasType (succTy :: Incomplete.zeroTy :: motiveTyU u :: Γ) (.lam nat (bsBodyLU u))
      (.forallE nat (.app (.bvar 3) (.app succ (.bvar 0)))) := .lam Obj.natT tL4
  have tL2 : env.HasType (Incomplete.zeroTy :: motiveTyU u :: Γ) (.lam succTy (.lam nat (bsBodyLU u)))
      (.forallE succTy (.forallE nat (.app (.bvar 3) (.app succ (.bvar 0))))) := .lam hSuccTy tL3
  have tL1 : env.HasType (motiveTyU u :: Γ) (.lam Incomplete.zeroTy (.lam succTy (.lam nat (bsBodyLU u))))
      (.forallE Incomplete.zeroTy (.forallE succTy (.forallE nat (.app (.bvar 3) (.app succ (.bvar 0)))))) :=
    .lam hZeroTy tL2
  have tR4 : env.HasType Δ (bsBodyRU u) (.app (.bvar 3) (.app succ (.bvar 0))) := by
    have hS : env.HasType Δ (.bvar 1)
        (.forallE nat (.forallE (.app (.bvar 4) (.bvar 0)) (.app (.bvar 5) (.app succ (.bvar 1))))) := by
      have : Lookup Δ 1
          (.forallE nat (.forallE (.app (.bvar 4) (.bvar 0)) (.app (.bvar 5) (.app succ (.bvar 1))))) := by
        simpa [Δ, succTy, VExpr.lift, VExpr.liftN, liftVar, nat_liftN, succ_liftN] using
          (Lookup.succ (Lookup.zero (Γ := Incomplete.zeroTy :: motiveTyU u :: Γ) (ty := succTy)))
      exact .bvar this
    have hS0 := HasType.app hS (.bvar .zero)
    simp [VExpr.inst, instVar, succ_inst] at hS0
    have hR0 := HasType.app hRec3 (.bvar .zero)
    simp [VExpr.inst, instVar] at hR0
    have hSR := HasType.app hS0 hR0
    simpa [bsBodyRU, VExpr.appN, VExpr.inst, instVar, succ_inst, inst_lift] using hSR
  have tR3 : env.HasType (succTy :: Incomplete.zeroTy :: motiveTyU u :: Γ) (.lam nat (bsBodyRU u))
      (.forallE nat (.app (.bvar 3) (.app succ (.bvar 0)))) := .lam Obj.natT tR4
  have tR2 : env.HasType (Incomplete.zeroTy :: motiveTyU u :: Γ) (.lam succTy (.lam nat (bsBodyRU u)))
      (.forallE succTy (.forallE nat (.app (.bvar 3) (.app succ (.bvar 0))))) := .lam hSuccTy tR3
  have tR1 : env.HasType (motiveTyU u :: Γ) (.lam Incomplete.zeroTy (.lam succTy (.lam nat (bsBodyRU u))))
      (.forallE Incomplete.zeroTy (.forallE succTy (.forallE nat (.app (.bvar 3) (.app succ (.bvar 0)))))) :=
    .lam hZeroTy tR2
  have hm : env.HasType Γ (motive A) (motiveTyU u) := .lam Obj.natT (hA _)
  have ez : Incomplete.zeroTy.inst (motive A) = .app (motive A) zero := by
    simp [Incomplete.zeroTy, VExpr.inst]
  have hz' : env.HasType Γ z (Incomplete.zeroTy.inst (motive A)) := by
    rw [ez]; exact (motive_appU hI hA Obj.zeroT).defeq' hz
  have es : (succTy.inst (motive A) 1).inst z = .forallE nat (.forallE (.app (motive A) (.bvar 0))
      (.app (motive A) (.app succ (.bvar 1)))) := by
    simp [succTy, VExpr.inst, instVar, hmI.liftN, hmI.inst]
  have hs' : env.HasType Γ s ((succTy.inst (motive A) 1).inst z) := by
    rw [es]; exact (succMinor_convU hI huW huE hA).defeq hs
  have W1 : Ctx.InstN Γ (motive A) (motiveTyU u) 1 (Incomplete.zeroTy :: motiveTyU u :: Γ)
      (Incomplete.zeroTy.inst (motive A) :: Γ) := .succ .zero
  have W2 : Ctx.InstN Γ (motive A) (motiveTyU u) 2 (succTy :: Incomplete.zeroTy :: motiveTyU u :: Γ)
      (succTy.inst (motive A) 1 :: Incomplete.zeroTy.inst (motive A) :: Γ) := .succ (.succ .zero)
  have W2' : Ctx.InstN Γ z (Incomplete.zeroTy.inst (motive A)) 1
      (succTy.inst (motive A) 1 :: Incomplete.zeroTy.inst (motive A) :: Γ)
      ((succTy.inst (motive A) 1).inst z :: Γ) := .succ .zero
  have W3 : Ctx.InstN Γ (motive A) (motiveTyU u) 3 Δ
      (nat :: succTy.inst (motive A) 1 :: Incomplete.zeroTy.inst (motive A) :: Γ) := by
    have w : Ctx.InstN Γ (motive A) (motiveTyU u) 3 Δ
        (nat.inst (motive A) 2 :: succTy.inst (motive A) 1 :: Incomplete.zeroTy.inst (motive A) :: Γ) :=
      .succ (.succ (.succ .zero))
    rwa [nat_inst] at w
  have W3' : Ctx.InstN Γ z (Incomplete.zeroTy.inst (motive A)) 2
      (nat :: succTy.inst (motive A) 1 :: Incomplete.zeroTy.inst (motive A) :: Γ)
      (nat :: (succTy.inst (motive A) 1).inst z :: Γ) := by
    have w : Ctx.InstN Γ z (Incomplete.zeroTy.inst (motive A)) 2
        (nat :: succTy.inst (motive A) 1 :: Incomplete.zeroTy.inst (motive A) :: Γ)
        (nat.inst z 1 :: (succTy.inst (motive A) 1).inst z :: Γ) :=
      .succ (.succ .zero)
    rwa [nat_inst] at w
  have W3'' : Ctx.InstN Γ s ((succTy.inst (motive A) 1).inst z) 1
      (nat :: (succTy.inst (motive A) 1).inst z :: Γ) (nat :: Γ) := by
    have w : Ctx.InstN Γ s ((succTy.inst (motive A) 1).inst z) 1
        (nat :: (succTy.inst (motive A) 1).inst z :: Γ) (nat.inst s 0 :: Γ) :=
      .succ .zero
    rwa [nat_inst] at w
  have l1 := beta_step (Ex.trans Ex.symm) tL1 hm
  have l2 := beta_step l1 (IsDefEq.instN hm W1 tL2) hz'
  have l3 := beta_step l2 (IsDefEq.instN hz' W2' (IsDefEq.instN hm W2 tL3)) hs'
  have l4 := beta_step l3 (IsDefEq.instN hs' W3'' (IsDefEq.instN hz' W3' (IsDefEq.instN hm W3 tL4))) hn
  have r1 := beta_step (Ex.symm.trans Ex) tR1 hm
  have r2 := beta_step r1 (IsDefEq.instN hm W1 tR2) hz'
  have r3 := beta_step r2 (IsDefEq.instN hz' W2' (IsDefEq.instN hm W2 tR3)) hs'
  have r4 := beta_step r3 (IsDefEq.instN hs' W3'' (IsDefEq.instN hz' W3' (IsDefEq.instN hm W3 tR4))) hn
  have e4 := IsDefEq.appDF (IsDefEq.appDF (IsDefEq.appDF (IsDefEq.appDF Ex hm) hz') hs') hn
  have h := l4.symm.trans (e4.trans r4)
  have hz2 : ((z.liftN 2 0).inst s 1).inst n 0 = z := by
    rw [inst_liftN_hi_eq_s z s 1 0 1 (by omega) (by omega), inst_lift]
  simp [bsBodyLU, bsBodyRU, VExpr.appN, VExpr.inst, instVar, hmI.liftN, hmI.inst, inst_lift,
    succ_inst, hz2] at h
  exact .defeqDF (motive_appU hI hA (STy hn)) h

/-! ### Generic `ifzB` into any `Inert` `B : Type` -/

/-- Branch on `c : Nat` returning `a : B` at `0` and `b : B` at `S _`. -/
def ifzB (B c a b : VExpr) : VExpr :=
  natRecU (.succ .zero) B a (.lam nat (.lam B b.lift.lift)) c

theorem ifzB_liftN {B c a b : VExpr} (hB : Inert B) (n k : Nat) :
    (ifzB B c a b).liftN n k = ifzB B (c.liftN n k) (a.liftN n k) (b.liftN n k) := by
  have hb : b.lift.lift.liftN n (k + 1 + 1) = (b.liftN n k).lift.lift := by
    simp only [VExpr.lift, VExpr.liftN_liftN]
    exact liftN_liftN_comm_le_s b 2 n 0 k (Nat.zero_le k)
  simp only [ifzB, natRecU_liftN hB, VExpr.liftN, nat_liftN, hB.liftN, hb]

theorem ifzB_inst {B c a b x : VExpr} (hB : Inert B) (k : Nat) :
    (ifzB B c a b).inst x k = ifzB B (c.inst x k) (a.inst x k) (b.inst x k) := by
  have hb : b.lift.lift.inst x (k + 1 + 1) = (b.inst x k).lift.lift := by
    simp only [VExpr.lift, VExpr.liftN_liftN]
    exact (liftN_inst_ge_s b x 2 k 0 (Nat.zero_le k)).symm
  simp only [ifzB, natRecU_inst hB, VExpr.inst, nat_inst, hB.inst, hb]

theorem ifzB_ty {B c a b : VExpr} (hB : Inert B)
    (hBTy : ∀ Δ, env.HasType Δ B (.sort (.succ .zero)))
    (hc : Tm env Γ c) (ha : env.HasType Γ a B) (hb : env.HasType Γ b B) :
    env.HasType Γ (ifzB B c a b) B := by
  refine natRecU_ty hB (by decide) (by decide) hBTy ha ?_ hc
  refine .lam Obj.natT (.lam (hBTy _) ?_)
  have hBl : B.lift = B := hB.liftN 1 0
  have hb1 : env.HasType (nat :: Γ) b.lift B := by
    have := hb.weak (B := nat); rwa [hBl] at this
  have hb2 : env.HasType (B :: nat :: Γ) b.lift.lift B := by
    have := hb1.weak (B := B); rwa [hBl] at this
  exact hb2

theorem ifzB_zero {B a b : VExpr} (hB : Inert B)
    (hBTy : ∀ Δ, env.HasType Δ B (.sort (.succ .zero)))
    (ha : env.HasType Γ a B) (hb : env.HasType Γ b B) :
    env.IsDefEq Γ (ifzB B zero a b) a B := by
  refine natRecU_zero hB (by decide) (by decide) hBTy ha ?_
  refine .lam Obj.natT (.lam (hBTy _) ?_)
  have hBl : B.lift = B := hB.liftN 1 0
  have hb1 : env.HasType (nat :: Γ) b.lift B := by
    have := hb.weak (B := nat); rwa [hBl] at this
  have hb2 : env.HasType (B :: nat :: Γ) b.lift.lift B := by
    have := hb1.weak (B := B); rwa [hBl] at this
  exact hb2

theorem ifzB_succ {B m a b : VExpr} (hB : Inert B)
    (hBTy : ∀ Δ, env.HasType Δ B (.sort (.succ .zero)))
    (hm : Tm env Γ m) (ha : env.HasType Γ a B) (hb : env.HasType Γ b B) :
    env.IsDefEq Γ (ifzB B (S m) a b) b B := by
  have hBl : B.lift = B := hB.liftN 1 0
  have hb1 : env.HasType (nat :: Γ) b.lift B := by
    have := hb.weak (B := nat); rwa [hBl] at this
  have hb2 : env.HasType (B :: nat :: Γ) b.lift.lift B := by
    have := hb1.weak (B := B); rwa [hBl] at this
  have hstep : env.HasType Γ (.lam nat (.lam B b.lift.lift)) (.forallE nat (.forallE B B)) :=
    .lam Obj.natT (.lam (hBTy _) hb2)
  have h1 := natRecU_succ hB (by decide) (by decide) hBTy ha hstep hm
  have hlam : env.HasType (nat :: Γ) (.lam B b.lift.lift) (.forallE B B) := .lam (hBTy _) hb2
  have hb_step1 : env.IsDefEq Γ (.app (.lam nat (.lam B b.lift.lift)) m) (.lam B b.lift) (.forallE B B) := by
    have h := IsDefEq.beta hlam hm
    have heq : b.lift.lift.inst m 1 = b.lift := by
      simp only [VExpr.lift, VExpr.liftN_liftN]
      exact inst_liftN_hi_eq_s b m 1 0 1 (by omega) (by omega)
    simpa only [VExpr.inst, hB.inst, heq] using h
  have hrec : env.HasType Γ (ifzB B m a b) B := ifzB_ty hB hBTy hm ha hb
  have hbB : env.HasType (B :: Γ) b.lift B := by
    have := hb.weak (B := B); rwa [hBl] at this
  have hb_step2 : env.IsDefEq Γ (.app (.app (.lam nat (.lam B b.lift.lift)) m) (ifzB B m a b)) b B := by
    have h2 := IsDefEq.appDF hb_step1 hrec
    have h3 := IsDefEq.beta hbB hrec
    simpa only [hB.inst, inst_lift] using h2.trans h3
  exact h1.trans hb_step2

/-- `ifzB` into `nat` when `c =ₒ zero`. -/
theorem ifzB_nat_eq_zero {c a b : VExpr} (hc : Tm env Γ c) (ha : Tm env Γ a) (hb : Tm env Γ b)
    (heq : Thm env Γ (c =ₒ zero)) :
    Thm env Γ (ifzB nat c a b =ₒ a) := by
  have hM : env.HasType (nat :: Γ) (ifzB nat (.bvar 0) a.lift b.lift =ₒ a.lift) (.sort .zero) :=
    EqNTy (ifzB_ty Inert.nat (fun _ => Obj.natT) (.bvar .zero) (weakNat ha) (weakNat hb)) (weakNat ha)
  have h0 : Thm env Γ (ifzB nat zero a b =ₒ a) :=
    Thm.ofDefEq (ifzB_zero Inert.nat (fun _ => Obj.natT) ha hb)
  have hsub := Thm.subst hM (Thm.symm hc Obj.zeroTy heq) Obj.zeroTy hc
    (by simpa only [EqN_inst, ifzB_inst Inert.nat, VExpr.inst, instVar, Nat.lt_irrefl, ite_false,
      ite_true, VExpr.liftN_zero, inst_lift] using h0)
  simpa only [EqN_inst, ifzB_inst Inert.nat, VExpr.inst, instVar, Nat.lt_irrefl, ite_false,
    ite_true, VExpr.liftN_zero, inst_lift] using hsub

/-- `ifzB` into `nat` when `c =ₒ S m`. -/
theorem ifzB_nat_eq_succ {c m a b : VExpr} (hc : Tm env Γ c) (hm : Tm env Γ m)
    (ha : Tm env Γ a) (hb : Tm env Γ b) (heq : Thm env Γ (c =ₒ S m)) :
    Thm env Γ (ifzB nat c a b =ₒ b) := by
  have hM : env.HasType (nat :: Γ) (ifzB nat (.bvar 0) a.lift b.lift =ₒ b.lift) (.sort .zero) :=
    EqNTy (ifzB_ty Inert.nat (fun _ => Obj.natT) (.bvar .zero) (weakNat ha) (weakNat hb)) (weakNat hb)
  have hS : Thm env Γ (ifzB nat (S m) a b =ₒ b) :=
    Thm.ofDefEq (ifzB_succ Inert.nat (fun _ => Obj.natT) hm ha hb)
  have hsub := Thm.subst hM (Thm.symm hc (STy hm) heq) (STy hm) hc
    (by simpa only [EqN_inst, ifzB_inst Inert.nat, VExpr.inst, instVar, Nat.lt_irrefl, ite_false,
      ite_true, VExpr.liftN_zero, inst_lift] using hS)
  simpa only [EqN_inst, ifzB_inst Inert.nat, VExpr.inst, instVar, Nat.lt_irrefl, ite_false,
    ite_true, VExpr.liftN_zero, inst_lift] using hsub

/-- `ifzB` into `Prop` when `c =ₒ zero`. -/
theorem ifzB_prop_eq_zero {c P Q : VExpr} (hc : Tm env Γ c)
    (hP : env.HasType Γ P (.sort .zero)) (hQ : env.HasType Γ Q (.sort .zero))
    (heq : Thm env Γ (c =ₒ zero)) :
    Thm env Γ (ifzB (.sort .zero) c P Q ↔ₒ P) := by
  have hM : env.HasType (nat :: Γ) (ifzB (.sort .zero) (.bvar 0) P.lift Q.lift ↔ₒ P.lift) (.sort .zero) := by
    have hif := ifzB_ty Inert.sort (fun _ => HasType.sort0) (by otype : Tm env (nat :: Γ) (.bvar 0))
      (weakTy (B := nat) hP) (weakTy (B := nat) hQ)
    exact conjTy (impTy hif (weakTy hP)) (impTy (weakTy hP) hif)
  have h0 : Thm env Γ (ifzB (.sort .zero) zero P Q ↔ₒ P) := by
    have hdf := ifzB_zero Inert.sort (fun _ => HasType.sort0) hP hQ
    refine Thm.conjI (impTy (ifzB_ty Inert.sort (fun _ => HasType.sort0) Obj.zeroTy hP hQ) hP)
      (impTy hP (ifzB_ty Inert.sort (fun _ => HasType.sort0) Obj.zeroTy hP hQ)) ?_ ?_
    · refine Thm.introH (ifzB_ty Inert.sort (fun _ => HasType.sort0) Obj.zeroTy hP hQ) fun hx => ?_
      exact hx.conv (IsDefEq.weak hdf)
    · refine Thm.introH hP fun hx => ?_
      exact hx.conv (IsDefEq.weak hdf).symm
  have hsub := Thm.subst hM (Thm.symm hc Obj.zeroTy heq) Obj.zeroTy hc
    (by simpa only [iff_inst, ifzB_inst Inert.sort, VExpr.inst, instVar, Nat.lt_irrefl, ite_false,
      ite_true, VExpr.liftN_zero, inst_lift] using h0)
  simpa only [iff_inst, ifzB_inst Inert.sort, VExpr.inst, instVar, Nat.lt_irrefl, ite_false,
    ite_true, VExpr.liftN_zero, inst_lift] using hsub

/-- `ifzB` into `Prop` when `c =ₒ S m`. -/
theorem ifzB_prop_eq_succ {c m P Q : VExpr} (hc : Tm env Γ c) (hm : Tm env Γ m)
    (hP : env.HasType Γ P (.sort .zero)) (hQ : env.HasType Γ Q (.sort .zero))
    (heq : Thm env Γ (c =ₒ S m)) :
    Thm env Γ (ifzB (.sort .zero) c P Q ↔ₒ Q) := by
  have hM : env.HasType (nat :: Γ) (ifzB (.sort .zero) (.bvar 0) P.lift Q.lift ↔ₒ Q.lift) (.sort .zero) := by
    have hif := ifzB_ty Inert.sort (fun _ => HasType.sort0) (by otype : Tm env (nat :: Γ) (.bvar 0))
      (weakTy (B := nat) hP) (weakTy (B := nat) hQ)
    exact conjTy (impTy hif (weakTy hQ)) (impTy (weakTy hQ) hif)
  have hS : Thm env Γ (ifzB (.sort .zero) (S m) P Q ↔ₒ Q) := by
    have hdf := ifzB_succ Inert.sort (fun _ => HasType.sort0) hm hP hQ
    refine Thm.conjI (impTy (ifzB_ty Inert.sort (fun _ => HasType.sort0) (STy hm) hP hQ) hQ)
      (impTy hQ (ifzB_ty Inert.sort (fun _ => HasType.sort0) (STy hm) hP hQ)) ?_ ?_
    · refine Thm.introH (ifzB_ty Inert.sort (fun _ => HasType.sort0) (STy hm) hP hQ) fun hx => ?_
      exact hx.conv (IsDefEq.weak hdf)
    · refine Thm.introH hQ fun hx => ?_
      exact hx.conv (IsDefEq.weak hdf).symm
  have hsub := Thm.subst hM (Thm.symm hc (STy hm) heq) (STy hm) hc
    (by simpa only [iff_inst, ifzB_inst Inert.sort, VExpr.inst, instVar, Nat.lt_irrefl, ite_false,
      ite_true, VExpr.liftN_zero, inst_lift] using hS)
  simpa only [iff_inst, ifzB_inst Inert.sort, VExpr.inst, instVar, Nat.lt_irrefl, ite_false,
    ite_true, VExpr.liftN_zero, inst_lift] using hsub

/-! ### Bounded strong recursion for `Nat → Nat → Nat` (`srecFn`) -/

/-- `n`-step iterate of a closed step functional `step : fn2Ty → fn2Ty`. -/
def iterFn (step n : VExpr) : VExpr :=
  natRecU u2 fn2Ty (.lam nat (.lam nat zero)) (.lam nat (.lam fn2Ty (.app step (.bvar 0)))) n

/-- Strong recursion value `srecFn step e γ := iterFn step (S e) e γ`. -/
def srecFn (step e γ : VExpr) : VExpr :=
  .app (.app (iterFn step (S e)) e) γ

/-- The `fn2Ty` lambda wrapper of `srecFn step`. -/
def srecFnLam (step : VExpr) : VExpr :=
  .lam nat (.lam nat (srecFn step (.bvar 1) (.bvar 0)))

theorem iterFn_liftN {step n : VExpr} (hI : Inert step) (m k : Nat) :
    (iterFn step n).liftN m k = iterFn step (n.liftN m k) := by
  simp only [iterFn, natRecU_liftN inert_fn2Ty, VExpr.liftN, nat_liftN, zero_liftN,
    inert_fn2Ty.liftN, hI.liftN, liftVar, Nat.zero_lt_succ, ite_true]

theorem iterFn_inst {step n x : VExpr} (hI : Inert step) (k : Nat) :
    (iterFn step n).inst x k = iterFn step (n.inst x k) := by
  simp only [iterFn, natRecU_inst inert_fn2Ty, VExpr.inst, nat_inst, zero_inst,
    inert_fn2Ty.inst, hI.inst, instVar, Nat.zero_lt_succ, ite_true]

theorem srecFn_liftN {step e γ : VExpr} (hI : Inert step) (m k : Nat) :
    (srecFn step e γ).liftN m k = srecFn step (e.liftN m k) (γ.liftN m k) := by
  simp only [srecFn, VExpr.liftN, iterFn_liftN hI, S_liftN_eq]

theorem srecFn_inst {step e γ x : VExpr} (hI : Inert step) (k : Nat) :
    (srecFn step e γ).inst x k = srecFn step (e.inst x k) (γ.inst x k) := by
  simp only [srecFn, VExpr.inst, iterFn_inst hI, S_inst_eq]

theorem iterFn_ty {step n : VExpr} (hstep : env.HasType [] step (.forallE fn2Ty fn2Ty))
    (hn : Tm env Γ n) : env.HasType Γ (iterFn step n) fn2Ty := by
  refine natRecU_ty inert_fn2Ty (by decide) (by decide) (fun _ => fn2Ty_ty)
    (.lam Obj.natT (.lam Obj.natT Obj.zeroTy)) ?_ hn
  refine .lam Obj.natT (.lam fn2Ty_ty ?_)
  have hs := hstep.weak0 (Γ := fn2Ty :: nat :: Γ)
  have := HasType.app hs (.bvar .zero)
  rwa [inert_fn2Ty.inst] at this

theorem srecFn_ty {step e γ : VExpr} (hstep : env.HasType [] step (.forallE fn2Ty fn2Ty))
    (he : Tm env Γ e) (hγ : Tm env Γ γ) : Tm env Γ (srecFn step e γ) := by
  have h1 := HasType.app (iterFn_ty hstep (STy he)) he
  rw [inert_fn1Ty.inst] at h1
  have h2 := HasType.app h1 hγ
  rwa [nat_inst] at h2

theorem srecFnLam_ty {step : VExpr} (hstep : env.HasType [] step (.forallE fn2Ty fn2Ty)) :
    env.HasType Γ (srecFnLam step) fn2Ty :=
  .lam Obj.natT (.lam Obj.natT (srecFn_ty hstep (.bvar (.succ .zero)) (.bvar .zero)))

theorem iterFn_succ_df {step n : VExpr} (hI : Inert step)
    (hstep : env.HasType [] step (.forallE fn2Ty fn2Ty)) (hn : Tm env Γ n) :
    env.IsDefEq Γ (iterFn step (S n)) (.app step (iterFn step n)) fn2Ty := by
  have hs_ty : env.HasType Γ (.lam nat (.lam fn2Ty (.app step (.bvar 0))))
      (.forallE nat (.forallE fn2Ty fn2Ty)) := by
    refine .lam Obj.natT (.lam fn2Ty_ty ?_)
    have hs := hstep.weak0 (Γ := fn2Ty :: nat :: Γ)
    have := HasType.app hs (.bvar .zero)
    rwa [inert_fn2Ty.inst] at this
  have h1 := natRecU_succ inert_fn2Ty (by decide) (by decide) (fun _ => fn2Ty_ty)
    (.lam Obj.natT (.lam Obj.natT Obj.zeroTy)) hs_ty hn
  have hinner : env.HasType (nat :: Γ) (.lam fn2Ty (.app step (.bvar 0))) (.forallE fn2Ty fn2Ty) := by
    refine .lam fn2Ty_ty ?_
    have hs := hstep.weak0 (Γ := fn2Ty :: nat :: Γ)
    have := HasType.app hs (.bvar .zero)
    rwa [inert_fn2Ty.inst] at this
  have hb1 : env.IsDefEq Γ (.app (.lam nat (.lam fn2Ty (.app step (.bvar 0)))) n)
      (.lam fn2Ty (.app step (.bvar 0))) (.forallE fn2Ty fn2Ty) := by
    have := IsDefEq.beta hinner hn
    simpa only [VExpr.inst, inert_fn2Ty.inst, hI.inst, instVar, Nat.zero_lt_succ, ite_true] using this
  have hrec := iterFn_ty hstep hn
  have hbody : env.HasType (fn2Ty :: Γ) (.app step (.bvar 0)) fn2Ty := by
    have hs := hstep.weak0 (Γ := fn2Ty :: Γ)
    have := HasType.app hs (.bvar .zero)
    rwa [inert_fn2Ty.inst] at this
  have hb2 : env.IsDefEq Γ (.app (.app (.lam nat (.lam fn2Ty (.app step (.bvar 0)))) n) (iterFn step n))
      (.app step (iterFn step n)) fn2Ty := by
    have h2 := IsDefEq.appDF hb1 hrec
    have h3 := IsDefEq.beta hbody hrec
    simpa only [VExpr.inst, inert_fn2Ty.inst, hI.inst, instVar, Nat.lt_irrefl, ite_false, ite_true,
      VExpr.liftN_zero] using h2.trans h3
  exact h1.trans hb2

private theorem app2_fn_ty {f e γ : VExpr}
    (hf : env.HasType Γ f fn2Ty) (he : Tm env Γ e) (hγ : Tm env Γ γ) :
    Tm env Γ (.app (.app f e) γ) := by
  have t1 := HasType.app hf he; rw [inert_fn1Ty.inst] at t1
  have t2 := HasType.app t1 hγ; rwa [nat_inst] at t2

private theorem step_fn_ty {step f : VExpr}
    (hstep : env.HasType [] step (.forallE fn2Ty fn2Ty)) (hf : env.HasType Γ f fn2Ty) :
    env.HasType Γ (.app step f) fn2Ty := by
  have t := HasType.app (hstep.weak0 (Γ := Γ)) hf
  rwa [inert_fn2Ty.inst] at t

theorem app2_df_nat {f g e γ : VExpr}
    (hfg : env.IsDefEq Γ f g fn2Ty) (he : Tm env Γ e) (hγ : Tm env Γ γ) :
    Thm env Γ (.app (.app f e) γ =ₒ .app (.app g e) γ) := by
  have h1 := IsDefEq.appDF hfg he
  rw [inert_fn1Ty.inst] at h1
  have h2 := IsDefEq.appDF h1 hγ
  rw [nat_inst] at h2
  exact Thm.ofDefEq h2

/-- Stability of `iterFn step`: once `e < n`, `iterFn step n e γ =ₒ srecFn step e γ`. -/
theorem iterFn_stable {step : VExpr} (hI : Inert step)
    (hstep : env.HasType [] step (.forallE fn2Ty fn2Ty))
    (hext : ∀ {Δ : List VExpr} {f g e γ : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ γ →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ γ', .app (.app f.lift.lift e') γ' =ₒ .app (.app g.lift.lift e') γ') →
      Thm env Δ (.app (.app (.app step f) e) γ =ₒ .app (.app (.app step g) e) γ)) :
    Thm env [] (∀ₒ e, ∀ₒ n, e <ₒ n →ₒ ∀ₒ γ, .app (.app (iterFn step n) e) γ =ₒ srecFn step e γ) := by
  let P : VExpr := ∀ₒ n, .bvar 1 <ₒ n →ₒ ∀ₒ γ, .app (.app (iterFn step n) (.bvar 2)) γ =ₒ srecFn step (.bvar 2) γ
  have hP : env.HasType [nat] P (.sort .zero) := by
    refine allTy (impTy (by otype) (allTy (EqNTy ?_ ?_)))
    · exact app2_fn_ty (iterFn_ty hstep (.bvar (.succ .zero)))
        (.bvar (.succ (.succ .zero))) (.bvar .zero)
    · exact srecFn_ty hstep (.bvar (.succ (.succ .zero))) (.bvar .zero)
  refine Thm.sind hP (Thm.introH (belowTy hP) fun ih0 => ?_)
  have hgoal : Thm env (below P :: nat :: []) (∀ₒ n, .bvar 2 <ₒ n →ₒ ∀ₒ γ,
      .app (.app (iterFn step n) (.bvar 3)) γ =ₒ srecFn step (.bvar 3) γ) := by
    refine Thm.allI (Thm.introH (by otype) fun hlt => Thm.allI ?_)
    let Δ := [nat, (.bvar 2 <ₒ .bvar 0), nat, below P, nat]
    have heT : Tm env Δ (.bvar 4) := by otype
    have hnT : Tm env Δ (.bvar 2) := by otype
    have hγT : Tm env Δ (.bvar 0) := by otype
    have hlt' : Thm env Δ (.bvar 4 <ₒ .bvar 2) := by
      have h := hlt.weak (A := nat)
      simpa only [Δ, VExpr.lift, EqN_liftN, sub_liftN_eq, zero_liftN, S_liftN_eq,
        VExpr.liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, reduceIte] using h
    have hpos : Thm env Δ (zero <ₒ .bvar 2) :=
      lt_of_le_of_lt Obj.zeroTy heT hnT (zero_le heT) hlt'
    have hnS : Thm env Δ (.bvar 2 =ₒ S (sub (.bvar 2) (lit 1))) :=
      Thm.symm (by otype) hnT (succ_sub_one_of_pos hnT hpos)
    have hem : Thm env Δ (.bvar 4 ≤ₒ sub (.bvar 2) (lit 1)) := by
      refine le_of_succ_le_succ heT (by otype) ?_
      orw [succ_sub_one_of_pos hnT hpos]; exact hlt'
    have ih : Thm env Δ (∀ₒ e', e' <ₒ .bvar 5 →ₒ ∀ₒ n, e' <ₒ n →ₒ ∀ₒ γ',
        .app (.app (iterFn step n) e') γ' =ₒ srecFn step e' γ') := by
      have h1 := Thm.weakL [nat, (.bvar 2 <ₒ .bvar 0), nat] ih0
      simpa only [Δ, P, below, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
        all_liftN, imp_liftN, EqN_liftN, VExpr.lift, VExpr.liftN, liftVar, iterFn_liftN hI,
        srecFn_liftN hI, sub_liftN_eq, zero_liftN, S_liftN_eq, Nat.reduceAdd, Nat.reduceLT, reduceIte] using h1
    have hagree : Thm env Δ (∀ₒ e', e' <ₒ .bvar 5 →ₒ ∀ₒ γ',
        .app (.app (iterFn step (sub (.bvar 4) (lit 1))) e') γ' =ₒ
        .app (.app (iterFn step (.bvar 6)) e') γ') := by
      refine Thm.allI (Thm.introH (by otype) fun he'lt => Thm.allI ?_)
      let Δ1 := nat :: (.bvar 0 <ₒ .bvar 5) :: nat :: Δ
      have he'lt' : Thm env Δ1 (.bvar 2 <ₒ .bvar 7) := by
        have h := he'lt.weak (A := nat)
        simpa only [Δ1, VExpr.lift, EqN_liftN, sub_liftN_eq, zero_liftN, S_liftN_eq,
          VExpr.liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, reduceIte] using h
      have hem1 : Thm env Δ1 (.bvar 7 ≤ₒ sub (.bvar 5) (lit 1)) := by
        have h := Thm.weakL [nat, (.bvar 0 <ₒ .bvar 5), nat] hem
        simpa only [Δ1, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
          EqN_liftN, sub_liftN_eq, zero_liftN, S_liftN_eq, lit_liftN, VExpr.liftN, liftVar,
          Nat.reduceAdd, Nat.reduceLT, reduceIte] using h
      have he'm : Thm env Δ1 (.bvar 2 <ₒ sub (.bvar 5) (lit 1)) :=
        lt_of_lt_of_le (by otype) (by otype) (by otype) he'lt' hem1
      have ih1 : Thm env Δ1 (∀ₒ e', e' <ₒ .bvar 8 →ₒ ∀ₒ n, e' <ₒ n →ₒ ∀ₒ γ',
          .app (.app (iterFn step n) e') γ' =ₒ srecFn step e' γ') := by
        have h := Thm.weakL [nat, (.bvar 0 <ₒ .bvar 5), nat] ih
        simpa only [Δ1, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
          all_liftN, imp_liftN, EqN_liftN, VExpr.liftN, liftVar, iterFn_liftN hI, srecFn_liftN hI,
          sub_liftN_eq, zero_liftN, S_liftN_eq, Nat.reduceAdd, Nat.reduceLT, reduceIte] using h
      have s1 := Thm.allE ih1 (by otype : Tm env Δ1 (.bvar 2))
      simp only [imp_inst, all_inst, EqN_inst, VExpr.inst, instVar, iterFn_inst hI, srecFn_inst hI,
        sub_inst_eq, zero_inst, S_inst_eq, VExpr.liftN_zero, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceLT, Nat.reduceEqDiff, reduceIte, ite_true, ite_false] at s1
      have s2 := s1.mp he'lt'
      have hb2i : ∀ u, (((VExpr.bvar 2).liftN 2 0).inst u 1).inst (.bvar 0) 0 = .bvar 2 := fun u => by
        rw [inst_liftN_hi_eq_s (.bvar 2) u 1 0 1 (by omega) (by omega), inst_lift]
      have hL : Thm env Δ1 (.app (.app (iterFn step (sub (.bvar 5) (lit 1))) (.bvar 2)) (.bvar 0) =ₒ
          srecFn step (.bvar 2) (.bvar 0)) := by
        have a1 := Thm.allE s2 (by otype : Tm env Δ1 (sub (.bvar 5) (lit 1)))
        simp only [imp_inst, all_inst, EqN_inst, VExpr.inst, instVar, iterFn_inst hI, srecFn_inst hI,
          sub_inst_eq, zero_inst, S_inst_eq, lit_inst, VExpr.liftN_zero, Nat.reduceAdd,
          Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff, reduceIte, ite_true, ite_false] at a1
        have a2 := Thm.allE (a1.mp he'm) (by otype : Tm env Δ1 (.bvar 0))
        have hs1 : ((sub (.bvar 5) (lit 1)).liftN 1 0).inst (.bvar 0) 0 = sub (.bvar 5) (lit 1) := inst_lift _ _
        simpa only [EqN_inst, VExpr.inst, instVar, iterFn_inst hI, srecFn_inst hI, VExpr.liftN_zero,
          hs1, hb2i, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff, reduceIte,
          ite_true, ite_false] using a2
      have hR : Thm env Δ1 (.app (.app (iterFn step (.bvar 7)) (.bvar 2)) (.bvar 0) =ₒ
          srecFn step (.bvar 2) (.bvar 0)) := by
        have a1 := Thm.allE s2 (by otype : Tm env Δ1 (.bvar 7))
        simp only [imp_inst, all_inst, EqN_inst, VExpr.inst, instVar, iterFn_inst hI, srecFn_inst hI,
          sub_inst_eq, zero_inst, S_inst_eq, VExpr.liftN_zero, Nat.reduceAdd, Nat.reduceSub,
          Nat.reduceLT, Nat.reduceEqDiff, reduceIte, ite_true, ite_false] at a1
        have a2 := Thm.allE (a1.mp he'lt') (by otype : Tm env Δ1 (.bvar 0))
        have hb7 : ((VExpr.bvar 7).liftN 1 0).inst (.bvar 0) 0 = .bvar 7 := inst_lift _ _
        simpa only [EqN_inst, VExpr.inst, instVar, iterFn_inst hI, srecFn_inst hI, VExpr.liftN_zero,
          hb7, hb2i, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff, reduceIte,
          ite_true, ite_false] using a2
      have hres := Thm.trans
        (app2_fn_ty (iterFn_ty hstep (by otype : Tm env Δ1 (sub (.bvar 5) (lit 1))))
          (by otype : Tm env Δ1 (.bvar 2)) (by otype : Tm env Δ1 (.bvar 0)))
        (srecFn_ty hstep (by otype : Tm env Δ1 (.bvar 2)) (by otype : Tm env Δ1 (.bvar 0)))
        (app2_fn_ty (iterFn_ty hstep (by otype : Tm env Δ1 (.bvar 7)))
          (by otype : Tm env Δ1 (.bvar 2)) (by otype : Tm env Δ1 (.bvar 0)))
        hL (Thm.symm
          (app2_fn_ty (iterFn_ty hstep (by otype : Tm env Δ1 (.bvar 7)))
            (by otype : Tm env Δ1 (.bvar 2)) (by otype : Tm env Δ1 (.bvar 0)))
          (srecFn_ty hstep (by otype : Tm env Δ1 (.bvar 2)) (by otype : Tm env Δ1 (.bvar 0))) hR)
      simpa only [Δ1, EqN_liftN, iterFn_liftN hI, sub_liftN_eq, lit_liftN, VExpr.liftN, liftVar,
        Nat.reduceAdd, Nat.reduceLT, reduceIte, ite_true, ite_false] using hres
    have hstepEq := hext (iterFn_ty hstep (by otype : Tm env Δ (sub (.bvar 2) (lit 1))))
      (iterFn_ty hstep heT) heT hγT (by
        simpa only [VExpr.lift, iterFn_liftN hI, sub_liftN_eq, lit_liftN, VExpr.liftN, liftVar,
          Nat.reduceAdd, Nat.reduceLT, reduceIte] using hagree)
    have h1 := app2_df_nat (iterFn_succ_df hI hstep (by otype : Tm env Δ (sub (.bvar 2) (lit 1)))) heT hγT
    have h2 := app2_df_nat (iterFn_succ_df hI hstep heT) heT hγT
    have hL : Thm env Δ (.app (.app (iterFn step (.bvar 2)) (.bvar 4)) (.bvar 0) =ₒ
        .app (.app (iterFn step (S (sub (.bvar 2) (lit 1)))) (.bvar 4)) (.bvar 0)) := by
      have hM : env.HasType (nat :: Δ)
          (.app (.app (iterFn step (.bvar 3)) (.bvar 5)) (.bvar 1) =ₒ
           .app (.app (iterFn step (.bvar 0)) (.bvar 5)) (.bvar 1)) (.sort .zero) :=
        EqNTy
          (app2_fn_ty (iterFn_ty hstep (by otype : Tm env (nat :: Δ) (.bvar 3)))
            (by otype : Tm env (nat :: Δ) (.bvar 5)) (by otype : Tm env (nat :: Δ) (.bvar 1)))
          (app2_fn_ty (iterFn_ty hstep (by otype : Tm env (nat :: Δ) (.bvar 0)))
            (by otype : Tm env (nat :: Δ) (.bvar 5)) (by otype : Tm env (nat :: Δ) (.bvar 1)))
      have hr := Thm.refl (app2_fn_ty (iterFn_ty hstep hnT) heT hγT)
      have hs := Thm.subst hM hnS hnT (by otype)
        (by simpa only [EqN_inst, VExpr.inst, iterFn_inst hI, instVar, Nat.reduceLT, Nat.reduceEqDiff,
          Nat.reduceSub, reduceIte, ite_true, ite_false, VExpr.liftN_zero] using hr)
      simpa only [EqN_inst, VExpr.inst, iterFn_inst hI, instVar, Nat.reduceLT, Nat.reduceEqDiff,
        Nat.reduceSub, reduceIte, ite_true, ite_false, VExpr.liftN_zero] using hs
    have htm1 := app2_fn_ty (iterFn_ty hstep hnT) heT hγT
    have htm2 := app2_fn_ty (iterFn_ty hstep (by otype : Tm env Δ (S (sub (.bvar 2) (lit 1))))) heT hγT
    have htm3 := app2_fn_ty (step_fn_ty hstep (iterFn_ty hstep (by otype : Tm env Δ (sub (.bvar 2) (lit 1))))) heT hγT
    have htm4 := app2_fn_ty (step_fn_ty hstep (iterFn_ty hstep heT)) heT hγT
    have hres := Thm.trans htm1 htm2 (srecFn_ty hstep heT hγT) hL
      (Thm.trans htm2 htm3 (srecFn_ty hstep heT hγT) h1
        (Thm.trans htm3 htm4 (srecFn_ty hstep heT hγT) hstepEq
          (Thm.symm (srecFn_ty hstep heT hγT) htm4 h2)))
    simpa only [Δ, EqN_liftN, iterFn_liftN hI, srecFn_liftN hI, VExpr.liftN, liftVar,
      Nat.reduceAdd, Nat.reduceLT, reduceIte, ite_true, ite_false] using hres
  simpa only [P, VExpr.lift, all_liftN, imp_liftN, EqN_liftN, iterFn_liftN hI, srecFn_liftN hI,
    sub_liftN_eq, zero_liftN, S_liftN_eq, VExpr.liftN, liftVar, Nat.reduceAdd, Nat.reduceLT,
    reduceIte, ite_true, ite_false] using hgoal

/-- Fixed-point unfolding equation: `srecFn step e γ =ₒ step (srecFnLam step) e γ`. -/
theorem srecFn_unfold {step e γ : VExpr} (hI : Inert step)
    (hstep : env.HasType [] step (.forallE fn2Ty fn2Ty))
    (hext : ∀ {Δ : List VExpr} {f g e γ : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ γ →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ γ', .app (.app f.lift.lift e') γ' =ₒ .app (.app g.lift.lift e') γ') →
      Thm env Δ (.app (.app (.app step f) e) γ =ₒ .app (.app (.app step g) e) γ))
    (he : Tm env Γ e) (hγ : Tm env Γ γ) :
    Thm env Γ (srecFn step e γ =ₒ .app (.app (.app step (srecFnLam step)) e) γ) := by
  have h1 := app2_df_nat (iterFn_succ_df hI hstep he) he hγ
  have hstab := (iterFn_stable hI hstep hext).weak0 (Γ := Γ)
  have hagree : Thm env Γ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ γ',
      .app (.app (iterFn step e).lift.lift e') γ' =ₒ .app (.app (srecFnLam step).lift.lift e') γ') := by
    refine Thm.allI (Thm.introH (by otype) fun hlt => Thm.allI ?_)
    let Δ1 := nat :: (.bvar 0 <ₒ e.lift) :: nat :: Γ
    have hlt' : Thm env Δ1 (.bvar 2 <ₒ e.liftN 3 0) := by
      have h := hlt.weak (A := nat)
      simpa only [Δ1, VExpr.lift, VExpr.liftN_liftN, sub_liftN_eq, zero_liftN, S_liftN_eq,
        EqN_liftN, VExpr.liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, reduceIte] using h
    have hst := Thm.weakL [nat, (.bvar 0 <ₒ e.lift), nat] hstab
    have s1 := Thm.allE hst (by otype : Tm env Δ1 (.bvar 2))
    simp only [List.length_cons, List.length_nil, all_liftN, imp_liftN, EqN_liftN, all_inst,
      imp_inst, EqN_inst, VExpr.inst, instVar, iterFn_liftN hI, srecFn_liftN hI, iterFn_inst hI,
      srecFn_inst hI, sub_liftN_eq, zero_liftN, S_liftN_eq, sub_inst_eq, zero_inst, S_inst_eq,
      VExpr.liftN, liftVar, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff,
      reduceIte, ite_true, ite_false] at s1
    have he3 : Tm env Δ1 (e.liftN 3 0) := by
      have := weakNat (B := nat) (weakNat (B := .bvar 0 <ₒ e.lift) (weakNat (B := nat) he))
      simpa only [Δ1, VExpr.lift, VExpr.liftN_liftN] using this
    have s2 := Thm.allE s1 he3
    simp only [all_inst, imp_inst, EqN_inst, VExpr.inst, instVar, iterFn_inst hI, srecFn_inst hI,
      sub_inst_eq, zero_inst, S_inst_eq, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
      Nat.reduceEqDiff, reduceIte, ite_true, ite_false, VExpr.liftN_zero] at s2
    have s3 := Thm.allE (s2.mp hlt') (by otype : Tm env Δ1 (.bvar 0))
    have hL : Thm env Δ1 (.app (.app (iterFn step (e.liftN 3 0)) (.bvar 2)) (.bvar 0) =ₒ
        srecFn step (.bvar 2) (.bvar 0)) := by
      have he3i : ((e.liftN 3 0).liftN 1 0).inst (.bvar 0) 0 = e.liftN 3 0 := inst_lift _ _
      simpa only [Δ1, List.cons_append, List.nil_append, EqN_inst, VExpr.inst, instVar,
        iterFn_inst hI, srecFn_inst hI, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff,
        reduceIte, ite_true, ite_false, VExpr.liftN_zero, he3i] using s3
    have hlam : Thm env Δ1 (.app (.app (srecFnLam step) (.bvar 2)) (.bvar 0) =ₒ
        srecFn step (.bvar 2) (.bvar 0)) := by
      have hbody1 : env.HasType (nat :: Δ1) (.lam nat (srecFn step (.bvar 1) (.bvar 0))) fn1Ty :=
        .lam Obj.natT (srecFn_ty hstep (.bvar (.succ .zero)) (.bvar .zero))
      have hb1 := IsDefEq.beta hbody1 (by otype : Tm env Δ1 (.bvar 2))
      simp only [VExpr.inst, inert_fn1Ty.inst, srecFn_inst hI, instVar, Nat.reduceLT,
        Nat.reduceEqDiff, Nat.reduceSub, reduceIte, ite_true, ite_false, VExpr.liftN_zero] at hb1
      have hbody2 : env.HasType (nat :: Δ1) (srecFn step (.bvar 3) (.bvar 0)) nat :=
        srecFn_ty hstep (.bvar (.succ (.succ (.succ .zero)))) (.bvar .zero)
      have hb2 := IsDefEq.beta hbody2 (by otype : Tm env Δ1 (.bvar 0))
      have h2 := (IsDefEq.appDF hb1 (by otype : Tm env Δ1 (.bvar 0))).trans hb2
      simpa only [srecFnLam, VExpr.inst, nat_inst, srecFn_inst hI, instVar, Nat.reduceLT,
        Nat.reduceEqDiff, Nat.reduceSub, reduceIte, ite_true, ite_false, VExpr.liftN_zero] using Thm.ofDefEq h2
    have hlam_l : ∀ m k, (srecFnLam step).liftN m k = srecFnLam step := fun m k => by
      simp only [srecFnLam, VExpr.liftN, nat_liftN, srecFn_liftN hI, liftVar, Nat.zero_lt_succ,
        show 1 < k + 1 + 1 by omega, ite_true]
    have he3g : (e.liftN 2 0).liftN 1 1 = e.liftN 3 0 :=
      liftN_liftN_ge_s e 2 1 0 1 (by omega) (by omega)
    have hres := Thm.trans
      (app2_fn_ty (iterFn_ty hstep he3) (by otype) (by otype))
      (srecFn_ty hstep (by otype) (by otype))
      (app2_fn_ty (srecFnLam_ty hstep (Γ := Δ1)) (by otype) (by otype))
      hL (Thm.symm (app2_fn_ty (srecFnLam_ty hstep (Γ := Δ1)) (by otype) (by otype))
        (srecFn_ty hstep (by otype) (by otype)) hlam)
    simpa only [Δ1, VExpr.lift, EqN_liftN, iterFn_liftN hI, VExpr.liftN_liftN, VExpr.liftN,
      liftVar, hlam_l, he3g, Nat.reduceAdd, Nat.reduceLT, reduceIte, ite_true, ite_false] using hres
  have h2 := hext (iterFn_ty hstep he) (srecFnLam_ty hstep) he hγ hagree
  exact Thm.trans (srecFn_ty hstep he hγ)
    (app2_fn_ty (step_fn_ty hstep (iterFn_ty hstep he)) he hγ)
    (app2_fn_ty (step_fn_ty hstep (srecFnLam_ty hstep)) he hγ) h1 h2

/-! ### `↔ₒ` equivalence helpers -/

theorem iff_refl {P : VExpr} (hP : env.HasType Γ P (.sort .zero)) :
    Thm env Γ (P ↔ₒ P) :=
  Thm.conjI (impTy hP hP) (impTy hP hP) (Thm.introH hP id) (Thm.introH hP id)

theorem iff_symm {P Q : VExpr}
    (hP : env.HasType Γ P (.sort .zero)) (hQ : env.HasType Γ Q (.sort .zero))
    (h : Thm env Γ (P ↔ₒ Q)) : Thm env Γ (Q ↔ₒ P) :=
  Thm.conjI (impTy hQ hP) (impTy hP hQ)
    (Thm.conjE2 (impTy hP hQ) (impTy hQ hP) h)
    (Thm.conjE1 (impTy hP hQ) (impTy hQ hP) h)

theorem iff_trans {P Q R : VExpr}
    (hP : env.HasType Γ P (.sort .zero)) (hQ : env.HasType Γ Q (.sort .zero))
    (hR : env.HasType Γ R (.sort .zero))
    (h1 : Thm env Γ (P ↔ₒ Q)) (h2 : Thm env Γ (Q ↔ₒ R)) : Thm env Γ (P ↔ₒ R) := by
  have h1a := Thm.conjE1 (impTy hP hQ) (impTy hQ hP) h1
  have h1b := Thm.conjE2 (impTy hP hQ) (impTy hQ hP) h1
  have h2a := Thm.conjE1 (impTy hQ hR) (impTy hR hQ) h2
  have h2b := Thm.conjE2 (impTy hQ hR) (impTy hR hQ) h2
  refine Thm.conjI (impTy hP hR) (impTy hR hP) ?_ ?_
  · refine Thm.introH hP fun hp => ?_
    have w1 : Thm env (P :: Γ) (P.lift →ₒ Q.lift) := by
      simpa only [VExpr.lift, imp_liftN] using h1a.weak (A := P)
    have w2 : Thm env (P :: Γ) (Q.lift →ₒ R.lift) := by
      simpa only [VExpr.lift, imp_liftN] using h2a.weak (A := P)
    exact w2.mp (w1.mp hp)
  · refine Thm.introH hR fun hr => ?_
    have w1 : Thm env (R :: Γ) (R.lift →ₒ Q.lift) := by
      simpa only [VExpr.lift, imp_liftN] using h2b.weak (A := R)
    have w2 : Thm env (R :: Γ) (Q.lift →ₒ P.lift) := by
      simpa only [VExpr.lift, imp_liftN] using h1b.weak (A := R)
    exact w2.mp (w1.mp hr)

private theorem app3_rel_ty {f e a b : VExpr}
    (hf : env.HasType Γ f rel3Ty) (he : Tm env Γ e) (ha : Tm env Γ a) (hb : Tm env Γ b) :
    env.HasType Γ (.app (.app (.app f e) a) b) (.sort .zero) := by
  have t1 := HasType.app hf he; rw [inert_rel2Ty.inst] at t1
  have t2 := HasType.app t1 ha; simp only [VExpr.inst, nat_inst] at t2
  have t3 := HasType.app t2 hb; simpa only [VExpr.inst] using t3

private theorem step_rel_ty {step f : VExpr}
    (hstep : env.HasType [] step (.forallE rel3Ty rel3Ty)) (hf : env.HasType Γ f rel3Ty) :
    env.HasType Γ (.app step f) rel3Ty := by
  have t := HasType.app (hstep.weak0 (Γ := Γ)) hf
  rwa [inert_rel3Ty.inst] at t

theorem app3_df_prop {f g e a b : VExpr}
    (hfg : env.IsDefEq Γ f g rel3Ty) (he : Tm env Γ e) (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Thm env Γ (.app (.app (.app f e) a) b ↔ₒ .app (.app (.app g e) a) b) := by
  have h1 := IsDefEq.appDF hfg he
  rw [inert_rel2Ty.inst] at h1
  have h2 := IsDefEq.appDF h1 ha
  simp only [VExpr.inst, nat_inst] at h2
  have h3 := IsDefEq.appDF h2 hb
  simp only [VExpr.inst] at h3
  have hL := app3_rel_ty hfg.hasType.1 he ha hb
  have hR := app3_rel_ty hfg.hasType.2 he ha hb
  refine Thm.conjI (impTy hL hR) (impTy hR hL) ?_ ?_
  · exact Thm.introH hL fun hx => hx.conv (IsDefEq.weak h3)
  · exact Thm.introH hR fun hx => hx.conv (IsDefEq.weak h3).symm

/-! ### Bounded strong recursion for `Nat → Nat → Nat → Prop` (`srecProp`) -/

/-- `n`-step iterate of a closed step functional `step : rel3Ty → rel3Ty`. -/
def iterProp (step n : VExpr) : VExpr :=
  natRecU u3 rel3Ty (.lam nat (.lam nat (.lam nat (zero =ₒ zero))))
    (.lam nat (.lam rel3Ty (.app step (.bvar 0)))) n

/-- Strong recursion predicate `srecProp step e a b := iterProp step (S e) e a b`. -/
def srecProp (step e a b : VExpr) : VExpr :=
  .app (.app (.app (iterProp step (S e)) e) a) b

/-- The `rel3Ty` lambda wrapper of `srecProp step`. -/
def srecPropLam (step : VExpr) : VExpr :=
  .lam nat (.lam nat (.lam nat (srecProp step (.bvar 2) (.bvar 1) (.bvar 0))))

theorem iterProp_liftN {step n : VExpr} (hI : Inert step) (m k : Nat) :
    (iterProp step n).liftN m k = iterProp step (n.liftN m k) := by
  simp only [iterProp, natRecU_liftN inert_rel3Ty, VExpr.liftN, nat_liftN, EqN_liftN,
    zero_liftN, inert_rel3Ty.liftN, hI.liftN, liftVar, Nat.zero_lt_succ, ite_true]

theorem iterProp_inst {step n x : VExpr} (hI : Inert step) (k : Nat) :
    (iterProp step n).inst x k = iterProp step (n.inst x k) := by
  simp only [iterProp, natRecU_inst inert_rel3Ty, VExpr.inst, nat_inst, EqN_inst,
    zero_inst, inert_rel3Ty.inst, hI.inst, instVar, Nat.zero_lt_succ, ite_true]

theorem srecProp_liftN {step e a b : VExpr} (hI : Inert step) (m k : Nat) :
    (srecProp step e a b).liftN m k = srecProp step (e.liftN m k) (a.liftN m k) (b.liftN m k) := by
  simp only [srecProp, VExpr.liftN, iterProp_liftN hI, S_liftN_eq]

theorem srecProp_inst {step e a b x : VExpr} (hI : Inert step) (k : Nat) :
    (srecProp step e a b).inst x k = srecProp step (e.inst x k) (a.inst x k) (b.inst x k) := by
  simp only [srecProp, VExpr.inst, iterProp_inst hI, S_inst_eq]

theorem iterProp_ty {step n : VExpr} (hstep : env.HasType [] step (.forallE rel3Ty rel3Ty))
    (hn : Tm env Γ n) : env.HasType Γ (iterProp step n) rel3Ty := by
  refine natRecU_ty inert_rel3Ty (by decide) (by decide) (fun _ => rel3Ty_ty)
    (.lam Obj.natT (.lam Obj.natT (.lam Obj.natT (EqNTy Obj.zeroTy Obj.zeroTy)))) ?_ hn
  refine .lam Obj.natT (.lam rel3Ty_ty ?_)
  have hs := hstep.weak0 (Γ := rel3Ty :: nat :: Γ)
  have := HasType.app hs (.bvar .zero)
  rwa [inert_rel3Ty.inst] at this

theorem srecProp_ty {step e a b : VExpr} (hstep : env.HasType [] step (.forallE rel3Ty rel3Ty))
    (he : Tm env Γ e) (ha : Tm env Γ a) (hb : Tm env Γ b) :
    env.HasType Γ (srecProp step e a b) (.sort .zero) :=
  app3_rel_ty (iterProp_ty hstep (STy he)) he ha hb

theorem srecPropLam_ty {step : VExpr} (hstep : env.HasType [] step (.forallE rel3Ty rel3Ty)) :
    env.HasType Γ (srecPropLam step) rel3Ty :=
  .lam Obj.natT (.lam Obj.natT (.lam Obj.natT
    (srecProp_ty hstep (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero)) (.bvar .zero))))

theorem iterProp_succ_df {step n : VExpr} (hI : Inert step)
    (hstep : env.HasType [] step (.forallE rel3Ty rel3Ty)) (hn : Tm env Γ n) :
    env.IsDefEq Γ (iterProp step (S n)) (.app step (iterProp step n)) rel3Ty := by
  have hs_ty : env.HasType Γ (.lam nat (.lam rel3Ty (.app step (.bvar 0))))
      (.forallE nat (.forallE rel3Ty rel3Ty)) := by
    refine .lam Obj.natT (.lam rel3Ty_ty ?_)
    have hs := hstep.weak0 (Γ := rel3Ty :: nat :: Γ)
    have := HasType.app hs (.bvar .zero)
    rwa [inert_rel3Ty.inst] at this
  have h1 := natRecU_succ inert_rel3Ty (by decide) (by decide) (fun _ => rel3Ty_ty)
    (.lam Obj.natT (.lam Obj.natT (.lam Obj.natT (EqNTy Obj.zeroTy Obj.zeroTy)))) hs_ty hn
  have hinner : env.HasType (nat :: Γ) (.lam rel3Ty (.app step (.bvar 0))) (.forallE rel3Ty rel3Ty) := by
    refine .lam rel3Ty_ty ?_
    have hs := hstep.weak0 (Γ := rel3Ty :: nat :: Γ)
    have := HasType.app hs (.bvar .zero)
    rwa [inert_rel3Ty.inst] at this
  have hb1 : env.IsDefEq Γ (.app (.lam nat (.lam rel3Ty (.app step (.bvar 0)))) n)
      (.lam rel3Ty (.app step (.bvar 0))) (.forallE rel3Ty rel3Ty) := by
    have := IsDefEq.beta hinner hn
    simpa only [VExpr.inst, inert_rel3Ty.inst, hI.inst, instVar, Nat.zero_lt_succ, ite_true] using this
  have hrec := iterProp_ty hstep hn
  have hbody : env.HasType (rel3Ty :: Γ) (.app step (.bvar 0)) rel3Ty := by
    have hs := hstep.weak0 (Γ := rel3Ty :: Γ)
    have := HasType.app hs (.bvar .zero)
    rwa [inert_rel3Ty.inst] at this
  have hb2 : env.IsDefEq Γ (.app (.app (.lam nat (.lam rel3Ty (.app step (.bvar 0)))) n) (iterProp step n))
      (.app step (iterProp step n)) rel3Ty := by
    have h2 := IsDefEq.appDF hb1 hrec
    have h3 := IsDefEq.beta hbody hrec
    simpa only [VExpr.inst, inert_rel3Ty.inst, hI.inst, instVar, Nat.lt_irrefl, ite_false, ite_true,
      VExpr.liftN_zero] using h2.trans h3
  exact h1.trans hb2

/-- Stability of `iterProp step`: once `e < n`, `iterProp step n e a b ↔ₒ srecProp step e a b`. -/
theorem iterProp_stable {step : VExpr} (hI : Inert step)
    (hstep : env.HasType [] step (.forallE rel3Ty rel3Ty))
    (hext : ∀ {Δ : List VExpr} {f g e a b : VExpr},
      env.HasType Δ f rel3Ty → env.HasType Δ g rel3Ty → Tm env Δ e → Tm env Δ a → Tm env Δ b →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ a', ∀ₒ b',
        .app (.app (.app f.lift.lift.lift e') a') b' ↔ₒ
        .app (.app (.app g.lift.lift.lift e') a') b') →
      Thm env Δ (.app (.app (.app (.app step f) e) a) b ↔ₒ
        .app (.app (.app (.app step g) e) a) b)) :
    Thm env [] (∀ₒ e, ∀ₒ n, e <ₒ n →ₒ ∀ₒ a, ∀ₒ b,
      .app (.app (.app (iterProp step n) e) a) b ↔ₒ srecProp step e a b) := by
  let P : VExpr := ∀ₒ n, .bvar 1 <ₒ n →ₒ ∀ₒ a, ∀ₒ b,
    .app (.app (.app (iterProp step n) (.bvar 3)) a) b ↔ₒ srecProp step (.bvar 3) a b
  have hP : env.HasType [nat] P (.sort .zero) := by
    refine allTy (impTy (by otype) (allTy (allTy ?_)))
    have hL := app3_rel_ty (iterProp_ty hstep (by otype : Tm env [nat, nat, nat, nat] (.bvar 2)))
      (by otype : Tm env [nat, nat, nat, nat] (.bvar 3))
      (by otype : Tm env [nat, nat, nat, nat] (.bvar 1))
      (by otype : Tm env [nat, nat, nat, nat] (.bvar 0))
    have hR := srecProp_ty hstep (by otype : Tm env [nat, nat, nat, nat] (.bvar 3))
      (by otype : Tm env [nat, nat, nat, nat] (.bvar 1))
      (by otype : Tm env [nat, nat, nat, nat] (.bvar 0))
    exact conjTy (impTy hL hR) (impTy hR hL)
  refine Thm.sind hP (Thm.introH (belowTy hP) fun ih0 => ?_)
  have hgoal : Thm env (below P :: nat :: []) (∀ₒ n, .bvar 2 <ₒ n →ₒ ∀ₒ a, ∀ₒ b,
      .app (.app (.app (iterProp step n) (.bvar 4)) a) b ↔ₒ srecProp step (.bvar 4) a b) := by
    refine Thm.allI (Thm.introH (by otype) fun hlt => Thm.allI (Thm.allI ?_))
    let Δ := [nat, nat, (.bvar 2 <ₒ .bvar 0), nat, below P, nat]
    have heT : Tm env Δ (.bvar 5) := by otype
    have hnT : Tm env Δ (.bvar 3) := by otype
    have haT : Tm env Δ (.bvar 1) := by otype
    have hbT : Tm env Δ (.bvar 0) := by otype
    have hlt' : Thm env Δ (.bvar 5 <ₒ .bvar 3) := by
      have h := Thm.weakL [nat, nat] hlt
      simpa only [Δ, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
        EqN_liftN, sub_liftN_eq, zero_liftN, S_liftN_eq, VExpr.lift, VExpr.liftN, liftVar,
        Nat.reduceAdd, Nat.reduceLT, reduceIte] using h
    have hpos : Thm env Δ (zero <ₒ .bvar 3) :=
      lt_of_le_of_lt Obj.zeroTy heT hnT (zero_le heT) hlt'
    have hnS : Thm env Δ (.bvar 3 =ₒ S (sub (.bvar 3) (lit 1))) :=
      Thm.symm (by otype) hnT (succ_sub_one_of_pos hnT hpos)
    have hem : Thm env Δ (.bvar 5 ≤ₒ sub (.bvar 3) (lit 1)) := by
      refine le_of_succ_le_succ heT (by otype) ?_
      orw [succ_sub_one_of_pos hnT hpos]; exact hlt'
    have ih : Thm env Δ (∀ₒ e', e' <ₒ .bvar 6 →ₒ ∀ₒ n, e' <ₒ n →ₒ ∀ₒ a', ∀ₒ b',
        .app (.app (.app (iterProp step n) e') a') b' ↔ₒ srecProp step e' a' b') := by
      have h1 := Thm.weakL [nat, nat, (.bvar 2 <ₒ .bvar 0), nat] ih0
      simpa only [Δ, P, below, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
        all_liftN, imp_liftN, iff_liftN, EqN_liftN, VExpr.lift, VExpr.liftN, liftVar,
        iterProp_liftN hI, srecProp_liftN hI, sub_liftN_eq, zero_liftN, S_liftN_eq,
        Nat.reduceAdd, Nat.reduceLT, reduceIte] using h1
    have hagree : Thm env Δ (∀ₒ e', e' <ₒ .bvar 6 →ₒ ∀ₒ a', ∀ₒ b',
        .app (.app (.app (iterProp step (sub (.bvar 6) (lit 1))) e') a') b' ↔ₒ
        .app (.app (.app (iterProp step (.bvar 8)) e') a') b') := by
      refine Thm.allI (Thm.introH (by otype) fun he'lt => Thm.allI (Thm.allI ?_))
      let Δ1 := nat :: nat :: (.bvar 0 <ₒ .bvar 6) :: nat :: Δ
      have he'lt' : Thm env Δ1 (.bvar 3 <ₒ .bvar 9) := by
        have h := Thm.weakL [nat, nat] he'lt
        simpa only [Δ1, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
          EqN_liftN, sub_liftN_eq, zero_liftN, S_liftN_eq, VExpr.lift, VExpr.liftN, liftVar,
          Nat.reduceAdd, Nat.reduceLT, reduceIte] using h
      have hem1 : Thm env Δ1 (.bvar 9 ≤ₒ sub (.bvar 7) (lit 1)) := by
        have h := Thm.weakL [nat, nat, (.bvar 0 <ₒ .bvar 6), nat] hem
        simpa only [Δ1, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
          EqN_liftN, sub_liftN_eq, zero_liftN, S_liftN_eq, lit_liftN, VExpr.liftN, liftVar,
          Nat.reduceAdd, Nat.reduceLT, reduceIte] using h
      have he'm : Thm env Δ1 (.bvar 3 <ₒ sub (.bvar 7) (lit 1)) :=
        lt_of_lt_of_le (by otype) (by otype) (by otype) he'lt' hem1
      have ih1 : Thm env Δ1 (∀ₒ e', e' <ₒ .bvar 10 →ₒ ∀ₒ n, e' <ₒ n →ₒ ∀ₒ a', ∀ₒ b',
          .app (.app (.app (iterProp step n) e') a') b' ↔ₒ srecProp step e' a' b') := by
        have h := Thm.weakL [nat, nat, (.bvar 0 <ₒ .bvar 6), nat] ih
        simpa only [Δ1, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
          all_liftN, imp_liftN, iff_liftN, EqN_liftN, VExpr.liftN, liftVar, iterProp_liftN hI,
          srecProp_liftN hI, sub_liftN_eq, zero_liftN, S_liftN_eq, Nat.reduceAdd, Nat.reduceLT,
          reduceIte] using h
      have s1 := Thm.allE ih1 (by otype : Tm env Δ1 (.bvar 3))
      simp only [imp_inst, all_inst, iff_inst, EqN_inst, VExpr.inst, instVar, iterProp_inst hI,
        srecProp_inst hI, sub_inst_eq, zero_inst, S_inst_eq, VExpr.liftN_zero, Nat.reduceAdd,
        Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at s1
      have s2 := s1.mp he'lt'
      have hb3i : ∀ u, ((((VExpr.bvar 3).liftN 3 0).inst u 2).inst (.bvar 1) 1).inst (.bvar 0) 0 = .bvar 3 := fun u => by
        rw [inst_liftN_hi_eq_s (.bvar 3) u 2 0 2 (by omega) (by omega),
            inst_liftN_hi_eq_s (.bvar 3) (.bvar 1) 1 0 1 (by omega) (by omega), inst_lift]
      have hb1i : ((VExpr.bvar 1).liftN 1 0).inst (.bvar 0) 0 = .bvar 1 := inst_lift _ _
      have hL : Thm env Δ1 (.app (.app (.app (iterProp step (sub (.bvar 7) (lit 1))) (.bvar 3)) (.bvar 1)) (.bvar 0) ↔ₒ
          srecProp step (.bvar 3) (.bvar 1) (.bvar 0)) := by
        have a1 := Thm.allE s2 (by otype : Tm env Δ1 (sub (.bvar 7) (lit 1)))
        simp only [imp_inst, all_inst, iff_inst, EqN_inst, VExpr.inst, instVar, iterProp_inst hI,
          srecProp_inst hI, sub_inst_eq, zero_inst, S_inst_eq, VExpr.liftN_zero, Nat.reduceAdd,
          Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at a1
        have a2 := Thm.allE (a1.mp he'm) (by otype : Tm env Δ1 (.bvar 1))
        simp only [all_inst, iff_inst, VExpr.inst, instVar, iterProp_inst hI, srecProp_inst hI,
          Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at a2
        have a3 := Thm.allE a2 (by otype : Tm env Δ1 (.bvar 0))
        have hs2 : (((sub (.bvar 7) (lit 1)).liftN 2 0).inst (.bvar 1) 1).inst (.bvar 0) 0 = sub (.bvar 7) (lit 1) := by
          rw [inst_liftN_hi_eq_s _ (.bvar 1) 1 0 1 (by omega) (by omega), inst_lift]
        simpa only [iff_inst, VExpr.inst, instVar, iterProp_inst hI, srecProp_inst hI, VExpr.liftN_zero,
          hs2, hb3i, hb1i, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff,
          ite_true, ite_false] using a3
      have hR : Thm env Δ1 (.app (.app (.app (iterProp step (.bvar 9)) (.bvar 3)) (.bvar 1)) (.bvar 0) ↔ₒ
          srecProp step (.bvar 3) (.bvar 1) (.bvar 0)) := by
        have a1 := Thm.allE s2 (by otype : Tm env Δ1 (.bvar 9))
        simp only [imp_inst, all_inst, iff_inst, EqN_inst, VExpr.inst, instVar, iterProp_inst hI,
          srecProp_inst hI, sub_inst_eq, zero_inst, S_inst_eq, VExpr.liftN_zero, Nat.reduceAdd,
          Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at a1
        have a2 := Thm.allE (a1.mp he'lt') (by otype : Tm env Δ1 (.bvar 1))
        simp only [all_inst, iff_inst, VExpr.inst, instVar, iterProp_inst hI, srecProp_inst hI,
          Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at a2
        have a3 := Thm.allE a2 (by otype : Tm env Δ1 (.bvar 0))
        have hb9 : (((VExpr.bvar 9).liftN 2 0).inst (.bvar 1) 1).inst (.bvar 0) 0 = .bvar 9 := by
          rw [inst_liftN_hi_eq_s (.bvar 9) (.bvar 1) 1 0 1 (by omega) (by omega), inst_lift]
        simpa only [iff_inst, VExpr.inst, instVar, iterProp_inst hI, srecProp_inst hI, VExpr.liftN_zero,
          hb9, hb3i, hb1i, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff,
          ite_true, ite_false] using a3
      have hres := iff_trans
        (app3_rel_ty (iterProp_ty hstep (by otype : Tm env Δ1 (sub (.bvar 7) (lit 1))))
          (by otype : Tm env Δ1 (.bvar 3)) (by otype : Tm env Δ1 (.bvar 1)) (by otype : Tm env Δ1 (.bvar 0)))
        (srecProp_ty hstep (by otype : Tm env Δ1 (.bvar 3)) (by otype : Tm env Δ1 (.bvar 1)) (by otype : Tm env Δ1 (.bvar 0)))
        (app3_rel_ty (iterProp_ty hstep (by otype : Tm env Δ1 (.bvar 9)))
          (by otype : Tm env Δ1 (.bvar 3)) (by otype : Tm env Δ1 (.bvar 1)) (by otype : Tm env Δ1 (.bvar 0)))
        hL (iff_symm
          (app3_rel_ty (iterProp_ty hstep (by otype : Tm env Δ1 (.bvar 9)))
            (by otype : Tm env Δ1 (.bvar 3)) (by otype : Tm env Δ1 (.bvar 1)) (by otype : Tm env Δ1 (.bvar 0)))
          (srecProp_ty hstep (by otype : Tm env Δ1 (.bvar 3)) (by otype : Tm env Δ1 (.bvar 1)) (by otype : Tm env Δ1 (.bvar 0))) hR)
      simpa only [Δ1, iff_liftN, iterProp_liftN hI, sub_liftN_eq, lit_liftN, VExpr.liftN, liftVar,
        Nat.reduceAdd, Nat.reduceLT, reduceIte, ite_true, ite_false] using hres
    have hstepEq := hext (iterProp_ty hstep (by otype : Tm env Δ (sub (.bvar 3) (lit 1))))
      (iterProp_ty hstep heT) heT haT hbT (by
        simpa only [VExpr.lift, iterProp_liftN hI, sub_liftN_eq, lit_liftN, VExpr.liftN, liftVar,
          Nat.reduceAdd, Nat.reduceLT, reduceIte] using hagree)
    have h1 := app3_df_prop (iterProp_succ_df hI hstep (by otype : Tm env Δ (sub (.bvar 3) (lit 1)))) heT haT hbT
    have h2 := app3_df_prop (iterProp_succ_df hI hstep heT) heT haT hbT
    have hL : Thm env Δ (.app (.app (.app (iterProp step (.bvar 3)) (.bvar 5)) (.bvar 1)) (.bvar 0) ↔ₒ
        .app (.app (.app (iterProp step (S (sub (.bvar 3) (lit 1)))) (.bvar 5)) (.bvar 1)) (.bvar 0)) := by
      have hM : env.HasType (nat :: Δ)
          (.app (.app (.app (iterProp step (.bvar 4)) (.bvar 6)) (.bvar 2)) (.bvar 1) ↔ₒ
           .app (.app (.app (iterProp step (.bvar 0)) (.bvar 6)) (.bvar 2)) (.bvar 1)) (.sort .zero) := by
        have t1 := app3_rel_ty (iterProp_ty hstep (by otype : Tm env (nat :: Δ) (.bvar 4)))
          (by otype : Tm env (nat :: Δ) (.bvar 6)) (by otype : Tm env (nat :: Δ) (.bvar 2)) (by otype : Tm env (nat :: Δ) (.bvar 1))
        have t2 := app3_rel_ty (iterProp_ty hstep (by otype : Tm env (nat :: Δ) (.bvar 0)))
          (by otype : Tm env (nat :: Δ) (.bvar 6)) (by otype : Tm env (nat :: Δ) (.bvar 2)) (by otype : Tm env (nat :: Δ) (.bvar 1))
        exact conjTy (impTy t1 t2) (impTy t2 t1)
      have hr := iff_refl (app3_rel_ty (iterProp_ty hstep hnT) heT haT hbT)
      have hs := Thm.subst hM hnS hnT (by otype)
        (by simpa only [iff_inst, VExpr.inst, iterProp_inst hI, instVar, Nat.reduceLT, Nat.reduceEqDiff,
          Nat.reduceSub, reduceIte, ite_true, ite_false, VExpr.liftN_zero] using hr)
      simpa only [iff_inst, VExpr.inst, iterProp_inst hI, instVar, Nat.reduceLT, Nat.reduceEqDiff,
        Nat.reduceSub, reduceIte, ite_true, ite_false, VExpr.liftN_zero] using hs
    have hp1 := app3_rel_ty (iterProp_ty hstep hnT) heT haT hbT
    have hp2 := app3_rel_ty (iterProp_ty hstep (by otype : Tm env Δ (S (sub (.bvar 3) (lit 1))))) heT haT hbT
    have hp3 := app3_rel_ty (step_rel_ty hstep (iterProp_ty hstep (by otype : Tm env Δ (sub (.bvar 3) (lit 1))))) heT haT hbT
    have hp4 := app3_rel_ty (step_rel_ty hstep (iterProp_ty hstep heT)) heT haT hbT
    have hp5 := srecProp_ty hstep heT haT hbT
    have hres := iff_trans hp1 hp2 hp5 hL
      (iff_trans hp2 hp3 hp5 h1
        (iff_trans hp3 hp4 hp5 hstepEq (iff_symm hp5 hp4 h2)))
    simpa only [Δ, iff_liftN, iterProp_liftN hI, srecProp_liftN hI, VExpr.liftN, liftVar,
      Nat.reduceAdd, Nat.reduceLT, reduceIte, ite_true, ite_false] using hres
  simpa only [P, VExpr.lift, all_liftN, imp_liftN, iff_liftN, EqN_liftN, iterProp_liftN hI,
    srecProp_liftN hI, sub_liftN_eq, zero_liftN, S_liftN_eq, VExpr.liftN, liftVar, Nat.reduceAdd,
    Nat.reduceLT, reduceIte, ite_true, ite_false] using hgoal

/-- Fixed-point unfolding equation: `srecProp step e a b ↔ₒ step (srecPropLam step) e a b`. -/
theorem srecProp_unfold {step e a b : VExpr} (hI : Inert step)
    (hstep : env.HasType [] step (.forallE rel3Ty rel3Ty))
    (hext : ∀ {Δ : List VExpr} {f g e a b : VExpr},
      env.HasType Δ f rel3Ty → env.HasType Δ g rel3Ty → Tm env Δ e → Tm env Δ a → Tm env Δ b →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ a', ∀ₒ b',
        .app (.app (.app f.lift.lift.lift e') a') b' ↔ₒ
        .app (.app (.app g.lift.lift.lift e') a') b') →
      Thm env Δ (.app (.app (.app (.app step f) e) a) b ↔ₒ
        .app (.app (.app (.app step g) e) a) b))
    (he : Tm env Γ e) (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Thm env Γ (srecProp step e a b ↔ₒ .app (.app (.app (.app step (srecPropLam step)) e) a) b) := by
  have h1 := app3_df_prop (iterProp_succ_df hI hstep he) he ha hb
  have hstab := (iterProp_stable hI hstep hext).weak0 (Γ := Γ)
  have hagree : Thm env Γ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ a', ∀ₒ b',
      .app (.app (.app (iterProp step e).lift.lift.lift e') a') b' ↔ₒ
      .app (.app (.app (srecPropLam step).lift.lift.lift e') a') b') := by
    refine Thm.allI (Thm.introH (by otype) fun hlt => Thm.allI (Thm.allI ?_))
    let Δ1 := nat :: nat :: (.bvar 0 <ₒ e.lift) :: nat :: Γ
    have hlt' : Thm env Δ1 (.bvar 3 <ₒ e.liftN 4 0) := by
      have h := Thm.weakL [nat, nat] hlt
      simpa only [Δ1, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
        VExpr.lift, VExpr.liftN_liftN, sub_liftN_eq, zero_liftN, S_liftN_eq, EqN_liftN,
        VExpr.liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, reduceIte] using h
    have hst := Thm.weakL [nat, nat, (.bvar 0 <ₒ e.lift), nat] hstab
    have s1 := Thm.allE hst (by otype : Tm env Δ1 (.bvar 3))
    simp only [List.length_cons, List.length_nil, all_liftN, imp_liftN, iff_liftN, EqN_liftN,
      all_inst, imp_inst, iff_inst, EqN_inst, VExpr.inst, instVar, iterProp_liftN hI,
      srecProp_liftN hI, iterProp_inst hI, srecProp_inst hI, sub_liftN_eq, zero_liftN, S_liftN_eq,
      sub_inst_eq, zero_inst, S_inst_eq, VExpr.liftN, liftVar, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at s1
    have he4 : Tm env Δ1 (e.liftN 4 0) := by
      have := weakNat (B := nat) (weakNat (B := nat) (weakNat (B := .bvar 0 <ₒ e.lift) (weakNat (B := nat) he)))
      simpa only [Δ1, VExpr.lift, VExpr.liftN_liftN] using this
    have s2 := Thm.allE s1 he4
    simp only [all_inst, imp_inst, iff_inst, EqN_inst, VExpr.inst, instVar, iterProp_inst hI,
      srecProp_inst hI, sub_inst_eq, zero_inst, S_inst_eq, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false, VExpr.liftN_zero] at s2
    have s3 := Thm.allE (s2.mp hlt') (by otype : Tm env Δ1 (.bvar 1))
    simp only [all_inst, iff_inst, VExpr.inst, instVar, iterProp_inst hI, srecProp_inst hI,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at s3
    have s4 := Thm.allE s3 (by otype : Tm env Δ1 (.bvar 0))
    have hL : Thm env Δ1 (.app (.app (.app (iterProp step (e.liftN 4 0)) (.bvar 3)) (.bvar 1)) (.bvar 0) ↔ₒ
        srecProp step (.bvar 3) (.bvar 1) (.bvar 0)) := by
      have he4i : (((e.liftN 4 0).liftN 2 0).inst (.bvar 1) 1).inst (.bvar 0) 0 = e.liftN 4 0 := by
        rw [inst_liftN_hi_eq_s (e.liftN 4 0) (.bvar 1) 1 0 1 (by omega) (by omega), inst_lift]
      have hb1i : ((VExpr.bvar 1).liftN 1 0).inst (.bvar 0) 0 = .bvar 1 := inst_lift _ _
      simpa only [Δ1, List.cons_append, List.nil_append, iff_inst, VExpr.inst, instVar,
        iterProp_inst hI, srecProp_inst hI, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
        Nat.reduceEqDiff, reduceIte, ite_true, ite_false, VExpr.liftN_zero, he4i, hb1i] using s4
    have hlam : Thm env Δ1 (.app (.app (.app (srecPropLam step) (.bvar 3)) (.bvar 1)) (.bvar 0) ↔ₒ
        srecProp step (.bvar 3) (.bvar 1) (.bvar 0)) := by
      have hbody1 : env.HasType (nat :: Δ1)
          (.lam nat (.lam nat (srecProp step (.bvar 2) (.bvar 1) (.bvar 0)))) rel2Ty :=
        .lam Obj.natT (.lam Obj.natT
          (srecProp_ty hstep (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero)) (.bvar .zero)))
      have hb1 := IsDefEq.beta hbody1 (by otype : Tm env Δ1 (.bvar 3))
      simp only [VExpr.inst, inert_rel2Ty.inst, srecProp_inst hI, instVar,
        Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false] at hb1
      have hbody2 : env.HasType (nat :: Δ1) (.lam nat (srecProp step (.bvar 5) (.bvar 1) (.bvar 0)))
          (.forallE nat (.sort .zero)) :=
        .lam Obj.natT (srecProp_ty hstep (by otype) (by otype) (by otype))
      have hb2 := IsDefEq.beta hbody2 (by otype : Tm env Δ1 (.bvar 1))
      simp only [VExpr.inst, nat_inst, srecProp_inst hI, instVar, Nat.reduceLT,
        Nat.reduceEqDiff, Nat.reduceSub, reduceIte, ite_true, ite_false, VExpr.liftN_zero] at hb2
      have hbody3 : env.HasType (nat :: Δ1) (srecProp step (.bvar 4) (.bvar 2) (.bvar 0)) (.sort .zero) :=
        srecProp_ty hstep (by otype) (by otype) (by otype)
      have hb3 := IsDefEq.beta hbody3 (by otype : Tm env Δ1 (.bvar 0))
      simp only [VExpr.inst, srecProp_inst hI, instVar, Nat.reduceLT, Nat.reduceEqDiff,
        Nat.reduceSub, reduceIte, ite_true, ite_false, VExpr.liftN_zero] at hb3
      have h2 := (IsDefEq.appDF hb1 (by otype : Tm env Δ1 (.bvar 1))).trans hb2
      have h3 := (IsDefEq.appDF h2 (by otype : Tm env Δ1 (.bvar 0))).trans hb3
      have tL := app3_rel_ty (srecPropLam_ty hstep (Γ := Δ1))
        (by otype : Tm env Δ1 (.bvar 3)) (by otype : Tm env Δ1 (.bvar 1)) (by otype : Tm env Δ1 (.bvar 0))
      have tR := srecProp_ty hstep (Γ := Δ1)
        (by otype : Tm env Δ1 (.bvar 3)) (by otype : Tm env Δ1 (.bvar 1)) (by otype : Tm env Δ1 (.bvar 0))
      refine Thm.conjI (impTy tL tR) (impTy tR tL) ?_ ?_
      · exact Thm.introH tL fun hx => hx.conv (IsDefEq.weak h3)
      · exact Thm.introH tR fun hx => hx.conv (IsDefEq.weak h3).symm
    have hlam_l : ∀ m k, (srecPropLam step).liftN m k = srecPropLam step := fun m k => by
      simp only [srecPropLam, VExpr.liftN, nat_liftN, srecProp_liftN hI, liftVar, Nat.zero_lt_succ,
        show 1 < k + 1 + 1 + 1 by omega, show 2 < k + 1 + 1 + 1 by omega, ite_true]
    have he4g : (e.liftN 3 0).liftN 1 2 = e.liftN 4 0 :=
      liftN_liftN_ge_s e 3 1 0 2 (by omega) (by omega)
    have hres := iff_trans
      (app3_rel_ty (iterProp_ty hstep he4) (by otype) (by otype) (by otype))
      (srecProp_ty hstep (by otype) (by otype) (by otype))
      (app3_rel_ty (srecPropLam_ty hstep (Γ := Δ1)) (by otype) (by otype) (by otype))
      hL (iff_symm (app3_rel_ty (srecPropLam_ty hstep (Γ := Δ1)) (by otype) (by otype) (by otype))
        (srecProp_ty hstep (by otype) (by otype) (by otype)) hlam)
    simpa only [Δ1, VExpr.lift, iff_liftN, iterProp_liftN hI, VExpr.liftN_liftN, VExpr.liftN,
      liftVar, hlam_l, he4g, Nat.reduceAdd, Nat.reduceLT, reduceIte, ite_true, ite_false] using hres
  have h2 := hext (iterProp_ty hstep he) (srecPropLam_ty hstep) he ha hb hagree
  exact iff_trans
    (srecProp_ty hstep he ha hb)
    (app3_rel_ty (step_rel_ty hstep (iterProp_ty hstep he)) he ha hb)
    (app3_rel_ty (step_rel_ty hstep (srecPropLam_ty hstep)) he ha hb)
    h1 h2

end
end Incomplete.SRec
