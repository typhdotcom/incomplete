import Incomplete.Int.SRec
import Incomplete.Int.CertStruct
import Incomplete.Int.Friedman

/-!
# Object-level Friedman primitives: `ElT`, level lists, `flevelT`, and `SortsOKT`

All definitions and proofs run inside any `ObjEnv env` (in particular `bounded natEnv`), using
`SRec.ifzB`, `SRec.natRecU`, and `SRec.srecFn` rather than course-of-values `PR` codes:
- `ifzT`, `eqzT`, `disp7`: branching and 7-way expression-tag dispatch on `Nat`;
- `ElT encA P`, `trueST`, `trueIT`, plus `liftT`/`instT`-invariance for any closed `VExpr`;
- Level-list primitives `nthLvlT`, `dropLvlT`, `insLvlT`, `delLvlT`, `lenListT` with exact
  commutation laws;
- `flevelT e γ`: object-level syntactic level mirroring `Friedman.flevel`, with constructor
  equations and `liftT`/`instT` commutation (`flevelT_lift1`, `flevelT_lift_zero`, `flevelT_inst`);
- `sortsOKT e`: object-level `SortsOK` (`0` = OK, `1` = fail), with `liftT`/`instT` preservation.
-/

namespace Incomplete.FriedmanObj
open Lean4Lean
open VExpr Typing Obj PR CertRules ExprPR ExprComm CtxPR SRec CertStruct

/-! ### `ifzT`, `eqzT`, and 7-way dispatch `disp7` -/

/-- `Nat`-valued conditional `if c = 0 then a else b`. -/
def ifzT (c a b : VExpr) : VExpr := ifzB nat c a b

/-- `Nat`-valued equality test `|a - b| = (a - b) + (b - a)` (`0` iff `a = b`). -/
def eqzT (a b : VExpr) : VExpr := add (sub a b) (sub b a)

/-- 7-way dispatch on `r ∈ {0..6}` returning `c0..c6 : Nat`. -/
def disp7 (r c0 c1 c2 c3 c4 c5 c6 : VExpr) : VExpr :=
  ifzT r c0 <|
  ifzT (sub r (lit 1)) c1 <|
  ifzT (sub r (lit 2)) c2 <|
  ifzT (sub r (lit 3)) c3 <|
  ifzT (sub r (lit 4)) c4 <|
  ifzT (sub r (lit 5)) c5 c6

/-- Encoded Friedman continuation wrapper `El A P = (P → A) → A` (for closed `A`). -/
def ElT (encA : Nat) (P : VExpr) : VExpr :=
  tagT 7 5 (pair (tagT 7 5 (pair P (numT encA))) (numT encA))

/-- Encoded `trueS`. -/
def trueST : VExpr := numT (encExpr trueS)

/-- Encoded `trueI`. -/
def trueIT : VExpr := numT (encExpr trueI)

/-- Head and tail of a `0 / S (pair h t)` encoded list. -/
def hdL (L : VExpr) : VExpr := fst (sub L (lit 1))
def tlL (L : VExpr) : VExpr := snd (sub L (lit 1))

section SimpLemmas
variable {n k : Nat} {c a b r c0 c1 c2 c3 c4 c5 c6 x L P : VExpr} {encA : Nat}

@[obj_simp] theorem ifzT_liftN : (ifzT c a b).liftN n k = ifzT (c.liftN n k) (a.liftN n k) (b.liftN n k) :=
  ifzB_liftN Inert.nat n k

@[obj_simp] theorem ifzT_inst : (ifzT c a b).inst x k = ifzT (c.inst x k) (a.inst x k) (b.inst x k) :=
  ifzB_inst Inert.nat k

@[obj_simp] theorem eqzT_liftN : (eqzT a b).liftN n k = eqzT (a.liftN n k) (b.liftN n k) := by
  simp only [eqzT, obj_simp]

@[obj_simp] theorem eqzT_inst : (eqzT a b).inst x k = eqzT (a.inst x k) (b.inst x k) := by
  simp only [eqzT, obj_simp]

@[obj_simp] theorem disp7_liftN :
    (disp7 r c0 c1 c2 c3 c4 c5 c6).liftN n k =
      disp7 (r.liftN n k) (c0.liftN n k) (c1.liftN n k) (c2.liftN n k)
        (c3.liftN n k) (c4.liftN n k) (c5.liftN n k) (c6.liftN n k) := by
  simp only [disp7, ifzT_liftN, sub_liftN, lit_liftN]

@[obj_simp] theorem disp7_inst :
    (disp7 r c0 c1 c2 c3 c4 c5 c6).inst x k =
      disp7 (r.inst x k) (c0.inst x k) (c1.inst x k) (c2.inst x k)
        (c3.inst x k) (c4.inst x k) (c5.inst x k) (c6.inst x k) := by
  simp only [disp7, ifzT_inst, sub_inst, lit_inst]

@[obj_simp] theorem ElT_liftN : (ElT encA P).liftN n k = ElT encA (P.liftN n k) := by
  simp only [ElT, tagT, numT_liftN, obj_simp]

@[obj_simp] theorem ElT_inst : (ElT encA P).inst x k = ElT encA (P.inst x k) := by
  simp only [ElT, tagT, numT_inst, obj_simp]

@[obj_simp] theorem trueST_liftN : trueST.liftN n k = trueST := numT_liftN _
@[obj_simp] theorem trueST_inst : trueST.inst x k = trueST := numT_inst _
@[obj_simp] theorem trueIT_liftN : trueIT.liftN n k = trueIT := numT_liftN _
@[obj_simp] theorem trueIT_inst : trueIT.inst x k = trueIT := numT_inst _

@[obj_simp] theorem hdL_liftN : (hdL L).liftN n k = hdL (L.liftN n k) := by
  simp only [hdL, obj_simp]
@[obj_simp] theorem hdL_inst : (hdL L).inst x k = hdL (L.inst x k) := by
  simp only [hdL, obj_simp]
@[obj_simp] theorem tlL_liftN : (tlL L).liftN n k = tlL (L.liftN n k) := by
  simp only [tlL, obj_simp]
@[obj_simp] theorem tlL_inst : (tlL L).inst x k = tlL (L.inst x k) := by
  simp only [tlL, obj_simp]

@[obj_simp] theorem levT_liftN : (levT L).liftN n k = levT (L.liftN n k) := by
  simp only [levT, obj_simp]
@[obj_simp] theorem levT_inst : (levT L).inst x k = levT (L.inst x k) := by
  simp only [levT, obj_simp]
@[obj_simp] theorem le1T_liftN : (le1T L).liftN n k = le1T (L.liftN n k) := by
  simp only [le1T, obj_simp]
@[obj_simp] theorem le1T_inst : (le1T L).inst x k = le1T (L.inst x k) := by
  simp only [le1T, obj_simp]

private theorem inst_liftN_hi_eq_f : ∀ (e a : VExpr) (m k j : Nat), k ≤ j → j ≤ k + m →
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
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_f f a m k j hkj hjm,
      inst_liftN_hi_eq_f b a m k j hkj hjm]
  | .lam A b, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_f A a m k j hkj hjm,
      inst_liftN_hi_eq_f b a m (k + 1) (j + 1) (by omega) (by omega)]
  | .forallE A b, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_f A a m k j hkj hjm,
      inst_liftN_hi_eq_f b a m (k + 1) (j + 1) (by omega) (by omega)]
  | .proj _ _ e, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_f e a m k j hkj hjm]

theorem inst_inst_liftN2 (x a b : VExpr) : ((x.liftN 2 0).inst a 1).inst b 0 = x := by
  rw [inst_liftN_hi_eq_f x a 1 0 1 (Nat.zero_le _) (Nat.le_refl _)]
  exact inst_lift x b

end SimpLemmas

section BasicTyping
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem ifzTTy {c a b : VExpr} (hc : Tm env Γ c) (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Tm env Γ (ifzT c a b) :=
  ifzB_ty Inert.nat (fun _ => Obj.natT) hc ha hb

theorem eqzTTy {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) : Tm env Γ (eqzT a b) := by
  unfold eqzT; otype

theorem disp7Ty {r c0 c1 c2 c3 c4 c5 c6 : VExpr}
    (hr : Tm env Γ r) (h0 : Tm env Γ c0) (h1 : Tm env Γ c1) (h2 : Tm env Γ c2)
    (h3 : Tm env Γ c3) (h4 : Tm env Γ c4) (h5 : Tm env Γ c5) (h6 : Tm env Γ c6) :
    Tm env Γ (disp7 r c0 c1 c2 c3 c4 c5 c6) :=
  ifzTTy hr h0 (ifzTTy (by otype) h1 (ifzTTy (by otype) h2
    (ifzTTy (by otype) h3 (ifzTTy (by otype) h4 (ifzTTy (by otype) h5 h6)))))

theorem ElTTy {encA : Nat} {P : VExpr} (hP : Tm env Γ P) : Tm env Γ (ElT encA P) := by
  unfold ElT; otype

theorem trueSTTy : Tm env Γ trueST := by unfold trueST; otype
theorem trueITTy : Tm env Γ trueIT := by unfold trueIT; otype
theorem hdLTy {L : VExpr} (hL : Tm env Γ L) : Tm env Γ (hdL L) := by unfold hdL; otype
theorem tlLTy {L : VExpr} (hL : Tm env Γ L) : Tm env Γ (tlL L) := by unfold tlL; otype

end BasicTyping

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine ifzTTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine eqzTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine disp7Ty ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine ElTTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact trueSTTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact trueITTy)
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine hdLTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine tlLTy ?_) <;> otype))

section BasicLemmas
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 500000

theorem ifzT_zero {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Thm env Γ (ifzT zero a b =ₒ a) :=
  Thm.ofDefEq (ifzB_zero Inert.nat (fun _ => Obj.natT) ha hb)

theorem ifzT_succ {m a b : VExpr} (hm : Tm env Γ m) (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Thm env Γ (ifzT (S m) a b =ₒ b) :=
  Thm.ofDefEq (ifzB_succ Inert.nat (fun _ => Obj.natT) hm ha hb)

theorem ifzT_eq_zero {c a b : VExpr} (hc : Tm env Γ c) (ha : Tm env Γ a) (hb : Tm env Γ b)
    (h : Thm env Γ (c =ₒ zero)) : Thm env Γ (ifzT c a b =ₒ a) :=
  ifzB_nat_eq_zero hc ha hb h

theorem ifzT_eq_succ {c m a b : VExpr} (hc : Tm env Γ c) (hm : Tm env Γ m)
    (ha : Tm env Γ a) (hb : Tm env Γ b) (h : Thm env Γ (c =ₒ S m)) :
    Thm env Γ (ifzT c a b =ₒ b) :=
  ifzB_nat_eq_succ hc hm ha hb h

theorem ifzT_of_pos {c a b : VExpr} (hc : Tm env Γ c) (ha : Tm env Γ a) (hb : Tm env Γ b)
    (hpos : Thm env Γ (zero <ₒ c)) : Thm env Γ (ifzT c a b =ₒ b) :=
  ifzT_eq_succ hc (by otype) ha hb (Thm.symm (by otype) hc (succ_sub_one_of_pos hc hpos))

theorem ifzT_of_ne_zero {c a b : VExpr} (hc : Tm env Γ c) (ha : Tm env Γ a) (hb : Tm env Γ b)
    (hne : Thm env Γ (neg (c =ₒ zero))) : Thm env Γ (ifzT c a b =ₒ b) := by
  refine cases_zero_succ hc (by otype) ?_ ?_
  · ointro_c hz
    have hne1 := hne.weak (A := c =ₒ zero); onorm_c at hne1
    exact Thm.exfalso (hne1.mp hz) (by otype)
  · ointro_c; ointro_c hs
    exact ifzT_eq_succ (weakNat (weakNat hc)) (by otype) (weakNat (weakNat ha)) (weakNat (weakNat hb)) hs

theorem eqzT_eq_zero_of_eq {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (h : Thm env Γ (a =ₒ b)) : Thm env Γ (eqzT a b =ₒ zero) := by
  unfold eqzT; orw_ [h, sub_self hb, add_zero Obj.zeroTy]

theorem eq_of_eqzT_eq_zero {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (h : Thm env Γ (eqzT a b =ₒ zero)) : Thm env Γ (a =ₒ b) := by
  unfold eqzT at h
  have h1 : Thm env Γ (sub a b =ₒ zero) := by
    have hle : Thm env Γ (sub a b ≤ₒ zero) := by
      have := le_add_right (by otype : Tm env Γ (sub a b)) (by otype : Tm env Γ (sub b a))
      orw_ [h] at this; exact this
    exact le_zero (by otype) hle
  have h2 : Thm env Γ (sub b a =ₒ zero) := by
    have hle : Thm env Γ (sub b a ≤ₒ zero) := by
      have := le_add_left (by otype : Tm env Γ (sub b a)) (by otype : Tm env Γ (sub a b))
      orw_ [h] at this; exact this
    exact le_zero (by otype) hle
  exact le_antisymm ha hb h1 h2

theorem ifzT_eqzT_eq {a b t f : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (ht : Tm env Γ t) (hf : Tm env Γ f) (h : Thm env Γ (a =ₒ b)) :
    Thm env Γ (ifzT (eqzT a b) t f =ₒ t) :=
  ifzT_eq_zero (by otype) ht hf (eqzT_eq_zero_of_eq ha hb h)

theorem ifzT_eqzT_ne {a b t f : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (ht : Tm env Γ t) (hf : Tm env Γ f) (h : Thm env Γ (neg (a =ₒ b))) :
    Thm env Γ (ifzT (eqzT a b) t f =ₒ f) := by
  refine ifzT_of_ne_zero (by otype) ht hf ?_
  ointro_c hz
  have h1 := h.weak (A := eqzT a b =ₒ zero); onorm_c at h1
  exact h1.mp (eq_of_eqzT_eq_zero (weakNat ha) (weakNat hb) hz)

/-- Arithmetic helper: `lit a - lit b = lit (a - b)`. -/
theorem lit_sub (a b : Nat) : Thm env Γ (sub (lit a) (lit b) =ₒ lit (a - b)) := by
  have h := ev_lits (env := env) (Γ := Γ) subC [a, b]
  rw [subC_computes] at h
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at h
  orw_ [fn_ev, h]

private theorem lit_sub_succ (a b : Nat) (h : b < a) :
    Thm env Γ (sub (lit a) (lit b) =ₒ S (lit (a - b - 1))) := by
  have h1 := lit_sub (env := env) (Γ := Γ) a b
  have he : a - b = (a - b - 1) + 1 := by omega
  rw [he] at h1; exact h1

theorem disp7_0 {r c0 c1 c2 c3 c4 c5 c6 : VExpr}
    (hr : Tm env Γ r) (h0 : Tm env Γ c0) (h1 : Tm env Γ c1) (h2 : Tm env Γ c2)
    (h3 : Tm env Γ c3) (h4 : Tm env Γ c4) (h5 : Tm env Γ c5) (h6 : Tm env Γ c6)
    (heq : Thm env Γ (r =ₒ lit 0)) : Thm env Γ (disp7 r c0 c1 c2 c3 c4 c5 c6 =ₒ c0) := by
  unfold disp7; exact ifzT_eq_zero hr h0 (by otype) heq

theorem disp7_1 {r c0 c1 c2 c3 c4 c5 c6 : VExpr}
    (hr : Tm env Γ r) (h0 : Tm env Γ c0) (h1 : Tm env Γ c1) (h2 : Tm env Γ c2)
    (h3 : Tm env Γ c3) (h4 : Tm env Γ c4) (h5 : Tm env Γ c5) (h6 : Tm env Γ c6)
    (heq : Thm env Γ (r =ₒ lit 1)) : Thm env Γ (disp7 r c0 c1 c2 c3 c4 c5 c6 =ₒ c1) := by
  unfold disp7
  orw_ [ifzT_eq_succ hr (litTy 0) h0 (by otype) heq]
  exact ifzT_eq_zero (by otype) h1 (by otype) (by orw_ [heq, lit_sub 1 1])

theorem disp7_2 {r c0 c1 c2 c3 c4 c5 c6 : VExpr}
    (hr : Tm env Γ r) (h0 : Tm env Γ c0) (h1 : Tm env Γ c1) (h2 : Tm env Γ c2)
    (h3 : Tm env Γ c3) (h4 : Tm env Γ c4) (h5 : Tm env Γ c5) (h6 : Tm env Γ c6)
    (heq : Thm env Γ (r =ₒ lit 2)) : Thm env Γ (disp7 r c0 c1 c2 c3 c4 c5 c6 =ₒ c2) := by
  unfold disp7
  orw_ [ifzT_eq_succ hr (litTy 1) h0 (by otype) heq,
        ifzT_eq_succ (by otype) (litTy 0) h1 (by otype) (by orw_ [heq, lit_sub_succ 2 1 (by decide)])]
  exact ifzT_eq_zero (by otype) h2 (by otype) (by orw_ [heq, lit_sub 2 2])

theorem disp7_3 {r c0 c1 c2 c3 c4 c5 c6 : VExpr}
    (hr : Tm env Γ r) (h0 : Tm env Γ c0) (h1 : Tm env Γ c1) (h2 : Tm env Γ c2)
    (h3 : Tm env Γ c3) (h4 : Tm env Γ c4) (h5 : Tm env Γ c5) (h6 : Tm env Γ c6)
    (heq : Thm env Γ (r =ₒ lit 3)) : Thm env Γ (disp7 r c0 c1 c2 c3 c4 c5 c6 =ₒ c3) := by
  unfold disp7
  orw_ [ifzT_eq_succ hr (litTy 2) h0 (by otype) heq,
        ifzT_eq_succ (by otype) (litTy 1) h1 (by otype) (by orw_ [heq, lit_sub_succ 3 1 (by decide)]),
        ifzT_eq_succ (by otype) (litTy 0) h2 (by otype) (by orw_ [heq, lit_sub_succ 3 2 (by decide)])]
  exact ifzT_eq_zero (by otype) h3 (by otype) (by orw_ [heq, lit_sub 3 3])

theorem disp7_4 {r c0 c1 c2 c3 c4 c5 c6 : VExpr}
    (hr : Tm env Γ r) (h0 : Tm env Γ c0) (h1 : Tm env Γ c1) (h2 : Tm env Γ c2)
    (h3 : Tm env Γ c3) (h4 : Tm env Γ c4) (h5 : Tm env Γ c5) (h6 : Tm env Γ c6)
    (heq : Thm env Γ (r =ₒ lit 4)) : Thm env Γ (disp7 r c0 c1 c2 c3 c4 c5 c6 =ₒ c4) := by
  unfold disp7
  orw_ [ifzT_eq_succ hr (litTy 3) h0 (by otype) heq,
        ifzT_eq_succ (by otype) (litTy 2) h1 (by otype) (by orw_ [heq, lit_sub_succ 4 1 (by decide)]),
        ifzT_eq_succ (by otype) (litTy 1) h2 (by otype) (by orw_ [heq, lit_sub_succ 4 2 (by decide)]),
        ifzT_eq_succ (by otype) (litTy 0) h3 (by otype) (by orw_ [heq, lit_sub_succ 4 3 (by decide)])]
  exact ifzT_eq_zero (by otype) h4 (by otype) (by orw_ [heq, lit_sub 4 4])

theorem disp7_5 {r c0 c1 c2 c3 c4 c5 c6 : VExpr}
    (hr : Tm env Γ r) (h0 : Tm env Γ c0) (h1 : Tm env Γ c1) (h2 : Tm env Γ c2)
    (h3 : Tm env Γ c3) (h4 : Tm env Γ c4) (h5 : Tm env Γ c5) (h6 : Tm env Γ c6)
    (heq : Thm env Γ (r =ₒ lit 5)) : Thm env Γ (disp7 r c0 c1 c2 c3 c4 c5 c6 =ₒ c5) := by
  unfold disp7
  orw_ [ifzT_eq_succ hr (litTy 4) h0 (by otype) heq,
        ifzT_eq_succ (by otype) (litTy 3) h1 (by otype) (by orw_ [heq, lit_sub_succ 5 1 (by decide)]),
        ifzT_eq_succ (by otype) (litTy 2) h2 (by otype) (by orw_ [heq, lit_sub_succ 5 2 (by decide)]),
        ifzT_eq_succ (by otype) (litTy 1) h3 (by otype) (by orw_ [heq, lit_sub_succ 5 3 (by decide)]),
        ifzT_eq_succ (by otype) (litTy 0) h4 (by otype) (by orw_ [heq, lit_sub_succ 5 4 (by decide)])]
  exact ifzT_eq_zero (by otype) h5 (by otype) (by orw_ [heq, lit_sub 5 5])

theorem disp7_6 {r c0 c1 c2 c3 c4 c5 c6 : VExpr}
    (hr : Tm env Γ r) (h0 : Tm env Γ c0) (h1 : Tm env Γ c1) (h2 : Tm env Γ c2)
    (h3 : Tm env Γ c3) (h4 : Tm env Γ c4) (h5 : Tm env Γ c5) (h6 : Tm env Γ c6)
    (heq : Thm env Γ (r =ₒ lit 6)) : Thm env Γ (disp7 r c0 c1 c2 c3 c4 c5 c6 =ₒ c6) := by
  unfold disp7
  orw_ [ifzT_eq_succ hr (litTy 5) h0 (by otype) heq,
        ifzT_eq_succ (by otype) (litTy 4) h1 (by otype) (by orw_ [heq, lit_sub_succ 6 1 (by decide)]),
        ifzT_eq_succ (by otype) (litTy 3) h2 (by otype) (by orw_ [heq, lit_sub_succ 6 2 (by decide)]),
        ifzT_eq_succ (by otype) (litTy 2) h3 (by otype) (by orw_ [heq, lit_sub_succ 6 3 (by decide)]),
        ifzT_eq_succ (by otype) (litTy 1) h4 (by otype) (by orw_ [heq, lit_sub_succ 6 4 (by decide)]),
        ifzT_eq_succ (by otype) (litTy 0) h5 (by otype) (by orw_ [heq, lit_sub_succ 6 5 (by decide)])]

theorem ifzT_congr_c {c1 c2 a b : VExpr}
    (hc1 : Tm env Γ c1) (hc2 : Tm env Γ c2) (ha : Tm env Γ a) (hb : Tm env Γ b)
    (hc : Thm env Γ (c1 =ₒ c2)) : Thm env Γ (ifzT c1 a b =ₒ ifzT c2 a b) := by
  have h := Thm.congr (f := ifzT (.bvar 0) a.lift b.lift)
    (ifzTTy (.bvar .zero) (weakNat ha) (weakNat hb)) hc1 hc2 hc
  simpa only [ifzT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] using h

theorem ifzT_congr_a {c a1 a2 b : VExpr}
    (hc : Tm env Γ c) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hb : Tm env Γ b)
    (ha : Thm env Γ (a1 =ₒ a2)) : Thm env Γ (ifzT c a1 b =ₒ ifzT c a2 b) := by
  have h := Thm.congr (f := ifzT c.lift (.bvar 0) b.lift)
    (ifzTTy (weakNat hc) (.bvar .zero) (weakNat hb)) ha1 ha2 ha
  simpa only [ifzT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] using h

theorem ifzT_congr_b {c a b1 b2 : VExpr}
    (hc : Tm env Γ c) (ha : Tm env Γ a) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2)
    (hb : Thm env Γ (b1 =ₒ b2)) : Thm env Γ (ifzT c a b1 =ₒ ifzT c a b2) := by
  have h := Thm.congr (f := ifzT c.lift a.lift (.bvar 0))
    (ifzTTy (weakNat hc) (weakNat ha) (.bvar .zero)) hb1 hb2 hb
  simpa only [ifzT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] using h

theorem ifzT_congr {c a1 a2 b1 b2 : VExpr}
    (hc : Tm env Γ c) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2)
    (ha : Thm env Γ (a1 =ₒ a2)) (hb : Thm env Γ (b1 =ₒ b2)) :
    Thm env Γ (ifzT c a1 b1 =ₒ ifzT c a2 b2) :=
  Thm.trans (ifzTTy hc ha1 hb1) (ifzTTy hc ha2 hb1) (ifzTTy hc ha2 hb2)
    (ifzT_congr_a hc ha1 ha2 hb1 ha) (ifzT_congr_b hc ha2 hb1 hb2 hb)

theorem disp7_congr {r a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : VExpr}
    (hr : Tm env Γ r)
    (ha0 : Tm env Γ a0) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (ha3 : Tm env Γ a3)
    (ha4 : Tm env Γ a4) (ha5 : Tm env Γ a5) (ha6 : Tm env Γ a6)
    (hb0 : Tm env Γ b0) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2) (hb3 : Tm env Γ b3)
    (hb4 : Tm env Γ b4) (hb5 : Tm env Γ b5) (hb6 : Tm env Γ b6)
    (h0 : Thm env Γ (a0 =ₒ b0)) (h1 : Thm env Γ (a1 =ₒ b1)) (h2 : Thm env Γ (a2 =ₒ b2))
    (h3 : Thm env Γ (a3 =ₒ b3)) (h4 : Thm env Γ (a4 =ₒ b4)) (h5 : Thm env Γ (a5 =ₒ b5))
    (h6 : Thm env Γ (a6 =ₒ b6)) :
    Thm env Γ (disp7 r a0 a1 a2 a3 a4 a5 a6 =ₒ disp7 r b0 b1 b2 b3 b4 b5 b6) := by
  unfold disp7
  have r1 : Tm env Γ (sub r (lit 1)) := by otype
  have r2 : Tm env Γ (sub r (lit 2)) := by otype
  have r3 : Tm env Γ (sub r (lit 3)) := by otype
  have r4 : Tm env Γ (sub r (lit 4)) := by otype
  have r5 : Tm env Γ (sub r (lit 5)) := by otype
  have e5 := ifzT_congr r5 ha5 hb5 ha6 hb6 h5 h6
  have e4 := ifzT_congr r4 ha4 hb4 (ifzTTy r5 ha5 ha6) (ifzTTy r5 hb5 hb6) h4 e5
  have e3 := ifzT_congr r3 ha3 hb3 (ifzTTy r4 ha4 (ifzTTy r5 ha5 ha6))
    (ifzTTy r4 hb4 (ifzTTy r5 hb5 hb6)) h3 e4
  have e2 := ifzT_congr r2 ha2 hb2 (ifzTTy r3 ha3 (ifzTTy r4 ha4 (ifzTTy r5 ha5 ha6)))
    (ifzTTy r3 hb3 (ifzTTy r4 hb4 (ifzTTy r5 hb5 hb6))) h2 e3
  have e1 := ifzT_congr r1 ha1 hb1
    (ifzTTy r2 ha2 (ifzTTy r3 ha3 (ifzTTy r4 ha4 (ifzTTy r5 ha5 ha6))))
    (ifzTTy r2 hb2 (ifzTTy r3 hb3 (ifzTTy r4 hb4 (ifzTTy r5 hb5 hb6)))) h1 e2
  exact ifzT_congr hr ha0 hb0
    (ifzTTy r1 ha1 (ifzTTy r2 ha2 (ifzTTy r3 ha3 (ifzTTy r4 ha4 (ifzTTy r5 ha5 ha6)))))
    (ifzTTy r1 hb1 (ifzTTy r2 hb2 (ifzTTy r3 hb3 (ifzTTy r4 hb4 (ifzTTy r5 hb5 hb6))))) h0 e1

theorem eq_succ_pair_of_eq_succ {x m : VExpr} (hx : Tm env Γ x) (hm : Tm env Γ m)
    (h : Thm env Γ (x =ₒ S m)) : Thm env Γ (x =ₒ S (pair (fst m) (snd m))) := by
  have h1 := Thm.symm (by otype) hm (Obj.pair_fst_snd hm)
  have h2 := Thm.congr (f := S (.bvar 0)) (STy (.bvar .zero)) hm (by otype) h1
  simp only [S_inst_nr, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] at h2
  exact Thm.trans hx (STy hm) (by otype) h h2

theorem hdL_cons {a L : VExpr} (ha : Tm env Γ a) (hL : Tm env Γ L) :
    Thm env Γ (hdL (S (pair a L)) =ₒ a) := by
  unfold hdL; orw_ [sub_one_succ, fst_pair ha hL]

theorem tlL_cons {a L : VExpr} (ha : Tm env Γ a) (hL : Tm env Γ L) :
    Thm env Γ (tlL (S (pair a L)) =ₒ L) := by
  unfold tlL; orw_ [sub_one_succ, snd_pair ha hL]

theorem tlL_zero : Thm env Γ (tlL zero =ₒ zero) := by
  unfold tlL
  have h1 : Thm env Γ (sub zero (lit 1) =ₒ zero) := zero_sub (litTy 1)
  orw_ [h1]
  exact le_zero (by otype) (Obj.snd_le Obj.zeroTy)

theorem hdL_zero : Thm env Γ (hdL zero =ₒ zero) := by
  unfold hdL
  have h1 : Thm env Γ (sub zero (lit 1) =ₒ zero) := zero_sub (litTy 1)
  orw_ [h1]
  exact le_zero (by otype) (Obj.fst_le Obj.zeroTy)

/-! ### `liftT` and `instT` invariance for any closed `VExpr` -/

private theorem lit_add_f (a : Nat) : ∀ b : Nat, Thm env Γ (add (lit a) (lit b) =ₒ lit (a + b))
  | 0 => add_zero (litTy a)
  | b + 1 => by
    change Thm env Γ (add (lit a) (S (lit b)) =ₒ S (lit (a + b)))
    orw_ [add_succ, lit_add_f a b]

private theorem lit_mul_f (a : Nat) : ∀ b : Nat, Thm env Γ (mul (lit a) (lit b) =ₒ lit (a * b))
  | 0 => mul_zero (litTy a)
  | b + 1 => by
    change Thm env Γ (mul (lit a) (S (lit b)) =ₒ lit (a * b + a))
    orw_ [mul_succ, lit_mul_f a b, lit_add_f]

theorem numT_tag7 (t x : Nat) : Thm env Γ (numT (7 * x + t) =ₒ tagT 7 t (numT x)) := by
  unfold tagT
  orw_ [numT_lit, numT_lit, lit_mul_f 7 x, lit_add_f (7 * x) t]

/-- Any `e : VExpr` with `e.ClosedN d` is fixed by `liftT n _ k` for `d ≤ k`. -/
theorem liftT_closed_expr :
    ∀ (e : VExpr) (d : Nat), e.ClosedN d →
      ∀ {n k : VExpr}, Tm env Γ n → Tm env Γ k → Thm env Γ (lit d ≤ₒ k) →
        Thm env Γ (liftT n (numT (encExpr e)) k =ₒ numT (encExpr e))
  | .bvar i, d, hi, n, k, hn, hk, hdk => by
    have hilt : Thm env Γ (lit i <ₒ k) := lt_of_lt_of_le (litTy i) (litTy d) hk (lit_lt hi) hdk
    have h7 : encExpr (.bvar i) = 7 * i + 0 := by simp [encExpr]
    rw [h7]
    orw_ [numT_tag7 0 i, add_zero (mulTy (litTy 7) (by otype)),
          liftT_bvar_lt hn (by otype) hk (by orw_ [numT_lit]; exact hilt)]
  | .sort u, _, _, n, k, hn, hk, _ => by
    have h7 : encExpr (.sort u) = 7 * encLevel u + 1 := rfl
    rw [h7]; orw_ [numT_tag7 1 (encLevel u), liftT_sort hn (by otype) hk]
  | .const c ls, _, _, n, k, hn, hk, _ => by
    have h7 : encExpr (.const c ls) = 7 * PR.pair (encName c) (encList encLevel ls) + 2 := rfl
    rw [h7]; orw_ [numT_tag7 2 _, liftT_const hn (by otype) hk]
  | .app f a, d, ⟨hf, ha⟩, n, k, hn, hk, hdk => by
    have h7 : encExpr (.app f a) = 7 * PR.pair (encExpr f) (encExpr a) + 3 := rfl
    rw [h7]
    have ihf := liftT_closed_expr f d hf hn hk hdk
    have iha := liftT_closed_expr a d ha hn hk hdk
    orw_ [numT_tag7 3 _, numT_pair, liftT_app hn (by otype) (by otype) hk, ihf, iha]
  | .lam D b, d, ⟨hD, hb⟩, n, k, hn, hk, hdk => by
    have h7 : encExpr (.lam D b) = 7 * PR.pair (encExpr D) (encExpr b) + 4 := rfl
    rw [h7]
    have ihD := liftT_closed_expr D d hD hn hk hdk
    have ihb := liftT_closed_expr b (d + 1) hb hn (STy hk) (succ_le_succ (litTy d) hk hdk)
    orw_ [numT_tag7 4 _, numT_pair, liftT_lam hn (by otype) (by otype) hk, ihD, ihb]
  | .forallE D B, d, ⟨hD, hB⟩, n, k, hn, hk, hdk => by
    have h7 : encExpr (.forallE D B) = 7 * PR.pair (encExpr D) (encExpr B) + 5 := rfl
    rw [h7]
    have ihD := liftT_closed_expr D d hD hn hk hdk
    have ihB := liftT_closed_expr B (d + 1) hB hn (STy hk) (succ_le_succ (litTy d) hk hdk)
    orw_ [numT_tag7 5 _, numT_pair, liftT_forallE hn (by otype) (by otype) hk, ihD, ihB]
  | .proj s i e, d, he, n, k, hn, hk, hdk => by
    have h7 : encExpr (.proj s i e) = 7 * PR.pair (encName s) (PR.pair i (encExpr e)) + 6 := rfl
    rw [h7]
    have ihe := liftT_closed_expr e d he hn hk hdk
    orw_ [numT_tag7 6 _, numT_pair, numT_pair, liftT_proj hn (by otype) (by otype) (by otype) hk, ihe]

/-- Any `e : VExpr` with `e.ClosedN d` is fixed by `instT _ a k` for `d ≤ k`. -/
theorem instT_closed_expr :
    ∀ (e : VExpr) (d : Nat), e.ClosedN d →
      ∀ {a k : VExpr}, Tm env Γ a → Tm env Γ k → Thm env Γ (lit d ≤ₒ k) →
        Thm env Γ (instT (numT (encExpr e)) a k =ₒ numT (encExpr e))
  | .bvar i, d, hi, a, k, ha, hk, hdk => by
    have hilt : Thm env Γ (lit i <ₒ k) := lt_of_lt_of_le (litTy i) (litTy d) hk (lit_lt hi) hdk
    have h7 : encExpr (.bvar i) = 7 * i + 0 := by simp [encExpr]
    rw [h7]
    orw_ [numT_tag7 0 i, add_zero (mulTy (litTy 7) (by otype)),
          instT_bvar_lt (by otype) ha hk (by orw_ [numT_lit]; exact hilt)]
  | .sort u, _, _, a, k, ha, hk, _ => by
    have h7 : encExpr (.sort u) = 7 * encLevel u + 1 := rfl
    rw [h7]; orw_ [numT_tag7 1 (encLevel u), instT_sort (by otype) ha hk]
  | .const c ls, _, _, a, k, ha, hk, _ => by
    have h7 : encExpr (.const c ls) = 7 * PR.pair (encName c) (encList encLevel ls) + 2 := rfl
    rw [h7]; orw_ [numT_tag7 2 _, instT_const (by otype) ha hk]
  | .app f b, d, ⟨hf, hb⟩, a, k, ha, hk, hdk => by
    have h7 : encExpr (.app f b) = 7 * PR.pair (encExpr f) (encExpr b) + 3 := rfl
    rw [h7]
    have ihf := instT_closed_expr f d hf ha hk hdk
    have ihb := instT_closed_expr b d hb ha hk hdk
    orw_ [numT_tag7 3 _, numT_pair, instT_app (by otype) (by otype) ha hk, ihf, ihb]
  | .lam D b, d, ⟨hD, hb⟩, a, k, ha, hk, hdk => by
    have h7 : encExpr (.lam D b) = 7 * PR.pair (encExpr D) (encExpr b) + 4 := rfl
    rw [h7]
    have ihD := instT_closed_expr D d hD ha hk hdk
    have ihb := instT_closed_expr b (d + 1) hb ha (STy hk) (succ_le_succ (litTy d) hk hdk)
    orw_ [numT_tag7 4 _, numT_pair, instT_lam (by otype) (by otype) ha hk, ihD, ihb]
  | .forallE D B, d, ⟨hD, hB⟩, a, k, ha, hk, hdk => by
    have h7 : encExpr (.forallE D B) = 7 * PR.pair (encExpr D) (encExpr B) + 5 := rfl
    rw [h7]
    have ihD := instT_closed_expr D d hD ha hk hdk
    have ihB := instT_closed_expr B (d + 1) hB ha (STy hk) (succ_le_succ (litTy d) hk hdk)
    orw_ [numT_tag7 5 _, numT_pair, instT_forallE (by otype) (by otype) ha hk, ihD, ihB]
  | .proj s i e, d, he, a, k, ha, hk, hdk => by
    have h7 : encExpr (.proj s i e) = 7 * PR.pair (encName s) (PR.pair i (encExpr e)) + 6 := rfl
    rw [h7]
    have ihe := instT_closed_expr e d he ha hk hdk
    orw_ [numT_tag7 6 _, numT_pair, numT_pair, instT_proj (by otype) (by otype) (by otype) ha hk, ihe]

theorem liftT_trueST {n k : VExpr} (hn : Tm env Γ n) (hk : Tm env Γ k) :
    Thm env Γ (liftT n trueST k =ₒ trueST) :=
  liftT_closed_expr trueS 0 ⟨trivial, ⟨Nat.zero_lt_succ 0, Nat.lt_succ_self 1⟩⟩ hn hk (zero_le hk)

theorem instT_trueST {a k : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT trueST a k =ₒ trueST) :=
  instT_closed_expr trueS 0 ⟨trivial, ⟨Nat.zero_lt_succ 0, Nat.lt_succ_self 1⟩⟩ ha hk (zero_le hk)

theorem liftT_trueIT {n k : VExpr} (hn : Tm env Γ n) (hk : Tm env Γ k) :
    Thm env Γ (liftT n trueIT k =ₒ trueIT) :=
  liftT_closed_expr trueI 0 ⟨trivial, ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 1⟩⟩ hn hk (zero_le hk)

theorem instT_trueIT {a k : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT trueIT a k =ₒ trueIT) :=
  instT_closed_expr trueI 0 ⟨trivial, ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 1⟩⟩ ha hk (zero_le hk)

theorem liftT_ElT {A : VExpr} (hAc : A.ClosedN 0) {n P k : VExpr}
    (hn : Tm env Γ n) (hP : Tm env Γ P) (hk : Tm env Γ k) :
    Thm env Γ (liftT n (ElT (encExpr A) P) k =ₒ ElT (encExpr A) (liftT n P k)) := by
  unfold ElT
  have hA1 := liftT_closed_expr A 0 hAc hn (STy hk) (zero_le (STy hk))
  orw_ [liftT_forallE hn (by otype) (by otype) hk,
        liftT_forallE hn hP (by otype) hk, hA1]

theorem instT_ElT {A : VExpr} (hAc : A.ClosedN 0) {P a k : VExpr}
    (hP : Tm env Γ P) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (ElT (encExpr A) P) a k =ₒ ElT (encExpr A) (instT P a k)) := by
  unfold ElT
  have hA1 := instT_closed_expr A 0 hAc ha (STy hk) (zero_le (STy hk))
  orw_ [instT_forallE (by otype) (by otype) ha hk,
        instT_forallE hP (by otype) ha hk, hA1]

theorem numT_El {A P : VExpr} (hAc : A.ClosedN 0) :
    Thm env Γ (numT (encExpr (Friedman.El A P)) =ₒ ElT (encExpr A) (numT (encExpr P))) := by
  have hAl : A.lift = A := hAc.liftN_eq (Nat.zero_le _)
  have heq : encExpr (Friedman.El A P) =
      7 * PR.pair (7 * PR.pair (encExpr P) (encExpr A) + 5) (encExpr A) + 5 := by
    simp only [Friedman.El, imp, hAl, encExpr]
  rw [heq]; unfold ElT
  orw_ [numT_tag7 5 _, numT_pair, numT_tag7 5 _, numT_pair]

end BasicLemmas

/-! ### Higher-order primitive recursion helpers (`primFn1`, `primFn2`) -/

/-- Primitive recursion producing `Nat → Nat` (recursing on `n`, passing parameter `x`). -/
def primFn1 (z s n x : VExpr) : VExpr :=
  .app (natRecU u1 fn1Ty z s n) x

/-- Primitive recursion producing `Nat → Nat → Nat` (recursing on `n`, passing `a, b`). -/
def primFn2 (z s n a b : VExpr) : VExpr :=
  .app (.app (natRecU u2 fn2Ty z s n) a) b

section PrimFnHelpers
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem primFn1_liftN {z s n x : VExpr} (hz : Inert z) (hs : Inert s) (m k : Nat) :
    (primFn1 z s n x).liftN m k = primFn1 z s (n.liftN m k) (x.liftN m k) := by
  simp only [primFn1, VExpr.liftN, natRecU_liftN inert_fn1Ty, hz.liftN, hs.liftN]

theorem primFn1_inst {z s n x e : VExpr} (hz : Inert z) (hs : Inert s) (k : Nat) :
    (primFn1 z s n x).inst e k = primFn1 z s (n.inst e k) (x.inst e k) := by
  simp only [primFn1, VExpr.inst, natRecU_inst inert_fn1Ty, hz.inst, hs.inst]

theorem primFn1_ty {z s n x : VExpr}
    (hz : env.HasType [] z fn1Ty) (hs : env.HasType [] s (.forallE nat (.forallE fn1Ty fn1Ty)))
    (hn : Tm env Γ n) (hx : Tm env Γ x) : Tm env Γ (primFn1 z s n x) := by
  have h1 := natRecU_ty inert_fn1Ty (by decide) (by decide) (fun _ => fn1Ty_ty)
    (hz.weak0 (Γ := Γ)) (hs.weak0 (Γ := Γ)) hn
  have h2 := HasType.app h1 hx
  rwa [nat_inst] at h2

theorem primFn1_zero {z s x : VExpr}
    (hz : env.HasType [] z fn1Ty) (hs : env.HasType [] s (.forallE nat (.forallE fn1Ty fn1Ty)))
    (hx : Tm env Γ x) : Thm env Γ (primFn1 z s zero x =ₒ .app z x) := by
  have h1 := natRecU_zero inert_fn1Ty (by decide) (by decide) (fun _ => fn1Ty_ty)
    (hz.weak0 (Γ := Γ)) (hs.weak0 (Γ := Γ))
  have h2 := IsDefEq.appDF h1 hx; rw [nat_inst] at h2
  exact Thm.ofDefEq h2

theorem primFn1_succ {z s n x : VExpr}
    (hz : env.HasType [] z fn1Ty) (hs : env.HasType [] s (.forallE nat (.forallE fn1Ty fn1Ty)))
    (hn : Tm env Γ n) (hx : Tm env Γ x) :
    Thm env Γ (primFn1 z s (S n) x =ₒ .app (.app (.app s n) (natRecU u1 fn1Ty z s n)) x) := by
  have h1 := natRecU_succ inert_fn1Ty (by decide) (by decide) (fun _ => fn1Ty_ty)
    (hz.weak0 (Γ := Γ)) (hs.weak0 (Γ := Γ)) hn
  have h2 := IsDefEq.appDF h1 hx; rw [nat_inst] at h2
  exact Thm.ofDefEq h2

theorem primFn2_liftN {z s n a b : VExpr} (hz : Inert z) (hs : Inert s) (m k : Nat) :
    (primFn2 z s n a b).liftN m k = primFn2 z s (n.liftN m k) (a.liftN m k) (b.liftN m k) := by
  simp only [primFn2, VExpr.liftN, natRecU_liftN inert_fn2Ty, hz.liftN, hs.liftN]

theorem primFn2_inst {z s n a b e : VExpr} (hz : Inert z) (hs : Inert s) (k : Nat) :
    (primFn2 z s n a b).inst e k = primFn2 z s (n.inst e k) (a.inst e k) (b.inst e k) := by
  simp only [primFn2, VExpr.inst, natRecU_inst inert_fn2Ty, hz.inst, hs.inst]

theorem primFn2_ty {z s n a b : VExpr}
    (hz : env.HasType [] z fn2Ty) (hs : env.HasType [] s (.forallE nat (.forallE fn2Ty fn2Ty)))
    (hn : Tm env Γ n) (ha : Tm env Γ a) (hb : Tm env Γ b) : Tm env Γ (primFn2 z s n a b) := by
  have h1 := natRecU_ty inert_fn2Ty (by decide) (by decide) (fun _ => fn2Ty_ty)
    (hz.weak0 (Γ := Γ)) (hs.weak0 (Γ := Γ)) hn
  have h2 := HasType.app h1 ha; rw [inert_fn1Ty.inst] at h2
  have h3 := HasType.app h2 hb; rwa [nat_inst] at h3

theorem primFn2_zero {z s a b : VExpr}
    (hz : env.HasType [] z fn2Ty) (hs : env.HasType [] s (.forallE nat (.forallE fn2Ty fn2Ty)))
    (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Thm env Γ (primFn2 z s zero a b =ₒ .app (.app z a) b) := by
  have h1 := natRecU_zero inert_fn2Ty (by decide) (by decide) (fun _ => fn2Ty_ty)
    (hz.weak0 (Γ := Γ)) (hs.weak0 (Γ := Γ))
  have h2 := IsDefEq.appDF h1 ha; rw [inert_fn1Ty.inst] at h2
  have h3 := IsDefEq.appDF h2 hb; rw [nat_inst] at h3
  exact Thm.ofDefEq h3

theorem primFn2_succ {z s n a b : VExpr}
    (hz : env.HasType [] z fn2Ty) (hs : env.HasType [] s (.forallE nat (.forallE fn2Ty fn2Ty)))
    (hn : Tm env Γ n) (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Thm env Γ (primFn2 z s (S n) a b =ₒ .app (.app (.app (.app s n) (natRecU u2 fn2Ty z s n)) a) b) := by
  have h1 := natRecU_succ inert_fn2Ty (by decide) (by decide) (fun _ => fn2Ty_ty)
    (hz.weak0 (Γ := Γ)) (hs.weak0 (Γ := Γ)) hn
  have h2 := IsDefEq.appDF h1 ha; rw [inert_fn1Ty.inst] at h2
  have h3 := IsDefEq.appDF h2 hb; rw [nat_inst] at h3
  exact Thm.ofDefEq h3

/-- Helper: beta-reduce a 1-arg `Nat → Nat` lambda into `EqN`. -/
theorem beta1_nat {body x : VExpr} (hb : Tm env (nat :: Γ) body) (hx : Tm env Γ x) :
    Thm env Γ (.app (.lam nat body) x =ₒ body.inst x) := by
  have h := IsDefEq.beta hb hx; rw [nat_inst] at h; exact Thm.ofDefEq h

/-- Helper: beta-reduce a 3-arg `(Nat → fn1Ty → Nat → Nat)` lambda applied to `n, f, x`. -/
theorem beta3_fn1 {body n f x : VExpr}
    (hb : Tm env (nat :: fn1Ty :: nat :: Γ) body)
    (hn : Tm env Γ n) (hf : env.HasType Γ f fn1Ty) (hx : Tm env Γ x) :
    Thm env Γ (.app (.app (.app (.lam nat (.lam fn1Ty (.lam nat body))) n) f) x =ₒ
      ((body.inst n 2).inst f 1).inst x 0) := by
  have h1 := IsDefEq.beta (.lam fn1Ty_ty (.lam Obj.natT hb)) hn
  simp only [VExpr.inst, inert_fn1Ty.inst, nat_inst] at h1
  have h2 := (IsDefEq.appDF h1 hf).trans (IsDefEq.beta (.lam Obj.natT (by
    have := HasType.instN (.succ (.succ .zero)) hb hn
    simpa only [VExpr.inst, inert_fn1Ty.inst, nat_inst] using this)) hf)
  simp only [VExpr.inst, nat_inst] at h2
  have h3 := (IsDefEq.appDF h2 hx).trans (IsDefEq.beta (by
    have h1' := HasType.instN (.succ (.succ .zero)) hb hn
    simp only [inert_fn1Ty.inst, nat_inst] at h1'
    have h2' := HasType.instN (.succ .zero) h1' hf
    simpa only [VExpr.inst, nat_inst] using h2') hx)
  rw [nat_inst] at h3
  exact Thm.ofDefEq h3

/-- Helper: beta-reduce a 2-arg `Nat → Nat → Nat` lambda applied to `a, b`. -/
theorem beta2_nat {body a b : VExpr}
    (hb : Tm env (nat :: nat :: Γ) body) (ha : Tm env Γ a) (hb' : Tm env Γ b) :
    Thm env Γ (.app (.app (.lam nat (.lam nat body)) a) b =ₒ (body.inst a 1).inst b 0) := by
  have h1 := IsDefEq.beta (.lam Obj.natT hb) ha
  simp only [VExpr.inst, nat_inst] at h1
  have h2 := (IsDefEq.appDF h1 hb').trans (IsDefEq.beta (by
    have := HasType.instN (.succ .zero) hb ha
    simpa only [VExpr.inst, nat_inst] using this) hb')
  rw [nat_inst] at h2
  exact Thm.ofDefEq h2

/-- Helper: beta-reduce a 4-arg `(Nat → fn2Ty → Nat → Nat → Nat)` lambda applied to `n, f, a, b`. -/
theorem beta4_fn2 {body n f a b : VExpr}
    (hb : Tm env (nat :: nat :: fn2Ty :: nat :: Γ) body)
    (hn : Tm env Γ n) (hf : env.HasType Γ f fn2Ty) (ha : Tm env Γ a) (hb' : Tm env Γ b) :
    Thm env Γ (.app (.app (.app (.app (.lam nat (.lam fn2Ty (.lam nat (.lam nat body)))) n) f) a) b =ₒ
      (((body.inst n 3).inst f 2).inst a 1).inst b 0) := by
  have h1 := IsDefEq.beta (.lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT hb))) hn
  simp only [VExpr.inst, inert_fn2Ty.inst, nat_inst] at h1
  have hb1 : Tm env (nat :: nat :: fn2Ty :: Γ) (body.inst n 3) := by
    have := HasType.instN (.succ (.succ (.succ .zero))) hb hn
    simpa only [VExpr.inst, inert_fn2Ty.inst, nat_inst] using this
  have h2 := (IsDefEq.appDF h1 hf).trans (IsDefEq.beta (.lam Obj.natT (.lam Obj.natT hb1)) hf)
  simp only [VExpr.inst, nat_inst] at h2
  have hb2 : Tm env (nat :: nat :: Γ) ((body.inst n 3).inst f 2) := by
    have := HasType.instN (.succ (.succ .zero)) hb1 hf
    simpa only [VExpr.inst, nat_inst] using this
  have h3 := (IsDefEq.appDF h2 ha).trans (IsDefEq.beta (.lam Obj.natT hb2) ha)
  simp only [VExpr.inst, nat_inst] at h3
  have hb3 : Tm env (nat :: Γ) (((body.inst n 3).inst f 2).inst a 1) := by
    have := HasType.instN (.succ .zero) hb2 ha
    simpa only [VExpr.inst, nat_inst] using this
  have h4 := (IsDefEq.appDF h3 hb').trans (IsDefEq.beta hb3 hb')
  rw [nat_inst] at h4
  exact Thm.ofDefEq h4

/-- Helper: beta-reduce a 3-arg `(fn2Ty → Nat → Nat → Nat)` step functional applied to `f, e, γ`. -/
theorem beta_srecFn {body f e γ : VExpr}
    (hb : Tm env (nat :: nat :: fn2Ty :: Γ) body)
    (hf : env.HasType Γ f fn2Ty) (he : Tm env Γ e) (hγ : Tm env Γ γ) :
    Thm env Γ (.app (.app (.app (.lam fn2Ty (.lam nat (.lam nat body))) f) e) γ =ₒ
      ((body.inst f 2).inst e 1).inst γ 0) := by
  have h1 := IsDefEq.beta (.lam Obj.natT (.lam Obj.natT hb)) hf
  simp only [VExpr.inst, nat_inst] at h1
  have hb1 : Tm env (nat :: nat :: Γ) (body.inst f 2) := by
    have := HasType.instN (.succ (.succ .zero)) hb hf
    simpa only [VExpr.inst, nat_inst] using this
  have h2 := (IsDefEq.appDF h1 he).trans (IsDefEq.beta (.lam Obj.natT hb1) he)
  simp only [VExpr.inst, nat_inst] at h2
  have hb2 : Tm env (nat :: Γ) ((body.inst f 2).inst e 1) := by
    have := HasType.instN (.succ .zero) hb1 he
    simpa only [VExpr.inst, nat_inst] using this
  have h3 := (IsDefEq.appDF h2 hγ).trans (IsDefEq.beta hb2 hγ)
  rw [nat_inst] at h3
  exact Thm.ofDefEq h3

private theorem closedN_of_liftN1_eq_o : ∀ (e : VExpr) (k : Nat), e.liftN 1 k = e → e.ClosedN k
  | .bvar i, k, h => by
    simp only [VExpr.liftN, liftVar] at h
    by_cases hi : i < k
    · exact hi
    · rw [ite_eq_right (fun h0 => absurd h0 hi)] at h
      injection h with h1; omega
  | .sort _, _, _ => trivial
  | .const _ _, _, _ => trivial
  | .app f a, k, h => by
    simp only [VExpr.liftN] at h; injection h with h1 h2
    exact ⟨closedN_of_liftN1_eq_o f k h1, closedN_of_liftN1_eq_o a k h2⟩
  | .lam A b, k, h => by
    simp only [VExpr.liftN] at h; injection h with h1 h2
    exact ⟨closedN_of_liftN1_eq_o A k h1, closedN_of_liftN1_eq_o b (k + 1) h2⟩
  | .forallE A b, k, h => by
    simp only [VExpr.liftN] at h; injection h with h1 h2
    exact ⟨closedN_of_liftN1_eq_o A k h1, closedN_of_liftN1_eq_o b (k + 1) h2⟩
  | .proj _ _ e, k, h => by
    simp only [VExpr.liftN] at h; injection h with _ _ h1
    exact closedN_of_liftN1_eq_o e k h1

/-- Derive `Inert e` from a 1-line `simp only [..., obj_simp]` proof of `e.liftN 1 0 = e`. -/
theorem inert_of_lift1_eq {e : VExpr} (h : e.liftN 1 0 = e) : Inert e := by
  have hcl : e.ClosedN 0 := closedN_of_liftN1_eq_o e 0 h
  exact ⟨fun _ _ => hcl.liftN_eq (Nat.zero_le _),
         fun _ _ => hcl.instN_eq (Nat.zero_le _),
         fun _ => hcl.subst_eq (fun _ h0 => absurd h0 (Nat.not_lt_zero _))⟩

end PrimFnHelpers

/-! ### Level-list operations: `nthLvlT`, `dropLvlT`, `insLvlT`, `delLvlT`, `lenListT` -/

private def nthLvlZ : VExpr := .lam nat (ifzT (.bvar 0) zero (hdL (.bvar 0)))
private def nthLvlS : VExpr := .lam nat (.lam fn1Ty (.lam nat (ifzT (.bvar 0) zero (.app (.bvar 1) (tlL (.bvar 0))))))

/-- `nthLvlT i γ`: `i`-th entry of encoded level list `γ` (`0` if out of bounds). -/
def nthLvlT (i γ : VExpr) : VExpr := primFn1 nthLvlZ nthLvlS i γ

private def dropLvlZ : VExpr := .lam nat (.bvar 0)
private def dropLvlS : VExpr := .lam nat (.lam fn1Ty (.lam nat (ifzT (.bvar 0) zero (.app (.bvar 1) (tlL (.bvar 0))))))

/-- `dropLvlT n γ`: drops the first `n` elements of `γ` (`0` if shorter). -/
def dropLvlT (n γ : VExpr) : VExpr := primFn1 dropLvlZ dropLvlS n γ

private def insLvlZ : VExpr := .lam nat (.lam nat (S (pair (.bvar 1) (.bvar 0))))
private def insLvlS : VExpr :=
  .lam nat (.lam fn2Ty (.lam nat (.lam nat
    (ifzT (.bvar 0) (S (pair zero (.app (.app (.bvar 2) (.bvar 1)) zero)))
      (S (pair (hdL (.bvar 0)) (.app (.app (.bvar 2) (.bvar 1)) (tlL (.bvar 0)))))))))

/-- `insLvlT k j γ`: inserts `k` at depth `j` in `γ` (padding with `0` if `γ = 0`). -/
def insLvlT (k j γ : VExpr) : VExpr := primFn2 insLvlZ insLvlS j k γ

private def delLvlZ : VExpr := .lam nat (ifzT (.bvar 0) zero (tlL (.bvar 0)))
private def delLvlS : VExpr :=
  .lam nat (.lam fn1Ty (.lam nat
    (ifzT (.bvar 0) zero (S (pair (hdL (.bvar 0)) (.app (.bvar 1) (tlL (.bvar 0))))))))

/-- `delLvlT j γ`: deletes the entry at depth `j` from `γ`. -/
def delLvlT (j γ : VExpr) : VExpr := primFn1 delLvlZ delLvlS j γ

private def lenListStep : VExpr :=
  .lam fn2Ty (.lam nat (.lam nat (ifzT (.bvar 1) zero (S (.app (.app (.bvar 2) (tlL (.bvar 1))) zero)))))

/-- `lenListT L`: length of any `0 / S (pair h t)` encoded list. -/
def lenListT (L : VExpr) : VExpr := srecFn lenListStep L zero

private theorem inert_nthLvlZ : Inert nthLvlZ :=
  inert_of_lift1_eq (by simp only [nthLvlZ, obj_simp])

private theorem inert_nthLvlS : Inert nthLvlS :=
  inert_of_lift1_eq (by simp only [nthLvlS, inert_fn1Ty.liftN, obj_simp])

private theorem inert_dropLvlZ : Inert dropLvlZ :=
  inert_of_lift1_eq (by simp only [dropLvlZ, obj_simp])

private theorem inert_insLvlZ : Inert insLvlZ :=
  inert_of_lift1_eq (by simp only [insLvlZ, obj_simp])

private theorem inert_insLvlS : Inert insLvlS :=
  inert_of_lift1_eq (by simp only [insLvlS, inert_fn2Ty.liftN, obj_simp])

private theorem inert_delLvlZ : Inert delLvlZ :=
  inert_of_lift1_eq (by simp only [delLvlZ, obj_simp])

private theorem inert_delLvlS : Inert delLvlS :=
  inert_of_lift1_eq (by simp only [delLvlS, inert_fn1Ty.liftN, obj_simp])

private theorem inert_lenListStep : Inert lenListStep :=
  inert_of_lift1_eq (by simp only [lenListStep, inert_fn2Ty.liftN, obj_simp])

section LvlSimp
variable {n m k : Nat} {i j γ L x : VExpr}

@[obj_simp] theorem nthLvlT_liftN : (nthLvlT i γ).liftN m k = nthLvlT (i.liftN m k) (γ.liftN m k) :=
  primFn1_liftN inert_nthLvlZ inert_nthLvlS m k
@[obj_simp] theorem nthLvlT_inst : (nthLvlT i γ).inst x k = nthLvlT (i.inst x k) (γ.inst x k) :=
  primFn1_inst inert_nthLvlZ inert_nthLvlS k

@[obj_simp] theorem dropLvlT_liftN : (dropLvlT i γ).liftN m k = dropLvlT (i.liftN m k) (γ.liftN m k) :=
  primFn1_liftN inert_dropLvlZ inert_nthLvlS m k
@[obj_simp] theorem dropLvlT_inst : (dropLvlT i γ).inst x k = dropLvlT (i.inst x k) (γ.inst x k) :=
  primFn1_inst inert_dropLvlZ inert_nthLvlS k

@[obj_simp] theorem insLvlT_liftN : (insLvlT i j γ).liftN m k = insLvlT (i.liftN m k) (j.liftN m k) (γ.liftN m k) :=
  primFn2_liftN inert_insLvlZ inert_insLvlS m k
@[obj_simp] theorem insLvlT_inst : (insLvlT i j γ).inst x k = insLvlT (i.inst x k) (j.inst x k) (γ.inst x k) :=
  primFn2_inst inert_insLvlZ inert_insLvlS k

@[obj_simp] theorem delLvlT_liftN : (delLvlT j γ).liftN m k = delLvlT (j.liftN m k) (γ.liftN m k) :=
  primFn1_liftN inert_delLvlZ inert_delLvlS m k
@[obj_simp] theorem delLvlT_inst : (delLvlT j γ).inst x k = delLvlT (j.inst x k) (γ.inst x k) :=
  primFn1_inst inert_delLvlZ inert_delLvlS k

@[obj_simp] theorem lenListT_liftN : (lenListT L).liftN m k = lenListT (L.liftN m k) := by
  simp only [lenListT, srecFn_liftN inert_lenListStep, zero_liftN]
@[obj_simp] theorem lenListT_inst : (lenListT L).inst x k = lenListT (L.inst x k) := by
  simp only [lenListT, srecFn_inst inert_lenListStep, zero_inst]

end LvlSimp

section LvlTyping
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

private theorem nthLvlZ_ty : env.HasType [] nthLvlZ fn1Ty := .lam Obj.natT (by otype)
private theorem nthLvlS_ty : env.HasType [] nthLvlS (.forallE nat (.forallE fn1Ty fn1Ty)) := by
  refine .lam Obj.natT (.lam fn1Ty_ty (.lam Obj.natT (ifzTTy (by otype) Obj.zeroTy ?_)))
  have h1 := HasType.app (.bvar (.succ .zero) : env.HasType [nat, fn1Ty, nat] (.bvar 1) fn1Ty) (by otype : Tm env [nat, fn1Ty, nat] (tlL (.bvar 0)))
  rwa [nat_inst] at h1
private theorem dropLvlZ_ty : env.HasType [] dropLvlZ fn1Ty := .lam Obj.natT (by otype)
private theorem insLvlZ_ty : env.HasType [] insLvlZ fn2Ty := .lam Obj.natT (.lam Obj.natT (by otype))
private theorem insLvlS_ty : env.HasType [] insLvlS (.forallE nat (.forallE fn2Ty fn2Ty)) := by
  refine .lam Obj.natT (.lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT (ifzTTy (by otype) ?_ ?_))))
  · have h1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType [nat, nat, fn2Ty, nat] (.bvar 2) fn2Ty) (by otype : Tm env _ (.bvar 1))
    rw [inert_fn1Ty.inst] at h1
    have h2 := HasType.app h1 Obj.zeroTy; rw [nat_inst] at h2
    exact STy (app2Ty (fnTy _) h2 Obj.zeroTy)
  · have h1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType [nat, nat, fn2Ty, nat] (.bvar 2) fn2Ty) (by otype : Tm env _ (.bvar 1))
    rw [inert_fn1Ty.inst] at h1
    have h2 := HasType.app h1 (by otype : Tm env _ (tlL (.bvar 0))); rw [nat_inst] at h2
    exact STy (app2Ty (fnTy _) h2 (by otype))
private theorem delLvlZ_ty : env.HasType [] delLvlZ fn1Ty := .lam Obj.natT (by otype)
private theorem delLvlS_ty : env.HasType [] delLvlS (.forallE nat (.forallE fn1Ty fn1Ty)) := by
  refine .lam Obj.natT (.lam fn1Ty_ty (.lam Obj.natT (ifzTTy (by otype) Obj.zeroTy ?_)))
  have h1 := HasType.app (.bvar (.succ .zero) : env.HasType [nat, fn1Ty, nat] (.bvar 1) fn1Ty) (by otype : Tm env _ (tlL (.bvar 0)))
  rw [nat_inst] at h1
  exact STy (app2Ty (fnTy _) h1 (by otype))
private theorem lenListStep_ty : env.HasType [] lenListStep (.forallE fn2Ty fn2Ty) := by
  refine .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT (ifzTTy (by otype) Obj.zeroTy ?_)))
  have h1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType [nat, nat, fn2Ty] (.bvar 2) fn2Ty) (by otype : Tm env _ (tlL (.bvar 1)))
  rw [inert_fn1Ty.inst] at h1
  have h2 := HasType.app h1 Obj.zeroTy; rw [nat_inst] at h2
  exact STy h2

theorem nthLvlTTy {i γ : VExpr} (hi : Tm env Γ i) (hγ : Tm env Γ γ) : Tm env Γ (nthLvlT i γ) :=
  primFn1_ty nthLvlZ_ty nthLvlS_ty hi hγ
theorem dropLvlTTy {n γ : VExpr} (hn : Tm env Γ n) (hγ : Tm env Γ γ) : Tm env Γ (dropLvlT n γ) :=
  primFn1_ty dropLvlZ_ty nthLvlS_ty hn hγ
theorem insLvlTTy {k j γ : VExpr} (hk : Tm env Γ k) (hj : Tm env Γ j) (hγ : Tm env Γ γ) :
    Tm env Γ (insLvlT k j γ) :=
  primFn2_ty insLvlZ_ty insLvlS_ty hj hk hγ
theorem delLvlTTy {j γ : VExpr} (hj : Tm env Γ j) (hγ : Tm env Γ γ) : Tm env Γ (delLvlT j γ) :=
  primFn1_ty delLvlZ_ty delLvlS_ty hj hγ
theorem lenListTTy {L : VExpr} (hL : Tm env Γ L) : Tm env Γ (lenListT L) :=
  srecFn_ty lenListStep_ty hL Obj.zeroTy

end LvlTyping

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine nthLvlTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine dropLvlTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine insLvlTTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine delLvlTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine lenListTTy ?_) <;> otype))

section LvlLemmas
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 500000

theorem nthLvlT_zero {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (nthLvlT zero γ =ₒ ifzT γ zero (hdL γ)) := by
  have h1 := primFn1_zero nthLvlZ_ty nthLvlS_ty hγ
  have h2 := beta1_nat (by otype : Tm env (nat :: Γ) (ifzT (.bvar 0) zero (hdL (.bvar 0)))) hγ
  onorm_c at h2
  have hm : Tm env Γ (.app nthLvlZ γ) := by
    have h := HasType.app (nthLvlZ_ty.weak0 (Γ := Γ)) hγ; rwa [nat_inst] at h
  exact Thm.trans (by otype) hm (by otype) h1 h2

theorem nthLvlT_succ {i γ : VExpr} (hi : Tm env Γ i) (hγ : Tm env Γ γ) :
    Thm env Γ (nthLvlT (S i) γ =ₒ ifzT γ zero (nthLvlT i (tlL γ))) := by
  have h1 := primFn1_succ nthLvlZ_ty nthLvlS_ty hi hγ
  have hrec := natRecU_ty inert_fn1Ty (by decide) (by decide) (fun _ => fn1Ty_ty)
    (nthLvlZ_ty.weak0 (Γ := Γ)) (nthLvlS_ty.weak0 (Γ := Γ)) hi
  have hbody : Tm env (nat :: fn1Ty :: nat :: Γ) (ifzT (.bvar 0) zero (.app (.bvar 1) (tlL (.bvar 0)))) := by
    refine ifzTTy (by otype) Obj.zeroTy ?_
    have h := HasType.app (.bvar (.succ .zero) : env.HasType (nat :: fn1Ty :: nat :: Γ) (.bvar 1) fn1Ty)
      (by otype : Tm env (nat :: fn1Ty :: nat :: Γ) (tlL (.bvar 0)))
    rwa [nat_inst] at h
  have h2 := beta3_fn1 hbody hi hrec hγ
  simp only [ifzT_inst, zero_inst, VExpr.inst, instVar, tlL_inst, natRecU_liftN inert_fn1Ty,
    inert_nthLvlZ.liftN, inert_nthLvlS.liftN, natRecU_inst inert_fn1Ty, inert_nthLvlZ.inst,
    inert_nthLvlS.inst, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
    VExpr.liftN_zero, inst_lift] at h2
  have hm : Tm env Γ (.app (.app (.app nthLvlS i) (natRecU u1 fn1Ty nthLvlZ nthLvlS i)) γ) := by
    have a1 := HasType.app (nthLvlS_ty.weak0 (Γ := Γ)) hi; simp only [VExpr.inst, inert_fn1Ty.inst] at a1
    have a2 := HasType.app a1 hrec; simp only [inert_fn1Ty.inst] at a2
    have a3 := HasType.app a2 hγ; rwa [nat_inst] at a3
  exact Thm.trans (by otype) hm (by otype) h1 h2

theorem nthLvlT_zero_zero : Thm env Γ (nthLvlT zero zero =ₒ zero) := by
  orw_ [nthLvlT_zero Obj.zeroTy, ifzT_zero Obj.zeroTy (by otype)]

theorem nthLvlT_zero_cons {k γ : VExpr} (hk : Tm env Γ k) (hγ : Tm env Γ γ) :
    Thm env Γ (nthLvlT zero (S (pair k γ)) =ₒ k) := by
  orw_ [nthLvlT_zero (by otype), ifzT_succ (by otype) Obj.zeroTy (by otype), hdL_cons hk hγ]

theorem nthLvlT_succ_zero {i : VExpr} (hi : Tm env Γ i) :
    Thm env Γ (nthLvlT (S i) zero =ₒ zero) := by
  orw_ [nthLvlT_succ hi Obj.zeroTy, ifzT_zero Obj.zeroTy (by otype)]

theorem nthLvlT_succ_cons {i k γ : VExpr} (hi : Tm env Γ i) (hk : Tm env Γ k) (hγ : Tm env Γ γ) :
    Thm env Γ (nthLvlT (S i) (S (pair k γ)) =ₒ nthLvlT i γ) := by
  orw_ [nthLvlT_succ hi (by otype), ifzT_succ (by otype) Obj.zeroTy (by otype), tlL_cons hk hγ]

theorem nthLvlT_any_zero {i : VExpr} (hi : Tm env Γ i) : Thm env Γ (nthLvlT i zero =ₒ zero) := by
  refine cases_zero_succ hi (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, nthLvlT_zero_zero]
  · ointro_c; ointro_c hs; orw_ [hs, nthLvlT_succ_zero (by otype)]

theorem dropLvlT_zero {γ : VExpr} (hγ : Tm env Γ γ) : Thm env Γ (dropLvlT zero γ =ₒ γ) := by
  have h1 := primFn1_zero dropLvlZ_ty nthLvlS_ty hγ
  have h2 := beta1_nat (by otype : Tm env (nat :: Γ) (.bvar 0)) hγ
  onorm_c at h2
  have hm : Tm env Γ (.app dropLvlZ γ) := by
    have h := HasType.app (dropLvlZ_ty.weak0 (Γ := Γ)) hγ; rwa [nat_inst] at h
  exact Thm.trans (by otype) hm hγ h1 h2

theorem dropLvlT_succ {n γ : VExpr} (hn : Tm env Γ n) (hγ : Tm env Γ γ) :
    Thm env Γ (dropLvlT (S n) γ =ₒ ifzT γ zero (dropLvlT n (tlL γ))) := by
  have h1 := primFn1_succ dropLvlZ_ty nthLvlS_ty hn hγ
  have hrec := natRecU_ty inert_fn1Ty (by decide) (by decide) (fun _ => fn1Ty_ty)
    (dropLvlZ_ty.weak0 (Γ := Γ)) (nthLvlS_ty.weak0 (Γ := Γ)) hn
  have hbody : Tm env (nat :: fn1Ty :: nat :: Γ) (ifzT (.bvar 0) zero (.app (.bvar 1) (tlL (.bvar 0)))) := by
    refine ifzTTy (by otype) Obj.zeroTy ?_
    have h := HasType.app (.bvar (.succ .zero) : env.HasType (nat :: fn1Ty :: nat :: Γ) (.bvar 1) fn1Ty)
      (by otype : Tm env (nat :: fn1Ty :: nat :: Γ) (tlL (.bvar 0)))
    rwa [nat_inst] at h
  have h2 := beta3_fn1 hbody hn hrec hγ
  simp only [ifzT_inst, zero_inst, VExpr.inst, instVar, tlL_inst, natRecU_liftN inert_fn1Ty,
    inert_dropLvlZ.liftN, inert_nthLvlS.liftN, natRecU_inst inert_fn1Ty, inert_dropLvlZ.inst,
    inert_nthLvlS.inst, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
    VExpr.liftN_zero, inst_lift] at h2
  have hm : Tm env Γ (.app (.app (.app nthLvlS n) (natRecU u1 fn1Ty dropLvlZ nthLvlS n)) γ) := by
    have a1 := HasType.app (nthLvlS_ty.weak0 (Γ := Γ)) hn; simp only [VExpr.inst, inert_fn1Ty.inst] at a1
    have a2 := HasType.app a1 hrec; simp only [inert_fn1Ty.inst] at a2
    have a3 := HasType.app a2 hγ; rwa [nat_inst] at a3
  exact Thm.trans (by otype) hm (by otype) h1 h2

theorem dropLvlT_succ_zero {n : VExpr} (hn : Tm env Γ n) :
    Thm env Γ (dropLvlT (S n) zero =ₒ zero) := by
  orw_ [dropLvlT_succ hn Obj.zeroTy, ifzT_zero Obj.zeroTy (by otype)]

theorem dropLvlT_succ_cons {n h t : VExpr} (hn : Tm env Γ n) (hh : Tm env Γ h) (ht : Tm env Γ t) :
    Thm env Γ (dropLvlT (S n) (S (pair h t)) =ₒ dropLvlT n t) := by
  orw_ [dropLvlT_succ hn (by otype), ifzT_succ (by otype) Obj.zeroTy (by otype), tlL_cons hh ht]

theorem dropLvlT_any_zero {n : VExpr} (hn : Tm env Γ n) : Thm env Γ (dropLvlT n zero =ₒ zero) := by
  refine cases_zero_succ hn (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, dropLvlT_zero Obj.zeroTy]
  · ointro_c; ointro_c hs; orw_ [hs, dropLvlT_succ_zero (by otype)]

theorem insLvlT_zero {k γ : VExpr} (hk : Tm env Γ k) (hγ : Tm env Γ γ) :
    Thm env Γ (insLvlT k zero γ =ₒ S (pair k γ)) := by
  have h1 := primFn2_zero insLvlZ_ty insLvlS_ty hk hγ
  have h2 := beta2_nat (by otype : Tm env (nat :: nat :: Γ) (S (pair (.bvar 1) (.bvar 0)))) hk hγ
  simp only [S_inst_nr, app2_inst, fn_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift] at h2
  have hm : Tm env Γ (.app (.app insLvlZ k) γ) := by
    have a1 := HasType.app (insLvlZ_ty.weak0 (Γ := Γ)) hk; simp only [inert_fn1Ty.inst] at a1
    have a2 := HasType.app a1 hγ; rwa [nat_inst] at a2
  exact Thm.trans (by otype) hm (by otype) h1 h2

theorem insLvlT_succ {k j γ : VExpr} (hk : Tm env Γ k) (hj : Tm env Γ j) (hγ : Tm env Γ γ) :
    Thm env Γ (insLvlT k (S j) γ =ₒ
      ifzT γ (S (pair zero (insLvlT k j zero))) (S (pair (hdL γ) (insLvlT k j (tlL γ))))) := by
  have h1 := primFn2_succ insLvlZ_ty insLvlS_ty hj hk hγ
  have hrec := natRecU_ty inert_fn2Ty (by decide) (by decide) (fun _ => fn2Ty_ty)
    (insLvlZ_ty.weak0 (Γ := Γ)) (insLvlS_ty.weak0 (Γ := Γ)) hj
  have hbody : Tm env (nat :: nat :: fn2Ty :: nat :: Γ)
      (ifzT (.bvar 0) (S (pair zero (.app (.app (.bvar 2) (.bvar 1)) zero)))
        (S (pair (hdL (.bvar 0)) (.app (.app (.bvar 2) (.bvar 1)) (tlL (.bvar 0)))))) := by
    refine ifzTTy (by otype) ?_ ?_
    · have a1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType (nat :: nat :: fn2Ty :: nat :: Γ) (.bvar 2) fn2Ty)
        (by otype : Tm env (nat :: nat :: fn2Ty :: nat :: Γ) (.bvar 1))
      rw [inert_fn1Ty.inst] at a1
      have a2 := HasType.app a1 Obj.zeroTy; rw [nat_inst] at a2
      exact STy (app2Ty (fnTy _) a2 Obj.zeroTy)
    · have a1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType (nat :: nat :: fn2Ty :: nat :: Γ) (.bvar 2) fn2Ty)
        (by otype : Tm env (nat :: nat :: fn2Ty :: nat :: Γ) (.bvar 1))
      rw [inert_fn1Ty.inst] at a1
      have a2 := HasType.app a1 (by otype : Tm env (nat :: nat :: fn2Ty :: nat :: Γ) (tlL (.bvar 0))); rw [nat_inst] at a2
      exact STy (app2Ty (fnTy _) a2 (by otype))
  have h2 := beta4_fn2 hbody hj hrec hk hγ
  simp only [ifzT_inst, S_inst_nr, app2_inst, fn_inst, zero_inst, hdL_inst, tlL_inst, VExpr.inst,
    instVar, natRecU_liftN inert_fn2Ty, inert_insLvlZ.liftN, inert_insLvlS.liftN,
    natRecU_inst inert_fn2Ty, inert_insLvlZ.inst, inert_insLvlS.inst, Nat.reduceLT,
    Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift,
    inst_inst_liftN2] at h2
  have hm : Tm env Γ (.app (.app (.app (.app insLvlS j) (natRecU u2 fn2Ty insLvlZ insLvlS j)) k) γ) := by
    have a1 := HasType.app (insLvlS_ty.weak0 (Γ := Γ)) hj; simp only [VExpr.inst, inert_fn2Ty.inst] at a1
    have a2 := HasType.app a1 hrec; simp only [inert_fn2Ty.inst] at a2
    have a3 := HasType.app a2 hk; simp only [inert_fn1Ty.inst] at a3
    have a4 := HasType.app a3 hγ; rwa [nat_inst] at a4
  exact Thm.trans (by otype) hm (by otype) h1 h2

theorem insLvlT_succ_zero {k j : VExpr} (hk : Tm env Γ k) (hj : Tm env Γ j) :
    Thm env Γ (insLvlT k (S j) zero =ₒ S (pair zero (insLvlT k j zero))) := by
  orw_ [insLvlT_succ hk hj Obj.zeroTy, ifzT_zero (by otype) (by otype)]

theorem insLvlT_succ_cons {k j h t : VExpr} (hk : Tm env Γ k) (hj : Tm env Γ j)
    (hh : Tm env Γ h) (ht : Tm env Γ t) :
    Thm env Γ (insLvlT k (S j) (S (pair h t)) =ₒ S (pair h (insLvlT k j t))) := by
  orw_ [insLvlT_succ hk hj (by otype), ifzT_succ (by otype) (by otype) (by otype), hdL_cons hh ht, tlL_cons hh ht]

theorem delLvlT_zero {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (delLvlT zero γ =ₒ ifzT γ zero (tlL γ)) := by
  have h1 := primFn1_zero delLvlZ_ty delLvlS_ty hγ
  have h2 := beta1_nat (by otype : Tm env (nat :: Γ) (ifzT (.bvar 0) zero (tlL (.bvar 0)))) hγ
  onorm_c at h2
  have hm : Tm env Γ (.app delLvlZ γ) := by
    have a1 := HasType.app (delLvlZ_ty.weak0 (Γ := Γ)) hγ; rwa [nat_inst] at a1
  exact Thm.trans (by otype) hm (by otype) h1 h2

theorem delLvlT_succ {j γ : VExpr} (hj : Tm env Γ j) (hγ : Tm env Γ γ) :
    Thm env Γ (delLvlT (S j) γ =ₒ ifzT γ zero (S (pair (hdL γ) (delLvlT j (tlL γ))))) := by
  have h1 := primFn1_succ delLvlZ_ty delLvlS_ty hj hγ
  have hrec := natRecU_ty inert_fn1Ty (by decide) (by decide) (fun _ => fn1Ty_ty)
    (delLvlZ_ty.weak0 (Γ := Γ)) (delLvlS_ty.weak0 (Γ := Γ)) hj
  have hbody : Tm env (nat :: fn1Ty :: nat :: Γ)
      (ifzT (.bvar 0) zero (S (pair (hdL (.bvar 0)) (.app (.bvar 1) (tlL (.bvar 0)))))) := by
    refine ifzTTy (by otype) Obj.zeroTy ?_
    have h := HasType.app (.bvar (.succ .zero) : env.HasType (nat :: fn1Ty :: nat :: Γ) (.bvar 1) fn1Ty)
      (by otype : Tm env (nat :: fn1Ty :: nat :: Γ) (tlL (.bvar 0)))
    rw [nat_inst] at h
    exact STy (app2Ty (fnTy _) h (by otype))
  have h2 := beta3_fn1 hbody hj hrec hγ
  simp only [ifzT_inst, zero_inst, S_inst_nr, app2_inst, fn_inst, hdL_inst, tlL_inst, VExpr.inst,
    instVar, natRecU_liftN inert_fn1Ty, inert_delLvlZ.liftN, inert_delLvlS.liftN,
    natRecU_inst inert_fn1Ty, inert_delLvlZ.inst, inert_delLvlS.inst, Nat.reduceLT,
    Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift] at h2
  have hm : Tm env Γ (.app (.app (.app delLvlS j) (natRecU u1 fn1Ty delLvlZ delLvlS j)) γ) := by
    have a1 := HasType.app (delLvlS_ty.weak0 (Γ := Γ)) hj; simp only [VExpr.inst, inert_fn1Ty.inst] at a1
    have a2 := HasType.app a1 hrec; simp only [inert_fn1Ty.inst] at a2
    have a3 := HasType.app a2 hγ; rwa [nat_inst] at a3
  exact Thm.trans (by otype) hm (by otype) h1 h2

theorem delLvlT_zero_zero : Thm env Γ (delLvlT zero zero =ₒ zero) := by
  orw_ [delLvlT_zero Obj.zeroTy, ifzT_zero Obj.zeroTy (by otype)]

theorem delLvlT_zero_cons {h t : VExpr} (hh : Tm env Γ h) (ht : Tm env Γ t) :
    Thm env Γ (delLvlT zero (S (pair h t)) =ₒ t) := by
  orw_ [delLvlT_zero (by otype), ifzT_succ (by otype) Obj.zeroTy (by otype), tlL_cons hh ht]

theorem delLvlT_succ_zero {j : VExpr} (hj : Tm env Γ j) : Thm env Γ (delLvlT (S j) zero =ₒ zero) := by
  orw_ [delLvlT_succ hj Obj.zeroTy, ifzT_zero Obj.zeroTy (by otype)]

theorem delLvlT_succ_cons {j h t : VExpr} (hj : Tm env Γ j) (hh : Tm env Γ h) (ht : Tm env Γ t) :
    Thm env Γ (delLvlT (S j) (S (pair h t)) =ₒ S (pair h (delLvlT j t))) := by
  orw_ [delLvlT_succ hj (by otype), ifzT_succ (by otype) Obj.zeroTy (by otype), hdL_cons hh ht, tlL_cons hh ht]

theorem srecStep_app_ty {step f e γ : VExpr}
    (hs : env.HasType [] step (.forallE fn2Ty fn2Ty)) (hf : env.HasType Γ f fn2Ty)
    (he : Tm env Γ e) (hγ : Tm env Γ γ) :
    Tm env Γ (.app (.app (.app step f) e) γ) := by
  have hs' : env.HasType Γ step (.forallE fn2Ty fn2Ty) := hs.weak0 (Γ := Γ)
  have a1 := HasType.app hs' hf
  simp only [inert_fn2Ty.inst] at a1
  have a2 := HasType.app a1 he
  simp only [inert_fn1Ty.inst] at a2
  have a3 := HasType.app a2 hγ
  rwa [nat_inst] at a3

theorem lenListT_unfold {L : VExpr} (hL : Tm env Γ L) :
    Thm env Γ (lenListT L =ₒ ifzT L zero (S (lenListT (tlL L)))) := by
  have hext : ∀ {Δ : List VExpr} {f g e γ : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ γ →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ γ', .app (.app f.lift.lift e') γ' =ₒ .app (.app g.lift.lift e') γ') →
      Thm env Δ (.app (.app (.app lenListStep f) e) γ =ₒ .app (.app (.app lenListStep g) e) γ) := by
    intro Δ f g e γ hf hg he hγ hagree
    have hbody : Tm env (nat :: nat :: fn2Ty :: Δ) (ifzT (.bvar 1) zero (S (.app (.app (.bvar 2) (tlL (.bvar 1))) zero))) := by
      refine ifzTTy (by otype) Obj.zeroTy ?_
      have h1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType (nat :: nat :: fn2Ty :: Δ) (.bvar 2) fn2Ty)
        (by otype : Tm env (nat :: nat :: fn2Ty :: Δ) (tlL (.bvar 1)))
      rw [inert_fn1Ty.inst] at h1
      have h2 := HasType.app h1 Obj.zeroTy; rw [nat_inst] at h2
      exact STy h2
    have htf : Tm env Δ (ifzT e zero (S (.app (.app f (tlL e)) zero))) := by
      refine ifzTTy he Obj.zeroTy ?_
      have a1 := HasType.app hf (by otype : Tm env Δ (tlL e)); rw [inert_fn1Ty.inst] at a1
      have a2 := HasType.app a1 Obj.zeroTy; rw [nat_inst] at a2; exact STy a2
    have htg : Tm env Δ (ifzT e zero (S (.app (.app g (tlL e)) zero))) := by
      refine ifzTTy he Obj.zeroTy ?_
      have a1 := HasType.app hg (by otype : Tm env Δ (tlL e)); rw [inert_fn1Ty.inst] at a1
      have a2 := HasType.app a1 Obj.zeroTy; rw [nat_inst] at a2; exact STy a2
    have bf := beta_srecFn hbody hf he hγ
    have bg := beta_srecFn hbody hg he hγ
    simp only [ifzT_inst, zero_inst, S_inst_nr, tlL_inst, VExpr.inst, instVar, Nat.reduceLT,
      Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, inst_lift, inst_inst_liftN2] at bf bg
    have hmid : Thm env Δ (ifzT e zero (S (.app (.app f (tlL e)) zero)) =ₒ
        ifzT e zero (S (.app (.app g (tlL e)) zero))) := by
      refine cases_zero_succ he (EqNTy htf htg) ?_ ?_
      · ointro_c hz
        have hf1 : env.HasType ((e =ₒ zero) :: Δ) f.lift fn2Ty := by
          simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf.weak (B := e =ₒ zero)
        have hg1 : env.HasType ((e =ₒ zero) :: Δ) g.lift fn2Ty := by
          simpa only [inert_fn2Ty.liftN, VExpr.lift] using hg.weak (B := e =ₒ zero)
        have hft1 : Tm env ((e =ₒ zero) :: Δ) (S (.app (.app f.lift (tlL e.lift)) zero)) := by
          have a1 := HasType.app hf1 (by otype : Tm env ((e =ₒ zero) :: Δ) (tlL e.lift))
          rw [inert_fn1Ty.inst] at a1
          have a2 := HasType.app a1 Obj.zeroTy; rw [nat_inst] at a2; exact STy a2
        have hgt1 : Tm env ((e =ₒ zero) :: Δ) (S (.app (.app g.lift (tlL e.lift)) zero)) := by
          have a1 := HasType.app hg1 (by otype : Tm env ((e =ₒ zero) :: Δ) (tlL e.lift))
          rw [inert_fn1Ty.inst] at a1
          have a2 := HasType.app a1 Obj.zeroTy; rw [nat_inst] at a2; exact STy a2
        have h1 : Thm env ((e =ₒ zero) :: Δ) (ifzT e.lift zero (S (.app (.app f.lift (tlL e.lift)) zero)) =ₒ zero) := by
          have hc := ifzT_congr_c (weakNat he) Obj.zeroTy Obj.zeroTy hft1 hz
          exact Thm.trans (ifzTTy (weakNat he) Obj.zeroTy hft1) (ifzTTy Obj.zeroTy Obj.zeroTy hft1) Obj.zeroTy
            hc (ifzT_zero Obj.zeroTy hft1)
        have h2 : Thm env ((e =ₒ zero) :: Δ) (ifzT e.lift zero (S (.app (.app g.lift (tlL e.lift)) zero)) =ₒ zero) := by
          have hc := ifzT_congr_c (weakNat he) Obj.zeroTy Obj.zeroTy hgt1 hz
          exact Thm.trans (ifzTTy (weakNat he) Obj.zeroTy hgt1) (ifzTTy Obj.zeroTy Obj.zeroTy hgt1) Obj.zeroTy
            hc (ifzT_zero Obj.zeroTy hgt1)
        exact Thm.trans (ifzTTy (weakNat he) Obj.zeroTy hft1) Obj.zeroTy (ifzTTy (weakNat he) Obj.zeroTy hgt1)
          h1 (Thm.symm (ifzTTy (weakNat he) Obj.zeroTy hgt1) Obj.zeroTy h2)
      · ointro_c; ointro_c hs
        have hlt : Thm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (tlL e.lift.lift <ₒ e.lift.lift) := by
          orw_ [hs]; unfold tlL; orw_ [sub_one_succ]
          exact lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (le_refl (STy (by otype)))
        have ha2 := (hagree.weak (A := nat)).weak (A := e.lift =ₒ S (.bvar 0))
        have s1 := Thm.allE ha2 (by otype : Tm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (tlL e.lift.lift))
        simp only [obj_simp] at s1
        have hlt' : Thm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (tlL (e.liftN 1 0 |>.liftN 1 0) <ₒ (e.liftN 1 0 |>.liftN 1 0)) := by
          simpa only [obj_simp] using hlt
        have s2 := Thm.allE (s1.mp hlt') Obj.zeroTy
        simp only [obj_simp] at s2
        have hf2 : env.HasType ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) f.lift.lift fn2Ty := by
          simpa only [inert_fn2Ty.liftN, VExpr.lift] using (hf.weak (B := nat)).weak (B := e.lift =ₒ S (.bvar 0))
        have hg2 : env.HasType ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) g.lift.lift fn2Ty := by
          simpa only [inert_fn2Ty.liftN, VExpr.lift] using (hg.weak (B := nat)).weak (B := e.lift =ₒ S (.bvar 0))
        have hfe : Tm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (.app (.app f.lift.lift (tlL e.lift.lift)) zero) := by
          have a1 := HasType.app hf2 (by otype : Tm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (tlL e.lift.lift)); rw [inert_fn1Ty.inst] at a1
          have a2 := HasType.app a1 Obj.zeroTy; rwa [nat_inst] at a2
        have hge : Tm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (.app (.app g.lift.lift (tlL e.lift.lift)) zero) := by
          have a1 := HasType.app hg2 (by otype : Tm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (tlL e.lift.lift)); rw [inert_fn1Ty.inst] at a1
          have a2 := HasType.app a1 Obj.zeroTy; rwa [nat_inst] at a2
        have h1 : Thm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (ifzT e.lift.lift zero (S (.app (.app f.lift.lift (tlL e.lift.lift)) zero)) =ₒ
            S (.app (.app f.lift.lift (tlL e.lift.lift)) zero)) := by
          have hc := ifzT_congr_c (weakNat (weakNat he)) (by otype) Obj.zeroTy (STy hfe) hs
          exact Thm.trans (ifzTTy (weakNat (weakNat he)) Obj.zeroTy (STy hfe))
            (ifzTTy (by otype) Obj.zeroTy (STy hfe)) (STy hfe) hc (ifzT_succ (by otype) Obj.zeroTy (STy hfe))
        have h2 : Thm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (ifzT e.lift.lift zero (S (.app (.app g.lift.lift (tlL e.lift.lift)) zero)) =ₒ
            S (.app (.app g.lift.lift (tlL e.lift.lift)) zero)) := by
          have hc := ifzT_congr_c (weakNat (weakNat he)) (by otype) Obj.zeroTy (STy hge) hs
          exact Thm.trans (ifzTTy (weakNat (weakNat he)) Obj.zeroTy (STy hge))
            (ifzTTy (by otype) Obj.zeroTy (STy hge)) (STy hge) hc (ifzT_succ (by otype) Obj.zeroTy (STy hge))
        have hS : Thm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (S (.app (.app f.lift.lift (tlL e.lift.lift)) zero) =ₒ
            S (.app (.app g.lift.lift (tlL e.lift.lift)) zero)) := by
          have s2' : Thm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (.app (.app f.lift.lift (tlL e.lift.lift)) zero =ₒ
              .app (.app g.lift.lift (tlL e.lift.lift)) zero) := s2
          have h := Thm.congr (f := S (.bvar 0)) (STy (.bvar .zero)) hfe hge s2'
          simpa only [S_inst_nr, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] using h
        exact Thm.trans (ifzTTy (weakNat (weakNat he)) Obj.zeroTy (STy hfe)) (STy hfe)
          (ifzTTy (weakNat (weakNat he)) Obj.zeroTy (STy hge))
          h1 (Thm.trans (STy hfe) (STy hge) (ifzTTy (weakNat (weakNat he)) Obj.zeroTy (STy hge))
            hS (Thm.symm (ifzTTy (weakNat (weakNat he)) Obj.zeroTy (STy hge)) (STy hge) h2))
    exact Thm.trans (srecStep_app_ty lenListStep_ty hf he hγ) htf (srecStep_app_ty lenListStep_ty hg he hγ) bf
      (Thm.trans htf htg (srecStep_app_ty lenListStep_ty hg he hγ) hmid
        (Thm.symm (srecStep_app_ty lenListStep_ty hg he hγ) htg bg))
  have hu := srecFn_unfold inert_lenListStep lenListStep_ty hext hL Obj.zeroTy
  have hbody : Tm env (nat :: nat :: fn2Ty :: Γ) (ifzT (.bvar 1) zero (S (.app (.app (.bvar 2) (tlL (.bvar 1))) zero))) := by
    refine ifzTTy (by otype) Obj.zeroTy ?_
    have h1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType (nat :: nat :: fn2Ty :: Γ) (.bvar 2) fn2Ty)
      (by otype : Tm env (nat :: nat :: fn2Ty :: Γ) (tlL (.bvar 1)))
    rw [inert_fn1Ty.inst] at h1
    have h2 := HasType.app h1 Obj.zeroTy; rw [nat_inst] at h2
    exact STy h2
  have hb := beta_srecFn hbody (srecFnLam_ty lenListStep_ty) hL Obj.zeroTy
  simp only [ifzT_inst, zero_inst, S_inst_nr, tlL_inst, VExpr.inst, instVar, Nat.reduceLT,
    Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, inst_lift, inst_inst_liftN2] at hb
  have hlam : Thm env Γ (.app (.app (srecFnLam lenListStep) (tlL L)) zero =ₒ lenListT (tlL L)) := by
    have h := beta2_nat (srecFn_ty lenListStep_ty (.bvar (.succ .zero) : Tm env (nat :: nat :: Γ) (.bvar 1))
      (.bvar .zero : Tm env (nat :: nat :: Γ) (.bvar 0))) (by otype : Tm env Γ (tlL L)) Obj.zeroTy
    simp only [srecFn_inst inert_lenListStep, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
      Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift] at h
    exact h
  have hm1 : Tm env Γ (.app (.app (.app lenListStep (srecFnLam lenListStep)) L) zero) :=
    srecStep_app_ty lenListStep_ty (srecFnLam_ty lenListStep_ty) hL Obj.zeroTy
  have hml : Tm env Γ (.app (.app (srecFnLam lenListStep) (tlL L)) zero) := by
    have a1 := HasType.app (srecFnLam_ty lenListStep_ty (Γ := Γ)) (by otype : Tm env Γ (tlL L))
    rw [inert_fn1Ty.inst] at a1
    have a2 := HasType.app a1 Obj.zeroTy; rwa [nat_inst] at a2
  have hm2 : Tm env Γ (ifzT L zero (S (.app (.app (srecFnLam lenListStep) (tlL L)) zero))) :=
    ifzTTy hL Obj.zeroTy (STy hml)
  have h3 : Thm env Γ (ifzT L zero (S (.app (.app (srecFnLam lenListStep) (tlL L)) zero)) =ₒ
      ifzT L zero (S (lenListT (tlL L)))) := by
    have hS := Thm.congr (f := S (.bvar 0)) (STy (.bvar .zero)) hml (by otype) hlam
    simp only [S_inst_nr, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] at hS
    exact ifzT_congr_b hL Obj.zeroTy (STy hml) (by otype) hS
  exact Thm.trans (by otype) hm1 (by otype) hu (Thm.trans hm1 hm2 (by otype) hb h3)

theorem lenListT_zero : Thm env Γ (lenListT zero =ₒ zero) := by
  orw_ [lenListT_unfold Obj.zeroTy, ifzT_zero Obj.zeroTy (by otype)]

theorem lenListT_cons {a L : VExpr} (ha : Tm env Γ a) (hL : Tm env Γ L) :
    Thm env Γ (lenListT (S (pair a L)) =ₒ S (lenListT L)) := by
  orw_ [lenListT_unfold (by otype), ifzT_succ (by otype) Obj.zeroTy (by otype), tlL_cons ha hL]

/-- `nthLvlT` on `insLvlT`: `i < j → nthLvlT i (insLvlT k j γ) = nthLvlT i γ`. -/
theorem nthLvlT_insLvlT_lt :
    Thm env [] (∀ₒ j, ∀ₒ i, ∀ₒ k, ∀ₒ γ, i <ₒ j →ₒ nthLvlT i (insLvlT k j γ) =ₒ nthLvlT i γ) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c hlt
    exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hlt
    -- ctx: 0: hlt, 1: γ, 2: k, 3: i, 4: ih, 5: j
    refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
    · ointro_c hi0
      refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
      · ointro_c hγ0
        have hi0' := hi0.weak (A := .bvar 2 =ₒ zero); onorm_c at hi0'
        orw_ [hi0', hγ0, insLvlT_succ_zero (by otype) (by otype), nthLvlT_zero_cons Obj.zeroTy (by otype), nthLvlT_zero_zero]
      · ointro_c; ointro_c hγS
        have hi0' := (hi0.weak (A := nat)).weak (A := .bvar 3 =ₒ S (.bvar 0)); onorm_c at hi0'
        have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
        orw_ [hi0', hγp, insLvlT_succ_cons (by otype) (by otype) (by otype) (by otype),
          nthLvlT_zero_cons (by otype) (by otype), nthLvlT_zero_cons (by otype) (by otype)]
    · ointro_c; ointro_c hiS
      have h1 := (hlt.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)); onorm_c at h1
      orw_ [hiS] at h1
      have hlt' := le_of_succ_le_succ (by otype) (by otype) h1
      have ihw := ((((((ih.weak (A := nat)).weak (A := nat)).weak (A := nat)).weak
        (A := .bvar 2 <ₒ S (.bvar 4))).weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)))
      onorm_c at ihw
      have s1 := Thm.allE ihw (by otype : Tm env _ (.bvar 1)); onorm_c at s1
      have s2 := Thm.allE s1 (by otype : Tm env _ (.bvar 4)); onorm_c at s2
      refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
      · ointro_c hγ0
        have hiS' := hiS.weak (A := .bvar 3 =ₒ zero); onorm_c at hiS'
        have s3 := Thm.allE (s2.weak (A := .bvar 3 =ₒ zero)) Obj.zeroTy; onorm_c at s3
        have hlt1 := hlt'.weak (A := .bvar 3 =ₒ zero); onorm_c at hlt1
        have hr := s3.mp hlt1
        orw_ [hiS', hγ0, insLvlT_succ_zero (by otype) (by otype),
          nthLvlT_succ_cons (by otype) Obj.zeroTy (by otype), hr, nthLvlT_succ_zero (by otype),
          nthLvlT_any_zero (by otype)]
      · ointro_c; ointro_c hγS
        have hiS' := (hiS.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)); onorm_c at hiS'
        have s3 := Thm.allE ((s2.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0))) (by otype : Tm env _ (snd (.bvar 1)))
        onorm_c at s3
        have hlt2 := (hlt'.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)); onorm_c at hlt2
        have hr := s3.mp hlt2
        have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
        orw_ [hiS', hγp, insLvlT_succ_cons (by otype) (by otype) (by otype) (by otype),
          nthLvlT_succ_cons (by otype) (by otype) (by otype),
          nthLvlT_succ_cons (by otype) (by otype) (by otype), hr]

/-- `nthLvlT` on `insLvlT`: `nthLvlT j (insLvlT k j γ) = k`. -/
theorem nthLvlT_insLvlT_eq :
    Thm env [] (∀ₒ j, ∀ₒ k, ∀ₒ γ, nthLvlT j (insLvlT k j γ) =ₒ k) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c
    orw_ [insLvlT_zero (by otype) (by otype), nthLvlT_zero_cons (by otype) (by otype)]
  · onorm_c; ointro_c ih; ointro_c; ointro_c
    have ihw := (ih.weak (A := nat)).weak (A := nat); onorm_c at ihw
    have s1 := Thm.allE ihw (by otype : Tm env _ (.bvar 1)); onorm_c at s1
    refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
    · ointro_c hγ0
      have s2 := Thm.allE (s1.weak (A := .bvar 0 =ₒ zero)) Obj.zeroTy; onorm_c at s2
      orw_ [hγ0, insLvlT_succ_zero (by otype) (by otype),
        nthLvlT_succ_cons (by otype) Obj.zeroTy (by otype), s2]
    · ointro_c; ointro_c hγS
      have s2 := Thm.allE ((s1.weak (A := nat)).weak (A := .bvar 1 =ₒ S (.bvar 0))) (by otype : Tm env _ (snd (.bvar 1)))
      onorm_c at s2
      have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
      orw_ [hγp, insLvlT_succ_cons (by otype) (by otype) (by otype) (by otype),
        nthLvlT_succ_cons (by otype) (by otype) (by otype), s2]

/-- `nthLvlT` on `insLvlT`: `j ≤ i → nthLvlT (S i) (insLvlT k j γ) = nthLvlT i γ`. -/
theorem nthLvlT_insLvlT_ge :
    Thm env [] (∀ₒ j, ∀ₒ i, ∀ₒ k, ∀ₒ γ, j ≤ₒ i →ₒ nthLvlT (S i) (insLvlT k j γ) =ₒ nthLvlT i γ) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _h
    orw_ [insLvlT_zero (by otype) (by otype), nthLvlT_succ_cons (by otype) (by otype) (by otype)]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hle
    refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
    · ointro_c hi0
      have hle1 := hle.weak (A := .bvar 3 =ₒ zero); onorm_c at hle1
      orw_ [hi0] at hle1
      exact Thm.exfalso (not_lt_zero (by otype) hle1) (by otype)
    · ointro_c; ointro_c hiS
      have h1 := (hle.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)); onorm_c at h1
      orw_ [hiS] at h1
      have hle' := le_of_succ_le_succ (by otype) (by otype) h1
      have ihw := ((((((ih.weak (A := nat)).weak (A := nat)).weak (A := nat)).weak
        (A := S (.bvar 4) ≤ₒ .bvar 2)).weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)))
      onorm_c at ihw
      have s1 := Thm.allE ihw (by otype : Tm env _ (.bvar 1)); onorm_c at s1
      have s2 := Thm.allE s1 (by otype : Tm env _ (.bvar 4)); onorm_c at s2
      refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
      · ointro_c hγ0
        have hiS' := hiS.weak (A := .bvar 3 =ₒ zero); onorm_c at hiS'
        have s3 := Thm.allE (s2.weak (A := .bvar 3 =ₒ zero)) Obj.zeroTy; onorm_c at s3
        have hle1 := hle'.weak (A := .bvar 3 =ₒ zero); onorm_c at hle1
        have hr := s3.mp hle1
        orw_ [hiS', hγ0, insLvlT_succ_zero (by otype) (by otype),
          nthLvlT_succ_cons (by otype) Obj.zeroTy (by otype), hr,
          nthLvlT_succ_zero (by otype), nthLvlT_any_zero (by otype)]
      · ointro_c; ointro_c hγS
        have hiS' := (hiS.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)); onorm_c at hiS'
        have s3 := Thm.allE ((s2.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0))) (by otype : Tm env _ (snd (.bvar 1)))
        onorm_c at s3
        have hle2 := (hle'.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)); onorm_c at hle2
        have hr := s3.mp hle2
        have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
        orw_ [hiS', hγp, insLvlT_succ_cons (by otype) (by otype) (by otype) (by otype),
          nthLvlT_succ_cons (by otype) (by otype) (by otype),
          nthLvlT_succ_cons (by otype) (by otype) (by otype), hr]

/-- `nthLvlT` on `delLvlT`: `i < j → nthLvlT i (delLvlT j γ) = nthLvlT i γ`. -/
theorem nthLvlT_delLvlT_lt :
    Thm env [] (∀ₒ j, ∀ₒ i, ∀ₒ γ, i <ₒ j →ₒ nthLvlT i (delLvlT j γ) =ₒ nthLvlT i γ) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c hlt
    exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c hlt
    -- ctx: 0: hlt, 1: γ, 2: i, 3: ih, 4: j
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hγ0
      orw_ [hγ0, delLvlT_succ_zero (by otype), nthLvlT_any_zero (by otype)]
    · ointro_c; ointro_c hγS
      have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
      refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
      · ointro_c hi0
        have hγp' := hγp.weak (A := .bvar 4 =ₒ zero); onorm_c at hγp'
        orw_ [hi0, hγp', delLvlT_succ_cons (by otype) (by otype) (by otype),
          nthLvlT_zero_cons (by otype) (by otype), nthLvlT_zero_cons (by otype) (by otype)]
      · ointro_c; ointro_c hiS
        have hγp' := (hγp.weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)); onorm_c at hγp'
        have h1 := (((hlt.weak (A := nat)).weak (A := .bvar 2 =ₒ S (.bvar 0))).weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0))
        onorm_c at h1; orw_ [hiS] at h1
        have hlt' := le_of_succ_le_succ (by otype) (by otype) h1
        have ihw := (((((((ih.weak (A := nat)).weak (A := nat)).weak (A := .bvar 1 <ₒ S (.bvar 3))).weak
          (A := nat)).weak (A := .bvar 2 =ₒ S (.bvar 0))).weak (A := nat)).weak (A := .bvar 5 =ₒ S (.bvar 0)))
        onorm_c at ihw
        have s1 := Thm.allE ihw (by otype : Tm env _ (.bvar 1)); onorm_c at s1
        have s2 := Thm.allE s1 (by otype : Tm env _ (snd (.bvar 3))); onorm_c at s2
        have hr := s2.mp hlt'
        orw_ [hiS, hγp', delLvlT_succ_cons (by otype) (by otype) (by otype),
          nthLvlT_succ_cons (by otype) (by otype) (by otype),
          nthLvlT_succ_cons (by otype) (by otype) (by otype), hr]

/-- `nthLvlT` on `delLvlT`: `j ≤ i → nthLvlT i (delLvlT j γ) = nthLvlT (S i) γ`. -/
theorem nthLvlT_delLvlT_ge :
    Thm env [] (∀ₒ j, ∀ₒ i, ∀ₒ γ, j ≤ₒ i →ₒ nthLvlT i (delLvlT j γ) =ₒ nthLvlT (S i) γ) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c _h
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hγ0
      orw_ [hγ0, delLvlT_zero_zero, nthLvlT_any_zero (by otype), nthLvlT_succ_zero (by otype)]
    · ointro_c; ointro_c hγS
      have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
      orw_ [hγp, delLvlT_zero_cons (by otype) (by otype), nthLvlT_succ_cons (by otype) (by otype) (by otype)]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c hle
    refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
    · ointro_c hi0
      have hle1 := hle.weak (A := .bvar 2 =ₒ zero); onorm_c at hle1; orw_ [hi0] at hle1
      exact Thm.exfalso (not_lt_zero (by otype) hle1) (by otype)
    · ointro_c; ointro_c hiS
      have h1 := (hle.weak (A := nat)).weak (A := .bvar 3 =ₒ S (.bvar 0)); onorm_c at h1
      orw_ [hiS] at h1
      have hle' := le_of_succ_le_succ (by otype) (by otype) h1
      refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
      · ointro_c hγ0
        orw_ [hγ0, delLvlT_succ_zero (by otype), nthLvlT_any_zero (by otype), nthLvlT_succ_zero (by otype)]
      · ointro_c; ointro_c hγS
        have hiS' := (hiS.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)); onorm_c at hiS'
        have ihw := (((((((ih.weak (A := nat)).weak (A := nat)).weak (A := S (.bvar 3) ≤ₒ .bvar 1)).weak
          (A := nat)).weak (A := .bvar 3 =ₒ S (.bvar 0))).weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)))
        onorm_c at ihw
        have s1 := Thm.allE ihw (by otype : Tm env _ (.bvar 3)); onorm_c at s1
        have s2 := Thm.allE s1 (by otype : Tm env _ (snd (.bvar 1))); onorm_c at s2
        have hle2 := (hle'.weak (A := nat)).weak (A := .bvar 4 =ₒ S (.bvar 0)); onorm_c at hle2
        have hr := s2.mp hle2
        have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
        orw_ [hiS', hγp, delLvlT_succ_cons (by otype) (by otype) (by otype),
          nthLvlT_succ_cons (by otype) (by otype) (by otype),
          nthLvlT_succ_cons (by otype) (by otype) (by otype), hr]

/-- `dropLvlT j (delLvlT j γ) = tlL (dropLvlT j γ)` unconditionally. -/
theorem dropLvlT_delLvlT :
    Thm env [] (∀ₒ j, ∀ₒ γ, dropLvlT j (delLvlT j γ) =ₒ tlL (dropLvlT j γ)) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c
    refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
    · ointro_c hγ0
      orw_ [hγ0, delLvlT_zero_zero, dropLvlT_zero Obj.zeroTy, tlL_zero]
    · ointro_c; ointro_c hγS
      have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
      orw_ [hγp, delLvlT_zero_cons (by otype) (by otype), dropLvlT_zero (by otype),
        dropLvlT_zero (by otype), tlL_cons (by otype) (by otype)]
  · onorm_c; ointro_c ih; ointro_c
    refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
    · ointro_c hγ0
      orw_ [hγ0, delLvlT_succ_zero (by otype), dropLvlT_succ_zero (by otype), tlL_zero]
    · ointro_c; ointro_c hγS
      have ihw := ((ih.weak (A := nat)).weak (A := nat)).weak (A := .bvar 1 =ₒ S (.bvar 0))
      onorm_c at ihw
      have hr := Thm.allE ihw (by otype : Tm env _ (snd (.bvar 1))); onorm_c at hr
      have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
      orw_ [hγp, delLvlT_succ_cons (by otype) (by otype) (by otype),
        dropLvlT_succ_cons (by otype) (by otype) (by otype),
        dropLvlT_succ_cons (by otype) (by otype) (by otype), hr]

end LvlLemmas

/-! ### Syntactic universe level `flevelT e γ` -/

/-- Constant level table matching `Friedman.flevel` on `.const c ls`. -/
def flevelConstT (c ls : VExpr) : VExpr :=
  ifzT (eqzT c (numT (encName ``Nat))) (lit 2) <|
  ifzT (eqzT c (numT (encName ``Nat.zero))) (lit 1) <|
  ifzT (eqzT c (numT (encName ``Nat.succ))) (lit 1) <|
  ifzT (eqzT c (numT (encName ``Nat.rec))) (ifzT ls zero (sub (levT (hdL ls)) (lit 1))) zero

@[obj_simp] theorem flevelConstT_liftN {c ls : VExpr} {n k : Nat} :
    (flevelConstT c ls).liftN n k = flevelConstT (c.liftN n k) (ls.liftN n k) := by
  simp only [flevelConstT, ifzT_liftN, eqzT_liftN, numT_liftN, lit_liftN, zero_liftN,
    sub_liftN, levT_liftN, hdL_liftN]

@[obj_simp] theorem flevelConstT_inst {c ls x : VExpr} {k : Nat} :
    (flevelConstT c ls).inst x k = flevelConstT (c.inst x k) (ls.inst x k) := by
  simp only [flevelConstT, ifzT_inst, eqzT_inst, numT_inst, lit_inst, zero_inst,
    sub_inst, levT_inst, hdL_inst]

theorem flevelConstTTy {env : Typing} [ObjEnv env] {Γ : List VExpr} {c ls : VExpr}
    (hc : Tm env Γ c) (hls : Tm env Γ ls) : Tm env Γ (flevelConstT c ls) := by
  unfold flevelConstT; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine flevelConstTTy ?_ ?_) <;> otype))

private def flevelStep : VExpr :=
  .lam fn2Ty (.lam nat (.lam nat (
    let e := VExpr.bvar 1
    let γ := VExpr.bvar 0
    let x := div 7 e
    let r := mod 7 e
    let rec1 := fun a g => VExpr.app (.app (.bvar 2) a) g
    disp7 r
      (nthLvlT x γ)
      (add (sub (levT x) (lit 1)) (lit 2))
      (flevelConstT (fst x) (snd x))
      (rec1 (fst x) γ)
      (rec1 (snd x) (S (pair (sub (rec1 (fst x) γ) (lit 1)) γ)))
      (rec1 (snd x) (S (pair (sub (rec1 (fst x) γ) (lit 1)) γ)))
      (rec1 (snd (snd x)) γ))))

/-- Object-level syntactic universe level `flevelT e γ`. -/
def flevelT (e γ : VExpr) : VExpr := srecFn flevelStep e γ

private theorem inert_flevelStep : Inert flevelStep :=
  inert_of_lift1_eq (by
    simp only [flevelStep, div, mod, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, disp7_liftN,
      nthLvlT_liftN, add_liftN, levT_liftN, lit_liftN, flevelConstT_liftN,
      app2_liftN, fn_liftN, zero_liftN, S_liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem flevelT_liftN {e γ : VExpr} {m k : Nat} :
    (flevelT e γ).liftN m k = flevelT (e.liftN m k) (γ.liftN m k) :=
  srecFn_liftN inert_flevelStep m k

@[obj_simp] theorem flevelT_inst {e γ x : VExpr} {k : Nat} :
    (flevelT e γ).inst x k = flevelT (e.inst x k) (γ.inst x k) :=
  srecFn_inst inert_flevelStep k

private theorem flevelStep_ty {env : Typing} [ObjEnv env] :
    env.HasType [] flevelStep (.forallE fn2Ty fn2Ty) := by
  refine .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT ?_))
  have hrec : ∀ {a g : VExpr}, Tm env [nat, nat, fn2Ty] a → Tm env [nat, nat, fn2Ty] g →
      Tm env [nat, nat, fn2Ty] (.app (.app (.bvar 2) a) g) := fun ha hg => by
    have h1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType [nat, nat, fn2Ty] (.bvar 2) fn2Ty) ha
    rw [inert_fn1Ty.inst] at h1
    have h2 := HasType.app h1 hg; rwa [nat_inst] at h2
  refine disp7Ty (by otype) (by otype) (by otype) (by otype)
    (hrec (by otype) (by otype))
    (hrec (by otype) (STy (app2Ty (fnTy _) (by otype) (app2Ty (fnTy _) (litTy 1) (hrec (by otype) (by otype))))))
    (hrec (by otype) (STy (app2Ty (fnTy _) (by otype) (app2Ty (fnTy _) (litTy 1) (hrec (by otype) (by otype))))))
    (hrec (by otype) (by otype))

theorem flevelTTy {env : Typing} [ObjEnv env] {Γ : List VExpr} {e γ : VExpr}
    (he : Tm env Γ e) (hγ : Tm env Γ γ) : Tm env Γ (flevelT e γ) :=
  srecFn_ty flevelStep_ty he hγ

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine flevelTTy ?_ ?_) <;> otype))

section FLevelLemmas
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 600000

/-- Tag-7 decomposition helper: `fst (div 7 e) < e` and `snd (div 7 e) < e` when `mod 7 e = lit t` (`t ≥ 1`). -/
theorem tag7_sub_lt {e : VExpr} {t : Nat} (ht : 1 ≤ t) (ht7 : t < 7) (he : Tm env Γ e)
    (hmod : Thm env Γ (mod 7 e =ₒ lit t)) :
    Thm env Γ (div 7 e <ₒ e) := by
  have hd := Thm.conjE1 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
  orw_ [hmod] at hd
  obtain ⟨t', rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  have hlt := lt_tag (k := 7) (by decide) (by otype : Tm env Γ (div 7 e)) (litTy t')
  change Thm env Γ (e =ₒ add (mul (lit 7) (div 7 e)) (S (lit t'))) at hd
  orw_ [← hd] at hlt; exact hlt

private theorem flevelStep_body {Δ : List VExpr} : Tm env (nat :: nat :: fn2Ty :: Δ)
    (disp7 (mod 7 (.bvar 1))
      (nthLvlT (div 7 (.bvar 1)) (.bvar 0))
      (add (sub (levT (div 7 (.bvar 1))) (lit 1)) (lit 2))
      (flevelConstT (fst (div 7 (.bvar 1))) (snd (div 7 (.bvar 1))))
      (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) (.bvar 0))
      (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) (S (pair (sub (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) (.bvar 0)) (lit 1)) (.bvar 0))))
      (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) (S (pair (sub (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) (.bvar 0)) (lit 1)) (.bvar 0))))
      (.app (.app (.bvar 2) (snd (snd (div 7 (.bvar 1))))) (.bvar 0))) := by
  have hrec : ∀ {a g : VExpr}, Tm env (nat :: nat :: fn2Ty :: Δ) a → Tm env (nat :: nat :: fn2Ty :: Δ) g →
      Tm env (nat :: nat :: fn2Ty :: Δ) (.app (.app (.bvar 2) a) g) := fun ha hg => by
    have h1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType (nat :: nat :: fn2Ty :: Δ) (.bvar 2) fn2Ty) ha
    rw [inert_fn1Ty.inst] at h1
    have h2 := HasType.app h1 hg; rwa [nat_inst] at h2
  exact disp7Ty (by otype) (by otype) (by otype) (by otype)
    (hrec (by otype) (by otype))
    (hrec (by otype) (STy (app2Ty (fnTy _) (by otype) (app2Ty (fnTy _) (litTy 1) (hrec (by otype) (by otype))))))
    (hrec (by otype) (STy (app2Ty (fnTy _) (by otype) (app2Ty (fnTy _) (litTy 1) (hrec (by otype) (by otype))))))
    (hrec (by otype) (by otype))

private theorem flevelStep_inst_red {h e γ : VExpr} :
    ((((disp7 (mod 7 (.bvar 1))
      (nthLvlT (div 7 (.bvar 1)) (.bvar 0))
      (add (sub (levT (div 7 (.bvar 1))) (lit 1)) (lit 2))
      (flevelConstT (fst (div 7 (.bvar 1))) (snd (div 7 (.bvar 1))))
      (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) (.bvar 0))
      (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) (S (pair (sub (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) (.bvar 0)) (lit 1)) (.bvar 0))))
      (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) (S (pair (sub (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) (.bvar 0)) (lit 1)) (.bvar 0))))
      (.app (.app (.bvar 2) (snd (snd (div 7 (.bvar 1))))) (.bvar 0))).inst h 2).inst e 1).inst γ 0) =
    disp7 (mod 7 e) (nthLvlT (div 7 e) γ) (add (sub (levT (div 7 e)) (lit 1)) (lit 2))
      (flevelConstT (fst (div 7 e)) (snd (div 7 e)))
      (.app (.app h (fst (div 7 e))) γ)
      (.app (.app h (snd (div 7 e))) (S (pair (sub (.app (.app h (fst (div 7 e))) γ) (lit 1)) γ)))
      (.app (.app h (snd (div 7 e))) (S (pair (sub (.app (.app h (fst (div 7 e))) γ) (lit 1)) γ)))
      (.app (.app h (snd (snd (div 7 e)))) γ) := by
  simp only [div, mod, disp7_inst, nthLvlT_inst, add_inst, levT_inst,
    lit_inst, flevelConstT_inst, app2_inst, fn_inst, zero_inst, S_inst_nr, VExpr.inst, instVar,
    Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
    VExpr.liftN_zero, inst_lift, inst_inst_liftN2]

private theorem flevelStep_ext {Δ : List VExpr} {f g e γ : VExpr}
    (hf : env.HasType Δ f fn2Ty) (hg : env.HasType Δ g fn2Ty) (he : Tm env Δ e) (hγ : Tm env Δ γ)
    (hagree : Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ γ', .app (.app f.lift.lift e') γ' =ₒ .app (.app g.lift.lift e') γ')) :
    Thm env Δ (.app (.app (.app flevelStep f) e) γ =ₒ .app (.app (.app flevelStep g) e) γ) := by
  have bf := beta_srecFn flevelStep_body hf he hγ
  have bg := beta_srecFn flevelStep_body hg he hγ
  rw [flevelStep_inst_red] at bf bg
  have app_ty : ∀ {Δ' : List VExpr} {h a b : VExpr}, env.HasType Δ' h fn2Ty → Tm env Δ' a → Tm env Δ' b →
      Tm env Δ' (.app (.app h a) b) := fun hh ha hb => by
    have t1 := HasType.app hh ha; rw [inert_fn1Ty.inst] at t1
    have t2 := HasType.app t1 hb; rwa [nat_inst] at t2
  have hdf : Tm env Δ (disp7 (mod 7 e) (nthLvlT (div 7 e) γ) (add (sub (levT (div 7 e)) (lit 1)) (lit 2))
      (flevelConstT (fst (div 7 e)) (snd (div 7 e)))
      (.app (.app f (fst (div 7 e))) γ)
      (.app (.app f (snd (div 7 e))) (S (pair (sub (.app (.app f (fst (div 7 e))) γ) (lit 1)) γ)))
      (.app (.app f (snd (div 7 e))) (S (pair (sub (.app (.app f (fst (div 7 e))) γ) (lit 1)) γ)))
      (.app (.app f (snd (snd (div 7 e)))) γ)) :=
    disp7Ty (by otype) (by otype) (by otype) (by otype)
      (app_ty hf (by otype) hγ)
      (app_ty hf (by otype) (STy (app2Ty (fnTy _) hγ (app2Ty (fnTy _) (litTy 1) (app_ty hf (by otype) hγ)))))
      (app_ty hf (by otype) (STy (app2Ty (fnTy _) hγ (app2Ty (fnTy _) (litTy 1) (app_ty hf (by otype) hγ)))))
      (app_ty hf (by otype) hγ)
  have hdg : Tm env Δ (disp7 (mod 7 e) (nthLvlT (div 7 e) γ) (add (sub (levT (div 7 e)) (lit 1)) (lit 2))
      (flevelConstT (fst (div 7 e)) (snd (div 7 e)))
      (.app (.app g (fst (div 7 e))) γ)
      (.app (.app g (snd (div 7 e))) (S (pair (sub (.app (.app g (fst (div 7 e))) γ) (lit 1)) γ)))
      (.app (.app g (snd (div 7 e))) (S (pair (sub (.app (.app g (fst (div 7 e))) γ) (lit 1)) γ)))
      (.app (.app g (snd (snd (div 7 e)))) γ)) :=
    disp7Ty (by otype) (by otype) (by otype) (by otype)
      (app_ty hg (by otype) hγ)
      (app_ty hg (by otype) (STy (app2Ty (fnTy _) hγ (app2Ty (fnTy _) (litTy 1) (app_ty hg (by otype) hγ)))))
      (app_ty hg (by otype) (STy (app2Ty (fnTy _) hγ (app2Ty (fnTy _) (litTy 1) (app_ty hg (by otype) hγ)))))
      (app_ty hg (by otype) hγ)
  have hmid : Thm env Δ (disp7 (mod 7 e) (nthLvlT (div 7 e) γ) (add (sub (levT (div 7 e)) (lit 1)) (lit 2))
      (flevelConstT (fst (div 7 e)) (snd (div 7 e)))
      (.app (.app f (fst (div 7 e))) γ)
      (.app (.app f (snd (div 7 e))) (S (pair (sub (.app (.app f (fst (div 7 e))) γ) (lit 1)) γ)))
      (.app (.app f (snd (div 7 e))) (S (pair (sub (.app (.app f (fst (div 7 e))) γ) (lit 1)) γ)))
      (.app (.app f (snd (snd (div 7 e)))) γ) =ₒ
      disp7 (mod 7 e) (nthLvlT (div 7 e) γ) (add (sub (levT (div 7 e)) (lit 1)) (lit 2))
      (flevelConstT (fst (div 7 e)) (snd (div 7 e)))
      (.app (.app g (fst (div 7 e))) γ)
      (.app (.app g (snd (div 7 e))) (S (pair (sub (.app (.app g (fst (div 7 e))) γ) (lit 1)) γ)))
      (.app (.app g (snd (div 7 e))) (S (pair (sub (.app (.app g (fst (div 7 e))) γ) (lit 1)) γ)))
      (.app (.app g (snd (snd (div 7 e)))) γ)) := by
    have hmod_lt : Thm env Δ (mod 7 e <ₒ lit 7) :=
      Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
    refine Bimodal.cases_lt_lit 7 (by otype : Tm env Δ (mod 7 e)) (EqNTy hdf hdg) hmod_lt fun t ht => ?_
    refine Thm.introH (by otype) fun htag => ?_
    onorm_c at htag
    have hgoal_eq : (disp7 (mod 7 e) (nthLvlT (div 7 e) γ) (add (sub (levT (div 7 e)) (lit 1)) (lit 2))
        (flevelConstT (fst (div 7 e)) (snd (div 7 e)))
        (.app (.app f (fst (div 7 e))) γ)
        (.app (.app f (snd (div 7 e))) (S (pair (sub (.app (.app f (fst (div 7 e))) γ) (lit 1)) γ)))
        (.app (.app f (snd (div 7 e))) (S (pair (sub (.app (.app f (fst (div 7 e))) γ) (lit 1)) γ)))
        (.app (.app f (snd (snd (div 7 e)))) γ) =ₒ
        disp7 (mod 7 e) (nthLvlT (div 7 e) γ) (add (sub (levT (div 7 e)) (lit 1)) (lit 2))
        (flevelConstT (fst (div 7 e)) (snd (div 7 e)))
        (.app (.app g (fst (div 7 e))) γ)
        (.app (.app g (snd (div 7 e))) (S (pair (sub (.app (.app g (fst (div 7 e))) γ) (lit 1)) γ)))
        (.app (.app g (snd (div 7 e))) (S (pair (sub (.app (.app g (fst (div 7 e))) γ) (lit 1)) γ)))
        (.app (.app g (snd (snd (div 7 e)))) γ)).lift =
        (disp7 (mod 7 e.lift) (nthLvlT (div 7 e.lift) γ.lift) (add (sub (levT (div 7 e.lift)) (lit 1)) (lit 2))
        (flevelConstT (fst (div 7 e.lift)) (snd (div 7 e.lift)))
        (.app (.app f.lift (fst (div 7 e.lift))) γ.lift)
        (.app (.app f.lift (snd (div 7 e.lift))) (S (pair (sub (.app (.app f.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift)))
        (.app (.app f.lift (snd (div 7 e.lift))) (S (pair (sub (.app (.app f.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift)))
        (.app (.app f.lift (snd (snd (div 7 e.lift)))) γ.lift) =ₒ
        disp7 (mod 7 e.lift) (nthLvlT (div 7 e.lift) γ.lift) (add (sub (levT (div 7 e.lift)) (lit 1)) (lit 2))
        (flevelConstT (fst (div 7 e.lift)) (snd (div 7 e.lift)))
        (.app (.app g.lift (fst (div 7 e.lift))) γ.lift)
        (.app (.app g.lift (snd (div 7 e.lift))) (S (pair (sub (.app (.app g.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift)))
        (.app (.app g.lift (snd (div 7 e.lift))) (S (pair (sub (.app (.app g.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift)))
        (.app (.app g.lift (snd (snd (div 7 e.lift)))) γ.lift)) := by
      simp only [VExpr_lift_nr, obj_simp]
    rw [hgoal_eq]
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
    have hmod_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (mod 7 e.lift) := by otype
    have h0_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (nthLvlT (div 7 e.lift) γ.lift) := by otype
    have h1_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (add (sub (levT (div 7 e.lift)) (lit 1)) (lit 2)) := by otype
    have h2_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (flevelConstT (fst (div 7 e.lift)) (snd (div 7 e.lift))) := by otype
    have hfst_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (fst (div 7 e.lift)) := by otype
    have hsnd_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (snd (div 7 e.lift)) := by otype
    have hss_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (snd (snd (div 7 e.lift))) := by otype
    have hargf : Tm env ((mod 7 e =ₒ lit t) :: Δ) (S (pair (sub (.app (.app f.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift)) :=
      STy (app2Ty (fnTy _) hγ1 (app2Ty (fnTy _) (litTy 1) (htf hfst_ty hγ1)))
    have hargg : Tm env ((mod 7 e =ₒ lit t) :: Δ) (S (pair (sub (.app (.app g.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift)) :=
      STy (app2Ty (fnTy _) hγ1 (app2Ty (fnTy _) (litTy 1) (htg hfst_ty hγ1)))
    have hdisp_f : Tm env ((mod 7 e =ₒ lit t) :: Δ) (disp7 (mod 7 e.lift) (nthLvlT (div 7 e.lift) γ.lift)
        (add (sub (levT (div 7 e.lift)) (lit 1)) (lit 2)) (flevelConstT (fst (div 7 e.lift)) (snd (div 7 e.lift)))
        (.app (.app f.lift (fst (div 7 e.lift))) γ.lift)
        (.app (.app f.lift (snd (div 7 e.lift))) (S (pair (sub (.app (.app f.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift)))
        (.app (.app f.lift (snd (div 7 e.lift))) (S (pair (sub (.app (.app f.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift)))
        (.app (.app f.lift (snd (snd (div 7 e.lift)))) γ.lift)) :=
      disp7Ty hmod_ty h0_ty h1_ty h2_ty
        (htf hfst_ty hγ1) (htf hsnd_ty hargf) (htf hsnd_ty hargf) (htf hss_ty hγ1)
    have hdisp_g : Tm env ((mod 7 e =ₒ lit t) :: Δ) (disp7 (mod 7 e.lift) (nthLvlT (div 7 e.lift) γ.lift)
        (add (sub (levT (div 7 e.lift)) (lit 1)) (lit 2)) (flevelConstT (fst (div 7 e.lift)) (snd (div 7 e.lift)))
        (.app (.app g.lift (fst (div 7 e.lift))) γ.lift)
        (.app (.app g.lift (snd (div 7 e.lift))) (S (pair (sub (.app (.app g.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift)))
        (.app (.app g.lift (snd (div 7 e.lift))) (S (pair (sub (.app (.app g.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift)))
        (.app (.app g.lift (snd (snd (div 7 e.lift)))) γ.lift)) :=
      disp7Ty hmod_ty h0_ty h1_ty h2_ty
        (htg hfst_ty hγ1) (htg hsnd_ty hargg) (htg hsnd_ty hargg) (htg hss_ty hγ1)
    have htag1 : Thm env ((mod 7 e =ₒ lit t) :: Δ) (mod 7 e.lift =ₒ lit t) := by simpa only [VExpr_lift_nr, obj_simp] using htag
    match t, ht with
    | 0, _ =>
      have df := disp7_0 hmod_ty h0_ty h1_ty h2_ty (htf hfst_ty hγ1) (htf hsnd_ty hargf) (htf hsnd_ty hargf) (htf hss_ty hγ1) htag1
      have dg := disp7_0 hmod_ty h0_ty h1_ty h2_ty (htg hfst_ty hγ1) (htg hsnd_ty hargg) (htg hsnd_ty hargg) (htg hss_ty hγ1) htag1
      exact Thm.trans hdisp_f h0_ty hdisp_g df (Thm.symm hdisp_g h0_ty dg)
    | 1, _ =>
      have df := disp7_1 hmod_ty h0_ty h1_ty h2_ty (htf hfst_ty hγ1) (htf hsnd_ty hargf) (htf hsnd_ty hargf) (htf hss_ty hγ1) htag1
      have dg := disp7_1 hmod_ty h0_ty h1_ty h2_ty (htg hfst_ty hγ1) (htg hsnd_ty hargg) (htg hsnd_ty hargg) (htg hss_ty hγ1) htag1
      exact Thm.trans hdisp_f h1_ty hdisp_g df (Thm.symm hdisp_g h1_ty dg)
    | 2, _ =>
      have df := disp7_2 hmod_ty h0_ty h1_ty h2_ty (htf hfst_ty hγ1) (htf hsnd_ty hargf) (htf hsnd_ty hargf) (htf hss_ty hγ1) htag1
      have dg := disp7_2 hmod_ty h0_ty h1_ty h2_ty (htg hfst_ty hγ1) (htg hsnd_ty hargg) (htg hsnd_ty hargg) (htg hss_ty hγ1) htag1
      exact Thm.trans hdisp_f h2_ty hdisp_g df (Thm.symm hdisp_g h2_ty dg)
    | 3, _ =>
      have hlt_x := tag7_sub_lt (by decide) (by decide) he1 htag1
      have hlt_f := lt_of_le_of_lt hfst_ty (by otype) he1 (Obj.fst_le (by otype)) hlt_x
      have df := disp7_3 hmod_ty h0_ty h1_ty h2_ty (htf hfst_ty hγ1) (htf hsnd_ty hargf) (htf hsnd_ty hargf) (htf hss_ty hγ1) htag1
      have dg := disp7_3 hmod_ty h0_ty h1_ty h2_ty (htg hfst_ty hγ1) (htg hsnd_ty hargg) (htg hsnd_ty hargg) (htg hss_ty hγ1) htag1
      have hbr := useAg hfst_ty hγ1 hlt_f
      exact Thm.trans hdisp_f (htf hfst_ty hγ1) hdisp_g df
        (Thm.trans (htf hfst_ty hγ1) (htg hfst_ty hγ1) hdisp_g hbr
          (Thm.symm hdisp_g (htg hfst_ty hγ1) dg))
    | 4, _ =>
      have hlt_x := tag7_sub_lt (by decide) (by decide) he1 htag1
      have hlt_D := lt_of_le_of_lt hfst_ty (by otype) he1 (Obj.fst_le (by otype)) hlt_x
      have hlt_b := lt_of_le_of_lt hsnd_ty (by otype) he1 (Obj.snd_le (by otype)) hlt_x
      have hD_eq := useAg hfst_ty hγ1 hlt_D
      have harg_eq : Thm env ((mod 7 e =ₒ lit 4) :: Δ) (S (pair (sub (.app (.app f.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift) =ₒ
          S (pair (sub (.app (.app g.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift)) := by
        have hc := Thm.congr (f := S (pair (sub (.bvar 0) (lit 1)) γ.lift.lift))
          (by otype) (htf hfst_ty hγ1) (htg hfst_ty hγ1) hD_eq
        simpa only [obj_simp, inst_lift] using hc
      have hstep1 : Thm env ((mod 7 e =ₒ lit 4) :: Δ) (.app (.app f.lift (snd (div 7 e.lift))) (S (pair (sub (.app (.app f.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift)) =ₒ
          .app (.app f.lift (snd (div 7 e.lift))) (S (pair (sub (.app (.app g.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift))) := by
        have hf2 : env.HasType (nat :: (mod 7 e =ₒ lit 4) :: Δ) f.lift.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf1.weak (B := nat)
        have hc := Thm.congr (f := .app (.app f.lift.lift (snd (div 7 e.lift.lift))) (.bvar 0))
          (app_ty hf2 (by otype) (.bvar .zero)) hargf hargg harg_eq
        simpa only [obj_simp, inst_lift] using hc
      have hstep2 := useAg hsnd_ty hargg hlt_b
      have hbr := Thm.trans (htf hsnd_ty hargf) (htf hsnd_ty hargg) (htg hsnd_ty hargg) hstep1 hstep2
      have df := disp7_4 hmod_ty h0_ty h1_ty h2_ty (htf hfst_ty hγ1) (htf hsnd_ty hargf) (htf hsnd_ty hargf) (htf hss_ty hγ1) htag1
      have dg := disp7_4 hmod_ty h0_ty h1_ty h2_ty (htg hfst_ty hγ1) (htg hsnd_ty hargg) (htg hsnd_ty hargg) (htg hss_ty hγ1) htag1
      exact Thm.trans hdisp_f (htf hsnd_ty hargf) hdisp_g df
        (Thm.trans (htf hsnd_ty hargf) (htg hsnd_ty hargg) hdisp_g hbr
          (Thm.symm hdisp_g (htg hsnd_ty hargg) dg))
    | 5, _ =>
      have hlt_x := tag7_sub_lt (by decide) (by decide) he1 htag1
      have hlt_D := lt_of_le_of_lt hfst_ty (by otype) he1 (Obj.fst_le (by otype)) hlt_x
      have hlt_b := lt_of_le_of_lt hsnd_ty (by otype) he1 (Obj.snd_le (by otype)) hlt_x
      have hD_eq := useAg hfst_ty hγ1 hlt_D
      have harg_eq : Thm env ((mod 7 e =ₒ lit 5) :: Δ) (S (pair (sub (.app (.app f.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift) =ₒ
          S (pair (sub (.app (.app g.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift)) := by
        have hc := Thm.congr (f := S (pair (sub (.bvar 0) (lit 1)) γ.lift.lift))
          (by otype) (htf hfst_ty hγ1) (htg hfst_ty hγ1) hD_eq
        simpa only [obj_simp, inst_lift] using hc
      have hstep1 : Thm env ((mod 7 e =ₒ lit 5) :: Δ) (.app (.app f.lift (snd (div 7 e.lift))) (S (pair (sub (.app (.app f.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift)) =ₒ
          .app (.app f.lift (snd (div 7 e.lift))) (S (pair (sub (.app (.app g.lift (fst (div 7 e.lift))) γ.lift) (lit 1)) γ.lift))) := by
        have hf2 : env.HasType (nat :: (mod 7 e =ₒ lit 5) :: Δ) f.lift.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf1.weak (B := nat)
        have hc := Thm.congr (f := .app (.app f.lift.lift (snd (div 7 e.lift.lift))) (.bvar 0))
          (app_ty hf2 (by otype) (.bvar .zero)) hargf hargg harg_eq
        simpa only [obj_simp, inst_lift] using hc
      have hstep2 := useAg hsnd_ty hargg hlt_b
      have hbr := Thm.trans (htf hsnd_ty hargf) (htf hsnd_ty hargg) (htg hsnd_ty hargg) hstep1 hstep2
      have df := disp7_5 hmod_ty h0_ty h1_ty h2_ty (htf hfst_ty hγ1) (htf hsnd_ty hargf) (htf hsnd_ty hargf) (htf hss_ty hγ1) htag1
      have dg := disp7_5 hmod_ty h0_ty h1_ty h2_ty (htg hfst_ty hγ1) (htg hsnd_ty hargg) (htg hsnd_ty hargg) (htg hss_ty hγ1) htag1
      exact Thm.trans hdisp_f (htf hsnd_ty hargf) hdisp_g df
        (Thm.trans (htf hsnd_ty hargf) (htg hsnd_ty hargg) hdisp_g hbr
          (Thm.symm hdisp_g (htg hsnd_ty hargg) dg))
    | 6, _ =>
      have hlt_x := tag7_sub_lt (by decide) (by decide) he1 htag1
      have hlt_e := lt_of_le_of_lt hss_ty (by otype) he1 (le_trans hss_ty hsnd_ty (by otype) (Obj.snd_le hsnd_ty) (Obj.snd_le (by otype))) hlt_x
      have df := disp7_6 hmod_ty h0_ty h1_ty h2_ty (htf hfst_ty hγ1) (htf hsnd_ty hargf) (htf hsnd_ty hargf) (htf hss_ty hγ1) htag1
      have dg := disp7_6 hmod_ty h0_ty h1_ty h2_ty (htg hfst_ty hγ1) (htg hsnd_ty hargg) (htg hsnd_ty hargg) (htg hss_ty hγ1) htag1
      have hbr := useAg hss_ty hγ1 hlt_e
      exact Thm.trans hdisp_f (htf hss_ty hγ1) hdisp_g df
        (Thm.trans (htf hss_ty hγ1) (htg hss_ty hγ1) hdisp_g hbr
          (Thm.symm hdisp_g (htg hss_ty hγ1) dg))
  exact Thm.trans (srecStep_app_ty flevelStep_ty hf he hγ) hdf (srecStep_app_ty flevelStep_ty hg he hγ) bf
    (Thm.trans hdf hdg (srecStep_app_ty flevelStep_ty hg he hγ) hmid
      (Thm.symm (srecStep_app_ty flevelStep_ty hg he hγ) hdg bg))

theorem flevelT_unfold {e γ : VExpr} (he : Tm env Γ e) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT e γ =ₒ
      disp7 (mod 7 e)
        (nthLvlT (div 7 e) γ)
        (add (sub (levT (div 7 e)) (lit 1)) (lit 2))
        (flevelConstT (fst (div 7 e)) (snd (div 7 e)))
        (flevelT (fst (div 7 e)) γ)
        (flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
        (flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)))
        (flevelT (snd (snd (div 7 e))) γ)) := by
  have hu := srecFn_unfold inert_flevelStep flevelStep_ty flevelStep_ext he hγ
  have hb := beta_srecFn flevelStep_body (srecFnLam_ty flevelStep_ty) he hγ
  rw [flevelStep_inst_red] at hb
  have app_lam : ∀ {Δ' : List VExpr} {a b : VExpr}, Tm env Δ' a → Tm env Δ' b →
      Tm env Δ' (.app (.app (srecFnLam flevelStep) a) b) := fun ha hb' => by
    have t1 := HasType.app (srecFnLam_ty flevelStep_ty (Γ := _)) ha; rw [inert_fn1Ty.inst] at t1
    have t2 := HasType.app t1 hb'; rwa [nat_inst] at t2
  have hlam : ∀ {a b : VExpr}, Tm env Γ a → Tm env Γ b →
      Thm env Γ (.app (.app (srecFnLam flevelStep) a) b =ₒ flevelT a b) := fun ha hb' => by
    have h := beta2_nat (srecFn_ty flevelStep_ty (.bvar (.succ .zero) : Tm env (nat :: nat :: Γ) (.bvar 1))
      (.bvar .zero : Tm env (nat :: nat :: Γ) (.bvar 0))) ha hb'
    simp only [srecFn_inst inert_flevelStep, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
      Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift] at h
    exact h
  have hlam_D := hlam (by otype : Tm env Γ (fst (div 7 e))) hγ
  have harg_l : Tm env Γ (S (pair (sub (.app (.app (srecFnLam flevelStep) (fst (div 7 e))) γ) (lit 1)) γ)) :=
    STy (app2Ty (fnTy _) hγ (app2Ty (fnTy _) (litTy 1) (app_lam (by otype) hγ)))
  have harg_r : Tm env Γ (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) := by otype
  have harg_eq : Thm env Γ (S (pair (sub (.app (.app (srecFnLam flevelStep) (fst (div 7 e))) γ) (lit 1)) γ) =ₒ
      S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ)) := by
    have hc := Thm.congr (f := S (pair (sub (.bvar 0) (lit 1)) γ.lift))
      (by otype) (app_lam (by otype) hγ) (by otype) hlam_D
    simpa only [obj_simp, inst_lift] using hc
  have hbr45 : Thm env Γ (.app (.app (srecFnLam flevelStep) (snd (div 7 e))) (S (pair (sub (.app (.app (srecFnLam flevelStep) (fst (div 7 e))) γ) (lit 1)) γ)) =ₒ
      flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) := by
    have h1 := hlam (by otype : Tm env Γ (snd (div 7 e))) harg_l
    have h2 : Thm env Γ (flevelT (snd (div 7 e)) (S (pair (sub (.app (.app (srecFnLam flevelStep) (fst (div 7 e))) γ) (lit 1)) γ)) =ₒ
        flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))) := by
      have hc := Thm.congr (f := flevelT (snd (div 7 e.lift)) (.bvar 0))
        (by otype) harg_l harg_r harg_eq
      simpa only [obj_simp, inst_lift] using hc
    exact Thm.trans (app_lam (by otype) harg_l) (flevelTTy (by otype) harg_l) (by otype) h1 h2
  have h0_g : Tm env Γ (nthLvlT (div 7 e) γ) := by otype
  have h1_g : Tm env Γ (add (sub (levT (div 7 e)) (lit 1)) (lit 2)) := by otype
  have h2_g : Tm env Γ (flevelConstT (fst (div 7 e)) (snd (div 7 e))) := by otype
  have hc := disp7_congr (by otype : Tm env Γ (mod 7 e))
    h0_g h1_g h2_g (app_lam (by otype : Tm env Γ (fst (div 7 e))) hγ) (app_lam (by otype : Tm env Γ (snd (div 7 e))) harg_l)
    (app_lam (by otype : Tm env Γ (snd (div 7 e))) harg_l) (app_lam (by otype : Tm env Γ (snd (snd (div 7 e)))) hγ)
    h0_g h1_g h2_g (by otype : Tm env Γ (flevelT (fst (div 7 e)) γ))
    (by otype : Tm env Γ (flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))))
    (by otype : Tm env Γ (flevelT (snd (div 7 e)) (S (pair (sub (flevelT (fst (div 7 e)) γ) (lit 1)) γ))))
    (by otype : Tm env Γ (flevelT (snd (snd (div 7 e))) γ))
    (Thm.refl h0_g) (Thm.refl h1_g) (Thm.refl h2_g) hlam_D hbr45 hbr45 (hlam (by otype : Tm env Γ (snd (snd (div 7 e)))) hγ)
  have hm1 := srecStep_app_ty flevelStep_ty (srecFnLam_ty flevelStep_ty) he hγ
  have hm2 : Tm env Γ (disp7 (mod 7 e) (nthLvlT (div 7 e) γ) (add (sub (levT (div 7 e)) (lit 1)) (lit 2))
      (flevelConstT (fst (div 7 e)) (snd (div 7 e)))
      (.app (.app (srecFnLam flevelStep) (fst (div 7 e))) γ)
      (.app (.app (srecFnLam flevelStep) (snd (div 7 e))) (S (pair (sub (.app (.app (srecFnLam flevelStep) (fst (div 7 e))) γ) (lit 1)) γ)))
      (.app (.app (srecFnLam flevelStep) (snd (div 7 e))) (S (pair (sub (.app (.app (srecFnLam flevelStep) (fst (div 7 e))) γ) (lit 1)) γ)))
      (.app (.app (srecFnLam flevelStep) (snd (snd (div 7 e)))) γ)) :=
    disp7Ty (by otype) h0_g h1_g h2_g
      (app_lam (by otype) hγ) (app_lam (by otype) harg_l) (app_lam (by otype) harg_l) (app_lam (by otype) hγ)
  exact Thm.trans (by otype) hm1 (by otype) hu (Thm.trans hm1 hm2 (by otype) hb hc)

theorem flevelT_bvar {i γ : VExpr} (hi : Tm env Γ i) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (tagT 7 0 i) γ =ₒ nthLvlT i γ) := by
  have ht : Tm env Γ (tagT 7 0 i) := by otype
  have hm : Thm env Γ (mod 7 (tagT 7 0 i) =ₒ lit 0) :=
    mod_tag (by decide) hi (litTy 0) (lit_lt (by decide))
  have hd : Thm env Γ (div 7 (tagT 7 0 i) =ₒ i) :=
    div_tag (by decide) hi (litTy 0) (lit_lt (by decide))
  have hu := flevelT_unfold ht hγ
  have h1 : Thm env Γ (flevelT (tagT 7 0 i) γ =ₒ nthLvlT (div 7 (tagT 7 0 i)) γ) :=
    Thm.trans (by otype) (by otype) (by otype) hu
      (disp7_0 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm)
  have h2 : Thm env Γ (nthLvlT (div 7 (tagT 7 0 i)) γ =ₒ nthLvlT i γ) := by
    have hc := Thm.congr (f := nthLvlT (.bvar 0) γ.lift) (by otype) (by otype : Tm env Γ (div 7 (tagT 7 0 i))) hi hd
    simpa only [nthLvlT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] using hc
  exact Thm.trans (by otype) (by otype) (by otype) h1 h2

theorem flevelT_bvar0 {i γ : VExpr} (hi : Tm env Γ i) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (mul (lit 7) i) γ =ₒ nthLvlT i γ) := by
  have hz : Thm env Γ (tagT 7 0 i =ₒ mul (lit 7) i) := add_zero (by otype : Tm env Γ (mul (lit 7) i))
  have hc := Thm.congr (f := flevelT (.bvar 0) γ.lift) (by otype)
    (by otype : Tm env Γ (tagT 7 0 i)) (by otype : Tm env Γ (mul (lit 7) i)) hz
  simp only [flevelT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at hc
  exact Thm.trans (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) hc) (flevelT_bvar hi hγ)

theorem flevelT_sort {l γ : VExpr} (hl : Tm env Γ l) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (tagT 7 1 l) γ =ₒ add (sub (levT l) (lit 1)) (lit 2)) := by
  orw_ [flevelT_unfold (by otype) hγ,
        disp7_1 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
          (mod_tag (by decide) hl (litTy 1) (lit_lt (by decide))),
        div_tag (by decide) hl (litTy 1) (lit_lt (by decide))]

theorem flevelT_const_p {p γ : VExpr} (hp : Tm env Γ p) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (tagT 7 2 p) γ =ₒ flevelConstT (fst p) (snd p)) := by
  orw_ [flevelT_unfold (by otype) hγ,
        disp7_2 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
          (mod_tag (by decide) hp (litTy 2) (lit_lt (by decide))),
        div_tag (by decide) hp (litTy 2) (lit_lt (by decide))]

theorem flevelT_const {c ls γ : VExpr} (hc : Tm env Γ c) (hls : Tm env Γ ls) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (tagT 7 2 (pair c ls)) γ =ₒ flevelConstT c ls) := by
  orw_ [flevelT_const_p (by otype) hγ, fst_pair hc hls, snd_pair hc hls]

theorem flevelT_app {f a γ : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (tagT 7 3 (pair f a)) γ =ₒ flevelT f γ) := by
  orw_ [flevelT_unfold (by otype) hγ,
        disp7_3 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
          (mod_tag (by decide) (by otype) (litTy 3) (lit_lt (by decide))),
        div_tag (by decide) (by otype) (litTy 3) (lit_lt (by decide)),
        fst_pair hf ha]

theorem flevelT_lam {D b γ : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (tagT 7 4 (pair D b)) γ =ₒ flevelT b (S (pair (sub (flevelT D γ) (lit 1)) γ))) := by
  orw_ [flevelT_unfold (by otype) hγ,
        disp7_4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
          (mod_tag (by decide) (by otype) (litTy 4) (lit_lt (by decide))),
        div_tag (by decide) (by otype) (litTy 4) (lit_lt (by decide)),
        fst_pair hD hb, snd_pair hD hb]

theorem flevelT_forallE {D B γ : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (tagT 7 5 (pair D B)) γ =ₒ flevelT B (S (pair (sub (flevelT D γ) (lit 1)) γ))) := by
  orw_ [flevelT_unfold (by otype) hγ,
        disp7_5 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
          (mod_tag (by decide) (by otype) (litTy 5) (lit_lt (by decide))),
        div_tag (by decide) (by otype) (litTy 5) (lit_lt (by decide)),
        fst_pair hD hB, snd_pair hD hB]

theorem flevelT_proj {s i e γ : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (tagT 7 6 (pair s (pair i e))) γ =ₒ flevelT e γ) := by
  orw_ [flevelT_unfold (by otype) hγ,
        disp7_6 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
          (mod_tag (by decide) (by otype) (litTy 6) (lit_lt (by decide))),
        div_tag (by decide) (by otype) (litTy 6) (lit_lt (by decide)),
        snd_pair hs (by otype), snd_pair hi he]

/-- `flevelT` commutes with 1-step lifting `liftT 1 e j` under `insLvlT k j γ`. -/
theorem flevelT_lift1 :
    Thm env [] (∀ₒ e, ∀ₒ k, ∀ₒ j, ∀ₒ γ, flevelT (liftT (lit 1) e j) (insLvlT k j γ) =ₒ flevelT e γ) := by
  refine expr_ind (P := ∀ₒ k, ∀ₒ j, ∀ₒ γ, flevelT (liftT (lit 1) (.bvar 3) j) (insLvlT k j γ) =ₒ flevelT (.bvar 3) γ)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- bvar
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    refine Thm.disjEH (by otype) (by otype) (by otype)
      (lt_or_ge (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 1)))
      (fun hlt => by
        onorm_c at hlt ⊢
        have hnth := (nthLvlT_insLvlT_lt (env := env)).weak0 (Γ := (.bvar 3 <ₒ .bvar 1) :: [nat, nat, nat, nat])
        have s1 := Thm.allE hnth (by otype : Tm env _ (.bvar 2)); onorm_c at s1
        have s2 := Thm.allE s1 (by otype : Tm env _ (.bvar 4)); onorm_c at s2
        have s3 := Thm.allE s2 (by otype : Tm env _ (.bvar 3)); onorm_c at s3
        have s4 := Thm.allE s3 (by otype : Tm env _ (.bvar 1)); onorm_c at s4
        orw_ [liftT_bvar_lt (litTy 1) (by otype) (by otype) hlt,
              flevelT_bvar0 (by otype) (by otype), flevelT_bvar0 (by otype) (by otype), s4.mp hlt])
      (fun hle => by
        onorm_c at hle ⊢
        have hnth := (nthLvlT_insLvlT_ge (env := env)).weak0 (Γ := (.bvar 1 ≤ₒ .bvar 3) :: [nat, nat, nat, nat])
        have s1 := Thm.allE hnth (by otype : Tm env _ (.bvar 2)); onorm_c at s1
        have s2 := Thm.allE s1 (by otype : Tm env _ (.bvar 4)); onorm_c at s2
        have s3 := Thm.allE s2 (by otype : Tm env _ (.bvar 3)); onorm_c at s3
        have s4 := Thm.allE s3 (by otype : Tm env _ (.bvar 1)); onorm_c at s4
        orw_ [liftT_bvar_ge (litTy 1) (by otype) (by otype) hle, add_one_eq_succ,
              flevelT_bvar0 (by otype) (by otype), flevelT_bvar0 (by otype) (by otype), s4.mp hle])
  · -- sort
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_sort (litTy 1) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 1)),
          flevelT_sort (by otype) (by otype), flevelT_sort (by otype) (by otype)]
  · -- const
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_const (litTy 1) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 1)),
          flevelT_const_p (by otype) (by otype), flevelT_const_p (by otype) (by otype)]
  · -- app
    onorm_c; ointro_c; ointro_c; ointro_c ihf; ointro_c _iha; ointro_c; ointro_c; ointro_c
    have ihfw := (((ihf.weak (A := ∀ₒ k, ∀ₒ j, ∀ₒ γ, flevelT (ev liftC [lit 1, .bvar 4, j]) (insLvlT k j γ) =ₒ flevelT (.bvar 4) γ)).weak
      (A := nat)).weak (A := nat)).weak (A := nat); onorm_c at ihfw
    have s1 := Thm.allE ihfw (by otype : Tm env _ (.bvar 2)); onorm_c at s1
    have s2 := Thm.allE s1 (by otype : Tm env _ (.bvar 1)); onorm_c at s2
    have s3 := Thm.allE s2 (by otype : Tm env _ (.bvar 0)); onorm_c at s3
    orw_ [liftT_app (litTy 1) (by otype) (by otype) (by otype),
          flevelT_app (by otype) (by otype) (by otype), flevelT_app (by otype) (by otype) (by otype), s3]
  · -- lam
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihb; ointro_c; ointro_c; ointro_c
    have ihDw := (((ihD.weak (A := ∀ₒ k, ∀ₒ j, ∀ₒ γ, flevelT (ev liftC [lit 1, .bvar 4, j]) (insLvlT k j γ) =ₒ flevelT (.bvar 4) γ)).weak
      (A := nat)).weak (A := nat)).weak (A := nat); onorm_c at ihDw
    have ihbw := ((ihb.weak (A := nat)).weak (A := nat)).weak (A := nat); onorm_c at ihbw
    have d1 := Thm.allE (Thm.allE (Thm.allE ihDw (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0))
    onorm_c at d1
    have b1 := Thm.allE (Thm.allE (Thm.allE ihbw (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (S (.bvar 1))))
      (by otype : Tm env _ (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0))))
    onorm_c at b1
    orw_ [insLvlT_succ_cons (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
      (by otype : Tm env _ (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1))) (by otype : Tm env _ (.bvar 0))] at b1
    orw_ [liftT_lam (litTy 1) (by otype) (by otype) (by otype),
          flevelT_lam (by otype) (by otype) (by otype), flevelT_lam (by otype) (by otype) (by otype),
          d1, b1]
  · -- forallE
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c
    have ihDw := (((ihD.weak (A := ∀ₒ k, ∀ₒ j, ∀ₒ γ, flevelT (ev liftC [lit 1, .bvar 4, j]) (insLvlT k j γ) =ₒ flevelT (.bvar 4) γ)).weak
      (A := nat)).weak (A := nat)).weak (A := nat); onorm_c at ihDw
    have ihBw := ((ihB.weak (A := nat)).weak (A := nat)).weak (A := nat); onorm_c at ihBw
    have d1 := Thm.allE (Thm.allE (Thm.allE ihDw (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0))
    onorm_c at d1
    have b1 := Thm.allE (Thm.allE (Thm.allE ihBw (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (S (.bvar 1))))
      (by otype : Tm env _ (S (pair (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1)) (.bvar 0))))
    onorm_c at b1
    orw_ [insLvlT_succ_cons (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1))
      (by otype : Tm env _ (sub (flevelT (.bvar 6) (.bvar 0)) (lit 1))) (by otype : Tm env _ (.bvar 0))] at b1
    orw_ [liftT_forallE (litTy 1) (by otype) (by otype) (by otype),
          flevelT_forallE (by otype) (by otype) (by otype), flevelT_forallE (by otype) (by otype) (by otype),
          d1, b1]
  · -- proj
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ihe; ointro_c; ointro_c; ointro_c
    have ihew := ((ihe.weak (A := nat)).weak (A := nat)).weak (A := nat); onorm_c at ihew
    have e1 := Thm.allE (Thm.allE (Thm.allE ihew (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0))
    onorm_c at e1
    orw_ [liftT_proj (litTy 1) (by otype) (by otype) (by otype) (by otype),
          flevelT_proj (by otype) (by otype) (by otype) (by otype),
          flevelT_proj (by otype) (by otype) (by otype) (by otype), e1]

theorem flevelT_lift1_zero {e k γ : VExpr} (he : Tm env Γ e) (hk : Tm env Γ k) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (liftT (lit 1) e zero) (S (pair k γ)) =ₒ flevelT e γ) := by
  have h := (flevelT_lift1 (env := env)).weak0 (Γ := Γ)
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE h he) hk) Obj.zeroTy) hγ
  onorm_c at s
  orw_ [insLvlT_zero hk hγ] at s; exact s

theorem nthLvlT_agree_cons {Δ : List VExpr} {k1 k2 γ1 γ2 : VExpr}
    (hk1 : Tm env Δ k1) (hk2 : Tm env Δ k2) (hγ1 : Tm env Δ γ1) (hγ2 : Tm env Δ γ2)
    (ek : Thm env Δ (k1 =ₒ k2))
    (hag : Thm env Δ (∀ₒ i, nthLvlT i γ1.lift =ₒ nthLvlT i γ2.lift)) :
    Thm env Δ (∀ₒ i, nthLvlT i (S (pair k1 γ1)).lift =ₒ nthLvlT i (S (pair k2 γ2)).lift) := by
  ointro_c
  refine cases_zero_succ (by otype : Tm env (nat :: Δ) (.bvar 0)) (by otype) ?_ ?_
  · ointro_c hi0
    have ek2 := (ek.weak (A := nat)).weak (A := .bvar 0 =ₒ zero); onorm_c at ek2
    orw_ [hi0, nthLvlT_zero_cons (by otype) (by otype), nthLvlT_zero_cons (by otype) (by otype), ek2]
  · ointro_c; ointro_c hiS
    have hag2 := ((hag.weak (A := nat)).weak (A := nat)).weak (A := .bvar 1 =ₒ S (.bvar 0)); onorm_c at hag2
    have s := Thm.allE hag2 (by otype : Tm env _ (.bvar 1)); onorm_c at s
    orw_ [hiS, nthLvlT_succ_cons (by otype) (by otype) (by otype),
      nthLvlT_succ_cons (by otype) (by otype) (by otype), s]


end FLevelLemmas

end Incomplete.FriedmanObj
