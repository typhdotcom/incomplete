import Incomplete.Int.FriedmanSoundCore

/-!
# Call-by-name big-step evaluator on encoded `VExpr`s (`EvalT`)

Defines a primitive recursive big-step evaluation trace checker `evalChkC : PR` (via `covC`) for
call-by-name reduction of encoded `VExpr`s (`Nat`) under `β` and `Nat.rec` `ι`-rules:

- **Tag 0 (`val`)**: any non-application expression (`e % 7 ≠ 3`) evaluates to itself;
- **Tag 1 (`app_lam`)**: `f ⇓ lam D b` and `b[a/0] ⇓ v` give `app f a ⇓ v`;
- **Tag 2 (`app_succ`)**: `f ⇓ Nat.succ` gives `app f a ⇓ app Nat.succ a` (lazy constructor WHNF);
- **Tags 3–5 (`app_rec1..3`)**: partial applications of `Nat.rec` to `m`, `z`, `s` are values;
- **Tag 6 (`app_rec_step`)**: `f ⇓ ((Nat.rec m) z) s` and `n ⇓ vn`:
  - if `vn = Nat.zero`, evaluate `z ⇓ v`;
  - if `vn = app Nat.succ k`, evaluate `app (app s k) (app vf k) ⇓ v`.

Inside any `ObjEnv env` (in particular `bounded natEnv`), this module proves:
- All 7 introduction rules (`EvalT_val`, `EvalT_app_lam`, `EvalT_app_succ`, `EvalT_app_rec1/2/3`,
  `EvalT_app_rec_zero`, `EvalT_app_rec_succ`), plus `EvalT_zero`, `EvalT_one`, `EvalT_lam`, `EvalT_rec*`;
- Determinism (`EvalT_det`: `EvalT e v₁ → EvalT e v₂ → v₁ = v₂`);
- Value idempotence (`EvalT_val_id`: `EvalT e v → EvalT v v`);
- Left-application congruence (`EvalT_app_left`: `EvalT f vf → EvalT (app vf a) v → EvalT (app f a) v`);
- Exact `β`/`ι` equivalences (`EvalT_beta`, `EvalT_iotaZero`, `EvalT_iotaSucc`).
-/

namespace Incomplete.EvalPR
open Lean4Lean
open VExpr Typing Obj PR CertRules ExprPR ExprComm CtxPR SRec CertStruct FriedmanObj FriedmanSound

/-! ### Constants and PR helpers for `evalChkC` -/

def zeroCode : Nat := encExpr Incomplete.zero
def succCode : Nat := encExpr Incomplete.succ
def recNameCode : Nat := encName ``Nat.rec
def succNameCode : Nat := encName ``Nat.succ
def oneCode : Nat := encExpr (.app Incomplete.succ Incomplete.zero)

/-- `0` iff `c` is `const ``Nat.rec ls`. -/
def isRec0C (c : PR) : PR :=
  andz (eqz (modC 7 c) (num 2)) (eqz (fstC (divC 7 c)) (numC recNameCode))

/-- `0` iff `c` is `app (const ``Nat.rec ls) m`. -/
def isRec1C (c : PR) : PR :=
  andz (eqz (modC 7 c) (num 3)) (isRec0C (fstC (divC 7 c)))

/-- `0` iff `c` is `app (app (const ``Nat.rec ls) m) z`. -/
def isRec2C (c : PR) : PR :=
  andz (eqz (modC 7 c) (num 3)) (isRec1C (fstC (divC 7 c)))

/-- `0` iff `c` is `app (app (app (const ``Nat.rec ls) m) z) s`. -/
def isRec3C (c : PR) : PR :=
  andz (eqz (modC 7 c) (num 3)) (isRec2C (fstC (divC 7 c)))

/-- Extract `e`, `v`, and `body` from a trace `t = tagC 7 tag (pair (pair e v) body)`. -/
def trEC (t : PR) : PR := fstC (fstC (divC 7 t))
def trVC (t : PR) : PR := sndC (fstC (divC 7 t))
def trBC (t : PR) : PR := sndC (divC 7 t)

/-- `app` constructor on PR expressions. -/
def appPR (f a : PR) : PR := tagC 7 3 (cpair f a)

/-- Rule 0 (`val`): non-application expression evaluates to itself. -/
def evalRule0 : PR :=
  let e := trEC (var 0)
  let v := trVC (var 0)
  andz (notz (eqz (modC 7 e) (num 3))) (eqz v e)

/-- Rule 1 (`app_lam`): `f ⇓ lam D b` and `b[a/0] ⇓ v`. -/
def evalRule1 : PR :=
  let e := trEC (var 0)
  let v := trVC (var 0)
  let bd := trBC (var 0)
  let f := fstC (divC 7 e)
  let a := sndC (divC 7 e)
  let t1 := fstC bd
  let t2 := sndC bd
  let vf1 := trVC t1
  andz (eqz (modC 7 e) (num 3)) <|
  andz (histAt t1) <|
  andz (histAt t2) <|
  andz (eqz (trEC t1) f) <|
  andz (eqz (modC 7 vf1) (num 4)) <|
  andz (eqz (trEC t2) (instP (sndC (divC 7 vf1)) a (num 0))) <|
  eqz (trVC t2) v

/-- Rule 2 (`app_succ`, lazy WHNF): `f ⇓ Nat.succ` gives `app f a ⇓ app Nat.succ a`. -/
def evalRule2 : PR :=
  let e := trEC (var 0)
  let v := trVC (var 0)
  let bd := trBC (var 0)
  let f := fstC (divC 7 e)
  let a := sndC (divC 7 e)
  andz (eqz (modC 7 e) (num 3)) <|
  andz (histAt bd) <|
  andz (eqz (trEC bd) f) <|
  andz (eqz (trVC bd) (numC succCode)) <|
  eqz v (appPR (numC succCode) a)

/-- Rule 3 (`app_rec1`): `f ⇓ Nat.rec.{u}` gives `app f m ⇓ app vf m`. -/
def evalRule3 : PR :=
  let e := trEC (var 0)
  let v := trVC (var 0)
  let bd := trBC (var 0)
  let f := fstC (divC 7 e)
  let a := sndC (divC 7 e)
  let vf0 := trVC bd
  andz (eqz (modC 7 e) (num 3)) <|
  andz (histAt bd) <|
  andz (eqz (trEC bd) f) <|
  andz (isRec0C vf0) <|
  eqz v (appPR vf0 a)

/-- Rule 4 (`app_rec2`): `f ⇓ Nat.rec m` gives `app f z ⇓ app vf z`. -/
def evalRule4 : PR :=
  let e := trEC (var 0)
  let v := trVC (var 0)
  let bd := trBC (var 0)
  let f := fstC (divC 7 e)
  let a := sndC (divC 7 e)
  let vf0 := trVC bd
  andz (eqz (modC 7 e) (num 3)) <|
  andz (histAt bd) <|
  andz (eqz (trEC bd) f) <|
  andz (isRec1C vf0) <|
  eqz v (appPR vf0 a)

/-- Rule 5 (`app_rec3`): `f ⇓ Nat.rec m z` gives `app f s ⇓ app vf s`. -/
def evalRule5 : PR :=
  let e := trEC (var 0)
  let v := trVC (var 0)
  let bd := trBC (var 0)
  let f := fstC (divC 7 e)
  let a := sndC (divC 7 e)
  let vf0 := trVC bd
  andz (eqz (modC 7 e) (num 3)) <|
  andz (histAt bd) <|
  andz (eqz (trEC bd) f) <|
  andz (isRec2C vf0) <|
  eqz v (appPR vf0 a)

/-- Rule 6 (`app_rec_step`): `f ⇓ Nat.rec m z s` and `a ⇓ zero` or `a ⇓ succ k`. -/
def evalRule6 : PR :=
  let e := trEC (var 0)
  let v := trVC (var 0)
  let bd := trBC (var 0)
  let f := fstC (divC 7 e)
  let a := sndC (divC 7 e)
  let t1 := fstC bd
  let t2 := fstC (sndC bd)
  let t3 := sndC (sndC bd)
  let vf := trVC t1
  let zArg := sndC (divC 7 (fstC (divC 7 vf)))
  let sArg := sndC (divC 7 vf)
  let vn := trVC t2
  let kArg := sndC (divC 7 vn)
  let r6Zero :=
    andz (eqz (trEC t3) zArg) (eqz (trVC t3) v)
  let r6Succ :=
    andz (eqz (modC 7 vn) (num 3)) <|
    andz (eqz (fstC (divC 7 vn)) (numC succCode)) <|
    andz (eqz (trEC t3) (appPR (appPR sArg kArg) (appPR vf kArg))) <|
    eqz (trVC t3) v
  andz (eqz (modC 7 e) (num 3)) <|
  andz (histAt t1) <|
  andz (histAt t2) <|
  andz (histAt t3) <|
  andz (eqz (trEC t1) f) <|
  andz (isRec3C vf) <|
  andz (eqz (trEC t2) a) <|
  ifz (eqz vn (numC zeroCode)) r6Zero r6Succ

/-- Trace-checker step (`var 0 = t`, `var 1 = hist`). Returns `0` iff `t` is valid. -/
def evalStep : PR :=
  casc (modC 7 (var 0))
    [evalRule0, evalRule1, evalRule2, evalRule3, evalRule4, evalRule5]
    evalRule6 0

/-- Course-of-values trace checker (`0` iff `t` is a valid evaluation trace). -/
def evalChkC : PR := covC evalStep

/-- 2-argument PR checker: `evalChk2C [pair e v, t] = 0` iff `t` checks and proves `e ⇓ v`. -/
def evalChk2C : PR :=
  andz (PR.push (var 1) evalChkC) (eqz (fstC (divC 7 (var 1))) (var 0))

/-! ### `bnd` proofs -/

@[obnd_le] theorem bnd_isRec0C_le {c : PR} {m : Nat} (hc : bnd c ≤ m) : bnd (isRec0C c) ≤ m := by
  unfold isRec0C; obnd

@[obnd_le] theorem bnd_isRec1C_le {c : PR} {m : Nat} (hc : bnd c ≤ m) : bnd (isRec1C c) ≤ m := by
  unfold isRec1C; obnd

@[obnd_le] theorem bnd_isRec2C_le {c : PR} {m : Nat} (hc : bnd c ≤ m) : bnd (isRec2C c) ≤ m := by
  unfold isRec2C; obnd

@[obnd_le] theorem bnd_isRec3C_le {c : PR} {m : Nat} (hc : bnd c ≤ m) : bnd (isRec3C c) ≤ m := by
  unfold isRec3C; obnd

@[obnd_le] theorem bnd_trEC_le {t : PR} {m : Nat} (ht : bnd t ≤ m) : bnd (trEC t) ≤ m := by
  unfold trEC; obnd

@[obnd_le] theorem bnd_trVC_le {t : PR} {m : Nat} (ht : bnd t ≤ m) : bnd (trVC t) ≤ m := by
  unfold trVC; obnd

@[obnd_le] theorem bnd_trBC_le {t : PR} {m : Nat} (ht : bnd t ≤ m) : bnd (trBC t) ≤ m := by
  unfold trBC; obnd

@[obnd_le] theorem bnd_appPR_le {f a : PR} {m : Nat} (hf : bnd f ≤ m) (ha : bnd a ≤ m) :
    bnd (appPR f a) ≤ m := by unfold appPR; obnd

theorem bnd_evalRule0 : bnd evalRule0 ≤ 2 := by unfold evalRule0; obnd
theorem bnd_evalRule1 : bnd evalRule1 ≤ 2 := by have := bnd_instC; unfold evalRule1; obnd
theorem bnd_evalRule2 : bnd evalRule2 ≤ 2 := by unfold evalRule2; obnd
theorem bnd_evalRule3 : bnd evalRule3 ≤ 2 := by unfold evalRule3; obnd
theorem bnd_evalRule4 : bnd evalRule4 ≤ 2 := by unfold evalRule4; obnd
theorem bnd_evalRule5 : bnd evalRule5 ≤ 2 := by unfold evalRule5; obnd
theorem bnd_evalRule6 : bnd evalRule6 ≤ 2 := by unfold evalRule6; obnd

theorem bnd_evalStep : bnd evalStep ≤ 2 := by
  unfold evalStep
  simp only [casc]
  have := bnd_evalRule0; have := bnd_evalRule1; have := bnd_evalRule2
  have := bnd_evalRule3; have := bnd_evalRule4; have := bnd_evalRule5
  have := bnd_evalRule6
  obnd

theorem bnd_evalChkC : bnd evalChkC ≤ 1 := by
  unfold evalChkC
  have := bnd_evalStep
  obnd

theorem bnd_evalChk2C : bnd evalChk2C ≤ 2 := by
  unfold evalChk2C
  have := bnd_evalChkC
  obnd

/-! ### Object-level definitions and predicates -/

/-- Object-level application constructor `appT f a = tagT 7 3 (pair f a)`. -/
def appT (f a : VExpr) : VExpr := tagT 7 3 (pair f a)

/-- Object-level lambda constructor `lamT D b = tagT 7 4 (pair D b)`. -/
def lamT (D b : VExpr) : VExpr := tagT 7 4 (pair D b)

/-- Encoded `const ``Nat.rec ls` with level list `ls`. -/
def recCode (ls : VExpr) : VExpr := tagT 7 2 (pair (numT recNameCode) ls)

/-- Trace judgment fields. -/
def trET (t : VExpr) : VExpr := fst (fst (Obj.div 7 t))
def trVT (t : VExpr) : VExpr := snd (fst (Obj.div 7 t))
def trBT (t : VExpr) : VExpr := snd (Obj.div 7 t)

/-- Object-level trace validity `ev evalChkC [t]`. -/
def evalChkT (t : VExpr) : VExpr := ev evalChkC [t]

/-- Object-level 2-argument trace check `ev evalChk2C [pair e v, t]`. -/
def evalChk2T (e v t : VExpr) : VExpr := ev evalChk2C [pair e v, t]

/-- Object-level big-step evaluation `e ⇓ v`: `∃ t, evalChk2T e v t = 0`. -/
def EvalT (e v : VExpr) : VExpr :=
  ∃ₒ t, ev evalChk2C [pair e.lift v.lift, t] =ₒ zero

/-- Object-level `Nat.rec` spine predicates. -/
def IsRec0T (c : VExpr) : VExpr :=
  Obj.mod 7 c =ₒ lit 2 ∧ₒ fst (Obj.div 7 c) =ₒ numT recNameCode

def IsRec1T (c : VExpr) : VExpr :=
  Obj.mod 7 c =ₒ lit 3 ∧ₒ IsRec0T (fst (Obj.div 7 c))

def IsRec2T (c : VExpr) : VExpr :=
  Obj.mod 7 c =ₒ lit 3 ∧ₒ IsRec1T (fst (Obj.div 7 c))

def IsRec3T (c : VExpr) : VExpr :=
  Obj.mod 7 c =ₒ lit 3 ∧ₒ IsRec2T (fst (Obj.div 7 c))

section SimpLemmas
variable {n k : Nat} {f a D b ls t e v c x : VExpr}

@[obj_simp] theorem appT_liftN : (appT f a).liftN n k = appT (f.liftN n k) (a.liftN n k) := by
  simp only [appT, obj_simp]
@[obj_simp] theorem appT_inst : (appT f a).inst x k = appT (f.inst x k) (a.inst x k) := by
  simp only [appT, obj_simp]

@[obj_simp] theorem lamT_liftN : (lamT D b).liftN n k = lamT (D.liftN n k) (b.liftN n k) := by
  simp only [lamT, obj_simp]
@[obj_simp] theorem lamT_inst : (lamT D b).inst x k = lamT (D.inst x k) (b.inst x k) := by
  simp only [lamT, obj_simp]

@[obj_simp] theorem recCode_liftN : (recCode ls).liftN n k = recCode (ls.liftN n k) := by
  simp only [recCode, obj_simp]
@[obj_simp] theorem recCode_inst : (recCode ls).inst x k = recCode (ls.inst x k) := by
  simp only [recCode, obj_simp]

@[obj_simp] theorem trET_liftN : (trET t).liftN n k = trET (t.liftN n k) := by
  simp only [trET, obj_simp]
@[obj_simp] theorem trET_inst : (trET t).inst x k = trET (t.inst x k) := by
  simp only [trET, obj_simp]

@[obj_simp] theorem trVT_liftN : (trVT t).liftN n k = trVT (t.liftN n k) := by
  simp only [trVT, obj_simp]
@[obj_simp] theorem trVT_inst : (trVT t).inst x k = trVT (t.inst x k) := by
  simp only [trVT, obj_simp]

@[obj_simp] theorem trBT_liftN : (trBT t).liftN n k = trBT (t.liftN n k) := by
  simp only [trBT, obj_simp]
@[obj_simp] theorem trBT_inst : (trBT t).inst x k = trBT (t.inst x k) := by
  simp only [trBT, obj_simp]

@[obj_simp] theorem evalChkT_liftN : (evalChkT t).liftN n k = evalChkT (t.liftN n k) := by
  simp only [evalChkT, obj_simp]
@[obj_simp] theorem evalChkT_inst : (evalChkT t).inst x k = evalChkT (t.inst x k) := by
  simp only [evalChkT, obj_simp]

@[obj_simp] theorem evalChk2T_liftN :
    (evalChk2T e v t).liftN n k = evalChk2T (e.liftN n k) (v.liftN n k) (t.liftN n k) := by
  simp only [evalChk2T, obj_simp]
@[obj_simp] theorem evalChk2T_inst :
    (evalChk2T e v t).inst x k = evalChk2T (e.inst x k) (v.inst x k) (t.inst x k) := by
  simp only [evalChk2T, obj_simp]

@[obj_simp] theorem EvalT_liftN :
    (EvalT e v).liftN n k = EvalT (e.liftN n k) (v.liftN n k) := by
  simp only [EvalT, obj_simp, VExpr.lift, ← VExpr.lift_liftN', Nat.zero_lt_succ, ite_true]
@[obj_simp] theorem EvalT_inst :
    (EvalT e v).inst x k = EvalT (e.inst x k) (v.inst x k) := by
  simp only [EvalT, obj_simp, VExpr.lift, Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem IsRec0T_liftN : (IsRec0T c).liftN n k = IsRec0T (c.liftN n k) := by
  simp only [IsRec0T, obj_simp]
@[obj_simp] theorem IsRec0T_inst : (IsRec0T c).inst x k = IsRec0T (c.inst x k) := by
  simp only [IsRec0T, obj_simp]
@[obj_simp] theorem IsRec1T_liftN : (IsRec1T c).liftN n k = IsRec1T (c.liftN n k) := by
  simp only [IsRec1T, obj_simp]
@[obj_simp] theorem IsRec1T_inst : (IsRec1T c).inst x k = IsRec1T (c.inst x k) := by
  simp only [IsRec1T, obj_simp]
@[obj_simp] theorem IsRec2T_liftN : (IsRec2T c).liftN n k = IsRec2T (c.liftN n k) := by
  simp only [IsRec2T, obj_simp]
@[obj_simp] theorem IsRec2T_inst : (IsRec2T c).inst x k = IsRec2T (c.inst x k) := by
  simp only [IsRec2T, obj_simp]
@[obj_simp] theorem IsRec3T_liftN : (IsRec3T c).liftN n k = IsRec3T (c.liftN n k) := by
  simp only [IsRec3T, obj_simp]
@[obj_simp] theorem IsRec3T_inst : (IsRec3T c).inst x k = IsRec3T (c.inst x k) := by
  simp only [IsRec3T, obj_simp]

end SimpLemmas

section TypingHelpers
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem appTTy {f a : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) : Tm env Γ (appT f a) := by
  unfold appT; otype
theorem lamTTy {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) : Tm env Γ (lamT D b) := by
  unfold lamT; otype
theorem recCodeTy {ls : VExpr} (hls : Tm env Γ ls) : Tm env Γ (recCode ls) := by
  unfold recCode; otype
theorem trETTy {t : VExpr} (ht : Tm env Γ t) : Tm env Γ (trET t) := by unfold trET; otype
theorem trVTTy {t : VExpr} (ht : Tm env Γ t) : Tm env Γ (trVT t) := by unfold trVT; otype
theorem trBTTy {t : VExpr} (ht : Tm env Γ t) : Tm env Γ (trBT t) := by unfold trBT; otype
theorem evalChkTTy {t : VExpr} (ht : Tm env Γ t) : Tm env Γ (evalChkT t) := by unfold evalChkT; otype
theorem evalChk2TTy {e v t : VExpr} (he : Tm env Γ e) (hv : Tm env Γ v) (ht : Tm env Γ t) :
    Tm env Γ (evalChk2T e v t) := by unfold evalChk2T; otype
theorem EvalTTy {e v : VExpr} (he : Tm env Γ e) (hv : Tm env Γ v) :
    env.HasType Γ (EvalT e v) (.sort .zero) := by unfold EvalT; otype
theorem IsRec0TTy {c : VExpr} (hc : Tm env Γ c) : env.HasType Γ (IsRec0T c) (.sort .zero) := by
  unfold IsRec0T; otype
theorem IsRec1TTy {c : VExpr} (hc : Tm env Γ c) : env.HasType Γ (IsRec1T c) (.sort .zero) := by
  unfold IsRec1T IsRec0T; otype
theorem IsRec2TTy {c : VExpr} (hc : Tm env Γ c) : env.HasType Γ (IsRec2T c) (.sort .zero) := by
  unfold IsRec2T IsRec1T IsRec0T; otype
theorem IsRec3TTy {c : VExpr} (hc : Tm env Γ c) : env.HasType Γ (IsRec3T c) (.sort .zero) := by
  unfold IsRec3T IsRec2T IsRec1T IsRec0T; otype

end TypingHelpers

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine appTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine lamTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine recCodeTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine trETTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine trVTTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine trBTTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine evalChkTTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine evalChk2TTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine EvalTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine IsRec0TTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine IsRec1TTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine IsRec2TTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine IsRec3TTy ?_) <;> otype))

/-! ### Unfolding, `histAt`, `notz`, `isRec*`, and trace-step helpers -/

section EvalTheory
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem evalChkT_unfold {t : VExpr} (ht : Tm env Γ t) :
    Thm env Γ (evalChkT t =ₒ ev evalStep [t, hist evalStep t]) :=
  cov_eq bnd_evalStep ht

theorem evalChk2T_iff {e v t : VExpr} (he : Tm env Γ e) (hv : Tm env Γ v) (ht : Tm env Γ t) :
    Thm env Γ (evalChk2T e v t =ₒ zero) ↔
      (Thm env Γ (evalChkT t =ₒ zero) ∧ Thm env Γ (trET t =ₒ e) ∧ Thm env Γ (trVT t =ₒ v)) := by
  have hl : Tms env Γ [pair e v, t] := by otype
  constructor
  · intro h
    simp only [evalChk2T, evalChk2C] at h
    obtain ⟨h1, h2⟩ := andz_zero hl h
    orw [ev_push rfl hl] at h1
    rw [ev_take 1 bnd_evalChkC] at h1
    have h2' := eqz_zero hl h2
    orw [ev_fstC hl, ev_divC hl, ← div_eq] at h2'
    refine ⟨h1, ?_, ?_⟩
    · simp only [trET]
      orw [h2', fst_pair]
    · simp only [trVT]
      orw [h2', snd_pair]
  · rintro ⟨h1, h2, h3⟩
    simp only [evalChk2T, evalChk2C]
    refine ev_andz_zero rfl hl ?_ ?_
    · orw [ev_push rfl hl]
      rw [ev_take 1 bnd_evalChkC]
      exact h1
    · refine ev_eqz_of_eq hl ?_
      orw [ev_fstC hl, ev_divC hl, ← div_eq]
      have hp : Thm env Γ (pair (trET t) (trVT t) =ₒ fst (Obj.div 7 t)) :=
        ExprPR.pair_fst_snd (by otype : Tm env Γ (fst (Obj.div 7 t)))
      orw [← hp, h2, h3]

theorem EvalT.intro {e v t : VExpr} (he : Tm env Γ e) (hv : Tm env Γ v) (ht : Tm env Γ t)
    (hchk : Thm env Γ (evalChkT t =ₒ zero))
    (hE : Thm env Γ (trET t =ₒ e)) (hV : Thm env Γ (trVT t =ₒ v)) :
    Thm env Γ (EvalT e v) := by
  unfold EvalT
  refine Thm.exI (by otype) ht ?_
  onorm
  exact (evalChk2T_iff he hv ht).2 ⟨hchk, hE, hV⟩

theorem EvalT.congr {e e' v v' : VExpr}
    (he : Tm env Γ e) (he' : Tm env Γ e') (hv : Tm env Γ v) (hv' : Tm env Γ v')
    (ee : Thm env Γ (e =ₒ e')) (ev_ : Thm env Γ (v =ₒ v'))
    (h : Thm env Γ (EvalT e v)) : Thm env Γ (EvalT e' v') := by
  orw [← ee, ← ev_]
  exact h

theorem EvalT.elim {e v Q : VExpr} (he : Tm env Γ e) (hv : Tm env Γ v)
    (hQ : env.HasType Γ Q (.sort .zero)) (h : Thm env Γ (EvalT e v))
    (k : ∀ (Δ : List VExpr) (t : VExpr),
      Tm env Δ t →
      Thm env Δ (evalChkT t =ₒ zero) →
      Thm env Δ (trET t =ₒ e.liftN 2 0) →
      Thm env Δ (trVT t =ₒ v.liftN 2 0) →
      (∀ {X : VExpr}, Tm env Γ X → Tm env Δ (X.liftN 2 0)) →
      (∀ {P : VExpr}, env.HasType Γ P (.sort .zero) → env.HasType Δ (P.liftN 2 0) (.sort .zero)) →
      (∀ {P : VExpr}, Thm env Γ P → Thm env Δ (P.liftN 2 0)) →
      Thm env Δ (Q.liftN 2 0)) :
    Thm env Γ Q := by
  unfold EvalT at h
  refine Thm.exEHT (by otype) hQ h fun htT hb => ?_
  let B₀ := ev evalChk2C [pair e.lift v.lift, .bvar 0] =ₒ zero
  let Δ := B₀ :: nat :: Γ
  have hL : ∀ {X : VExpr}, X.lift.lift = X.liftN 2 0 := fun {X} => by
    simp only [VExpr.lift, VExpr.liftN_liftN]
  rw [show Q.lift.lift = Q.liftN 2 0 from hL]
  have hwkT : ∀ {X : VExpr}, Tm env Γ X → Tm env Δ (X.liftN 2 0) := fun hX => by
    rw [← hL]; exact weakNat (B := B₀) (weakNat (B := nat) hX)
  have hwkTy : ∀ {P : VExpr}, env.HasType Γ P (.sort .zero) → env.HasType Δ (P.liftN 2 0) (.sort .zero) := fun hP => by
    rw [← hL]; exact weakTy (B := B₀) (weakTy (B := nat) hP)
  have hwkP : ∀ {P : VExpr}, Thm env Γ P → Thm env Δ (P.liftN 2 0) := fun hP => by
    rw [← hL]; exact (hP.weak (A := nat)).weak (A := B₀)
  have hb' : Thm env Δ (evalChk2T (e.liftN 2 0) (v.liftN 2 0) (.bvar 1) =ₒ zero) := by
    change Thm env Δ (B₀.liftN 1 0) at hb
    dsimp only [B₀] at hb
    rw [EqN_liftN, ev_liftN, zero_liftN, List.map_cons, List.map_cons, List.map_nil,
      app2_liftN, fn_liftN] at hb
    simp only [VExpr.lift, VExpr.liftN_liftN, VExpr.liftN, liftVar,
      Nat.lt_irrefl, ite_false, Nat.add_zero] at hb
    exact hb
  obtain ⟨hchk, hE, hV⟩ := (evalChk2T_iff (hwkT he) (hwkT hv) htT).1 hb'
  exact k Δ (.bvar 1) htT hchk hE hV hwkT hwkTy hwkP

/-- `div 7 t < t` whenever `mod 7 t = S m` (in particular for tags `1..6`). -/
theorem div7_lt_of_mod_succ {t m : VExpr} (ht : Tm env Γ t) (hm : Tm env Γ m)
    (hmod : Thm env Γ (Obj.mod 7 t =ₒ S m)) :
    Thm env Γ (Obj.div 7 t <ₒ t) := by
  have hsp := div_mod_spec (k := 7) (by decide) ht
  have heq := Thm.conjE1 (by otype) (by otype) hsp
  have hq : Tm env Γ (Obj.div 7 t) := by otype
  have h1 : Thm env Γ (t =ₒ add (mul (lit 7) (Obj.div 7 t)) (S m)) := by
    orw [← hmod]; exact heq
  have h2 : Thm env Γ (mul (lit 7) (Obj.div 7 t) =ₒ add (Obj.div 7 t) (mul (lit 6) (Obj.div 7 t))) := by
    show Thm env Γ (mul (S (lit 6)) (Obj.div 7 t) =ₒ add (Obj.div 7 t) (mul (lit 6) (Obj.div 7 t)))
    orw [succ_mul (litTy 6) hq, add_comm (a := mul (lit 6) (Obj.div 7 t))]
  have h3 : Thm env Γ (add (S (Obj.div 7 t)) (add (mul (lit 6) (Obj.div 7 t)) m) =ₒ
      add (add (Obj.div 7 t) (mul (lit 6) (Obj.div 7 t))) (S m)) := by
    oring
  have h4 : Thm env Γ (add (S (Obj.div 7 t)) (add (mul (lit 6) (Obj.div 7 t)) m) =ₒ t) := by
    orw [h3, ← h2, ← h1]
  exact le_intro (by otype) ht (by otype : Tm env Γ (add (mul (lit 6) (Obj.div 7 t)) m)) h4

theorem div7_lt_of_mod_pos {t : VExpr} {k : Nat} (hk : 0 < k) (ht : Tm env Γ t)
    (hmod : Thm env Γ (Obj.mod 7 t =ₒ lit k)) :
    Thm env Γ (Obj.div 7 t <ₒ t) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  exact div7_lt_of_mod_succ ht (litTy m) hmod

theorem trBT_lt_of_mod_pos {t : VExpr} {k : Nat} (hk : 0 < k) (ht : Tm env Γ t)
    (hmod : Thm env Γ (Obj.mod 7 t =ₒ lit k)) :
    Thm env Γ (trBT t <ₒ t) := by
  have h1 : Thm env Γ (trBT t ≤ₒ Obj.div 7 t) := ExprPR.snd_le (by otype)
  have h2 : Thm env Γ (Obj.div 7 t <ₒ t) := div7_lt_of_mod_pos hk ht hmod
  exact le_trans (by otype) (by otype) ht (succ_le_succ (by otype) (by otype) h1) h2

theorem lt_of_le_of_lt {a b c : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c)
    (h1 : Thm env Γ (a ≤ₒ b)) (h2 : Thm env Γ (b <ₒ c)) : Thm env Γ (a <ₒ c) :=
  le_trans (STy ha) (STy hb) hc (succ_le_succ ha hb h1) h2

theorem ev_trEC {c : PR} {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev (trEC c) l =ₒ trET (ev c l)) := by
  simp only [trEC, trET]
  orw [ev_fstC hl, ev_fstC hl, ev_divC hl, ← div_eq]

theorem ev_trVC {c : PR} {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev (trVC c) l =ₒ trVT (ev c l)) := by
  simp only [trVC, trVT]
  orw [ev_sndC hl, ev_fstC hl, ev_divC hl, ← div_eq]

theorem ev_trBC {c : PR} {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev (trBC c) l =ₒ trBT (ev c l)) := by
  simp only [trBC, trBT]
  orw [ev_sndC hl, ev_divC hl, ← div_eq]

theorem ev_appPR {f a : PR} {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev (appPR f a) l =ₒ appT (ev f l) (ev a l)) := by
  simp only [appPR, appT, tagT]
  orw [ev_tagC hl, ev_cpair hl]

theorem ev_histAt_eval {c : PR} {t : VExpr} (ht : Tm env Γ t)
    (hlt : Thm env Γ (ev c [t, hist evalStep t] <ₒ t)) :
    Thm env Γ (ev (histAt c) [t, hist evalStep t] =ₒ evalChkT (ev c [t, hist evalStep t])) := by
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  simp only [histAt, evalChkT, evalChkC]
  orw [ev_nthC hl, ev_leq rfl hl, ev_leq rfl hl]
  exact nth_hist_lt bnd_evalStep (by otype) ht hlt

theorem ev_ifz_of_ne_zero {c a b : PR} {l : List VExpr} (hl : Tms env Γ l)
    (hne : Thm env Γ (neg (ev c l =ₒ zero))) :
    Thm env Γ (ev (ifz c a b) l =ₒ ev b l) := by
  refine cases_zero_succ (by otype : Tm env Γ (ev c l)) (by otype) ?_ ?_
  · ointro h0
    olift hne
    exact Thm.exfalso (hne.mp h0) (by otype)
  · ointro; ointro hm
    let Δ := (ev c (l.map (fun x => x.liftN 1 0)) =ₒ S (.bvar 0)) :: nat :: Γ
    have hl' : Tms env Δ ((l.map (fun x => x.liftN 1 0)).map (fun x => x.liftN 1 0)) := hl.weak.weak
    exact ev_ifz_succ (c := c) (a := a) (b := b) rfl hl' (by otype : Tm env Δ (.bvar 1)) hm

theorem ev_notz_zero_of_ne {p : PR} {l : List VExpr} (hl : Tms env Γ l)
    (hne : Thm env Γ (neg (ev p l =ₒ zero))) :
    Thm env Γ (ev (notz p) l =ₒ zero) := by
  have h := ev_ifz_of_ne_zero (c := p) (a := num 1) (b := num 0) hl hne
  rw [ev_num] at h
  exact h

theorem ne_of_ev_notz_zero {p : PR} {l : List VExpr} (hl : Tms env Γ l)
    (h : Thm env Γ (ev (notz p) l =ₒ zero)) :
    Thm env Γ (neg (ev p l =ₒ zero)) := by
  ointro h0
  olift h
  let Δ := (ev p l =ₒ zero) :: Γ
  have hl' : Tms env Δ (l.map (fun x => x.liftN 1 0)) := hl.weak
  have hstep := ev_ifz_zero (c := p) (a := num 1) (b := num 0) (f := notz p) rfl hl' h0
  rw [ev_num] at hstep
  orw [hstep] at h
  exact Thm.absurd (succ_ne_zero Obj.zeroTy) h

theorem ev_eqz_ne_of_ne {a b : PR} {l : List VExpr} (hl : Tms env Γ l)
    (hne : Thm env Γ (neg (ev a l =ₒ ev b l))) :
    Thm env Γ (neg (ev (eqz a b) l =ₒ zero)) := by
  ointro h0
  let Δ := (ev (eqz a b) l =ₒ zero) :: Γ
  have hl' : Tms env Δ (l.map (fun x => x.liftN 1 0)) := hl.weak
  have heq := eqz_zero hl' h0
  have hne' : Thm env Δ (neg (ev a (l.map (fun x => x.liftN 1 0)) =ₒ ev b (l.map (fun x => x.liftN 1 0)))) := by
    simpa only [obj_simp] using hne.weak (A := ev (eqz a b) l =ₒ zero)
  exact hne'.mp heq

theorem ev_isRec0C_iff {c : PR} {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev (isRec0C c) l =ₒ zero) ↔ Thm env Γ (IsRec0T (ev c l)) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := andz_zero hl h
    have h1' := eqz_zero hl h1
    have h2' := eqz_zero hl h2
    rw [ev_numC_ctx] at h2'
    orw [ev_modC hl, ← mod_eq] at h1'
    orw [ev_fstC hl, ev_divC hl, ← div_eq] at h2'
    exact Thm.conjI (by otype) (by otype) h1' h2'
  · intro h
    have h1 := Thm.conjE1 (by otype) (by otype) h
    have h2 := Thm.conjE2 (by otype) (by otype) h
    refine ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) (ev_eqz_of_eq hl ?_)
    · orw [ev_modC hl, ← mod_eq]; exact h1
    · rw [ev_numC_ctx]; orw [ev_fstC hl, ev_divC hl, ← div_eq]; exact h2

theorem ev_isRec1C_iff {c : PR} {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev (isRec1C c) l =ₒ zero) ↔ Thm env Γ (IsRec1T (ev c l)) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := andz_zero hl h
    have h1' := eqz_zero hl h1
    orw [ev_modC hl, ← mod_eq] at h1'
    have h2' := (ev_isRec0C_iff hl).1 h2
    have hfd : Thm env Γ (ev (fstC (divC 7 c)) l =ₒ fst (Obj.div 7 (ev c l))) := by
      orw [ev_fstC hl, ev_divC hl, ← div_eq]
    orw [hfd] at h2'
    exact Thm.conjI (by otype) (by otype) h1' h2'
  · intro h
    have h1 := Thm.conjE1 (by otype) (by otype) h
    have h2 := Thm.conjE2 (by otype) (by otype) h
    refine ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) ((ev_isRec0C_iff hl).2 ?_)
    · orw [ev_modC hl, ← mod_eq]; exact h1
    · have hfd : Thm env Γ (ev (fstC (divC 7 c)) l =ₒ fst (Obj.div 7 (ev c l))) := by
        orw [ev_fstC hl, ev_divC hl, ← div_eq]
      orw [hfd]; exact h2

theorem ev_isRec2C_iff {c : PR} {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev (isRec2C c) l =ₒ zero) ↔ Thm env Γ (IsRec2T (ev c l)) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := andz_zero hl h
    have h1' := eqz_zero hl h1
    orw [ev_modC hl, ← mod_eq] at h1'
    have h2' := (ev_isRec1C_iff hl).1 h2
    have hfd : Thm env Γ (ev (fstC (divC 7 c)) l =ₒ fst (Obj.div 7 (ev c l))) := by
      orw [ev_fstC hl, ev_divC hl, ← div_eq]
    orw [hfd] at h2'
    exact Thm.conjI (by otype) (by otype) h1' h2'
  · intro h
    have h1 := Thm.conjE1 (by otype) (by otype) h
    have h2 := Thm.conjE2 (by otype) (by otype) h
    refine ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) ((ev_isRec1C_iff hl).2 ?_)
    · orw [ev_modC hl, ← mod_eq]; exact h1
    · have hfd : Thm env Γ (ev (fstC (divC 7 c)) l =ₒ fst (Obj.div 7 (ev c l))) := by
        orw [ev_fstC hl, ev_divC hl, ← div_eq]
      orw [hfd]; exact h2

theorem ev_isRec3C_iff {c : PR} {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev (isRec3C c) l =ₒ zero) ↔ Thm env Γ (IsRec3T (ev c l)) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := andz_zero hl h
    have h1' := eqz_zero hl h1
    orw [ev_modC hl, ← mod_eq] at h1'
    have h2' := (ev_isRec2C_iff hl).1 h2
    have hfd : Thm env Γ (ev (fstC (divC 7 c)) l =ₒ fst (Obj.div 7 (ev c l))) := by
      orw [ev_fstC hl, ev_divC hl, ← div_eq]
    orw [hfd] at h2'
    exact Thm.conjI (by otype) (by otype) h1' h2'
  · intro h
    have h1 := Thm.conjE1 (by otype) (by otype) h
    have h2 := Thm.conjE2 (by otype) (by otype) h
    refine ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) ((ev_isRec2C_iff hl).2 ?_)
    · orw [ev_modC hl, ← mod_eq]; exact h1
    · have hfd : Thm env Γ (ev (fstC (divC 7 c)) l =ₒ fst (Obj.div 7 (ev c l))) := by
        orw [ev_fstC hl, ev_divC hl, ← div_eq]
      orw [hfd]; exact h2

/-- The rule code for tag `k ∈ 0..6`. -/
def evalRuleOf : Nat → PR
  | 0 => evalRule0
  | 1 => evalRule1
  | 2 => evalRule2
  | 3 => evalRule3
  | 4 => evalRule4
  | 5 => evalRule5
  | _ => evalRule6

theorem ev_evalStep_tag {k : Nat} (hk : k < 7) {t h : VExpr}
    (ht : Tm env Γ t) (hh : Tm env Γ h) (hmod : Thm env Γ (Obj.mod 7 t =ₒ lit k)) :
    Thm env Γ (ev evalStep [t, h] =ₒ ev (evalRuleOf k) [t, h]) := by
  have hl : Tms env Γ [t, h] := by otype
  have hmc : Thm env Γ (ev (modC 7 (var 0)) [t, h] =ₒ lit k) := by
    orw [ev_modC hl, ← mod_eq]; exact hmod
  unfold evalStep
  by_cases hlt : k < 6
  · have hc := ev_casc (c := modC 7 (var 0)) (d := evalRule6) hl
      [evalRule0, evalRule1, evalRule2, evalRule3, evalRule4, evalRule5] 0 k (by simpa using hlt)
      (by simpa using hmc)
    have hr : ([evalRule0, evalRule1, evalRule2, evalRule3, evalRule4, evalRule5][k]'(by simpa using hlt)) =
        evalRuleOf k := by
      match k, hlt with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
    rwa [hr] at hc
  · have hk6 : k = 6 := by omega
    subst hk6
    exact ev_casc_end (c := modC 7 (var 0)) (d := evalRule6) hl
      [evalRule0, evalRule1, evalRule2, evalRule3, evalRule4, evalRule5] 0 6 (by decide)
      (by simpa using hmc)

/-! ### Tag-field extraction helpers for constructed traces -/

theorem tr_tag_eq {k : Nat} (hk : k < 7) {e v bd : VExpr}
    (he : Tm env Γ e) (hv : Tm env Γ v) (hbd : Tm env Γ bd) :
    let t := tagT 7 k (pair (pair e v) bd)
    Thm env Γ (Obj.mod 7 t =ₒ lit k) ∧
    Thm env Γ (Obj.div 7 t =ₒ pair (pair e v) bd) ∧
    Thm env Γ (trET t =ₒ e) ∧
    Thm env Γ (trVT t =ₒ v) ∧
    Thm env Γ (trBT t =ₒ bd) := by
  intro t
  have hmod : Thm env Γ (Obj.mod 7 t =ₒ lit k) := mod_tag (by decide) (by otype) (litTy k) (lit_lt hk)
  have hdiv : Thm env Γ (Obj.div 7 t =ₒ pair (pair e v) bd) :=
    div_tag (by decide) (by otype) (litTy k) (lit_lt hk)
  refine ⟨hmod, hdiv, ?_, ?_, ?_⟩
  · simp only [trET]; orw [hdiv, fst_pair, fst_pair]
  · simp only [trVT]; orw [hdiv, fst_pair, snd_pair]
  · simp only [trBT]; orw [hdiv, snd_pair]

theorem appT_congr {f f' a a' : VExpr}
    (hf : Tm env Γ f) (hf' : Tm env Γ f') (ha : Tm env Γ a) (ha' : Tm env Γ a')
    (ef : Thm env Γ (f =ₒ f')) (ea : Thm env Γ (a =ₒ a')) :
    Thm env Γ (appT f a =ₒ appT f' a') := by
  orw [ef, ea]

theorem appT_mod_div {f a : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) :
    Thm env Γ (Obj.mod 7 (appT f a) =ₒ lit 3) ∧
    Thm env Γ (fst (Obj.div 7 (appT f a)) =ₒ f) ∧
    Thm env Γ (snd (Obj.div 7 (appT f a)) =ₒ a) := by
  have hmod : Thm env Γ (Obj.mod 7 (appT f a) =ₒ lit 3) :=
    mod_tag (by decide) (by otype) (litTy 3) (lit_lt (by decide))
  have hdiv : Thm env Γ (Obj.div 7 (appT f a) =ₒ pair f a) :=
    div_tag (by decide) (by otype) (litTy 3) (lit_lt (by decide))
  refine ⟨hmod, ?_, ?_⟩
  · orw [hdiv, fst_pair]
  · orw [hdiv, snd_pair]

theorem lamT_mod_div {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) :
    Thm env Γ (Obj.mod 7 (lamT D b) =ₒ lit 4) ∧
    Thm env Γ (fst (Obj.div 7 (lamT D b)) =ₒ D) ∧
    Thm env Γ (snd (Obj.div 7 (lamT D b)) =ₒ b) := by
  have hmod : Thm env Γ (Obj.mod 7 (lamT D b) =ₒ lit 4) :=
    mod_tag (by decide) (by otype) (litTy 4) (lit_lt (by decide))
  have hdiv : Thm env Γ (Obj.div 7 (lamT D b) =ₒ pair D b) :=
    div_tag (by decide) (by otype) (litTy 4) (lit_lt (by decide))
  refine ⟨hmod, ?_, ?_⟩
  · orw [hdiv, fst_pair]
  · orw [hdiv, snd_pair]

/-! ### Concrete code facts about `zeroCode`, `succCode`, and `oneCode` -/

theorem zeroCode_eq : Thm env Γ (numT zeroCode =ₒ tagT 7 2 (pair (numT (encName ``Nat.zero)) (numT 0))) := by
  simpa only [zeroCode, Incomplete.zero, encList] using
    numT_enc_const (env := env) (Γ := Γ) ``Nat.zero []

theorem succCode_eq : Thm env Γ (numT succCode =ₒ tagT 7 2 (pair (numT succNameCode) (numT 0))) := by
  simpa only [succCode, succNameCode, Incomplete.succ, encList] using
    numT_enc_const (env := env) (Γ := Γ) ``Nat.succ []

theorem mod7_zeroCode : Thm env Γ (Obj.mod 7 (numT zeroCode) =ₒ lit 2) := by
  orw [zeroCode_eq]
  exact mod_tag (by decide) (by otype) (litTy 2) (lit_lt (by decide))

theorem mod7_succCode : Thm env Γ (Obj.mod 7 (numT succCode) =ₒ lit 2) := by
  orw [succCode_eq]
  exact mod_tag (by decide) (by otype) (litTy 2) (lit_lt (by decide))

theorem fst_div7_succCode : Thm env Γ (fst (Obj.div 7 (numT succCode)) =ₒ numT succNameCode) := by
  orw [succCode_eq, div_tag (k := 7) (by decide) (by otype) (litTy 2) (lit_lt (by decide)), fst_pair]

theorem oneCode_eq : Thm env Γ (numT oneCode =ₒ appT (numT succCode) (numT zeroCode)) :=
  numT_enc_app (env := env) (Γ := Γ) Incomplete.succ Incomplete.zero

theorem zeroCode_ne_oneCode : Thm env Γ (neg (numT zeroCode =ₒ numT oneCode)) :=
  Bimodal.numT_ne (by decide)

theorem succNameCode_ne_recNameCode : Thm env Γ (neg (numT succNameCode =ₒ numT recNameCode)) :=
  Bimodal.numT_ne (by decide)

theorem lit_ne_lit {a b : Nat} (hne : a ≠ b) : Thm env Γ (neg (lit a =ₒ lit b)) := by
  ointro h
  have h1 : Thm env ((lit a =ₒ lit b) :: Γ) (numT a =ₒ numT b) := by
    orw [numT_lit, numT_lit]; exact h
  exact (Bimodal.numT_ne hne).mp h1

theorem appT_ne_zeroCode {f a : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) :
    Thm env Γ (neg (appT f a =ₒ numT zeroCode)) := by
  ointro h
  let Δ := (appT f a =ₒ numT zeroCode) :: Γ
  have hm : Thm env Δ (Obj.mod 7 (appT f.lift a.lift) =ₒ lit 3) :=
    (appT_mod_div (weakNat hf) (weakNat ha)).1
  have hm0 : Thm env Δ (Obj.mod 7 (numT zeroCode) =ₒ lit 2) := mod7_zeroCode
  have h' : Thm env Δ (appT f.lift a.lift =ₒ numT zeroCode) := by simpa only [obj_simp] using h
  have h32 : Thm env Δ (lit 3 =ₒ lit 2) := by orw [← hm, h', hm0]
  exact (lit_ne_lit (a := 3) (b := 2) (by decide)).mp h32

/-! ### Factored trace-level introduction lemmas -/

/-- Tag 0: any non-application expression evaluates to itself. -/
theorem EvalT_val {e : VExpr} (he : Tm env Γ e) (hne : Thm env Γ (neg (Obj.mod 7 e =ₒ lit 3))) :
    Thm env Γ (EvalT e e) := by
  let t := tagT 7 0 (pair (pair e e) zero)
  have ht : Tm env Γ t := by otype
  obtain ⟨hmod, _, hE, hV, _⟩ := tr_tag_eq (k := 0) (by decide) he he Obj.zeroTy
  refine EvalT.intro he he ht ?_ hE hV
  orw [evalChkT_unfold ht, ev_evalStep_tag (k := 0) (by decide) ht (by otype) hmod]
  simp only [evalRuleOf, evalRule0]
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  refine ev_andz_zero rfl hl ?_ ?_
  · refine ev_notz_zero_of_ne hl (ev_eqz_ne_of_ne hl ?_)
    orw [ev_modC hl, ← mod_eq, ev_trEC hl, hE]
    exact hne
  · refine ev_eqz_of_eq hl ?_
    orw [ev_trVC hl, ev_trEC hl, hV, hE]

/-- Trace-level helper for Tag 1 (`app_lam`). -/
private theorem evalT_tag1_of_traces {f a vf v t1 t2 : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hvf : Tm env Γ vf) (hv : Tm env Γ v)
    (ht1 : Tm env Γ t1) (ht2 : Tm env Γ t2)
    (hchk1 : Thm env Γ (evalChkT t1 =ₒ zero))
    (hE1 : Thm env Γ (trET t1 =ₒ f)) (hV1 : Thm env Γ (trVT t1 =ₒ vf))
    (hmod4 : Thm env Γ (Obj.mod 7 vf =ₒ lit 4))
    (hchk2 : Thm env Γ (evalChkT t2 =ₒ zero))
    (hE2 : Thm env Γ (trET t2 =ₒ instT (snd (Obj.div 7 vf)) a zero))
    (hV2 : Thm env Γ (trVT t2 =ₒ v)) :
    Thm env Γ (EvalT (appT f a) v) := by
  let e := appT f a
  let bd := pair t1 t2
  let t := tagT 7 1 (pair (pair e v) bd)
  have ht : Tm env Γ t := by otype
  obtain ⟨hmodt, _, hEt, hVt, hBt⟩ := tr_tag_eq (k := 1) (by decide) (by otype : Tm env Γ e) hv (by otype : Tm env Γ bd)
  obtain ⟨he_mod, he_fst, he_snd⟩ := appT_mod_div hf ha
  have hbd_lt : Thm env Γ (trBT t <ₒ t) := trBT_lt_of_mod_pos (by decide) ht hmodt
  have ht1_lt : Thm env Γ (t1 <ₒ t) :=
    lt_of_le_of_lt ht1 (by otype) ht (by orw [hBt]; exact le_pair_left ht1 ht2) hbd_lt
  have ht2_lt : Thm env Γ (t2 <ₒ t) :=
    lt_of_le_of_lt ht2 (by otype) ht (by orw [hBt]; exact le_pair_right ht1 ht2) hbd_lt
  refine EvalT.intro (by otype) hv ht ?_ hEt hVt
  orw [evalChkT_unfold ht, ev_evalStep_tag (k := 1) (by decide) ht (by otype) hmodt]
  simp only [evalRuleOf, evalRule1]
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  have hft1 : Thm env Γ (ev (fstC (trBC (var 0))) [t, hist evalStep t] =ₒ t1) := by
    orw [ev_fstC hl, ev_trBC hl, hBt, fst_pair]
  have hft2 : Thm env Γ (ev (sndC (trBC (var 0))) [t, hist evalStep t] =ₒ t2) := by
    orw [ev_sndC hl, ev_trBC hl, hBt, snd_pair]
  have hlt1 : Thm env Γ (ev (fstC (trBC (var 0))) [t, hist evalStep t] <ₒ t) := by orw [hft1]; exact ht1_lt
  have hlt2 : Thm env Γ (ev (sndC (trBC (var 0))) [t, hist evalStep t] <ₒ t) := by orw [hft2]; exact ht2_lt
  refine ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
    ev_andz_zero rfl hl ?_ <|
    ev_andz_zero rfl hl ?_ <|
    ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
    ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
    ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
    ev_eqz_of_eq hl ?_
  · orw [ev_modC hl, ← mod_eq, ev_trEC hl, hEt]; exact he_mod
  · orw [ev_histAt_eval ht hlt1, hft1]; exact hchk1
  · orw [ev_histAt_eval ht hlt2, hft2]; exact hchk2
  · orw [ev_trEC hl, hft1, hE1, ev_fstC hl, ev_divC hl, ← div_eq, ev_trEC hl, hEt, he_fst]
  · orw [ev_modC hl, ← mod_eq, ev_trVC hl, hft1, hV1]; exact hmod4
  · orw [ev_trEC hl, hft2, hE2, ev_instP hl, ev_sndC hl, ev_divC hl, ← div_eq, ev_trVC hl, hft1,
      hV1, ev_sndC hl, ev_divC hl, ← div_eq, ev_trEC hl, hEt, he_snd]
  · orw [ev_trVC hl, hft2, hV2, ev_trVC hl, hVt]

/-- Tag 1 (`app_lam`, general). -/
theorem EvalT_app_lam_gen {f a vf v : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hvf : Tm env Γ vf) (hv : Tm env Γ v)
    (h1 : Thm env Γ (EvalT f vf)) (hmod4 : Thm env Γ (Obj.mod 7 vf =ₒ lit 4))
    (h2 : Thm env Γ (EvalT (instT (snd (Obj.div 7 vf)) a zero) v)) :
    Thm env Γ (EvalT (appT f a) v) := by
  refine EvalT.elim hf hvf (by otype) h1 fun Δ1 t1 ht1 hchk1 hE1 hV1 wk1 _ wkP1 => ?_
  rw [EvalT_liftN, appT_liftN]
  have hf1 := wk1 hf; have ha1 := wk1 ha; have hvf1 := wk1 hvf; have hv1 := wk1 hv
  have h2' : Thm env Δ1 (EvalT (instT (snd (Obj.div 7 (vf.liftN 2 0))) (a.liftN 2 0) zero) (v.liftN 2 0)) := by
    simpa only [obj_simp] using wkP1 h2
  refine EvalT.elim (by otype) hv1 (by otype) h2' fun Δ2 t2 ht2 hchk2 hE2 hV2 wk2 _ wkP2 => ?_
  rw [EvalT_liftN, appT_liftN]
  have hchk1' : Thm env Δ2 (evalChkT (t1.liftN 2 0) =ₒ zero) := by simpa only [obj_simp] using wkP2 hchk1
  have hE1' : Thm env Δ2 (trET (t1.liftN 2 0) =ₒ (f.liftN 2 0).liftN 2 0) := by simpa only [obj_simp] using wkP2 hE1
  have hV1' : Thm env Δ2 (trVT (t1.liftN 2 0) =ₒ (vf.liftN 2 0).liftN 2 0) := by simpa only [obj_simp] using wkP2 hV1
  have hmod4' : Thm env Δ2 (Obj.mod 7 ((vf.liftN 2 0).liftN 2 0) =ₒ lit 4) := by
    simpa only [obj_simp] using wkP2 (wkP1 hmod4)
  have hE2' : Thm env Δ2 (trET t2 =ₒ instT (snd (Obj.div 7 ((vf.liftN 2 0).liftN 2 0))) ((a.liftN 2 0).liftN 2 0) zero) := by
    simpa only [obj_simp] using hE2
  exact evalT_tag1_of_traces (wk2 (wk1 hf)) (wk2 (wk1 ha)) (wk2 (wk1 hvf)) (wk2 (wk1 hv))
    (wk2 ht1) ht2 hchk1' hE1' hV1' hmod4' hchk2 hE2' hV2

/-- Tag 1 (`app_lam`): if `f ⇓ lam D b` and `b[a/0] ⇓ v`, then `app f a ⇓ v`. -/
theorem EvalT_app_lam {f a D b v : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hD : Tm env Γ D) (hb : Tm env Γ b) (hv : Tm env Γ v)
    (h1 : Thm env Γ (EvalT f (lamT D b)))
    (h2 : Thm env Γ (EvalT (instT b a zero) v)) :
    Thm env Γ (EvalT (appT f a) v) := by
  obtain ⟨hmod, _, hsnd⟩ := lamT_mod_div hD hb
  refine EvalT_app_lam_gen hf ha (by otype) hv h1 hmod ?_
  orw [hsnd]; exact h2

/-- Trace-level helper for Tag 2 (`app_succ`). -/
private theorem evalT_tag2_of_trace {f a t1 : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (ht1 : Tm env Γ t1)
    (hchk1 : Thm env Γ (evalChkT t1 =ₒ zero))
    (hE1 : Thm env Γ (trET t1 =ₒ f)) (hV1 : Thm env Γ (trVT t1 =ₒ numT succCode)) :
    Thm env Γ (EvalT (appT f a) (appT (numT succCode) a)) := by
  let e := appT f a; let v := appT (numT succCode) a
  let t := tagT 7 2 (pair (pair e v) t1)
  have ht : Tm env Γ t := by otype
  obtain ⟨hmodt, _, hEt, hVt, hBt⟩ := tr_tag_eq (k := 2) (by decide) (by otype : Tm env Γ e) (by otype : Tm env Γ v) ht1
  obtain ⟨he_mod, he_fst, he_snd⟩ := appT_mod_div hf ha
  have ht1_lt : Thm env Γ (t1 <ₒ t) := by orw [← hBt]; exact trBT_lt_of_mod_pos (by decide) ht hmodt
  refine EvalT.intro (by otype) (by otype) ht ?_ hEt hVt
  orw [evalChkT_unfold ht, ev_evalStep_tag (k := 2) (by decide) ht (by otype) hmodt]
  simp only [evalRuleOf, evalRule2]
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  have hlt1 : Thm env Γ (ev (trBC (var 0)) [t, hist evalStep t] <ₒ t) := by
    orw [ev_trBC hl, hBt]; exact ht1_lt
  refine ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
    ev_andz_zero rfl hl ?_ <|
    ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
    ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
    ev_eqz_of_eq hl ?_
  · orw [ev_modC hl, ← mod_eq, ev_trEC hl, hEt]; exact he_mod
  · orw [ev_histAt_eval ht hlt1, ev_trBC hl, hBt]; exact hchk1
  · orw [ev_trEC hl, ev_trBC hl, hBt, hE1, ev_fstC hl, ev_divC hl, ← div_eq, ev_trEC hl, hEt, he_fst]
  · rw [ev_numC_ctx]; orw [ev_trVC hl, ev_trBC hl, hBt, hV1]
  · orw [ev_trVC hl, hVt, ev_appPR hl, ev_sndC hl, ev_divC hl, ← div_eq, ev_trEC hl, hEt, he_snd]
    rw [ev_numC_ctx]; orefl

/-- Tag 2 (`app_succ`, lazy WHNF). -/
theorem EvalT_app_succ {f a : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a)
    (h1 : Thm env Γ (EvalT f (numT succCode))) :
    Thm env Γ (EvalT (appT f a) (appT (numT succCode) a)) := by
  refine EvalT.elim hf (by otype) (by otype) h1 fun Δ t1 ht1 hchk1 hE1 hV1 wk _ _ => ?_
  rw [EvalT_liftN, appT_liftN, appT_liftN, numT_liftN]
  rw [numT_liftN] at hV1
  exact evalT_tag2_of_trace (wk hf) (wk ha) ht1 hchk1 hE1 hV1

/-- Trace-level helper for Tag 3 (`app_rec1`). -/
private theorem evalT_tag3_of_trace {f a vf t1 : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hvf : Tm env Γ vf) (ht1 : Tm env Γ t1)
    (hchk1 : Thm env Γ (evalChkT t1 =ₒ zero))
    (hE1 : Thm env Γ (trET t1 =ₒ f)) (hV1 : Thm env Γ (trVT t1 =ₒ vf))
    (hr : Thm env Γ (IsRec0T vf)) :
    Thm env Γ (EvalT (appT f a) (appT vf a)) := by
  let e := appT f a; let v := appT vf a
  let t := tagT 7 3 (pair (pair e v) t1)
  have ht : Tm env Γ t := by otype
  obtain ⟨hmodt, _, hEt, hVt, hBt⟩ := tr_tag_eq (k := 3) (by decide) (by otype : Tm env Γ e) (by otype : Tm env Γ v) ht1
  obtain ⟨he_mod, he_fst, he_snd⟩ := appT_mod_div hf ha
  have ht1_lt : Thm env Γ (t1 <ₒ t) := by orw [← hBt]; exact trBT_lt_of_mod_pos (by decide) ht hmodt
  refine EvalT.intro (by otype) (by otype) ht ?_ hEt hVt
  orw [evalChkT_unfold ht, ev_evalStep_tag (k := 3) (by decide) ht (by otype) hmodt]
  simp only [evalRuleOf, evalRule3]
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  have hlt1 : Thm env Γ (ev (trBC (var 0)) [t, hist evalStep t] <ₒ t) := by
    orw [ev_trBC hl, hBt]; exact ht1_lt
  refine ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
    ev_andz_zero rfl hl ?_ <|
    ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
    ev_andz_zero rfl hl ((ev_isRec0C_iff hl).2 ?_) <|
    ev_eqz_of_eq hl ?_
  · orw [ev_modC hl, ← mod_eq, ev_trEC hl, hEt]; exact he_mod
  · orw [ev_histAt_eval ht hlt1, ev_trBC hl, hBt]; exact hchk1
  · orw [ev_trEC hl, ev_trBC hl, hBt, hE1, ev_fstC hl, ev_divC hl, ← div_eq, ev_trEC hl, hEt, he_fst]
  · orw [ev_trVC hl, ev_trBC hl, hBt, hV1]; exact hr
  · orw [ev_trVC hl, hVt, ev_appPR hl, ev_trVC hl, ev_trBC hl, hBt, hV1, ev_sndC hl, ev_divC hl, ← div_eq,
      ev_trEC hl, hEt, he_snd]

/-- Tag 3 (`app_rec1`). -/
theorem EvalT_app_rec1 {f a vf : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hvf : Tm env Γ vf)
    (h1 : Thm env Γ (EvalT f vf)) (hr : Thm env Γ (IsRec0T vf)) :
    Thm env Γ (EvalT (appT f a) (appT vf a)) := by
  refine EvalT.elim hf hvf (by otype) h1 fun Δ t1 ht1 hchk1 hE1 hV1 wk _ wkP => ?_
  rw [EvalT_liftN, appT_liftN, appT_liftN]
  have hr1 : Thm env Δ (IsRec0T (vf.liftN 2 0)) := by simpa only [IsRec0T_liftN] using wkP hr
  exact evalT_tag3_of_trace (wk hf) (wk ha) (wk hvf) ht1 hchk1 hE1 hV1 hr1

/-- Trace-level helper for Tag 4 (`app_rec2`). -/
private theorem evalT_tag4_of_trace {f a vf t1 : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hvf : Tm env Γ vf) (ht1 : Tm env Γ t1)
    (hchk1 : Thm env Γ (evalChkT t1 =ₒ zero))
    (hE1 : Thm env Γ (trET t1 =ₒ f)) (hV1 : Thm env Γ (trVT t1 =ₒ vf))
    (hr : Thm env Γ (IsRec1T vf)) :
    Thm env Γ (EvalT (appT f a) (appT vf a)) := by
  let e := appT f a; let v := appT vf a
  let t := tagT 7 4 (pair (pair e v) t1)
  have ht : Tm env Γ t := by otype
  obtain ⟨hmodt, _, hEt, hVt, hBt⟩ := tr_tag_eq (k := 4) (by decide) (by otype : Tm env Γ e) (by otype : Tm env Γ v) ht1
  obtain ⟨he_mod, he_fst, he_snd⟩ := appT_mod_div hf ha
  have ht1_lt : Thm env Γ (t1 <ₒ t) := by orw [← hBt]; exact trBT_lt_of_mod_pos (by decide) ht hmodt
  refine EvalT.intro (by otype) (by otype) ht ?_ hEt hVt
  orw [evalChkT_unfold ht, ev_evalStep_tag (k := 4) (by decide) ht (by otype) hmodt]
  simp only [evalRuleOf, evalRule4]
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  have hlt1 : Thm env Γ (ev (trBC (var 0)) [t, hist evalStep t] <ₒ t) := by
    orw [ev_trBC hl, hBt]; exact ht1_lt
  refine ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
    ev_andz_zero rfl hl ?_ <|
    ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
    ev_andz_zero rfl hl ((ev_isRec1C_iff hl).2 ?_) <|
    ev_eqz_of_eq hl ?_
  · orw [ev_modC hl, ← mod_eq, ev_trEC hl, hEt]; exact he_mod
  · orw [ev_histAt_eval ht hlt1, ev_trBC hl, hBt]; exact hchk1
  · orw [ev_trEC hl, ev_trBC hl, hBt, hE1, ev_fstC hl, ev_divC hl, ← div_eq, ev_trEC hl, hEt, he_fst]
  · orw [ev_trVC hl, ev_trBC hl, hBt, hV1]; exact hr
  · orw [ev_trVC hl, hVt, ev_appPR hl, ev_trVC hl, ev_trBC hl, hBt, hV1, ev_sndC hl, ev_divC hl, ← div_eq,
      ev_trEC hl, hEt, he_snd]

/-- Tag 4 (`app_rec2`). -/
theorem EvalT_app_rec2 {f a vf : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hvf : Tm env Γ vf)
    (h1 : Thm env Γ (EvalT f vf)) (hr : Thm env Γ (IsRec1T vf)) :
    Thm env Γ (EvalT (appT f a) (appT vf a)) := by
  refine EvalT.elim hf hvf (by otype) h1 fun Δ t1 ht1 hchk1 hE1 hV1 wk _ wkP => ?_
  rw [EvalT_liftN, appT_liftN, appT_liftN]
  have hr1 : Thm env Δ (IsRec1T (vf.liftN 2 0)) := by simpa only [IsRec1T_liftN] using wkP hr
  exact evalT_tag4_of_trace (wk hf) (wk ha) (wk hvf) ht1 hchk1 hE1 hV1 hr1

/-- Trace-level helper for Tag 5 (`app_rec3`). -/
private theorem evalT_tag5_of_trace {f a vf t1 : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hvf : Tm env Γ vf) (ht1 : Tm env Γ t1)
    (hchk1 : Thm env Γ (evalChkT t1 =ₒ zero))
    (hE1 : Thm env Γ (trET t1 =ₒ f)) (hV1 : Thm env Γ (trVT t1 =ₒ vf))
    (hr : Thm env Γ (IsRec2T vf)) :
    Thm env Γ (EvalT (appT f a) (appT vf a)) := by
  let e := appT f a; let v := appT vf a
  let t := tagT 7 5 (pair (pair e v) t1)
  have ht : Tm env Γ t := by otype
  obtain ⟨hmodt, _, hEt, hVt, hBt⟩ := tr_tag_eq (k := 5) (by decide) (by otype : Tm env Γ e) (by otype : Tm env Γ v) ht1
  obtain ⟨he_mod, he_fst, he_snd⟩ := appT_mod_div hf ha
  have ht1_lt : Thm env Γ (t1 <ₒ t) := by orw [← hBt]; exact trBT_lt_of_mod_pos (by decide) ht hmodt
  refine EvalT.intro (by otype) (by otype) ht ?_ hEt hVt
  orw [evalChkT_unfold ht, ev_evalStep_tag (k := 5) (by decide) ht (by otype) hmodt]
  simp only [evalRuleOf, evalRule5]
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  have hlt1 : Thm env Γ (ev (trBC (var 0)) [t, hist evalStep t] <ₒ t) := by
    orw [ev_trBC hl, hBt]; exact ht1_lt
  refine ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
    ev_andz_zero rfl hl ?_ <|
    ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
    ev_andz_zero rfl hl ((ev_isRec2C_iff hl).2 ?_) <|
    ev_eqz_of_eq hl ?_
  · orw [ev_modC hl, ← mod_eq, ev_trEC hl, hEt]; exact he_mod
  · orw [ev_histAt_eval ht hlt1, ev_trBC hl, hBt]; exact hchk1
  · orw [ev_trEC hl, ev_trBC hl, hBt, hE1, ev_fstC hl, ev_divC hl, ← div_eq, ev_trEC hl, hEt, he_fst]
  · orw [ev_trVC hl, ev_trBC hl, hBt, hV1]; exact hr
  · orw [ev_trVC hl, hVt, ev_appPR hl, ev_trVC hl, ev_trBC hl, hBt, hV1, ev_sndC hl, ev_divC hl, ← div_eq,
      ev_trEC hl, hEt, he_snd]

/-- Tag 5 (`app_rec3`). -/
theorem EvalT_app_rec3 {f a vf : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hvf : Tm env Γ vf)
    (h1 : Thm env Γ (EvalT f vf)) (hr : Thm env Γ (IsRec2T vf)) :
    Thm env Γ (EvalT (appT f a) (appT vf a)) := by
  refine EvalT.elim hf hvf (by otype) h1 fun Δ t1 ht1 hchk1 hE1 hV1 wk _ wkP => ?_
  rw [EvalT_liftN, appT_liftN, appT_liftN]
  have hr1 : Thm env Δ (IsRec2T (vf.liftN 2 0)) := by simpa only [IsRec2T_liftN] using wkP hr
  exact evalT_tag5_of_trace (wk hf) (wk ha) (wk hvf) ht1 hchk1 hE1 hV1 hr1

/-- Trace-level helper for Tag 6 (`app_rec_step`, zero branch). -/
private theorem evalT_tag6_zero_of_traces {f a vf v t1 t2 t3 : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hvf : Tm env Γ vf) (hv : Tm env Γ v)
    (ht1 : Tm env Γ t1) (ht2 : Tm env Γ t2) (ht3 : Tm env Γ t3)
    (hchk1 : Thm env Γ (evalChkT t1 =ₒ zero))
    (hE1 : Thm env Γ (trET t1 =ₒ f)) (hV1 : Thm env Γ (trVT t1 =ₒ vf))
    (hr : Thm env Γ (IsRec3T vf))
    (hchk2 : Thm env Γ (evalChkT t2 =ₒ zero))
    (hE2 : Thm env Γ (trET t2 =ₒ a)) (hV2 : Thm env Γ (trVT t2 =ₒ numT zeroCode))
    (hchk3 : Thm env Γ (evalChkT t3 =ₒ zero))
    (hE3 : Thm env Γ (trET t3 =ₒ snd (Obj.div 7 (fst (Obj.div 7 vf)))))
    (hV3 : Thm env Γ (trVT t3 =ₒ v)) :
    Thm env Γ (EvalT (appT f a) v) := by
  let e := appT f a
  let bd := pair t1 (pair t2 t3)
  let t := tagT 7 6 (pair (pair e v) bd)
  have ht : Tm env Γ t := by otype
  obtain ⟨hmodt, _, hEt, hVt, hBt⟩ := tr_tag_eq (k := 6) (by decide) (by otype : Tm env Γ e) hv (by otype : Tm env Γ bd)
  obtain ⟨he_mod, he_fst, he_snd⟩ := appT_mod_div hf ha
  have hbd_lt : Thm env Γ (trBT t <ₒ t) := trBT_lt_of_mod_pos (by decide) ht hmodt
  have ht1_lt : Thm env Γ (t1 <ₒ t) :=
    lt_of_le_of_lt ht1 (by otype) ht (by orw [hBt]; exact le_pair_left ht1 (by otype)) hbd_lt
  have hp23_lt : Thm env Γ (pair t2 t3 <ₒ t) :=
    lt_of_le_of_lt (by otype) (by otype) ht (by orw [hBt]; exact le_pair_right ht1 (by otype)) hbd_lt
  have ht2_lt : Thm env Γ (t2 <ₒ t) :=
    lt_of_le_of_lt ht2 (by otype) ht (le_pair_left ht2 ht3) hp23_lt
  have ht3_lt : Thm env Γ (t3 <ₒ t) :=
    lt_of_le_of_lt ht3 (by otype) ht (le_pair_right ht2 ht3) hp23_lt
  refine EvalT.intro (by otype) hv ht ?_ hEt hVt
  orw [evalChkT_unfold ht, ev_evalStep_tag (k := 6) (by decide) ht (by otype) hmodt]
  simp only [evalRuleOf, evalRule6]
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  have hft1 : Thm env Γ (ev (fstC (trBC (var 0))) [t, hist evalStep t] =ₒ t1) := by
    orw [ev_fstC hl, ev_trBC hl, hBt, fst_pair]
  have hft2 : Thm env Γ (ev (fstC (sndC (trBC (var 0)))) [t, hist evalStep t] =ₒ t2) := by
    orw [ev_fstC hl, ev_sndC hl, ev_trBC hl, hBt, snd_pair, fst_pair]
  have hft3 : Thm env Γ (ev (sndC (sndC (trBC (var 0)))) [t, hist evalStep t] =ₒ t3) := by
    orw [ev_sndC hl, ev_sndC hl, ev_trBC hl, hBt, snd_pair, snd_pair]
  have hlt1 : Thm env Γ (ev (fstC (trBC (var 0))) [t, hist evalStep t] <ₒ t) := by orw [hft1]; exact ht1_lt
  have hlt2 : Thm env Γ (ev (fstC (sndC (trBC (var 0)))) [t, hist evalStep t] <ₒ t) := by orw [hft2]; exact ht2_lt
  have hlt3 : Thm env Γ (ev (sndC (sndC (trBC (var 0)))) [t, hist evalStep t] <ₒ t) := by orw [hft3]; exact ht3_lt
  refine ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
    ev_andz_zero rfl hl ?_ <|
    ev_andz_zero rfl hl ?_ <|
    ev_andz_zero rfl hl ?_ <|
    ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
    ev_andz_zero rfl hl ((ev_isRec3C_iff hl).2 ?_) <|
    ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) ?_
  · orw [ev_modC hl, ← mod_eq, ev_trEC hl, hEt]; exact he_mod
  · orw [ev_histAt_eval ht hlt1, hft1]; exact hchk1
  · orw [ev_histAt_eval ht hlt2, hft2]; exact hchk2
  · orw [ev_histAt_eval ht hlt3, hft3]; exact hchk3
  · orw [ev_trEC hl, hft1, hE1, ev_fstC hl, ev_divC hl, ← div_eq, ev_trEC hl, hEt, he_fst]
  · orw [ev_trVC hl, hft1, hV1]; exact hr
  · orw [ev_trEC hl, hft2, hE2, ev_sndC hl, ev_divC hl, ← div_eq, ev_trEC hl, hEt, he_snd]
  · have hvn0 : Thm env Γ (ev (eqz (trVC (fstC (sndC (trBC (var 0))))) (numC zeroCode))
        [t, hist evalStep t] =ₒ zero) := by
      refine ev_eqz_of_eq hl ?_
      rw [ev_numC_ctx]
      orw [ev_trVC hl, hft2, hV2]
    orw [ev_ifz_zero rfl hl hvn0]
    refine ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) (ev_eqz_of_eq hl ?_)
    · orw [ev_trEC hl, hft3, hE3, ev_sndC hl, ev_divC hl, ← div_eq, ev_fstC hl, ev_divC hl, ← div_eq,
        ev_trVC hl, hft1, hV1]
    · orw [ev_trVC hl, hft3, hV3, ev_trVC hl, hVt]

/-- Tag 6 (`app_rec_step`, zero branch). -/
theorem EvalT_app_rec_zero {f a vf v : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hvf : Tm env Γ vf) (hv : Tm env Γ v)
    (h1 : Thm env Γ (EvalT f vf)) (hr : Thm env Γ (IsRec3T vf))
    (h2 : Thm env Γ (EvalT a (numT zeroCode)))
    (h3 : Thm env Γ (EvalT (snd (Obj.div 7 (fst (Obj.div 7 vf)))) v)) :
    Thm env Γ (EvalT (appT f a) v) := by
  refine EvalT.elim hf hvf (by otype) h1 fun Δ1 t1 ht1 hchk1 hE1 hV1 wk1 _ wkP1 => ?_
  rw [EvalT_liftN, appT_liftN]
  have hf1 := wk1 hf; have ha1 := wk1 ha; have hvf1 := wk1 hvf; have hv1 := wk1 hv
  have h2' : Thm env Δ1 (EvalT (a.liftN 2 0) (numT zeroCode)) := by simpa only [obj_simp] using wkP1 h2
  refine EvalT.elim ha1 (by otype) (by otype) h2' fun Δ2 t2 ht2 hchk2 hE2 hV2 wk2 _ wkP2 => ?_
  rw [EvalT_liftN, appT_liftN]
  have hf2 := wk2 hf1; have ha2 := wk2 ha1; have hvf2 := wk2 hvf1; have hv2 := wk2 hv1
  have h3' : Thm env Δ2 (EvalT (snd (Obj.div 7 (fst (Obj.div 7 ((vf.liftN 2 0).liftN 2 0))))) ((v.liftN 2 0).liftN 2 0)) := by
    simpa only [obj_simp] using wkP2 (wkP1 h3)
  refine EvalT.elim (by otype) hv2 (by otype) h3' fun Δ3 t3 ht3 hchk3 hE3 hV3 wk3 _ wkP3 => ?_
  rw [EvalT_liftN, appT_liftN]
  have hchk1' : Thm env Δ3 (evalChkT ((t1.liftN 2 0).liftN 2 0) =ₒ zero) := by
    simpa only [obj_simp] using wkP3 (wkP2 hchk1)
  have hE1' : Thm env Δ3 (trET ((t1.liftN 2 0).liftN 2 0) =ₒ ((f.liftN 2 0).liftN 2 0).liftN 2 0) := by
    simpa only [obj_simp] using wkP3 (wkP2 hE1)
  have hV1' : Thm env Δ3 (trVT ((t1.liftN 2 0).liftN 2 0) =ₒ ((vf.liftN 2 0).liftN 2 0).liftN 2 0) := by
    simpa only [obj_simp] using wkP3 (wkP2 hV1)
  have hr3 : Thm env Δ3 (IsRec3T (((vf.liftN 2 0).liftN 2 0).liftN 2 0)) := by
    simpa only [obj_simp] using wkP3 (wkP2 (wkP1 hr))
  have hchk2' : Thm env Δ3 (evalChkT (t2.liftN 2 0) =ₒ zero) := by
    simpa only [obj_simp] using wkP3 hchk2
  have hE2' : Thm env Δ3 (trET (t2.liftN 2 0) =ₒ ((a.liftN 2 0).liftN 2 0).liftN 2 0) := by
    simpa only [obj_simp] using wkP3 hE2
  have hV2' : Thm env Δ3 (trVT (t2.liftN 2 0) =ₒ numT zeroCode) := by
    simpa only [obj_simp] using wkP3 hV2
  have hE3' : Thm env Δ3 (trET t3 =ₒ snd (Obj.div 7 (fst (Obj.div 7 (((vf.liftN 2 0).liftN 2 0).liftN 2 0))))) := by
    simpa only [obj_simp] using hE3
  exact evalT_tag6_zero_of_traces (wk3 (wk2 (wk1 hf))) (wk3 (wk2 (wk1 ha))) (wk3 (wk2 (wk1 hvf)))
    (wk3 (wk2 (wk1 hv))) (wk3 (wk2 ht1)) (wk3 ht2) ht3 hchk1' hE1' hV1' hr3 hchk2' hE2' hV2'
    hchk3 hE3' hV3

/-- Trace-level helper for Tag 6 (`app_rec_step`, succ branch). -/
private theorem evalT_tag6_succ_of_traces {f a vf k v t1 t2 t3 : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hvf : Tm env Γ vf) (hk : Tm env Γ k) (hv : Tm env Γ v)
    (ht1 : Tm env Γ t1) (ht2 : Tm env Γ t2) (ht3 : Tm env Γ t3)
    (hchk1 : Thm env Γ (evalChkT t1 =ₒ zero))
    (hE1 : Thm env Γ (trET t1 =ₒ f)) (hV1 : Thm env Γ (trVT t1 =ₒ vf))
    (hr : Thm env Γ (IsRec3T vf))
    (hchk2 : Thm env Γ (evalChkT t2 =ₒ zero))
    (hE2 : Thm env Γ (trET t2 =ₒ a)) (hV2 : Thm env Γ (trVT t2 =ₒ appT (numT succCode) k))
    (hchk3 : Thm env Γ (evalChkT t3 =ₒ zero))
    (hE3 : Thm env Γ (trET t3 =ₒ appT (appT (snd (Obj.div 7 vf)) k) (appT vf k)))
    (hV3 : Thm env Γ (trVT t3 =ₒ v)) :
    Thm env Γ (EvalT (appT f a) v) := by
  let e := appT f a
  let bd := pair t1 (pair t2 t3)
  let t := tagT 7 6 (pair (pair e v) bd)
  have ht : Tm env Γ t := by otype
  obtain ⟨hmodt, _, hEt, hVt, hBt⟩ := tr_tag_eq (k := 6) (by decide) (by otype : Tm env Γ e) hv (by otype : Tm env Γ bd)
  obtain ⟨he_mod, he_fst, he_snd⟩ := appT_mod_div hf ha
  obtain ⟨hsk_mod, hsk_fst, hsk_snd⟩ := appT_mod_div (by otype : Tm env Γ (numT succCode)) hk
  have hbd_lt : Thm env Γ (trBT t <ₒ t) := trBT_lt_of_mod_pos (by decide) ht hmodt
  have ht1_lt : Thm env Γ (t1 <ₒ t) :=
    lt_of_le_of_lt ht1 (by otype) ht (by orw [hBt]; exact le_pair_left ht1 (by otype)) hbd_lt
  have hp23_lt : Thm env Γ (pair t2 t3 <ₒ t) :=
    lt_of_le_of_lt (by otype) (by otype) ht (by orw [hBt]; exact le_pair_right ht1 (by otype)) hbd_lt
  have ht2_lt : Thm env Γ (t2 <ₒ t) :=
    lt_of_le_of_lt ht2 (by otype) ht (le_pair_left ht2 ht3) hp23_lt
  have ht3_lt : Thm env Γ (t3 <ₒ t) :=
    lt_of_le_of_lt ht3 (by otype) ht (le_pair_right ht2 ht3) hp23_lt
  refine EvalT.intro (by otype) hv ht ?_ hEt hVt
  orw [evalChkT_unfold ht, ev_evalStep_tag (k := 6) (by decide) ht (by otype) hmodt]
  simp only [evalRuleOf, evalRule6]
  have hl : Tms env Γ [t, hist evalStep t] := by otype
  have hft1 : Thm env Γ (ev (fstC (trBC (var 0))) [t, hist evalStep t] =ₒ t1) := by
    orw [ev_fstC hl, ev_trBC hl, hBt, fst_pair]
  have hft2 : Thm env Γ (ev (fstC (sndC (trBC (var 0)))) [t, hist evalStep t] =ₒ t2) := by
    orw [ev_fstC hl, ev_sndC hl, ev_trBC hl, hBt, snd_pair, fst_pair]
  have hft3 : Thm env Γ (ev (sndC (sndC (trBC (var 0)))) [t, hist evalStep t] =ₒ t3) := by
    orw [ev_sndC hl, ev_sndC hl, ev_trBC hl, hBt, snd_pair, snd_pair]
  have hlt1 : Thm env Γ (ev (fstC (trBC (var 0))) [t, hist evalStep t] <ₒ t) := by orw [hft1]; exact ht1_lt
  have hlt2 : Thm env Γ (ev (fstC (sndC (trBC (var 0)))) [t, hist evalStep t] <ₒ t) := by orw [hft2]; exact ht2_lt
  have hlt3 : Thm env Γ (ev (sndC (sndC (trBC (var 0)))) [t, hist evalStep t] <ₒ t) := by orw [hft3]; exact ht3_lt
  refine ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
    ev_andz_zero rfl hl ?_ <|
    ev_andz_zero rfl hl ?_ <|
    ev_andz_zero rfl hl ?_ <|
    ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
    ev_andz_zero rfl hl ((ev_isRec3C_iff hl).2 ?_) <|
    ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) ?_
  · orw [ev_modC hl, ← mod_eq, ev_trEC hl, hEt]; exact he_mod
  · orw [ev_histAt_eval ht hlt1, hft1]; exact hchk1
  · orw [ev_histAt_eval ht hlt2, hft2]; exact hchk2
  · orw [ev_histAt_eval ht hlt3, hft3]; exact hchk3
  · orw [ev_trEC hl, hft1, hE1, ev_fstC hl, ev_divC hl, ← div_eq, ev_trEC hl, hEt, he_fst]
  · orw [ev_trVC hl, hft1, hV1]; exact hr
  · orw [ev_trEC hl, hft2, hE2, ev_sndC hl, ev_divC hl, ← div_eq, ev_trEC hl, hEt, he_snd]
  · have hne0 : Thm env Γ (neg (ev (eqz (trVC (fstC (sndC (trBC (var 0))))) (numC zeroCode))
        [t, hist evalStep t] =ₒ zero)) := by
      refine ev_eqz_ne_of_ne hl ?_
      rw [ev_numC_ctx]
      orw [ev_trVC hl, hft2, hV2]
      exact appT_ne_zeroCode (by otype) hk
    refine Thm.trans (by otype) (by otype) Obj.zeroTy (ev_ifz_of_ne_zero hl hne0) ?_
    refine ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
      ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
      ev_andz_zero rfl hl (ev_eqz_of_eq hl ?_) <|
      ev_eqz_of_eq hl ?_
    · orw [ev_modC hl, ← mod_eq, ev_trVC hl, hft2, hV2]; exact hsk_mod
    · rw [ev_numC_ctx]; orw [ev_fstC hl, ev_divC hl, ← div_eq, ev_trVC hl, hft2, hV2]; exact hsk_fst
    · have hvf_ev : Thm env Γ (ev (trVC (fstC (trBC (var 0)))) [t, hist evalStep t] =ₒ vf) := by
        orw [ev_trVC hl, hft1, hV1]
      have hs_ev : Thm env Γ (ev (sndC (divC 7 (trVC (fstC (trBC (var 0)))))) [t, hist evalStep t] =ₒ
          snd (Obj.div 7 vf)) := by
        orw [ev_sndC hl, ev_divC hl, ← div_eq, hvf_ev]
      have hk_ev : Thm env Γ (ev (sndC (divC 7 (trVC (fstC (sndC (trBC (var 0))))))) [t, hist evalStep t] =ₒ k) := by
        orw [ev_sndC hl, ev_divC hl, ← div_eq, ev_trVC hl, hft2, hV2, hsk_snd]
      have hlhs : Thm env Γ (ev (trEC (sndC (sndC (trBC (var 0))))) [t, hist evalStep t] =ₒ
          appT (appT (snd (Obj.div 7 vf)) k) (appT vf k)) := by
        orw [ev_trEC hl, hft3, hE3]
      have hrhs1 : Thm env Γ (ev (appPR (sndC (divC 7 (trVC (fstC (trBC (var 0))))))
            (sndC (divC 7 (trVC (fstC (sndC (trBC (var 0)))))))) [t, hist evalStep t] =ₒ
          appT (snd (Obj.div 7 vf)) k) := by
        refine Thm.trans (evTy hl) (appTTy (evTy hl) (evTy hl)) (by otype) (ev_appPR hl) ?_
        exact appT_congr (evTy hl) (by otype) (evTy hl) hk hs_ev hk_ev
      have hrhs2 : Thm env Γ (ev (appPR (trVC (fstC (trBC (var 0))))
            (sndC (divC 7 (trVC (fstC (sndC (trBC (var 0)))))))) [t, hist evalStep t] =ₒ
          appT vf k) := by
        refine Thm.trans (evTy hl) (appTTy (evTy hl) (evTy hl)) (by otype) (ev_appPR hl) ?_
        exact appT_congr (evTy hl) hvf (evTy hl) hk hvf_ev hk_ev
      have hrhs : Thm env Γ (ev (appPR (appPR (sndC (divC 7 (trVC (fstC (trBC (var 0))))))
            (sndC (divC 7 (trVC (fstC (sndC (trBC (var 0))))))))
          (appPR (trVC (fstC (trBC (var 0)))) (sndC (divC 7 (trVC (fstC (sndC (trBC (var 0)))))))))
          [t, hist evalStep t] =ₒ appT (appT (snd (Obj.div 7 vf)) k) (appT vf k)) := by
        refine Thm.trans (evTy hl) (appTTy (evTy hl) (evTy hl)) (by otype) (ev_appPR hl) ?_
        exact appT_congr (evTy hl) (by otype) (evTy hl) (by otype) hrhs1 hrhs2
      exact Thm.trans (evTy hl) (by otype) (evTy hl) hlhs (Thm.symm (evTy hl) (by otype) hrhs)
    · orw [ev_trVC hl, hft3, hV3, ev_trVC hl, hVt]

/-- Tag 6 (`app_rec_step`, succ branch). -/
theorem EvalT_app_rec_succ {f a vf k v : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hvf : Tm env Γ vf) (hk : Tm env Γ k) (hv : Tm env Γ v)
    (h1 : Thm env Γ (EvalT f vf)) (hr : Thm env Γ (IsRec3T vf))
    (h2 : Thm env Γ (EvalT a (appT (numT succCode) k)))
    (h3 : Thm env Γ (EvalT (appT (appT (snd (Obj.div 7 vf)) k) (appT vf k)) v)) :
    Thm env Γ (EvalT (appT f a) v) := by
  refine EvalT.elim hf hvf (by otype) h1 fun Δ1 t1 ht1 hchk1 hE1 hV1 wk1 _ wkP1 => ?_
  rw [EvalT_liftN, appT_liftN]
  have hf1 := wk1 hf; have ha1 := wk1 ha; have hvf1 := wk1 hvf; have hk1 := wk1 hk; have hv1 := wk1 hv
  have h2' : Thm env Δ1 (EvalT (a.liftN 2 0) (appT (numT succCode) (k.liftN 2 0))) := by
    simpa only [obj_simp] using wkP1 h2
  refine EvalT.elim ha1 (by otype) (by otype) h2' fun Δ2 t2 ht2 hchk2 hE2 hV2 wk2 _ wkP2 => ?_
  rw [EvalT_liftN, appT_liftN]
  have hf2 := wk2 hf1; have ha2 := wk2 ha1; have hvf2 := wk2 hvf1; have hk2 := wk2 hk1; have hv2 := wk2 hv1
  have h3' : Thm env Δ2 (EvalT (appT (appT (snd (Obj.div 7 ((vf.liftN 2 0).liftN 2 0))) ((k.liftN 2 0).liftN 2 0))
      (appT ((vf.liftN 2 0).liftN 2 0) ((k.liftN 2 0).liftN 2 0))) ((v.liftN 2 0).liftN 2 0)) := by
    simpa only [obj_simp] using wkP2 (wkP1 h3)
  refine EvalT.elim (by otype) hv2 (by otype) h3' fun Δ3 t3 ht3 hchk3 hE3 hV3 wk3 _ wkP3 => ?_
  rw [EvalT_liftN, appT_liftN]
  have hchk1' : Thm env Δ3 (evalChkT ((t1.liftN 2 0).liftN 2 0) =ₒ zero) := by
    simpa only [obj_simp] using wkP3 (wkP2 hchk1)
  have hE1' : Thm env Δ3 (trET ((t1.liftN 2 0).liftN 2 0) =ₒ ((f.liftN 2 0).liftN 2 0).liftN 2 0) := by
    simpa only [obj_simp] using wkP3 (wkP2 hE1)
  have hV1' : Thm env Δ3 (trVT ((t1.liftN 2 0).liftN 2 0) =ₒ ((vf.liftN 2 0).liftN 2 0).liftN 2 0) := by
    simpa only [obj_simp] using wkP3 (wkP2 hV1)
  have hr3 : Thm env Δ3 (IsRec3T (((vf.liftN 2 0).liftN 2 0).liftN 2 0)) := by
    simpa only [obj_simp] using wkP3 (wkP2 (wkP1 hr))
  have hchk2' : Thm env Δ3 (evalChkT (t2.liftN 2 0) =ₒ zero) := by
    simpa only [obj_simp] using wkP3 hchk2
  have hE2' : Thm env Δ3 (trET (t2.liftN 2 0) =ₒ ((a.liftN 2 0).liftN 2 0).liftN 2 0) := by
    simpa only [obj_simp] using wkP3 hE2
  have hV2' : Thm env Δ3 (trVT (t2.liftN 2 0) =ₒ appT (numT succCode) (((k.liftN 2 0).liftN 2 0).liftN 2 0)) := by
    simpa only [obj_simp] using wkP3 hV2
  have hE3' : Thm env Δ3 (trET t3 =ₒ appT (appT (snd (Obj.div 7 (((vf.liftN 2 0).liftN 2 0).liftN 2 0)))
      (((k.liftN 2 0).liftN 2 0).liftN 2 0)) (appT (((vf.liftN 2 0).liftN 2 0).liftN 2 0) (((k.liftN 2 0).liftN 2 0).liftN 2 0))) := by
    simpa only [obj_simp] using hE3
  exact evalT_tag6_succ_of_traces (wk3 (wk2 (wk1 hf))) (wk3 (wk2 (wk1 ha))) (wk3 (wk2 (wk1 hvf)))
    (wk3 (wk2 (wk1 hk))) (wk3 (wk2 (wk1 hv))) (wk3 (wk2 ht1)) (wk3 ht2) ht3 hchk1' hE1' hV1'
    hr3 hchk2' hE2' hV2' hchk3 hE3' hV3

/-! ### Concrete values (`zero`, `succ`, `one`, `lam`, `Nat.rec`) -/

theorem EvalT_zero : Thm env Γ (EvalT (numT zeroCode) (numT zeroCode)) :=
  EvalT_val (by otype) (by
    ointro h
    exact (lit_ne_lit (a := 2) (b := 3) (by decide)).mp (by orw [← mod7_zeroCode]; exact h))

theorem EvalT_succCode : Thm env Γ (EvalT (numT succCode) (numT succCode)) :=
  EvalT_val (by otype) (by
    ointro h
    exact (lit_ne_lit (a := 2) (b := 3) (by decide)).mp (by orw [← mod7_succCode]; exact h))

theorem EvalT_succ_app {a : VExpr} (ha : Tm env Γ a) :
    Thm env Γ (EvalT (appT (numT succCode) a) (appT (numT succCode) a)) :=
  EvalT_app_succ (by otype) ha EvalT_succCode

theorem EvalT_one : Thm env Γ (EvalT (numT oneCode) (numT oneCode)) := by
  orw [oneCode_eq]
  exact EvalT_succ_app (by otype)

theorem EvalT_lam {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) :
    Thm env Γ (EvalT (lamT D b) (lamT D b)) := by
  obtain ⟨hmod, _, _⟩ := lamT_mod_div hD hb
  exact EvalT_val (by otype) (by
    ointro h; olift hmod
    exact (lit_ne_lit (a := 4) (b := 3) (by decide)).mp (by orw [← hmod]; exact h))

theorem IsRec0T_recCode {ls : VExpr} (hls : Tm env Γ ls) :
    Thm env Γ (IsRec0T (recCode ls)) := by
  have hmod : Thm env Γ (Obj.mod 7 (recCode ls) =ₒ lit 2) :=
    mod_tag (by decide) (by otype) (litTy 2) (lit_lt (by decide))
  have hdiv : Thm env Γ (Obj.div 7 (recCode ls) =ₒ pair (numT recNameCode) ls) :=
    div_tag (by decide) (by otype) (litTy 2) (lit_lt (by decide))
  exact Thm.conjI (by otype) (by otype) hmod (by orw [hdiv, fst_pair])

theorem EvalT_rec0 {ls : VExpr} (hls : Tm env Γ ls) :
    Thm env Γ (EvalT (recCode ls) (recCode ls)) := by
  have hr := IsRec0T_recCode hls
  have hmod := Thm.conjE1 (by otype) (by otype) hr
  exact EvalT_val (by otype) (by
    ointro h; olift hmod
    exact (lit_ne_lit (a := 2) (b := 3) (by decide)).mp (by orw [← hmod]; exact h))

theorem EvalT_rec1 {ls m : VExpr} (hls : Tm env Γ ls) (hm : Tm env Γ m) :
    Thm env Γ (EvalT (appT (recCode ls) m) (appT (recCode ls) m)) :=
  EvalT_app_rec1 (by otype) hm (by otype) (EvalT_rec0 hls) (IsRec0T_recCode hls)

theorem IsRec1T_rec1 {ls m : VExpr} (hls : Tm env Γ ls) (hm : Tm env Γ m) :
    Thm env Γ (IsRec1T (appT (recCode ls) m)) := by
  obtain ⟨hmod, hfst, _⟩ := appT_mod_div (by otype : Tm env Γ (recCode ls)) hm
  exact Thm.conjI (by otype) (by otype) hmod (by orw [hfst]; exact IsRec0T_recCode hls)

theorem EvalT_rec2 {ls m z : VExpr} (hls : Tm env Γ ls) (hm : Tm env Γ m) (hz : Tm env Γ z) :
    Thm env Γ (EvalT (appT (appT (recCode ls) m) z) (appT (appT (recCode ls) m) z)) :=
  EvalT_app_rec2 (by otype) hz (by otype) (EvalT_rec1 hls hm) (IsRec1T_rec1 hls hm)

theorem IsRec2T_rec2 {ls m z : VExpr} (hls : Tm env Γ ls) (hm : Tm env Γ m) (hz : Tm env Γ z) :
    Thm env Γ (IsRec2T (appT (appT (recCode ls) m) z)) := by
  obtain ⟨hmod, hfst, _⟩ := appT_mod_div (by otype : Tm env Γ (appT (recCode ls) m)) hz
  exact Thm.conjI (by otype) (by otype) hmod (by orw [hfst]; exact IsRec1T_rec1 hls hm)

theorem EvalT_rec3 {ls m z s : VExpr}
    (hls : Tm env Γ ls) (hm : Tm env Γ m) (hz : Tm env Γ z) (hs : Tm env Γ s) :
    Thm env Γ (EvalT (appT (appT (appT (recCode ls) m) z) s)
      (appT (appT (appT (recCode ls) m) z) s)) :=
  EvalT_app_rec3 (by otype) hs (by otype) (EvalT_rec2 hls hm hz) (IsRec2T_rec2 hls hm hz)

theorem IsRec3T_rec3 {ls m z s : VExpr}
    (hls : Tm env Γ ls) (hm : Tm env Γ m) (hz : Tm env Γ z) (hs : Tm env Γ s) :
    Thm env Γ (IsRec3T (appT (appT (appT (recCode ls) m) z) s)) := by
  obtain ⟨hmod, hfst, _⟩ := appT_mod_div (by otype : Tm env Γ (appT (appT (recCode ls) m) z)) hs
  exact Thm.conjI (by otype) (by otype) hmod (by orw [hfst]; exact IsRec2T_rec2 hls hm hz)

end EvalTheory

end Incomplete.EvalPR
