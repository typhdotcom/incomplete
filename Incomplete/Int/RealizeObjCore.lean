module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.Realize
public import Incomplete.Int.FriedmanSoundCore

/-!
# Object-level Kleene realizability primitives (`RealizeObjCore`)

Defines the core object-level syntactic primitives inside any `ObjEnv env` (in particular
`bounded natEnv`) needed for the internalized 1-track Kleene realizability compiler:

- **Term/level constructors and closed codes**: `bvarE`, `sortE`, `constE`, `appE`, `lamE`,
  `piE`, `projE`, `imaxLT`, `allE`, `impE`, `predTyCode`, `relTyCode`, `truePredCode`,
  `rzNatCode`, `natCode`, `param0Code`, `lvl1Code`, `lvlImax11Code`;
- **Template-encoded `EvT` and `appTT`**: 1-line `instT`-template encodings of `Realize.Ev` and
  `EvalPR.appT` with exact `numT` agreement and `liftT`/`instT` commutation laws;
- **Encoded expression-list primitives**: `nthExprT`, `nthBvarT`, `liftListT`, `instListT` with
  unconditional lookup and `liftT`/`instT` commutation;
- **Level-0 parameter instantiation**: `instL1LvlT`, `instL1LsT`, `instL1T` (substituting
  `.param 0 ↦ v`), with `liftT`/`instT` commutation and exact action on `recConstT`/`recTyT`/
  `iotaZero*`/`iotaSucc*`;
- **Untyped parallel code substitution**: `subCT e σ sh` with all 5 unconditional de Bruijn
  parallel-substitution laws (`subCT_empty`, `liftT1_subCT`, `instT0_subCT_ext`,
  `subCT_lift1`, `subCT_inst0`);
- **`isLargeT e γ` and `rzTyOfT A K`**: object-level large-type classifier (`0` = small,
  `1` = large) and Case-3 `rz` target-type builder.
-/

@[expose] public section

namespace Incomplete.RealizeObj
open Lean4Lean
open Obj hiding tlL appT appT_liftN appT_inst
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct FriedmanObj FriedmanSound Realize

/-! ### Part 1: Expression/level constructors, closed codes, and `EvT` / `appTT` -/

def bvarE (i : VExpr) : VExpr := tagT 7 0 i
def sortE (u : VExpr) : VExpr := tagT 7 1 u
def constE (c ls : VExpr) : VExpr := tagT 7 2 (pair c ls)
def appE (f a : VExpr) : VExpr := tagT 7 3 (pair f a)
def lamE (D b : VExpr) : VExpr := tagT 7 4 (pair D b)
def piE (D B : VExpr) : VExpr := tagT 7 5 (pair D B)
def projE (s i e : VExpr) : VExpr := tagT 7 6 (pair s (pair i e))
def imaxLT (u v : VExpr) : VExpr := tagT 4 3 (pair u v)

def natCode : VExpr := numT (encExpr nat)
def predTyCode : VExpr := numT (encExpr predTy)
def relTyCode : VExpr := numT (encExpr relTy)
def truePredCode : VExpr := numT (encExpr truePred)
def rzNatCode : VExpr := numT (encExpr rzNat)
def param0Code : VExpr := lit 4
def lvl1Code : VExpr := lit 1
def lvlImax11Code : VExpr := numT (encLevel (.imax (.succ .zero) (.succ .zero)))

def allE (P : VExpr) : VExpr := piE natCode P
def impE (P Q : VExpr) : VExpr := piE P (liftT (lit 1) Q zero)

/-- Closed template encoding `Ev (.bvar 1) (.bvar 0)` (2 free variables: `P` at 1, `e` at 0). -/
noncomputable def evTmplCode : VExpr := numT (encExpr (Ev (.bvar 1) (.bvar 0)))

/-- Closed template encoding `EvalPR.appT (.bvar 1) (.bvar 0)` (2 free variables: `a` at 1, `b` at 0). -/
noncomputable def appTTmplCode : VExpr := numT (encExpr (EvalPR.appT (.bvar 1) (.bvar 0)))

/-- Object-level encoded `Ev P e` via 2-hole `instT` template. -/
noncomputable def EvT (P e : VExpr) : VExpr :=
  instT (instT evTmplCode P (lit 1)) e zero

/-- Object-level encoded `EvalPR.appT a b` via 2-hole `instT` template. -/
noncomputable def appTT (a b : VExpr) : VExpr :=
  instT (instT appTTmplCode a (lit 1)) b zero

section BasicSimp
variable {n k : Nat} {i u c ls f a D b B s e v P Q x : VExpr}

@[obj_simp] theorem bvarE_liftN : (bvarE i).liftN n k = bvarE (i.liftN n k) := by
  simp only [bvarE, tagT, add_liftN, mul_liftN, lit_liftN]
@[obj_simp] theorem bvarE_inst : (bvarE i).inst x k = bvarE (i.inst x k) := by
  simp only [bvarE, tagT, add_inst, mul_inst, lit_inst]
@[obj_simp] theorem sortE_liftN : (sortE u).liftN n k = sortE (u.liftN n k) := by simp only [sortE, obj_simp]
@[obj_simp] theorem sortE_inst : (sortE u).inst x k = sortE (u.inst x k) := by simp only [sortE, obj_simp]
@[obj_simp] theorem constE_liftN : (constE c ls).liftN n k = constE (c.liftN n k) (ls.liftN n k) := by simp only [constE, obj_simp]
@[obj_simp] theorem constE_inst : (constE c ls).inst x k = constE (c.inst x k) (ls.inst x k) := by simp only [constE, obj_simp]
@[obj_simp] theorem appE_liftN : (appE f a).liftN n k = appE (f.liftN n k) (a.liftN n k) := by simp only [appE, obj_simp]
@[obj_simp] theorem appE_inst : (appE f a).inst x k = appE (f.inst x k) (a.inst x k) := by simp only [appE, obj_simp]
@[obj_simp] theorem lamE_liftN : (lamE D b).liftN n k = lamE (D.liftN n k) (b.liftN n k) := by simp only [lamE, obj_simp]
@[obj_simp] theorem lamE_inst : (lamE D b).inst x k = lamE (D.inst x k) (b.inst x k) := by simp only [lamE, obj_simp]
@[obj_simp] theorem piE_liftN : (piE D B).liftN n k = piE (D.liftN n k) (B.liftN n k) := by simp only [piE, obj_simp]
@[obj_simp] theorem piE_inst : (piE D B).inst x k = piE (D.inst x k) (B.inst x k) := by simp only [piE, obj_simp]
@[obj_simp] theorem projE_liftN : (projE s i e).liftN n k = projE (s.liftN n k) (i.liftN n k) (e.liftN n k) := by simp only [projE, obj_simp]
@[obj_simp] theorem projE_inst : (projE s i e).inst x k = projE (s.inst x k) (i.inst x k) (e.inst x k) := by simp only [projE, obj_simp]
@[obj_simp] theorem imaxLT_liftN : (imaxLT u v).liftN n k = imaxLT (u.liftN n k) (v.liftN n k) := by simp only [imaxLT, obj_simp]
@[obj_simp] theorem imaxLT_inst : (imaxLT u v).inst x k = imaxLT (u.inst x k) (v.inst x k) := by simp only [imaxLT, obj_simp]

@[obj_simp] theorem natCode_liftN : natCode.liftN n k = natCode := numT_liftN _
@[obj_simp] theorem natCode_inst : natCode.inst x k = natCode := numT_inst _
@[obj_simp] theorem predTyCode_liftN : predTyCode.liftN n k = predTyCode := numT_liftN _
@[obj_simp] theorem predTyCode_inst : predTyCode.inst x k = predTyCode := numT_inst _
@[obj_simp] theorem relTyCode_liftN : relTyCode.liftN n k = relTyCode := numT_liftN _
@[obj_simp] theorem relTyCode_inst : relTyCode.inst x k = relTyCode := numT_inst _
@[obj_simp] theorem truePredCode_liftN : truePredCode.liftN n k = truePredCode := numT_liftN _
@[obj_simp] theorem truePredCode_inst : truePredCode.inst x k = truePredCode := numT_inst _
@[obj_simp] theorem rzNatCode_liftN : rzNatCode.liftN n k = rzNatCode := numT_liftN _
@[obj_simp] theorem rzNatCode_inst : rzNatCode.inst x k = rzNatCode := numT_inst _
@[obj_simp] theorem param0Code_liftN : param0Code.liftN n k = param0Code := lit_liftN _
@[obj_simp] theorem param0Code_inst : param0Code.inst x k = param0Code := lit_inst _
@[obj_simp] theorem lvl1Code_liftN : lvl1Code.liftN n k = lvl1Code := lit_liftN _
@[obj_simp] theorem lvl1Code_inst : lvl1Code.inst x k = lvl1Code := lit_inst _
@[obj_simp] theorem lvlImax11Code_liftN : lvlImax11Code.liftN n k = lvlImax11Code := numT_liftN _
@[obj_simp] theorem lvlImax11Code_inst : lvlImax11Code.inst x k = lvlImax11Code := numT_inst _

@[obj_simp] theorem allE_liftN : (allE P).liftN n k = allE (P.liftN n k) := by simp only [allE, obj_simp]
@[obj_simp] theorem allE_inst : (allE P).inst x k = allE (P.inst x k) := by simp only [allE, obj_simp]
@[obj_simp] theorem impE_liftN : (impE P Q).liftN n k = impE (P.liftN n k) (Q.liftN n k) := by simp only [impE, obj_simp]
@[obj_simp] theorem impE_inst : (impE P Q).inst x k = impE (P.inst x k) (Q.inst x k) := by simp only [impE, obj_simp]

@[obj_simp] theorem evTmplCode_liftN : evTmplCode.liftN n k = evTmplCode := numT_liftN _
@[obj_simp] theorem evTmplCode_inst : evTmplCode.inst x k = evTmplCode := numT_inst _
@[obj_simp] theorem appTTmplCode_liftN : appTTmplCode.liftN n k = appTTmplCode := numT_liftN _
@[obj_simp] theorem appTTmplCode_inst : appTTmplCode.inst x k = appTTmplCode := numT_inst _
@[obj_simp] theorem EvT_liftN : (EvT P e).liftN n k = EvT (P.liftN n k) (e.liftN n k) := by simp only [EvT, obj_simp]
@[obj_simp] theorem EvT_inst : (EvT P e).inst x k = EvT (P.inst x k) (e.inst x k) := by simp only [EvT, obj_simp]
@[obj_simp] theorem appTT_liftN : (appTT a b).liftN n k = appTT (a.liftN n k) (b.liftN n k) := by simp only [appTT, obj_simp]
@[obj_simp] theorem appTT_inst : (appTT a b).inst x k = appTT (a.inst x k) (b.inst x k) := by simp only [appTT, obj_simp]

theorem fst_inst' {a x : VExpr} {k : Nat} : (fst a).inst x k = fst (a.inst x k) := by
  simp only [fst, app2_inst, fn_inst, zero_inst]
theorem snd_inst' {a x : VExpr} {k : Nat} : (snd a).inst x k = snd (a.inst x k) := by
  simp only [snd, app2_inst, fn_inst, zero_inst]
theorem div_inst' {m : Nat} {a x : VExpr} {k : Nat} : (div m a).inst x k = div m (a.inst x k) := by
  simp only [div, app2_inst, fn_inst, zero_inst]
theorem mod_inst' {m : Nat} {a x : VExpr} {k : Nat} : (mod m a).inst x k = mod m (a.inst x k) := by
  simp only [mod, app2_inst, fn_inst, zero_inst]

end BasicSimp

section BasicTy
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem bvarETy {i : VExpr} (hi : Tm env Γ i) : Tm env Γ (bvarE i) := by unfold bvarE; otype
theorem sortETy {u : VExpr} (hu : Tm env Γ u) : Tm env Γ (sortE u) := by unfold sortE; otype
theorem constETy {c ls : VExpr} (hc : Tm env Γ c) (hls : Tm env Γ ls) : Tm env Γ (constE c ls) := by unfold constE; otype
theorem appETy {f a : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) : Tm env Γ (appE f a) := by unfold appE; otype
theorem lamETy {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) : Tm env Γ (lamE D b) := by unfold lamE; otype
theorem piETy {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) : Tm env Γ (piE D B) := by unfold piE; otype
theorem projETy {s i e : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) : Tm env Γ (projE s i e) := by unfold projE; otype
theorem imaxLTTy {u v : VExpr} (hu : Tm env Γ u) (hv : Tm env Γ v) : Tm env Γ (imaxLT u v) := by unfold imaxLT; otype
theorem natCodeTy : Tm env Γ natCode := by unfold natCode; otype
theorem predTyCodeTy : Tm env Γ predTyCode := by unfold predTyCode; otype
theorem relTyCodeTy : Tm env Γ relTyCode := by unfold relTyCode; otype
theorem truePredCodeTy : Tm env Γ truePredCode := by unfold truePredCode; otype
theorem rzNatCodeTy : Tm env Γ rzNatCode := by unfold rzNatCode; otype
theorem param0CodeTy : Tm env Γ param0Code := by unfold param0Code; otype
theorem lvl1CodeTy : Tm env Γ lvl1Code := by unfold lvl1Code; otype
theorem lvlImax11CodeTy : Tm env Γ lvlImax11Code := by unfold lvlImax11Code; otype
theorem allETy {P : VExpr} (hP : Tm env Γ P) : Tm env Γ (allE P) := piETy natCodeTy hP
theorem impETy {P Q : VExpr} (hP : Tm env Γ P) (hQ : Tm env Γ Q) : Tm env Γ (impE P Q) := piETy hP (by otype)
theorem evTmplCodeTy : Tm env Γ evTmplCode := by unfold evTmplCode; otype
theorem appTTmplCodeTy : Tm env Γ appTTmplCode := by unfold appTTmplCode; otype
theorem EvTTy {P e : VExpr} (hP : Tm env Γ P) (he : Tm env Γ e) : Tm env Γ (EvT P e) := by
  unfold EvT evTmplCode; otype
theorem appTTTy {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) : Tm env Γ (appTT a b) := by
  unfold appTT appTTmplCode; otype

end BasicTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine bvarETy ?_); otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine sortETy ?_); otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine constETy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine appETy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine lamETy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine piETy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine projETy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine imaxLTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact natCodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact predTyCodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact relTyCodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact truePredCodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact rzNatCodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact param0CodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact lvl1CodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact lvlImax11CodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine allETy ?_); otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine impETy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact evTmplCodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact appTTmplCodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine EvTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine appTTTy ?_ ?_) <;> otype))

/-! ### `liftT_numT`, `instT_numT`, and `EvT` / `appTT` commutation laws -/

section TemplateLaws
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 800000

theorem liftT_numT (n k : Nat) (e : VExpr) :
    Thm env Γ (liftT (lit n) (numT (encExpr e)) (lit k) =ₒ numT (encExpr (e.liftN n k))) := by
  have h := ev_lits (env := env) (Γ := Γ) liftC [n, encExpr e, k]
  rw [liftC_computes] at h
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    liftNum, decExpr_enc] at h
  orw_ [numT_lit (encExpr e), h, ← numT_lit (encExpr (e.liftN n k))]

theorem instT_numT (k : Nat) (e a : VExpr) :
    Thm env Γ (instT (numT (encExpr e)) (numT (encExpr a)) (lit k) =ₒ numT (encExpr (e.inst a k))) := by
  have h := ev_lits (env := env) (Γ := Γ) instC [encExpr e, encExpr a, k]
  rw [instC_computes] at h
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    instNum, decExpr_enc] at h
  orw_ [numT_lit (encExpr e), numT_lit (encExpr a), h, ← numT_lit (encExpr (e.inst a k))]

theorem evTmpl_closed2 : (Ev (.bvar 1) (.bvar 0)).ClosedN 2 := by
  have h : (bounded natEnv).HasType [] (.lam predTy (.lam nat (Ev (.bvar 1) (.bvar 0))))
      (.forallE predTy (.forallE nat (.sort .zero))) :=
    .lam predTyTy (.lam Obj.natT (EvTy (.bvar (.succ .zero)) (.bvar .zero)))
  exact (Typing.HasType.closedN h).1.2.2

theorem appTTmpl_closed2 : (EvalPR.appT (.bvar 1) (.bvar 0)).ClosedN 2 := by
  have h : (bounded natEnv).HasType [] (.lam nat (.lam nat (EvalPR.appT (.bvar 1) (.bvar 0))))
      (.forallE nat (.forallE nat nat)) :=
    .lam Obj.natT (.lam Obj.natT (EvalPR.appTTy (.bvar (.succ .zero)) (.bvar .zero)))
  exact (Typing.HasType.closedN h).1.2.2

theorem instT_numT0 (e a : VExpr) :
    Thm env Γ (instT (numT (encExpr e)) (numT (encExpr a)) zero =ₒ numT (encExpr (e.inst a 0))) := by
  simpa only [lit_zero] using instT_numT (env := env) (Γ := Γ) 0 e a

theorem bvarE_eq_mul7 {i : VExpr} (hi : Tm env Γ i) :
    Thm env Γ (bvarE i =ₒ mul (lit 7) i) := by
  unfold bvarE tagT; exact add_zero (mulTy (litTy 7) hi)

theorem liftT_bvarE_lt {n i k : VExpr} (hn : Tm env Γ n) (hi : Tm env Γ i) (hk : Tm env Γ k)
    (hlt : Thm env Γ (i <ₒ k)) : Thm env Γ (liftT n (bvarE i) k =ₒ bvarE i) := by
  orw_ [bvarE_eq_mul7 hi, liftT_bvar_lt hn hi hk hlt]

theorem liftT_bvarE_ge {n i k : VExpr} (hn : Tm env Γ n) (hi : Tm env Γ i) (hk : Tm env Γ k)
    (hle : Thm env Γ (k ≤ₒ i)) : Thm env Γ (liftT n (bvarE i) k =ₒ bvarE (add n i)) := by
  orw_ [bvarE_eq_mul7 hi, bvarE_eq_mul7 (addTy hn hi), liftT_bvar_ge hn hi hk hle]

theorem instT_bvarE_lt {i a k : VExpr} (hi : Tm env Γ i) (ha : Tm env Γ a) (hk : Tm env Γ k)
    (hlt : Thm env Γ (i <ₒ k)) : Thm env Γ (instT (bvarE i) a k =ₒ bvarE i) := by
  orw_ [bvarE_eq_mul7 hi, instT_bvar_lt hi ha hk hlt]

theorem instT_bvarE_eq {a k : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (bvarE k) a k =ₒ liftT k a zero) := by
  orw_ [bvarE_eq_mul7 hk, instT_bvar_eq ha hk]

theorem instT_bvarE_gt {i a k : VExpr} (hi : Tm env Γ i) (ha : Tm env Γ a) (hk : Tm env Γ k)
    (hlt : Thm env Γ (k <ₒ i)) : Thm env Γ (instT (bvarE i) a k =ₒ bvarE (sub i (lit 1))) := by
  orw_ [bvarE_eq_mul7 hi, bvarE_eq_mul7 (subTy hi (litTy 1)), instT_bvar_gt hi ha hk hlt]

theorem EvT_numT (P e : VExpr) :
    Thm env Γ (EvT (numT (encExpr P)) (numT (encExpr e)) =ₒ numT (encExpr (Ev P e))) := by
  unfold EvT evTmplCode
  have heq : ((Ev (.bvar 1) (.bvar 0)).inst P 1).inst e 0 = Ev P e := by
    simp only [Ev_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      ite_true, ite_false, VExpr.liftN_zero, ← VExpr_lift_nr, VExpr.inst_lift]
  rw [← heq]
  orw_ [instT_numT 1 (Ev (.bvar 1) (.bvar 0)) P, instT_numT0 _ e]

theorem appTT_numT (a b : VExpr) :
    Thm env Γ (appTT (numT (encExpr a)) (numT (encExpr b)) =ₒ numT (encExpr (EvalPR.appT a b))) := by
  unfold appTT appTTmplCode
  have heq : ((EvalPR.appT (.bvar 1) (.bvar 0)).inst a 1).inst b 0 = EvalPR.appT a b := by
    simp only [EvalPR.appT_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      ite_true, ite_false, VExpr.liftN_zero, ← VExpr_lift_nr, VExpr.inst_lift]
  rw [← heq]
  orw_ [instT_numT 1 (EvalPR.appT (.bvar 1) (.bvar 0)) a, instT_numT0 _ b]

/-- Generic `liftT 1` commutation for any 2-hole `instT`-template `T` with `T.ClosedN 2`. -/
private theorem liftT1_tmpl2 {T : VExpr} (hT : T.ClosedN 2) {a b k : VExpr}
    (ha : Tm env Γ a) (hb : Tm env Γ b) (hk : Tm env Γ k) :
    Thm env Γ (liftT (lit 1) (instT (instT (numT (encExpr T)) a (lit 1)) b zero) k =ₒ
      instT (instT (numT (encExpr T)) (liftT (lit 1) a k) (lit 1)) (liftT (lit 1) b k) zero) := by
  have h1 := liftT_instT (by otype : Tm env Γ (instT (numT (encExpr T)) a (lit 1)))
    hb Obj.zeroTy hk (zero_le hk)
  have h2 := liftT_instT (by otype : Tm env Γ (numT (encExpr T)))
    ha (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk))
  have hcl : Thm env Γ (liftT (lit 1) (numT (encExpr T)) (S (S k)) =ₒ numT (encExpr T)) :=
    liftT_closed_expr T 2 hT (litTy 1) (STy (STy hk))
      (succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk)))
  orw_ [h1, sub_zero hk, h2, hcl, sub_one_succ hk]

/-- Generic `liftT m` commutation for any 2-hole `instT`-template `T` with `T.ClosedN 2`. -/
private theorem liftT_tmpl2_c {T : VExpr} (hT : T.ClosedN 2) :
    Thm env [] (∀ₒ m, ∀ₒ a, ∀ₒ b, ∀ₒ k,
      liftT m (instT (instT (numT (encExpr T)) a (lit 1)) b zero) k =ₒ
      instT (instT (numT (encExpr T)) (liftT m a k) (lit 1)) (liftT m b k) zero) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_zero_n, liftT_zero_n, liftT_zero_n]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c
    -- ctx: 0: k, 1: b, 2: a, 3: ih, 4: m
    olift_c ih
    have hih := Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0))
    onorm_c at hih
    orw_ [← liftT_liftT_absorb (by otype) (by otype) (by otype) (by otype) (le_refl (by otype)) (le_add_right (by otype) (by otype)),
      hih, liftT1_tmpl2 hT (by otype) (by otype) (by otype),
      liftT_liftT_absorb (by otype) (by otype) (by otype) (by otype) (le_refl (by otype)) (le_add_right (by otype) (by otype)),
      liftT_liftT_absorb (by otype) (by otype) (by otype) (by otype) (le_refl (by otype)) (le_add_right (by otype) (by otype))]

/-- Generic `instT` commutation for any 2-hole `instT`-template `T` with `T.ClosedN 2`. -/
private theorem instT_tmpl2 {T : VExpr} (hT : T.ClosedN 2) {a b x k : VExpr}
    (ha : Tm env Γ a) (hb : Tm env Γ b) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (instT (instT (numT (encExpr T)) a (lit 1)) b zero) x k =ₒ
      instT (instT (numT (encExpr T)) (instT a x k) (lit 1)) (instT b x k) zero) := by
  have h1 := instT_instT (by otype : Tm env Γ (instT (numT (encExpr T)) a (lit 1)))
    hb hx Obj.zeroTy hk (zero_le hk)
  have h2 := instT_instT (by otype : Tm env Γ (numT (encExpr T)))
    ha hx (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk))
  have hcl : Thm env Γ (instT (numT (encExpr T)) x (S (S k)) =ₒ numT (encExpr T)) :=
    instT_closed_expr T 2 hT hx (STy (STy hk))
      (succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk)))
  orw_ [h1, sub_zero hk, h2, hcl, sub_one_succ hk]

theorem liftT_EvT {m P e k : VExpr} (hm : Tm env Γ m) (hP : Tm env Γ P) (he : Tm env Γ e) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (EvT P e) k =ₒ EvT (liftT m P k) (liftT m e k)) := by
  have h := (liftT_tmpl2_c (env := env) evTmpl_closed2).weak0 (Γ := Γ)
  have s1 := Thm.allE h hm; onorm_c at s1
  have s2 := Thm.allE s1 hP; onorm_c at s2
  have s3 := Thm.allE s2 he; onorm_c at s3
  have s4 := Thm.allE s3 hk; onorm_c at s4
  exact s4

theorem instT_EvT {P e x k : VExpr} (hP : Tm env Γ P) (he : Tm env Γ e) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (EvT P e) x k =ₒ EvT (instT P x k) (instT e x k)) :=
  instT_tmpl2 evTmpl_closed2 hP he hx hk

theorem liftT_appTT {m a b k : VExpr} (hm : Tm env Γ m) (ha : Tm env Γ a) (hb : Tm env Γ b) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (appTT a b) k =ₒ appTT (liftT m a k) (liftT m b k)) := by
  have h := (liftT_tmpl2_c (env := env) appTTmpl_closed2).weak0 (Γ := Γ)
  have s1 := Thm.allE h hm; onorm_c at s1
  have s2 := Thm.allE s1 ha; onorm_c at s2
  have s3 := Thm.allE s2 hb; onorm_c at s3
  have s4 := Thm.allE s3 hk; onorm_c at s4
  exact s4

theorem instT_appTT {a b x k : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (appTT a b) x k =ₒ appTT (instT a x k) (instT b x k)) :=
  instT_tmpl2 appTTmpl_closed2 ha hb hx hk

theorem liftT_impE {m P Q k : VExpr} (hm : Tm env Γ m) (hP : Tm env Γ P) (hQ : Tm env Γ Q) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (impE P Q) k =ₒ impE (liftT m P k) (liftT m Q k)) := by
  unfold impE piE
  have hcomm := liftT_liftT_comm hm hQ Obj.zeroTy hk (zero_le hk)
  orw_ [liftT_forallE, ← hcomm]

theorem instT_impE {P Q x k : VExpr} (hP : Tm env Γ P) (hQ : Tm env Γ Q) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (impE P Q) x k =ₒ impE (instT P x k) (instT Q x k)) := by
  unfold impE piE
  have hlo := instT_liftT_lo hQ hx Obj.zeroTy hk (zero_le hk)
  orw_ [instT_forallE, hlo]

theorem liftT_allE {m P k : VExpr} (hm : Tm env Γ m) (hP : Tm env Γ P) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (allE P) k =ₒ allE (liftT m P (S k))) := by
  unfold allE piE natCode
  have hcl : Thm env Γ (liftT m (numT (encExpr nat)) k =ₒ numT (encExpr nat)) :=
    liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) hm hk (zero_le hk)
  orw_ [liftT_forallE, hcl]

theorem instT_allE {P x k : VExpr} (hP : Tm env Γ P) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (allE P) x k =ₒ allE (instT P x (S k))) := by
  unfold allE piE natCode
  have hcl : Thm env Γ (instT (numT (encExpr nat)) x k =ₒ numT (encExpr nat)) :=
    instT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) hx hk (zero_le hk)
  orw_ [instT_forallE, hcl]

end TemplateLaws

/-! ### Part 2: Encoded expression lists (`nthExprT`, `nthBvarT`, `liftListT`, `instListT`) -/

def nthExprStep : VExpr :=
  .lam fn2Ty (.lam nat (.lam nat (
    let i := VExpr.bvar 1
    let p := VExpr.bvar 0
    let σ := fst p
    let d := snd p
    let rc := fun a b => VExpr.app (.app (.bvar 2) a) b
    ifzT σ d (ifzT i (hdL σ) (rc (sub i (lit 1)) (pair (tlL σ) d))))))

/-- Lookup index `i` in an encoded list `σ`, returning default `d` if out of bounds. -/
def nthExprT (i σ d : VExpr) : VExpr := srecFn nthExprStep i (pair σ d)

def nthBvarStep : VExpr :=
  .lam fn2Ty (.lam nat (.lam nat (
    let i := VExpr.bvar 1
    let p := VExpr.bvar 0
    let σ := fst p
    let sh := snd p
    let rc := fun a b => VExpr.app (.app (.bvar 2) a) b
    ifzT σ (bvarE (add i sh)) (ifzT i (hdL σ) (rc (sub i (lit 1)) (pair (tlL σ) sh))))))

/-- De Bruijn parallel-substitution lookup: returns `σ[i]` if `i < len σ`, else `bvarE (i - len σ + sh)`. -/
def nthBvarT (i σ sh : VExpr) : VExpr := srecFn nthBvarStep i (pair σ sh)

def liftListStep : VExpr :=
  .lam fn2Ty (.lam nat (.lam nat (
    let σ := VExpr.bvar 1
    let p := VExpr.bvar 0
    let n := fst p
    let k := snd p
    let rc := fun a b => VExpr.app (.app (.bvar 2) a) b
    ifzT σ zero (S (pair (liftT n (hdL σ) k) (rc (tlL σ) p))))))

/-- Map `liftT n · k` across every element of an encoded expression list `σ`. -/
def liftListT (n k σ : VExpr) : VExpr := srecFn liftListStep σ (pair n k)

def instListStep : VExpr :=
  .lam fn2Ty (.lam nat (.lam nat (
    let σ := VExpr.bvar 1
    let p := VExpr.bvar 0
    let a := fst p
    let k := snd p
    let rc := fun x y => VExpr.app (.app (.bvar 2) x) y
    ifzT σ zero (S (pair (instT (hdL σ) a k) (rc (tlL σ) p))))))

/-- Map `instT · a k` across every element of an encoded expression list `σ`. -/
def instListT (a k σ : VExpr) : VExpr := srecFn instListStep σ (pair a k)

section ListSimpTy
private theorem inert_nthExprStep : Inert nthExprStep :=
  inert_of_lift1_eq (by
    simp only [nthExprStep, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, ifzT_liftN, hdL_liftN,
      tlL_liftN, lit_liftN, app2_liftN, fn_liftN, zero_liftN,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem inert_nthBvarStep : Inert nthBvarStep :=
  inert_of_lift1_eq (by
    simp only [nthBvarStep, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, ifzT_liftN, bvarE_liftN,
      add_liftN, hdL_liftN, tlL_liftN, lit_liftN, app2_liftN, fn_liftN, zero_liftN,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem inert_liftListStep : Inert liftListStep :=
  inert_of_lift1_eq (by
    simp only [liftListStep, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, ifzT_liftN, hdL_liftN,
      tlL_liftN, liftT_liftN, app2_liftN, fn_liftN, zero_liftN, S_liftN,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem inert_instListStep : Inert instListStep :=
  inert_of_lift1_eq (by
    simp only [instListStep, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, ifzT_liftN, hdL_liftN,
      tlL_liftN, instT_liftN, app2_liftN, fn_liftN, zero_liftN, S_liftN,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem nthExprT_liftN {i σ d : VExpr} {m k : Nat} :
    (nthExprT i σ d).liftN m k = nthExprT (i.liftN m k) (σ.liftN m k) (d.liftN m k) := by
  simp only [nthExprT, srecFn_liftN inert_nthExprStep, obj_simp]

@[obj_simp] theorem nthExprT_inst {i σ d x : VExpr} {k : Nat} :
    (nthExprT i σ d).inst x k = nthExprT (i.inst x k) (σ.inst x k) (d.inst x k) := by
  simp only [nthExprT, srecFn_inst inert_nthExprStep, obj_simp]

@[obj_simp] theorem nthBvarT_liftN {i σ sh : VExpr} {m k : Nat} :
    (nthBvarT i σ sh).liftN m k = nthBvarT (i.liftN m k) (σ.liftN m k) (sh.liftN m k) := by
  simp only [nthBvarT, srecFn_liftN inert_nthBvarStep, obj_simp]

@[obj_simp] theorem nthBvarT_inst {i σ sh x : VExpr} {k : Nat} :
    (nthBvarT i σ sh).inst x k = nthBvarT (i.inst x k) (σ.inst x k) (sh.inst x k) := by
  simp only [nthBvarT, srecFn_inst inert_nthBvarStep, obj_simp]

@[obj_simp] theorem liftListT_liftN {n k σ : VExpr} {m j : Nat} :
    (liftListT n k σ).liftN m j = liftListT (n.liftN m j) (k.liftN m j) (σ.liftN m j) := by
  simp only [liftListT, srecFn_liftN inert_liftListStep, obj_simp]

@[obj_simp] theorem liftListT_inst {n k σ x : VExpr} {j : Nat} :
    (liftListT n k σ).inst x j = liftListT (n.inst x j) (k.inst x j) (σ.inst x j) := by
  simp only [liftListT, srecFn_inst inert_liftListStep, obj_simp]

@[obj_simp] theorem instListT_liftN {a k σ : VExpr} {m j : Nat} :
    (instListT a k σ).liftN m j = instListT (a.liftN m j) (k.liftN m j) (σ.liftN m j) := by
  simp only [instListT, srecFn_liftN inert_instListStep, obj_simp]

@[obj_simp] theorem instListT_inst {a k σ x : VExpr} {j : Nat} :
    (instListT a k σ).inst x j = instListT (a.inst x j) (k.inst x j) (σ.inst x j) := by
  simp only [instListT, srecFn_inst inert_instListStep, obj_simp]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem app2_bvar2_ty {Δ : List VExpr} {a b : VExpr}
    (ha : Tm env (nat :: nat :: fn2Ty :: Δ) a) (hb : Tm env (nat :: nat :: fn2Ty :: Δ) b) :
    Tm env (nat :: nat :: fn2Ty :: Δ) (.app (.app (.bvar 2) a) b) := by
  have h1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType (nat :: nat :: fn2Ty :: Δ) (.bvar 2) fn2Ty) ha
  rw [inert_fn1Ty.inst] at h1
  have h2 := HasType.app h1 hb; rwa [nat_inst] at h2

private theorem nthExprStep_body_ty {Δ : List VExpr} :
    Tm env (nat :: nat :: fn2Ty :: Δ)
      (ifzT (fst (.bvar 0)) (snd (.bvar 0))
        (ifzT (.bvar 1) (hdL (fst (.bvar 0)))
          (.app (.app (.bvar 2) (sub (.bvar 1) (lit 1))) (pair (tlL (fst (.bvar 0))) (snd (.bvar 0)))))) :=
  ifzTTy (by otype) (by otype) (ifzTTy (by otype) (by otype) (app2_bvar2_ty (by otype) (by otype)))

private theorem nthExprStep_ty : env.HasType [] nthExprStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT nthExprStep_body_ty))

private theorem nthBvarStep_body_ty {Δ : List VExpr} :
    Tm env (nat :: nat :: fn2Ty :: Δ)
      (ifzT (fst (.bvar 0)) (bvarE (add (.bvar 1) (snd (.bvar 0))))
        (ifzT (.bvar 1) (hdL (fst (.bvar 0)))
          (.app (.app (.bvar 2) (sub (.bvar 1) (lit 1))) (pair (tlL (fst (.bvar 0))) (snd (.bvar 0)))))) :=
  ifzTTy (by otype) (by otype) (ifzTTy (by otype) (by otype) (app2_bvar2_ty (by otype) (by otype)))

private theorem nthBvarStep_ty : env.HasType [] nthBvarStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT nthBvarStep_body_ty))

private theorem liftListStep_body_ty {Δ : List VExpr} :
    Tm env (nat :: nat :: fn2Ty :: Δ)
      (ifzT (.bvar 1) zero
        (S (pair (liftT (fst (.bvar 0)) (hdL (.bvar 1)) (snd (.bvar 0)))
          (.app (.app (.bvar 2) (tlL (.bvar 1))) (.bvar 0))))) :=
  ifzTTy (by otype) Obj.zeroTy (STy (app2Ty (fnTy _) (app2_bvar2_ty (by otype) (by otype)) (by otype)))

private theorem liftListStep_ty : env.HasType [] liftListStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT liftListStep_body_ty))

private theorem instListStep_body_ty {Δ : List VExpr} :
    Tm env (nat :: nat :: fn2Ty :: Δ)
      (ifzT (.bvar 1) zero
        (S (pair (instT (hdL (.bvar 1)) (fst (.bvar 0)) (snd (.bvar 0)))
          (.app (.app (.bvar 2) (tlL (.bvar 1))) (.bvar 0))))) :=
  ifzTTy (by otype) Obj.zeroTy (STy (app2Ty (fnTy _) (app2_bvar2_ty (by otype) (by otype)) (by otype)))

private theorem instListStep_ty : env.HasType [] instListStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT instListStep_body_ty))

theorem nthExprTTy {i σ d : VExpr} (hi : Tm env Γ i) (hσ : Tm env Γ σ) (hd : Tm env Γ d) :
    Tm env Γ (nthExprT i σ d) := srecFn_ty nthExprStep_ty hi (by otype)

theorem nthBvarTTy {i σ sh : VExpr} (hi : Tm env Γ i) (hσ : Tm env Γ σ) (hsh : Tm env Γ sh) :
    Tm env Γ (nthBvarT i σ sh) := srecFn_ty nthBvarStep_ty hi (by otype)

theorem liftListTTy {n k σ : VExpr} (hn : Tm env Γ n) (hk : Tm env Γ k) (hσ : Tm env Γ σ) :
    Tm env Γ (liftListT n k σ) := srecFn_ty liftListStep_ty hσ (by otype)

theorem instListTTy {a k σ : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) (hσ : Tm env Γ σ) :
    Tm env Γ (instListT a k σ) := srecFn_ty instListStep_ty hσ (by otype)

end Ty
end ListSimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine nthExprTTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine nthBvarTTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine liftListTTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine instListTTy ?_ ?_ ?_) <;> otype))

section ListLemmas
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 800000

theorem app2_fn_ty' {Δ : List VExpr} {f a b : VExpr}
    (hf : env.HasType Δ f fn2Ty) (ha : Tm env Δ a) (hb : Tm env Δ b) :
    Tm env Δ (.app (.app f a) b) := by
  have h1 := HasType.app hf ha; rw [inert_fn1Ty.inst] at h1
  have h2 := HasType.app h1 hb; rwa [nat_inst] at h2

theorem srecLam_app {step a b : VExpr} (hI : Inert step)
    (hstep : env.HasType [] step (.forallE fn2Ty fn2Ty))
    (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Thm env Γ (.app (.app (srecFnLam step) a) b =ₒ srecFn step a b) := by
  have h := beta2_nat (srecFn_ty hstep (.bvar (.succ .zero) : Tm env (nat :: nat :: Γ) (.bvar 1))
    (.bvar .zero : Tm env (nat :: nat :: Γ) (.bvar 0))) ha hb
  simp only [srecFn_inst hI, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift] at h
  exact h

theorem agree_at {Δ : List VExpr} {f g e e' p' : VExpr}
    (he' : Tm env Δ e') (hp' : Tm env Δ p')
    (hagree : Thm env Δ (∀ₒ x, x <ₒ e.lift →ₒ ∀ₒ y, .app (.app f.lift.lift x) y =ₒ .app (.app g.lift.lift x) y))
    (hlt : Thm env Δ (e' <ₒ e)) :
    Thm env Δ (.app (.app f e') p' =ₒ .app (.app g e') p') := by
  have s1 := Thm.allE hagree he'
  simp only [imp_inst, all_inst_nr, EqN_inst, VExpr.inst, instVar, sub_inst, S_inst_nr, zero_inst,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero,
    inst_lift] at s1
  have s2 := s1.mp hlt
  have s3 := Thm.allE s2 hp'
  have hfl : f.lift.lift = f.liftN 2 0 := VExpr.liftN_liftN ..
  have hgl : g.lift.lift = g.liftN 2 0 := VExpr.liftN_liftN ..
  rw [hfl, hgl] at s3
  simp only [EqN_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceSub,
    ite_true, ite_false, VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at s3
  exact s3

theorem snd_lt_of_eq_succ_pair {x a b : VExpr}
    (hx : Tm env Γ x) (ha : Tm env Γ a) (hb : Tm env Γ b)
    (h : Thm env Γ (x =ₒ S (pair a b))) : Thm env Γ (b <ₒ x) := by
  orw_ [h]
  exact lt_of_le_of_lt hb (by otype) (STy (by otype)) (le_pair_right ha hb) (le_refl (STy (by otype)))

theorem weaken_agree1 {Δ : List VExpr} {A f g e : VExpr}
    (hagree : Thm env Δ (∀ₒ x, x <ₒ e.lift →ₒ ∀ₒ y, .app (.app f.lift.lift x) y =ₒ .app (.app g.lift.lift x) y)) :
    Thm env (A :: Δ) (∀ₒ x, x <ₒ e.lift.lift →ₒ ∀ₒ y, .app (.app f.lift.lift.lift x) y =ₒ .app (.app g.lift.lift.lift x) y) := by
  have h := hagree.weak (A := A)
  simpa only [VExpr_lift_nr, all_liftN_nr, imp_liftN, EqN_liftN, sub_liftN, S_liftN_nr,
    zero_liftN, liftN_lift_succ, VExpr.liftN, liftVar, Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false] using h

theorem weaken_agree2 {Δ : List VExpr} {A B f g e : VExpr}
    (hagree : Thm env Δ (∀ₒ x, x <ₒ e.lift →ₒ ∀ₒ y, .app (.app f.lift.lift x) y =ₒ .app (.app g.lift.lift x) y)) :
    Thm env (B :: A :: Δ) (∀ₒ x, x <ₒ e.lift.lift.lift →ₒ ∀ₒ y, .app (.app f.lift.lift.lift.lift x) y =ₒ .app (.app g.lift.lift.lift.lift x) y) :=
  weaken_agree1 (weaken_agree1 hagree)

theorem nthExprT_unfold {i σ d : VExpr} (hi : Tm env Γ i) (hσ : Tm env Γ σ) (hd : Tm env Γ d) :
    Thm env Γ (nthExprT i σ d =ₒ
      ifzT σ d (ifzT i (hdL σ) (nthExprT (sub i (lit 1)) (tlL σ) d))) := by
  have hext : ∀ {Δ : List VExpr} {f g e p : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ p →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ p', .app (.app f.lift.lift e') p' =ₒ .app (.app g.lift.lift e') p') →
      Thm env Δ (.app (.app (.app nthExprStep f) e) p =ₒ .app (.app (.app nthExprStep g) e) p) := by
    intro Δ f g e p hf hg he hp hagree
    have bf := beta_srecFn nthExprStep_body_ty hf he hp
    have bg := beta_srecFn nthExprStep_body_ty hg he hp
    simp only [ifzT_inst, hdL_inst, tlL_inst, sub_inst, lit_inst, fst_inst', snd_inst', pair_inst_nr,
      VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
      VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at bf bg
    have htf : Tm env Δ (ifzT (fst p) (snd p) (ifzT e (hdL (fst p)) (.app (.app f (sub e (lit 1))) (pair (tlL (fst p)) (snd p))))) :=
      ifzTTy (by otype) (by otype) (ifzTTy he (by otype) (app2_fn_ty' hf (by otype) (by otype)))
    have htg : Tm env Δ (ifzT (fst p) (snd p) (ifzT e (hdL (fst p)) (.app (.app g (sub e (lit 1))) (pair (tlL (fst p)) (snd p))))) :=
      ifzTTy (by otype) (by otype) (ifzTTy he (by otype) (app2_fn_ty' hg (by otype) (by otype)))
    have hmid : Thm env Δ
        (ifzT (fst p) (snd p) (ifzT e (hdL (fst p)) (.app (.app f (sub e (lit 1))) (pair (tlL (fst p)) (snd p)))) =ₒ
         ifzT (fst p) (snd p) (ifzT e (hdL (fst p)) (.app (.app g (sub e (lit 1))) (pair (tlL (fst p)) (snd p))))) := by
      refine cases_zero_succ he (EqNTy htf htg) ?_ ?_
      · ointro_c he0
        let Δ1 := (e =ₒ zero) :: Δ
        have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
        have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
        have hbf1 : Tm env Δ1 (.app (.app f.lift (sub e.lift (lit 1))) (pair (tlL (fst p.lift)) (snd p.lift))) :=
          app2_fn_ty' hf1 (by otype) (by otype)
        have hbg1 : Tm env Δ1 (.app (.app g.lift (sub e.lift (lit 1))) (pair (tlL (fst p.lift)) (snd p.lift))) :=
          app2_fn_ty' hg1 (by otype) (by otype)
        have hm1 : Tm env Δ1 (ifzT e.lift (hdL (fst p.lift)) (.app (.app f.lift (sub e.lift (lit 1))) (pair (tlL (fst p.lift)) (snd p.lift)))) :=
          ifzTTy (by otype) (by otype) hbf1
        have hm2 : Tm env Δ1 (ifzT e.lift (hdL (fst p.lift)) (.app (.app g.lift (sub e.lift (lit 1))) (pair (tlL (fst p.lift)) (snd p.lift)))) :=
          ifzTTy (by otype) (by otype) hbg1
        have hi1 := ifzT_eq_zero (by otype : Tm env Δ1 e.lift) (by otype : Tm env Δ1 (hdL (fst p.lift))) hbf1 he0
        have hi2 := ifzT_eq_zero (by otype : Tm env Δ1 e.lift) (by otype : Tm env Δ1 (hdL (fst p.lift))) hbg1 he0
        have hr := Thm.trans hm1 (by otype) hm2 hi1 (Thm.symm hm2 (by otype) hi2)
        have hf1' := ifzT_congr_b (by otype : Tm env Δ1 (fst p.lift)) (by otype : Tm env Δ1 (snd p.lift)) hm1 hm2 hr
        simpa only [Δ1, VExpr_lift_nr, obj_simp] using hf1'
      · ointro_c; ointro_c heS
        let Δ2 := (e.lift =ₒ S (.bvar 0)) :: nat :: Δ
        have hf2 : env.HasType Δ2 f.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hf.weak (B := nat)).weak
        have hg2 : env.HasType Δ2 g.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hg.weak (B := nat)).weak
        have he2 : Tm env Δ2 e.lift.lift := weakNat (weakNat he)
        have hlt : Thm env Δ2 (sub e.lift.lift (lit 1) <ₒ e.lift.lift) := by
          orw_ [heS, sub_one_succ (by otype)]; exact le_refl (STy (by otype))
        have hag2 := weaken_agree2 (A := nat) (B := e.lift =ₒ S (.bvar 0)) hagree
        have ha := agree_at (by otype) (by otype : Tm env Δ2 (pair (tlL (fst p.lift.lift)) (snd p.lift.lift))) hag2 hlt
        have hi := ifzT_congr_b he2 (by otype : Tm env Δ2 (hdL (fst p.lift.lift)))
          (app2_fn_ty' hf2 (by otype) (by otype)) (app2_fn_ty' hg2 (by otype) (by otype)) ha
        have hr := ifzT_congr_b (by otype : Tm env Δ2 (fst p.lift.lift)) (by otype : Tm env Δ2 (snd p.lift.lift))
          (ifzTTy he2 (by otype) (app2_fn_ty' hf2 (by otype) (by otype)))
          (ifzTTy he2 (by otype) (app2_fn_ty' hg2 (by otype) (by otype))) hi
        simpa only [Δ2, VExpr_lift_nr, obj_simp] using hr
    exact Thm.trans (srecStep_app_ty nthExprStep_ty hf he hp) htf (srecStep_app_ty nthExprStep_ty hg he hp)
      bf (Thm.trans htf htg (srecStep_app_ty nthExprStep_ty hg he hp) hmid (Thm.symm (srecStep_app_ty nthExprStep_ty hg he hp) htg bg))
  have hu := srecFn_unfold inert_nthExprStep nthExprStep_ty hext hi (by otype : Tm env Γ (pair σ d))
  have hb := beta_srecFn nthExprStep_body_ty (srecFnLam_ty nthExprStep_ty) hi (by otype : Tm env Γ (pair σ d))
  simp only [ifzT_inst, hdL_inst, tlL_inst, sub_inst, lit_inst, fst_inst', snd_inst', pair_inst_nr,
    VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
    VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at hb
  have hlam : Thm env Γ (.app (.app (srecFnLam nthExprStep) (sub i (lit 1))) (pair (tlL (fst (pair σ d))) (snd (pair σ d))) =ₒ
      nthExprT (sub i (lit 1)) (tlL (fst (pair σ d))) (snd (pair σ d))) :=
    srecLam_app inert_nthExprStep nthExprStep_ty (by otype : Tm env Γ (sub i (lit 1)))
      (by otype : Tm env Γ (pair (tlL (fst (pair σ d))) (snd (pair σ d))))
  have hrec_ty : Tm env Γ (.app (.app (srecFnLam nthExprStep) (sub i (lit 1))) (pair (tlL (fst (pair σ d))) (snd (pair σ d)))) :=
    app2_fn_ty' (srecFnLam_ty nthExprStep_ty) (by otype) (by otype)
  have hm := ifzTTy (by otype : Tm env Γ (fst (pair σ d))) (by otype : Tm env Γ (snd (pair σ d)))
    (ifzTTy hi (by otype : Tm env Γ (hdL (fst (pair σ d)))) hrec_ty)
  have hstep1 := Thm.trans (nthExprTTy hi hσ hd) (srecStep_app_ty nthExprStep_ty (srecFnLam_ty nthExprStep_ty) hi (by otype)) hm hu hb
  have hstep2 := ifzT_congr_b (by otype : Tm env Γ (fst (pair σ d))) (by otype : Tm env Γ (snd (pair σ d)))
    (ifzTTy hi (by otype : Tm env Γ (hdL (fst (pair σ d)))) hrec_ty) (by otype)
    (ifzT_congr_b hi (by otype : Tm env Γ (hdL (fst (pair σ d)))) hrec_ty (by otype) hlam)
  have h1 := Thm.trans (nthExprTTy hi hσ hd) hm (by otype) hstep1 hstep2
  orw_ [h1, fst_pair hσ hd, snd_pair hσ hd]

theorem nthExprT_empty {i d : VExpr} (hi : Tm env Γ i) (hd : Tm env Γ d) :
    Thm env Γ (nthExprT i zero d =ₒ d) := by
  orw_ [nthExprT_unfold hi Obj.zeroTy hd, ifzT_zero hd (by otype)]

theorem nthExprT_zero_cons {x σ d : VExpr} (hx : Tm env Γ x) (hσ : Tm env Γ σ) (hd : Tm env Γ d) :
    Thm env Γ (nthExprT zero (S (pair x σ)) d =ₒ x) := by
  orw_ [nthExprT_unfold Obj.zeroTy (by otype) hd, ifzT_succ (by otype) hd (by otype),
    ifzT_zero (by otype) (by otype), hdL_cons hx hσ]

theorem nthExprT_succ_cons {i x σ d : VExpr} (hi : Tm env Γ i) (hx : Tm env Γ x)
    (hσ : Tm env Γ σ) (hd : Tm env Γ d) :
    Thm env Γ (nthExprT (S i) (S (pair x σ)) d =ₒ nthExprT i σ d) := by
  orw_ [nthExprT_unfold (STy hi) (by otype) hd, ifzT_succ (by otype) hd (by otype),
    ifzT_succ hi (by otype) (by otype), sub_one_succ hi, tlL_cons hx hσ]

theorem nthBvarT_unfold {i σ sh : VExpr} (hi : Tm env Γ i) (hσ : Tm env Γ σ) (hsh : Tm env Γ sh) :
    Thm env Γ (nthBvarT i σ sh =ₒ
      ifzT σ (bvarE (add i sh)) (ifzT i (hdL σ) (nthBvarT (sub i (lit 1)) (tlL σ) sh))) := by
  have hext : ∀ {Δ : List VExpr} {f g e p : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ p →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ p', .app (.app f.lift.lift e') p' =ₒ .app (.app g.lift.lift e') p') →
      Thm env Δ (.app (.app (.app nthBvarStep f) e) p =ₒ .app (.app (.app nthBvarStep g) e) p) := by
    intro Δ f g e p hf hg he hp hagree
    have bf := beta_srecFn nthBvarStep_body_ty hf he hp
    have bg := beta_srecFn nthBvarStep_body_ty hg he hp
    simp only [ifzT_inst, bvarE_inst, add_inst, hdL_inst, tlL_inst, sub_inst, lit_inst, fst_inst',
      snd_inst', pair_inst_nr, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      ite_true, ite_false, VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at bf bg
    have htf : Tm env Δ (ifzT (fst p) (bvarE (add e (snd p))) (ifzT e (hdL (fst p)) (.app (.app f (sub e (lit 1))) (pair (tlL (fst p)) (snd p))))) :=
      ifzTTy (by otype) (by otype) (ifzTTy he (by otype) (app2_fn_ty' hf (by otype) (by otype)))
    have htg : Tm env Δ (ifzT (fst p) (bvarE (add e (snd p))) (ifzT e (hdL (fst p)) (.app (.app g (sub e (lit 1))) (pair (tlL (fst p)) (snd p))))) :=
      ifzTTy (by otype) (by otype) (ifzTTy he (by otype) (app2_fn_ty' hg (by otype) (by otype)))
    have hmid : Thm env Δ
        (ifzT (fst p) (bvarE (add e (snd p))) (ifzT e (hdL (fst p)) (.app (.app f (sub e (lit 1))) (pair (tlL (fst p)) (snd p)))) =ₒ
         ifzT (fst p) (bvarE (add e (snd p))) (ifzT e (hdL (fst p)) (.app (.app g (sub e (lit 1))) (pair (tlL (fst p)) (snd p))))) := by
      refine cases_zero_succ he (EqNTy htf htg) ?_ ?_
      · ointro_c he0
        let Δ1 := (e =ₒ zero) :: Δ
        have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
        have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
        have hbf1 : Tm env Δ1 (.app (.app f.lift (sub e.lift (lit 1))) (pair (tlL (fst p.lift)) (snd p.lift))) :=
          app2_fn_ty' hf1 (by otype) (by otype)
        have hbg1 : Tm env Δ1 (.app (.app g.lift (sub e.lift (lit 1))) (pair (tlL (fst p.lift)) (snd p.lift))) :=
          app2_fn_ty' hg1 (by otype) (by otype)
        have hm1 : Tm env Δ1 (ifzT e.lift (hdL (fst p.lift)) (.app (.app f.lift (sub e.lift (lit 1))) (pair (tlL (fst p.lift)) (snd p.lift)))) :=
          ifzTTy (by otype) (by otype) hbf1
        have hm2 : Tm env Δ1 (ifzT e.lift (hdL (fst p.lift)) (.app (.app g.lift (sub e.lift (lit 1))) (pair (tlL (fst p.lift)) (snd p.lift)))) :=
          ifzTTy (by otype) (by otype) hbg1
        have hi1 := ifzT_eq_zero (by otype : Tm env Δ1 e.lift) (by otype : Tm env Δ1 (hdL (fst p.lift))) hbf1 he0
        have hi2 := ifzT_eq_zero (by otype : Tm env Δ1 e.lift) (by otype : Tm env Δ1 (hdL (fst p.lift))) hbg1 he0
        have hr := Thm.trans hm1 (by otype) hm2 hi1 (Thm.symm hm2 (by otype) hi2)
        have hf1' := ifzT_congr_b (by otype : Tm env Δ1 (fst p.lift)) (by otype : Tm env Δ1 (bvarE (add e.lift (snd p.lift)))) hm1 hm2 hr
        simpa only [Δ1, VExpr_lift_nr, obj_simp] using hf1'
      · ointro_c; ointro_c heS
        let Δ2 := (e.lift =ₒ S (.bvar 0)) :: nat :: Δ
        have hf2 : env.HasType Δ2 f.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hf.weak (B := nat)).weak
        have hg2 : env.HasType Δ2 g.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hg.weak (B := nat)).weak
        have he2 : Tm env Δ2 e.lift.lift := weakNat (weakNat he)
        have hlt : Thm env Δ2 (sub e.lift.lift (lit 1) <ₒ e.lift.lift) := by
          orw_ [heS, sub_one_succ (by otype)]; exact le_refl (STy (by otype))
        have hag2 := weaken_agree2 (A := nat) (B := e.lift =ₒ S (.bvar 0)) hagree
        have ha := agree_at (by otype) (by otype : Tm env Δ2 (pair (tlL (fst p.lift.lift)) (snd p.lift.lift))) hag2 hlt
        have hi := ifzT_congr_b he2 (by otype : Tm env Δ2 (hdL (fst p.lift.lift)))
          (app2_fn_ty' hf2 (by otype) (by otype)) (app2_fn_ty' hg2 (by otype) (by otype)) ha
        have hr := ifzT_congr_b (by otype : Tm env Δ2 (fst p.lift.lift)) (by otype : Tm env Δ2 (bvarE (add e.lift.lift (snd p.lift.lift))))
          (ifzTTy he2 (by otype) (app2_fn_ty' hf2 (by otype) (by otype)))
          (ifzTTy he2 (by otype) (app2_fn_ty' hg2 (by otype) (by otype))) hi
        simpa only [Δ2, VExpr_lift_nr, obj_simp] using hr
    exact Thm.trans (srecStep_app_ty nthBvarStep_ty hf he hp) htf (srecStep_app_ty nthBvarStep_ty hg he hp)
      bf (Thm.trans htf htg (srecStep_app_ty nthBvarStep_ty hg he hp) hmid (Thm.symm (srecStep_app_ty nthBvarStep_ty hg he hp) htg bg))
  have hu := srecFn_unfold inert_nthBvarStep nthBvarStep_ty hext hi (by otype : Tm env Γ (pair σ sh))
  have hb := beta_srecFn nthBvarStep_body_ty (srecFnLam_ty nthBvarStep_ty) hi (by otype : Tm env Γ (pair σ sh))
  simp only [ifzT_inst, bvarE_inst, add_inst, hdL_inst, tlL_inst, sub_inst, lit_inst, fst_inst',
    snd_inst', pair_inst_nr, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
    ite_true, ite_false, VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at hb
  have hlam : Thm env Γ (.app (.app (srecFnLam nthBvarStep) (sub i (lit 1))) (pair (tlL (fst (pair σ sh))) (snd (pair σ sh))) =ₒ
      nthBvarT (sub i (lit 1)) (tlL (fst (pair σ sh))) (snd (pair σ sh))) :=
    srecLam_app inert_nthBvarStep nthBvarStep_ty (by otype : Tm env Γ (sub i (lit 1)))
      (by otype : Tm env Γ (pair (tlL (fst (pair σ sh))) (snd (pair σ sh))))
  have hrec_ty : Tm env Γ (.app (.app (srecFnLam nthBvarStep) (sub i (lit 1))) (pair (tlL (fst (pair σ sh))) (snd (pair σ sh)))) :=
    app2_fn_ty' (srecFnLam_ty nthBvarStep_ty) (by otype) (by otype)
  have hm := ifzTTy (by otype : Tm env Γ (fst (pair σ sh))) (by otype : Tm env Γ (bvarE (add i (snd (pair σ sh)))))
    (ifzTTy hi (by otype : Tm env Γ (hdL (fst (pair σ sh)))) hrec_ty)
  have hstep1 := Thm.trans (nthBvarTTy hi hσ hsh) (srecStep_app_ty nthBvarStep_ty (srecFnLam_ty nthBvarStep_ty) hi (by otype)) hm hu hb
  have hstep2 := ifzT_congr_b (by otype : Tm env Γ (fst (pair σ sh))) (by otype : Tm env Γ (bvarE (add i (snd (pair σ sh)))))
    (ifzTTy hi (by otype : Tm env Γ (hdL (fst (pair σ sh)))) hrec_ty) (by otype)
    (ifzT_congr_b hi (by otype : Tm env Γ (hdL (fst (pair σ sh)))) hrec_ty (by otype) hlam)
  have h1 := Thm.trans (nthBvarTTy hi hσ hsh) hm (by otype) hstep1 hstep2
  orw_ [h1, fst_pair hσ hsh, snd_pair hσ hsh]

theorem nthBvarT_empty {i sh : VExpr} (hi : Tm env Γ i) (hsh : Tm env Γ sh) :
    Thm env Γ (nthBvarT i zero sh =ₒ bvarE (add i sh)) := by
  orw_ [nthBvarT_unfold hi Obj.zeroTy hsh, ifzT_zero (by otype) (by otype)]

theorem nthBvarT_zero_cons {x σ sh : VExpr} (hx : Tm env Γ x) (hσ : Tm env Γ σ) (hsh : Tm env Γ sh) :
    Thm env Γ (nthBvarT zero (S (pair x σ)) sh =ₒ x) := by
  orw_ [nthBvarT_unfold Obj.zeroTy (by otype) hsh, ifzT_succ (by otype) (by otype) (by otype),
    ifzT_zero (by otype) (by otype), hdL_cons hx hσ]

theorem nthBvarT_succ_cons {i x σ sh : VExpr} (hi : Tm env Γ i) (hx : Tm env Γ x)
    (hσ : Tm env Γ σ) (hsh : Tm env Γ sh) :
    Thm env Γ (nthBvarT (S i) (S (pair x σ)) sh =ₒ nthBvarT i σ sh) := by
  orw_ [nthBvarT_unfold (STy hi) (by otype) hsh, ifzT_succ (by otype) (by otype) (by otype),
    ifzT_succ hi (by otype) (by otype), sub_one_succ hi, tlL_cons hx hσ]

theorem liftListT_unfold {n k σ : VExpr} (hn : Tm env Γ n) (hk : Tm env Γ k) (hσ : Tm env Γ σ) :
    Thm env Γ (liftListT n k σ =ₒ
      ifzT σ zero (S (pair (liftT n (hdL σ) k) (liftListT n k (tlL σ))))) := by
  have hext : ∀ {Δ : List VExpr} {f g e p : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ p →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ p', .app (.app f.lift.lift e') p' =ₒ .app (.app g.lift.lift e') p') →
      Thm env Δ (.app (.app (.app liftListStep f) e) p =ₒ .app (.app (.app liftListStep g) e) p) := by
    intro Δ f g e p hf hg he hp hagree
    have bf := beta_srecFn liftListStep_body_ty hf he hp
    have bg := beta_srecFn liftListStep_body_ty hg he hp
    simp only [ifzT_inst, zero_inst, S_inst_nr, pair_inst_nr, fst_inst', snd_inst', hdL_inst, tlL_inst, liftT_inst,
      VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      ite_true, ite_false, VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at bf bg
    have htf : Tm env Δ (ifzT e zero (S (pair (liftT (fst p) (hdL e) (snd p)) (.app (.app f (tlL e)) p)))) :=
      ifzTTy he Obj.zeroTy (STy (app2Ty (fnTy _) (app2_fn_ty' hf (by otype) hp) (by otype)))
    have htg : Tm env Δ (ifzT e zero (S (pair (liftT (fst p) (hdL e) (snd p)) (.app (.app g (tlL e)) p)))) :=
      ifzTTy he Obj.zeroTy (STy (app2Ty (fnTy _) (app2_fn_ty' hg (by otype) hp) (by otype)))
    have hmid : Thm env Δ
        (ifzT e zero (S (pair (liftT (fst p) (hdL e) (snd p)) (.app (.app f (tlL e)) p))) =ₒ
         ifzT e zero (S (pair (liftT (fst p) (hdL e) (snd p)) (.app (.app g (tlL e)) p)))) := by
      refine cases_zero_succ he (EqNTy htf htg) ?_ ?_
      · ointro_c he0
        let Δ1 := (e =ₒ zero) :: Δ
        have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
        have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
        have ht1 : Tm env Δ1 (S (pair (liftT (fst p.lift) (hdL e.lift) (snd p.lift)) (.app (.app f.lift (tlL e.lift)) p.lift))) :=
          STy (app2Ty (fnTy _) (app2_fn_ty' hf1 (by otype) (by otype)) (by otype))
        have ht2 : Tm env Δ1 (S (pair (liftT (fst p.lift) (hdL e.lift) (snd p.lift)) (.app (.app g.lift (tlL e.lift)) p.lift))) :=
          STy (app2Ty (fnTy _) (app2_fn_ty' hg1 (by otype) (by otype)) (by otype))
        have hf1' := ifzT_eq_zero (by otype : Tm env Δ1 e.lift) Obj.zeroTy ht1 he0
        have hg1' := ifzT_eq_zero (by otype : Tm env Δ1 e.lift) Obj.zeroTy ht2 he0
        have hr := Thm.trans (ifzTTy (by otype) Obj.zeroTy ht1) Obj.zeroTy (ifzTTy (by otype) Obj.zeroTy ht2) hf1' (Thm.symm (ifzTTy (by otype) Obj.zeroTy ht2) Obj.zeroTy hg1')
        simpa only [Δ1, VExpr_lift_nr, obj_simp] using hr
      · ointro_c; ointro_c heS
        let Δ2 := (e.lift =ₒ S (.bvar 0)) :: nat :: Δ
        have hf2 : env.HasType Δ2 f.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hf.weak (B := nat)).weak
        have hg2 : env.HasType Δ2 g.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hg.weak (B := nat)).weak
        have he2 : Tm env Δ2 e.lift.lift := weakNat (weakNat he)
        have hp2 : Tm env Δ2 p.lift.lift := weakNat (weakNat hp)
        have hlt : Thm env Δ2 (tlL e.lift.lift <ₒ e.lift.lift) := by
          have hep := eq_succ_pair_of_eq_succ he2 (by otype) heS
          orw_ [hep, tlL_cons (by otype) (by otype)]
          exact lt_of_le_of_lt (by otype) (by otype) (by otype) (le_pair_right (by otype) (by otype)) (le_refl (STy (by otype)))
        have hag2 := weaken_agree2 (A := nat) (B := e.lift =ₒ S (.bvar 0)) hagree
        have ha := agree_at (by otype) hp2 hag2 hlt
        have hp_c := Thm.congr (f := S (pair (liftT (fst p.lift.lift.lift) (hdL e.lift.lift.lift) (snd p.lift.lift.lift)) (.bvar 0)))
          (by otype) (app2_fn_ty' hf2 (by otype) hp2) (app2_fn_ty' hg2 (by otype) hp2) ha
        simp only [S_inst_nr, pair_inst_nr, liftT_inst, fst_inst', snd_inst', hdL_inst, VExpr.inst,
          instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at hp_c
        have hr := ifzT_congr_b he2 Obj.zeroTy
          (STy (app2Ty (fnTy _) (app2_fn_ty' hf2 (by otype) hp2) (by otype)))
          (STy (app2Ty (fnTy _) (app2_fn_ty' hg2 (by otype) hp2) (by otype))) hp_c
        simpa only [Δ2, VExpr_lift_nr, obj_simp] using hr
    exact Thm.trans (srecStep_app_ty liftListStep_ty hf he hp) htf (srecStep_app_ty liftListStep_ty hg he hp)
      bf (Thm.trans htf htg (srecStep_app_ty liftListStep_ty hg he hp) hmid (Thm.symm (srecStep_app_ty liftListStep_ty hg he hp) htg bg))
  have hu := srecFn_unfold inert_liftListStep liftListStep_ty hext hσ (by otype : Tm env Γ (pair n k))
  have hb := beta_srecFn liftListStep_body_ty (srecFnLam_ty liftListStep_ty) hσ (by otype : Tm env Γ (pair n k))
  simp only [ifzT_inst, zero_inst, S_inst_nr, pair_inst_nr, fst_inst', snd_inst', hdL_inst, tlL_inst, liftT_inst,
    VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
    VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at hb
  have hlam : Thm env Γ (.app (.app (srecFnLam liftListStep) (tlL σ)) (pair n k) =ₒ liftListT n k (tlL σ)) :=
    srecLam_app inert_liftListStep liftListStep_ty (by otype : Tm env Γ (tlL σ)) (by otype : Tm env Γ (pair n k))
  have hrec_ty : Tm env Γ (.app (.app (srecFnLam liftListStep) (tlL σ)) (pair n k)) :=
    app2_fn_ty' (srecFnLam_ty liftListStep_ty) (by otype) (by otype)
  have hm := ifzTTy hσ Obj.zeroTy (STy (app2Ty (fnTy pairC) hrec_ty (by otype : Tm env Γ (liftT (fst (pair n k)) (hdL σ) (snd (pair n k))))))
  have hstep1 := Thm.trans (liftListTTy hn hk hσ) (srecStep_app_ty liftListStep_ty (srecFnLam_ty liftListStep_ty) hσ (by otype)) hm hu hb
  have hpc := Thm.congr (f := S (pair (liftT (fst (pair n.lift k.lift)) (hdL σ.lift) (snd (pair n.lift k.lift))) (.bvar 0)))
    (by otype) hrec_ty (by otype) hlam
  simp only [S_inst_nr, pair_inst_nr, liftT_inst, fst_inst', snd_inst', hdL_inst, VExpr.inst,
    instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at hpc
  have hstep2 := ifzT_congr_b hσ Obj.zeroTy (STy (app2Ty (fnTy pairC) hrec_ty (by otype : Tm env Γ (liftT (fst (pair n k)) (hdL σ) (snd (pair n k)))))) (by otype) hpc
  have h1 := Thm.trans (liftListTTy hn hk hσ) hm (by otype) hstep1 hstep2
  orw_ [h1, fst_pair hn hk, snd_pair hn hk]

theorem liftListT_zero {n k : VExpr} (hn : Tm env Γ n) (hk : Tm env Γ k) :
    Thm env Γ (liftListT n k zero =ₒ zero) := by
  orw_ [liftListT_unfold hn hk Obj.zeroTy, ifzT_zero Obj.zeroTy (by otype)]

theorem liftListT_cons {n k x σ : VExpr} (hn : Tm env Γ n) (hk : Tm env Γ k) (hx : Tm env Γ x) (hσ : Tm env Γ σ) :
    Thm env Γ (liftListT n k (S (pair x σ)) =ₒ S (pair (liftT n x k) (liftListT n k σ))) := by
  orw_ [liftListT_unfold hn hk (by otype), ifzT_succ (by otype) Obj.zeroTy (by otype),
    hdL_cons hx hσ, tlL_cons hx hσ]

theorem instListT_unfold {a k σ : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) (hσ : Tm env Γ σ) :
    Thm env Γ (instListT a k σ =ₒ
      ifzT σ zero (S (pair (instT (hdL σ) a k) (instListT a k (tlL σ))))) := by
  have hext : ∀ {Δ : List VExpr} {f g e p : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ p →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ p', .app (.app f.lift.lift e') p' =ₒ .app (.app g.lift.lift e') p') →
      Thm env Δ (.app (.app (.app instListStep f) e) p =ₒ .app (.app (.app instListStep g) e) p) := by
    intro Δ f g e p hf hg he hp hagree
    have bf := beta_srecFn instListStep_body_ty hf he hp
    have bg := beta_srecFn instListStep_body_ty hg he hp
    simp only [ifzT_inst, zero_inst, S_inst_nr, pair_inst_nr, fst_inst', snd_inst', hdL_inst, tlL_inst, instT_inst,
      VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      ite_true, ite_false, VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at bf bg
    have htf : Tm env Δ (ifzT e zero (S (pair (instT (hdL e) (fst p) (snd p)) (.app (.app f (tlL e)) p)))) :=
      ifzTTy he Obj.zeroTy (STy (app2Ty (fnTy _) (app2_fn_ty' hf (by otype) hp) (by otype)))
    have htg : Tm env Δ (ifzT e zero (S (pair (instT (hdL e) (fst p) (snd p)) (.app (.app g (tlL e)) p)))) :=
      ifzTTy he Obj.zeroTy (STy (app2Ty (fnTy _) (app2_fn_ty' hg (by otype) hp) (by otype)))
    have hmid : Thm env Δ
        (ifzT e zero (S (pair (instT (hdL e) (fst p) (snd p)) (.app (.app f (tlL e)) p))) =ₒ
         ifzT e zero (S (pair (instT (hdL e) (fst p) (snd p)) (.app (.app g (tlL e)) p)))) := by
      refine cases_zero_succ he (EqNTy htf htg) ?_ ?_
      · ointro_c he0
        let Δ1 := (e =ₒ zero) :: Δ
        have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
        have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
        have ht1 : Tm env Δ1 (S (pair (instT (hdL e.lift) (fst p.lift) (snd p.lift)) (.app (.app f.lift (tlL e.lift)) p.lift))) :=
          STy (app2Ty (fnTy _) (app2_fn_ty' hf1 (by otype) (by otype)) (by otype))
        have ht2 : Tm env Δ1 (S (pair (instT (hdL e.lift) (fst p.lift) (snd p.lift)) (.app (.app g.lift (tlL e.lift)) p.lift))) :=
          STy (app2Ty (fnTy _) (app2_fn_ty' hg1 (by otype) (by otype)) (by otype))
        have hf1' := ifzT_eq_zero (by otype : Tm env Δ1 e.lift) Obj.zeroTy ht1 he0
        have hg1' := ifzT_eq_zero (by otype : Tm env Δ1 e.lift) Obj.zeroTy ht2 he0
        have hr := Thm.trans (ifzTTy (by otype) Obj.zeroTy ht1) Obj.zeroTy (ifzTTy (by otype) Obj.zeroTy ht2) hf1' (Thm.symm (ifzTTy (by otype) Obj.zeroTy ht2) Obj.zeroTy hg1')
        simpa only [Δ1, VExpr_lift_nr, obj_simp] using hr
      · ointro_c; ointro_c heS
        let Δ2 := (e.lift =ₒ S (.bvar 0)) :: nat :: Δ
        have hf2 : env.HasType Δ2 f.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hf.weak (B := nat)).weak
        have hg2 : env.HasType Δ2 g.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hg.weak (B := nat)).weak
        have he2 : Tm env Δ2 e.lift.lift := weakNat (weakNat he)
        have hp2 : Tm env Δ2 p.lift.lift := weakNat (weakNat hp)
        have hlt : Thm env Δ2 (tlL e.lift.lift <ₒ e.lift.lift) := by
          have hep := eq_succ_pair_of_eq_succ he2 (by otype) heS
          orw_ [hep, tlL_cons (by otype) (by otype)]
          exact lt_of_le_of_lt (by otype) (by otype) (by otype) (le_pair_right (by otype) (by otype)) (le_refl (STy (by otype)))
        have hag2 := weaken_agree2 (A := nat) (B := e.lift =ₒ S (.bvar 0)) hagree
        have ha := agree_at (by otype) hp2 hag2 hlt
        have hp_c := Thm.congr (f := S (pair (instT (hdL e.lift.lift.lift) (fst p.lift.lift.lift) (snd p.lift.lift.lift)) (.bvar 0)))
          (by otype) (app2_fn_ty' hf2 (by otype) hp2) (app2_fn_ty' hg2 (by otype) hp2) ha
        simp only [S_inst_nr, pair_inst_nr, instT_inst, fst_inst', snd_inst', hdL_inst, VExpr.inst,
          instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at hp_c
        have hr := ifzT_congr_b he2 Obj.zeroTy
          (STy (app2Ty (fnTy _) (app2_fn_ty' hf2 (by otype) hp2) (by otype)))
          (STy (app2Ty (fnTy _) (app2_fn_ty' hg2 (by otype) hp2) (by otype))) hp_c
        simpa only [Δ2, VExpr_lift_nr, obj_simp] using hr
    exact Thm.trans (srecStep_app_ty instListStep_ty hf he hp) htf (srecStep_app_ty instListStep_ty hg he hp)
      bf (Thm.trans htf htg (srecStep_app_ty instListStep_ty hg he hp) hmid (Thm.symm (srecStep_app_ty instListStep_ty hg he hp) htg bg))
  have hu := srecFn_unfold inert_instListStep instListStep_ty hext hσ (by otype : Tm env Γ (pair a k))
  have hb := beta_srecFn instListStep_body_ty (srecFnLam_ty instListStep_ty) hσ (by otype : Tm env Γ (pair a k))
  simp only [ifzT_inst, zero_inst, S_inst_nr, pair_inst_nr, fst_inst', snd_inst', hdL_inst, tlL_inst, instT_inst,
    VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
    VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at hb
  have hlam : Thm env Γ (.app (.app (srecFnLam instListStep) (tlL σ)) (pair a k) =ₒ instListT a k (tlL σ)) :=
    srecLam_app inert_instListStep instListStep_ty (by otype : Tm env Γ (tlL σ)) (by otype : Tm env Γ (pair a k))
  have hrec_ty : Tm env Γ (.app (.app (srecFnLam instListStep) (tlL σ)) (pair a k)) :=
    app2_fn_ty' (srecFnLam_ty instListStep_ty) (by otype) (by otype)
  have hm := ifzTTy hσ Obj.zeroTy (STy (app2Ty (fnTy pairC) hrec_ty (by otype : Tm env Γ (instT (hdL σ) (fst (pair a k)) (snd (pair a k))))))
  have hstep1 := Thm.trans (instListTTy ha hk hσ) (srecStep_app_ty instListStep_ty (srecFnLam_ty instListStep_ty) hσ (by otype)) hm hu hb
  have hpc := Thm.congr (f := S (pair (instT (hdL σ.lift) (fst (pair a.lift k.lift)) (snd (pair a.lift k.lift))) (.bvar 0)))
    (by otype) hrec_ty (by otype) hlam
  simp only [S_inst_nr, pair_inst_nr, instT_inst, fst_inst', snd_inst', hdL_inst, VExpr.inst,
    instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at hpc
  have hstep2 := ifzT_congr_b hσ Obj.zeroTy (STy (app2Ty (fnTy pairC) hrec_ty (by otype : Tm env Γ (instT (hdL σ) (fst (pair a k)) (snd (pair a k)))))) (by otype) hpc
  have h1 := Thm.trans (instListTTy ha hk hσ) hm (by otype) hstep1 hstep2
  orw_ [h1, fst_pair ha hk, snd_pair ha hk]

theorem instListT_zero {a k : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instListT a k zero =ₒ zero) := by
  orw_ [instListT_unfold ha hk Obj.zeroTy, ifzT_zero Obj.zeroTy (by otype)]

theorem instListT_cons {a k x σ : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) (hx : Tm env Γ x) (hσ : Tm env Γ σ) :
    Thm env Γ (instListT a k (S (pair x σ)) =ₒ S (pair (instT x a k) (instListT a k σ))) := by
  orw_ [instListT_unfold ha hk (by otype), ifzT_succ (by otype) Obj.zeroTy (by otype),
    hdL_cons hx hσ, tlL_cons hx hσ]

/-- `nthExprT` commutes with `liftListT`. -/
theorem nthExprT_liftListT_c :
    Thm env [] (∀ₒ i, ∀ₒ σ, ∀ₒ n, ∀ₒ k, ∀ₒ d,
      nthExprT i (liftListT n k σ) (liftT n d k) =ₒ liftT n (nthExprT i σ d) k) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    -- ctx: 0: d, 1: k, 2: n, 3: σ
    refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
    · ointro_c hσ0
      orw_ [hσ0, liftListT_zero (by otype) (by otype), nthExprT_empty Obj.zeroTy (by otype),
        nthExprT_empty Obj.zeroTy (by otype)]
    · ointro_c; ointro_c hσS
      have hσp := eq_succ_pair_of_eq_succ (by otype) (by otype) hσS
      orw_ [hσp, liftListT_cons (by otype) (by otype) (by otype) (by otype),
        nthExprT_zero_cons (by otype) (by otype) (by otype),
        nthExprT_zero_cons (by otype) (by otype) (by otype)]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c
    -- ctx: 0: d, 1: k, 2: n, 3: σ, 4: ih, 5: i
    refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
    · ointro_c hσ0
      orw_ [hσ0, liftListT_zero (by otype) (by otype), nthExprT_empty (by otype) (by otype),
        nthExprT_empty (by otype) (by otype)]
    · ointro_c; ointro_c hσS
      olift_c ih
      have hσp := eq_succ_pair_of_eq_succ (by otype) (by otype) hσS
      have hih := Thm.allE (Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (snd (.bvar 1))))
        (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))
      onorm_c at hih
      orw_ [hσp, liftListT_cons (by otype) (by otype) (by otype) (by otype),
        nthExprT_succ_cons (by otype) (by otype) (by otype) (by otype),
        nthExprT_succ_cons (by otype) (by otype) (by otype) (by otype), hih]

theorem nthExprT_liftListT {i σ n k d : VExpr} (hi : Tm env Γ i) (hσ : Tm env Γ σ)
    (hn : Tm env Γ n) (hk : Tm env Γ k) (hd : Tm env Γ d) :
    Thm env Γ (nthExprT i (liftListT n k σ) (liftT n d k) =ₒ liftT n (nthExprT i σ d) k) := by
  have h := (nthExprT_liftListT_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h hi; onorm_c at s1
  have s2 := Thm.allE s1 hσ; onorm_c at s2
  have s3 := Thm.allE s2 hn; onorm_c at s3
  have s4 := Thm.allE s3 hk; onorm_c at s4
  have s5 := Thm.allE s4 hd; onorm_c at s5
  exact s5

/-- `nthExprT` commutes with `instListT`. -/
theorem nthExprT_instListT_c :
    Thm env [] (∀ₒ i, ∀ₒ σ, ∀ₒ a, ∀ₒ k, ∀ₒ d,
      nthExprT i (instListT a k σ) (instT d a k) =ₒ instT (nthExprT i σ d) a k) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
    · ointro_c hσ0
      orw_ [hσ0, instListT_zero (by otype) (by otype), nthExprT_empty Obj.zeroTy (by otype),
        nthExprT_empty Obj.zeroTy (by otype)]
    · ointro_c; ointro_c hσS
      have hσp := eq_succ_pair_of_eq_succ (by otype) (by otype) hσS
      orw_ [hσp, instListT_cons (by otype) (by otype) (by otype) (by otype),
        nthExprT_zero_cons (by otype) (by otype) (by otype),
        nthExprT_zero_cons (by otype) (by otype) (by otype)]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c
    refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
    · ointro_c hσ0
      orw_ [hσ0, instListT_zero (by otype) (by otype), nthExprT_empty (by otype) (by otype),
        nthExprT_empty (by otype) (by otype)]
    · ointro_c; ointro_c hσS
      olift_c ih
      have hσp := eq_succ_pair_of_eq_succ (by otype) (by otype) hσS
      have hih := Thm.allE (Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (snd (.bvar 1))))
        (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))
      onorm_c at hih
      orw_ [hσp, instListT_cons (by otype) (by otype) (by otype) (by otype),
        nthExprT_succ_cons (by otype) (by otype) (by otype) (by otype),
        nthExprT_succ_cons (by otype) (by otype) (by otype) (by otype), hih]

theorem nthExprT_instListT {i σ a k d : VExpr} (hi : Tm env Γ i) (hσ : Tm env Γ σ)
    (ha : Tm env Γ a) (hk : Tm env Γ k) (hd : Tm env Γ d) :
    Thm env Γ (nthExprT i (instListT a k σ) (instT d a k) =ₒ instT (nthExprT i σ d) a k) := by
  have h := (nthExprT_instListT_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h hi; onorm_c at s1
  have s2 := Thm.allE s1 hσ; onorm_c at s2
  have s3 := Thm.allE s2 ha; onorm_c at s3
  have s4 := Thm.allE s3 hk; onorm_c at s4
  have s5 := Thm.allE s4 hd; onorm_c at s5
  exact s5

/-- `liftT 1 (nthBvarT i σ sh) 0 = nthBvarT i (liftListT 1 0 σ) (S sh)`. -/
theorem liftT1_nthBvarT_c :
    Thm env [] (∀ₒ i, ∀ₒ σ, ∀ₒ sh,
      liftT (lit 1) (nthBvarT i σ sh) zero =ₒ nthBvarT i (liftListT (lit 1) zero σ) (S sh)) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hσ0
      orw_ [hσ0, liftListT_zero (litTy 1) Obj.zeroTy, nthBvarT_empty Obj.zeroTy (by otype),
        nthBvarT_empty Obj.zeroTy (by otype),
        liftT_bvarE_ge (litTy 1) (by otype) Obj.zeroTy (zero_le (by otype)),
        zero_add (by otype), zero_add (by otype), add_comm (litTy 1) (by otype), add_lit_one (by otype)]
    · ointro_c; ointro_c hσS
      have hσp := eq_succ_pair_of_eq_succ (by otype) (by otype) hσS
      orw_ [hσp, liftListT_cons (litTy 1) Obj.zeroTy (by otype) (by otype),
        nthBvarT_zero_cons (by otype) (by otype) (by otype),
        nthBvarT_zero_cons (by otype) (by otype) (by otype)]
  · onorm_c; ointro_c ih; ointro_c; ointro_c
    refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
    · ointro_c hσ0
      orw_ [hσ0, liftListT_zero (litTy 1) Obj.zeroTy, nthBvarT_empty (by otype) (by otype),
        nthBvarT_empty (by otype) (by otype),
        liftT_bvarE_ge (litTy 1) (by otype) Obj.zeroTy (zero_le (by otype)),
        add_comm (litTy 1) (by otype), add_lit_one (by otype), add_succ (by otype) (by otype)]
    · ointro_c; ointro_c hσS
      olift_c ih
      have hσp := eq_succ_pair_of_eq_succ (by otype) (by otype) hσS
      have hih := Thm.allE (Thm.allE ih (by otype : Tm env _ (snd (.bvar 1)))) (by otype : Tm env _ (.bvar 2))
      onorm_c at hih
      orw_ [hσp, liftListT_cons (litTy 1) Obj.zeroTy (by otype) (by otype),
        nthBvarT_succ_cons (by otype) (by otype) (by otype) (by otype),
        nthBvarT_succ_cons (by otype) (by otype) (by otype) (by otype), hih]

theorem liftT1_nthBvarT {i σ sh : VExpr} (hi : Tm env Γ i) (hσ : Tm env Γ σ) (hsh : Tm env Γ sh) :
    Thm env Γ (liftT (lit 1) (nthBvarT i σ sh) zero =ₒ nthBvarT i (liftListT (lit 1) zero σ) (S sh)) := by
  have h := (liftT1_nthBvarT_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h hi; onorm_c at s1
  have s2 := Thm.allE s1 hσ; onorm_c at s2
  have s3 := Thm.allE s2 hsh; onorm_c at s3
  exact s3

/-- `liftT 1 (nthBvarT i σ sh) k = nthBvarT i (liftListT 1 k σ) (S sh)` when `k ≤ sh`. -/
theorem liftT1_nthBvarT_ge_c :
    Thm env [] (∀ₒ i, ∀ₒ σ, ∀ₒ sh, ∀ₒ k, k ≤ₒ sh →ₒ
      liftT (lit 1) (nthBvarT i σ sh) k =ₒ nthBvarT i (liftListT (lit 1) k σ) (S sh)) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c hle
    refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
    · ointro_c hσ0
      olift_c hle
      orw_ [hσ0, liftListT_zero (litTy 1) (by otype), nthBvarT_empty Obj.zeroTy (by otype),
        nthBvarT_empty Obj.zeroTy (by otype), zero_add (by otype), zero_add (by otype),
        liftT_bvarE_ge (litTy 1) (by otype) (by otype) hle, add_comm (litTy 1) (by otype), add_lit_one (by otype)]
    · ointro_c; ointro_c hσS
      have hσp := eq_succ_pair_of_eq_succ (by otype) (by otype) hσS
      orw_ [hσp, liftListT_cons (litTy 1) (by otype) (by otype) (by otype),
        nthBvarT_zero_cons (by otype) (by otype) (by otype),
        nthBvarT_zero_cons (by otype) (by otype) (by otype)]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hle
    refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
    · ointro_c hσ0
      olift_c hle
      have hle' : Thm env _ (.bvar 2 ≤ₒ add (S (.bvar 6)) (.bvar 3)) :=
        le_trans (by otype) (by otype) (by otype) hle (le_add_left (by otype) (by otype))
      orw_ [hσ0, liftListT_zero (litTy 1) (by otype), nthBvarT_empty (by otype) (by otype),
        nthBvarT_empty (by otype) (by otype),
        liftT_bvarE_ge (litTy 1) (by otype) (by otype) hle',
        add_comm (litTy 1) (by otype), add_lit_one (by otype), add_succ (by otype) (by otype)]
    · ointro_c; ointro_c hσS
      olift_c ih; olift_c hle
      have hσp := eq_succ_pair_of_eq_succ (by otype) (by otype) hσS
      have hih := (Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (snd (.bvar 1))))
        (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)))
      onorm_c at hih
      have hih' := hih.mp hle
      orw_ [hσp, liftListT_cons (litTy 1) (by otype) (by otype) (by otype),
        nthBvarT_succ_cons (by otype) (by otype) (by otype) (by otype),
        nthBvarT_succ_cons (by otype) (by otype) (by otype) (by otype), hih']

theorem liftT1_nthBvarT_ge {i σ sh k : VExpr} (hi : Tm env Γ i) (hσ : Tm env Γ σ)
    (hsh : Tm env Γ sh) (hk : Tm env Γ k) (hle : Thm env Γ (k ≤ₒ sh)) :
    Thm env Γ (liftT (lit 1) (nthBvarT i σ sh) k =ₒ nthBvarT i (liftListT (lit 1) k σ) (S sh)) := by
  have h := (liftT1_nthBvarT_ge_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h hi; onorm_c at s1
  have s2 := Thm.allE s1 hσ; onorm_c at s2
  have s3 := Thm.allE s2 hsh; onorm_c at s3
  have s4 := Thm.allE s3 hk; onorm_c at s4
  exact s4.mp hle

/-- `instT (nthBvarT i σ (S sh)) a k = nthBvarT i (instListT a k σ) sh` when `k ≤ sh`. -/
theorem instT_nthBvarT_ge_c :
    Thm env [] (∀ₒ i, ∀ₒ σ, ∀ₒ sh, ∀ₒ a, ∀ₒ k, k ≤ₒ sh →ₒ
      instT (nthBvarT i σ (S sh)) a k =ₒ nthBvarT i (instListT a k σ) sh) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hle
    refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
    · ointro_c hσ0
      olift_c hle
      have hlt : Thm env _ (.bvar 2 <ₒ S (.bvar 4)) := lt_succ_of_le (by otype) (by otype) hle
      orw_ [hσ0, instListT_zero (by otype) (by otype), nthBvarT_empty Obj.zeroTy (by otype),
        nthBvarT_empty Obj.zeroTy (by otype), zero_add (by otype), zero_add (by otype),
        instT_bvarE_gt (by otype) (by otype) (by otype) hlt, sub_one_succ (by otype)]
    · ointro_c; ointro_c hσS
      have hσp := eq_succ_pair_of_eq_succ (by otype) (by otype) hσS
      orw_ [hσp, instListT_cons (by otype) (by otype) (by otype) (by otype),
        nthBvarT_zero_cons (by otype) (by otype) (by otype),
        nthBvarT_zero_cons (by otype) (by otype) (by otype)]
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hle
    refine cases_zero_succ (by otype : Tm env _ (.bvar 4)) (by otype) ?_ ?_
    · ointro_c hσ0
      olift_c hle
      have hle_a : Thm env _ (.bvar 2 ≤ₒ add (S (.bvar 7)) (.bvar 4)) :=
        le_trans (by otype) (by otype) (by otype) hle (le_add_left (by otype) (by otype))
      have hlt := lt_succ_of_le (by otype) (by otype) hle_a
      orw_ [← add_succ (by otype) (by otype)] at hlt
      orw_ [hσ0, instListT_zero (by otype) (by otype), nthBvarT_empty (by otype) (by otype),
        nthBvarT_empty (by otype) (by otype),
        instT_bvarE_gt (by otype) (by otype) (by otype) hlt,
        add_succ (by otype) (by otype), sub_one_succ (by otype)]
    · ointro_c; ointro_c hσS
      olift_c ih; olift_c hle
      have hσp := eq_succ_pair_of_eq_succ (by otype) (by otype) hσS
      have hih := Thm.allE (Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (snd (.bvar 1))))
        (by otype : Tm env _ (.bvar 5))) (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))
      onorm_c at hih
      have hih' := hih.mp hle
      orw_ [hσp, instListT_cons (by otype) (by otype) (by otype) (by otype),
        nthBvarT_succ_cons (by otype) (by otype) (by otype) (by otype),
        nthBvarT_succ_cons (by otype) (by otype) (by otype) (by otype), hih']

theorem instT_nthBvarT_ge {i σ sh a k : VExpr} (hi : Tm env Γ i) (hσ : Tm env Γ σ)
    (hsh : Tm env Γ sh) (ha : Tm env Γ a) (hk : Tm env Γ k) (hle : Thm env Γ (k ≤ₒ sh)) :
    Thm env Γ (instT (nthBvarT i σ (S sh)) a k =ₒ nthBvarT i (instListT a k σ) sh) := by
  have h := (instT_nthBvarT_ge_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h hi; onorm_c at s1
  have s2 := Thm.allE s1 hσ; onorm_c at s2
  have s3 := Thm.allE s2 hsh; onorm_c at s3
  have s4 := Thm.allE s3 ha; onorm_c at s4
  have s5 := Thm.allE s4 hk; onorm_c at s5
  exact s5.mp hle

/-- `liftListT 1 k (liftListT m j σ) = liftListT m (S j) (liftListT 1 k σ)` when `k ≤ j`. -/
theorem liftListT_comm_c :
    Thm env [] (∀ₒ σ, ∀ₒ m, ∀ₒ k, ∀ₒ j, k ≤ₒ j →ₒ
      liftListT (lit 1) k (liftListT m j σ) =ₒ liftListT m (S j) (liftListT (lit 1) k σ)) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hkj
  -- ctx: 0: hkj, 1: j, 2: k, 3: m, 4: ih, 5: σ
  refine cases_zero_succ (by otype : Tm env _ (.bvar 5)) (by otype) ?_ ?_
  · ointro_c hσ0
    orw_ [hσ0, liftListT_zero (by otype) (by otype), liftListT_zero (litTy 1) (by otype),
      liftListT_zero (by otype) (by otype)]
  · ointro_c; ointro_c hσS
    olift_c ih; olift_c hkj
    have hσp := eq_succ_pair_of_eq_succ (by otype) (by otype) hσS
    have hlt := snd_lt_of_eq_succ_pair (by otype) (by otype) (by otype) hσp
    have s1 := (Thm.allE ih (by otype : Tm env _ (snd (.bvar 1)))); onorm_c at s1
    have s2 := Thm.allE (Thm.allE (Thm.allE (s1.mp hlt) (by otype : Tm env _ (.bvar 5)))
      (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)); onorm_c at s2
    have hih := s2.mp hkj
    have hc := liftT_liftT_comm (by otype : Tm env _ (.bvar 5)) (by otype : Tm env _ (fst (.bvar 1)))
      (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) hkj
    orw_ [hσp, liftListT_cons (by otype) (by otype) (by otype) (by otype),
      liftListT_cons (litTy 1) (by otype) (by otype) (by otype),
      liftListT_cons (litTy 1) (by otype) (by otype) (by otype),
      liftListT_cons (by otype) (by otype) (by otype) (by otype), hc, hih]

theorem liftListT_comm {m σ k j : VExpr} (hm : Tm env Γ m) (hσ : Tm env Γ σ)
    (hk : Tm env Γ k) (hj : Tm env Γ j) (hkj : Thm env Γ (k ≤ₒ j)) :
    Thm env Γ (liftListT (lit 1) k (liftListT m j σ) =ₒ liftListT m (S j) (liftListT (lit 1) k σ)) := by
  have h := (liftListT_comm_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h hσ; onorm_c at s1
  have s2 := Thm.allE s1 hm; onorm_c at s2
  have s3 := Thm.allE s2 hk; onorm_c at s3
  have s4 := Thm.allE s3 hj; onorm_c at s4
  exact s4.mp hkj

/-- `instListT a k (liftListT 1 k σ) = σ`. -/
theorem instListT_liftListT_self_c :
    Thm env [] (∀ₒ σ, ∀ₒ a, ∀ₒ k, instListT a k (liftListT (lit 1) k σ) =ₒ σ) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c
  refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
  · ointro_c hσ0
    orw_ [hσ0, liftListT_zero (litTy 1) (by otype), instListT_zero (by otype) (by otype)]
  · ointro_c; ointro_c hσS
    olift_c ih
    have hσp := eq_succ_pair_of_eq_succ (by otype) (by otype) hσS
    have hlt := snd_lt_of_eq_succ_pair (by otype) (by otype) (by otype) hσp
    have s1 := Thm.allE ih (by otype : Tm env _ (snd (.bvar 1))); onorm_c at s1
    have hih := Thm.allE (Thm.allE (s1.mp hlt) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))
    onorm_c at hih
    orw_ [hσp, liftListT_cons (litTy 1) (by otype) (by otype) (by otype),
      instListT_cons (by otype) (by otype) (by otype) (by otype),
      instT_liftT_self (by otype) (by otype) (by otype), hih]

theorem instListT_liftListT_self {a k σ : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) (hσ : Tm env Γ σ) :
    Thm env Γ (instListT a k (liftListT (lit 1) k σ) =ₒ σ) := by
  have h := (instListT_liftListT_self_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h hσ; onorm_c at s1
  have s2 := Thm.allE s1 ha; onorm_c at s2
  have s3 := Thm.allE s2 hk; onorm_c at s3
  exact s3

/-- `instListT a (S k) (liftListT 1 j σ) = liftListT 1 j (instListT a k σ)` when `j ≤ k`. -/
theorem instListT_liftListT_lo_c :
    Thm env [] (∀ₒ σ, ∀ₒ a, ∀ₒ j, ∀ₒ k, j ≤ₒ k →ₒ
      instListT a (S k) (liftListT (lit 1) j σ) =ₒ liftListT (lit 1) j (instListT a k σ)) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hjk
  refine cases_zero_succ (by otype : Tm env _ (.bvar 5)) (by otype) ?_ ?_
  · ointro_c hσ0
    orw_ [hσ0, liftListT_zero (litTy 1) (by otype), instListT_zero (by otype) (by otype),
      instListT_zero (by otype) (by otype), liftListT_zero (litTy 1) (by otype)]
  · ointro_c; ointro_c hσS
    olift_c ih; olift_c hjk
    have hσp := eq_succ_pair_of_eq_succ (by otype) (by otype) hσS
    have hlt := snd_lt_of_eq_succ_pair (by otype) (by otype) (by otype) hσp
    have s1 := Thm.allE ih (by otype : Tm env _ (snd (.bvar 1))); onorm_c at s1
    have s2 := Thm.allE (Thm.allE (Thm.allE (s1.mp hlt) (by otype : Tm env _ (.bvar 5)))
      (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3)); onorm_c at s2
    have hih := s2.mp hjk
    have hlo := instT_liftT_lo (by otype : Tm env _ (fst (.bvar 1))) (by otype : Tm env _ (.bvar 5))
      (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) hjk
    orw_ [hσp, liftListT_cons (litTy 1) (by otype) (by otype) (by otype),
      instListT_cons (by otype) (by otype) (by otype) (by otype),
      instListT_cons (by otype) (by otype) (by otype) (by otype),
      liftListT_cons (litTy 1) (by otype) (by otype) (by otype), hlo, hih]

theorem instListT_liftListT_lo {σ a j k : VExpr} (hσ : Tm env Γ σ) (ha : Tm env Γ a)
    (hj : Tm env Γ j) (hk : Tm env Γ k) (hjk : Thm env Γ (j ≤ₒ k)) :
    Thm env Γ (instListT a (S k) (liftListT (lit 1) j σ) =ₒ liftListT (lit 1) j (instListT a k σ)) := by
  have h := (instListT_liftListT_lo_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h hσ; onorm_c at s1
  have s2 := Thm.allE s1 ha; onorm_c at s2
  have s3 := Thm.allE s2 hj; onorm_c at s3
  have s4 := Thm.allE s3 hk; onorm_c at s4
  exact s4.mp hjk

end ListLemmas

/-! ### Part 3: Level-0 parameter instantiation (`instL1LvlT`, `instL1LsT`, `instL1T`) -/

def instL1LvlStep : VExpr :=
  .lam fn2Ty (.lam nat (.lam nat (
    let l := VExpr.bvar 1
    let v := VExpr.bvar 0
    let m := sub l (lit 1)
    let r := mod 4 m
    let x := div 4 m
    let rc := fun a b => VExpr.app (.app (.bvar 2) a) b
    ifzT l zero <|
      ifzT r (tagT 4 1 (rc x v)) <|
      ifzT (sub r (lit 1)) (tagT 4 2 (pair (rc (fst x) v) (rc (snd x) v))) <|
      ifzT (sub r (lit 2)) (tagT 4 3 (pair (rc (fst x) v) (rc (snd x) v))) <|
      ifzT x v l)))

/-- Substitute `.param 0 ↦ v` in an encoded `VLevel`. -/
def instL1LvlT (l v : VExpr) : VExpr := srecFn instL1LvlStep l v

def instL1LsStep : VExpr :=
  .lam fn2Ty (.lam nat (.lam nat (
    let ls := VExpr.bvar 1
    let v := VExpr.bvar 0
    let rc := fun a b => VExpr.app (.app (.bvar 2) a) b
    ifzT ls zero (S (pair (instL1LvlT (hdL ls) v) (rc (tlL ls) v))))))

/-- Map `instL1LvlT · v` across an encoded level list `ls`. -/
def instL1LsT (ls v : VExpr) : VExpr := srecFn instL1LsStep ls v

def instL1Step : VExpr :=
  .lam fn2Ty (.lam nat (.lam nat (
    let e := VExpr.bvar 1
    let v := VExpr.bvar 0
    let x := div 7 e
    let r := mod 7 e
    let rc := fun a b => VExpr.app (.app (.bvar 2) a) b
    disp7 r
      e
      (sortE (instL1LvlT x v))
      (constE (fst x) (instL1LsT (snd x) v))
      (appE (rc (fst x) v) (rc (snd x) v))
      (lamE (rc (fst x) v) (rc (snd x) v))
      (piE (rc (fst x) v) (rc (snd x) v))
      (projE (fst x) (fst (snd x)) (rc (snd (snd x)) v)))))

/-- Substitute `.param 0 ↦ v` in all universe levels of an encoded `VExpr`. -/
def instL1T (e v : VExpr) : VExpr := srecFn instL1Step e v

section InstL1SimpTy
private theorem inert_instL1LvlStep : Inert instL1LvlStep :=
  inert_of_lift1_eq (by
    simp only [instL1LvlStep, div, mod, tagT, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN,
      ifzT_liftN, add_liftN, mul_liftN, lit_liftN, zero_liftN, app2_liftN, fn_liftN,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem inert_instL1LsStep : Inert instL1LsStep :=
  inert_of_lift1_eq (by
    simp only [instL1LsStep, instL1LvlT, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, ifzT_liftN,
      srecFn_liftN inert_instL1LvlStep, hdL_liftN, tlL_liftN, zero_liftN, S_liftN,
      app2_liftN, fn_liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem inert_instL1Step : Inert instL1Step :=
  inert_of_lift1_eq (by
    simp only [instL1Step, instL1LvlT, instL1LsT, div, mod, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, disp7_liftN,
      sortE_liftN, constE_liftN, appE_liftN, lamE_liftN, piE_liftN, projE_liftN,
      srecFn_liftN inert_instL1LvlStep, srecFn_liftN inert_instL1LsStep,
      app2_liftN, fn_liftN, zero_liftN,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem instL1LvlT_liftN {l v : VExpr} {m k : Nat} :
    (instL1LvlT l v).liftN m k = instL1LvlT (l.liftN m k) (v.liftN m k) :=
  srecFn_liftN inert_instL1LvlStep m k

@[obj_simp] theorem instL1LvlT_inst {l v x : VExpr} {k : Nat} :
    (instL1LvlT l v).inst x k = instL1LvlT (l.inst x k) (v.inst x k) :=
  srecFn_inst inert_instL1LvlStep k

@[obj_simp] theorem instL1LsT_liftN {ls v : VExpr} {m k : Nat} :
    (instL1LsT ls v).liftN m k = instL1LsT (ls.liftN m k) (v.liftN m k) :=
  srecFn_liftN inert_instL1LsStep m k

@[obj_simp] theorem instL1LsT_inst {ls v x : VExpr} {k : Nat} :
    (instL1LsT ls v).inst x k = instL1LsT (ls.inst x k) (v.inst x k) :=
  srecFn_inst inert_instL1LsStep k

@[obj_simp] theorem instL1T_liftN {e v : VExpr} {m k : Nat} :
    (instL1T e v).liftN m k = instL1T (e.liftN m k) (v.liftN m k) :=
  srecFn_liftN inert_instL1Step m k

@[obj_simp] theorem instL1T_inst {e v x : VExpr} {k : Nat} :
    (instL1T e v).inst x k = instL1T (e.inst x k) (v.inst x k) :=
  srecFn_inst inert_instL1Step k

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

private theorem instL1LvlStep_body_ty {Δ : List VExpr} :
    Tm env (nat :: nat :: fn2Ty :: Δ)
      (ifzT (.bvar 1) zero <|
        ifzT (mod 4 (sub (.bvar 1) (lit 1))) (tagT 4 1 (.app (.app (.bvar 2) (div 4 (sub (.bvar 1) (lit 1)))) (.bvar 0))) <|
        ifzT (sub (mod 4 (sub (.bvar 1) (lit 1))) (lit 1)) (tagT 4 2 (pair (.app (.app (.bvar 2) (fst (div 4 (sub (.bvar 1) (lit 1))))) (.bvar 0)) (.app (.app (.bvar 2) (snd (div 4 (sub (.bvar 1) (lit 1))))) (.bvar 0)))) <|
        ifzT (sub (mod 4 (sub (.bvar 1) (lit 1))) (lit 2)) (tagT 4 3 (pair (.app (.app (.bvar 2) (fst (div 4 (sub (.bvar 1) (lit 1))))) (.bvar 0)) (.app (.app (.bvar 2) (snd (div 4 (sub (.bvar 1) (lit 1))))) (.bvar 0)))) <|
        ifzT (div 4 (sub (.bvar 1) (lit 1))) (.bvar 0) (.bvar 1)) := by
  have htag4 : ∀ (t : Nat) {u : VExpr}, Tm env (nat :: nat :: fn2Ty :: Δ) u →
      Tm env (nat :: nat :: fn2Ty :: Δ) (tagT 4 t u) := fun t {_} hu => by
    unfold tagT; exact addTy (mulTy (litTy 4) hu) (litTy t)
  refine ifzTTy (by otype) Obj.zeroTy (ifzTTy (by otype) (htag4 1 (app2_bvar2_ty (by otype) (by otype)))
    (ifzTTy (by otype) (htag4 2 (app2Ty (fnTy _) (app2_bvar2_ty (by otype) (by otype)) (app2_bvar2_ty (by otype) (by otype))))
      (ifzTTy (by otype) (htag4 3 (app2Ty (fnTy _) (app2_bvar2_ty (by otype) (by otype)) (app2_bvar2_ty (by otype) (by otype))))
        (ifzTTy (by otype) (by otype) (by otype)))))

private theorem instL1LvlStep_ty : env.HasType [] instL1LvlStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT instL1LvlStep_body_ty))

theorem instL1LvlTTy {l v : VExpr} (hl : Tm env Γ l) (hv : Tm env Γ v) :
    Tm env Γ (instL1LvlT l v) := srecFn_ty instL1LvlStep_ty hl hv

private theorem instL1LsStep_body_ty {Δ : List VExpr} :
    Tm env (nat :: nat :: fn2Ty :: Δ)
      (ifzT (.bvar 1) zero (S (pair (instL1LvlT (hdL (.bvar 1)) (.bvar 0)) (.app (.app (.bvar 2) (tlL (.bvar 1))) (.bvar 0))))) :=
  ifzTTy (by otype) Obj.zeroTy (STy (app2Ty (fnTy _) (app2_bvar2_ty (by otype) (by otype)) (instL1LvlTTy (by otype) (by otype))))

private theorem instL1LsStep_ty : env.HasType [] instL1LsStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT instL1LsStep_body_ty))

theorem instL1LsTTy {ls v : VExpr} (hls : Tm env Γ ls) (hv : Tm env Γ v) :
    Tm env Γ (instL1LsT ls v) := srecFn_ty instL1LsStep_ty hls hv

private theorem instL1Step_body_ty {Δ : List VExpr} :
    Tm env (nat :: nat :: fn2Ty :: Δ)
      (disp7 (mod 7 (.bvar 1))
        (.bvar 1)
        (sortE (instL1LvlT (div 7 (.bvar 1)) (.bvar 0)))
        (constE (fst (div 7 (.bvar 1))) (instL1LsT (snd (div 7 (.bvar 1))) (.bvar 0)))
        (appE (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) (.bvar 0)) (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) (.bvar 0)))
        (lamE (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) (.bvar 0)) (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) (.bvar 0)))
        (piE (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) (.bvar 0)) (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) (.bvar 0)))
        (projE (fst (div 7 (.bvar 1))) (fst (snd (div 7 (.bvar 1)))) (.app (.app (.bvar 2) (snd (snd (div 7 (.bvar 1))))) (.bvar 0)))) :=
  disp7Ty (by otype) (by otype)
    (sortETy (instL1LvlTTy (by otype) (by otype)))
    (constETy (by otype) (instL1LsTTy (by otype) (by otype)))
    (appETy (app2_bvar2_ty (by otype) (by otype)) (app2_bvar2_ty (by otype) (by otype)))
    (lamETy (app2_bvar2_ty (by otype) (by otype)) (app2_bvar2_ty (by otype) (by otype)))
    (piETy (app2_bvar2_ty (by otype) (by otype)) (app2_bvar2_ty (by otype) (by otype)))
    (projETy (by otype) (by otype) (app2_bvar2_ty (by otype) (by otype)))

private theorem instL1Step_ty : env.HasType [] instL1Step (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT instL1Step_body_ty))

theorem instL1TTy {e v : VExpr} (he : Tm env Γ e) (hv : Tm env Γ v) :
    Tm env Γ (instL1T e v) := srecFn_ty instL1Step_ty he hv

end Ty
end InstL1SimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine instL1LvlTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine instL1LsTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine instL1TTy ?_ ?_) <;> otype))

section InstL1Lemmas
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

private theorem div4_lt_succ {m : VExpr} (hm : Tm env Γ m) :
    Thm env Γ (div 4 m <ₒ S m) := by
  have hd := Thm.conjE1 (by otype) (by otype) (div_mod_spec (k := 4) (by decide) hm)
  have hle : Thm env Γ (div 4 m ≤ₒ m) := by
    have h1 : Thm env Γ (div 4 m ≤ₒ mul (lit 4) (div 4 m)) := by
      have : Thm env Γ (mul (lit 4) (div 4 m) =ₒ add (div 4 m) (mul (lit 3) (div 4 m))) := by
        rw [show lit 4 = S (lit 3) from rfl]; orw_ [succ_mul (litTy 3) (by otype), add_comm]
      orw_ [this]; exact le_add_right (by otype) (by otype)
    have h2 : Thm env Γ (mul (lit 4) (div 4 m) ≤ₒ m) := by
      have h := le_add_right (by otype : Tm env Γ (mul (lit 4) (div 4 m))) (by otype : Tm env Γ (mod 4 m))
      orw_ [← hd] at h; exact h
    exact le_trans (by otype) (by otype) hm h1 h2
  exact lt_succ_of_le (by otype) hm hle

private theorem tag4_congr (t : Nat) {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (h : Thm env Γ (a =ₒ b)) : Thm env Γ (tagT 4 t a =ₒ tagT 4 t b) := by
  unfold tagT; orw_ [h]

theorem instL1LvlT_unfold {l v : VExpr} (hl : Tm env Γ l) (hv : Tm env Γ v) :
    Thm env Γ (instL1LvlT l v =ₒ
      ifzT l zero (
        ifzT (mod 4 (sub l (lit 1))) (tagT 4 1 (instL1LvlT (div 4 (sub l (lit 1))) v)) (
        ifzT (sub (mod 4 (sub l (lit 1))) (lit 1)) (tagT 4 2 (pair (instL1LvlT (fst (div 4 (sub l (lit 1)))) v) (instL1LvlT (snd (div 4 (sub l (lit 1)))) v))) (
        ifzT (sub (mod 4 (sub l (lit 1))) (lit 2)) (tagT 4 3 (pair (instL1LvlT (fst (div 4 (sub l (lit 1)))) v) (instL1LvlT (snd (div 4 (sub l (lit 1)))) v))) (
        ifzT (div 4 (sub l (lit 1))) v l))))) := by
  have hext : ∀ {Δ : List VExpr} {f g e v' : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ v' →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ w, .app (.app f.lift.lift e') w =ₒ .app (.app g.lift.lift e') w) →
      Thm env Δ (.app (.app (.app instL1LvlStep f) e) v' =ₒ .app (.app (.app instL1LvlStep g) e) v') := by
    intro Δ f g e v' hf hg he hv' hagree
    have bf := beta_srecFn instL1LvlStep_body_ty hf he hv'
    have bg := beta_srecFn instL1LvlStep_body_ty hg he hv'
    simp only [div_inst', mod_inst', fst_inst', snd_inst', pair_inst_nr, tagT, ifzT_inst, zero_inst,
      sub_inst, add_inst, mul_inst, lit_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
      Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at bf bg
    have mkT : ∀ {Δ' : List VExpr} {h e' w : VExpr}, env.HasType Δ' h fn2Ty → Tm env Δ' e' → Tm env Δ' w →
        Tm env Δ' (ifzT e' zero (ifzT (mod 4 (sub e' (lit 1))) (tagT 4 1 (.app (.app h (div 4 (sub e' (lit 1)))) w))
          (ifzT (sub (mod 4 (sub e' (lit 1))) (lit 1)) (tagT 4 2 (pair (.app (.app h (fst (div 4 (sub e' (lit 1))))) w) (.app (.app h (snd (div 4 (sub e' (lit 1))))) w)))
            (ifzT (sub (mod 4 (sub e' (lit 1))) (lit 2)) (tagT 4 3 (pair (.app (.app h (fst (div 4 (sub e' (lit 1))))) w) (.app (.app h (snd (div 4 (sub e' (lit 1))))) w)))
              (ifzT (div 4 (sub e' (lit 1))) w e'))))) := fun hh he' hw => by
      refine ifzTTy he' Obj.zeroTy (ifzTTy (by otype) (by unfold tagT; exact addTy (mulTy (litTy 4) (app2_fn_ty' hh (by otype) hw)) (litTy 1))
        (ifzTTy (by otype) (by unfold tagT; exact addTy (mulTy (litTy 4) (app2Ty (fnTy _) (app2_fn_ty' hh (by otype) hw) (app2_fn_ty' hh (by otype) hw))) (litTy 2))
          (ifzTTy (by otype) (by unfold tagT; exact addTy (mulTy (litTy 4) (app2Ty (fnTy _) (app2_fn_ty' hh (by otype) hw) (app2_fn_ty' hh (by otype) hw))) (litTy 3)) (by otype))))
    have htf := mkT hf he hv'
    have htg := mkT hg he hv'
    have hmid : Thm env Δ
        (ifzT e zero (ifzT (mod 4 (sub e (lit 1))) (tagT 4 1 (.app (.app f (div 4 (sub e (lit 1)))) v'))
          (ifzT (sub (mod 4 (sub e (lit 1))) (lit 1)) (tagT 4 2 (pair (.app (.app f (fst (div 4 (sub e (lit 1))))) v') (.app (.app f (snd (div 4 (sub e (lit 1))))) v')))
            (ifzT (sub (mod 4 (sub e (lit 1))) (lit 2)) (tagT 4 3 (pair (.app (.app f (fst (div 4 (sub e (lit 1))))) v') (.app (.app f (snd (div 4 (sub e (lit 1))))) v')))
              (ifzT (div 4 (sub e (lit 1))) v' e)))) =ₒ
         ifzT e zero (ifzT (mod 4 (sub e (lit 1))) (tagT 4 1 (.app (.app g (div 4 (sub e (lit 1)))) v'))
          (ifzT (sub (mod 4 (sub e (lit 1))) (lit 1)) (tagT 4 2 (pair (.app (.app g (fst (div 4 (sub e (lit 1))))) v') (.app (.app g (snd (div 4 (sub e (lit 1))))) v')))
            (ifzT (sub (mod 4 (sub e (lit 1))) (lit 2)) (tagT 4 3 (pair (.app (.app g (fst (div 4 (sub e (lit 1))))) v') (.app (.app g (snd (div 4 (sub e (lit 1))))) v')))
              (ifzT (div 4 (sub e (lit 1))) v' e))))) := by
      refine cases_zero_succ he (EqNTy htf htg) ?_ ?_
      · ointro_c he0
        let Δ1 := (e =ₒ zero) :: Δ
        have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
        have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
        have hb1 : Tm env Δ1 (ifzT (mod 4 (sub e.lift (lit 1))) (tagT 4 1 (.app (.app f.lift (div 4 (sub e.lift (lit 1)))) v'.lift))
          (ifzT (sub (mod 4 (sub e.lift (lit 1))) (lit 1)) (tagT 4 2 (pair (.app (.app f.lift (fst (div 4 (sub e.lift (lit 1))))) v'.lift) (.app (.app f.lift (snd (div 4 (sub e.lift (lit 1))))) v'.lift)))
            (ifzT (sub (mod 4 (sub e.lift (lit 1))) (lit 2)) (tagT 4 3 (pair (.app (.app f.lift (fst (div 4 (sub e.lift (lit 1))))) v'.lift) (.app (.app f.lift (snd (div 4 (sub e.lift (lit 1))))) v'.lift)))
              (ifzT (div 4 (sub e.lift (lit 1))) v'.lift e.lift)))) :=
          ifzTTy (by otype) (by unfold tagT; exact addTy (mulTy (litTy 4) (app2_fn_ty' hf1 (by otype) (by otype))) (litTy 1))
            (ifzTTy (by otype) (by unfold tagT; exact addTy (mulTy (litTy 4) (app2Ty (fnTy _) (app2_fn_ty' hf1 (by otype) (by otype)) (app2_fn_ty' hf1 (by otype) (by otype)))) (litTy 2))
              (ifzTTy (by otype) (by unfold tagT; exact addTy (mulTy (litTy 4) (app2Ty (fnTy _) (app2_fn_ty' hf1 (by otype) (by otype)) (app2_fn_ty' hf1 (by otype) (by otype)))) (litTy 3)) (by otype)))
        have hb2 : Tm env Δ1 (ifzT (mod 4 (sub e.lift (lit 1))) (tagT 4 1 (.app (.app g.lift (div 4 (sub e.lift (lit 1)))) v'.lift))
          (ifzT (sub (mod 4 (sub e.lift (lit 1))) (lit 1)) (tagT 4 2 (pair (.app (.app g.lift (fst (div 4 (sub e.lift (lit 1))))) v'.lift) (.app (.app g.lift (snd (div 4 (sub e.lift (lit 1))))) v'.lift)))
            (ifzT (sub (mod 4 (sub e.lift (lit 1))) (lit 2)) (tagT 4 3 (pair (.app (.app g.lift (fst (div 4 (sub e.lift (lit 1))))) v'.lift) (.app (.app g.lift (snd (div 4 (sub e.lift (lit 1))))) v'.lift)))
              (ifzT (div 4 (sub e.lift (lit 1))) v'.lift e.lift)))) :=
          ifzTTy (by otype) (by unfold tagT; exact addTy (mulTy (litTy 4) (app2_fn_ty' hg1 (by otype) (by otype))) (litTy 1))
            (ifzTTy (by otype) (by unfold tagT; exact addTy (mulTy (litTy 4) (app2Ty (fnTy _) (app2_fn_ty' hg1 (by otype) (by otype)) (app2_fn_ty' hg1 (by otype) (by otype)))) (litTy 2))
              (ifzTTy (by otype) (by unfold tagT; exact addTy (mulTy (litTy 4) (app2Ty (fnTy _) (app2_fn_ty' hg1 (by otype) (by otype)) (app2_fn_ty' hg1 (by otype) (by otype)))) (litTy 3)) (by otype)))
        have h1 := ifzT_eq_zero (by otype : Tm env Δ1 e.lift) Obj.zeroTy hb1 he0
        have h2 := ifzT_eq_zero (by otype : Tm env Δ1 e.lift) Obj.zeroTy hb2 he0
        have hr := Thm.trans (mkT hf1 (by otype) (by otype)) Obj.zeroTy (mkT hg1 (by otype) (by otype)) h1
          (Thm.symm (mkT hg1 (by otype) (by otype)) Obj.zeroTy h2)
        simpa only [Δ1, VExpr_lift_nr, obj_simp] using hr
      · ointro_c; ointro_c heS
        let Δ2 := (e.lift =ₒ S (.bvar 0)) :: nat :: Δ
        have hf2 : env.HasType Δ2 f.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hf.weak (B := nat)).weak
        have hg2 : env.HasType Δ2 g.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hg.weak (B := nat)).weak
        have he2 : Tm env Δ2 e.lift.lift := weakNat (weakNat he)
        have hv2 : Tm env Δ2 v'.lift.lift := weakNat (weakNat hv')
        have hlt_x : Thm env Δ2 (div 4 (sub e.lift.lift (lit 1)) <ₒ e.lift.lift) := by
          orw_ [heS, sub_one_succ (by otype)]; exact div4_lt_succ (by otype)
        have hlt_f : Thm env Δ2 (fst (div 4 (sub e.lift.lift (lit 1))) <ₒ e.lift.lift) :=
          lt_of_le_of_lt (by otype) (by otype) he2 (Obj.fst_le (by otype)) hlt_x
        have hlt_s : Thm env Δ2 (snd (div 4 (sub e.lift.lift (lit 1))) <ₒ e.lift.lift) :=
          lt_of_le_of_lt (by otype) (by otype) he2 (Obj.snd_le (by otype)) hlt_x
        have hag2 := weaken_agree2 (A := nat) (B := e.lift =ₒ S (.bvar 0)) hagree
        have eqx := agree_at (by otype) hv2 hag2 hlt_x
        have eqf := agree_at (by otype) hv2 hag2 hlt_f
        have eqs := agree_at (by otype) hv2 hag2 hlt_s
        have eqp := FriedmanEr.pair_congr (app2_fn_ty' hf2 (by otype) hv2) (app2_fn_ty' hg2 (by otype) hv2)
          (app2_fn_ty' hf2 (by otype) hv2) (app2_fn_ty' hg2 (by otype) hv2) eqf eqs
        have htag4 : ∀ (t : Nat) {u : VExpr}, Tm env Δ2 u → Tm env Δ2 (tagT 4 t u) := fun t {_} hu => by
          unfold tagT; exact addTy (mulTy (litTy 4) hu) (litTy t)
        have hpf2 : Tm env Δ2 (pair (.app (.app f.lift.lift (fst (div 4 (sub e.lift.lift (lit 1))))) v'.lift.lift) (.app (.app f.lift.lift (snd (div 4 (sub e.lift.lift (lit 1))))) v'.lift.lift)) :=
          app2Ty (fnTy _) (app2_fn_ty' hf2 (by otype) hv2) (app2_fn_ty' hf2 (by otype) hv2)
        have hpg2 : Tm env Δ2 (pair (.app (.app g.lift.lift (fst (div 4 (sub e.lift.lift (lit 1))))) v'.lift.lift) (.app (.app g.lift.lift (snd (div 4 (sub e.lift.lift (lit 1))))) v'.lift.lift)) :=
          app2Ty (fnTy _) (app2_fn_ty' hg2 (by otype) hv2) (app2_fn_ty' hg2 (by otype) hv2)
        have hxf2 : Tm env Δ2 (.app (.app f.lift.lift (div 4 (sub e.lift.lift (lit 1)))) v'.lift.lift) := app2_fn_ty' hf2 (by otype) hv2
        have hxg2 : Tm env Δ2 (.app (.app g.lift.lift (div 4 (sub e.lift.lift (lit 1)))) v'.lift.lift) := app2_fn_ty' hg2 (by otype) hv2
        have t3f := ifzTTy (by otype : Tm env Δ2 (sub (mod 4 (sub e.lift.lift (lit 1))) (lit 2))) (htag4 3 hpf2) (by otype : Tm env Δ2 (ifzT (div 4 (sub e.lift.lift (lit 1))) v'.lift.lift e.lift.lift))
        have t3g := ifzTTy (by otype : Tm env Δ2 (sub (mod 4 (sub e.lift.lift (lit 1))) (lit 2))) (htag4 3 hpg2) (by otype : Tm env Δ2 (ifzT (div 4 (sub e.lift.lift (lit 1))) v'.lift.lift e.lift.lift))
        have t2f := ifzTTy (by otype : Tm env Δ2 (sub (mod 4 (sub e.lift.lift (lit 1))) (lit 1))) (htag4 2 hpf2) t3f
        have t2g := ifzTTy (by otype : Tm env Δ2 (sub (mod 4 (sub e.lift.lift (lit 1))) (lit 1))) (htag4 2 hpg2) t3g
        have t1f := ifzTTy (by otype : Tm env Δ2 (mod 4 (sub e.lift.lift (lit 1)))) (htag4 1 hxf2) t2f
        have t1g := ifzTTy (by otype : Tm env Δ2 (mod 4 (sub e.lift.lift (lit 1)))) (htag4 1 hxg2) t2g
        have h3 := ifzT_congr_a (by otype : Tm env Δ2 (sub (mod 4 (sub e.lift.lift (lit 1))) (lit 2)))
          (htag4 3 hpf2) (htag4 3 hpg2)
          (by otype : Tm env Δ2 (ifzT (div 4 (sub e.lift.lift (lit 1))) v'.lift.lift e.lift.lift))
          (tag4_congr 3 hpf2 hpg2 eqp)
        have h2 := ifzT_congr (by otype : Tm env Δ2 (sub (mod 4 (sub e.lift.lift (lit 1))) (lit 1)))
          (htag4 2 hpf2) (htag4 2 hpg2) t3f t3g (tag4_congr 2 hpf2 hpg2 eqp) h3
        have h1 := ifzT_congr (by otype : Tm env Δ2 (mod 4 (sub e.lift.lift (lit 1))))
          (htag4 1 hxf2) (htag4 1 hxg2) t2f t2g (tag4_congr 1 hxf2 hxg2 eqx) h2
        have hr := ifzT_congr_b he2 Obj.zeroTy t1f t1g h1
        simpa only [Δ2, VExpr_lift_nr, obj_simp] using hr
    exact Thm.trans (srecStep_app_ty instL1LvlStep_ty hf he hv') htf (srecStep_app_ty instL1LvlStep_ty hg he hv')
      bf (Thm.trans htf htg (srecStep_app_ty instL1LvlStep_ty hg he hv') hmid (Thm.symm (srecStep_app_ty instL1LvlStep_ty hg he hv') htg bg))
  have hu := srecFn_unfold inert_instL1LvlStep instL1LvlStep_ty hext hl hv
  have hb := beta_srecFn instL1LvlStep_body_ty (srecFnLam_ty instL1LvlStep_ty) hl hv
  simp only [div_inst', mod_inst', fst_inst', snd_inst', pair_inst_nr, tagT, ifzT_inst, zero_inst,
    sub_inst, add_inst, mul_inst, lit_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at hb
  have h1 : Thm env Γ (.app (.app (srecFnLam instL1LvlStep) (div 4 (sub l (lit 1)))) v =ₒ instL1LvlT (div 4 (sub l (lit 1))) v) :=
    srecLam_app inert_instL1LvlStep instL1LvlStep_ty (by otype : Tm env Γ (div 4 (sub l (lit 1)))) hv
  have h2 : Thm env Γ (.app (.app (srecFnLam instL1LvlStep) (fst (div 4 (sub l (lit 1))))) v =ₒ instL1LvlT (fst (div 4 (sub l (lit 1)))) v) :=
    srecLam_app inert_instL1LvlStep instL1LvlStep_ty (by otype : Tm env Γ (fst (div 4 (sub l (lit 1))))) hv
  have h3 : Thm env Γ (.app (.app (srecFnLam instL1LvlStep) (snd (div 4 (sub l (lit 1))))) v =ₒ instL1LvlT (snd (div 4 (sub l (lit 1)))) v) :=
    srecLam_app inert_instL1LvlStep instL1LvlStep_ty (by otype : Tm env Γ (snd (div 4 (sub l (lit 1))))) hv
  have fl := srecFnLam_ty (env := env) (Γ := Γ) instL1LvlStep_ty
  have htag4 : ∀ (t : Nat) {u : VExpr}, Tm env Γ u → Tm env Γ (tagT 4 t u) := fun t {_} hu => by
    unfold tagT; exact addTy (mulTy (litTy 4) hu) (litTy t)
  have hpf : Tm env Γ (pair (.app (.app (srecFnLam instL1LvlStep) (fst (div 4 (sub l (lit 1))))) v) (.app (.app (srecFnLam instL1LvlStep) (snd (div 4 (sub l (lit 1))))) v)) :=
    app2Ty (fnTy pairC) (app2_fn_ty' fl (by otype) hv) (app2_fn_ty' fl (by otype) hv)
  have hpr : Tm env Γ (pair (instL1LvlT (fst (div 4 (sub l (lit 1)))) v) (instL1LvlT (snd (div 4 (sub l (lit 1)))) v)) := by otype
  have hxf : Tm env Γ (.app (.app (srecFnLam instL1LvlStep) (div 4 (sub l (lit 1)))) v) := app2_fn_ty' fl (by otype) hv
  have hxr : Tm env Γ (instL1LvlT (div 4 (sub l (lit 1))) v) := by otype
  have t3 := ifzTTy (by otype : Tm env Γ (sub (mod 4 (sub l (lit 1))) (lit 2))) (htag4 3 hpf) (by otype : Tm env Γ (ifzT (div 4 (sub l (lit 1))) v l))
  have t3r := ifzTTy (by otype : Tm env Γ (sub (mod 4 (sub l (lit 1))) (lit 2))) (htag4 3 hpr) (by otype : Tm env Γ (ifzT (div 4 (sub l (lit 1))) v l))
  have t2 := ifzTTy (by otype : Tm env Γ (sub (mod 4 (sub l (lit 1))) (lit 1))) (htag4 2 hpf) t3
  have t2r := ifzTTy (by otype : Tm env Γ (sub (mod 4 (sub l (lit 1))) (lit 1))) (htag4 2 hpr) t3r
  have t1 := ifzTTy (by otype : Tm env Γ (mod 4 (sub l (lit 1)))) (htag4 1 hxf) t2
  have t1r := ifzTTy (by otype : Tm env Γ (mod 4 (sub l (lit 1)))) (htag4 1 hxr) t2r
  have hp := FriedmanEr.pair_congr (app2_fn_ty' fl (by otype) hv) (by otype) (app2_fn_ty' fl (by otype) hv) (by otype) h2 h3
  have hc3 := ifzT_congr_a (by otype : Tm env Γ (sub (mod 4 (sub l (lit 1))) (lit 2))) (htag4 3 hpf) (htag4 3 hpr)
    (by otype : Tm env Γ (ifzT (div 4 (sub l (lit 1))) v l)) (tag4_congr 3 hpf hpr hp)
  have hc2 := ifzT_congr (by otype : Tm env Γ (sub (mod 4 (sub l (lit 1))) (lit 1))) (htag4 2 hpf) (htag4 2 hpr)
    t3 t3r (tag4_congr 2 hpf hpr hp) hc3
  have hc1 := ifzT_congr (by otype : Tm env Γ (mod 4 (sub l (lit 1)))) (htag4 1 hxf) (htag4 1 hxr)
    t2 t2r (tag4_congr 1 hxf hxr h1) hc2
  have hc0 := ifzT_congr_b hl Obj.zeroTy t1 t1r hc1
  exact Thm.trans (instL1LvlTTy hl hv) (srecStep_app_ty instL1LvlStep_ty fl hl hv) (ifzTTy hl Obj.zeroTy t1r)
    hu (Thm.trans (srecStep_app_ty instL1LvlStep_ty fl hl hv) (ifzTTy hl Obj.zeroTy t1) (ifzTTy hl Obj.zeroTy t1r) hb hc0)

theorem instL1LvlT_zero {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1LvlT zero v =ₒ zero) := by
  orw_ [instL1LvlT_unfold Obj.zeroTy hv, ifzT_zero Obj.zeroTy (by otype)]

theorem instL1LvlT_succ {l v : VExpr} (hl : Tm env Γ l) (hv : Tm env Γ v) :
    Thm env Γ (instL1LvlT (tagT 4 1 l) v =ₒ tagT 4 1 (instL1LvlT l v)) := by
  have hpos : Thm env Γ (tagT 4 1 l =ₒ S (mul (lit 4) l)) := by
    unfold tagT; rw [show lit 1 = S zero from rfl]; orw_ [add_succ, add_zero]
  have hsub : Thm env Γ (sub (tagT 4 1 l) (lit 1) =ₒ tagT 4 0 l) := by
    unfold tagT at hpos ⊢; orw_ [hpos, sub_one_succ, add_zero]
  have hmod : Thm env Γ (mod 4 (sub (tagT 4 1 l) (lit 1)) =ₒ zero) := by
    have hm := mod_tag (env := env) (Γ := Γ) (k := 4) (by decide) hl (litTy 0) (lit_lt (by decide))
    rw [lit_zero] at hm; unfold tagT at hsub; rw [lit_zero] at hsub
    orw_ [hsub, hm]
  have hdiv : Thm env Γ (div 4 (sub (tagT 4 1 l) (lit 1)) =ₒ l) := by
    have hd := div_tag (env := env) (Γ := Γ) (k := 4) (by decide) hl (litTy 0) (lit_lt (by decide))
    rw [lit_zero] at hd; unfold tagT at hsub; rw [lit_zero] at hsub
    orw_ [hsub, hd]
  orw_ [instL1LvlT_unfold (by otype) hv, ifzT_eq_succ (by otype) (by otype) Obj.zeroTy (by otype) hpos,
    hmod, hdiv, ifzT_zero]

theorem instL1LvlT_max {a b v : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hv : Tm env Γ v) :
    Thm env Γ (instL1LvlT (tagT 4 2 (pair a b)) v =ₒ tagT 4 2 (pair (instL1LvlT a v) (instL1LvlT b v))) := by
  have hpos : Thm env Γ (tagT 4 2 (pair a b) =ₒ S (tagT 4 1 (pair a b))) := by
    unfold tagT; rw [show lit 2 = S (lit 1) from rfl]; exact add_succ (by otype) (litTy 1)
  have hsub : Thm env Γ (sub (tagT 4 2 (pair a b)) (lit 1) =ₒ tagT 4 1 (pair a b)) := by
    orw_ [hpos, sub_one_succ]
  have hmod : Thm env Γ (mod 4 (sub (tagT 4 2 (pair a b)) (lit 1)) =ₒ lit 1) := by
    have hm := mod_tag (env := env) (Γ := Γ) (k := 4) (by decide) (by otype : Tm env Γ (pair a b)) (litTy 1) (lit_lt (by decide))
    orw_ [hsub, hm]
  have hdiv : Thm env Γ (div 4 (sub (tagT 4 2 (pair a b)) (lit 1)) =ₒ pair a b) := by
    have hd := div_tag (env := env) (Γ := Γ) (k := 4) (by decide) (by otype : Tm env Γ (pair a b)) (litTy 1) (lit_lt (by decide))
    orw_ [hsub, hd]
  have h1S : Thm env Γ (lit 1 =ₒ S zero) := Thm.refl (litTy 1)
  orw_ [instL1LvlT_unfold (by otype) hv, ifzT_eq_succ (by otype) (by otype) Obj.zeroTy (by otype) hpos, hmod, hdiv,
    ifzT_eq_succ (litTy 1) Obj.zeroTy (by otype) (by otype) h1S, lit_sub 1 1, ifzT_zero, fst_pair ha hb, snd_pair ha hb]

theorem instL1LvlT_imax {a b v : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hv : Tm env Γ v) :
    Thm env Γ (instL1LvlT (imaxLT a b) v =ₒ imaxLT (instL1LvlT a v) (instL1LvlT b v)) := by
  unfold imaxLT
  have hpos : Thm env Γ (tagT 4 3 (pair a b) =ₒ S (tagT 4 2 (pair a b))) := by
    unfold tagT; rw [show lit 3 = S (lit 2) from rfl]; exact add_succ (by otype) (litTy 2)
  have hsub : Thm env Γ (sub (tagT 4 3 (pair a b)) (lit 1) =ₒ tagT 4 2 (pair a b)) := by
    orw_ [hpos, sub_one_succ]
  have hmod : Thm env Γ (mod 4 (sub (tagT 4 3 (pair a b)) (lit 1)) =ₒ lit 2) := by
    have hm := mod_tag (env := env) (Γ := Γ) (k := 4) (by decide) (by otype : Tm env Γ (pair a b)) (litTy 2) (lit_lt (by decide))
    orw_ [hsub, hm]
  have hdiv : Thm env Γ (div 4 (sub (tagT 4 3 (pair a b)) (lit 1)) =ₒ pair a b) := by
    have hd := div_tag (env := env) (Γ := Γ) (k := 4) (by decide) (by otype : Tm env Γ (pair a b)) (litTy 2) (lit_lt (by decide))
    orw_ [hsub, hd]
  have h2S : Thm env Γ (lit 2 =ₒ S (lit 1)) := Thm.refl (litTy 2)
  have h1S : Thm env Γ (lit 1 =ₒ S zero) := Thm.refl (litTy 1)
  orw_ [instL1LvlT_unfold (by otype) hv, ifzT_eq_succ (by otype) (by otype) Obj.zeroTy (by otype) hpos, hmod, hdiv,
    ifzT_eq_succ (litTy 2) (litTy 1) (by otype) (by otype) h2S, lit_sub 2 1,
    ifzT_eq_succ (litTy 1) Obj.zeroTy (by otype) (by otype) h1S, lit_sub 2 2, ifzT_zero, fst_pair ha hb, snd_pair ha hb]

theorem instL1LvlT_param0 {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1LvlT param0Code v =ₒ v) := by
  unfold param0Code
  have hsub : Thm env Γ (sub (lit 4) (lit 1) =ₒ lit 3) := lit_sub 4 1
  have hmod : Thm env Γ (mod 4 (lit 3) =ₒ lit 3) := by
    have h := mod_tag (env := env) (Γ := Γ) (k := 4) (by decide) Obj.zeroTy (litTy 3) (lit_lt (by decide))
    unfold tagT at h; orw_ [mul_zero (litTy 4), zero_add (litTy 3)] at h; exact h
  have hdiv : Thm env Γ (div 4 (lit 3) =ₒ zero) := by
    have h := div_tag (env := env) (Γ := Γ) (k := 4) (by decide) Obj.zeroTy (litTy 3) (lit_lt (by decide))
    unfold tagT at h; orw_ [mul_zero (litTy 4), zero_add (litTy 3)] at h; exact h
  have h4S : Thm env Γ (lit 4 =ₒ S (lit 3)) := Thm.refl (litTy 4)
  have h3S : Thm env Γ (lit 3 =ₒ S (lit 2)) := Thm.refl (litTy 3)
  have h2S : Thm env Γ (lit 2 =ₒ S (lit 1)) := Thm.refl (litTy 2)
  have h1S : Thm env Γ (lit 1 =ₒ S zero) := Thm.refl (litTy 1)
  orw_ [instL1LvlT_unfold (litTy 4) hv, ifzT_eq_succ (litTy 4) (litTy 3) Obj.zeroTy (by otype) h4S,
    hsub, hmod, hdiv, ifzT_eq_succ (litTy 3) (litTy 2) (by otype) (by otype) h3S, lit_sub 3 1,
    ifzT_eq_succ (litTy 2) (litTy 1) (by otype) (by otype) h2S, lit_sub 3 2,
    ifzT_eq_succ (litTy 1) Obj.zeroTy (by otype) (by otype) h1S, ifzT_zero]

theorem instL1LvlT_lvl1 {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1LvlT lvl1Code v =ₒ lvl1Code) := by
  unfold lvl1Code
  have h1 : Thm env Γ (lit 1 =ₒ tagT 4 1 zero) := by
    unfold tagT; orw_ [mul_zero (litTy 4), zero_add (litTy 1)]
  orw_ [h1, instL1LvlT_succ Obj.zeroTy hv, instL1LvlT_zero hv]

theorem instL1LvlT_of_wf : ∀ {l : VLevel}, l.WF 0 → ∀ {v : VExpr}, Tm env Γ v →
    Thm env Γ (instL1LvlT (numT (encLevel l)) v =ₒ numT (encLevel l))
  | .zero, _, v, hv => by
    have h0 : numT (encLevel .zero) = numT 0 := rfl
    rw [h0]; orw_ [numT_lit 0, instL1LvlT_zero hv]
  | .succ l, hw, v, hv => by
    have htag : Thm env Γ (numT (encLevel (.succ l)) =ₒ tagT 4 1 (numT (encLevel l))) :=
      numT_tag (by decide) (encLevel l) 1 (by decide)
    have hs := instL1LvlT_succ (by otype : Tm env Γ (numT (encLevel l))) hv
    unfold tagT at htag hs
    orw_ [htag, hs, instL1LvlT_of_wf (l := l) hw hv]
  | .max a b, ⟨ha, hb⟩, v, hv => by
    have htag : Thm env Γ (numT (encLevel (.max a b)) =ₒ tagT 4 2 (pair (numT (encLevel a)) (numT (encLevel b)))) := by
      rw [show encLevel (.max a b) = 4 * PR.pair (encLevel a) (encLevel b) + 2 from rfl]
      have h1 := numT_tag (env := env) (Γ := Γ) (k := 4) (by decide) (PR.pair (encLevel a) (encLevel b)) 2 (by decide)
      unfold tagT; orw_ [h1, Obj.numT_pair (encLevel a) (encLevel b)]
    have hm := instL1LvlT_max (by otype : Tm env Γ (numT (encLevel a))) (by otype : Tm env Γ (numT (encLevel b))) hv
    unfold tagT at htag hm
    orw_ [htag, hm, instL1LvlT_of_wf (l := a) ha hv, instL1LvlT_of_wf (l := b) hb hv]
  | .imax a b, ⟨ha, hb⟩, v, hv => by
    have htag : Thm env Γ (numT (encLevel (.imax a b)) =ₒ imaxLT (numT (encLevel a)) (numT (encLevel b))) := by
      rw [show encLevel (.imax a b) = 4 * PR.pair (encLevel a) (encLevel b) + 3 from rfl]
      unfold imaxLT tagT
      have h1 := numT_tag (env := env) (Γ := Γ) (k := 4) (by decide) (PR.pair (encLevel a) (encLevel b)) 3 (by decide)
      orw_ [h1, Obj.numT_pair (encLevel a) (encLevel b)]
    have hi := instL1LvlT_imax (by otype : Tm env Γ (numT (encLevel a))) (by otype : Tm env Γ (numT (encLevel b))) hv
    unfold imaxLT tagT at htag hi
    orw_ [htag, hi, instL1LvlT_of_wf (l := a) ha hv, instL1LvlT_of_wf (l := b) hb hv]
  | .param i, hw, _, _ => absurd hw (Nat.not_lt_zero i)

theorem instL1LsT_unfold {ls v : VExpr} (hls : Tm env Γ ls) (hv : Tm env Γ v) :
    Thm env Γ (instL1LsT ls v =ₒ ifzT ls zero (S (pair (instL1LvlT (hdL ls) v) (instL1LsT (tlL ls) v)))) := by
  have hext : ∀ {Δ : List VExpr} {f g e v' : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ v' →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ w, .app (.app f.lift.lift e') w =ₒ .app (.app g.lift.lift e') w) →
      Thm env Δ (.app (.app (.app instL1LsStep f) e) v' =ₒ .app (.app (.app instL1LsStep g) e) v') := by
    intro Δ f g e v' hf hg he hv' hagree
    have bf := beta_srecFn instL1LsStep_body_ty hf he hv'
    have bg := beta_srecFn instL1LsStep_body_ty hg he hv'
    simp only [ifzT_inst, zero_inst, S_inst_nr, pair_inst_nr, hdL_inst, tlL_inst, instL1LvlT_inst,
      VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      ite_true, ite_false, VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at bf bg
    have htf : Tm env Δ (ifzT e zero (S (pair (instL1LvlT (hdL e) v') (.app (.app f (tlL e)) v')))) :=
      ifzTTy he Obj.zeroTy (STy (app2Ty (fnTy _) (app2_fn_ty' hf (by otype) hv') (by otype)))
    have htg : Tm env Δ (ifzT e zero (S (pair (instL1LvlT (hdL e) v') (.app (.app g (tlL e)) v')))) :=
      ifzTTy he Obj.zeroTy (STy (app2Ty (fnTy _) (app2_fn_ty' hg (by otype) hv') (by otype)))
    have hmid : Thm env Δ
        (ifzT e zero (S (pair (instL1LvlT (hdL e) v') (.app (.app f (tlL e)) v'))) =ₒ
         ifzT e zero (S (pair (instL1LvlT (hdL e) v') (.app (.app g (tlL e)) v')))) := by
      refine cases_zero_succ he (EqNTy htf htg) ?_ ?_
      · ointro_c he0
        let Δ1 := (e =ₒ zero) :: Δ
        have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
        have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
        have ht1 : Tm env Δ1 (S (pair (instL1LvlT (hdL e.lift) v'.lift) (.app (.app f.lift (tlL e.lift)) v'.lift))) :=
          STy (app2Ty (fnTy _) (app2_fn_ty' hf1 (by otype) (by otype)) (by otype))
        have ht2 : Tm env Δ1 (S (pair (instL1LvlT (hdL e.lift) v'.lift) (.app (.app g.lift (tlL e.lift)) v'.lift))) :=
          STy (app2Ty (fnTy _) (app2_fn_ty' hg1 (by otype) (by otype)) (by otype))
        have h1 := ifzT_eq_zero (by otype : Tm env Δ1 e.lift) Obj.zeroTy ht1 he0
        have h2 := ifzT_eq_zero (by otype : Tm env Δ1 e.lift) Obj.zeroTy ht2 he0
        have hr := Thm.trans (ifzTTy (by otype) Obj.zeroTy ht1) Obj.zeroTy (ifzTTy (by otype) Obj.zeroTy ht2) h1
          (Thm.symm (ifzTTy (by otype) Obj.zeroTy ht2) Obj.zeroTy h2)
        simpa only [Δ1, VExpr_lift_nr, obj_simp] using hr
      · ointro_c; ointro_c heS
        let Δ2 := (e.lift =ₒ S (.bvar 0)) :: nat :: Δ
        have hf2 : env.HasType Δ2 f.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hf.weak (B := nat)).weak
        have hg2 : env.HasType Δ2 g.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using (hg.weak (B := nat)).weak
        have he2 : Tm env Δ2 e.lift.lift := weakNat (weakNat he)
        have hv2 : Tm env Δ2 v'.lift.lift := weakNat (weakNat hv')
        have hlt : Thm env Δ2 (tlL e.lift.lift <ₒ e.lift.lift) := by
          have hep := eq_succ_pair_of_eq_succ he2 (by otype) heS
          orw_ [hep, tlL_cons (by otype) (by otype)]
          exact lt_of_le_of_lt (by otype) (by otype) (by otype) (le_pair_right (by otype) (by otype)) (le_refl (STy (by otype)))
        have hag2 := weaken_agree2 (A := nat) (B := e.lift =ₒ S (.bvar 0)) hagree
        have ha := agree_at (by otype) hv2 hag2 hlt
        have hp_c := Thm.congr (f := S (pair (instL1LvlT (hdL e.lift.lift.lift) v'.lift.lift.lift) (.bvar 0)))
          (by otype) (app2_fn_ty' hf2 (by otype) hv2) (app2_fn_ty' hg2 (by otype) hv2) ha
        simp only [S_inst_nr, pair_inst_nr, instL1LvlT_inst, hdL_inst, VExpr.inst,
          instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at hp_c
        have hr := ifzT_congr_b he2 Obj.zeroTy
          (STy (app2Ty (fnTy _) (app2_fn_ty' hf2 (by otype) hv2) (by otype)))
          (STy (app2Ty (fnTy _) (app2_fn_ty' hg2 (by otype) hv2) (by otype))) hp_c
        simpa only [Δ2, VExpr_lift_nr, obj_simp] using hr
    exact Thm.trans (srecStep_app_ty instL1LsStep_ty hf he hv') htf (srecStep_app_ty instL1LsStep_ty hg he hv')
      bf (Thm.trans htf htg (srecStep_app_ty instL1LsStep_ty hg he hv') hmid (Thm.symm (srecStep_app_ty instL1LsStep_ty hg he hv') htg bg))
  have hu := srecFn_unfold inert_instL1LsStep instL1LsStep_ty hext hls hv
  have hb := beta_srecFn instL1LsStep_body_ty (srecFnLam_ty instL1LsStep_ty) hls hv
  simp only [ifzT_inst, zero_inst, S_inst_nr, pair_inst_nr, hdL_inst, tlL_inst, instL1LvlT_inst,
    VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
    ite_true, ite_false, VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at hb
  have hlam : Thm env Γ (.app (.app (srecFnLam instL1LsStep) (tlL ls)) v =ₒ instL1LsT (tlL ls) v) :=
    srecLam_app inert_instL1LsStep instL1LsStep_ty (by otype : Tm env Γ (tlL ls)) hv
  have fl := srecFnLam_ty (env := env) (Γ := Γ) instL1LsStep_ty
  have hrec_ty : Tm env Γ (.app (.app (srecFnLam instL1LsStep) (tlL ls)) v) := app2_fn_ty' fl (by otype) hv
  have hm := ifzTTy hls Obj.zeroTy (STy (app2Ty (fnTy pairC) hrec_ty (by otype : Tm env Γ (instL1LvlT (hdL ls) v))))
  have hpc := Thm.congr (f := S (pair (instL1LvlT (hdL ls.lift) v.lift) (.bvar 0)))
    (by otype) hrec_ty (by otype) hlam
  simp only [S_inst_nr, pair_inst_nr, instL1LvlT_inst, hdL_inst, VExpr.inst,
    instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at hpc
  exact Thm.trans (instL1LsTTy hls hv) (srecStep_app_ty instL1LsStep_ty fl hls hv) (by otype)
    hu (Thm.trans (srecStep_app_ty instL1LsStep_ty fl hls hv) hm (by otype) hb
      (ifzT_congr_b hls Obj.zeroTy (STy (app2Ty (fnTy pairC) hrec_ty (by otype : Tm env Γ (instL1LvlT (hdL ls) v)))) (by otype) hpc))

theorem instL1LsT_zero {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1LsT zero v =ₒ zero) := by
  orw_ [instL1LsT_unfold Obj.zeroTy hv, ifzT_zero Obj.zeroTy (by otype)]

theorem instL1LsT_cons {l ls v : VExpr} (hl : Tm env Γ l) (hls : Tm env Γ ls) (hv : Tm env Γ v) :
    Thm env Γ (instL1LsT (S (pair l ls)) v =ₒ S (pair (instL1LvlT l v) (instL1LsT ls v))) := by
  orw_ [instL1LsT_unfold (by otype) hv, ifzT_succ (by otype) Obj.zeroTy (by otype),
    hdL_cons hl hls, tlL_cons hl hls]

theorem disp7_tag7_congr {Δ : List VExpr} {e : VExpr}
    {a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : VExpr}
    (he : Tm env Δ e)
    (ha0 : Tm env Δ a0) (ha1 : Tm env Δ a1) (ha2 : Tm env Δ a2) (ha3 : Tm env Δ a3)
    (ha4 : Tm env Δ a4) (ha5 : Tm env Δ a5) (ha6 : Tm env Δ a6)
    (hb0 : Tm env Δ b0) (hb1 : Tm env Δ b1) (hb2 : Tm env Δ b2) (hb3 : Tm env Δ b3)
    (hb4 : Tm env Δ b4) (hb5 : Tm env Δ b5) (hb6 : Tm env Δ b6)
    (e0 : Thm env Δ (mod 7 e =ₒ lit 0 →ₒ a0 =ₒ b0))
    (e1 : Thm env Δ (mod 7 e =ₒ lit 1 →ₒ a1 =ₒ b1))
    (e2 : Thm env Δ (mod 7 e =ₒ lit 2 →ₒ a2 =ₒ b2))
    (e3 : Thm env Δ (mod 7 e =ₒ lit 3 →ₒ a3 =ₒ b3))
    (e4 : Thm env Δ (mod 7 e =ₒ lit 4 →ₒ a4 =ₒ b4))
    (e5 : Thm env Δ (mod 7 e =ₒ lit 5 →ₒ a5 =ₒ b5))
    (e6 : Thm env Δ (mod 7 e =ₒ lit 6 →ₒ a6 =ₒ b6)) :
    Thm env Δ (disp7 (mod 7 e) a0 a1 a2 a3 a4 a5 a6 =ₒ disp7 (mod 7 e) b0 b1 b2 b3 b4 b5 b6) := by
  have hlt := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
  refine Bimodal.cases_lt_lit 7 (by otype : Tm env Δ (mod 7 e)) (EqNTy (disp7Ty (by otype) ha0 ha1 ha2 ha3 ha4 ha5 ha6)
    (disp7Ty (by otype) hb0 hb1 hb2 hb3 hb4 hb5 hb6)) hlt fun t ht => ?_
  refine Thm.introH (by otype) fun htag => ?_
  onorm_c at htag
  have heq : (disp7 (mod 7 e) a0 a1 a2 a3 a4 a5 a6 =ₒ disp7 (mod 7 e) b0 b1 b2 b3 b4 b5 b6).lift =
      (disp7 (mod 7 e.lift) a0.lift a1.lift a2.lift a3.lift a4.lift a5.lift a6.lift =ₒ
       disp7 (mod 7 e.lift) b0.lift b1.lift b2.lift b3.lift b4.lift b5.lift b6.lift) := by
    simp only [VExpr_lift_nr, obj_simp]
  rw [heq]
  have w : ∀ {X : VExpr}, Tm env Δ X → Tm env ((mod 7 e =ₒ lit t) :: Δ) X.lift := fun h => weakNat h
  have doT : ∀ {X Y : VExpr}, Tm env Δ X → Tm env Δ Y →
      Thm env Δ (mod 7 e =ₒ lit t →ₒ X =ₒ Y) →
      Thm env ((mod 7 e =ₒ lit t) :: Δ) (X.lift =ₒ Y.lift) := fun _ _ h => by
    have hw := h.weak (A := mod 7 e =ₒ lit t)
    simp only [VExpr_lift_nr, obj_simp] at hw
    exact hw.mp htag
  match t, ht with
  | 0, _ =>
    have h := doT ha0 hb0 e0
    exact Thm.trans (disp7Ty (by otype) (w ha0) (w ha1) (w ha2) (w ha3) (w ha4) (w ha5) (w ha6)) (w ha0)
      (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6))
      (disp7_0 (by otype) (w ha0) (w ha1) (w ha2) (w ha3) (w ha4) (w ha5) (w ha6) htag)
      (Thm.trans (w ha0) (w hb0) (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6)) h
        (Thm.symm (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6)) (w hb0)
          (disp7_0 (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6) htag)))
  | 1, _ =>
    have h := doT ha1 hb1 e1
    exact Thm.trans (disp7Ty (by otype) (w ha0) (w ha1) (w ha2) (w ha3) (w ha4) (w ha5) (w ha6)) (w ha1)
      (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6))
      (disp7_1 (by otype) (w ha0) (w ha1) (w ha2) (w ha3) (w ha4) (w ha5) (w ha6) htag)
      (Thm.trans (w ha1) (w hb1) (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6)) h
        (Thm.symm (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6)) (w hb1)
          (disp7_1 (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6) htag)))
  | 2, _ =>
    have h := doT ha2 hb2 e2
    exact Thm.trans (disp7Ty (by otype) (w ha0) (w ha1) (w ha2) (w ha3) (w ha4) (w ha5) (w ha6)) (w ha2)
      (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6))
      (disp7_2 (by otype) (w ha0) (w ha1) (w ha2) (w ha3) (w ha4) (w ha5) (w ha6) htag)
      (Thm.trans (w ha2) (w hb2) (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6)) h
        (Thm.symm (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6)) (w hb2)
          (disp7_2 (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6) htag)))
  | 3, _ =>
    have h := doT ha3 hb3 e3
    exact Thm.trans (disp7Ty (by otype) (w ha0) (w ha1) (w ha2) (w ha3) (w ha4) (w ha5) (w ha6)) (w ha3)
      (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6))
      (disp7_3 (by otype) (w ha0) (w ha1) (w ha2) (w ha3) (w ha4) (w ha5) (w ha6) htag)
      (Thm.trans (w ha3) (w hb3) (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6)) h
        (Thm.symm (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6)) (w hb3)
          (disp7_3 (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6) htag)))
  | 4, _ =>
    have h := doT ha4 hb4 e4
    exact Thm.trans (disp7Ty (by otype) (w ha0) (w ha1) (w ha2) (w ha3) (w ha4) (w ha5) (w ha6)) (w ha4)
      (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6))
      (disp7_4 (by otype) (w ha0) (w ha1) (w ha2) (w ha3) (w ha4) (w ha5) (w ha6) htag)
      (Thm.trans (w ha4) (w hb4) (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6)) h
        (Thm.symm (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6)) (w hb4)
          (disp7_4 (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6) htag)))
  | 5, _ =>
    have h := doT ha5 hb5 e5
    exact Thm.trans (disp7Ty (by otype) (w ha0) (w ha1) (w ha2) (w ha3) (w ha4) (w ha5) (w ha6)) (w ha5)
      (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6))
      (disp7_5 (by otype) (w ha0) (w ha1) (w ha2) (w ha3) (w ha4) (w ha5) (w ha6) htag)
      (Thm.trans (w ha5) (w hb5) (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6)) h
        (Thm.symm (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6)) (w hb5)
          (disp7_5 (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6) htag)))
  | 6, _ =>
    have h := doT ha6 hb6 e6
    exact Thm.trans (disp7Ty (by otype) (w ha0) (w ha1) (w ha2) (w ha3) (w ha4) (w ha5) (w ha6)) (w ha6)
      (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6))
      (disp7_6 (by otype) (w ha0) (w ha1) (w ha2) (w ha3) (w ha4) (w ha5) (w ha6) htag)
      (Thm.trans (w ha6) (w hb6) (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6)) h
        (Thm.symm (disp7Ty (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6)) (w hb6)
          (disp7_6 (by otype) (w hb0) (w hb1) (w hb2) (w hb3) (w hb4) (w hb5) (w hb6) htag)))

theorem instL1T_unfold {e v : VExpr} (he : Tm env Γ e) (hv : Tm env Γ v) :
    Thm env Γ (instL1T e v =ₒ
      disp7 (mod 7 e)
        e
        (sortE (instL1LvlT (div 7 e) v))
        (constE (fst (div 7 e)) (instL1LsT (snd (div 7 e)) v))
        (appE (instL1T (fst (div 7 e)) v) (instL1T (snd (div 7 e)) v))
        (lamE (instL1T (fst (div 7 e)) v) (instL1T (snd (div 7 e)) v))
        (piE (instL1T (fst (div 7 e)) v) (instL1T (snd (div 7 e)) v))
        (projE (fst (div 7 e)) (fst (snd (div 7 e))) (instL1T (snd (snd (div 7 e))) v))) := by
  have hext : ∀ {Δ : List VExpr} {f g e v' : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ v' →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ w, .app (.app f.lift.lift e') w =ₒ .app (.app g.lift.lift e') w) →
      Thm env Δ (.app (.app (.app instL1Step f) e) v' =ₒ .app (.app (.app instL1Step g) e) v') := by
    intro Δ f g e v' hf hg he hv' hagree
    have bf := beta_srecFn instL1Step_body_ty hf he hv'
    have bg := beta_srecFn instL1Step_body_ty hg he hv'
    simp only [div_inst', mod_inst', fst_inst', snd_inst', disp7_inst, sortE_inst, constE_inst,
      appE_inst, lamE_inst, piE_inst, projE_inst, instL1LvlT_inst, instL1LsT_inst,
      VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
      VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at bf bg
    have mkPair : ∀ (t : Nat), 1 ≤ t → t < 7 →
        Thm env Δ (mod 7 e =ₒ lit t →ₒ
          tagT 7 t (pair (.app (.app f (fst (div 7 e))) v') (.app (.app f (snd (div 7 e))) v')) =ₒ
          tagT 7 t (pair (.app (.app g (fst (div 7 e))) v') (.app (.app g (snd (div 7 e))) v'))) := fun t ht1 ht7 => by
      refine Thm.introH (by otype) fun htag => ?_
      let Δ1 := (mod 7 e =ₒ lit t) :: Δ
      onorm_c at htag
      have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
      have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
      have he1 : Tm env Δ1 e.lift := weakNat he
      have hv1 : Tm env Δ1 v'.lift := weakNat hv'
      have hdiv := tag7_sub_lt ht1 ht7 he1 htag
      have hlt_f := lt_of_le_of_lt (by otype) (by otype) he1 (Obj.fst_le (by otype)) hdiv
      have hlt_s := lt_of_le_of_lt (by otype) (by otype) he1 (Obj.snd_le (by otype)) hdiv
      have hag1 := weaken_agree1 (A := mod 7 e =ₒ lit t) hagree
      have eqf := agree_at (by otype) hv1 hag1 hlt_f
      have eqs := agree_at (by otype) hv1 hag1 hlt_s
      have eqp := FriedmanEr.pair_congr (app2_fn_ty' hf1 (by otype) hv1) (app2_fn_ty' hg1 (by otype) hv1)
        (app2_fn_ty' hf1 (by otype) hv1) (app2_fn_ty' hg1 (by otype) hv1) eqf eqs
      have hres := FriedmanEr.tagT7_congr t (app2Ty (fnTy _) (app2_fn_ty' hf1 (by otype) hv1) (app2_fn_ty' hf1 (by otype) hv1))
        (app2Ty (fnTy _) (app2_fn_ty' hg1 (by otype) hv1) (app2_fn_ty' hg1 (by otype) hv1)) eqp
      simpa only [Δ1, VExpr_lift_nr, obj_simp] using hres
    have mkProj : Thm env Δ (mod 7 e =ₒ lit 6 →ₒ
        projE (fst (div 7 e)) (fst (snd (div 7 e))) (.app (.app f (snd (snd (div 7 e)))) v') =ₒ
        projE (fst (div 7 e)) (fst (snd (div 7 e))) (.app (.app g (snd (snd (div 7 e)))) v')) := by
      refine Thm.introH (by otype) fun htag => ?_
      let Δ1 := (mod 7 e =ₒ lit 6) :: Δ
      onorm_c at htag
      have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
      have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
      have he1 : Tm env Δ1 e.lift := weakNat he
      have hv1 : Tm env Δ1 v'.lift := weakNat hv'
      have hdiv := tag7_sub_lt (by decide) (by decide) he1 htag
      have hlt_ss := lt_of_le_of_lt (by otype) (by otype) he1
        (le_trans (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (Obj.snd_le (by otype))) hdiv
      have hag1 := weaken_agree1 (A := mod 7 e =ₒ lit 6) hagree
      have eqss := agree_at (by otype) hv1 hag1 hlt_ss
      have hfd1 : Tm env Δ1 (fst (div 7 e.lift)) := by otype
      have hfsd1 : Tm env Δ1 (fst (snd (div 7 e.lift))) := by otype
      have hssd1 : Tm env Δ1 (snd (snd (div 7 e.lift))) := by otype
      have hp1 := FriedmanEr.pair_congr hfsd1 hfsd1
        (app2_fn_ty' hf1 hssd1 hv1) (app2_fn_ty' hg1 hssd1 hv1)
        (Thm.refl hfsd1) eqss
      have hp2 := FriedmanEr.pair_congr hfd1 hfd1
        (app2Ty (fnTy pairC) (app2_fn_ty' hf1 hssd1 hv1) hfsd1)
        (app2Ty (fnTy pairC) (app2_fn_ty' hg1 hssd1 hv1) hfsd1)
        (Thm.refl hfd1) hp1
      have hres := FriedmanEr.tagT7_congr 6
        (app2Ty (fnTy pairC) (app2Ty (fnTy pairC) (app2_fn_ty' hf1 hssd1 hv1) hfsd1) hfd1)
        (app2Ty (fnTy pairC) (app2Ty (fnTy pairC) (app2_fn_ty' hg1 hssd1 hv1) hfsd1) hfd1) hp2
      simpa only [Δ1, projE, VExpr_lift_nr, obj_simp] using hres
    have hsT : Tm env Δ (sortE (instL1LvlT (div 7 e) v')) := by otype
    have hcT : Tm env Δ (constE (fst (div 7 e)) (instL1LsT (snd (div 7 e)) v')) := by otype
    have hfd : Tm env Δ (fst (div 7 e)) := by otype
    have hsd : Tm env Δ (snd (div 7 e)) := by otype
    have hfsd : Tm env Δ (fst (snd (div 7 e))) := by otype
    have hssd : Tm env Δ (snd (snd (div 7 e))) := by otype
    have htf := disp7Ty (by otype : Tm env Δ (mod 7 e)) he hsT hcT
      (appETy (app2_fn_ty' hf hfd hv') (app2_fn_ty' hf hsd hv'))
      (lamETy (app2_fn_ty' hf hfd hv') (app2_fn_ty' hf hsd hv'))
      (piETy (app2_fn_ty' hf hfd hv') (app2_fn_ty' hf hsd hv'))
      (projETy hfd hfsd (app2_fn_ty' hf hssd hv'))
    have htg := disp7Ty (by otype : Tm env Δ (mod 7 e)) he hsT hcT
      (appETy (app2_fn_ty' hg hfd hv') (app2_fn_ty' hg hsd hv'))
      (lamETy (app2_fn_ty' hg hfd hv') (app2_fn_ty' hg hsd hv'))
      (piETy (app2_fn_ty' hg hfd hv') (app2_fn_ty' hg hsd hv'))
      (projETy hfd hfsd (app2_fn_ty' hg hssd hv'))
    have hmid := disp7_tag7_congr he he hsT hcT
      (appETy (app2_fn_ty' hf hfd hv') (app2_fn_ty' hf hsd hv'))
      (lamETy (app2_fn_ty' hf hfd hv') (app2_fn_ty' hf hsd hv'))
      (piETy (app2_fn_ty' hf hfd hv') (app2_fn_ty' hf hsd hv'))
      (projETy hfd hfsd (app2_fn_ty' hf hssd hv'))
      he hsT hcT
      (appETy (app2_fn_ty' hg hfd hv') (app2_fn_ty' hg hsd hv'))
      (lamETy (app2_fn_ty' hg hfd hv') (app2_fn_ty' hg hsd hv'))
      (piETy (app2_fn_ty' hg hfd hv') (app2_fn_ty' hg hsd hv'))
      (projETy hfd hfsd (app2_fn_ty' hg hssd hv'))
      (Thm.introH (by otype) fun _ => by simpa only [VExpr_lift_nr, obj_simp] using (Thm.refl he).weak (A := mod 7 e =ₒ lit 0))
      (Thm.introH (by otype) fun _ => by simpa only [VExpr_lift_nr, obj_simp] using (Thm.refl hsT).weak (A := mod 7 e =ₒ lit 1))
      (Thm.introH (by otype) fun _ => by simpa only [VExpr_lift_nr, obj_simp] using (Thm.refl hcT).weak (A := mod 7 e =ₒ lit 2))
      (mkPair 3 (by decide) (by decide)) (mkPair 4 (by decide) (by decide))
      (mkPair 5 (by decide) (by decide)) mkProj
    exact Thm.trans (srecStep_app_ty instL1Step_ty hf he hv') htf (srecStep_app_ty instL1Step_ty hg he hv')
      bf (Thm.trans htf htg (srecStep_app_ty instL1Step_ty hg he hv') hmid (Thm.symm (srecStep_app_ty instL1Step_ty hg he hv') htg bg))
  have hu := srecFn_unfold inert_instL1Step instL1Step_ty hext he hv
  have hb := beta_srecFn instL1Step_body_ty (srecFnLam_ty instL1Step_ty) he hv
  simp only [div_inst', mod_inst', fst_inst', snd_inst', disp7_inst, sortE_inst, constE_inst,
    appE_inst, lamE_inst, piE_inst, projE_inst, instL1LvlT_inst, instL1LsT_inst,
    VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
    VExpr.liftN_zero, inst_lift, inst_inst_liftN2] at hb
  have hfd : Tm env Γ (fst (div 7 e)) := by otype
  have hsd : Tm env Γ (snd (div 7 e)) := by otype
  have hfsd : Tm env Γ (fst (snd (div 7 e))) := by otype
  have hssd : Tm env Γ (snd (snd (div 7 e))) := by otype
  have lf : Thm env Γ (.app (.app (srecFnLam instL1Step) (fst (div 7 e))) v =ₒ instL1T (fst (div 7 e)) v) :=
    srecLam_app inert_instL1Step instL1Step_ty hfd hv
  have ls : Thm env Γ (.app (.app (srecFnLam instL1Step) (snd (div 7 e))) v =ₒ instL1T (snd (div 7 e)) v) :=
    srecLam_app inert_instL1Step instL1Step_ty hsd hv
  have lss : Thm env Γ (.app (.app (srecFnLam instL1Step) (snd (snd (div 7 e)))) v =ₒ instL1T (snd (snd (div 7 e))) v) :=
    srecLam_app inert_instL1Step instL1Step_ty hssd hv
  have fl := srecFnLam_ty (env := env) (Γ := Γ) instL1Step_ty
  have hsT : Tm env Γ (sortE (instL1LvlT (div 7 e) v)) := by otype
  have hcT : Tm env Γ (constE (fst (div 7 e)) (instL1LsT (snd (div 7 e)) v)) := by otype
  have lp := FriedmanEr.pair_congr (app2_fn_ty' fl hfd hv) (instL1TTy hfd hv)
    (app2_fn_ty' fl hsd hv) (instL1TTy hsd hv) lf ls
  have lproj : Thm env Γ (projE (fst (div 7 e)) (fst (snd (div 7 e))) (.app (.app (srecFnLam instL1Step) (snd (snd (div 7 e)))) v) =ₒ
      projE (fst (div 7 e)) (fst (snd (div 7 e))) (instL1T (snd (snd (div 7 e))) v)) := by
    unfold projE
    exact FriedmanEr.tagT7_congr 6
      (app2Ty (fnTy pairC) (app2Ty (fnTy pairC) (app2_fn_ty' fl hssd hv) hfsd) hfd)
      (app2Ty (fnTy pairC) (app2Ty (fnTy pairC) (instL1TTy hssd hv) hfsd) hfd)
      (FriedmanEr.pair_congr hfd hfd
        (app2Ty (fnTy pairC) (app2_fn_ty' fl hssd hv) hfsd)
        (app2Ty (fnTy pairC) (instL1TTy hssd hv) hfsd)
        (Thm.refl hfd)
        (FriedmanEr.pair_congr hfsd hfsd
          (app2_fn_ty' fl hssd hv) (instL1TTy hssd hv) (Thm.refl hfsd) lss))
  have hmid := disp7_tag7_congr he he hsT hcT
    (appETy (app2_fn_ty' fl hfd hv) (app2_fn_ty' fl hsd hv))
    (lamETy (app2_fn_ty' fl hfd hv) (app2_fn_ty' fl hsd hv))
    (piETy (app2_fn_ty' fl hfd hv) (app2_fn_ty' fl hsd hv))
    (projETy hfd hfsd (app2_fn_ty' fl hssd hv))
    he hsT hcT
    (appETy (instL1TTy hfd hv) (instL1TTy hsd hv))
    (lamETy (instL1TTy hfd hv) (instL1TTy hsd hv))
    (piETy (instL1TTy hfd hv) (instL1TTy hsd hv))
    (projETy hfd hfsd (instL1TTy hssd hv))
    (Thm.introH (by otype) fun _ => by simpa only [VExpr_lift_nr, obj_simp] using (Thm.refl he).weak (A := mod 7 e =ₒ lit 0))
    (Thm.introH (by otype) fun _ => by simpa only [VExpr_lift_nr, obj_simp] using (Thm.refl hsT).weak (A := mod 7 e =ₒ lit 1))
    (Thm.introH (by otype) fun _ => by simpa only [VExpr_lift_nr, obj_simp] using (Thm.refl hcT).weak (A := mod 7 e =ₒ lit 2))
    (Thm.introH (by otype) fun _ => by
      have h : Thm env Γ (appE (.app (.app (srecFnLam instL1Step) (fst (div 7 e))) v) (.app (.app (srecFnLam instL1Step) (snd (div 7 e))) v) =ₒ
          appE (instL1T (fst (div 7 e)) v) (instL1T (snd (div 7 e)) v)) :=
        FriedmanEr.tagT7_congr 3 (app2Ty (fnTy pairC) (app2_fn_ty' fl hsd hv) (app2_fn_ty' fl hfd hv))
          (app2Ty (fnTy pairC) (instL1TTy hsd hv) (instL1TTy hfd hv)) lp
      simpa only [VExpr_lift_nr, obj_simp] using h.weak (A := mod 7 e =ₒ lit 3))
    (Thm.introH (by otype) fun _ => by
      have h : Thm env Γ (lamE (.app (.app (srecFnLam instL1Step) (fst (div 7 e))) v) (.app (.app (srecFnLam instL1Step) (snd (div 7 e))) v) =ₒ
          lamE (instL1T (fst (div 7 e)) v) (instL1T (snd (div 7 e)) v)) :=
        FriedmanEr.tagT7_congr 4 (app2Ty (fnTy pairC) (app2_fn_ty' fl hsd hv) (app2_fn_ty' fl hfd hv))
          (app2Ty (fnTy pairC) (instL1TTy hsd hv) (instL1TTy hfd hv)) lp
      simpa only [VExpr_lift_nr, obj_simp] using h.weak (A := mod 7 e =ₒ lit 4))
    (Thm.introH (by otype) fun _ => by
      have h : Thm env Γ (piE (.app (.app (srecFnLam instL1Step) (fst (div 7 e))) v) (.app (.app (srecFnLam instL1Step) (snd (div 7 e))) v) =ₒ
          piE (instL1T (fst (div 7 e)) v) (instL1T (snd (div 7 e)) v)) :=
        FriedmanEr.tagT7_congr 5 (app2Ty (fnTy pairC) (app2_fn_ty' fl hsd hv) (app2_fn_ty' fl hfd hv))
          (app2Ty (fnTy pairC) (instL1TTy hsd hv) (instL1TTy hfd hv)) lp
      simpa only [VExpr_lift_nr, obj_simp] using h.weak (A := mod 7 e =ₒ lit 5))
    (Thm.introH (by otype) fun _ => by
      simpa only [VExpr_lift_nr, obj_simp] using lproj.weak (A := mod 7 e =ₒ lit 6))
  have hm := disp7Ty (by otype : Tm env Γ (mod 7 e)) he hsT hcT
    (appETy (app2_fn_ty' fl hfd hv) (app2_fn_ty' fl hsd hv))
    (lamETy (app2_fn_ty' fl hfd hv) (app2_fn_ty' fl hsd hv))
    (piETy (app2_fn_ty' fl hfd hv) (app2_fn_ty' fl hsd hv))
    (projETy hfd hfsd (app2_fn_ty' fl hssd hv))
  exact Thm.trans (instL1TTy he hv) (srecStep_app_ty instL1Step_ty fl he hv) (by otype)
    hu (Thm.trans (srecStep_app_ty instL1Step_ty fl he hv) hm (by otype) hb hmid)

theorem instL1T_bvar {i v : VExpr} (hi : Tm env Γ i) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (bvarE i) v =ₒ bvarE i) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) hi (litTy 0) (lit_lt (by decide))
  unfold bvarE tagT; rw [lit_zero] at hm ⊢
  orw_ [instL1T_unfold (by otype) hv, disp7_0 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm]

theorem instL1T_sort {l v : VExpr} (hl : Tm env Γ l) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (sortE l) v =ₒ sortE (instL1LvlT l v)) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) hl (litTy 1) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) hl (litTy 1) (lit_lt (by decide))
  unfold sortE tagT
  orw_ [instL1T_unfold (by otype) hv, disp7_1 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm, hd]
  orefl

theorem instL1T_const_p {p v : VExpr} (hp : Tm env Γ p) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (tagT 7 2 p) v =ₒ constE (fst p) (instL1LsT (snd p) v)) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) hp (litTy 2) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) hp (litTy 2) (lit_lt (by decide))
  unfold tagT
  orw_ [instL1T_unfold (by otype) hv, disp7_2 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm, hd]

theorem instL1T_const {c ls v : VExpr} (hc : Tm env Γ c) (hls : Tm env Γ ls) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (constE c ls) v =ₒ constE c (instL1LsT ls v)) := by
  unfold constE
  orw_ [instL1T_const_p (by otype : Tm env Γ (pair c ls)) hv, fst_pair hc hls, snd_pair hc hls]
  orefl

theorem instL1T_app {f a v : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (appE f a) v =ₒ appE (instL1T f v) (instL1T a v)) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair f a)) (litTy 3) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair f a)) (litTy 3) (lit_lt (by decide))
  unfold appE tagT
  orw_ [instL1T_unfold (by otype) hv, disp7_3 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm, hd, fst_pair hf ha, snd_pair hf ha]
  orefl

theorem instL1T_lam {D b v : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (lamE D b) v =ₒ lamE (instL1T D v) (instL1T b v)) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide))
  unfold lamE tagT
  orw_ [instL1T_unfold (by otype) hv, disp7_4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm, hd, fst_pair hD hb, snd_pair hD hb]
  orefl

theorem instL1T_pi {D B v : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (piE D B) v =ₒ piE (instL1T D v) (instL1T B v)) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  unfold piE tagT
  orw_ [instL1T_unfold (by otype) hv, disp7_5 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm, hd, fst_pair hD hB, snd_pair hD hB]
  orefl

theorem instL1T_proj {s i e v : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (projE s i e) v =ₒ projE s i (instL1T e v)) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair s (pair i e))) (litTy 6) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair s (pair i e))) (litTy 6) (lit_lt (by decide))
  unfold projE tagT
  orw_ [instL1T_unfold (by otype) hv, disp7_6 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm, hd, fst_pair hs (by otype), snd_pair hs (by otype),
    fst_pair hi he, snd_pair hi he]
  orefl

private theorem instL1T_const_p_raw {p v : VExpr} (hp : Tm env Γ p) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (add (mul (lit 7) p) (lit 2)) v =ₒ add (mul (lit 7) (pair (fst p) (instL1LsT (snd p) v))) (lit 2)) :=
  instL1T_const_p hp hv

private theorem instL1T_bvar_mul {i v : VExpr} (hi : Tm env Γ i) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (mul (lit 7) i) v =ₒ mul (lit 7) i) := by
  orw_ [← bvarE_eq_mul7 hi, instL1T_bvar hi hv]

private theorem instL1T_bvar_raw {i v : VExpr} (hi : Tm env Γ i) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (add (mul (lit 7) i) zero) v =ₒ add (mul (lit 7) i) zero) :=
  instL1T_bvar hi hv

private theorem instL1T_sort_raw {l v : VExpr} (hl : Tm env Γ l) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (add (mul (lit 7) l) (lit 1)) v =ₒ add (mul (lit 7) (instL1LvlT l v)) (lit 1)) :=
  instL1T_sort hl hv

private theorem instL1T_const_raw {c ls v : VExpr} (hc : Tm env Γ c) (hls : Tm env Γ ls) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (add (mul (lit 7) (pair c ls)) (lit 2)) v =ₒ add (mul (lit 7) (pair c (instL1LsT ls v))) (lit 2)) :=
  instL1T_const hc hls hv

private theorem instL1T_app_raw {f a v : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (add (mul (lit 7) (pair f a)) (lit 3)) v =ₒ add (mul (lit 7) (pair (instL1T f v) (instL1T a v))) (lit 3)) :=
  instL1T_app hf ha hv

private theorem instL1T_lam_raw {D b v : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (add (mul (lit 7) (pair D b)) (lit 4)) v =ₒ add (mul (lit 7) (pair (instL1T D v) (instL1T b v))) (lit 4)) :=
  instL1T_lam hD hb hv

private theorem instL1T_pi_raw {D B v : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (add (mul (lit 7) (pair D B)) (lit 5)) v =ₒ add (mul (lit 7) (pair (instL1T D v) (instL1T B v))) (lit 5)) :=
  instL1T_pi hD hB hv

private theorem instL1T_proj_raw {s i e v : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (add (mul (lit 7) (pair s (pair i e))) (lit 6)) v =ₒ add (mul (lit 7) (pair s (pair i (instL1T e v)))) (lit 6)) :=
  instL1T_proj hs hi he hv

/-- `instL1T` commutes with `liftT`. -/
theorem instL1T_liftT_c :
    Thm env [] (∀ₒ e, ∀ₒ m, ∀ₒ k, ∀ₒ v, instL1T (liftT m e k) v =ₒ liftT m (instL1T e v) k) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ m, ∀ₒ k, ∀ₒ v, instL1T (liftT m (.bvar 3) k) v =ₒ liftT m (instL1T (.bvar 3) v) k)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 1)))
      (fun hlt => by
        onorm_c at hlt ⊢
        orw_ [liftT_bvar_lt (by otype) (by otype) (by otype) hlt, instL1T_bvar_mul (by otype) (by otype),
          liftT_bvar_lt (by otype) (by otype) (by otype) hlt])
      (fun hge => by
        onorm_c at hge ⊢
        orw_ [liftT_bvar_ge (by otype) (by otype) (by otype) hge, instL1T_bvar_mul (by otype) (by otype),
          instL1T_bvar_mul (by otype) (by otype), liftT_bvar_ge (by otype) (by otype) (by otype) hge])
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_sort (by otype) (by otype) (by otype), instL1T_sort_raw (by otype) (by otype),
      liftT_sort (by otype) (by otype) (by otype)]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_const (by otype) (by otype) (by otype), instL1T_const_p_raw (by otype) (by otype),
      liftT_const (by otype) (by otype) (by otype)]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c
    olift_c ih1; olift_c ih2
    have h1 := Thm.allE (Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at h1
    have h2 := Thm.allE (Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at h2
    orw_ [liftT_app, instL1T_app_raw, instL1T_app_raw, liftT_app, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c
    olift_c ih1; olift_c ih2
    have h1 := Thm.allE (Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at h1
    have h2 := Thm.allE (Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 2))) (STy (by otype : Tm env _ (.bvar 1)))) (by otype : Tm env _ (.bvar 0)); onorm_c at h2
    orw_ [liftT_lam, instL1T_lam_raw, instL1T_lam_raw, liftT_lam, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c
    olift_c ih1; olift_c ih2
    have h1 := Thm.allE (Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at h1
    have h2 := Thm.allE (Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 2))) (STy (by otype : Tm env _ (.bvar 1)))) (by otype : Tm env _ (.bvar 0)); onorm_c at h2
    orw_ [liftT_forallE, instL1T_pi_raw, instL1T_pi_raw, liftT_forallE, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih; ointro_c; ointro_c; ointro_c
    olift_c ih
    have h1 := Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at h1
    orw_ [liftT_proj, instL1T_proj_raw, instL1T_proj_raw, liftT_proj, h1]

theorem instL1T_liftT {m e k v : VExpr} (hm : Tm env Γ m) (he : Tm env Γ e) (hk : Tm env Γ k) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (liftT m e k) v =ₒ liftT m (instL1T e v) k) := by
  have h := (instL1T_liftT_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h he; onorm_c at s1
  have s2 := Thm.allE s1 hm; onorm_c at s2
  have s3 := Thm.allE s2 hk; onorm_c at s3
  have s4 := Thm.allE s3 hv; onorm_c at s4
  exact s4

/-- `instL1T` commutes with `instT`. -/
theorem instL1T_instT_c :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ k, ∀ₒ v, instL1T (instT e a k) v =ₒ instT (instL1T e v) (instL1T a v) k) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ a, ∀ₒ k, ∀ₒ v, instL1T (instT (.bvar 3) a k) v =ₒ instT (instL1T (.bvar 3) v) (instL1T a v) k)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 1)))
      (fun hlt => by
        onorm_c at hlt ⊢
        orw_ [instT_bvar_lt (by otype) (by otype) (by otype) hlt, instL1T_bvar_mul (by otype) (by otype),
          instT_bvar_lt (by otype) (by otype) (by otype) hlt])
      (fun hge => by
        onorm_c at hge ⊢
        have h2 := eq_or_lt_of_le (by otype) (by otype) hge
        refine Thm.disjEH (by otype) (by otype) (by otype) h2
          (fun heq => by
            onorm_c at heq ⊢
            orw_ [← heq, instT_bvar_eq (by otype) (by otype), instL1T_bvar_mul (by otype) (by otype),
              instT_bvar_eq (by otype) (by otype), instL1T_liftT (by otype) (by otype) Obj.zeroTy (by otype)])
          (fun hgt => by
            onorm_c at hgt ⊢
            orw_ [instT_bvar_gt (by otype) (by otype) (by otype) hgt, instL1T_bvar_mul (by otype) (by otype),
              instL1T_bvar_mul (by otype) (by otype), instT_bvar_gt (by otype) (by otype) (by otype) hgt]))
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [instT_sort (by otype) (by otype) (by otype), instL1T_sort_raw (by otype) (by otype),
      instT_sort (by otype) (by otype) (by otype)]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c
    orw_ [instT_const (by otype) (by otype) (by otype), instL1T_const_p_raw (by otype) (by otype),
      instT_const (by otype) (by otype) (by otype)]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c
    olift_c ih1; olift_c ih2
    have h1 := Thm.allE (Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at h1
    have h2 := Thm.allE (Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at h2
    orw_ [instT_app, instL1T_app_raw, instL1T_app_raw, instT_app, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c
    olift_c ih1; olift_c ih2
    have h1 := Thm.allE (Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at h1
    have h2 := Thm.allE (Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 2))) (STy (by otype : Tm env _ (.bvar 1)))) (by otype : Tm env _ (.bvar 0)); onorm_c at h2
    orw_ [instT_lam, instL1T_lam_raw, instL1T_lam_raw, instT_lam, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c
    olift_c ih1; olift_c ih2
    have h1 := Thm.allE (Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at h1
    have h2 := Thm.allE (Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 2))) (STy (by otype : Tm env _ (.bvar 1)))) (by otype : Tm env _ (.bvar 0)); onorm_c at h2
    orw_ [instT_forallE, instL1T_pi_raw, instL1T_pi_raw, instT_forallE, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih; ointro_c; ointro_c; ointro_c
    olift_c ih
    have h1 := Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at h1
    orw_ [instT_proj, instL1T_proj_raw, instL1T_proj_raw, instT_proj, h1]

theorem instL1T_instT {e a k v : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a) (hk : Tm env Γ k) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (instT e a k) v =ₒ instT (instL1T e v) (instL1T a v) k) := by
  have h := (instL1T_instT_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h he; onorm_c at s1
  have s2 := Thm.allE s1 ha; onorm_c at s2
  have s3 := Thm.allE s2 hk; onorm_c at s3
  have s4 := Thm.allE s3 hv; onorm_c at s4
  exact s4

/-- Syntactic predicate: all levels in `e` are closed (`WF 0`). -/
def ExprLevelsWF : VExpr → Prop
  | .bvar _ => True
  | .sort l => l.WF 0
  | .const _ ls => ∀ l ∈ ls, l.WF 0
  | .app f a => ExprLevelsWF f ∧ ExprLevelsWF a
  | .lam D b => ExprLevelsWF D ∧ ExprLevelsWF b
  | .forallE D B => ExprLevelsWF D ∧ ExprLevelsWF B
  | .proj _ _ e => ExprLevelsWF e

private theorem instL1LsT_of_wf : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF 0) →
    ∀ {v : VExpr}, Tm env Γ v → Thm env Γ (instL1LsT (numT (encList encLevel ls)) v =ₒ numT (encList encLevel ls))
  | [], _, v, hv => by
    orw_ [numT_encList_nil encLevel, instL1LsT_zero hv]
  | l :: ls, h, v, hv => by
    have h1 : l.WF 0 := h l (List.Mem.head _)
    have h2 : ∀ l' ∈ ls, l'.WF 0 := fun l' hm => h l' (List.Mem.tail _ hm)
    orw_ [numT_encList_cons encLevel l ls, instL1LsT_cons (by otype) (by otype) hv,
      instL1LvlT_of_wf h1 hv, instL1LsT_of_wf h2 hv]

theorem instL1T_of_wf : ∀ {e : VExpr}, ExprLevelsWF e → ∀ {v : VExpr}, Tm env Γ v →
    Thm env Γ (instL1T (numT (encExpr e)) v =ₒ numT (encExpr e))
  | .bvar i, _, v, hv => by
    orw_ [numT_enc_bvar i, instL1T_bvar_raw (by otype) hv]
  | .sort l, hw, v, hv => by
    orw_ [numT_enc_sort l, instL1T_sort_raw (by otype) hv, instL1LvlT_of_wf hw hv]
  | .const c ls, hw, v, hv => by
    orw_ [numT_enc_const c ls, instL1T_const_raw (by otype) (by otype) hv, instL1LsT_of_wf hw hv]
  | .app f a, ⟨hf, ha⟩, v, hv => by
    orw_ [numT_enc_app f a, instL1T_app_raw (by otype) (by otype) hv, instL1T_of_wf (e := f) hf hv, instL1T_of_wf (e := a) ha hv]
  | .lam D b, ⟨hD, hb⟩, v, hv => by
    orw_ [numT_enc_lam D b, instL1T_lam_raw (by otype) (by otype) hv, instL1T_of_wf (e := D) hD hv, instL1T_of_wf (e := b) hb hv]
  | .forallE D B, ⟨hD, hB⟩, v, hv => by
    orw_ [numT_enc_forallE D B, instL1T_pi_raw (by otype) (by otype) hv, instL1T_of_wf (e := D) hD hv, instL1T_of_wf (e := B) hB hv]
  | .proj s i e, he, v, hv => by
    orw_ [numT_enc_proj s i e, instL1T_proj_raw (by otype) (by otype) (by otype) hv, instL1T_of_wf (e := e) he hv]

private theorem exprLevelsWF_liftN {e : VExpr} (h : ExprLevelsWF e) :
    ∀ n k, ExprLevelsWF (e.liftN n k) := by
  induction e with
  | bvar _ => intros; exact trivial
  | sort _ => intros; exact h
  | const _ _ => intros; exact h
  | app _ _ i1 i2 => intro n k; exact ⟨i1 h.1 n k, i2 h.2 n k⟩
  | lam _ _ i1 i2 | forallE _ _ i1 i2 => intro n k; exact ⟨i1 h.1 n k, i2 h.2 n (k + 1)⟩
  | proj _ _ _ i1 => intro n k; exact i1 h n k

private theorem exprLevelsWF_subst {e : VExpr} (he : ExprLevelsWF e) :
    ∀ {σ : Subst}, (∀ i, ExprLevelsWF (σ i)) → ExprLevelsWF (e.subst σ) := by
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
    | succ j => exact exprLevelsWF_liftN (hσ j) 1 0
  | proj _ _ _ i1 => intro σ hσ; exact i1 he hσ

private theorem exprLevelsWF_lit : ∀ n, ExprLevelsWF (lit n)
  | 0 => by simp [lit, Incomplete.zero, ExprLevelsWF]
  | n + 1 => ⟨by simp [Incomplete.succ, ExprLevelsWF], exprLevelsWF_lit n⟩

private theorem exprLevelsWF_appN {f : VExpr} {args : List VExpr}
    (hf : ExprLevelsWF f) (ha : ∀ a ∈ args, ExprLevelsWF a) : ExprLevelsWF (f.appN args) := by
  induction args generalizing f with
  | nil => exact hf
  | cons a as ih =>
    exact ih ⟨hf, ha a (List.Mem.head _)⟩ (fun x hx => ha x (List.Mem.tail _ hx))

private theorem exprLevelsWF_natRec {m z s n : VExpr}
    (hm : ExprLevelsWF m) (hz : ExprLevelsWF z) (hs : ExprLevelsWF s) (hn : ExprLevelsWF n) :
    ExprLevelsWF (natRec m z s n) :=
  exprLevelsWF_appN (by simp [ExprLevelsWF, VLevel.WF]) (by
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨by simp [nat, ExprLevelsWF], hm⟩
    · exact hz
    · exact hs
    · exact hn)

private theorem exprLevelsWF_PR_tr : ∀ (f : PR), ExprLevelsWF (PR.tr f)
  | .zero => by simp [PR.tr, Incomplete.zero, ExprLevelsWF]
  | .var _ => trivial
  | .succ f => ⟨by simp [Incomplete.succ, ExprLevelsWF], exprLevelsWF_PR_tr f⟩
  | .push h g => ⟨⟨by simp [nat, ExprLevelsWF], exprLevelsWF_PR_tr g⟩, exprLevelsWF_PR_tr h⟩
  | .prec g h =>
    exprLevelsWF_natRec (by simp [nat, ExprLevelsWF]) (exprLevelsWF_liftN (exprLevelsWF_PR_tr g) 1 0)
      ⟨by simp [nat, ExprLevelsWF], ⟨by simp [nat, ExprLevelsWF], exprLevelsWF_liftN (exprLevelsWF_PR_tr h) 1 2⟩⟩ trivial

private theorem exprLevelsWF_ev {f : PR} {l : List VExpr} (hl : ∀ x ∈ l, ExprLevelsWF x) :
    ExprLevelsWF (ev f l) := by
  refine exprLevelsWF_subst (exprLevelsWF_PR_tr f) fun i => ?_
  unfold valS
  induction l generalizing i with
  | nil => simp [Incomplete.zero, ExprLevelsWF]
  | cons x xs ih =>
    cases i with
    | zero => exact hl x (List.Mem.head _)
    | succ j => exact ih (fun y hy => hl y (List.Mem.tail _ hy)) j

private theorem exprLevelsWF_fn (f : PR) : ExprLevelsWF (fn f) := by
  unfold fn fnBody
  refine ⟨by simp [nat, ExprLevelsWF], ⟨by simp [nat, ExprLevelsWF],
    exprLevelsWF_subst (exprLevelsWF_PR_tr f) fun i => ?_⟩⟩
  rcases i with _ | _ | i
  · exact trivial
  · exact trivial
  · exact exprLevelsWF_liftN (exprLevelsWF_liftN (exprLevelsWF_lit 0) 1 0) 1 0

private theorem exprLevelsWF_EvTmpl : ExprLevelsWF (Ev (.bvar 1) (.bvar 0)) := by
  have hEq : ∀ {a b : VExpr}, ExprLevelsWF a → ExprLevelsWF b → ExprLevelsWF (a =ₒ b) := fun ha hb => by
    unfold EqN; exact ⟨by simp [predTy, nat, ExprLevelsWF, VLevel.WF],
      ⟨⟨trivial, exprLevelsWF_liftN ha 1 0⟩, ⟨trivial, exprLevelsWF_liftN (exprLevelsWF_liftN hb 1 0) 1 0⟩⟩⟩
  have hConj : ∀ {P Q : VExpr}, ExprLevelsWF P → ExprLevelsWF Q → ExprLevelsWF (conj P Q) := fun hP hQ => by
    unfold conj imp
    exact ⟨by simp [ExprLevelsWF, VLevel.WF],
      ⟨⟨exprLevelsWF_liftN hP 1 0, ⟨exprLevelsWF_liftN (exprLevelsWF_liftN hQ 1 0) 1 0, trivial⟩⟩, trivial⟩⟩
  have hEx : ∀ {P : VExpr}, ExprLevelsWF P → ExprLevelsWF (ex P) := fun hP => by
    unfold ex imp
    exact ⟨by simp [ExprLevelsWF, VLevel.WF],
      ⟨⟨by simp [nat, ExprLevelsWF], ⟨exprLevelsWF_liftN hP 1 1, trivial⟩⟩, trivial⟩⟩
  have hPair : ∀ {a b : VExpr}, ExprLevelsWF a → ExprLevelsWF b → ExprLevelsWF (Obj.pair a b) := fun ha hb => by
    unfold Obj.pair app2; exact ⟨⟨exprLevelsWF_fn _, hb⟩, ha⟩
  unfold Ev
  exact hEx (hConj (by
    unfold EvalPR.EvalT
    exact hEx (hEq (exprLevelsWF_ev (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hPair trivial trivial
      · exact trivial)) (exprLevelsWF_lit 0)))
    ⟨trivial, trivial⟩)

private theorem exprLevelsWF_rec2 {z s : VExpr} (hz : ExprLevelsWF z) (hs : ExprLevelsWF s) :
    ExprLevelsWF (rec2 z s) := by
  unfold rec2 natRec motive
  exact ⟨by simp [nat, ExprLevelsWF], ⟨by simp [nat, ExprLevelsWF],
    ⟨⟨⟨⟨by simp [ExprLevelsWF, VLevel.WF], ⟨by simp [nat, ExprLevelsWF], by simp [nat, ExprLevelsWF]⟩⟩,
      exprLevelsWF_liftN hz 1 0⟩,
      ⟨by simp [nat, ExprLevelsWF], ⟨by simp [nat, ExprLevelsWF], exprLevelsWF_liftN hs 1 2⟩⟩⟩, trivial⟩⟩⟩

private theorem exprLevelsWF_appTTmpl : ExprLevelsWF (EvalPR.appT (.bvar 1) (.bvar 0)) := by
  have haddF : ExprLevelsWF addF := exprLevelsWF_rec2 trivial (by simp [S, succ, ExprLevelsWF])
  have hmulF : ExprLevelsWF mulF :=
    exprLevelsWF_rec2 (by simp [zero, ExprLevelsWF]) ⟨⟨haddF, trivial⟩, trivial⟩
  unfold EvalPR.appT tagT add mul Obj.pair app2
  exact ⟨⟨haddF, ⟨⟨hmulF, exprLevelsWF_lit 7⟩, ⟨⟨exprLevelsWF_fn _, trivial⟩, trivial⟩⟩⟩, exprLevelsWF_lit 3⟩

theorem instL1T_EvT {P e v : VExpr} (hP : Tm env Γ P) (he : Tm env Γ e) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (EvT P e) v =ₒ EvT (instL1T P v) (instL1T e v)) := by
  unfold EvT evTmplCode
  orw_ [instL1T_instT, instL1T_instT, instL1T_of_wf exprLevelsWF_EvTmpl hv]

theorem instL1T_appTT {a b v : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (appTT a b) v =ₒ appTT (instL1T a v) (instL1T b v)) := by
  unfold appTT appTTmplCode
  orw_ [instL1T_instT, instL1T_instT, instL1T_of_wf exprLevelsWF_appTTmpl hv]

theorem instL1T_motiveTyT_param0 {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1T (motiveTyT param0Code) v =ₒ motiveTyT v) := by
  unfold motiveTyT tagT
  have hn := instL1T_of_wf (env := env) (Γ := Γ) (e := nat) (by simp [nat, ExprLevelsWF]) hv
  orw_ [instL1T_pi_raw (by otype) (by otype) hv, hn, instL1T_sort_raw (by otype) hv, instL1LvlT_param0 hv]

theorem instL1T_recConstT_param0 {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1T (recConstT param0Code) v =ₒ recConstT v) := by
  unfold recConstT tagT
  orw_ [instL1T_const_raw (by otype) (by otype) hv, instL1LsT_cons (by otype) Obj.zeroTy hv,
    instL1LvlT_param0 hv, instL1LsT_zero hv]

theorem instL1T_recTyT_param0 {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1T (recTyT param0Code) v =ₒ recTyT v) := by
  unfold recTyT tagT
  have hz := instL1T_of_wf (env := env) (Γ := Γ) (e := Incomplete.zeroTy) (by simp [Incomplete.zeroTy, Incomplete.zero, ExprLevelsWF]) hv
  have hs := instL1T_of_wf (env := env) (Γ := Γ) (e := succTy) (by simp [succTy, nat, Incomplete.succ, ExprLevelsWF]) hv
  have hn := instL1T_of_wf (env := env) (Γ := Γ) (e := nat) (by simp [nat, ExprLevelsWF]) hv
  have ha := instL1T_of_wf (env := env) (Γ := Γ) (e := .app (.bvar 3) (.bvar 0)) (by simp [ExprLevelsWF]) hv
  orw_ [instL1T_pi_raw (by otype) (by otype) hv, instL1T_motiveTyT_param0 hv,
    instL1T_pi_raw (by otype) (by otype) hv, hz,
    instL1T_pi_raw (by otype) (by otype) hv, hs,
    instL1T_pi_raw (by otype) (by otype) hv, hn, ha]

theorem instL1T_trueST {v : VExpr} (hv : Tm env Γ v) : Thm env Γ (instL1T trueST v =ₒ trueST) :=
  instL1T_of_wf (by simp [trueS, ExprLevelsWF, VLevel.WF]) hv

theorem instL1T_trueIT {v : VExpr} (hv : Tm env Γ v) : Thm env Γ (instL1T trueIT v =ₒ trueIT) :=
  instL1T_of_wf (by simp [trueI, ExprLevelsWF, VLevel.WF]) hv

theorem instL1T_predTyCode {v : VExpr} (hv : Tm env Γ v) : Thm env Γ (instL1T predTyCode v =ₒ predTyCode) :=
  instL1T_of_wf (by simp [predTy, nat, ExprLevelsWF, VLevel.WF]) hv

theorem instL1T_truePredCode {v : VExpr} (hv : Tm env Γ v) : Thm env Γ (instL1T truePredCode v =ₒ truePredCode) :=
  instL1T_of_wf (by simp [truePred, nat, trueS, ExprLevelsWF, VLevel.WF]) hv

end InstL1Lemmas


end Incomplete.RealizeObj
