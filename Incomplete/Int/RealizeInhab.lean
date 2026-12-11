module
import all Init.Prelude
import all Lean.Level

public import Incomplete.Int.RealizeSubCode
public import Incomplete.Int.RealizeHygiene
public import Incomplete.Int.EvalClose

/-!
# Internalized Realizability Combinators (`RealizeInhab`)

Lifts the closed realizability combinators from `Realize.lean` and `EvalPR.lean`
into object-level `BInhabT Δ (...)` rules over `bounded natEnv`:

1. `BInhabT_closed_apply`: generalized closed-theorem lifting for arbitrary closed domain types.
2. Core `EvT` / `EvalTT` combinators (`defeq`, `congr`, `intro`, `elim`, `app_left`, `beta_bw`,
   `iotaZero_bw`, `iotaSucc_bw`, `truePred_of_eval`, `EvalT_{lam,const,succCode,rec0..rec3}`,
   `rzNat_{zero,succ,succ_fn}`).
3. Introduction and elimination for all four `kr`/`rz` Pi combinators
   (`krPiPropSmallT`, `krPiPropLargeT`, `rzPiSmallT`, `rzPiLargeT`).
4. Universe-independent `Nat.rec` realizability (`natRec_ev_ind_c` and `BInhabT_natRec_ev_ind`),
   instantiable at ANY `P : relTyCode` (handling both `Nat.rec.{0}` and `Nat.rec.{1}` at
   arbitrary target universe `lM` with `le1T lM = 0`).
5. Closed extraction (`ProvSymT_of_BInhabT_zero` and `BInhabT_lem_extractor`).
-/

@[expose] public section

namespace Incomplete.RealizeObj

open Lean4Lean
open Obj hiding tlL appT appT_liftN appT_inst
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct
  FriedmanObj FriedmanCtx FriedmanSound Realize EvalPR EvalLaws EvalClose

attribute [local irreducible] evTmplCode appTTmplCode eqNTmplCode lamTTmplCode
  evalTTmplCode instTTmplCode liftTTmplCode bvarETmplCode constETmplCode leqS1TmplCode subCodeT

section ClosedApply
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

private theorem otrans {Δ : List VExpr} {a b c : VExpr}
    (h1 : Thm env Δ (a =ₒ b)) (h2 : Thm env Δ (b =ₒ c))
    (ha : Tm env Δ a := by otype) (hb : Tm env Δ b := by otype) (hc : Tm env Δ c := by otype) :
    Thm env Δ (a =ₒ c) := Thm.trans ha hb hc h1 h2

private theorem osymm {Δ : List VExpr} {a b : VExpr}
    (h : Thm env Δ (a =ₒ b)) (ha : Tm env Δ a := by otype) (hb : Tm env Δ b := by otype) :
    Thm env Δ (b =ₒ a) := Thm.symm ha hb h

/-- Closed template encoding `recCode (.bvar 0)` (`= constE (numT recNameCode) (.bvar 0)`). -/
noncomputable def recCodeTmplCode : VExpr := numT (encExpr (recCode (.bvar 0)))
/-- Object-level encoded `recCode ls`. -/
noncomputable def recCodeTT (ls : VExpr) : VExpr := instT recCodeTmplCode ls zero

@[obj_simp] theorem recCodeTmplCode_liftN {n k : Nat} : recCodeTmplCode.liftN n k = recCodeTmplCode := numT_liftN _
@[obj_simp] theorem recCodeTmplCode_inst {x : VExpr} {k : Nat} : recCodeTmplCode.inst x k = recCodeTmplCode := numT_inst _
@[obj_simp] theorem recCodeTT_liftN {ls : VExpr} {n k : Nat} : (recCodeTT ls).liftN n k = recCodeTT (ls.liftN n k) := by
  simp only [recCodeTT, instT_liftN, recCodeTmplCode_liftN, zero_liftN]
@[obj_simp] theorem recCodeTT_inst {ls x : VExpr} {k : Nat} : (recCodeTT ls).inst x k = recCodeTT (ls.inst x k) := by
  simp only [recCodeTT, instT_inst, recCodeTmplCode_inst, zero_inst]
theorem recCodeTmplCodeTy : Tm env Γ recCodeTmplCode := by unfold recCodeTmplCode; otype
theorem recCodeTTTy {ls : VExpr} (hls : Tm env Γ ls) : Tm env Γ (recCodeTT ls) := by unfold recCodeTT recCodeTmplCode; otype
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact recCodeTmplCodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine recCodeTTTy ?_) <;> otype))

theorem instT_recCodeTT {ls x k : VExpr} (hls : Tm env Γ ls) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (recCodeTT ls) x k =ₒ recCodeTT (instT ls x k)) := by
  have hcl : (recCode (.bvar 0)).ClosedN 1 :=
    bdefeq_closedN_nats (k := 1) (recCodeTy (env := bounded natEnv) (Γ := [nat]) (.bvar .zero))
  have h1 := instT_instT (by otype : Tm env Γ recCodeTmplCode) hls hx Obj.zeroTy hk (zero_le hk)
  have h2 := instT_closed_expr (recCode (.bvar 0)) 1 hcl hx (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk))
  unfold recCodeTT; unfold recCodeTmplCode at h1; unfold recCodeTmplCode; orw_ [h1, h2, sub_zero hk]

theorem recCodeTT_numT (a : VExpr) :
    Thm env Γ (recCodeTT (numT (encExpr a)) =ₒ numT (encExpr (recCode a))) := by
  unfold recCodeTT recCodeTmplCode
  have heq : (recCode (.bvar 0)).inst a 0 = recCode a := by
    simp only [recCode_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero]
  rw [← heq]; exact instT_numT0 (recCode (.bvar 0)) a

theorem BDeriv_recCodeTT_defeq {g ls1 ls2 : VExpr}
    (hg : Tm env Γ g) (hls1 : Tm env Γ ls1) (hls2 : Tm env Γ ls2)
    (hdls : Thm env Γ (BDeriv natT g ls1 ls2 natCode)) :
    Thm env Γ (BDeriv natT g (recCodeTT ls1) (recCodeTT ls2) natCode) :=
  BDeriv_tmpl1 (recCodeTy (env := bounded natEnv) (Γ := [nat]) (.bvar .zero))
    (by simp [nat, VExpr.ClosedN]) hg hls1 hls2 hdls

attribute [local irreducible] recCodeTmplCode

private theorem instArgsT_recCodeTT (as : List VExpr) : ∀ {ls : VExpr},
    Tms env Γ as → Tm env Γ ls →
    Thm env Γ (instArgsT as (recCodeTT ls) =ₒ recCodeTT (instArgsT as ls)) := by
  induction as with
  | nil => intro ls _ hls; rw [instArgsT_nil, instArgsT_nil]; exact Thm.refl (recCodeTTTy hls)
  | cons a as ih =>
    intro ls h hls
    cases h with | cons ha has =>
      rw [instArgsT_cons, instArgsT_cons]
      have hls' := instTTy hls ha (litTy as.length)
      exact Thm.trans
        (instArgsTTy as has (instTTy (recCodeTTTy hls) ha (litTy as.length)))
        (instArgsTTy as has (recCodeTTTy hls'))
        (recCodeTTTy (instArgsTTy as has hls'))
        (instArgsT_congr as has (instT_recCodeTT hls ha (litTy as.length)) (instTTy (recCodeTTTy hls) ha (litTy as.length)) (recCodeTTTy hls'))
        (ih has hls')

theorem BInhabT_litT_recCode {Δ ls : VExpr} (hΔ : Tm (bounded natEnv) Γ Δ) (hls : Tm (bounded natEnv) Γ ls) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EqNT (recCodeTT (litT ls)) (litT (recCode ls)))) := by
  let f : PR := tagC 7 2 (cpair (num recNameCode) (var 0))
  have hev_gen : Thm (bounded natEnv) (List.replicate 2 nat) (ev f (args 1 1) =ₒ recCode (.bvar 1)) := by
    simp only [f, args, recCode, tagT, List.replicate]
    orw_ [ev_tagC (by otype), ev_cpair (by otype), ← numT_lit recNameCode]
  have hev : Thm (bounded natEnv) Γ (ev f [ls] =ₒ recCode ls) := by
    unfold f recCode tagT
    orw_ [ev_tagC (by otype), ev_cpair (by otype), ← numT_lit recNameCode]
  have h1 := BInhabT_pr_eq f 1 (recCode (.bvar 1)) (by simp only [List.replicate]; otype) hev_gen hΔ (.cons hls .nil) rfl
  have has : Tms (bounded natEnv) Γ [litT ls, litT (ev f [ls])] := by otype
  have hred : Thm (bounded natEnv) Γ (instArgsT [litT ls, litT (ev f [ls])]
      (numT (encExpr (EqN (recCode (.bvar 1)) (.bvar 0)))) =ₒ
      EqNT (recCodeTT (litT ls)) (litT (recCode ls))) := by
    orw_ [← EqNT_numT, ← recCodeTT_numT, numT_bvarE_lit 1, numT_bvarE_lit 0,
      instArgsT_EqNT _ has, instArgsT_recCodeTT _ has,
      instArgsT_bvarE_val _ has 1 (litT ls), instArgsT_bvarE_val0 _ has (litT (ev f [ls])), hev]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred h1

theorem appE_numT (f a : VExpr) :
    Thm env Γ (appE (numT (encExpr f)) (numT (encExpr a)) =ₒ numT (encExpr (.app f a))) := by
  unfold appE; exact osymm (numT_enc_app f a)

theorem allE_numT (B : VExpr) :
    Thm env Γ (allE (numT (encExpr B)) =ₒ numT (encExpr (all B))) := by
  unfold allE piE natCode; exact osymm (numT_enc_forallE nat B)

theorem piE_numT (A B : VExpr) :
    Thm env Γ (piE (numT (encExpr A)) (numT (encExpr B)) =ₒ numT (encExpr (.forallE A B))) := by
  unfold piE; exact osymm (numT_enc_forallE A B)

private theorem closed_nat : nat.ClosedN 0 := by simp [nat, VExpr.ClosedN]
private theorem closed_predTy : predTy.ClosedN 0 := by simp [predTy, nat, VExpr.ClosedN]
private theorem closed_relTy : relTy.ClosedN 0 := by simp [relTy, predTy, nat, VExpr.ClosedN]
private theorem closed_prop : (VExpr.sort .zero).ClosedN 0 := trivial

/-- General `instArgsTAt k as B`: substitutes `as` at de Bruijn positions `k + as.length - 1` down to `k`.
Allows commuting `instArgsT` under `allE` binders cleanly in `BInhabT_Ev_elim` and `BInhabT_natRec_ev_ind`. -/
def instArgsTAt (k : Nat) : List VExpr → VExpr → VExpr
  | [], B => B
  | a :: as, B => instArgsTAt k as (instT B a (lit (k + as.length)))

@[obj_simp] theorem instArgsTAt_liftN : ∀ (k : Nat) (as : List VExpr) (B : VExpr) (m j : Nat),
    (instArgsTAt k as B).liftN m j = instArgsTAt k (as.map (·.liftN m j)) (B.liftN m j)
  | _, [], _, _, _ => rfl
  | k, a :: as, B, m, j => by
    simp only [instArgsTAt, List.map_cons, instArgsTAt_liftN, instT_liftN, lit_liftN, List.length_map]

@[obj_simp] theorem instArgsTAt_inst : ∀ (k : Nat) (as : List VExpr) (B x : VExpr) (j : Nat),
    (instArgsTAt k as B).inst x j = instArgsTAt k (as.map (·.inst x j)) (B.inst x j)
  | _, [], _, _, _ => rfl
  | k, a :: as, B, x, j => by
    simp only [instArgsTAt, List.map_cons, instArgsTAt_inst, instT_inst, lit_inst, List.length_map]

private theorem instArgsTAt_nil (k : Nat) (B : VExpr) : instArgsTAt k [] B = B := rfl
private theorem instArgsTAt_cons (k : Nat) (a : VExpr) (as : List VExpr) (B : VExpr) :
    instArgsTAt k (a :: as) B = instArgsTAt k as (instT B a (lit (k + as.length))) := rfl

private theorem instArgsTAtTy : ∀ (k : Nat) {as : List VExpr} {B : VExpr},
    Tms env Γ as → Tm env Γ B → Tm env Γ (instArgsTAt k as B)
  | _, [], _, _, hB => hB
  | k, _ :: _, _, .cons ha has, hB => by rw [instArgsTAt_cons]; exact instArgsTAtTy k has (instTTy hB ha (litTy _))

private theorem instArgsT_eq_at0 (as : List VExpr) : ∀ (B : VExpr),
    instArgsT as B = instArgsTAt 0 as B := by
  induction as with
  | nil => intro B; rw [instArgsT_nil, instArgsTAt_nil]
  | cons a as ih => intro B; rw [instArgsT_cons, instArgsTAt_cons, Nat.zero_add, ih]

attribute [local irreducible] instArgsTAt

private theorem instArgsTAt_congr (k : Nat) (as : List VExpr) : ∀ {B1 B2 : VExpr},
    Thm env Γ (B1 =ₒ B2) → Tms env Γ as → (hB1 : Tm env Γ B1 := by otype) → (hB2 : Tm env Γ B2 := by otype) →
    Thm env Γ (instArgsTAt k as B1 =ₒ instArgsTAt k as B2) := by
  induction as with
  | nil => intro _ _ h _ _ _; rw [instArgsTAt_nil, instArgsTAt_nil]; exact h
  | cons a as ih =>
    intro B1 B2 heq h hB1 hB2
    cases h with | cons ha has =>
      rw [instArgsTAt_cons, instArgsTAt_cons]
      exact ih (by orw_ [heq]) has (instTTy hB1 ha (litTy (k + as.length))) (instTTy hB2 ha (litTy (k + as.length)))

private theorem instT_liftT_succ_at (m : Nat) {x y : VExpr} (hx : Tm env Γ x) (hy : Tm env Γ y) :
    Thm env Γ (instT (liftT (lit (m + 1)) x zero) y (lit m) =ₒ liftT (lit m) x zero) := by
  have hab : Thm env Γ (liftT (lit 1) (liftT (lit m) x zero) (lit m) =ₒ liftT (lit (m + 1)) x zero) := by
    rw [lit_eq_succ (j := m)]
    exact liftT_liftT_absorb (litTy m) hx Obj.zeroTy (litTy m) (zero_le (litTy m))
      (by orw_ [zero_add (litTy m)]; exact le_refl (litTy m))
  orw_ [← hab, instT_liftT_self (liftTTy (litTy m) hx Obj.zeroTy) hy (litTy m)]

private theorem instArgsTAt_impE (k : Nat) (as : List VExpr) : ∀ {A B : VExpr},
    Tms env Γ as → Tm env Γ A → Tm env Γ B →
    Thm env Γ (instArgsTAt k as (impE A B) =ₒ impE (instArgsTAt k as A) (instArgsTAt k as B)) := by
  induction as with
  | nil => intro A B _ hA hB; rw [instArgsTAt_nil, instArgsTAt_nil, instArgsTAt_nil]; exact Thm.refl (impETy hA hB)
  | cons a as ih =>
    intro A B h hA hB
    cases h with | cons ha has =>
      rw [instArgsTAt_cons, instArgsTAt_cons, instArgsTAt_cons]
      have hA' := instTTy hA ha (litTy (k + as.length))
      have hB' := instTTy hB ha (litTy (k + as.length))
      exact Thm.trans
        (instArgsTAtTy k has (instTTy (impETy hA hB) ha (litTy (k + as.length))))
        (instArgsTAtTy k has (impETy hA' hB'))
        (impETy (instArgsTAtTy k has hA') (instArgsTAtTy k has hB'))
        (instArgsTAt_congr k as (instT_impE hA hB ha (litTy (k + as.length))) has (instTTy (impETy hA hB) ha (litTy (k + as.length))) (impETy hA' hB'))
        (ih has hA' hB')

private theorem instArgsTAt_allE (k : Nat) (as : List VExpr) : ∀ {B : VExpr},
    Tms env Γ as → Tm env Γ B →
    Thm env Γ (instArgsTAt k as (allE B) =ₒ allE (instArgsTAt (k + 1) as B)) := by
  induction as with
  | nil => intro B _ hB; rw [instArgsTAt_nil, instArgsTAt_nil]; exact Thm.refl (allETy hB)
  | cons a as ih =>
    intro B h hB
    cases h with | cons ha has =>
      rw [instArgsTAt_cons, instArgsTAt_cons]
      have hstep : Thm env Γ (instT (allE B) a (lit (k + as.length)) =ₒ allE (instT B a (lit ((k + 1) + as.length)))) := by
        unfold allE piE natCode
        have heq : S (lit (k + as.length)) = lit ((k + 1) + as.length) := by
          rw [show (k + 1) + as.length = (k + as.length) + 1 by omega, lit_eq_succ]
        orw_ [instT_forallE, instT_closed_expr nat 0 closed_nat ha (litTy _) (zero_le (litTy _))]
        rw [heq]; orefl
      have hB' := instTTy hB ha (litTy ((k + 1) + as.length))
      exact Thm.trans
        (instArgsTAtTy k has (instTTy (allETy hB) ha (litTy (k + as.length))))
        (instArgsTAtTy k has (allETy hB'))
        (allETy (instArgsTAtTy (k + 1) has hB'))
        (instArgsTAt_congr k as hstep has (instTTy (allETy hB) ha (litTy (k + as.length))) (allETy hB'))
        (ih has hB')

private theorem instArgsTAt_EvT (k : Nat) (as : List VExpr) : ∀ {P e : VExpr},
    Tms env Γ as → Tm env Γ P → Tm env Γ e →
    Thm env Γ (instArgsTAt k as (EvT P e) =ₒ EvT (instArgsTAt k as P) (instArgsTAt k as e)) := by
  induction as with
  | nil => intro P e _ hP he; rw [instArgsTAt_nil, instArgsTAt_nil, instArgsTAt_nil]; exact Thm.refl (EvTTy hP he)
  | cons a as ih =>
    intro P e h hP he
    cases h with | cons ha has =>
      rw [instArgsTAt_cons, instArgsTAt_cons, instArgsTAt_cons]
      have hP' := instTTy hP ha (litTy (k + as.length))
      have he' := instTTy he ha (litTy (k + as.length))
      exact Thm.trans
        (instArgsTAtTy k has (instTTy (EvTTy hP he) ha (litTy (k + as.length))))
        (instArgsTAtTy k has (EvTTy hP' he'))
        (EvTTy (instArgsTAtTy k has hP') (instArgsTAtTy k has he'))
        (instArgsTAt_congr k as (instT_EvT hP he ha (litTy (k + as.length))) has (instTTy (EvTTy hP he) ha (litTy (k + as.length))) (EvTTy hP' he'))
        (ih has hP' he')

private theorem instArgsTAt_EvalTT (k : Nat) (as : List VExpr) : ∀ {e v : VExpr},
    Tms env Γ as → Tm env Γ e → Tm env Γ v →
    Thm env Γ (instArgsTAt k as (EvalTT e v) =ₒ EvalTT (instArgsTAt k as e) (instArgsTAt k as v)) := by
  induction as with
  | nil => intro e v _ he hv; rw [instArgsTAt_nil, instArgsTAt_nil, instArgsTAt_nil]; exact Thm.refl (EvalTTTy he hv)
  | cons a as ih =>
    intro e v h he hv
    cases h with | cons ha has =>
      rw [instArgsTAt_cons, instArgsTAt_cons, instArgsTAt_cons]
      have he' := instTTy he ha (litTy (k + as.length))
      have hv' := instTTy hv ha (litTy (k + as.length))
      exact Thm.trans
        (instArgsTAtTy k has (instTTy (EvalTTTy he hv) ha (litTy (k + as.length))))
        (instArgsTAtTy k has (EvalTTTy he' hv'))
        (EvalTTTy (instArgsTAtTy k has he') (instArgsTAtTy k has hv'))
        (instArgsTAt_congr k as (instT_EvalTT he hv ha (litTy (k + as.length))) has (instTTy (EvalTTTy he hv) ha (litTy (k + as.length))) (EvalTTTy he' hv'))
        (ih has he' hv')

private theorem instArgsTAt_appTT (k : Nat) (as : List VExpr) : ∀ {f a : VExpr},
    Tms env Γ as → Tm env Γ f → Tm env Γ a →
    Thm env Γ (instArgsTAt k as (appTT f a) =ₒ appTT (instArgsTAt k as f) (instArgsTAt k as a)) := by
  induction as with
  | nil => intro f a _ hf ha; rw [instArgsTAt_nil, instArgsTAt_nil, instArgsTAt_nil]; exact Thm.refl (appTTTy hf ha)
  | cons x as ih =>
    intro f a h hf ha
    cases h with | cons hx has =>
      rw [instArgsTAt_cons, instArgsTAt_cons, instArgsTAt_cons]
      have hf' := instTTy hf hx (litTy (k + as.length))
      have ha' := instTTy ha hx (litTy (k + as.length))
      exact Thm.trans
        (instArgsTAtTy k has (instTTy (appTTTy hf ha) hx (litTy (k + as.length))))
        (instArgsTAtTy k has (appTTTy hf' ha'))
        (appTTTy (instArgsTAtTy k has hf') (instArgsTAtTy k has ha'))
        (instArgsTAt_congr k as (instT_appTT hf ha hx (litTy (k + as.length))) has (instTTy (appTTTy hf ha) hx (litTy (k + as.length))) (appTTTy hf' ha'))
        (ih has hf' ha')

private theorem instArgsTAt_recCodeTT (k : Nat) (as : List VExpr) : ∀ {ls : VExpr},
    Tms env Γ as → Tm env Γ ls →
    Thm env Γ (instArgsTAt k as (recCodeTT ls) =ₒ recCodeTT (instArgsTAt k as ls)) := by
  induction as with
  | nil => intro ls _ hls; rw [instArgsTAt_nil, instArgsTAt_nil]; exact Thm.refl (recCodeTTTy hls)
  | cons x as ih =>
    intro ls h hls
    cases h with | cons hx has =>
      rw [instArgsTAt_cons, instArgsTAt_cons]
      have hls' := instTTy hls hx (litTy (k + as.length))
      exact Thm.trans
        (instArgsTAtTy k has (instTTy (recCodeTTTy hls) hx (litTy (k + as.length))))
        (instArgsTAtTy k has (recCodeTTTy hls'))
        (recCodeTTTy (instArgsTAtTy k has hls'))
        (instArgsTAt_congr k as (instT_recCodeTT hls hx (litTy (k + as.length))) has (instTTy (recCodeTTTy hls) hx (litTy (k + as.length))) (recCodeTTTy hls'))
        (ih has hls')

private theorem instArgsTAt_appE (k : Nat) (as : List VExpr) : ∀ {f a : VExpr},
    Tms env Γ as → Tm env Γ f → Tm env Γ a →
    Thm env Γ (instArgsTAt k as (appE f a) =ₒ appE (instArgsTAt k as f) (instArgsTAt k as a)) := by
  induction as with
  | nil => intro f a _ hf ha; rw [instArgsTAt_nil, instArgsTAt_nil, instArgsTAt_nil]; exact Thm.refl (appETy hf ha)
  | cons x as ih =>
    intro f a h hf ha
    cases h with | cons hx has =>
      rw [instArgsTAt_cons, instArgsTAt_cons, instArgsTAt_cons]
      have hf' := instTTy hf hx (litTy (k + as.length))
      have ha' := instTTy ha hx (litTy (k + as.length))
      exact Thm.trans
        (instArgsTAtTy k has (instTTy (appETy hf ha) hx (litTy (k + as.length))))
        (instArgsTAtTy k has (appETy hf' ha'))
        (appETy (instArgsTAtTy k has hf') (instArgsTAtTy k has ha'))
        (instArgsTAt_congr k as (instT_app hf ha hx (litTy (k + as.length))) has (instTTy (appETy hf ha) hx (litTy (k + as.length))) (appETy hf' ha'))
        (ih has hf' ha')

private theorem instArgsTAt_closed_expr (e : VExpr) (hcl : e.ClosedN 0) (k : Nat) (as : List VExpr) :
    Tms env Γ as →
    Thm env Γ (instArgsTAt k as (numT (encExpr e)) =ₒ numT (encExpr e)) := by
  induction as with
  | nil => intro _; rw [instArgsTAt_nil]; exact Thm.refl (numTTy _)
  | cons x as ih =>
    intro h
    cases h with | cons hx has =>
      rw [instArgsTAt_cons]
      exact Thm.trans
        (instArgsTAtTy k has (instTTy (numTTy _) hx (litTy (k + as.length))))
        (instArgsTAtTy k has (numTTy _))
        (numTTy _)
        (instArgsTAt_congr k as (instT_closed_expr e 0 hcl hx (litTy (k + as.length)) (zero_le (litTy (k + as.length)))) has (instTTy (numTTy _) hx (litTy (k + as.length))) (numTTy _))
        (ih has)

private theorem instArgsTAt_bvarE_lt (k : Nat) (as : List VExpr) : ∀ (i : Nat),
    Tms env Γ as → i < k →
    Thm env Γ (instArgsTAt k as (bvarE (lit i)) =ₒ bvarE (lit i)) := by
  induction as with
  | nil => intro i _ _; rw [instArgsTAt_nil]; exact Thm.refl (bvarETy (litTy i))
  | cons x as ih =>
    intro i h hi
    cases h with | cons hx has =>
      rw [instArgsTAt_cons]
      have hlt : i < k + as.length := by omega
      exact Thm.trans
        (instArgsTAtTy k has (instTTy (bvarETy (litTy i)) hx (litTy (k + as.length))))
        (instArgsTAtTy k has (bvarETy (litTy i)))
        (bvarETy (litTy i))
        (instArgsTAt_congr k as (instT_bvarE_lt (litTy i) hx (litTy (k + as.length)) (lit_lt hlt)) has (instTTy (bvarETy (litTy i)) hx (litTy (k + as.length))) (bvarETy (litTy i)))
        (ih i has hi)

private theorem instArgsTAt_liftT_len (k : Nat) (as : List VExpr) : ∀ {x : VExpr},
    Tms env Γ as → Tm env Γ x →
    Thm env Γ (instArgsTAt k as (liftT (lit (k + as.length)) x zero) =ₒ liftT (lit k) x zero) := by
  induction as with
  | nil => intro x _ hx; rw [instArgsTAt_nil, List.length_nil, Nat.add_zero]; exact Thm.refl (liftTTy (litTy k) hx Obj.zeroTy)
  | cons a as ih =>
    intro x h hx
    cases h with | cons ha has =>
      rw [instArgsTAt_cons, List.length_cons]
      have h1 : Thm env Γ (instT (liftT (lit (k + (as.length + 1))) x zero) a (lit (k + as.length)) =ₒ
          liftT (lit (k + as.length)) x zero) := by
        rw [show k + (as.length + 1) = (k + as.length) + 1 by omega]
        exact instT_liftT_succ_at (k + as.length) hx ha
      exact Thm.trans
        (instArgsTAtTy k has (instTTy (liftTTy (litTy _) hx Obj.zeroTy) ha (litTy (k + as.length))))
        (instArgsTAtTy k has (liftTTy (litTy (k + as.length)) hx Obj.zeroTy))
        (liftTTy (litTy k) hx Obj.zeroTy)
        (instArgsTAt_congr k as h1 has (instTTy (liftTTy (litTy _) hx Obj.zeroTy) ha (litTy (k + as.length))) (liftTTy (litTy (k + as.length)) hx Obj.zeroTy))
        (ih has hx)

omit E in
private theorem tms_getElem_inhab : ∀ {as : List VExpr}, Tms env Γ as → ∀ (j : Nat) (hj : j < as.length),
    Tm env Γ (as[j]'hj)
  | _ :: _, .cons ha _, 0, _ => ha
  | _ :: _, .cons _ has, j + 1, hj => tms_getElem_inhab has j (Nat.lt_of_succ_lt_succ hj)

private theorem instArgsTAt_bvarE_ge (k : Nat) (as : List VExpr) : Tms env Γ as → ∀
    (i : Nat) (_hlo : k ≤ i) (hhi : i < k + as.length),
    Thm env Γ (instArgsTAt k as (bvarE (lit i)) =ₒ liftT (lit k) (as[k + as.length - 1 - i]'(by omega)) zero) := by
  induction as with
  | nil => intro _ _ _ hhi; simp at hhi; omega
  | cons a as ih =>
    intro h i hlo hhi
    cases h with | cons ha has =>
      rw [instArgsTAt_cons]
      simp only [List.length_cons] at hhi ⊢
      by_cases heq : i = k + as.length
      · subst heq
        have hidx : k + (as.length + 1) - 1 - (k + as.length) = 0 := by omega
        simp only [hidx, List.getElem_cons_zero]
        exact Thm.trans
          (instArgsTAtTy k has (instTTy (bvarETy (litTy (k + as.length))) ha (litTy (k + as.length))))
          (instArgsTAtTy k has (liftTTy (litTy (k + as.length)) ha Obj.zeroTy))
          (liftTTy (litTy k) ha Obj.zeroTy)
          (instArgsTAt_congr k as (instT_bvarE_eq ha (litTy (k + as.length))) has
            (instTTy (bvarETy (litTy (k + as.length))) ha (litTy (k + as.length)))
            (liftTTy (litTy (k + as.length)) ha Obj.zeroTy))
          (instArgsTAt_liftT_len k as has ha)
      · have hlt : i < k + as.length := by omega
        have hidx : k + (as.length + 1) - 1 - i = (k + as.length - 1 - i) + 1 := by omega
        simp only [hidx, List.getElem_cons_succ]
        exact Thm.trans
          (instArgsTAtTy k has (instTTy (bvarETy (litTy i)) ha (litTy (k + as.length))))
          (instArgsTAtTy k has (bvarETy (litTy i)))
          (liftTTy (litTy k) (tms_getElem_inhab has (k + as.length - 1 - i) (by omega)) Obj.zeroTy)
          (instArgsTAt_congr k as (instT_bvarE_lt (litTy i) ha (litTy (k + as.length)) (lit_lt hlt)) has
            (instTTy (bvarETy (litTy i)) ha (litTy (k + as.length))) (bvarETy (litTy i)))
          (ih has i hlo hlt)

private theorem instArgsTAt_bvarE_zero (as : List VExpr) (has : Tms env Γ as)
    (i : Nat) (hi : i < as.length) :
    Thm env Γ (instArgsTAt 0 as (bvarE (lit i)) =ₒ as[as.length - 1 - i]'(by omega)) := by
  have h := instArgsTAt_bvarE_ge 0 as has i (Nat.zero_le _) (by omega)
  simp only [Nat.zero_add, lit_zero] at h
  have hmem := tms_getElem_inhab has (as.length - 1 - i) (by omega)
  exact Thm.trans (instArgsTAtTy 0 has (bvarETy (litTy i))) (liftTTy Obj.zeroTy hmem Obj.zeroTy) hmem h
    (liftT_zero_n hmem Obj.zeroTy)

private theorem instArgsTAt_bvarE_ge_val (k : Nat) (as : List VExpr) (has : Tms env Γ as)
    (i : Nat) (x : VExpr) (hlo : k ≤ i := by omega) (hhi : i < k + as.length := by simp)
    (hx : as[k + as.length - 1 - i]'(by omega) = x := by simp) :
    Thm env Γ (instArgsTAt k as (bvarE (lit i)) =ₒ liftT (lit k) x zero) := by
  have h := instArgsTAt_bvarE_ge k as has i hlo hhi; rw [hx] at h; exact h

private theorem instArgsTAt_bvarE_zero_val (as : List VExpr) (has : Tms env Γ as)
    (i : Nat) (x : VExpr) (hi : i < as.length := by simp)
    (hx : as[as.length - 1 - i]'(by omega) = x := by simp) :
    Thm env Γ (instArgsTAt 0 as (bvarE (lit i)) =ₒ x) := by
  have h := instArgsTAt_bvarE_zero as has i hi; rw [hx] at h; exact h

private theorem instArgsTAt_bvarE_zero_val0 (as : List VExpr) (has : Tms env Γ as)
    (x : VExpr) (hi : 0 < as.length := by simp)
    (hx : as[as.length - 1]'(by omega) = x := by simp) :
    Thm env Γ (instArgsTAt 0 as (bvarE zero) =ₒ x) := by
  have h := instArgsTAt_bvarE_zero as has 0 hi
  simp only [lit_zero, Nat.sub_zero] at h
  rw [hx] at h; exact h

private theorem instArgsTAt_bvarE_lt_0 (k : Nat) (as : List VExpr) (has : Tms env Γ as) (hk : 0 < k := by omega) :
    Thm env Γ (instArgsTAt k as (bvarE zero) =ₒ bvarE zero) := by
  have h := instArgsTAt_bvarE_lt k as 0 has hk
  simpa only [lit_zero] using h

private theorem instArgsTAt_EqNT (k : Nat) (as : List VExpr) : ∀ {a b : VExpr},
    Tms env Γ as → Tm env Γ a → Tm env Γ b →
    Thm env Γ (instArgsTAt k as (EqNT a b) =ₒ EqNT (instArgsTAt k as a) (instArgsTAt k as b)) := by
  induction as with
  | nil => intro a b _ ha hb; rw [instArgsTAt_nil, instArgsTAt_nil, instArgsTAt_nil]; exact Thm.refl (EqNTTy ha hb)
  | cons x as ih =>
    intro a b h ha hb
    cases h with | cons hx has =>
      rw [instArgsTAt_cons, instArgsTAt_cons, instArgsTAt_cons]
      have ha' := instTTy ha hx (litTy (k + as.length))
      have hb' := instTTy hb hx (litTy (k + as.length))
      exact Thm.trans
        (instArgsTAtTy k has (instTTy (EqNTTy ha hb) hx (litTy (k + as.length))))
        (instArgsTAtTy k has (EqNTTy ha' hb'))
        (EqNTTy (instArgsTAtTy k has ha') (instArgsTAtTy k has hb'))
        (instArgsTAt_congr k as (instT_EqNT ha hb hx (litTy (k + as.length))) has (instTTy (EqNTTy ha hb) hx (litTy (k + as.length))) (EqNTTy ha' hb'))
        (ih has ha' hb')

private theorem instArgsTAt_lamTT (k : Nat) (as : List VExpr) : ∀ {a b : VExpr},
    Tms env Γ as → Tm env Γ a → Tm env Γ b →
    Thm env Γ (instArgsTAt k as (lamTT a b) =ₒ lamTT (instArgsTAt k as a) (instArgsTAt k as b)) := by
  induction as with
  | nil => intro a b _ ha hb; rw [instArgsTAt_nil, instArgsTAt_nil, instArgsTAt_nil]; exact Thm.refl (lamTTTy ha hb)
  | cons x as ih =>
    intro a b h ha hb
    cases h with | cons hx has =>
      rw [instArgsTAt_cons, instArgsTAt_cons, instArgsTAt_cons]
      have ha' := instTTy ha hx (litTy (k + as.length))
      have hb' := instTTy hb hx (litTy (k + as.length))
      exact Thm.trans
        (instArgsTAtTy k has (instTTy (lamTTTy ha hb) hx (litTy (k + as.length))))
        (instArgsTAtTy k has (lamTTTy ha' hb'))
        (lamTTTy (instArgsTAtTy k has ha') (instArgsTAtTy k has hb'))
        (instArgsTAt_congr k as (instT_lamTT ha hb hx (litTy (k + as.length))) has (instTTy (lamTTTy ha hb) hx (litTy (k + as.length))) (lamTTTy ha' hb'))
        (ih has ha' hb')

private theorem instArgsTAt_instTT (k : Nat) (as : List VExpr) : ∀ {a b c : VExpr},
    Tms env Γ as → Tm env Γ a → Tm env Γ b → Tm env Γ c →
    Thm env Γ (instArgsTAt k as (instTT a b c) =ₒ instTT (instArgsTAt k as a) (instArgsTAt k as b) (instArgsTAt k as c)) := by
  induction as with
  | nil => intro a b c _ ha hb hc; rw [instArgsTAt_nil, instArgsTAt_nil, instArgsTAt_nil, instArgsTAt_nil]; exact Thm.refl (instTTTy ha hb hc)
  | cons x as ih =>
    intro a b c h ha hb hc
    cases h with | cons hx has =>
      rw [instArgsTAt_cons, instArgsTAt_cons, instArgsTAt_cons, instArgsTAt_cons]
      have ha' := instTTy ha hx (litTy (k + as.length))
      have hb' := instTTy hb hx (litTy (k + as.length))
      have hc' := instTTy hc hx (litTy (k + as.length))
      exact Thm.trans
        (instArgsTAtTy k has (instTTy (instTTTy ha hb hc) hx (litTy (k + as.length))))
        (instArgsTAtTy k has (instTTTy ha' hb' hc'))
        (instTTTy (instArgsTAtTy k has ha') (instArgsTAtTy k has hb') (instArgsTAtTy k has hc'))
        (instArgsTAt_congr k as (instT_instTT ha hb hc hx (litTy (k + as.length))) has (instTTy (instTTTy ha hb hc) hx (litTy (k + as.length))) (instTTTy ha' hb' hc'))
        (ih has ha' hb' hc')

private theorem instArgsTAt_constETT (k : Nat) (as : List VExpr) : ∀ {a b : VExpr},
    Tms env Γ as → Tm env Γ a → Tm env Γ b →
    Thm env Γ (instArgsTAt k as (constETT a b) =ₒ constETT (instArgsTAt k as a) (instArgsTAt k as b)) := by
  induction as with
  | nil => intro a b _ ha hb; rw [instArgsTAt_nil, instArgsTAt_nil, instArgsTAt_nil]; exact Thm.refl (constETTTy ha hb)
  | cons x as ih =>
    intro a b h ha hb
    cases h with | cons hx has =>
      rw [instArgsTAt_cons, instArgsTAt_cons, instArgsTAt_cons]
      have ha' := instTTy ha hx (litTy (k + as.length))
      have hb' := instTTy hb hx (litTy (k + as.length))
      exact Thm.trans
        (instArgsTAtTy k has (instTTy (constETTTy ha hb) hx (litTy (k + as.length))))
        (instArgsTAtTy k has (constETTTy ha' hb'))
        (constETTTy (instArgsTAtTy k has ha') (instArgsTAtTy k has hb'))
        (instArgsTAt_congr k as (instT_constETT ha hb hx (litTy (k + as.length))) has (instTTy (constETTTy ha hb) hx (litTy (k + as.length))) (constETTTy ha' hb'))
        (ih has ha' hb')

private theorem ia_bin {k : Nat} {as : List VExpr} {F : VExpr → VExpr → VExpr} {E A B A' B' : VExpr}
    (has : Tms env Γ as)
    (hFty : ∀ {x y : VExpr}, Tm env Γ x → Tm env Γ y → Tm env Γ (F x y))
    (hFcongr : ∀ {x1 x2 y1 y2 : VExpr}, Tm env Γ x1 → Tm env Γ x2 → Tm env Γ y1 → Tm env Γ y2 →
      Thm env Γ (x1 =ₒ x2) → Thm env Γ (y1 =ₒ y2) → Thm env Γ (F x1 y1 =ₒ F x2 y2))
    (hnum : Thm env Γ (F (numT (encExpr A)) (numT (encExpr B)) =ₒ numT (encExpr E)))
    (hcomm : Thm env Γ (instArgsTAt k as (F (numT (encExpr A)) (numT (encExpr B))) =ₒ
      F (instArgsTAt k as (numT (encExpr A))) (instArgsTAt k as (numT (encExpr B)))))
    (hA : Thm env Γ (instArgsTAt k as (numT (encExpr A)) =ₒ A'))
    (hB : Thm env Γ (instArgsTAt k as (numT (encExpr B)) =ₒ B'))
    (hA' : Tm env Γ A' := by otype) (hB' : Tm env Γ B' := by otype) :
    Thm env Γ (instArgsTAt k as (numT (encExpr E)) =ₒ F A' B') := by
  have h1 := instArgsTAt_congr k as (osymm hnum (hFty (numTTy _) (numTTy _)) (numTTy _)) has
    (numTTy _) (hFty (numTTy _) (numTTy _))
  have h3 := hFcongr (instArgsTAtTy k has (numTTy _)) hA' (instArgsTAtTy k has (numTTy _)) hB' hA hB
  exact Thm.trans (instArgsTAtTy k has (numTTy _))
    (instArgsTAtTy k has (hFty (numTTy _) (numTTy _))) (hFty hA' hB') h1
    (Thm.trans (instArgsTAtTy k has (hFty (numTTy _) (numTTy _)))
      (hFty (instArgsTAtTy k has (numTTy _)) (instArgsTAtTy k has (numTTy _))) (hFty hA' hB') hcomm h3)

private theorem ia_imp {k : Nat} {as : List VExpr} {A B A' B' : VExpr} (has : Tms env Γ as)
    (hA : Thm env Γ (instArgsTAt k as (numT (encExpr A)) =ₒ A'))
    (hB : Thm env Γ (instArgsTAt k as (numT (encExpr B)) =ₒ B'))
    (hA' : Tm env Γ A' := by otype) (hB' : Tm env Γ B' := by otype) :
    Thm env Γ (instArgsTAt k as (numT (encExpr (Obj.imp A B))) =ₒ impE A' B') :=
  ia_bin has impETy (fun _ _ _ _ hx hy => by orw_ [hx, hy]) (impE_numT A B)
    (instArgsTAt_impE k as has (numTTy _) (numTTy _)) hA hB hA' hB'

private theorem ia_all {k : Nat} {as : List VExpr} {B B' : VExpr} (has : Tms env Γ as)
    (hB : Thm env Γ (instArgsTAt (k + 1) as (numT (encExpr B)) =ₒ B'))
    (hB' : Tm env Γ B' := by otype) :
    Thm env Γ (instArgsTAt k as (numT (encExpr (all B))) =ₒ allE B') := by
  have h1 := instArgsTAt_congr k as (osymm (allE_numT B) (allETy (numTTy _)) (numTTy _)) has (numTTy _) (allETy (numTTy _))
  have h2 := instArgsTAt_allE k as has (numTTy (encExpr B))
  have h3 : Thm env Γ (allE (instArgsTAt (k + 1) as (numT (encExpr B))) =ₒ allE B') := by
    have ht := instArgsTAtTy (k + 1) has (numTTy (encExpr B))
    simpa only [allE_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] using
      Thm.congr (f := allE (.bvar 0)) (allETy (.bvar .zero)) ht hB' hB
  exact Thm.trans (instArgsTAtTy k has (numTTy _)) (instArgsTAtTy k has (allETy (numTTy _))) (allETy hB') h1
    (Thm.trans (instArgsTAtTy k has (allETy (numTTy _))) (allETy (instArgsTAtTy (k + 1) has (numTTy _))) (allETy hB') h2 h3)

private theorem ia_Ev {k : Nat} {as : List VExpr} {P e P' e' : VExpr} (has : Tms env Γ as)
    (hP : Thm env Γ (instArgsTAt k as (numT (encExpr P)) =ₒ P'))
    (he : Thm env Γ (instArgsTAt k as (numT (encExpr e)) =ₒ e'))
    (hP' : Tm env Γ P' := by otype) (he' : Tm env Γ e' := by otype) :
    Thm env Γ (instArgsTAt k as (numT (encExpr (Ev P e))) =ₒ EvT P' e') :=
  ia_bin has EvTTy (fun _ _ _ _ hx hy => by orw_ [hx, hy]) (EvT_numT P e)
    (instArgsTAt_EvT k as has (numTTy _) (numTTy _)) hP he hP' he'

private theorem ia_Eval {k : Nat} {as : List VExpr} {e v e' v' : VExpr} (has : Tms env Γ as)
    (he : Thm env Γ (instArgsTAt k as (numT (encExpr e)) =ₒ e'))
    (hv : Thm env Γ (instArgsTAt k as (numT (encExpr v)) =ₒ v'))
    (he' : Tm env Γ e' := by otype) (hv' : Tm env Γ v' := by otype) :
    Thm env Γ (instArgsTAt k as (numT (encExpr (EvalT e v))) =ₒ EvalTT e' v') :=
  ia_bin has EvalTTTy (fun _ _ _ _ hx hy => by orw_ [hx, hy]) (EvalTT_numT e v)
    (instArgsTAt_EvalTT k as has (numTTy _) (numTTy _)) he hv he' hv'

private theorem ia_EqN {k : Nat} {as : List VExpr} {a b a' b' : VExpr} (has : Tms env Γ as)
    (ha : Thm env Γ (instArgsTAt k as (numT (encExpr a)) =ₒ a'))
    (hb : Thm env Γ (instArgsTAt k as (numT (encExpr b)) =ₒ b'))
    (ha' : Tm env Γ a' := by otype) (hb' : Tm env Γ b' := by otype) :
    Thm env Γ (instArgsTAt k as (numT (encExpr (EqN a b))) =ₒ EqNT a' b') :=
  ia_bin has EqNTTy (fun _ _ _ _ hx hy => by orw_ [hx, hy]) (EqNT_numT a b)
    (instArgsTAt_EqNT k as has (numTTy _) (numTTy _)) ha hb ha' hb'

private theorem ia_appE {k : Nat} {as : List VExpr} {f a f' a' : VExpr} (has : Tms env Γ as)
    (hf : Thm env Γ (instArgsTAt k as (numT (encExpr f)) =ₒ f'))
    (ha : Thm env Γ (instArgsTAt k as (numT (encExpr a)) =ₒ a'))
    (hf' : Tm env Γ f' := by otype) (ha' : Tm env Γ a' := by otype) :
    Thm env Γ (instArgsTAt k as (numT (encExpr (.app f a))) =ₒ appE f' a') :=
  ia_bin has appETy (fun _ _ _ _ hx hy => by orw_ [hx, hy]) (appE_numT f a)
    (instArgsTAt_appE k as has (numTTy _) (numTTy _)) hf ha hf' ha'

private theorem ia_appT {k : Nat} {as : List VExpr} {f a f' a' : VExpr} (has : Tms env Γ as)
    (hf : Thm env Γ (instArgsTAt k as (numT (encExpr f)) =ₒ f'))
    (ha : Thm env Γ (instArgsTAt k as (numT (encExpr a)) =ₒ a'))
    (hf' : Tm env Γ f' := by otype) (ha' : Tm env Γ a' := by otype) :
    Thm env Γ (instArgsTAt k as (numT (encExpr (EvalPR.appT f a))) =ₒ appTT f' a') :=
  ia_bin has appTTTy (fun _ _ _ _ hx hy => by orw_ [hx, hy]) (appTT_numT f a)
    (instArgsTAt_appTT k as has (numTTy _) (numTTy _)) hf ha hf' ha'

private theorem ia_lamT {k : Nat} {as : List VExpr} {a b a' b' : VExpr} (has : Tms env Γ as)
    (ha : Thm env Γ (instArgsTAt k as (numT (encExpr a)) =ₒ a'))
    (hb : Thm env Γ (instArgsTAt k as (numT (encExpr b)) =ₒ b'))
    (ha' : Tm env Γ a' := by otype) (hb' : Tm env Γ b' := by otype) :
    Thm env Γ (instArgsTAt k as (numT (encExpr (EvalPR.lamT a b))) =ₒ lamTT a' b') :=
  ia_bin has lamTTTy (fun _ _ _ _ hx hy => by orw_ [hx, hy]) (lamTT_numT a b)
    (instArgsTAt_lamTT k as has (numTTy _) (numTTy _)) ha hb ha' hb'

private theorem ia_constET {k : Nat} {as : List VExpr} {a b a' b' : VExpr} (has : Tms env Γ as)
    (ha : Thm env Γ (instArgsTAt k as (numT (encExpr a)) =ₒ a'))
    (hb : Thm env Γ (instArgsTAt k as (numT (encExpr b)) =ₒ b'))
    (ha' : Tm env Γ a' := by otype) (hb' : Tm env Γ b' := by otype) :
    Thm env Γ (instArgsTAt k as (numT (encExpr (constE a b))) =ₒ constETT a' b') :=
  ia_bin has constETTTy (fun _ _ _ _ hx hy => by orw_ [hx, hy]) (constETT_numT a b)
    (instArgsTAt_constETT k as has (numTTy _) (numTTy _)) ha hb ha' hb'

private theorem instTT_congr {a1 a2 b1 b2 c1 c2 : VExpr}
    (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2) (hc1 : Tm env Γ c1) (hc2 : Tm env Γ c2)
    (ha : Thm env Γ (a1 =ₒ a2)) (hb : Thm env Γ (b1 =ₒ b2)) (hc : Thm env Γ (c1 =ₒ c2)) :
    Thm env Γ (instTT a1 b1 c1 =ₒ instTT a2 b2 c2) := by
  orw_ [ha, hb, hc]

private theorem ia_instT {k : Nat} {as : List VExpr} {a b c a' b' c' : VExpr} (has : Tms env Γ as)
    (ha : Thm env Γ (instArgsTAt k as (numT (encExpr a)) =ₒ a'))
    (hb : Thm env Γ (instArgsTAt k as (numT (encExpr b)) =ₒ b'))
    (hc : Thm env Γ (instArgsTAt k as (numT (encExpr c)) =ₒ c'))
    (ha' : Tm env Γ a' := by otype) (hb' : Tm env Γ b' := by otype) (hc' : Tm env Γ c' := by otype) :
    Thm env Γ (instArgsTAt k as (numT (encExpr (instT a b c))) =ₒ instTT a' b' c') := by
  have h1 := instArgsTAt_congr k as (osymm (instTT_numT a b c) (instTTTy (numTTy _) (numTTy _) (numTTy _)) (numTTy _))
    has (numTTy _) (instTTTy (numTTy _) (numTTy _) (numTTy _))
  have h2 := instArgsTAt_instTT k as has (numTTy (encExpr a)) (numTTy (encExpr b)) (numTTy (encExpr c))
  have h3 := instTT_congr (instArgsTAtTy k has (numTTy (encExpr a))) ha'
    (instArgsTAtTy k has (numTTy (encExpr b))) hb' (instArgsTAtTy k has (numTTy (encExpr c))) hc' ha hb hc
  exact Thm.trans (instArgsTAtTy k has (numTTy _))
    (instArgsTAtTy k has (instTTTy (numTTy _) (numTTy _) (numTTy _))) (instTTTy ha' hb' hc') h1
    (Thm.trans (instArgsTAtTy k has (instTTTy (numTTy _) (numTTy _) (numTTy _)))
      (instTTTy (instArgsTAtTy k has (numTTy _)) (instArgsTAtTy k has (numTTy _)) (instArgsTAtTy k has (numTTy _)))
      (instTTTy ha' hb' hc') h2 h3)

private theorem ia_recCode {k : Nat} {as : List VExpr} {a a' : VExpr} (has : Tms env Γ as)
    (ha : Thm env Γ (instArgsTAt k as (numT (encExpr a)) =ₒ a'))
    (ha' : Tm env Γ a' := by otype) :
    Thm env Γ (instArgsTAt k as (numT (encExpr (recCode a))) =ₒ recCodeTT a') := by
  have h1 := instArgsTAt_congr k as (osymm (recCodeTT_numT a) (recCodeTTTy (numTTy _)) (numTTy _))
    has (numTTy _) (recCodeTTTy (numTTy _))
  have h2 := instArgsTAt_recCodeTT k as has (numTTy (encExpr a))
  have h3 : Thm env Γ (recCodeTT (instArgsTAt k as (numT (encExpr a))) =ₒ recCodeTT a') := by
    simpa only [recCodeTT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] using
      Thm.congr (f := recCodeTT (.bvar 0)) (recCodeTTTy (.bvar .zero)) (instArgsTAtTy k has (numTTy _)) ha' ha
  exact Thm.trans (instArgsTAtTy k has (numTTy _)) (instArgsTAtTy k has (recCodeTTTy (numTTy _))) (recCodeTTTy ha') h1
    (Thm.trans (instArgsTAtTy k has (recCodeTTTy (numTTy _))) (recCodeTTTy (instArgsTAtTy k has (numTTy _))) (recCodeTTTy ha') h2 h3)

private theorem ia_bv0 {as : List VExpr} (has : Tms env Γ as) (i : Nat) (x : VExpr)
    (hi : i < as.length := by simp) (hx : as[as.length - 1 - i]'(by omega) = x := by simp) :
    Thm env Γ (instArgsTAt 0 as (numT (encExpr (.bvar i))) =ₒ x) := by
  have hxT : Tm env Γ x := hx ▸ tms_getElem_inhab has (as.length - 1 - i) (by omega)
  exact Thm.trans (instArgsTAtTy 0 has (numTTy _)) (instArgsTAtTy 0 has (bvarETy (litTy i))) hxT
    (instArgsTAt_congr 0 as (numT_bvarE_lit i) has (numTTy _) (bvarETy (litTy i)))
    (instArgsTAt_bvarE_zero_val as has i x hi hx)

private theorem ia_bvGe {k : Nat} {as : List VExpr} (has : Tms env Γ as) (i : Nat) (x : VExpr)
    (hlo : k ≤ i := by omega) (hhi : i < k + as.length := by simp)
    (hx : as[k + as.length - 1 - i]'(by omega) = x := by simp) :
    Thm env Γ (instArgsTAt k as (numT (encExpr (.bvar i))) =ₒ liftT (lit k) x zero) := by
  have hxT : Tm env Γ x := hx ▸ tms_getElem_inhab has (k + as.length - 1 - i) (by omega)
  exact Thm.trans (instArgsTAtTy k has (numTTy _)) (instArgsTAtTy k has (bvarETy (litTy i))) (liftTTy (litTy k) hxT Obj.zeroTy)
    (instArgsTAt_congr k as (numT_bvarE_lit i) has (numTTy _) (bvarETy (litTy i)))
    (instArgsTAt_bvarE_ge_val k as has i x hlo hhi hx)

private theorem ia_bvLt {k : Nat} {as : List VExpr} (has : Tms env Γ as) (i : Nat) (hi : i < k := by omega) :
    Thm env Γ (instArgsTAt k as (numT (encExpr (.bvar i))) =ₒ bvarE (lit i)) :=
  Thm.trans (instArgsTAtTy k has (numTTy _)) (instArgsTAtTy k has (bvarETy (litTy i))) (bvarETy (litTy i))
    (instArgsTAt_congr k as (numT_bvarE_lit i) has (numTTy _) (bvarETy (litTy i)))
    (instArgsTAt_bvarE_lt k as i has hi)

private theorem ia_bvLt0 {k : Nat} {as : List VExpr} (has : Tms env Γ as) (hk : 0 < k := by omega) :
    Thm env Γ (instArgsTAt k as (numT (encExpr (.bvar 0))) =ₒ bvarE zero) := by
  have h1 := instArgsTAt_congr k as (numT_bvarE_lit 0) has (numTTy _) (bvarETy (litTy 0))
  rw [lit_zero] at h1
  exact Thm.trans (instArgsTAtTy k has (numTTy _)) (instArgsTAtTy k has (bvarETy Obj.zeroTy)) (bvarETy Obj.zeroTy)
    h1 (instArgsTAt_bvarE_lt_0 k as has hk)

private theorem ia_cl {k : Nat} {as : List VExpr} (has : Tms env Γ as) (e : VExpr) (hcl : e.ClosedN 0) :
    Thm env Γ (instArgsTAt k as (numT (encExpr e)) =ₒ numT (encExpr e)) :=
  instArgsTAt_closed_expr e hcl k as has

private theorem closed_lit : ∀ n : Nat, (lit n).ClosedN 0
  | 0 => by simp [lit, Incomplete.zero, VExpr.ClosedN]
  | n + 1 => by simp [lit, VExpr.ClosedN]; exact ⟨by simp [Incomplete.succ, VExpr.ClosedN], closed_lit n⟩

private theorem numT_enc_lit_eq_litT_numT (n : Nat) :
    Thm env Γ (numT (encExpr (lit n)) =ₒ litT (numT n)) := by
  have h1 := osymm (litT_lit (env := env) (Γ := Γ) n) (litTTy (litTy n)) (numTTy _)
  have h2 := litT_congr (litTy n) (numTTy n) (osymm (numT_lit (env := env) (Γ := Γ) n) (numTTy n) (litTy n))
  exact Thm.trans (numTTy _) (litTTy (litTy n)) (litTTy (numTTy n)) h1 h2

private theorem ia_lit_numT {k : Nat} {as : List VExpr} (has : Tms env Γ as) (n : Nat) :
    Thm env Γ (instArgsTAt k as (numT (encExpr (lit n))) =ₒ litT (numT n)) :=
  Thm.trans (instArgsTAtTy k has (numTTy _)) (numTTy _) (litTTy (numTTy n))
    (ia_cl has (lit n) (closed_lit n)) (numT_enc_lit_eq_litT_numT n)

private theorem ia_zero {k : Nat} {as : List VExpr} (has : Tms env Γ as) :
    Thm env Γ (instArgsTAt k as (numT (encExpr zero)) =ₒ litT zero) :=
  Thm.trans (instArgsTAtTy k has (numTTy _)) (numTTy _) (litTTy Obj.zeroTy)
    (ia_cl has zero (by simp [Incomplete.zero, VExpr.ClosedN])) (osymm litT_zero (litTTy Obj.zeroTy) (numTTy _))

private theorem predTyCode_eq_pi : Thm env Γ (predTyCode =ₒ piE natCode (lit 1)) := by
  rw [show predTyCode = numT (encExpr (.forallE nat (.sort .zero))) from rfl]
  orw_ [numT_enc_forallE, numT_enc_sort0]; unfold piE natCode tagT; orefl

private theorem foldr_piE_ty : ∀ (l : List VExpr) {C : VExpr},
    Tm env Γ C → Tm env Γ (l.foldr (fun X acc => piE (numT (encExpr X)) acc) C)
  | [], _, hC => hC
  | _ :: t, _, hC => piETy (numTTy _) (foldr_piE_ty t hC)

private theorem BInhabT_apply_list (As : List VExpr) : ∀ (as : List VExpr) {Δ B : VExpr},
    (∀ A ∈ As, A.ClosedN 0) →
    Tm env Γ Δ → Tms env Γ as → Tm env Γ B →
    (hlen : as.length = As.length) →
    Thm env Γ (BInhabT Δ (As.foldr (fun A acc => piE (numT (encExpr A)) acc) B)) →
    (∀ i (hi : i < as.length), Thm env Γ (BDeriv natT Δ (as[i]) (as[i]) (numT (encExpr (As[i]'(hlen ▸ hi)))))) →
    Thm env Γ (BInhabT Δ (instArgsT as B)) := by
  induction As with
  | nil =>
    intro as Δ B _ _ _ _ hlen hB _
    cases as with
    | nil => rw [instArgsT_nil]; rw [List.foldr_nil] at hB; exact hB
    | cons _ _ => cases hlen
  | cons A As ih =>
    intro as Δ B hAcl hΔ has hB hlen hpi hds
    cases as with
    | nil => cases hlen
    | cons a as =>
      cases has with | cons ha has =>
        rw [instArgsT_cons]
        rw [List.foldr_cons] at hpi
        have hAs0 : ∀ X ∈ As, X.ClosedN 0 := fun X hX => hAcl X (List.Mem.tail _ hX)
        have hlen' : as.length = As.length := Nat.succ.inj hlen
        have hda := hds 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at hda
        have haccT := foldr_piE_ty As hB
        have happ := BInhabT_app hΔ (numTTy _) haccT ha hpi hda
        have hfold : ∀ (l : List VExpr) (k : Nat) {C : VExpr} (hC : Tm env Γ C),
            (∀ X ∈ l, X.ClosedN 0) →
            Thm env Γ (instT (l.foldr (fun X acc => piE (numT (encExpr X)) acc) C) a (lit k) =ₒ
              l.foldr (fun X acc => piE (numT (encExpr X)) acc) (instT C a (lit (k + l.length)))) := fun l => by
          induction l with
          | nil => intro k C hC _; rw [List.foldr_nil, List.foldr_nil, List.length_nil, Nat.add_zero]; exact Thm.refl (instTTy hC ha (litTy k))
          | cons X Xs ihX =>
            intro k C hC hXcl
            rw [List.foldr_cons, List.foldr_cons, List.length_cons]
            have hX0 := hXcl X (List.Mem.head _)
            have hft := foldr_piE_ty Xs hC
            have h1 := instT_piE (numTTy (encExpr X)) hft ha (litTy k)
            have h2 := instT_closed_expr X 0 hX0 ha (litTy k) (zero_le (litTy k))
            have h3 := ihX (k + 1) hC (fun Y hY => hXcl Y (List.Mem.tail _ hY))
            rw [lit_eq_succ (j := k), show k + 1 + Xs.length = k + (Xs.length + 1) by omega] at h3
            have hstep := piE_congr (instTTy (numTTy _) ha (litTy k)) (numTTy _)
              (instTTy hft ha (STy (litTy k))) (foldr_piE_ty Xs (instTTy hC ha (litTy (k + (Xs.length + 1))))) h2 h3
            exact Thm.trans
              (instTTy (piETy (numTTy _) hft) ha (litTy k))
              (piETy (instTTy (numTTy _) ha (litTy k)) (instTTy hft ha (STy (litTy k))))
              (piETy (numTTy _) (foldr_piE_ty Xs (instTTy hC ha (litTy (k + (Xs.length + 1)))))) h1 hstep
        have hfe := hfold As 0 hB hAs0
        rw [Nat.zero_add, lit_zero, ← hlen'] at hfe
        have hBi := instTTy hB ha (litTy as.length)
        have happ' := BInhabT_congr hΔ hΔ (instTTy haccT ha Obj.zeroTy) (foldr_piE_ty As hBi) (Thm.refl hΔ) hfe happ
        exact ih as hAs0 hΔ has hBi hlen' happ' (fun i hi => by have h := hds (i + 1) (Nat.succ_lt_succ hi); simp only [List.getElem_cons_succ] at h; exact h)

/-- Generalized closed-theorem lifting for arbitrary closed domain types `As`. -/
theorem BInhabT_closed_apply {As : List VExpr} {B : VExpr}
    (hAcl : ∀ A ∈ As, A.ClosedN 0)
    (h : Thm (bounded natEnv) [] (As.foldr (fun A acc => .forallE A acc) B))
    {Δ : VExpr} {as : List VExpr} (hΔ : Tm env Γ Δ) (has : Tms env Γ as) (hlen : as.length = As.length)
    (hds : ∀ i (hi : i < as.length), Thm env Γ (BDeriv natT Δ (as[i]) (as[i]) (numT (encExpr (As[i]'(hlen ▸ hi)))))) :
    Thm env Γ (BInhabT Δ (instArgsT as (numT (encExpr B)))) := by
  have h0 := BInhabT_of_closed h hΔ
  have henc : ∀ (l : List VExpr) (C : VExpr),
      Thm env Γ (numT (encExpr (l.foldr (fun A acc => .forallE A acc) C)) =ₒ
        l.foldr (fun A acc => piE (numT (encExpr A)) acc) (numT (encExpr C))) := fun l C => by
    induction l with
    | nil => rw [List.foldr_nil, List.foldr_nil]; exact Thm.refl (numTTy _)
    | cons A l ih =>
      rw [List.foldr_cons, List.foldr_cons]
      have h1 : Thm env Γ (numT (encExpr (.forallE A (l.foldr (fun A acc => .forallE A acc) C))) =ₒ
          piE (numT (encExpr A)) (numT (encExpr (l.foldr (fun A acc => .forallE A acc) C)))) :=
        numT_enc_forallE (env := env) (Γ := Γ) A (l.foldr (fun A acc => .forallE A acc) C)
      have h2 := piE_congr (numTTy (encExpr A)) (numTTy (encExpr A))
        (numTTy _) (foldr_piE_ty l (numTTy _)) (Thm.refl (numTTy _)) ih
      exact Thm.trans (numTTy _) (piETy (numTTy _) (numTTy _)) (piETy (numTTy _) (foldr_piE_ty l (numTTy _))) h1 h2
  have h1 := BInhabT_congr hΔ hΔ (numTTy _) (foldr_piE_ty As (numTTy _)) (Thm.refl hΔ) (henc As B) h0
  exact BInhabT_apply_list As as hAcl hΔ has (numTTy _) hlen h1 hds

private theorem hL2_ {x y : VExpr} (hx : Tm env Γ x) (hy : Tm env Γ y) :
    Thm env Γ (instT (liftT (lit 2) x zero) y (lit 1) =ₒ liftT (lit 1) x zero) := instT_liftT_succ_at 1 hx hy

private theorem hL3_ {x y : VExpr} (hx : Tm env Γ x) (hy : Tm env Γ y) :
    Thm env Γ (instT (liftT (lit 3) x zero) y (lit 2) =ₒ liftT (lit 2) x zero) := instT_liftT_succ_at 2 hx hy

private theorem hL4_ {x y : VExpr} (hx : Tm env Γ x) (hy : Tm env Γ y) :
    Thm env Γ (instT (liftT (lit 4) x zero) y (lit 3) =ₒ liftT (lit 3) x zero) := instT_liftT_succ_at 3 hx hy

private theorem bvar_hyp0_ {g A : VExpr} (hg : Tm env Γ g) (hA : Tm env Γ A) :
    Thm env Γ (BInhabT (S (pair A g)) (liftT (lit 1) A zero)) := by
  have hlk : Thm env Γ (lookT (S (pair A g)) zero =ₒ S (liftT (lit 1) A zero)) := lookT_cons_zero hA hg
  exact Thm.exI (by otype) (by otype : Tm env Γ (bvarE zero)) (by onorm_c; exact bbvar hlk)

private theorem bvar_hyp1_ {g A B : VExpr} (hg : Tm env Γ g) (hA : Tm env Γ A) (hB : Tm env Γ B) :
    Thm env Γ (BInhabT (S (pair B (S (pair A g)))) (liftT (lit 2) A zero)) := by
  have hlk0 : Thm env Γ (lookT (S (pair A g)) zero =ₒ S (liftT (lit 1) A zero)) := lookT_cons_zero hA hg
  have hlk1 : Thm env Γ (lookT (S (pair B (S (pair A g)))) (lit 1) =ₒ S (liftT (lit 2) A zero)) := by
    rw [lit_eq_succ (j := 0)]
    orw_ [lookT_cons_succ_succ hB (by otype) Obj.zeroTy (by otype) hlk0, lift2_eq_lift11 hA]
  exact Thm.exI (by otype) (by otype : Tm env Γ (bvarE (lit 1))) (by onorm_c; exact bbvar hlk1)

private theorem BInhabT_weak2_cons {Δ D1 D2 P : VExpr}
    (hΔ : Tm env Γ Δ) (hD1 : Tm env Γ D1) (hD2 : Tm env Γ D2) (hP : Tm env Γ P)
    (h : Thm env Γ (BInhabT Δ P)) :
    Thm env Γ (BInhabT (S (pair D2 (S (pair D1 Δ)))) (liftT (lit 2) P zero)) :=
  BInhabT_congr (by otype) (by otype) (by otype) (by otype) (Thm.refl (by otype)) (lift2_eq_lift11 hP)
    (BInhabT_weak1_cons (by otype) hD2 (by otype) (BInhabT_weak1_cons hΔ hD1 hP h))

private theorem BInhabT_weak3_cons {Δ D1 D2 D3 P : VExpr}
    (hΔ : Tm env Γ Δ) (hD1 : Tm env Γ D1) (hD2 : Tm env Γ D2) (hD3 : Tm env Γ D3) (hP : Tm env Γ P)
    (h : Thm env Γ (BInhabT Δ P)) :
    Thm env Γ (BInhabT (S (pair D3 (S (pair D2 (S (pair D1 Δ)))))) (liftT (lit 3) P zero)) :=
  BInhabT_congr (by otype) (by otype) (by otype) (by otype) (Thm.refl (by otype)) (lift3_eq_lift12 hP)
    (BInhabT_weak1_cons (by otype) hD3 (by otype) (BInhabT_weak2_cons hΔ hD1 hD2 hP h))

end ClosedApply

local macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine instArgsTAtTy _ (as := _ :: _) ?_ ?_) <;> otype))

private theorem propAllI {env : Typing} [E : ObjEnv env] {Γ : List VExpr} {P : VExpr}
    (h : Thm env (.sort .zero :: Γ) P) : Thm env Γ (.forallE (.sort .zero) P) :=
  let ⟨_, hp⟩ := h; ⟨_, .lam (.sortDF trivial trivial (VLevel.equiv_def.2 fun _ => rfl) (by simp [VLevel.eval])) hp⟩

/-! ### Part 2: Core `EvT` and `EvalTT` Realizability Combinators -/

private theorem lookup_nat_at : ∀ {Δ : List VExpr} (n : Nat), Δ[n]? = some nat → Lookup Δ n nat
  | _ :: _, 0, h => by simp at h; subst h; exact (nat_liftN (n := 1) (k := 0)) ▸ Lookup.zero
  | _ :: _, n + 1, h => by
      have ih := lookup_nat_at n (by simpa using h)
      exact (nat_liftN (n := 1) (k := 0)) ▸ Lookup.succ ih

private theorem lookup_pred_at : ∀ {Δ : List VExpr} (n : Nat), Δ[n]? = some predTy → Lookup Δ n predTy
  | _ :: _, 0, h => by simp at h; subst h; exact (predTy_liftN (n := 1) (k := 0)) ▸ Lookup.zero
  | _ :: _, n + 1, h => by
      have ih := lookup_pred_at n (by simpa using h)
      exact (predTy_liftN (n := 1) (k := 0)) ▸ Lookup.succ ih

private theorem lookup_rel_at : ∀ {Δ : List VExpr} (n : Nat), Δ[n]? = some relTy → Lookup Δ n relTy
  | _ :: _, 0, h => by simp at h; subst h; exact (relTy_liftN (n := 1) (k := 0)) ▸ Lookup.zero
  | _ :: _, n + 1, h => by
      have ih := lookup_rel_at n (by simpa using h)
      exact (relTy_liftN (n := 1) (k := 0)) ▸ Lookup.succ ih

private theorem lookup_prop_at : ∀ {Δ : List VExpr} (n : Nat), Δ[n]? = some (.sort .zero) → Lookup Δ n (.sort .zero)
  | _ :: _, 0, h => by simp at h; subst h; exact Lookup.zero
  | _ :: _, n + 1, h => by
      have ih := lookup_prop_at n (by simpa using h)
      exact Lookup.succ ih

private theorem bvN {Δ : List VExpr} (n : Nat) (h : Δ[n]? = some nat := by rfl) :
    Tm (bounded natEnv) Δ (.bvar n) := .bvar (lookup_nat_at n h)

private theorem bvP {Δ : List VExpr} (n : Nat) (h : Δ[n]? = some predTy := by rfl) :
    (bounded natEnv).HasType Δ (.bvar n) predTy := .bvar (lookup_pred_at n h)

private theorem bvR {Δ : List VExpr} (n : Nat) (h : Δ[n]? = some relTy := by rfl) :
    (bounded natEnv).HasType Δ (.bvar n) relTy := .bvar (lookup_rel_at n h)

private theorem bvProp {Δ : List VExpr} (n : Nat) (h : Δ[n]? = some (.sort .zero) := by rfl) :
    (bounded natEnv).HasType Δ (.bvar n) (.sort .zero) := .bvar (lookup_prop_at n h)

section EvCombinators
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

/-- Convert `EvT P1 e1` to `EvT P2 e2` along definitional equality `P1 ≡ P2 : predTyCode` and `e1 ≡ e2 : natCode`. -/
theorem BInhabT_Ev_defeq {Δ P1 P2 e1 e2 : VExpr}
    (hΔ : Tm env Γ Δ) (hP1 : Tm env Γ P1) (hP2 : Tm env Γ P2) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2)
    (hdP : Thm env Γ (BDeriv natT Δ P1 P2 predTyCode))
    (hde : Thm env Γ (BDeriv natT Δ e1 e2 natCode))
    (hev : Thm env Γ (BInhabT Δ (EvT P1 e1))) :
    Thm env Γ (BInhabT Δ (EvT P2 e2)) :=
  BInhabT_defeq hΔ Obj.zeroTy (by otype) (by otype)
    (bcongr_ty (osymm tag7_1_zero) (BDeriv_EvT_defeq hΔ hP1 hP2 he1 he2 hdP hde)) hev

/-- Transfer `EvT P e1` to `EvT P e2` along internalized `EqNT e1 e2`. -/
theorem BInhabT_Ev_congr {Δ P e1 e2 : VExpr}
    (hΔ : Tm env Γ Δ) (hP : Tm env Γ P) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2)
    (hdP : Thm env Γ (BDeriv natT Δ P P predTyCode))
    (hd1 : Thm env Γ (BDeriv natT Δ e1 e1 natCode))
    (hd2 : Thm env Γ (BDeriv natT Δ e2 e2 natCode))
    (heq : Thm env Γ (BInhabT Δ (EqNT e1 e2)))
    (hev : Thm env Γ (BInhabT Δ (EvT P e1))) :
    Thm env Γ (BInhabT Δ (EvT P e2)) := by
  have hc : Thm (bounded natEnv) []
      (.forallE predTy (.forallE nat (.forallE nat
        (Obj.imp (EqN (.bvar 1) (.bvar 0)) (Obj.imp (Ev (.bvar 2) (.bvar 1)) (Ev (.bvar 2) (.bvar 0))))))) := by
    refine Thm.predAllI (Thm.allI (Thm.allI (Thm.introH (EqNTy (bvN 1) (bvN 0)) fun h1 => ?_)))
    refine (Thm.introH (Q := Ev (.bvar 3) (.bvar 1)) (EvTy (bvP 3) (bvN 2)) fun h2 => ?_).cast (by simp only [VExpr.lift, obj_simp])
    have h1' : Thm (bounded natEnv) _ ((.bvar 3) =ₒ (.bvar 2)) := (h1.weak (A := Ev (.bvar 3) (.bvar 2))).cast (by simp only [VExpr.lift, obj_simp])
    have h2' : Thm (bounded natEnv) _ (Ev (.bvar 4) (.bvar 3)) := h2.cast (by simp only [VExpr.lift, obj_simp])
    exact (Ev_congr (bvP 4) (bvN 3) (bvN 2) h1' h2').cast (by simp only [VExpr.lift, obj_simp])
  have has : Tms env Γ [P, e1, e2] := .cons hP (.cons he1 (.cons he2 .nil))
  have hl := BInhabT_closed_apply (As := [predTy, nat, nat])
    (fun A hA => by rcases List.mem_cons.1 hA with rfl | hA; exact closed_predTy; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_singleton.1 hA with rfl; exact closed_nat)
    hc hΔ has rfl
    (fun i hi => by match i with | 0 => exact hdP | 1 => exact hd1 | 2 => exact hd2)
  have hred : Thm env Γ (instArgsT [P, e1, e2] (numT (encExpr
      (Obj.imp (EqN (.bvar 1) (.bvar 0)) (Obj.imp (Ev (.bvar 2) (.bvar 1)) (Ev (.bvar 2) (.bvar 0)))))) =ₒ
      impE (EqNT e1 e2) (impE (EvT P e1) (EvT P e2))) := by
    rw [instArgsT_eq_at0]
    exact ia_imp has (ia_EqN has (ia_bv0 has 1 e1) (ia_bv0 has 0 e2))
      (ia_imp has (ia_Ev has (ia_bv0 has 2 P) (ia_bv0 has 1 e1)) (ia_Ev has (ia_bv0 has 2 P) (ia_bv0 has 0 e2)))
  have h1 := by refine BInhabT_mp hΔ ?_ ?_ (BInhabT_congr hΔ hΔ ?_ ?_ (Thm.refl hΔ) hred hl) heq; all_goals otype
  exact BInhabT_mp hΔ (by otype) (by otype) h1 hev

/-- Introduce `EvT P e` from `EvalTT e v` and `appE P v`. -/
theorem BInhabT_Ev_intro {Δ P e v : VExpr}
    (hΔ : Tm env Γ Δ) (hP : Tm env Γ P) (he : Tm env Γ e) (hv : Tm env Γ v)
    (hdP : Thm env Γ (BDeriv natT Δ P P predTyCode))
    (hde : Thm env Γ (BDeriv natT Δ e e natCode))
    (hdv : Thm env Γ (BDeriv natT Δ v v natCode))
    (heval : Thm env Γ (BInhabT Δ (EvalTT e v)))
    (hPv : Thm env Γ (BInhabT Δ (appE P v))) :
    Thm env Γ (BInhabT Δ (EvT P e)) := by
  have hc : Thm (bounded natEnv) []
      (.forallE predTy (.forallE nat (.forallE nat
        (Obj.imp (EvalT (.bvar 1) (.bvar 0)) (Obj.imp (.app (.bvar 2) (.bvar 0)) (Ev (.bvar 2) (.bvar 1))))))) := by
    refine Thm.predAllI (Thm.allI (Thm.allI (Thm.introH (EvalTTy (bvN 1) (bvN 0)) fun h1 => ?_)))
    refine (Thm.introH (Q := Ev (.bvar 3) (.bvar 2)) (.app' (bvP 3) (bvN 1) rfl) fun h2 => ?_).cast (by simp only [VExpr.lift, obj_simp])
    have h1' : Thm (bounded natEnv) _ (EvalT (.bvar 3) (.bvar 2)) := (h1.weak (A := .app (.bvar 3) (.bvar 1))).cast (by simp only [VExpr.lift, obj_simp])
    have h2' : Thm (bounded natEnv) _ (.app (.bvar 4) (.bvar 2)) := h2.cast (by simp only [VExpr.lift, obj_simp])
    exact (Ev.intro (bvP 4) (bvN 3) (bvN 2) h1' h2').cast (by simp only [VExpr.lift, obj_simp])
  have has : Tms env Γ [P, e, v] := .cons hP (.cons he (.cons hv .nil))
  have hl := BInhabT_closed_apply (As := [predTy, nat, nat])
    (fun A hA => by rcases List.mem_cons.1 hA with rfl | hA; exact closed_predTy; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_singleton.1 hA with rfl; exact closed_nat)
    hc hΔ has rfl
    (fun i hi => by match i with | 0 => exact hdP | 1 => exact hde | 2 => exact hdv)
  have hred : Thm env Γ (instArgsT [P, e, v] (numT (encExpr
      (Obj.imp (EvalT (.bvar 1) (.bvar 0)) (Obj.imp (.app (.bvar 2) (.bvar 0)) (Ev (.bvar 2) (.bvar 1)))))) =ₒ
      impE (EvalTT e v) (impE (appE P v) (EvT P e))) := by
    rw [instArgsT_eq_at0]
    exact ia_imp has (ia_Eval has (ia_bv0 has 1 e) (ia_bv0 has 0 v))
      (ia_imp has (ia_appE has (ia_bv0 has 2 P) (ia_bv0 has 0 v)) (ia_Ev has (ia_bv0 has 2 P) (ia_bv0 has 1 e)))
  have h1 := by refine BInhabT_mp hΔ ?_ ?_ (BInhabT_congr hΔ hΔ ?_ ?_ (Thm.refl hΔ) hred hl) heval; all_goals otype
  exact BInhabT_mp hΔ (by otype) (by otype) h1 hPv

/-- Eliminate `EvT P e` into any proposition `Q` (`BDeriv natT Δ Q Q (lit 1)`).
The body works in `Δ_body := (appE (liftT 2 P 0) (bvarE 1)) :: (EvalTT (liftT 1 e 0) (bvarE 0)) :: natCode :: Δ`,
where `bvarE 2` is `v : Nat`, `bvarE 1` is `EvalTT e v`, `bvarE 0` is `P v`. -/
theorem BInhabT_Ev_elim {Δ P e Q : VExpr}
    (hΔ : Tm env Γ Δ) (hP : Tm env Γ P) (he : Tm env Γ e) (hQ : Tm env Γ Q)
    (hdP : Thm env Γ (BDeriv natT Δ P P predTyCode))
    (hde : Thm env Γ (BDeriv natT Δ e e natCode))
    (hdQ : Thm env Γ (BDeriv natT Δ Q Q (lit 1)))
    (hev : Thm env Γ (BInhabT Δ (EvT P e)))
    (hbody : Thm env Γ (BInhabT
      (S (pair (appE (liftT (lit 2) P zero) (bvarE (lit 1)))
        (S (pair (EvalTT (liftT (lit 1) e zero) (bvarE zero)) (S (pair natCode Δ))))))
      (liftT (lit 3) Q zero))) :
    Thm env Γ (BInhabT Δ Q) := by
  have hc : Thm (bounded natEnv) []
      (.forallE predTy (.forallE nat (.forallE (.sort .zero)
        (Obj.imp (Ev (.bvar 2) (.bvar 1))
          (Obj.imp (all (Obj.imp (EvalT (.bvar 2) (.bvar 0)) (Obj.imp (.app (.bvar 3) (.bvar 0)) (.bvar 1)))) (.bvar 0)))))) := by
    refine Thm.predAllI (Thm.allI (propAllI (Thm.introH (EvTy (bvP 2) (bvN 1)) fun hEv => ?_)))
    let Δ00 := Ev (.bvar 2) (.bvar 1) :: .sort .zero :: nat :: predTy :: []
    have hAllT : (bounded natEnv).HasType Δ00
        (all (Obj.imp (EvalT (.bvar 3) (.bvar 0)) (Obj.imp (.app (.bvar 4) (.bvar 0)) (.bvar 2)))) (.sort .zero) := by
      refine allTy (Γ := Δ00) (impTy (Γ := nat :: Δ00) (EvalTTy (bvN 3) (bvN 0))
        (impTy (Γ := nat :: Δ00) (.app' (bvP 4) (bvN 0) rfl) (bvProp 2)))
    refine (Thm.introH (Q := .bvar 1) hAllT fun hAll => ?_).cast (by simp only [VExpr.lift, obj_simp])
    let Δ0 := all (Obj.imp (EvalT (.bvar 3) (.bvar 0)) (Obj.imp (.app (.bvar 4) (.bvar 0)) (.bvar 2))) :: Δ00
    have hEv' : Thm (bounded natEnv) Δ0 (Ev (.bvar 4) (.bvar 3)) := hEv.weak.cast (by simp only [VExpr.lift, obj_simp])
    have hAll' : Thm (bounded natEnv) Δ0 (all (Obj.imp (EvalT (.bvar 4) (.bvar 0)) (Obj.imp (.app (.bvar 5) (.bvar 0)) (.bvar 3)))) :=
      hAll.cast (by simp only [VExpr.lift, obj_simp])
    refine (Ev.elim (bvP 4) (bvN 3) (bvProp 2) hEv' ?_).cast (by simp only [VExpr.lift, obj_simp])
    let Δ1 := conj (EvalT (.bvar 4) (.bvar 0)) (.app (.bvar 5) (.bvar 0)) :: nat :: Δ0
    have hp : Thm (bounded natEnv) Δ1 (conj (EvalT (.bvar 5) (.bvar 1)) (.app (.bvar 6) (.bvar 1))) :=
      (Thm.hyp (env := bounded natEnv) (Γ := Δ1) .zero).cast (by simp only [VExpr.lift, obj_simp])
    have hev1 := Thm.conjE1 (EvalTTy (bvN 5) (bvN 1)) (.app' (bvP 6) (bvN 1) rfl) hp
    have hPv1 := Thm.conjE2 (EvalTTy (bvN 5) (bvN 1)) (.app' (bvP 6) (bvN 1) rfl) hp
    have hAllw : Thm (bounded natEnv) Δ1 (all (Obj.imp (EvalT (.bvar 6) (.bvar 0)) (Obj.imp (.app (.bvar 7) (.bvar 0)) (.bvar 5)))) :=
      hAll'.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
    have hinst := Thm.allE hAllw (bvN 1)
    have hinst' : Thm (bounded natEnv) Δ1 (Obj.imp (EvalT (.bvar 5) (.bvar 1)) (Obj.imp (.app (.bvar 6) (.bvar 1)) (.bvar 4))) :=
      hinst.cast (by simp only [obj_simp, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero])
    exact ((hinst'.mp hev1).mp hPv1).cast (by simp only [VExpr.lift, obj_simp])
  have has : Tms env Γ [P, e, Q] := .cons hP (.cons he (.cons hQ .nil))
  have hl := BInhabT_closed_apply (As := [predTy, nat, .sort .zero])
    (fun A hA => by rcases List.mem_cons.1 hA with rfl | hA; exact closed_predTy; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_singleton.1 hA with rfl; exact closed_prop)
    hc hΔ has rfl
    (fun i hi => by match i with | 0 => exact hdP | 1 => exact hde | 2 => exact bcongr_ty (he1 := hQ) (he2 := hQ) (osymm numT_enc_sort0) hdQ)
  have hred : Thm env Γ (instArgsT [P, e, Q] (numT (encExpr
      (Obj.imp (Ev (.bvar 2) (.bvar 1))
        (Obj.imp (all (Obj.imp (EvalT (.bvar 2) (.bvar 0)) (Obj.imp (.app (.bvar 3) (.bvar 0)) (.bvar 1)))) (.bvar 0))))) =ₒ
      impE (EvT P e) (impE (allE (impE (EvalTT (liftT (lit 1) e zero) (bvarE zero))
        (impE (appE (liftT (lit 1) P zero) (bvarE zero)) (liftT (lit 1) Q zero)))) Q)) := by
    rw [instArgsT_eq_at0]
    exact ia_imp has (ia_Ev has (ia_bv0 has 2 P) (ia_bv0 has 1 e))
      (ia_imp has (ia_all has (ia_imp has (ia_Eval has (ia_bvGe has 2 e) (ia_bvLt0 has))
        (ia_imp has (ia_appE has (ia_bvGe has 3 P) (ia_bvLt0 has)) (ia_bvGe has 1 Q)))) (ia_bv0 has 0 Q))
  -- Now construct the `allE (impE ... (impE ...))` argument from `hbody`:
  have h1 := by refine BInhabT_mp hΔ ?_ ?_ (BInhabT_congr hΔ hΔ ?_ ?_ (Thm.refl hΔ) hred hl) hev; all_goals otype
  have hEv_ty1 : Thm env Γ (BDeriv natT (S (pair natCode Δ)) (EvalTT (liftT (lit 1) e zero) (bvarE zero)) (EvalTT (liftT (lit 1) e zero) (bvarE zero)) (lit 1)) :=
    BDeriv_EvalTT_defeq (by otype) (by otype) (by otype) (by otype) (by otype)
      (bcongr_ty lift1_natCode (bweak1_cons natCode hΔ natCodeTy he he natCodeTy hde)) (bvar_nat0 Δ hΔ)
  have hP_w2 : Thm env Γ (BDeriv natT (S (pair (EvalTT (liftT (lit 1) e zero) (bvarE zero)) (S (pair natCode Δ))))
      (liftT (lit 2) P zero) (liftT (lit 2) P zero) predTyCode) := by
    have w1 := bcongr_ty lift1_predTyCode (bweak1_cons natCode hΔ natCodeTy hP hP predTyCodeTy hdP)
    have w2 := by
      refine bcongr_ty lift1_predTyCode (bweak1_cons (EvalTT (liftT (lit 1) e zero) (bvarE zero)) ?_ ?_ ?_ ?_ predTyCodeTy w1)
      all_goals otype
    exact bcongr (Thm.refl (by otype)) (lift2_eq_lift11 hP) (lift2_eq_lift11 hP) (Thm.refl predTyCodeTy) w2
  have hPv_ty2 : Thm env Γ (BDeriv natT (S (pair (EvalTT (liftT (lit 1) e zero) (bvarE zero)) (S (pair natCode Δ))))
      (appE (liftT (lit 2) P zero) (bvarE (lit 1))) (appE (liftT (lit 2) P zero) (bvarE (lit 1))) (lit 1)) := by
    have hp := by
      refine BDeriv.appDF ?_ natCodeTy (litTy 1) ?_ ?_ ?_ ?_ (bcongr_ty predTyCode_eq_pi hP_w2)
        (bvar_nat1 Δ (EvalTT (liftT (lit 1) e zero) (bvarE zero)) hΔ ?_)
      all_goals otype
    exact bcongr_ty (by orw_ [← tag7_1_zero, instT_sort Obj.zeroTy (by otype) Obj.zeroTy, tag7_1_zero]) hp
  have himp2 := by
    refine BInhabT_imp_intro ?_ ?_ ?_ hPv_ty2
      (BInhabT_congr ?_ ?_ ?_ ?_ (Thm.refl ?_) (osymm (lift3_eq_lift12 hQ)) hbody)
    all_goals otype
  have hlift_imp2 : Thm env Γ (impE (appE (liftT (lit 2) P zero) (bvarE (lit 1))) (liftT (lit 2) Q zero) =ₒ
      liftT (lit 1) (impE (appE (liftT (lit 1) P zero) (bvarE zero)) (liftT (lit 1) Q zero)) zero) :=
    osymm (by
      orw_ [liftT_impE (litTy 1) (by otype) (by otype) Obj.zeroTy]
      unfold appE
      orw_ [liftT_app (litTy 1) (by otype) (by otype) Obj.zeroTy, lift2_eq_lift11 hP,
        liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1), lift2_eq_lift11 hQ])
  have himp1 := by
    refine BInhabT_imp_intro ?_ ?_ ?_ hEv_ty1
      (BInhabT_congr ?_ ?_ ?_ ?_ (Thm.refl ?_) hlift_imp2 himp2)
    all_goals otype
  have hall := by refine BInhabT_all_intro hΔ ?_ himp1; all_goals otype
  exact BInhabT_mp hΔ (by otype) (by otype) h1 hall

/-- Left-evaluation congruence in `EvT`: `EvalTT f vf → EvT P (appTT vf a) → EvT P (appTT f a)`. -/
theorem BInhabT_Ev_app_left {Δ P f vf a : VExpr}
    (hΔ : Tm env Γ Δ) (hP : Tm env Γ P) (hf : Tm env Γ f) (hvf : Tm env Γ vf) (ha : Tm env Γ a)
    (hdP : Thm env Γ (BDeriv natT Δ P P predTyCode))
    (hdf : Thm env Γ (BDeriv natT Δ f f natCode))
    (hdvf : Thm env Γ (BDeriv natT Δ vf vf natCode))
    (hda : Thm env Γ (BDeriv natT Δ a a natCode))
    (hevf : Thm env Γ (BInhabT Δ (EvalTT f vf)))
    (hev : Thm env Γ (BInhabT Δ (EvT P (appTT vf a)))) :
    Thm env Γ (BInhabT Δ (EvT P (appTT f a))) := by
  have hc : Thm (bounded natEnv) []
      (.forallE predTy (.forallE nat (.forallE nat (.forallE nat
        (Obj.imp (EvalT (.bvar 2) (.bvar 1))
          (Obj.imp (Ev (.bvar 3) (EvalPR.appT (.bvar 1) (.bvar 0))) (Ev (.bvar 3) (EvalPR.appT (.bvar 2) (.bvar 0))))))))) := by
    refine Thm.predAllI (Thm.allI (Thm.allI (Thm.allI (Thm.introH (EvalTTy (bvN 2) (bvN 1)) fun h1 => ?_))))
    refine (Thm.introH (Q := Ev (.bvar 4) (EvalPR.appT (.bvar 3) (.bvar 1))) (EvTy (bvP 4) (EvalPR.appTTy (bvN 2) (bvN 1))) fun h2 => ?_).cast (by simp only [VExpr.lift, obj_simp])
    have h1' : Thm (bounded natEnv) _ (EvalT (.bvar 4) (.bvar 3)) := (h1.weak (A := Ev (.bvar 4) (EvalPR.appT (.bvar 2) (.bvar 1)))).cast (by simp only [VExpr.lift, obj_simp])
    have h2' : Thm (bounded natEnv) _ (Ev (.bvar 5) (EvalPR.appT (.bvar 3) (.bvar 2))) := h2.cast (by simp only [VExpr.lift, obj_simp])
    exact (Ev_app_left (bvP 5) (bvN 4) (bvN 3) (bvN 2) h1' h2').cast (by simp only [VExpr.lift, obj_simp])
  have has : Tms env Γ [P, f, vf, a] := .cons hP (.cons hf (.cons hvf (.cons ha .nil)))
  have hl := BInhabT_closed_apply (As := [predTy, nat, nat, nat])
    (fun A hA => by rcases List.mem_cons.1 hA with rfl | hA; exact closed_predTy; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_singleton.1 hA with rfl; exact closed_nat)
    hc hΔ has rfl
    (fun i hi => by match i with | 0 => exact hdP | 1 => exact hdf | 2 => exact hdvf | 3 => exact hda)
  have hred : Thm env Γ (instArgsT [P, f, vf, a] (numT (encExpr
      (Obj.imp (EvalT (.bvar 2) (.bvar 1))
        (Obj.imp (Ev (.bvar 3) (EvalPR.appT (.bvar 1) (.bvar 0))) (Ev (.bvar 3) (EvalPR.appT (.bvar 2) (.bvar 0))))))) =ₒ
      impE (EvalTT f vf) (impE (EvT P (appTT vf a)) (EvT P (appTT f a)))) := by
    rw [instArgsT_eq_at0]
    exact ia_imp has (ia_Eval has (ia_bv0 has 2 f) (ia_bv0 has 1 vf))
      (ia_imp has (ia_Ev has (ia_bv0 has 3 P) (ia_appT has (ia_bv0 has 1 vf) (ia_bv0 has 0 a)))
        (ia_Ev has (ia_bv0 has 3 P) (ia_appT has (ia_bv0 has 2 f) (ia_bv0 has 0 a))))
  have h1 := by refine BInhabT_mp hΔ ?_ ?_ (BInhabT_congr hΔ hΔ ?_ ?_ (Thm.refl hΔ) hred hl) hevf; all_goals otype
  exact BInhabT_mp hΔ (by otype) (by otype) h1 hev

/-- Backward beta expansion in `EvT`: `EvT P (instTT b a (litT 0)) → EvT P (appTT (lamTT D b) a)`. -/
theorem BInhabT_Ev_beta_bw {Δ P D b a : VExpr}
    (hΔ : Tm env Γ Δ) (hP : Tm env Γ P) (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a)
    (hdP : Thm env Γ (BDeriv natT Δ P P predTyCode))
    (hdD : Thm env Γ (BDeriv natT Δ D D natCode))
    (hdb : Thm env Γ (BDeriv natT Δ b b natCode))
    (hda : Thm env Γ (BDeriv natT Δ a a natCode))
    (hev : Thm env Γ (BInhabT Δ (EvT P (instTT b a (litT zero))))) :
    Thm env Γ (BInhabT Δ (EvT P (appTT (lamTT D b) a))) := by
  have hc : Thm (bounded natEnv) []
      (.forallE predTy (.forallE nat (.forallE nat (.forallE nat
        (Obj.imp (Ev (.bvar 3) (instT (.bvar 1) (.bvar 0) zero))
          (Ev (.bvar 3) (EvalPR.appT (EvalPR.lamT (.bvar 2) (.bvar 1)) (.bvar 0)))))))) := by
    refine Thm.predAllI (Thm.allI (Thm.allI (Thm.allI (Thm.introH (EvTy (bvP 3) (instTTy (bvN 1) (bvN 0) Obj.zeroTy)) fun h => ?_))))
    have h' : Thm (bounded natEnv) _ (Ev (.bvar 4) (instT (.bvar 2) (.bvar 1) zero)) := h.cast (by simp only [VExpr.lift, obj_simp])
    exact (Ev_beta_bw (bvP 4) (bvN 3) (bvN 2) (bvN 1) h').cast (by simp only [VExpr.lift, obj_simp])
  have has : Tms env Γ [P, D, b, a] := .cons hP (.cons hD (.cons hb (.cons ha .nil)))
  have hl := BInhabT_closed_apply (As := [predTy, nat, nat, nat])
    (fun A hA => by rcases List.mem_cons.1 hA with rfl | hA; exact closed_predTy; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_singleton.1 hA with rfl; exact closed_nat)
    hc hΔ has rfl
    (fun i hi => by match i with | 0 => exact hdP | 1 => exact hdD | 2 => exact hdb | 3 => exact hda)
  have hred : Thm env Γ (instArgsT [P, D, b, a] (numT (encExpr
      (Obj.imp (Ev (.bvar 3) (instT (.bvar 1) (.bvar 0) zero))
        (Ev (.bvar 3) (EvalPR.appT (EvalPR.lamT (.bvar 2) (.bvar 1)) (.bvar 0)))))) =ₒ
      impE (EvT P (instTT b a (litT zero))) (EvT P (appTT (lamTT D b) a))) := by
    rw [instArgsT_eq_at0]
    exact ia_imp has (ia_Ev has (ia_bv0 has 3 P) (ia_instT has (ia_bv0 has 1 b) (ia_bv0 has 0 a) (ia_zero has)))
      (ia_Ev has (ia_bv0 has 3 P) (ia_appT has (ia_lamT has (ia_bv0 has 2 D) (ia_bv0 has 1 b)) (ia_bv0 has 0 a)))
  exact BInhabT_mp hΔ (by otype) (by otype) (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl) hev

/-- `EvT truePredCode e` whenever `e` evaluates to some value `v`. -/
theorem BInhabT_Ev_truePred_of_eval {Δ e v : VExpr}
    (hΔ : Tm env Γ Δ) (he : Tm env Γ e) (hv : Tm env Γ v)
    (hde : Thm env Γ (BDeriv natT Δ e e natCode)) (hdv : Thm env Γ (BDeriv natT Δ v v natCode))
    (heval : Thm env Γ (BInhabT Δ (EvalTT e v))) :
    Thm env Γ (BInhabT Δ (EvT truePredCode e)) := by
  have hc : Thm (bounded natEnv) [] (allN 2 (Obj.imp (EvalT (.bvar 1) (.bvar 0)) (Ev truePred (.bvar 1)))) := by
    refine Thm.allI (Thm.allI (Thm.introH (EvalTTy (bvN 1) (bvN 0)) fun h => ?_))
    have h' : Thm (bounded natEnv) _ (EvalT (.bvar 2) (.bvar 1)) := h.cast (by simp only [VExpr.lift, obj_simp])
    exact (Ev_truePred_of_eval (bvN 2) (bvN 1) h').cast (by simp only [VExpr.lift, obj_simp])
  have has : Tms env Γ [e, v] := .cons he (.cons hv .nil)
  have hl := BInhabT_closed_allN (as := [e, v]) hc hΔ has rfl
    (fun i hi => by match i with | 0 => exact hde | 1 => exact hdv)
  have htp_cl : truePred.ClosedN 0 := by simp [truePred, nat, trueS, VExpr.ClosedN]
  have hred : Thm env Γ (instArgsT [e, v] (numT (encExpr (Obj.imp (EvalT (.bvar 1) (.bvar 0)) (Ev truePred (.bvar 1))))) =ₒ
      impE (EvalTT e v) (EvT truePredCode e)) := by
    unfold truePredCode; rw [instArgsT_eq_at0]
    exact ia_imp has (ia_Eval has (ia_bv0 has 1 e) (ia_bv0 has 0 v))
      (ia_Ev has (ia_cl has truePred htp_cl) (ia_bv0 has 1 e))
  exact BInhabT_mp hΔ (by otype) (by otype) (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl) heval

/-- Every lambda code `lamTT D b` is a value: `BInhabT Δ (EvalTT (lamTT D b) (lamTT D b))`. -/
theorem BInhabT_EvalT_lam {Δ D b : VExpr}
    (hΔ : Tm env Γ Δ) (hD : Tm env Γ D) (hb : Tm env Γ b)
    (hdD : Thm env Γ (BDeriv natT Δ D D natCode)) (hdb : Thm env Γ (BDeriv natT Δ b b natCode)) :
    Thm env Γ (BInhabT Δ (EvalTT (lamTT D b) (lamTT D b))) := by
  have hc : Thm (bounded natEnv) [] (allN 2 (EvalT (EvalPR.lamT (.bvar 1) (.bvar 0)) (EvalPR.lamT (.bvar 1) (.bvar 0)))) :=
    Thm.allI (Thm.allI (EvalT_lam (bvN 1) (bvN 0)))
  have has : Tms env Γ [D, b] := .cons hD (.cons hb .nil)
  have hl := BInhabT_closed_allN (as := [D, b]) hc hΔ has rfl
    (fun i hi => by match i with | 0 => exact hdD | 1 => exact hdb)
  have hred : Thm env Γ (instArgsT [D, b] (numT (encExpr (EvalT (EvalPR.lamT (.bvar 1) (.bvar 0)) (EvalPR.lamT (.bvar 1) (.bvar 0))))) =ₒ
      EvalTT (lamTT D b) (lamTT D b)) := by
    rw [instArgsT_eq_at0]
    exact ia_Eval has (ia_lamT has (ia_bv0 has 1 D) (ia_bv0 has 0 b)) (ia_lamT has (ia_bv0 has 1 D) (ia_bv0 has 0 b))
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl

/-- Every constant code `litT (constE c ls)` is a value: `BInhabT Δ (EvalTT (litT (constE c ls)) (litT (constE c ls)))`. -/
theorem BInhabT_EvalT_const {Δ c ls : VExpr}
    (hΔ : Tm (bounded natEnv) Γ Δ) (hc : Tm (bounded natEnv) Γ c) (hls : Tm (bounded natEnv) Γ ls) :
    Thm (bounded natEnv) Γ (BInhabT Δ (EvalTT (litT (constE c ls)) (litT (constE c ls)))) := by
  have hclosed : Thm (bounded natEnv) [] (allN 2 (EvalT (constE (.bvar 1) (.bvar 0)) (constE (.bvar 1) (.bvar 0)))) := by
    refine Thm.allI (Thm.allI (EvalT_val (constETy (bvN 1) (bvN 0)) ?_))
    refine Thm.introH (EqNTy (by otype) (litTy 3)) fun hm => ?_
    have hmod : Thm (bounded natEnv) [Obj.mod 7 (constE (.bvar 1) (.bvar 0)) =ₒ lit 3, nat, nat]
        (Obj.mod 7 (constE (.bvar 2) (.bvar 1)) =ₒ lit 2) := by
      unfold constE; exact mod_tag (k := 7) (by decide) (by otype) (litTy 2) (lit_lt (by decide))
    have hm' : Thm (bounded natEnv) _ (Obj.mod 7 (constE (.bvar 2) (.bvar 1)) =ₒ lit 3) :=
      hm.cast (by simp only [VExpr.lift, obj_simp])
    exact (lit_ne_lit (a := 2) (b := 3) (by decide)).mp (Thm.trans (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) hmod) hm')
  have has1 : Tms (bounded natEnv) Γ [litT c, litT ls] := by otype
  have hl := BInhabT_closed_allN (as := [litT c, litT ls]) hclosed hΔ has1 rfl
    (fun i hi => by match i with | 0 => exact BDeriv_litT_ty hΔ hc | 1 => exact BDeriv_litT_ty hΔ hls)
  have hred : Thm (bounded natEnv) Γ (instArgsT [litT c, litT ls] (numT (encExpr (EvalT (constE (.bvar 1) (.bvar 0)) (constE (.bvar 1) (.bvar 0))))) =ₒ
      EvalTT (constETT (litT c) (litT ls)) (constETT (litT c) (litT ls))) := by
    rw [instArgsT_eq_at0]
    exact ia_Eval has1 (ia_constET has1 (ia_bv0 has1 1 (litT c)) (ia_bv0 has1 0 (litT ls)))
      (ia_constET has1 (ia_bv0 has1 1 (litT c)) (ia_bv0 has1 0 (litT ls)))
  have h1 := by refine BInhabT_congr hΔ hΔ ?_ ?_ (Thm.refl hΔ) hred hl; all_goals otype
  have hcong : Thm (bounded natEnv) [] (allN 2 (Obj.imp (EqN (.bvar 1) (.bvar 0)) (Obj.imp (EvalT (.bvar 1) (.bvar 1)) (EvalT (.bvar 0) (.bvar 0))))) := by
    refine Thm.allI (Thm.allI (Thm.introH (EqNTy (bvN 1) (bvN 0)) fun h1 => ?_))
    refine (Thm.introH (Q := EvalT (.bvar 1) (.bvar 1)) (EvalTTy (bvN 2) (bvN 2)) fun h2 => ?_).cast (by simp only [VExpr.lift, obj_simp])
    have h1' : Thm (bounded natEnv) _ ((.bvar 3) =ₒ (.bvar 2)) := (h1.weak (A := EvalT (.bvar 2) (.bvar 2))).cast (by simp only [VExpr.lift, obj_simp])
    have h2' : Thm (bounded natEnv) _ (EvalT (.bvar 3) (.bvar 3)) := h2.cast (by simp only [VExpr.lift, obj_simp])
    exact (EvalT.congr (bvN 3) (bvN 2) (bvN 3) (bvN 2) h1' h1' h2').cast (by simp only [VExpr.lift, obj_simp])
  have has2 : Tms (bounded natEnv) Γ [constETT (litT c) (litT ls), litT (constE c ls)] := by otype
  have hlc := BInhabT_closed_allN (as := [constETT (litT c) (litT ls), litT (constE c ls)]) hcong hΔ has2 rfl
    (fun i hi => by match i with | 0 => exact BDeriv_constETT_defeq hΔ (by otype) (by otype) (by otype) (by otype) (BDeriv_litT_ty hΔ hc) (BDeriv_litT_ty hΔ hls) | 1 => exact BDeriv_litT_ty hΔ (by otype))
  have hrc : Thm (bounded natEnv) Γ (instArgsT [constETT (litT c) (litT ls), litT (constE c ls)]
      (numT (encExpr (Obj.imp (EqN (.bvar 1) (.bvar 0)) (Obj.imp (EvalT (.bvar 1) (.bvar 1)) (EvalT (.bvar 0) (.bvar 0)))))) =ₒ
      impE (EqNT (constETT (litT c) (litT ls)) (litT (constE c ls)))
        (impE (EvalTT (constETT (litT c) (litT ls)) (constETT (litT c) (litT ls)))
              (EvalTT (litT (constE c ls)) (litT (constE c ls))))) := by
    rw [instArgsT_eq_at0]
    exact ia_imp has2 (ia_EqN has2 (ia_bv0 has2 1 (constETT (litT c) (litT ls))) (ia_bv0 has2 0 (litT (constE c ls))))
      (ia_imp has2 (ia_Eval has2 (ia_bv0 has2 1 (constETT (litT c) (litT ls))) (ia_bv0 has2 1 (constETT (litT c) (litT ls))))
        (ia_Eval has2 (ia_bv0 has2 0 (litT (constE c ls))) (ia_bv0 has2 0 (litT (constE c ls)))))
  have hmp1 := by refine BInhabT_mp hΔ ?_ ?_ (BInhabT_congr hΔ hΔ ?_ ?_ (Thm.refl hΔ) hrc hlc) (BInhabT_litT_const hΔ hc hls); all_goals otype
  exact BInhabT_mp hΔ (by otype) (by otype) hmp1 h1

/-- `Nat.zero` is realized by `litT (numT zeroCode)`: `BInhabT Δ (EvT (appE rzNatCode (numT (encExpr Incomplete.zero))) (litT (numT zeroCode)))`. -/
theorem BInhabT_Ev_rzNat_zero {Δ : VExpr} (hΔ : Tm env Γ Δ) :
    Thm env Γ (BInhabT Δ (EvT (appE rzNatCode (numT (encExpr Incomplete.zero))) (litT (numT zeroCode)))) := by
  have hc : Thm (bounded natEnv) [] (Ev (.app rzNat zero) (lit zeroCode)) :=
    Ev_congr (rzNatAppTy Obj.zeroTy) (numTTy zeroCode) (litTy zeroCode) (numT_lit zeroCode)
      (Ev.intro (rzNatAppTy Obj.zeroTy) (numTTy zeroCode) (numTTy zeroCode) EvalT_zero rzNat_zero_intro)
  have h0 := BInhabT_of_closed hc hΔ
  have heq : Thm env Γ (numT (encExpr (Ev (.app rzNat zero) (lit zeroCode))) =ₒ
      EvT (appE rzNatCode (numT (encExpr Incomplete.zero))) (litT (numT zeroCode))) := by
    have hlit := numT_enc_lit_eq_litT_numT (env := env) (Γ := Γ) zeroCode
    have h1 := osymm (EvT_numT (env := env) (Γ := Γ) (.app rzNat zero) (lit zeroCode)) (EvTTy (numTTy _) (numTTy _)) (numTTy _)
    have h2 := osymm (appE_numT (env := env) (Γ := Γ) rzNat zero) (appETy (numTTy _) (numTTy _)) (numTTy _)
    unfold rzNatCode
    have h3 : Thm env Γ (EvT (numT (encExpr (.app rzNat zero))) (numT (encExpr (lit zeroCode))) =ₒ
        EvT (appE (numT (encExpr rzNat)) (numT (encExpr Incomplete.zero))) (litT (numT zeroCode))) := by
      orw_ [h2, hlit]
    exact Thm.trans (numTTy _) (EvTTy (numTTy _) (numTTy _)) (by otype) h1 h3
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) heq h0

/-- `Nat.succ` step on `EvT (appE rzNatCode n)`: if `k` realizes `n`, then `appTT (litT (numT succCode)) k` realizes `S n`. -/
theorem BInhabT_Ev_rzNat_succ {Δ n k : VExpr}
    (hΔ : Tm env Γ Δ) (hn : Tm env Γ n) (hk : Tm env Γ k)
    (hdn : Thm env Γ (BDeriv natT Δ n n natCode)) (hdk : Thm env Γ (BDeriv natT Δ k k natCode))
    (hev : Thm env Γ (BInhabT Δ (EvT (appE rzNatCode n) k))) :
    Thm env Γ (BInhabT Δ (EvT (appE rzNatCode (appE (numT (encExpr Incomplete.succ)) n)) (appTT (litT (numT succCode)) k))) := by
  have hc : Thm (bounded natEnv) [] (allN 2 (Obj.imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
      (Ev (.app rzNat (S (.bvar 1))) (EvalPR.appT (lit succCode) (.bvar 0))))) := by
    refine Thm.allI (Thm.allI (Thm.introH (EvTy (rzNatAppTy (bvN 1)) (bvN 0)) fun h => ?_))
    have h' : Thm (bounded natEnv) _ (Ev (.app rzNat (.bvar 2)) (.bvar 1)) := h.cast (by simp only [VExpr.lift, obj_simp])
    have hevS : Thm (bounded natEnv) _ (Ev (.app rzNat (S (.bvar 2))) (EvalPR.appT (numT succCode) (.bvar 1))) :=
      Ev.intro (rzNatAppTy (STy (bvN 2))) (EvalPR.appTTy (numTTy _) (bvN 1)) (EvalPR.appTTy (numTTy _) (bvN 1))
        (EvalT_succ_app (bvN 1)) (rzNat_succ_intro (bvN 2) (bvN 1) h')
    have heqS : Thm (bounded natEnv) [Ev (.app rzNat (.bvar 1)) (.bvar 0), nat, nat]
        (EvalPR.appT (numT succCode) (.bvar 1) =ₒ EvalPR.appT (lit succCode) (.bvar 1)) := by
      orw_ [numT_lit succCode]
    exact (Ev_congr (rzNatAppTy (STy (bvN 2))) (EvalPR.appTTy (numTTy _) (bvN 1)) (EvalPR.appTTy (litTy _) (bvN 1)) heqS hevS).cast (by simp only [VExpr.lift, obj_simp])
  have has : Tms env Γ [n, k] := .cons hn (.cons hk .nil)
  have hl := BInhabT_closed_allN (as := [n, k]) hc hΔ has rfl
    (fun i hi => by match i with | 0 => exact hdn | 1 => exact hdk)
  have hrz_cl : rzNat.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) (rzNatTy (env := bounded natEnv) (Γ := []))).1
  have hsc_cl : Incomplete.succ.ClosedN 0 := by simp [Incomplete.succ, VExpr.ClosedN]
  have hred : Thm env Γ (instArgsT [n, k] (numT (encExpr (Obj.imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
      (Ev (.app rzNat (S (.bvar 1))) (EvalPR.appT (lit succCode) (.bvar 0)))))) =ₒ
      impE (EvT (appE rzNatCode n) k) (EvT (appE rzNatCode (appE (numT (encExpr Incomplete.succ)) n)) (appTT (litT (numT succCode)) k))) := by
    have hS : S (.bvar 1) = .app Incomplete.succ (.bvar 1) := rfl
    rw [hS, instArgsT_eq_at0]; unfold rzNatCode
    exact ia_imp has (ia_Ev has (ia_appE has (ia_cl has rzNat hrz_cl) (ia_bv0 has 1 n)) (ia_bv0 has 0 k))
      (ia_Ev has (ia_appE has (ia_cl has rzNat hrz_cl) (ia_appE has (ia_cl has Incomplete.succ hsc_cl) (ia_bv0 has 1 n)))
        (ia_appT has (ia_lit_numT has succCode) (ia_bv0 has 0 k)))
  exact BInhabT_mp hΔ (by otype) (by otype) (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl) hev

/-- Partial applications of `Nat.rec` are values: `EvalTT (appTT (recCodeTT ls) m) ...`. -/
theorem BInhabT_EvalT_rec1 {Δ ls m : VExpr}
    (hΔ : Tm env Γ Δ) (hls : Tm env Γ ls) (hm : Tm env Γ m)
    (hdls : Thm env Γ (BDeriv natT Δ ls ls natCode)) (hdm : Thm env Γ (BDeriv natT Δ m m natCode)) :
    Thm env Γ (BInhabT Δ (EvalTT (appTT (recCodeTT ls) m) (appTT (recCodeTT ls) m))) := by
  have hc : Thm (bounded natEnv) [] (allN 2 (EvalT (EvalPR.appT (recCode (.bvar 1)) (.bvar 0)) (EvalPR.appT (recCode (.bvar 1)) (.bvar 0)))) :=
    Thm.allI (Thm.allI (EvalT_rec1 (bvN 1) (bvN 0)))
  have has : Tms env Γ [ls, m] := .cons hls (.cons hm .nil)
  have hl := BInhabT_closed_allN (as := [ls, m]) hc hΔ has rfl
    (fun i hi => by match i with | 0 => exact hdls | 1 => exact hdm)
  have hred : Thm env Γ (instArgsT [ls, m] (numT (encExpr (EvalT (EvalPR.appT (recCode (.bvar 1)) (.bvar 0)) (EvalPR.appT (recCode (.bvar 1)) (.bvar 0))))) =ₒ
      EvalTT (appTT (recCodeTT ls) m) (appTT (recCodeTT ls) m)) := by
    rw [instArgsT_eq_at0]
    have ht := ia_appT has (ia_recCode has (ia_bv0 has 1 ls)) (ia_bv0 has 0 m)
    exact ia_Eval has ht ht
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl

theorem BInhabT_EvalT_rec2 {Δ ls m z : VExpr}
    (hΔ : Tm env Γ Δ) (hls : Tm env Γ ls) (hm : Tm env Γ m) (hz : Tm env Γ z)
    (hdls : Thm env Γ (BDeriv natT Δ ls ls natCode)) (hdm : Thm env Γ (BDeriv natT Δ m m natCode))
    (hdz : Thm env Γ (BDeriv natT Δ z z natCode)) :
    Thm env Γ (BInhabT Δ (EvalTT (appTT (appTT (recCodeTT ls) m) z) (appTT (appTT (recCodeTT ls) m) z))) := by
  have hc : Thm (bounded natEnv) [] (allN 3 (EvalT (EvalPR.appT (EvalPR.appT (recCode (.bvar 2)) (.bvar 1)) (.bvar 0))
      (EvalPR.appT (EvalPR.appT (recCode (.bvar 2)) (.bvar 1)) (.bvar 0)))) :=
    Thm.allI (Thm.allI (Thm.allI (EvalT_rec2 (bvN 2) (bvN 1) (bvN 0))))
  have has : Tms env Γ [ls, m, z] := .cons hls (.cons hm (.cons hz .nil))
  have hl := BInhabT_closed_allN (as := [ls, m, z]) hc hΔ has rfl
    (fun i hi => by match i with | 0 => exact hdls | 1 => exact hdm | 2 => exact hdz)
  have hred : Thm env Γ (instArgsT [ls, m, z] (numT (encExpr (EvalT (EvalPR.appT (EvalPR.appT (recCode (.bvar 2)) (.bvar 1)) (.bvar 0))
      (EvalPR.appT (EvalPR.appT (recCode (.bvar 2)) (.bvar 1)) (.bvar 0))))) =ₒ
      EvalTT (appTT (appTT (recCodeTT ls) m) z) (appTT (appTT (recCodeTT ls) m) z)) := by
    rw [instArgsT_eq_at0]
    have ht := ia_appT has (ia_appT has (ia_recCode has (ia_bv0 has 2 ls)) (ia_bv0 has 1 m)) (ia_bv0 has 0 z)
    exact ia_Eval has ht ht
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl

theorem BInhabT_EvalT_rec3 {Δ ls m z s : VExpr}
    (hΔ : Tm env Γ Δ) (hls : Tm env Γ ls) (hm : Tm env Γ m) (hz : Tm env Γ z) (hs : Tm env Γ s)
    (hdls : Thm env Γ (BDeriv natT Δ ls ls natCode)) (hdm : Thm env Γ (BDeriv natT Δ m m natCode))
    (hdz : Thm env Γ (BDeriv natT Δ z z natCode)) (hds : Thm env Γ (BDeriv natT Δ s s natCode)) :
    Thm env Γ (BInhabT Δ (EvalTT (appTT (appTT (appTT (recCodeTT ls) m) z) s)
      (appTT (appTT (appTT (recCodeTT ls) m) z) s))) := by
  have hc : Thm (bounded natEnv) [] (allN 4 (EvalT
      (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))
      (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)))) :=
    Thm.allI (Thm.allI (Thm.allI (Thm.allI (EvalT_rec3 (bvN 3) (bvN 2) (bvN 1) (bvN 0)))))
  have has : Tms env Γ [ls, m, z, s] := .cons hls (.cons hm (.cons hz (.cons hs .nil)))
  have hl := BInhabT_closed_allN (as := [ls, m, z, s]) hc hΔ has rfl
    (fun i hi => by match i with | 0 => exact hdls | 1 => exact hdm | 2 => exact hdz | 3 => exact hds)
  have hred : Thm env Γ (instArgsT [ls, m, z, s] (numT (encExpr (EvalT
      (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))
      (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))))) =ₒ
      EvalTT (appTT (appTT (appTT (recCodeTT ls) m) z) s) (appTT (appTT (appTT (recCodeTT ls) m) z) s)) := by
    rw [instArgsT_eq_at0]
    have ht := ia_appT has (ia_appT has (ia_appT has (ia_recCode has (ia_bv0 has 3 ls)) (ia_bv0 has 2 m)) (ia_bv0 has 1 z)) (ia_bv0 has 0 s)
    exact ia_Eval has ht ht
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl

/-- Helper: projections of `appT (appT (appT (recCode ls) m) z) s`. -/
private theorem rec3_z_eq {ls m z s : VExpr}
    (hls : Tm env Γ ls) (hm : Tm env Γ m) (hz : Tm env Γ z) (hs : Tm env Γ s) :
    Thm env Γ (snd (Obj.div 7 (fst (Obj.div 7 (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode ls) m) z) s)))) =ₒ z) := by
  obtain ⟨_, hfst3, _⟩ := appT_mod_div (by otype : Tm env Γ (EvalPR.appT (EvalPR.appT (recCode ls) m) z)) hs
  obtain ⟨_, _, hsnd2⟩ := appT_mod_div (by otype : Tm env Γ (EvalPR.appT (recCode ls) m)) hz
  orw_ [hfst3, hsnd2]

private theorem rec3_s_eq {ls m z s : VExpr}
    (hls : Tm env Γ ls) (hm : Tm env Γ m) (hz : Tm env Γ z) (hs : Tm env Γ s) :
    Thm env Γ (snd (Obj.div 7 (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode ls) m) z) s)) =ₒ s) :=
  (appT_mod_div (by otype : Tm env Γ (EvalPR.appT (EvalPR.appT (recCode ls) m) z)) hs).2.2

/-- In any context `Δ`, `litT (numT n)` equals `numT (encExpr (numT n))` propositionally (`EqNT`). -/
theorem BInhabT_litT_numT_eq {Δ : VExpr} (hΔ : Tm env Γ Δ) (n : Nat) :
    Thm env Γ (BInhabT Δ (EqNT (litT (numT n)) (numT (encExpr (numT n))))) := by
  have hcl_n : (numT n).ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) (by otype : Tm _ [] (numT n))).1
  have h0 : Thm env Γ (BInhabT Δ (numT (encExpr (numT n =ₒ lit n)))) :=
    BInhabT_of_closed (numT_lit (env := bounded natEnv) (Γ := []) n) hΔ
  have h1 := osymm (EqNT_numT (env := env) (Γ := Γ) (numT n) (lit n)) (EqNTTy (numTTy _) (numTTy _)) (numTTy _)
  have hlit := numT_enc_lit_eq_litT_numT (env := env) (Γ := Γ) n
  have h2 : Thm env Γ (EqNT (numT (encExpr (numT n))) (numT (encExpr (lit n))) =ₒ
      EqNT (numT (encExpr (numT n))) (litT (numT n))) := by orw_ [hlit]
  have h3 := BInhabT_congr hΔ hΔ (numTTy _) (by otype) (Thm.refl hΔ)
    (Thm.trans (numTTy _) (EqNTTy (numTTy _) (numTTy _)) (by otype) h1 h2) h0
  exact BInhabT_EqNT_symm hΔ (numTTy _) (by otype)
    (BDeriv.of_closed (env := env) (Γ := Γ) hcl_n hcl_n closed_nat (by otype : Tm (bounded natEnv) [] (numT n)) hΔ)
    (BDeriv_litT_ty hΔ (numTTy n)) h3

/-- Backward `iotaZero` expansion in `EvT`. -/
theorem BInhabT_Ev_iotaZero_bw {Δ P ls m z s : VExpr}
    (hΔ : Tm env Γ Δ) (hP : Tm env Γ P) (hls : Tm env Γ ls) (hm : Tm env Γ m) (hz : Tm env Γ z) (hs : Tm env Γ s)
    (hdP : Thm env Γ (BDeriv natT Δ P P predTyCode))
    (hdls : Thm env Γ (BDeriv natT Δ ls ls natCode)) (hdm : Thm env Γ (BDeriv natT Δ m m natCode))
    (hdz : Thm env Γ (BDeriv natT Δ z z natCode)) (hds : Thm env Γ (BDeriv natT Δ s s natCode))
    (hev : Thm env Γ (BInhabT Δ (EvT P z))) :
    Thm env Γ (BInhabT Δ (EvT P (appTT (appTT (appTT (appTT (recCodeTT ls) m) z) s) (litT (numT zeroCode))))) := by
  have hc : Thm (bounded natEnv) []
      (.forallE predTy (allN 5 (Obj.imp (EqN (.bvar 0) (numT zeroCode))
        (Obj.imp (Ev (.bvar 5) (.bvar 2))
          (Ev (.bvar 5) (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))))))) := by
    refine Thm.predAllI (Thm.allI (Thm.allI (Thm.allI (Thm.allI (Thm.allI
      (Thm.introH (EqNTy (bvN 0) (numTTy zeroCode)) fun hceq => ?_))))))
    have hceq' : Thm (bounded natEnv) _ ((.bvar 1) =ₒ numT zeroCode) := hceq.cast (by simp only [VExpr.lift, obj_simp])
    refine (Thm.introH (Q := Ev (.bvar 6) (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)))
      (EvTy (bvP 6) (bvN 3)) fun h => ?_).cast (by simp only [VExpr.lift, obj_simp])
    have h' : Thm (bounded natEnv) _ (Ev (.bvar 7) (.bvar 4)) := h.cast (by simp only [VExpr.lift, obj_simp])
    have hceq2 : Thm (bounded natEnv) _ ((.bvar 2) =ₒ numT zeroCode) :=
      (hceq'.weak (A := Ev (.bvar 6) (.bvar 3))).cast (by simp only [VExpr.lift, obj_simp])
    refine (Thm.exEHT (conjTy (EvalTTy (bvN 5) (bvN 0)) (.app' (bvP 8) (bvN 0) rfl))
      (EvTy (bvP 7) (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 6)) (bvN 5)) (bvN 4)) (bvN 3)) (bvN 2))) h' fun _ hp_raw => ?_).cast
      (by simp only [VExpr.lift, obj_simp])
    have hp : Thm (bounded natEnv) _ (conj (EvalT (.bvar 6) (.bvar 1)) (.app (.bvar 9) (.bvar 1))) :=
      hp_raw.cast (by simp only [VExpr.lift, obj_simp])
    let Δ1 := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) hp
    have hceq3 : Thm (bounded natEnv) Δ1 ((.bvar 4) =ₒ numT zeroCode) := hceq2.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
    have hev1 := Thm.conjE1 (EvalTTy (bvN (Δ := Δ1) 6) (bvN (Δ := Δ1) 1)) (.app' (bvP 9) (bvN (Δ := Δ1) 1) rfl) hp
    have hPv1 := Thm.conjE2 (EvalTTy (bvN (Δ := Δ1) 6) (bvN (Δ := Δ1) 1)) (.app' (bvP 9) (bvN (Δ := Δ1) 1) rfl) hp
    have hz_eq := rec3_z_eq (env := bounded natEnv) (Γ := Δ1) (bvN (Δ := Δ1) 8) (bvN (Δ := Δ1) 7) (bvN (Δ := Δ1) 6) (bvN (Δ := Δ1) 5)
    have hr3t : Tm (bounded natEnv) Δ1 (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 8)) (.bvar 7)) (.bvar 6)) (.bvar 5)) :=
      EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 8)) (bvN 7)) (bvN 6)) (bvN 5)
    have hev3 : Thm (bounded natEnv) Δ1 (EvalT (snd (Obj.div 7 (fst (Obj.div 7 (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 8)) (.bvar 7)) (.bvar 6)) (.bvar 5)))))) (.bvar 1)) :=
      EvalT.congr (bvN 6) (by otype) (bvN 1) (bvN 1) (Thm.symm (by otype) (bvN 6) hz_eq) (Thm.refl (bvN 1)) hev1
    have hev_c : Thm (bounded natEnv) Δ1 (EvalT (.bvar 4) (numT zeroCode)) :=
      EvalT.congr (numTTy zeroCode) (bvN 4) (numTTy zeroCode) (numTTy zeroCode) (Thm.symm (bvN 4) (numTTy zeroCode) hceq3) (Thm.refl (numTTy zeroCode)) EvalT_zero
    have hev_app := EvalT_app_rec_zero hr3t (bvN 4) hr3t (bvN 1)
      (EvalT_rec3 (bvN 8) (bvN 7) (bvN 6) (bvN 5))
      (IsRec3T_rec3 (bvN 8) (bvN 7) (bvN 6) (bvN 5)) hev_c hev3
    exact (Ev.intro (bvP 9) (EvalPR.appTTy hr3t (bvN 4)) (bvN 1) hev_app hPv1).cast (by simp only [VExpr.lift, obj_simp])
  have hc0 : Tm env Γ (litT (numT zeroCode)) := litTTy (numTTy zeroCode)
  have hcl_zc : (numT zeroCode).ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) (by otype : Tm _ [] (numT zeroCode))).1
  have has : Tms env Γ [P, ls, m, z, s, litT (numT zeroCode)] := .cons hP (.cons hls (.cons hm (.cons hz (.cons hs (.cons hc0 .nil)))))
  have hl := BInhabT_closed_apply (As := [predTy, nat, nat, nat, nat, nat])
    (fun A hA => by rcases List.mem_cons.1 hA with rfl | hA; exact closed_predTy; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_singleton.1 hA with rfl; exact closed_nat)
    hc hΔ has rfl
    (fun i hi => by match i with | 0 => exact hdP | 1 => exact hdls | 2 => exact hdm | 3 => exact hdz | 4 => exact hds | 5 => exact BDeriv_litT_ty hΔ (numTTy zeroCode))
  have hred : Thm env Γ (instArgsT [P, ls, m, z, s, litT (numT zeroCode)] (numT (encExpr (Obj.imp (EqN (.bvar 0) (numT zeroCode))
      (Obj.imp (Ev (.bvar 5) (.bvar 2))
        (Ev (.bvar 5) (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))))))) =ₒ
      impE (EqNT (litT (numT zeroCode)) (numT (encExpr (numT zeroCode))))
        (impE (EvT P z) (EvT P (appTT (appTT (appTT (appTT (recCodeTT ls) m) z) s) (litT (numT zeroCode)))))) := by
    rw [instArgsT_eq_at0]
    exact ia_imp has (ia_EqN has (ia_bv0 has 0 (litT (numT zeroCode))) (ia_cl has (numT zeroCode) hcl_zc))
      (ia_imp has (ia_Ev has (ia_bv0 has 5 P) (ia_bv0 has 2 z))
        (ia_Ev has (ia_bv0 has 5 P) (ia_appT has (ia_appT has (ia_appT has (ia_appT has (ia_recCode has (ia_bv0 has 4 ls))
          (ia_bv0 has 3 m)) (ia_bv0 has 2 z)) (ia_bv0 has 1 s)) (ia_bv0 has 0 (litT (numT zeroCode))))))
  have h1 := BInhabT_mp hΔ (by otype) (by otype)
    (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl) (BInhabT_litT_numT_eq hΔ zeroCode)
  exact BInhabT_mp hΔ (by otype) (by otype) h1 hev

set_option maxHeartbeats 2400000 in
/-- Backward `iotaSucc` expansion in `EvT`. -/
theorem BInhabT_Ev_iotaSucc_bw {Δ P ls m z s k : VExpr}
    (hΔ : Tm env Γ Δ) (hP : Tm env Γ P) (hls : Tm env Γ ls) (hm : Tm env Γ m) (hz : Tm env Γ z) (hs : Tm env Γ s) (hk : Tm env Γ k)
    (hdP : Thm env Γ (BDeriv natT Δ P P predTyCode))
    (hdls : Thm env Γ (BDeriv natT Δ ls ls natCode)) (hdm : Thm env Γ (BDeriv natT Δ m m natCode))
    (hdz : Thm env Γ (BDeriv natT Δ z z natCode)) (hds : Thm env Γ (BDeriv natT Δ s s natCode))
    (hdk : Thm env Γ (BDeriv natT Δ k k natCode))
    (hev : Thm env Γ (BInhabT Δ (EvT P (appTT (appTT s k) (appTT (appTT (appTT (appTT (recCodeTT ls) m) z) s) k))))) :
    Thm env Γ (BInhabT Δ (EvT P (appTT (appTT (appTT (appTT (recCodeTT ls) m) z) s) (appTT (litT (numT succCode)) k)))) := by
  have hc : Thm (bounded natEnv) []
      (.forallE predTy (allN 6 (Obj.imp (EqN (.bvar 0) (numT succCode))
        (Obj.imp
          (Ev (.bvar 6) (EvalPR.appT (EvalPR.appT (.bvar 2) (.bvar 1))
            (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))))
          (Ev (.bvar 6) (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2))
            (EvalPR.appT (.bvar 0) (.bvar 1)))))))) := by
    refine Thm.predAllI (Thm.allI (Thm.allI (Thm.allI (Thm.allI (Thm.allI (Thm.allI
      (Thm.introH (EqNTy (bvN 0) (numTTy succCode)) fun hceq => ?_)))))))
    have hceq' : Thm (bounded natEnv) _ ((.bvar 1) =ₒ numT succCode) := hceq.cast (by simp only [VExpr.lift, obj_simp])
    refine (Thm.introH
      (Q := Ev (.bvar 7) (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 6)) (.bvar 5)) (.bvar 4)) (.bvar 3))
        (EvalPR.appT (.bvar 1) (.bvar 2))))
      (EvTy (bvP 7) (EvalPR.appTTy (EvalPR.appTTy (bvN 3) (bvN 2))
        (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 6)) (bvN 5)) (bvN 4)) (bvN 3)) (bvN 2)))) fun h => ?_).cast
      (by simp only [VExpr.lift, obj_simp])
    have h' : Thm (bounded natEnv) _ (Ev (.bvar 8) (EvalPR.appT (EvalPR.appT (.bvar 4) (.bvar 3))
        (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 7)) (.bvar 6)) (.bvar 5)) (.bvar 4)) (.bvar 3)))) :=
      h.cast (by simp only [VExpr.lift, obj_simp])
    have hceq2 : Thm (bounded natEnv) _ ((.bvar 2) =ₒ numT succCode) :=
      (hceq'.weak (A := Ev (.bvar 7) (EvalPR.appT (EvalPR.appT (.bvar 3) (.bvar 2))
        (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 6)) (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2))))).cast (by simp only [VExpr.lift, obj_simp])
    let Δ0 := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) h'
    let Δ1 := conj (EvalT (EvalPR.appT (EvalPR.appT (.bvar 4) (.bvar 3))
        (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 7)) (.bvar 6)) (.bvar 5)) (.bvar 4)) (.bvar 3))).lift (.bvar 0))
      (.app (VExpr.bvar 8).lift (.bvar 0)) :: nat :: Δ0
    refine (Ev.elim (bvP 8)
      (EvalPR.appTTy (EvalPR.appTTy (bvN 4) (bvN 3))
        (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 7)) (bvN 6)) (bvN 5)) (bvN 4)) (bvN 3)))
      (EvTy (bvP 8) (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 7)) (bvN 6)) (bvN 5)) (bvN 4))
        (EvalPR.appTTy (bvN 2) (bvN 3)))) h' ?_).cast
      (by simp only [VExpr.lift, obj_simp])
    have hp : Thm (bounded natEnv) Δ1 (conj (EvalT (EvalPR.appT (EvalPR.appT (.bvar 6) (.bvar 5))
        (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 9)) (.bvar 8)) (.bvar 7)) (.bvar 6)) (.bvar 5))) (.bvar 1))
        (.app (.bvar 10) (.bvar 1))) :=
      (Thm.hyp (env := bounded natEnv) (Γ := Δ1) .zero).cast (by simp only [VExpr.lift, obj_simp])
    have hceq3 : Thm (bounded natEnv) Δ1 ((.bvar 4) =ₒ numT succCode) := hceq2.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
    have hr3t : Tm (bounded natEnv) Δ1 (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 9)) (.bvar 8)) (.bvar 7)) (.bvar 6)) :=
      EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 9)) (bvN 8)) (bvN 7)) (bvN 6)
    have hskt : Tm (bounded natEnv) Δ1 (EvalPR.appT (EvalPR.appT (.bvar 6) (.bvar 5))
        (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 9)) (.bvar 8)) (.bvar 7)) (.bvar 6)) (.bvar 5))) :=
      EvalPR.appTTy (EvalPR.appTTy (bvN 6) (bvN 5)) (EvalPR.appTTy hr3t (bvN 5))
    have hev1 := Thm.conjE1 (EvalTTy hskt (bvN 1)) (.app' (bvP 10) (bvN 1) rfl) hp
    have hPv1 := Thm.conjE2 (EvalTTy hskt (bvN 1)) (.app' (bvP 10) (bvN 1) rfl) hp
    have hs_eq := rec3_s_eq (env := bounded natEnv) (Γ := Δ1) (bvN (Δ := Δ1) 9) (bvN (Δ := Δ1) 8) (bvN (Δ := Δ1) 7) (bvN (Δ := Δ1) 6)
    have hev3 : Thm (bounded natEnv) Δ1 (EvalT (EvalPR.appT (EvalPR.appT (snd (Obj.div 7 (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 9)) (.bvar 8)) (.bvar 7)) (.bvar 6)))) (.bvar 5))
        (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 9)) (.bvar 8)) (.bvar 7)) (.bvar 6)) (.bvar 5))) (.bvar 1)) := by
      refine EvalT.congr hskt (by otype) (bvN 1) (bvN 1) ?_ (Thm.refl (bvN 1)) hev1
      orw_ [hs_eq]
    have hev_app := EvalT_app_rec_succ hr3t (EvalPR.appTTy (numTTy succCode) (bvN 5)) hr3t (bvN 5) (bvN 1)
      (EvalT_rec3 (bvN 9) (bvN 8) (bvN 7) (bvN 6))
      (IsRec3T_rec3 (bvN 9) (bvN 8) (bvN 7) (bvN 6))
      (EvalT_succ_app (bvN 5)) hev3
    have hev_c := Ev_congr (bvP 10) (EvalPR.appTTy hr3t (EvalPR.appTTy (numTTy succCode) (bvN 5)))
      (EvalPR.appTTy hr3t (EvalPR.appTTy (bvN 4) (bvN 5)))
      (by orw_ [hceq3])
      (Ev.intro (bvP 10) (EvalPR.appTTy hr3t (EvalPR.appTTy (numTTy succCode) (bvN 5))) (bvN 1) hev_app hPv1)
    exact hev_c.cast (by simp only [VExpr.lift, obj_simp])
  have hc1 : Tm env Γ (litT (numT succCode)) := litTTy (numTTy succCode)
  have hcl_sc : (numT succCode).ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) (by otype : Tm _ [] (numT succCode))).1
  have has : Tms env Γ [P, ls, m, z, s, k, litT (numT succCode)] := .cons hP (.cons hls (.cons hm (.cons hz (.cons hs (.cons hk (.cons hc1 .nil))))))
  have hl := BInhabT_closed_apply (As := [predTy, nat, nat, nat, nat, nat, nat])
    (fun A hA => by rcases List.mem_cons.1 hA with rfl | hA; exact closed_predTy; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_singleton.1 hA with rfl; exact closed_nat)
    hc hΔ has rfl
    (fun i hi => by match i with | 0 => exact hdP | 1 => exact hdls | 2 => exact hdm | 3 => exact hdz | 4 => exact hds | 5 => exact hdk | 6 => exact BDeriv_litT_ty hΔ (numTTy succCode))
  have hred : Thm env Γ (instArgsT [P, ls, m, z, s, k, litT (numT succCode)] (numT (encExpr (Obj.imp (EqN (.bvar 0) (numT succCode))
      (Obj.imp
        (Ev (.bvar 6) (EvalPR.appT (EvalPR.appT (.bvar 2) (.bvar 1))
          (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))))
        (Ev (.bvar 6) (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2))
          (EvalPR.appT (.bvar 0) (.bvar 1)))))))) =ₒ
      impE (EqNT (litT (numT succCode)) (numT (encExpr (numT succCode))))
        (impE (EvT P (appTT (appTT s k) (appTT (appTT (appTT (appTT (recCodeTT ls) m) z) s) k)))
              (EvT P (appTT (appTT (appTT (appTT (recCodeTT ls) m) z) s) (appTT (litT (numT succCode)) k))))) := by
    rw [instArgsT_eq_at0]
    have hr4 := ia_appT has (ia_appT has (ia_appT has (ia_recCode has (ia_bv0 has 5 ls)) (ia_bv0 has 4 m)) (ia_bv0 has 3 z)) (ia_bv0 has 2 s)
    exact ia_imp has (ia_EqN has (ia_bv0 has 0 (litT (numT succCode))) (ia_cl has (numT succCode) hcl_sc))
      (ia_imp has (ia_Ev has (ia_bv0 has 6 P) (ia_appT has (ia_appT has (ia_bv0 has 2 s) (ia_bv0 has 1 k)) (ia_appT has hr4 (ia_bv0 has 1 k))))
        (ia_Ev has (ia_bv0 has 6 P) (ia_appT has hr4 (ia_appT has (ia_bv0 has 0 (litT (numT succCode))) (ia_bv0 has 1 k)))))
  have h1 := BInhabT_mp hΔ (by otype) (by otype)
    (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl) (BInhabT_litT_numT_eq hΔ succCode)
  exact BInhabT_mp hΔ (by otype) (by otype) h1 hev

end EvCombinators

/-! ### Part 3: Pi Introduction & Elimination for `krPiPropSmallT`, `krPiPropLargeT`, `rzPiSmallT`, `rzPiLargeT` -/

section PiCombinators
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1600000

private theorem instT_imp_Ev_Ev_rw {P1 P1' e1 e1' P2 P2' e2 e2' x k : VExpr}
    (hP1 : Tm env Γ P1) (_hP1' : Tm env Γ P1') (he1 : Tm env Γ e1) (_he1' : Tm env Γ e1')
    (hP2 : Tm env Γ P2) (_hP2' : Tm env Γ P2') (he2 : Tm env Γ e2) (_he2' : Tm env Γ e2')
    (hx : Tm env Γ x) (hk : Tm env Γ k)
    (eqP1 : Thm env Γ (instT P1 x k =ₒ P1')) (eqe1 : Thm env Γ (instT e1 x k =ₒ e1'))
    (eqP2 : Thm env Γ (instT P2 x k =ₒ P2')) (eqe2 : Thm env Γ (instT e2 x k =ₒ e2')) :
    Thm env Γ (instT (impE (EvT P1 e1) (EvT P2 e2)) x k =ₒ impE (EvT P1' e1') (EvT P2' e2')) := by
  have h1 := instT_impE (EvTTy hP1 he1) (EvTTy hP2 he2) hx hk
  have h2 := instT_EvT hP1 he1 hx hk
  have h3 := instT_EvT hP2 he2 hx hk
  orw_ [h1, h2, h3, eqP1, eqe1, eqP2, eqe2]

private theorem instT_imp_Ev_Ev_appTT_rw {P1 P1' e1 e1' P2 P2' a2 a2' b2 b2' x k : VExpr}
    (hP1 : Tm env Γ P1) (hP1' : Tm env Γ P1') (he1 : Tm env Γ e1) (he1' : Tm env Γ e1')
    (hP2 : Tm env Γ P2) (hP2' : Tm env Γ P2') (ha2 : Tm env Γ a2) (ha2' : Tm env Γ a2')
    (hb2 : Tm env Γ b2) (hb2' : Tm env Γ b2') (hx : Tm env Γ x) (hk : Tm env Γ k)
    (eqP1 : Thm env Γ (instT P1 x k =ₒ P1')) (eqe1 : Thm env Γ (instT e1 x k =ₒ e1'))
    (eqP2 : Thm env Γ (instT P2 x k =ₒ P2')) (eqa2 : Thm env Γ (instT a2 x k =ₒ a2')) (eqb2 : Thm env Γ (instT b2 x k =ₒ b2')) :
    Thm env Γ (instT (impE (EvT P1 e1) (EvT P2 (appTT a2 b2))) x k =ₒ impE (EvT P1' e1') (EvT P2' (appTT a2' b2'))) := by
  have h4 := instT_appTT ha2 hb2 hx hk
  have eqe2 : Thm env Γ (instT (appTT a2 b2) x k =ₒ appTT a2' b2') := by orw_ [h4, eqa2, eqb2]
  exact instT_imp_Ev_Ev_rw hP1 hP1' he1 he1' hP2 hP2' (appTTTy ha2 hb2) (appTTTy ha2' hb2') hx hk eqP1 eqe1 eqP2 eqe2

private theorem instT_natCode {x k : VExpr} (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT natCode x k =ₒ natCode) := by
  unfold natCode; exact instT_closed_expr nat 0 closed_nat hx hk (zero_le hk)

private theorem liftT_natCode {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m natCode k =ₒ natCode) := by
  unfold natCode; exact liftT_closed_expr nat 0 closed_nat hm hk (zero_le hk)

private theorem instT_predTyCode {x k : VExpr} (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT predTyCode x k =ₒ predTyCode) := by
  unfold predTyCode; exact instT_closed_expr predTy 0 closed_predTy hx hk (zero_le hk)

private theorem liftT_predTyCode {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m predTyCode k =ₒ predTyCode) := by
  unfold predTyCode; exact liftT_closed_expr predTy 0 closed_predTy hm hk (zero_le hk)

private theorem liftT_trueST {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m trueST k =ₒ trueST) := by
  unfold trueST; exact liftT_closed_expr trueS 0 (by simp [trueS, VExpr.ClosedN]) hm hk (zero_le hk)

private theorem liftT_trueIT {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m trueIT k =ₒ trueIT) := by
  unfold trueIT; exact liftT_closed_expr trueI 0 (by simp [trueI, VExpr.ClosedN]) hm hk (zero_le hk)

private theorem instT_trueIT {x k : VExpr} (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT trueIT x k =ₒ trueIT) := by
  unfold trueIT; exact instT_closed_expr trueI 0 (by simp [trueI, VExpr.ClosedN]) hx hk (zero_le hk)

private theorem liftT_appE {m f a k : VExpr} (hm : Tm env Γ m) (hf : Tm env Γ f) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (appE f a) k =ₒ appE (liftT m f k) (liftT m a k)) := by
  unfold appE; exact liftT_app hm hf ha hk

private theorem instT_appE {f a x k : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (appE f a) x k =ₒ appE (instT f x k) (instT a x k)) := by
  unfold appE; exact instT_app hf ha hx hk

private theorem liftT_piE {m D B k : VExpr} (hm : Tm env Γ m) (hD : Tm env Γ D) (hB : Tm env Γ B) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (piE D B) k =ₒ piE (liftT m D k) (liftT m B (S k))) := by
  unfold piE; exact liftT_forallE hm hD hB hk

private theorem liftT_sortE {m u k : VExpr} (hm : Tm env Γ m) (hu : Tm env Γ u) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (sortE u) k =ₒ sortE u) := by
  unfold sortE; exact liftT_sort hm hu hk

private theorem BDeriv_appDF_piE {g D B f1 f2 a1 a2 : VExpr}
    (hg : Tm env Γ g) (hD : Tm env Γ D) (hB : Tm env Γ B)
    (hf1 : Tm env Γ f1) (hf2 : Tm env Γ f2) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2)
    (hf : Thm env Γ (BDeriv natT g f1 f2 (piE D B)))
    (ha : Thm env Γ (BDeriv natT g a1 a2 D)) :
    Thm env Γ (BDeriv natT g (appE f1 a1) (appE f2 a2) (instT B a1 zero)) :=
  BDeriv.appDF hg hD hB hf1 hf2 ha1 ha2 hf ha

private theorem liftT1_liftT1_1 {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (liftT (lit 1) (liftT (lit 1) e (lit 1)) (lit 1) =ₒ liftT (lit 2) e (lit 1)) :=
  liftT_liftT_absorb (litTy 1) he (litTy 1) (litTy 1) (le_refl (litTy 1)) (le_add_right (litTy 1) (litTy 1))

private theorem liftT1_liftT2_1 {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (liftT (lit 1) (liftT (lit 2) e (lit 1)) (lit 1) =ₒ liftT (lit 3) e (lit 1)) :=
  liftT_liftT_absorb (litTy 2) he (litTy 1) (litTy 1) (le_refl (litTy 1)) (le_add_right (litTy 1) (litTy 2))

private theorem liftT1_liftT3_1 {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (liftT (lit 1) (liftT (lit 3) e (lit 1)) (lit 1) =ₒ liftT (lit 4) e (lit 1)) :=
  liftT_liftT_absorb (litTy 3) he (litTy 1) (litTy 1) (le_refl (litTy 1)) (le_add_right (litTy 1) (litTy 3))

private theorem liftT3_krPiPropSmallT {kD kB : VExpr} (hkD : Tm env Γ kD) (hkB : Tm env Γ kB) :
    Thm env Γ (liftT (lit 3) (krPiPropSmallT kD kB) zero =ₒ
      krPiPropSmallT (liftT (lit 3) kD zero) (liftT (lit 3) kB (lit 1))) := by
  have h1 := liftT1_krPiPropSmallT hkD hkB Obj.zeroTy
  rw [show S zero = lit 1 from rfl] at h1
  have h2 := liftT1_krPiPropSmallT (liftTTy (litTy 1) hkD Obj.zeroTy) (liftTTy (litTy 1) hkB (litTy 1)) Obj.zeroTy
  rw [show S zero = lit 1 from rfl] at h2
  have h3 := liftT1_krPiPropSmallT (liftTTy (litTy 2) hkD Obj.zeroTy) (liftTTy (litTy 2) hkB (litTy 1)) Obj.zeroTy
  rw [show S zero = lit 1 from rfl] at h3
  orw_ [← lift3_eq_lift12 (krPiPropSmallTTy hkD hkB), ← lift2_eq_lift11 (krPiPropSmallTTy hkD hkB),
    h1, h2, lift2_eq_lift11 hkD, liftT1_liftT1_1 hkB, h3, lift3_eq_lift12 hkD, liftT1_liftT2_1 hkB]

private theorem liftT3_krPiPropLargeT {kD rD kB : VExpr} (hkD : Tm env Γ kD) (hrD : Tm env Γ rD) (hkB : Tm env Γ kB) :
    Thm env Γ (liftT (lit 3) (krPiPropLargeT kD rD kB) zero =ₒ
      krPiPropLargeT (liftT (lit 3) kD zero) (liftT (lit 3) rD zero) (liftT (lit 3) kB (lit 1))) := by
  have h1 := liftT1_krPiPropLargeT hkD hrD hkB Obj.zeroTy
  rw [show S zero = lit 1 from rfl] at h1
  have h2 := liftT1_krPiPropLargeT (liftTTy (litTy 1) hkD Obj.zeroTy) (liftTTy (litTy 1) hrD Obj.zeroTy) (liftTTy (litTy 1) hkB (litTy 1)) Obj.zeroTy
  rw [show S zero = lit 1 from rfl] at h2
  have h3 := liftT1_krPiPropLargeT (liftTTy (litTy 2) hkD Obj.zeroTy) (liftTTy (litTy 2) hrD Obj.zeroTy) (liftTTy (litTy 2) hkB (litTy 1)) Obj.zeroTy
  rw [show S zero = lit 1 from rfl] at h3
  orw_ [← lift3_eq_lift12 (krPiPropLargeTTy hkD hrD hkB), ← lift2_eq_lift11 (krPiPropLargeTTy hkD hrD hkB),
    h1, h2, lift2_eq_lift11 hkD, lift2_eq_lift11 hrD, liftT1_liftT1_1 hkB,
    h3, lift3_eq_lift12 hkD, lift3_eq_lift12 hrD, liftT1_liftT2_1 hkB]

private theorem insCtxT_cons_lit1 {a b g : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hg : Tm env Γ g) :
    Thm env Γ (insCtxT a (S (pair b g)) (lit 1) =ₒ S (pair (liftT (lit 1) b zero) (S (pair a g)))) := by
  have h := insCtxT_cons_succ ha hb hg Obj.zeroTy
  rw [show S zero = lit 1 from rfl] at h
  orw_ [h, insCtxT_zero ha hg]

private theorem lookT_cons_lit1 {a g r : VExpr} (ha : Tm env Γ a) (hg : Tm env Γ g) (hr : Tm env Γ r)
    (h0 : Thm env Γ (lookT g zero =ₒ S r)) :
    Thm env Γ (lookT (S (pair a g)) (lit 1) =ₒ S (liftT (lit 1) r zero)) := by
  have h := lookT_cons_succ_succ ha hg Obj.zeroTy hr h0
  rw [show S zero = lit 1 from rfl] at h; exact h

private theorem lookT_cons_lit2 {a g r : VExpr} (ha : Tm env Γ a) (hg : Tm env Γ g) (hr : Tm env Γ r)
    (h1 : Thm env Γ (lookT g (lit 1) =ₒ S r)) :
    Thm env Γ (lookT (S (pair a g)) (lit 2) =ₒ S (liftT (lit 1) r zero)) := by
  have h := lookT_cons_succ_succ ha hg (litTy 1) hr h1
  rw [show S (lit 1) = lit 2 from rfl] at h; exact h

private theorem lookT_cons_lit3 {a g r : VExpr} (ha : Tm env Γ a) (hg : Tm env Γ g) (hr : Tm env Γ r)
    (h2 : Thm env Γ (lookT g (lit 2) =ₒ S r)) :
    Thm env Γ (lookT (S (pair a g)) (lit 3) =ₒ S (liftT (lit 1) r zero)) := by
  have h := lookT_cons_succ_succ ha hg (litTy 2) hr h2
  rw [show S (lit 2) = lit 3 from rfl] at h; exact h

private theorem liftT3_instT0 {e a : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a) :
    Thm env Γ (liftT (lit 3) (instT e a zero) zero =ₒ instT (liftT (lit 3) e (lit 1)) (liftT (lit 3) a zero) zero) := by
  have h1 : Thm env Γ (liftT (lit 1) (instT e a zero) zero =ₒ instT (liftT (lit 1) e (lit 1)) (liftT (lit 1) a zero) zero) := by
    have h := liftT_instT he ha Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy)
    rw [show S zero = lit 1 from rfl] at h
    orw_ [sub_zero Obj.zeroTy] at h; exact h
  have h2 : Thm env Γ (liftT (lit 2) (instT e a zero) zero =ₒ instT (liftT (lit 2) e (lit 1)) (liftT (lit 2) a zero) zero) := by
    have h := liftT_instT (liftTTy (litTy 1) he (litTy 1)) (liftTTy (litTy 1) ha Obj.zeroTy) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy)
    rw [show S zero = lit 1 from rfl] at h
    orw_ [sub_zero Obj.zeroTy, liftT1_liftT1_1 he, lift2_eq_lift11 ha] at h
    orw_ [← lift2_eq_lift11 (by otype : Tm env Γ (instT e a zero)), h1, h]
  have h3 : Thm env Γ (liftT (lit 3) (instT e a zero) zero =ₒ instT (liftT (lit 3) e (lit 1)) (liftT (lit 3) a zero) zero) := by
    have h := liftT_instT (liftTTy (litTy 2) he (litTy 1)) (liftTTy (litTy 2) ha Obj.zeroTy) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy)
    rw [show S zero = lit 1 from rfl] at h
    orw_ [sub_zero Obj.zeroTy, liftT1_liftT2_1 he, lift3_eq_lift12 ha] at h
    orw_ [← lift3_eq_lift12 (by otype : Tm env Γ (instT e a zero)), h2, h]
  exact h3

private theorem instT_liftT3_trueIT {kB : VExpr} (hkB : Tm env Γ kB) :
    Thm env Γ (instT (liftT (lit 3) kB (lit 1)) trueIT zero =ₒ liftT (lit 3) (instT kB trueIT zero) zero) := by
  have h := liftT3_instT0 hkB trueITTy
  orw_ [liftT_trueIT (litTy 3) Obj.zeroTy] at h
  exact osymm h

private theorem liftT_piE_pred {m D : VExpr} (hm : Tm env Γ m) (hD : Tm env Γ D) :
    Thm env Γ (liftT m (piE D predTyCode) zero =ₒ piE (liftT m D zero) predTyCode) := by
  have h := liftT_piE hm hD predTyCodeTy Obj.zeroTy
  rw [show S zero = lit 1 from rfl] at h
  orw_ [h, liftT_predTyCode hm (litTy 1)]

private theorem liftT_piE_pred_11 {D : VExpr} (hD : Tm env Γ D) :
    Thm env Γ (liftT (lit 1) (piE (liftT (lit 1) D zero) predTyCode) zero =ₒ piE (liftT (lit 2) D zero) predTyCode) := by
  orw_ [liftT_piE_pred (litTy 1) (liftTTy (litTy 1) hD Obj.zeroTy), lift2_eq_lift11 hD]

private theorem liftT_piE_pred_12 {D : VExpr} (hD : Tm env Γ D) :
    Thm env Γ (liftT (lit 1) (piE (liftT (lit 2) D zero) predTyCode) zero =ₒ piE (liftT (lit 3) D zero) predTyCode) := by
  orw_ [liftT_piE_pred (litTy 1) (liftTTy (litTy 2) hD Obj.zeroTy), lift3_eq_lift12 hD]

private theorem liftT_piE_pred_13 {D : VExpr} (hD : Tm env Γ D) :
    Thm env Γ (liftT (lit 1) (piE (liftT (lit 3) D zero) predTyCode) zero =ₒ piE (liftT (lit 4) D zero) predTyCode) := by
  orw_ [liftT_piE_pred (litTy 1) (liftTTy (litTy 3) hD Obj.zeroTy), lift4_eq_lift13 hD]

private theorem beta_krPiPropSmallT {Δ kD kB v : VExpr}
    (hΔ : Tm env Γ Δ) (hkD : Tm env Γ kD) (hkB : Tm env Γ kB) (hv : Tm env Γ v)
    (hdD : Thm env Γ (BDeriv natT Δ kD kD predTyCode))
    (hdB : Thm env Γ (BDeriv natT (S (pair trueST Δ)) kB kB predTyCode))
    (hdv : Thm env Γ (BDeriv natT Δ v v natCode)) :
    Thm env Γ (BDeriv natT Δ
      (appE (krPiPropSmallT kD kB) v)
      (allE (impE (EvT (liftT (lit 1) kD zero) (bvarE zero))
        (EvT (liftT (lit 1) (instT kB trueIT zero) zero) (appTT (liftT (lit 1) v zero) (bvarE zero)))))
      (lit 1)) := by
  have hBinst : Thm env Γ (BDeriv natT Δ (instT kB trueIT zero) (instT kB trueIT zero) predTyCode) := by
    have h0 := BDeriv.inst0 natT_consts_closed natT_rules_closed hΔ trueSTTy hkB hkB predTyCodeTy trueITTy hdB (BDeriv_trueI_ty hΔ)
    exact bcongr_ty (instT_closed_expr predTy 0 closed_predTy trueITTy Obj.zeroTy (zero_le Obj.zeroTy)) h0
  let g1 := S (pair natCode Δ)
  let g2 := S (pair natCode g1)
  have hdD2 : Thm env Γ (BDeriv natT g2 (liftT (lit 2) kD zero) (liftT (lit 2) kD zero) predTyCode) := by
    have w1 := bcongr_ty lift1_predTyCode (bweak1_cons natCode hΔ natCodeTy hkD hkD predTyCodeTy hdD)
    have w2 := bcongr_ty lift1_predTyCode (bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) predTyCodeTy w1)
    exact bcongr (Thm.refl (by otype)) (lift2_eq_lift11 hkD) (lift2_eq_lift11 hkD) (Thm.refl predTyCodeTy) w2
  have hdB2 : Thm env Γ (BDeriv natT g2 (liftT (lit 2) (instT kB trueIT zero) zero) (liftT (lit 2) (instT kB trueIT zero) zero) predTyCode) := by
    have w1 := bcongr_ty lift1_predTyCode (bweak1_cons natCode hΔ natCodeTy (by otype) (by otype) predTyCodeTy hBinst)
    have w2 := bcongr_ty lift1_predTyCode (bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) predTyCodeTy w1)
    exact bcongr (Thm.refl (by otype)) (lift2_eq_lift11 (by otype)) (lift2_eq_lift11 (by otype)) (Thm.refl predTyCodeTy) w2
  have hEv1 := BDeriv_EvT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hdD2 (bvar_nat0 g1 (by otype))
  have hEv2 := BDeriv_EvT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hdB2
    (BDeriv_appTT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) (bvar_nat1 Δ natCode hΔ natCodeTy) (bvar_nat0 g1 (by otype)))
  have hEv2w := bcongr_ty lift1_lit1 (bweak1_cons (EvT (liftT (lit 2) kD zero) (bvarE zero)) (by otype) (by otype) (by otype) (by otype) (litTy 1) hEv2)
  have himp := BDeriv_pi_prop (by otype) (by otype) (by otype) (by otype) (by otype) Obj.zeroTy le1T_zero
    (bcongr_ty (osymm tag7_1_zero) hEv1) hEv2w
  have hall := BDeriv_pi_prop (by otype) natCodeTy natCodeTy (by otype) (by otype) lvl1CodeTy
    le1T_lvl1 (BDeriv_natCode_ty (by otype)) himp
  have hb := BDeriv.beta hΔ natCodeTy (by otype) (litTy 1) hv hall hdv
  have hrhs : Thm env Γ (instT (allE (impE (EvT (liftT (lit 2) kD zero) (bvarE zero))
      (EvT (liftT (lit 2) (instT kB trueIT zero) zero) (appTT (bvarE (lit 1)) (bvarE zero))))) v zero =ₒ
      allE (impE (EvT (liftT (lit 1) kD zero) (bvarE zero))
        (EvT (liftT (lit 1) (instT kB trueIT zero) zero) (appTT (liftT (lit 1) v zero) (bvarE zero))))) := by
    unfold allE
    have hpi := instT_piE natCodeTy (by otype : Tm env Γ (impE (EvT (liftT (lit 2) kD zero) (bvarE zero))
      (EvT (liftT (lit 2) (instT kB trueIT zero) zero) (appTT (bvarE (lit 1)) (bvarE zero))))) hv Obj.zeroTy
    rw [show S zero = lit 1 from rfl] at hpi
    orw_ [hpi, instT_natCode hv Obj.zeroTy,
      instT_impE, instT_EvT, instT_EvT, instT_appTT,
      hL2_ hkD hv, hL2_ (by otype) hv, instT_bvarE_eq hv (litTy 1),
      instT_bvarE_lt Obj.zeroTy hv (litTy 1) (zero_lt_succ Obj.zeroTy)]
  have hty : Thm env Γ (instT (lit 1) v zero =ₒ lit 1) := by
    orw_ [← tag7_1_zero, instT_sort Obj.zeroTy hv Obj.zeroTy, tag7_1_zero]
  exact bcongr (Thm.refl hΔ) (Thm.refl (by otype)) hrhs hty hb

/-- Elimination for `krPiPropSmallT`: `EvT (krPiPropSmallT kD kB) f → EvT kD a → EvT (instT kB trueIT 0) (appTT f a)`. -/
theorem BInhabT_Ev_krPiPropSmallT_elim {Δ kD kB f a : VExpr}
    (hΔ : Tm env Γ Δ) (hkD : Tm env Γ kD) (hkB : Tm env Γ kB) (hf : Tm env Γ f) (ha : Tm env Γ a)
    (hdD : Thm env Γ (BDeriv natT Δ kD kD predTyCode))
    (hdB : Thm env Γ (BDeriv natT (S (pair trueST Δ)) kB kB predTyCode))
    (hdf : Thm env Γ (BDeriv natT Δ f f natCode)) (hda : Thm env Γ (BDeriv natT Δ a a natCode))
    (hevF : Thm env Γ (BInhabT Δ (EvT (krPiPropSmallT kD kB) f)))
    (hevA : Thm env Γ (BInhabT Δ (EvT kD a))) :
    Thm env Γ (BInhabT Δ (EvT (instT kB trueIT zero) (appTT f a))) := by
  have hdK := BDeriv_krPiPropSmallT_defeq hΔ hkD hkD hkB hkB hdD hdB
  have hBinst : Thm env Γ (BDeriv natT Δ (instT kB trueIT zero) (instT kB trueIT zero) predTyCode) := by
    have h0 := BDeriv.inst0 natT_consts_closed natT_rules_closed hΔ trueSTTy hkB hkB predTyCodeTy trueITTy hdB (BDeriv_trueI_ty hΔ)
    exact bcongr_ty (instT_closed_expr predTy 0 closed_predTy trueITTy Obj.zeroTy (zero_le Obj.zeroTy)) h0
  have hdQ := BDeriv_EvT_defeq hΔ (by otype) (by otype) (by otype) (by otype) hBinst (BDeriv_appTT_defeq hΔ hf hf ha ha hdf hda)
  refine BInhabT_Ev_elim hΔ (by otype) hf (by otype) hdK hdf hdQ hevF ?_
  -- In Δ3 = (appE (liftT 2 (krPiPropSmallT kD kB) 0) (bvarE 1)) :: (EvalTT (liftT 1 f 0) (bvarE 0)) :: natCode :: Δ:
  let Δ1 := S (pair natCode Δ)
  let Δ2 := S (pair (EvalTT (liftT (lit 1) f zero) (bvarE zero)) Δ1)
  let Δ3 := S (pair (appE (liftT (lit 2) (krPiPropSmallT kD kB) zero) (bvarE (lit 1))) Δ2)
  have hwkN : ∀ {x : VExpr} (hx : Tm env Γ x), Thm env Γ (BDeriv natT Δ x x natCode) →
      Thm env Γ (BDeriv natT Δ3 (liftT (lit 3) x zero) (liftT (lit 3) x zero) natCode) := fun hx hd => by
    have w1 := bcongr_ty lift1_natCode (bweak1_cons natCode hΔ natCodeTy hx hx natCodeTy hd)
    have w2 := bcongr_ty lift1_natCode (bweak1_cons (EvalTT (liftT (lit 1) f zero) (bvarE zero)) (by otype) (by otype) (by otype) (by otype) natCodeTy w1)
    have w2' := bcongr (Thm.refl (by otype)) (lift2_eq_lift11 hx) (lift2_eq_lift11 hx) (Thm.refl natCodeTy) w2
    have w3 := bcongr_ty lift1_natCode (bweak1_cons (appE (liftT (lit 2) (krPiPropSmallT kD kB) zero) (bvarE (lit 1))) (by otype) (by otype) (by otype) (by otype) natCodeTy w2')
    exact bcongr (Thm.refl (by otype)) (lift3_eq_lift12 hx) (lift3_eq_lift12 hx) (Thm.refl natCodeTy) w3
  have hwkP : ∀ {x : VExpr} (hx : Tm env Γ x), Thm env Γ (BDeriv natT Δ x x predTyCode) →
      Thm env Γ (BDeriv natT Δ3 (liftT (lit 3) x zero) (liftT (lit 3) x zero) predTyCode) := fun hx hd => by
    have w1 := bcongr_ty lift1_predTyCode (bweak1_cons natCode hΔ natCodeTy hx hx predTyCodeTy hd)
    have w2 := bcongr_ty lift1_predTyCode (bweak1_cons (EvalTT (liftT (lit 1) f zero) (bvarE zero)) (by otype) (by otype) (by otype) (by otype) predTyCodeTy w1)
    have w2' := bcongr (Thm.refl (by otype)) (lift2_eq_lift11 hx) (lift2_eq_lift11 hx) (Thm.refl predTyCodeTy) w2
    have w3 := bcongr_ty lift1_predTyCode (bweak1_cons (appE (liftT (lit 2) (krPiPropSmallT kD kB) zero) (bvarE (lit 1))) (by otype) (by otype) (by otype) (by otype) predTyCodeTy w2')
    exact bcongr (Thm.refl (by otype)) (lift3_eq_lift12 hx) (lift3_eq_lift12 hx) (Thm.refl predTyCodeTy) w3
  have hwkB : Thm env Γ (BDeriv natT (S (pair trueST Δ3)) (liftT (lit 3) kB (lit 1)) (liftT (lit 3) kB (lit 1)) predTyCode) := by
    have h1 := bweak1 natCodeTy (litTy 1) hdB
    have hins1 : Thm env Γ (insCtxT natCode (S (pair trueST Δ)) (lit 1) =ₒ S (pair trueST Δ1)) := by
      dsimp only [Δ1]; orw_ [insCtxT_cons_lit1 natCodeTy trueSTTy hΔ, liftT_trueST (litTy 1) Obj.zeroTy]
    have h1' := by refine bcongr hins1 (Thm.refl ?_) (Thm.refl ?_) (liftT_predTyCode (litTy 1) (litTy 1)) h1; all_goals otype
    have h2 := bweak1 (by otype : Tm env Γ (EvalTT (liftT (lit 1) f zero) (bvarE zero))) (litTy 1) h1'
    have hins2 : Thm env Γ (insCtxT (EvalTT (liftT (lit 1) f zero) (bvarE zero)) (S (pair trueST Δ1)) (lit 1) =ₒ S (pair trueST Δ2)) := by
      dsimp only [Δ2]
      orw_ [insCtxT_cons_lit1 (EvalTTTy (liftTTy (litTy 1) hf Obj.zeroTy) (bvarETy Obj.zeroTy)) trueSTTy (by otype : Tm env Γ Δ1), liftT_trueST (litTy 1) Obj.zeroTy]
    have h2' := by
      refine bcongr hins2 (liftT1_liftT1_1 hkB) (liftT1_liftT1_1 hkB) (liftT_predTyCode (litTy 1) (litTy 1)) h2
    have h3 := bweak1 (by otype : Tm env Γ (appE (liftT (lit 2) (krPiPropSmallT kD kB) zero) (bvarE (lit 1)))) (litTy 1) h2'
    have hins3 : Thm env Γ (insCtxT (appE (liftT (lit 2) (krPiPropSmallT kD kB) zero) (bvarE (lit 1))) (S (pair trueST Δ2)) (lit 1) =ₒ S (pair trueST Δ3)) := by
      dsimp only [Δ3]
      orw_ [insCtxT_cons_lit1 (appETy (liftTTy (litTy 2) (krPiPropSmallTTy hkD hkB) Obj.zeroTy) (bvarETy (litTy 1))) trueSTTy (by otype : Tm env Γ Δ2), liftT_trueST (litTy 1) Obj.zeroTy]
    exact bcongr hins3 (liftT1_liftT2_1 hkB) (liftT1_liftT2_1 hkB) (liftT_predTyCode (litTy 1) (litTy 1)) h3
  -- Unpack `bvar_hyp0_` = `appE (krPiPropSmallT kD3 kB3) (bvarE 2)`:
  have hhyp0 := bvar_hyp0_ (by otype : Tm env Γ Δ2) (by otype : Tm env Γ (appE (liftT (lit 2) (krPiPropSmallT kD kB) zero) (bvarE (lit 1))))
  have hlift_K : Thm env Γ (liftT (lit 1) (appE (liftT (lit 2) (krPiPropSmallT kD kB) zero) (bvarE (lit 1))) zero =ₒ
      appE (krPiPropSmallT (liftT (lit 3) kD zero) (liftT (lit 3) kB (lit 1))) (bvarE (lit 2))) := by
    orw_ [liftT_appE (litTy 1) (by otype) (by otype) Obj.zeroTy, lift3_eq_lift12 (by otype),
      liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1,
      liftT3_krPiPropSmallT hkD hkB]
  have hΔ3 : Tm env Γ Δ3 := by otype
  have hPv := BInhabT_congr hΔ3 hΔ3 (by otype) (by otype) (Thm.refl hΔ3) hlift_K hhyp0
  have hbeta := beta_krPiPropSmallT hΔ3 (by otype) (by otype) (bvarETy (litTy 2)) (hwkP hkD hdD) hwkB
    (bvar_nat2 Δ (appE (liftT (lit 2) (krPiPropSmallT kD kB) zero) (bvarE (lit 1))) (EvalTT (liftT (lit 1) f zero) (bvarE zero)) hΔ (by otype) (by otype))
  have hall := BInhabT_defeq hΔ3 Obj.zeroTy (by otype) (by otype) (bcongr_ty (osymm tag7_1_zero) hbeta) hPv
  have happ := BInhabT_app hΔ3 natCodeTy (by otype) (by otype : Tm env Γ (liftT (lit 3) a zero)) hall (hwkN ha hda)
  have hinst_imp : Thm env Γ (instT (impE (EvT (liftT (lit 1) (liftT (lit 3) kD zero) zero) (bvarE zero))
      (EvT (liftT (lit 1) (instT (liftT (lit 3) kB (lit 1)) trueIT zero) zero) (appTT (liftT (lit 1) (bvarE (lit 2)) zero) (bvarE zero))))
      (liftT (lit 3) a zero) zero =ₒ
      impE (EvT (liftT (lit 3) kD zero) (liftT (lit 3) a zero))
        (EvT (liftT (lit 3) (instT kB trueIT zero) zero) (appTT (bvarE (lit 2)) (liftT (lit 3) a zero)))) := by
    exact instT_imp_Ev_Ev_appTT_rw (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) Obj.zeroTy
      (instT_liftT_self (by otype) (by otype) Obj.zeroTy)
      (by orw_ [instT_bvarE_eq (by otype) Obj.zeroTy, liftT_zero_n (by otype) Obj.zeroTy])
      (by orw_ [instT_liftT_self (by otype) (by otype) Obj.zeroTy, instT_liftT3_trueIT hkB])
      (instT_liftT_self (by otype) (by otype) Obj.zeroTy)
      (by orw_ [instT_bvarE_eq (by otype) Obj.zeroTy, liftT_zero_n (by otype) Obj.zeroTy])
  have himp := BInhabT_congr hΔ3 hΔ3 (by otype) (by otype) (Thm.refl hΔ3) hinst_imp happ
  have hevA3 := BInhabT_congr hΔ3 hΔ3 (by otype) (by otype) (Thm.refl hΔ3) (liftT_EvT (litTy 3) hkD ha Obj.zeroTy)
    (BInhabT_weak3_cons hΔ natCodeTy (by otype) (by otype) (by otype) hevA)
  have hev_va := BInhabT_mp hΔ3 (by otype) (by otype) himp hevA3
  have heval_fv : Thm env Γ (BInhabT Δ3 (EvalTT (liftT (lit 3) f zero) (bvarE (lit 2)))) := by
    refine BInhabT_congr hΔ3 hΔ3 (by otype) (by otype) (Thm.refl hΔ3)
      (by have h21 : Thm env Γ (liftT (lit 2) (liftT (lit 1) f zero) zero =ₒ liftT (lit 3) f zero) := by
            orw_ [← lift2_eq_lift11 (by otype), lift2_eq_lift11 hf, lift3_eq_lift12 hf]
          orw_ [liftT_EvalTT (litTy 2) (by otype) (by otype) Obj.zeroTy, h21,
            liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)])
      (bvar_hyp1_ (by otype : Tm env Γ Δ1) (by otype : Tm env Γ (EvalTT (liftT (lit 1) f zero) (bvarE zero))) (by otype))
  have hev_fa : Thm env Γ (BInhabT Δ3 (EvT (liftT (lit 3) (instT kB trueIT zero) zero) (appTT (liftT (lit 3) f zero) (liftT (lit 3) a zero)))) := by
    refine BInhabT_Ev_app_left hΔ3 (by otype) (by otype) (bvarETy (litTy 2)) (by otype) (hwkP (by otype) hBinst) (hwkN hf hdf)
      (bvar_nat2 Δ (appE (liftT (lit 2) (krPiPropSmallT kD kB) zero) (bvarE (lit 1))) (EvalTT (liftT (lit 1) f zero) (bvarE zero)) hΔ (by otype) (by otype))
      (hwkN ha hda) heval_fv hev_va
  exact BInhabT_congr (by otype) (by otype) (by otype) (by otype) (Thm.refl (by otype))
    (osymm (by orw_ [liftT_EvT (litTy 3) (by otype) (by otype) Obj.zeroTy, liftT_appTT (litTy 3) hf ha Obj.zeroTy])) hev_fa

/-- Introduction for `krPiPropSmallT`: from `EvalTT f f` and body realizability, conclude `EvT (krPiPropSmallT kD kB) f`. -/
theorem BInhabT_Ev_krPiPropSmallT_intro {Δ kD kB f : VExpr}
    (hΔ : Tm env Γ Δ) (hkD : Tm env Γ kD) (hkB : Tm env Γ kB) (hf : Tm env Γ f)
    (hdD : Thm env Γ (BDeriv natT Δ kD kD predTyCode))
    (hdB : Thm env Γ (BDeriv natT (S (pair trueST Δ)) kB kB predTyCode))
    (hdf : Thm env Γ (BDeriv natT Δ f f natCode))
    (hval : Thm env Γ (BInhabT Δ (EvalTT f f)))
    (hbody : Thm env Γ (BInhabT
      (S (pair (EvT (liftT (lit 1) kD zero) (bvarE zero)) (S (pair natCode Δ))))
      (EvT (liftT (lit 2) (instT kB trueIT zero) zero) (appTT (liftT (lit 2) f zero) (bvarE (lit 1)))))) :
    Thm env Γ (BInhabT Δ (EvT (krPiPropSmallT kD kB) f)) := by
  have hdK := BDeriv_krPiPropSmallT_defeq hΔ hkD hkD hkB hkB hdD hdB
  have hEvD_ty : Thm env Γ (BDeriv natT (S (pair natCode Δ)) (EvT (liftT (lit 1) kD zero) (bvarE zero)) (EvT (liftT (lit 1) kD zero) (bvarE zero)) (lit 1)) :=
    BDeriv_EvT_defeq (by otype) (by otype) (by otype) (by otype) (by otype)
      (bcongr_ty lift1_predTyCode (bweak1_cons natCode hΔ natCodeTy hkD hkD predTyCodeTy hdD)) (bvar_nat0 Δ hΔ)
  have hlift_b : Thm env Γ (liftT (lit 1) (EvT (liftT (lit 1) (instT kB trueIT zero) zero) (appTT (liftT (lit 1) f zero) (bvarE zero))) zero =ₒ
      EvT (liftT (lit 2) (instT kB trueIT zero) zero) (appTT (liftT (lit 2) f zero) (bvarE (lit 1)))) := by
    orw_ [liftT_EvT (litTy 1) (by otype) (by otype) Obj.zeroTy, liftT_appTT (litTy 1) (by otype) (by otype) Obj.zeroTy,
      lift2_eq_lift11 (by otype), lift2_eq_lift11 hf,
      liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
  have hbody' := by refine BInhabT_congr ?_ ?_ ?_ ?_ (Thm.refl ?_) (osymm hlift_b) hbody; all_goals otype
  have himp := by refine BInhabT_imp_intro ?_ ?_ ?_ hEvD_ty hbody'; all_goals otype
  have hall := by refine BInhabT_all_intro hΔ ?_ himp; all_goals otype
  have hbeta := BDeriv.symm hΔ (by otype) (by otype) (litTy 1) (beta_krPiPropSmallT hΔ hkD hkB hf hdD hdB hdf)
  have hPf := by refine BInhabT_defeq hΔ Obj.zeroTy ?_ ?_ (bcongr_ty (osymm tag7_1_zero) hbeta) hall; all_goals otype
  exact BInhabT_Ev_intro hΔ (by otype) hf hf hdK hdf hdf hval hPf

/-- Beta-reduction of `appE (krPiPropLargeT kD rD kB) f`. -/
private theorem beta_krPiPropLargeT {Δ kD rD kB uD f : VExpr}
    (hΔ : Tm env Γ Δ) (hkD : Tm env Γ kD) (hrD : Tm env Γ rD) (hkB : Tm env Γ kB) (huD : Tm env Γ uD) (hf : Tm env Γ f)
    (hluD : Thm env Γ (le1T uD =ₒ zero))
    (hdD : Thm env Γ (BDeriv natT Δ kD kD (sortE uD)))
    (hdrD : Thm env Γ (BDeriv natT Δ rD rD (piE kD predTyCode)))
    (hdB : Thm env Γ (BDeriv natT (S (pair kD Δ)) kB kB predTyCode))
    (hdf : Thm env Γ (BDeriv natT Δ f f natCode)) :
    Thm env Γ (BDeriv natT Δ
      (appE (krPiPropLargeT kD rD kB) f)
      (piE kD (allE (impE
        (EvT (appE (liftT (lit 2) rD zero) (bvarE (lit 1))) (bvarE zero))
        (EvT (liftT (lit 1) kB zero) (appTT (liftT (lit 2) f zero) (bvarE zero))))))
      (lit 1)) := by
  let g1 := S (pair natCode Δ)
  let g2 := S (pair (liftT (lit 1) kD zero) g1)
  let g3 := S (pair natCode g2)
  have hg1 : Tm env Γ g1 := by otype
  have hg2 : Tm env Γ g2 := by otype
  have hg3 : Tm env Γ g3 := by otype
  have hdD1 := bcongr_ty (liftT_sortE (litTy 1) huD Obj.zeroTy) (bweak1_cons natCode hΔ natCodeTy hkD hkD (by otype) hdD)
  have hdrD3 : Thm env Γ (BDeriv natT g3 (liftT (lit 3) rD zero) (liftT (lit 3) rD zero) (piE (liftT (lit 3) kD zero) predTyCode)) := by
    have w1 := bcongr_ty (liftT_piE_pred (litTy 1) hkD) (bweak1_cons natCode hΔ natCodeTy hrD hrD (by otype) hdrD)
    have w2 := bcongr_ty (liftT_piE_pred_11 hkD) (bweak1_cons (liftT (lit 1) kD zero) hg1 (by otype) (by otype) (by otype) (by otype) w1)
    have w2' := bcongr (Thm.refl hg2) (lift2_eq_lift11 hrD) (lift2_eq_lift11 hrD) (Thm.refl (by otype)) w2
    have w3 := bcongr_ty (liftT_piE_pred_12 hkD) (bweak1_cons natCode hg2 natCodeTy (by otype) (by otype) (by otype) w2')
    exact bcongr (Thm.refl hg3) (lift3_eq_lift12 hrD) (lift3_eq_lift12 hrD) (Thm.refl (by otype)) w3
  have hbx1 : Thm env Γ (BDeriv natT g3 (bvarE (lit 1)) (bvarE (lit 1)) (liftT (lit 3) kD zero)) := by
    have hlk0 : Thm env Γ (lookT g2 zero =ₒ S (liftT (lit 2) kD zero)) := by
      dsimp only [g2]; orw_ [lookT_cons_zero (liftTTy (litTy 1) hkD Obj.zeroTy) hg1, lift2_eq_lift11 hkD]
    have hlk1 : Thm env Γ (lookT g3 (lit 1) =ₒ S (liftT (lit 3) kD zero)) := by
      dsimp only [g3]; orw_ [lookT_cons_lit1 natCodeTy hg2 (liftTTy (litTy 2) hkD Obj.zeroTy) hlk0, lift3_eq_lift12 hkD]
    exact bbvar hlk1
  have hrapp0 := BDeriv_appDF_piE hg3 (by otype : Tm env Γ (liftT (lit 3) kD zero)) predTyCodeTy
    (by otype : Tm env Γ (liftT (lit 3) rD zero)) (by otype : Tm env Γ (liftT (lit 3) rD zero))
    (bvarETy (litTy 1)) (bvarETy (litTy 1)) hdrD3 hbx1
  have hrapp := bcongr_ty (instT_predTyCode (bvarETy (litTy 1)) Obj.zeroTy) hrapp0
  have hEv1 := BDeriv_EvT_defeq hg3 (by otype) (by otype) (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) hrapp (bvar_nat0 g2 hg2)
  have hB_g2 := bweak1 natCodeTy (litTy 1) hdB
  have hins : Thm env Γ (insCtxT natCode (S (pair kD Δ)) (lit 1) =ₒ g2) := by
    dsimp only [g2, g1]; exact insCtxT_cons_lit1 natCodeTy hkD hΔ
  have hB_g2' := bcongr hins (Thm.refl (by otype)) (Thm.refl (by otype)) (liftT_predTyCode (litTy 1) (litTy 1)) hB_g2
  have hB_g3 := bcongr_ty lift1_predTyCode (bweak1_cons natCode hg2 natCodeTy (by otype) (by otype) predTyCodeTy hB_g2')
  have hEv2 := BDeriv_EvT_defeq hg3 (by otype) (by otype) (by otype) (by otype) hB_g3
    (BDeriv_appTT_defeq hg3 (by otype) (by otype) (by otype) (by otype) (bvar_nat2 Δ natCode (liftT (lit 1) kD zero) hΔ natCodeTy (by otype)) (bvar_nat0 g2 hg2))
  have hEv2w := bcongr_ty lift1_lit1 (bweak1_cons (EvT (appE (liftT (lit 3) rD zero) (bvarE (lit 1))) (bvarE zero)) hg3 (by otype) (by otype) (by otype) (litTy 1) hEv2)
  have himp' := BDeriv_pi_prop hg3 (by otype) (by otype) (by otype) (by otype) Obj.zeroTy le1T_zero (bcongr_ty (osymm tag7_1_zero) hEv1) hEv2w
  have hall' := BDeriv_pi_prop hg2 natCodeTy natCodeTy (by otype) (by otype) lvl1CodeTy le1T_lvl1 (BDeriv_natCode_ty hg2) himp'
  have hpiD := BDeriv_pi_prop hg1 (by otype) (by otype) (by otype) (by otype) huD hluD hdD1 hall'
  have hb := BDeriv.beta hΔ natCodeTy (by otype) (litTy 1) hf hpiD hdf
  have hty : Thm env Γ (instT (lit 1) f zero =ₒ lit 1) := by
    orw_ [← tag7_1_zero, instT_sort Obj.zeroTy hf Obj.zeroTy, tag7_1_zero]
  have hrhs : Thm env Γ (instT (piE (liftT (lit 1) kD zero) (allE (impE
      (EvT (appE (liftT (lit 3) rD zero) (bvarE (lit 1))) (bvarE zero))
      (EvT (liftT (lit 1) (liftT (lit 1) kB (lit 1)) zero) (appTT (bvarE (lit 2)) (bvarE zero)))))) f zero =ₒ
      piE kD (allE (impE
        (EvT (appE (liftT (lit 2) rD zero) (bvarE (lit 1))) (bvarE zero))
        (EvT (liftT (lit 1) kB zero) (appTT (liftT (lit 2) f zero) (bvarE zero)))))) := by
    unfold allE
    have hB_inst : Thm env Γ (instT (liftT (lit 1) (liftT (lit 1) kB (lit 1)) zero) f (lit 2) =ₒ liftT (lit 1) kB zero) := by
      rw [show lit 2 = S (lit 1) from rfl]
      orw_ [instT_liftT_lo (by otype) hf Obj.zeroTy (litTy 1) (zero_le (litTy 1)), instT_liftT_self hkB hf (litTy 1)]
    have hpi1 := instT_piE (liftTTy (litTy 1) hkD Obj.zeroTy)
      (by otype : Tm env Γ (piE natCode (impE (EvT (appE (liftT (lit 3) rD zero) (bvarE (lit 1))) (bvarE zero))
        (EvT (liftT (lit 1) (liftT (lit 1) kB (lit 1)) zero) (appTT (bvarE (lit 2)) (bvarE zero)))))) hf Obj.zeroTy
    rw [show S zero = lit 1 from rfl] at hpi1
    have hpi2 := instT_piE natCodeTy
      (by otype : Tm env Γ (impE (EvT (appE (liftT (lit 3) rD zero) (bvarE (lit 1))) (bvarE zero))
        (EvT (liftT (lit 1) (liftT (lit 1) kB (lit 1)) zero) (appTT (bvarE (lit 2)) (bvarE zero))))) hf (litTy 1)
    rw [show S (lit 1) = lit 2 from rfl] at hpi2
    have himp_i : Thm env Γ (instT (impE (EvT (appE (liftT (lit 3) rD zero) (bvarE (lit 1))) (bvarE zero))
        (EvT (liftT (lit 1) (liftT (lit 1) kB (lit 1)) zero) (appTT (bvarE (lit 2)) (bvarE zero)))) f (lit 2) =ₒ
        impE (EvT (appE (liftT (lit 2) rD zero) (bvarE (lit 1))) (bvarE zero))
          (EvT (liftT (lit 1) kB zero) (appTT (liftT (lit 2) f zero) (bvarE zero)))) :=
      instT_imp_Ev_Ev_appTT_rw (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hf (litTy 2)
        (by orw_ [instT_appE (by otype) (by otype) hf (litTy 2), hL3_ hrD hf, instT_bvarE_lt (litTy 1) hf (litTy 2) (lit_lt (by decide))])
        (instT_bvarE_lt Obj.zeroTy hf (litTy 2) (zero_lt_succ (litTy 1)))
        hB_inst
        (instT_bvarE_eq hf (litTy 2))
        (instT_bvarE_lt Obj.zeroTy hf (litTy 2) (zero_lt_succ (litTy 1)))
    orw_ [hpi1, instT_liftT_self hkD hf Obj.zeroTy, hpi2, instT_natCode hf (litTy 1), himp_i]
  exact bcongr (Thm.refl hΔ) (Thm.refl (by otype)) hrhs hty hb

set_option maxHeartbeats 2400000 in
/-- Elimination for `krPiPropLargeT`. -/
theorem BInhabT_Ev_krPiPropLargeT_elim {Δ kD rD kB uD f ka a : VExpr}
    (hΔ : Tm env Γ Δ) (hkD : Tm env Γ kD) (hrD : Tm env Γ rD) (hkB : Tm env Γ kB) (huD : Tm env Γ uD)
    (hf : Tm env Γ f) (hka : Tm env Γ ka) (ha : Tm env Γ a)
    (hluD : Thm env Γ (le1T uD =ₒ zero))
    (hdD : Thm env Γ (BDeriv natT Δ kD kD (sortE uD)))
    (hdrD : Thm env Γ (BDeriv natT Δ rD rD (piE kD predTyCode)))
    (hdB : Thm env Γ (BDeriv natT (S (pair kD Δ)) kB kB predTyCode))
    (hdf : Thm env Γ (BDeriv natT Δ f f natCode))
    (hdka : Thm env Γ (BDeriv natT Δ ka ka kD))
    (hda : Thm env Γ (BDeriv natT Δ a a natCode))
    (hevF : Thm env Γ (BInhabT Δ (EvT (krPiPropLargeT kD rD kB) f)))
    (hevA : Thm env Γ (BInhabT Δ (EvT (appE rD ka) a))) :
    Thm env Γ (BInhabT Δ (EvT (instT kB ka zero) (appTT f a))) := by
  have hdK := BDeriv_krPiPropLargeT_defeq hΔ huD hluD hkD hkD hrD hrD hkB hkB hdD hdrD hdB
  have hBinst : Thm env Γ (BDeriv natT Δ (instT kB ka zero) (instT kB ka zero) predTyCode) := by
    have h0 := BDeriv.inst0 natT_consts_closed natT_rules_closed hΔ hkD hkB hkB predTyCodeTy hka hdB hdka
    exact bcongr_ty (instT_closed_expr predTy 0 closed_predTy hka Obj.zeroTy (zero_le Obj.zeroTy)) h0
  have hdQ := BDeriv_EvT_defeq hΔ (by otype) (by otype) (by otype) (by otype) hBinst (BDeriv_appTT_defeq hΔ hf hf ha ha hdf hda)
  refine BInhabT_Ev_elim hΔ (by otype) hf (by otype) hdK hdf hdQ hevF ?_
  let Δ1 := S (pair natCode Δ)
  let Δ2 := S (pair (EvalTT (liftT (lit 1) f zero) (bvarE zero)) Δ1)
  let Δ3 := S (pair (appE (liftT (lit 2) (krPiPropLargeT kD rD kB) zero) (bvarE (lit 1))) Δ2)
  have hΔ3 : Tm env Γ Δ3 := by otype
  have hwk3 : ∀ {x A : VExpr} (hx : Tm env Γ x) (hA : Tm env Γ A), Thm env Γ (BDeriv natT Δ x x A) →
      Thm env Γ (BDeriv natT Δ3 (liftT (lit 3) x zero) (liftT (lit 3) x zero) (liftT (lit 3) A zero)) := fun hx hA hd => by
    have w1 := bweak1_cons natCode hΔ natCodeTy hx hx hA hd
    have w2 := bweak1_cons (EvalTT (liftT (lit 1) f zero) (bvarE zero)) (by otype) (by otype) (by otype) (by otype) (by otype) w1
    have w2' := bcongr (Thm.refl (by otype)) (lift2_eq_lift11 hx) (lift2_eq_lift11 hx) (lift2_eq_lift11 hA) w2
    have w3 := bweak1_cons (appE (liftT (lit 2) (krPiPropLargeT kD rD kB) zero) (bvarE (lit 1))) (by otype) (by otype) (by otype) (by otype) (by otype) w2'
    exact bcongr (Thm.refl hΔ3) (lift3_eq_lift12 hx) (lift3_eq_lift12 hx) (lift3_eq_lift12 hA) w3
  have hwkN : ∀ {x : VExpr} (hx : Tm env Γ x), Thm env Γ (BDeriv natT Δ x x natCode) →
      Thm env Γ (BDeriv natT Δ3 (liftT (lit 3) x zero) (liftT (lit 3) x zero) natCode) := fun hx hd =>
    bcongr_ty (liftT_closed_expr nat 0 closed_nat (litTy 3) Obj.zeroTy (zero_le Obj.zeroTy)) (hwk3 hx natCodeTy hd)
  have hwkP : ∀ {x : VExpr} (hx : Tm env Γ x), Thm env Γ (BDeriv natT Δ x x predTyCode) →
      Thm env Γ (BDeriv natT Δ3 (liftT (lit 3) x zero) (liftT (lit 3) x zero) predTyCode) := fun hx hd =>
    bcongr_ty (liftT_closed_expr predTy 0 closed_predTy (litTy 3) Obj.zeroTy (zero_le Obj.zeroTy)) (hwk3 hx predTyCodeTy hd)
  have hhyp0 := bvar_hyp0_ (by otype : Tm env Γ Δ2) (by otype : Tm env Γ (appE (liftT (lit 2) (krPiPropLargeT kD rD kB) zero) (bvarE (lit 1))))
  have hlift_K : Thm env Γ (liftT (lit 1) (appE (liftT (lit 2) (krPiPropLargeT kD rD kB) zero) (bvarE (lit 1))) zero =ₒ
      appE (krPiPropLargeT (liftT (lit 3) kD zero) (liftT (lit 3) rD zero) (liftT (lit 3) kB (lit 1))) (bvarE (lit 2))) := by
    orw_ [liftT_appE (litTy 1) (by otype) (by otype) Obj.zeroTy, lift3_eq_lift12 (by otype),
      liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1,
      liftT3_krPiPropLargeT hkD hrD hkB]
  have hPv := BInhabT_congr hΔ3 hΔ3 (by otype) (by otype) (Thm.refl hΔ3) hlift_K hhyp0
  have hD3 : Thm env Γ (BDeriv natT Δ3 (liftT (lit 3) kD zero) (liftT (lit 3) kD zero) (sortE uD)) :=
    bcongr_ty (liftT_sortE (litTy 3) huD Obj.zeroTy) (hwk3 hkD (by otype) hdD)
  have hrD3 : Thm env Γ (BDeriv natT Δ3 (liftT (lit 3) rD zero) (liftT (lit 3) rD zero) (piE (liftT (lit 3) kD zero) predTyCode)) :=
    bcongr_ty (liftT_piE_pred (litTy 3) hkD) (hwk3 hrD (by otype) hdrD)
  have hB3 : Thm env Γ (BDeriv natT (S (pair (liftT (lit 3) kD zero) Δ3)) (liftT (lit 3) kB (lit 1)) (liftT (lit 3) kB (lit 1)) predTyCode) := by
    have h1 := bweak1 natCodeTy (litTy 1) hdB
    have hins1 : Thm env Γ (insCtxT natCode (S (pair kD Δ)) (lit 1) =ₒ S (pair (liftT (lit 1) kD zero) Δ1)) := by
      dsimp only [Δ1]; exact insCtxT_cons_lit1 natCodeTy hkD hΔ
    have h1' := bcongr hins1 (Thm.refl (by otype)) (Thm.refl (by otype)) (liftT_predTyCode (litTy 1) (litTy 1)) h1
    have h2 := bweak1 (by otype : Tm env Γ (EvalTT (liftT (lit 1) f zero) (bvarE zero))) (litTy 1) h1'
    have hins2 : Thm env Γ (insCtxT (EvalTT (liftT (lit 1) f zero) (bvarE zero)) (S (pair (liftT (lit 1) kD zero) Δ1)) (lit 1) =ₒ S (pair (liftT (lit 2) kD zero) Δ2)) := by
      dsimp only [Δ2]
      orw_ [insCtxT_cons_lit1 (EvalTTTy (liftTTy (litTy 1) hf Obj.zeroTy) (bvarETy Obj.zeroTy)) (liftTTy (litTy 1) hkD Obj.zeroTy) (by otype : Tm env Γ Δ1), lift2_eq_lift11 hkD]
    have h2' := bcongr hins2 (liftT1_liftT1_1 hkB) (liftT1_liftT1_1 hkB) (liftT_predTyCode (litTy 1) (litTy 1)) h2
    have h3 := bweak1 (by otype : Tm env Γ (appE (liftT (lit 2) (krPiPropLargeT kD rD kB) zero) (bvarE (lit 1)))) (litTy 1) h2'
    have hins3 : Thm env Γ (insCtxT (appE (liftT (lit 2) (krPiPropLargeT kD rD kB) zero) (bvarE (lit 1))) (S (pair (liftT (lit 2) kD zero) Δ2)) (lit 1) =ₒ S (pair (liftT (lit 3) kD zero) Δ3)) := by
      dsimp only [Δ3]
      orw_ [insCtxT_cons_lit1 (appETy (liftTTy (litTy 2) (krPiPropLargeTTy hkD hrD hkB) Obj.zeroTy) (bvarETy (litTy 1))) (liftTTy (litTy 2) hkD Obj.zeroTy) (by otype : Tm env Γ Δ2), lift3_eq_lift12 hkD]
    exact bcongr hins3 (liftT1_liftT2_1 hkB) (liftT1_liftT2_1 hkB) (liftT_predTyCode (litTy 1) (litTy 1)) h3
  have hpi_beta0 := beta_krPiPropLargeT hΔ3 (by otype) (by otype) (by otype) huD (bvarETy (litTy 2)) hluD hD3 hrD3 hB3
    (bvar_nat2 Δ (appE (liftT (lit 2) (krPiPropLargeT kD rD kB) zero) (bvarE (lit 1))) (EvalTT (liftT (lit 1) f zero) (bvarE zero)) hΔ (by otype) (by otype))
  have hbv24 : Thm env Γ (liftT (lit 2) (bvarE (lit 2)) zero =ₒ bvarE (lit 4)) := by
    orw_ [liftT_bvarE_ge (litTy 2) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 2 2]
  have hpi_beta : Thm env Γ (BDeriv natT Δ3
      (appE (krPiPropLargeT (liftT (lit 3) kD zero) (liftT (lit 3) rD zero) (liftT (lit 3) kB (lit 1))) (bvarE (lit 2)))
      (piE (liftT (lit 3) kD zero) (allE (impE
        (EvT (appE (liftT (lit 2) (liftT (lit 3) rD zero) zero) (bvarE (lit 1))) (bvarE zero))
        (EvT (liftT (lit 1) (liftT (lit 3) kB (lit 1)) zero) (appTT (bvarE (lit 4)) (bvarE zero))))))
      (lit 1)) :=
    bcongr (Thm.refl hΔ3) (Thm.refl (by otype))
      (by have h : Thm env Γ (appTT (liftT (lit 2) (bvarE (lit 2)) zero) (bvarE zero) =ₒ appTT (bvarE (lit 4)) (bvarE zero)) := by orw_ [hbv24]
          orw_ [h])
      (Thm.refl (litTy 1)) hpi_beta0
  have hpi := BInhabT_defeq hΔ3 Obj.zeroTy (by otype) (by otype) (bcongr_ty (osymm tag7_1_zero) hpi_beta) hPv
  have happ1 := BInhabT_app hΔ3 (by otype) (by otype) (liftTTy (litTy 3) hka Obj.zeroTy) hpi (hwk3 hka hkD hdka)
  have hinst1 : Thm env Γ (instT (allE (impE
      (EvT (appE (liftT (lit 2) (liftT (lit 3) rD zero) zero) (bvarE (lit 1))) (bvarE zero))
      (EvT (liftT (lit 1) (liftT (lit 3) kB (lit 1)) zero) (appTT (bvarE (lit 4)) (bvarE zero)))))
      (liftT (lit 3) ka zero) zero =ₒ
      allE (impE
        (EvT (appE (liftT (lit 1) (liftT (lit 3) rD zero) zero) (liftT (lit 1) (liftT (lit 3) ka zero) zero)) (bvarE zero))
        (EvT (liftT (lit 1) (liftT (lit 3) (instT kB ka zero) zero) zero) (appTT (bvarE (lit 3)) (bvarE zero))))) := by
    unfold allE
    have hBi : Thm env Γ (instT (liftT (lit 1) (liftT (lit 3) kB (lit 1)) zero) (liftT (lit 3) ka zero) (lit 1) =ₒ
        liftT (lit 1) (liftT (lit 3) (instT kB ka zero) zero) zero) := by
      have h1 := liftT3_instT0 hkB hka
      have hlo := instT_liftT_lo (liftTTy (litTy 3) hkB (litTy 1)) (liftTTy (litTy 3) hka Obj.zeroTy) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy)
      rw [show S zero = lit 1 from rfl] at hlo
      orw_ [hlo, ← h1]
    have hpi := instT_piE natCodeTy (by otype : Tm env Γ (impE
      (EvT (appE (liftT (lit 2) (liftT (lit 3) rD zero) zero) (bvarE (lit 1))) (bvarE zero))
      (EvT (liftT (lit 1) (liftT (lit 3) kB (lit 1)) zero) (appTT (bvarE (lit 4)) (bvarE zero))))) (liftTTy (litTy 3) hka Obj.zeroTy) Obj.zeroTy
    rw [show S zero = lit 1 from rfl] at hpi
    have himp_i : Thm env Γ (instT (impE
        (EvT (appE (liftT (lit 2) (liftT (lit 3) rD zero) zero) (bvarE (lit 1))) (bvarE zero))
        (EvT (liftT (lit 1) (liftT (lit 3) kB (lit 1)) zero) (appTT (bvarE (lit 4)) (bvarE zero))))
        (liftT (lit 3) ka zero) (lit 1) =ₒ
        impE (EvT (appE (liftT (lit 1) (liftT (lit 3) rD zero) zero) (liftT (lit 1) (liftT (lit 3) ka zero) zero)) (bvarE zero))
          (EvT (liftT (lit 1) (liftT (lit 3) (instT kB ka zero) zero) zero) (appTT (bvarE (lit 3)) (bvarE zero)))) :=
      instT_imp_Ev_Ev_appTT_rw (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (liftTTy (litTy 3) hka Obj.zeroTy) (litTy 1)
        (by orw_ [instT_appE (by otype) (by otype) (liftTTy (litTy 3) hka Obj.zeroTy) (litTy 1), hL2_ (liftTTy (litTy 3) hrD Obj.zeroTy) (liftTTy (litTy 3) hka Obj.zeroTy), instT_bvarE_eq (liftTTy (litTy 3) hka Obj.zeroTy) (litTy 1)])
        (instT_bvarE_lt Obj.zeroTy (liftTTy (litTy 3) hka Obj.zeroTy) (litTy 1) (zero_lt_succ Obj.zeroTy))
        hBi
        (by orw_ [instT_bvarE_gt (litTy 4) (liftTTy (litTy 3) hka Obj.zeroTy) (litTy 1) (lit_lt (by decide)), lit_sub 4 1])
        (instT_bvarE_lt Obj.zeroTy (liftTTy (litTy 3) hka Obj.zeroTy) (litTy 1) (zero_lt_succ Obj.zeroTy))
    orw_ [hpi, instT_natCode (liftTTy (litTy 3) hka Obj.zeroTy) Obj.zeroTy, himp_i]
  have hall := BInhabT_congr hΔ3 hΔ3 (by otype) (by otype) (Thm.refl hΔ3) hinst1 happ1
  have happ2 := BInhabT_app hΔ3 natCodeTy (by otype) (liftTTy (litTy 3) ha Obj.zeroTy) hall (hwkN ha hda)
  have hinst2 : Thm env Γ (instT (impE
      (EvT (appE (liftT (lit 1) (liftT (lit 3) rD zero) zero) (liftT (lit 1) (liftT (lit 3) ka zero) zero)) (bvarE zero))
      (EvT (liftT (lit 1) (liftT (lit 3) (instT kB ka zero) zero) zero) (appTT (bvarE (lit 3)) (bvarE zero))))
      (liftT (lit 3) a zero) zero =ₒ
      impE (EvT (appE (liftT (lit 3) rD zero) (liftT (lit 3) ka zero)) (liftT (lit 3) a zero))
        (EvT (liftT (lit 3) (instT kB ka zero) zero) (appTT (bvarE (lit 2)) (liftT (lit 3) a zero)))) := by
    exact instT_imp_Ev_Ev_appTT_rw (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (liftTTy (litTy 3) ha Obj.zeroTy) Obj.zeroTy
      (by orw_ [instT_appE (by otype) (by otype) (liftTTy (litTy 3) ha Obj.zeroTy) Obj.zeroTy, instT_liftT_self (by otype) (by otype) Obj.zeroTy, instT_liftT_self (by otype) (by otype) Obj.zeroTy])
      (by orw_ [instT_bvarE_eq (by otype) Obj.zeroTy, liftT_zero_n (by otype) Obj.zeroTy])
      (instT_liftT_self (by otype) (by otype) Obj.zeroTy)
      (by orw_ [instT_bvarE_gt (litTy 3) (by otype) Obj.zeroTy (zero_lt_succ (litTy 2)), lit_sub 3 1])
      (by orw_ [instT_bvarE_eq (by otype) Obj.zeroTy, liftT_zero_n (by otype) Obj.zeroTy])
  have himp := BInhabT_congr hΔ3 hΔ3 (by otype) (by otype) (Thm.refl hΔ3) hinst2 happ2
  have hevA3 : Thm env Γ (BInhabT Δ3 (EvT (appE (liftT (lit 3) rD zero) (liftT (lit 3) ka zero)) (liftT (lit 3) a zero))) :=
    BInhabT_congr hΔ3 hΔ3 (by otype) (by otype) (Thm.refl hΔ3)
      (by orw_ [liftT_EvT (litTy 3) (appETy hrD hka) ha Obj.zeroTy, liftT_appE (litTy 3) hrD hka Obj.zeroTy])
      (BInhabT_weak3_cons hΔ natCodeTy (by otype) (by otype) (by otype) hevA)
  have hev_va := BInhabT_mp hΔ3 (by otype) (by otype) himp hevA3
  have heval_fv : Thm env Γ (BInhabT Δ3 (EvalTT (liftT (lit 3) f zero) (bvarE (lit 2)))) :=
    BInhabT_congr hΔ3 hΔ3 (by otype) (by otype) (Thm.refl hΔ3)
      (by have h21 : Thm env Γ (liftT (lit 2) (liftT (lit 1) f zero) zero =ₒ liftT (lit 3) f zero) := by
            orw_ [← lift2_eq_lift11 (by otype), lift2_eq_lift11 hf, lift3_eq_lift12 hf]
          orw_ [liftT_EvalTT (litTy 2) (by otype) (by otype) Obj.zeroTy, h21,
            liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)])
      (bvar_hyp1_ (by otype : Tm env Γ Δ1) (by otype : Tm env Γ (EvalTT (liftT (lit 1) f zero) (bvarE zero))) (by otype))
  have hev_fa : Thm env Γ (BInhabT Δ3 (EvT (liftT (lit 3) (instT kB ka zero) zero) (appTT (liftT (lit 3) f zero) (liftT (lit 3) a zero)))) :=
    BInhabT_Ev_app_left hΔ3 (by otype) (by otype) (bvarETy (litTy 2)) (by otype) (hwkP (by otype) hBinst) (hwkN hf hdf)
      (bvar_nat2 Δ (appE (liftT (lit 2) (krPiPropLargeT kD rD kB) zero) (bvarE (lit 1))) (EvalTT (liftT (lit 1) f zero) (bvarE zero)) hΔ (by otype) (by otype))
      (hwkN ha hda) heval_fv hev_va
  have hlift_final : Thm env Γ (liftT (lit 3) (EvT (instT kB ka zero) (appTT f a)) zero =ₒ
      EvT (liftT (lit 3) (instT kB ka zero) zero) (appTT (liftT (lit 3) f zero) (liftT (lit 3) a zero))) := by
    orw_ [liftT_EvT (litTy 3) (instTTy hkB hka Obj.zeroTy) (appTTTy hf ha) Obj.zeroTy, liftT_appTT (litTy 3) hf ha Obj.zeroTy]
  exact BInhabT_congr hΔ3 hΔ3 (by otype) (by otype) (Thm.refl hΔ3) (osymm hlift_final) hev_fa

/-- Introduction for `krPiPropLargeT`. -/
theorem BInhabT_Ev_krPiPropLargeT_intro {Δ kD rD kB uD f : VExpr}
    (hΔ : Tm env Γ Δ) (hkD : Tm env Γ kD) (hrD : Tm env Γ rD) (hkB : Tm env Γ kB) (huD : Tm env Γ uD) (hf : Tm env Γ f)
    (hluD : Thm env Γ (le1T uD =ₒ zero))
    (hdD : Thm env Γ (BDeriv natT Δ kD kD (sortE uD)))
    (hdrD : Thm env Γ (BDeriv natT Δ rD rD (piE kD predTyCode)))
    (hdB : Thm env Γ (BDeriv natT (S (pair kD Δ)) kB kB predTyCode))
    (hdf : Thm env Γ (BDeriv natT Δ f f natCode))
    (hval : Thm env Γ (BInhabT Δ (EvalTT f f)))
    (hbody : Thm env Γ (BInhabT
      (S (pair (EvT (appE (liftT (lit 2) rD zero) (bvarE (lit 1))) (bvarE zero))
        (S (pair natCode (S (pair kD Δ))))))
      (EvT (liftT (lit 2) kB zero) (appTT (liftT (lit 3) f zero) (bvarE (lit 1)))))) :
    Thm env Γ (BInhabT Δ (EvT (krPiPropLargeT kD rD kB) f)) := by
  have hdK := BDeriv_krPiPropLargeT_defeq hΔ huD hluD hkD hkD hrD hrD hkB hkB hdD hdrD hdB
  let Δ1 := S (pair kD Δ)
  let Δ2 := S (pair natCode Δ1)
  have hEvD_ty : Thm env Γ (BDeriv natT Δ2 (EvT (appE (liftT (lit 2) rD zero) (bvarE (lit 1))) (bvarE zero))
      (EvT (appE (liftT (lit 2) rD zero) (bvarE (lit 1))) (bvarE zero)) (lit 1)) := by
    have w1 := bcongr_ty (liftT_piE_pred (litTy 1) hkD) (bweak1_cons kD hΔ hkD hrD hrD (by otype) hdrD)
    have w2 := bcongr_ty (liftT_piE_pred_11 hkD) (bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) (by otype) w1)
    have w2' := bcongr (Thm.refl (by otype)) (lift2_eq_lift11 hrD) (lift2_eq_lift11 hrD) (Thm.refl (by otype)) w2
    have hbx1 : Thm env Γ (BDeriv natT Δ2 (bvarE (lit 1)) (bvarE (lit 1)) (liftT (lit 2) kD zero)) := by
      have hlk0 := lookT_cons_zero hkD hΔ
      have hlk1 : Thm env Γ (lookT Δ2 (lit 1) =ₒ S (liftT (lit 2) kD zero)) := by
        dsimp only [Δ2, Δ1]; orw_ [lookT_cons_lit1 natCodeTy (by otype) (liftTTy (litTy 1) hkD Obj.zeroTy) hlk0, lift2_eq_lift11 hkD]
      exact bbvar hlk1
    have happ := bcongr_ty (instT_predTyCode (bvarETy (litTy 1)) Obj.zeroTy)
      (BDeriv_appDF_piE (by otype) (by otype) predTyCodeTy (by otype) (by otype) (by otype) (by otype) w2' hbx1)
    exact BDeriv_EvT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) happ (bvar_nat0 Δ1 (by otype))
  have hlift_b : Thm env Γ (liftT (lit 1) (EvT (liftT (lit 1) kB zero) (appTT (liftT (lit 2) f zero) (bvarE zero))) zero =ₒ
      EvT (liftT (lit 2) kB zero) (appTT (liftT (lit 3) f zero) (bvarE (lit 1)))) := by
    orw_ [liftT_EvT (litTy 1) (by otype) (by otype) Obj.zeroTy, liftT_appTT (litTy 1) (by otype) (by otype) Obj.zeroTy,
      lift2_eq_lift11 hkB, lift3_eq_lift12 hf,
      liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
  have hbody' := BInhabT_congr (by otype) (by otype) (by otype) (by otype) (Thm.refl (by otype)) (osymm hlift_b) hbody
  have himp := BInhabT_imp_intro (by otype) (by otype) (by otype) hEvD_ty hbody'
  have hall := BInhabT_all_intro (by otype) (by otype) himp
  have hpi := BInhabT_pi_intro hΔ huD hkD (by otype) hdD hall
  have hbeta := beta_krPiPropLargeT hΔ hkD hrD hkB huD hf hluD hdD hdrD hdB hdf
  have hPf := BInhabT_defeq hΔ Obj.zeroTy (by otype) (by otype) (bcongr_ty (osymm tag7_1_zero) (BDeriv.symm hΔ (by otype) (by otype) (litTy 1) hbeta)) hpi
  exact BInhabT_Ev_intro hΔ (by otype) hf hf hdK hdf hdf hval hPf

/-- Beta-reduction of `appE (rzPiSmallT kD kB rB) kf` to `krPiPropSmallT kD (appE rB (appE (liftT 1 kf 0) (bvarE 0)))`!
This reduces BOTH intro and elim for `rzPiSmallT` directly to `krPiPropSmallT`! -/
theorem BDeriv_app_rzPiSmallT_eq_krPiPropSmallT {Δ kD kB rB uB kf : VExpr}
    (hΔ : Tm env Γ Δ) (hkD : Tm env Γ kD) (hkB : Tm env Γ kB) (hrB : Tm env Γ rB) (_huB : Tm env Γ uB) (hkf : Tm env Γ kf)
    (_hluB : Thm env Γ (le1T uB =ₒ zero))
    (hdD : Thm env Γ (BDeriv natT Δ kD kD predTyCode))
    (_hdB : Thm env Γ (BDeriv natT (S (pair trueST Δ)) kB kB (sortE uB)))
    (hdrB : Thm env Γ (BDeriv natT (S (pair trueST Δ)) rB rB (piE kB predTyCode)))
    (hdkf : Thm env Γ (BDeriv natT Δ kf kf (piE trueST kB))) :
    Thm env Γ (BDeriv natT Δ
      (appE (rzPiSmallT kD kB rB) kf)
      (krPiPropSmallT kD (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero))))
      predTyCode) := by
  let F := piE trueST kB
  let g1 := S (pair F Δ)
  let g2 := S (pair natCode g1)
  let g3 := S (pair natCode g2)
  have hdD3 : Thm env Γ (BDeriv natT g3 (liftT (lit 3) kD zero) (liftT (lit 3) kD zero) predTyCode) := by
    have w1 := bcongr_ty lift1_predTyCode (bweak1_cons F hΔ (by otype) hkD hkD predTyCodeTy hdD)
    have w2 := bcongr_ty lift1_predTyCode (bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) predTyCodeTy w1)
    have w2' := bcongr (Thm.refl (by otype)) (lift2_eq_lift11 hkD) (lift2_eq_lift11 hkD) (Thm.refl predTyCodeTy) w2
    have w3 := bcongr_ty lift1_predTyCode (bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) predTyCodeTy w2')
    exact bcongr (Thm.refl (by otype)) (lift3_eq_lift12 hkD) (lift3_eq_lift12 hkD) (Thm.refl predTyCodeTy) w3
  have hrBinst : Thm env Γ (BDeriv natT Δ (instT rB trueIT zero) (instT rB trueIT zero) (piE (instT kB trueIT zero) predTyCode)) := by
    have h0 := BDeriv.inst0 natT_consts_closed natT_rules_closed hΔ trueSTTy hrB hrB (by otype) trueITTy hdrB (BDeriv_trueI_ty hΔ)
    have hpi := instT_piE hkB predTyCodeTy trueITTy Obj.zeroTy
    rw [show S zero = lit 1 from rfl] at hpi
    exact bcongr_ty (by orw_ [hpi, instT_predTyCode trueITTy (litTy 1)]) h0
  have hrB3 : Thm env Γ (BDeriv natT g3 (liftT (lit 3) (instT rB trueIT zero) zero) (liftT (lit 3) (instT rB trueIT zero) zero)
      (piE (liftT (lit 3) (instT kB trueIT zero) zero) predTyCode)) := by
    have w1 := bcongr_ty (liftT_piE_pred (litTy 1) (instTTy hkB trueITTy Obj.zeroTy))
      (bweak1_cons F hΔ (by otype) (by otype) (by otype) (by otype) hrBinst)
    have w2 := by
      refine bcongr_ty (liftT_piE_pred_11 (instTTy hkB trueITTy Obj.zeroTy))
        (bweak1_cons natCode ?_ natCodeTy ?_ ?_ ?_ w1)
      all_goals otype
    have w2' := by refine bcongr (Thm.refl ?_) (lift2_eq_lift11 (instTTy hrB trueITTy Obj.zeroTy)) (lift2_eq_lift11 (instTTy hrB trueITTy Obj.zeroTy)) (Thm.refl ?_) w2; all_goals otype
    have w3 := by
      refine bcongr_ty (liftT_piE_pred_12 (instTTy hkB trueITTy Obj.zeroTy))
        (bweak1_cons natCode ?_ natCodeTy ?_ ?_ ?_ w2')
      all_goals otype
    exact bcongr (Thm.refl (by otype)) (lift3_eq_lift12 (instTTy hrB trueITTy Obj.zeroTy)) (lift3_eq_lift12 (instTTy hrB trueITTy Obj.zeroTy)) (Thm.refl (by otype)) w3
  have hbf2 : Thm env Γ (BDeriv natT g3 (bvarE (lit 2)) (bvarE (lit 2)) (piE trueST (liftT (lit 3) kB (lit 1)))) := by
    have hlk0 := lookT_cons_zero (by otype : Tm env Γ F) hΔ
    have hlk1 : Thm env Γ (lookT g2 (lit 1) =ₒ S (liftT (lit 2) F zero)) := by
      dsimp only [g2, g1]; orw_ [lookT_cons_lit1 natCodeTy (by otype) (by otype) hlk0, lift2_eq_lift11 (by otype)]
    have hlk2 : Thm env Γ (lookT g3 (lit 2) =ₒ S (piE trueST (liftT (lit 3) kB (lit 1)))) := by
      dsimp only [g3, g2, g1]; orw_ [lookT_cons_lit2 natCodeTy (by otype) (by otype) hlk1, lift3_eq_lift12 (by otype)]
      unfold F
      have hpi := liftT_piE (litTy 3) trueSTTy hkB Obj.zeroTy
      rw [show S zero = lit 1 from rfl] at hpi
      orw_ [hpi, liftT_trueST (litTy 3) Obj.zeroTy]
    exact bbvar hlk2
  have hbf_app := by refine BDeriv_appDF_piE ?_ trueSTTy ?_ ?_ ?_ trueITTy trueITTy hbf2 (BDeriv_trueI_ty ?_); all_goals otype
  have hbf_ty : Thm env Γ (instT (liftT (lit 3) kB (lit 1)) trueIT zero =ₒ liftT (lit 3) (instT kB trueIT zero) zero) :=
    instT_liftT3_trueIT hkB
  have hrB_app := by
    refine bcongr_ty (instT_predTyCode (appETy (bvarETy (litTy 2)) trueITTy) Obj.zeroTy)
      (BDeriv_appDF_piE ?_ ?_ predTyCodeTy ?_ ?_ ?_ ?_ hrB3 (bcongr_ty hbf_ty hbf_app))
    all_goals otype
  have hEv1 := by refine BDeriv_EvT_defeq ?_ ?_ ?_ ?_ ?_ hdD3 (bvar_nat0 g2 ?_); all_goals otype
  have hEv2 := by
    refine BDeriv_EvT_defeq ?_ ?_ ?_ ?_ ?_ hrB_app
      (BDeriv_appTT_defeq ?_ ?_ ?_ ?_ ?_ (bvar_nat1 g1 natCode ?_ natCodeTy) (bvar_nat0 g2 ?_))
    all_goals otype
  have hEv2w := by refine bcongr_ty lift1_lit1 (bweak1_cons (EvT (liftT (lit 3) kD zero) (bvarE zero)) ?_ ?_ ?_ ?_ (litTy 1) hEv2); all_goals otype
  have himp := by refine BDeriv_pi_prop ?_ ?_ ?_ ?_ ?_ Obj.zeroTy le1T_zero (bcongr_ty (osymm tag7_1_zero) hEv1) hEv2w; all_goals otype
  have hall := by refine BDeriv_pi_prop ?_ natCodeTy natCodeTy ?_ ?_ lvl1CodeTy le1T_lvl1 (BDeriv_natCode_ty ?_) himp; all_goals otype
  have hlamN := by refine BDeriv.lamDF ?_ lvl1CodeTy natCodeTy natCodeTy ?_ ?_ (litTy 1) (BDeriv_natCode_ty ?_) hall; all_goals otype
  have hpty : Thm env Γ (piE natCode (lit 1) =ₒ predTyCode) := osymm predTyCode_eq_pi
  have hb := by refine BDeriv.beta hΔ ?_ ?_ predTyCodeTy hkf (bcongr_ty hpty hlamN) hdkf; all_goals otype
  have hrhs : Thm env Γ (instT (lamE natCode (allE (impE (EvT (liftT (lit 3) kD zero) (bvarE zero))
      (EvT (appE (liftT (lit 3) (instT rB trueIT zero) zero) (appE (bvarE (lit 2)) trueIT))
           (appTT (bvarE (lit 1)) (bvarE zero)))))) kf zero =ₒ
      krPiPropSmallT kD (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero)))) := by
    unfold krPiPropSmallT lamE allE
    have hinst_rB : Thm env Γ (instT (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero))) trueIT zero =ₒ
        appE (instT rB trueIT zero) (appE kf trueIT)) := by
      orw_ [instT_appE hrB (by otype) trueITTy Obj.zeroTy, instT_appE (by otype) (by otype) trueITTy Obj.zeroTy,
        instT_liftT_self hkf trueITTy Obj.zeroTy, instT_bvarE_eq trueITTy Obj.zeroTy, liftT_zero_n trueITTy Obj.zeroTy]
    have hlam_i := instT_lam natCodeTy (by otype : Tm env Γ (piE natCode (impE (EvT (liftT (lit 3) kD zero) (bvarE zero))
      (EvT (appE (liftT (lit 3) (instT rB trueIT zero) zero) (appE (bvarE (lit 2)) trueIT))
           (appTT (bvarE (lit 1)) (bvarE zero)))))) hkf Obj.zeroTy
    rw [show S zero = lit 1 from rfl] at hlam_i
    have hpi_i := instT_piE natCodeTy (by otype : Tm env Γ (impE (EvT (liftT (lit 3) kD zero) (bvarE zero))
      (EvT (appE (liftT (lit 3) (instT rB trueIT zero) zero) (appE (bvarE (lit 2)) trueIT))
           (appTT (bvarE (lit 1)) (bvarE zero))))) hkf (litTy 1)
    rw [show S (lit 1) = lit 2 from rfl] at hpi_i
    have hL3_rB := hL3_ (instTTy hrB trueITTy Obj.zeroTy) hkf
    have hstep2 : Thm env Γ (instT (appE (liftT (lit 3) (instT rB trueIT zero) zero) (appE (bvarE (lit 2)) trueIT)) kf (lit 2) =ₒ
        liftT (lit 2) (appE (instT rB trueIT zero) (appE kf trueIT)) zero) := by
      orw_ [instT_appE (liftTTy (litTy 3) (instTTy hrB trueITTy Obj.zeroTy) Obj.zeroTy) (appETy (bvarETy (litTy 2)) trueITTy) hkf (litTy 2),
        instT_appE (bvarETy (litTy 2)) trueITTy hkf (litTy 2), hL3_rB, instT_bvarE_eq hkf (litTy 2), instT_trueIT hkf (litTy 2),
        liftT_appE (litTy 2) (instTTy hrB trueITTy Obj.zeroTy) (appETy hkf trueITTy) Obj.zeroTy,
        liftT_appE (litTy 2) hkf trueITTy Obj.zeroTy, liftT_trueIT (litTy 2) Obj.zeroTy]
    have himp_i := instT_imp_Ev_Ev_appTT_rw (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hkf (litTy 2)
      (hL3_ hkD hkf)
      (instT_bvarE_lt Obj.zeroTy hkf (litTy 2) (zero_lt_succ (litTy 1)))
      hstep2
      (instT_bvarE_lt (litTy 1) hkf (litTy 2) (lit_lt (by decide)))
      (instT_bvarE_lt Obj.zeroTy hkf (litTy 2) (zero_lt_succ (litTy 1)))
    orw_ [hinst_rB, hlam_i, instT_natCode hkf Obj.zeroTy, hpi_i, instT_natCode hkf (litTy 1), himp_i]
  have hty : Thm env Γ (instT predTyCode kf zero =ₒ predTyCode) := instT_predTyCode hkf Obj.zeroTy
  exact bcongr (Thm.refl hΔ) (Thm.refl (by otype)) hrhs hty hb

set_option maxHeartbeats 3200000 in
/-- Beta-reduction of `appE (rzPiLargeT kD rD kB rB) kf` to `krPiPropLargeT kD rD (appE rB (appE (liftT 1 kf 0) (bvarE 0)))`!
This reduces BOTH intro and elim for `rzPiLargeT` directly to `krPiPropLargeT`! -/
theorem BDeriv_app_rzPiLargeT_eq_krPiPropLargeT {Δ kD rD kB rB uD uB kf : VExpr}
    (hΔ : Tm env Γ Δ) (hkD : Tm env Γ kD) (hrD : Tm env Γ rD) (hkB : Tm env Γ kB) (hrB : Tm env Γ rB)
    (huD : Tm env Γ uD) (_huB : Tm env Γ uB) (hkf : Tm env Γ kf)
    (hluD : Thm env Γ (le1T uD =ₒ zero)) (_hluB : Thm env Γ (le1T uB =ₒ zero))
    (hdD : Thm env Γ (BDeriv natT Δ kD kD (sortE uD)))
    (hdrD : Thm env Γ (BDeriv natT Δ rD rD (piE kD predTyCode)))
    (_hdB : Thm env Γ (BDeriv natT (S (pair kD Δ)) kB kB (sortE uB)))
    (hdrB : Thm env Γ (BDeriv natT (S (pair kD Δ)) rB rB (piE kB predTyCode)))
    (hdkf : Thm env Γ (BDeriv natT Δ kf kf (piE kD kB))) :
    Thm env Γ (BDeriv natT Δ
      (appE (rzPiLargeT kD rD kB rB) kf)
      (krPiPropLargeT kD rD (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero))))
      predTyCode) := by
  let F := piE kD kB
  let g1 := S (pair F Δ)
  let g2 := S (pair natCode g1)
  let g3 := S (pair (liftT (lit 2) kD zero) g2)
  let g4 := S (pair natCode g3)
  have hdD2 : Thm env Γ (BDeriv natT g2 (liftT (lit 2) kD zero) (liftT (lit 2) kD zero) (sortE uD)) := by
    have w1 := bcongr_ty (liftT_sortE (litTy 1) huD Obj.zeroTy) (bweak1_cons F hΔ (by otype) hkD hkD (by otype) hdD)
    have w2 := by refine bcongr_ty (liftT_sortE (litTy 1) huD Obj.zeroTy) (bweak1_cons natCode ?_ natCodeTy ?_ ?_ ?_ w1); all_goals otype
    exact bcongr (Thm.refl (by otype)) (lift2_eq_lift11 hkD) (lift2_eq_lift11 hkD) (Thm.refl (by otype)) w2
  have hdrD4 : Thm env Γ (BDeriv natT g4 (liftT (lit 4) rD zero) (liftT (lit 4) rD zero) (piE (liftT (lit 4) kD zero) predTyCode)) := by
    have w1 := bcongr_ty (liftT_piE_pred (litTy 1) hkD) (bweak1_cons F hΔ (by otype) hrD hrD (by otype) hdrD)
    have w2 := by
      refine bcongr_ty (liftT_piE_pred_11 hkD)
        (bweak1_cons natCode ?_ natCodeTy ?_ ?_ ?_ w1)
      all_goals otype
    have w2' := by refine bcongr (Thm.refl ?_) (lift2_eq_lift11 hrD) (lift2_eq_lift11 hrD) (Thm.refl ?_) w2; all_goals otype
    have w3 := by
      refine bcongr_ty (liftT_piE_pred_12 hkD)
        (bweak1_cons (liftT (lit 2) kD zero) ?_ ?_ ?_ ?_ ?_ w2')
      all_goals otype
    have w3' := by refine bcongr (Thm.refl ?_) (lift3_eq_lift12 hrD) (lift3_eq_lift12 hrD) (Thm.refl ?_) w3; all_goals otype
    have w4 := by
      refine bcongr_ty (liftT_piE_pred_13 hkD)
        (bweak1_cons natCode ?_ natCodeTy ?_ ?_ ?_ w3')
      all_goals otype
    exact bcongr (Thm.refl (by otype)) (lift4_eq_lift13 hrD) (lift4_eq_lift13 hrD) (Thm.refl (by otype)) w4
  have hbx1 : Thm env Γ (BDeriv natT g4 (bvarE (lit 1)) (bvarE (lit 1)) (liftT (lit 4) kD zero)) := by
    have hlk0 : Thm env Γ (lookT g3 zero =ₒ S (liftT (lit 3) kD zero)) := by
      dsimp only [g3]; orw_ [lookT_cons_zero (liftTTy (litTy 2) hkD Obj.zeroTy) (by otype : Tm env Γ g2), lift3_eq_lift12 hkD]
    have hlk1 : Thm env Γ (lookT g4 (lit 1) =ₒ S (liftT (lit 4) kD zero)) := by
      dsimp only [g4]; orw_ [lookT_cons_lit1 natCodeTy (by otype : Tm env Γ g3) (liftTTy (litTy 3) hkD Obj.zeroTy) hlk0, lift4_eq_lift13 hkD]
    exact bbvar hlk1
  have hrD_app := by
    refine bcongr_ty (instT_predTyCode (bvarETy (litTy 1)) Obj.zeroTy)
      (BDeriv_appDF_piE ?_ ?_ predTyCodeTy ?_ ?_ ?_ ?_ hdrD4 hbx1)
    all_goals otype
  have hEv1 := by refine BDeriv_EvT_defeq ?_ ?_ ?_ ?_ ?_ hrD_app (bvar_nat0 g3 ?_); all_goals otype
  have hrB_w1 := bweak1 (by otype : Tm env Γ F) (litTy 1) hdrB
  have hins1 : Thm env Γ (insCtxT F (S (pair kD Δ)) (lit 1) =ₒ S (pair (liftT (lit 1) kD zero) g1)) := by
    dsimp only [g1]; exact insCtxT_cons_lit1 (piETy hkD hkB) hkD hΔ
  have hrB_w1' := bcongr_ctx hins1 hrB_w1
  have hrB_w2 := bweak1 natCodeTy (litTy 1) hrB_w1'
  have hins2 : Thm env Γ (insCtxT natCode (S (pair (liftT (lit 1) kD zero) g1)) (lit 1) =ₒ g3) := by
    dsimp only [g3, g2]; orw_ [insCtxT_cons_lit1 natCodeTy (liftTTy (litTy 1) hkD Obj.zeroTy) (by otype : Tm env Γ g1), lift2_eq_lift11 hkD]
  have hpi_rB2 : Thm env Γ (liftT (lit 1) (liftT (lit 1) (piE kB predTyCode) (lit 1)) (lit 1) =ₒ
      piE (liftT (lit 2) kB (lit 1)) predTyCode) := by
    have h1 := liftT_piE (litTy 1) hkB predTyCodeTy (litTy 1)
    rw [show S (lit 1) = lit 2 from rfl] at h1
    have h2 := liftT_piE (litTy 1) (liftTTy (litTy 1) hkB (litTy 1)) predTyCodeTy (litTy 1)
    rw [show S (lit 1) = lit 2 from rfl] at h2
    orw_ [h1, liftT_predTyCode (litTy 1) (litTy 2), h2, liftT_predTyCode (litTy 1) (litTy 2), liftT1_liftT1_1 hkB]
  have hrB_w2' := bcongr hins2 (liftT1_liftT1_1 hrB) (liftT1_liftT1_1 hrB) hpi_rB2 hrB_w2
  have hrB_w3 := by
    refine bcongr_ty (liftT_piE_pred (litTy 1) (liftTTy (litTy 2) hkB (litTy 1)))
      (bweak1_cons natCode ?_ natCodeTy ?_ ?_ ?_ hrB_w2')
    all_goals otype
  have hbf3 : Thm env Γ (BDeriv natT g4 (bvarE (lit 3)) (bvarE (lit 3)) (piE (liftT (lit 4) kD zero) (liftT (lit 4) kB (lit 1)))) := by
    have hlk0 := lookT_cons_zero (by otype : Tm env Γ F) hΔ
    have hlk1 : Thm env Γ (lookT g2 (lit 1) =ₒ S (liftT (lit 2) F zero)) := by
      dsimp only [g2, g1]; orw_ [lookT_cons_lit1 natCodeTy (by otype) (by otype) hlk0, lift2_eq_lift11 (by otype)]
    have hlk2 : Thm env Γ (lookT g3 (lit 2) =ₒ S (liftT (lit 3) F zero)) := by
      dsimp only [g3, g2]; orw_ [lookT_cons_lit2 (by otype) (by otype) (by otype) hlk1, lift3_eq_lift12 (by otype)]
    have hlk3 : Thm env Γ (lookT g4 (lit 3) =ₒ S (piE (liftT (lit 4) kD zero) (liftT (lit 4) kB (lit 1)))) := by
      dsimp only [g4, g3]; orw_ [lookT_cons_lit3 natCodeTy (by otype) (by otype) hlk2, lift4_eq_lift13 (by otype)]
      unfold F
      have hpi := liftT_piE (litTy 4) hkD hkB Obj.zeroTy
      rw [show S zero = lit 1 from rfl] at hpi
      orw_ [hpi]
    exact bbvar hlk3
  have hbf_app := by refine BDeriv_appDF_piE ?_ ?_ ?_ ?_ ?_ ?_ ?_ hbf3 hbx1; all_goals otype
  have hbf_ty : Thm env Γ (instT (liftT (lit 4) kB (lit 1)) (bvarE (lit 1)) zero =ₒ liftT (lit 1) (liftT (lit 2) kB (lit 1)) zero) := by
    have hib : Thm env Γ (instT (liftT (lit 1) (liftT (lit 2) kB (lit 1)) (lit 1)) (bvarE zero) zero =ₒ liftT (lit 2) kB (lit 1)) := by
      have h := (instT_liftT_bvar0 (env := env)).weak0 (Γ := Γ)
      have s := Thm.allE (Thm.allE h (by otype : Tm env Γ (liftT (lit 2) kB (lit 1)))) Obj.zeroTy; onorm_c at s
      unfold bvarE tagT; exact s
    have hlif : Thm env Γ (liftT (lit 1) (instT (liftT (lit 1) (liftT (lit 2) kB (lit 1)) (lit 1)) (bvarE zero) zero) zero =ₒ
        instT (liftT (lit 1) (liftT (lit 1) (liftT (lit 2) kB (lit 1)) (lit 1)) (lit 1)) (liftT (lit 1) (bvarE zero) zero) zero) := by
      have h0 := liftT_instT (by otype : Tm env Γ (liftT (lit 1) (liftT (lit 2) kB (lit 1)) (lit 1))) (by otype : Tm env Γ (bvarE zero)) Obj.zeroTy Obj.zeroTy (zero_le Obj.zeroTy)
      rw [show S zero = lit 1 from rfl] at h0
      orw_ [sub_zero Obj.zeroTy] at h0; exact h0
    have hlb0 : Thm env Γ (liftT (lit 1) (bvarE zero) zero =ₒ bvarE (lit 1)) := by
      orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
    have hll : Thm env Γ (liftT (lit 1) (liftT (lit 1) (liftT (lit 2) kB (lit 1)) (lit 1)) (lit 1) =ₒ liftT (lit 4) kB (lit 1)) := by
      orw_ [liftT1_liftT2_1 hkB, liftT1_liftT3_1 hkB]
    orw_ [← hll, ← hlb0, ← hlif, hib]
  have hrB_app := by
    refine bcongr_ty (instT_predTyCode (appETy (bvarETy (litTy 3)) (bvarETy (litTy 1))) Obj.zeroTy)
      (BDeriv_appDF_piE ?_ ?_ predTyCodeTy ?_ ?_ ?_ ?_ hrB_w3 (bcongr_ty hbf_ty hbf_app))
    all_goals otype
  have hEv2 := by
    refine BDeriv_EvT_defeq ?_ ?_ ?_ ?_ ?_ hrB_app
      (BDeriv_appTT_defeq ?_ ?_ ?_ ?_ ?_ (bvar_nat2 g1 natCode (liftT (lit 2) kD zero) ?_ natCodeTy ?_) (bvar_nat0 g3 ?_))
    all_goals otype
  have hEv2w := by refine bcongr_ty lift1_lit1 (bweak1_cons (EvT (appE (liftT (lit 4) rD zero) (bvarE (lit 1))) (bvarE zero)) ?_ ?_ ?_ ?_ (litTy 1) hEv2); all_goals otype
  have himp := by refine BDeriv_pi_prop ?_ ?_ ?_ ?_ ?_ Obj.zeroTy le1T_zero (bcongr_ty (osymm tag7_1_zero) hEv1) hEv2w; all_goals otype
  have hall := by refine BDeriv_pi_prop ?_ natCodeTy natCodeTy ?_ ?_ lvl1CodeTy le1T_lvl1 (BDeriv_natCode_ty ?_) himp; all_goals otype
  have hpiD := by refine BDeriv_pi_prop ?_ ?_ ?_ ?_ ?_ huD hluD hdD2 hall; all_goals otype
  have hlamN := by refine BDeriv.lamDF ?_ lvl1CodeTy natCodeTy natCodeTy ?_ ?_ (litTy 1) (BDeriv_natCode_ty ?_) hpiD; all_goals otype
  have hpty : Thm env Γ (piE natCode (lit 1) =ₒ predTyCode) := osymm predTyCode_eq_pi
  have hlamN_ty := bcongr_ty hpty hlamN (he1 := by otype) (he2 := by otype)
  have hb := BDeriv.beta hΔ (by otype) (by otype) predTyCodeTy hkf hlamN_ty hdkf
  have hrhs : Thm env Γ (instT (lamE natCode (piE (liftT (lit 2) kD zero) (allE (impE
      (EvT (appE (liftT (lit 4) rD zero) (bvarE (lit 1))) (bvarE zero))
      (EvT (appE (liftT (lit 1) (liftT (lit 2) rB (lit 1)) zero) (appE (bvarE (lit 3)) (bvarE (lit 1))))
           (appTT (bvarE (lit 2)) (bvarE zero))))))) kf zero =ₒ
      krPiPropLargeT kD rD (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero)))) := by
    unfold krPiPropLargeT lamE allE
    have hrB_i : Thm env Γ (instT (liftT (lit 1) (liftT (lit 2) rB (lit 1)) zero) kf (lit 3) =ₒ liftT (lit 1) (liftT (lit 1) rB (lit 1)) zero) := by
      have h1 : Thm env Γ (instT (liftT (lit 1) (liftT (lit 2) rB (lit 1)) zero) kf (lit 3) =ₒ liftT (lit 1) (instT (liftT (lit 2) rB (lit 1)) kf (lit 2)) zero) := by
        rw [show lit 3 = S (lit 2) from rfl]
        exact instT_liftT_lo (liftTTy (litTy 2) hrB (litTy 1)) hkf Obj.zeroTy (litTy 2) (zero_le (litTy 2))
      have h2 : Thm env Γ (instT (liftT (lit 2) rB (lit 1)) kf (lit 2) =ₒ liftT (lit 1) rB (lit 1)) := by
        orw_ [← liftT1_liftT1_1 hrB]
        rw [show lit 2 = S (lit 1) from rfl]
        orw_ [instT_liftT_lo (liftTTy (litTy 1) hrB (litTy 1)) hkf (litTy 1) (litTy 1) (le_refl (litTy 1)),
          instT_liftT_self hrB hkf (litTy 1)]
      orw_ [h1, h2]
    have hkf_l : Thm env Γ (liftT (lit 1) (liftT (lit 1) (liftT (lit 1) kf zero) (lit 1)) zero =ₒ liftT (lit 3) kf zero) := by
      have h1 : Thm env Γ (liftT (lit 1) (liftT (lit 1) kf zero) (lit 1) =ₒ liftT (lit 2) kf zero) := by
        have h := liftT_liftT_absorb (litTy 1) hkf Obj.zeroTy (litTy 1) (zero_le (litTy 1)) (by orw_ [zero_add]; exact le_refl (litTy 1))
        rw [show S (lit 1) = lit 2 from rfl] at h; exact h
      orw_ [h1, lift3_eq_lift12 hkf]
    have hlam_i := instT_lam natCodeTy (by otype : Tm env Γ (piE (liftT (lit 2) kD zero) (piE natCode (impE
      (EvT (appE (liftT (lit 4) rD zero) (bvarE (lit 1))) (bvarE zero))
      (EvT (appE (liftT (lit 1) (liftT (lit 2) rB (lit 1)) zero) (appE (bvarE (lit 3)) (bvarE (lit 1))))
           (appTT (bvarE (lit 2)) (bvarE zero))))))) hkf Obj.zeroTy
    rw [show S zero = lit 1 from rfl] at hlam_i
    have hpi1_i := instT_piE (liftTTy (litTy 2) hkD Obj.zeroTy) (by otype : Tm env Γ (piE natCode (impE
      (EvT (appE (liftT (lit 4) rD zero) (bvarE (lit 1))) (bvarE zero))
      (EvT (appE (liftT (lit 1) (liftT (lit 2) rB (lit 1)) zero) (appE (bvarE (lit 3)) (bvarE (lit 1))))
           (appTT (bvarE (lit 2)) (bvarE zero)))))) hkf (litTy 1)
    rw [show S (lit 1) = lit 2 from rfl] at hpi1_i
    have hpi2_i := instT_piE natCodeTy (by otype : Tm env Γ (impE
      (EvT (appE (liftT (lit 4) rD zero) (bvarE (lit 1))) (bvarE zero))
      (EvT (appE (liftT (lit 1) (liftT (lit 2) rB (lit 1)) zero) (appE (bvarE (lit 3)) (bvarE (lit 1))))
           (appTT (bvarE (lit 2)) (bvarE zero))))) hkf (litTy 2)
    rw [show S (lit 2) = lit 3 from rfl] at hpi2_i
    have hstep2 : Thm env Γ (instT (appE (liftT (lit 1) (liftT (lit 2) rB (lit 1)) zero) (appE (bvarE (lit 3)) (bvarE (lit 1)))) kf (lit 3) =ₒ
        liftT (lit 1) (liftT (lit 1) (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero))) (lit 1)) zero) := by
      have ha_lhs : Thm env Γ (instT (appE (liftT (lit 1) (liftT (lit 2) rB (lit 1)) zero) (appE (bvarE (lit 3)) (bvarE (lit 1)))) kf (lit 3) =ₒ
          appE (liftT (lit 1) (liftT (lit 1) rB (lit 1)) zero) (appE (liftT (lit 3) kf zero) (bvarE (lit 1)))) := by
        have h1 := instT_appE (liftTTy (litTy 1) (liftTTy (litTy 2) hrB (litTy 1)) Obj.zeroTy) (appETy (bvarETy (litTy 3)) (bvarETy (litTy 1))) hkf (litTy 3)
        have h2 := instT_appE (bvarETy (litTy 3)) (bvarETy (litTy 1)) hkf (litTy 3)
        orw_ [h1, h2, hrB_i, instT_bvarE_eq hkf (litTy 3), instT_bvarE_lt (litTy 1) hkf (litTy 3) (lit_lt (by decide))]
      have ha_rhs : Thm env Γ (liftT (lit 1) (liftT (lit 1) (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero))) (lit 1)) zero =ₒ
          appE (liftT (lit 1) (liftT (lit 1) rB (lit 1)) zero) (appE (liftT (lit 3) kf zero) (bvarE (lit 1)))) := by
        have h1 := liftT_appE (litTy 1) hrB (appETy (liftTTy (litTy 1) hkf Obj.zeroTy) (bvarETy Obj.zeroTy)) (litTy 1)
        have h2 := liftT_appE (litTy 1) (liftTTy (litTy 1) hkf Obj.zeroTy) (bvarETy Obj.zeroTy) (litTy 1)
        have h3 := liftT_appE (litTy 1) (liftTTy (litTy 1) hrB (litTy 1)) (appETy (liftTTy (litTy 1) (liftTTy (litTy 1) hkf Obj.zeroTy) (litTy 1)) (bvarETy Obj.zeroTy)) Obj.zeroTy
        have h4 := liftT_appE (litTy 1) (liftTTy (litTy 1) (liftTTy (litTy 1) hkf Obj.zeroTy) (litTy 1)) (bvarETy Obj.zeroTy) Obj.zeroTy
        orw_ [h1, h2, liftT_bvarE_lt (litTy 1) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy), h3, h4,
          hkf_l, liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
      orw_ [ha_lhs, ha_rhs]
    have himp_i : Thm env Γ (instT (impE
        (EvT (appE (liftT (lit 4) rD zero) (bvarE (lit 1))) (bvarE zero))
        (EvT (appE (liftT (lit 1) (liftT (lit 2) rB (lit 1)) zero) (appE (bvarE (lit 3)) (bvarE (lit 1))))
             (appTT (bvarE (lit 2)) (bvarE zero)))) kf (lit 3) =ₒ
        impE (EvT (appE (liftT (lit 3) rD zero) (bvarE (lit 1))) (bvarE zero))
          (EvT (liftT (lit 1) (liftT (lit 1) (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero))) (lit 1)) zero)
               (appTT (bvarE (lit 2)) (bvarE zero)))) :=
      instT_imp_Ev_Ev_appTT_rw (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hkf (litTy 3)
        (by orw_ [instT_appE (by otype) (by otype) hkf (litTy 3), hL4_ hrD hkf, instT_bvarE_lt (litTy 1) hkf (litTy 3) (lit_lt (by decide))])
        (instT_bvarE_lt Obj.zeroTy hkf (litTy 3) (zero_lt_succ (litTy 2)))
        hstep2
        (instT_bvarE_lt (litTy 2) hkf (litTy 3) (lit_lt (by decide)))
        (instT_bvarE_lt Obj.zeroTy hkf (litTy 3) (zero_lt_succ (litTy 2)))
    orw_ [hlam_i, instT_natCode hkf Obj.zeroTy]
    orw_ [hpi1_i, hL2_ hkD hkf]
    orw_ [hpi2_i, instT_natCode hkf (litTy 2), himp_i]
  have hty : Thm env Γ (instT predTyCode kf zero =ₒ predTyCode) := instT_predTyCode hkf Obj.zeroTy
  exact bcongr (Thm.refl hΔ) (Thm.refl (by otype)) hrhs hty hb

/-- Elimination for `rzPiSmallT` (3 lines from `BDeriv_app_rzPiSmallT_eq_krPiPropSmallT` + `BInhabT_Ev_krPiPropSmallT_elim`!). -/
theorem BInhabT_Ev_rzPiSmallT_elim {Δ kD kB rB uB kf f a : VExpr}
    (hΔ : Tm env Γ Δ) (hkD : Tm env Γ kD) (hkB : Tm env Γ kB) (hrB : Tm env Γ rB) (huB : Tm env Γ uB)
    (hkf : Tm env Γ kf) (hf : Tm env Γ f) (ha : Tm env Γ a)
    (hluB : Thm env Γ (le1T uB =ₒ zero))
    (hdD : Thm env Γ (BDeriv natT Δ kD kD predTyCode))
    (hdB : Thm env Γ (BDeriv natT (S (pair trueST Δ)) kB kB (sortE uB)))
    (hdrB : Thm env Γ (BDeriv natT (S (pair trueST Δ)) rB rB (piE kB predTyCode)))
    (hdkf : Thm env Γ (BDeriv natT Δ kf kf (piE trueST kB)))
    (hdf : Thm env Γ (BDeriv natT Δ f f natCode)) (hda : Thm env Γ (BDeriv natT Δ a a natCode))
    (hevF : Thm env Γ (BInhabT Δ (EvT (appE (rzPiSmallT kD kB rB) kf) f)))
    (hevA : Thm env Γ (BInhabT Δ (EvT kD a))) :
    Thm env Γ (BInhabT Δ (EvT (appE (instT rB trueIT zero) (appE kf trueIT)) (appTT f a))) := by
  have hred := BDeriv_app_rzPiSmallT_eq_krPiPropSmallT hΔ hkD hkB hrB huB hkf hluB hdD hdB hdrB hdkf
  have hkf1 : Thm env Γ (BDeriv natT (S (pair trueST Δ)) (appE (liftT (lit 1) kf zero) (bvarE zero)) (appE (liftT (lit 1) kf zero) (bvarE zero)) kB) := by
    have hwty : Thm env Γ (liftT (lit 1) (piE trueST kB) zero =ₒ piE trueST (liftT (lit 1) kB (lit 1))) := by
      have hpi := liftT_piE (litTy 1) trueSTTy hkB Obj.zeroTy
      rw [show S zero = lit 1 from rfl] at hpi
      orw_ [hpi, liftT_trueST (litTy 1) Obj.zeroTy]
    have w := bcongr_ty hwty (bweak1_cons trueST hΔ trueSTTy hkf hkf (by otype) hdkf)
    have hlk : Thm env Γ (lookT (S (pair trueST Δ)) zero =ₒ S trueST) := by
      orw_ [lookT_cons_zero trueSTTy hΔ, liftT_trueST (litTy 1) Obj.zeroTy]
    have ha0 := by refine BDeriv_appDF_piE ?_ trueSTTy ?_ ?_ ?_ ?_ ?_ w (bbvar hlk); all_goals otype
    have hbi : Thm env Γ (instT (liftT (lit 1) kB (lit 1)) (bvarE zero) zero =ₒ kB) := by
      have h := (instT_liftT_bvar0 (env := env)).weak0 (Γ := Γ)
      have s := Thm.allE (Thm.allE h hkB) Obj.zeroTy; onorm_c at s
      unfold bvarE tagT; exact s
    exact bcongr_ty hbi ha0
  have hd_rBapp : Thm env Γ (BDeriv natT (S (pair trueST Δ)) (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero)))
      (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero))) predTyCode) :=
    bcongr_ty (instT_predTyCode (appETy (liftTTy (litTy 1) hkf Obj.zeroTy) (bvarETy Obj.zeroTy)) Obj.zeroTy)
      (BDeriv_appDF_piE (by otype) hkB predTyCodeTy hrB hrB (by otype) (by otype) hdrB hkf1)
  have hevF' := by refine BInhabT_Ev_defeq hΔ ?_ ?_ hf hf hred hdf hevF; all_goals otype
  have hres := by refine BInhabT_Ev_krPiPropSmallT_elim hΔ hkD ?_ hf ha hdD hd_rBapp hdf hda hevF' hevA; all_goals otype
  have hinst_eq : Thm env Γ (instT (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero))) trueIT zero =ₒ
      appE (instT rB trueIT zero) (appE kf trueIT)) := by
    orw_ [instT_appE hrB (by otype) trueITTy Obj.zeroTy, instT_appE (by otype) (by otype) trueITTy Obj.zeroTy,
      instT_liftT_self hkf trueITTy Obj.zeroTy, instT_bvarE_eq trueITTy Obj.zeroTy, liftT_zero_n trueITTy Obj.zeroTy]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) (by orw_ [hinst_eq]) hres

/-- Introduction for `rzPiSmallT`. -/
theorem BInhabT_Ev_rzPiSmallT_intro {Δ kD kB rB uB kf f : VExpr}
    (hΔ : Tm env Γ Δ) (hkD : Tm env Γ kD) (hkB : Tm env Γ kB) (hrB : Tm env Γ rB) (huB : Tm env Γ uB)
    (hkf : Tm env Γ kf) (hf : Tm env Γ f)
    (hluB : Thm env Γ (le1T uB =ₒ zero))
    (hdD : Thm env Γ (BDeriv natT Δ kD kD predTyCode))
    (hdB : Thm env Γ (BDeriv natT (S (pair trueST Δ)) kB kB (sortE uB)))
    (hdrB : Thm env Γ (BDeriv natT (S (pair trueST Δ)) rB rB (piE kB predTyCode)))
    (hdkf : Thm env Γ (BDeriv natT Δ kf kf (piE trueST kB)))
    (hdf : Thm env Γ (BDeriv natT Δ f f natCode))
    (hval : Thm env Γ (BInhabT Δ (EvalTT f f)))
    (hbody : Thm env Γ (BInhabT
      (S (pair (EvT (liftT (lit 1) kD zero) (bvarE zero)) (S (pair natCode Δ))))
      (EvT (liftT (lit 2) (appE (instT rB trueIT zero) (appE kf trueIT)) zero) (appTT (liftT (lit 2) f zero) (bvarE (lit 1)))))) :
    Thm env Γ (BInhabT Δ (EvT (appE (rzPiSmallT kD kB rB) kf) f)) := by
  have hred := BDeriv_app_rzPiSmallT_eq_krPiPropSmallT hΔ hkD hkB hrB huB hkf hluB hdD hdB hdrB hdkf
  have hkf1 : Thm env Γ (BDeriv natT (S (pair trueST Δ)) (appE (liftT (lit 1) kf zero) (bvarE zero)) (appE (liftT (lit 1) kf zero) (bvarE zero)) kB) := by
    have hwty : Thm env Γ (liftT (lit 1) (piE trueST kB) zero =ₒ piE trueST (liftT (lit 1) kB (lit 1))) := by
      have hpi := liftT_piE (litTy 1) trueSTTy hkB Obj.zeroTy
      rw [show S zero = lit 1 from rfl] at hpi
      orw_ [hpi, liftT_trueST (litTy 1) Obj.zeroTy]
    have w := bcongr_ty hwty (bweak1_cons trueST hΔ trueSTTy hkf hkf (by otype) hdkf)
    have hlk : Thm env Γ (lookT (S (pair trueST Δ)) zero =ₒ S trueST) := by
      orw_ [lookT_cons_zero trueSTTy hΔ, liftT_trueST (litTy 1) Obj.zeroTy]
    have ha0 := by refine BDeriv_appDF_piE ?_ trueSTTy ?_ ?_ ?_ ?_ ?_ w (bbvar hlk); all_goals otype
    have hbi : Thm env Γ (instT (liftT (lit 1) kB (lit 1)) (bvarE zero) zero =ₒ kB) := by
      have h := (instT_liftT_bvar0 (env := env)).weak0 (Γ := Γ)
      have s := Thm.allE (Thm.allE h hkB) Obj.zeroTy; onorm_c at s
      unfold bvarE tagT; exact s
    exact bcongr_ty hbi ha0
  have hd_rBapp : Thm env Γ (BDeriv natT (S (pair trueST Δ)) (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero)))
      (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero))) predTyCode) :=
    bcongr_ty (instT_predTyCode (appETy (liftTTy (litTy 1) hkf Obj.zeroTy) (bvarETy Obj.zeroTy)) Obj.zeroTy)
      (BDeriv_appDF_piE (by otype) hkB predTyCodeTy hrB hrB (by otype) (by otype) hdrB hkf1)
  have hinst_eq : Thm env Γ (instT (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero))) trueIT zero =ₒ
      appE (instT rB trueIT zero) (appE kf trueIT)) := by
    orw_ [instT_appE hrB (by otype) trueITTy Obj.zeroTy, instT_appE (by otype) (by otype) trueITTy Obj.zeroTy,
      instT_liftT_self hkf trueITTy Obj.zeroTy, instT_bvarE_eq trueITTy Obj.zeroTy, liftT_zero_n trueITTy Obj.zeroTy]
  have hbody_eq : Thm env Γ (EvT (liftT (lit 2) (appE (instT rB trueIT zero) (appE kf trueIT)) zero)
        (appTT (liftT (lit 2) f zero) (bvarE (lit 1))) =ₒ
      EvT (liftT (lit 2) (instT (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero))) trueIT zero) zero)
        (appTT (liftT (lit 2) f zero) (bvarE (lit 1)))) := by orw_ [hinst_eq]
  have hbody' := BInhabT_congr (by otype) (by otype) (by otype) (by otype) (Thm.refl (by otype)) hbody_eq hbody
  have hkr := BInhabT_Ev_krPiPropSmallT_intro hΔ hkD (by otype) hf hdD hd_rBapp hdf hval hbody'
  exact BInhabT_Ev_defeq hΔ (by otype) (by otype) hf hf (BDeriv.symm hΔ (by otype) (by otype) predTyCodeTy hred) hdf hkr

/-- Elimination for `rzPiLargeT`. -/
theorem BInhabT_Ev_rzPiLargeT_elim {Δ kD rD kB rB uD uB kf f ka a : VExpr}
    (hΔ : Tm env Γ Δ) (hkD : Tm env Γ kD) (hrD : Tm env Γ rD) (hkB : Tm env Γ kB) (hrB : Tm env Γ rB)
    (huD : Tm env Γ uD) (huB : Tm env Γ uB) (hkf : Tm env Γ kf) (hf : Tm env Γ f) (hka : Tm env Γ ka) (ha : Tm env Γ a)
    (hluD : Thm env Γ (le1T uD =ₒ zero)) (hluB : Thm env Γ (le1T uB =ₒ zero))
    (hdD : Thm env Γ (BDeriv natT Δ kD kD (sortE uD)))
    (hdrD : Thm env Γ (BDeriv natT Δ rD rD (piE kD predTyCode)))
    (hdB : Thm env Γ (BDeriv natT (S (pair kD Δ)) kB kB (sortE uB)))
    (hdrB : Thm env Γ (BDeriv natT (S (pair kD Δ)) rB rB (piE kB predTyCode)))
    (hdkf : Thm env Γ (BDeriv natT Δ kf kf (piE kD kB)))
    (hdf : Thm env Γ (BDeriv natT Δ f f natCode))
    (hdka : Thm env Γ (BDeriv natT Δ ka ka kD)) (hda : Thm env Γ (BDeriv natT Δ a a natCode))
    (hevF : Thm env Γ (BInhabT Δ (EvT (appE (rzPiLargeT kD rD kB rB) kf) f)))
    (hevA : Thm env Γ (BInhabT Δ (EvT (appE rD ka) a))) :
    Thm env Γ (BInhabT Δ (EvT (appE (instT rB ka zero) (appE kf ka)) (appTT f a))) := by
  have hred := BDeriv_app_rzPiLargeT_eq_krPiPropLargeT hΔ hkD hrD hkB hrB huD huB hkf hluD hluB hdD hdrD hdB hdrB hdkf
  have hkf1 : Thm env Γ (BDeriv natT (S (pair kD Δ)) (appE (liftT (lit 1) kf zero) (bvarE zero)) (appE (liftT (lit 1) kf zero) (bvarE zero)) kB) := by
    have hpi := liftT_piE (litTy 1) hkD hkB Obj.zeroTy
    rw [show S zero = lit 1 from rfl] at hpi
    have w := bcongr_ty hpi (bweak1_cons kD hΔ hkD hkf hkf (by otype) hdkf)
    have ha0 := by refine BDeriv_appDF_piE ?_ ?_ ?_ ?_ ?_ ?_ ?_ w (bbvar (lookT_cons_zero hkD hΔ)); all_goals otype
    have hbi : Thm env Γ (instT (liftT (lit 1) kB (lit 1)) (bvarE zero) zero =ₒ kB) := by
      have h := (instT_liftT_bvar0 (env := env)).weak0 (Γ := Γ)
      have s := Thm.allE (Thm.allE h hkB) Obj.zeroTy; onorm_c at s
      unfold bvarE tagT; exact s
    exact bcongr_ty hbi ha0
  have hd_rBapp : Thm env Γ (BDeriv natT (S (pair kD Δ)) (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero)))
      (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero))) predTyCode) :=
    bcongr_ty (instT_predTyCode (appETy (liftTTy (litTy 1) hkf Obj.zeroTy) (bvarETy Obj.zeroTy)) Obj.zeroTy)
      (BDeriv_appDF_piE (by otype) hkB predTyCodeTy hrB hrB (by otype) (by otype) hdrB hkf1)
  have hevF' := by refine BInhabT_Ev_defeq hΔ ?_ ?_ hf hf hred hdf hevF; all_goals otype
  have hres := by refine BInhabT_Ev_krPiPropLargeT_elim hΔ hkD hrD ?_ huD hf hka ha hluD hdD hdrD hd_rBapp hdf hdka hda hevF' hevA; all_goals otype
  have hinst_eq : Thm env Γ (instT (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero))) ka zero =ₒ
      appE (instT rB ka zero) (appE kf ka)) := by
    orw_ [instT_appE hrB (by otype) hka Obj.zeroTy, instT_appE (by otype) (by otype) hka Obj.zeroTy,
      instT_liftT_self hkf hka Obj.zeroTy, instT_bvarE_eq hka Obj.zeroTy, liftT_zero_n hka Obj.zeroTy]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) (by orw_ [hinst_eq]) hres

/-- Introduction for `rzPiLargeT`. -/
theorem BInhabT_Ev_rzPiLargeT_intro {Δ kD rD kB rB uD uB kf f : VExpr}
    (hΔ : Tm env Γ Δ) (hkD : Tm env Γ kD) (hrD : Tm env Γ rD) (hkB : Tm env Γ kB) (hrB : Tm env Γ rB)
    (huD : Tm env Γ uD) (huB : Tm env Γ uB) (hkf : Tm env Γ kf) (hf : Tm env Γ f)
    (hluD : Thm env Γ (le1T uD =ₒ zero)) (hluB : Thm env Γ (le1T uB =ₒ zero))
    (hdD : Thm env Γ (BDeriv natT Δ kD kD (sortE uD)))
    (hdrD : Thm env Γ (BDeriv natT Δ rD rD (piE kD predTyCode)))
    (hdB : Thm env Γ (BDeriv natT (S (pair kD Δ)) kB kB (sortE uB)))
    (hdrB : Thm env Γ (BDeriv natT (S (pair kD Δ)) rB rB (piE kB predTyCode)))
    (hdkf : Thm env Γ (BDeriv natT Δ kf kf (piE kD kB)))
    (hdf : Thm env Γ (BDeriv natT Δ f f natCode))
    (hval : Thm env Γ (BInhabT Δ (EvalTT f f)))
    (hbody : Thm env Γ (BInhabT
      (S (pair (EvT (appE (liftT (lit 2) rD zero) (bvarE (lit 1))) (bvarE zero))
        (S (pair natCode (S (pair kD Δ))))))
      (EvT (appE (liftT (lit 2) rB zero) (appE (liftT (lit 3) kf zero) (bvarE (lit 2))))
           (appTT (liftT (lit 3) f zero) (bvarE (lit 1)))))) :
    Thm env Γ (BInhabT Δ (EvT (appE (rzPiLargeT kD rD kB rB) kf) f)) := by
  have hred := BDeriv_app_rzPiLargeT_eq_krPiPropLargeT hΔ hkD hrD hkB hrB huD huB hkf hluD hluB hdD hdrD hdB hdrB hdkf
  have hkf1 : Thm env Γ (BDeriv natT (S (pair kD Δ)) (appE (liftT (lit 1) kf zero) (bvarE zero)) (appE (liftT (lit 1) kf zero) (bvarE zero)) kB) := by
    have hpi := liftT_piE (litTy 1) hkD hkB Obj.zeroTy
    rw [show S zero = lit 1 from rfl] at hpi
    have w := bcongr_ty hpi (bweak1_cons kD hΔ hkD hkf hkf (by otype) hdkf)
    have ha0 := by refine BDeriv_appDF_piE ?_ ?_ ?_ ?_ ?_ ?_ ?_ w (bbvar (lookT_cons_zero hkD hΔ)); all_goals otype
    have hbi : Thm env Γ (instT (liftT (lit 1) kB (lit 1)) (bvarE zero) zero =ₒ kB) := by
      have h := (instT_liftT_bvar0 (env := env)).weak0 (Γ := Γ)
      have s := Thm.allE (Thm.allE h hkB) Obj.zeroTy; onorm_c at s
      unfold bvarE tagT; exact s
    exact bcongr_ty hbi ha0
  have hd_rBapp : Thm env Γ (BDeriv natT (S (pair kD Δ)) (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero)))
      (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero))) predTyCode) :=
    bcongr_ty (instT_predTyCode (appETy (liftTTy (litTy 1) hkf Obj.zeroTy) (bvarETy Obj.zeroTy)) Obj.zeroTy)
      (BDeriv_appDF_piE (by otype) hkB predTyCodeTy hrB hrB (by otype) (by otype) hdrB hkf1)
  have hlift_eq : Thm env Γ (liftT (lit 2) (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero))) zero =ₒ
      appE (liftT (lit 2) rB zero) (appE (liftT (lit 3) kf zero) (bvarE (lit 2)))) := by
    have h21 : Thm env Γ (liftT (lit 2) (liftT (lit 1) kf zero) zero =ₒ liftT (lit 3) kf zero) := by
      orw_ [← lift2_eq_lift11 (by otype), lift2_eq_lift11 hkf, lift3_eq_lift12 hkf]
    orw_ [liftT_appE (litTy 2) hrB (by otype) Obj.zeroTy, liftT_appE (litTy 2) (by otype) (by otype) Obj.zeroTy,
      h21, liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
  have hbt : Thm env Γ (EvT (appE (liftT (lit 2) rB zero) (appE (liftT (lit 3) kf zero) (bvarE (lit 2))))
        (appTT (liftT (lit 3) f zero) (bvarE (lit 1))) =ₒ
      EvT (liftT (lit 2) (appE rB (appE (liftT (lit 1) kf zero) (bvarE zero))) zero)
        (appTT (liftT (lit 3) f zero) (bvarE (lit 1)))) := by orw_ [hlift_eq]
  have hbody' := by refine BInhabT_congr ?_ ?_ ?_ ?_ (Thm.refl ?_) hbt hbody; all_goals otype
  have hkr := by refine BInhabT_Ev_krPiPropLargeT_intro hΔ hkD hrD ?_ huD hf hluD hdD hdrD hd_rBapp hdf hval hbody'; all_goals otype
  exact BInhabT_Ev_defeq hΔ (by otype) (by otype) hf hf (BDeriv.symm hΔ (by otype) (by otype) predTyCodeTy hred) hdf hkr

/-- `Nat.succ` as a function `Nat → Nat` is realized by `litT (numT succCode)`. -/
theorem BInhabT_Ev_rzNat_succ_fn {Δ : VExpr} (hΔ : Tm env Γ Δ) :
    Thm env Γ (BInhabT Δ (EvT (appE (rzPiLargeT natCode rzNatCode natCode rzNatCode) (numT (encExpr Incomplete.succ))) (litT (numT succCode)))) := by
  have hval : Thm env Γ (BInhabT Δ (EvalTT (litT (numT succCode)) (litT (numT succCode)))) := by
    have hc : Thm (bounded natEnv) [] (EvalT (lit succCode) (lit succCode)) :=
      EvalT.congr (numTTy succCode) (litTy succCode) (numTTy succCode) (litTy succCode)
        (numT_lit succCode) (numT_lit succCode) (EvalT_succCode (env := bounded natEnv) (Γ := []))
    have h0 := BInhabT_of_closed hc hΔ
    have hlit := numT_enc_lit_eq_litT_numT (env := env) (Γ := Γ) succCode
    have h1 := osymm (EvalTT_numT (env := env) (Γ := Γ) (lit succCode) (lit succCode)) (EvalTTTy (numTTy _) (numTTy _)) (numTTy _)
    have h2 : Thm env Γ (EvalTT (numT (encExpr (lit succCode))) (numT (encExpr (lit succCode))) =ₒ
        EvalTT (litT (numT succCode)) (litT (numT succCode))) := by orw_ [hlit]
    exact BInhabT_congr hΔ hΔ (numTTy _) (by otype) (Thm.refl hΔ) (Thm.trans (numTTy _) (EvalTTTy (numTTy _) (numTTy _)) (by otype) h1 h2) h0
  have hrz_ty : Thm env Γ (BDeriv natT Δ rzNatCode rzNatCode (piE natCode predTyCode)) := by
    have h := BDeriv_rzNatCode_ty hΔ
    have hrel : Thm env Γ (relTyCode =ₒ piE natCode predTyCode) := by
      unfold relTyCode relTy piE natCode predTyCode; exact numT_enc_forallE nat predTy
    exact bcongr_ty hrel h
  have hrz_ty1 : Thm env Γ (BDeriv natT (S (pair natCode Δ)) rzNatCode rzNatCode (piE natCode predTyCode)) := by
    have h := BDeriv_rzNatCode_ty (by otype : Tm env Γ (S (pair natCode Δ)))
    have hrel : Thm env Γ (relTyCode =ₒ piE natCode predTyCode) := by
      unfold relTyCode relTy piE natCode predTyCode; exact numT_enc_forallE nat predTy
    exact bcongr_ty hrel h
  refine BInhabT_Ev_rzPiLargeT_intro hΔ natCodeTy rzNatCodeTy natCodeTy rzNatCodeTy lvl1CodeTy lvl1CodeTy
    (by otype) (by otype) le1T_lvl1 le1T_lvl1 (BDeriv_natCode_ty hΔ) hrz_ty (BDeriv_natCode_ty (by otype)) hrz_ty1
    (BDeriv_succ_ty hΔ) (BDeriv_litT_ty hΔ (by otype)) hval ?_
  -- Body in `(EvT (appE (liftT 2 rzNatCode 0) (bvarE 1)) (bvarE 0)) :: natCode :: natCode :: Δ`:
  have hrz_cl : rzNat.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) (rzNatTy (env := bounded natEnv) (Γ := []))).1
  have hsc_cl : Incomplete.succ.ClosedN 0 := by simp [Incomplete.succ, VExpr.ClosedN]
  have hhyp0 := bvar_hyp0_ (by otype : Tm env Γ (S (pair natCode (S (pair natCode Δ)))))
    (by otype : Tm env Γ (EvT (appE (liftT (lit 2) rzNatCode zero) (bvarE (lit 1))) (bvarE zero)))
  have hhyp_eq : Thm env Γ (liftT (lit 1) (EvT (appE (liftT (lit 2) rzNatCode zero) (bvarE (lit 1))) (bvarE zero)) zero =ₒ
      EvT (appE rzNatCode (bvarE (lit 2))) (bvarE (lit 1))) := by
    have hrz1 : Thm env Γ (liftT (lit 1) rzNatCode zero =ₒ rzNatCode) := by
      unfold rzNatCode; exact liftT_closed_expr rzNat 0 hrz_cl (litTy 1) Obj.zeroTy (zero_le Obj.zeroTy)
    have hrz2 : Thm env Γ (liftT (lit 2) rzNatCode zero =ₒ rzNatCode) := by
      unfold rzNatCode; exact liftT_closed_expr rzNat 0 hrz_cl (litTy 2) Obj.zeroTy (zero_le Obj.zeroTy)
    orw_ [liftT_EvT (litTy 1) (by otype) (by otype) Obj.zeroTy, liftT_appE (litTy 1) (by otype) (by otype) Obj.zeroTy,
      hrz2, hrz1,
      liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1,
      liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
  have hEv_n := by refine BInhabT_congr ?_ ?_ ?_ ?_ (Thm.refl ?_) hhyp_eq hhyp0; all_goals otype
  have hsucc := by
    refine BInhabT_Ev_rzNat_succ ?_ ?_ ?_
      (bvar_nat2 Δ (EvT (appE (liftT (lit 2) rzNatCode zero) (bvarE (lit 1))) (bvarE zero)) natCode hΔ ?_ natCodeTy)
      (bvar_nat1 (S (pair natCode Δ)) (EvT (appE (liftT (lit 2) rzNatCode zero) (bvarE (lit 1))) (bvarE zero)) ?_ ?_) hEv_n
    all_goals otype
  have hgoal_eq : Thm env Γ (EvT (appE rzNatCode (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 2))))
        (appTT (litT (numT succCode)) (bvarE (lit 1))) =ₒ
      EvT (appE (liftT (lit 2) rzNatCode zero) (appE (liftT (lit 3) (numT (encExpr Incomplete.succ)) zero) (bvarE (lit 2))))
        (appTT (liftT (lit 3) (litT (numT succCode)) zero) (bvarE (lit 1)))) := by
    unfold rzNatCode
    orw_ [liftT_closed_expr rzNat 0 hrz_cl (litTy 2) Obj.zeroTy (zero_le Obj.zeroTy),
      liftT_closed_expr Incomplete.succ 0 hsc_cl (litTy 3) Obj.zeroTy (zero_le Obj.zeroTy),
      Obj.liftT_litT (litTy 3) Obj.zeroTy (by otype)]
  exact BInhabT_congr (by otype) (by otype) (by otype) (by otype) (Thm.refl (by otype)) hgoal_eq hsucc

end PiCombinators

/-! ### Part 4: Universe-Independent `Nat.rec` Realizability (`natRec_ev_ind_c`) -/

section NatRecCombinators
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 3200000

/-- **Universe-independent closed `Nat.rec` realizability theorem**:
for ANY `P : Nat → Nat → Prop` (`relTy`) and ANY codes `ls, m, z, s`:
if `z` realizes `P 0` and `s` realizes `∀ n k, rzNat n k → ∀ y, P n y → P (S n) (appT (appT s k) y)`,
then for every `n, k`, `rzNat n k` implies `Ev (P n) (recApp4 ls m z s k)`.

Instantiating `P` at `kM` handles `Nat.rec.{0}`, and instantiating `P` at
`λ n, appE (appE rM n) (rec.{lM} kM z s n)` handles `Nat.rec.{1}` at **every** target
universe `lM` with `le1T lM = 0`! -/
theorem natRec_ev_ind_c :
    Thm (bounded natEnv) []
      (.forallE relTy (allN 4 (
        Obj.imp (Ev (.app (.bvar 4) zero) (.bvar 1))
        (Obj.imp
          (all (all (Obj.imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
            (all (Obj.imp (Ev (.app (.bvar 7) (.bvar 2)) (.bvar 0))
              (Ev (.app (.bvar 7) (S (.bvar 2))) (EvalPR.appT (EvalPR.appT (.bvar 3) (.bvar 1)) (.bvar 0))))))))
          (all (all (Obj.imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
            (Ev (.app (.bvar 6) (.bvar 1))
              (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 0)))))))))) := by
  refine Thm.relAllI (Thm.allI (Thm.allI (Thm.allI (Thm.allI ?_))))
  -- ctx0 = [s(0), z(1), m(2), ls(3), P(4)]
  let ctx0 := [nat, nat, nat, nat, relTy]
  have hP0 : (bounded natEnv).HasType ctx0 (.bvar 4) relTy := bvR 4
  have hstepT : (bounded natEnv).HasType ctx0
      (all (all (Obj.imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
        (all (Obj.imp (Ev (.app (.bvar 7) (.bvar 2)) (.bvar 0))
          (Ev (.app (.bvar 7) (S (.bvar 2))) (EvalPR.appT (EvalPR.appT (.bvar 3) (.bvar 1)) (.bvar 0)))))))) (.sort .zero) := by
    refine allTy (Γ := ctx0) (allTy (Γ := nat :: ctx0) (impTy (Γ := nat :: nat :: ctx0)
      (EvTy (rzNatAppTy (bvN 1)) (bvN 0))
      (allTy (Γ := nat :: nat :: ctx0) (impTy (Γ := nat :: nat :: nat :: ctx0)
        (EvTy (.app' (bvR 7) (bvN 2) rfl) (bvN 0))
        (EvTy (.app' (bvR 7) (STy (bvN 2)) rfl) (EvalPR.appTTy (EvalPR.appTTy (bvN 3) (bvN 1)) (bvN 0)))))))
  refine Thm.introH (EvTy (.app' hP0 Obj.zeroTy rfl) (bvN 1)) fun hz => ?_
  refine (Thm.introH (Q := all (all (Obj.imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
    (Ev (.app (.bvar 7) (.bvar 1))
      (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 6)) (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 0))))))
    (hstepT.weak) fun hs => ?_).cast (by simp only [VExpr.lift, obj_simp])
  -- ctx1 = [hs(0), hz(1), s(2), z(3), m(4), ls(5), P(6)]
  refine (Thm.allI (Thm.allI (Thm.introH
    (Q := Ev (.app (.bvar 8) (.bvar 1))
      (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 7)) (.bvar 6)) (.bvar 5)) (.bvar 4)) (.bvar 0)))
    (EvTy (rzNatAppTy (bvN 1)) (bvN 0)) fun hnk => ?_))).cast
    (by simp only [VExpr.lift, obj_simp])
  -- ctx2 = [hnk(0), k(1), n(2), hs(3), hz(4), s(5), z(6), m(7), ls(8), P(9)]
  let Δ := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) hnk
  have hz' : Thm (bounded natEnv) Δ (Ev (.app (.bvar 9) zero) (.bvar 6)) :=
    hz.weak.weak.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
  have hs' : Thm (bounded natEnv) Δ
      (all (all (Obj.imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
        (all (Obj.imp (Ev (.app (.bvar 12) (.bvar 2)) (.bvar 0))
          (Ev (.app (.bvar 12) (S (.bvar 2))) (EvalPR.appT (EvalPR.appT (.bvar 8) (.bvar 1)) (.bvar 0)))))))) :=
    hs.weak.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
  have hnk' : Thm (bounded natEnv) Δ (Ev (.app rzNat (.bvar 2)) (.bvar 1)) :=
    hnk.cast (by simp only [VExpr.lift, obj_simp])
  -- Unpack `hnk' : Ev (rzNat n) k` into `w` with `EvalT k w ∧ rzNat n w`:
  refine (Ev.elim (rzNatAppTy (bvN 2)) (bvN 1)
    (EvTy (.app' (bvR 9) (bvN 2) rfl) (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 8)) (bvN 7)) (bvN 6)) (bvN 5)) (bvN 1))) hnk' ?_).cast
    (by simp only [VExpr.lift, obj_simp])
  -- Δ1 = [pair(0), w(1), hnk(2), k(3), n(4), hs(5), hz(6), s(7), z(8), m(9), ls(10), P(11)]
  let Δ1 := conj (EvalT (VExpr.bvar 1).lift (.bvar 0)) (.app (VExpr.app rzNat (.bvar 2)).lift (.bvar 0)) :: nat :: Δ
  have hp1 : Thm (bounded natEnv) Δ1 (conj (EvalT (.bvar 3) (.bvar 1)) (app2 rzNat (.bvar 4) (.bvar 1))) :=
    (Thm.hyp (env := bounded natEnv) (Γ := Δ1) .zero).cast (by simp only [app2, VExpr.lift, obj_simp])
  have hev_kw := Thm.conjE1 (EvalTTy (bvN 3) (bvN 1)) (rzNatApp2Ty (bvN 4) (bvN 1)) hp1
  have hrz_nw := Thm.conjE2 (EvalTTy (bvN 3) (bvN 1)) (rzNatApp2Ty (bvN 4) (bvN 1)) hp1
  -- Define inductive invariant `R : relTy` in `Δ1`:
  -- `R := λ n w, rzNat n w ∧ ∀ u, EvalT u w → Ev (P n) (recApp4 ls m z s u)`
  let R : VExpr := .lam nat (.lam nat (conj (app2 rzNat (.bvar 1) (.bvar 0))
    (all (Obj.imp (EvalT (.bvar 0) (.bvar 1))
      (Ev (.app (.bvar 14) (.bvar 2))
        (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 13)) (.bvar 12)) (.bvar 11)) (.bvar 10)) (.bvar 0)))))))
  have hRT : (bounded natEnv).HasType Δ1 R relTy := by
    refine .lam Obj.natT (.lam Obj.natT (conjTy (rzNatApp2Ty (bvN 1) (bvN 0))
      (allTy (Γ := nat :: nat :: Δ1) (impTy (Γ := nat :: nat :: nat :: Δ1) (EvalTTy (bvN 0) (bvN 1))
        (EvTy (.app' (bvR 14) (bvN 2) rfl) (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 13)) (bvN 12)) (bvN 11)) (bvN 10)) (bvN 0)))))))
  have hbeta := rzNat_beta (env := bounded natEnv) (Γ := Δ1) (bvN 4) (bvN 1)
  have hrz_unfold : Thm (bounded natEnv) Δ1 (.forallE relTy
      (Obj.imp (app2 (.bvar 0) zero (numT zeroCode))
        (Obj.imp rzNatStep (app2 (.bvar 0) (VExpr.bvar 4).lift (VExpr.bvar 1).lift)))) :=
    let ⟨p, hp⟩ := hrz_nw; ⟨p, hbeta.defeq hp⟩
  have hR_all := Thm.relAllE hrz_unfold hRT
  -- 1. Base case: `app2 R zero (numT zeroCode)`
  have hbase : Thm (bounded natEnv) Δ1 (app2 R zero (numT zeroCode)) := by
    have hbodyT : (bounded natEnv).HasType (nat :: nat :: Δ1)
        (conj (app2 rzNat (.bvar 1) (.bvar 0))
          (all (Obj.imp (EvalT (.bvar 0) (.bvar 1))
            (Ev (.app (.bvar 14) (.bvar 2))
              (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 13)) (.bvar 12)) (.bvar 11)) (.bvar 10)) (.bvar 0)))))) (.sort .zero) :=
      conjTy (rzNatApp2Ty (bvN 1) (bvN 0))
        (allTy (Γ := nat :: nat :: Δ1) (impTy (Γ := nat :: nat :: nat :: Δ1) (EvalTTy (bvN 0) (bvN 1))
          (EvTy (.app' (bvR 14) (bvN 2) rfl) (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 13)) (bvN 12)) (bvN 11)) (bvN 10)) (bvN 0)))))
    refine (Thm.app2_lam_nat hbodyT Obj.zeroTy (numTTy zeroCode)).2 ?_
    refine (Thm.conjI (rzNatApp2Ty Obj.zeroTy (numTTy zeroCode))
        (allTy (Γ := Δ1) (impTy (Γ := nat :: Δ1) (EvalTTy (bvN 0) (numTTy zeroCode))
          (EvTy (.app' (bvR 12) Obj.zeroTy rfl) (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 11)) (bvN 10)) (bvN 9)) (bvN 8)) (bvN 0)))))
        rzNat_zero_intro ?_).cast
      (by simp only [obj_simp, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero])
    refine Thm.allI (Thm.introH (EvalTTy (bvN 0) (numTTy zeroCode)) fun hevu => ?_)
    let Δb := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) hevu
    -- Δb = [hevu(0), u(1)] ++ Δ1 (shifts by +2): P=13, ls=12, m=11, z=10, s=9
    have hevu' : Thm (bounded natEnv) Δb (EvalT (.bvar 1) (numT zeroCode)) := hevu.cast (by simp only [VExpr.lift, obj_simp])
    have hz_b : Thm (bounded natEnv) Δb (Ev (.app (.bvar 13) zero) (.bvar 10)) :=
      hz'.weak.weak.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
    let Δb2 := conj (EvalT (VExpr.bvar 10).lift (.bvar 0)) (.app (VExpr.app (.bvar 13) zero).lift (.bvar 0)) :: nat :: Δb
    refine (Ev.elim (.app' (bvR 13) Obj.zeroTy rfl) (bvN 10)
        (EvTy (.app' (bvR 13) Obj.zeroTy rfl) (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 12)) (bvN 11)) (bvN 10)) (bvN 9)) (bvN 1))) hz_b ?_).cast (by simp only [VExpr.lift, obj_simp])
    have hpz : Thm (bounded natEnv) Δb2 (conj (EvalT (.bvar 12) (.bvar 1)) (.app (.app (.bvar 15) zero) (.bvar 1))) :=
      (Thm.hyp (env := bounded natEnv) (Γ := Δb2) .zero).cast (by simp only [VExpr.lift, obj_simp])
    have hevz := Thm.conjE1 (EvalTTy (bvN 12) (bvN 1)) (.app' (.app' (bvR 15) Obj.zeroTy rfl) (bvN 1) rfl) hpz
    have hPvz := Thm.conjE2 (EvalTTy (bvN 12) (bvN 1)) (.app' (.app' (bvR 15) Obj.zeroTy rfl) (bvN 1) rfl) hpz
    have hevu2 : Thm (bounded natEnv) Δb2 (EvalT (.bvar 3) (numT zeroCode)) := hevu'.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
    have hr3t : Tm (bounded natEnv) Δb2 (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 14)) (.bvar 13)) (.bvar 12)) (.bvar 11)) :=
      EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 14)) (bvN 13)) (bvN 12)) (bvN 11)
    have hz_eq := rec3_z_eq (env := bounded natEnv) (Γ := Δb2) (bvN 14) (bvN 13) (bvN 12) (bvN 11)
    have hev3 := EvalT.congr (bvN 12) (by otype) (bvN 1) (bvN 1) (Thm.symm (by otype) (bvN 12) hz_eq) (Thm.refl (bvN 1)) hevz
    have hev_app := EvalT_app_rec_zero hr3t (bvN 3) hr3t (bvN 1)
      (EvalT_rec3 (bvN 14) (bvN 13) (bvN 12) (bvN 11))
      (IsRec3T_rec3 (bvN 14) (bvN 13) (bvN 12) (bvN 11)) hevu2 hev3
    exact (Ev.intro (.app' (bvR 15) Obj.zeroTy rfl) (EvalPR.appTTy hr3t (bvN 3)) (bvN 1) hev_app hPvz).cast (by simp only [VExpr.lift, obj_simp])
  -- 2. Step case: `rzNatStep.inst R 0`
  have hstep : Thm (bounded natEnv) Δ1 (rzNatStep.inst R 0) := by
    have hR_step_eq : rzNatStep.inst R 0 =
        all (all (Obj.imp (Ev (.app (R.liftN 2 0) (.bvar 1)) (.bvar 0))
          (app2 (R.liftN 2 0) (S (.bvar 1)) (EvalPR.appT (numT succCode) (.bvar 0))))) := by
      unfold rzNatStep Ev; simp only [app2, numT, obj_simp, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
        ite_true, ite_false]
    rw [hR_step_eq]
    have hRT2 : (bounded natEnv).HasType (nat :: nat :: Δ1) (R.liftN 2 0) relTy := by
      have h : (bounded natEnv).HasType (nat :: nat :: Δ1) R.lift.lift relTy.lift.lift := (hRT.weak (B := nat)).weak (B := nat)
      simpa only [VExpr.lift, VExpr.liftN_liftN, relTy_liftN] using h
    refine Thm.allI (Thm.allI (Thm.introH (EvTy (.app' hRT2 (bvN 1) rfl) (bvN 0)) fun hih => ?_))
    let Δs := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) hih
    -- Δs = [hih(0), k'(1), n'(2)] ++ Δ1 (+3): P=14, ls=13, m=12, z=11, s=10, hs=8
    have hih' : Thm (bounded natEnv) Δs (Ev (.app (R.liftN 3 0) (.bvar 2)) (.bvar 1)) := by
      have h1 : (Ev (.app (R.liftN 2 0) (.bvar 1)) (.bvar 0)).lift = Ev (.app (R.liftN 3 0) (.bvar 2)) (.bvar 1) := by
        simp only [VExpr.lift, obj_simp]
      exact hih.cast h1
    have hRT3 : (bounded natEnv).HasType Δs (R.liftN 3 0) relTy := by
      have h := hRT2.weak (B := Ev (.app (R.liftN 2 0) (.bvar 1)) (.bvar 0))
      simpa only [VExpr.lift, VExpr.liftN_liftN, relTy_liftN] using h
    let Δs2 := conj (EvalT (VExpr.bvar 1).lift (.bvar 0)) (.app (VExpr.app (R.liftN 3 0) (.bvar 2)).lift (.bvar 0)) :: nat :: Δs
    refine (Ev.elim (.app' hRT3 (bvN 2) rfl) (bvN 1)
        (app2RelTy hRT3 (STy (bvN 2)) (EvalPR.appTTy (numTTy succCode) (bvN 1))) hih' ?_).cast (by simp only [VExpr.lift, obj_simp])
    -- Δs2 = [pair(0), w'(1), hih(2), k'(3), n'(4)] ++ Δ1 (+5): P=16, ls=15, m=14, z=13, s=12, hs=10
    have hRT5 : (bounded natEnv).HasType Δs2 (R.liftN 5 0) relTy := by
      have h := (hRT3.weak (B := nat)).weak (B := conj (EvalT (VExpr.bvar 1).lift (.bvar 0)) (.app (VExpr.app (R.liftN 3 0) (.bvar 2)).lift (.bvar 0)))
      simpa only [VExpr.lift, VExpr.liftN_liftN, relTy_liftN] using h
    have hp_ih : Thm (bounded natEnv) Δs2 (conj (EvalT (.bvar 3) (.bvar 1)) (app2 (R.liftN 5 0) (.bvar 4) (.bvar 1))) := by
      have h1 : (conj (EvalT (VExpr.bvar 1).lift (.bvar 0)) (.app (VExpr.app (R.liftN 3 0) (.bvar 2)).lift (.bvar 0))).lift =
          conj (EvalT (.bvar 3) (.bvar 1)) (app2 (R.liftN 5 0) (.bvar 4) (.bvar 1)) := by
        simp only [app2, VExpr.lift, obj_simp]
      exact (Thm.hyp (env := bounded natEnv) (Γ := Δs2) .zero).cast h1
    have hev_k'w' := Thm.conjE1 (EvalTTy (bvN 3) (bvN 1)) (app2RelTy hRT5 (bvN 4) (bvN 1)) hp_ih
    have hR_n'w' := Thm.conjE2 (EvalTTy (bvN 3) (bvN 1)) (app2RelTy hRT5 (bvN 4) (bvN 1)) hp_ih
    -- Unfold `app2 (R.liftN 5 0) n' w'`:
    have hbodyT5 : (bounded natEnv).HasType (nat :: nat :: Δs2)
        (conj (app2 rzNat (.bvar 1) (.bvar 0))
          (all (Obj.imp (EvalT (.bvar 0) (.bvar 1))
            (Ev (.app (.bvar 19) (.bvar 2))
              (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 18)) (.bvar 17)) (.bvar 16)) (.bvar 15)) (.bvar 0)))))) (.sort .zero) :=
      conjTy (rzNatApp2Ty (bvN 1) (bvN 0))
        (allTy (impTy (EvalTTy (bvN 0) (bvN 1))
          (EvTy (.app' (bvR 19) (bvN 2) rfl) (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 18)) (bvN 17)) (bvN 16)) (bvN 15)) (bvN 0)))))
    have hR_unfold : Thm (bounded natEnv) _
        (conj (app2 rzNat (.bvar 4) (.bvar 1))
          (all (Obj.imp (EvalT (.bvar 0) (.bvar 2))
            (Ev (.app (.bvar 17) (.bvar 5))
              (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 16)) (.bvar 15)) (.bvar 14)) (.bvar 13)) (.bvar 0)))))) :=
      ((Thm.app2_lam_nat hbodyT5 (bvN 4) (bvN 1)).1
        (hR_n'w'.cast (by unfold R; simp only [obj_simp, VExpr.liftN, liftVar, Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false]))).cast
        (by simp only [obj_simp, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero])
    have hrz_n'w' := Thm.conjE1 (rzNatApp2Ty (bvN 4) (bvN 1))
      (allTy (impTy (EvalTTy (bvN 0) (bvN 2))
        (EvTy (.app' (bvR 17) (bvN 5) rfl) (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 16)) (bvN 15)) (bvN 14)) (bvN 13)) (bvN 0))))) hR_unfold
    have hrec_ih := Thm.conjE2 (rzNatApp2Ty (bvN 4) (bvN 1))
      (allTy (impTy (EvalTTy (bvN 0) (bvN 2))
        (EvTy (.app' (bvR 17) (bvN 5) rfl) (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 16)) (bvN 15)) (bvN 14)) (bvN 13)) (bvN 0))))) hR_unfold
    have hEv_rz : Thm (bounded natEnv) _ (Ev (.app rzNat (.bvar 4)) (.bvar 3)) :=
      Ev.intro (rzNatAppTy (bvN 4)) (bvN 3) (bvN 1) hev_k'w' hrz_n'w'
    have hrec_ih_k' : Thm (bounded natEnv) _
        (Obj.imp (EvalT (.bvar 3) (.bvar 1))
          (Ev (.app (.bvar 16) (.bvar 4))
            (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 15)) (.bvar 14)) (.bvar 13)) (.bvar 12)) (.bvar 3)))) :=
      (Thm.allE hrec_ih (bvN 3)).cast
        (by simp only [obj_simp, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero])
    have hEv_rec_k' : Thm (bounded natEnv) _ (Ev (.app (.bvar 16) (.bvar 4))
        (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 15)) (.bvar 14)) (.bvar 13)) (.bvar 12)) (.bvar 3))) :=
      hrec_ih_k'.mp hev_k'w'
    -- Now prove `app2 (R.liftN 5 0) (S n') (appT (numT succCode) k')`:
    refine ((Thm.app2_lam_nat hbodyT5 (STy (bvN 4)) (EvalPR.appTTy (numTTy succCode) (bvN 3))).2 ?_).cast
      (by unfold R; simp only [obj_simp, VExpr.liftN, liftVar, Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false])
    refine (Thm.conjI (rzNatApp2Ty (STy (bvN 4)) (EvalPR.appTTy (numTTy succCode) (bvN 3)))
        (allTy (impTy (EvalTTy (bvN 0) (EvalPR.appTTy (numTTy succCode) (bvN 4)))
          (EvTy (.app' (bvR 17) (STy (bvN 5)) rfl) (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 16)) (bvN 15)) (bvN 14)) (bvN 13)) (bvN 0)))))
        (rzNat_succ_intro (bvN 4) (bvN 3) hEv_rz) ?_).cast
      (by simp only [obj_simp, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero])
    refine Thm.allI (Thm.introH (EvalTTy (bvN 0) (EvalPR.appTTy (numTTy succCode) (bvN 4))) fun hevu => ?_)
    let Δs3 := (fun {Γ} (_ : Thm (bounded natEnv) Γ _) => Γ) hevu
    -- Δs3 = [hevu(0), u(1)] ++ Δs2 (+2, total +7 from Δ1): k'=5, n'=6, hs=12, s=14, z=15, m=16, ls=17, P=18
    have hevu' : Thm (bounded natEnv) Δs3 (EvalT (.bvar 1) (EvalPR.appT (numT succCode) (.bvar 5))) :=
      hevu.cast (by simp only [VExpr.lift, obj_simp])
    -- Apply `hs'` at `(n', k', hEv_rz, recApp4 k', hEv_rec_k')`:
    have hs_w : Thm (bounded natEnv) Δs3
        (all (all (Obj.imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
          (all (Obj.imp (Ev (.app (.bvar 21) (.bvar 2)) (.bvar 0))
            (Ev (.app (.bvar 21) (S (.bvar 2))) (EvalPR.appT (EvalPR.appT (.bvar 17) (.bvar 1)) (.bvar 0)))))))) :=
      hs'.weak.weak.weak.weak.weak.weak.weak.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
    have hs1 := Thm.allE (Thm.allE hs_w (bvN 6)) (bvN 5)
    have hs1' : Thm (bounded natEnv) Δs3
        (Obj.imp (Ev (.app rzNat (.bvar 6)) (.bvar 5))
          (all (Obj.imp (Ev (.app (.bvar 19) (.bvar 7)) (.bvar 0))
            (Ev (.app (.bvar 19) (S (.bvar 7))) (EvalPR.appT (EvalPR.appT (.bvar 15) (.bvar 6)) (.bvar 0)))))) :=
      hs1.cast (by simp only [obj_simp, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero])
    have hEv_rz2 : Thm (bounded natEnv) Δs3 (Ev (.app rzNat (.bvar 6)) (.bvar 5)) := hEv_rz.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
    have hEv_rec2 : Thm (bounded natEnv) Δs3 (Ev (.app (.bvar 18) (.bvar 6))
        (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 17)) (.bvar 16)) (.bvar 15)) (.bvar 14)) (.bvar 5))) :=
      hEv_rec_k'.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
    have hs2 := Thm.allE (hs1'.mp hEv_rz2) (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 17)) (bvN 16)) (bvN 15)) (bvN 14)) (bvN 5))
    have hEv_s : Thm (bounded natEnv) Δs3 (Ev (.app (.bvar 18) (S (.bvar 6)))
        (EvalPR.appT (EvalPR.appT (.bvar 14) (.bvar 5))
          (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 17)) (.bvar 16)) (.bvar 15)) (.bvar 14)) (.bvar 5)))) :=
      (hs2.cast (by simp only [obj_simp, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero])).mp hEv_rec2
    have hsk_s : Tm (bounded natEnv) Δs3 (EvalPR.appT (EvalPR.appT (.bvar 14) (.bvar 5))
        (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 17)) (.bvar 16)) (.bvar 15)) (.bvar 14)) (.bvar 5))) :=
      EvalPR.appTTy (EvalPR.appTTy (bvN 14) (bvN 5))
        (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 17)) (bvN 16)) (bvN 15)) (bvN 14)) (bvN 5))
    let Δs4 := conj (EvalT (EvalPR.appT (EvalPR.appT (.bvar 14) (.bvar 5))
        (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 17)) (.bvar 16)) (.bvar 15)) (.bvar 14)) (.bvar 5))).lift (.bvar 0))
      (.app (VExpr.app (.bvar 18) (S (.bvar 6))).lift (.bvar 0)) :: nat :: Δs3
    refine (Ev.elim (.app' (bvR 18) (STy (bvN 6)) rfl) hsk_s
        (EvTy (.app' (bvR 18) (STy (bvN 6)) rfl) (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 17)) (bvN 16)) (bvN 15)) (bvN 14)) (bvN 1))) hEv_s ?_).cast (by simp only [VExpr.lift, obj_simp])
    -- +2 again: u=3, k'=7, n'=8, s=16, z=17, m=18, ls=19, P=20
    have hps : Thm (bounded natEnv) Δs4 (conj (EvalT (EvalPR.appT (EvalPR.appT (.bvar 16) (.bvar 7))
        (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 19)) (.bvar 18)) (.bvar 17)) (.bvar 16)) (.bvar 7))) (.bvar 1))
        (.app (.app (.bvar 20) (S (.bvar 8))) (.bvar 1))) :=
      (Thm.hyp (env := bounded natEnv) (Γ := Δs4) .zero).cast (by simp only [VExpr.lift, obj_simp])
    have hr3t : Tm (bounded natEnv) Δs4 (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 19)) (.bvar 18)) (.bvar 17)) (.bvar 16)) :=
      EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 19)) (bvN 18)) (bvN 17)) (bvN 16)
    have hskt : Tm (bounded natEnv) Δs4 (EvalPR.appT (EvalPR.appT (.bvar 16) (.bvar 7))
        (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 19)) (.bvar 18)) (.bvar 17)) (.bvar 16)) (.bvar 7))) :=
      EvalPR.appTTy (EvalPR.appTTy (bvN 16) (bvN 7)) (EvalPR.appTTy hr3t (bvN 7))
    have hevs := Thm.conjE1 (EvalTTy hskt (bvN 1)) (.app' (.app' (bvR 20) (STy (bvN 8)) rfl) (bvN 1) rfl) hps
    have hPvs := Thm.conjE2 (EvalTTy hskt (bvN 1)) (.app' (.app' (bvR 20) (STy (bvN 8)) rfl) (bvN 1) rfl) hps
    have hevu2 : Thm (bounded natEnv) Δs4 (EvalT (.bvar 3) (EvalPR.appT (numT succCode) (.bvar 7))) := hevu'.weak.weak.cast (by simp only [VExpr.lift, obj_simp])
    have hs_eq := rec3_s_eq (env := bounded natEnv) (Γ := Δs4) (bvN 19) (bvN 18) (bvN 17) (bvN 16)
    have hev3 : Thm (bounded natEnv) Δs4 (EvalT (EvalPR.appT (EvalPR.appT (snd (Obj.div 7 (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 19)) (.bvar 18)) (.bvar 17)) (.bvar 16)))) (.bvar 7))
        (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 19)) (.bvar 18)) (.bvar 17)) (.bvar 16)) (.bvar 7))) (.bvar 1)) := by
      refine EvalT.congr hskt (by otype) (bvN 1) (bvN 1) ?_ (Thm.refl (bvN 1)) hevs
      orw_ [hs_eq]
    have hev_app := EvalT_app_rec_succ hr3t (bvN 3) hr3t (bvN 7) (bvN 1)
      (EvalT_rec3 (bvN 19) (bvN 18) (bvN 17) (bvN 16))
      (IsRec3T_rec3 (bvN 19) (bvN 18) (bvN 17) (bvN 16)) hevu2 hev3
    exact (Ev.intro (.app' (bvR 20) (STy (bvN 8)) rfl) (EvalPR.appTTy hr3t (bvN 3)) (bvN 1) hev_app hPvs).cast (by simp only [VExpr.lift, obj_simp])
  -- 3. Apply `R n w` to `u := k` with `EvalT k w`:
  have hR_all' : Thm (bounded natEnv) Δ1
      (Obj.imp (app2 R zero (numT zeroCode)) (Obj.imp (rzNatStep.inst R 0) (app2 R (.bvar 4) (.bvar 1)))) :=
    hR_all.cast (by simp only [obj_simp, VExpr.lift, VExpr.liftN, liftVar, VExpr.inst, instVar, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero])
  have hR_nw : Thm (bounded natEnv) Δ1 (app2 R (.bvar 4) (.bvar 1)) :=
    (hR_all'.mp hbase).mp hstep
  have hbodyT : (bounded natEnv).HasType (nat :: nat :: Δ1)
      (conj (app2 rzNat (.bvar 1) (.bvar 0))
        (all (Obj.imp (EvalT (.bvar 0) (.bvar 1))
          (Ev (.app (.bvar 14) (.bvar 2))
            (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 13)) (.bvar 12)) (.bvar 11)) (.bvar 10)) (.bvar 0)))))) (.sort .zero) :=
    conjTy (rzNatApp2Ty (bvN 1) (bvN 0))
      (allTy (Γ := nat :: nat :: Δ1) (impTy (Γ := nat :: nat :: nat :: Δ1) (EvalTTy (bvN 0) (bvN 1))
        (EvTy (.app' (bvR 14) (bvN 2) rfl) (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 13)) (bvN 12)) (bvN 11)) (bvN 10)) (bvN 0)))))
  have hR_unfold : Thm (bounded natEnv) Δ1
      (conj (app2 rzNat (.bvar 4) (.bvar 1))
        (all (Obj.imp (EvalT (.bvar 0) (.bvar 2))
          (Ev (.app (.bvar 12) (.bvar 5))
            (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 11)) (.bvar 10)) (.bvar 9)) (.bvar 8)) (.bvar 0)))))) :=
    ((Thm.app2_lam_nat hbodyT (bvN 4) (bvN 1)).1 hR_nw).cast
      (by simp only [obj_simp, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero])
  have hall_u := Thm.conjE2 (rzNatApp2Ty (bvN 4) (bvN 1))
    (allTy (Γ := Δ1) (impTy (Γ := nat :: Δ1) (EvalTTy (bvN 0) (bvN 2))
      (EvTy (.app' (bvR 12) (bvN 5) rfl) (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy (recCodeTy (bvN 11)) (bvN 10)) (bvN 9)) (bvN 8)) (bvN 0))))) hR_unfold
  have hall_k : Thm (bounded natEnv) Δ1
      (Obj.imp (EvalT (.bvar 3) (.bvar 1))
        (Ev (.app (.bvar 11) (.bvar 4))
          (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 10)) (.bvar 9)) (.bvar 8)) (.bvar 7)) (.bvar 3)))) :=
    (Thm.allE hall_u (bvN 3)).cast
      (by simp only [obj_simp, VExpr.inst, instVar, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero])
  exact (hall_k.mp hev_kw).cast (by simp only [VExpr.lift, obj_simp])

/-- Lifted universe-independent `Nat.rec` realizability combinator in `BInhabT Δ`:
for ANY `P : relTyCode` (with `BDeriv natT Δ P P relTyCode`) and ANY codes `ls, m, z, s, n, k`:
if `z` realizes `P 0`, `s` satisfies the inductive step for `P`, and `k` realizes `n`,
then `appTT (appTT (appTT (appTT (recCodeTT ls) m) z) s) k` realizes `P n`. -/
theorem BInhabT_natRec_ev_ind {Δ P ls m z s n k : VExpr}
    (hΔ : Tm env Γ Δ) (hP : Tm env Γ P) (hls : Tm env Γ ls) (hm : Tm env Γ m)
    (hz : Tm env Γ z) (hs : Tm env Γ s) (hn : Tm env Γ n) (hk : Tm env Γ k)
    (hdP : Thm env Γ (BDeriv natT Δ P P relTyCode))
    (hdls : Thm env Γ (BDeriv natT Δ ls ls natCode)) (hdm : Thm env Γ (BDeriv natT Δ m m natCode))
    (hdz : Thm env Γ (BDeriv natT Δ z z natCode)) (hds : Thm env Γ (BDeriv natT Δ s s natCode))
    (hdn : Thm env Γ (BDeriv natT Δ n n natCode)) (hdk : Thm env Γ (BDeriv natT Δ k k natCode))
    (hBase : Thm env Γ (BInhabT Δ (EvT (appE P (numT (encExpr Incomplete.zero))) z)))
    (hStep : Thm env Γ (BInhabT Δ
      (allE (allE (impE (EvT (appE rzNatCode (bvarE (lit 1))) (bvarE zero))
        (allE (impE (EvT (appE (liftT (lit 3) P zero) (bvarE (lit 2))) (bvarE zero))
          (EvT (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 2))))
               (appTT (appTT (liftT (lit 3) s zero) (bvarE (lit 1))) (bvarE zero))))))))))
    (hN : Thm env Γ (BInhabT Δ (EvT (appE rzNatCode n) k))) :
    Thm env Γ (BInhabT Δ (EvT (appE P n) (appTT (appTT (appTT (appTT (recCodeTT ls) m) z) s) k))) := by
  have has : Tms env Γ [P, ls, m, z, s] := .cons hP (.cons hls (.cons hm (.cons hz (.cons hs .nil))))
  have hl := BInhabT_closed_apply (As := [relTy, nat, nat, nat, nat])
    (fun A hA => by rcases List.mem_cons.1 hA with rfl | hA; exact closed_relTy; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_singleton.1 hA with rfl; exact closed_nat)
    natRec_ev_ind_c hΔ has rfl
    (fun i hi => by match i with | 0 => exact hdP | 1 => exact hdls | 2 => exact hdm | 3 => exact hdz | 4 => exact hds)
  have hrz_cl : rzNat.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) (rzNatTy (env := bounded natEnv) (Γ := []))).1
  have hsc_cl : Incomplete.succ.ClosedN 0 := by simp [Incomplete.succ, VExpr.ClosedN]
  have hz_cl : Incomplete.zero.ClosedN 0 := by simp [Incomplete.zero, VExpr.ClosedN]
  have hinst_all : ∀ {B x j : VExpr}, Tm env Γ B → Tm env Γ x → Tm env Γ j →
      Thm env Γ (instT (allE B) x j =ₒ allE (instT B x (S j))) := fun hB hx hj => by
    unfold allE; orw_ [instT_piE natCodeTy hB hx hj, instT_natCode hx hj]
  have hred : Thm env Γ (instArgsT [P, ls, m, z, s] (numT (encExpr
      (Obj.imp (Ev (.app (.bvar 4) zero) (.bvar 1))
        (Obj.imp
          (all (all (Obj.imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
            (all (Obj.imp (Ev (.app (.bvar 7) (.bvar 2)) (.bvar 0))
              (Ev (.app (.bvar 7) (S (.bvar 2))) (EvalPR.appT (EvalPR.appT (.bvar 3) (.bvar 1)) (.bvar 0))))))))
          (all (all (Obj.imp (Ev (.app rzNat (.bvar 1)) (.bvar 0))
            (Ev (.app (.bvar 6) (.bvar 1))
              (EvalPR.appT (EvalPR.appT (EvalPR.appT (EvalPR.appT (recCode (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 0)))))))))) =ₒ
      impE (EvT (appE P (numT (encExpr Incomplete.zero))) z)
        (impE
          (allE (allE (impE (EvT (appE rzNatCode (bvarE (lit 1))) (bvarE zero))
            (allE (impE (EvT (appE (liftT (lit 3) P zero) (bvarE (lit 2))) (bvarE zero))
              (EvT (appE (liftT (lit 3) P zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 2))))
                   (appTT (appTT (liftT (lit 3) s zero) (bvarE (lit 1))) (bvarE zero))))))))
          (allE (allE (impE (EvT (appE rzNatCode (bvarE (lit 1))) (bvarE zero))
            (EvT (appE (liftT (lit 2) P zero) (bvarE (lit 1)))
              (appTT (appTT (appTT (appTT (recCodeTT (liftT (lit 2) ls zero)) (liftT (lit 2) m zero)) (liftT (lit 2) z zero)) (liftT (lit 2) s zero)) (bvarE zero)))))))) := by
    have hS : S (.bvar 2) = .app Incomplete.succ (.bvar 2) := rfl
    rw [hS, instArgsT_eq_at0]; unfold rzNatCode
    have hbase := ia_Ev has (ia_appE has (ia_bv0 has 4 P) (ia_cl has Incomplete.zero hz_cl)) (ia_bv0 has 1 z)
    have hrz2 := ia_Ev has (ia_appE has (ia_cl (k := 2) has rzNat hrz_cl) (ia_bvLt (k := 2) has 1)) (ia_bvLt0 (k := 2) has)
    have hstep := ia_all has (ia_all has (ia_imp has hrz2
      (ia_all has (ia_imp has
        (ia_Ev has (ia_appE has (ia_bvGe (k := 3) has 7 P) (ia_bvLt (k := 3) has 2)) (ia_bvLt0 (k := 3) has))
        (ia_Ev has (ia_appE has (ia_bvGe (k := 3) has 7 P) (ia_appE has (ia_cl (k := 3) has Incomplete.succ hsc_cl) (ia_bvLt (k := 3) has 2)))
          (ia_appT has (ia_appT has (ia_bvGe (k := 3) has 3 s) (ia_bvLt (k := 3) has 1)) (ia_bvLt0 (k := 3) has)))))))
    have hrec2 := ia_appT has (ia_appT has (ia_appT has (ia_appT has
      (ia_recCode has (ia_bvGe (k := 2) has 5 ls)) (ia_bvGe (k := 2) has 4 m))
      (ia_bvGe (k := 2) has 3 z)) (ia_bvGe (k := 2) has 2 s)) (ia_bvLt0 (k := 2) has)
    have hconcl := ia_all has (ia_all has (ia_imp has hrz2
      (ia_Ev has (ia_appE has (ia_bvGe (k := 2) has 6 P) (ia_bvLt (k := 2) has 1)) hrec2)))
    exact ia_imp has hbase (ia_imp has hstep hconcl)
  have h1 := by refine BInhabT_mp hΔ ?_ ?_ (BInhabT_congr hΔ hΔ ?_ ?_ (Thm.refl hΔ) hred hl) hBase; all_goals otype
  have h2 := by refine BInhabT_mp hΔ ?_ ?_ h1 hStep; all_goals otype
  have h3 := by refine BInhabT_app hΔ natCodeTy ?_ hn h2 hdn; all_goals otype
  have h3_eq : Thm env Γ (instT (allE (impE (EvT (appE rzNatCode (bvarE (lit 1))) (bvarE zero))
      (EvT (appE (liftT (lit 2) P zero) (bvarE (lit 1)))
        (appTT (appTT (appTT (appTT (recCodeTT (liftT (lit 2) ls zero)) (liftT (lit 2) m zero)) (liftT (lit 2) z zero)) (liftT (lit 2) s zero)) (bvarE zero))))) n zero =ₒ
      allE (impE (EvT (appE rzNatCode (liftT (lit 1) n zero)) (bvarE zero))
        (EvT (appE (liftT (lit 1) P zero) (liftT (lit 1) n zero))
          (appTT (appTT (appTT (appTT (recCodeTT (liftT (lit 1) ls zero)) (liftT (lit 1) m zero)) (liftT (lit 1) z zero)) (liftT (lit 1) s zero)) (bvarE zero))))) := by
    unfold rzNatCode
    have ha := hinst_all (by otype : Tm env Γ (impE (EvT (appE (numT (encExpr rzNat)) (bvarE (lit 1))) (bvarE zero))
      (EvT (appE (liftT (lit 2) P zero) (bvarE (lit 1)))
        (appTT (appTT (appTT (appTT (recCodeTT (liftT (lit 2) ls zero)) (liftT (lit 2) m zero)) (liftT (lit 2) z zero)) (liftT (lit 2) s zero)) (bvarE zero))))) hn Obj.zeroTy
    rw [show S zero = lit 1 from rfl] at ha
    have hrec_i : Thm env Γ (instT (appTT (appTT (appTT (appTT (recCodeTT (liftT (lit 2) ls zero)) (liftT (lit 2) m zero)) (liftT (lit 2) z zero)) (liftT (lit 2) s zero)) (bvarE zero)) n (lit 1) =ₒ
        appTT (appTT (appTT (appTT (recCodeTT (liftT (lit 1) ls zero)) (liftT (lit 1) m zero)) (liftT (lit 1) z zero)) (liftT (lit 1) s zero)) (bvarE zero)) := by
      orw_ [instT_appTT, instT_appTT, instT_appTT, instT_appTT, instT_recCodeTT,
        hL2_ hls hn, hL2_ hm hn, hL2_ hz hn, hL2_ hs hn, instT_bvarE_lt Obj.zeroTy hn (litTy 1) (zero_lt_succ Obj.zeroTy)]
    have himp_i : Thm env Γ (instT (impE (EvT (appE (numT (encExpr rzNat)) (bvarE (lit 1))) (bvarE zero))
        (EvT (appE (liftT (lit 2) P zero) (bvarE (lit 1)))
          (appTT (appTT (appTT (appTT (recCodeTT (liftT (lit 2) ls zero)) (liftT (lit 2) m zero)) (liftT (lit 2) z zero)) (liftT (lit 2) s zero)) (bvarE zero)))) n (lit 1) =ₒ
        impE (EvT (appE (numT (encExpr rzNat)) (liftT (lit 1) n zero)) (bvarE zero))
          (EvT (appE (liftT (lit 1) P zero) (liftT (lit 1) n zero))
            (appTT (appTT (appTT (appTT (recCodeTT (liftT (lit 1) ls zero)) (liftT (lit 1) m zero)) (liftT (lit 1) z zero)) (liftT (lit 1) s zero)) (bvarE zero)))) :=
      instT_imp_Ev_Ev_rw (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hn (litTy 1)
        (by orw_ [instT_appE (by otype) (by otype) hn (litTy 1), instT_closed_expr rzNat 0 hrz_cl hn (litTy 1) (zero_le (litTy 1)), instT_bvarE_eq hn (litTy 1)])
        (instT_bvarE_lt Obj.zeroTy hn (litTy 1) (zero_lt_succ Obj.zeroTy))
        (by orw_ [instT_appE (by otype) (by otype) hn (litTy 1), hL2_ hP hn, instT_bvarE_eq hn (litTy 1)])
        hrec_i
    orw_ [ha, himp_i]
  have h4 := BInhabT_app hΔ natCodeTy (by otype) hk (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) h3_eq h3) hdk
  have h4_eq : Thm env Γ (instT (impE (EvT (appE rzNatCode (liftT (lit 1) n zero)) (bvarE zero))
      (EvT (appE (liftT (lit 1) P zero) (liftT (lit 1) n zero))
        (appTT (appTT (appTT (appTT (recCodeTT (liftT (lit 1) ls zero)) (liftT (lit 1) m zero)) (liftT (lit 1) z zero)) (liftT (lit 1) s zero)) (bvarE zero)))) k zero =ₒ
      impE (EvT (appE rzNatCode n) k) (EvT (appE P n) (appTT (appTT (appTT (appTT (recCodeTT ls) m) z) s) k))) := by
    unfold rzNatCode
    have hrec_i : Thm env Γ (instT (appTT (appTT (appTT (appTT (recCodeTT (liftT (lit 1) ls zero)) (liftT (lit 1) m zero)) (liftT (lit 1) z zero)) (liftT (lit 1) s zero)) (bvarE zero)) k zero =ₒ
        appTT (appTT (appTT (appTT (recCodeTT ls) m) z) s) k) := by
      orw_ [instT_appTT, instT_appTT, instT_appTT, instT_appTT, instT_recCodeTT,
        instT_liftT_self hls hk Obj.zeroTy, instT_liftT_self hm hk Obj.zeroTy, instT_liftT_self hz hk Obj.zeroTy, instT_liftT_self hs hk Obj.zeroTy,
        instT_bvarE_eq hk Obj.zeroTy, liftT_zero_n hk Obj.zeroTy]
    exact instT_imp_Ev_Ev_rw (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hk Obj.zeroTy
      (by orw_ [instT_appE (by otype) (by otype) hk Obj.zeroTy, instT_closed_expr rzNat 0 hrz_cl hk Obj.zeroTy (zero_le Obj.zeroTy), instT_liftT_self hn hk Obj.zeroTy])
      (by orw_ [instT_bvarE_eq hk Obj.zeroTy, liftT_zero_n hk Obj.zeroTy])
      (by orw_ [instT_appE (by otype) (by otype) hk Obj.zeroTy, instT_liftT_self hP hk Obj.zeroTy, instT_liftT_self hn hk Obj.zeroTy])
      hrec_i
  exact BInhabT_mp hΔ (by otype) (by otype) (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) h4_eq h4) hN

end NatRecCombinators

/-! ### Part 5: Closed Extraction (`ProvSymT_of_BInhabT_zero` & `BInhabT_lem_extractor`) -/

section ExtractionCombinators
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 2400000

/-- Convert `BInhabT zero (tmplH [litT e] (LemEvalProp (.bvar 0)) 0)` to `ProvSymT e`. -/
theorem ProvSymT_of_BInhabT_zero {e : VExpr} (he : Tm env Γ e)
    (h : Thm env Γ (BInhabT zero (tmplH [litT e] (LemEvalProp (.bvar 0)) 0))) :
    Thm env Γ (ProvSymT e) := by
  unfold BInhabT at h
  refine Thm.exEHT (by otype) (ProvSymTTy he) h fun ht hder => ?_
  onorm_c at ht hder ⊢
  unfold BDeriv at hder
  refine Thm.exEHT (by otype) (ProvSymTTy (weakNat (weakNat he))) hder fun hc hpair => ?_
  onorm_c at hc hpair ⊢
  have hcert := Thm.conjE1 (by otype) (by otype) hpair
  have hlj := Thm.conjE2 (by otype) (by otype) hpair
  have hleaf := Thm.conjE1 (by otype) (by otype) hlj
  have hj := Thm.conjE2 (by otype) (by otype) hlj
  have hprf := prfT_of_cert (T := natT) (by otype) hc (by otype) hcert hj
  have hbprf := (bprf_iff (T := natT) (by otype) hc).2 ⟨hprf, hleaf⟩
  unfold ProvSymT
  exact Thm.exI (by otype) hc (by onorm_c; exact hbprf)

/-- Lifted closed extraction: from `BInhabT zero (EvT (numT (encExpr (Realize.kr [] [] X₀))) (litT e))`,
conclude `ProvSymT (EvalPR.appT (EvalPR.appT (EvalPR.appT e (numT zeroCode)) const0) const1)`. -/
theorem BInhabT_lem_extractor {e : VExpr} (he : Tm (bounded natEnv) Γ e)
    (hEv : Thm (bounded natEnv) Γ (BInhabT zero (EvT (numT (encExpr (Realize.kr [] [] X₀))) (litT e)))) :
    Thm (bounded natEnv) Γ (ProvSymT (EvalPR.appT (EvalPR.appT (EvalPR.appT e (numT zeroCode)) const0) const1)) := by
  let e1 := EvalPR.appT e (numT zeroCode)
  let e2 := EvalPR.appT e1 const0
  let e' := EvalPR.appT e2 const1
  have he' : Tm (bounded natEnv) Γ e' :=
    EvalPR.appTTy (EvalPR.appTTy (EvalPR.appTTy he (numTTy zeroCode)) const0Ty) const1Ty
  have hlem2 : Thm (bounded natEnv) [] (allN 2
      (Obj.imp (.bvar 0 =ₒ EvalPR.appT (EvalPR.appT (EvalPR.appT (.bvar 1) (numT zeroCode)) const0) const1)
        (Obj.imp (Ev (Realize.kr [] [] X₀) (.bvar 1)) (LemEvalProp (.bvar 0))))) := lem_extractor_c
  have hl := BInhabT_closed_allN (as := [litT e, litT e']) hlem2 Obj.zeroTy (.cons (litTTy he) (.cons (litTTy he') .nil)) rfl
    (fun i hi => by match i with | 0 => exact BDeriv_litT_ty Obj.zeroTy he | 1 => exact BDeriv_litT_ty Obj.zeroTy he')
  have hX0_cl : (Realize.kr [] [] X₀).ClosedN 0 := by
    have hBc : (BProvN falseS).ClosedN := Prov_closed (bchkT natT) falseS
    have hFc : falseS.ClosedN := ⟨trivial, Nat.zero_lt_succ 0⟩
    have hNBc : (neg (BProvN falseS)).ClosedN := ⟨hBc, hFc.liftN⟩
    have hFl : ∀ n k, (Realize.kr [] [] falseS).liftN n k = Realize.kr [] [] falseS := fun _ _ => kr_falseS_liftN
    have hFi : ∀ x k, (Realize.kr [] [] falseS).inst x k = Realize.kr [] [] falseS := fun x k => by
      rw [kr_falseS_eq]
      have h0 : 0 < k + 1 + 1 + 1 := by omega
      have h1 : 1 < k + 1 + 1 + 1 := by omega
      have h2 : 2 < k + 1 + 1 + 1 := by omega
      simp only [lam_inst', forallE_inst', all_inst, imp_inst, Ev_inst, app_inst', appT_inst, bvar_inst', nat_inst, predTy_inst, truePred_inst, h0, h1, h2, ite_true]
    have hBl : ∀ n k, (Realize.kr [] [] (BProvN falseS)).liftN n k = Realize.kr [] [] (BProvN falseS) := fun _ _ => kr_BProvN_falseS_liftN
    have hBi : ∀ x k, (Realize.kr [] [] (BProvN falseS)).inst x k = Realize.kr [] [] (BProvN falseS) := fun _ _ => kr_BProvN_falseS_inst
    have hNBl : ∀ n k, (Realize.kr [] [] (neg (BProvN falseS))).liftN n k = Realize.kr [] [] (neg (BProvN falseS)) := fun _ _ => kr_imp_liftN hFc rfl rfl hBl hFl hFi
    have hNBi : ∀ x k, (Realize.kr [] [] (neg (BProvN falseS))).inst x k = Realize.kr [] [] (neg (BProvN falseS)) := fun _ _ => kr_imp_inst hFc rfl rfl hBl hFl hFi hBi
    have hNBT : ∀ Δ, (bounded natEnv).HasType Δ (Realize.kr [] [] (neg (BProvN falseS))) predTy := fun _ => kr_imp_ty hFc rfl rfl hBl hFl hFi (fun _ => kr_BProvN_falseS_ty) (fun _ => kr_falseS_ty)
    exact (Typing.HasType.closedN (env := bounded natEnv) (kr_disj_ty hBc hNBc rfl rfl hBl hNBl hNBi (fun _ => kr_BProvN_falseS_ty) hNBT)).1
  have hzc_cl : (numT zeroCode).ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) (by otype : Tm _ [] (numT zeroCode))).1
  have hc0_cl : const0.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) (const0Ty (env := bounded natEnv) (Γ := []))).1
  have hc1_cl : const1.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) (const1Ty (env := bounded natEnv) (Γ := []))).1
  have hlem_cl : (LemEvalProp (.bvar 0)).ClosedN 1 := bdefeq_closedN_nats (k := 1) (LemEvalPropTy (env := bounded natEnv) (Γ := [nat]) (.bvar .zero))
  have h_lit_numT : ∀ n : Nat,
      Thm (bounded natEnv) Γ (BInhabT zero (EqNT (litT (numT n)) (numT (encExpr (numT n))))) := fun n => by
    have hcl_n : (numT n).ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) (by otype : Tm _ [] (numT n))).1
    have h0 : Thm (bounded natEnv) Γ (BInhabT zero (numT (encExpr (numT n =ₒ lit n)))) :=
      BInhabT_of_closed (numT_lit (env := bounded natEnv) (Γ := []) n) Obj.zeroTy
    have h1 := osymm (EqNT_numT (env := bounded natEnv) (Γ := Γ) (numT n) (lit n)) (EqNTTy (numTTy _) (numTTy _)) (numTTy _)
    have hlit := numT_enc_lit_eq_litT_numT (env := bounded natEnv) (Γ := Γ) n
    have h2 : Thm (bounded natEnv) Γ (EqNT (numT (encExpr (numT n))) (numT (encExpr (lit n))) =ₒ
        EqNT (numT (encExpr (numT n))) (litT (numT n))) := by orw_ [hlit]
    have h3 := BInhabT_congr Obj.zeroTy Obj.zeroTy (numTTy _) (by otype) (Thm.refl Obj.zeroTy)
      (Thm.trans (numTTy _) (EqNTTy (numTTy _) (numTTy _)) (by otype) h1 h2) h0
    exact BInhabT_EqNT_symm Obj.zeroTy (numTTy _) (by otype)
      (BDeriv.of_closed hcl_n hcl_n closed_nat (by otype : Tm (bounded natEnv) [] (numT n)) Obj.zeroTy)
      (BDeriv_litT_ty Obj.zeroTy (numTTy n)) h3
  have h_lam_congr : ∀ {a1 a2 b1 b2 : VExpr},
      Thm (bounded natEnv) Γ (BDeriv natT zero a1 a1 natCode) → Thm (bounded natEnv) Γ (BDeriv natT zero a2 a2 natCode) →
      Thm (bounded natEnv) Γ (BDeriv natT zero b1 b1 natCode) → Thm (bounded natEnv) Γ (BDeriv natT zero b2 b2 natCode) →
      Thm (bounded natEnv) Γ (BInhabT zero (EqNT a1 a2)) → Thm (bounded natEnv) Γ (BInhabT zero (EqNT b1 b2)) →
      (ha1 : Tm (bounded natEnv) Γ a1 := by otype) → (ha2 : Tm (bounded natEnv) Γ a2 := by otype) →
      (hb1 : Tm (bounded natEnv) Γ b1 := by otype) → (hb2 : Tm (bounded natEnv) Γ b2 := by otype) →
      Thm (bounded natEnv) Γ (BInhabT zero (EqNT (lamTT a1 b1) (lamTT a2 b2))) := fun {a1 a2 b1 b2} da1 da2 db1 db2 eq1 eq2 ha1 ha2 hb1 hb2 => by
    have hc : Thm (bounded natEnv) [] (allN 4 (Obj.imp (EqN (.bvar 3) (.bvar 2)) (Obj.imp (EqN (.bvar 1) (.bvar 0))
        (EqN (EvalPR.lamT (.bvar 3) (.bvar 1)) (EvalPR.lamT (.bvar 2) (.bvar 0)))))) := by
      refine Thm.allI (Thm.allI (Thm.allI (Thm.allI (Thm.introH (EqNTy (bvN 3) (bvN 2)) fun h1 =>
        (Thm.introH (Q := EqN (EvalPR.lamT (.bvar 4) (.bvar 2)) (EvalPR.lamT (.bvar 3) (.bvar 1)))
          (EqNTy (bvN 2) (bvN 1)) fun h2 => ?_).cast (by simp only [VExpr.lift, obj_simp])))))
      have h1' : Thm (bounded natEnv) _ ((.bvar 5) =ₒ (.bvar 4)) :=
        (h1.weak (A := EqN (.bvar 2) (.bvar 1))).cast (by simp only [VExpr.lift, obj_simp])
      have h2' : Thm (bounded natEnv) _ ((.bvar 3) =ₒ (.bvar 2)) := h2.cast (by simp only [VExpr.lift, obj_simp])
      exact (by orw_ [h1', h2'] : Thm (bounded natEnv) _ (EvalPR.lamT (.bvar 5) (.bvar 3) =ₒ EvalPR.lamT (.bvar 4) (.bvar 2))).cast
        (by simp only [VExpr.lift, obj_simp])
    have has : Tms (bounded natEnv) Γ [a1, a2, b1, b2] := .cons ha1 (.cons ha2 (.cons hb1 (.cons hb2 .nil)))
    have hlc := BInhabT_closed_allN (as := [a1, a2, b1, b2]) hc Obj.zeroTy has rfl
      (fun i hi => by match i with | 0 => exact da1 | 1 => exact da2 | 2 => exact db1 | 3 => exact db2)
    have hrc : Thm (bounded natEnv) Γ (instArgsT [a1, a2, b1, b2] (numT (encExpr (Obj.imp (EqN (.bvar 3) (.bvar 2)) (Obj.imp (EqN (.bvar 1) (.bvar 0))
        (EqN (EvalPR.lamT (.bvar 3) (.bvar 1)) (EvalPR.lamT (.bvar 2) (.bvar 0))))))) =ₒ
        impE (EqNT a1 a2) (impE (EqNT b1 b2) (EqNT (lamTT a1 b1) (lamTT a2 b2)))) := by
      rw [instArgsT_eq_at0]
      exact ia_imp has (ia_EqN has (ia_bv0 has 3 a1) (ia_bv0 has 2 a2))
        (ia_imp has (ia_EqN has (ia_bv0 has 1 b1) (ia_bv0 has 0 b2))
          (ia_EqN has (ia_lamT has (ia_bv0 has 3 a1) (ia_bv0 has 1 b1)) (ia_lamT has (ia_bv0 has 2 a2) (ia_bv0 has 0 b2))))
    exact BInhabT_mp Obj.zeroTy (by otype) (by otype) (BInhabT_mp Obj.zeroTy (by otype) (by otype)
      (BInhabT_congr Obj.zeroTy Obj.zeroTy (by otype) (by otype) (Thm.refl Obj.zeroTy) hrc hlc) eq1) eq2
  have hcl_nat : (numT (encExpr nat)).ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) (by otype : Tm _ [] (numT (encExpr nat)))).1
  have hcl_oc : (numT oneCode).ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) (by otype : Tm _ [] (numT oneCode))).1
  have hdn_num := BDeriv.of_closed (env := bounded natEnv) (Γ := Γ) hcl_nat hcl_nat closed_nat (by otype : Tm (bounded natEnv) [] (numT (encExpr nat))) Obj.zeroTy
  have hdz_num := BDeriv.of_closed (env := bounded natEnv) (Γ := Γ) hzc_cl hzc_cl closed_nat (by otype : Tm (bounded natEnv) [] (numT zeroCode)) Obj.zeroTy
  have hdo_num := BDeriv.of_closed (env := bounded natEnv) (Γ := Γ) hcl_oc hcl_oc closed_nat (by otype : Tm (bounded natEnv) [] (numT oneCode)) Obj.zeroTy
  have hlit_c0 : Thm (bounded natEnv) Γ (BInhabT zero (EqNT (litT const0) (numT (encExpr const0)))) := by
    have hc0_def : const0 = EvalPR.lamT (numT (encExpr nat)) (numT zeroCode) := rfl
    have h1 : Thm (bounded natEnv) Γ (BInhabT zero (EqNT (litT (EvalPR.lamT (numT (encExpr nat)) (numT zeroCode)))
        (lamTT (litT (numT (encExpr nat))) (litT (numT zeroCode))))) :=
      BInhabT_EqNT_symm Obj.zeroTy
        (lamTTTy (litTTy (numTTy (encExpr nat))) (litTTy (numTTy zeroCode)))
        (litTTy (EvalPR.lamTTy (numTTy (encExpr nat)) (numTTy zeroCode)))
        (BDeriv_lamTT_defeq Obj.zeroTy (litTTy (numTTy (encExpr nat))) (litTTy (numTTy (encExpr nat)))
          (litTTy (numTTy zeroCode)) (litTTy (numTTy zeroCode))
          (BDeriv_litT_ty Obj.zeroTy (numTTy (encExpr nat))) (BDeriv_litT_ty Obj.zeroTy (numTTy zeroCode)))
        (BDeriv_litT_ty Obj.zeroTy (EvalPR.lamTTy (numTTy (encExpr nat)) (numTTy zeroCode)))
        (BInhabT_litT_lam Obj.zeroTy (numTTy (encExpr nat)) (numTTy zeroCode))
    have h2 := h_lam_congr (BDeriv_litT_ty Obj.zeroTy (numTTy (encExpr nat))) hdn_num
      (BDeriv_litT_ty Obj.zeroTy (numTTy zeroCode)) hdz_num
      (h_lit_numT (encExpr nat)) (h_lit_numT zeroCode)
    have h3 := BInhabT_EqNT_trans Obj.zeroTy (litTTy (EvalPR.lamTTy (numTTy (encExpr nat)) (numTTy zeroCode)))
      (lamTTTy (litTTy (numTTy (encExpr nat))) (litTTy (numTTy zeroCode)))
      (lamTTTy (numTTy _) (numTTy _))
      (BDeriv_litT_ty Obj.zeroTy (EvalPR.lamTTy (numTTy (encExpr nat)) (numTTy zeroCode)))
      (BDeriv_lamTT_defeq Obj.zeroTy (litTTy (numTTy (encExpr nat))) (litTTy (numTTy (encExpr nat)))
        (litTTy (numTTy zeroCode)) (litTTy (numTTy zeroCode))
        (BDeriv_litT_ty Obj.zeroTy (numTTy (encExpr nat))) (BDeriv_litT_ty Obj.zeroTy (numTTy zeroCode)))
      (BDeriv_lamTT_defeq Obj.zeroTy (numTTy _) (numTTy _) (numTTy _) (numTTy _) hdn_num hdz_num)
      h1 h2
    exact BInhabT_congr Obj.zeroTy Obj.zeroTy (EqNTTy (litTTy (EvalPR.lamTTy (numTTy (encExpr nat)) (numTTy zeroCode))) (lamTTTy (numTTy _) (numTTy _)))
      (EqNTTy (litTTy const0Ty) (numTTy _)) (Thm.refl Obj.zeroTy) (by rw [hc0_def]; orw_ [lamTT_numT]) h3
  have hlit_c1 : Thm (bounded natEnv) Γ (BInhabT zero (EqNT (litT const1) (numT (encExpr const1)))) := by
    have hc1_def : const1 = EvalPR.lamT (numT (encExpr nat)) (numT oneCode) := rfl
    have h1 : Thm (bounded natEnv) Γ (BInhabT zero (EqNT (litT (EvalPR.lamT (numT (encExpr nat)) (numT oneCode)))
        (lamTT (litT (numT (encExpr nat))) (litT (numT oneCode))))) :=
      BInhabT_EqNT_symm Obj.zeroTy (lamTTTy (litTTy (numTTy (encExpr nat))) (litTTy (numTTy oneCode)))
        (litTTy (EvalPR.lamTTy (numTTy (encExpr nat)) (numTTy oneCode)))
        (BDeriv_lamTT_defeq Obj.zeroTy (litTTy (numTTy (encExpr nat))) (litTTy (numTTy (encExpr nat)))
          (litTTy (numTTy oneCode)) (litTTy (numTTy oneCode))
          (BDeriv_litT_ty Obj.zeroTy (numTTy (encExpr nat))) (BDeriv_litT_ty Obj.zeroTy (numTTy oneCode)))
        (BDeriv_litT_ty Obj.zeroTy (EvalPR.lamTTy (numTTy (encExpr nat)) (numTTy oneCode)))
        (BInhabT_litT_lam Obj.zeroTy (numTTy (encExpr nat)) (numTTy oneCode))
    have h2 := h_lam_congr (BDeriv_litT_ty Obj.zeroTy (numTTy (encExpr nat))) hdn_num
      (BDeriv_litT_ty Obj.zeroTy (numTTy oneCode)) hdo_num
      (h_lit_numT (encExpr nat)) (h_lit_numT oneCode)
    have h3 := BInhabT_EqNT_trans Obj.zeroTy (litTTy (EvalPR.lamTTy (numTTy (encExpr nat)) (numTTy oneCode)))
      (lamTTTy (litTTy (numTTy (encExpr nat))) (litTTy (numTTy oneCode)))
      (lamTTTy (numTTy _) (numTTy _))
      (BDeriv_litT_ty Obj.zeroTy (EvalPR.lamTTy (numTTy (encExpr nat)) (numTTy oneCode)))
      (BDeriv_lamTT_defeq Obj.zeroTy (litTTy (numTTy (encExpr nat))) (litTTy (numTTy (encExpr nat)))
        (litTTy (numTTy oneCode)) (litTTy (numTTy oneCode))
        (BDeriv_litT_ty Obj.zeroTy (numTTy (encExpr nat))) (BDeriv_litT_ty Obj.zeroTy (numTTy oneCode)))
      (BDeriv_lamTT_defeq Obj.zeroTy (numTTy _) (numTTy _) (numTTy _) (numTTy _) hdn_num hdo_num) h1 h2
    exact BInhabT_congr Obj.zeroTy Obj.zeroTy (EqNTTy (litTTy (EvalPR.lamTTy (numTTy (encExpr nat)) (numTTy oneCode))) (lamTTTy (numTTy _) (numTTy _)))
      (EqNTTy (litTTy const1Ty) (numTTy _)) (Thm.refl Obj.zeroTy) (by rw [hc1_def]; orw_ [lamTT_numT]) h3
  have h_app_congr : ∀ {a1 a2 b1 b2 : VExpr},
      Thm (bounded natEnv) Γ (BDeriv natT zero a1 a1 natCode) → Thm (bounded natEnv) Γ (BDeriv natT zero a2 a2 natCode) →
      Thm (bounded natEnv) Γ (BDeriv natT zero b1 b1 natCode) → Thm (bounded natEnv) Γ (BDeriv natT zero b2 b2 natCode) →
      Thm (bounded natEnv) Γ (BInhabT zero (EqNT a1 a2)) → Thm (bounded natEnv) Γ (BInhabT zero (EqNT b1 b2)) →
      (ha1 : Tm (bounded natEnv) Γ a1 := by otype) → (ha2 : Tm (bounded natEnv) Γ a2 := by otype) →
      (hb1 : Tm (bounded natEnv) Γ b1 := by otype) → (hb2 : Tm (bounded natEnv) Γ b2 := by otype) →
      Thm (bounded natEnv) Γ (BInhabT zero (EqNT (appTT a1 b1) (appTT a2 b2))) := fun {a1 a2 b1 b2} da1 da2 db1 db2 eq1 eq2 ha1 ha2 hb1 hb2 => by
    have hc : Thm (bounded natEnv) [] (allN 4 (Obj.imp (EqN (.bvar 3) (.bvar 2)) (Obj.imp (EqN (.bvar 1) (.bvar 0))
        (EqN (EvalPR.appT (.bvar 3) (.bvar 1)) (EvalPR.appT (.bvar 2) (.bvar 0)))))) := by
      refine Thm.allI (Thm.allI (Thm.allI (Thm.allI (Thm.introH (EqNTy (bvN 3) (bvN 2)) fun h1 =>
        (Thm.introH (Q := EqN (EvalPR.appT (.bvar 4) (.bvar 2)) (EvalPR.appT (.bvar 3) (.bvar 1)))
          (EqNTy (bvN 2) (bvN 1)) fun h2 => ?_).cast (by simp only [VExpr.lift, obj_simp])))))
      have h1' : Thm (bounded natEnv) _ ((.bvar 5) =ₒ (.bvar 4)) :=
        (h1.weak (A := EqN (.bvar 2) (.bvar 1))).cast (by simp only [VExpr.lift, obj_simp])
      have h2' : Thm (bounded natEnv) _ ((.bvar 3) =ₒ (.bvar 2)) := h2.cast (by simp only [VExpr.lift, obj_simp])
      exact (by orw_ [h1', h2'] : Thm (bounded natEnv) _ (EvalPR.appT (.bvar 5) (.bvar 3) =ₒ EvalPR.appT (.bvar 4) (.bvar 2))).cast
        (by simp only [VExpr.lift, obj_simp])
    have has : Tms (bounded natEnv) Γ [a1, a2, b1, b2] := .cons ha1 (.cons ha2 (.cons hb1 (.cons hb2 .nil)))
    have hlc := BInhabT_closed_allN (as := [a1, a2, b1, b2]) hc Obj.zeroTy has rfl
      (fun i hi => by match i with | 0 => exact da1 | 1 => exact da2 | 2 => exact db1 | 3 => exact db2)
    have hrc : Thm (bounded natEnv) Γ (instArgsT [a1, a2, b1, b2] (numT (encExpr (Obj.imp (EqN (.bvar 3) (.bvar 2)) (Obj.imp (EqN (.bvar 1) (.bvar 0))
        (EqN (EvalPR.appT (.bvar 3) (.bvar 1)) (EvalPR.appT (.bvar 2) (.bvar 0))))))) =ₒ
        impE (EqNT a1 a2) (impE (EqNT b1 b2) (EqNT (appTT a1 b1) (appTT a2 b2)))) := by
      rw [instArgsT_eq_at0]
      exact ia_imp has (ia_EqN has (ia_bv0 has 3 a1) (ia_bv0 has 2 a2))
        (ia_imp has (ia_EqN has (ia_bv0 has 1 b1) (ia_bv0 has 0 b2))
          (ia_EqN has (ia_appT has (ia_bv0 has 3 a1) (ia_bv0 has 1 b1)) (ia_appT has (ia_bv0 has 2 a2) (ia_bv0 has 0 b2))))
    exact BInhabT_mp Obj.zeroTy (by otype) (by otype) (BInhabT_mp Obj.zeroTy (by otype) (by otype)
      (BInhabT_congr Obj.zeroTy Obj.zeroTy (by otype) (by otype) (Thm.refl Obj.zeroTy) hrc hlc) eq1) eq2
  have hc0T : Tm (bounded natEnv) Γ const0 := const0Ty
  have hc1T : Tm (bounded natEnv) Γ const1 := const1Ty
  have he1T : Tm (bounded natEnv) Γ e1 := EvalPR.appTTy he (numTTy zeroCode)
  have he2T : Tm (bounded natEnv) Γ e2 := EvalPR.appTTy he1T hc0T
  have hde_lit := BDeriv_litT_ty Obj.zeroTy he
  have hdz_lit := BDeriv_litT_ty (env := bounded natEnv) (Γ := Γ) Obj.zeroTy (numTTy zeroCode)
  have hde1_lit := BDeriv_litT_ty Obj.zeroTy he1T
  have hde2_lit := BDeriv_litT_ty Obj.zeroTy he2T
  have hde'_lit := BDeriv_litT_ty Obj.zeroTy he'
  have hdc0_lit := BDeriv_litT_ty Obj.zeroTy hc0T
  have hdc1_lit := BDeriv_litT_ty Obj.zeroTy hc1T
  have hdc0_num := BDeriv.of_closed (env := bounded natEnv) (Γ := Γ) hc0_cl hc0_cl closed_nat (const0Ty (env := bounded natEnv) (Γ := [])) Obj.zeroTy
  have hdc1_num := BDeriv.of_closed (env := bounded natEnv) (Γ := Γ) hc1_cl hc1_cl closed_nat (const1Ty (env := bounded natEnv) (Γ := [])) Obj.zeroTy
  have hd_app1a := BDeriv_appTT_defeq Obj.zeroTy (litTTy he) (litTTy he) (litTTy (numTTy zeroCode)) (litTTy (numTTy zeroCode)) hde_lit hdz_lit
  have hd_app1 := BDeriv_appTT_defeq Obj.zeroTy (litTTy he) (litTTy he) (numTTy _) (numTTy _) hde_lit hdz_num
  have hd_app2 := BDeriv_appTT_defeq Obj.zeroTy (appTTTy (litTTy he) (numTTy _)) (appTTTy (litTTy he) (numTTy _)) (numTTy _) (numTTy _) hd_app1 hdc0_num
  have hd_app3 := BDeriv_appTT_defeq Obj.zeroTy (by otype) (by otype) (numTTy _) (numTTy _) hd_app2 hdc1_num
  have h_e1a : Thm (bounded natEnv) Γ (BInhabT zero (EqNT (litT e1) (appTT (litT e) (litT (numT zeroCode))))) :=
    BInhabT_EqNT_symm Obj.zeroTy (appTTTy (litTTy he) (litTTy (numTTy zeroCode))) (litTTy he1T) hd_app1a hde1_lit
      (BInhabT_litT_app Obj.zeroTy he (numTTy zeroCode))
  have h_e1b := h_app_congr hde_lit hde_lit hdz_lit hdz_num
    (BInhabT_EqNT_refl Obj.zeroTy (litTTy he) hde_lit) (h_lit_numT zeroCode)
    (litTTy he) (litTTy he) (litTTy (numTTy zeroCode)) (numTTy _)
  have h_e1 : Thm (bounded natEnv) Γ (BInhabT zero (EqNT (litT e1) (appTT (litT e) (numT (encExpr (numT zeroCode)))))) :=
    BInhabT_EqNT_trans Obj.zeroTy (litTTy he1T) (appTTTy (litTTy he) (litTTy (numTTy zeroCode))) (appTTTy (litTTy he) (numTTy _)) hde1_lit hd_app1a hd_app1 h_e1a h_e1b
  have hd_e1c0 := BDeriv_appTT_defeq Obj.zeroTy (litTTy he1T) (litTTy he1T) (litTTy hc0T) (litTTy hc0T) hde1_lit hdc0_lit
  have h_e2a : Thm (bounded natEnv) Γ (BInhabT zero (EqNT (litT e2) (appTT (litT e1) (litT const0)))) :=
    BInhabT_EqNT_symm Obj.zeroTy (appTTTy (litTTy he1T) (litTTy hc0T)) (litTTy he2T) hd_e1c0
      hde2_lit (BInhabT_litT_app Obj.zeroTy he1T hc0T)
  have h_e2b := h_app_congr hde1_lit hd_app1 hdc0_lit hdc0_num h_e1 hlit_c0
    (litTTy he1T) (appTTTy (litTTy he) (numTTy _)) (litTTy hc0T) (numTTy _)
  have h_e2 : Thm (bounded natEnv) Γ (BInhabT zero (EqNT (litT e2) (appTT (appTT (litT e) (numT (encExpr (numT zeroCode)))) (numT (encExpr const0))))) :=
    BInhabT_EqNT_trans Obj.zeroTy (litTTy he2T) (appTTTy (litTTy he1T) (litTTy hc0T)) (by otype) hde2_lit hd_e1c0 hd_app2 h_e2a h_e2b
  have hd_e2c1 := BDeriv_appTT_defeq Obj.zeroTy (litTTy he2T) (litTTy he2T) (litTTy hc1T) (litTTy hc1T) hde2_lit hdc1_lit
  have h_e3a : Thm (bounded natEnv) Γ (BInhabT zero (EqNT (litT e') (appTT (litT e2) (litT const1)))) :=
    BInhabT_EqNT_symm Obj.zeroTy (appTTTy (litTTy he2T) (litTTy hc1T)) (litTTy he') hd_e2c1
      hde'_lit (BInhabT_litT_app Obj.zeroTy he2T hc1T)
  have h_e3b := h_app_congr hde2_lit hd_app2 hdc1_lit hdc1_num h_e2 hlit_c1
    (litTTy he2T) (by otype) (litTTy hc1T) (numTTy _)
  have h_e3 : Thm (bounded natEnv) Γ (BInhabT zero (EqNT (litT e') (appTT (appTT (appTT (litT e) (numT (encExpr (numT zeroCode)))) (numT (encExpr const0))) (numT (encExpr const1))))) :=
    BInhabT_EqNT_trans Obj.zeroTy (litTTy he') (appTTTy (litTTy he2T) (litTTy hc1T)) (by otype) hde'_lit hd_e2c1 hd_app3 h_e3a h_e3b
  have has : Tms (bounded natEnv) Γ [litT e, litT e'] := .cons (litTTy he) (.cons (litTTy he') .nil)
  have hred : Thm (bounded natEnv) Γ (instArgsT [litT e, litT e'] (numT (encExpr
      (Obj.imp (EqN (.bvar 0) (EvalPR.appT (EvalPR.appT (EvalPR.appT (.bvar 1) (numT zeroCode)) const0) const1))
        (Obj.imp (Ev (Realize.kr [] [] X₀) (.bvar 1)) (LemEvalProp (.bvar 0)))))) =ₒ
      impE (EqNT (litT e') (appTT (appTT (appTT (litT e) (numT (encExpr (numT zeroCode)))) (numT (encExpr const0))) (numT (encExpr const1))))
        (impE (EvT (numT (encExpr (Realize.kr [] [] X₀))) (litT e)) (tmplH [litT e'] (LemEvalProp (.bvar 0)) 0))) := by
    have hlem_inst : Thm (bounded natEnv) Γ (instArgsTAt 0 [litT e, litT e'] (numT (encExpr (LemEvalProp (.bvar 0)))) =ₒ
        tmplH [litT e'] (LemEvalProp (.bvar 0)) 0) := by
      rw [← instArgsT_eq_at0, instArgsT_cons, instArgsT_cons, instArgsT_nil]
      simp only [List.length_cons, List.length_nil]
      have h0 := tmplH_nil (env := bounded natEnv) (Γ := Γ) (LemEvalProp (.bvar 0)) 1
      have h1 := instT_tmplH_num (env := bounded natEnv) (Γ := Γ) (hs := []) .nil (fun _ h => nomatch h) (litTTy he')
        (fun k => Obj.liftT_litT (litTy k) Obj.zeroTy he') (LemEvalProp (.bvar 0)) 0
      orw_ [instT_closed_expr (LemEvalProp (.bvar 0)) 1 hlem_cl (litTTy he) (litTy 1) (le_refl (litTy 1)),
        ← h1, h0]
    rw [instArgsT_eq_at0]
    exact ia_imp has
      (ia_EqN has (ia_bv0 has 0 (litT e'))
        (ia_appT has (ia_appT has (ia_appT has (ia_bv0 has 1 (litT e)) (ia_cl has (numT zeroCode) hzc_cl))
          (ia_cl has const0 hc0_cl)) (ia_cl has const1 hc1_cl)))
      (ia_imp has (ia_Ev has (ia_cl has (Realize.kr [] [] X₀) hX0_cl) (ia_bv0 has 1 (litT e))) hlem_inst)
  have hmp1 := BInhabT_mp Obj.zeroTy (by otype) (by otype)
    (BInhabT_congr Obj.zeroTy Obj.zeroTy (instArgsTTy [litT e, litT e'] has (numTTy _)) (by otype) (Thm.refl Obj.zeroTy) hred hl) h_e3
  have hlem := BInhabT_mp Obj.zeroTy (by otype) (tmplHTy (.cons (litTTy he') .nil) (LemEvalProp (.bvar 0)) 0) hmp1 hEv
  exact ProvSymT_of_BInhabT_zero he' hlem

end ExtractionCombinators

end Incomplete.RealizeObj
