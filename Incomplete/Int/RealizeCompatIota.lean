module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.RealizeParSub

/-!
# Closed-Term `parSubT`, Large-Motive `iota` Formulas, and `Case4HeadT` (`RealizeCompat`)

Provides the compatibility, closed-term substitution, and Case-4 structural layer consumed by `RealizeMain`:

1. **Closed-expression `parSubT` & `liftT` invariance**: `parSubT_closedN_expr`, `parSubT_closed_expr`,
   and one-line invariance corollaries for `motiveTyT`, `recConstT`, `recTyT`, `iotaZero*T`, `iotaSucc*T`.
2. **Parametric `krT` formulas for `motiveTyT`, `recTyT`, `iotaZero*T`, `iotaSucc*T`, and large `eta`**:
   computes `krT` of the four `iota` bodies under a large-motive state `(2 :: γ, K :: σk, R :: σr, V :: σv, sh)`
   and derives exact `krT` / `instL1T` / `appE` formulas for all Case-4 base constants and types.
3. **Case-4 structural invariant (`Case4BaseT`, `Case4HeadT`, `CtxCase4HeadT`, `bdefeq_isLargeT_zero_nat`,
   `bdefeq_Case4HeadT_nat`)**: proves every derivable term in `BDeriv natT` satisfies `isLargeT = 0`,
   and every Case-4 type (`0 < isLargeT A ∧ flevelT A = 2`) is a small-domain `Pi`-spine around
   `recTyT u`, `iotaZeroTyT u`, or `iotaSuccTyT u` (`le1T u = 0 ∧ levT u = 2`).
-/

@[expose] public section

namespace Incomplete.RealizeObj
open Lean4Lean
open Obj hiding tlL appT appT_liftN appT_inst
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct
  FriedmanObj FriedmanCtx FriedmanSound Realize

attribute [local irreducible] krRzT flevelT nthLvlT nthExprT nthBvarT instL1T
  extSt liftListT instListT isLargeT
  krPiPropSmallT krPiPropLargeT rzPiSmallT rzPiLargeT
  krT rzT krLevelT packSt stγ stK stR stV stSh
  NoLargeSortT isLargeFamT okTyT lsPosT HygieneT
  parSubT extSubN extSubT

/-! ### Part 1: Closed-Expression `parSubT` & `liftT` Invariance -/

section ClosedParSub
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1600000

private theorem numTTy {Δ : List VExpr} (n : Nat) : Tm env Δ (numT n) := by otype

private theorem parSubT_pi_tag {θ sh D B : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh)
    (hD : Tm env Γ D) (hB : Tm env Γ B) :
    Thm env Γ (parSubT θ sh (tagT 7 5 (pair D B)) =ₒ
      tagT 7 5 (pair (parSubT θ sh D) (parSubT (extSubT θ) (S sh) B))) :=
  parSubT_pi hθ hsh hD hB

private theorem parSubT_lam_tag {θ sh D b : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh)
    (hD : Tm env Γ D) (hb : Tm env Γ b) :
    Thm env Γ (parSubT θ sh (tagT 7 4 (pair D b)) =ₒ
      tagT 7 4 (pair (parSubT θ sh D) (parSubT (extSubT θ) (S sh) b))) :=
  parSubT_lam hθ hsh hD hb

private theorem parSubT_app_tag {θ sh f a : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh)
    (hf : Tm env Γ f) (ha : Tm env Γ a) :
    Thm env Γ (parSubT θ sh (tagT 7 3 (pair f a)) =ₒ
      tagT 7 3 (pair (parSubT θ sh f) (parSubT θ sh a))) :=
  parSubT_app hθ hsh hf ha

private theorem parSubT_sort_tag {θ sh u : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hu : Tm env Γ u) :
    Thm env Γ (parSubT θ sh (tagT 7 1 u) =ₒ tagT 7 1 u) :=
  parSubT_sort hθ hsh hu

private theorem parSubT_const_tag {θ sh c ls : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh)
    (hc : Tm env Γ c) (hls : Tm env Γ ls) :
    Thm env Γ (parSubT θ sh (tagT 7 2 (pair c ls)) =ₒ tagT 7 2 (pair c ls)) :=
  parSubT_const hθ hsh hc hls

/-- Any concrete expression `e` with `e.ClosedN k` is fixed by `parSubT (extSubN (lit k) θ) (add (lit k) sh)`. -/
theorem parSubT_closedN_expr : ∀ (e : VExpr) (k : Nat), e.ClosedN k →
    ∀ {θ sh : VExpr}, Tm env Γ θ → Tm env Γ sh →
      Thm env Γ (parSubT (extSubN (lit k) θ) (add (lit k) sh) (numT (encExpr e)) =ₒ numT (encExpr e))
  | .bvar i, k, hik, θ, sh, hθ, hsh => by
    have hb : Thm env Γ (numT (encExpr (.bvar i)) =ₒ bvarE (lit i)) := by
      unfold bvarE tagT; rw [lit_zero]; orw_ [numT_enc_bvar_mul i, numT_lit i, add_zero]
    orw_ [hb, parSubT_bvar (by otype) (by otype) (litTy i),
      nthBvarT_extSubN_lt (litTy k) (litTy i) hθ (by otype) (lit_lt hik)]
  | .sort l, k, _, θ, sh, hθ, hsh => by
    have hs : Thm env Γ (numT (encExpr (.sort l)) =ₒ sortE (numT (encLevel l))) := numT_enc_sort l
    orw_ [hs, parSubT_sort (by otype) (by otype) (by otype)]
  | .const c ls, k, _, θ, sh, hθ, hsh => by
    have hc : Thm env Γ (numT (encExpr (.const c ls)) =ₒ constE (numT (encName c)) (numT (encList encLevel ls))) :=
      numT_enc_const c ls
    orw_ [hc, parSubT_const (by otype) (by otype) (by otype) (by otype)]
  | .app f a, k, ⟨hf, ha⟩, θ, sh, hθ, hsh => by
    have happ : Thm env Γ (numT (encExpr (.app f a)) =ₒ appE (numT (encExpr f)) (numT (encExpr a))) :=
      numT_enc_app f a
    orw_ [happ, parSubT_app (by otype) (by otype) (by otype) (by otype),
      parSubT_closedN_expr f k hf hθ hsh, parSubT_closedN_expr a k ha hθ hsh]
  | .lam D b, k, ⟨hD, hb⟩, θ, sh, hθ, hsh => by
    have hlam : Thm env Γ (numT (encExpr (.lam D b)) =ₒ lamE (numT (encExpr D)) (numT (encExpr b))) :=
      numT_enc_lam D b
    have ihD := parSubT_closedN_expr D k hD hθ hsh
    have ihb := parSubT_closedN_expr b (k + 1) hb hθ hsh
    have hex : Thm env Γ (extSubN (lit (k + 1)) θ =ₒ extSubT (extSubN (lit k) θ)) := by
      rw [show lit (k + 1) = S (lit k) from rfl]; exact extSubN_succ (litTy k) hθ
    have hadd : Thm env Γ (add (lit (k + 1)) sh =ₒ S (add (lit k) sh)) := by
      rw [show lit (k + 1) = S (lit k) from rfl]; exact succ_add (litTy k) hsh
    orw_ [hex, hadd] at ihb
    orw_ [hlam, parSubT_lam (by otype) (by otype) (by otype) (by otype), ihD, ihb]
  | .forallE D B, k, ⟨hD, hB⟩, θ, sh, hθ, hsh => by
    have hpi : Thm env Γ (numT (encExpr (.forallE D B)) =ₒ piE (numT (encExpr D)) (numT (encExpr B))) :=
      numT_enc_forallE D B
    have ihD := parSubT_closedN_expr D k hD hθ hsh
    have ihB := parSubT_closedN_expr B (k + 1) hB hθ hsh
    have hex : Thm env Γ (extSubN (lit (k + 1)) θ =ₒ extSubT (extSubN (lit k) θ)) := by
      rw [show lit (k + 1) = S (lit k) from rfl]; exact extSubN_succ (litTy k) hθ
    have hadd : Thm env Γ (add (lit (k + 1)) sh =ₒ S (add (lit k) sh)) := by
      rw [show lit (k + 1) = S (lit k) from rfl]; exact succ_add (litTy k) hsh
    orw_ [hex, hadd] at ihB
    orw_ [hpi, parSubT_pi (by otype) (by otype) (by otype) (by otype), ihD, ihB]
  | .proj s i e, k, he, θ, sh, hθ, hsh => by
    have hpr : Thm env Γ (numT (encExpr (.proj s i e)) =ₒ projE (numT (encName s)) (lit i) (numT (encExpr e))) := by
      unfold projE; orw_ [numT_enc_proj s i e, numT_lit i]
    orw_ [hpr, parSubT_proj (by otype) (by otype) (by otype) (litTy i) (by otype),
      parSubT_closedN_expr e k he hθ hsh]

theorem parSubT_closed_expr (e : VExpr) (he : e.ClosedN 0) {θ sh : VExpr}
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) :
    Thm env Γ (parSubT θ sh (numT (encExpr e)) =ₒ numT (encExpr e)) := by
  have h := parSubT_closedN_expr e 0 he hθ hsh
  rw [lit_zero] at h
  orw_ [extSubN_zero hθ, zero_add hsh] at h
  exact h

theorem closed_nat' : nat.ClosedN 0 := by simp [nat, VExpr.ClosedN]
private theorem closed_zero' : Incomplete.zero.ClosedN 0 := by simp [Incomplete.zero, VExpr.ClosedN]
private theorem closed_succ' : Incomplete.succ.ClosedN 0 := by simp [Incomplete.succ, VExpr.ClosedN]
theorem closed_zeroTy : zeroTy.ClosedN 1 := by simp [zeroTy, Incomplete.zero, VExpr.ClosedN]
theorem closed_succTy : succTy.ClosedN 2 := by
  simp [succTy, nat, Incomplete.succ, VExpr.ClosedN]

private theorem tag7_pair_congr (t : Nat) {a1 a2 b1 b2 : VExpr}
    (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2)
    (ha : Thm env Γ (a1 =ₒ a2)) (hb : Thm env Γ (b1 =ₒ b2)) :
    Thm env Γ (tagT 7 t (pair a1 b1) =ₒ tagT 7 t (pair a2 b2)) := by
  have hp : Thm env Γ (pair a1 b1 =ₒ pair a2 b2) := by orw_ [ha, hb]
  unfold tagT; orw_ [hp]

private theorem liftT_pi_fix {m D B k : VExpr}
    (hm : Tm env Γ m) (hD : Tm env Γ D) (hB : Tm env Γ B) (hk : Tm env Γ k)
    (hDf : Thm env Γ (liftT m D k =ₒ D)) (hBf : Thm env Γ (liftT m B (S k) =ₒ B)) :
    Thm env Γ (liftT m (tagT 7 5 (pair D B)) k =ₒ tagT 7 5 (pair D B)) :=
  Thm.trans (by otype) (by otype) (by otype)
    (liftT_forallE hm hD hB hk)
    (tag7_pair_congr 5 (by otype) hD (by otype) hB hDf hBf)

private theorem liftT_lam_fix {m D b k : VExpr}
    (hm : Tm env Γ m) (hD : Tm env Γ D) (hb : Tm env Γ b) (hk : Tm env Γ k)
    (hDf : Thm env Γ (liftT m D k =ₒ D)) (hbf : Thm env Γ (liftT m b (S k) =ₒ b)) :
    Thm env Γ (liftT m (tagT 7 4 (pair D b)) k =ₒ tagT 7 4 (pair D b)) :=
  Thm.trans (by otype) (by otype) (by otype)
    (liftT_lam hm hD hb hk)
    (tag7_pair_congr 4 (by otype) hD (by otype) hb hDf hbf)

private theorem liftT_app_fix {m f a k : VExpr}
    (hm : Tm env Γ m) (hf : Tm env Γ f) (ha : Tm env Γ a) (hk : Tm env Γ k)
    (hff : Thm env Γ (liftT m f k =ₒ f)) (haf : Thm env Γ (liftT m a k =ₒ a)) :
    Thm env Γ (liftT m (tagT 7 3 (pair f a)) k =ₒ tagT 7 3 (pair f a)) :=
  Thm.trans (by otype) (by otype) (by otype)
    (liftT_app hm hf ha hk)
    (tag7_pair_congr 3 (by otype) hf (by otype) ha hff haf)

private theorem parSubT_pi_fix {θ sh D B : VExpr}
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hD : Tm env Γ D) (hB : Tm env Γ B)
    (hDf : Thm env Γ (parSubT θ sh D =ₒ D))
    (hBf : Thm env Γ (parSubT (extSubT θ) (S sh) B =ₒ B)) :
    Thm env Γ (parSubT θ sh (tagT 7 5 (pair D B)) =ₒ tagT 7 5 (pair D B)) :=
  Thm.trans (by otype) (by otype) (by otype)
    (parSubT_pi_tag hθ hsh hD hB)
    (tag7_pair_congr 5 (by otype) hD (by otype) hB hDf hBf)

private theorem parSubT_lam_fix {θ sh D b : VExpr}
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hD : Tm env Γ D) (hb : Tm env Γ b)
    (hDf : Thm env Γ (parSubT θ sh D =ₒ D))
    (hbf : Thm env Γ (parSubT (extSubT θ) (S sh) b =ₒ b)) :
    Thm env Γ (parSubT θ sh (tagT 7 4 (pair D b)) =ₒ tagT 7 4 (pair D b)) :=
  Thm.trans (by otype) (by otype) (by otype)
    (parSubT_lam_tag hθ hsh hD hb)
    (tag7_pair_congr 4 (by otype) hD (by otype) hb hDf hbf)

private theorem parSubT_app_fix {θ sh f a : VExpr}
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hf : Tm env Γ f) (ha : Tm env Γ a)
    (hff : Thm env Γ (parSubT θ sh f =ₒ f))
    (haf : Thm env Γ (parSubT θ sh a =ₒ a)) :
    Thm env Γ (parSubT θ sh (tagT 7 3 (pair f a)) =ₒ tagT 7 3 (pair f a)) :=
  Thm.trans (by otype) (by otype) (by otype)
    (parSubT_app_tag hθ hsh hf ha)
    (tag7_pair_congr 3 (by otype) hf (by otype) ha hff haf)

theorem liftT_motiveTyT {m u k : VExpr} (hm : Tm env Γ m) (hu : Tm env Γ u) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (motiveTyT u) k =ₒ motiveTyT u) :=
  liftT_pi_fix hm (numTTy (encExpr nat)) (by otype) hk
    (liftT_closed_expr nat 0 closed_nat' hm hk (zero_le hk))
    (liftT_sort hm hu (STy hk))

theorem liftT_recConstT' {m u k : VExpr} (hm : Tm env Γ m) (hu : Tm env Γ u) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (recConstT u) k =ₒ recConstT u) := by
  unfold recConstT tagT; exact liftT_const hm (by otype) hk

private theorem liftT_bvar_closed {m k : VExpr} (i : Nat) (n : Nat) (h : i < n)
    (hm : Tm env Γ m) (hk : Tm env Γ k) (hle : Thm env Γ (lit n ≤ₒ k)) :
    Thm env Γ (liftT m (numT (encExpr (.bvar i))) k =ₒ numT (encExpr (.bvar i))) :=
  liftT_closed_expr (.bvar i) n h hm hk hle

theorem liftT_recTyT {m u k : VExpr} (hm : Tm env Γ m) (hu : Tm env Γ u) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (recTyT u) k =ₒ recTyT u) := by
  have hc4 : (VExpr.app (.bvar 3) (.bvar 0)).ClosedN 4 := by simp [VExpr.ClosedN]
  have h1 : Thm env Γ (lit 1 ≤ₒ S k) := succ_le_succ Obj.zeroTy hk (zero_le hk)
  have h2 : Thm env Γ (lit 2 ≤ₒ S (S k)) := succ_le_succ (litTy 1) (STy hk) h1
  have h3 : Thm env Γ (lit 3 ≤ₒ S (S (S k))) := succ_le_succ (litTy 2) (STy (STy hk)) h2
  have h4 : Thm env Γ (lit 4 ≤ₒ S (S (S (S k)))) := succ_le_succ (litTy 3) (STy (STy (STy hk))) h3
  exact liftT_pi_fix hm (by otype) (by otype) hk (liftT_motiveTyT hm hu hk)
    (liftT_pi_fix hm (numTTy _) (by otype) (STy hk) (liftT_closed_expr zeroTy 1 closed_zeroTy hm (STy hk) h1)
      (liftT_pi_fix hm (numTTy _) (by otype) (STy (STy hk)) (liftT_closed_expr succTy 2 closed_succTy hm (STy (STy hk)) h2)
        (liftT_pi_fix hm (numTTy _) (numTTy _) (STy (STy (STy hk)))
          (liftT_closed_expr nat 0 closed_nat' hm (STy (STy (STy hk))) (zero_le (STy (STy (STy hk)))))
          (liftT_closed_expr (.app (.bvar 3) (.bvar 0)) 4 hc4 hm (STy (STy (STy (STy hk)))) h4))))

theorem liftT_iotaZeroLhsT {m u k : VExpr} (hm : Tm env Γ m) (hu : Tm env Γ u) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (iotaZeroLhsT u) k =ₒ iotaZeroLhsT u) := by
  have h1 : Thm env Γ (lit 1 ≤ₒ S k) := succ_le_succ Obj.zeroTy hk (zero_le hk)
  have h2 : Thm env Γ (lit 2 ≤ₒ S (S k)) := succ_le_succ (litTy 1) (STy hk) h1
  have h3 : Thm env Γ (lit 3 ≤ₒ S (S (S k))) := succ_le_succ (litTy 2) (STy (STy hk)) h2
  have hk3 : Tm env Γ (S (S (S k))) := STy (STy (STy hk))
  have ha1 := liftT_app_fix hm (by otype) (numTTy _) hk3 (liftT_recConstT' hm hu hk3) (liftT_bvar_closed 2 3 (by decide) hm hk3 h3)
  have ha2 := liftT_app_fix hm (by otype) (numTTy _) hk3 ha1 (liftT_bvar_closed 1 3 (by decide) hm hk3 h3)
  have ha3 := liftT_app_fix hm (by otype) (numTTy _) hk3 ha2 (liftT_bvar_closed 0 3 (by decide) hm hk3 h3)
  have ha4 := liftT_app_fix hm (by otype) (numTTy _) hk3 ha3 (liftT_closed_expr Incomplete.zero 0 closed_zero' hm hk3 (zero_le hk3))
  exact liftT_lam_fix hm (by otype) (by otype) hk (liftT_motiveTyT hm hu hk)
    (liftT_lam_fix hm (numTTy _) (by otype) (STy hk) (liftT_closed_expr zeroTy 1 closed_zeroTy hm (STy hk) h1)
      (liftT_lam_fix hm (numTTy _) (by otype) (STy (STy hk)) (liftT_closed_expr succTy 2 closed_succTy hm (STy (STy hk)) h2) ha4))

theorem liftT_iotaZeroRhsT {m u k : VExpr} (hm : Tm env Γ m) (hu : Tm env Γ u) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (iotaZeroRhsT u) k =ₒ iotaZeroRhsT u) := by
  have h1 : Thm env Γ (lit 1 ≤ₒ S k) := succ_le_succ Obj.zeroTy hk (zero_le hk)
  have h2 : Thm env Γ (lit 2 ≤ₒ S (S k)) := succ_le_succ (litTy 1) (STy hk) h1
  have h3 : Thm env Γ (lit 3 ≤ₒ S (S (S k))) := succ_le_succ (litTy 2) (STy (STy hk)) h2
  exact liftT_lam_fix hm (by otype) (by otype) hk (liftT_motiveTyT hm hu hk)
    (liftT_lam_fix hm (numTTy _) (by otype) (STy hk) (liftT_closed_expr zeroTy 1 closed_zeroTy hm (STy hk) h1)
      (liftT_lam_fix hm (numTTy _) (numTTy _) (STy (STy hk)) (liftT_closed_expr succTy 2 closed_succTy hm (STy (STy hk)) h2)
        (liftT_bvar_closed 1 3 (by decide) hm (STy (STy (STy hk))) h3)))

theorem liftT_iotaSuccLhsT {m u k : VExpr} (hm : Tm env Γ m) (hu : Tm env Γ u) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (iotaSuccLhsT u) k =ₒ iotaSuccLhsT u) := by
  have h1 : Thm env Γ (lit 1 ≤ₒ S k) := succ_le_succ Obj.zeroTy hk (zero_le hk)
  have h2 : Thm env Γ (lit 2 ≤ₒ S (S k)) := succ_le_succ (litTy 1) (STy hk) h1
  have h3 : Thm env Γ (lit 3 ≤ₒ S (S (S k))) := succ_le_succ (litTy 2) (STy (STy hk)) h2
  have h4 : Thm env Γ (lit 4 ≤ₒ S (S (S (S k)))) := succ_le_succ (litTy 3) (STy (STy (STy hk))) h3
  have hsc4 : (VExpr.app Incomplete.succ (.bvar 0)).ClosedN 4 := by simp [Incomplete.succ, VExpr.ClosedN]
  have hk4 : Tm env Γ (S (S (S (S k)))) := STy (STy (STy (STy hk)))
  have ha1 := liftT_app_fix hm (by otype) (numTTy _) hk4 (liftT_recConstT' hm hu hk4) (liftT_bvar_closed 3 4 (by decide) hm hk4 h4)
  have ha2 := liftT_app_fix hm (by otype) (numTTy _) hk4 ha1 (liftT_bvar_closed 2 4 (by decide) hm hk4 h4)
  have ha3 := liftT_app_fix hm (by otype) (numTTy _) hk4 ha2 (liftT_bvar_closed 1 4 (by decide) hm hk4 h4)
  have ha4 := liftT_app_fix hm (by otype) (numTTy _) hk4 ha3 (liftT_closed_expr (.app Incomplete.succ (.bvar 0)) 4 hsc4 hm hk4 h4)
  exact liftT_lam_fix hm (by otype) (by otype) hk (liftT_motiveTyT hm hu hk)
    (liftT_lam_fix hm (numTTy _) (by otype) (STy hk) (liftT_closed_expr zeroTy 1 closed_zeroTy hm (STy hk) h1)
      (liftT_lam_fix hm (numTTy _) (by otype) (STy (STy hk)) (liftT_closed_expr succTy 2 closed_succTy hm (STy (STy hk)) h2)
        (liftT_lam_fix hm (numTTy _) (by otype) (STy (STy (STy hk)))
          (liftT_closed_expr nat 0 closed_nat' hm (STy (STy (STy hk))) (zero_le (STy (STy (STy hk))))) ha4)))

theorem liftT_iotaSuccRhsT {m u k : VExpr} (hm : Tm env Γ m) (hu : Tm env Γ u) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (iotaSuccRhsT u) k =ₒ iotaSuccRhsT u) := by
  have h1 : Thm env Γ (lit 1 ≤ₒ S k) := succ_le_succ Obj.zeroTy hk (zero_le hk)
  have h2 : Thm env Γ (lit 2 ≤ₒ S (S k)) := succ_le_succ (litTy 1) (STy hk) h1
  have h3 : Thm env Γ (lit 3 ≤ₒ S (S (S k))) := succ_le_succ (litTy 2) (STy (STy hk)) h2
  have h4 : Thm env Γ (lit 4 ≤ₒ S (S (S (S k)))) := succ_le_succ (litTy 3) (STy (STy (STy hk))) h3
  have ha10 : (VExpr.app (.bvar 1) (.bvar 0)).ClosedN 4 := by simp [VExpr.ClosedN]
  have hk4 : Tm env Γ (S (S (S (S k)))) := STy (STy (STy (STy hk)))
  have ha1 := liftT_app_fix hm (by otype) (numTTy _) hk4 (liftT_recConstT' hm hu hk4) (liftT_bvar_closed 3 4 (by decide) hm hk4 h4)
  have ha2 := liftT_app_fix hm (by otype) (numTTy _) hk4 ha1 (liftT_bvar_closed 2 4 (by decide) hm hk4 h4)
  have ha3 := liftT_app_fix hm (by otype) (numTTy _) hk4 ha2 (liftT_bvar_closed 1 4 (by decide) hm hk4 h4)
  have ha4 := liftT_app_fix hm (by otype) (numTTy _) hk4 ha3 (liftT_bvar_closed 0 4 (by decide) hm hk4 h4)
  have ha5 := liftT_app_fix hm (numTTy _) (by otype) hk4 (liftT_closed_expr (.app (.bvar 1) (.bvar 0)) 4 ha10 hm hk4 h4) ha4
  exact liftT_lam_fix hm (by otype) (by otype) hk (liftT_motiveTyT hm hu hk)
    (liftT_lam_fix hm (numTTy _) (by otype) (STy hk) (liftT_closed_expr zeroTy 1 closed_zeroTy hm (STy hk) h1)
      (liftT_lam_fix hm (numTTy _) (by otype) (STy (STy hk)) (liftT_closed_expr succTy 2 closed_succTy hm (STy (STy hk)) h2)
        (liftT_lam_fix hm (numTTy _) (by otype) (STy (STy (STy hk)))
          (liftT_closed_expr nat 0 closed_nat' hm (STy (STy (STy hk))) (zero_le (STy (STy (STy hk))))) ha5)))

private theorem parSubT_closedN_1 (e : VExpr) (he : e.ClosedN 1) {θ sh : VExpr}
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) :
    Thm env Γ (parSubT (extSubT θ) (S sh) (numT (encExpr e)) =ₒ numT (encExpr e)) := by
  have h := parSubT_closedN_expr e 1 he hθ hsh
  have hex : Thm env Γ (extSubN (lit 1) θ =ₒ extSubT θ) := by
    rw [show lit 1 = S zero from rfl]; orw_ [extSubN_succ Obj.zeroTy hθ, extSubN_zero hθ]
  have hadd : Thm env Γ (add (lit 1) sh =ₒ S sh) := by
    rw [show lit 1 = S zero from rfl]; orw_ [succ_add Obj.zeroTy hsh, zero_add hsh]
  orw_ [hex, hadd] at h; exact h

private theorem parSubT_closedN_2 (e : VExpr) (he : e.ClosedN 2) {θ sh : VExpr}
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) :
    Thm env Γ (parSubT (extSubT (extSubT θ)) (S (S sh)) (numT (encExpr e)) =ₒ numT (encExpr e)) := by
  have h := parSubT_closedN_expr e 2 he hθ hsh
  have hex : Thm env Γ (extSubN (lit 2) θ =ₒ extSubT (extSubT θ)) := by
    rw [show lit 2 = S (S zero) from rfl]
    orw_ [extSubN_succ (STy Obj.zeroTy) hθ, extSubN_succ Obj.zeroTy hθ, extSubN_zero hθ]
  have hadd : Thm env Γ (add (lit 2) sh =ₒ S (S sh)) := by
    rw [show lit 2 = S (S zero) from rfl]
    orw_ [succ_add (STy Obj.zeroTy) hsh, succ_add Obj.zeroTy hsh, zero_add hsh]
  orw_ [hex, hadd] at h; exact h

private theorem parSubT_closedN_3 (e : VExpr) (he : e.ClosedN 3) {θ sh : VExpr}
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) :
    Thm env Γ (parSubT (extSubT (extSubT (extSubT θ))) (S (S (S sh))) (numT (encExpr e)) =ₒ numT (encExpr e)) := by
  have h := parSubT_closedN_expr e 3 he hθ hsh
  have hex : Thm env Γ (extSubN (lit 3) θ =ₒ extSubT (extSubT (extSubT θ))) := by
    rw [show lit 3 = S (S (S zero)) from rfl]
    orw_ [extSubN_succ (STy (STy Obj.zeroTy)) hθ, extSubN_succ (STy Obj.zeroTy) hθ, extSubN_succ Obj.zeroTy hθ, extSubN_zero hθ]
  have hadd : Thm env Γ (add (lit 3) sh =ₒ S (S (S sh))) := by
    rw [show lit 3 = S (S (S zero)) from rfl]
    orw_ [succ_add (STy (STy Obj.zeroTy)) hsh, succ_add (STy Obj.zeroTy) hsh, succ_add Obj.zeroTy hsh, zero_add hsh]
  orw_ [hex, hadd] at h; exact h

private theorem parSubT_closedN_4 (e : VExpr) (he : e.ClosedN 4) {θ sh : VExpr}
    (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) :
    Thm env Γ (parSubT (extSubT (extSubT (extSubT (extSubT θ)))) (S (S (S (S sh)))) (numT (encExpr e)) =ₒ numT (encExpr e)) := by
  have h := parSubT_closedN_expr e 4 he hθ hsh
  have hex : Thm env Γ (extSubN (lit 4) θ =ₒ extSubT (extSubT (extSubT (extSubT θ)))) := by
    rw [show lit 4 = S (S (S (S zero))) from rfl]
    orw_ [extSubN_succ (STy (STy (STy Obj.zeroTy))) hθ, extSubN_succ (STy (STy Obj.zeroTy)) hθ, extSubN_succ (STy Obj.zeroTy) hθ, extSubN_succ Obj.zeroTy hθ, extSubN_zero hθ]
  have hadd : Thm env Γ (add (lit 4) sh =ₒ S (S (S (S sh)))) := by
    rw [show lit 4 = S (S (S (S zero))) from rfl]
    orw_ [succ_add (STy (STy (STy Obj.zeroTy))) hsh, succ_add (STy (STy Obj.zeroTy)) hsh, succ_add (STy Obj.zeroTy) hsh, succ_add Obj.zeroTy hsh, zero_add hsh]
  orw_ [hex, hadd] at h; exact h

theorem parSubT_motiveTyT {θ sh u : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hu : Tm env Γ u) :
    Thm env Γ (parSubT θ sh (motiveTyT u) =ₒ motiveTyT u) :=
  parSubT_pi_fix hθ hsh (numTTy _) (by otype)
    (parSubT_closed_expr nat closed_nat' hθ hsh)
    (parSubT_sort_tag (by otype) (STy hsh) hu)

theorem parSubT_recConstT {θ sh u : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hu : Tm env Γ u) :
    Thm env Γ (parSubT θ sh (recConstT u) =ₒ recConstT u) := by
  unfold recConstT
  exact parSubT_const_tag hθ hsh (numTTy (encName ``Nat.rec)) (by otype)

theorem parSubT_recTyT {θ sh u : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hu : Tm env Γ u) :
    Thm env Γ (parSubT θ sh (recTyT u) =ₒ recTyT u) := by
  have hc4 : (VExpr.app (.bvar 3) (.bvar 0)).ClosedN 4 := by simp [VExpr.ClosedN]
  exact parSubT_pi_fix hθ hsh (by otype) (by otype) (parSubT_motiveTyT hθ hsh hu)
    (parSubT_pi_fix (by otype) (STy hsh) (numTTy _) (by otype) (parSubT_closedN_1 zeroTy closed_zeroTy hθ hsh)
      (parSubT_pi_fix (by otype) (STy (STy hsh)) (numTTy _) (by otype) (parSubT_closedN_2 succTy closed_succTy hθ hsh)
        (parSubT_pi_fix (by otype) (STy (STy (STy hsh))) (numTTy _) (numTTy _)
          (parSubT_closed_expr nat closed_nat' (by otype) (STy (STy (STy hsh))))
          (parSubT_closedN_4 (.app (.bvar 3) (.bvar 0)) hc4 hθ hsh))))

theorem parSubT_iotaZeroTyT {θ sh u : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hu : Tm env Γ u) :
    Thm env Γ (parSubT θ sh (iotaZeroTyT u) =ₒ iotaZeroTyT u) := by
  have hc3 : (VExpr.app (.bvar 2) Incomplete.zero).ClosedN 3 := by simp [Incomplete.zero, VExpr.ClosedN]
  exact parSubT_pi_fix hθ hsh (by otype) (by otype) (parSubT_motiveTyT hθ hsh hu)
    (parSubT_pi_fix (by otype) (STy hsh) (numTTy _) (by otype) (parSubT_closedN_1 zeroTy closed_zeroTy hθ hsh)
      (parSubT_pi_fix (by otype) (STy (STy hsh)) (numTTy _) (numTTy _) (parSubT_closedN_2 succTy closed_succTy hθ hsh)
        (parSubT_closedN_3 (.app (.bvar 2) Incomplete.zero) hc3 hθ hsh)))

theorem parSubT_iotaSuccTyT {θ sh u : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hu : Tm env Γ u) :
    Thm env Γ (parSubT θ sh (iotaSuccTyT u) =ₒ iotaSuccTyT u) := by
  have hc4 : (VExpr.app (.bvar 3) (.app Incomplete.succ (.bvar 0))).ClosedN 4 := by simp [Incomplete.succ, VExpr.ClosedN]
  exact parSubT_pi_fix hθ hsh (by otype) (by otype) (parSubT_motiveTyT hθ hsh hu)
    (parSubT_pi_fix (by otype) (STy hsh) (numTTy _) (by otype) (parSubT_closedN_1 zeroTy closed_zeroTy hθ hsh)
      (parSubT_pi_fix (by otype) (STy (STy hsh)) (numTTy _) (by otype) (parSubT_closedN_2 succTy closed_succTy hθ hsh)
        (parSubT_pi_fix (by otype) (STy (STy (STy hsh))) (numTTy _) (numTTy _)
          (parSubT_closed_expr nat closed_nat' (by otype) (STy (STy (STy hsh))))
          (parSubT_closedN_4 (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))) hc4 hθ hsh))))

theorem parSubT_iotaZeroLhsT {θ sh u : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hu : Tm env Γ u) :
    Thm env Γ (parSubT θ sh (iotaZeroLhsT u) =ₒ iotaZeroLhsT u) := by
  have hθ3 : Tm env Γ (extSubT (extSubT (extSubT θ))) := by otype
  have hsh3 : Tm env Γ (S (S (S sh))) := STy (STy (STy hsh))
  have ha1 := parSubT_app_fix hθ3 hsh3 (by otype) (numTTy _) (parSubT_recConstT hθ3 hsh3 hu) (parSubT_closedN_3 (.bvar 2) (by simp [VExpr.ClosedN]) hθ hsh)
  have ha2 := parSubT_app_fix hθ3 hsh3 (by otype) (numTTy _) ha1 (parSubT_closedN_3 (.bvar 1) (by simp [VExpr.ClosedN]) hθ hsh)
  have ha3 := parSubT_app_fix hθ3 hsh3 (by otype) (numTTy _) ha2 (parSubT_closedN_3 (.bvar 0) (by simp [VExpr.ClosedN]) hθ hsh)
  have ha4 := parSubT_app_fix hθ3 hsh3 (by otype) (numTTy _) ha3 (parSubT_closed_expr Incomplete.zero closed_zero' hθ3 hsh3)
  exact parSubT_lam_fix hθ hsh (by otype) (by otype) (parSubT_motiveTyT hθ hsh hu)
    (parSubT_lam_fix (by otype) (STy hsh) (numTTy _) (by otype) (parSubT_closedN_1 zeroTy closed_zeroTy hθ hsh)
      (parSubT_lam_fix (by otype) (STy (STy hsh)) (numTTy _) (by otype) (parSubT_closedN_2 succTy closed_succTy hθ hsh) ha4))

theorem parSubT_iotaZeroRhsT {θ sh u : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hu : Tm env Γ u) :
    Thm env Γ (parSubT θ sh (iotaZeroRhsT u) =ₒ iotaZeroRhsT u) :=
  parSubT_lam_fix hθ hsh (by otype) (by otype) (parSubT_motiveTyT hθ hsh hu)
    (parSubT_lam_fix (by otype) (STy hsh) (numTTy _) (by otype) (parSubT_closedN_1 zeroTy closed_zeroTy hθ hsh)
      (parSubT_lam_fix (by otype) (STy (STy hsh)) (numTTy _) (numTTy _) (parSubT_closedN_2 succTy closed_succTy hθ hsh)
        (parSubT_closedN_3 (.bvar 1) (by simp [VExpr.ClosedN]) hθ hsh)))

theorem parSubT_iotaSuccLhsT {θ sh u : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hu : Tm env Γ u) :
    Thm env Γ (parSubT θ sh (iotaSuccLhsT u) =ₒ iotaSuccLhsT u) := by
  have hsc4 : (VExpr.app Incomplete.succ (.bvar 0)).ClosedN 4 := by simp [Incomplete.succ, VExpr.ClosedN]
  have hθ4 : Tm env Γ (extSubT (extSubT (extSubT (extSubT θ)))) := by otype
  have hsh4 : Tm env Γ (S (S (S (S sh)))) := STy (STy (STy (STy hsh)))
  have ha1 := parSubT_app_fix hθ4 hsh4 (by otype) (numTTy _) (parSubT_recConstT hθ4 hsh4 hu) (parSubT_closedN_4 (.bvar 3) (by simp [VExpr.ClosedN]) hθ hsh)
  have ha2 := parSubT_app_fix hθ4 hsh4 (by otype) (numTTy _) ha1 (parSubT_closedN_4 (.bvar 2) (by simp [VExpr.ClosedN]) hθ hsh)
  have ha3 := parSubT_app_fix hθ4 hsh4 (by otype) (numTTy _) ha2 (parSubT_closedN_4 (.bvar 1) (by simp [VExpr.ClosedN]) hθ hsh)
  have ha4 := parSubT_app_fix hθ4 hsh4 (by otype) (numTTy _) ha3 (parSubT_closedN_4 (.app Incomplete.succ (.bvar 0)) hsc4 hθ hsh)
  exact parSubT_lam_fix hθ hsh (by otype) (by otype) (parSubT_motiveTyT hθ hsh hu)
    (parSubT_lam_fix (by otype) (STy hsh) (numTTy _) (by otype) (parSubT_closedN_1 zeroTy closed_zeroTy hθ hsh)
      (parSubT_lam_fix (by otype) (STy (STy hsh)) (numTTy _) (by otype) (parSubT_closedN_2 succTy closed_succTy hθ hsh)
        (parSubT_lam_fix (by otype) (STy (STy (STy hsh))) (numTTy _) (by otype)
          (parSubT_closed_expr nat closed_nat' (by otype) (STy (STy (STy hsh)))) ha4)))

theorem parSubT_iotaSuccRhsT {θ sh u : VExpr} (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hu : Tm env Γ u) :
    Thm env Γ (parSubT θ sh (iotaSuccRhsT u) =ₒ iotaSuccRhsT u) := by
  have ha10 : (VExpr.app (.bvar 1) (.bvar 0)).ClosedN 4 := by simp [VExpr.ClosedN]
  have hθ4 : Tm env Γ (extSubT (extSubT (extSubT (extSubT θ)))) := by otype
  have hsh4 : Tm env Γ (S (S (S (S sh)))) := STy (STy (STy (STy hsh)))
  have ha1 := parSubT_app_fix hθ4 hsh4 (by otype) (numTTy _) (parSubT_recConstT hθ4 hsh4 hu) (parSubT_closedN_4 (.bvar 3) (by simp [VExpr.ClosedN]) hθ hsh)
  have ha2 := parSubT_app_fix hθ4 hsh4 (by otype) (numTTy _) ha1 (parSubT_closedN_4 (.bvar 2) (by simp [VExpr.ClosedN]) hθ hsh)
  have ha3 := parSubT_app_fix hθ4 hsh4 (by otype) (numTTy _) ha2 (parSubT_closedN_4 (.bvar 1) (by simp [VExpr.ClosedN]) hθ hsh)
  have ha4 := parSubT_app_fix hθ4 hsh4 (by otype) (numTTy _) ha3 (parSubT_closedN_4 (.bvar 0) (by simp [VExpr.ClosedN]) hθ hsh)
  have ha5 := parSubT_app_fix hθ4 hsh4 (numTTy _) (by otype) (parSubT_closedN_4 (.app (.bvar 1) (.bvar 0)) ha10 hθ hsh) ha4
  exact parSubT_lam_fix hθ hsh (by otype) (by otype) (parSubT_motiveTyT hθ hsh hu)
    (parSubT_lam_fix (by otype) (STy hsh) (numTTy _) (by otype) (parSubT_closedN_1 zeroTy closed_zeroTy hθ hsh)
      (parSubT_lam_fix (by otype) (STy (STy hsh)) (numTTy _) (by otype) (parSubT_closedN_2 succTy closed_succTy hθ hsh)
        (parSubT_lam_fix (by otype) (STy (STy (STy hsh))) (numTTy _) (by otype)
          (parSubT_closed_expr nat closed_nat' (by otype) (STy (STy (STy hsh)))) ha5)))

end ClosedParSub

/-! ### Part 4: Parametric `krT` Formulas & `AppCompatHygieneAll` for `iotaZero*T` / `iotaSucc*T` -/

/-- Target `krT` of `zeroTy` instantiated with motive `K`: `appE K zero`. -/
def krZeroTyT (K : VExpr) : VExpr := appE K (numT (encExpr Incomplete.zero))

/-- Target `krT` of `succTy` instantiated with motive `K`:
`∀ n : Nat, (lift 2 K 0) n → (lift 3 K 0) (Nat.succ n)`. -/
def krSuccTyT (K : VExpr) : VExpr :=
  piE (numT (encExpr nat))
    (piE (appE (liftT (lit 2) K zero) (bvarE zero))
         (appE (liftT (lit 3) K zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))

/-- Target `krT` of `iotaZeroLhsT u` body at large motive `(K, V)`. -/
def krIotaZeroLhsBodyT (K V : VExpr) : VExpr :=
  lamE (krZeroTyT K) (lamE (krSuccTyT K)
    (appE (appE (appE (appE (recConstT V) (liftT (lit 2) K zero)) (bvarE (lit 1))) (bvarE zero))
      (numT (encExpr Incomplete.zero))))

/-- Target `krT` of `iotaZeroRhsT u` body at large motive `K`. -/
def krIotaZeroRhsBodyT (K : VExpr) : VExpr :=
  lamE (krZeroTyT K) (lamE (krSuccTyT K) (bvarE (lit 1)))

/-- Target `krT` of `iotaSuccLhsT u` body at large motive `(K, V)`. -/
def krIotaSuccLhsBodyT (K V : VExpr) : VExpr :=
  lamE (krZeroTyT K) (lamE (krSuccTyT K) (lamE (numT (encExpr nat))
    (appE (appE (appE (appE (recConstT V) (liftT (lit 3) K zero)) (bvarE (lit 2))) (bvarE (lit 1)))
      (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))))

/-- Target `krT` of `iotaSuccRhsT u` body at large motive `(K, V)`. -/
def krIotaSuccRhsBodyT (K V : VExpr) : VExpr :=
  lamE (krZeroTyT K) (lamE (krSuccTyT K) (lamE (numT (encExpr nat))
    (appE (appE (bvarE (lit 1)) (bvarE zero))
      (appE (appE (appE (appE (recConstT V) (liftT (lit 3) K zero)) (bvarE (lit 2))) (bvarE (lit 1))) (bvarE zero)))))

section KrIotaBodySimpTy
variable {m k : Nat} {K V x : VExpr}
@[obj_simp] theorem krZeroTyT_liftN : (krZeroTyT K).liftN m k = krZeroTyT (K.liftN m k) := by
  simp only [krZeroTyT, obj_simp]
@[obj_simp] theorem krZeroTyT_inst : (krZeroTyT K).inst x k = krZeroTyT (K.inst x k) := by
  simp only [krZeroTyT, obj_simp]
@[obj_simp] theorem krSuccTyT_liftN : (krSuccTyT K).liftN m k = krSuccTyT (K.liftN m k) := by
  simp only [krSuccTyT, obj_simp]
@[obj_simp] theorem krSuccTyT_inst : (krSuccTyT K).inst x k = krSuccTyT (K.inst x k) := by
  simp only [krSuccTyT, obj_simp]
@[obj_simp] theorem krIotaZeroLhsBodyT_liftN : (krIotaZeroLhsBodyT K V).liftN m k = krIotaZeroLhsBodyT (K.liftN m k) (V.liftN m k) := by
  simp only [krIotaZeroLhsBodyT, obj_simp]
@[obj_simp] theorem krIotaZeroLhsBodyT_inst : (krIotaZeroLhsBodyT K V).inst x k = krIotaZeroLhsBodyT (K.inst x k) (V.inst x k) := by
  simp only [krIotaZeroLhsBodyT, obj_simp]
@[obj_simp] theorem krIotaZeroRhsBodyT_liftN : (krIotaZeroRhsBodyT K).liftN m k = krIotaZeroRhsBodyT (K.liftN m k) := by
  simp only [krIotaZeroRhsBodyT, obj_simp]
@[obj_simp] theorem krIotaZeroRhsBodyT_inst : (krIotaZeroRhsBodyT K).inst x k = krIotaZeroRhsBodyT (K.inst x k) := by
  simp only [krIotaZeroRhsBodyT, obj_simp]
@[obj_simp] theorem krIotaSuccLhsBodyT_liftN : (krIotaSuccLhsBodyT K V).liftN m k = krIotaSuccLhsBodyT (K.liftN m k) (V.liftN m k) := by
  simp only [krIotaSuccLhsBodyT, obj_simp]
@[obj_simp] theorem krIotaSuccLhsBodyT_inst : (krIotaSuccLhsBodyT K V).inst x k = krIotaSuccLhsBodyT (K.inst x k) (V.inst x k) := by
  simp only [krIotaSuccLhsBodyT, obj_simp]
@[obj_simp] theorem krIotaSuccRhsBodyT_liftN : (krIotaSuccRhsBodyT K V).liftN m k = krIotaSuccRhsBodyT (K.liftN m k) (V.liftN m k) := by
  simp only [krIotaSuccRhsBodyT, obj_simp]
@[obj_simp] theorem krIotaSuccRhsBodyT_inst : (krIotaSuccRhsBodyT K V).inst x k = krIotaSuccRhsBodyT (K.inst x k) (V.inst x k) := by
  simp only [krIotaSuccRhsBodyT, obj_simp]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
theorem krZeroTyTTy (hK : Tm env Γ K) : Tm env Γ (krZeroTyT K) := by unfold krZeroTyT; otype
theorem krSuccTyTTy (hK : Tm env Γ K) : Tm env Γ (krSuccTyT K) := by unfold krSuccTyT; otype
theorem krIotaZeroLhsBodyTTy (hK : Tm env Γ K) (hV : Tm env Γ V) : Tm env Γ (krIotaZeroLhsBodyT K V) := by
  unfold krIotaZeroLhsBodyT; exact lamETy (krZeroTyTTy hK) (lamETy (krSuccTyTTy hK) (by otype))
theorem krIotaZeroRhsBodyTTy (hK : Tm env Γ K) : Tm env Γ (krIotaZeroRhsBodyT K) := by
  unfold krIotaZeroRhsBodyT; exact lamETy (krZeroTyTTy hK) (lamETy (krSuccTyTTy hK) (by otype))
theorem krIotaSuccLhsBodyTTy (hK : Tm env Γ K) (hV : Tm env Γ V) : Tm env Γ (krIotaSuccLhsBodyT K V) := by
  unfold krIotaSuccLhsBodyT; exact lamETy (krZeroTyTTy hK) (lamETy (krSuccTyTTy hK) (by otype))
theorem krIotaSuccRhsBodyTTy (hK : Tm env Γ K) (hV : Tm env Γ V) : Tm env Γ (krIotaSuccRhsBodyT K V) := by
  unfold krIotaSuccRhsBodyT; exact lamETy (krZeroTyTTy hK) (lamETy (krSuccTyTTy hK) (by otype))
end Ty
end KrIotaBodySimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine krZeroTyTTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine krSuccTyTTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine krIotaZeroLhsBodyTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine krIotaZeroRhsBodyTTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine krIotaSuccLhsBodyTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine krIotaSuccRhsBodyTTy ?_ ?_) <;> otype))

section IotaLargeCompat
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1600000

private theorem numT_bvar_eq (i : Nat) : Thm env Γ (numT (encExpr (.bvar i)) =ₒ bvarE (lit i)) := by
  unfold bvarE tagT; rw [lit_zero]; orw_ [numT_enc_bvar_mul i, numT_lit i, add_zero]

private theorem instL1T_pi_tag {D B v : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (tagT 7 5 (pair D B)) v =ₒ tagT 7 5 (pair (instL1T D v) (instL1T B v))) :=
  instL1T_pi hD hB hv

private theorem instL1T_lam_tag {D b v : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (tagT 7 4 (pair D b)) v =ₒ tagT 7 4 (pair (instL1T D v) (instL1T b v))) :=
  instL1T_lam hD hb hv

private theorem instL1T_app_tag {f a v : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (tagT 7 3 (pair f a)) v =ₒ tagT 7 3 (pair (instL1T f v) (instL1T a v))) :=
  instL1T_app hf ha hv

private theorem instL1T_sort_tag {u v : VExpr} (hu : Tm env Γ u) (hv : Tm env Γ v) :
    Thm env Γ (instL1T (tagT 7 1 u) v =ₒ tagT 7 1 (instL1LvlT u v)) :=
  instL1T_sort hu hv

private theorem instL1T_pi_congr {D1 D2 B1 B2 v : VExpr}
    (hD1 : Tm env Γ D1) (hD2 : Tm env Γ D2) (hB1 : Tm env Γ B1) (hB2 : Tm env Γ B2) (hv : Tm env Γ v)
    (hD : Thm env Γ (instL1T D1 v =ₒ D2)) (hB : Thm env Γ (instL1T B1 v =ₒ B2)) :
    Thm env Γ (instL1T (tagT 7 5 (pair D1 B1)) v =ₒ tagT 7 5 (pair D2 B2)) :=
  Thm.trans (by otype) (by otype) (by otype) (instL1T_pi_tag hD1 hB1 hv)
    (tag7_pair_congr 5 (by otype) hD2 (by otype) hB2 hD hB)

private theorem instL1T_lam_congr {D1 D2 b1 b2 v : VExpr}
    (hD1 : Tm env Γ D1) (hD2 : Tm env Γ D2) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2) (hv : Tm env Γ v)
    (hD : Thm env Γ (instL1T D1 v =ₒ D2)) (hb : Thm env Γ (instL1T b1 v =ₒ b2)) :
    Thm env Γ (instL1T (tagT 7 4 (pair D1 b1)) v =ₒ tagT 7 4 (pair D2 b2)) :=
  Thm.trans (by otype) (by otype) (by otype) (instL1T_lam_tag hD1 hb1 hv)
    (tag7_pair_congr 4 (by otype) hD2 (by otype) hb2 hD hb)

private theorem instL1T_app_congr {f1 f2 a1 a2 v : VExpr}
    (hf1 : Tm env Γ f1) (hf2 : Tm env Γ f2) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hv : Tm env Γ v)
    (hf : Thm env Γ (instL1T f1 v =ₒ f2)) (ha : Thm env Γ (instL1T a1 v =ₒ a2)) :
    Thm env Γ (instL1T (tagT 7 3 (pair f1 a1)) v =ₒ tagT 7 3 (pair f2 a2)) :=
  Thm.trans (by otype) (by otype) (by otype) (instL1T_app_tag hf1 ha1 hv)
    (tag7_pair_congr 3 (by otype) hf2 (by otype) ha2 hf ha)

private theorem instT_lamE_congr {D1 D2 b1 b2 x k : VExpr}
    (hD1 : Tm env Γ D1) (hD2 : Tm env Γ D2) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2)
    (hx : Tm env Γ x) (hk : Tm env Γ k)
    (hD : Thm env Γ (instT D1 x k =ₒ D2)) (hb : Thm env Γ (instT b1 x (S k) =ₒ b2)) :
    Thm env Γ (instT (lamE D1 b1) x k =ₒ lamE D2 b2) :=
  Thm.trans (by otype) (by otype) (by otype) (instT_lam hD1 hb1 hx hk)
    (tag7_pair_congr 4 (by otype) hD2 (by otype) hb2 hD hb)

private theorem instT_appE_congr {f1 f2 a1 a2 x k : VExpr}
    (hf1 : Tm env Γ f1) (hf2 : Tm env Γ f2) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2)
    (hx : Tm env Γ x) (hk : Tm env Γ k)
    (hf : Thm env Γ (instT f1 x k =ₒ f2)) (ha : Thm env Γ (instT a1 x k =ₒ a2)) :
    Thm env Γ (instT (appE f1 a1) x k =ₒ appE f2 a2) :=
  Thm.trans (by otype) (by otype) (by otype) (instT_app hf1 ha1 hx hk)
    (tag7_pair_congr 3 (by otype) hf2 (by otype) ha2 hf ha)

private theorem instT_recConstT' {u a k : VExpr} (hu : Tm env Γ u) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (recConstT u) a k =ₒ recConstT u) := by
  unfold recConstT tagT; exact instT_const (by otype) ha hk

private theorem flevelT_nat' {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (numT (encExpr nat)) γ =ₒ lit 2) := by
  have h := flevelT_of_expr nat [] closed_nat' (by simp [nat, ConstLevelsWF]) hγ
  simpa [consLits, Friedman.flevel, nat] using h

private theorem flevelT_zero' {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (numT (encExpr Incomplete.zero)) γ =ₒ lit 1) := by
  have h := flevelT_of_expr Incomplete.zero [] closed_zero' (by simp [Incomplete.zero, ConstLevelsWF]) hγ
  simpa [consLits, Friedman.flevel, Incomplete.zero] using h

private theorem flevelT_succ' {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (numT (encExpr Incomplete.succ)) γ =ₒ lit 1) := by
  have h := flevelT_of_expr Incomplete.succ [] closed_succ' (by simp [Incomplete.succ, ConstLevelsWF]) hγ
  simpa [consLits, Friedman.flevel, Incomplete.succ] using h

private theorem flevelT_recConstT_u2 {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (flevelT (recConstT u) γ =ₒ lit 1) := by
  unfold recConstT
  orw_ [flevelT_const, flevelConstT_rec hu, hu2, lit_sub 2 1]

theorem flevelT_motiveTyT_u2 {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (flevelT (motiveTyT u) γ =ₒ lit 3) := by
  unfold motiveTyT
  orw_ [flevelT_forallE, flevelT_sort, hu2, lit_sub 2 1, add_lit 1 2]

theorem isLargeT_motiveTyT_u2 {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (isLargeT (motiveTyT u) γ =ₒ lit 1) := by
  unfold motiveTyT
  have hp := isLargeT_pi (by otype : Tm env Γ (numT (encExpr nat))) (by otype : Tm env Γ (tagT 7 1 u)) hγ
  have hs := isLargeT_sort hu (by otype : Tm env Γ (S (pair (sub (flevelT (numT (encExpr nat)) γ) (lit 1)) γ)))
  have hnat_lg : Thm env Γ (isLargeT (numT (encExpr nat)) γ =ₒ zero) := by
    unfold nat; orw_ [numT_enc_const ``Nat []]; exact isLargeT_const (by otype) (by otype) hγ
  unfold piE at hp; unfold sortE at hs
  orw_ [hp, flevelT_sort, hu2, lit_sub 2 1, add_lit 1 2, lit_sub 3 1]
  rw [show lit 2 = S (lit 1) from rfl]
  orw_ [ifzT_succ, hnat_lg, ifzT_zero, hs, hu2, lit_sub 2 1]
  rw [show lit 1 = S zero from rfl]; exact ifzT_succ Obj.zeroTy Obj.zeroTy (litTy 1)

theorem NoLargeSortT_motiveTyT_u1 {u : VExpr} (hu : Tm env Γ u)
    (hu1 : Thm env Γ (levT u =ₒ lit 1)) :
    Thm env Γ (NoLargeSortT (motiveTyT u) =ₒ zero) := by
  unfold motiveTyT
  have hnat0 : Thm env Γ (NoLargeSortT (numT (encExpr nat)) =ₒ zero) := by
    unfold nat; orw_ [numT_enc_const ``Nat []]; exact NoLargeSortT_const (by otype) (by otype)
  have hp := NoLargeSortT_pi (by otype : Tm env Γ (numT (encExpr nat))) (by otype : Tm env Γ (tagT 7 1 u))
  have hs := NoLargeSortT_sort hu
  unfold piE at hp; unfold sortE at hs
  orw_ [hp, hnat0, zero_add, hs, hu1, eqzT_eq_zero_of_eq (litTy 1) (litTy 1) (Thm.refl (litTy 1))]

private theorem krT_nat' {st : VExpr} (hst : Tm env Γ st) :
    Thm env Γ (krT (numT (encExpr nat)) st =ₒ numT (encExpr nat)) := by
  have hfl := flevelT_nat' (by otype : Tm env Γ (stγ st))
  have hc : Thm env Γ (numT (encExpr nat) =ₒ constE (numT (encName ``Nat)) (numT (encList encLevel []))) := by
    unfold nat; exact numT_enc_const ``Nat []
  have hne : Thm env Γ (zero <ₒ eqzT (numT (encName ``Nat)) (numT (encName ``Nat.rec))) :=
    eqzT_pos_of_ne (numTTy _) (numTTy _) (Bimodal.numT_ne (by decide : encName ``Nat ≠ encName ``Nat.rec))
  orw_ [hc, krT_const, ← hc, hfl]
  rw [show lit 2 = S (lit 1) from rfl]
  orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]

private theorem krT_zero' {st : VExpr} (hst : Tm env Γ st) :
    Thm env Γ (krT (numT (encExpr Incomplete.zero)) st =ₒ numT (encExpr Incomplete.zero)) := by
  have hfl := flevelT_zero' (by otype : Tm env Γ (stγ st))
  have hc : Thm env Γ (numT (encExpr Incomplete.zero) =ₒ constE (numT (encName ``Nat.zero)) (numT (encList encLevel []))) := by
    have heq : encExpr Incomplete.zero = encExpr (.const ``Nat.zero []) := rfl
    rw [heq]; exact numT_enc_const ``Nat.zero []
  have hne : Thm env Γ (zero <ₒ eqzT (numT (encName ``Nat.zero)) (numT (encName ``Nat.rec))) :=
    eqzT_pos_of_ne (numTTy _) (numTTy _) (Bimodal.numT_ne (by decide : encName ``Nat.zero ≠ encName ``Nat.rec))
  orw_ [hc, krT_const, ← hc, hfl]
  rw [show lit 1 = S zero from rfl]
  orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]

private theorem krT_succ' {st : VExpr} (hst : Tm env Γ st) :
    Thm env Γ (krT (numT (encExpr Incomplete.succ)) st =ₒ numT (encExpr Incomplete.succ)) := by
  have hfl := flevelT_succ' (by otype : Tm env Γ (stγ st))
  have hc : Thm env Γ (numT (encExpr Incomplete.succ) =ₒ constE (numT (encName ``Nat.succ)) (numT (encList encLevel []))) := by
    unfold Incomplete.succ; exact numT_enc_const ``Nat.succ []
  have hne : Thm env Γ (zero <ₒ eqzT (numT (encName ``Nat.succ)) (numT (encName ``Nat.rec))) :=
    eqzT_pos_of_ne (numTTy _) (numTTy _) (Bimodal.numT_ne (by decide : encName ``Nat.succ ≠ encName ``Nat.rec))
  orw_ [hc, krT_const, ← hc, hfl]
  rw [show lit 1 = S zero from rfl]
  orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]

private theorem krT_recConstT_u2 {u st : VExpr} (hu : Tm env Γ u) (hst : Tm env Γ st)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (krT (recConstT u) st =ₒ recConstT param0Code) := by
  have hfl := flevelT_recConstT_u2 hu (by otype : Tm env Γ (stγ st)) hu2
  unfold recConstT at hfl ⊢
  have hk := krT_const (numTTy (encName ``Nat.rec)) (by otype : Tm env Γ (S (pair u zero))) hst
  unfold constE tagT at hk
  unfold tagT at hfl ⊢
  orw_ [hk, hfl]
  rw [show lit 1 = S zero from rfl]
  orw_ [ifzT_succ, eqzT_eq_zero_of_eq (numTTy _) (numTTy _) (Thm.refl (numTTy _)), ifzT_zero]
  unfold recConstT tagT; orefl

private theorem krT_app_ne4 {f a st : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hne : Thm env Γ (¬ₒ (mod 7 f =ₒ lit 4))) :
    Thm env Γ (krT (appE f a) st =ₒ
      ifzT (flevelT f (stγ st)) trueIT
        (ifzT (sub (lit 2) (flevelT a (stγ st)))
          (applyLargeT (krT f st) (krLevelT a st) (krT a st)) (appE (krT f st) (krT a st)))) := by
  unfold krT
  orw_ [krRzT_app_of_mod_ne4 hf ha hst hne]
  refine cases_zero_succ (by otype : Tm env Γ (flevelT f (stγ st))) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, fst_pair, fst_pair]
  · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ, ifzT_succ, fst_pair, fst_pair]; unfold krT krLevelT; orefl

private theorem mod7_bvar_ne4 {i : VExpr} (hi : Tm env Γ i) : Thm env Γ (¬ₒ (mod 7 (bvarE i) =ₒ lit 4)) := by
  ointro_c h
  have hm : Thm env ((mod 7 (bvarE i) =ₒ lit 4) :: Γ) (mod 7 (bvarE i.lift) =ₒ zero) := by
    unfold bvarE tagT; rw [lit_zero]; exact mod_tag (k := 7) (by decide) (weakNat hi) Obj.zeroTy (lit_lt (by decide : 0 < 7))
  orw_ [hm] at h; exact (lit_ne (i := 0) (j := 4) (by decide)).mp h

private theorem mod7_const_ne4 {c ls : VExpr} (hc : Tm env Γ c) (hls : Tm env Γ ls) :
    Thm env Γ (¬ₒ (mod 7 (constE c ls) =ₒ lit 4)) := by
  ointro_c h
  have hm : Thm env ((mod 7 (constE c ls) =ₒ lit 4) :: Γ) (mod 7 (constE c.lift ls.lift) =ₒ lit 2) := by
    unfold constE tagT; exact mod_tag (k := 7) (by decide) (by otype) (litTy 2) (lit_lt (by decide : 2 < 7))
  orw_ [hm] at h; exact (lit_ne (i := 2) (j := 4) (by decide)).mp h

private theorem mod7_app_ne4 {f a : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) :
    Thm env Γ (¬ₒ (mod 7 (appE f a) =ₒ lit 4)) := by
  ointro_c h
  have hm : Thm env ((mod 7 (appE f a) =ₒ lit 4) :: Γ) (mod 7 (appE f.lift a.lift) =ₒ lit 3) := by
    unfold appE tagT; exact mod_tag (k := 7) (by decide) (by otype) (litTy 3) (lit_lt (by decide : 3 < 7))
  orw_ [hm] at h; exact (lit_ne (i := 3) (j := 4) (by decide)).mp h

private theorem lift1_lift1_zero {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (liftT (lit 1) (liftT (lit 1) e zero) zero =ₒ liftT (lit 2) e zero) :=
  liftT_liftT_absorb (litTy 1) he Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))

private theorem lift1_lift2_zero {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (liftT (lit 1) (liftT (lit 2) e zero) zero =ₒ liftT (lit 3) e zero) :=
  liftT_liftT_absorb (litTy 2) he Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))

private theorem stγ_extSt {D st : VExpr} (hD : Tm env Γ D) (hst : Tm env Γ st) :
    Thm env Γ (stγ (extSt D st) =ₒ S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st))) := by
  unfold extSt; exact stγ_pack (by otype) (by otype) (by otype) (by otype) (by otype)

private theorem stK_extSt {D st : VExpr} (hD : Tm env Γ D) (hst : Tm env Γ st) :
    Thm env Γ (stK (extSt D st) =ₒ S (pair (bvarE zero) (liftListT (lit 1) zero (stK st)))) := by
  unfold extSt; exact stK_pack (by otype) (by otype) (by otype) (by otype) (by otype)

private theorem stV_extSt {D st : VExpr} (hD : Tm env Γ D) (hst : Tm env Γ st) :
    Thm env Γ (stV (extSt D st) =ₒ S (pair param0Code (stV st))) := by
  unfold extSt; exact stV_pack (by otype) (by otype) (by otype) (by otype) (by otype)

/-- In `st1 = packSt (2 :: γ) (K :: σk) (R :: σr) (V :: σv) sh`:
`zeroTy` has `flevel = 2`, `isLarge = 0`, and `krT zeroTy st1 = krZeroTyT K`. -/
private theorem zeroTy_st1 {γ K σk R σr V σv sh : VExpr}
    (hγ : Tm env Γ γ) (hK : Tm env Γ K) (hσk : Tm env Γ σk) (hR : Tm env Γ R)
    (hσr : Tm env Γ σr) (hV : Tm env Γ V) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) :
    let st1 := packSt (S (pair (lit 2) γ)) (S (pair K σk)) (S (pair R σr)) (S (pair V σv)) sh
    Thm env Γ (flevelT (numT (encExpr zeroTy)) (stγ st1) =ₒ lit 2) ∧
    Thm env Γ (isLargeT (numT (encExpr zeroTy)) (stγ st1) =ₒ zero) ∧
    Thm env Γ (krT (numT (encExpr zeroTy)) st1 =ₒ krZeroTyT K) := by
  intro st1
  have hz_eq : Thm env Γ (numT (encExpr zeroTy) =ₒ appE (bvarE zero) (numT (encExpr Incomplete.zero))) := by
    unfold zeroTy appE tagT; orw_ [numT_enc_app (.bvar 0) Incomplete.zero, numT_bvar_eq 0]
  have hfl : Thm env Γ (flevelT (numT (encExpr zeroTy)) (stγ st1) =ₒ lit 2) := by
    orw_ [hz_eq]; unfold appE bvarE tagT; rw [lit_zero]
    orw_ [flevelT_app, add_zero, flevelT_bvar0, stγ_pack, nthLvlT_zero_cons]
  have hlg : Thm env Γ (isLargeT (numT (encExpr zeroTy)) (stγ st1) =ₒ zero) := by
    orw_ [hz_eq]; exact isLargeT_app (by otype) (by otype) (by otype)
  have hkr : Thm env Γ (krT (numT (encExpr zeroTy)) st1 =ₒ krZeroTyT K) := by
    unfold krZeroTyT
    orw_ [hz_eq, krT_app_ne4 (hne := (mod7_bvar_ne4 Obj.zeroTy))]
    have hfl0 : Thm env Γ (flevelT (bvarE zero) (stγ st1) =ₒ lit 2) := by
      unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, flevelT_bvar0, stγ_pack, nthLvlT_zero_cons]
    have hkr0 : Thm env Γ (krT (bvarE zero) st1 =ₒ K) := by
      orw_ [krT_bvar, stγ_pack, stK_pack, stSh_pack, nthLvlT_zero_cons]
      rw [show lit 2 = S (lit 1) from rfl]
      orw_ [ifzT_succ, nthBvarT_zero_cons]
    orw_ [hfl0, flevelT_zero', lit_sub 2 1, hkr0, krT_zero']
    rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]
    orw_ [ifzT_succ, ifzT_succ]
  exact ⟨hfl, hlg, hkr⟩

private theorem nthLvlT_1 {a b t : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (ht : Tm env Γ t) :
    Thm env Γ (nthLvlT (lit 1) (S (pair a (S (pair b t)))) =ₒ b) := by
  rw [show lit 1 = S zero from rfl]; orw_ [nthLvlT_succ_cons, nthLvlT_zero_cons]

private theorem nthLvlT_2 {a b c t : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c) (ht : Tm env Γ t) :
    Thm env Γ (nthLvlT (lit 2) (S (pair a (S (pair b (S (pair c t)))))) =ₒ c) := by
  rw [show lit 2 = S (S zero) from rfl]; orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons]

private theorem nthLvlT_3 {a b c d t : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c)
    (hd : Tm env Γ d) (ht : Tm env Γ t) :
    Thm env Γ (nthLvlT (lit 3) (S (pair a (S (pair b (S (pair c (S (pair d t)))))))) =ₒ d) := by
  rw [show lit 3 = S (S (S zero)) from rfl]
  orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons]

private theorem nthBvarT_1 {a b t sh : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (ht : Tm env Γ t) (hsh : Tm env Γ sh) :
    Thm env Γ (nthBvarT (lit 1) (S (pair a (S (pair b t)))) sh =ₒ b) := by
  rw [show lit 1 = S zero from rfl]; orw_ [nthBvarT_succ_cons, nthBvarT_zero_cons]

private theorem nthBvarT_2 {a b c t sh : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c)
    (ht : Tm env Γ t) (hsh : Tm env Γ sh) :
    Thm env Γ (nthBvarT (lit 2) (S (pair a (S (pair b (S (pair c t)))))) sh =ₒ c) := by
  rw [show lit 2 = S (S zero) from rfl]; orw_ [nthBvarT_succ_cons, nthBvarT_succ_cons, nthBvarT_zero_cons]

private theorem nthBvarT_3 {a b c d t sh : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c)
    (hd : Tm env Γ d) (ht : Tm env Γ t) (hsh : Tm env Γ sh) :
    Thm env Γ (nthBvarT (lit 3) (S (pair a (S (pair b (S (pair c (S (pair d t)))))))) sh =ₒ d) := by
  rw [show lit 3 = S (S (S zero)) from rfl]
  orw_ [nthBvarT_succ_cons, nthBvarT_succ_cons, nthBvarT_succ_cons, nthBvarT_zero_cons]

private theorem nthExprT_3 {a b c d t e : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c)
    (hd : Tm env Γ d) (ht : Tm env Γ t) (he : Tm env Γ e) :
    Thm env Γ (nthExprT (lit 3) (S (pair a (S (pair b (S (pair c (S (pair d t)))))))) e =ₒ d) := by
  rw [show lit 3 = S (S (S zero)) from rfl]
  orw_ [nthExprT_succ_cons, nthExprT_succ_cons, nthExprT_succ_cons, nthExprT_zero_cons]

private theorem liftListT1_cons_congr {a a' t t' : VExpr}
    (ha : Tm env Γ a) (ha' : Tm env Γ a') (ht : Tm env Γ t) (ht' : Tm env Γ t')
    (h1 : Thm env Γ (liftT (lit 1) a zero =ₒ a'))
    (h2 : Thm env Γ (liftListT (lit 1) zero t =ₒ t')) :
    Thm env Γ (liftListT (lit 1) zero (S (pair a t)) =ₒ S (pair a' t')) := by
  orw_ [liftListT_cons (litTy 1) Obj.zeroTy ha ht, h1, h2]

private theorem lift1_bvar0 : Thm env Γ (liftT (lit 1) (bvarE zero) zero =ₒ bvarE (lit 1)) := by
  orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]

private theorem lift1_bvar1 : Thm env Γ (liftT (lit 1) (bvarE (lit 1)) zero =ₒ bvarE (lit 2)) := by
  orw_ [liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1]

private theorem lift1_bvar2 : Thm env Γ (liftT (lit 1) (bvarE (lit 2)) zero =ₒ bvarE (lit 3)) := by
  orw_ [liftT_bvarE_ge (litTy 1) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 1 2]

private theorem stK_extSt_of {D st L L' : VExpr}
    (hD : Tm env Γ D) (hst : Tm env Γ st) (hL : Tm env Γ L) (hL' : Tm env Γ L')
    (hK : Thm env Γ (stK st =ₒ L))
    (hlift : Thm env Γ (liftListT (lit 1) zero L =ₒ L')) :
    Thm env Γ (stK (extSt D st) =ₒ S (pair (bvarE zero) L')) := by
  orw_ [stK_extSt hD hst, hK, hlift]

private theorem krT_bvar_of1 {i st K : VExpr}
    (hi : Tm env Γ i) (hst : Tm env Γ st) (hK : Tm env Γ K)
    (hl : Thm env Γ (nthLvlT i (stγ st) =ₒ lit 1))
    (hk : Thm env Γ (nthBvarT i (stK st) (stSh st) =ₒ K)) :
    Thm env Γ (krT (bvarE i) st =ₒ K) := by
  have hl' : Thm env Γ (nthLvlT i (stγ st) =ₒ S zero) := hl
  orw_ [krT_bvar hi hst, hl', ifzT_succ Obj.zeroTy trueITTy (by otype), hk]

private theorem krT_bvar_of2 {i st K : VExpr}
    (hi : Tm env Γ i) (hst : Tm env Γ st) (hK : Tm env Γ K)
    (hl : Thm env Γ (nthLvlT i (stγ st) =ₒ lit 2))
    (hk : Thm env Γ (nthBvarT i (stK st) (stSh st) =ₒ K)) :
    Thm env Γ (krT (bvarE i) st =ₒ K) := by
  have hl' : Thm env Γ (nthLvlT i (stγ st) =ₒ S (lit 1)) := hl
  orw_ [krT_bvar hi hst, hl', ifzT_succ (litTy 1) trueITTy (by otype), hk]

private theorem krLevelT_bvar_of2 {i st V : VExpr}
    (hi : Tm env Γ i) (hst : Tm env Γ st) (hV : Tm env Γ V)
    (hl : Thm env Γ (nthLvlT i (stγ st) =ₒ lit 2))
    (hv : Thm env Γ (nthExprT i (stV st) param0Code =ₒ V)) :
    Thm env Γ (krLevelT (bvarE i) st =ₒ V) := by
  have hs : Thm env Γ (sub (nthLvlT i (stγ st)) (lit 1) =ₒ S zero) := by
    orw_ [hl, lit_sub 2 1]; exact Thm.refl (STy Obj.zeroTy)
  orw_ [krLevelT_bvar hi hst, hs, ifzT_succ Obj.zeroTy param0CodeTy (by otype), hv]

private theorem krT_lam_of21 {D b st st' kD kb : VExpr}
    (hD : Tm env Γ D) (hb : Tm env Γ b) (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hkD : Tm env Γ kD) (hkb : Tm env Γ kb)
    (hstd : st' = extSt D st)
    (hflD : Thm env Γ (flevelT D (stγ st) =ₒ lit 2))
    (hγ' : Thm env Γ (stγ st' =ₒ S (pair (lit 1) (stγ st))))
    (hflb : Thm env Γ (flevelT b (stγ st') =ₒ lit 1))
    (hkrD : Thm env Γ (krT D st =ₒ kD))
    (hkrb : Thm env Γ (krT b st' =ₒ kb)) :
    Thm env Γ (krT (lamE D b) st =ₒ lamE kD kb) := by
  subst hstd
  have h1 : Thm env Γ (sub (flevelT D (stγ st)) (lit 1) =ₒ S zero) := by
    orw_ [hflD, lit_sub 2 1]; exact Thm.refl (STy Obj.zeroTy)
  have h2 : Thm env Γ (flevelT b (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st))) =ₒ S zero) := by
    orw_ [hflD, lit_sub 2 1, ← hγ', hflb]; exact Thm.refl (STy Obj.zeroTy)
  have hdom : Thm env Γ (ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (krT D st) =ₒ kD) := by
    orw_ [h1, ifzT_succ Obj.zeroTy trueSTTy (by otype), hkrD]
  have hlam : Thm env Γ (lamE (ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (krT D st)) (krT b (extSt D st)) =ₒ lamE kD kb) :=
    tag7_pair_congr 4 (by otype) hkD (by otype) hkb hdom hkrb
  exact Thm.trans (by otype) (by otype) (by otype) (krT_lam hD hb hst)
    (Thm.trans (by otype) (by otype) (by otype)
      (by orw_ [h2, ifzT_succ Obj.zeroTy trueITTy (by otype)]) hlam)

private theorem flevelT_app_of {f a γ L : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hγ : Tm env Γ γ) (hL : Tm env Γ L)
    (h : Thm env Γ (flevelT f γ =ₒ L)) : Thm env Γ (flevelT (appE f a) γ =ₒ L) := by
  unfold appE tagT; exact Thm.trans (by otype) (by otype) hL (flevelT_app hf ha hγ) h

private theorem krT_congr_e {e1 e2 st : VExpr}
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hst : Tm env Γ st)
    (h : Thm env Γ (e1 =ₒ e2)) : Thm env Γ (krT e1 st =ₒ krT e2 st) := by
  orw_ [h]

private theorem tag7Ty {r : Nat} {x : VExpr} (hx : Tm env Γ x) : Tm env Γ (tagT 7 r x) := by
  unfold tagT; otype

private theorem pairTy' {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) : Tm env Γ (pair a b) := by
  otype

private theorem krT_pi_of22 {D B st st' kD kB : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hkD : Tm env Γ kD) (hkB : Tm env Γ kB)
    (hstd : st' = extSt D st)
    (hflD : Thm env Γ (flevelT D (stγ st) =ₒ lit 2))
    (hγ' : Thm env Γ (stγ st' =ₒ S (pair (lit 1) (stγ st))))
    (hflB : Thm env Γ (flevelT B (stγ st') =ₒ lit 2))
    (hkrD : Thm env Γ (krT D st =ₒ kD))
    (hkrB : Thm env Γ (krT B st' =ₒ kB)) :
    Thm env Γ (krT (piE D B) st =ₒ piE kD kB) := by
  subst hstd
  have hne21 : Thm env Γ (zero <ₒ eqzT (lit 2) (lit 1)) := eqzT_pos_of_ne (litTy 2) (litTy 1) (lit_ne (by decide))
  have h1 : Thm env Γ (sub (flevelT D (stγ st)) (lit 1) =ₒ S zero) := by
    orw_ [hflD, lit_sub 2 1]; exact Thm.refl (STy Obj.zeroTy)
  have h2 : Thm env Γ (flevelT B (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st))) =ₒ lit 2) := by
    orw_ [hflD, lit_sub 2 1, ← hγ', hflB]
  have hdom : Thm env Γ (ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (krT D st) =ₒ kD) := by
    orw_ [h1, ifzT_succ Obj.zeroTy trueSTTy (by otype), hkrD]
  have hpi : Thm env Γ (piE (ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (krT D st)) (krT B (extSt D st)) =ₒ piE kD kB) :=
    tag7_pair_congr 5 (by otype) hkD (by otype) hkB hdom hkrB
  have hstep1 := krT_pi hD hB hst
  have hstep2 : Thm env Γ (ifzT (flevelT B (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))) trueIT
      (ifzT (eqzT (flevelT B (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))) (lit 1))
        (ifzT (sub (flevelT D (stγ st)) (lit 1))
          (krPiPropSmallT (krT D st) (krT B (extSt D st)))
          (krPiPropLargeT (krT D st) (rzT D st) (krT B (extSt D st))))
        (piE (ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (krT D st)) (krT B (extSt D st)))) =ₒ
      piE (ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (krT D st)) (krT B (extSt D st))) := by
    orw_ [h2]
    rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ]
    rw [show S (lit 1) = lit 2 from rfl]; orw_ [ifzT_of_pos (hpos := hne21)]
  exact Thm.trans (by otype) (by otype) (by otype) hstep1
    (Thm.trans (by otype) (by otype) (by otype) hstep2 hpi)

private theorem krT_pi_of32 {D B st st' kD kB : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hkD : Tm env Γ kD) (hkB : Tm env Γ kB)
    (hstd : st' = extSt D st)
    (hflD : Thm env Γ (flevelT D (stγ st) =ₒ lit 3))
    (hγ' : Thm env Γ (stγ st' =ₒ S (pair (lit 2) (stγ st))))
    (hflB : Thm env Γ (flevelT B (stγ st') =ₒ lit 2))
    (hkrD : Thm env Γ (krT D st =ₒ kD))
    (hkrB : Thm env Γ (krT B st' =ₒ kB)) :
    Thm env Γ (krT (piE D B) st =ₒ piE kD kB) := by
  subst hstd
  have hne21 : Thm env Γ (zero <ₒ eqzT (lit 2) (lit 1)) := eqzT_pos_of_ne (litTy 2) (litTy 1) (lit_ne (by decide))
  have h1 : Thm env Γ (sub (flevelT D (stγ st)) (lit 1) =ₒ S (lit 1)) := by
    orw_ [hflD, lit_sub 3 1]; exact Thm.refl (STy (litTy 1))
  have h2 : Thm env Γ (flevelT B (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st))) =ₒ lit 2) := by
    orw_ [hflD, lit_sub 3 1, ← hγ', hflB]
  have hdom : Thm env Γ (ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (krT D st) =ₒ kD) := by
    orw_ [h1, ifzT_succ (litTy 1) trueSTTy (by otype), hkrD]
  have hpi : Thm env Γ (piE (ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (krT D st)) (krT B (extSt D st)) =ₒ piE kD kB) :=
    tag7_pair_congr 5 (by otype) hkD (by otype) hkB hdom hkrB
  have hstep1 := krT_pi hD hB hst
  have hstep2 : Thm env Γ (ifzT (flevelT B (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))) trueIT
      (ifzT (eqzT (flevelT B (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))) (lit 1))
        (ifzT (sub (flevelT D (stγ st)) (lit 1))
          (krPiPropSmallT (krT D st) (krT B (extSt D st)))
          (krPiPropLargeT (krT D st) (rzT D st) (krT B (extSt D st))))
        (piE (ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (krT D st)) (krT B (extSt D st)))) =ₒ
      piE (ifzT (sub (flevelT D (stγ st)) (lit 1)) trueST (krT D st)) (krT B (extSt D st))) := by
    orw_ [h2]
    rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ]
    rw [show S (lit 1) = lit 2 from rfl]; orw_ [ifzT_of_pos (hpos := hne21)]
  exact Thm.trans (by otype) (by otype) (by otype) hstep1
    (Thm.trans (by otype) (by otype) (by otype) hstep2 hpi)

private theorem krT_app_of11_ne4 {f a st kf ka : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hkf : Tm env Γ kf) (hka : Tm env Γ ka)
    (hne : Thm env Γ (¬ₒ (mod 7 f =ₒ lit 4)))
    (hflf : Thm env Γ (flevelT f (stγ st) =ₒ lit 1))
    (hfla : Thm env Γ (flevelT a (stγ st) =ₒ lit 1))
    (hkrf : Thm env Γ (krT f st =ₒ kf))
    (hkra : Thm env Γ (krT a st =ₒ ka)) :
    Thm env Γ (krT (appE f a) st =ₒ appE kf ka) := by
  have h1 := krT_app_ne4 hf ha hst hne
  have h2 : Thm env Γ (ifzT (flevelT f (stγ st)) trueIT
      (ifzT (sub (lit 2) (flevelT a (stγ st))) (applyLargeT (krT f st) (krLevelT a st) (krT a st)) (appE (krT f st) (krT a st))) =ₒ
      appE (krT f st) (krT a st)) := by
    orw_ [hflf, hfla, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
  exact Thm.trans (by otype) (by otype) (by otype) h1
    (Thm.trans (by otype) (by otype) (by otype) h2
      (tag7_pair_congr 3 (by otype) hkf (by otype) hka hkrf hkra))

private theorem krT_app_of21_ne4 {f a st kf ka : VExpr}
    (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hkf : Tm env Γ kf) (hka : Tm env Γ ka)
    (hne : Thm env Γ (¬ₒ (mod 7 f =ₒ lit 4)))
    (hflf : Thm env Γ (flevelT f (stγ st) =ₒ lit 2))
    (hfla : Thm env Γ (flevelT a (stγ st) =ₒ lit 1))
    (hkrf : Thm env Γ (krT f st =ₒ kf))
    (hkra : Thm env Γ (krT a st =ₒ ka)) :
    Thm env Γ (krT (appE f a) st =ₒ appE kf ka) := by
  have h1 := krT_app_ne4 hf ha hst hne
  have h2 : Thm env Γ (ifzT (flevelT f (stγ st)) trueIT
      (ifzT (sub (lit 2) (flevelT a (stγ st))) (applyLargeT (krT f st) (krLevelT a st) (krT a st)) (appE (krT f st) (krT a st))) =ₒ
      appE (krT f st) (krT a st)) := by
    orw_ [hflf, hfla, lit_sub 2 1]
    rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
  exact Thm.trans (by otype) (by otype) (by otype) h1
    (Thm.trans (by otype) (by otype) (by otype) h2
      (tag7_pair_congr 3 (by otype) hkf (by otype) hka hkrf hkra))

set_option maxHeartbeats 2400000 in
/-- In `st2 = extSt zeroTy st1`: `succTy` has `flevel = 2`, `isLarge = 0`, and `krT succTy st2 = krSuccTyT K`. -/
private theorem succTy_st2 {γ K σk R σr V σv sh : VExpr}
    (hγ : Tm env Γ γ) (hK : Tm env Γ K) (hσk : Tm env Γ σk) (hR : Tm env Γ R)
    (hσr : Tm env Γ σr) (hV : Tm env Γ V) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) :
    let st1 := packSt (S (pair (lit 2) γ)) (S (pair K σk)) (S (pair R σr)) (S (pair V σv)) sh
    let st2 := extSt (numT (encExpr zeroTy)) st1
    Thm env Γ (flevelT (numT (encExpr succTy)) (stγ st2) =ₒ lit 2) ∧
    Thm env Γ (isLargeT (numT (encExpr succTy)) (stγ st2) =ₒ zero) ∧
    Thm env Γ (krT (numT (encExpr succTy)) st2 =ₒ krSuccTyT K) := by
  intro st1 st2
  obtain ⟨hfl_z, _, _⟩ := zeroTy_st1 hγ hK hσk hR hσr hV hσv hsh
  have hγ1_v : Thm env Γ (stγ st1 =ₒ S (pair (lit 2) γ)) := stγ_pack (by otype) (by otype) (by otype) (by otype) (by otype)
  have hK1_v : Thm env Γ (stK st1 =ₒ S (pair K σk)) := stK_pack (by otype) (by otype) (by otype) (by otype) (by otype)
  have hγ2 : Thm env Γ (stγ st2 =ₒ S (pair (lit 1) (stγ st1))) := by
    dsimp only [st2]; orw_ [stγ_extSt, hfl_z, lit_sub 2 1]
  have hγ2_v : Thm env Γ (stγ st2 =ₒ S (pair (lit 1) (S (pair (lit 2) γ)))) := by orw_ [hγ2, hγ1_v]
  obtain ⟨k1, hk1⟩ : ∃ t, t = liftListT (lit 1) zero σk := ⟨_, rfl⟩
  have hk1T : Tm env Γ k1 := by rw [hk1]; otype
  have hK2_v : Thm env Γ (stK st2 =ₒ S (pair (bvarE zero) (S (pair (liftT (lit 1) K zero) k1)))) := by
    dsimp only [st2]; orw_ [stK_extSt, hK1_v, liftListT_cons]; rw [← hk1]; orefl
  let A_inner := appE (bvarE (lit 2)) (bvarE zero)
  let B_inner := appE (bvarE (lit 3)) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))
  have hst_eq : Thm env Γ (numT (encExpr succTy) =ₒ piE (numT (encExpr nat)) (piE A_inner B_inner)) := by
    unfold succTy; dsimp only [A_inner, B_inner]; unfold piE appE tagT
    orw_ [numT_enc_forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))),
      numT_enc_forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))),
      numT_enc_app (.bvar 2) (.bvar 0), numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1)),
      numT_enc_app Incomplete.succ (.bvar 1),
      numT_bvar_eq 2, numT_bvar_eq 0, numT_bvar_eq 3, numT_bvar_eq 1]
  obtain ⟨st3, hst3_d⟩ : ∃ s, s = extSt (numT (encExpr nat)) st2 := ⟨_, rfl⟩
  have hst3T : Tm env Γ st3 := by rw [hst3_d]; otype
  have hγ3 : Thm env Γ (stγ st3 =ₒ S (pair (lit 1) (stγ st2))) := by
    rw [hst3_d]; orw_ [stγ_extSt, flevelT_nat', lit_sub 2 1]
  have hγ3_v : Thm env Γ (stγ st3 =ₒ S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) γ)))))) := by orw_ [hγ3, hγ2_v]
  obtain ⟨k2, hk2⟩ : ∃ t, t = liftListT (lit 1) zero k1 := ⟨_, rfl⟩
  have hk2T : Tm env Γ k2 := by rw [hk2]; otype
  have hK3_v : Thm env Γ (stK st3 =ₒ S (pair (bvarE zero) (S (pair (bvarE (lit 1)) (S (pair (liftT (lit 2) K zero) k2)))))) := by
    rw [hst3_d]
    exact stK_extSt_of (numTTy _) (by otype) (by otype) (by otype) hK2_v
      (liftListT1_cons_congr (by otype) (by otype) (by otype) (by otype) lift1_bvar0
        (liftListT1_cons_congr (by otype) (by otype) hk1T hk2T (lift1_lift1_zero hK) (by rw [hk2]; exact Thm.refl (by otype))))
  obtain ⟨st4, hst4_d⟩ : ∃ s, s = extSt A_inner st3 := ⟨_, rfl⟩
  have hst4T : Tm env Γ st4 := by rw [hst4_d]; otype
  have hfl_A3 : Thm env Γ (flevelT A_inner (stγ st3) =ₒ lit 2) := by
    dsimp only [A_inner]; unfold appE bvarE tagT; rw [lit_zero]
    orw_ [hγ3_v, flevelT_app, add_zero, flevelT_bvar0, nthLvlT_2]
  have hγ4 : Thm env Γ (stγ st4 =ₒ S (pair (lit 1) (stγ st3))) := by
    rw [hst4_d]; orw_ [stγ_extSt, hfl_A3, lit_sub 2 1]
  have hγ4_v : Thm env Γ (stγ st4 =ₒ S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) γ)))))))) := by orw_ [hγ4, hγ3_v]
  obtain ⟨k3, hk3⟩ : ∃ t, t = liftListT (lit 1) zero k2 := ⟨_, rfl⟩
  have hk3T : Tm env Γ k3 := by rw [hk3]; otype
  have hK4_v : Thm env Γ (stK st4 =ₒ S (pair (bvarE zero) (S (pair (bvarE (lit 1)) (S (pair (bvarE (lit 2)) (S (pair (liftT (lit 3) K zero) k3)))))))) := by
    rw [hst4_d]
    exact stK_extSt_of (by otype) hst3T (by otype) (by otype) hK3_v
      (liftListT1_cons_congr (by otype) (by otype) (by otype) (by otype) lift1_bvar0
        (liftListT1_cons_congr (by otype) (by otype) (by otype) (by otype) lift1_bvar1
          (liftListT1_cons_congr (by otype) (by otype) hk2T hk3T (lift1_lift2_zero hK) (by rw [hk3]; exact Thm.refl (by otype)))))
  have hfl_B4 : Thm env Γ (flevelT B_inner (stγ st4) =ₒ lit 2) := by
    dsimp only [B_inner]; unfold appE bvarE tagT; rw [lit_zero]
    orw_ [hγ4_v, flevelT_app, add_zero, flevelT_bvar0, nthLvlT_3]
  have hfl_inner3 : Thm env Γ (flevelT (piE A_inner B_inner) (stγ st3) =ₒ lit 2) := by
    unfold piE tagT; orw_ [flevelT_forallE, hfl_A3, lit_sub 2 1, ← hγ4, hfl_B4]
  have hfl_succ : Thm env Γ (flevelT (numT (encExpr succTy)) (stγ st2) =ₒ lit 2) := by
    orw_ [hst_eq]; unfold piE tagT at hfl_inner3 ⊢; orw_ [flevelT_forallE, flevelT_nat', lit_sub 2 1, ← hγ3, hfl_inner3]
  have hlg_succ : Thm env Γ (isLargeT (numT (encExpr succTy)) (stγ st2) =ₒ zero) := by
    orw_ [hst_eq]
    have hnat_lg : Thm env Γ (isLargeT (numT (encExpr nat)) (stγ st2) =ₒ zero) := by
      unfold nat; orw_ [numT_enc_const ``Nat []]; exact isLargeT_const (by otype) (by otype) (by otype)
    have hA_lg : Thm env Γ (isLargeT A_inner (stγ st3) =ₒ zero) := isLargeT_app (by otype) (by otype) (by otype)
    have hB_lg : Thm env Γ (isLargeT B_inner (stγ st4) =ₒ zero) := isLargeT_app (by otype) (by otype) (by otype)
    orw_ [isLargeT_pi, flevelT_nat', lit_sub 2 1, ← hγ3,
      hfl_inner3, lit_sub 2 1, hnat_lg]
    rw [show lit 1 = S zero from rfl]
    orw_ [ifzT_succ, ifzT_zero, isLargeT_pi, hfl_A3, lit_sub 2 1, ← hγ4,
      hfl_B4, lit_sub 2 1, hA_lg, hB_lg]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_zero]
  have hkr_A3 : Thm env Γ (krT A_inner st3 =ₒ appE (liftT (lit 2) K zero) (bvarE zero)) := by
    dsimp only [A_inner]
    have hfl_b2 : Thm env Γ (flevelT (bvarE (lit 2)) (stγ st3) =ₒ lit 2) := by
      unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ3_v, flevelT_bvar0, nthLvlT_2]
    have hfl_b0 : Thm env Γ (flevelT (bvarE zero) (stγ st3) =ₒ lit 1) := by
      unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ3_v, flevelT_bvar0, nthLvlT_zero_cons]
    have hkr_b2 : Thm env Γ (krT (bvarE (lit 2)) st3 =ₒ liftT (lit 2) K zero) :=
      krT_bvar_of2 (litTy 2) hst3T (by otype)
        (by orw_ [hγ3_v, nthLvlT_2]) (by orw_ [hK3_v, nthBvarT_2])
    have hkr_b0 : Thm env Γ (krT (bvarE zero) st3 =ₒ bvarE zero) :=
      krT_bvar_of1 Obj.zeroTy hst3T (by otype)
        (by orw_ [hγ3_v, nthLvlT_zero_cons]) (by orw_ [hK3_v, nthBvarT_zero_cons])
    exact krT_app_of21_ne4 (bvarETy (litTy 2)) (bvarETy Obj.zeroTy) hst3T (by otype) (bvarETy Obj.zeroTy)
      (mod7_bvar_ne4 (litTy 2)) hfl_b2 hfl_b0 hkr_b2 hkr_b0
  have hkr_B4 : Thm env Γ (krT B_inner st4 =ₒ appE (liftT (lit 3) K zero) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))) := by
    dsimp only [B_inner]
    have hfl_b3 : Thm env Γ (flevelT (bvarE (lit 3)) (stγ st4) =ₒ lit 2) := by
      unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ4_v, flevelT_bvar0, nthLvlT_3]
    have hfl_sb1 : Thm env Γ (flevelT (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) (stγ st4) =ₒ lit 1) := by
      unfold appE tagT; orw_ [flevelT_app, flevelT_succ']
    have hkr_b3 : Thm env Γ (krT (bvarE (lit 3)) st4 =ₒ liftT (lit 3) K zero) :=
      krT_bvar_of2 (litTy 3) hst4T (by otype)
        (by orw_ [hγ4_v, nthLvlT_3]) (by orw_ [hK4_v, nthBvarT_3])
    have hkr_sb1 : Thm env Γ (krT (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) st4 =ₒ appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) := by
      have hne_s : Thm env Γ (¬ₒ (mod 7 (numT (encExpr Incomplete.succ)) =ₒ lit 4)) := by
        unfold Incomplete.succ; orw_ [numT_enc_const ``Nat.succ []]; exact mod7_const_ne4 (by otype) (by otype)
      have hfl_b1 : Thm env Γ (flevelT (bvarE (lit 1)) (stγ st4) =ₒ lit 1) := by
        unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ4_v, flevelT_bvar0, nthLvlT_1]
      have hkr_b1 : Thm env Γ (krT (bvarE (lit 1)) st4 =ₒ bvarE (lit 1)) :=
        krT_bvar_of1 (litTy 1) hst4T (by otype)
          (by orw_ [hγ4_v, nthLvlT_1]) (by orw_ [hK4_v, nthBvarT_1])
      exact krT_app_of11_ne4 (numTTy _) (bvarETy (litTy 1)) hst4T (numTTy _) (bvarETy (litTy 1))
        hne_s (flevelT_succ' (by otype)) hfl_b1 (krT_succ' hst4T) hkr_b1
    exact krT_app_of21_ne4 (bvarETy (litTy 3)) (by otype) hst4T (by otype) (by otype)
      (mod7_bvar_ne4 (litTy 3)) hfl_b3 hfl_sb1 hkr_b3 hkr_sb1
  have hkr_succ : Thm env Γ (krT (numT (encExpr succTy)) st2 =ₒ krSuccTyT K) := by
    have hst2T : Tm env Γ st2 := by otype
    unfold krSuccTyT
    have hinner := krT_pi_of22 (by otype : Tm env Γ A_inner) (by otype : Tm env Γ B_inner) hst3T hst4T
      (by otype) (by otype) hst4_d hfl_A3 hγ4 hfl_B4 hkr_A3 hkr_B4
    have houter := krT_pi_of22 (numTTy _) (by otype : Tm env Γ (piE A_inner B_inner)) hst2T hst3T
      (numTTy _) (by otype) hst3_d (flevelT_nat' (by otype)) hγ3 hfl_inner3 (krT_nat' hst2T) hinner
    exact Thm.trans (by otype) (by otype) (by otype)
      (krT_congr_e (numTTy _) (by otype) hst2T hst_eq) houter
  exact ⟨hfl_succ, hlg_succ, hkr_succ⟩

/-- Helper: compute `krT` of `app4 (recConstT u) (bvar k) (bvar (k-1)) (bvar (k-2)) arg` under `levT u = 2`
when `bvar k` maps to `(fl = 2, kr = liftT k K 0, vl = V)` and `bvar (k-1), bvar (k-2)` map to `(fl = 1, kr = self)`. -/
private theorem krT_recApp4 {u st k1 k2 k3 arg K V karg : VExpr}
    (hu : Tm env Γ u) (hst : Tm env Γ st) (hk1 : Tm env Γ k1) (hk2 : Tm env Γ k2) (hk3 : Tm env Γ k3)
    (harg : Tm env Γ arg) (hK : Tm env Γ K) (hV : Tm env Γ V) (hkarg : Tm env Γ karg)
    (hu2 : Thm env Γ (levT u =ₒ lit 2))
    (hfl1 : Thm env Γ (flevelT (bvarE k1) (stγ st) =ₒ lit 2))
    (hkr1 : Thm env Γ (krT (bvarE k1) st =ₒ K))
    (hvl1 : Thm env Γ (krLevelT (bvarE k1) st =ₒ V))
    (hfl2 : Thm env Γ (flevelT (bvarE k2) (stγ st) =ₒ lit 1))
    (hkr2 : Thm env Γ (krT (bvarE k2) st =ₒ bvarE k2))
    (hfl3 : Thm env Γ (flevelT (bvarE k3) (stγ st) =ₒ lit 1))
    (hkr3 : Thm env Γ (krT (bvarE k3) st =ₒ bvarE k3))
    (hflA : Thm env Γ (flevelT arg (stγ st) =ₒ lit 1))
    (hkrA : Thm env Γ (krT arg st =ₒ karg)) :
    Thm env Γ (krT (appE (appE (appE (appE (recConstT u) (bvarE k1)) (bvarE k2)) (bvarE k3)) arg) st =ₒ
      appE (appE (appE (appE (recConstT V) K) (bvarE k2)) (bvarE k3)) karg) := by
  have hfl_r := flevelT_recConstT_u2 hu (by otype : Tm env Γ (stγ st)) hu2
  have hkr_r := krT_recConstT_u2 hu hst hu2
  have hne_r : Thm env Γ (¬ₒ (mod 7 (recConstT u) =ₒ lit 4)) := by
    unfold recConstT; exact mod7_const_ne4 (by otype) (by otype)
  -- Step 1: `app (recConstT u) (bvar k1)`
  have h1 : Thm env Γ (krT (appE (recConstT u) (bvarE k1)) st =ₒ appE (recConstT V) K) := by
    have hpos_r : Thm env Γ (zero <ₒ isParamMotiveLamT (recConstT param0Code)) :=
      isParamMotiveLamT_pos_of_mod_ne4 (by otype) (by unfold recConstT; exact mod7_const_ne4 (by otype) (by otype))
    orw_ [krT_app_ne4 (hne := hne_r), hfl_r, hfl1, lit_sub 2 2, ifzT_zero,
      hkr_r, hvl1, applyLargeT_of_pos (by otype) hV (by otype) hpos_r,
      instL1T_recConstT_param0 hV, hkr1]
    rw [show lit 1 = S zero from rfl]
    orw_ [ifzT_succ]
  have hfl_1 : Thm env Γ (flevelT (appE (recConstT u) (bvarE k1)) (stγ st) =ₒ lit 1) := by
    unfold appE tagT; orw_ [flevelT_app, hfl_r]
  -- Step 2: `app _ (bvar k2)`
  have h2 : Thm env Γ (krT (appE (appE (recConstT u) (bvarE k1)) (bvarE k2)) st =ₒ appE (appE (recConstT V) K) (bvarE k2)) := by
    have hne1 := mod7_app_ne4 (by otype : Tm env Γ (recConstT u)) (bvarETy hk1)
    orw_ [krT_app_ne4 (hne := hne1), hfl_1, hfl2, lit_sub 2 1, h1, hkr2]
    rw [show lit 1 = S zero from rfl]
    orw_ [ifzT_succ, ifzT_succ]
  have hfl_2 : Thm env Γ (flevelT (appE (appE (recConstT u) (bvarE k1)) (bvarE k2)) (stγ st) =ₒ lit 1) := by
    unfold appE tagT; orw_ [flevelT_app, flevelT_app, hfl_r]
  -- Step 3: `app _ (bvar k3)`
  have h3 : Thm env Γ (krT (appE (appE (appE (recConstT u) (bvarE k1)) (bvarE k2)) (bvarE k3)) st =ₒ appE (appE (appE (recConstT V) K) (bvarE k2)) (bvarE k3)) := by
    have hne2 := mod7_app_ne4 (by otype : Tm env Γ (appE (recConstT u) (bvarE k1))) (bvarETy hk2)
    orw_ [krT_app_ne4 (hne := hne2), hfl_2, hfl3, lit_sub 2 1, h2, hkr3]
    rw [show lit 1 = S zero from rfl]
    orw_ [ifzT_succ, ifzT_succ]
  have hfl_3 : Thm env Γ (flevelT (appE (appE (appE (recConstT u) (bvarE k1)) (bvarE k2)) (bvarE k3)) (stγ st) =ₒ lit 1) := by
    unfold appE tagT; orw_ [flevelT_app, flevelT_app, flevelT_app, hfl_r]
  -- Step 4: `app _ arg`
  have hne3 := mod7_app_ne4 (by otype : Tm env Γ (appE (appE (recConstT u) (bvarE k1)) (bvarE k2))) (bvarETy hk3)
  orw_ [krT_app_ne4 (hne := hne3), hfl_3, hflA, lit_sub 2 1, h3, hkrA]
  rw [show lit 1 = S zero from rfl]
  orw_ [ifzT_succ, ifzT_succ]

/-- Parametric `krT` of `iotaZeroLhsT u` body under `(2 :: γ, K :: σk, R :: σr, V :: σv, sh)`. -/
theorem krT_iotaZeroLhsBody_st1 {u γ K σk R σr V σv sh : VExpr}
    (hu : Tm env Γ u) (hγ : Tm env Γ γ) (hK : Tm env Γ K) (hσk : Tm env Γ σk) (hR : Tm env Γ R)
    (hσr : Tm env Γ σr) (hV : Tm env Γ V) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    let st1 := packSt (S (pair (lit 2) γ)) (S (pair K σk)) (S (pair R σr)) (S (pair V σv)) sh
    let body := tagT 7 4 (pair (numT (encExpr zeroTy))
      (tagT 7 4 (pair (numT (encExpr succTy))
        (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 2)))))
          (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))) (numT (encExpr Incomplete.zero)))))))
    Thm env Γ (flevelT body (stγ st1) =ₒ lit 1) ∧
    Thm env Γ (krT body st1 =ₒ krIotaZeroLhsBodyT K V) := by
  intro st1 body
  have _ := hV; have _ := hσv; have _ := hR; have _ := hσr
  obtain ⟨hfl_z, _, hkr_z⟩ := zeroTy_st1 hγ hK hσk hR hσr hV hσv hsh
  obtain ⟨hfl_s, _, hkr_s⟩ := succTy_st2 hγ hK hσk hR hσr hV hσv hsh
  obtain ⟨st2, hst2_d⟩ : ∃ s, s = extSt (numT (encExpr zeroTy)) st1 := ⟨_, rfl⟩
  obtain ⟨st3, hst3_d⟩ : ∃ s, s = extSt (numT (encExpr succTy)) st2 := ⟨_, rfl⟩
  have hst2T : Tm env Γ st2 := by rw [hst2_d]; otype
  have hst3T : Tm env Γ st3 := by rw [hst3_d]; otype
  have hfl_s' : Thm env Γ (flevelT (numT (encExpr succTy)) (stγ st2) =ₒ lit 2) := by rw [hst2_d]; exact hfl_s
  have hkr_s' : Thm env Γ (krT (numT (encExpr succTy)) st2 =ₒ krSuccTyT K) := by rw [hst2_d]; exact hkr_s
  have hγ1_v : Thm env Γ (stγ st1 =ₒ S (pair (lit 2) γ)) := stγ_pack (by otype) (by otype) (by otype) (by otype) (by otype)
  have hK1_v : Thm env Γ (stK st1 =ₒ S (pair K σk)) := stK_pack (by otype) (by otype) (by otype) (by otype) (by otype)
  have hV1_v : Thm env Γ (stV st1 =ₒ S (pair V σv)) := stV_pack (by otype) (by otype) (by otype) (by otype) (by otype)
  have hγ2 : Thm env Γ (stγ st2 =ₒ S (pair (lit 1) (stγ st1))) := by
    rw [hst2_d]; orw_ [stγ_extSt, hfl_z, lit_sub 2 1]
  have hγ3 : Thm env Γ (stγ st3 =ₒ S (pair (lit 1) (stγ st2))) := by
    rw [hst3_d]; orw_ [stγ_extSt, hfl_s', lit_sub 2 1]
  have hγ3_v : Thm env Γ (stγ st3 =ₒ S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) γ)))))) := by orw_ [hγ3, hγ2, hγ1_v]
  obtain ⟨k1, hk1⟩ : ∃ t, t = liftListT (lit 1) zero σk := ⟨_, rfl⟩
  have hk1T : Tm env Γ k1 := by rw [hk1]; otype
  have hK2_v : Thm env Γ (stK st2 =ₒ S (pair (bvarE zero) (S (pair (liftT (lit 1) K zero) k1)))) := by
    rw [hst2_d]; orw_ [stK_extSt, hK1_v, liftListT_cons]; rw [← hk1]; orefl
  obtain ⟨k2, hk2⟩ : ∃ t, t = liftListT (lit 1) zero k1 := ⟨_, rfl⟩
  have hk2T : Tm env Γ k2 := by rw [hk2]; otype
  have hK3_v : Thm env Γ (stK st3 =ₒ S (pair (bvarE zero) (S (pair (bvarE (lit 1)) (S (pair (liftT (lit 2) K zero) k2)))))) := by
    rw [hst3_d]; orw_ [stK_extSt, hK2_v, liftListT_cons, liftListT_cons,
      liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1), lift1_lift1_zero hK]
    rw [← hk2]; orefl
  have hV3_v : Thm env Γ (stV st3 =ₒ S (pair param0Code (S (pair param0Code (S (pair V σv)))))) := by
    have hV2 : Thm env Γ (stV st2 =ₒ S (pair param0Code (stV st1))) := by rw [hst2_d]; exact stV_extSt (by otype) (by otype)
    rw [hst3_d]; orw_ [stV_extSt, hV2, hV1_v]
  let core := appE (appE (appE (appE (recConstT u) (bvarE (lit 2))) (bvarE (lit 1))) (bvarE zero)) (numT (encExpr Incomplete.zero))
  have hbody_eq : Thm env Γ (body =ₒ lamE (numT (encExpr zeroTy)) (lamE (numT (encExpr succTy)) core)) := by
    dsimp only [body, core]; unfold lamE appE tagT
    orw_ [numT_bvar_eq 2, numT_bvar_eq 1, numT_bvar_eq 0]
  have hfl_c : Thm env Γ (flevelT core (stγ st3) =ₒ lit 1) := by
    dsimp only [core]; unfold appE tagT
    orw_ [flevelT_app, flevelT_app, flevelT_app, flevelT_app, flevelT_recConstT_u2 (hu2 := hu2)]
  have hfl_b2 : Thm env Γ (flevelT (lamE (numT (encExpr succTy)) core) (stγ st2) =ₒ lit 1) := by
    unfold lamE tagT; orw_ [flevelT_lam, hfl_s', lit_sub 2 1, ← hγ3, hfl_c]
  have hfl_b : Thm env Γ (flevelT body (stγ st1) =ₒ lit 1) := by
    orw_ [hbody_eq]; unfold lamE tagT at hfl_b2 ⊢; orw_ [flevelT_lam, hfl_z, lit_sub 2 1, ← hγ2, hfl_b2]
  have hkr_c : Thm env Γ (krT core st3 =ₒ
      appE (appE (appE (appE (recConstT V) (liftT (lit 2) K zero)) (bvarE (lit 1))) (bvarE zero)) (numT (encExpr Incomplete.zero))) := by
    refine krT_recApp4 hu hst3T (litTy 2) (litTy 1) Obj.zeroTy (by otype) (by otype) hV (by otype) hu2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ (flevelT_zero' (by otype)) (krT_zero' hst3T)
    · unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ3_v, flevelT_bvar0]
      rw [show lit 2 = S (S zero) from rfl]; orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons]
    · orw_ [krT_bvar (litTy 2) hst3T, hγ3_v, hK3_v]
      rw [show lit 2 = S (S zero) from rfl]
      orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons, ifzT_succ, nthBvarT_succ_cons, nthBvarT_succ_cons, nthBvarT_zero_cons]
    · orw_ [krLevelT_bvar (litTy 2) hst3T, hγ3_v, hV3_v]
      have hsub := lit_sub (env := env) (Γ := Γ) 2 1
      have hnl : Thm env Γ (nthLvlT (lit 2) (S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) γ)))))) =ₒ lit 2) := by
        rw [show lit 2 = S (S zero) from rfl]; orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons]
      orw_ [hnl, hsub]
      rw [show lit 1 = S zero from rfl, show lit 2 = S (S zero) from rfl]
      orw_ [ifzT_succ, nthExprT_succ_cons, nthExprT_succ_cons, nthExprT_zero_cons]
    · unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ3_v, flevelT_bvar0]
      rw [show lit 1 = S zero from rfl]; orw_ [nthLvlT_succ_cons, nthLvlT_zero_cons]
    · orw_ [krT_bvar (litTy 1) hst3T, hγ3_v, hK3_v]
      rw [show lit 1 = S zero from rfl]
      orw_ [nthLvlT_succ_cons, nthLvlT_zero_cons, ifzT_succ, nthBvarT_succ_cons, nthBvarT_zero_cons]
    · unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ3_v, flevelT_bvar0, nthLvlT_zero_cons]
    · orw_ [krT_bvar Obj.zeroTy hst3T, hγ3_v, hK3_v, nthLvlT_zero_cons]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, nthBvarT_zero_cons]
  have hkr_b2 : Thm env Γ (krT (lamE (numT (encExpr succTy)) core) st2 =ₒ
      lamE (krSuccTyT K) (appE (appE (appE (appE (recConstT V) (liftT (lit 2) K zero)) (bvarE (lit 1))) (bvarE zero)) (numT (encExpr Incomplete.zero)))) :=
    krT_lam_of21 (numTTy _) (by otype) hst2T hst3T (krSuccTyTTy hK) (by otype) hst3_d hfl_s' hγ3 hfl_c hkr_s' hkr_c
  have hkr_b : Thm env Γ (krT body st1 =ₒ krIotaZeroLhsBodyT K V) := by
    unfold krIotaZeroLhsBodyT
    have h0 := krT_lam_of21 (numTTy _) (by otype) (by otype : Tm env Γ st1) hst2T (krZeroTyTTy hK) (by otype) hst2_d hfl_z hγ2 hfl_b2 hkr_z hkr_b2
    orw_ [hbody_eq]; exact h0
  exact ⟨hfl_b, hkr_b⟩

/-- Parametric `krT` of `iotaZeroRhsT u` body under `(2 :: γ, K :: σk, R :: σr, V :: σv, sh)`. -/
theorem krT_iotaZeroRhsBody_st1 {γ K σk R σr V σv sh : VExpr}
    (hγ : Tm env Γ γ) (hK : Tm env Γ K) (hσk : Tm env Γ σk) (hR : Tm env Γ R)
    (hσr : Tm env Γ σr) (hV : Tm env Γ V) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) :
    let st1 := packSt (S (pair (lit 2) γ)) (S (pair K σk)) (S (pair R σr)) (S (pair V σv)) sh
    let body := tagT 7 4 (pair (numT (encExpr zeroTy))
      (tagT 7 4 (pair (numT (encExpr succTy)) (numT (encExpr (.bvar 1))))))
    Thm env Γ (flevelT body (stγ st1) =ₒ lit 1) ∧
    Thm env Γ (krT body st1 =ₒ krIotaZeroRhsBodyT K) := by
  intro st1 body
  obtain ⟨hfl_z, _, hkr_z⟩ := zeroTy_st1 hγ hK hσk hR hσr hV hσv hsh
  obtain ⟨hfl_s, _, hkr_s⟩ := succTy_st2 hγ hK hσk hR hσr hV hσv hsh
  obtain ⟨st2, hst2_d⟩ : ∃ s, s = extSt (numT (encExpr zeroTy)) st1 := ⟨_, rfl⟩
  obtain ⟨st3, hst3_d⟩ : ∃ s, s = extSt (numT (encExpr succTy)) st2 := ⟨_, rfl⟩
  have hst2T : Tm env Γ st2 := by rw [hst2_d]; otype
  have hst3T : Tm env Γ st3 := by rw [hst3_d]; otype
  have hfl_s' : Thm env Γ (flevelT (numT (encExpr succTy)) (stγ st2) =ₒ lit 2) := by rw [hst2_d]; exact hfl_s
  have hkr_s' : Thm env Γ (krT (numT (encExpr succTy)) st2 =ₒ krSuccTyT K) := by rw [hst2_d]; exact hkr_s
  have hγ1_v : Thm env Γ (stγ st1 =ₒ S (pair (lit 2) γ)) := stγ_pack (by otype) (by otype) (by otype) (by otype) (by otype)
  have hK1_v : Thm env Γ (stK st1 =ₒ S (pair K σk)) := stK_pack (by otype) (by otype) (by otype) (by otype) (by otype)
  have hγ2 : Thm env Γ (stγ st2 =ₒ S (pair (lit 1) (stγ st1))) := by
    rw [hst2_d]; orw_ [stγ_extSt, hfl_z, lit_sub 2 1]
  have hγ3 : Thm env Γ (stγ st3 =ₒ S (pair (lit 1) (stγ st2))) := by
    rw [hst3_d]; orw_ [stγ_extSt, hfl_s', lit_sub 2 1]
  have hγ3_v : Thm env Γ (stγ st3 =ₒ S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) γ)))))) := by orw_ [hγ3, hγ2, hγ1_v]
  obtain ⟨k1, hk1⟩ : ∃ t, t = liftListT (lit 1) zero σk := ⟨_, rfl⟩
  have hk1T : Tm env Γ k1 := by rw [hk1]; otype
  have hK2_v : Thm env Γ (stK st2 =ₒ S (pair (bvarE zero) (S (pair (liftT (lit 1) K zero) k1)))) := by
    rw [hst2_d]; orw_ [stK_extSt, hK1_v, liftListT_cons]; rw [← hk1]; orefl
  obtain ⟨k2, hk2⟩ : ∃ t, t = liftListT (lit 1) zero k1 := ⟨_, rfl⟩
  have hk2T : Tm env Γ k2 := by rw [hk2]; otype
  have hK3_v : Thm env Γ (stK st3 =ₒ S (pair (bvarE zero) (S (pair (bvarE (lit 1)) (S (pair (liftT (lit 2) K zero) k2)))))) := by
    rw [hst3_d]; orw_ [stK_extSt, hK2_v, liftListT_cons, liftListT_cons,
      liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1), lift1_lift1_zero hK]
    rw [← hk2]; orefl
  have hbody_eq : Thm env Γ (body =ₒ lamE (numT (encExpr zeroTy)) (lamE (numT (encExpr succTy)) (bvarE (lit 1)))) := by
    dsimp only [body]; unfold lamE; orw_ [numT_bvar_eq 1]
  have hfl_c : Thm env Γ (flevelT (bvarE (lit 1)) (stγ st3) =ₒ lit 1) := by
    unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ3_v, flevelT_bvar0]
    rw [show lit 1 = S zero from rfl]; orw_ [nthLvlT_succ_cons, nthLvlT_zero_cons]
  have hfl_b2 : Thm env Γ (flevelT (lamE (numT (encExpr succTy)) (bvarE (lit 1))) (stγ st2) =ₒ lit 1) := by
    unfold lamE tagT; orw_ [flevelT_lam, hfl_s', lit_sub 2 1, ← hγ3, hfl_c]
  have hfl_b : Thm env Γ (flevelT body (stγ st1) =ₒ lit 1) := by
    orw_ [hbody_eq]; unfold lamE tagT at hfl_b2 ⊢; orw_ [flevelT_lam, hfl_z, lit_sub 2 1, ← hγ2, hfl_b2]
  have hkr_c : Thm env Γ (krT (bvarE (lit 1)) st3 =ₒ bvarE (lit 1)) := by
    orw_ [krT_bvar (litTy 1) hst3T, hγ3_v, hK3_v]
    rw [show lit 1 = S zero from rfl]; orw_ [nthLvlT_succ_cons, nthLvlT_zero_cons, ifzT_succ, nthBvarT_succ_cons, nthBvarT_zero_cons]
  have hkr_b : Thm env Γ (krT body st1 =ₒ krIotaZeroRhsBodyT K) := by
    unfold krIotaZeroRhsBodyT
    have hkr_b2 : Thm env Γ (krT (lamE (numT (encExpr succTy)) (bvarE (lit 1))) st2 =ₒ lamE (krSuccTyT K) (bvarE (lit 1))) := by
      orw_ [krT_lam, hfl_s', lit_sub 2 1, ← hγ3, hfl_c, hkr_s']
      rw [← hst3_d]; orw_ [hkr_c]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
    orw_ [hbody_eq, krT_lam, hfl_z, lit_sub 2 1, ← hγ2, hfl_b2, hkr_z]
    rw [← hst2_d]; orw_ [hkr_b2]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
  exact ⟨hfl_b, hkr_b⟩

set_option maxHeartbeats 4800000 in
/-- Parametric `krT` of `iotaSuccLhsT u` body under `(2 :: γ, K :: σk, R :: σr, V :: σv, sh)`. -/
theorem krT_iotaSuccLhsBody_st1 {u γ K σk R σr V σv sh : VExpr}
    (hu : Tm env Γ u) (hγ : Tm env Γ γ) (hK : Tm env Γ K) (hσk : Tm env Γ σk) (hR : Tm env Γ R)
    (hσr : Tm env Γ σr) (hV : Tm env Γ V) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    let st1 := packSt (S (pair (lit 2) γ)) (S (pair K σk)) (S (pair R σr)) (S (pair V σv)) sh
    let body := tagT 7 4 (pair (numT (encExpr zeroTy))
      (tagT 7 4 (pair (numT (encExpr succTy))
        (tagT 7 4 (pair (numT (encExpr nat))
          (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3)))))
            (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.app Incomplete.succ (.bvar 0)))))))))))
    Thm env Γ (flevelT body (stγ st1) =ₒ lit 1) ∧
    Thm env Γ (krT body st1 =ₒ krIotaSuccLhsBodyT K V) := by
  intro st1 body
  obtain ⟨hfl_z, _, hkr_z⟩ := zeroTy_st1 hγ hK hσk hR hσr hV hσv hsh
  obtain ⟨hfl_s, _, hkr_s⟩ := succTy_st2 hγ hK hσk hR hσr hV hσv hsh
  obtain ⟨st2, hst2_d⟩ : ∃ s, s = extSt (numT (encExpr zeroTy)) st1 := ⟨_, rfl⟩
  obtain ⟨st3, hst3_d⟩ : ∃ s, s = extSt (numT (encExpr succTy)) st2 := ⟨_, rfl⟩
  obtain ⟨st4, hst4_d⟩ : ∃ s, s = extSt (numT (encExpr nat)) st3 := ⟨_, rfl⟩
  have hst2T : Tm env Γ st2 := by rw [hst2_d]; otype
  have hst3T : Tm env Γ st3 := by rw [hst3_d]; otype
  have hst4T : Tm env Γ st4 := by rw [hst4_d]; otype
  have hfl_s' : Thm env Γ (flevelT (numT (encExpr succTy)) (stγ st2) =ₒ lit 2) := by rw [hst2_d]; exact hfl_s
  have hkr_s' : Thm env Γ (krT (numT (encExpr succTy)) st2 =ₒ krSuccTyT K) := by rw [hst2_d]; exact hkr_s
  have hγ1_v : Thm env Γ (stγ st1 =ₒ S (pair (lit 2) γ)) := stγ_pack (by otype) (by otype) (by otype) (by otype) (by otype)
  have hK1_v : Thm env Γ (stK st1 =ₒ S (pair K σk)) := stK_pack (by otype) (by otype) (by otype) (by otype) (by otype)
  have hV1_v : Thm env Γ (stV st1 =ₒ S (pair V σv)) := stV_pack (by otype) (by otype) (by otype) (by otype) (by otype)
  have hγ2 : Thm env Γ (stγ st2 =ₒ S (pair (lit 1) (stγ st1))) := by
    rw [hst2_d]; orw_ [stγ_extSt, hfl_z, lit_sub 2 1]
  have hγ3 : Thm env Γ (stγ st3 =ₒ S (pair (lit 1) (stγ st2))) := by
    rw [hst3_d]; orw_ [stγ_extSt, hfl_s', lit_sub 2 1]
  have hγ4 : Thm env Γ (stγ st4 =ₒ S (pair (lit 1) (stγ st3))) := by
    rw [hst4_d]; orw_ [stγ_extSt, flevelT_nat', lit_sub 2 1]
  have hγ4_v : Thm env Γ (stγ st4 =ₒ S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) γ)))))))) := by
    orw_ [hγ4, hγ3, hγ2, hγ1_v]
  obtain ⟨k1, hk1⟩ : ∃ t, t = liftListT (lit 1) zero σk := ⟨_, rfl⟩
  have hk1T : Tm env Γ k1 := by rw [hk1]; otype
  have hK2_v : Thm env Γ (stK st2 =ₒ S (pair (bvarE zero) (S (pair (liftT (lit 1) K zero) k1)))) := by
    rw [hst2_d]; orw_ [stK_extSt, hK1_v, liftListT_cons]; rw [← hk1]; orefl
  obtain ⟨k2, hk2⟩ : ∃ t, t = liftListT (lit 1) zero k1 := ⟨_, rfl⟩
  have hk2T : Tm env Γ k2 := by rw [hk2]; otype
  have hK3_v : Thm env Γ (stK st3 =ₒ S (pair (bvarE zero) (S (pair (bvarE (lit 1)) (S (pair (liftT (lit 2) K zero) k2)))))) := by
    rw [hst3_d]
    exact stK_extSt_of (numTTy _) hst2T (by otype) (by otype) hK2_v
      (liftListT1_cons_congr (by otype) (by otype) (by otype) (by otype) lift1_bvar0
        (liftListT1_cons_congr (by otype) (by otype) hk1T hk2T (lift1_lift1_zero hK) (by rw [hk2]; exact Thm.refl (by otype))))
  obtain ⟨k3, hk3⟩ : ∃ t, t = liftListT (lit 1) zero k2 := ⟨_, rfl⟩
  have hk3T : Tm env Γ k3 := by rw [hk3]; otype
  have hK4_v : Thm env Γ (stK st4 =ₒ S (pair (bvarE zero) (S (pair (bvarE (lit 1)) (S (pair (bvarE (lit 2)) (S (pair (liftT (lit 3) K zero) k3)))))))) := by
    rw [hst4_d]
    exact stK_extSt_of (numTTy _) hst3T (by otype) (by otype) hK3_v
      (liftListT1_cons_congr (by otype) (by otype) (by otype) (by otype) lift1_bvar0
        (liftListT1_cons_congr (by otype) (by otype) (by otype) (by otype) lift1_bvar1
          (liftListT1_cons_congr (by otype) (by otype) hk2T hk3T (lift1_lift2_zero hK) (by rw [hk3]; exact Thm.refl (by otype)))))
  have hV4_v : Thm env Γ (stV st4 =ₒ S (pair param0Code (S (pair param0Code (S (pair param0Code (S (pair V σv)))))))) := by
    have hV2 : Thm env Γ (stV st2 =ₒ S (pair param0Code (stV st1))) := by rw [hst2_d]; exact stV_extSt (by otype) (by otype)
    have hV3 : Thm env Γ (stV st3 =ₒ S (pair param0Code (stV st2))) := by rw [hst3_d]; exact stV_extSt (by otype) hst2T
    rw [hst4_d]; orw_ [stV_extSt, hV3, hV2, hV1_v]
  let core := appE (appE (appE (appE (recConstT u) (bvarE (lit 3))) (bvarE (lit 2))) (bvarE (lit 1))) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))
  have hbody_eq : Thm env Γ (body =ₒ lamE (numT (encExpr zeroTy)) (lamE (numT (encExpr succTy)) (lamE (numT (encExpr nat)) core))) := by
    dsimp only [body, core]; unfold lamE appE tagT
    orw_ [numT_bvar_eq 3, numT_bvar_eq 2, numT_bvar_eq 1, numT_enc_app Incomplete.succ (.bvar 0), numT_bvar_eq 0]
  have hfl_c : Thm env Γ (flevelT core (stγ st4) =ₒ lit 1) := by
    dsimp only [core]; unfold appE tagT
    orw_ [flevelT_app, flevelT_app, flevelT_app, flevelT_app, flevelT_recConstT_u2 (hu2 := hu2)]
  have hfl_b3 : Thm env Γ (flevelT (lamE (numT (encExpr nat)) core) (stγ st3) =ₒ lit 1) := by
    unfold lamE tagT; orw_ [flevelT_lam, flevelT_nat', lit_sub 2 1, ← hγ4, hfl_c]
  have hfl_b2 : Thm env Γ (flevelT (lamE (numT (encExpr succTy)) (lamE (numT (encExpr nat)) core)) (stγ st2) =ₒ lit 1) := by
    unfold lamE tagT at hfl_b3 ⊢; orw_ [flevelT_lam, hfl_s', lit_sub 2 1, ← hγ3, hfl_b3]
  have hfl_b : Thm env Γ (flevelT body (stγ st1) =ₒ lit 1) := by
    orw_ [hbody_eq]; unfold lamE tagT at hfl_b2 ⊢; orw_ [flevelT_lam, hfl_z, lit_sub 2 1, ← hγ2, hfl_b2]
  have hkr_sb0 : Thm env Γ (krT (appE (numT (encExpr Incomplete.succ)) (bvarE zero)) st4 =ₒ appE (numT (encExpr Incomplete.succ)) (bvarE zero)) := by
    have hne_s : Thm env Γ (¬ₒ (mod 7 (numT (encExpr Incomplete.succ)) =ₒ lit 4)) := by
      unfold Incomplete.succ; orw_ [numT_enc_const ``Nat.succ []]; exact mod7_const_ne4 (by otype) (by otype)
    have hfl_b0 : Thm env Γ (flevelT (bvarE zero) (stγ st4) =ₒ lit 1) := by
      unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ4_v, flevelT_bvar0, nthLvlT_zero_cons]
    have hkr_b0 : Thm env Γ (krT (bvarE zero) st4 =ₒ bvarE zero) := by
      orw_ [krT_bvar Obj.zeroTy hst4T, hγ4_v, hK4_v, nthLvlT_zero_cons]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, nthBvarT_zero_cons]
    orw_ [krT_app_ne4 (hne := hne_s), flevelT_succ', hfl_b0, lit_sub 2 1,
      krT_succ' hst4T, hkr_b0]
    rw [show lit 1 = S zero from rfl]
    orw_ [ifzT_succ, ifzT_succ]
  have hkr_c : Thm env Γ (krT core st4 =ₒ
      appE (appE (appE (appE (recConstT V) (liftT (lit 3) K zero)) (bvarE (lit 2))) (bvarE (lit 1))) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) := by
    refine krT_recApp4 hu hst4T (litTy 3) (litTy 2) (litTy 1) (by otype) (by otype) hV (by otype) hu2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hkr_sb0
    · unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ4_v, flevelT_bvar0, nthLvlT_3]
    · exact krT_bvar_of2 (litTy 3) hst4T (by otype) (by orw_ [hγ4_v, nthLvlT_3]) (by orw_ [hK4_v, nthBvarT_3])
    · exact krLevelT_bvar_of2 (litTy 3) hst4T hV (by orw_ [hγ4_v, nthLvlT_3]) (by orw_ [hV4_v, nthExprT_3])
    · unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ4_v, flevelT_bvar0, nthLvlT_2]
    · exact krT_bvar_of1 (litTy 2) hst4T (by otype) (by orw_ [hγ4_v, nthLvlT_2]) (by orw_ [hK4_v, nthBvarT_2])
    · unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ4_v, flevelT_bvar0, nthLvlT_1]
    · exact krT_bvar_of1 (litTy 1) hst4T (by otype) (by orw_ [hγ4_v, nthLvlT_1]) (by orw_ [hK4_v, nthBvarT_1])
    · unfold appE tagT; orw_ [flevelT_app, flevelT_succ']
  have hkr_b3 : Thm env Γ (krT (lamE (numT (encExpr nat)) core) st3 =ₒ
      lamE (numT (encExpr nat)) (appE (appE (appE (appE (recConstT V) (liftT (lit 3) K zero)) (bvarE (lit 2))) (bvarE (lit 1))) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)))) :=
    krT_lam_of21 (numTTy _) (by otype) hst3T hst4T (numTTy _) (by otype) hst4_d (flevelT_nat' (by otype)) hγ4 hfl_c (krT_nat' hst3T) hkr_c
  have hkr_b2 : Thm env Γ (krT (lamE (numT (encExpr succTy)) (lamE (numT (encExpr nat)) core)) st2 =ₒ
      lamE (krSuccTyT K) (lamE (numT (encExpr nat)) (appE (appE (appE (appE (recConstT V) (liftT (lit 3) K zero)) (bvarE (lit 2))) (bvarE (lit 1))) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))))) :=
    krT_lam_of21 (numTTy _) (by otype) hst2T hst3T (krSuccTyTTy hK) (by otype) hst3_d hfl_s' hγ3 hfl_b3 hkr_s' hkr_b3
  have hkr_b : Thm env Γ (krT body st1 =ₒ krIotaSuccLhsBodyT K V) := by
    have hrcT : Tm env Γ (recConstT u) := by otype
    have hst1T : Tm env Γ st1 := by otype
    have hbodyT : Tm env Γ body := by
      dsimp only [body]; repeat' first | exact hrcT | exact numTTy _ | refine tag7Ty ?_ | refine pairTy' ?_ ?_
    have hcoreT : Tm env Γ core := by
      dsimp only [core]; repeat' first | refine appETy ?_ ?_ | exact hrcT | exact bvarETy (litTy _) | exact bvarETy Obj.zeroTy | exact numTTy _
    have hlam2T : Tm env Γ (lamE (numT (encExpr succTy)) (lamE (numT (encExpr nat)) core)) :=
      lamETy (numTTy _) (lamETy (numTTy _) hcoreT)
    have hlam1T : Tm env Γ (lamE (numT (encExpr zeroTy)) (lamE (numT (encExpr succTy)) (lamE (numT (encExpr nat)) core))) :=
      lamETy (numTTy _) hlam2T
    have hrhsT : Tm env Γ (krIotaSuccLhsBodyT K V) := by otype
    unfold krIotaSuccLhsBodyT at hrhsT ⊢
    have h0 := krT_lam_of21 (numTTy _) hlam2T hst1T hst2T (krZeroTyTTy hK) (by otype) hst2_d hfl_z hγ2 hfl_b2 hkr_z hkr_b2
    exact Thm.trans (krTTy hbodyT hst1T) (krTTy hlam1T hst1T) hrhsT
      (krT_congr_e hbodyT hlam1T hst1T hbody_eq) h0
  exact ⟨hfl_b, hkr_b⟩

set_option maxHeartbeats 4800000 in
/-- Parametric `krT` of `iotaSuccRhsT u` body under `(2 :: γ, K :: σk, R :: σr, V :: σv, sh)`. -/
theorem krT_iotaSuccRhsBody_st1 {u γ K σk R σr V σv sh : VExpr}
    (hu : Tm env Γ u) (hγ : Tm env Γ γ) (hK : Tm env Γ K) (hσk : Tm env Γ σk) (hR : Tm env Γ R)
    (hσr : Tm env Γ σr) (hV : Tm env Γ V) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    let st1 := packSt (S (pair (lit 2) γ)) (S (pair K σk)) (S (pair R σr)) (S (pair V σv)) sh
    let body := tagT 7 4 (pair (numT (encExpr zeroTy))
      (tagT 7 4 (pair (numT (encExpr succTy))
        (tagT 7 4 (pair (numT (encExpr nat))
          (tagT 7 3 (pair (numT (encExpr (.app (.bvar 1) (.bvar 0))))
            (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3)))))
              (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))))))))))
    Thm env Γ (flevelT body (stγ st1) =ₒ lit 1) ∧
    Thm env Γ (krT body st1 =ₒ krIotaSuccRhsBodyT K V) := by
  intro st1 body
  obtain ⟨hfl_z, _, hkr_z⟩ := zeroTy_st1 hγ hK hσk hR hσr hV hσv hsh
  obtain ⟨hfl_s, _, hkr_s⟩ := succTy_st2 hγ hK hσk hR hσr hV hσv hsh
  obtain ⟨st2, hst2_d⟩ : ∃ s, s = extSt (numT (encExpr zeroTy)) st1 := ⟨_, rfl⟩
  obtain ⟨st3, hst3_d⟩ : ∃ s, s = extSt (numT (encExpr succTy)) st2 := ⟨_, rfl⟩
  obtain ⟨st4, hst4_d⟩ : ∃ s, s = extSt (numT (encExpr nat)) st3 := ⟨_, rfl⟩
  have hst2T : Tm env Γ st2 := by rw [hst2_d]; otype
  have hst3T : Tm env Γ st3 := by rw [hst3_d]; otype
  have hst4T : Tm env Γ st4 := by rw [hst4_d]; otype
  have hfl_s' : Thm env Γ (flevelT (numT (encExpr succTy)) (stγ st2) =ₒ lit 2) := by rw [hst2_d]; exact hfl_s
  have hkr_s' : Thm env Γ (krT (numT (encExpr succTy)) st2 =ₒ krSuccTyT K) := by rw [hst2_d]; exact hkr_s
  have hγ1_v : Thm env Γ (stγ st1 =ₒ S (pair (lit 2) γ)) := stγ_pack (by otype) (by otype) (by otype) (by otype) (by otype)
  have hK1_v : Thm env Γ (stK st1 =ₒ S (pair K σk)) := stK_pack (by otype) (by otype) (by otype) (by otype) (by otype)
  have hV1_v : Thm env Γ (stV st1 =ₒ S (pair V σv)) := stV_pack (by otype) (by otype) (by otype) (by otype) (by otype)
  have hγ2 : Thm env Γ (stγ st2 =ₒ S (pair (lit 1) (stγ st1))) := by
    rw [hst2_d]; orw_ [stγ_extSt, hfl_z, lit_sub 2 1]
  have hγ3 : Thm env Γ (stγ st3 =ₒ S (pair (lit 1) (stγ st2))) := by
    rw [hst3_d]; orw_ [stγ_extSt, hfl_s', lit_sub 2 1]
  have hγ4 : Thm env Γ (stγ st4 =ₒ S (pair (lit 1) (stγ st3))) := by
    rw [hst4_d]; orw_ [stγ_extSt, flevelT_nat', lit_sub 2 1]
  have hγ4_v : Thm env Γ (stγ st4 =ₒ S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) γ)))))))) := by
    orw_ [hγ4, hγ3, hγ2, hγ1_v]
  obtain ⟨k1, hk1⟩ : ∃ t, t = liftListT (lit 1) zero σk := ⟨_, rfl⟩
  have hk1T : Tm env Γ k1 := by rw [hk1]; otype
  have hK2_v : Thm env Γ (stK st2 =ₒ S (pair (bvarE zero) (S (pair (liftT (lit 1) K zero) k1)))) := by
    rw [hst2_d]; orw_ [stK_extSt, hK1_v, liftListT_cons]; rw [← hk1]; orefl
  obtain ⟨k2, hk2⟩ : ∃ t, t = liftListT (lit 1) zero k1 := ⟨_, rfl⟩
  have hk2T : Tm env Γ k2 := by rw [hk2]; otype
  have hK3_v : Thm env Γ (stK st3 =ₒ S (pair (bvarE zero) (S (pair (bvarE (lit 1)) (S (pair (liftT (lit 2) K zero) k2)))))) := by
    rw [hst3_d]
    exact stK_extSt_of (numTTy _) hst2T (by otype) (by otype) hK2_v
      (liftListT1_cons_congr (by otype) (by otype) (by otype) (by otype) lift1_bvar0
        (liftListT1_cons_congr (by otype) (by otype) hk1T hk2T (lift1_lift1_zero hK) (by rw [hk2]; exact Thm.refl (by otype))))
  obtain ⟨k3, hk3⟩ : ∃ t, t = liftListT (lit 1) zero k2 := ⟨_, rfl⟩
  have hk3T : Tm env Γ k3 := by rw [hk3]; otype
  have hK4_v : Thm env Γ (stK st4 =ₒ S (pair (bvarE zero) (S (pair (bvarE (lit 1)) (S (pair (bvarE (lit 2)) (S (pair (liftT (lit 3) K zero) k3)))))))) := by
    rw [hst4_d]
    exact stK_extSt_of (numTTy _) hst3T (by otype) (by otype) hK3_v
      (liftListT1_cons_congr (by otype) (by otype) (by otype) (by otype) lift1_bvar0
        (liftListT1_cons_congr (by otype) (by otype) (by otype) (by otype) lift1_bvar1
          (liftListT1_cons_congr (by otype) (by otype) hk2T hk3T (lift1_lift2_zero hK) (by rw [hk3]; exact Thm.refl (by otype)))))
  have hV4_v : Thm env Γ (stV st4 =ₒ S (pair param0Code (S (pair param0Code (S (pair param0Code (S (pair V σv)))))))) := by
    have hV2 : Thm env Γ (stV st2 =ₒ S (pair param0Code (stV st1))) := by rw [hst2_d]; exact stV_extSt (by otype) (by otype)
    have hV3 : Thm env Γ (stV st3 =ₒ S (pair param0Code (stV st2))) := by rw [hst3_d]; exact stV_extSt (by otype) hst2T
    rw [hst4_d]; orw_ [stV_extSt, hV3, hV2, hV1_v]
  let recApp := appE (appE (appE (appE (recConstT u) (bvarE (lit 3))) (bvarE (lit 2))) (bvarE (lit 1))) (bvarE zero)
  let core := appE (appE (bvarE (lit 1)) (bvarE zero)) recApp
  have hbody_eq : Thm env Γ (body =ₒ lamE (numT (encExpr zeroTy)) (lamE (numT (encExpr succTy)) (lamE (numT (encExpr nat)) core))) := by
    dsimp only [body, core, recApp]; unfold lamE appE tagT
    orw_ [numT_enc_app (.bvar 1) (.bvar 0), numT_bvar_eq 3, numT_bvar_eq 2, numT_bvar_eq 1, numT_bvar_eq 0]
  have hfl_b1 : Thm env Γ (flevelT (bvarE (lit 1)) (stγ st4) =ₒ lit 1) := by
    unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ4_v, flevelT_bvar0, nthLvlT_1]
  have hfl_b0 : Thm env Γ (flevelT (bvarE zero) (stγ st4) =ₒ lit 1) := by
    unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ4_v, flevelT_bvar0, nthLvlT_zero_cons]
  have hkr_b1 : Thm env Γ (krT (bvarE (lit 1)) st4 =ₒ bvarE (lit 1)) :=
    krT_bvar_of1 (litTy 1) hst4T (by otype) (by orw_ [hγ4_v, nthLvlT_1]) (by orw_ [hK4_v, nthBvarT_1])
  have hkr_b0 : Thm env Γ (krT (bvarE zero) st4 =ₒ bvarE zero) :=
    krT_bvar_of1 Obj.zeroTy hst4T (by otype) (by orw_ [hγ4_v, nthLvlT_zero_cons]) (by orw_ [hK4_v, nthBvarT_zero_cons])
  have hfl_c : Thm env Γ (flevelT core (stγ st4) =ₒ lit 1) := by
    dsimp only [core]; unfold appE tagT; orw_ [flevelT_app, flevelT_app, hfl_b1]
  have hfl_b3 : Thm env Γ (flevelT (lamE (numT (encExpr nat)) core) (stγ st3) =ₒ lit 1) := by
    unfold lamE tagT; orw_ [flevelT_lam, flevelT_nat', lit_sub 2 1, ← hγ4, hfl_c]
  have hfl_b2 : Thm env Γ (flevelT (lamE (numT (encExpr succTy)) (lamE (numT (encExpr nat)) core)) (stγ st2) =ₒ lit 1) := by
    unfold lamE tagT at hfl_b3 ⊢; orw_ [flevelT_lam, hfl_s', lit_sub 2 1, ← hγ3, hfl_b3]
  have hfl_b : Thm env Γ (flevelT body (stγ st1) =ₒ lit 1) := by
    orw_ [hbody_eq]; unfold lamE tagT at hfl_b2 ⊢; orw_ [flevelT_lam, hfl_z, lit_sub 2 1, ← hγ2, hfl_b2]
  have hkr_rec : Thm env Γ (krT recApp st4 =ₒ
      appE (appE (appE (appE (recConstT V) (liftT (lit 3) K zero)) (bvarE (lit 2))) (bvarE (lit 1))) (bvarE zero)) := by
    refine krT_recApp4 hu hst4T (litTy 3) (litTy 2) (litTy 1) (by otype) (by otype) hV (by otype) hu2 ?_ ?_ ?_ ?_ ?_ hfl_b1 hkr_b1 hfl_b0 hkr_b0
    · unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ4_v, flevelT_bvar0, nthLvlT_3]
    · exact krT_bvar_of2 (litTy 3) hst4T (by otype) (by orw_ [hγ4_v, nthLvlT_3]) (by orw_ [hK4_v, nthBvarT_3])
    · exact krLevelT_bvar_of2 (litTy 3) hst4T hV (by orw_ [hγ4_v, nthLvlT_3]) (by orw_ [hV4_v, nthExprT_3])
    · unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ4_v, flevelT_bvar0, nthLvlT_2]
    · exact krT_bvar_of1 (litTy 2) hst4T (by otype) (by orw_ [hγ4_v, nthLvlT_2]) (by orw_ [hK4_v, nthBvarT_2])
  have hkr_b10 : Thm env Γ (krT (appE (bvarE (lit 1)) (bvarE zero)) st4 =ₒ appE (bvarE (lit 1)) (bvarE zero)) := by
    orw_ [krT_app_ne4 (hne := (mod7_bvar_ne4 (litTy 1))), hfl_b1, hfl_b0, lit_sub 2 1, hkr_b1, hkr_b0]
    rw [show lit 1 = S zero from rfl]
    orw_ [ifzT_succ, ifzT_succ]
  have hfl_rec : Thm env Γ (flevelT recApp (stγ st4) =ₒ lit 1) :=
    flevelT_app_of (by otype) (by otype) (by otype) (litTy 1)
      (flevelT_app_of (by otype) (by otype) (by otype) (litTy 1)
        (flevelT_app_of (by otype) (by otype) (by otype) (litTy 1)
          (flevelT_app_of (by otype) (by otype) (by otype) (litTy 1)
            (flevelT_recConstT_u2 hu (by otype) hu2))))
  have hkr_c : Thm env Γ (krT core st4 =ₒ
      appE (appE (bvarE (lit 1)) (bvarE zero))
        (appE (appE (appE (appE (recConstT V) (liftT (lit 3) K zero)) (bvarE (lit 2))) (bvarE (lit 1))) (bvarE zero))) := by
    dsimp only [core]
    have hfl_10 : Thm env Γ (flevelT (appE (bvarE (lit 1)) (bvarE zero)) (stγ st4) =ₒ lit 1) := by
      unfold appE tagT; orw_ [flevelT_app, hfl_b1]
    have hne10 := mod7_app_ne4 (env := env) (Γ := Γ) (bvarETy (litTy 1)) (bvarETy Obj.zeroTy)
    exact krT_app_of11_ne4 (by otype) (by otype) hst4T (by otype) (by otype) hne10 hfl_10 hfl_rec hkr_b10 hkr_rec
  have hkr_b3 : Thm env Γ (krT (lamE (numT (encExpr nat)) core) st3 =ₒ
      lamE (numT (encExpr nat)) (appE (appE (bvarE (lit 1)) (bvarE zero))
        (appE (appE (appE (appE (recConstT V) (liftT (lit 3) K zero)) (bvarE (lit 2))) (bvarE (lit 1))) (bvarE zero)))) :=
    krT_lam_of21 (numTTy _) (by otype) hst3T hst4T (numTTy _) (by otype) hst4_d (flevelT_nat' (by otype)) hγ4 hfl_c (krT_nat' hst3T) hkr_c
  have hkr_b2 : Thm env Γ (krT (lamE (numT (encExpr succTy)) (lamE (numT (encExpr nat)) core)) st2 =ₒ
      lamE (krSuccTyT K) (lamE (numT (encExpr nat)) (appE (appE (bvarE (lit 1)) (bvarE zero))
        (appE (appE (appE (appE (recConstT V) (liftT (lit 3) K zero)) (bvarE (lit 2))) (bvarE (lit 1))) (bvarE zero))))) :=
    krT_lam_of21 (numTTy _) (by otype) hst2T hst3T (krSuccTyTTy hK) (by otype) hst3_d hfl_s' hγ3 hfl_b3 hkr_s' hkr_b3
  have hkr_b : Thm env Γ (krT body st1 =ₒ krIotaSuccRhsBodyT K V) := by
    have hrcT : Tm env Γ (recConstT u) := by otype
    have hst1T : Tm env Γ st1 := by otype
    have hbodyT : Tm env Γ body := by
      dsimp only [body]; repeat' first | exact hrcT | exact numTTy _ | refine tag7Ty ?_ | refine pairTy' ?_ ?_
    have hcoreT : Tm env Γ core := by
      dsimp only [core, recApp]; repeat' first | refine appETy ?_ ?_ | exact hrcT | exact bvarETy (litTy _) | exact bvarETy Obj.zeroTy
    have hlam2T : Tm env Γ (lamE (numT (encExpr succTy)) (lamE (numT (encExpr nat)) core)) :=
      lamETy (numTTy _) (lamETy (numTTy _) hcoreT)
    have hlam1T : Tm env Γ (lamE (numT (encExpr zeroTy)) (lamE (numT (encExpr succTy)) (lamE (numT (encExpr nat)) core))) :=
      lamETy (numTTy _) hlam2T
    have hrhsT : Tm env Γ (krIotaSuccRhsBodyT K V) := by otype
    unfold krIotaSuccRhsBodyT at hrhsT ⊢
    have h0 := krT_lam_of21 (numTTy _) hlam2T hst1T hst2T (krZeroTyTTy hK) (by otype) hst2_d hfl_z hγ2 hfl_b2 hkr_z hkr_b2
    exact Thm.trans (krTTy hbodyT hst1T) (krTTy hlam1T hst1T) hrhsT
      (krT_congr_e hbodyT hlam1T hst1T hbody_eq) h0
  exact ⟨hfl_b, hkr_b⟩

/-! #### `instL1T` and `instT` substitution laws for the 4 parametric `krIota*BodyT` templates -/

private theorem instL1T_nat {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1T (numT (encExpr nat)) v =ₒ numT (encExpr nat)) :=
  instL1T_of_wf (e := nat) (by simp [nat, ExprLevelsWF]) hv

private theorem instL1T_zero_expr {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1T (numT (encExpr Incomplete.zero)) v =ₒ numT (encExpr Incomplete.zero)) :=
  instL1T_of_wf (e := Incomplete.zero) (by simp [Incomplete.zero, ExprLevelsWF]) hv

private theorem instL1T_succ_expr {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1T (numT (encExpr Incomplete.succ)) v =ₒ numT (encExpr Incomplete.succ)) :=
  instL1T_of_wf (e := Incomplete.succ) (by simp [Incomplete.succ, ExprLevelsWF]) hv

private theorem instL1T_krZeroTyT_b0 {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1T (krZeroTyT (bvarE zero)) v =ₒ krZeroTyT (bvarE zero)) := by
  unfold krZeroTyT; orw_ [instL1T_app, instL1T_bvar, instL1T_zero_expr hv]

private theorem instT_appE {f a x k : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (appE f a) x k =ₒ appE (instT f x k) (instT a x k)) := by
  unfold appE tagT; exact instT_app hf ha hx hk

private theorem instT_piE {D B x k : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (piE D B) x k =ₒ piE (instT D x k) (instT B x (S k))) := by
  unfold piE tagT; exact instT_forallE hD hB hx hk

private theorem instT_lamE {D b x k : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (lamE D b) x k =ₒ lamE (instT D x k) (instT b x (S k))) := by
  unfold lamE tagT; exact instT_lam hD hb hx hk

private theorem snd_div7_lam {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) :
    Thm env Γ (snd (div 7 (tagT 7 4 (pair D b))) =ₒ b) := by
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide))
  orw_ [hd, snd_pair hD hb]

private theorem krT_congr_krRzT {e1 s1 e2 s2 : VExpr}
    (he1 : Tm env Γ e1) (hs1 : Tm env Γ s1) (he2 : Tm env Γ e2) (hs2 : Tm env Γ s2)
    (h : Thm env Γ (krRzT e1 s1 =ₒ krRzT e2 s2)) :
    Thm env Γ (krT e1 s1 =ₒ krT e2 s2) := by
  unfold krT; orw_ [h]

private theorem instL1T_krSuccTyT_b0 {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1T (krSuccTyT (bvarE zero)) v =ₒ krSuccTyT (bvarE zero)) := by
  unfold krSuccTyT
  orw_ [instL1T_pi, instL1T_nat hv, instL1T_pi, instL1T_app, instL1T_liftT, instL1T_bvar,
    instL1T_app, instL1T_liftT, instL1T_app, instL1T_succ_expr hv, instL1T_bvar, instL1T_bvar]

private theorem instT_krZeroTyT_b0 {K : VExpr} (hK : Tm env Γ K) :
    Thm env Γ (instT (krZeroTyT (bvarE zero)) K zero =ₒ krZeroTyT K) := by
  unfold krZeroTyT
  orw_ [instT_appE, instT_bvarE_eq hK Obj.zeroTy,
    liftT_zero_n hK Obj.zeroTy, instT_closed_expr Incomplete.zero 0 closed_zero' hK Obj.zeroTy (zero_le Obj.zeroTy)]

private theorem instT_krSuccTyT_b0 {K : VExpr} (hK : Tm env Γ K) :
    Thm env Γ (instT (krSuccTyT (bvarE zero)) K (lit 1) =ₒ krSuccTyT K) := by
  unfold krSuccTyT
  have hb02 : Thm env Γ (liftT (lit 2) (bvarE zero) zero =ₒ bvarE (lit 2)) := by
    orw_ [liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
  have hb03 : Thm env Γ (liftT (lit 3) (bvarE zero) zero =ₒ bvarE (lit 3)) := by
    orw_ [liftT_bvarE_ge (litTy 3) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 3)]
  have hp1 := instT_piE (by otype : Tm env Γ (numT (encExpr nat)))
    (by otype : Tm env Γ (piE (appE (bvarE (lit 2)) (bvarE zero)) (appE (bvarE (lit 3)) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1)))))) hK (litTy 1)
  rw [show S (lit 1) = lit 2 from rfl] at hp1
  have hp2 := instT_piE (by otype : Tm env Γ (appE (bvarE (lit 2)) (bvarE zero)))
    (by otype : Tm env Γ (appE (bvarE (lit 3)) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))))) hK (litTy 2)
  rw [show S (lit 2) = lit 3 from rfl] at hp2
  orw_ [hb02, hb03, hp1, instT_closed_expr nat 0 closed_nat' hK (litTy 1) (zero_le (litTy 1)),
    hp2, instT_appE (by otype) (by otype) hK (litTy 2), instT_bvarE_eq hK (litTy 2),
    instT_bvarE_lt Obj.zeroTy hK (litTy 2) (lit_lt (by decide : 0 < 2)),
    instT_appE (by otype) (by otype) hK (litTy 3), instT_bvarE_eq hK (litTy 3),
    instT_appE (by otype) (by otype) hK (litTy 3),
    instT_closed_expr Incomplete.succ 0 closed_succ' hK (litTy 3) (zero_le (litTy 3)),
    instT_bvarE_lt (litTy 1) hK (litTy 3) (lit_lt (by decide : 1 < 3))]


/-! #### Exact `krT`, `instL1T`, and `appE` equations for Case-4 base constants & types -/

theorem krZeroTyT_bvar0 :
    Thm env Γ (krZeroTyT (bvarE zero) =ₒ numT (encExpr zeroTy)) := by
  unfold krZeroTyT zeroTy appE tagT
  orw_ [numT_enc_app (.bvar 0) Incomplete.zero, numT_bvar_eq 0]

theorem krSuccTyT_bvar0 :
    Thm env Γ (krSuccTyT (bvarE zero) =ₒ numT (encExpr succTy)) := by
  unfold krSuccTyT succTy
  have hb02 : Thm env Γ (liftT (lit 2) (bvarE zero) zero =ₒ bvarE (lit 2)) := by
    orw_ [liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
  have hb03 : Thm env Γ (liftT (lit 3) (bvarE zero) zero =ₒ bvarE (lit 3)) := by
    orw_ [liftT_bvarE_ge (litTy 3) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 3)]
  orw_ [hb02, hb03]
  unfold piE appE tagT
  orw_ [numT_enc_forallE nat _, numT_enc_forallE (.app (.bvar 2) (.bvar 0)) _,
    numT_enc_app (.bvar 2) (.bvar 0), numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1)),
    numT_enc_app Incomplete.succ (.bvar 1),
    numT_bvar_eq 3, numT_bvar_eq 2, numT_bvar_eq 1, numT_bvar_eq 0]

theorem krT_motiveTyT_u2 {u st : VExpr} (hu : Tm env Γ u) (hst : Tm env Γ st)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (krT (motiveTyT u) st =ₒ motiveTyT param0Code) := by
  have hne31 : Thm env Γ (zero <ₒ eqzT (lit 3) (lit 1)) := eqzT_pos_of_ne (litTy 3) (litTy 1) (lit_ne (by decide))
  unfold motiveTyT
  have hp := krT_pi (by otype : Tm env Γ (numT (encExpr nat))) (sortETy hu) hst
  unfold piE sortE at hp
  orw_ [hp, flevelT_sort, hu2, lit_sub 2 1, add_lit 1 2]
  rw [show lit 3 = S (lit 2) from rfl]
  orw_ [ifzT_succ]
  rw [show S (lit 2) = lit 3 from rfl]
  orw_ [ifzT_of_pos (hpos := hne31), flevelT_nat', lit_sub 2 1]
  rw [show lit 1 = S zero from rfl]
  orw_ [ifzT_succ, krT_nat' hst]
  have hs := krT_sort hu (extStTy (by otype : Tm env Γ (numT (encExpr nat))) hst)
  unfold sortE tagT at hs
  have hs' : Thm env Γ (krT (add (mul (lit 7) u) (S zero)) (extSt (numT (encExpr nat)) st) =ₒ
      ifzT (sub (levT u) (lit 1)) predTyCode (add (mul (lit 7) param0Code) (S zero))) := by
    exact hs
  orw_ [hs', hu2, lit_sub 2 1]
  rw [show lit 1 = S zero from rfl]
  orw_ [ifzT_succ]

set_option maxHeartbeats 2400000 in
theorem krT_recTyT_u2 {u st : VExpr} (hu : Tm env Γ u) (hst : Tm env Γ st)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (krT (recTyT u) st =ₒ recTyT param0Code) := by
  obtain ⟨st1, hst1_d⟩ : ∃ s, s = extSt (motiveTyT u) st := ⟨_, rfl⟩
  have hst1T : Tm env Γ st1 := by rw [hst1_d]; otype
  obtain ⟨k1, hk1⟩ : ∃ t, t = liftListT (lit 1) zero (stK st) := ⟨_, rfl⟩
  have hk1T : Tm env Γ k1 := by rw [hk1]; otype
  have hst1_eq : Thm env Γ (st1 =ₒ
      packSt (S (pair (lit 2) (stγ st)))
        (S (pair (bvarE zero) k1))
        (S (pair truePredCode (liftListT (lit 1) zero (stR st))))
        (S (pair param0Code (stV st))) (S (stSh st))) := by
    rw [hst1_d, hk1]; unfold extSt
    orw_ [flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1]
  obtain ⟨hfl_z, _, hkr_z⟩ := zeroTy_st1 (by otype : Tm env Γ (stγ st)) (bvarETy Obj.zeroTy)
    hk1T truePredCodeTy (by otype : Tm env Γ (liftListT (lit 1) zero (stR st))) param0CodeTy
    (by otype : Tm env Γ (stV st)) (STy (by otype : Tm env Γ (stSh st)))
  obtain ⟨hfl_s, _, hkr_s⟩ := succTy_st2 (by otype : Tm env Γ (stγ st)) (bvarETy Obj.zeroTy)
    hk1T truePredCodeTy (by otype : Tm env Γ (liftListT (lit 1) zero (stR st))) param0CodeTy
    (by otype : Tm env Γ (stV st)) (STy (by otype : Tm env Γ (stSh st)))
  orw_ [← hst1_eq] at hfl_z
  orw_ [← hst1_eq] at hkr_z
  orw_ [← hst1_eq] at hfl_s
  orw_ [← hst1_eq] at hkr_s
  obtain ⟨st2, hst2_d⟩ : ∃ s, s = extSt (numT (encExpr zeroTy)) st1 := ⟨_, rfl⟩
  obtain ⟨st3, hst3_d⟩ : ∃ s, s = extSt (numT (encExpr succTy)) st2 := ⟨_, rfl⟩
  obtain ⟨st4, hst4_d⟩ : ∃ s, s = extSt (numT (encExpr nat)) st3 := ⟨_, rfl⟩
  have hst2T : Tm env Γ st2 := by rw [hst2_d]; otype
  have hst3T : Tm env Γ st3 := by rw [hst3_d]; otype
  have hst4T : Tm env Γ st4 := by rw [hst4_d]; otype
  have hfl_s' : Thm env Γ (flevelT (numT (encExpr succTy)) (stγ st2) =ₒ lit 2) := by rw [hst2_d]; exact hfl_s
  have hkr_s' : Thm env Γ (krT (numT (encExpr succTy)) st2 =ₒ krSuccTyT (bvarE zero)) := by rw [hst2_d]; exact hkr_s
  have hγ1 : Thm env Γ (stγ st1 =ₒ S (pair (lit 2) (stγ st))) := by
    rw [hst1_d]; orw_ [stγ_extSt, flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1]
  have hγ2 : Thm env Γ (stγ st2 =ₒ S (pair (lit 1) (stγ st1))) := by
    rw [hst2_d]; orw_ [stγ_extSt, hfl_z, lit_sub 2 1]
  have hγ3 : Thm env Γ (stγ st3 =ₒ S (pair (lit 1) (stγ st2))) := by
    rw [hst3_d]; orw_ [stγ_extSt, hfl_s', lit_sub 2 1]
  have hγ4 : Thm env Γ (stγ st4 =ₒ S (pair (lit 1) (stγ st3))) := by
    rw [hst4_d]; orw_ [stγ_extSt, flevelT_nat', lit_sub 2 1]
  have hγ4_v : Thm env Γ (stγ st4 =ₒ S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) (stγ st))))))))) := by
    orw_ [hγ4, hγ3, hγ2, hγ1]
  have hK1_v : Thm env Γ (stK st1 =ₒ S (pair (bvarE zero) k1)) := by
    rw [hst1_d, hk1]; exact stK_extSt (by otype) hst
  obtain ⟨k2, hk2⟩ : ∃ t, t = liftListT (lit 1) zero k1 := ⟨_, rfl⟩
  have hk2T : Tm env Γ k2 := by rw [hk2]; otype
  have hK2_v : Thm env Γ (stK st2 =ₒ S (pair (bvarE zero) (S (pair (bvarE (lit 1)) k2)))) := by
    rw [hst2_d]
    exact stK_extSt_of (numTTy _) hst1T (by otype) (by otype) hK1_v
      (liftListT1_cons_congr (by otype) (by otype) hk1T hk2T lift1_bvar0 (by rw [hk2]; exact Thm.refl (by otype)))
  obtain ⟨k3, hk3⟩ : ∃ t, t = liftListT (lit 1) zero k2 := ⟨_, rfl⟩
  have hk3T : Tm env Γ k3 := by rw [hk3]; otype
  have hK3_v : Thm env Γ (stK st3 =ₒ S (pair (bvarE zero) (S (pair (bvarE (lit 1)) (S (pair (bvarE (lit 2)) k3)))))) := by
    rw [hst3_d]
    exact stK_extSt_of (numTTy _) hst2T (by otype) (by otype) hK2_v
      (liftListT1_cons_congr (by otype) (by otype) (by otype) (by otype) lift1_bvar0
        (liftListT1_cons_congr (by otype) (by otype) hk2T hk3T lift1_bvar1 (by rw [hk3]; exact Thm.refl (by otype))))
  obtain ⟨k4, hk4⟩ : ∃ t, t = liftListT (lit 1) zero k3 := ⟨_, rfl⟩
  have hk4T : Tm env Γ k4 := by rw [hk4]; otype
  have hK4_v : Thm env Γ (stK st4 =ₒ S (pair (bvarE zero) (S (pair (bvarE (lit 1)) (S (pair (bvarE (lit 2)) (S (pair (bvarE (lit 3)) k4)))))))) := by
    rw [hst4_d]
    exact stK_extSt_of (numTTy _) hst3T (by otype) (by otype) hK3_v
      (liftListT1_cons_congr (by otype) (by otype) (by otype) (by otype) lift1_bvar0
        (liftListT1_cons_congr (by otype) (by otype) (by otype) (by otype) lift1_bvar1
          (liftListT1_cons_congr (by otype) (by otype) hk3T hk4T lift1_bvar2 (by rw [hk4]; exact Thm.refl (by otype)))))
  have hbody4_eq : Thm env Γ (numT (encExpr (.app (.bvar 3) (.bvar 0))) =ₒ appE (bvarE (lit 3)) (bvarE zero)) := by
    unfold appE tagT; orw_ [numT_enc_app (.bvar 3) (.bvar 0), numT_bvar_eq 3, numT_bvar_eq 0]
  have hfl_b3 : Thm env Γ (flevelT (bvarE (lit 3)) (stγ st4) =ₒ lit 2) := by
    unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ4_v, flevelT_bvar0, nthLvlT_3]
  have hfl_b0 : Thm env Γ (flevelT (bvarE zero) (stγ st4) =ₒ lit 1) := by
    unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ4_v, flevelT_bvar0, nthLvlT_zero_cons]
  have hfl_4 : Thm env Γ (flevelT (numT (encExpr (.app (.bvar 3) (.bvar 0)))) (stγ st4) =ₒ lit 2) := by
    orw_ [hbody4_eq]; unfold appE tagT; orw_ [flevelT_app, hfl_b3]
  have hkr_4 : Thm env Γ (krT (numT (encExpr (.app (.bvar 3) (.bvar 0)))) st4 =ₒ numT (encExpr (.app (.bvar 3) (.bvar 0)))) := by
    have hkr_b3 : Thm env Γ (krT (bvarE (lit 3)) st4 =ₒ bvarE (lit 3)) :=
      krT_bvar_of2 (litTy 3) hst4T (by otype) (by orw_ [hγ4_v, nthLvlT_3]) (by orw_ [hK4_v, nthBvarT_3])
    have hkr_b0 : Thm env Γ (krT (bvarE zero) st4 =ₒ bvarE zero) :=
      krT_bvar_of1 Obj.zeroTy hst4T (by otype) (by orw_ [hγ4_v, nthLvlT_zero_cons]) (by orw_ [hK4_v, nthBvarT_zero_cons])
    orw_ [hbody4_eq, krT_app_ne4 (hne := (mod7_bvar_ne4 (litTy 3))), hfl_b3, hfl_b0, lit_sub 2 1, hkr_b3, hkr_b0]
    rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]
    orw_ [ifzT_succ, ifzT_succ]
  unfold recTyT
  have hfl_3 : Thm env Γ (flevelT (piE (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0))))) (stγ st3) =ₒ lit 2) := by
    unfold piE tagT; orw_ [flevelT_forallE, flevelT_nat', lit_sub 2 1, ← hγ4, hfl_4]
  have hfl_2 : Thm env Γ (flevelT (piE (numT (encExpr succTy)) (piE (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))) (stγ st2) =ₒ lit 2) := by
    unfold piE tagT at hfl_3 ⊢; orw_ [flevelT_forallE, hfl_s', lit_sub 2 1, ← hγ3, hfl_3]
  have hfl_1 : Thm env Γ (flevelT (piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy)) (piE (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0))))))) (stγ st1) =ₒ lit 2) := by
    unfold piE tagT at hfl_2 ⊢; orw_ [flevelT_forallE, hfl_z, lit_sub 2 1, ← hγ2, hfl_2]
  have hkr_3 := krT_pi_of22 (numTTy _) (numTTy _) hst3T hst4T (numTTy _) (numTTy _) hst4_d (flevelT_nat' (by otype)) hγ4 hfl_4 (krT_nat' hst3T) hkr_4
  have hkr_2 := krT_pi_of22 (numTTy _) (by otype) hst2T hst3T (numTTy _) (by otype) hst3_d hfl_s' hγ3 hfl_3
    (Thm.trans (by otype) (by otype) (numTTy _) hkr_s' krSuccTyT_bvar0) hkr_3
  have hkr_1 := krT_pi_of22 (numTTy _) (by otype) hst1T hst2T (numTTy _) (by otype) hst2_d hfl_z hγ2 hfl_2
    (Thm.trans (by otype) (by otype) (numTTy _) hkr_z krZeroTyT_bvar0) hkr_2
  exact krT_pi_of32 (by otype) (by otype) hst hst1T (by otype) (by otype) hst1_d
    (flevelT_motiveTyT_u2 hu (by otype) hu2) hγ1 hfl_1 (krT_motiveTyT_u2 hu hst hu2) hkr_1

set_option maxHeartbeats 4800000 in
theorem krT_iotaZeroTyT_u2 {u st : VExpr} (hu : Tm env Γ u) (hst : Tm env Γ st)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (krT (iotaZeroTyT u) st =ₒ iotaZeroTyT param0Code) := by
  obtain ⟨st1, hst1_d⟩ : ∃ s, s = extSt (motiveTyT u) st := ⟨_, rfl⟩
  have hst1T : Tm env Γ st1 := by rw [hst1_d]; otype
  obtain ⟨k1, hk1⟩ : ∃ t, t = liftListT (lit 1) zero (stK st) := ⟨_, rfl⟩
  have hk1T : Tm env Γ k1 := by rw [hk1]; otype
  have hst1_eq : Thm env Γ (st1 =ₒ
      packSt (S (pair (lit 2) (stγ st)))
        (S (pair (bvarE zero) k1))
        (S (pair truePredCode (liftListT (lit 1) zero (stR st))))
        (S (pair param0Code (stV st))) (S (stSh st))) := by
    rw [hst1_d, hk1]; unfold extSt
    orw_ [flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1]
  obtain ⟨hfl_z, _, hkr_z⟩ := zeroTy_st1 (by otype : Tm env Γ (stγ st)) (bvarETy Obj.zeroTy)
    hk1T truePredCodeTy (by otype : Tm env Γ (liftListT (lit 1) zero (stR st))) param0CodeTy
    (by otype : Tm env Γ (stV st)) (STy (by otype : Tm env Γ (stSh st)))
  obtain ⟨hfl_s, _, hkr_s⟩ := succTy_st2 (by otype : Tm env Γ (stγ st)) (bvarETy Obj.zeroTy)
    hk1T truePredCodeTy (by otype : Tm env Γ (liftListT (lit 1) zero (stR st))) param0CodeTy
    (by otype : Tm env Γ (stV st)) (STy (by otype : Tm env Γ (stSh st)))
  orw_ [← hst1_eq] at hfl_z
  orw_ [← hst1_eq] at hkr_z
  orw_ [← hst1_eq] at hfl_s
  orw_ [← hst1_eq] at hkr_s
  obtain ⟨st2, hst2_d⟩ : ∃ s, s = extSt (numT (encExpr zeroTy)) st1 := ⟨_, rfl⟩
  obtain ⟨st3, hst3_d⟩ : ∃ s, s = extSt (numT (encExpr succTy)) st2 := ⟨_, rfl⟩
  have hst2T : Tm env Γ st2 := by rw [hst2_d]; otype
  have hst3T : Tm env Γ st3 := by rw [hst3_d]; otype
  have hfl_s' : Thm env Γ (flevelT (numT (encExpr succTy)) (stγ st2) =ₒ lit 2) := by rw [hst2_d]; exact hfl_s
  have hkr_s' : Thm env Γ (krT (numT (encExpr succTy)) st2 =ₒ krSuccTyT (bvarE zero)) := by rw [hst2_d]; exact hkr_s
  have hγ1 : Thm env Γ (stγ st1 =ₒ S (pair (lit 2) (stγ st))) := by
    rw [hst1_d]; orw_ [stγ_extSt, flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1]
  have hγ2 : Thm env Γ (stγ st2 =ₒ S (pair (lit 1) (stγ st1))) := by
    rw [hst2_d]; orw_ [stγ_extSt, hfl_z, lit_sub 2 1]
  have hγ3 : Thm env Γ (stγ st3 =ₒ S (pair (lit 1) (stγ st2))) := by
    rw [hst3_d]; orw_ [stγ_extSt, hfl_s', lit_sub 2 1]
  have hγ3_v : Thm env Γ (stγ st3 =ₒ S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) (stγ st))))))) := by
    orw_ [hγ3, hγ2, hγ1]
  have hK1_v : Thm env Γ (stK st1 =ₒ S (pair (bvarE zero) k1)) := by
    rw [hst1_d, hk1]; exact stK_extSt (by otype) hst
  obtain ⟨k2, hk2⟩ : ∃ t, t = liftListT (lit 1) zero k1 := ⟨_, rfl⟩
  have hk2T : Tm env Γ k2 := by rw [hk2]; otype
  have hK2_v : Thm env Γ (stK st2 =ₒ S (pair (bvarE zero) (S (pair (bvarE (lit 1)) k2)))) := by
    rw [hst2_d]
    exact stK_extSt_of (numTTy _) hst1T (by otype) (by otype) hK1_v
      (liftListT1_cons_congr (by otype) (by otype) hk1T hk2T lift1_bvar0 (by rw [hk2]; exact Thm.refl (by otype)))
  obtain ⟨k3, hk3⟩ : ∃ t, t = liftListT (lit 1) zero k2 := ⟨_, rfl⟩
  have hk3T : Tm env Γ k3 := by rw [hk3]; otype
  have hK3_v : Thm env Γ (stK st3 =ₒ S (pair (bvarE zero) (S (pair (bvarE (lit 1)) (S (pair (bvarE (lit 2)) k3)))))) := by
    rw [hst3_d]
    exact stK_extSt_of (numTTy _) hst2T (by otype) (by otype) hK2_v
      (liftListT1_cons_congr (by otype) (by otype) (by otype) (by otype) lift1_bvar0
        (liftListT1_cons_congr (by otype) (by otype) hk2T hk3T lift1_bvar1 (by rw [hk3]; exact Thm.refl (by otype))))
  have hbody3_eq : Thm env Γ (numT (encExpr (.app (.bvar 2) Incomplete.zero)) =ₒ appE (bvarE (lit 2)) (numT (encExpr Incomplete.zero))) := by
    unfold appE tagT; orw_ [numT_enc_app (.bvar 2) Incomplete.zero, numT_bvar_eq 2]
  have hfl_b2 : Thm env Γ (flevelT (bvarE (lit 2)) (stγ st3) =ₒ lit 2) := by
    unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ3_v, flevelT_bvar0, nthLvlT_2]
  have hfl_3 : Thm env Γ (flevelT (numT (encExpr (.app (.bvar 2) Incomplete.zero))) (stγ st3) =ₒ lit 2) := by
    orw_ [hbody3_eq]; unfold appE tagT; orw_ [flevelT_app, hfl_b2]
  have hkr_3 : Thm env Γ (krT (numT (encExpr (.app (.bvar 2) Incomplete.zero))) st3 =ₒ numT (encExpr (.app (.bvar 2) Incomplete.zero))) := by
    have hkr_b2 : Thm env Γ (krT (bvarE (lit 2)) st3 =ₒ bvarE (lit 2)) :=
      krT_bvar_of2 (litTy 2) hst3T (by otype) (by orw_ [hγ3_v, nthLvlT_2]) (by orw_ [hK3_v, nthBvarT_2])
    orw_ [hbody3_eq, krT_app_ne4 (hne := (mod7_bvar_ne4 (litTy 2))),
      hfl_b2, flevelT_zero', lit_sub 2 1, hkr_b2, krT_zero' hst3T]
    rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]
    orw_ [ifzT_succ, ifzT_succ]
  have hne21 : Thm env Γ (zero <ₒ eqzT (lit 2) (lit 1)) := eqzT_pos_of_ne (litTy 2) (litTy 1) (lit_ne (by decide))
  unfold iotaZeroTyT
  have hfl_2 : Thm env Γ (flevelT (piE (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero)))) (stγ st2) =ₒ lit 2) := by
    unfold piE tagT; orw_ [flevelT_forallE, hfl_s', lit_sub 2 1, ← hγ3, hfl_3]
  have hfl_1 : Thm env Γ (flevelT (piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))) (stγ st1) =ₒ lit 2) := by
    unfold piE tagT at hfl_2 ⊢; orw_ [flevelT_forallE, hfl_z, lit_sub 2 1, ← hγ2, hfl_2]
  have hp1 := krT_pi (by otype : Tm env Γ (motiveTyT u)) (by otype : Tm env Γ (piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero)))))) hst
  have hp2 := krT_pi (by otype : Tm env Γ (numT (encExpr zeroTy))) (by otype : Tm env Γ (piE (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))) hst1T
  have hp3 := krT_pi (by otype : Tm env Γ (numT (encExpr succTy))) (by otype : Tm env Γ (numT (encExpr (.app (.bvar 2) Incomplete.zero)))) hst2T
  unfold piE at hp1 hp2 hp3 hfl_1 hfl_2
  orw_ [hp1, flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1, ← hγ1, hfl_1]
  rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ]
  rw [show S (lit 1) = lit 2 from rfl]; orw_ [ifzT_of_pos (hpos := hne21)]
  rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ, krT_motiveTyT_u2 hu hst hu2]
  rw [← hst1_d]
  orw_ [hp2, hfl_z, lit_sub 2 1, ← hγ2, hfl_2]
  rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ]
  rw [show S (lit 1) = lit 2 from rfl]; orw_ [ifzT_of_pos (hpos := hne21)]
  rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, hkr_z, krZeroTyT_bvar0]
  rw [← hst2_d]
  orw_ [hp3, hfl_s', lit_sub 2 1, ← hγ3, hfl_3]
  rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ]
  rw [show S (lit 1) = lit 2 from rfl]; orw_ [ifzT_of_pos (hpos := hne21)]
  rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, hkr_s', krSuccTyT_bvar0]
  rw [← hst3_d]; orw_ [hkr_3]

theorem instL1T_iotaZeroTyT_param0 {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1T (iotaZeroTyT param0Code) v =ₒ iotaZeroTyT v) := by
  have h0 : ExprLevelsWF zeroTy := by simp [zeroTy, Incomplete.zero, ExprLevelsWF]
  have hs : ExprLevelsWF succTy := by simp [succTy, nat, Incomplete.succ, ExprLevelsWF]
  have hb : ExprLevelsWF (.app (.bvar 2) Incomplete.zero) := by simp [Incomplete.zero, ExprLevelsWF]
  unfold iotaZeroTyT
  orw_ [instL1T_pi_tag, instL1T_motiveTyT_param0 hv, instL1T_pi_tag, instL1T_of_wf h0 hv,
    instL1T_pi_tag, instL1T_of_wf hs hv, instL1T_of_wf hb hv]

set_option maxHeartbeats 2400000 in
theorem krT_iotaSuccTyT_u2 {u st : VExpr} (hu : Tm env Γ u) (hst : Tm env Γ st)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (krT (iotaSuccTyT u) st =ₒ iotaSuccTyT param0Code) := by
  obtain ⟨st1, hst1_d⟩ : ∃ s, s = extSt (motiveTyT u) st := ⟨_, rfl⟩
  have hst1T : Tm env Γ st1 := by rw [hst1_d]; otype
  obtain ⟨k1, hk1⟩ : ∃ t, t = liftListT (lit 1) zero (stK st) := ⟨_, rfl⟩
  have hk1T : Tm env Γ k1 := by rw [hk1]; otype
  have hst1_eq : Thm env Γ (st1 =ₒ
      packSt (S (pair (lit 2) (stγ st)))
        (S (pair (bvarE zero) k1))
        (S (pair truePredCode (liftListT (lit 1) zero (stR st))))
        (S (pair param0Code (stV st))) (S (stSh st))) := by
    rw [hst1_d, hk1]; unfold extSt
    orw_ [flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1]
  obtain ⟨hfl_z, _, hkr_z⟩ := zeroTy_st1 (by otype : Tm env Γ (stγ st)) (bvarETy Obj.zeroTy)
    hk1T truePredCodeTy (by otype : Tm env Γ (liftListT (lit 1) zero (stR st))) param0CodeTy
    (by otype : Tm env Γ (stV st)) (STy (by otype : Tm env Γ (stSh st)))
  obtain ⟨hfl_s, _, hkr_s⟩ := succTy_st2 (by otype : Tm env Γ (stγ st)) (bvarETy Obj.zeroTy)
    hk1T truePredCodeTy (by otype : Tm env Γ (liftListT (lit 1) zero (stR st))) param0CodeTy
    (by otype : Tm env Γ (stV st)) (STy (by otype : Tm env Γ (stSh st)))
  orw_ [← hst1_eq] at hfl_z
  orw_ [← hst1_eq] at hkr_z
  orw_ [← hst1_eq] at hfl_s
  orw_ [← hst1_eq] at hkr_s
  obtain ⟨st2, hst2_d⟩ : ∃ s, s = extSt (numT (encExpr zeroTy)) st1 := ⟨_, rfl⟩
  obtain ⟨st3, hst3_d⟩ : ∃ s, s = extSt (numT (encExpr succTy)) st2 := ⟨_, rfl⟩
  obtain ⟨st4, hst4_d⟩ : ∃ s, s = extSt (numT (encExpr nat)) st3 := ⟨_, rfl⟩
  have hst2T : Tm env Γ st2 := by rw [hst2_d]; otype
  have hst3T : Tm env Γ st3 := by rw [hst3_d]; otype
  have hst4T : Tm env Γ st4 := by rw [hst4_d]; otype
  have hfl_s' : Thm env Γ (flevelT (numT (encExpr succTy)) (stγ st2) =ₒ lit 2) := by rw [hst2_d]; exact hfl_s
  have hkr_s' : Thm env Γ (krT (numT (encExpr succTy)) st2 =ₒ krSuccTyT (bvarE zero)) := by rw [hst2_d]; exact hkr_s
  have hγ1 : Thm env Γ (stγ st1 =ₒ S (pair (lit 2) (stγ st))) := by
    rw [hst1_d]; orw_ [stγ_extSt, flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1]
  have hγ2 : Thm env Γ (stγ st2 =ₒ S (pair (lit 1) (stγ st1))) := by
    rw [hst2_d]; orw_ [stγ_extSt, hfl_z, lit_sub 2 1]
  have hγ3 : Thm env Γ (stγ st3 =ₒ S (pair (lit 1) (stγ st2))) := by
    rw [hst3_d]; orw_ [stγ_extSt, hfl_s', lit_sub 2 1]
  have hγ4 : Thm env Γ (stγ st4 =ₒ S (pair (lit 1) (stγ st3))) := by
    rw [hst4_d]; orw_ [stγ_extSt, flevelT_nat', lit_sub 2 1]
  have hγ4_v : Thm env Γ (stγ st4 =ₒ S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) (stγ st))))))))) := by
    orw_ [hγ4, hγ3, hγ2, hγ1]
  have hK1_v : Thm env Γ (stK st1 =ₒ S (pair (bvarE zero) k1)) := by
    rw [hst1_d, hk1]; exact stK_extSt (by otype) hst
  obtain ⟨k2, hk2⟩ : ∃ t, t = liftListT (lit 1) zero k1 := ⟨_, rfl⟩
  have hk2T : Tm env Γ k2 := by rw [hk2]; otype
  have hK2_v : Thm env Γ (stK st2 =ₒ S (pair (bvarE zero) (S (pair (bvarE (lit 1)) k2)))) := by
    rw [hst2_d]
    exact stK_extSt_of (numTTy _) hst1T (by otype) (by otype) hK1_v
      (liftListT1_cons_congr (by otype) (by otype) hk1T hk2T lift1_bvar0 (by rw [hk2]; exact Thm.refl (by otype)))
  obtain ⟨k3, hk3⟩ : ∃ t, t = liftListT (lit 1) zero k2 := ⟨_, rfl⟩
  have hk3T : Tm env Γ k3 := by rw [hk3]; otype
  have hK3_v : Thm env Γ (stK st3 =ₒ S (pair (bvarE zero) (S (pair (bvarE (lit 1)) (S (pair (bvarE (lit 2)) k3)))))) := by
    rw [hst3_d]
    exact stK_extSt_of (numTTy _) hst2T (by otype) (by otype) hK2_v
      (liftListT1_cons_congr (by otype) (by otype) (by otype) (by otype) lift1_bvar0
        (liftListT1_cons_congr (by otype) (by otype) hk2T hk3T lift1_bvar1 (by rw [hk3]; exact Thm.refl (by otype))))
  obtain ⟨k4, hk4⟩ : ∃ t, t = liftListT (lit 1) zero k3 := ⟨_, rfl⟩
  have hk4T : Tm env Γ k4 := by rw [hk4]; otype
  have hK4_v : Thm env Γ (stK st4 =ₒ S (pair (bvarE zero) (S (pair (bvarE (lit 1)) (S (pair (bvarE (lit 2)) (S (pair (bvarE (lit 3)) k4)))))))) := by
    rw [hst4_d]
    exact stK_extSt_of (numTTy _) hst3T (by otype) (by otype) hK3_v
      (liftListT1_cons_congr (by otype) (by otype) (by otype) (by otype) lift1_bvar0
        (liftListT1_cons_congr (by otype) (by otype) (by otype) (by otype) lift1_bvar1
          (liftListT1_cons_congr (by otype) (by otype) hk3T hk4T lift1_bvar2 (by rw [hk4]; exact Thm.refl (by otype)))))
  have hbody4_eq : Thm env Γ (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0)))) =ₒ
      appE (bvarE (lit 3)) (appE (numT (encExpr Incomplete.succ)) (bvarE zero))) := by
    unfold appE tagT; orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0)), numT_enc_app Incomplete.succ (.bvar 0),
      numT_bvar_eq 3, numT_bvar_eq 0]
  have hfl_b3 : Thm env Γ (flevelT (bvarE (lit 3)) (stγ st4) =ₒ lit 2) := by
    unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ4_v, flevelT_bvar0, nthLvlT_3]
  have hfl_b0 : Thm env Γ (flevelT (bvarE zero) (stγ st4) =ₒ lit 1) := by
    unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ4_v, flevelT_bvar0, nthLvlT_zero_cons]
  have hfl_sb0 : Thm env Γ (flevelT (appE (numT (encExpr Incomplete.succ)) (bvarE zero)) (stγ st4) =ₒ lit 1) := by
    unfold appE tagT; orw_ [flevelT_app, flevelT_succ']
  have hfl_4 : Thm env Γ (flevelT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) (stγ st4) =ₒ lit 2) := by
    orw_ [hbody4_eq]; unfold appE tagT; orw_ [flevelT_app, hfl_b3]
  have hkr_4 : Thm env Γ (krT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) st4 =ₒ
      numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) := by
    have hkr_b3 : Thm env Γ (krT (bvarE (lit 3)) st4 =ₒ bvarE (lit 3)) :=
      krT_bvar_of2 (litTy 3) hst4T (by otype) (by orw_ [hγ4_v, nthLvlT_3]) (by orw_ [hK4_v, nthBvarT_3])
    have hkr_b0 : Thm env Γ (krT (bvarE zero) st4 =ₒ bvarE zero) :=
      krT_bvar_of1 Obj.zeroTy hst4T (by otype) (by orw_ [hγ4_v, nthLvlT_zero_cons]) (by orw_ [hK4_v, nthBvarT_zero_cons])
    have hkr_sb0 : Thm env Γ (krT (appE (numT (encExpr Incomplete.succ)) (bvarE zero)) st4 =ₒ appE (numT (encExpr Incomplete.succ)) (bvarE zero)) := by
      have hne_s : Thm env Γ (¬ₒ (mod 7 (numT (encExpr Incomplete.succ)) =ₒ lit 4)) := by
        unfold Incomplete.succ; orw_ [numT_enc_const ``Nat.succ []]; exact mod7_const_ne4 (by otype) (by otype)
      orw_ [krT_app_ne4 (hne := hne_s), flevelT_succ', hfl_b0, lit_sub 2 1,
        krT_succ' hst4T, hkr_b0]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_succ]
    orw_ [hbody4_eq, krT_app_ne4 (hne := (mod7_bvar_ne4 (litTy 3))), hfl_b3, hfl_sb0, lit_sub 2 1, hkr_b3, hkr_sb0]
    rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]
    orw_ [ifzT_succ, ifzT_succ]
  unfold iotaSuccTyT
  have hfl_3 : Thm env Γ (flevelT (piE (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0)))))) (stγ st3) =ₒ lit 2) := by
    unfold piE tagT; orw_ [flevelT_forallE, flevelT_nat', lit_sub 2 1, ← hγ4, hfl_4]
  have hfl_2 : Thm env Γ (flevelT (piE (numT (encExpr succTy)) (piE (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))) (stγ st2) =ₒ lit 2) := by
    unfold piE tagT at hfl_3 ⊢; orw_ [flevelT_forallE, hfl_s', lit_sub 2 1, ← hγ3, hfl_3]
  have hfl_1 : Thm env Γ (flevelT (piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy)) (piE (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0)))))))) (stγ st1) =ₒ lit 2) := by
    unfold piE tagT at hfl_2 ⊢; orw_ [flevelT_forallE, hfl_z, lit_sub 2 1, ← hγ2, hfl_2]
  have hkr_3 := krT_pi_of22 (numTTy _) (numTTy _) hst3T hst4T (numTTy _) (numTTy _) hst4_d (flevelT_nat' (by otype)) hγ4 hfl_4 (krT_nat' hst3T) hkr_4
  have hkr_2 := krT_pi_of22 (numTTy _) (by otype) hst2T hst3T (numTTy _) (by otype) hst3_d hfl_s' hγ3 hfl_3
    (Thm.trans (by otype) (by otype) (numTTy _) hkr_s' krSuccTyT_bvar0) hkr_3
  have hkr_1 := krT_pi_of22 (numTTy _) (by otype) hst1T hst2T (numTTy _) (by otype) hst2_d hfl_z hγ2 hfl_2
    (Thm.trans (by otype) (by otype) (numTTy _) hkr_z krZeroTyT_bvar0) hkr_2
  exact krT_pi_of32 (by otype) (by otype) hst hst1T (by otype) (by otype) hst1_d
    (flevelT_motiveTyT_u2 hu (by otype) hu2) hγ1 hfl_1 (krT_motiveTyT_u2 hu hst hu2) hkr_1

theorem instL1T_iotaSuccTyT_param0 {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1T (iotaSuccTyT param0Code) v =ₒ iotaSuccTyT v) := by
  have h0 : ExprLevelsWF zeroTy := by simp [zeroTy, Incomplete.zero, ExprLevelsWF]
  have hs : ExprLevelsWF succTy := by simp [succTy, nat, Incomplete.succ, ExprLevelsWF]
  have hb : ExprLevelsWF (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))) := by simp [Incomplete.succ, ExprLevelsWF]
  unfold iotaSuccTyT
  orw_ [instL1T_pi_tag, instL1T_motiveTyT_param0 hv, instL1T_pi_tag, instL1T_of_wf h0 hv,
    instL1T_pi_tag, instL1T_of_wf hs hv, instL1T_pi_tag, instL1T_nat hv, instL1T_of_wf hb hv]

theorem krT_iotaZeroLhsT_u2 {u st : VExpr} (hu : Tm env Γ u) (hst : Tm env Γ st)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (krT (iotaZeroLhsT u) st =ₒ iotaZeroLhsT param0Code) := by
  let st1 := extSt (motiveTyT u) st
  have hst1_eq : Thm env Γ (st1 =ₒ
      packSt (S (pair (lit 2) (stγ st)))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (stK st))))
        (S (pair truePredCode (liftListT (lit 1) zero (stR st))))
        (S (pair param0Code (stV st))) (S (stSh st))) := by
    dsimp only [st1]; unfold extSt; orw_ [flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1]
  obtain ⟨hfl_b, hkr_b⟩ := krT_iotaZeroLhsBody_st1 hu (by otype : Tm env Γ (stγ st)) (bvarETy Obj.zeroTy)
    (by otype : Tm env Γ (liftListT (lit 1) zero (stK st))) truePredCodeTy
    (by otype : Tm env Γ (liftListT (lit 1) zero (stR st))) param0CodeTy
    (by otype : Tm env Γ (stV st)) (STy (by otype : Tm env Γ (stSh st))) hu2
  orw_ [← hst1_eq] at hfl_b
  orw_ [← hst1_eq] at hkr_b
  have hγ1 : Thm env Γ (stγ st1 =ₒ S (pair (lit 2) (stγ st))) := by orw_ [hst1_eq, stγ_pack]
  have hb2 : Thm env Γ (liftT (lit 2) (bvarE zero) zero =ₒ bvarE (lit 2)) := by
    orw_ [liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
  unfold iotaZeroLhsT
  have hlam := krT_lam (by otype : Tm env Γ (motiveTyT u))
    (by otype : Tm env Γ (tagT 7 4 (pair (numT (encExpr zeroTy)) (tagT 7 4 (pair (numT (encExpr succTy))
      (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 2)))))
        (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))) (numT (encExpr Incomplete.zero))))))))) hst
  unfold lamE at hlam
  orw_ [hlam, flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1, ← hγ1, hfl_b]
  rw [show lit 1 = S zero from rfl, show lit 2 = S (lit 1) from rfl]
  orw_ [ifzT_succ, ifzT_succ, krT_motiveTyT_u2 hu hst hu2, hkr_b]
  unfold krIotaZeroLhsBodyT lamE appE tagT
  orw_ [krZeroTyT_bvar0, krSuccTyT_bvar0, hb2, numT_bvar_eq 2, numT_bvar_eq 1, numT_bvar_eq 0]

theorem instL1T_iotaZeroLhsT_param0 {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1T (iotaZeroLhsT param0Code) v =ₒ iotaZeroLhsT v) := by
  have h0 : ExprLevelsWF zeroTy := by simp [zeroTy, Incomplete.zero, ExprLevelsWF]
  have hs : ExprLevelsWF succTy := by simp [succTy, nat, Incomplete.succ, ExprLevelsWF]
  have ha1 := instL1T_app_congr (by otype) (by otype) (numTTy _) (numTTy _) hv (instL1T_recConstT_param0 hv) (instL1T_of_wf (e := .bvar 2) (by simp [ExprLevelsWF]) hv)
  have ha2 := instL1T_app_congr (by otype) (by otype) (numTTy _) (numTTy _) hv ha1 (instL1T_of_wf (e := .bvar 1) (by simp [ExprLevelsWF]) hv)
  have ha3 := instL1T_app_congr (by otype) (by otype) (numTTy _) (numTTy _) hv ha2 (instL1T_of_wf (e := .bvar 0) (by simp [ExprLevelsWF]) hv)
  have ha4 := instL1T_app_congr (by otype) (by otype) (numTTy _) (numTTy _) hv ha3 (instL1T_zero_expr hv)
  exact instL1T_lam_congr (by otype) (by otype) (by otype) (by otype) hv (instL1T_motiveTyT_param0 hv)
    (instL1T_lam_congr (numTTy _) (numTTy _) (by otype) (by otype) hv (instL1T_of_wf h0 hv)
      (instL1T_lam_congr (numTTy _) (numTTy _) (by otype) (by otype) hv (instL1T_of_wf hs hv) ha4))

theorem krT_app_iotaZeroLhsT_u2 {u P st : VExpr} (hu : Tm env Γ u) (hP : Tm env Γ P) (hst : Tm env Γ st)
    (hu2 : Thm env Γ (levT u =ₒ lit 2))
    (hflP : Thm env Γ (sub (lit 2) (flevelT P (stγ st)) =ₒ zero)) :
    Thm env Γ (krT (appE (iotaZeroLhsT u) P) st =ₒ
      instT (snd (div 7 (iotaZeroLhsT (krLevelT P st)))) (krT P st) zero) := by
  have hlg0 : Thm env Γ (zero <ₒ isLargeT (motiveTyT u) (stγ st)) := by
    orw_ [isLargeT_motiveTyT_u2 (hu2 := hu2)]; exact zero_lt_succ Obj.zeroTy
  have hlg : Thm env Γ (zero <ₒ isLargeBetaT (motiveTyT u) P (stγ st)) :=
    isLargeBetaT_pos_of_largeArg (by otype) hP (by otype) hlg0 hflP
  have hdiv : Thm env Γ (snd (div 7 (iotaZeroLhsT (krLevelT P st))) =ₒ
      krIotaZeroLhsBodyT (bvarE zero) (krLevelT P st)) := by
    have hb2 : Thm env Γ (liftT (lit 2) (bvarE zero) zero =ₒ bvarE (lit 2)) := by
      orw_ [liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
    unfold iotaZeroLhsT
    orw_ [snd_div7_lam]
    unfold krIotaZeroLhsBodyT lamE appE tagT
    orw_ [krZeroTyT_bvar0, krSuccTyT_bvar0, hb2, numT_bvar_eq 2, numT_bvar_eq 1, numT_bvar_eq 0]
  have hinst : Thm env Γ (instT (krIotaZeroLhsBodyT (bvarE zero) (krLevelT P st)) (krT P st) zero =ₒ
      krIotaZeroLhsBodyT (krT P st) (krLevelT P st)) := by
    have hb2 : Thm env Γ (liftT (lit 2) (bvarE zero) zero =ₒ bvarE (lit 2)) := by
      orw_ [liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
    unfold krIotaZeroLhsBodyT
    let body2 := appE (appE (appE (appE (recConstT (krLevelT P st)) (bvarE (lit 2))) (bvarE (lit 1))) (bvarE zero)) (numT (encExpr Incomplete.zero))
    have hL1 := instT_lamE (by otype : Tm env Γ (krZeroTyT (bvarE zero)))
      (by otype : Tm env Γ (lamE (krSuccTyT (bvarE zero)) body2)) (by otype : Tm env Γ (krT P st)) Obj.zeroTy
    rw [show S zero = lit 1 from rfl] at hL1
    have hL2 := instT_lamE (by otype : Tm env Γ (krSuccTyT (bvarE zero)))
      (by otype : Tm env Γ body2) (by otype : Tm env Γ (krT P st)) (litTy 1)
    rw [show S (lit 1) = lit 2 from rfl] at hL2
    orw_ [hb2, hL1, instT_krZeroTyT_b0, hL2, instT_krSuccTyT_b0,
      instT_appE, instT_appE, instT_appE, instT_appE,
      instT_recConstT' (by otype) (by otype) (litTy 2),
      instT_bvarE_eq (by otype) (litTy 2),
      instT_bvarE_lt (litTy 1) (by otype) (litTy 2) (lit_lt (by decide : 1 < 2)),
      instT_bvarE_lt Obj.zeroTy (by otype) (litTy 2) (lit_lt (by decide : 0 < 2)),
      instT_closed_expr Incomplete.zero 0 closed_zero' (by otype) (litTy 2) (zero_le (litTy 2))]
  obtain ⟨_, hkr_b⟩ := krT_iotaZeroLhsBody_st1 hu (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (krT P st))
    (by otype : Tm env Γ (stK st)) (by otype : Tm env Γ (rzT P st)) (by otype : Tm env Γ (stR st))
    (by otype : Tm env Γ (krLevelT P st)) (by otype : Tm env Γ (stV st)) (by otype : Tm env Γ (stSh st)) hu2
  orw_ [hdiv, hinst]
  unfold iotaZeroLhsT
  have hb := krT_app_largeBeta (by otype : Tm env Γ (motiveTyT u))
    (by otype : Tm env Γ (tagT 7 4 (pair (numT (encExpr zeroTy)) (tagT 7 4 (pair (numT (encExpr succTy))
      (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 2)))))
        (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))) (numT (encExpr Incomplete.zero))))))))) hP hst hlg
  unfold lamE at hb
  orw_ [hb, flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1, hkr_b]

theorem krT_iotaZeroRhsT_u2 {u st : VExpr} (hu : Tm env Γ u) (hst : Tm env Γ st)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (krT (iotaZeroRhsT u) st =ₒ iotaZeroRhsT param0Code) := by
  let st1 := extSt (motiveTyT u) st
  have hst1_eq : Thm env Γ (st1 =ₒ
      packSt (S (pair (lit 2) (stγ st)))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (stK st))))
        (S (pair truePredCode (liftListT (lit 1) zero (stR st))))
        (S (pair param0Code (stV st))) (S (stSh st))) := by
    dsimp only [st1]; unfold extSt; orw_ [flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1]
  obtain ⟨hfl_b, hkr_b⟩ := krT_iotaZeroRhsBody_st1 (by otype : Tm env Γ (stγ st)) (bvarETy Obj.zeroTy)
    (by otype : Tm env Γ (liftListT (lit 1) zero (stK st))) truePredCodeTy
    (by otype : Tm env Γ (liftListT (lit 1) zero (stR st))) param0CodeTy
    (by otype : Tm env Γ (stV st)) (STy (by otype : Tm env Γ (stSh st)))
  orw_ [← hst1_eq] at hfl_b
  orw_ [← hst1_eq] at hkr_b
  have hγ1 : Thm env Γ (stγ st1 =ₒ S (pair (lit 2) (stγ st))) := by orw_ [hst1_eq, stγ_pack]
  unfold iotaZeroRhsT
  have hlam := krT_lam (by otype : Tm env Γ (motiveTyT u))
    (by otype : Tm env Γ (tagT 7 4 (pair (numT (encExpr zeroTy)) (tagT 7 4 (pair (numT (encExpr succTy)) (numT (encExpr (.bvar 1)))))))) hst
  unfold lamE at hlam
  orw_ [hlam, flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1, ← hγ1, hfl_b]
  rw [show lit 1 = S zero from rfl, show lit 2 = S (lit 1) from rfl]
  orw_ [ifzT_succ, ifzT_succ, krT_motiveTyT_u2 hu hst hu2, hkr_b]
  unfold krIotaZeroRhsBodyT lamE tagT
  orw_ [krZeroTyT_bvar0, krSuccTyT_bvar0, numT_bvar_eq 1]

theorem instL1T_iotaZeroRhsT_param0 {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1T (iotaZeroRhsT param0Code) v =ₒ iotaZeroRhsT v) := by
  have h0 : ExprLevelsWF zeroTy := by simp [zeroTy, Incomplete.zero, ExprLevelsWF]
  have hs : ExprLevelsWF succTy := by simp [succTy, nat, Incomplete.succ, ExprLevelsWF]
  unfold iotaZeroRhsT
  orw_ [instL1T_lam_tag, instL1T_motiveTyT_param0 hv, instL1T_lam_tag, instL1T_of_wf h0 hv,
    instL1T_lam_tag, instL1T_of_wf hs hv, instL1T_of_wf (e := .bvar 1) (by simp [ExprLevelsWF]) hv]

theorem krT_app_iotaZeroRhsT_u2 {u P st : VExpr} (hu : Tm env Γ u) (hP : Tm env Γ P) (hst : Tm env Γ st)
    (hu2 : Thm env Γ (levT u =ₒ lit 2))
    (hflP : Thm env Γ (sub (lit 2) (flevelT P (stγ st)) =ₒ zero)) :
    Thm env Γ (krT (appE (iotaZeroRhsT u) P) st =ₒ
      instT (snd (div 7 (iotaZeroRhsT (krLevelT P st)))) (krT P st) zero) := by
  have hlg0 : Thm env Γ (zero <ₒ isLargeT (motiveTyT u) (stγ st)) := by
    orw_ [isLargeT_motiveTyT_u2 (hu2 := hu2)]; exact zero_lt_succ Obj.zeroTy
  have hlg : Thm env Γ (zero <ₒ isLargeBetaT (motiveTyT u) P (stγ st)) :=
    isLargeBetaT_pos_of_largeArg (by otype) hP (by otype) hlg0 hflP
  have hdiv : Thm env Γ (snd (div 7 (iotaZeroRhsT (krLevelT P st))) =ₒ krIotaZeroRhsBodyT (bvarE zero)) := by
    unfold iotaZeroRhsT
    orw_ [snd_div7_lam]
    unfold krIotaZeroRhsBodyT lamE tagT
    orw_ [krZeroTyT_bvar0, krSuccTyT_bvar0, numT_bvar_eq 1]
  have hinst : Thm env Γ (instT (krIotaZeroRhsBodyT (bvarE zero)) (krT P st) zero =ₒ krIotaZeroRhsBodyT (krT P st)) := by
    unfold krIotaZeroRhsBodyT
    have hL1 := instT_lamE (by otype : Tm env Γ (krZeroTyT (bvarE zero)))
      (by otype : Tm env Γ (lamE (krSuccTyT (bvarE zero)) (bvarE (lit 1)))) (by otype : Tm env Γ (krT P st)) Obj.zeroTy
    rw [show S zero = lit 1 from rfl] at hL1
    have hL2 := instT_lamE (by otype : Tm env Γ (krSuccTyT (bvarE zero)))
      (by otype : Tm env Γ (bvarE (lit 1))) (by otype : Tm env Γ (krT P st)) (litTy 1)
    rw [show S (lit 1) = lit 2 from rfl] at hL2
    orw_ [hL1, instT_krZeroTyT_b0, hL2, instT_krSuccTyT_b0,
      instT_bvarE_lt (litTy 1) (by otype) (litTy 2) (lit_lt (by decide : 1 < 2))]
  obtain ⟨_, hkr_b⟩ := krT_iotaZeroRhsBody_st1 (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (krT P st))
    (by otype : Tm env Γ (stK st)) (by otype : Tm env Γ (rzT P st)) (by otype : Tm env Γ (stR st))
    (by otype : Tm env Γ (krLevelT P st)) (by otype : Tm env Γ (stV st)) (by otype : Tm env Γ (stSh st))
  orw_ [hdiv, hinst]
  unfold iotaZeroRhsT
  have hb := krT_app_largeBeta (by otype : Tm env Γ (motiveTyT u))
    (by otype : Tm env Γ (tagT 7 4 (pair (numT (encExpr zeroTy)) (tagT 7 4 (pair (numT (encExpr succTy)) (numT (encExpr (.bvar 1)))))))) hP hst hlg
  unfold lamE at hb
  orw_ [hb, flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1, hkr_b]

theorem krT_iotaSuccLhsT_u2 {u st : VExpr} (hu : Tm env Γ u) (hst : Tm env Γ st)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (krT (iotaSuccLhsT u) st =ₒ iotaSuccLhsT param0Code) := by
  let st1 := extSt (motiveTyT u) st
  have hst1_eq : Thm env Γ (st1 =ₒ
      packSt (S (pair (lit 2) (stγ st)))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (stK st))))
        (S (pair truePredCode (liftListT (lit 1) zero (stR st))))
        (S (pair param0Code (stV st))) (S (stSh st))) := by
    dsimp only [st1]; unfold extSt; orw_ [flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1]
  obtain ⟨hfl_b, hkr_b⟩ := krT_iotaSuccLhsBody_st1 hu (by otype : Tm env Γ (stγ st)) (bvarETy Obj.zeroTy)
    (by otype : Tm env Γ (liftListT (lit 1) zero (stK st))) truePredCodeTy
    (by otype : Tm env Γ (liftListT (lit 1) zero (stR st))) param0CodeTy
    (by otype : Tm env Γ (stV st)) (STy (by otype : Tm env Γ (stSh st))) hu2
  orw_ [← hst1_eq] at hfl_b
  orw_ [← hst1_eq] at hkr_b
  have hγ1 : Thm env Γ (stγ st1 =ₒ S (pair (lit 2) (stγ st))) := by orw_ [hst1_eq, stγ_pack]
  have hb3 : Thm env Γ (liftT (lit 3) (bvarE zero) zero =ₒ bvarE (lit 3)) := by
    orw_ [liftT_bvarE_ge (litTy 3) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 3)]
  unfold iotaSuccLhsT
  have hlam := krT_lam (by otype : Tm env Γ (motiveTyT u))
    (by otype : Tm env Γ (tagT 7 4 (pair (numT (encExpr zeroTy)) (tagT 7 4 (pair (numT (encExpr succTy))
      (tagT 7 4 (pair (numT (encExpr nat)) (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3)))))
        (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.app Incomplete.succ (.bvar 0))))))))))))) hst
  unfold lamE at hlam
  orw_ [hlam, flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1, ← hγ1, hfl_b]
  rw [show lit 1 = S zero from rfl, show lit 2 = S (lit 1) from rfl]
  orw_ [ifzT_succ, ifzT_succ, krT_motiveTyT_u2 hu hst hu2, hkr_b]
  unfold krIotaSuccLhsBodyT lamE appE tagT
  orw_ [krZeroTyT_bvar0, krSuccTyT_bvar0, hb3, numT_enc_app Incomplete.succ (.bvar 0),
    numT_bvar_eq 3, numT_bvar_eq 2, numT_bvar_eq 1, numT_bvar_eq 0]

theorem instL1T_iotaSuccLhsT_param0 {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1T (iotaSuccLhsT param0Code) v =ₒ iotaSuccLhsT v) := by
  have h0 : ExprLevelsWF zeroTy := by simp [zeroTy, Incomplete.zero, ExprLevelsWF]
  have hs : ExprLevelsWF succTy := by simp [succTy, nat, Incomplete.succ, ExprLevelsWF]
  have hsb : ExprLevelsWF (.app Incomplete.succ (.bvar 0)) := by simp [Incomplete.succ, ExprLevelsWF]
  have ha1 := instL1T_app_congr (by otype) (by otype) (numTTy _) (numTTy _) hv (instL1T_recConstT_param0 hv) (instL1T_of_wf (e := .bvar 3) (by simp [ExprLevelsWF]) hv)
  have ha2 := instL1T_app_congr (by otype) (by otype) (numTTy _) (numTTy _) hv ha1 (instL1T_of_wf (e := .bvar 2) (by simp [ExprLevelsWF]) hv)
  have ha3 := instL1T_app_congr (by otype) (by otype) (numTTy _) (numTTy _) hv ha2 (instL1T_of_wf (e := .bvar 1) (by simp [ExprLevelsWF]) hv)
  have ha4 := instL1T_app_congr (by otype) (by otype) (numTTy _) (numTTy _) hv ha3 (instL1T_of_wf hsb hv)
  exact instL1T_lam_congr (by otype) (by otype) (by otype) (by otype) hv (instL1T_motiveTyT_param0 hv)
    (instL1T_lam_congr (numTTy _) (numTTy _) (by otype) (by otype) hv (instL1T_of_wf h0 hv)
      (instL1T_lam_congr (numTTy _) (numTTy _) (by otype) (by otype) hv (instL1T_of_wf hs hv)
        (instL1T_lam_congr (numTTy _) (numTTy _) (by otype) (by otype) hv (instL1T_nat hv) ha4)))

theorem krT_app_iotaSuccLhsT_u2 {u P st : VExpr} (hu : Tm env Γ u) (hP : Tm env Γ P) (hst : Tm env Γ st)
    (hu2 : Thm env Γ (levT u =ₒ lit 2))
    (hflP : Thm env Γ (sub (lit 2) (flevelT P (stγ st)) =ₒ zero)) :
    Thm env Γ (krT (appE (iotaSuccLhsT u) P) st =ₒ
      instT (snd (div 7 (iotaSuccLhsT (krLevelT P st)))) (krT P st) zero) := by
  have hlg0 : Thm env Γ (zero <ₒ isLargeT (motiveTyT u) (stγ st)) := by
    orw_ [isLargeT_motiveTyT_u2 (hu2 := hu2)]; exact zero_lt_succ Obj.zeroTy
  have hlg : Thm env Γ (zero <ₒ isLargeBetaT (motiveTyT u) P (stγ st)) :=
    isLargeBetaT_pos_of_largeArg (by otype) hP (by otype) hlg0 hflP
  have hdiv : Thm env Γ (snd (div 7 (iotaSuccLhsT (krLevelT P st))) =ₒ
      krIotaSuccLhsBodyT (bvarE zero) (krLevelT P st)) := by
    have hb3 : Thm env Γ (liftT (lit 3) (bvarE zero) zero =ₒ bvarE (lit 3)) := by
      orw_ [liftT_bvarE_ge (litTy 3) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 3)]
    unfold iotaSuccLhsT
    orw_ [snd_div7_lam]
    unfold krIotaSuccLhsBodyT lamE appE tagT
    orw_ [krZeroTyT_bvar0, krSuccTyT_bvar0, hb3, numT_enc_app Incomplete.succ (.bvar 0),
      numT_bvar_eq 3, numT_bvar_eq 2, numT_bvar_eq 1, numT_bvar_eq 0]
  have hinst : Thm env Γ (instT (krIotaSuccLhsBodyT (bvarE zero) (krLevelT P st)) (krT P st) zero =ₒ
      krIotaSuccLhsBodyT (krT P st) (krLevelT P st)) := by
    have hb3 : Thm env Γ (liftT (lit 3) (bvarE zero) zero =ₒ bvarE (lit 3)) := by
      orw_ [liftT_bvarE_ge (litTy 3) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 3)]
    have hK : Tm env Γ (krT P st) := by otype
    have hV : Tm env Γ (krLevelT P st) := by otype
    have ha1 := instT_appE_congr (by otype : Tm env Γ (recConstT (krLevelT P st))) (by otype : Tm env Γ (recConstT (krLevelT P st)))
      (by otype : Tm env Γ (liftT (lit 3) (bvarE zero) zero)) (by otype : Tm env Γ (liftT (lit 3) (krT P st) zero)) hK (litTy 3)
      (instT_recConstT' hV hK (litTy 3)) (by orw_ [hb3]; exact instT_bvarE_eq hK (litTy 3))
    have ha2 := instT_appE_congr (by otype) (by otype) (by otype) (by otype) hK (litTy 3)
      ha1 (instT_bvarE_lt (litTy 2) hK (litTy 3) (lit_lt (by decide : 2 < 3)))
    have ha3 := instT_appE_congr (by otype) (by otype) (by otype) (by otype) hK (litTy 3)
      ha2 (instT_bvarE_lt (litTy 1) hK (litTy 3) (lit_lt (by decide : 1 < 3)))
    have hsb := instT_appE_congr (numTTy _) (numTTy _) (by otype) (by otype) hK (litTy 3)
      (instT_closed_expr Incomplete.succ 0 closed_succ' hK (litTy 3) (zero_le (litTy 3)))
      (instT_bvarE_lt Obj.zeroTy hK (litTy 3) (lit_lt (by decide : 0 < 3)))
    have ha4 := instT_appE_congr (by otype) (by otype) (by otype) (by otype) hK (litTy 3) ha3 hsb
    exact instT_lamE_congr (by otype) (by otype) (by otype) (by otype) hK Obj.zeroTy (instT_krZeroTyT_b0 hK)
      (instT_lamE_congr (by otype) (by otype) (by otype) (by otype) hK (litTy 1) (instT_krSuccTyT_b0 hK)
        (instT_lamE_congr (numTTy _) (numTTy _) (by otype) (by otype) hK (litTy 2)
          (instT_closed_expr nat 0 closed_nat' hK (litTy 2) (zero_le (litTy 2))) ha4))
  obtain ⟨_, hkr_b⟩ := krT_iotaSuccLhsBody_st1 hu (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (krT P st))
    (by otype : Tm env Γ (stK st)) (by otype : Tm env Γ (rzT P st)) (by otype : Tm env Γ (stR st))
    (by otype : Tm env Γ (krLevelT P st)) (by otype : Tm env Γ (stV st)) (by otype : Tm env Γ (stSh st)) hu2
  orw_ [hdiv, hinst]
  unfold iotaSuccLhsT
  have hb := krT_app_largeBeta (by otype : Tm env Γ (motiveTyT u))
    (by otype : Tm env Γ (tagT 7 4 (pair (numT (encExpr zeroTy)) (tagT 7 4 (pair (numT (encExpr succTy))
      (tagT 7 4 (pair (numT (encExpr nat)) (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3)))))
        (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.app Incomplete.succ (.bvar 0))))))))))))) hP hst hlg
  unfold lamE at hb
  orw_ [hb, flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1, hkr_b]

theorem krT_iotaSuccRhsT_u2 {u st : VExpr} (hu : Tm env Γ u) (hst : Tm env Γ st)
    (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (krT (iotaSuccRhsT u) st =ₒ iotaSuccRhsT param0Code) := by
  let st1 := extSt (motiveTyT u) st
  have hst1_eq : Thm env Γ (st1 =ₒ
      packSt (S (pair (lit 2) (stγ st)))
        (S (pair (bvarE zero) (liftListT (lit 1) zero (stK st))))
        (S (pair truePredCode (liftListT (lit 1) zero (stR st))))
        (S (pair param0Code (stV st))) (S (stSh st))) := by
    dsimp only [st1]; unfold extSt; orw_ [flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1]
  obtain ⟨hfl_b, hkr_b⟩ := krT_iotaSuccRhsBody_st1 hu (by otype : Tm env Γ (stγ st)) (bvarETy Obj.zeroTy)
    (by otype : Tm env Γ (liftListT (lit 1) zero (stK st))) truePredCodeTy
    (by otype : Tm env Γ (liftListT (lit 1) zero (stR st))) param0CodeTy
    (by otype : Tm env Γ (stV st)) (STy (by otype : Tm env Γ (stSh st))) hu2
  orw_ [← hst1_eq] at hfl_b
  orw_ [← hst1_eq] at hkr_b
  have hγ1 : Thm env Γ (stγ st1 =ₒ S (pair (lit 2) (stγ st))) := by orw_ [hst1_eq, stγ_pack]
  have hb3 : Thm env Γ (liftT (lit 3) (bvarE zero) zero =ₒ bvarE (lit 3)) := by
    orw_ [liftT_bvarE_ge (litTy 3) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 3)]
  unfold iotaSuccRhsT
  have hlam := krT_lam (by otype : Tm env Γ (motiveTyT u))
    (by otype : Tm env Γ (tagT 7 4 (pair (numT (encExpr zeroTy)) (tagT 7 4 (pair (numT (encExpr succTy))
      (tagT 7 4 (pair (numT (encExpr nat)) (tagT 7 3 (pair (numT (encExpr (.app (.bvar 1) (.bvar 0))))
        (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3)))))
          (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0)))))))))))))) hst
  unfold lamE at hlam
  orw_ [hlam, flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1, ← hγ1, hfl_b]
  rw [show lit 1 = S zero from rfl, show lit 2 = S (lit 1) from rfl]
  orw_ [ifzT_succ, ifzT_succ, krT_motiveTyT_u2 hu hst hu2, hkr_b]
  unfold krIotaSuccRhsBodyT lamE appE tagT
  orw_ [krZeroTyT_bvar0, krSuccTyT_bvar0, hb3, numT_enc_app (.bvar 1) (.bvar 0),
    numT_bvar_eq 3, numT_bvar_eq 2, numT_bvar_eq 1, numT_bvar_eq 0]

theorem instL1T_iotaSuccRhsT_param0 {v : VExpr} (hv : Tm env Γ v) :
    Thm env Γ (instL1T (iotaSuccRhsT param0Code) v =ₒ iotaSuccRhsT v) := by
  have h0 : ExprLevelsWF zeroTy := by simp [zeroTy, Incomplete.zero, ExprLevelsWF]
  have hs : ExprLevelsWF succTy := by simp [succTy, nat, Incomplete.succ, ExprLevelsWF]
  have h10 : ExprLevelsWF (.app (.bvar 1) (.bvar 0)) := by simp [ExprLevelsWF]
  have ha1 := instL1T_app_congr (by otype) (by otype) (numTTy _) (numTTy _) hv (instL1T_recConstT_param0 hv) (instL1T_of_wf (e := .bvar 3) (by simp [ExprLevelsWF]) hv)
  have ha2 := instL1T_app_congr (by otype) (by otype) (numTTy _) (numTTy _) hv ha1 (instL1T_of_wf (e := .bvar 2) (by simp [ExprLevelsWF]) hv)
  have ha3 := instL1T_app_congr (by otype) (by otype) (numTTy _) (numTTy _) hv ha2 (instL1T_of_wf (e := .bvar 1) (by simp [ExprLevelsWF]) hv)
  have ha4 := instL1T_app_congr (by otype) (by otype) (numTTy _) (numTTy _) hv ha3 (instL1T_of_wf (e := .bvar 0) (by simp [ExprLevelsWF]) hv)
  have ha5 := instL1T_app_congr (numTTy _) (numTTy _) (by otype) (by otype) hv (instL1T_of_wf h10 hv) ha4
  exact instL1T_lam_congr (by otype) (by otype) (by otype) (by otype) hv (instL1T_motiveTyT_param0 hv)
    (instL1T_lam_congr (numTTy _) (numTTy _) (by otype) (by otype) hv (instL1T_of_wf h0 hv)
      (instL1T_lam_congr (numTTy _) (numTTy _) (by otype) (by otype) hv (instL1T_of_wf hs hv)
        (instL1T_lam_congr (numTTy _) (numTTy _) (by otype) (by otype) hv (instL1T_nat hv) ha5)))

theorem krT_app_iotaSuccRhsT_u2 {u P st : VExpr} (hu : Tm env Γ u) (hP : Tm env Γ P) (hst : Tm env Γ st)
    (hu2 : Thm env Γ (levT u =ₒ lit 2))
    (hflP : Thm env Γ (sub (lit 2) (flevelT P (stγ st)) =ₒ zero)) :
    Thm env Γ (krT (appE (iotaSuccRhsT u) P) st =ₒ
      instT (snd (div 7 (iotaSuccRhsT (krLevelT P st)))) (krT P st) zero) := by
  have hlg0 : Thm env Γ (zero <ₒ isLargeT (motiveTyT u) (stγ st)) := by
    orw_ [isLargeT_motiveTyT_u2 (hu2 := hu2)]; exact zero_lt_succ Obj.zeroTy
  have hlg : Thm env Γ (zero <ₒ isLargeBetaT (motiveTyT u) P (stγ st)) :=
    isLargeBetaT_pos_of_largeArg (by otype) hP (by otype) hlg0 hflP
  have hdiv : Thm env Γ (snd (div 7 (iotaSuccRhsT (krLevelT P st))) =ₒ
      krIotaSuccRhsBodyT (bvarE zero) (krLevelT P st)) := by
    have hb3 : Thm env Γ (liftT (lit 3) (bvarE zero) zero =ₒ bvarE (lit 3)) := by
      orw_ [liftT_bvarE_ge (litTy 3) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 3)]
    unfold iotaSuccRhsT
    orw_ [snd_div7_lam]
    unfold krIotaSuccRhsBodyT lamE appE tagT
    orw_ [krZeroTyT_bvar0, krSuccTyT_bvar0, hb3, numT_enc_app (.bvar 1) (.bvar 0),
      numT_bvar_eq 3, numT_bvar_eq 2, numT_bvar_eq 1, numT_bvar_eq 0]
  have hinst : Thm env Γ (instT (krIotaSuccRhsBodyT (bvarE zero) (krLevelT P st)) (krT P st) zero =ₒ
      krIotaSuccRhsBodyT (krT P st) (krLevelT P st)) := by
    have hb3 : Thm env Γ (liftT (lit 3) (bvarE zero) zero =ₒ bvarE (lit 3)) := by
      orw_ [liftT_bvarE_ge (litTy 3) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 3)]
    have hK : Tm env Γ (krT P st) := by otype
    have hV : Tm env Γ (krLevelT P st) := by otype
    have ha1 := instT_appE_congr (by otype : Tm env Γ (recConstT (krLevelT P st))) (by otype : Tm env Γ (recConstT (krLevelT P st)))
      (by otype : Tm env Γ (liftT (lit 3) (bvarE zero) zero)) (by otype : Tm env Γ (liftT (lit 3) (krT P st) zero)) hK (litTy 3)
      (instT_recConstT' hV hK (litTy 3)) (by orw_ [hb3]; exact instT_bvarE_eq hK (litTy 3))
    have ha2 := instT_appE_congr (by otype) (by otype) (by otype) (by otype) hK (litTy 3)
      ha1 (instT_bvarE_lt (litTy 2) hK (litTy 3) (lit_lt (by decide : 2 < 3)))
    have ha3 := instT_appE_congr (by otype) (by otype) (by otype) (by otype) hK (litTy 3)
      ha2 (instT_bvarE_lt (litTy 1) hK (litTy 3) (lit_lt (by decide : 1 < 3)))
    have ha4 := instT_appE_congr (by otype) (by otype) (by otype) (by otype) hK (litTy 3)
      ha3 (instT_bvarE_lt Obj.zeroTy hK (litTy 3) (lit_lt (by decide : 0 < 3)))
    have h10 := instT_appE_congr (by otype) (by otype) (by otype) (by otype) hK (litTy 3)
      (instT_bvarE_lt (litTy 1) hK (litTy 3) (lit_lt (by decide : 1 < 3)))
      (instT_bvarE_lt Obj.zeroTy hK (litTy 3) (lit_lt (by decide : 0 < 3)))
    have ha5 := instT_appE_congr (by otype) (by otype) (by otype) (by otype) hK (litTy 3) h10 ha4
    exact instT_lamE_congr (by otype) (by otype) (by otype) (by otype) hK Obj.zeroTy (instT_krZeroTyT_b0 hK)
      (instT_lamE_congr (by otype) (by otype) (by otype) (by otype) hK (litTy 1) (instT_krSuccTyT_b0 hK)
        (instT_lamE_congr (numTTy _) (numTTy _) (by otype) (by otype) hK (litTy 2)
          (instT_closed_expr nat 0 closed_nat' hK (litTy 2) (zero_le (litTy 2))) ha5))
  obtain ⟨_, hkr_b⟩ := krT_iotaSuccRhsBody_st1 hu (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (krT P st))
    (by otype : Tm env Γ (stK st)) (by otype : Tm env Γ (rzT P st)) (by otype : Tm env Γ (stR st))
    (by otype : Tm env Γ (krLevelT P st)) (by otype : Tm env Γ (stV st)) (by otype : Tm env Γ (stSh st)) hu2
  orw_ [hdiv, hinst]
  unfold iotaSuccRhsT
  have hb := krT_app_largeBeta (by otype : Tm env Γ (motiveTyT u))
    (by otype : Tm env Γ (tagT 7 4 (pair (numT (encExpr zeroTy)) (tagT 7 4 (pair (numT (encExpr succTy))
      (tagT 7 4 (pair (numT (encExpr nat)) (tagT 7 3 (pair (numT (encExpr (.app (.bvar 1) (.bvar 0))))
        (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3)))))
          (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0)))))))))))))) hP hst hlg
  unfold lamE at hb
  orw_ [hb, flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1, hkr_b]

/-- Exact `krT` of eta-expansion over a large motive `D` (`0 < isLargeT D γ`, `flevelT D γ = 3`):
- If `mod 7 e ≠ 4`, then `krT (eta D e) st = lamE (krT D st) (appE (liftT 1 (krT e st) 0) (bvarE 0))`,
  and `krT (appE (eta D e) P) st = krT (appE e P) st`.
- If `e = lamE D' b` with `0 < isLargeT D' γ` and `flevelT D' γ = 3` and `krT D' st = krT D st`,
  then `krT (eta D e) st = krT e st` and `krT (appE (eta D e) P) st = krT (appE e P) st`. -/
theorem krT_eta_large_nonlam {D e st : VExpr} (hD : Tm env Γ D) (he : Tm env Γ e) (hst : Tm env Γ st)
    (hflD : Thm env Γ (flevelT D (stγ st) =ₒ lit 3))
    (hfle : Thm env Γ (flevelT e (stγ st) =ₒ lit 1))
    (hne4 : Thm env Γ (¬ₒ (mod 7 e =ₒ lit 4))) :
    Thm env Γ (krT (lamE D (appE (liftT (lit 1) e zero) (bvarE zero))) st =ₒ
      lamE (krT D st) (applyLargeT (liftT (lit 1) (krT e st) zero) param0Code (bvarE zero))) := by
  have hneL : Thm env Γ (¬ₒ (mod 7 (liftT (lit 1) e zero) =ₒ lit 4)) := by
    ointro_c hc; olift_c hne4; orw_ [mod7_liftT (litTy 1) (weakNat he) Obj.zeroTy] at hc; exact hne4.mp hc
  have hγ1 : Thm env Γ (stγ (extSt D st) =ₒ S (pair (lit 2) (stγ st))) := by
    unfold extSt; orw_ [stγ_pack, hflD, lit_sub 3 1]
  have hfl_e1 : Thm env Γ (flevelT (liftT (lit 1) e zero) (stγ (extSt D st)) =ₒ lit 1) := by
    orw_ [hγ1, flevelT_lift1_zero, hfle]
  have hfl_b0 : Thm env Γ (flevelT (bvarE zero) (stγ (extSt D st)) =ₒ lit 2) := by
    unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ1, flevelT_bvar0, nthLvlT_zero_cons]
  have hfl_body : Thm env Γ (flevelT (appE (liftT (lit 1) e zero) (bvarE zero)) (stγ (extSt D st)) =ₒ lit 1) := by
    unfold appE tagT; orw_ [flevelT_app, hfl_e1]
  have hkr_b0 : Thm env Γ (krT (bvarE zero) (extSt D st) =ₒ bvarE zero) := by
    unfold extSt; orw_ [krT_bvar, stγ_pack, stK_pack, stSh_pack, hflD, lit_sub 3 1, nthLvlT_zero_cons]
    rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ, nthBvarT_zero_cons]
  have hvl_b0 : Thm env Γ (krLevelT (bvarE zero) (extSt D st) =ₒ param0Code) := by
    unfold extSt; orw_ [krLevelT_bvar, stγ_pack, stV_pack, hflD, lit_sub 3 1, nthLvlT_zero_cons, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, nthExprT_zero_cons]
  have hkr_body : Thm env Γ (krT (appE (liftT (lit 1) e zero) (bvarE zero)) (extSt D st) =ₒ
      applyLargeT (liftT (lit 1) (krT e st) zero) param0Code (bvarE zero)) := by
    orw_ [krT_app_ne4 (hne := hneL), hfl_e1, hfl_b0, lit_sub 2 2, ifzT_zero,
      krT_lift1_ext he hD hst, hvl_b0, hkr_b0]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
  orw_ [krT_lam, hflD, lit_sub 3 1, ← hγ1, hfl_body, hkr_body]
  rw [show lit 1 = S zero from rfl, show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ, ifzT_succ]

theorem krT_app_eta_large_nonlam {D e P st : VExpr}
    (hD : Tm env Γ D) (he : Tm env Γ e) (hP : Tm env Γ P) (hst : Tm env Γ st)
    (hlgD : Thm env Γ (zero <ₒ isLargeT D (stγ st)))
    (hflD : Thm env Γ (flevelT D (stγ st) =ₒ lit 3))
    (hflP : Thm env Γ (flevelT P (stγ st) =ₒ lit 2))
    (hne4 : Thm env Γ (¬ₒ (mod 7 e =ₒ lit 4))) :
    Thm env Γ (krT (appE (lamE D (appE (liftT (lit 1) e zero) (bvarE zero))) P) st =ₒ
      krT (appE e P) st) := by
  have hneL : Thm env Γ (¬ₒ (mod 7 (liftT (lit 1) e zero) =ₒ lit 4)) := by
    ointro_c hc; olift_c hne4; orw_ [mod7_liftT (litTy 1) (weakNat he) Obj.zeroTy] at hc; exact hne4.mp hc
  let stB := packSt (S (pair (lit 2) (stγ st)))
    (S (pair (krT P st) (stK st))) (S (pair (rzT P st) (stR st))) (S (pair (krLevelT P st) (stV st))) (stSh st)
  have hfl_eB : Thm env Γ (flevelT (liftT (lit 1) e zero) (stγ stB) =ₒ flevelT e (stγ st)) := by
    dsimp only [stB]; orw_ [stγ_pack, flevelT_lift1_zero]
  have hfl_b0B : Thm env Γ (flevelT (bvarE zero) (stγ stB) =ₒ lit 2) := by
    dsimp only [stB]; unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, stγ_pack, flevelT_bvar0, nthLvlT_zero_cons]
  have hkr_eB : Thm env Γ (krT (liftT (lit 1) e zero) stB =ₒ krT e st) := by
    have h1 := krRzT_lift1_zero he (litTy 2) (by otype : Tm env Γ (krT P st)) (by otype : Tm env Γ (rzT P st))
      (by otype : Tm env Γ (krLevelT P st)) (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (stK st))
      (by otype : Tm env Γ (stR st)) (by otype : Tm env Γ (stV st)) (by otype : Tm env Γ (stSh st))
    orw_ [← packSt_eta hst] at h1
    exact krT_congr_krRzT (by otype) (by otype) he hst h1
  have hkr_b0B : Thm env Γ (krT (bvarE zero) stB =ₒ krT P st) := by
    dsimp only [stB]; orw_ [krT_bvar, stγ_pack, stK_pack, stSh_pack, nthLvlT_zero_cons]
    rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ, nthBvarT_zero_cons]
  have hvl_b0B : Thm env Γ (krLevelT (bvarE zero) stB =ₒ krLevelT P st) := by
    dsimp only [stB]; orw_ [krLevelT_bvar, stγ_pack, stV_pack, nthLvlT_zero_cons, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, nthExprT_zero_cons]
  have hsubP : Thm env Γ (sub (lit 2) (flevelT P (stγ st)) =ₒ zero) := by
    orw_ [hflP, lit_sub 2 2]
  have hlgB := isLargeBetaT_pos_of_largeArg hD hP (by otype) hlgD hsubP
  orw_ [krT_app_largeBeta (hlg := hlgB), hflD, lit_sub 3 1,
    krT_app_ne4 (by otype) (by otype) (by otype : Tm env Γ stB) hneL,
    krT_app_ne4 he hP hst hne4, hfl_eB, hfl_b0B, hflP, hkr_eB, hkr_b0B, hvl_b0B]

set_option maxHeartbeats 2400000 in
theorem krT_eta_large_lam {D D' b st : VExpr}
    (hD : Tm env Γ D) (hD' : Tm env Γ D') (hb : Tm env Γ b) (hst : Tm env Γ st)
    (hlgD' : Thm env Γ (zero <ₒ isLargeT D' (stγ st)))
    (hflD : Thm env Γ (flevelT D (stγ st) =ₒ lit 3))
    (hflD' : Thm env Γ (flevelT D' (stγ st) =ₒ lit 3))
    (hkrD : Thm env Γ (krT D st =ₒ krT D' st)) :
    Thm env Γ (krT (lamE D (appE (liftT (lit 1) (lamE D' b) zero) (bvarE zero))) st =ₒ
      krT (lamE D' b) st) := by
  have hll : Thm env Γ (liftT (lit 1) (lamE D' b) zero =ₒ lamE (liftT (lit 1) D' zero) (liftT (lit 1) b (lit 1))) := by
    unfold lamE tagT; exact liftT_lam (litTy 1) hD' hb Obj.zeroTy
  have hγ1 : Thm env Γ (stγ (extSt D st) =ₒ S (pair (lit 2) (stγ st))) := by
    unfold extSt; orw_ [stγ_pack, hflD, lit_sub 3 1]
  have hlgL0 : Thm env Γ (zero <ₒ isLargeT (liftT (lit 1) D' zero) (stγ (extSt D st))) := by
    have h1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_lift1_c (env := env)).weak0 hD') (litTy 2)) Obj.zeroTy) (by otype : Tm env Γ (stγ st))
    onorm_c at h1; orw_ [insLvlT_zero] at h1
    orw_ [hγ1, h1]; exact hlgD'
  have hsub_b0 : Thm env Γ (sub (lit 2) (flevelT (bvarE zero) (stγ (extSt D st))) =ₒ zero) := by
    unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγ1, flevelT_bvar0, nthLvlT_zero_cons, lit_sub 2 2]
  have hlgL : Thm env Γ (zero <ₒ isLargeBetaT (liftT (lit 1) D' zero) (bvarE zero) (stγ (extSt D st))) :=
    isLargeBetaT_pos_of_largeArg (by otype) (bvarETy Obj.zeroTy) (by otype) hlgL0 hsub_b0
  have hflD'L : Thm env Γ (flevelT (liftT (lit 1) D' zero) (stγ (extSt D st)) =ₒ lit 3) := by
    orw_ [hγ1, flevelT_lift1_zero, hflD']
  have hkr_b0 : Thm env Γ (krT (bvarE zero) (extSt D st) =ₒ bvarE zero) := by
    unfold extSt; orw_ [krT_bvar, stγ_pack, stK_pack, stSh_pack, hflD, lit_sub 3 1, nthLvlT_zero_cons]
    rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ, nthBvarT_zero_cons]
  have hrz_b0 : Thm env Γ (rzT (bvarE zero) (extSt D st) =ₒ truePredCode) := by
    unfold extSt; orw_ [rzT_bvar, stγ_pack, stR_pack, hflD, lit_sub 3 1, nthLvlT_zero_cons, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, nthExprT_zero_cons]
  have hvl_b0 : Thm env Γ (krLevelT (bvarE zero) (extSt D st) =ₒ param0Code) := by
    unfold extSt; orw_ [krLevelT_bvar, stγ_pack, stV_pack, hflD, lit_sub 3 1, nthLvlT_zero_cons, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, nthExprT_zero_cons]
  have hstE_eq : Thm env Γ (extSt D' st =ₒ extSt D st) := by
    unfold extSt; orw_ [hflD', hflD]
  have hkr_b1 : Thm env Γ (krT (liftT (lit 1) b (lit 1))
      (packSt (S (pair (lit 2) (stγ (extSt D st))))
        (S (pair (bvarE zero) (stK (extSt D st))))
        (S (pair truePredCode (stR (extSt D st))))
        (S (pair param0Code (stV (extSt D st)))) (stSh (extSt D st))) =ₒ
      krT b (extSt D' st)) := by
    have hstD := extSt_pack hD (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (stK st))
      (by otype : Tm env Γ (stR st)) (by otype : Tm env Γ (stV st)) (by otype : Tm env Γ (stSh st))
    orw_ [← packSt_eta hst, hflD, lit_sub 3 1] at hstD
    have h1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
      (krRzT_lift1_c (env := env)).weak0 hb) (litTy 1)) (litTy 2)) (bvarETy Obj.zeroTy)) truePredCodeTy) param0CodeTy)
      (by otype : Tm env Γ (S (pair (lit 2) (stγ st)))))
      (by otype : Tm env Γ (S (pair (bvarE zero) (liftListT (lit 1) zero (stK st))))))
      (by otype : Tm env Γ (S (pair truePredCode (liftListT (lit 1) zero (stR st))))))
      (by otype : Tm env Γ (S (pair param0Code (stV st)))))
      (STy (by otype : Tm env Γ (stSh st)))
    onorm_c at h1
    have hle1k : Thm env Γ (lit 1 ≤ₒ lenListT (S (pair (bvarE zero) (liftListT (lit 1) zero (stK st))))) := by
      orw_ [lenListT_cons]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
    have hle1r : Thm env Γ (lit 1 ≤ₒ lenListT (S (pair truePredCode (liftListT (lit 1) zero (stR st))))) := by
      orw_ [lenListT_cons]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
    have hle1v : Thm env Γ (lit 1 ≤ₒ lenListT (S (pair param0Code (stV st)))) := by
      orw_ [lenListT_cons]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
    have h2 := ((h1.mp hle1k).mp hle1r).mp hle1v
    rw [show lit 1 = S zero from rfl] at h2
    orw_ [insLvlT_succ_cons, insLvlT_zero, insExprT_succ_cons, insExprT_zero,
      insExprT_succ_cons, insExprT_zero, insExprT_succ_cons, insExprT_zero] at h2
    have h3 := krT_congr_krRzT (by otype) (by otype) hb (by otype) h2
    orw_ [hstE_eq, hstD, stγ_pack, stK_pack, stR_pack, stV_pack, stSh_pack]; exact h3
  have hfl_body : Thm env Γ (flevelT (appE (liftT (lit 1) (lamE D' b) zero) (bvarE zero)) (stγ (extSt D st)) =ₒ
      flevelT b (S (pair (lit 2) (stγ st)))) := by
    unfold appE tagT
    orw_ [flevelT_app, hγ1, flevelT_lift1_zero]
    unfold lamE tagT; orw_ [flevelT_lam, hflD', lit_sub 3 1]
  have hkr_body : Thm env Γ (krT (appE (liftT (lit 1) (lamE D' b) zero) (bvarE zero)) (extSt D st) =ₒ krT b (extSt D' st)) := by
    orw_ [hll, krT_app_largeBeta (hlg := hlgL),
      hflD'L, lit_sub 3 1, hkr_b0, hrz_b0, hvl_b0, hkr_b1]
  orw_ [krT_lam, krT_lam hD' hb hst, hflD, hflD', lit_sub 3 1, ← hγ1, hfl_body, hkr_body, hkrD, hγ1]

set_option maxHeartbeats 2400000 in
theorem krT_app_eta_large_lam {D D' b P st : VExpr}
    (hD : Tm env Γ D) (hD' : Tm env Γ D') (hb : Tm env Γ b) (hP : Tm env Γ P) (hst : Tm env Γ st)
    (hlgD : Thm env Γ (zero <ₒ isLargeT D (stγ st)))
    (hlgD' : Thm env Γ (zero <ₒ isLargeT D' (stγ st)))
    (hflD : Thm env Γ (flevelT D (stγ st) =ₒ lit 3))
    (hflD' : Thm env Γ (flevelT D' (stγ st) =ₒ lit 3))
    (hflP : Thm env Γ (sub (lit 2) (flevelT P (stγ st)) =ₒ zero)) :
    Thm env Γ (krT (appE (lamE D (appE (liftT (lit 1) (lamE D' b) zero) (bvarE zero))) P) st =ₒ
      krT (appE (lamE D' b) P) st) := by
  have hll : Thm env Γ (liftT (lit 1) (lamE D' b) zero =ₒ lamE (liftT (lit 1) D' zero) (liftT (lit 1) b (lit 1))) := by
    unfold lamE tagT; exact liftT_lam (litTy 1) hD' hb Obj.zeroTy
  let stB := packSt (S (pair (lit 2) (stγ st)))
    (S (pair (krT P st) (stK st))) (S (pair (rzT P st) (stR st))) (S (pair (krLevelT P st) (stV st))) (stSh st)
  have hlgL0 : Thm env Γ (zero <ₒ isLargeT (liftT (lit 1) D' zero) (stγ stB)) := by
    have h1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_lift1_c (env := env)).weak0 hD') (litTy 2)) Obj.zeroTy) (by otype : Tm env Γ (stγ st))
    onorm_c at h1; orw_ [insLvlT_zero] at h1
    dsimp only [stB]; orw_ [stγ_pack, h1]; exact hlgD'
  have hsub_b0 : Thm env Γ (sub (lit 2) (flevelT (bvarE zero) (stγ stB)) =ₒ zero) := by
    dsimp only [stB]; unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, stγ_pack, flevelT_bvar0, nthLvlT_zero_cons, lit_sub 2 2]
  have hlgL : Thm env Γ (zero <ₒ isLargeBetaT (liftT (lit 1) D' zero) (bvarE zero) (stγ stB)) :=
    isLargeBetaT_pos_of_largeArg (by otype) (bvarETy Obj.zeroTy) (by otype) hlgL0 hsub_b0
  have hlgDB := isLargeBetaT_pos_of_largeArg hD hP (by otype) hlgD hflP
  have hlgD'B := isLargeBetaT_pos_of_largeArg hD' hP (by otype) hlgD' hflP
  have hflD'L : Thm env Γ (flevelT (liftT (lit 1) D' zero) (stγ stB) =ₒ lit 3) := by
    dsimp only [stB]; orw_ [stγ_pack, flevelT_lift1_zero, hflD']
  have hkr_b0 : Thm env Γ (krT (bvarE zero) stB =ₒ krT P st) := by
    dsimp only [stB]; orw_ [krT_bvar, stγ_pack, stK_pack, stSh_pack, nthLvlT_zero_cons]
    rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ, nthBvarT_zero_cons]
  have hrz_b0 : Thm env Γ (rzT (bvarE zero) stB =ₒ rzT P st) := by
    dsimp only [stB]; orw_ [rzT_bvar, stγ_pack, stR_pack, nthLvlT_zero_cons, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, nthExprT_zero_cons]
  have hvl_b0 : Thm env Γ (krLevelT (bvarE zero) stB =ₒ krLevelT P st) := by
    dsimp only [stB]; orw_ [krLevelT_bvar, stγ_pack, stV_pack, nthLvlT_zero_cons, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, nthExprT_zero_cons]
  have hkr_b1 : Thm env Γ (krT (liftT (lit 1) b (lit 1))
      (packSt (S (pair (lit 2) (stγ stB)))
        (S (pair (krT P st) (stK stB)))
        (S (pair (rzT P st) (stR stB)))
        (S (pair (krLevelT P st) (stV stB))) (stSh stB)) =ₒ
      krT b stB) := by
    have h1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
      (krRzT_lift1_c (env := env)).weak0 hb) (litTy 1)) (litTy 2)) (by otype : Tm env Γ (krT P st)))
      (by otype : Tm env Γ (rzT P st))) (by otype : Tm env Γ (krLevelT P st)))
      (by otype : Tm env Γ (S (pair (lit 2) (stγ st)))))
      (by otype : Tm env Γ (S (pair (krT P st) (stK st)))))
      (by otype : Tm env Γ (S (pair (rzT P st) (stR st)))))
      (by otype : Tm env Γ (S (pair (krLevelT P st) (stV st)))))
      (by otype : Tm env Γ (stSh st))
    onorm_c at h1
    have hle1k : Thm env Γ (lit 1 ≤ₒ lenListT (S (pair (krT P st) (stK st)))) := by
      orw_ [lenListT_cons]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
    have hle1r : Thm env Γ (lit 1 ≤ₒ lenListT (S (pair (rzT P st) (stR st)))) := by
      orw_ [lenListT_cons]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
    have hle1v : Thm env Γ (lit 1 ≤ₒ lenListT (S (pair (krLevelT P st) (stV st)))) := by
      orw_ [lenListT_cons]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
    have h2 := ((h1.mp hle1k).mp hle1r).mp hle1v
    rw [show lit 1 = S zero from rfl] at h2
    orw_ [insLvlT_succ_cons, insLvlT_zero, insExprT_succ_cons, insExprT_zero,
      insExprT_succ_cons, insExprT_zero, insExprT_succ_cons, insExprT_zero] at h2
    have h3 := krT_congr_krRzT (by otype) (by otype) hb (by otype) h2
    dsimp only [stB]; orw_ [stγ_pack, stK_pack, stR_pack, stV_pack, stSh_pack]; exact h3
  orw_ [krT_app_largeBeta (hlg := hlgDB), hflD, lit_sub 3 1,
    hll, krT_app_largeBeta (by otype) (by otype) (bvarETy Obj.zeroTy) (by otype : Tm env Γ stB) hlgL,
    hflD'L, lit_sub 3 1, hkr_b0, hrz_b0, hvl_b0, hkr_b1,
    krT_app_largeBeta hD' hb hP hst hlgD'B, hflD', lit_sub 3 1]

/-! ### Part 4: Universal `AppCompatAll` for `iota*T u` (`levT u = 2`) and large `eta` -/

private theorem krRzT_eta_pair {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st) :
    Thm env Γ (krRzT e st =ₒ pair (pair (krT e st) (rzT e st)) (krLevelT e st)) := by
  unfold krT rzT krLevelT
  orw_ [Obj.pair_fst_snd (by otype : Tm env Γ (fst (krRzT e st))),
    Obj.pair_fst_snd (by otype : Tm env Γ (krRzT e st))]

private theorem isParamMotiveLamT_zero_motive {b : VExpr} (hb : Tm env Γ b) :
    Thm env Γ (isParamMotiveLamT (lamE (motiveTyT param0Code) b) =ₒ zero) := by
  unfold motiveTyT
  have h := isParamMotiveLamT_zero_lam (numTTy (encExpr nat)) hb
  unfold piE sortE at h; exact h

private theorem AppCompat_iota_u2_core {u b P st : VExpr}
    (hu : Tm env Γ u) (hb : Tm env Γ b) (hP : Tm env Γ P) (hst : Tm env Γ st)
    (hu2 : Thm env Γ (levT u =ₒ lit 2))
    (hfl : Thm env Γ (flevelT (lamE (motiveTyT u) b) (stγ st) =ₒ lit 1))
    (hkr_lam : Thm env Γ (isParamMotiveLamT (krT (lamE (motiveTyT u) b) st) =ₒ zero))
    (hkr_app : Thm env Γ (sub (lit 2) (flevelT P (stγ st)) =ₒ zero →ₒ
      krT (appE (lamE (motiveTyT u) b) P) st =ₒ
        instT (snd (div 7 (instL1T (krT (lamE (motiveTyT u) b) st) (krLevelT P st)))) (krT P st) zero)) :
    Thm env Γ (krRzT (appE (lamE (motiveTyT u) b) P) st =ₒ
      ifzT (flevelT (lamE (motiveTyT u) b) (stγ st))
        (pair (pair trueIT truePredCode) param0Code)
        (pair (pair (ifzT (sub (lit 2) (flevelT P (stγ st)))
                        (applyLargeT (krT (lamE (motiveTyT u) b) st) (krLevelT P st) (krT P st))
                        (appE (krT (lamE (motiveTyT u) b) st) (krT P st)))
                    (ifzT (sub (flevelT (lamE (motiveTyT u) b) (stγ st)) (lit 1)) truePredCode
                      (appE (rzT (lamE (motiveTyT u) b) st) (krT P st))))
              (ifzT (sub (flevelT (lamE (motiveTyT u) b) (stγ st)) (lit 1)) param0Code
                (krLevelT (lamE (motiveTyT u) b) st)))) := by
  refine cases_zero_succ (by otype : Tm env Γ (sub (lit 2) (flevelT P (stγ st)))) (by otype) ?_ ?_
  · ointro_c hz; olift_c hfl; olift_c hkr_lam; olift_c hkr_app
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
    have hka := hkr_app.mp hz
    have hfl_app : Thm env Γc (sub (flevelT (appE (lamE (motiveTyT u.lift) b.lift) P.lift) (stγ st.lift)) (lit 1) =ₒ zero) := by
      unfold appE tagT; orw_ [flevelT_app, hfl, lit_sub 1 1]
    have hcl0 := Thm.allE (Thm.allE (rz_lvl_clamped_c (env := env)).weak0 (by otype : Tm env Γc (appE (lamE (motiveTyT u.lift) b.lift) P.lift))) (by otype : Tm env Γc st.lift)
    onorm_c at hcl0; have hcl := hcl0.mp hfl_app
    have hrz := Thm.conjE1 (by otype) (by otype) hcl
    have hvl := Thm.conjE2 (by otype) (by otype) hcl
    orw_ [krRzT_eta_pair (by otype) (by otype), hka, hrz, hvl, hfl, hz, lit_sub 1 1,
      applyLargeT_of_zero (by otype) (by otype) (by otype) hkr_lam]
    rw [show lit 1 = S zero from rfl]
    orw_ [ifzT_succ, ifzT_zero, ifzT_zero, ifzT_zero]
  · ointro_c; ointro_c hS; olift_c hu2
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
    have hpos : Thm env Γc (zero <ₒ sub (lit 2) (flevelT P.lift.lift (stγ st.lift.lift))) := by
      orw_ [hS]; exact zero_lt_succ (by otype)
    have h0 := isLargeBetaT_zero_of_fl3_smallArg (by otype) (by otype) (by otype)
      (flevelT_motiveTyT_u2 (by otype) (by otype) hu2) hpos
    exact krRzT_app_lam_normal (by otype) (by otype) (by otype) (by otype) h0

theorem AppCompatAll_iotaZeroLhsT_u2 {u : VExpr} (hu : Tm env Γ u) (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (AppCompatAll (iotaZeroLhsT u)) := by
  unfold AppCompatAll AppCompat; refine Thm.allI (Thm.allI (Thm.allI ?_)); onorm_c; olift_c hu2
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hu2
  orw_ [liftT_iotaZeroLhsT (by otype) (by otype) Obj.zeroTy]
  have hfl : Thm env Γc (flevelT (iotaZeroLhsT u.lift.lift.lift) (stγ (.bvar 1)) =ₒ lit 1) := by
    unfold iotaZeroLhsT
    orw_ [flevelT_lam, flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1,
      flevelT_lam, flevelT_lam, flevelT_app, flevelT_app, flevelT_app, flevelT_app, flevelT_recConstT_u2 (hu2 := hu2)]
  have hkr : Thm env Γc _ := krT_iotaZeroLhsT_u2 (by otype : Tm env Γc u.lift.lift.lift) (by otype : Tm env Γc (.bvar 1)) hu2
  have hlam0 : Thm env Γc (isParamMotiveLamT (krT (iotaZeroLhsT u.lift.lift.lift) (.bvar 1)) =ₒ zero) := by
    orw_ [hkr]; unfold iotaZeroLhsT; exact isParamMotiveLamT_zero_motive (by otype)
  have happ : Thm env Γc (sub (lit 2) (flevelT (.bvar 0) (stγ (.bvar 1))) =ₒ zero →ₒ
      krT (appE (iotaZeroLhsT u.lift.lift.lift) (.bvar 0)) (.bvar 1) =ₒ
        instT (snd (div 7 (instL1T (krT (iotaZeroLhsT u.lift.lift.lift) (.bvar 1)) (krLevelT (.bvar 0) (.bvar 1))))) (krT (.bvar 0) (.bvar 1)) zero) := by
    dsimp only [Γc] at hu2 hkr ⊢
    ointro_c hsub; olift_c hu2; olift_c hkr
    orw_ [krT_app_iotaZeroLhsT_u2 (by otype) (by otype) (by otype) hu2 hsub, hkr, instL1T_iotaZeroLhsT_param0 (by otype)]
  unfold iotaZeroLhsT at hfl hlam0 happ ⊢
  exact AppCompat_iota_u2_core (by otype) (by otype) (by otype) (by otype) hu2 hfl hlam0 happ

theorem AppCompatAll_iotaZeroRhsT_u2 {u : VExpr} (hu : Tm env Γ u) (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (AppCompatAll (iotaZeroRhsT u)) := by
  unfold AppCompatAll AppCompat; refine Thm.allI (Thm.allI (Thm.allI ?_)); onorm_c; olift_c hu2
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hu2
  orw_ [liftT_iotaZeroRhsT (by otype) (by otype) Obj.zeroTy]
  have hfl : Thm env Γc (flevelT (iotaZeroRhsT u.lift.lift.lift) (stγ (.bvar 1)) =ₒ lit 1) := by
    obtain ⟨hfl_b, _⟩ := krT_iotaZeroRhsBody_st1 (by otype : Tm env Γc (stγ (.bvar 1))) (bvarETy Obj.zeroTy)
      (by otype : Tm env Γc (stK (.bvar 1))) truePredCodeTy (by otype : Tm env Γc (stR (.bvar 1)))
      param0CodeTy (by otype : Tm env Γc (stV (.bvar 1))) (by otype : Tm env Γc (stSh (.bvar 1)))
    orw_ [stγ_pack] at hfl_b
    unfold iotaZeroRhsT; orw_ [flevelT_lam, flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1, hfl_b]
  have hkr : Thm env Γc _ := krT_iotaZeroRhsT_u2 (by otype : Tm env Γc u.lift.lift.lift) (by otype : Tm env Γc (.bvar 1)) hu2
  have hlam0 : Thm env Γc (isParamMotiveLamT (krT (iotaZeroRhsT u.lift.lift.lift) (.bvar 1)) =ₒ zero) := by
    orw_ [hkr]; unfold iotaZeroRhsT; exact isParamMotiveLamT_zero_motive (by otype)
  have happ : Thm env Γc (sub (lit 2) (flevelT (.bvar 0) (stγ (.bvar 1))) =ₒ zero →ₒ
      krT (appE (iotaZeroRhsT u.lift.lift.lift) (.bvar 0)) (.bvar 1) =ₒ
        instT (snd (div 7 (instL1T (krT (iotaZeroRhsT u.lift.lift.lift) (.bvar 1)) (krLevelT (.bvar 0) (.bvar 1))))) (krT (.bvar 0) (.bvar 1)) zero) := by
    dsimp only [Γc] at hu2 hkr ⊢
    ointro_c hsub; olift_c hu2; olift_c hkr
    orw_ [krT_app_iotaZeroRhsT_u2 (by otype) (by otype) (by otype) hu2 hsub, hkr, instL1T_iotaZeroRhsT_param0 (by otype)]
  unfold iotaZeroRhsT at hfl hlam0 happ ⊢
  exact AppCompat_iota_u2_core (by otype) (by otype) (by otype) (by otype) hu2 hfl hlam0 happ

theorem AppCompatAll_iotaSuccLhsT_u2 {u : VExpr} (hu : Tm env Γ u) (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (AppCompatAll (iotaSuccLhsT u)) := by
  unfold AppCompatAll AppCompat; refine Thm.allI (Thm.allI (Thm.allI ?_)); onorm_c; olift_c hu2
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hu2
  orw_ [liftT_iotaSuccLhsT (by otype) (by otype) Obj.zeroTy]
  have hfl : Thm env Γc (flevelT (iotaSuccLhsT u.lift.lift.lift) (stγ (.bvar 1)) =ₒ lit 1) := by
    unfold iotaSuccLhsT
    orw_ [flevelT_lam, flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1,
      flevelT_lam, flevelT_lam, flevelT_lam, flevelT_app, flevelT_app, flevelT_app, flevelT_app, flevelT_recConstT_u2 (hu2 := hu2)]
  have hkr : Thm env Γc _ := krT_iotaSuccLhsT_u2 (by otype : Tm env Γc u.lift.lift.lift) (by otype : Tm env Γc (.bvar 1)) hu2
  have hlam0 : Thm env Γc (isParamMotiveLamT (krT (iotaSuccLhsT u.lift.lift.lift) (.bvar 1)) =ₒ zero) := by
    orw_ [hkr]; unfold iotaSuccLhsT; exact isParamMotiveLamT_zero_motive (by otype)
  have happ : Thm env Γc (sub (lit 2) (flevelT (.bvar 0) (stγ (.bvar 1))) =ₒ zero →ₒ
      krT (appE (iotaSuccLhsT u.lift.lift.lift) (.bvar 0)) (.bvar 1) =ₒ
        instT (snd (div 7 (instL1T (krT (iotaSuccLhsT u.lift.lift.lift) (.bvar 1)) (krLevelT (.bvar 0) (.bvar 1))))) (krT (.bvar 0) (.bvar 1)) zero) := by
    dsimp only [Γc] at hu2 hkr ⊢
    ointro_c hsub; olift_c hu2; olift_c hkr
    orw_ [krT_app_iotaSuccLhsT_u2 (by otype) (by otype) (by otype) hu2 hsub, hkr, instL1T_iotaSuccLhsT_param0 (by otype)]
  unfold iotaSuccLhsT at hfl hlam0 happ ⊢
  exact AppCompat_iota_u2_core (by otype) (by otype) (by otype) (by otype) hu2 hfl hlam0 happ

theorem AppCompatAll_iotaSuccRhsT_u2 {u : VExpr} (hu : Tm env Γ u) (hu2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (AppCompatAll (iotaSuccRhsT u)) := by
  unfold AppCompatAll AppCompat; refine Thm.allI (Thm.allI (Thm.allI ?_)); onorm_c; olift_c hu2
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hu2
  orw_ [liftT_iotaSuccRhsT (by otype) (by otype) Obj.zeroTy]
  have hfl : Thm env Γc (flevelT (iotaSuccRhsT u.lift.lift.lift) (stγ (.bvar 1)) =ₒ lit 1) := by
    obtain ⟨hfl_b, _⟩ := krT_iotaSuccRhsBody_st1 (by otype : Tm env Γc u.lift.lift.lift) (by otype : Tm env Γc (stγ (.bvar 1))) (bvarETy Obj.zeroTy)
      (by otype : Tm env Γc (stK (.bvar 1))) truePredCodeTy (by otype : Tm env Γc (stR (.bvar 1)))
      param0CodeTy (by otype : Tm env Γc (stV (.bvar 1))) (by otype : Tm env Γc (stSh (.bvar 1))) hu2
    orw_ [stγ_pack] at hfl_b
    unfold iotaSuccRhsT; orw_ [flevelT_lam, flevelT_motiveTyT_u2 (hu2 := hu2), lit_sub 3 1, hfl_b]
  have hkr : Thm env Γc _ := krT_iotaSuccRhsT_u2 (by otype : Tm env Γc u.lift.lift.lift) (by otype : Tm env Γc (.bvar 1)) hu2
  have hlam0 : Thm env Γc (isParamMotiveLamT (krT (iotaSuccRhsT u.lift.lift.lift) (.bvar 1)) =ₒ zero) := by
    orw_ [hkr]; unfold iotaSuccRhsT; exact isParamMotiveLamT_zero_motive (by otype)
  have happ : Thm env Γc (sub (lit 2) (flevelT (.bvar 0) (stγ (.bvar 1))) =ₒ zero →ₒ
      krT (appE (iotaSuccRhsT u.lift.lift.lift) (.bvar 0)) (.bvar 1) =ₒ
        instT (snd (div 7 (instL1T (krT (iotaSuccRhsT u.lift.lift.lift) (.bvar 1)) (krLevelT (.bvar 0) (.bvar 1))))) (krT (.bvar 0) (.bvar 1)) zero) := by
    dsimp only [Γc] at hu2 hkr ⊢
    ointro_c hsub; olift_c hu2; olift_c hkr
    orw_ [krT_app_iotaSuccRhsT_u2 (by otype) (by otype) (by otype) hu2 hsub, hkr, instL1T_iotaSuccRhsT_param0 (by otype)]
  unfold iotaSuccRhsT at hfl hlam0 happ ⊢
  exact AppCompat_iota_u2_core (by otype) (by otype) (by otype) (by otype) hu2 hfl hlam0 happ

private theorem applyLargeT_eta_cancel {kf va ka : VExpr}
    (hkf : Tm env Γ kf) (hva : Tm env Γ va) (hka : Tm env Γ ka) :
    Thm env Γ (instT (instL1T (applyLargeT (liftT (lit 1) kf zero) param0Code (bvarE zero)) va) ka zero =ₒ
      applyLargeT kf va ka) := by
  have hiff := isParamMotiveLamT_liftT (litTy 1) hkf Obj.zeroTy
  refine cases_zero_succ (by otype : Tm env Γ (isParamMotiveLamT kf)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hiff
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
    have hzL := (Thm.conjE2 (by otype) (by otype) hiff).mp hz
    have ⟨hm4, _, _⟩ := isParamMotiveLamT_zero_elim (by otype : Tm env Γc kf.lift) hz
    have hsp := div_mod_spec (k := 7) (by decide) (by otype : Tm env Γc kf.lift)
    have heq : Thm env Γc (kf.lift =ₒ lamE (fst (div 7 kf.lift)) (snd (div 7 kf.lift))) := by
      unfold lamE tagT; orw_ [hm4, ← Obj.pair_fst_snd (by otype : Tm env Γc (div 7 kf.lift))] at hsp
      exact Thm.conjE1 (by otype) (by otype) hsp
    have hll : Thm env Γc (liftT (lit 1) kf.lift zero =ₒ
        lamE (liftT (lit 1) (fst (div 7 kf.lift)) zero) (liftT (lit 1) (snd (div 7 kf.lift)) (lit 1))) := by
      have h : Thm env Γc (liftT (lit 1) (lamE (fst (div 7 kf.lift)) (snd (div 7 kf.lift))) zero =ₒ
          lamE (liftT (lit 1) (fst (div 7 kf.lift)) zero) (liftT (lit 1) (snd (div 7 kf.lift)) (lit 1))) := by
        unfold lamE tagT; exact liftT_lam (litTy 1) (by otype) (by otype) Obj.zeroTy
      orw_ [← heq] at h; exact h
    have hsbL : Thm env Γc (snd (div 7 (liftT (lit 1) kf.lift zero)) =ₒ liftT (lit 1) (snd (div 7 kf.lift)) (lit 1)) := by
      orw_ [hll]; unfold lamE; orw_ [div_tag (k := 7) (by decide) (by otype) (litTy 4) (lit_lt (by decide)), snd_pair (by otype) (by otype)]
    have hsbV : Thm env Γc (snd (div 7 (instL1T kf.lift va.lift)) =ₒ instL1T (snd (div 7 kf.lift)) va.lift) := by
      have hi := instL1T_lam (by otype : Tm env Γc (fst (div 7 kf.lift))) (by otype : Tm env Γc (snd (div 7 kf.lift))) (by otype : Tm env Γc va.lift)
      orw_ [← heq] at hi
      orw_ [hi]; unfold lamE; orw_ [div_tag (k := 7) (by decide) (by otype) (litTy 4) (lit_lt (by decide)), snd_pair (by otype) (by otype)]
    orw_ [applyLargeT_of_zero (by otype) param0CodeTy (bvarETy Obj.zeroTy) hzL,
      applyLargeT_of_zero (by otype) (by otype) (by otype) hz,
      instL1T_param0 (by otype), hsbL, instT_liftT1_bvar0 (by otype), hsbV]
  · ointro_c; ointro_c hS; olift_c hiff
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
    have hpos : Thm env Γc (zero <ₒ isParamMotiveLamT kf.lift.lift) := by orw_ [hS]; exact zero_lt_succ (by otype)
    have hposL : Thm env Γc (zero <ₒ isParamMotiveLamT (liftT (lit 1) kf.lift.lift zero)) := by
      dsimp only [Γc] at hiff hS ⊢
      refine cases_zero_succ (by otype : Tm env _ (isParamMotiveLamT (liftT (lit 1) kf.lift.lift zero))) (by otype) ?_ ?_
      · ointro_c hzL; olift_c hiff; olift_c hS
        have hz := (Thm.conjE1 (by otype) (by otype) hiff).mp hzL
        orw_ [hS] at hz; exact Thm.exfalso ((zero_ne_succ (by otype)).mp (Thm.symm (by otype) Obj.zeroTy hz)) (by otype)
      · ointro_c; ointro_c hSL; orw_ [hSL]; exact zero_lt_succ (by otype)
    orw_ [applyLargeT_of_pos (by otype) param0CodeTy (bvarETy Obj.zeroTy) hposL,
      applyLargeT_of_pos (by otype) (by otype) (by otype) hpos,
      instL1T_param0 (by otype), instL1T_app (by otype) (by otype) (by otype),
      instL1T_bvar Obj.zeroTy (by otype), instL1T_liftT (litTy 1) (by otype) Obj.zeroTy (by otype),
      instT_appE (by otype) (by otype) (by otype) Obj.zeroTy,
      instT_liftT_self (by otype) (by otype) Obj.zeroTy,
      instT_bvarE_eq (by otype) Obj.zeroTy, liftT_zero_n (by otype) Obj.zeroTy]

set_option maxHeartbeats 6000000 in
/-- Universal `AppCompatAll` for any large-motive eta-expansion `lamE D (appE (liftT 1 e 0) (bvarE 0))`
where `D` is a large motive (`0 < isLargeT D`, `flevelT D = 3`, `krT D = motiveTyT param0Code`),
`flevelT e = 1`, and `e` satisfies `AppCompatAll`. -/
theorem AppCompatAll_eta_large {D e : VExpr} (hD : Tm env Γ D) (he : Tm env Γ e)
    (hlgD : Thm env Γ (∀ₒ m, ∀ₒ γ, zero <ₒ isLargeT (liftT m D.lift.lift zero) γ))
    (hflD : Thm env Γ (∀ₒ m, ∀ₒ γ, flevelT (liftT m D.lift.lift zero) γ =ₒ lit 3))
    (hkrD : Thm env Γ (∀ₒ m, ∀ₒ st, krT (liftT m D.lift.lift zero) st =ₒ motiveTyT param0Code))
    (hfle : Thm env Γ (∀ₒ m, ∀ₒ γ, flevelT (liftT m e.lift.lift zero) γ =ₒ lit 1))
    (hace : Thm env Γ (AppCompatAll e)) :
    Thm env Γ (AppCompatAll (lamE D (appE (liftT (lit 1) e zero) (bvarE zero)))) := by
  unfold AppCompatAll AppCompat; refine Thm.allI (Thm.allI (Thm.allI ?_)); onorm_c
  olift_c hlgD; olift_c hflD; olift_c hkrD; olift_c hfle; olift_c hace
  -- ctx: 0:x, 1:st, 2:m
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hlgD
  have hlift_eta : Thm env Γc (liftT (.bvar 2) (lamE D.lift.lift.lift (appE (liftT (lit 1) e.lift.lift.lift zero) (bvarE zero))) zero =ₒ
      lamE (liftT (.bvar 2) D.lift.lift.lift zero) (appE (liftT (lit 1) (liftT (.bvar 2) e.lift.lift.lift zero) zero) (bvarE zero))) := by
    have hll : Thm env Γc (liftT (.bvar 2) (lamE D.lift.lift.lift (appE (liftT (lit 1) e.lift.lift.lift zero) (bvarE zero))) zero =ₒ
        lamE (liftT (.bvar 2) D.lift.lift.lift zero)
             (appE (liftT (.bvar 2) (liftT (lit 1) e.lift.lift.lift zero) (lit 1)) (liftT (.bvar 2) (bvarE zero) (lit 1)))) := by
      unfold lamE appE tagT
      orw_ [liftT_lam (by otype) (by otype) (by otype) Obj.zeroTy]
      rw [show S zero = lit 1 from rfl]
      orw_ [liftT_app (by otype) (by otype) (by otype) (litTy 1)]
    have hcomm : Thm env Γc (liftT (.bvar 2) (liftT (lit 1) e.lift.lift.lift zero) (lit 1) =ₒ
        liftT (lit 1) (liftT (.bvar 2) e.lift.lift.lift zero) zero) := by
      have h := liftT_liftT_comm (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc e.lift.lift.lift) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy)
      rw [show S zero = lit 1 from rfl] at h; exact Thm.symm (by otype) (by otype) h
    have hb0 : Thm env Γc (liftT (.bvar 2) (bvarE zero) (lit 1) =ₒ bvarE zero) :=
      liftT_bvarE_lt (by otype) Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy)
    orw_ [hll, hcomm, hb0]
  orw_ [hlift_eta]
  have hlgD' := Thm.allE (Thm.allE hlgD (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (stγ (.bvar 1))); onorm_c at hlgD'
  have hflD' := Thm.allE (Thm.allE hflD (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (stγ (.bvar 1))); onorm_c at hflD'
  have hkrD' := Thm.allE (Thm.allE hkrD (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at hkrD'
  have hfle' := Thm.allE (Thm.allE hfle (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (stγ (.bvar 1))); onorm_c at hfle'
  have hfl_eta : Thm env Γc (flevelT (lamE (liftT (.bvar 2) D.lift.lift.lift zero)
      (appE (liftT (lit 1) (liftT (.bvar 2) e.lift.lift.lift zero) zero) (bvarE zero))) (stγ (.bvar 1)) =ₒ lit 1) := by
    unfold lamE appE tagT
    orw_ [flevelT_lam, flevelT_app, flevelT_lift1_zero, hfle']
  have hlift_e1 : Thm env Γc (liftT (lit 1) (liftT (.bvar 2) e.lift.lift.lift zero) zero =ₒ liftT (S (.bvar 2)) e.lift.lift.lift zero) :=
    liftT_liftT_absorb (by otype : Tm env Γc (.bvar 2)) (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
  dsimp only [Γc] at hlgD' hflD' hkrD' hfle' hfl_eta hlift_e1
  refine cases_zero_succ (by otype : Tm env _ (sub (lit 2) (flevelT (.bvar 0) (stγ (.bvar 1))))) (by otype) ?_ ?_
  · ointro_c hsub; olift_c hlgD'; olift_c hflD'; olift_c hkrD'; olift_c hfle'; olift_c hfl_eta; olift_c hlift_e1; olift_c hace
    -- ctx: 0:hsub, 1:x, 2:st, 3:m
    let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) hsub
    let D0 := liftT (.bvar 3) D.lift.lift.lift.lift zero
    let e0 := liftT (.bvar 3) e.lift.lift.lift.lift zero
    have hlgB := isLargeBetaT_pos_of_largeArg (by otype : Tm env Γ0 D0) (by otype : Tm env Γ0 (.bvar 1)) (by otype : Tm env Γ0 (stγ (.bvar 2))) hlgD' hsub
    let stB := packSt (S (pair (lit 2) (stγ (.bvar 2))))
      (S (pair (krT (.bvar 1) (.bvar 2)) (stK (.bvar 2))))
      (S (pair (rzT (.bvar 1) (.bvar 2)) (stR (.bvar 2))))
      (S (pair (krLevelT (.bvar 1) (.bvar 2)) (stV (.bvar 2)))) (stSh (.bvar 2))
    have hLHS1 : Thm env Γ0 (krRzT (appE (lamE D0 (appE (liftT (lit 1) e0 zero) (bvarE zero))) (.bvar 1)) (.bvar 2) =ₒ
        krRzT (appE (liftT (lit 1) e0 zero) (bvarE zero)) stB) := by
      dsimp only [stB, D0, e0]; orw_ [krRzT_app_largeBeta (hlg := hlgB), hflD', lit_sub 3 1]
    have hAppB := Thm.allE (Thm.allE (Thm.allE hace (STy (by otype : Tm env Γ0 (.bvar 3)))) (by otype : Tm env Γ0 stB)) (bvarETy Obj.zeroTy)
    onorm_c at hAppB
    orw_ [← hlift_e1] at hAppB
    have hfl_eB : Thm env Γ0 (flevelT (liftT (lit 1) e0 zero) (stγ stB) =ₒ lit 1) := by
      dsimp only [stB, e0]; orw_ [stγ_pack, flevelT_lift1_zero, hfle']
    have hfl_b0B : Thm env Γ0 (flevelT (bvarE zero) (stγ stB) =ₒ lit 2) := by
      dsimp only [stB]; unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, stγ_pack, flevelT_bvar0, nthLvlT_zero_cons]
    have hkr_eB : Thm env Γ0 (krT (liftT (lit 1) e0 zero) stB =ₒ krT e0 (.bvar 2)) := by
      have h1 := krRzT_lift1_zero (by otype : Tm env Γ0 e0) (litTy 2) (by otype : Tm env Γ0 (krT (.bvar 1) (.bvar 2)))
        (by otype : Tm env Γ0 (rzT (.bvar 1) (.bvar 2))) (by otype : Tm env Γ0 (krLevelT (.bvar 1) (.bvar 2)))
        (by otype : Tm env Γ0 (stγ (.bvar 2))) (by otype : Tm env Γ0 (stK (.bvar 2)))
        (by otype : Tm env Γ0 (stR (.bvar 2))) (by otype : Tm env Γ0 (stV (.bvar 2))) (by otype : Tm env Γ0 (stSh (.bvar 2)))
      orw_ [← packSt_eta (by otype : Tm env Γ0 (.bvar 2))] at h1
      exact krT_congr_krRzT (by otype) (by otype) (by otype) (by otype) h1
    have hkr_b0B : Thm env Γ0 (krT (bvarE zero) stB =ₒ krT (.bvar 1) (.bvar 2)) := by
      dsimp only [stB]; orw_ [krT_bvar, stγ_pack, stK_pack, stSh_pack, nthLvlT_zero_cons]
      rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ, nthBvarT_zero_cons]
    have hvl_b0B : Thm env Γ0 (krLevelT (bvarE zero) stB =ₒ krLevelT (.bvar 1) (.bvar 2)) := by
      dsimp only [stB]; orw_ [krLevelT_bvar, stγ_pack, stV_pack, nthLvlT_zero_cons, lit_sub 2 1]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, nthExprT_zero_cons]
    have hLHS : Thm env Γ0 (krRzT (appE (lamE D0 (appE (liftT (lit 1) e0 zero) (bvarE zero))) (.bvar 1)) (.bvar 2) =ₒ
        pair (pair (applyLargeT (krT e0 (.bvar 2)) (krLevelT (.bvar 1) (.bvar 2)) (krT (.bvar 1) (.bvar 2))) truePredCode) param0Code) := by
      dsimp only [D0, e0] at hLHS1 hfl_eB hkr_eB ⊢
      orw_ [hLHS1, hAppB, hfl_eB, hfl_b0B, lit_sub 2 2, lit_sub 1 1, hkr_eB, hkr_b0B, hvl_b0B]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_zero, ifzT_zero, ifzT_zero]
    -- Now evaluate `krT (eta D0 e0) st` using `AppCompatAll e` at `extSt D0 st`:
    have hAppE := Thm.allE (Thm.allE (Thm.allE hace (STy (by otype : Tm env Γ0 (.bvar 3)))) (by otype : Tm env Γ0 (extSt D0 (.bvar 2)))) (bvarETy Obj.zeroTy)
    onorm_c at hAppE; orw_ [← hlift_e1] at hAppE
    have hγE : Thm env Γ0 (stγ (extSt D0 (.bvar 2)) =ₒ S (pair (lit 2) (stγ (.bvar 2)))) := by
      unfold extSt; orw_ [stγ_pack, hflD', lit_sub 3 1]
    have hfl_eE : Thm env Γ0 (flevelT (liftT (lit 1) e0 zero) (stγ (extSt D0 (.bvar 2))) =ₒ lit 1) := by
      orw_ [hγE, flevelT_lift1_zero, hfle']
    have hfl_b0E : Thm env Γ0 (flevelT (bvarE zero) (stγ (extSt D0 (.bvar 2))) =ₒ lit 2) := by
      unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero, hγE, flevelT_bvar0, nthLvlT_zero_cons]
    have hkr_b0E : Thm env Γ0 (krT (bvarE zero) (extSt D0 (.bvar 2)) =ₒ bvarE zero) := by
      unfold extSt; orw_ [krT_bvar, stγ_pack, stK_pack, stSh_pack, hflD', lit_sub 3 1, nthLvlT_zero_cons]
      rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ, nthBvarT_zero_cons]
    have hvl_b0E : Thm env Γ0 (krLevelT (bvarE zero) (extSt D0 (.bvar 2)) =ₒ param0Code) := by
      unfold extSt; orw_ [krLevelT_bvar, stγ_pack, stV_pack, hflD', lit_sub 3 1, nthLvlT_zero_cons, lit_sub 2 1]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, nthExprT_zero_cons]
    have hkr_bodyE : Thm env Γ0 (krT (appE (liftT (lit 1) e0 zero) (bvarE zero)) (extSt D0 (.bvar 2)) =ₒ
        applyLargeT (liftT (lit 1) (krT e0 (.bvar 2)) zero) param0Code (bvarE zero)) := by
      dsimp only [D0, e0] at hAppE hfl_eE hfl_b0E hvl_b0E hkr_b0E ⊢
      have hk := krT_of_krRzT_app_norm (by otype) (bvarETy Obj.zeroTy) (by otype) (by otype) hAppE
      orw_ [hk, hfl_eE, hfl_b0E, lit_sub 2 2, ifzT_zero, krT_lift1_ext (by otype) (by otype) (by otype), hvl_b0E, hkr_b0E]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
    have hfl_bodyE : Thm env Γ0 (flevelT (appE (liftT (lit 1) e0 zero) (bvarE zero)) (S (pair (lit 2) (stγ (.bvar 2)))) =ₒ lit 1) := by
      unfold appE tagT; orw_ [flevelT_app, flevelT_lift1_zero, hfle']
    have hkr_eta : Thm env Γ0 (krT (lamE D0 (appE (liftT (lit 1) e0 zero) (bvarE zero))) (.bvar 2) =ₒ
        lamE (motiveTyT param0Code) (applyLargeT (liftT (lit 1) (krT e0 (.bvar 2)) zero) param0Code (bvarE zero))) := by
      orw_ [krT_lam (by otype) (by otype) (by otype), hflD', lit_sub 3 1, hfl_bodyE, hkrD', hkr_bodyE]
      rw [show lit 1 = S zero from rfl, show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ, ifzT_succ]
    have hlam0 : Thm env Γ0 (isParamMotiveLamT (krT (lamE D0 (appE (liftT (lit 1) e0 zero) (bvarE zero))) (.bvar 2)) =ₒ zero) := by
      orw_ [hkr_eta]; exact isParamMotiveLamT_zero_motive (by otype)
    have hRHS_app : Thm env Γ0 (applyLargeT (krT (lamE D0 (appE (liftT (lit 1) e0 zero) (bvarE zero))) (.bvar 2))
        (krLevelT (.bvar 1) (.bvar 2)) (krT (.bvar 1) (.bvar 2)) =ₒ
        applyLargeT (krT e0 (.bvar 2)) (krLevelT (.bvar 1) (.bvar 2)) (krT (.bvar 1) (.bvar 2))) := by
      orw_ [applyLargeT_of_zero (by otype) (by otype) (by otype) hlam0, hkr_eta,
        instL1T_lam (by otype) (by otype) (by otype)]
      unfold lamE
      orw_ [div_tag (k := 7) (by decide) (by otype) (litTy 4) (lit_lt (by decide)), snd_pair (by otype) (by otype),
        applyLargeT_eta_cancel (by otype) (by otype) (by otype)]
    dsimp only [D0, e0] at hLHS hRHS_app ⊢
    orw_ [hLHS, hfl_eta, hsub, lit_sub 1 1, hRHS_app]
    rw [show lit 1 = S zero from rfl]
    orw_ [ifzT_succ, ifzT_zero, ifzT_zero, ifzT_zero]
  · ointro_c; ointro_c hS; olift_c hflD'
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
    have hpos : Thm env Γc (zero <ₒ sub (lit 2) (flevelT (.bvar 2) (stγ (.bvar 3)))) := by
      orw_ [hS]; exact zero_lt_succ (by otype)
    have h0 := isLargeBetaT_zero_of_fl3_smallArg (by otype) (by otype) (by otype) hflD' hpos
    exact krRzT_app_lam_normal (by otype) (by otype) (by otype) (by otype) h0

end IotaLargeCompat


end Incomplete.RealizeObj
