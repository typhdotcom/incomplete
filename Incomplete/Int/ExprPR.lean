import Incomplete.Int.CertRules
import Incomplete.Int.Bimodal

/-!
# Object-level expression and context operations

Reusable `Obj`-level machinery for encoded `VExpr`s and contexts (`encList encExpr`):
- `pair_fst_snd`, `zero_or_succ`, `cases_expr`, `expr_ind` (7-way constructor induction);
- `lookT` step equations (`lookT_zero`, `lookT_cons_zero`, `lookT_cons_succ_*`);
- `liftT`/`instT` commutation identities;
- `liftT_tmplE` and `instT_tmplE` for `ClosedN` template expressions;
- `insCtxC`/`insCtxT` and `delCtxC`/`delCtxT` with `lookT` equations.
-/

namespace Incomplete.ExprPR
open Lean4Lean
open VExpr Typing Obj PR CertRules

/-! ### Context insertion and deletion `PR` codes -/

/-- History lookup in `covPC step` (parameter in `var 0`, key in `var 1`, history in `var 2`). -/
def histAtP (c : PR) : PR := nthC (var 2) (leq (leq (var 1) (num 1)) c)

@[obnd_le] theorem bnd_histAtP_le {c : PR} {m : Nat} (h3 : 3 ≤ m) (hc : bnd c ≤ m) :
    bnd (histAtP c) ≤ m := by
  unfold histAtP; obnd

/-- `insCtxStep` (vars: `0 = D`, `1 = pair g k`, `2 = hist`):
inserts `D` at index `k` of context `g`, lifting entries above `k` by `1`. -/
def insCtxStep : PR :=
  let g := fstC (var 1)
  let k := sndC (var 1)
  let prev := histAtP (cpair (sndC (leq g (num 1))) (leq k (num 1)))
  ifz k (PR.succ (cpair (var 0) g)) <|
  ifz g (num 0) <|
  PR.succ (cpair (liftP (num 1) (fstC (leq g (num 1))) (leq k (num 1))) prev)

def insCtxC : PR := comp2 (covPC insCtxStep) (cpair (var 1) (var 2)) (var 0)

abbrev insCtxT (D g k : VExpr) : VExpr := ev insCtxC [D, g, k]

/-- `delCtxStep` (vars: `0 = a`, `1 = pair g k`, `2 = hist`):
deletes index `k` of context `g`, instantiating entries above `k` with `a`. -/
def delCtxStep : PR :=
  let g := fstC (var 1)
  let k := sndC (var 1)
  let prev := histAtP (cpair (sndC (leq g (num 1))) (leq k (num 1)))
  ifz g (num 0) <|
  ifz k (sndC (leq g (num 1))) <|
  PR.succ (cpair (instP (fstC (leq g (num 1))) (var 0) (leq k (num 1))) prev)

def delCtxC : PR := comp2 (covPC delCtxStep) (cpair (var 1) (var 2)) (var 0)

abbrev delCtxT (a g k : VExpr) : VExpr := ev delCtxC [a, g, k]

theorem bnd_insCtxStep : bnd insCtxStep ≤ 3 := by
  have := bnd_liftC; unfold insCtxStep liftP; obnd

theorem bnd_covPC_insCtxStep : bnd (covPC insCtxStep) ≤ 2 := by
  have := bnd_insCtxStep; obnd

theorem bnd_insCtxC : bnd insCtxC ≤ 3 := by
  unfold insCtxC
  refine bnd_comp2_le (bnd_const_le bnd_covPC_insCtxStep (by decide)) ?_ ?_ <;> obnd

theorem bnd_delCtxStep : bnd delCtxStep ≤ 3 := by
  have := bnd_instC; unfold delCtxStep instP; obnd

theorem bnd_covPC_delCtxStep : bnd (covPC delCtxStep) ≤ 2 := by
  have := bnd_delCtxStep; obnd

theorem bnd_delCtxC : bnd delCtxC ≤ 3 := by
  unfold delCtxC
  refine bnd_comp2_le (bnd_const_le bnd_covPC_delCtxStep (by decide)) ?_ ?_ <;> obnd

section
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

/-! ### Basic `Obj` arithmetic & pairing helpers -/

theorem belowTy {P : VExpr} (hP : env.HasType (nat :: Γ) P (.sort .zero)) :
    env.HasType (nat :: Γ) (below P) (.sort .zero) :=
  allTy (impTy (by otype) (liftN11Ty (A := nat) hP))

theorem pair_fst_snd {a : VExpr} (ha : Tm env Γ a) :
    Thm env Γ (pair (fst a) (snd a) =ₒ a) := by
  have hsp := triRoot_spec ha
  have hlo : Thm env Γ (tri (triRoot a) ≤ₒ a) := Thm.conjE1 (by otype) (by otype) hsp
  have hhi : Thm env Γ (a <ₒ tri (S (triRoot a))) := Thm.conjE2 (by otype) (by otype) hsp
  have hsnd_le : Thm env Γ (snd a ≤ₒ triRoot a) := by
    have h1 : Thm env Γ (a <ₒ add (tri (triRoot a)) (S (triRoot a))) := by
      orw [← tri_succ (by otype)]; exact hhi
    have h2 : Thm env Γ (add (tri (triRoot a)) (sub a (tri (triRoot a))) =ₒ a) :=
      add_sub_of_le (by otype) ha hlo
    have h3 : Thm env Γ (S (add (tri (triRoot a)) (sub a (tri (triRoot a)))) ≤ₒ
        add (tri (triRoot a)) (S (triRoot a))) := by
      orw [h2]; exact h1
    have h4 : Thm env Γ (S (sub a (tri (triRoot a))) ≤ₒ S (triRoot a)) := by
      refine le_of_add_le_add_left (by otype : Tm env Γ (S (sub a (tri (triRoot a)))))
        (by otype : Tm env Γ (S (triRoot a))) (by otype : Tm env Γ (tri (triRoot a))) ?_
      orw [add_succ (by otype) (by otype)]; exact h3
    orw [snd_eq ha]
    exact le_of_succ_le_succ (by otype) (by otype) h4
  have hsum : Thm env Γ (add (fst a) (snd a) =ₒ triRoot a) := by
    orw [fst_eq ha, add_comm (a := sub (triRoot a) (snd a))]
    exact add_sub_of_le (by otype) (by otype) hsnd_le
  orw [pair_eq (by otype) (by otype), hsum, snd_eq ha]
  exact add_sub_of_le (by otype) ha hlo

theorem fst_le {a : VExpr} (ha : Tm env Γ a) : Thm env Γ (fst a ≤ₒ a) := by
  have h := le_pair_left (by otype : Tm env Γ (fst a)) (by otype : Tm env Γ (snd a))
  have he := pair_fst_snd ha
  have h1 := Thm.subst (M := fst a.lift ≤ₒ .bvar 0) (by otype) he (by otype) ha (by onorm at h ⊢; exact h)
  onorm at h1; exact h1

theorem snd_le {a : VExpr} (ha : Tm env Γ a) : Thm env Γ (snd a ≤ₒ a) := by
  have h := le_pair_right (by otype : Tm env Γ (fst a)) (by otype : Tm env Γ (snd a))
  have he := pair_fst_snd ha
  have h1 := Thm.subst (M := snd a.lift ≤ₒ .bvar 0) (by otype) he (by otype) ha (by onorm at h ⊢; exact h)
  onorm at h1; exact h1

theorem zero_or_succ_c : Thm env [] (∀ₒ n, n =ₒ zero ∨ₒ ∃ₒ m, n =ₒ S m) := by
  oind
  · exact Thm.disjI1 (by otype) (by otype) (by orefl)
  · ointro h
    refine Thm.disjI2 (by otype) (by otype) ?_
    refine Thm.exI (by otype) (by otype : Tm env _ (.bvar 1)) ?_
    onorm; orefl

theorem zero_or_succ {n : VExpr} (hn : Tm env Γ n) :
    Thm env Γ (n =ₒ zero ∨ₒ ∃ₒ m, n.lift =ₒ S m) := by
  have h := Thm.allE (zero_or_succ_c.weak0 (Γ := Γ)) hn
  onorm at h; exact h

theorem cases_zero_succ {n Q : VExpr} (hn : Tm env Γ n) (hQ : env.HasType Γ Q (.sort .zero))
    (h0 : Thm env Γ (imp (n =ₒ zero) Q))
    (hs : Thm env Γ (∀ₒ m, imp (n.lift =ₒ S (.bvar 0)) Q.lift)) :
    Thm env Γ Q := by
  refine Thm.disjE (by otype) (by otype) hQ (zero_or_succ hn) ?_ ?_
  · have h0' := h0.weak (A := n =ₒ zero); onorm at h0'
    have hh := Thm.hyp (env := env) (Γ := (n =ₒ zero) :: Γ) .zero; onorm at hh
    exact h0'.mp hh
  · have hex : Thm env ((∃ₒ m, n.lift =ₒ S m) :: Γ) (∃ₒ m, n.lift.lift =ₒ S m) := by
      have hh := Thm.hyp (env := env) (Γ := (∃ₒ m, n.lift =ₒ S m) :: Γ) .zero
      onorm at hh; exact hh
    refine Thm.exEHT (by otype) (weakTy hQ) hex fun hmT heq => ?_
    let Δ := (n.lift.lift =ₒ S (.bvar 0)) :: nat :: (∃ₒ m, n.lift =ₒ S m) :: Γ
    have hs2 := ((hs.weak (A := ∃ₒ m, n.lift =ₒ S m)).weak (A := nat)).weak
      (A := n.lift.lift =ₒ S (.bvar 0))
    onorm at hs2
    have hsp := Thm.allE hs2 hmT
    onorm at hsp
    have heq' : Thm env Δ (n.lift.lift.lift =ₒ S (.bvar 1)) := by onorm at heq; exact heq
    exact hsp.mp heq'

theorem trichotomy {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Thm env Γ (a <ₒ b ∨ₒ (a =ₒ b ∨ₒ b <ₒ a)) := by
  refine Thm.disjE (by otype) (by otype) (by otype) (lt_or_ge ha hb) ?_ ?_
  · onorm
    refine Thm.disjI1 (by otype) (by otype) ?_
    have hh := Thm.hyp (env := env) (Γ := (a <ₒ b) :: Γ) .zero; onorm at hh; exact hh
  · onorm
    refine Thm.disjI2 (by otype) (by otype) ?_
    have hh : Thm env ((b ≤ₒ a) :: Γ) (b.lift ≤ₒ a.lift) := by
      have h0 := Thm.hyp (env := env) (Γ := (b ≤ₒ a) :: Γ) .zero; onorm at h0; exact h0
    refine Thm.disjE (by otype) (by otype) (by otype) (eq_or_lt_of_le (weakNat hb) (weakNat ha) hh) ?_ ?_
    · onorm
      refine Thm.disjI1 (by otype) (by otype) ?_
      have h0 := Thm.hyp (env := env) (Γ := (b.lift =ₒ a.lift) :: (b ≤ₒ a) :: Γ) .zero
      onorm at h0; exact Thm.symm (by otype) (by otype) h0
    · onorm
      refine Thm.disjI2 (by otype) (by otype) ?_
      have h0 := Thm.hyp (env := env) (Γ := (b.lift <ₒ a.lift) :: (b ≤ₒ a) :: Γ) .zero
      onorm at h0; exact h0

theorem lit_one_eq : lit 1 = S zero := rfl

theorem sub_one_succ {a : VExpr} (ha : Tm env Γ a) :
    Thm env Γ (sub (S a) (lit 1) =ₒ a) := by
  rw [lit_one_eq]
  orw [succ_sub_succ ha Obj.zeroTy, sub_zero ha]

theorem succ_sub_one_of_pos {a : VExpr} (ha : Tm env Γ a) (h : Thm env Γ (zero <ₒ a)) :
    Thm env Γ (S (sub a (lit 1)) =ₒ a) := by
  have hle : Thm env Γ (lit 1 ≤ₒ a) := by rw [lit_one_eq]; exact h
  have h1 := add_sub_of_le (litTy 1) ha hle
  rw [lit_one_eq] at h1 ⊢
  orw [succ_add Obj.zeroTy (by otype), zero_add (by otype)] at h1
  exact h1

theorem sub_add_sub_comm {a b c : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c)
    (h : Thm env Γ (add b c ≤ₒ a)) :
    Thm env Γ (sub (sub a b) c =ₒ sub a (add b c)) := by
  have h1 := add_sub_of_le (by otype : Tm env Γ (add b c)) ha h
  generalize hX : sub a (add b c) = X at h1 ⊢
  have hXT : Tm env Γ X := by subst hX; otype
  have h2 : Thm env Γ (add b (add c X) =ₒ a) := by oring [h1]
  have h3 : Thm env Γ (sub a b =ₒ add c X) := by
    orw [← h2, add_comm (a := b), add_sub_cancel (by otype) hb]
  orw [h3, add_comm (a := c), add_sub_cancel hXT hc]

theorem add_one_eq_succ {a : VExpr} (ha : Tm env Γ a) :
    Thm env Γ (add (lit 1) a =ₒ S a) := by
  rw [lit_one_eq]
  orw [succ_add Obj.zeroTy ha, zero_add ha]

theorem lt_sub_iff_add_lt {a b c : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c)
    (hbc : Thm env Γ (b ≤ₒ c)) :
    Thm env Γ (a <ₒ sub c b) ↔ Thm env Γ (add b a <ₒ c) := by
  constructor
  · intro h
    have h1 := add_le_add_left (STy ha) (by otype) hb h
    orw [add_succ hb ha, add_sub_of_le hb hc hbc] at h1
    exact h1
  · intro h
    have h1 : Thm env Γ (add b (S a) ≤ₒ add b (sub c b)) := by
      orw [add_succ hb ha, add_sub_of_le hb hc hbc]; exact h
    exact le_of_add_le_add_left (STy ha) (by otype) hb h1

theorem le_sub_iff_add_le {a b c : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c)
    (hbc : Thm env Γ (b ≤ₒ c)) :
    Thm env Γ (sub c b ≤ₒ a) ↔ Thm env Γ (c ≤ₒ add b a) := by
  constructor
  · intro h
    have h1 := add_le_add_left (by otype) ha hb h
    orw [add_sub_of_le hb hc hbc] at h1
    exact h1
  · intro h
    have h1 : Thm env Γ (add b (sub c b) ≤ₒ add b a) := by
      orw [add_sub_of_le hb hc hbc]; exact h
    exact le_of_add_le_add_left (by otype) ha hb h1

/-! ### 7-way constructor case split on encoded expressions -/

theorem cases_expr {e Q : VExpr} (he : Tm env Γ e) (hQ : env.HasType Γ Q (.sort .zero))
    (h0 : Thm env Γ (∀ₒ i, imp (e.lift =ₒ mul (lit 7) (.bvar 0)) Q.lift))
    (h1 : Thm env Γ (∀ₒ u, imp (e.lift =ₒ add (mul (lit 7) (.bvar 0)) (lit 1)) Q.lift))
    (h2 : Thm env Γ (∀ₒ p, imp (e.lift =ₒ add (mul (lit 7) (.bvar 0)) (lit 2)) Q.lift))
    (h3 : Thm env Γ (∀ₒ f, ∀ₒ a, imp (e.lift.lift =ₒ add (mul (lit 7) (pair (.bvar 1) (.bvar 0))) (lit 3))
      (imp (.bvar 1 <ₒ e.lift.lift) (imp (.bvar 0 <ₒ e.lift.lift) Q.lift.lift))))
    (h4 : Thm env Γ (∀ₒ A, ∀ₒ b, imp (e.lift.lift =ₒ add (mul (lit 7) (pair (.bvar 1) (.bvar 0))) (lit 4))
      (imp (.bvar 1 <ₒ e.lift.lift) (imp (.bvar 0 <ₒ e.lift.lift) Q.lift.lift))))
    (h5 : Thm env Γ (∀ₒ A, ∀ₒ b, imp (e.lift.lift =ₒ add (mul (lit 7) (pair (.bvar 1) (.bvar 0))) (lit 5))
      (imp (.bvar 1 <ₒ e.lift.lift) (imp (.bvar 0 <ₒ e.lift.lift) Q.lift.lift))))
    (h6 : Thm env Γ (∀ₒ s, ∀ₒ i, ∀ₒ e0,
      imp (e.lift.lift.lift =ₒ add (mul (lit 7) (pair (.bvar 2) (pair (.bvar 1) (.bvar 0)))) (lit 6))
      (imp (.bvar 0 <ₒ e.lift.lift.lift) Q.lift.lift.lift))) :
    Thm env Γ Q := by
  have hdm := div_mod_spec (k := 7) (by decide) he
  have hdmeq : Thm env Γ (e =ₒ add (mul (lit 7) (div 7 e)) (mod 7 e)) :=
    Thm.conjE1 (by otype) (by otype) hdm
  have hdmlt : Thm env Γ (mod 7 e <ₒ lit 7) :=
    Thm.conjE2 (by otype) (by otype) hdm
  refine Bimodal.cases_lt_lit 7 (by otype) hQ hdmlt fun t ht => ?_
  refine Thm.lamI (by otype) ?_
  have hr : Thm env ((mod 7 e =ₒ lit t) :: Γ) (mod 7 e.lift =ₒ lit t) := by
    have hh := Thm.hyp (env := env) (Γ := (mod 7 e =ₒ lit t) :: Γ) .zero; onorm at hh; exact hh
  have heq : Thm env ((mod 7 e =ₒ lit t) :: Γ) (e.lift =ₒ add (mul (lit 7) (div 7 e.lift)) (lit t)) := by
    have hd := hdmeq.weak (A := mod 7 e =ₒ lit t); onorm at hd
    orw [← hr]; exact hd
  let p := div 7 e.lift
  have hp : Tm env ((mod 7 e =ₒ lit t) :: Γ) p := by otype
  have hfp : Tm env ((mod 7 e =ₒ lit t) :: Γ) (fst p) := by otype
  have hsp_tm : Tm env ((mod 7 e =ₒ lit t) :: Γ) (snd p) := by otype
  match t, ht with
  | 0, _ =>
    have h0' := h0.weak (A := mod 7 e =ₒ lit 0); onorm at h0'
    have hsp := Thm.allE h0' hp; onorm at hsp
    have heq0 : Thm env ((mod 7 e =ₒ lit 0) :: Γ) (e.lift =ₒ mul (lit 7) p) := by
      rw [lit_zero] at heq
      orw [heq, add_zero (by otype)]
    exact hsp.mp heq0
  | 1, _ =>
    have h1' := h1.weak (A := mod 7 e =ₒ lit 1); onorm at h1'
    have hsp := Thm.allE h1' hp; onorm at hsp
    exact hsp.mp heq
  | 2, _ =>
    have h2' := h2.weak (A := mod 7 e =ₒ lit 2); onorm at h2'
    have hsp := Thm.allE h2' hp; onorm at hsp
    exact hsp.mp heq
  | 3, _ =>
    have h3' := h3.weak (A := mod 7 e =ₒ lit 3); onorm at h3'
    have hsp1 := Thm.allE h3' hfp; onorm at hsp1
    have hsp := Thm.allE hsp1 hsp_tm; onorm at hsp
    have heq' : Thm env ((mod 7 e =ₒ lit 3) :: Γ) (e.lift =ₒ add (mul (lit 7) (pair (fst p) (snd p))) (lit 3)) := by
      orw [pair_fst_snd hp]; exact heq
    have hltp : Thm env ((mod 7 e =ₒ lit 3) :: Γ) (p <ₒ e.lift) := by
      orw [heq]
      exact lt_tag (k := 7) (by decide) hp (litTy 2)
    have hlt1 : Thm env ((mod 7 e =ₒ lit 3) :: Γ) (fst p <ₒ e.lift) :=
      lt_of_le_of_lt hfp hp (weakNat he) (fst_le hp) hltp
    have hlt2 : Thm env ((mod 7 e =ₒ lit 3) :: Γ) (snd p <ₒ e.lift) :=
      lt_of_le_of_lt hsp_tm hp (weakNat he) (snd_le hp) hltp
    exact ((hsp.mp heq').mp hlt1).mp hlt2
  | 4, _ =>
    have h4' := h4.weak (A := mod 7 e =ₒ lit 4); onorm at h4'
    have hsp1 := Thm.allE h4' hfp; onorm at hsp1
    have hsp := Thm.allE hsp1 hsp_tm; onorm at hsp
    have heq' : Thm env ((mod 7 e =ₒ lit 4) :: Γ) (e.lift =ₒ add (mul (lit 7) (pair (fst p) (snd p))) (lit 4)) := by
      orw [pair_fst_snd hp]; exact heq
    have hltp : Thm env ((mod 7 e =ₒ lit 4) :: Γ) (p <ₒ e.lift) := by
      orw [heq]
      exact lt_tag (k := 7) (by decide) hp (litTy 3)
    have hlt1 : Thm env ((mod 7 e =ₒ lit 4) :: Γ) (fst p <ₒ e.lift) :=
      lt_of_le_of_lt hfp hp (weakNat he) (fst_le hp) hltp
    have hlt2 : Thm env ((mod 7 e =ₒ lit 4) :: Γ) (snd p <ₒ e.lift) :=
      lt_of_le_of_lt hsp_tm hp (weakNat he) (snd_le hp) hltp
    exact ((hsp.mp heq').mp hlt1).mp hlt2
  | 5, _ =>
    have h5' := h5.weak (A := mod 7 e =ₒ lit 5); onorm at h5'
    have hsp1 := Thm.allE h5' hfp; onorm at hsp1
    have hsp := Thm.allE hsp1 hsp_tm; onorm at hsp
    have heq' : Thm env ((mod 7 e =ₒ lit 5) :: Γ) (e.lift =ₒ add (mul (lit 7) (pair (fst p) (snd p))) (lit 5)) := by
      orw [pair_fst_snd hp]; exact heq
    have hltp : Thm env ((mod 7 e =ₒ lit 5) :: Γ) (p <ₒ e.lift) := by
      orw [heq]
      exact lt_tag (k := 7) (by decide) hp (litTy 4)
    have hlt1 : Thm env ((mod 7 e =ₒ lit 5) :: Γ) (fst p <ₒ e.lift) :=
      lt_of_le_of_lt hfp hp (weakNat he) (fst_le hp) hltp
    have hlt2 : Thm env ((mod 7 e =ₒ lit 5) :: Γ) (snd p <ₒ e.lift) :=
      lt_of_le_of_lt hsp_tm hp (weakNat he) (snd_le hp) hltp
    exact ((hsp.mp heq').mp hlt1).mp hlt2
  | 6, _ =>
    have h6' := h6.weak (A := mod 7 e =ₒ lit 6); onorm at h6'
    have hs1 := Thm.allE h6' hfp; onorm at hs1
    have hs2 := Thm.allE hs1 (by otype : Tm env ((mod 7 e =ₒ lit 6) :: Γ) (fst (snd p))); onorm at hs2
    have hsp := Thm.allE hs2 (by otype : Tm env ((mod 7 e =ₒ lit 6) :: Γ) (snd (snd p))); onorm at hsp
    have heq' : Thm env ((mod 7 e =ₒ lit 6) :: Γ) (e.lift =ₒ add (mul (lit 7) (pair (fst p) (pair (fst (snd p)) (snd (snd p))))) (lit 6)) := by
      orw [pair_fst_snd hsp_tm, pair_fst_snd hp]; exact heq
    have hltp : Thm env ((mod 7 e =ₒ lit 6) :: Γ) (p <ₒ e.lift) := by
      orw [heq]
      exact lt_tag (k := 7) (by decide) hp (litTy 5)
    have hlt3 : Thm env ((mod 7 e =ₒ lit 6) :: Γ) (snd (snd p) <ₒ e.lift) :=
      lt_of_le_of_lt (by otype) hp (weakNat he) (le_trans (by otype) hsp_tm hp (snd_le hsp_tm) (snd_le hp)) hltp
    exact (hsp.mp heq').mp hlt3

/-! ### `lookT` equations -/

theorem lookT_eq {g i : VExpr} (hg : Tm env Γ g) (hi : Tm env Γ i) :
    Thm env Γ (lookT g i =ₒ cov lookStep (pair g i)) := by
  simp only [lookT, lookC]
  orw [ev_push (f := push (cpair (var 0) (var 1)) (covC lookStep)) rfl (by otype)]
  rw [ev_take 1 (by have := bnd_lookStep; obnd)]
  simp only [List.take_succ_cons, List.take_zero]
  orw [ev_cpair (by otype)]

theorem lookT_zero {i : VExpr} (hi : Tm env Γ i) :
    Thm env Γ (lookT zero i =ₒ zero) := by
  orw [lookT_eq Obj.zeroTy hi, cov_eq bnd_lookStep (by otype)]
  generalize hH : hist lookStep (pair zero i) = H
  have hHT : Tm env Γ H := by subst hH; otype
  unfold lookStep
  have hl : Tms env Γ [pair zero i, H] := by otype
  have hG : Thm env Γ (ev (fstC (var 0)) [pair zero i, H] =ₒ zero) := by
    orw [ev_fstC hl, fst_pair Obj.zeroTy hi]
  orw [ev_ifz_zero rfl hl hG]

theorem lookT_cons_zero {A g : VExpr} (hA : Tm env Γ A) (hg : Tm env Γ g) :
    Thm env Γ (lookT (S (pair A g)) zero =ₒ S (liftT (lit 1) A zero)) := by
  orw [lookT_eq (by otype) Obj.zeroTy, cov_eq bnd_lookStep (by otype)]
  generalize hH : hist lookStep (pair (S (pair A g)) zero) = H
  have hHT : Tm env Γ H := by subst hH; otype
  unfold lookStep
  have hl : Tms env Γ [pair (S (pair A g)) zero, H] := by otype
  have hG : Thm env Γ (ev (fstC (var 0)) [pair (S (pair A g)) zero, H] =ₒ S (pair A g)) := by
    orw [ev_fstC hl, fst_pair (by otype) Obj.zeroTy]
  have hI : Thm env Γ (ev (sndC (var 0)) [pair (S (pair A g)) zero, H] =ₒ zero) := by
    orw [ev_sndC hl, snd_pair (by otype) Obj.zeroTy]
  orw [ev_ifz_succ rfl hl (by otype) hG, ev_ifz_zero rfl hl hI]
  rw [liftP]
  orw [ev_comp3 rfl hl]
  rw [ev_take3 bnd_liftC _ _ _ (_ :: _)]
  orw [ev_fstC hl, ev_leq rfl hl, hG, sub_one_succ (by otype), fst_pair hA hg]

theorem pair_lt_pair_of_lt {a b c d : VExpr}
    (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c) (hd : Tm env Γ d)
    (h1 : Thm env Γ (a <ₒ c)) (h2 : Thm env Γ (b ≤ₒ d)) :
    Thm env Γ (pair a b <ₒ pair c d) := by
  refine Obj.pair_lt_pair ha hb hc hd ?_
  have hsum := add_le_add (STy ha) hc hb hd h1 h2
  orw [succ_add ha hb] at hsum
  exact hsum

theorem lookT_cons_succ_zero {A g i : VExpr} (hA : Tm env Γ A) (hg : Tm env Γ g) (hi : Tm env Γ i)
    (h0 : Thm env Γ (lookT g i =ₒ zero)) :
    Thm env Γ (lookT (S (pair A g)) (S i) =ₒ zero) := by
  orw [lookT_eq (by otype) (STy hi), cov_eq bnd_lookStep (by otype)]
  generalize hp : pair (S (pair A g)) (S i) = n
  have hnT : Tm env Γ n := by subst hp; otype
  generalize hH : hist lookStep n = H
  have hHT : Tm env Γ H := by subst hH; otype
  have hl : Tms env Γ [n, H] := by otype
  have hG : Thm env Γ (ev (fstC (var 0)) [n, H] =ₒ S (pair A g)) := by
    subst hp; orw [ev_fstC hl, fst_pair (by otype) (STy hi)]
  have hI : Thm env Γ (ev (sndC (var 0)) [n, H] =ₒ S i) := by
    subst hp; orw [ev_sndC hl, snd_pair (by otype) (STy hi)]
  have hlt : Thm env Γ (pair g i <ₒ n) := by
    subst hp
    exact pair_lt_pair_of_lt hg hi (by otype) (STy hi) (lt_succ_pair_right hA hg) (le_succ hi)
  have hV : Thm env Γ (ev (histAt (cpair (sndC (leq (fstC (var 0)) (num 1))) (leq (sndC (var 0)) (num 1))))
      [n, H] =ₒ zero) := by
    orw [ev_histAt hnT hHT, ev_cpair hl, ev_sndC hl, ev_leq rfl hl, ev_leq rfl hl,
      hG, hI, sub_one_succ (a := pair A g) (by otype), sub_one_succ (a := i) hi, snd_pair hA hg]
    rw [← hH]
    orw [nth_hist_lt bnd_lookStep (by otype) hnT hlt, ← lookT_eq hg hi, h0]
  unfold lookStep
  orw [ev_ifz_succ rfl hl (by otype) hG, ev_ifz_succ rfl hl hi hI, ev_ifz_zero rfl hl hV]

theorem lookT_cons_succ_succ {A g i B : VExpr} (hA : Tm env Γ A) (hg : Tm env Γ g)
    (hi : Tm env Γ i) (hB : Tm env Γ B) (hS : Thm env Γ (lookT g i =ₒ S B)) :
    Thm env Γ (lookT (S (pair A g)) (S i) =ₒ S (liftT (lit 1) B zero)) := by
  orw [lookT_eq (by otype) (STy hi), cov_eq bnd_lookStep (by otype)]
  generalize hp : pair (S (pair A g)) (S i) = n
  have hnT : Tm env Γ n := by subst hp; otype
  generalize hH : hist lookStep n = H
  have hHT : Tm env Γ H := by subst hH; otype
  have hl : Tms env Γ [n, H] := by otype
  have hG : Thm env Γ (ev (fstC (var 0)) [n, H] =ₒ S (pair A g)) := by
    subst hp; orw [ev_fstC hl, fst_pair (by otype) (STy hi)]
  have hI : Thm env Γ (ev (sndC (var 0)) [n, H] =ₒ S i) := by
    subst hp; orw [ev_sndC hl, snd_pair (by otype) (STy hi)]
  have hlt : Thm env Γ (pair g i <ₒ n) := by
    subst hp
    exact pair_lt_pair_of_lt hg hi (by otype) (STy hi) (lt_succ_pair_right hA hg) (le_succ hi)
  have hV : Thm env Γ (ev (histAt (cpair (sndC (leq (fstC (var 0)) (num 1))) (leq (sndC (var 0)) (num 1))))
      [n, H] =ₒ S B) := by
    orw [ev_histAt hnT hHT, ev_cpair hl, ev_sndC hl, ev_leq rfl hl, ev_leq rfl hl,
      hG, hI, sub_one_succ (a := pair A g) (by otype), sub_one_succ (a := i) hi, snd_pair hA hg]
    rw [← hH]
    orw [nth_hist_lt bnd_lookStep (by otype) hnT hlt, ← lookT_eq hg hi, hS]
  unfold lookStep
  orw [ev_ifz_succ rfl hl (by otype) hG, ev_ifz_succ rfl hl hi hI, ev_ifz_succ rfl hl hB hV]
  rw [liftP]
  orw [ev_comp3 rfl hl]
  rw [ev_take3 bnd_liftC _ _ _ (_ :: _)]
  orw [ev_leq rfl hl, hV, sub_one_succ hB]

/-! ### Structural induction on encoded expressions (`expr_ind`) -/

private theorem liftN_liftN_ge (Q : VExpr) : ∀ (n m k j : Nat),
    k ≤ j → j ≤ k + m → (Q.liftN m k).liftN n j = Q.liftN (m + n) k := by
  intro n m k j h1 h2
  induction Q generalizing k j with
  | bvar i =>
    simp only [VExpr.liftN, liftVar]
    split
    · split <;> first | rfl | omega
    · split <;> first | omega | (congr 1; omega)
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp only [VExpr.liftN, ihf k j h1 h2, iha k j h1 h2]
  | lam A b ihA ihb =>
    simp only [VExpr.liftN, ihA k j h1 h2, ihb (k + 1) (j + 1) (by omega) (by omega)]
  | forallE A b ihA ihb =>
    simp only [VExpr.liftN, ihA k j h1 h2, ihb (k + 1) (j + 1) (by omega) (by omega)]
  | proj _ _ e ihe => simp only [VExpr.liftN, ihe k j h1 h2]

private theorem liftN_liftN_comm_le (Q : VExpr) : ∀ (n m k j : Nat),
    k ≤ j → (Q.liftN n j).liftN m k = (Q.liftN m k).liftN n (j + m) := by
  intro n m k j hkj
  induction Q generalizing k j with
  | bvar i =>
    simp only [VExpr.liftN, liftVar]
    by_cases h1 : i < k
    · have h2 : i < j := by omega
      have h3 : i < j + m := by omega
      simp [h1, h2, h3]
    · by_cases h2 : i < j
      · have h3 : m + i < j + m := by omega
        simp [h1, h2, h3]
      · have h3 : ¬(n + i < k) := by omega
        have h4 : ¬(m + i < j + m) := by omega
        simp only [h1, h2, h3, h4, ite_false]; congr 1; omega
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp only [VExpr.liftN, ihf k j hkj, iha k j hkj]
  | lam A b ihA ihb =>
    simp only [VExpr.liftN, ihA k j hkj]; congr 1
    have := ihb (k + 1) (j + 1) (by omega)
    simpa only [Nat.add_right_comm] using this
  | forallE A b ihA ihb =>
    simp only [VExpr.liftN, ihA k j hkj]; congr 1
    have := ihb (k + 1) (j + 1) (by omega)
    simpa only [Nat.add_right_comm] using this
  | proj _ _ e ihe => simp only [VExpr.liftN, ihe k j hkj]

private theorem inst_liftN_hi_eq (Q x : VExpr) : ∀ (m k j : Nat),
    k ≤ j → (Q.liftN m k).inst x (j + m) = (Q.inst x j).liftN m k := by
  intro m k j hkj
  induction Q generalizing k j with
  | bvar i =>
    simp only [VExpr.liftN, liftVar, VExpr.inst, instVar]
    by_cases h1 : i < k
    · have h2 : i < j := by omega
      have h3 : i < j + m := by omega
      simp [VExpr.liftN, liftVar, h1, h2, h3]
    · by_cases h2 : i < j
      · have h3 : m + i < j + m := by omega
        simp [VExpr.liftN, liftVar, h1, h2, h3]
      · by_cases h3 : i = j
        · subst h3
          have h5 : m + i = i + m := by omega
          simp only [h1, h2, h5, Nat.lt_irrefl, ite_false, ite_true]
          exact (liftN_liftN_ge x m i 0 k (Nat.zero_le k) (by omega)).symm
        · have h4 : ¬(m + i < j + m) := by omega
          have h5 : ¬(m + i = j + m) := by omega
          have h6 : ¬(i - 1 < k) := by omega
          simp only [h1, h2, h3, h4, h5, h6, ite_false, VExpr.liftN, liftVar]
          congr 1; omega
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp only [VExpr.liftN, VExpr.inst, ihf k j hkj, iha k j hkj]
  | lam A b ihA ihb =>
    simp only [VExpr.liftN, VExpr.inst, ihA k j hkj]; congr 1
    have := ihb (k + 1) (j + 1) (by omega)
    simpa only [Nat.add_right_comm] using this
  | forallE A b ihA ihb =>
    simp only [VExpr.liftN, VExpr.inst, ihA k j hkj]; congr 1
    have := ihb (k + 1) (j + 1) (by omega)
    simpa only [Nat.add_right_comm] using this
  | proj _ _ e ihe => simp only [VExpr.liftN, VExpr.inst, ihe k j hkj]

private theorem liftN_inst_ge (Q t : VExpr) : ∀ (n k j : Nat),
    k ≤ j → (Q.inst t k).liftN n j = (Q.liftN n (j + 1)).inst (t.liftN n (j - k)) k := by
  intro n k j hkj
  induction Q generalizing k j with
  | bvar i =>
    simp only [VExpr.inst, instVar, VExpr.liftN, liftVar]
    by_cases h1 : i < k
    · have h2 : i < j + 1 := by omega
      have h3 : i < j := by omega
      simp [VExpr.liftN, liftVar, h1, h2, h3]
    · by_cases h2 : i = k
      · subst h2
        have h3 : i < j + 1 := by omega
        simp only [h1, ite_false, ite_true, h3]
        have hcomm := liftN_liftN_comm_le t n i 0 (j - i) (Nat.zero_le _)
        simpa only [Nat.sub_add_cancel hkj] using hcomm.symm
      · have hgt : k < i := by omega
        by_cases h3 : i < j + 1
        · have h4 : i - 1 < j := by omega
          simp [VExpr.liftN, liftVar, h1, h2, h3, h4]
        · have h4 : ¬(i - 1 < j) := by omega
          have h5 : ¬(n + i < k) := by omega
          have h6 : ¬(n + i = k) := by omega
          simp only [h1, h2, h3, h4, h5, h6, ite_false, VExpr.liftN, liftVar]
          congr 1; omega
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp only [VExpr.inst, VExpr.liftN, ihf k j hkj, iha k j hkj]
  | lam A b ihA ihb =>
    simp only [VExpr.inst, VExpr.liftN, ihA k j hkj]
    rw [ihb (k + 1) (j + 1) (by omega)]
    have : j + 1 - (k + 1) = j - k := by omega
    rw [this]
  | forallE A b ihA ihb =>
    simp only [VExpr.inst, VExpr.liftN, ihA k j hkj]
    rw [ihb (k + 1) (j + 1) (by omega)]
    have : j + 1 - (k + 1) = j - k := by omega
    rw [this]
  | proj _ _ e ihe => simp only [VExpr.inst, VExpr.liftN, ihe k j hkj]

private theorem inst_liftN1_inst_ge (Q t x : VExpr) : ∀ (n j k : Nat),
    k < j → j ≤ n + k →
    ((Q.liftN (n + 1) (k + 1)).inst t k).inst x j = (Q.liftN n (k + 1)).inst (t.inst x (j - k)) k := by
  intro n j k hkj hjn
  induction Q generalizing k j with
  | bvar i =>
    simp only [VExpr.liftN, liftVar, VExpr.inst, instVar]
    by_cases h1 : i < k
    · have h2 : i < k + 1 := by omega
      have h3 : i < j := by omega
      simp [VExpr.inst, instVar, h1, h2, h3]
    · by_cases h2 : i = k
      · subst h2
        have h3 : i < i + 1 := by omega
        simp only [h1, h3, ite_true, ite_false]
        have h := inst_liftN_hi_eq t x i 0 (j - i) (Nat.zero_le _)
        simpa only [Nat.sub_add_cancel (Nat.le_of_lt hkj)] using h
      · have h3 : ¬(i < k + 1) := by omega
        have h4 : ¬(n + 1 + i < k) := by omega
        have h5 : ¬(n + 1 + i = k) := by omega
        have h6 : ¬(n + 1 + i - 1 < j) := by omega
        have h7 : ¬(n + 1 + i - 1 = j) := by omega
        have h8 : ¬(n + i < k) := by omega
        have h9 : ¬(n + i = k) := by omega
        simp only [h3, h4, h5, h6, h7, h8, h9, ite_false, VExpr.inst, instVar]
        congr 1; omega
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp only [VExpr.liftN, VExpr.inst, ihf j k hkj hjn, iha j k hkj hjn]
  | lam A b ihA ihb =>
    simp only [VExpr.liftN, VExpr.inst, ihA j k hkj hjn]
    rw [ihb (j + 1) (k + 1) (by omega) (by omega)]
    have : j + 1 - (k + 1) = j - k := by omega
    rw [this]
  | forallE A b ihA ihb =>
    simp only [VExpr.liftN, VExpr.inst, ihA j k hkj hjn]
    rw [ihb (j + 1) (k + 1) (by omega) (by omega)]
    have : j + 1 - (k + 1) = j - k := by omega
    rw [this]
  | proj _ _ e ihe => simp only [VExpr.liftN, VExpr.inst, ihe j k hkj hjn]

private theorem inst_bvar_liftN1 (Q : VExpr) : ∀ (n k : Nat),
    (Q.liftN (n + 1) (k + 1)).inst (.bvar n) k = Q.liftN n k := by
  intro n k
  induction Q generalizing k with
  | bvar i =>
    simp only [VExpr.liftN, liftVar, VExpr.inst, instVar]
    by_cases h1 : i < k
    · have h2 : i < k + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : i = k
      · subst h2
        have h3 : i < i + 1 := by omega
        simp only [h1, h3, ite_true, ite_false]
        have h4 : ¬(n < 0) := Nat.not_lt_zero n
        simp only [h4, ite_false]; congr 1; omega
      · have h3 : ¬(i < k + 1) := by omega
        have h4 : ¬(n + 1 + i < k) := by omega
        have h5 : ¬(n + 1 + i = k) := by omega
        simp only [h1, h3, h4, h5, ite_false]
        congr 1; omega
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp only [VExpr.liftN, VExpr.inst, ihf k, iha k]
  | lam A b ihA ihb => simp only [VExpr.liftN, VExpr.inst, ihA k, ihb (k + 1)]
  | forallE A b ihA ihb => simp only [VExpr.liftN, VExpr.inst, ihA k, ihb (k + 1)]
  | proj _ _ e ihe => simp only [VExpr.liftN, VExpr.inst, ihe k]

private theorem liftN1TyL : ∀ (Δ : List VExpr) {Γ : List VExpr} {P : VExpr},
    env.HasType (nat :: Γ) P (.sort .zero) →
    env.HasType (nat :: (Δ ++ Γ)) (P.liftN Δ.length 1) (.sort .zero)
  | [], _, _, hP => by simpa only [List.nil_append, List.length_nil, VExpr.liftN_zero] using hP
  | A :: Δ, _, _, hP => by
    have ih := liftN11Ty (A := A) (liftN1TyL Δ hP)
    simpa only [liftN_liftN_ge _ 1 Δ.length 1 1 (Nat.le_refl 1) (by omega), List.cons_append,
      List.length_cons] using ih

/-- Structural induction on encoded expressions `e : Nat`, handing the inductive hypotheses on
immediate subterms (`f, a` for `app`/`lam`/`forallE`, `e₀` for `proj`) directly to each branch. -/
theorem expr_ind {P : VExpr} (hP : env.HasType (nat :: Γ) P (.sort .zero))
    (h0 : Thm env Γ (∀ₒ i, P.liftN 1 1 |>.inst (mul (lit 7) (.bvar 0)) 0))
    (h1 : Thm env Γ (∀ₒ u, P.liftN 1 1 |>.inst (add (mul (lit 7) (.bvar 0)) (lit 1)) 0))
    (h2 : Thm env Γ (∀ₒ p, P.liftN 1 1 |>.inst (add (mul (lit 7) (.bvar 0)) (lit 2)) 0))
    (h3 : Thm env Γ (∀ₒ f, ∀ₒ a,
      imp ((P.liftN 2 1).inst (.bvar 1) 0)
        (imp ((P.liftN 2 1).inst (.bvar 0) 0)
          ((P.liftN 2 1).inst (add (mul (lit 7) (pair (.bvar 1) (.bvar 0))) (lit 3)) 0))))
    (h4 : Thm env Γ (∀ₒ A, ∀ₒ b,
      imp ((P.liftN 2 1).inst (.bvar 1) 0)
        (imp ((P.liftN 2 1).inst (.bvar 0) 0)
          ((P.liftN 2 1).inst (add (mul (lit 7) (pair (.bvar 1) (.bvar 0))) (lit 4)) 0))))
    (h5 : Thm env Γ (∀ₒ A, ∀ₒ b,
      imp ((P.liftN 2 1).inst (.bvar 1) 0)
        (imp ((P.liftN 2 1).inst (.bvar 0) 0)
          ((P.liftN 2 1).inst (add (mul (lit 7) (pair (.bvar 1) (.bvar 0))) (lit 5)) 0))))
    (h6 : Thm env Γ (∀ₒ s, ∀ₒ i, ∀ₒ e0,
      imp ((P.liftN 3 1).inst (.bvar 0) 0)
        ((P.liftN 3 1).inst (add (mul (lit 7) (pair (.bvar 2) (pair (.bvar 1) (.bvar 0)))) (lit 6)) 0))) :
    Thm env Γ (∀ₒ e, P) := by
  have hL11 : ∀ (Q : VExpr) (m n : Nat), (Q.liftN m 1).liftN n 1 = Q.liftN (m + n) 1 := fun Q m n =>
    liftN_liftN_ge Q n m 1 1 (Nat.le_refl 1) (by omega)
  have hL12 : ∀ (Q : VExpr) (m n : Nat), 1 ≤ m → (Q.liftN m 1).liftN n 2 = Q.liftN (m + n) 1 := fun Q m n hm =>
    liftN_liftN_ge Q n m 1 2 (by omega) (by omega)
  have hI0 : ∀ (Q t x : VExpr) (n : Nat),
      ((Q.liftN (n + 1) 1).inst t 0).inst x 0 = (Q.liftN n 1).inst (t.inst x 0) 0 := by
    intro Q t x n
    have hgen : ∀ (k : Nat), ((Q.liftN (n + 1) (k + 1)).inst t k).inst x k =
        (Q.liftN n (k + 1)).inst (t.inst x 0) k := by
      induction Q with
      | bvar i =>
        intro k; simp only [VExpr.liftN, liftVar, VExpr.inst, instVar]
        by_cases h1 : i < k + 1
        · by_cases h2 : i < k
          · simp [VExpr.inst, instVar, h1, h2]
          · have heq : i = k := by omega
            subst heq; simp only [h1, h2, ite_true, ite_false]
            simpa only [Nat.zero_add] using inst_liftN_hi_eq t x i 0 0 (Nat.zero_le 0)
        · have h2 : ¬(n + 1 + i < k) := by omega
          have h3 : ¬(n + 1 + i = k) := by omega
          have h4 : ¬(n + 1 + i - 1 < k) := by omega
          have h5 : ¬(n + 1 + i - 1 = k) := by omega
          have h6 : ¬(n + i < k) := by omega
          have h7 : ¬(n + i = k) := by omega
          simp only [h1, h2, h3, h4, h5, h6, h7, ite_false, VExpr.inst, instVar]; congr 1; omega
      | sort _ => intro _; rfl
      | const _ _ => intro _; rfl
      | app f a ihf iha => intro k; simp only [VExpr.liftN, VExpr.inst, ihf k, iha k]
      | lam A b ihA ihb => intro k; simp only [VExpr.liftN, VExpr.inst, ihA k, ihb (k + 1)]
      | forallE A b ihA ihb => intro k; simp only [VExpr.liftN, VExpr.inst, ihA k, ihb (k + 1)]
      | proj _ _ e ihe => intro k; simp only [VExpr.liftN, VExpr.inst, ihe k]
    exact hgen 0
  have hIge : ∀ (Q t x : VExpr) (n j : Nat), 1 ≤ j → j ≤ n →
      ((Q.liftN (n + 1) 1).inst t 0).inst x j = (Q.liftN n 1).inst (t.inst x j) 0 := fun Q t x n j h1 h2 => by
    simpa only [Nat.sub_zero] using inst_liftN1_inst_ge Q t x n j 0 h1 h2
  have hLstep : ∀ (Q t : VExpr) (m n : Nat),
      ((Q.liftN (m + 1) 1).inst t 0).liftN n 1 = (Q.liftN (m + 1 + n) 1).inst (t.liftN n 1) 0 := by
    intro Q t m n
    rw [liftN_inst_ge (Q.liftN (m + 1) 1) t n 0 1 (Nat.zero_le 1), hL12 _ _ _ (by omega)]
  refine Thm.sind hP (Thm.lamI (belowTy hP) ?_)
  have ih : Thm env (below P :: nat :: Γ) (below P).lift := Thm.hyp (env := env) .zero
  have he : Tm env (below P :: nat :: Γ) (.bvar 1) := by otype
  have hPe : env.HasType (below P :: nat :: Γ) P.lift (.sort .zero) := weakTy (B := below P) hP
  refine cases_expr he hPe ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ointro; ointro heq
    let E0 := .bvar 2 =ₒ mul (lit 7) (.bvar 0)
    let Δ₀ : List VExpr := [E0, nat, below P, nat]
    have h0w := Thm.weakL Δ₀ h0
    have h0w' : Thm env (Δ₀ ++ Γ) (∀ₒ i, (P.liftN 5 1).inst (mul (lit 7) (.bvar 0)) 0) := by
      simpa only [Δ₀, List.length_cons, List.length_nil, all_liftN, hLstep, obj_simp] using h0w
    have hs : Thm env (Δ₀ ++ Γ) ((P.liftN 4 1).inst (mul (lit 7) (.bvar 1)) 0) := by
      have h := Thm.allE h0w' (by otype : Tm env (Δ₀ ++ Γ) (.bvar 1))
      simpa only [hI0, obj_simp] using h
    have hP4 : env.HasType (nat :: (Δ₀ ++ Γ)) (P.liftN 4 1) (.sort .zero) := liftN1TyL Δ₀ hP
    have hcongr := Thm.subst hP4 (Thm.symm (by otype) (by otype) heq) (by otype) (by otype) hs
    have hgoal : (P.liftN 4 1).inst (.bvar 3) 0 = P.lift.lift.lift := by
      rw [inst_bvar_liftN1 P 3 0]; simp only [VExpr.lift, VExpr.liftN_liftN]
    exact hcongr.cast hgoal
  · ointro; ointro heq
    let E1 := .bvar 2 =ₒ add (mul (lit 7) (.bvar 0)) (lit 1)
    let Δ₀ : List VExpr := [E1, nat, below P, nat]
    have h1w := Thm.weakL Δ₀ h1
    have h1w' : Thm env (Δ₀ ++ Γ) (∀ₒ u, (P.liftN 5 1).inst (add (mul (lit 7) (.bvar 0)) (lit 1)) 0) := by
      simpa only [Δ₀, List.length_cons, List.length_nil, all_liftN, hLstep, obj_simp] using h1w
    have hs : Thm env (Δ₀ ++ Γ) ((P.liftN 4 1).inst (add (mul (lit 7) (.bvar 1)) (lit 1)) 0) := by
      have h := Thm.allE h1w' (by otype : Tm env (Δ₀ ++ Γ) (.bvar 1))
      simpa only [hI0, obj_simp] using h
    have hP4 : env.HasType (nat :: (Δ₀ ++ Γ)) (P.liftN 4 1) (.sort .zero) := liftN1TyL Δ₀ hP
    have hcongr := Thm.subst hP4 (Thm.symm (by otype) (by otype) heq) (by otype) (by otype) hs
    have hgoal : (P.liftN 4 1).inst (.bvar 3) 0 = P.lift.lift.lift := by
      rw [inst_bvar_liftN1 P 3 0]; simp only [VExpr.lift, VExpr.liftN_liftN]
    exact hcongr.cast hgoal
  · ointro; ointro heq
    let E2 := .bvar 2 =ₒ add (mul (lit 7) (.bvar 0)) (lit 2)
    let Δ₀ : List VExpr := [E2, nat, below P, nat]
    have h2w := Thm.weakL Δ₀ h2
    have h2w' : Thm env (Δ₀ ++ Γ) (∀ₒ p, (P.liftN 5 1).inst (add (mul (lit 7) (.bvar 0)) (lit 2)) 0) := by
      simpa only [Δ₀, List.length_cons, List.length_nil, all_liftN, hLstep, obj_simp] using h2w
    have hs : Thm env (Δ₀ ++ Γ) ((P.liftN 4 1).inst (add (mul (lit 7) (.bvar 1)) (lit 2)) 0) := by
      have h := Thm.allE h2w' (by otype : Tm env (Δ₀ ++ Γ) (.bvar 1))
      simpa only [hI0, obj_simp] using h
    have hP4 : env.HasType (nat :: (Δ₀ ++ Γ)) (P.liftN 4 1) (.sort .zero) := liftN1TyL Δ₀ hP
    have hcongr := Thm.subst hP4 (Thm.symm (by otype) (by otype) heq) (by otype) (by otype) hs
    have hgoal : (P.liftN 4 1).inst (.bvar 3) 0 = P.lift.lift.lift := by
      rw [inst_bvar_liftN1 P 3 0]; simp only [VExpr.lift, VExpr.liftN_liftN]
    exact hcongr.cast hgoal
  · ointro; ointro; ointro heq; ointro hlt1; ointro hlt2
    let E3 := .bvar 3 =ₒ add (mul (lit 7) (pair (.bvar 1) (.bvar 0))) (lit 3)
    let L1 := .bvar 2 <ₒ .bvar 4
    let L2 := .bvar 2 <ₒ .bvar 5
    let Δ₀ : List VExpr := [L2, L1, E3, nat, nat, below P, nat]
    have ihw : Thm env (Δ₀ ++ Γ) (∀ₒ m, m <ₒ .bvar 7 →ₒ P.liftN 7 1) := by
      have h := Thm.weakL [L2, L1, E3, nat, nat] ih
      simpa only [Δ₀, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
        below, all_liftN, imp_liftN, VExpr.lift, hL11, obj_simp] using h
    have hlt1w := hlt1.weak (A := L2); onorm at hlt1w
    have hf : Thm env (Δ₀ ++ Γ) ((P.liftN 7 1).inst (.bvar 4) 0) := by
      have h := Thm.allE ihw (by otype : Tm env (Δ₀ ++ Γ) (.bvar 4)); onorm at h
      exact h.mp hlt1w
    have ha : Thm env (Δ₀ ++ Γ) ((P.liftN 7 1).inst (.bvar 3) 0) := by
      have h := Thm.allE ihw (by otype : Tm env (Δ₀ ++ Γ) (.bvar 3)); onorm at h
      exact h.mp hlt2
    have h3w := Thm.weakL Δ₀ h3
    have h3w' : Thm env (Δ₀ ++ Γ) (∀ₒ f, ∀ₒ a,
        imp ((P.liftN 9 1).inst (.bvar 1) 0)
          (imp ((P.liftN 9 1).inst (.bvar 0) 0)
            ((P.liftN 9 1).inst (add (mul (lit 7) (pair (.bvar 1) (.bvar 0))) (lit 3)) 0))) := by
      simpa only [Δ₀, List.length_cons, List.length_nil, all_liftN, imp_liftN,
        liftN_inst_ge _ _ 7 0 2 (Nat.zero_le 2),
        liftN_liftN_ge _ 7 2 1 3 (by omega) (by omega), obj_simp] using h3w
    have hs1 : Thm env (Δ₀ ++ Γ) (∀ₒ a,
        imp ((P.liftN 8 1).inst (.bvar 5) 0)
          (imp ((P.liftN 8 1).inst (.bvar 0) 0)
            ((P.liftN 8 1).inst (add (mul (lit 7) (pair (.bvar 5) (.bvar 0))) (lit 3)) 0))) := by
      have h := Thm.allE h3w' (by otype : Tm env (Δ₀ ++ Γ) (.bvar 4))
      simpa only [all_inst, imp_inst, hIge _ _ _ 8 1 (by omega) (by omega), obj_simp] using h
    have hs2 : Thm env (Δ₀ ++ Γ) (imp ((P.liftN 7 1).inst (.bvar 4) 0)
        (imp ((P.liftN 7 1).inst (.bvar 3) 0)
          ((P.liftN 7 1).inst (add (mul (lit 7) (pair (.bvar 4) (.bvar 3))) (lit 3)) 0))) := by
      have h := Thm.allE hs1 (by otype : Tm env (Δ₀ ++ Γ) (.bvar 3))
      simpa only [imp_inst, hI0, obj_simp] using h
    have hres := (hs2.mp hf).mp ha
    have heqw := (heq.weak (A := L1)).weak (A := L2); onorm at heqw
    have hP7 : env.HasType (nat :: (Δ₀ ++ Γ)) (P.liftN 7 1) (.sort .zero) := liftN1TyL Δ₀ hP
    have hcongr := Thm.subst hP7 (Thm.symm (by otype) (by otype) heqw) (by otype) (by otype) hres
    have hgoal : (P.liftN 7 1).inst (.bvar 6) 0 = P.lift.lift.lift.lift.lift.lift := by
      rw [inst_bvar_liftN1 P 6 0]; simp only [VExpr.lift, VExpr.liftN_liftN]
    exact hcongr.cast hgoal
  · ointro; ointro; ointro heq; ointro hlt1; ointro hlt2
    let E4 := .bvar 3 =ₒ add (mul (lit 7) (pair (.bvar 1) (.bvar 0))) (lit 4)
    let L1 := .bvar 2 <ₒ .bvar 4
    let L2 := .bvar 2 <ₒ .bvar 5
    let Δ₀ : List VExpr := [L2, L1, E4, nat, nat, below P, nat]
    have ihw : Thm env (Δ₀ ++ Γ) (∀ₒ m, m <ₒ .bvar 7 →ₒ P.liftN 7 1) := by
      have h := Thm.weakL [L2, L1, E4, nat, nat] ih
      simpa only [Δ₀, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
        below, all_liftN, imp_liftN, VExpr.lift, hL11, obj_simp] using h
    have hlt1w := hlt1.weak (A := L2); onorm at hlt1w
    have hf : Thm env (Δ₀ ++ Γ) ((P.liftN 7 1).inst (.bvar 4) 0) := by
      have h := Thm.allE ihw (by otype : Tm env (Δ₀ ++ Γ) (.bvar 4)); onorm at h
      exact h.mp hlt1w
    have ha : Thm env (Δ₀ ++ Γ) ((P.liftN 7 1).inst (.bvar 3) 0) := by
      have h := Thm.allE ihw (by otype : Tm env (Δ₀ ++ Γ) (.bvar 3)); onorm at h
      exact h.mp hlt2
    have h4w := Thm.weakL Δ₀ h4
    have h4w' : Thm env (Δ₀ ++ Γ) (∀ₒ A, ∀ₒ b,
        imp ((P.liftN 9 1).inst (.bvar 1) 0)
          (imp ((P.liftN 9 1).inst (.bvar 0) 0)
            ((P.liftN 9 1).inst (add (mul (lit 7) (pair (.bvar 1) (.bvar 0))) (lit 4)) 0))) := by
      simpa only [Δ₀, List.length_cons, List.length_nil, all_liftN, imp_liftN,
        liftN_inst_ge _ _ 7 0 2 (Nat.zero_le 2),
        liftN_liftN_ge _ 7 2 1 3 (by omega) (by omega), obj_simp] using h4w
    have hs1 : Thm env (Δ₀ ++ Γ) (∀ₒ b,
        imp ((P.liftN 8 1).inst (.bvar 5) 0)
          (imp ((P.liftN 8 1).inst (.bvar 0) 0)
            ((P.liftN 8 1).inst (add (mul (lit 7) (pair (.bvar 5) (.bvar 0))) (lit 4)) 0))) := by
      have h := Thm.allE h4w' (by otype : Tm env (Δ₀ ++ Γ) (.bvar 4))
      simpa only [all_inst, imp_inst, hIge _ _ _ 8 1 (by omega) (by omega), obj_simp] using h
    have hs2 : Thm env (Δ₀ ++ Γ) (imp ((P.liftN 7 1).inst (.bvar 4) 0)
        (imp ((P.liftN 7 1).inst (.bvar 3) 0)
          ((P.liftN 7 1).inst (add (mul (lit 7) (pair (.bvar 4) (.bvar 3))) (lit 4)) 0))) := by
      have h := Thm.allE hs1 (by otype : Tm env (Δ₀ ++ Γ) (.bvar 3))
      simpa only [imp_inst, hI0, obj_simp] using h
    have hres := (hs2.mp hf).mp ha
    have heqw := (heq.weak (A := L1)).weak (A := L2); onorm at heqw
    have hP7 : env.HasType (nat :: (Δ₀ ++ Γ)) (P.liftN 7 1) (.sort .zero) := liftN1TyL Δ₀ hP
    have hcongr := Thm.subst hP7 (Thm.symm (by otype) (by otype) heqw) (by otype) (by otype) hres
    have hgoal : (P.liftN 7 1).inst (.bvar 6) 0 = P.lift.lift.lift.lift.lift.lift := by
      rw [inst_bvar_liftN1 P 6 0]; simp only [VExpr.lift, VExpr.liftN_liftN]
    exact hcongr.cast hgoal
  · ointro; ointro; ointro heq; ointro hlt1; ointro hlt2
    let E5 := .bvar 3 =ₒ add (mul (lit 7) (pair (.bvar 1) (.bvar 0))) (lit 5)
    let L1 := .bvar 2 <ₒ .bvar 4
    let L2 := .bvar 2 <ₒ .bvar 5
    let Δ₀ : List VExpr := [L2, L1, E5, nat, nat, below P, nat]
    have ihw : Thm env (Δ₀ ++ Γ) (∀ₒ m, m <ₒ .bvar 7 →ₒ P.liftN 7 1) := by
      have h := Thm.weakL [L2, L1, E5, nat, nat] ih
      simpa only [Δ₀, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
        below, all_liftN, imp_liftN, VExpr.lift, hL11, obj_simp] using h
    have hlt1w := hlt1.weak (A := L2); onorm at hlt1w
    have hf : Thm env (Δ₀ ++ Γ) ((P.liftN 7 1).inst (.bvar 4) 0) := by
      have h := Thm.allE ihw (by otype : Tm env (Δ₀ ++ Γ) (.bvar 4)); onorm at h
      exact h.mp hlt1w
    have ha : Thm env (Δ₀ ++ Γ) ((P.liftN 7 1).inst (.bvar 3) 0) := by
      have h := Thm.allE ihw (by otype : Tm env (Δ₀ ++ Γ) (.bvar 3)); onorm at h
      exact h.mp hlt2
    have h5w := Thm.weakL Δ₀ h5
    have h5w' : Thm env (Δ₀ ++ Γ) (∀ₒ A, ∀ₒ b,
        imp ((P.liftN 9 1).inst (.bvar 1) 0)
          (imp ((P.liftN 9 1).inst (.bvar 0) 0)
            ((P.liftN 9 1).inst (add (mul (lit 7) (pair (.bvar 1) (.bvar 0))) (lit 5)) 0))) := by
      simpa only [Δ₀, List.length_cons, List.length_nil, all_liftN, imp_liftN,
        liftN_inst_ge _ _ 7 0 2 (Nat.zero_le 2),
        liftN_liftN_ge _ 7 2 1 3 (by omega) (by omega), obj_simp] using h5w
    have hs1 : Thm env (Δ₀ ++ Γ) (∀ₒ b,
        imp ((P.liftN 8 1).inst (.bvar 5) 0)
          (imp ((P.liftN 8 1).inst (.bvar 0) 0)
            ((P.liftN 8 1).inst (add (mul (lit 7) (pair (.bvar 5) (.bvar 0))) (lit 5)) 0))) := by
      have h := Thm.allE h5w' (by otype : Tm env (Δ₀ ++ Γ) (.bvar 4))
      simpa only [all_inst, imp_inst, hIge _ _ _ 8 1 (by omega) (by omega), obj_simp] using h
    have hs2 : Thm env (Δ₀ ++ Γ) (imp ((P.liftN 7 1).inst (.bvar 4) 0)
        (imp ((P.liftN 7 1).inst (.bvar 3) 0)
          ((P.liftN 7 1).inst (add (mul (lit 7) (pair (.bvar 4) (.bvar 3))) (lit 5)) 0))) := by
      have h := Thm.allE hs1 (by otype : Tm env (Δ₀ ++ Γ) (.bvar 3))
      simpa only [imp_inst, hI0, obj_simp] using h
    have hres := (hs2.mp hf).mp ha
    have heqw := (heq.weak (A := L1)).weak (A := L2); onorm at heqw
    have hP7 : env.HasType (nat :: (Δ₀ ++ Γ)) (P.liftN 7 1) (.sort .zero) := liftN1TyL Δ₀ hP
    have hcongr := Thm.subst hP7 (Thm.symm (by otype) (by otype) heqw) (by otype) (by otype) hres
    have hgoal : (P.liftN 7 1).inst (.bvar 6) 0 = P.lift.lift.lift.lift.lift.lift := by
      rw [inst_bvar_liftN1 P 6 0]; simp only [VExpr.lift, VExpr.liftN_liftN]
    exact hcongr.cast hgoal
  · ointro; ointro; ointro; ointro heq; ointro hlt
    let E6 := .bvar 4 =ₒ add (mul (lit 7) (pair (.bvar 2) (pair (.bvar 1) (.bvar 0)))) (lit 6)
    let L0 := .bvar 1 <ₒ .bvar 5
    let Δ₀ : List VExpr := [L0, E6, nat, nat, nat, below P, nat]
    have ihw : Thm env (Δ₀ ++ Γ) (∀ₒ m, m <ₒ .bvar 7 →ₒ P.liftN 7 1) := by
      have h := Thm.weakL [L0, E6, nat, nat, nat] ih
      simpa only [Δ₀, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
        below, all_liftN, imp_liftN, VExpr.lift, hL11, obj_simp] using h
    have he0 : Thm env (Δ₀ ++ Γ) ((P.liftN 7 1).inst (.bvar 2) 0) := by
      have h := Thm.allE ihw (by otype : Tm env (Δ₀ ++ Γ) (.bvar 2)); onorm at h
      exact h.mp hlt
    have h6w := Thm.weakL Δ₀ h6
    have h6w' : Thm env (Δ₀ ++ Γ) (∀ₒ s, ∀ₒ i, ∀ₒ e0,
        imp ((P.liftN 10 1).inst (.bvar 0) 0)
          ((P.liftN 10 1).inst (add (mul (lit 7) (pair (.bvar 2) (pair (.bvar 1) (.bvar 0)))) (lit 6)) 0)) := by
      simpa only [Δ₀, List.length_cons, List.length_nil, all_liftN, imp_liftN,
        liftN_inst_ge _ _ 7 0 3 (Nat.zero_le 3),
        liftN_liftN_ge _ 7 3 1 4 (by omega) (by omega), obj_simp] using h6w
    have hs1 : Thm env (Δ₀ ++ Γ) (∀ₒ i, ∀ₒ e0,
        imp ((P.liftN 9 1).inst (.bvar 0) 0)
          ((P.liftN 9 1).inst (add (mul (lit 7) (pair (.bvar 6) (pair (.bvar 1) (.bvar 0)))) (lit 6)) 0)) := by
      have h := Thm.allE h6w' (by otype : Tm env (Δ₀ ++ Γ) (.bvar 4))
      simpa only [all_inst, imp_inst, hIge _ _ _ 9 2 (by omega) (by omega), obj_simp] using h
    have hs2 : Thm env (Δ₀ ++ Γ) (∀ₒ e0,
        imp ((P.liftN 8 1).inst (.bvar 0) 0)
          ((P.liftN 8 1).inst (add (mul (lit 7) (pair (.bvar 5) (pair (.bvar 4) (.bvar 0)))) (lit 6)) 0)) := by
      have h := Thm.allE hs1 (by otype : Tm env (Δ₀ ++ Γ) (.bvar 3))
      simpa only [all_inst, imp_inst, hIge _ _ _ 8 1 (by omega) (by omega), obj_simp] using h
    have hs3 : Thm env (Δ₀ ++ Γ) (imp ((P.liftN 7 1).inst (.bvar 2) 0)
        ((P.liftN 7 1).inst (add (mul (lit 7) (pair (.bvar 4) (pair (.bvar 3) (.bvar 2)))) (lit 6)) 0)) := by
      have h := Thm.allE hs2 (by otype : Tm env (Δ₀ ++ Γ) (.bvar 2))
      simpa only [imp_inst, hI0, obj_simp] using h
    have hres := hs3.mp he0
    have heqw := heq.weak (A := L0); onorm at heqw
    have hP7 : env.HasType (nat :: (Δ₀ ++ Γ)) (P.liftN 7 1) (.sort .zero) := liftN1TyL Δ₀ hP
    have hcongr := Thm.subst hP7 (Thm.symm (by otype) (by otype) heqw) (by otype) (by otype) hres
    have hgoal : (P.liftN 7 1).inst (.bvar 6) 0 = P.lift.lift.lift.lift.lift.lift := by
      rw [inst_bvar_liftN1 P 6 0]; simp only [VExpr.lift, VExpr.liftN_liftN]
    exact hcongr.cast hgoal

/-! ### Non-unfolding `liftN`/`inst` helpers for `liftT` and `instT` -/

theorem liftT_liftN (a e k : VExpr) (n j : Nat) :
    (liftT a e k).liftN n j = liftT (a.liftN n j) (e.liftN n j) (k.liftN n j) := by
  simp only [obj_simp]

theorem liftT_inst (a e k x : VExpr) (j : Nat) :
    (liftT a e k).inst x j = liftT (a.inst x j) (e.inst x j) (k.inst x j) := by
  simp only [obj_simp]

theorem instT_liftN (e a k : VExpr) (n j : Nat) :
    (instT e a k).liftN n j = instT (e.liftN n j) (a.liftN n j) (k.liftN n j) := by
  simp only [obj_simp]

theorem instT_inst (e a k x : VExpr) (j : Nat) :
    (instT e a k).inst x j = instT (e.inst x j) (a.inst x j) (k.inst x j) := by
  simp only [obj_simp]

theorem add_liftN_eq (a b : VExpr) (n j : Nat) :
    (add a b).liftN n j = add (a.liftN n j) (b.liftN n j) := by simp only [obj_simp]
theorem add_inst_eq (a b x : VExpr) (j : Nat) :
    (add a b).inst x j = add (a.inst x j) (b.inst x j) := by simp only [obj_simp]
theorem mul_liftN_eq (a b : VExpr) (n j : Nat) :
    (mul a b).liftN n j = mul (a.liftN n j) (b.liftN n j) := by simp only [obj_simp]
theorem mul_inst_eq (a b x : VExpr) (j : Nat) :
    (mul a b).inst x j = mul (a.inst x j) (b.inst x j) := by simp only [obj_simp]
theorem sub_liftN_eq (a b : VExpr) (n j : Nat) :
    (sub a b).liftN n j = sub (a.liftN n j) (b.liftN n j) := by simp only [obj_simp]
theorem sub_inst_eq (a b x : VExpr) (j : Nat) :
    (sub a b).inst x j = sub (a.inst x j) (b.inst x j) := by simp only [obj_simp]
theorem pair_liftN_eq (a b : VExpr) (n j : Nat) :
    (pair a b).liftN n j = pair (a.liftN n j) (b.liftN n j) := by simp only [obj_simp]
theorem pair_inst_eq (a b x : VExpr) (j : Nat) :
    (pair a b).inst x j = pair (a.inst x j) (b.inst x j) := by simp only [obj_simp]
theorem S_liftN_eq (a : VExpr) (n j : Nat) : (S a).liftN n j = S (a.liftN n j) := by simp only [obj_simp]
theorem S_inst_eq (a x : VExpr) (j : Nat) : (S a).inst x j = S (a.inst x j) := by simp only [obj_simp]

macro "onorm_e" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [all_liftN, all_inst, imp_liftN, imp_inst, EqN_liftN, EqN_inst,
    liftT_liftN, liftT_inst, instT_liftN, instT_inst, zero_liftN, zero_inst, lit_liftN, lit_inst,
    add_liftN_eq, add_inst_eq, mul_liftN_eq, mul_inst_eq, sub_liftN_eq, sub_inst_eq,
    pair_liftN_eq, pair_inst_eq, S_liftN_eq, S_inst_eq,
    VExpr.lift, VExpr.liftN, liftVar, VExpr.inst, instVar,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff, Nat.lt_irrefl,
    reduceIte, ite_true, ite_false] $[$loc]?)

/-! ### `liftT` / `instT` commutation identities -/

/-- `liftT zero e k =ₒ e`. -/
theorem liftT_zero_n_c : Thm env [] (∀ₒ e, ∀ₒ k, liftT zero e k =ₒ e) := by
  refine expr_ind (Γ := []) (P := ∀ₒ k, liftT zero (.bvar 1) k =ₒ .bvar 1) (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_e; ointro; ointro
    refine Thm.disjE (by otype) (by otype) (by otype)
      (lt_or_ge (Γ := [nat, nat]) (by otype : Tm env [nat, nat] (.bvar 1)) (by otype : Tm env [nat, nat] (.bvar 0))) ?_ ?_
    · onorm_e
      have hh : Thm env ((.bvar 1 <ₒ .bvar 0) :: [nat, nat]) (.bvar 2 <ₒ .bvar 1) := by
        have h := Thm.hyp (env := env) (Γ := (.bvar 1 <ₒ .bvar 0) :: [nat, nat]) .zero
        onorm_e at h; exact h
      exact liftT_bvar_lt Obj.zeroTy (by otype) (by otype) hh
    · onorm_e
      have hh : Thm env ((.bvar 0 ≤ₒ .bvar 1) :: [nat, nat]) (.bvar 1 ≤ₒ .bvar 2) := by
        have h := Thm.hyp (env := env) (Γ := (.bvar 0 ≤ₒ .bvar 1) :: [nat, nat]) .zero
        onorm_e at h; exact h
      orw [liftT_bvar_ge Obj.zeroTy (by otype) (by otype) hh, zero_add (by otype)]
  · onorm_e; ointro; ointro; exact liftT_sort Obj.zeroTy (by otype) (by otype)
  · onorm_e; ointro; ointro; exact liftT_const Obj.zeroTy (by otype) (by otype)
  · onorm_e; ointro; ointro; ointro ih1; ointro ih2; ointro
    have ih1' := (ih1.weak (A := ∀ₒ k, liftT zero (.bvar 2) k =ₒ .bvar 2)).weak (A := nat); onorm_e at ih1'
    have ih2' := ih2.weak (A := nat); onorm_e at ih2'
    have h1 := Thm.allE ih1' (by otype : Tm env _ (.bvar 0)); onorm_e at h1
    have h2 := Thm.allE ih2' (by otype : Tm env _ (.bvar 0)); onorm_e at h2
    orw [liftT_app Obj.zeroTy (by otype) (by otype) (by otype), h1, h2]
  · onorm_e; ointro; ointro; ointro ih1; ointro ih2; ointro
    have ih1' := (ih1.weak (A := ∀ₒ k, liftT zero (.bvar 2) k =ₒ .bvar 2)).weak (A := nat); onorm_e at ih1'
    have ih2' := ih2.weak (A := nat); onorm_e at ih2'
    have h1 := Thm.allE ih1' (by otype : Tm env _ (.bvar 0)); onorm_e at h1
    have h2 := Thm.allE ih2' (by otype : Tm env _ (S (.bvar 0))); onorm_e at h2
    orw [liftT_lam Obj.zeroTy (by otype) (by otype) (by otype), h1, h2]
  · onorm_e; ointro; ointro; ointro ih1; ointro ih2; ointro
    have ih1' := (ih1.weak (A := ∀ₒ k, liftT zero (.bvar 2) k =ₒ .bvar 2)).weak (A := nat); onorm_e at ih1'
    have ih2' := ih2.weak (A := nat); onorm_e at ih2'
    have h1 := Thm.allE ih1' (by otype : Tm env _ (.bvar 0)); onorm_e at h1
    have h2 := Thm.allE ih2' (by otype : Tm env _ (S (.bvar 0))); onorm_e at h2
    orw [liftT_forallE Obj.zeroTy (by otype) (by otype) (by otype), h1, h2]
  · onorm_e; ointro; ointro; ointro; ointro ih; ointro
    have ih' := ih.weak (A := nat); onorm_e at ih'
    have h1 := Thm.allE ih' (by otype : Tm env _ (.bvar 0)); onorm_e at h1
    orw [liftT_proj Obj.zeroTy (by otype) (by otype) (by otype) (by otype), h1]

theorem liftT_zero_n {e k : VExpr} (he : Tm env Γ e) (hk : Tm env Γ k) :
    Thm env Γ (liftT zero e k =ₒ e) := by
  ospec liftT_zero_n_c he hk

end
end Incomplete.ExprPR
