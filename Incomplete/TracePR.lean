module

public import Incomplete.CertPR

/-!
# Bijective coding and primitive recursive trace checking for `PR`

Every primitive recursive code `f : PR` maps bijectively to a natural number (`encPR` / `decPR`),
and every evaluation `f.eval (listVal ρ) = v` over a finite valuation `ρ : List Nat` is witnessed
by a derivation tree `Trace` that also maps bijectively to `Nat` (`encTrace` / `decTrace`).

`Trace.check` decides whether a trace is valid; it is sound (`Trace.check_sound`) and complete
(`Trace.check_complete`). `traceC : PR` computes `traceNum` by course-of-values recursion (`covC`),
and `nzC : PR` checks a list of nonzero traces for all `j < k`.
-/

@[expose] public section

namespace Incomplete
open PR

attribute [-simp] Nat.add_eq_right Nat.right_eq_add
attribute [-simp] Classical.not_imp Classical.not_forall
attribute [local simp] Decidable.not_imp_iff_and_not
attribute [local simp] eval_eqz eval_succ

/-! ### Bijective encoding of `PR` -/

def encPR : PR → Nat
  | .zero => 0
  | .var i => 4 * i + 1
  | .succ f => 4 * encPR f + 2
  | .push h g => 4 * pair (encPR h) (encPR g) + 3
  | .prec g h => 4 * pair (encPR g) (encPR h) + 4

def decPR : Nat → PR
  | 0 => .zero
  | n + 1 =>
    if n % 4 = 0 then .var (n / 4)
    else if n % 4 = 1 then .succ (decPR (n / 4))
    else if n % 4 = 2 then .push (decPR (p1 (n / 4))) (decPR (p2 (n / 4)))
    else .prec (decPR (p1 (n / 4))) (decPR (p2 (n / 4)))
termination_by n => n
decreasing_by
  all_goals first
    | exact Nat.lt_succ_of_le (Nat.div_le_self _ _)
    | exact Nat.lt_succ_of_le (Nat.le_trans (unpair1_le _) (Nat.div_le_self _ _))
    | exact Nat.lt_succ_of_le (Nat.le_trans (unpair2_le _) (Nat.div_le_self _ _))

theorem decPR_enc : ∀ f : PR, decPR (encPR f) = f
  | .zero => by simp [encPR, decPR]
  | .var i => by
    rw [encPR, decPR]; simp [Nat.mul_mod_right]
  | .succ f => by
    rw [encPR, show 4 * encPR f + 2 = (4 * encPR f + 1) + 1 by rfl, decPR]
    simp [tag_div, decPR_enc f]
  | .push h g => by
    rw [encPR, show 4 * pair (encPR h) (encPR g) + 3 = (4 * pair (encPR h) (encPR g) + 2) + 1 by rfl,
      decPR]
    simp [tag_div, decPR_enc h, decPR_enc g]
  | .prec g h => by
    rw [encPR, show 4 * pair (encPR g) (encPR h) + 4 = (4 * pair (encPR g) (encPR h) + 3) + 1 by rfl,
      decPR]
    simp [tag_div, decPR_enc g, decPR_enc h]

theorem encPR_dec : ∀ n : Nat, encPR (decPR n) = n
  | 0 => by simp [decPR, encPR]
  | n + 1 => by
    have hd := Nat.div_add_mod n 4
    have hm := Nat.mod_lt n (show 4 > 0 by decide)
    rw [decPR]
    split
    · rw [encPR]; omega
    split
    · rw [encPR, encPR_dec (n / 4)]; omega
    split
    · rw [encPR, encPR_dec, encPR_dec, pair_ext_eq]; omega
    · rw [encPR, encPR_dec, encPR_dec, pair_ext_eq]; omega
termination_by n => n
decreasing_by
  all_goals first
    | exact Nat.lt_succ_of_le (Nat.div_le_self _ _)
    | exact Nat.lt_succ_of_le (Nat.le_trans (unpair1_le _) (Nat.div_le_self _ _))
    | exact Nat.lt_succ_of_le (Nat.le_trans (unpair2_le _) (Nat.div_le_self _ _))

theorem encPR_inj {f g : PR} (h : encPR f = encPR g) : f = g := by
  rw [← decPR_enc f, h, decPR_enc]

/-! ### Finite valuations and list access -/

/-- The valuation of a finite list, zero-padded past the end. -/
def listVal (ρ : List Nat) : Val := fun i => ρ.getD i 0

theorem listVal_cons (a : Nat) (ρ : List Nat) : listVal (a :: ρ) = vcons a (listVal ρ) := by
  funext i; cases i <;> rfl

theorem listVal_tail (ρ : List Nat) : listVal ρ.tail = tl (listVal ρ) := by
  funext i; cases ρ <;> rfl

theorem listVal_pair (k x : Nat) : listVal [k, x] = val2 k x := by
  funext i; rcases i with _ | _ | i <;> rfl

theorem encList_id_dec (n : Nat) : encList id (decList id n) = n := encList_dec (fun _ => rfl) n
theorem decList_id_enc (l : List Nat) : decList id (encList id l) = l := decList_enc (fun _ => rfl) l

theorem tlN_encList (ρ : List Nat) : tlN (encList id ρ) = encList id ρ.tail := by
  cases ρ with
  | nil => rfl
  | cons a r => simp [encList, tlN]

theorem hdN_encList (ρ : List Nat) : hdN (encList id ρ) = ρ.headD 0 := by
  cases ρ with
  | nil => rfl
  | cons a r => simp [encList, hdN]

theorem nthN_encList_id : ∀ (ρ : List Nat) (i : Nat), nthN (encList id ρ) i = ρ.getD i 0
  | [], i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [nthN, iterTl_succ']
      have ht : tlN (encList id []) = 0 := rfl
      rw [ht]; exact ih
  | a :: r, 0 => by simp [encList, nthN, iterTl, hdN]
  | a :: r, i + 1 => by
    rw [nthN, iterTl_succ', tlN_encList]
    exact nthN_encList_id r i

theorem nthN_decList (L i : Nat) : nthN L i = (decList id L).getD i 0 := by
  rw [← nthN_encList_id, encList_id_dec]

theorem hdN_decList (L : Nat) : hdN L = (decList id L).headD 0 := by
  rw [← hdN_encList, encList_id_dec]

theorem tlN_decList (L : Nat) : tlN L = encList id (decList id L).tail := by
  rw [← tlN_encList, encList_id_dec]

theorem encList2_eq (a b : Nat) : encList id [a, b] = pair a (pair b 0 + 1) + 1 := rfl

/-! ### Evaluation traces -/

/-- A trace judgment: `f` evaluates on `ρ` to `v`. -/
structure TJudg where
  f : PR
  ρ : List Nat
  v : Nat
  deriving DecidableEq

/-- A derivation tree for `PR.eval`. -/
inductive Trace where
  | zero (j : TJudg)
  | var (j : TJudg) (i : Nat)
  | succ (j : TJudg) (f : PR) (v : Nat) (t : Trace)
  | push (j : TJudg) (h g : PR) (vh : Nat) (t₁ t₂ : Trace)
  | precZ (j : TJudg) (g h : PR) (t : Trace)
  | precS (j : TJudg) (g h : PR) (y r : Nat) (t₁ t₂ : Trace)
  deriving DecidableEq

def Trace.j : Trace → TJudg
  | zero j | var j _ | succ j .. | push j .. | precZ j .. | precS j .. => j

def Trace.check : Trace → Bool
  | zero j => decide (j.f = .zero ∧ j.v = 0)
  | var j i => decide (j.f = .var i ∧ j.v = j.ρ.getD i 0)
  | succ j f v t => decide (j.f = .succ f ∧ j.v = v + 1 ∧ t.j = ⟨f, j.ρ, v⟩) && t.check
  | push j h g vh t₁ t₂ =>
    decide (j.f = .push h g ∧ t₁.j = ⟨h, j.ρ, vh⟩ ∧ t₂.j = ⟨g, vh :: j.ρ, j.v⟩) &&
      t₁.check && t₂.check
  | precZ j g h t =>
    decide (j.f = .prec g h ∧ j.ρ.headD 0 = 0 ∧ t.j = ⟨g, j.ρ.tail, j.v⟩) && t.check
  | precS j g h y r t₁ t₂ =>
    decide (j.f = .prec g h ∧ j.ρ.headD 0 = y + 1 ∧
      t₁.j = ⟨.prec g h, y :: j.ρ.tail, r⟩ ∧ t₂.j = ⟨h, r :: y :: j.ρ.tail, j.v⟩) &&
      t₁.check && t₂.check

theorem Trace.check_sound : ∀ t : Trace, t.check = true → t.j.f.eval (listVal t.j.ρ) = t.j.v
  | zero j, h => by
    simp only [check, decide_eq_true_eq] at h
    rw [Trace.j, h.1, h.2]; rfl
  | var j i, h => by
    simp only [check, decide_eq_true_eq] at h
    rw [Trace.j, h.1, h.2]; rfl
  | succ j f v t, h => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hf, hv, ht⟩, hc⟩ := h
    have ih := check_sound t hc
    rw [ht] at ih
    rw [Trace.j, hf, hv, PR.eval, ih]
  | push j h g vh t₁ t₂, hc => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hf, h1, h2⟩, c1⟩, c2⟩ := hc
    have ih1 := check_sound t₁ c1; rw [h1] at ih1
    have ih2 := check_sound t₂ c2; rw [h2] at ih2
    rw [Trace.j, hf, PR.eval, ih1, ← listVal_cons, ih2]
  | precZ j g h t, hc => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hf, h0, ht⟩, c⟩ := hc
    have ih := check_sound t c; rw [ht] at ih
    have hρ0 : listVal j.ρ 0 = 0 := by cases hρ : j.ρ <;> simp_all [listVal]
    rw [Trace.j, hf, PR.eval, hρ0, recNat, ← listVal_tail, ih]
  | precS j g h y r t₁ t₂, hc => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hf, hy, h1, h2⟩, c1⟩, c2⟩ := hc
    have ih1 := check_sound t₁ c1; rw [h1] at ih1
    have ih2 := check_sound t₂ c2; rw [h2] at ih2
    have hρ0 : listVal j.ρ 0 = y + 1 := by cases hρ : j.ρ <;> simp_all [listVal]
    simp only [listVal_cons, listVal_tail, PR.eval, vcons_zero, tl_vcons] at ih1 ih2
    rw [Trace.j, hf, PR.eval, hρ0, recNat_succ, ih1, ih2]

theorem Trace.check_complete : ∀ (f : PR) (ρ : List Nat),
    ∃ t : Trace, t.check = true ∧ t.j = ⟨f, ρ, f.eval (listVal ρ)⟩
  | .zero, ρ => ⟨.zero ⟨.zero, ρ, 0⟩, by simp [check], rfl⟩
  | .var i, ρ => ⟨.var ⟨.var i, ρ, ρ.getD i 0⟩ i, by simp [check], rfl⟩
  | .succ f, ρ => by
    obtain ⟨t, hc, hj⟩ := check_complete f ρ
    exact ⟨.succ ⟨.succ f, ρ, f.eval (listVal ρ) + 1⟩ f (f.eval (listVal ρ)) t,
      by simp [check, hc, hj], rfl⟩
  | .push h g, ρ => by
    obtain ⟨t₁, c1, j1⟩ := check_complete h ρ
    obtain ⟨t₂, c2, j2⟩ := check_complete g (h.eval (listVal ρ) :: ρ)
    refine ⟨.push ⟨.push h g, ρ, (PR.push h g).eval (listVal ρ)⟩ h g (h.eval (listVal ρ)) t₁ t₂,
      ?_, rfl⟩
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, PR.eval, ← listVal_cons]
    exact ⟨⟨⟨trivial, j1, j2⟩, c1⟩, c2⟩
  | .prec g h, ρ => by
    have aux : ∀ (y : Nat) (r : List Nat),
        ∃ t : Trace, t.check = true ∧ t.j = ⟨.prec g h, y :: r, (PR.prec g h).eval (listVal (y :: r))⟩ := by
      intro y r
      induction y with
      | zero =>
        obtain ⟨t, hc, hj⟩ := check_complete g r
        refine ⟨.precZ ⟨.prec g h, 0 :: r, (PR.prec g h).eval (listVal (0 :: r))⟩ g h t, ?_, rfl⟩
        simp only [check, Bool.and_eq_true, decide_eq_true_eq, PR.eval, listVal_cons, vcons_zero,
          tl_vcons, recNat, List.headD_cons, List.tail_cons]
        exact ⟨⟨trivial, trivial, hj⟩, hc⟩
      | succ y ih =>
        obtain ⟨t₁, c1, j1⟩ := ih
        let rv := (PR.prec g h).eval (listVal (y :: r))
        obtain ⟨t₂, c2, j2⟩ := check_complete h (rv :: y :: r)
        refine ⟨.precS ⟨.prec g h, (y + 1) :: r, (PR.prec g h).eval (listVal ((y + 1) :: r))⟩
          g h y rv t₁ t₂, ?_, rfl⟩
        simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.headD_cons, List.tail_cons]
        refine ⟨⟨⟨trivial, trivial, j1, ?_⟩, c1⟩, c2⟩
        rw [j2]; congr 1
        simp only [rv, PR.eval, listVal_cons, vcons_zero, tl_vcons, recNat_succ]
    cases ρ with
    | nil =>
      obtain ⟨t, hc, hj⟩ := check_complete g []
      refine ⟨.precZ ⟨.prec g h, [], (PR.prec g h).eval (listVal [])⟩ g h t, ?_, rfl⟩
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.headD_nil, List.tail_nil]
      refine ⟨⟨trivial, trivial, ?_⟩, hc⟩
      rw [hj]; congr 1
    | cons y r => exact aux y r

/-! ### Bijective encoding of `TJudg` and `Trace` -/

def encTJudg (J : TJudg) : Nat := pair (encPR J.f) (pair (encList id J.ρ) J.v)
def decTJudg (n : Nat) : TJudg := ⟨decPR (fld 0 n), decList id (fld 1 n), rest 2 n⟩

theorem decTJudg_enc (J : TJudg) : decTJudg (encTJudg J) = J := by
  simp [decTJudg, encTJudg, fld, rest, decPR_enc, decList_id_enc]

theorem encTJudg_dec (n : Nat) : encTJudg (decTJudg n) = n := by
  simp [encTJudg, decTJudg, fld, rest, encPR_dec, encList_id_dec, pair_ext_eq]

theorem encTJudg_inj {J J' : TJudg} (h : encTJudg J = encTJudg J') : J = J' := by
  rw [← decTJudg_enc J, h, decTJudg_enc]

@[simp] theorem encTJudg_mk (f r v : Nat) :
    encTJudg ⟨decPR f, decList id r, v⟩ = pair f (pair r v) := by
  simp [encTJudg, encPR_dec, encList_id_dec]

def encTrace : Trace → Nat
  | .zero j => 6 * encTJudg j
  | .var j i => 6 * pair (encTJudg j) i + 1
  | .succ j f v t => 6 * pair (encTJudg j) (pair (encPR f) (pair v (encTrace t))) + 2
  | .push j h g vh t₁ t₂ =>
    6 * pair (encTJudg j) (pair (encPR h) (pair (encPR g) (pair vh (pair (encTrace t₁) (encTrace t₂))))) + 3
  | .precZ j g h t => 6 * pair (encTJudg j) (pair (encPR g) (pair (encPR h) (encTrace t))) + 4
  | .precS j g h y r t₁ t₂ =>
    6 * pair (encTJudg j) (pair (encPR g) (pair (encPR h) (pair y (pair r (pair (encTrace t₁) (encTrace t₂)))))) + 5

def decTrace (n : Nat) : Trace :=
  let x := n / 6
  if _ : n % 6 = 0 then .zero (decTJudg x)
  else if n % 6 = 1 then .var (decTJudg (fld 0 x)) (rest 1 x)
  else if n % 6 = 2 then .succ (decTJudg (fld 0 x)) (decPR (fld 1 x)) (fld 2 x) (decTrace (rest 3 x))
  else if n % 6 = 3 then .push (decTJudg (fld 0 x)) (decPR (fld 1 x)) (decPR (fld 2 x)) (fld 3 x)
    (decTrace (fld 4 x)) (decTrace (rest 5 x))
  else if n % 6 = 4 then .precZ (decTJudg (fld 0 x)) (decPR (fld 1 x)) (decPR (fld 2 x))
    (decTrace (rest 3 x))
  else .precS (decTJudg (fld 0 x)) (decPR (fld 1 x)) (decPR (fld 2 x)) (fld 3 x) (fld 4 x)
    (decTrace (fld 5 x)) (decTrace (rest 6 x))
termination_by n
decreasing_by
  all_goals first
    | exact Nat.lt_of_le_of_lt (fld_le _ _) (div_lt_of_mod (by decide) ‹¬n % 6 = 0›)
    | exact Nat.lt_of_le_of_lt (rest_le _ _) (div_lt_of_mod (by decide) ‹¬n % 6 = 0›)

theorem decTrace_enc (t : Trace) : decTrace (encTrace t) = t := by
  induction t with
  | zero j => rw [encTrace, decTrace]; simp [decTJudg_enc]
  | var j i => rw [encTrace, decTrace]; simp [tag_div, decTJudg_enc]
  | succ j f v t ih => rw [encTrace, decTrace]; simp [tag_div, decTJudg_enc, decPR_enc, ih]
  | push j h g vh t₁ t₂ ih₁ ih₂ =>
    rw [encTrace, decTrace]; simp [tag_div, decTJudg_enc, decPR_enc, ih₁, ih₂]
  | precZ j g h t ih => rw [encTrace, decTrace]; simp [tag_div, decTJudg_enc, decPR_enc, ih]
  | precS j g h y r t₁ t₂ ih₁ ih₂ =>
    rw [encTrace, decTrace]; simp [tag_div, decTJudg_enc, decPR_enc, ih₁, ih₂]

theorem encTrace_dec (n : Nat) : encTrace (decTrace n) = n := by
  have hd := Nat.div_add_mod n 6
  have hm := Nat.mod_lt n (show 6 > 0 by decide)
  rw [decTrace]
  by_cases h0 : n % 6 = 0
  · rw [dite_eq_left h0, encTrace, encTJudg_dec]; omega
  rw [dite_eq_right h0]
  have hl := div_lt_of_mod (by decide) h0
  by_cases h1 : n % 6 = 1
  · rw [ite_eq_left h1, encTrace, encTJudg_dec, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h1]
  by_cases h2 : n % 6 = 2
  · rw [ite_eq_left h2, encTrace, encTJudg_dec, encPR_dec, encTrace_dec (rest 3 (n / 6)),
      pair_fld_rest 2, pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h2]
  by_cases h3 : n % 6 = 3
  · rw [ite_eq_left h3, encTrace, encTJudg_dec, encPR_dec, encPR_dec, encTrace_dec (fld 4 (n / 6)),
      encTrace_dec (rest 5 (n / 6)), pair_fld_rest 4, pair_fld_rest 3, pair_fld_rest 2,
      pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h3]
  by_cases h4 : n % 6 = 4
  · rw [ite_eq_left h4, encTrace, encTJudg_dec, encPR_dec, encPR_dec, encTrace_dec (rest 3 (n / 6)),
      pair_fld_rest 2, pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h4]
  rw [encTrace, encTJudg_dec, encPR_dec, encPR_dec, encTrace_dec (fld 5 (n / 6)),
    encTrace_dec (rest 6 (n / 6)), pair_fld_rest 5, pair_fld_rest 4, pair_fld_rest 3,
    pair_fld_rest 2, pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega
termination_by n
decreasing_by
  all_goals first
    | exact Nat.lt_of_le_of_lt (fld_le _ _) hl
    | exact Nat.lt_of_le_of_lt (rest_le _ _) hl

/-- The judgment number of the trace numbered `y`. -/
def tjNum (y : Nat) : Nat := if y % 6 = 0 then y / 6 else fld 0 (y / 6)

theorem tjNum_enc (t : Trace) : tjNum (encTrace t) = encTJudg t.j := by
  cases t <;> simp [tjNum, encTrace, tag_div, Trace.j]

theorem tjNum_dec (y : Nat) : encTJudg (decTrace y).j = tjNum y := by
  conv => rhs; rw [← encTrace_dec y]
  rw [tjNum_enc]

theorem childTJ_iff (y : Nat) (J : TJudg) : (decTrace y).j = J ↔ tjNum y = encTJudg J := by
  rw [← tjNum_dec]; exact ⟨congrArg _, encTJudg_inj⟩

/-! ### Trace checking as a `PR` code -/

/-- `0` when the trace numbered `n` checks, `1` otherwise. -/
def traceNum (n : Nat) : Nat := if (decTrace n).check then 0 else 1

theorem traceNum_eq_zero {n : Nat} : traceNum n = 0 ↔ (decTrace n).check = true := by
  unfold traceNum; split <;> simp_all

def tjC (c : PR) : PR := ifz (modC 6 c) (divC 6 c) (fldC 0 (divC 6 c))

@[simp] theorem eval_tjC (c : PR) (ρ : Val) : (tjC c).eval ρ = tjNum (c.eval ρ) := by
  simp [tjC, tjNum]

def txC : PR := divC 6 (var 0)
def tj0C : PR := fldC 0 txC

@[simp] theorem eval_txC (ρ : Val) : txC.eval ρ = ρ 0 / 6 := by simp [txC, eval_var]
@[simp] theorem eval_tj0C (ρ : Val) : tj0C.eval ρ = fld 0 (ρ 0 / 6) := by simp [tj0C]

def tjudgC (f r v : PR) : PR := cpair f (cpair r v)

@[simp] theorem eval_tjudgC (f r v : PR) (ρ : Val) :
    (tjudgC f r v).eval ρ = pair (f.eval ρ) (pair (r.eval ρ) (v.eval ρ)) := by simp [tjudgC]

def hdC (L : PR) : PR := fstC (leq L (num 1))
def tlC (L : PR) : PR := sndC (leq L (num 1))
def consC (a L : PR) : PR := PR.succ (cpair a L)

@[simp] theorem eval_hdC (L : PR) (ρ : Val) : (hdC L).eval ρ = hdN (L.eval ρ) := by
  simp [hdC, hdN]
@[simp] theorem eval_tlC (L : PR) (ρ : Val) : (tlC L).eval ρ = tlN (L.eval ρ) := by
  simp [tlC, tlN]
@[simp] theorem eval_consC (a L : PR) (ρ : Val) :
    (consC a L).eval ρ = pair (a.eval ρ) (L.eval ρ) + 1 := by simp [consC]

def traceRule : Nat → PR
  | 0 => andz (eqz (fldC 0 txC) (num 0)) (eqz (restC 2 txC) (num 0))
  | 1 => andz (eqz (fldC 0 tj0C) (tagC 4 1 (restC 1 txC)))
      (eqz (restC 2 tj0C) (nthC (fldC 1 tj0C) (restC 1 txC)))
  | 2 =>
    andz (eqz (fldC 0 tj0C) (tagC 4 2 (fldC 1 txC))) <|
    andz (eqz (restC 2 tj0C) (PR.succ (fldC 2 txC))) <|
    andz (eqz (tjC (restC 3 txC)) (tjudgC (fldC 1 txC) (fldC 1 tj0C) (fldC 2 txC))) <|
    histAt (restC 3 txC)
  | 3 =>
    andz (eqz (fldC 0 tj0C) (tagC 4 3 (cpair (fldC 1 txC) (fldC 2 txC)))) <|
    andz (eqz (tjC (fldC 4 txC)) (tjudgC (fldC 1 txC) (fldC 1 tj0C) (fldC 3 txC))) <|
    andz (eqz (tjC (restC 5 txC)) (tjudgC (fldC 2 txC) (consC (fldC 3 txC) (fldC 1 tj0C)) (restC 2 tj0C))) <|
    andz (histAt (fldC 4 txC)) (histAt (restC 5 txC))
  | 4 =>
    andz (eqz (fldC 0 tj0C) (tagC 4 4 (cpair (fldC 1 txC) (fldC 2 txC)))) <|
    andz (eqz (hdC (fldC 1 tj0C)) (num 0)) <|
    andz (eqz (tjC (restC 3 txC)) (tjudgC (fldC 1 txC) (tlC (fldC 1 tj0C)) (restC 2 tj0C))) <|
    histAt (restC 3 txC)
  | _ =>
    andz (eqz (fldC 0 tj0C) (tagC 4 4 (cpair (fldC 1 txC) (fldC 2 txC)))) <|
    andz (eqz (hdC (fldC 1 tj0C)) (PR.succ (fldC 3 txC))) <|
    andz (eqz (tjC (fldC 5 txC))
      (tjudgC (tagC 4 4 (cpair (fldC 1 txC) (fldC 2 txC)))
        (consC (fldC 3 txC) (tlC (fldC 1 tj0C))) (fldC 4 txC))) <|
    andz (eqz (tjC (restC 6 txC))
      (tjudgC (fldC 2 txC) (consC (fldC 4 txC) (consC (fldC 3 txC) (tlC (fldC 1 tj0C))))
        (restC 2 tj0C))) <|
    andz (histAt (fldC 5 txC)) (histAt (restC 6 txC))

def traceStep : PR :=
  let t := modC 6 (var 0)
  ifz t (traceRule 0) <|
  ifz (eqz t (num 1)) (traceRule 1) <|
  ifz (eqz t (num 2)) (traceRule 2) <|
  ifz (eqz t (num 3)) (traceRule 3) <|
  ifz (eqz t (num 4)) (traceRule 4) <|
  traceRule 5

def traceF (n h : Nat) : Nat := traceStep.eval (val2 n h)

theorem traceStep_computes : Computes2 traceStep traceF := by
  intro ρ; simp [traceF, traceStep, traceRule, val2, eval_var]

private theorem decPR_eq_zero (a : Nat) : decPR a = .zero ↔ a = 0 :=
  ⟨fun h => by rw [← encPR_dec a, h]; rfl, fun h => by rw [h]; simp [decPR]⟩

private theorem decPR_eq_var (a i : Nat) : decPR a = .var i ↔ a = 4 * i + 1 :=
  ⟨fun h => by rw [← encPR_dec a, h]; rfl, fun h => by rw [h]; exact decPR_enc (.var i)⟩

private theorem decPR_eq_succ (a f : Nat) : decPR a = .succ (decPR f) ↔ a = 4 * f + 2 :=
  ⟨fun h => by rw [← encPR_dec a, h, encPR, encPR_dec],
   fun h => by have := decPR_enc (.succ (decPR f)); simpa [encPR, encPR_dec, ← h] using this⟩

private theorem decPR_eq_push (a h g : Nat) :
    decPR a = .push (decPR h) (decPR g) ↔ a = 4 * pair h g + 3 :=
  ⟨fun e => by rw [← encPR_dec a, e, encPR, encPR_dec, encPR_dec],
   fun e => by have := decPR_enc (.push (decPR h) (decPR g)); simpa [encPR, encPR_dec, ← e] using this⟩

private theorem decPR_eq_prec (a g h : Nat) :
    decPR a = .prec (decPR g) (decPR h) ↔ a = 4 * pair g h + 4 :=
  ⟨fun e => by rw [← encPR_dec a, e, encPR, encPR_dec, encPR_dec],
   fun e => by have := decPR_enc (.prec (decPR g) (decPR h)); simpa [encPR, encPR_dec, ← e] using this⟩

private theorem t_rest_lt {n : Nat} (h : ¬n % 6 = 0) (i : Nat) : rest i (n / 6) < n :=
  Nat.lt_of_le_of_lt (rest_le _ _) (div_lt_of_mod (by decide) h)

private theorem t_fld_lt {n : Nat} (h : ¬n % 6 = 0) (i : Nat) : fld i (n / 6) < n :=
  Nat.lt_of_le_of_lt (fld_le _ _) (div_lt_of_mod (by decide) h)

private theorem t_encList_cons_dec (a L : Nat) :
    encList id (a :: decList id L) = pair a L + 1 := by
  simp [encList, encList_id_dec]

private theorem t_encList_cons_tail (a L : Nat) :
    encList id (a :: (decList id L).tail) = pair a (tlN L) + 1 := by
  simp [encList, tlN_decList]

private theorem t_encList_cons2_tail (a b L : Nat) :
    encList id (a :: b :: (decList id L).tail) = pair a (pair b (tlN L) + 1) + 1 := by
  simp [encList, tlN_decList]

private theorem t_ite01_eq_zero {P : Prop} [Decidable P] :
    (if P then (0 : Nat) else 1) = 0 ↔ P := by split <;> simp_all

private theorem ite01_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (0 : Nat) else 1) = (if Q then 0 else 1) := by
  by_cases hp : P
  · rw [ite_eq_left hp, ite_eq_left (h.1 hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.2 hq))]

theorem traceF_eq (n : Nat) : cov traceF n = traceNum n := by
  have hv : ∀ c, c < n → nthN (histN traceF n) (n - 1 - c) = traceNum c := fun c hc => by
    rw [nthN_histN traceF n c hc, traceF_eq c]
  rw [cov, traceF, traceStep]
  simp only [eval_ifz, eval_eqz, eval_modC (show 0 < 6 by decide), eval_var, val2,
    vcons_zero, eval_num]
  by_cases h0 : n % 6 = 0
  · rw [ite_eq_left h0]
    simp only [traceRule, eval_andz, eval_eqz, eval_fldC, eval_restC, eval_txC, eval_num,
      vcons_zero, traceNum, decTrace, h0, ↓reduceDIte, Trace.check, decide_eq_true_eq,
      decTJudg, decPR_eq_zero]
  rw [ite_eq_right h0]
  by_cases h1 : n % 6 = 1
  · rw [ite_eq_left h1]
    conv => rhs; rw [traceNum, decTrace, dite_eq_right h0, ite_eq_left h1]
    simp only [traceRule, eval_andz, eval_eqz, eval_fldC, eval_restC, eval_tj0C, eval_txC,
      eval_tagC, eval_nthC, vcons_zero, Trace.check, decide_eq_true_eq,
      decTJudg, decPR_eq_var, nthN_decList]
  rw [ite_eq_right h1]
  by_cases h2 : n % 6 = 2
  · rw [ite_eq_left h2]
    have hc := hv _ (t_rest_lt h0 3)
    simp only [traceRule, eval_andz, eval_eqz, eval_fldC, eval_restC, eval_tj0C, eval_txC,
      eval_tagC, eval_succ, eval_tjC, eval_tjudgC, eval_histAt, vcons_zero, vcons_succ, hc,
      t_ite01_eq_zero]
    conv => rhs; rw [traceNum, decTrace, dite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
    simp only [Trace.check, Bool.and_eq_true, decide_eq_true_eq, decTJudg,
      decPR_eq_succ, childTJ_iff, encTJudg_mk, ← traceNum_eq_zero]
    exact ite01_iff ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, d⟩, fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩⟩
  rw [ite_eq_right h2]
  by_cases h3 : n % 6 = 3
  · rw [ite_eq_left h3]
    have hc1 := hv _ (t_fld_lt h0 4)
    have hc2 := hv _ (t_rest_lt h0 5)
    simp only [traceRule, eval_andz, eval_eqz, eval_fldC, eval_restC, eval_tj0C, eval_txC,
      eval_tagC, eval_cpair, eval_tjC, eval_tjudgC, eval_consC, eval_histAt, vcons_zero,
      vcons_succ, hc1, hc2, t_ite01_eq_zero]
    conv => rhs; rw [traceNum, decTrace, dite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
      ite_eq_left h3]
    simp only [Trace.check, Bool.and_eq_true, decide_eq_true_eq, decTJudg,
      decPR_eq_push, childTJ_iff, encTJudg, encPR_dec, encList_id_dec, t_encList_cons_dec,
      ← traceNum_eq_zero]
    exact ite01_iff ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨⟨a, b, c⟩, d⟩, e⟩,
      fun ⟨⟨⟨a, b, c⟩, d⟩, e⟩ => ⟨a, b, c, d, e⟩⟩
  rw [ite_eq_right h3]
  by_cases h4 : n % 6 = 4
  · rw [ite_eq_left h4]
    have hc := hv _ (t_rest_lt h0 3)
    simp only [traceRule, eval_andz, eval_eqz, eval_fldC, eval_restC, eval_tj0C, eval_txC,
      eval_tagC, eval_cpair, eval_hdC, eval_tlC, eval_tjC, eval_tjudgC, eval_histAt, eval_num,
      vcons_zero, vcons_succ, hc, t_ite01_eq_zero]
    conv => rhs; rw [traceNum, decTrace, dite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
      ite_eq_right h3, ite_eq_left h4]
    simp only [Trace.check, Bool.and_eq_true, decide_eq_true_eq,
      decTJudg, decPR_eq_prec, childTJ_iff, encTJudg, encPR_dec, hdN_decList, tlN_decList,
      ← traceNum_eq_zero]
    exact ite01_iff ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, d⟩, fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩⟩
  rw [ite_eq_right h4]
  have hc1 := hv _ (t_fld_lt h0 5)
  have hc2 := hv _ (t_rest_lt h0 6)
  simp only [traceRule, eval_andz, eval_eqz, eval_fldC, eval_restC, eval_tj0C, eval_txC,
    eval_tagC, eval_cpair, eval_hdC, eval_tlC, eval_consC, eval_succ, eval_tjC, eval_tjudgC,
    eval_histAt, vcons_zero, vcons_succ, hc1, hc2, t_ite01_eq_zero]
  conv => rhs; rw [traceNum, decTrace, dite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
    ite_eq_right h3, ite_eq_right h4]
  simp only [Trace.check, Bool.and_eq_true, decide_eq_true_eq,
    decTJudg, decPR_eq_prec, childTJ_iff, encTJudg, encPR, encPR_dec, hdN_decList,
    t_encList_cons_tail, t_encList_cons2_tail, ← traceNum_eq_zero]
  exact ite01_iff ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨⟨⟨a, b, c, d⟩, e⟩, f⟩,
    fun ⟨⟨⟨a, b, c, d⟩, e⟩, f⟩ => ⟨a, b, c, d, e, f⟩⟩
termination_by n

/-- Checks the trace numbered by variable `0`: returns `0` iff valid. -/
def traceC : PR := covC traceStep

theorem traceC_computes : Computes1 traceC traceNum := by
  intro ρ; rw [traceC, covC_computes traceStep_computes, traceF_eq]

/-! ### Checking a sequence of nonzero traces below `k` -/

/-- `0` iff `t` is a valid trace of `decPR e` on `[j, x]` with a nonzero result. -/
def nzOneC (j t e x : PR) : PR :=
  let J := tjC t
  andz (push t traceC) <|
  andz (eqz (fldC 0 J) e) <|
  andz (eqz (fldC 1 J) (consC j (consC x (num 0)))) <|
  ifz (restC 2 J) (num 1) (num 0)

theorem eval_nzOneC (j t e x : PR) (ρ : Val) :
    (nzOneC j t e x).eval ρ = 0 ↔
      (decTrace (t.eval ρ)).check = true ∧
      (decTrace (t.eval ρ)).j.f = decPR (e.eval ρ) ∧
      (decTrace (t.eval ρ)).j.ρ = [j.eval ρ, x.eval ρ] ∧
      (decTrace (t.eval ρ)).j.v ≠ 0 := by
  have hJ : ∀ a b c : Nat, tjNum (t.eval ρ) = pair a (pair b c) ↔
      (decTrace (t.eval ρ)).j = ⟨decPR a, decList id b, c⟩ := fun a b c => by
    rw [childTJ_iff, encTJudg_mk]
  simp only [nzOneC, eval_andz, eval_push traceC_computes, eval_eqz, eval_fldC, eval_restC,
    eval_tjC, eval_consC, eval_num, eval_ifz]
  have hsplit : (if rest 2 (tjNum (t.eval ρ)) = 0 then (1 : Nat) else 0) = 0 ↔
      rest 2 (tjNum (t.eval ρ)) ≠ 0 := by split <;> simp_all
  have hite : ∀ P : Prop, [Decidable P] → (if P then (0 : Nat) else 1) = 0 ↔ P := fun P _ => by
    split <;> simp_all
  rw [hite, hite, hite, hsplit, traceNum_eq_zero]
  have hdec : (decTrace (t.eval ρ)).j =
      ⟨decPR (fld 0 (tjNum (t.eval ρ))), decList id (fld 1 (tjNum (t.eval ρ))),
        rest 2 (tjNum (t.eval ρ))⟩ := by
    have := (hJ (fld 0 (tjNum (t.eval ρ))) (fld 1 (tjNum (t.eval ρ)))
      (rest 2 (tjNum (t.eval ρ)))).1 (by simp [fld, rest, pair_ext_eq])
    exact this
  constructor
  · rintro ⟨hc, he, hρ, hv⟩
    rw [hdec, he, hρ]
    refine ⟨hc, rfl, ?_, hv⟩
    rw [← encList2_eq, decList_id_enc]
  · rintro ⟨hc, hf, hρ, hv⟩
    rw [hdec] at hf hρ hv
    refine ⟨hc, ?_, ?_, hv⟩
    · have := congrArg encPR hf; simpa [encPR_dec] using this
    · have := congrArg (encList id) hρ; simpa [encList_id_dec, encList2_eq] using this

/-- Given `k` in var `0` and `pair ts (pair e x)` in var `1`, returns `0` iff for every `j < k`
the `j`th entry of `ts` is a valid trace of `decPR e` on `[j, x]` with nonzero result. -/
def nzC : PR :=
  prec (num 0)
    (andz (var 0)
      (nzOneC (var 1) (nthC (fldC 0 (var 2)) (var 1)) (fldC 1 (var 2)) (restC 2 (var 2))))

theorem eval_prec_zero (g h : PR) (ρ : Val) :
    (PR.prec g h).eval (vcons 0 ρ) = g.eval ρ := rfl

theorem eval_prec_succ (g h : PR) (k : Nat) (ρ : Val) :
    (PR.prec g h).eval (vcons (k + 1) ρ) =
      h.eval (vcons ((PR.prec g h).eval (vcons k ρ)) (vcons k ρ)) := rfl

theorem eval_nzC_succ (k b : Nat) (ρ : Val) :
    nzC.eval (vcons (k + 1) (vcons b ρ)) =
      (andz (var 0) (nzOneC (var 1) (nthC (fldC 0 (var 2)) (var 1)) (fldC 1 (var 2))
        (restC 2 (var 2)))).eval (vcons (nzC.eval (vcons k (vcons b ρ))) (vcons k (vcons b ρ))) :=
  eval_prec_succ _ _ k (vcons b ρ)

theorem eval_nzC (k ts e x : Nat) (ρ : Val) :
    nzC.eval (vcons k (vcons (pair ts (pair e x)) ρ)) = 0 ↔
      ∀ j < k,
        (decTrace (nthN ts j)).check = true ∧
        (decTrace (nthN ts j)).j.f = decPR e ∧
        (decTrace (nthN ts j)).j.ρ = [j, x] ∧
        (decTrace (nthN ts j)).j.v ≠ 0 := by
  induction k with
  | zero =>
    rw [nzC, eval_prec_zero, eval_num]
    simp
  | succ k ih =>
    rw [eval_nzC_succ, eval_andz]
    have hite : ∀ P : Prop, [Decidable P] → (if P then (0 : Nat) else 1) = 0 ↔ P := fun P _ => by
      split <;> simp_all
    rw [hite, eval_var, vcons_zero, ih, eval_nzOneC]
    simp only [eval_nthC, eval_fldC, eval_restC, eval_var, vcons_zero, vcons_succ, fld, rest,
      unpair1_pair, unpair2_pair]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h1 j hj
      · exact h2
    · intro h
      exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩

theorem nzC_sound {k ts e x : Nat} {ρ : Val}
    (h : nzC.eval (vcons k (vcons (pair ts (pair e x)) ρ)) = 0) :
    ∀ j < k, (decPR e).eval (val2 j x) ≠ 0 := by
  intro j hj
  obtain ⟨hc, hf, hρ, hv⟩ := (eval_nzC k ts e x ρ).1 h j hj
  have hs := Trace.check_sound _ hc
  rw [hf, hρ, listVal_pair] at hs
  rw [hs]; exact hv

theorem nzC_complete (f : PR) (x : Nat) :
    ∀ k, (∀ j < k, f.eval (val2 j x) ≠ 0) →
      ∃ ts : Nat, ∀ ρ : Val, nzC.eval (vcons k (vcons (pair ts (pair (encPR f) x)) ρ)) = 0 := by
  intro k hnz
  have htr : ∀ j : Nat, ∃ t : Trace, t.check = true ∧ t.j = ⟨f, [j, x], f.eval (val2 j x)⟩ :=
    fun j => by
      obtain ⟨t, hc, hj⟩ := Trace.check_complete f [j, x]
      rw [listVal_pair] at hj
      exact ⟨t, hc, hj⟩
  let xs : List Nat := (List.range k).map fun j => encTrace (htr j).choose
  refine ⟨encList id xs, fun ρ => (eval_nzC k (encList id xs) (encPR f) x ρ).2 fun j hj => ?_⟩
  rw [nthN_encList_id]
  have hlen : j < xs.length := by simp [xs, hj]
  have hget : xs.getD j 0 = encTrace (htr j).choose := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    simp [xs]
  rw [hget, decTrace_enc, decPR_enc]
  obtain ⟨hc, hJ⟩ := (htr j).choose_spec
  rw [hJ]
  exact ⟨hc, rfl, rfl, hnz j hj⟩

end Incomplete
