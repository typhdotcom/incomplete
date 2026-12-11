module

public import Incomplete.TracePR

/-!
# Universal machine, bit-length complexity, and the invariance theorem

Binary programs `List Bool` correspond bijectively to `Nat` (`bits`, `ofBits`), with
`(bits p).length = bitLen p = Nat.log2 (p + 1)`. `prog e x = 2^e * (2*x + 1) - 1` pairs a machine
index `e` and an input `x` bijectively with `Nat`, as `e` `false` bits followed by the delimited
input (`bits_prog`), at additive length overhead `e + 1`. A number `p` describes `n`
(`Describes p n`) when `p = prog (encPR f) x` for a machine `f` whose least zero on `x` has first
component `n` (`PR.Outputs`); `K n` is the least bit-length of a program describing `n`.

Using the trace checker of `TracePR.lean`, `uChk : PR` verifies witnesses for `Describes`
(`uChk_spec`), `univM : PR` is a universal machine in `PR` itself (`univM_outputs_iff`) that is
additively optimal over all `PR` machines (`univM_optimal`, `K_le_of_outputs`, `K_le_bitLen`), and
`cplxM : PR` halts on `⟨L, n⟩` exactly when `K n ≤ L` (`cplxM_halts_iff`, `isComplex_iff_lt_K`).
-/

@[expose] public section

namespace Incomplete
open PR

attribute [-simp] Nat.add_eq_right Nat.right_eq_add
attribute [local simp] eval_eqz eval_succ

/-! ### Outputs, program packing, and bit-length -/

/-- `f`, run on `x`, outputs `n`: the least `k` with `f(x, k) = 0` has first component `n`. -/
def PR.Outputs (f : PR) (x n : Nat) : Prop :=
  ∃ k, f.eval (val2 k x) = 0 ∧ (∀ j < k, f.eval (val2 j x) ≠ 0) ∧ unpair1 k = n

theorem PR.Outputs.unique {f : PR} {x n n' : Nat} (h : f.Outputs x n) (h' : f.Outputs x n') :
    n = n' := by
  obtain ⟨k, hk, hmin, rfl⟩ := h
  obtain ⟨k', hk', hmin', rfl⟩ := h'
  rcases Nat.lt_trichotomy k k' with hlt | rfl | hlt
  · exact absurd hk (hmin' k hlt)
  · rfl
  · exact absurd hk' (hmin k' hlt)

theorem exists_least {P : Nat → Prop} (k : Nat) (hk : P k) : ∃ m, P m ∧ ∀ j < m, ¬P j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j < k, P j
    · obtain ⟨j, hj, hp⟩ := h; exact ih j hj hp
    · exact ⟨k, hk, fun j hj hp => h ⟨j, hj, hp⟩⟩

/-- Packs machine index `e` and input `x` into a single natural number (bijective on `Nat × Nat`). -/
def prog (e x : Nat) : Nat := 2 ^ e * (2 * x + 1) - 1

/-- Bit-length of `p` under the dyadic bijection `bits : Nat ↔ List Bool`:
`bitLen p = (bits p).length` and `bitLen p ≤ L ↔ p + 1 < 2^(L+1)`. -/
def bitLen (p : Nat) : Nat := Nat.log2 (p + 1)

/-- Dyadic bijection from binary programs `List Bool` to `Nat`. -/
def ofBits : List Bool → Nat
  | [] => 0
  | b :: bs => 2 * ofBits bs + if b then 2 else 1

/-- Inverse of `ofBits`: the binary program corresponding to `p : Nat`. -/
def bits (p : Nat) : List Bool :=
  if _h : p = 0 then []
  else ((p + 1) % 2 == 1) :: bits ((p + 1) / 2 - 1)
termination_by p
decreasing_by omega

private theorem ofBits_succ (b : Bool) (bs : List Bool) :
    ofBits (b :: bs) + 1 = 2 * (ofBits bs + 1) + if b then 1 else 0 := by
  cases b <;> simp [ofBits] <;> omega

theorem ofBits_bits (p : Nat) : ofBits (bits p) = p := by
  by_cases h : p = 0
  · subst h; simp [bits, ofBits]
  · rw [bits, dite_eq_right h, ofBits, ofBits_bits ((p + 1) / 2 - 1)]
    cases hp : ((p + 1) % 2 == 1) <;> simp_all <;> omega
termination_by p
decreasing_by omega

theorem bits_ofBits : ∀ bs : List Bool, bits (ofBits bs) = bs
  | [] => by simp [ofBits, bits]
  | b :: bs => by
    have hne : ofBits (b :: bs) ≠ 0 := by cases b <;> simp [ofBits] <;> omega
    rw [bits, dite_eq_right hne]
    have hdiv : (ofBits (b :: bs) + 1) / 2 - 1 = ofBits bs := by
      rw [ofBits_succ]; cases b <;> simp <;> omega
    have hmod : ((ofBits (b :: bs) + 1) % 2 == 1) = b := by
      rw [ofBits_succ]
      cases b
      · have h0 : (2 * (ofBits bs + 1) + 0) % 2 = 0 := by omega
        rw [ite_eq_right Bool.false_ne_true, h0]; rfl
      · have h1 : (2 * (ofBits bs + 1) + 1) % 2 = 1 := by omega
        rw [ite_eq_left rfl, h1]; rfl
    rw [hdiv, hmod, bits_ofBits bs]

theorem bits_length (p : Nat) : (bits p).length = bitLen p := by
  by_cases h : p = 0
  · subst h; simp [bits, bitLen]
  · rw [bits, dite_eq_right h, List.length_cons, bits_length ((p + 1) / 2 - 1), bitLen, bitLen]
    have hge : 2 ≤ p + 1 := by omega
    have hsub : (p + 1) / 2 - 1 + 1 = (p + 1) / 2 := by omega
    rw [hsub]
    conv => rhs; rw [Nat.log2_def]
    simp [hge]
termination_by p
decreasing_by omega

theorem bitLen_ofBits (bs : List Bool) : bitLen (ofBits bs) = bs.length := by
  rw [← bits_length, bits_ofBits]

theorem prog_succ (e x : Nat) : prog e x + 1 = 2 ^ e * (2 * x + 1) := by
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ e * (2 * x + 1) := by
    calc 1 = 1 * 1 := rfl
      _ ≤ 2 ^ e * (2 * x + 1) := Nat.mul_le_mul h1 (by omega)
  unfold prog; omega

/-- `prog e x` as a binary program: `e` leading `false` bits followed by `[]` (when `x = 0`) or
the delimiter `true` and `bits (x - 1)`. -/
theorem bits_prog (e : Nat) : ∀ x, bits (prog e x) =
    List.replicate e false ++ match x with | 0 => [] | x + 1 => true :: bits x := by
  intro x
  let tail : List Bool := match x with | 0 => [] | y + 1 => true :: bits y
  suffices h : ofBits (List.replicate e false ++ tail) = prog e x by
    rw [← h, bits_ofBits]
  have hsucc : ∀ n bs, ofBits (List.replicate n false ++ bs) + 1 = 2 ^ n * (ofBits bs + 1) := by
    intro n bs
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append, ofBits_succ, ite_eq_right Bool.false_ne_true,
        Nat.add_zero, ih, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
  have hbase : ofBits tail + 1 = 2 * x + 1 := by
    cases x with
    | zero => rfl
    | succ y =>
      dsimp only [tail]
      rw [ofBits_succ, ite_eq_left rfl, ofBits_bits]
  have := hsucc e tail
  rw [hbase, ← prog_succ] at this
  omega

theorem prog_inj {e₁ x₁ e₂ x₂ : Nat} (h : prog e₁ x₁ = prog e₂ x₂) : e₁ = e₂ ∧ x₁ = x₂ := by
  have heq : 2 ^ e₁ * (2 * x₁ + 1) = 2 ^ e₂ * (2 * x₂ + 1) := by
    rw [← prog_succ, ← prog_succ, h]
  have step : ∀ {a b y z : Nat}, a ≤ b → 2 ^ a * (2 * y + 1) = 2 ^ b * (2 * z + 1) →
      a = b ∧ y = z := by
    intro a b y z hab he
    have hb : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← Nat.pow_add, Nat.add_sub_of_le hab]
    rw [hb, Nat.mul_assoc] at he
    have hcancel := Nat.mul_left_cancel (Nat.two_pow_pos a) he
    cases hdiff : b - a with
    | zero =>
      rw [hdiff, Nat.pow_zero, Nat.one_mul] at hcancel
      exact ⟨by omega, by omega⟩
    | succ d =>
      rw [hdiff, Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc] at hcancel
      omega
  rcases Nat.le_total e₁ e₂ with hle | hle
  · exact step hle heq
  · obtain ⟨ha, hb⟩ := step hle heq.symm
    exact ⟨ha.symm, hb.symm⟩

theorem bitLen_le_iff {p L : Nat} : bitLen p ≤ L ↔ p + 1 < 2 ^ (L + 1) := by
  unfold bitLen
  constructor
  · intro h
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h))
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have h1 : L + 1 ≤ Nat.log2 (p + 1) := by omega
    have h2 : 2 ^ (L + 1) ≤ 2 ^ Nat.log2 (p + 1) := Nat.pow_le_pow_right (by decide) h1
    have h3 : 2 ^ Nat.log2 (p + 1) ≤ p + 1 := Nat.log2_self_le (Nat.succ_ne_zero p)
    omega

theorem bitLen_prog_le (e x : Nat) : bitLen (prog e x) ≤ bitLen x + (e + 1) := by
  rw [bitLen_le_iff, prog_succ]
  have hx : x + 1 < 2 ^ (bitLen x + 1) := bitLen_le_iff.1 (Nat.le_refl _)
  have h1 : 2 * x + 1 < 2 ^ (bitLen x + 2) := by
    rw [Nat.pow_succ]; omega
  calc 2 ^ e * (2 * x + 1)
      < 2 ^ e * 2 ^ (bitLen x + 2) := Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos e)
    _ = 2 ^ (bitLen x + (e + 1) + 1) := by rw [← Nat.pow_add]; congr 1; omega

theorem bitLen_le_half (L : Nat) : bitLen L ≤ (L + 1) / 2 := by
  rw [bitLen_le_iff]
  have hpow : ∀ q, 2 * q + 1 < 2 ^ (q + 1) := by
    intro q
    induction q with
    | zero => decide
    | succ q ih => rw [Nat.pow_succ]; omega
  have hq := hpow ((L + 1) / 2)
  omega

theorem bitLen_prog_self_le {e L : Nat} (hL : 2 * e + 3 ≤ L) : bitLen (prog e L) ≤ L := by
  have h1 := bitLen_prog_le e L
  have h2 := bitLen_le_half L
  omega

/-! ### Semantic complexity, uniqueness, and counting -/

/-- `p` describes `n`: `p = prog (encPR f) x` for a machine `f` that outputs `n` on `x`. -/
def Describes (p n : Nat) : Prop := ∃ f : PR, ∃ x : Nat, prog (encPR f) x = p ∧ f.Outputs x n

/-- `n` is `L`-complex: no program of bit-length at most `L` describes it. -/
def IsComplex (L n : Nat) : Prop := ∀ p, bitLen p ≤ L → ¬Describes p n

/-- **Each program describes at most one number** (no consistency hypothesis needed). -/
theorem describes_unique {p n n' : Nat} (h : Describes p n) (h' : Describes p n') : n = n' := by
  obtain ⟨f, x, hp, ho⟩ := h
  obtain ⟨g, y, hp', ho'⟩ := h'
  obtain ⟨he, rfl⟩ := prog_inj (hp.trans hp'.symm)
  obtain rfl : f = g := encPR_inj he
  exact ho.unique ho'

/-- The machine that outputs `n` at once: its first zero is `⟨n, 0⟩`. -/
def constM (n : Nat) : PR := eqz (var 0) (num (PR.pair n 0))

theorem constM_outputs (n x : Nat) : (constM n).Outputs x n := by
  refine ⟨PR.pair n 0, (eval_eqz _ _ _).2 (by simp [val2, eval_var]), fun j hj h => ?_,
    unpair1_pair _ _⟩
  have := (eval_eqz _ _ _).1 h
  simp [val2, eval_var] at this
  omega

/-- **Every number has a description.** -/
theorem describes_exists (n : Nat) : ∃ p, Describes p n :=
  ⟨prog (encPR (constM n)) 0, constM n, 0, rfl, constM_outputs n 0⟩

theorem exists_least_bitLen (n : Nat) :
    ∃ L, (∃ p, bitLen p = L ∧ Describes p n) ∧ ∀ L' < L, ¬∃ p, bitLen p = L' ∧ Describes p n := by
  obtain ⟨p, hp⟩ := describes_exists n
  exact exists_least (P := fun L => ∃ p, bitLen p = L ∧ Describes p n) (bitLen p) ⟨p, rfl, hp⟩

/-- **Kolmogorov complexity `K n`**: the shortest bit-length of a program describing `n`. -/
noncomputable def K (n : Nat) : Nat := (exists_least_bitLen n).choose

theorem K_spec (n : Nat) :
    (∃ p, bitLen p = K n ∧ Describes p n) ∧ ∀ p, Describes p n → K n ≤ bitLen p := by
  obtain ⟨hex, hmin⟩ := (exists_least_bitLen n).choose_spec
  refine ⟨hex, fun p hp => Classical.byContradiction fun hlt => ?_⟩
  exact hmin (bitLen p) (by unfold K at hlt; omega) ⟨p, rfl, hp⟩

theorem isComplex_iff_lt_K (L n : Nat) : IsComplex L n ↔ L < K n := by
  obtain ⟨⟨p₀, hp₀, hD₀⟩, hmin⟩ := K_spec n
  constructor
  · intro hC
    exact Classical.byContradiction fun hle => hC p₀ (by omega) hD₀
  · intro hlt p hp hD
    have := hmin p hD
    omega

/-- **Invariance theorem (in terms of `K`).** Every `PR` machine `f` has a constant overhead `c`
such that `K n ≤ bitLen x + c` whenever `f` outputs `n` on `x`. -/
theorem K_le_of_outputs (f : PR) : ∃ c, ∀ x n, f.Outputs x n → K n ≤ bitLen x + c :=
  ⟨encPR f + 1, fun x n ho =>
    Nat.le_trans ((K_spec n).2 (prog (encPR f) x) ⟨f, x, rfl, ho⟩) (bitLen_prog_le _ _)⟩

/-- The identity machine: halts on `x` at the least `k` with `unpair1 k = x`, outputting `x`. -/
def idM : PR := eqz (fstC (var 0)) (var 1)

theorem idM_outputs (x : Nat) : idM.Outputs x x := by
  have h0 : idM.eval (val2 (PR.pair x 0) x) = 0 := by
    simp [idM, eval_eqz, eval_fstC, eval_var, val2]
  obtain ⟨k, hk, hmin⟩ := exists_least (P := fun k => idM.eval (val2 k x) = 0) _ h0
  refine ⟨k, hk, hmin, ?_⟩
  have := (eval_eqz _ _ _).1 hk
  simpa [eval_fstC, eval_var, val2] using this

/-- **Linear upper bound:** `K n ≤ bitLen n + c` for a fixed constant `c`. -/
theorem K_le_bitLen : ∃ c, ∀ n, K n ≤ bitLen n + c := by
  obtain ⟨c, hc⟩ := K_le_of_outputs idM
  exact ⟨c, fun n => hc n n (idM_outputs n)⟩

/-- **Fewer than `2^(L + 1)` numbers are not `L`-complex.** -/
theorem not_complex_length_lt (L : Nat) (ns : List Nat) (hnd : ns.Nodup)
    (hns : ∀ n ∈ ns, ¬IsComplex L n) : ns.length < 2 ^ (L + 1) := by
  have hd : ∀ n, ∃ p, n ∈ ns → bitLen p ≤ L ∧ Describes p n := fun n => by
    by_cases hn : n ∈ ns
    · obtain ⟨p, hp, hD⟩ : ∃ p, bitLen p ≤ L ∧ Describes p n :=
        Classical.byContradiction fun h => hns n hn fun p hp hD => h ⟨p, hp, hD⟩
      exact ⟨p, fun _ => ⟨hp, hD⟩⟩
    · exact ⟨0, fun h => absurd h hn⟩
  let g : Nat → Nat := fun n => Classical.choose (hd n)
  have hg : ∀ n ∈ ns, bitLen (g n) ≤ L ∧ Describes (g n) n :=
    fun n hn => Classical.choose_spec (hd n) hn
  have hnd' : (ns.map g).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact hnd.imp_of_mem fun ha hb hab e =>
      hab (describes_unique (hg _ ha).2 (e ▸ (hg _ hb).2))
  have hsub : ns.map g ⊆ List.range (2 ^ (L + 1) - 1) := fun p hp => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hp
    have hlt : g n + 1 < 2 ^ (L + 1) := bitLen_le_iff.1 (hg n hn).1
    exact List.mem_range.2 (by omega)
  have hle : ns.length ≤ 2 ^ (L + 1) - 1 := by
    simpa using hnd'.length_le_of_subset hsub
  have hpos : 0 < 2 ^ (L + 1) := Nat.two_pow_pos _
  omega

/-- **All but finitely many numbers are `L`-complex.** -/
theorem isComplex_eventually (L : Nat) : ∃ N, ∀ n, N ≤ n → IsComplex L n := by
  suffices h : ∀ m, ∃ N, ∀ n, N ≤ n → ∀ p < m, ¬Describes p n by
    obtain ⟨N, hN⟩ := h (2 ^ (L + 1) - 1)
    refine ⟨N, fun n hn p hp => hN n hn p ?_⟩
    have := bitLen_le_iff.1 hp
    omega
  intro m
  induction m with
  | zero => exact ⟨0, fun _ _ _ hp => absurd hp (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ n₀, Describes m n₀
    · obtain ⟨n₀, h₀⟩ := h
      refine ⟨max N (n₀ + 1), fun n hn p hp hD => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
      · exact hN n (Nat.le_trans (Nat.le_max_left _ _) hn) p hp hD
      · have := describes_unique h₀ hD
        have := Nat.le_trans (Nat.le_max_right _ _) hn
        omega
    · refine ⟨N, fun n hn p hp hD => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
      · exact hN n hn p hp hD
      · exact h ⟨n, hD⟩

/-- **Counting bound in terms of `K`:** fewer than `2^(L + 1)` numbers have `K n ≤ L`. -/
theorem K_le_length_lt (L : Nat) (ns : List Nat) (hnd : ns.Nodup)
    (hns : ∀ n ∈ ns, K n ≤ L) : ns.length < 2 ^ (L + 1) :=
  not_complex_length_lt L ns hnd fun n hn hC => by
    have := (isComplex_iff_lt_K L n).1 hC
    have := hns n hn
    omega

/-- **Cofinite complexity:** for every `L`, all sufficiently large `n` satisfy `L < K n`. -/
theorem K_eventually (L : Nat) : ∃ N, ∀ n, N ≤ n → L < K n := by
  obtain ⟨N, hN⟩ := isComplex_eventually L
  exact ⟨N, fun n hn => (isComplex_iff_lt_K L n).1 (hN n hn)⟩

/-! ### The universal verifier `uChk`, universal machine `univM`, and `cplxM` -/

/-- Computes `2 ^ (ρ 0)`. -/
def pow2C : PR := prec (num 1) (dblC (var 0))

theorem pow2C_computes : Computes1 pow2C (2 ^ ·) := by
  intro ρ
  have hdbl : ∀ a ν, (dblC a).eval ν = a.eval ν + a.eval ν := fun a ν =>
    eval_comp2 addC_computes a a ν
  simp only [pow2C, PR.eval]
  generalize ρ 0 = y
  induction y with
  | zero => simp [recNat, eval_num]
  | succ y ih =>
    rw [recNat_succ, hdbl, eval_var, vcons_zero, ih, Nat.pow_succ]
    omega

private theorem nzC_computes : Computes2 nzC fun k b => nzC.eval (val2 k b) := by
  have hle : ∀ ν, nzC.eval ν ≤ 1 := fun ν => by
    have hv : ν = vcons (ν 0) (tl ν) := by funext i; cases i <;> rfl
    rw [hv]
    cases ν 0 with
    | zero => rw [nzC, eval_prec_zero, eval_num]; omega
    | succ k => rw [nzC, eval_prec_succ, eval_andz]; split <;> omega
  intro ρ
  have hv : ρ = vcons (ρ 0) (vcons (ρ 1) (tl (tl ρ))) := by
    funext i; rcases i with _ | _ | i <;> rfl
  have h0 : nzC.eval ρ = 0 ↔ nzC.eval (val2 (ρ 0) (ρ 1)) = 0 := by
    have hb : ρ 1 = pair (unpair1 (ρ 1)) (pair (unpair1 (unpair2 (ρ 1))) (unpair2 (unpair2 (ρ 1)))) := by
      simp [pair_unpair]
    conv => lhs; rw [hv, hb]
    conv => rhs; rw [val2, hb]
    rw [eval_nzC, eval_nzC]
  have h1 := hle ρ
  have h2 := hle (val2 (ρ 0) (ρ 1))
  dsimp only
  omega

/-- Verifies a description witness `w` (var `1`) for program `p` (var `0`) outputting `n` (var `2`).
`w` packs `(e, x, k, tk, ts)`: `p = prog e x`, `unpair1 k = n`, `tk` certifies `(decPR e)(x, k) = 0`,
and `ts` certifies `(decPR e)(x, j) ≠ 0` for all `j < k`. -/
def uChk : PR :=
  let e := fldC 0 (var 1)
  let x := fldC 1 (var 1)
  let k := fldC 2 (var 1)
  let tk := fldC 3 (var 1)
  let ts := restC 4 (var 1)
  andz (eqz (PR.succ (var 0)) (mulP (push e pow2C) (PR.succ (dblC x)))) <|
  andz (eqz (fstC k) (var 2)) <|
  andz (push tk traceC) <|
  andz (eqz (tjC tk) (tjudgC e (consC k (consC x (num 0))) (num 0))) <|
  comp2 nzC k (cpair ts (cpair e x))

theorem uChk_eval (p w n : Nat) (ρ : Val) :
    uChk.eval (vcons p (vcons w (vcons n ρ))) = 0 ↔
      let e := fld 0 w
      let x := fld 1 w
      let k := fld 2 w
      let tk := fld 3 w
      let ts := rest 4 w
      p + 1 = 2 ^ e * (2 * x + 1) ∧
      unpair1 k = n ∧
      (decTrace tk).check = true ∧
      (decTrace tk).j = ⟨decPR e, [k, x], 0⟩ ∧
      nzC.eval (val2 k (pair ts (pair e x))) = 0 := by
  have hite : ∀ P : Prop, [Decidable P] → (if P then (0 : Nat) else 1) = 0 ↔ P := fun P _ => by
    split <;> simp_all
  simp only [uChk, eval_andz, hite, eval_eqz, eval_succ, eval_var, eval_mulP,
    eval_push pow2C_computes, dblC, eval_comp2 addC_computes, eval_fstC, eval_fldC, eval_restC,
    eval_push traceC_computes, eval_tjC, eval_tjudgC, eval_consC, eval_num, traceNum_eq_zero,
    eval_comp2 nzC_computes, eval_cpair, vcons_zero, vcons_succ]
  have hmul : ∀ x : Nat, x + x + 1 = 2 * x + 1 := fun x => by omega
  have hJ : tjNum (fld 3 w) = pair (fld 0 w) (pair (pair (fld 2 w) (pair (fld 1 w) 0 + 1) + 1) 0) ↔
      (decTrace (fld 3 w)).j = ⟨decPR (fld 0 w), [fld 2 w, fld 1 w], 0⟩ := by
    rw [childTJ_iff, encTJudg, encPR_dec, encList2_eq]
  rw [hmul, hJ]

theorem uChk_computes : Computes3 uChk fun p w n => uChk.eval (val3 p w n) := by
  intro ρ
  have heq : ∀ p w n ρ₁ ρ₂,
      uChk.eval (vcons p (vcons w (vcons n ρ₁))) = uChk.eval (vcons p (vcons w (vcons n ρ₂))) := by
    intro p w n ρ₁ ρ₂
    have h : uChk.eval (vcons p (vcons w (vcons n ρ₁))) = 0 ↔
        uChk.eval (vcons p (vcons w (vcons n ρ₂))) = 0 := by
      rw [uChk_eval, uChk_eval]
    have hle : ∀ ν, uChk.eval ν ≤ 1 := fun ν => by
      unfold uChk; rw [eval_andz]; split <;> omega
    have h1 := hle (vcons p (vcons w (vcons n ρ₁)))
    have h2 := hle (vcons p (vcons w (vcons n ρ₂)))
    omega
  have : vcons (ρ 0) (vcons (ρ 1) (vcons (ρ 2) (tl (tl (tl ρ))))) = ρ := by
    funext i; rcases i with _ | _ | _ | i <;> rfl
  conv => lhs; rw [← this]
  exact heq (ρ 0) (ρ 1) (ρ 2) _ _

/-- **Bridge theorem:** `uChk` accepts some witness `w` for `(p, n)` iff `Describes p n`. -/
theorem uChk_spec (p n : Nat) : (∃ w, uChk.eval (val3 p w n) = 0) ↔ Describes p n := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hp, hn, hc, hj, hnz⟩ := (uChk_eval p w n _).1 hw
    refine ⟨decPR (fld 0 w), fld 1 w, ?_, fld 2 w, ?_, nzC_sound hnz, hn⟩
    · rw [encPR_dec]
      have := prog_succ (fld 0 w) (fld 1 w)
      omega
    · have hs := Trace.check_sound _ hc
      rw [hj, listVal_pair] at hs
      exact hs
  · rintro ⟨f, x, hp, k, hk, hmin, hn⟩
    obtain ⟨tk, htk, hj⟩ := Trace.check_complete f [k, x]
    rw [listVal_pair, hk] at hj
    obtain ⟨ts, hts⟩ := nzC_complete f x k hmin
    let w := pair (encPR f) (pair x (pair k (pair (encTrace tk) ts)))
    refine ⟨w, (uChk_eval p w n _).2 ?_⟩
    simp only [w, fld, rest, unpair1_pair, unpair2_pair, decPR_enc, decTrace_enc]
    refine ⟨?_, hn, htk, hj, hts _⟩
    rw [← hp, prog_succ]

/-- **The universal machine** in `PR`: on input `p` and witness `k = ⟨n, w⟩`, runs `uChk(p, w, n)`. -/
def univM : PR := comp3 uChk (var 1) (sndC (var 0)) (fstC (var 0))

theorem univM_eval (k p : Nat) :
    univM.eval (val2 k p) = uChk.eval (val3 p (unpair2 k) (unpair1 k)) := by
  simp only [univM, eval_comp3 uChk_computes, eval_var, eval_sndC, eval_fstC, val2, vcons_zero,
    vcons_succ]

/-- **`univM` realizes `Describes` exactly.** -/
theorem univM_outputs_iff (p n : Nat) : univM.Outputs p n ↔ Describes p n := by
  constructor
  · rintro ⟨k, hk, -, rfl⟩
    rw [univM_eval] at hk
    exact (uChk_spec p (unpair1 k)).1 ⟨unpair2 k, hk⟩
  · intro hD
    obtain ⟨w, hw⟩ := (uChk_spec p n).2 hD
    have h0 : univM.eval (val2 (pair n w) p) = 0 := by
      rw [univM_eval, unpair1_pair, unpair2_pair]; exact hw
    obtain ⟨k, hk, hmin⟩ := exists_least (P := fun k => univM.eval (val2 k p) = 0) _ h0
    refine ⟨k, hk, hmin, ?_⟩
    rw [univM_eval] at hk
    exact describes_unique ((uChk_spec p (unpair1 k)).1 ⟨unpair2 k, hk⟩) hD

/-- **Invariance theorem (additive optimality of `univM`).** Every `PR` machine `f` is simulated
by `univM` at a constant bit-length overhead `c` independent of input and output. -/
theorem univM_optimal (f : PR) :
    ∃ c, ∀ x n, f.Outputs x n → ∃ p, bitLen p ≤ bitLen x + c ∧ univM.Outputs p n :=
  ⟨encPR f + 1, fun x _ ho =>
    ⟨prog (encPR f) x, bitLen_prog_le _ _, (univM_outputs_iff _ _).2 ⟨f, x, rfl, ho⟩⟩⟩

/-- Halts on `⟨L, n⟩` iff some program `p` of bit-length `≤ L` describes `n`. -/
def cplxM : PR :=
  andz (leq (PR.succ (PR.succ (fstC (var 0)))) (push (PR.succ (fstC (var 1))) pow2C))
    (comp3 uChk (fstC (var 0)) (sndC (var 0)) (sndC (var 1)))

theorem cplxM_halts_iff (L n : Nat) : cplxM.Halts (PR.pair L n) ↔ ¬IsComplex L n := by
  have hite : ∀ P : Prop, [Decidable P] → (if P then (0 : Nat) else 1) = 0 ↔ P := fun P _ => by
    split <;> simp_all
  constructor
  · rintro ⟨k, hk⟩ hC
    simp only [cplxM, eval_andz, hite, eval_leq, eval_succ, eval_fstC, eval_var,
      eval_push pow2C_computes, eval_comp3 uChk_computes, eval_sndC, val2, vcons_zero,
      vcons_succ, unpair1_pair, unpair2_pair, Nat.sub_eq_zero_iff_le] at hk
    have hlen : bitLen (unpair1 k) ≤ L := bitLen_le_iff.2 (by omega)
    exact hC (unpair1 k) hlen ((uChk_spec _ _).1 ⟨unpair2 k, hk.2⟩)
  · intro hn
    obtain ⟨p, hp, hD⟩ : ∃ p, bitLen p ≤ L ∧ Describes p n :=
      Classical.byContradiction fun h => hn fun p hp hD => h ⟨p, hp, hD⟩
    obtain ⟨w, hw⟩ := (uChk_spec p n).2 hD
    refine ⟨pair p w, ?_⟩
    simp only [cplxM, eval_andz, hite, eval_leq, eval_succ, eval_fstC, eval_var,
      eval_push pow2C_computes, eval_comp3 uChk_computes, eval_sndC, val2, vcons_zero,
      vcons_succ, unpair1_pair, unpair2_pair, Nat.sub_eq_zero_iff_le]
    have hlt := bitLen_le_iff.1 hp
    exact ⟨by omega, hw⟩

end Incomplete
