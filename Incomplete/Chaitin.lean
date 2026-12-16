module

public import Incomplete.UnivPR
public import Incomplete.Diag
public import Incomplete.BProvLogic
import all Lean.Level

/-!
# Chaitin's incompleteness theorem

`Complex L n` is the closed Π₁ sentence `notHalts cplxM (PR.pair L n)`, asserting `L < K n` — no
binary program of length at most `L` describes `n` under the universal machine `univM`
(`UnivPR.lean`). Its negation `Complex L n → ⊥` is definitionally `halts cplxM (PR.pair L n)`.

Typing (`complex_ty`, `bcomplex_ty`), counting (`K_le_length_lt`), cofinite truth (`K_eventually`),
and adequacy hold for every `L` and `n`: every `n` with `K n ≤ L` is refuted (`complex_refute`,
`bcomplex_refute`), every provable `Complex L n` in a consistent theory satisfies `L < K n`
(`complex_sound`, `bcomplex_sound`), and every `n` with `L < K n` is irrefutable under `HaltsSound`
(`complex_irrefutable`) and unconditionally in `clEnv` (`bcomplex_irrefutable`).

For any checker `T`, `chaitinM T` takes `L` as input and searches for a `T`-proof of `Complex L n`.
For every `L ≥ 2 * encPR (chaitinM T) + 3`, the program `prog (encPR (chaitinM T)) L` has
bit-length at most `L`, so any proof of `Complex L n` yields a shortest witness `⟨n₀, p₀⟩` whose
output `n₀` has both `Complex L n₀` provable and `¬Complex L n₀` provable (`chaitin_core`). Hence
in any consistent well-formed extension of `natEnv`, there is a threshold `c` above which
`Complex L n` is unprovable for every `L ≥ c` and every `n` (`chaitin`), and under `HaltsSound`
independent (neither provable nor refutable) for every `L ≥ c` and every `n` with `L < K n`
(`chaitin_independent`). For the `{Prop, Type}` fragment of `clEnv`, both hold above a threshold
with no hypotheses (`chaitin_unconditional`).
-/

@[expose] public section

namespace Incomplete
open Lean4Lean Obj PR

/-! ### The complexity sentence -/

/-- **`L < K n`**, as a closed Π₁ sentence: no binary program of length at most `L` describes `n`.
Its negation `Complex L n → ⊥` is definitionally `halts cplxM (PR.pair L n)`. -/
def Complex (L n : Nat) : VExpr := notHalts cplxM (PR.pair L n)

theorem complex_true_iff (L n : Nat) : ¬cplxM.Halts (PR.pair L n) ↔ L < K n := by
  rw [cplxM_halts_iff, Classical.not_not, isComplex_iff_lt_K]

theorem complex_ty_of_hasNat {env : VEnv} (H : HasNat env) (henv : env.Ordered) (L n : Nat) :
    env.HasType 0 [] (Complex L n) (.sort .zero) :=
  notHalts_prop H henv cplxM (PR.pair L n)

theorem complex_ty (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) (L n : Nat) :
    env.HasType 0 [] (Complex L n) (.sort .zero) :=
  complex_ty_of_hasNat (hasNat_natEnv.mono hext) hwf.ordered L n

theorem bcomplex_ty (L n : Nat) : BDefEq clEnv [] (Complex L n) (Complex L n) (.sort .zero) := by
  have h := bnotHaltsT hasNat_clEnv clEnv_ordered cplxM (PR.pair L n)
  exact BDefEq.defeq (.sortDF (l := .imax (.succ .zero) (.imax .zero .zero)) (l' := .zero)
    ⟨trivial, ⟨trivial, trivial⟩⟩ trivial
    (VLevel.equiv_def.2 fun _ => by simp [VLevel.eval, Lean.Nat.imax])
    (by simp [VLevel.eval, Lean.Nat.imax])) h

/-! ### Adequacy (for all `L` and `n`) -/

/-- Every `n` with `K n ≤ L` has `¬Complex L n` provable. -/
theorem complex_refute_of_hasNat {env : VEnv} (H : HasNat env) (henv : env.Ordered) {L n : Nat}
    (h : K n ≤ L) : Provable env (halts cplxM (PR.pair L n)) :=
  halts_provable H henv
    ((cplxM_halts_iff L n).2 fun hC => by have := (isComplex_iff_lt_K L n).1 hC; omega)

theorem complex_refute (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {L n : Nat}
    (h : K n ≤ L) : Provable env (halts cplxM (PR.pair L n)) :=
  complex_refute_of_hasNat (hasNat_natEnv.mono hext) hwf.ordered h

/-- In a consistent theory, a provable `Complex L n` is true (`L < K n`). -/
theorem complex_sound_of_hasNat {env : VEnv} (H : HasNat env) (henv : env.Ordered)
    (hC : Consistent env) {L n : Nat} (h : Provable env (Complex L n)) : L < K n :=
  Classical.byContradiction fun hn => hC (refute (complex_refute_of_hasNat H henv (by omega)) h)

theorem complex_sound (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) (hC : Consistent env)
    {L n : Nat} (h : Provable env (Complex L n)) : L < K n :=
  complex_sound_of_hasNat (hasNat_natEnv.mono hext) hwf.ordered hC h

/-- Under `HaltsSound`, a true `Complex L n` (`L < K n`) is not refutable. -/
theorem complex_irrefutable (env : VEnv) (hS : HaltsSound env) {L n : Nat} (h : L < K n) :
    ¬Provable env (halts cplxM (PR.pair L n)) :=
  fun hp => ((cplxM_halts_iff L n).1 (hS _ _ hp)) ((isComplex_iff_lt_K L n).2 h)

/-- Every `n` with `K n ≤ L` has `¬Complex L n` provable in the fragment of `clEnv`. -/
theorem bcomplex_refute {L n : Nat} (h : K n ≤ L) :
    BProvable clEnv (halts cplxM (PR.pair L n)) :=
  bhalts_provable hasNat_clEnv clEnv_ordered
    ((cplxM_halts_iff L n).2 fun hC => by have := (isComplex_iff_lt_K L n).1 hC; omega)

/-- A provable `Complex L n` in the fragment of `clEnv` is true (`L < K n`). -/
theorem bcomplex_sound {L n : Nat} (h : BProvable clEnv (Complex L n)) : L < K n :=
  Classical.byContradiction fun hn => clEnv_bconsistent (brefute (bcomplex_refute (by omega)) h)

/-- A true `Complex L n` (`L < K n`) is not refutable in the fragment of `clEnv`. -/
theorem bcomplex_irrefutable {L n : Nat} (h : L < K n) :
    ¬BProvable clEnv (halts cplxM (PR.pair L n)) :=
  fun hp => ((cplxM_halts_iff L n).1 (clEnv_bhaltsSound hp)) ((isComplex_iff_lt_K L n).2 h)

/-! ### Chaitin's machine -/

/-- Computes `encExpr (Complex L n)` from `L` in variable `1` and `n = unpair1 (var 0)`. -/
def cplxNumC : PR :=
  tagC 7 5 (cpair (numC (encExpr nat)) (tagC 7 5 (cpair
    (tagC 7 3 (cpair (numC (encExpr (.appN (.const ``Nat.rec [.succ .zero])
      [motive (.sort .zero), trueS, .lam nat (.lam (.sort .zero) falseS)])))
      (tagC 7 3 (cpair (tagC 7 3 (cpair (numC cplxM.code)
        (push (cpair (var 1) (fstC (var 0))) litC)))
        (numC (encExpr (.bvar 0)))))))
    (numC (encExpr falseS)))))

theorem eval_cplxNumC (k L : Nat) :
    cplxNumC.eval (val2 k L) = encExpr (Complex L (unpair1 k)) := by
  simp only [cplxNumC, eval_tagC, eval_cpair, eval_numC, eval_push litC_computes, eval_var,
    eval_fstC, val2, vcons_zero, vcons_succ]
  exact diagNum_code cplxM (PR.pair L (unpair1 k))

/-- **Chaitin's machine** for the checker `T`: on input `L` and step `⟨n, p⟩`, it runs `T` on
the number of `Complex L n` and `p`. -/
def chaitinM (T : PR) : PR := comp2 T cplxNumC (sndC (var 0))

theorem chaitinM_eval {T : PR} {Fc : Nat → Nat → Nat} (hT : Computes2 T Fc) (k L : Nat) :
    (chaitinM T).eval (val2 k L) = Fc (encExpr (Complex L (unpair1 k))) (unpair2 k) := by
  rw [chaitinM, eval_comp2 hT, eval_cplxNumC]
  simp only [eval_sndC, eval_var, val2, vcons_zero]

/-- **Chaitin's theorem, abstractly**, over a checker `T` computing `Fc` that accepts exactly the
theorems of `Pr`: for every `L ≥ 2 * encPR (chaitinM T) + 3`, no `Complex L n` satisfies `Pr`. -/
theorem chaitin_core {Pr : VExpr → Prop} {T : PR} {Fc : Nat → Nat → Nat} (hT : Computes2 T Fc)
    (hsound : ∀ (P : VExpr) (p : Nat), Fc (encExpr P) p = 0 → Pr P)
    (hcomp : ∀ P : VExpr, Pr P → ∃ p, Fc (encExpr P) p = 0)
    (hsigma : ∀ L n, K n ≤ L → Pr (halts cplxM (PR.pair L n)))
    (hcon : ∀ L n, Pr (halts cplxM (PR.pair L n)) → Pr (Complex L n) → False) :
    ∀ L, 2 * encPR (chaitinM T) + 3 ≤ L → ∀ n, ¬Pr (Complex L n) := by
  intro L hL n h
  obtain ⟨pf, hpf⟩ := hcomp _ h
  have hH : (chaitinM T).eval (val2 (PR.pair n pf) L) = 0 := by
    rw [chaitinM_eval hT, unpair1_pair, unpair2_pair]; exact hpf
  obtain ⟨k, hk, hmin⟩ := exists_least (P := fun k => (chaitinM T).eval (val2 k L) = 0) _ hH
  have hO : (chaitinM T).Outputs L (unpair1 k) := ⟨k, hk, hmin, rfl⟩
  have hD : Describes (prog (encPR (chaitinM T)) L) (unpair1 k) :=
    ⟨chaitinM T, L, rfl, hO⟩
  have hle : K (unpair1 k) ≤ L :=
    Nat.le_trans ((K_spec _).2 _ hD) (bitLen_prog_self_le hL)
  rw [chaitinM_eval hT] at hk
  exact hcon L (unpair1 k) (hsigma L (unpair1 k) hle) (hsound _ _ hk)

/-! ### Chaitin's incompleteness theorem -/

/-- **Chaitin's incompleteness theorem.** For every consistent ordered environment with `Nat`
and tables `T` for it, there is a threshold `c` such that `Complex L n` (`L < K n`) is unprovable
for every `L ≥ c` and every `n`. (Typing, the `< 2^(L + 1)` counting bound, cofinite truth, and
adequacy hold for every `L` independently of `c`.) -/
theorem chaitin_of_hasNat {env : VEnv} (H : HasNat env) (henv : env.Ordered) {T : Tables}
    (hT : TablesFor env T) (hC : Consistent env) :
    ∃ c, ∀ L, c ≤ L → ∀ n, ¬Provable env (Complex L n) :=
  ⟨2 * encPR (chaitinM (chkT T)) + 3,
    chaitin_core (fun ρ => eval_chkT ρ)
      (fun P k h => (chkNum_eq_zero hT P).1 ⟨k, h⟩)
      (fun P h => (chkNum_eq_zero hT P).2 h)
      (fun _ _ h => complex_refute_of_hasNat H henv h)
      (fun _ _ h1 h2 => hC (refute h1 h2))⟩

/-- **Chaitin's incompleteness theorem** for a consistent well-formed extension of `natEnv`. -/
theorem chaitin (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (hC : Consistent env) :
    ∃ c, ∀ L, c ≤ L → ∀ n, ¬Provable env (Complex L n) :=
  chaitin_of_hasNat (hasNat_natEnv.mono hext) hwf.ordered hT hC

/-- **Chaitin independence.** Under `HaltsSound`, above a threshold `c`, `Complex L n` (`L < K n`)
is neither provable nor refutable (its negation `Complex L n → ⊥` is definitionally
`halts cplxM (PR.pair L n)`) for every `L ≥ c` and every `n` with `L < K n`. -/
theorem chaitin_independent_of_hasNat {env : VEnv} (H : HasNat env) (henv : env.Ordered)
    {T : Tables} (hT : TablesFor env T) (hS : HaltsSound env) :
    ∃ c, ∀ L, c ≤ L → ∀ n, L < K n →
      ¬Provable env (Complex L n) ∧ ¬Provable env (halts cplxM (PR.pair L n)) := by
  obtain ⟨c, hc⟩ := chaitin_of_hasNat H henv hT (HaltsSound.consistent_of_hasNat H henv hS)
  exact ⟨c, fun L hL n hK => ⟨hc L hL n, complex_irrefutable env hS hK⟩⟩

/-- **Chaitin independence** for a well-formed extension of `natEnv`. -/
theorem chaitin_independent (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (hS : HaltsSound env) :
    ∃ c, ∀ L, c ≤ L → ∀ n, L < K n →
      ¬Provable env (Complex L n) ∧ ¬Provable env (halts cplxM (PR.pair L n)) :=
  chaitin_independent_of_hasNat (hasNat_natEnv.mono hext) hwf.ordered hT hS

/-- **Chaitin's theorem for the `{Prop, Type}` fragment of `clEnv`**, with no hypotheses:
above a threshold `c`, `Complex L n` (`L < K n`) is unprovable for every `L ≥ c` and every `n`, and
also irrefutable (`halts cplxM (PR.pair L n)` is unprovable) for every `n` with `L < K n`. -/
theorem chaitin_unconditional :
    ∃ c, ∀ L, c ≤ L →
      (∀ n, ¬BProvable clEnv (Complex L n)) ∧
      ∀ n, L < K n → ¬BProvable clEnv (halts cplxM (PR.pair L n)) :=
  ⟨2 * encPR (chaitinM (bchkT clT)) + 3, fun L hL =>
    ⟨chaitin_core (bchkT_computes clT)
       bchk_sound
       (fun _ h => bchkNum_complete clEnv_tables h)
       (fun _ _ h => bcomplex_refute h)
       (fun _ _ h1 h2 => clEnv_bconsistent (brefute h1 h2)) L hL,
     fun _ h => bcomplex_irrefutable h⟩⟩

/-- For each sufficiently high complexity bound, the claim is true and
undecidable in the bounded classical theory for all but finitely many inputs. -/
theorem chaitin_cofinite :
    ∃ c, ∀ L, c ≤ L → ∃ N, ∀ n, N ≤ n →
      L < K n ∧ ¬BProvable clEnv (Complex L n) ∧
      ¬BProvable clEnv (halts cplxM (PR.pair L n)) := by
  obtain ⟨c, hc⟩ := chaitin_unconditional
  refine ⟨c, fun L hL => ?_⟩
  obtain ⟨N, hN⟩ := K_eventually L
  exact ⟨N, fun n hn => ⟨hN n hn, (hc L hL).1 n, (hc L hL).2 n (hN n hn)⟩⟩

end Incomplete
