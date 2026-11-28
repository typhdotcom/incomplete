import Incomplete.UnivPR
import Incomplete.Diag
import Incomplete.BProvLogic

/-!
# Chaitin's incompleteness theorem

`Complex L n` is the closed Π₁ sentence `notHalts cplxM (PR.pair L n)`, asserting that no program
of bit-length at most `L` describes `n` under the universal machine `univM` (`UnivPR.lean`). Its
negation `Complex L n → ⊥` is definitionally `halts cplxM (PR.pair L n)`.

`Complex L n` is faithful for every `L` and `n`: every non-`L`-complex number is refuted
(`complex_refute`, `bcomplex_refute`), every provable `Complex L n` in a consistent theory is true
(`complex_sound`, `bcomplex_sound`), and every true `Complex L n` is irrefutable under `HaltsSound`
(`complex_irrefutable`) and unconditionally in `clEnv` (`bcomplex_irrefutable`).

For any checker `T`, `chaitinM T` takes `L` as input and searches for a `T`-proof of `Complex L n`.
For every `L ≥ 2 * encPR (chaitinM T) + 3`, the program `prog (encPR (chaitinM T)) L` has
bit-length at most `L`, so any proof of `Complex L n` yields a shortest witness `⟨n₀, p₀⟩` whose
output `n₀` is both provably `L`-complex and refutably not `L`-complex (`chaitin_core`). Hence in
any consistent well-formed extension of `natEnv`, there is a threshold `c` above which `Complex L n`
is unprovable for every `L ≥ c` and every `n`, and under `HaltsSound` independent (neither provable
nor refutable) for every `L`-complex `n` (`chaitin`). For the `{Prop, Type}` fragment of `clEnv`,
full independence above the threshold holds with no hypotheses (`chaitin_unconditional`).
-/

namespace Incomplete
open Lean4Lean Obj PR

/-! ### The complexity sentence -/

/-- **`n` is `L`-complex**, as a closed Π₁ sentence: no program of bit-length at most `L`
describes `n`. Its negation `Complex L n → ⊥` is definitionally `halts cplxM (PR.pair L n)`. -/
def Complex (L n : Nat) : VExpr := notHalts cplxM (PR.pair L n)

theorem complex_true_iff (L n : Nat) : ¬cplxM.Halts (PR.pair L n) ↔ IsComplex L n := by
  rw [cplxM_halts_iff]; exact Classical.not_not

theorem complex_ty (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) (L n : Nat) :
    env.HasType 0 [] (Complex L n) (.sort .zero) :=
  notHalts_prop (hasNat_natEnv.mono hext) hwf.ordered cplxM (PR.pair L n)

theorem bcomplex_ty (L n : Nat) : BDefEq clEnv [] (Complex L n) (Complex L n) (.sort .zero) := by
  have h := bnotHaltsT hasNat_clEnv clEnv_ordered cplxM (PR.pair L n)
  exact BDefEq.defeq (.sortDF (l := .imax (.succ .zero) (.imax .zero .zero)) (l' := .zero)
    ⟨trivial, ⟨trivial, trivial⟩⟩ trivial
    (VLevel.equiv_def.2 fun _ => by simp [VLevel.eval, Lean.Nat.imax])
    (by simp [VLevel.eval, Lean.Nat.imax])) h

/-! ### Adequacy (for all `L` and `n`) -/

/-- Every non-`L`-complex number has `¬Complex L n` provable. -/
theorem complex_refute (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {L n : Nat}
    (h : ¬IsComplex L n) : Provable env (halts cplxM (PR.pair L n)) :=
  halts_provable (hasNat_natEnv.mono hext) hwf.ordered ((cplxM_halts_iff L n).2 h)

/-- In a consistent theory, a provable `Complex L n` is true. -/
theorem complex_sound (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) (hC : Consistent env)
    {L n : Nat} (h : Provable env (Complex L n)) : IsComplex L n :=
  Classical.byContradiction fun hn => hC (refute (complex_refute env hwf hext hn) h)

/-- Under `HaltsSound`, a true `Complex L n` is not refutable (`¬Complex L n` is unprovable). -/
theorem complex_irrefutable (env : VEnv) (hS : HaltsSound env) {L n : Nat} (h : IsComplex L n) :
    ¬Provable env (halts cplxM (PR.pair L n)) :=
  fun hp => ((cplxM_halts_iff L n).1 (hS _ _ hp)) h

/-- Every non-`L`-complex number has `¬Complex L n` provable in the fragment of `clEnv`. -/
theorem bcomplex_refute {L n : Nat} (h : ¬IsComplex L n) :
    BProvable clEnv (halts cplxM (PR.pair L n)) :=
  bhalts_provable hasNat_clEnv clEnv_ordered ((cplxM_halts_iff L n).2 h)

/-- A provable `Complex L n` in the fragment of `clEnv` is true. -/
theorem bcomplex_sound {L n : Nat} (h : BProvable clEnv (Complex L n)) : IsComplex L n :=
  Classical.byContradiction fun hn => clEnv_bconsistent (brefute (bcomplex_refute hn) h)

/-- A true `Complex L n` is not refutable in the fragment of `clEnv`. -/
theorem bcomplex_irrefutable {L n : Nat} (h : IsComplex L n) :
    ¬BProvable clEnv (halts cplxM (PR.pair L n)) :=
  fun hp => ((cplxM_halts_iff L n).1 (clEnv_bhaltsSound hp)) h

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
    (hsigma : ∀ L n, ¬IsComplex L n → Pr (halts cplxM (PR.pair L n)))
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
  have hlen : bitLen (prog (encPR (chaitinM T)) L) ≤ L := bitLen_prog_self_le hL
  have hnotC : ¬IsComplex L (unpair1 k) := fun hC => hC _ hlen hD
  rw [chaitinM_eval hT] at hk
  exact hcon L (unpair1 k) (hsigma L (unpair1 k) hnotC) (hsound _ _ hk)

/-! ### Chaitin's incompleteness theorem -/

/-- **Chaitin's incompleteness theorem.** For every consistent well-formed extension of `natEnv`
and tables `T` for it, there is a threshold `c` such that for every `L ≥ c`: `Complex L n` is a
closed proposition for every `n`, fewer than `2^(L + 1)` numbers fail `IsComplex L n` (so every `n`
from some `N` on is `L`-complex), `Complex L n` is unprovable for every `n`, and under `HaltsSound`
its negation `halts cplxM (PR.pair L n)` (definitionally `Complex L n → ⊥`) is also unprovable for
every `L`-complex `n`. -/
theorem chaitin (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (hC : Consistent env) :
    ∃ c, ∀ L, c ≤ L →
      (∀ n, env.HasType 0 [] (Complex L n) (.sort .zero)) ∧
      (∀ ns : List Nat, ns.Nodup → (∀ n ∈ ns, ¬IsComplex L n) → ns.length < 2 ^ (L + 1)) ∧
      (∃ N, ∀ n, N ≤ n → IsComplex L n) ∧
      (∀ n, ¬Provable env (Complex L n)) ∧
      ∀ n, IsComplex L n → HaltsSound env → ¬Provable env (halts cplxM (PR.pair L n)) :=
  ⟨2 * encPR (chaitinM (chkT T)) + 3, fun L hL =>
    ⟨fun n => complex_ty env hwf hext L n,
     not_complex_length_lt L,
     isComplex_eventually L,
     chaitin_core (fun ρ => eval_chkT ρ)
       (fun P k h => (chkNum_eq_zero hT P).1 ⟨k, h⟩)
       (fun P h => (chkNum_eq_zero hT P).2 h)
       (fun _ _ h => complex_refute env hwf hext h)
       (fun _ _ h1 h2 => hC (refute h1 h2)) L hL,
     fun _ h hS => complex_irrefutable env hS h⟩⟩

/-- **Chaitin's theorem for the `{Prop, Type}` fragment of `clEnv`**, with no hypotheses:
above a fixed threshold `c`, for every `L ≥ c`, `Complex L n` is unprovable for every `n`, and its
negation `halts cplxM (PR.pair L n)` (definitionally `Complex L n → ⊥`) is unprovable for every
`L`-complex `n`, giving exact independence for all sufficiently large `n`. -/
theorem chaitin_unconditional :
    ∃ c, ∀ L, c ≤ L →
      (∀ n, BDefEq clEnv [] (Complex L n) (Complex L n) (.sort .zero)) ∧
      (∀ ns : List Nat, ns.Nodup → (∀ n ∈ ns, ¬IsComplex L n) → ns.length < 2 ^ (L + 1)) ∧
      (∃ N, ∀ n, N ≤ n → IsComplex L n) ∧
      (∀ n, ¬BProvable clEnv (Complex L n)) ∧
      ∀ n, IsComplex L n → ¬BProvable clEnv (halts cplxM (PR.pair L n)) :=
  ⟨2 * encPR (chaitinM (bchkT clT)) + 3, fun L hL =>
    ⟨fun n => bcomplex_ty L n,
     not_complex_length_lt L,
     isComplex_eventually L,
     chaitin_core (bchkT_computes clT)
       bchk_sound
       (fun _ h => bchkNum_complete clEnv_tables h)
       (fun _ _ h => bcomplex_refute h)
       (fun _ _ h1 h2 => clEnv_bconsistent (brefute h1 h2)) L hL,
     fun _ h => bcomplex_irrefutable h⟩⟩

end Incomplete
