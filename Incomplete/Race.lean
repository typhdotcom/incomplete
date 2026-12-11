module

public import Incomplete.Rosser
public import Incomplete.Second

/-!
# Racing two sentences

`race`: for sentences `P` and `Q` of a well-formed extension of `natEnv` there are machines `a`
and `b`, each ignoring its input, with `a` halting when a proof of `P` comes before every proof
of `Q` and `b` the reverse. They are `raceC T P Q` and `raceC T Q P` (`race_spec`). So `a` halts only if `P` is provable, and does if `P` is provable and
`Q` is not; and whenever one of them halts the theory proves that the other never does.

Both are Rosser machines `rosserC`, for a checker `raceG` that reads the certificate against `P`
where the Rosser machine asks about its `notHalts` sentence and against `Q` where it asks about
its `halts` sentence.
-/

@[expose] public section

namespace Incomplete
open Lean4Lean VExpr VEnv

namespace PR

/-- `G` on `[q, k, 0, 0, …]`. -/
def clampC (G : PR) : PR := push zero (ren (fun | 0 => 1 | 1 => 2 | _ => 0) G)

theorem clampC_computes (G : PR) :
    Computes2 (clampC G) fun q k => G.eval (vcons q (vcons k fun _ => 0)) := by
  intro ρ
  simp only [clampC, eval, eval_ren]
  congr 1; funext i
  rcases i with _ | _ | i <;> rfl

/-- `G` accepts the certificate `k` for the sentence numbered `c`. -/
def Acc (G : PR) (c k : Nat) : Prop := G.eval (vcons c (vcons k fun _ => 0)) = 0

/-- The checker of the race: on the number of a `notHalts` sentence of the input in variable `2`
it checks the certificate in variable `1` against `p`, and on any larger number against `q`. -/
def raceG (G : PR) (p q : Nat) : PR :=
  ifz (leq (var 0) (ren Nat.succ diagC)) (comp2 (clampC G) (numC p) (var 1))
    (comp2 (clampC G) (numC q) (var 1))

theorem eval_raceG (G : PR) (p q : Nat) (ρ : Val) : (raceG G p q).eval ρ =
    if ρ 0 ≤ diagNum (ρ 2) (ρ 2) then G.eval (vcons p (vcons (ρ 1) fun _ => 0))
    else G.eval (vcons q (vcons (ρ 1) fun _ => 0)) := by
  simp only [raceG, eval_ifz, eval_leq, eval, eval_ren, eval_diagC,
    eval_comp2 (clampC_computes G), eval_numC, Function.comp, Nat.sub_eq_zero_iff_le]

theorem chkNC_raceG (G : PR) (p q : Nat) (ν : Val) :
    (chkNC (raceG G p q)).eval ν = 0 ↔ Acc G p (ν 0) := by
  rw [eval_chkNC, eval_raceG]
  simp only [vcons_zero, vcons_succ, tl_apply, Nat.le_refl, ite_true, Acc]

theorem chkHC_raceG (G : PR) (p q : Nat) (ν : Val) :
    (chkHC (raceG G p q)).eval ν = 0 ↔ Acc G q (ν 0) := by
  rw [eval_chkHC, eval_raceG]
  have := pair_ge_left (diagNum (ν 1) (ν 1)) (encExpr falseS)
  have hn : ¬7 * pair (diagNum (ν 1) (ν 1)) (encExpr falseS) + 5 ≤ diagNum (ν 1) (ν 1) := by
    omega
  simp only [vcons_zero, vcons_succ, tl_apply, hn, ite_false, Acc]

theorem foundC_raceG (G : PR) (p q : Nat) (ν : Val) :
    (foundC (raceG G p q)).eval ν = 0 ↔ ¬Acc G q (ν 0) := by
  rw [eval_foundC, ← chkHC_raceG G p q ν]
  split <;> simp_all

/-- The state is `0` at `k` when no certificate up to `k` is accepted for `q`. -/
theorem stateC_raceG (G : PR) (p q : Nat) (ν : Val) :
    ∀ k, (stateC (raceG G p q)).eval (vcons k ν) = 0 ↔ ∀ j, j ≤ k → ¬Acc G q j
  | 0 => by
    obtain ⟨ν', h0, -, h⟩ := eval_stateC_zero (raceG G p q) ν
    rw [h, foundC_raceG, h0]
    exact ⟨fun h j hj => by rw [Nat.le_zero.1 hj]; exact h, fun h => h 0 (Nat.le_refl _)⟩
  | k + 1 => by
    obtain ⟨ν', h0, -, h⟩ := eval_stateC_succ (raceG G p q) ν k
    have ih := stateC_raceG G p q ν k
    rw [h]
    constructor
    · intro hz j hj
      cases hs : (stateC (raceG G p q)).eval (vcons k ν) with
      | zero =>
        rw [hs, recNat, foundC_raceG, h0] at hz
        rcases Nat.lt_or_eq_of_le hj with hj | rfl
        · exact ih.1 hs j (Nat.le_of_lt_succ hj)
        · exact hz
      | succ s => rw [hs] at hz; simp [recNat] at hz
    · intro hall
      rw [ih.2 fun j hj => hall j (Nat.le_succ_of_le hj), recNat, foundC_raceG, h0]
      exact hall _ (Nat.le_refl _)

/-- The race halts at `k` when `k` is accepted for `p` and nothing up to `k` is for `q`. -/
theorem rosserC_raceG (G : PR) (p q : Nat) (k n : Nat) :
    (rosserC (raceG G p q)).eval (val2 k n) = 0 ↔ Acc G p k ∧ ∀ j, j ≤ k → ¬Acc G q j := by
  rw [eval_rosserC, ← stateC_raceG G p q (vcons n fun _ => 0) k]
  show recNat _ _ ((stateC (raceG G p q)).eval (vcons k (vcons n fun _ => 0))) = 0 ↔ _
  cases hs : (stateC (raceG G p q)).eval (vcons k (vcons n fun _ => 0)) with
  | zero =>
    rw [recNat, chkNC_raceG]
    exact ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩
  | succ s => simp [recNat]

end PR

/-- The machine that halts when a proof of `P` comes before every proof of `Q`. -/
noncomputable def raceC (T : Tables) (P Q : VExpr) : PR :=
  PR.rosserC (PR.raceG (chkT T) (encExpr P) (encExpr Q))

open PR in
/-- **Racing two sentences, explicitly.** `raceC T P Q` ignores its input, halts only if `P` is
provable and does if `P` is and `Q` is not; and when it halts the theory proves that
`raceC T Q P` never does. -/
theorem race_spec (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (P Q : VExpr) :
    (∀ n, env.HasType 0 [] (notHalts (raceC T P Q) n) (.sort .zero)) ∧
    (∀ n, (raceC T P Q).Halts n → Provable env P) ∧
    (∀ n, Provable env P → ¬Provable env Q → (raceC T P Q).Halts n) ∧
    (∀ n m, (raceC T P Q).Halts n → Provable env (notHalts (raceC T Q P) m)) := by
  have H := hasNat_natEnv.mono hext
  have henv := hwf.ordered
  have acc : ∀ X k, PR.Acc (chkT T) (encExpr X) k ↔
      chkNumFor T (fun _ => true) (encExpr X) k = 0 := fun X k => by
    unfold PR.Acc; rw [eval_chkT]; rfl
  have sound : ∀ X k, PR.Acc (chkT T) (encExpr X) k → Provable env X := fun X k h =>
    (chkNum_eq_zero hT X).1 ⟨k, (acc X k).1 h⟩
  have comp : ∀ X, Provable env X → ∃ k, PR.Acc (chkT T) (encExpr X) k := fun X h =>
    let ⟨k, hk⟩ := (chkNum_eq_zero hT X).2 h
    ⟨k, (acc X k).2 hk⟩
  refine ⟨fun n => forallE_prop H.natT (nonzeroT H (fn_app_T H henv _ _ (.bvar .zero))), ?_, ?_, ?_⟩
  · rintro n ⟨k, hk⟩
    exact sound P k ((rosserC_raceG _ _ _ k n).1 hk).1
  · intro n hP hQ
    obtain ⟨k, hk⟩ := comp P hP
    exact ⟨k, (rosserC_raceG _ _ _ k n).2 ⟨hk, fun j _ h => hQ (sound Q j h)⟩⟩
  · rintro n m ⟨k, hk⟩
    obtain ⟨hp, hq⟩ := (rosserC_raceG _ _ _ k n).1 hk
    refine provable_notHalts_rosser H henv _ m (fun j hj => ?_) k fun hs => ?_
    · obtain ⟨hqj, hpj⟩ := (rosserC_raceG _ _ _ j m).1 hj
      rcases Nat.le_total j k with h | h
      · exact hq j h hqj
      · exact hpj k h hp
    · exact (stateC_raceG _ _ _ (vcons m fun _ => 0) k).1 hs k (Nat.le_refl _) hp

/-- **Racing two sentences.** Machines `a` and `b`, ignoring their inputs: `a` halts only if `P`
is provable and does if `P` is and `Q` is not, `b` likewise with `P` and `Q` exchanged, and when
either halts the theory proves that the other never does. -/
theorem race (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) (P Q : VExpr) :
    ∃ a b : PR,
      (∀ n, env.HasType 0 [] (notHalts a n) (.sort .zero)) ∧
      (∀ n, env.HasType 0 [] (notHalts b n) (.sort .zero)) ∧
      (∀ n, a.Halts n → Provable env P) ∧ (∀ n, b.Halts n → Provable env Q) ∧
      (∀ n, Provable env P → ¬Provable env Q → a.Halts n) ∧
      (∀ n, Provable env Q → ¬Provable env P → b.Halts n) ∧
      (∀ n m, a.Halts n → Provable env (notHalts b m)) ∧
      (∀ n m, b.Halts n → Provable env (notHalts a m)) := by
  obtain ⟨T, hT⟩ := hwf.checkable.tables
  obtain ⟨a1, a2, a3, a4⟩ := race_spec env hwf hext hT P Q
  obtain ⟨b1, b2, b3, b4⟩ := race_spec env hwf hext hT Q P
  exact ⟨raceC T P Q, raceC T Q P, a1, b1, a2, b2, a3, b3, a4, b4⟩

end Incomplete
