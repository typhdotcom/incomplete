module

public import Incomplete.Int.ExprComm

/-!
# Template invariance and context insertion/deletion (`insCtxT`, `delCtxT`, `lookT`)

All proofs run inside any `ObjEnv env` (in particular `bounded natEnv`), never unfolding `PR.tr`.
-/

@[expose] public section

namespace Incomplete.CtxPR
open Lean4Lean
open VExpr Typing Obj PR CertRules ExprPR ExprComm

section
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 400000

/-! ### Closed template invariance (`tmplE`) -/

private theorem lit_add (a : Nat) : ∀ b : Nat, Thm env Γ (add (lit a) (lit b) =ₒ lit (a + b))
  | 0 => add_zero (litTy a)
  | b + 1 => by
    change Thm env Γ (add (lit a) (S (lit b)) =ₒ S (lit (a + b)))
    orw_ [add_succ, lit_add a b]

private theorem lit_mul (a : Nat) : ∀ b : Nat, Thm env Γ (mul (lit a) (lit b) =ₒ lit (a * b))
  | 0 => mul_zero (litTy a)
  | b + 1 => by
    change Thm env Γ (mul (lit a) (S (lit b)) =ₒ lit (a * b + a))
    orw_ [mul_succ, lit_mul a b, lit_add]

theorem liftT_tmplE {L : PR} {l : List VExpr} (hl : Tms env Γ l) :
    ∀ (e : VExpr) (k0 : Nat), e.ClosedN k0 →
      ∀ {n k : VExpr}, Tm env Γ n → Tm env Γ k → Thm env Γ (lit k0 ≤ₒ k) →
        Thm env Γ (liftT n (ev (tmplE L e) l) k =ₒ ev (tmplE L e) l)
  | .bvar i, k0, hcl, n, k, hn, hk, hle => by
    have hik : i < k0 := hcl
    have hlt : Thm env Γ (lit i <ₒ k) := lt_of_lt_of_le (litTy i) (litTy k0) hk (lit_lt hik) hle
    have hmul : Thm env Γ (ev (numC (7 * i)) l =ₒ mul (lit 7) (lit i)) := by
      rw [ev_numC_ctx (7 * i) l]
      orw_ [numT_lit, ← lit_mul 7 i]
    simp only [tmplE]
    orw_ [hmul, liftT_bvar_lt (h := hlt)]
  | .sort u, _, _, n, k, hn, hk, _ => by
    simp only [tmplE]
    orw_ [ev_tagC hl, liftT_sort]
  | .const c us, _, _, n, k, hn, hk, _ => by
    simp only [tmplE]
    orw_ [ev_tagC hl, liftT_const]
  | .app f a, k0, hcl, n, k, hn, hk, hle => by
    simp only [tmplE]
    orw_ [ev_tagC hl, ev_cpair hl, liftT_app,
      liftT_tmplE hl f k0 hcl.1 hn hk hle, liftT_tmplE hl a k0 hcl.2 hn hk hle]
  | .lam A b, k0, hcl, n, k, hn, hk, hle => by
    simp only [tmplE]
    orw_ [ev_tagC hl, ev_cpair hl, liftT_lam,
      liftT_tmplE hl A k0 hcl.1 hn hk hle,
      liftT_tmplE hl b (k0 + 1) hcl.2 hn (STy hk) (succ_le_succ (litTy k0) hk hle)]
  | .forallE A b, k0, hcl, n, k, hn, hk, hle => by
    simp only [tmplE]
    orw_ [ev_tagC hl, ev_cpair hl, liftT_forallE,
      liftT_tmplE hl A k0 hcl.1 hn hk hle,
      liftT_tmplE hl b (k0 + 1) hcl.2 hn (STy hk) (succ_le_succ (litTy k0) hk hle)]
  | .proj s i e, k0, hcl, n, k, hn, hk, hle => by
    simp only [tmplE]
    orw_ [ev_tagC hl, ev_cpair hl, ev_cpair hl, liftT_proj,
      liftT_tmplE hl e k0 hcl hn hk hle]

theorem instT_tmplE {L : PR} {l : List VExpr} (hl : Tms env Γ l) :
    ∀ (e : VExpr) (k0 : Nat), e.ClosedN k0 →
      ∀ {a k : VExpr}, Tm env Γ a → Tm env Γ k → Thm env Γ (lit k0 ≤ₒ k) →
        Thm env Γ (instT (ev (tmplE L e) l) a k =ₒ ev (tmplE L e) l)
  | .bvar i, k0, hcl, a, k, ha, hk, hle => by
    have hik : i < k0 := hcl
    have hlt : Thm env Γ (lit i <ₒ k) := lt_of_lt_of_le (litTy i) (litTy k0) hk (lit_lt hik) hle
    have hmul : Thm env Γ (ev (numC (7 * i)) l =ₒ mul (lit 7) (lit i)) := by
      rw [ev_numC_ctx (7 * i) l]
      orw_ [numT_lit, ← lit_mul 7 i]
    simp only [tmplE]
    orw_ [hmul, instT_bvar_lt (h := hlt)]
  | .sort u, _, _, a, k, ha, hk, _ => by
    simp only [tmplE]
    orw_ [ev_tagC hl, instT_sort]
  | .const c us, _, _, a, k, ha, hk, _ => by
    simp only [tmplE]
    orw_ [ev_tagC hl, instT_const]
  | .app f b, k0, hcl, a, k, ha, hk, hle => by
    simp only [tmplE]
    orw_ [ev_tagC hl, ev_cpair hl, instT_app,
      instT_tmplE hl f k0 hcl.1 ha hk hle, instT_tmplE hl b k0 hcl.2 ha hk hle]
  | .lam A b, k0, hcl, a, k, ha, hk, hle => by
    simp only [tmplE]
    orw_ [ev_tagC hl, ev_cpair hl, instT_lam,
      instT_tmplE hl A k0 hcl.1 ha hk hle,
      instT_tmplE hl b (k0 + 1) hcl.2 ha (STy hk) (succ_le_succ (litTy k0) hk hle)]
  | .forallE A b, k0, hcl, a, k, ha, hk, hle => by
    simp only [tmplE]
    orw_ [ev_tagC hl, ev_cpair hl, instT_forallE,
      instT_tmplE hl A k0 hcl.1 ha hk hle,
      instT_tmplE hl b (k0 + 1) hcl.2 ha (STy hk) (succ_le_succ (litTy k0) hk hle)]
  | .proj s i e, k0, hcl, a, k, ha, hk, hle => by
    simp only [tmplE]
    orw_ [ev_tagC hl, ev_cpair hl, ev_cpair hl, instT_proj,
      instT_tmplE hl e k0 hcl ha hk hle]

/-! ### `insCtxT` and `delCtxT` equations and `lookT` interaction -/

theorem insCtxT_eq {D g k : VExpr} (hD : Tm env Γ D) (hg : Tm env Γ g) (hk : Tm env Γ k) :
    Thm env Γ (insCtxT D g k =ₒ covP insCtxStep D (pair g k)) := by
  simp only [insCtxT]
  orw_ [ev_comp2 (f := insCtxC) rfl (by otype)]
  rw [ev_take2 bnd_covPC_insCtxStep _ _ (_ :: _)]
  orw_ [ev_cpair (by otype)]

theorem insCtxT_zero {D g : VExpr} (hD : Tm env Γ D) (hg : Tm env Γ g) :
    Thm env Γ (insCtxT D g zero =ₒ S (pair D g)) := by
  orw_ [insCtxT_eq hD hg Obj.zeroTy, covP_eq bnd_insCtxStep hD (by otype)]
  generalize hH : Obj.histP insCtxStep D (pair g zero) = H
  have hHT : Tm env Γ H := by subst hH; otype
  unfold insCtxStep
  have hl : Tms env Γ [D, pair g zero, H] := by otype
  have hK : Thm env Γ (ev (sndC (var 1)) [D, pair g zero, H] =ₒ zero) := by
    orw_ [ev_sndC hl, snd_pair hg Obj.zeroTy]
  have hG : Thm env Γ (ev (fstC (var 1)) [D, pair g zero, H] =ₒ g) := by
    orw_ [ev_fstC hl, fst_pair hg Obj.zeroTy]
  orw_ [ev_ifz_zero rfl hl hK, ev_cpair hl, hG]

theorem insCtxT_nil_succ {D k : VExpr} (hD : Tm env Γ D) (hk : Tm env Γ k) :
    Thm env Γ (insCtxT D zero (S k) =ₒ zero) := by
  orw_ [insCtxT_eq hD Obj.zeroTy (STy hk), covP_eq bnd_insCtxStep hD (by otype)]
  generalize hH : Obj.histP insCtxStep D (pair zero (S k)) = H
  have hHT : Tm env Γ H := by subst hH; otype
  unfold insCtxStep
  have hl : Tms env Γ [D, pair zero (S k), H] := by otype
  have hK : Thm env Γ (ev (sndC (var 1)) [D, pair zero (S k), H] =ₒ S k) := by
    orw_ [ev_sndC hl, snd_pair Obj.zeroTy (STy hk)]
  have hG : Thm env Γ (ev (fstC (var 1)) [D, pair zero (S k), H] =ₒ zero) := by
    orw_ [ev_fstC hl, fst_pair Obj.zeroTy (STy hk)]
  orw_ [ev_ifz_succ rfl hl hk hK, ev_ifz_zero rfl hl hG]

theorem insCtxT_cons_succ {D X g k : VExpr}
    (hD : Tm env Γ D) (hX : Tm env Γ X) (hg : Tm env Γ g) (hk : Tm env Γ k) :
    Thm env Γ (insCtxT D (S (pair X g)) (S k) =ₒ S (pair (liftT (lit 1) X k) (insCtxT D g k))) := by
  orw_ [insCtxT_eq hD (by otype) (STy hk), covP_eq bnd_insCtxStep hD (by otype)]
  generalize hp : pair (S (pair X g)) (S k) = n
  have hnT : Tm env Γ n := by subst hp; otype
  generalize hH : Obj.histP insCtxStep D n = H
  have hHT : Tm env Γ H := by subst hH; otype
  have hl : Tms env Γ [D, n, H] := by otype
  have hG : Thm env Γ (ev (fstC (var 1)) [D, n, H] =ₒ S (pair X g)) := by
    subst hp; orw_ [ev_fstC hl, fst_pair (by otype) (STy hk)]
  have hK : Thm env Γ (ev (sndC (var 1)) [D, n, H] =ₒ S k) := by
    subst hp; orw_ [ev_sndC hl, snd_pair (by otype) (STy hk)]
  have hlt : Thm env Γ (pair g k <ₒ n) := by
    subst hp
    exact pair_lt_pair_of_lt hg hk (by otype) (STy hk) (lt_succ_pair_right hX hg) (le_succ hk)
  have hprev : Thm env Γ (ev (histAtP (cpair (sndC (leq (fstC (var 1)) (num 1))) (leq (sndC (var 1)) (num 1))))
      [D, n, H] =ₒ insCtxT D g k) := by
    unfold histAtP
    orw_ [ev_nthC hl, ev_leq rfl hl, ev_leq rfl hl, ev_cpair hl, ev_sndC hl, ev_leq rfl hl, ev_leq rfl hl,
      hG, hK, sub_one_succ (a := pair X g) (by otype), sub_one_succ (a := k) hk, snd_pair hX hg]
    rw [← hH]
    orw_ [nth_histP_lt bnd_insCtxStep hD (by otype) hnT hlt, ← insCtxT_eq hD hg hk]
  unfold insCtxStep
  orw_ [ev_ifz_succ rfl hl hk hK, ev_ifz_succ rfl hl (by otype) hG, ev_cpair hl, hprev]
  rw [liftP]
  orw_ [ev_comp3 rfl hl]
  rw [ev_take3 bnd_liftC _ _ _ (_ :: _)]
  orw_ [ev_fstC hl, ev_leq rfl hl, ev_leq rfl hl, hG, hK,
    sub_one_succ (a := pair X g) (by otype), sub_one_succ (a := k) hk, fst_pair hX hg]

theorem delCtxT_eq {a g k : VExpr} (ha : Tm env Γ a) (hg : Tm env Γ g) (hk : Tm env Γ k) :
    Thm env Γ (delCtxT a g k =ₒ covP delCtxStep a (pair g k)) := by
  simp only [delCtxT]
  orw_ [ev_comp2 (f := delCtxC) rfl (by otype)]
  rw [ev_take2 bnd_covPC_delCtxStep _ _ (_ :: _)]
  orw_ [ev_cpair (by otype)]

theorem delCtxT_nil {a k : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (delCtxT a zero k =ₒ zero) := by
  orw_ [delCtxT_eq ha Obj.zeroTy hk, covP_eq bnd_delCtxStep ha (by otype)]
  generalize hH : Obj.histP delCtxStep a (pair zero k) = H
  have hHT : Tm env Γ H := by subst hH; otype
  unfold delCtxStep
  have hl : Tms env Γ [a, pair zero k, H] := by otype
  have hG : Thm env Γ (ev (fstC (var 1)) [a, pair zero k, H] =ₒ zero) := by
    orw_ [ev_fstC hl, fst_pair Obj.zeroTy hk]
  orw_ [ev_ifz_zero rfl hl hG]

theorem delCtxT_cons_zero {a X g : VExpr} (ha : Tm env Γ a) (hX : Tm env Γ X) (hg : Tm env Γ g) :
    Thm env Γ (delCtxT a (S (pair X g)) zero =ₒ g) := by
  orw_ [delCtxT_eq ha (by otype) Obj.zeroTy, covP_eq bnd_delCtxStep ha (by otype)]
  generalize hH : Obj.histP delCtxStep a (pair (S (pair X g)) zero) = H
  have hHT : Tm env Γ H := by subst hH; otype
  unfold delCtxStep
  have hl : Tms env Γ [a, pair (S (pair X g)) zero, H] := by otype
  have hG : Thm env Γ (ev (fstC (var 1)) [a, pair (S (pair X g)) zero, H] =ₒ S (pair X g)) := by
    orw_ [ev_fstC hl, fst_pair (by otype) Obj.zeroTy]
  have hK : Thm env Γ (ev (sndC (var 1)) [a, pair (S (pair X g)) zero, H] =ₒ zero) := by
    orw_ [ev_sndC hl, snd_pair (by otype) Obj.zeroTy]
  orw_ [ev_ifz_succ rfl hl (by otype) hG, ev_ifz_zero rfl hl hK,
    ev_sndC hl, ev_leq rfl hl, hG, sub_one_succ (a := pair X g) (by otype), snd_pair hX hg]

theorem delCtxT_cons_succ {a X g k : VExpr}
    (ha : Tm env Γ a) (hX : Tm env Γ X) (hg : Tm env Γ g) (hk : Tm env Γ k) :
    Thm env Γ (delCtxT a (S (pair X g)) (S k) =ₒ S (pair (instT X a k) (delCtxT a g k))) := by
  orw_ [delCtxT_eq ha (by otype) (STy hk), covP_eq bnd_delCtxStep ha (by otype)]
  generalize hp : pair (S (pair X g)) (S k) = n
  have hnT : Tm env Γ n := by subst hp; otype
  generalize hH : Obj.histP delCtxStep a n = H
  have hHT : Tm env Γ H := by subst hH; otype
  have hl : Tms env Γ [a, n, H] := by otype
  have hG : Thm env Γ (ev (fstC (var 1)) [a, n, H] =ₒ S (pair X g)) := by
    subst hp; orw_ [ev_fstC hl, fst_pair (by otype) (STy hk)]
  have hK : Thm env Γ (ev (sndC (var 1)) [a, n, H] =ₒ S k) := by
    subst hp; orw_ [ev_sndC hl, snd_pair (by otype) (STy hk)]
  have hlt : Thm env Γ (pair g k <ₒ n) := by
    subst hp
    exact pair_lt_pair_of_lt hg hk (by otype) (STy hk) (lt_succ_pair_right hX hg) (le_succ hk)
  have hprev : Thm env Γ (ev (histAtP (cpair (sndC (leq (fstC (var 1)) (num 1))) (leq (sndC (var 1)) (num 1))))
      [a, n, H] =ₒ delCtxT a g k) := by
    unfold histAtP
    orw_ [ev_nthC hl, ev_leq rfl hl, ev_leq rfl hl, ev_cpair hl, ev_sndC hl, ev_leq rfl hl, ev_leq rfl hl,
      hG, hK, sub_one_succ (a := pair X g) (by otype), sub_one_succ (a := k) hk, snd_pair hX hg]
    rw [← hH]
    orw_ [nth_histP_lt bnd_delCtxStep ha (by otype) hnT hlt, ← delCtxT_eq ha hg hk]
  unfold delCtxStep
  orw_ [ev_ifz_succ rfl hl (by otype) hG, ev_ifz_succ rfl hl hk hK, ev_cpair hl, hprev]
  rw [instP]
  orw_ [ev_comp3 rfl hl]
  rw [ev_take3 bnd_instC _ _ _ (_ :: _)]
  orw_ [ev_fstC hl, ev_leq rfl hl, ev_leq rfl hl, hG, hK,
    sub_one_succ (a := pair X g) (by otype), sub_one_succ (a := k) hk, fst_pair hX hg]

/-! ### `lookT` under `insCtxT` and `delCtxT` -/

theorem insCtxT_liftN (D g k : VExpr) (n j : Nat) :
    (insCtxT D g k).liftN n j = insCtxT (D.liftN n j) (g.liftN n j) (k.liftN n j) := by simp only [obj_simp]
theorem insCtxT_inst (D g k x : VExpr) (j : Nat) :
    (insCtxT D g k).inst x j = insCtxT (D.inst x j) (g.inst x j) (k.inst x j) := by simp only [obj_simp]
theorem delCtxT_liftN (a g k : VExpr) (n j : Nat) :
    (delCtxT a g k).liftN n j = delCtxT (a.liftN n j) (g.liftN n j) (k.liftN n j) := by simp only [obj_simp]
theorem delCtxT_inst (a g k x : VExpr) (j : Nat) :
    (delCtxT a g k).inst x j = delCtxT (a.inst x j) (g.inst x j) (k.inst x j) := by simp only [obj_simp]
theorem lookT_liftN (g i : VExpr) (n j : Nat) :
    (lookT g i).liftN n j = lookT (g.liftN n j) (i.liftN n j) := by simp only [obj_simp]
theorem lookT_inst (g i x : VExpr) (j : Nat) :
    (lookT g i).inst x j = lookT (g.inst x j) (i.inst x j) := by simp only [obj_simp]

/-- If `lookT g i = S A`, then inserting `D` at `k` gives:
- `i < k → lookT (insCtxT D g k) i = S (liftT 1 A k)`
- `k ≤ i → lookT (insCtxT D g k) (S i) = S (liftT 1 A k)`. -/
theorem lookT_insCtxT_c :
    Thm env [] (∀ₒ k, ∀ₒ D, ∀ₒ g, ∀ₒ i, ∀ₒ A,
      lookT g i =ₒ S A →ₒ
        (i <ₒ k →ₒ lookT (insCtxT D g k) i =ₒ S (liftT (lit 1) A k)) ∧ₒ
        (k ≤ₒ i →ₒ lookT (insCtxT D g k) (S i) =ₒ S (liftT (lit 1) A k))) := by
  refine Thm.ind (Γ := [])
    (P := ∀ₒ D, ∀ₒ g, ∀ₒ i, ∀ₒ A,
      lookT g i =ₒ S A →ₒ
        (i <ₒ .bvar 4 →ₒ lookT (insCtxT D g (.bvar 4)) i =ₒ S (liftT (lit 1) A (.bvar 4))) ∧ₒ
        (.bvar 4 ≤ₒ i →ₒ lookT (insCtxT D g (.bvar 4)) (S i) =ₒ S (liftT (lit 1) A (.bvar 4))))
    (by otype) ?_ ?_
  · onorm_c
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hlk
    have hlk' := hlk
    refine Thm.conjI (by otype) (by otype) ?_ ?_
    · ointro_c hlt
      exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)
    · ointro_c
      have hlk1 := hlk'.weak (A := zero ≤ₒ .bvar 2); onorm_c at hlk1
      orw_ [insCtxT_zero,
        lookT_cons_succ_succ (hS := hlk1)]
  · ointro_c ih
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hlk
    let Δ := [(lookT (.bvar 2) (.bvar 1) =ₒ S (.bvar 0)), nat, nat, nat, nat,
      (∀ₒ D, ∀ₒ g, ∀ₒ i, ∀ₒ A, lookT g i =ₒ S A →ₒ
        (i <ₒ .bvar 4 →ₒ lookT (insCtxT D g (.bvar 4)) i =ₒ S (liftT (lit 1) A (.bvar 4))) ∧ₒ
        (.bvar 4 ≤ₒ i →ₒ lookT (insCtxT D g (.bvar 4)) (S i) =ₒ S (liftT (lit 1) A (.bvar 4)))), nat]
    have hlk' : Thm env Δ (lookT (.bvar 3) (.bvar 2) =ₒ S (.bvar 1)) := hlk
    refine cases_zero_succ (Γ := Δ) (by otype : Tm env Δ (.bvar 3)) (by otype) ?_ ?_
    · ointro_c hg0
      have hlk0 := hlk'.weak (A := .bvar 3 =ₒ zero); onorm_c at hlk0
      orw_ [hg0] at hlk0
      have h0 := lookT_zero (by otype : Tm env ((.bvar 3 =ₒ zero) :: Δ) (.bvar 3))
      have hbot := (succ_ne_zero (by otype)).mp (Thm.symm Obj.zeroTy (by otype)
        (Thm.trans (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) h0) hlk0))
      exact Thm.exfalso hbot (by otype)
    · ointro_c; ointro_c hgS
      let Δ1 := [(.bvar 4 =ₒ S (.bvar 0)), nat] ++ Δ
      have hgS' : Thm env Δ1 (.bvar 5 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by
        have h : Thm env Δ1 (.bvar 5 =ₒ S (.bvar 1)) := hgS
        orw_ [Obj.pair_fst_snd]; exact h
      have hlk1 : Thm env Δ1 (lookT (S (pair (fst (.bvar 1)) (snd (.bvar 1)))) (.bvar 4) =ₒ S (.bvar 3)) := by
        have h := Thm.weakL [(.bvar 4 =ₒ S (.bvar 0)), nat] hlk'; onorm_c at h
        orw_ [← hgS']; exact h
      have hins : Thm env Δ1 (insCtxT (.bvar 6) (.bvar 5) (S (.bvar 8)) =ₒ
          S (pair (liftT (lit 1) (fst (.bvar 1)) (.bvar 8)) (insCtxT (.bvar 6) (snd (.bvar 1)) (.bvar 8)))) := by
        orw_ [hgS', insCtxT_cons_succ]
      refine cases_zero_succ (Γ := Δ1) (by otype : Tm env Δ1 (.bvar 4)) (by otype) ?_ ?_
      · ointro_c hi0
        let Δ2 := (.bvar 4 =ₒ zero) :: Δ1
        have hi0' : Thm env Δ2 (.bvar 5 =ₒ zero) := hi0
        have hlk2 : Thm env Δ2 (lookT (S (pair (fst (.bvar 2)) (snd (.bvar 2)))) zero =ₒ S (.bvar 4)) := by
          have h := hlk1.weak (A := .bvar 4 =ₒ zero); onorm_c at h
          orw_ [← hi0']; exact h
        have hAeq : Thm env Δ2 (liftT (lit 1) (fst (.bvar 2)) zero =ₒ .bvar 4) := by
          have h1 := lookT_cons_zero (by otype : Tm env Δ2 (fst (.bvar 2))) (by otype : Tm env Δ2 (snd (.bvar 2)))
          exact (succ_inj (by otype) (by otype)).mp (Thm.trans (by otype) (by otype) (by otype)
            (Thm.symm (by otype) (by otype) h1) hlk2)
        have hins2 := hins.weak (A := .bvar 4 =ₒ zero); onorm_c at hins2
        refine Thm.conjI (by otype) (by otype) ?_ ?_
        · ointro_c
          have hi0w := hi0'.weak (A := .bvar 5 <ₒ S (.bvar 9)); onorm_c at hi0w
          have hAeqw := hAeq.weak (A := .bvar 5 <ₒ S (.bvar 9)); onorm_c at hAeqw
          have hinsw := hins2.weak (A := .bvar 5 <ₒ S (.bvar 9)); onorm_c at hinsw
          have hcomm := liftT_liftT_comm (litTy 1) (by otype : Tm env ((.bvar 5 <ₒ S (.bvar 9)) :: Δ2) (fst (.bvar 3)))
            Obj.zeroTy (by otype : Tm env ((.bvar 5 <ₒ S (.bvar 9)) :: Δ2) (.bvar 10)) (zero_le (by otype))
          orw_ [hi0w, hinsw, lookT_cons_zero, hcomm, hAeqw]
        · ointro_c hle
          have hle' := hle
          have hi0w := hi0'.weak (A := S (.bvar 9) ≤ₒ .bvar 5); onorm_c at hi0w
          orw_ [hi0w] at hle'
          exact Thm.exfalso (not_lt_zero (by otype) hle') (by otype)
      · ointro_c; ointro_c hiS
        let Δ2 := [(.bvar 5 =ₒ S (.bvar 0)), nat] ++ Δ1
        have hiS' : Thm env Δ2 (.bvar 6 =ₒ S (.bvar 1)) := hiS
        have hlk2 : Thm env Δ2 (lookT (S (pair (fst (.bvar 3)) (snd (.bvar 3)))) (S (.bvar 1)) =ₒ S (.bvar 5)) := by
          have h := Thm.weakL [(.bvar 5 =ₒ S (.bvar 0)), nat] hlk1; onorm_c at h
          orw_ [← hiS']; exact h
        have hins2 := Thm.weakL [(.bvar 5 =ₒ S (.bvar 0)), nat] hins; onorm_c at hins2
        refine cases_zero_succ (Γ := Δ2) (by otype : Tm env Δ2 (lookT (snd (.bvar 3)) (.bvar 1))) (by otype) ?_ ?_
        · ointro_c hv0
          have hlk3 := hlk2.weak (A := lookT (snd (.bvar 3)) (.bvar 1) =ₒ zero); onorm_c at hlk3
          have hz := lookT_cons_succ_zero (by otype : Tm env _ (fst (.bvar 4))) (by otype) (by otype) hv0
          have hbot := (succ_ne_zero (by otype)).mp (Thm.symm Obj.zeroTy (by otype)
            (Thm.trans (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) hz) hlk3))
          exact Thm.exfalso hbot (by otype)
        · ointro_c; ointro_c hvS
          let Δ3 := [(lookT (snd (.bvar 4)) (.bvar 2) =ₒ S (.bvar 0)), nat] ++ Δ2
          have hvS' : Thm env Δ3 (lookT (snd (.bvar 5)) (.bvar 3) =ₒ S (.bvar 1)) := hvS
          have hlk3 := Thm.weakL [(lookT (snd (.bvar 4)) (.bvar 2) =ₒ S (.bvar 0)), nat] hlk2; onorm_c at hlk3
          have hAeq : Thm env Δ3 (liftT (lit 1) (.bvar 1) zero =ₒ .bvar 7) := by
            have h1 := lookT_cons_succ_succ (by otype : Tm env Δ3 (fst (.bvar 5))) (by otype) (by otype) (by otype) hvS'
            exact (succ_inj (by otype) (by otype)).mp (Thm.trans (by otype) (by otype) (by otype)
              (Thm.symm (by otype) (by otype) h1) hlk3)
          have hins3 := Thm.weakL [(lookT (snd (.bvar 4)) (.bvar 2) =ₒ S (.bvar 0)), nat] hins2; onorm_c at hins3
          have hiS3 := Thm.weakL [(lookT (snd (.bvar 4)) (.bvar 2) =ₒ S (.bvar 0)), nat] hiS'; onorm_c at hiS3
          have ihw := Thm.weakL [(lookT (snd (.bvar 4)) (.bvar 2) =ₒ S (.bvar 0)), nat,
            (.bvar 5 =ₒ S (.bvar 0)), nat, (.bvar 4 =ₒ S (.bvar 0)), nat,
            (lookT (.bvar 2) (.bvar 1) =ₒ S (.bvar 0)), nat, nat, nat, nat] ih
          onorm_c at ihw
          have hpair := by
            have s1 := Thm.allE ihw (by otype : Tm env Δ3 (.bvar 10)); onorm_c at s1
            have s2 := Thm.allE s1 (by otype : Tm env Δ3 (snd (.bvar 5))); onorm_c at s2
            have s3 := Thm.allE s2 (by otype : Tm env Δ3 (.bvar 3)); onorm_c at s3
            have s4 := Thm.allE s3 (by otype : Tm env Δ3 (.bvar 1)); onorm_c at s4
            exact s4.mp hvS'
          have hcomm := liftT_liftT_comm (litTy 1) (by otype : Tm env Δ3 (.bvar 1))
            Obj.zeroTy (by otype : Tm env Δ3 (.bvar 12)) (zero_le (by otype))
          refine Thm.conjI (by otype) (by otype) ?_ ?_
          · ointro_c hlt
            have hlt' := hlt
            have hiSw := hiS3.weak (A := .bvar 8 <ₒ S (.bvar 12)); onorm_c at hiSw
            orw_ [hiSw] at hlt'
            have hlt1 := le_of_succ_le_succ (by otype) (by otype) hlt'
            have hp1 := (Thm.conjE1 (by otype) (by otype) hpair).weak (A := .bvar 8 <ₒ S (.bvar 12)); onorm_c at hp1
            have hsub := hp1.mp hlt1
            have hinsw := hins3.weak (A := .bvar 8 <ₒ S (.bvar 12)); onorm_c at hinsw
            have hAeqw := hAeq.weak (A := .bvar 8 <ₒ S (.bvar 12)); onorm_c at hAeqw
            have hcommw := hcomm.weak (A := .bvar 8 <ₒ S (.bvar 12)); onorm_c at hcommw
            orw_ [hiSw, hinsw, lookT_cons_succ_succ (hS := hsub), hcommw, hAeqw]
          · ointro_c hle
            have hle' := hle
            have hiSw := hiS3.weak (A := S (.bvar 12) ≤ₒ .bvar 8); onorm_c at hiSw
            orw_ [hiSw] at hle'
            have hle1 := le_of_succ_le_succ (by otype) (by otype) hle'
            have hp2 := (Thm.conjE2 (by otype) (by otype) hpair).weak (A := S (.bvar 12) ≤ₒ .bvar 8); onorm_c at hp2
            have hsub := hp2.mp hle1
            have hinsw := hins3.weak (A := S (.bvar 12) ≤ₒ .bvar 8); onorm_c at hinsw
            have hAeqw := hAeq.weak (A := S (.bvar 12) ≤ₒ .bvar 8); onorm_c at hAeqw
            have hcommw := hcomm.weak (A := S (.bvar 12) ≤ₒ .bvar 8); onorm_c at hcommw
            orw_ [hiSw, hinsw, lookT_cons_succ_succ (hS := hsub), hcommw, hAeqw]

theorem lookT_insCtxT_lt {D g k i A : VExpr}
    (hD : Tm env Γ D) (hg : Tm env Γ g) (hk : Tm env Γ k) (hi : Tm env Γ i) (hA : Tm env Γ A)
    (hlk : Thm env Γ (lookT g i =ₒ S A)) (hlt : Thm env Γ (i <ₒ k)) :
    Thm env Γ (lookT (insCtxT D g k) i =ₒ S (liftT (lit 1) A k)) := by
  have h := (lookT_insCtxT_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h hk; onorm_c at s1
  have s2 := Thm.allE s1 hD; onorm_c at s2
  have s3 := Thm.allE s2 hg; onorm_c at s3
  have s4 := Thm.allE s3 hi; onorm_c at s4
  have s5 := Thm.allE s4 hA; onorm_c at s5
  exact (Thm.conjE1 (by otype) (by otype) (s5.mp hlk)).mp hlt

theorem lookT_insCtxT_ge {D g k i A : VExpr}
    (hD : Tm env Γ D) (hg : Tm env Γ g) (hk : Tm env Γ k) (hi : Tm env Γ i) (hA : Tm env Γ A)
    (hlk : Thm env Γ (lookT g i =ₒ S A)) (hle : Thm env Γ (k ≤ₒ i)) :
    Thm env Γ (lookT (insCtxT D g k) (S i) =ₒ S (liftT (lit 1) A k)) := by
  have h := (lookT_insCtxT_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h hk; onorm_c at s1
  have s2 := Thm.allE s1 hD; onorm_c at s2
  have s3 := Thm.allE s2 hg; onorm_c at s3
  have s4 := Thm.allE s3 hi; onorm_c at s4
  have s5 := Thm.allE s4 hA; onorm_c at s5
  exact (Thm.conjE2 (by otype) (by otype) (s5.mp hlk)).mp hle

/-- If `lookT g i = S A`, then deleting index `k` with `a` gives:
- `i < k → lookT (delCtxT a g k) i = S (instT A a k)`
- `k < i → lookT (delCtxT a g k) (sub i (lit 1)) = S (instT A a k)`. -/
theorem lookT_delCtxT_c :
    Thm env [] (∀ₒ k, ∀ₒ a, ∀ₒ g, ∀ₒ i, ∀ₒ A,
      lookT g i =ₒ S A →ₒ
        (i <ₒ k →ₒ lookT (delCtxT a g k) i =ₒ S (instT A a k)) ∧ₒ
        (k <ₒ i →ₒ lookT (delCtxT a g k) (sub i (lit 1)) =ₒ S (instT A a k))) := by
  refine Thm.ind (Γ := [])
    (P := ∀ₒ a, ∀ₒ g, ∀ₒ i, ∀ₒ A,
      lookT g i =ₒ S A →ₒ
        (i <ₒ .bvar 4 →ₒ lookT (delCtxT a g (.bvar 4)) i =ₒ S (instT A a (.bvar 4))) ∧ₒ
        (.bvar 4 <ₒ i →ₒ lookT (delCtxT a g (.bvar 4)) (sub i (lit 1)) =ₒ S (instT A a (.bvar 4))))
    (by otype) ?_ ?_
  · onorm_c
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hlk
    let Δ := [(lookT (.bvar 2) (.bvar 1) =ₒ S (.bvar 0)), nat, nat, nat, nat]
    have hlk' : Thm env Δ (lookT (.bvar 3) (.bvar 2) =ₒ S (.bvar 1)) := hlk
    refine Thm.conjI (by otype) (by otype) ?_ ?_
    · ointro_c hlt
      exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)
    · ointro_c hpos
      let Δ1 := (zero <ₒ .bvar 2) :: Δ
      have hpos' : Thm env Δ1 (zero <ₒ .bvar 3) := hpos
      have hlk1 : Thm env Δ1 (lookT (.bvar 4) (.bvar 3) =ₒ S (.bvar 2)) := by
        have h := hlk'.weak (A := zero <ₒ .bvar 2); onorm_c at h; exact h
      refine cases_zero_succ (Γ := Δ1) (by otype : Tm env Δ1 (.bvar 4)) (by otype) ?_ ?_
      · ointro_c hg0
        have hg0' := hg0
        have hlk0 := hlk1.weak (A := .bvar 4 =ₒ zero); onorm_c at hlk0
        orw_ [hg0'] at hlk0
        have hz := lookT_zero (by otype : Tm env ((.bvar 4 =ₒ zero) :: Δ1) (.bvar 4))
        exact Thm.exfalso ((succ_ne_zero (by otype)).mp (Thm.symm Obj.zeroTy (by otype)
          (Thm.trans (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) hz) hlk0))) (by otype)
      · ointro_c; ointro_c hgS
        let Δ2 := [(.bvar 5 =ₒ S (.bvar 0)), nat] ++ Δ1
        have hgS' : Thm env Δ2 (.bvar 6 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by
          have h : Thm env Δ2 (.bvar 6 =ₒ S (.bvar 1)) := hgS
          orw_ [Obj.pair_fst_snd]; exact h
        have hpos2 : Thm env Δ2 (zero <ₒ .bvar 5) := by
          have h := Thm.weakL [(.bvar 5 =ₒ S (.bvar 0)), nat] hpos'; onorm_c at h; exact h
        have hiS : Thm env Δ2 (.bvar 5 =ₒ S (sub (.bvar 5) (lit 1))) :=
          Thm.symm (by otype) (by otype) (succ_sub_one_of_pos (by otype) hpos2)
        have hlk2 : Thm env Δ2 (lookT (S (pair (fst (.bvar 1)) (snd (.bvar 1)))) (S (sub (.bvar 5) (lit 1))) =ₒ S (.bvar 4)) := by
          have h := Thm.weakL [(.bvar 5 =ₒ S (.bvar 0)), nat] hlk1; onorm_c at h
          orw_ [← hgS', ← hiS]; exact h
        refine cases_zero_succ (Γ := Δ2) (by otype : Tm env Δ2 (lookT (snd (.bvar 1)) (sub (.bvar 5) (lit 1)))) (by otype) ?_ ?_
        · ointro_c hv0
          have hv0' := hv0
          have hlk3 := hlk2.weak (A := lookT (snd (.bvar 1)) (sub (.bvar 5) (lit 1)) =ₒ zero); onorm_c at hlk3
          have hz := lookT_cons_succ_zero (by otype : Tm env _ (fst (.bvar 2))) (by otype) (by otype) hv0'
          exact Thm.exfalso ((succ_ne_zero (by otype)).mp (Thm.symm Obj.zeroTy (by otype)
            (Thm.trans (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) hz) hlk3))) (by otype)
        · ointro_c; ointro_c hvS
          let Δ3 := [(lookT (snd (.bvar 2)) (sub (.bvar 6) (lit 1)) =ₒ S (.bvar 0)), nat] ++ Δ2
          have hvS' : Thm env Δ3 (lookT (snd (.bvar 3)) (sub (.bvar 7) (lit 1)) =ₒ S (.bvar 1)) := hvS
          have hlk3 : Thm env Δ3 (lookT (S (pair (fst (.bvar 3)) (snd (.bvar 3)))) (S (sub (.bvar 7) (lit 1))) =ₒ S (.bvar 6)) := by
            have h := Thm.weakL [(lookT (snd (.bvar 2)) (sub (.bvar 6) (lit 1)) =ₒ S (.bvar 0)), nat] hlk2
            onorm_c at h; exact h
          have hgS3 : Thm env Δ3 (.bvar 8 =ₒ S (pair (fst (.bvar 3)) (snd (.bvar 3)))) := by
            have h := Thm.weakL [(lookT (snd (.bvar 2)) (sub (.bvar 6) (lit 1)) =ₒ S (.bvar 0)), nat] hgS'
            onorm_c at h; exact h
          have hAeq : Thm env Δ3 (liftT (lit 1) (.bvar 1) zero =ₒ .bvar 6) := by
            have h1 := lookT_cons_succ_succ (by otype : Tm env Δ3 (fst (.bvar 3))) (by otype) (by otype) (by otype) hvS'
            exact (succ_inj (by otype) (by otype)).mp (Thm.trans (by otype) (by otype) (by otype)
              (Thm.symm (by otype) (by otype) h1) hlk3)
          orw_ [hgS3, delCtxT_cons_zero, hvS', ← hAeq, instT_liftT_self]
  · ointro_c ih
    ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hlk
    let Δ := [(lookT (.bvar 2) (.bvar 1) =ₒ S (.bvar 0)), nat, nat, nat, nat,
      (∀ₒ a, ∀ₒ g, ∀ₒ i, ∀ₒ A, lookT g i =ₒ S A →ₒ
        (i <ₒ .bvar 4 →ₒ lookT (delCtxT a g (.bvar 4)) i =ₒ S (instT A a (.bvar 4))) ∧ₒ
        (.bvar 4 <ₒ i →ₒ lookT (delCtxT a g (.bvar 4)) (sub i (lit 1)) =ₒ S (instT A a (.bvar 4)))), nat]
    have hlk' : Thm env Δ (lookT (.bvar 3) (.bvar 2) =ₒ S (.bvar 1)) := hlk
    refine cases_zero_succ (Γ := Δ) (by otype : Tm env Δ (.bvar 3)) (by otype) ?_ ?_
    · ointro_c hg0
      have hlk0 := hlk'.weak (A := .bvar 3 =ₒ zero); onorm_c at hlk0
      orw_ [hg0] at hlk0
      have hz := lookT_zero (by otype : Tm env ((.bvar 3 =ₒ zero) :: Δ) (.bvar 3))
      exact Thm.exfalso ((succ_ne_zero (by otype)).mp (Thm.symm Obj.zeroTy (by otype)
        (Thm.trans (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) hz) hlk0))) (by otype)
    · ointro_c; ointro_c hgS
      let Δ1 := [(.bvar 4 =ₒ S (.bvar 0)), nat] ++ Δ
      have hgS' : Thm env Δ1 (.bvar 5 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by
        have h : Thm env Δ1 (.bvar 5 =ₒ S (.bvar 1)) := hgS
        orw_ [Obj.pair_fst_snd]; exact h
      have hlk1 : Thm env Δ1 (lookT (S (pair (fst (.bvar 1)) (snd (.bvar 1)))) (.bvar 4) =ₒ S (.bvar 3)) := by
        have h := Thm.weakL [(.bvar 4 =ₒ S (.bvar 0)), nat] hlk'; onorm_c at h
        orw_ [← hgS']; exact h
      have hdel : Thm env Δ1 (delCtxT (.bvar 6) (.bvar 5) (S (.bvar 8)) =ₒ
          S (pair (instT (fst (.bvar 1)) (.bvar 6) (.bvar 8)) (delCtxT (.bvar 6) (snd (.bvar 1)) (.bvar 8)))) := by
        orw_ [hgS', delCtxT_cons_succ]
      refine cases_zero_succ (Γ := Δ1) (by otype : Tm env Δ1 (.bvar 4)) (by otype) ?_ ?_
      · ointro_c hi0
        let Δ2 := (.bvar 4 =ₒ zero) :: Δ1
        have hi0' : Thm env Δ2 (.bvar 5 =ₒ zero) := hi0
        have hlk2 : Thm env Δ2 (lookT (S (pair (fst (.bvar 2)) (snd (.bvar 2)))) zero =ₒ S (.bvar 4)) := by
          have h := hlk1.weak (A := .bvar 4 =ₒ zero); onorm_c at h
          orw_ [← hi0']; exact h
        have hAeq : Thm env Δ2 (liftT (lit 1) (fst (.bvar 2)) zero =ₒ .bvar 4) := by
          have h1 := lookT_cons_zero (by otype : Tm env Δ2 (fst (.bvar 2))) (by otype : Tm env Δ2 (snd (.bvar 2)))
          exact (succ_inj (by otype) (by otype)).mp (Thm.trans (by otype) (by otype) (by otype)
            (Thm.symm (by otype) (by otype) h1) hlk2)
        have hdel2 := hdel.weak (A := .bvar 4 =ₒ zero); onorm_c at hdel2
        refine Thm.conjI (by otype) (by otype) ?_ ?_
        · ointro_c
          have hi0w := hi0'.weak (A := .bvar 5 <ₒ S (.bvar 9)); onorm_c at hi0w
          have hAeqw := hAeq.weak (A := .bvar 5 <ₒ S (.bvar 9)); onorm_c at hAeqw
          have hdelw := hdel2.weak (A := .bvar 5 <ₒ S (.bvar 9)); onorm_c at hdelw
          have hlo := instT_liftT_lo (by otype : Tm env ((.bvar 5 <ₒ S (.bvar 9)) :: Δ2) (fst (.bvar 3)))
            (by otype : Tm env ((.bvar 5 <ₒ S (.bvar 9)) :: Δ2) (.bvar 8))
            Obj.zeroTy (by otype : Tm env ((.bvar 5 <ₒ S (.bvar 9)) :: Δ2) (.bvar 10)) (zero_le (by otype))
          orw_ [hi0w, hdelw, lookT_cons_zero, ← hlo, hAeqw]
        · ointro_c hgt
          have hgt' := hgt
          have hi0w := hi0'.weak (A := S (.bvar 9) <ₒ .bvar 5); onorm_c at hi0w
          orw_ [hi0w] at hgt'
          exact Thm.exfalso (not_lt_zero (by otype) hgt') (by otype)
      · ointro_c; ointro_c hiS
        let Δ2 := [(.bvar 5 =ₒ S (.bvar 0)), nat] ++ Δ1
        have hiS' : Thm env Δ2 (.bvar 6 =ₒ S (.bvar 1)) := hiS
        have hlk2 : Thm env Δ2 (lookT (S (pair (fst (.bvar 3)) (snd (.bvar 3)))) (S (.bvar 1)) =ₒ S (.bvar 5)) := by
          have h := Thm.weakL [(.bvar 5 =ₒ S (.bvar 0)), nat] hlk1; onorm_c at h
          orw_ [← hiS']; exact h
        have hdel2 := Thm.weakL [(.bvar 5 =ₒ S (.bvar 0)), nat] hdel; onorm_c at hdel2
        refine cases_zero_succ (Γ := Δ2) (by otype : Tm env Δ2 (lookT (snd (.bvar 3)) (.bvar 1))) (by otype) ?_ ?_
        · ointro_c hv0
          have hlk3 := hlk2.weak (A := lookT (snd (.bvar 3)) (.bvar 1) =ₒ zero); onorm_c at hlk3
          have hz := lookT_cons_succ_zero (by otype : Tm env _ (fst (.bvar 4))) (by otype) (by otype) hv0
          exact Thm.exfalso ((succ_ne_zero (by otype)).mp (Thm.symm Obj.zeroTy (by otype)
            (Thm.trans (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) hz) hlk3))) (by otype)
        · ointro_c; ointro_c hvS
          let Δ3 := [(lookT (snd (.bvar 4)) (.bvar 2) =ₒ S (.bvar 0)), nat] ++ Δ2
          have hvS' : Thm env Δ3 (lookT (snd (.bvar 5)) (.bvar 3) =ₒ S (.bvar 1)) := hvS
          have hlk3 := Thm.weakL [(lookT (snd (.bvar 4)) (.bvar 2) =ₒ S (.bvar 0)), nat] hlk2; onorm_c at hlk3
          have hAeq : Thm env Δ3 (liftT (lit 1) (.bvar 1) zero =ₒ .bvar 7) := by
            have h1 := lookT_cons_succ_succ (by otype : Tm env Δ3 (fst (.bvar 5))) (by otype) (by otype) (by otype) hvS'
            exact (succ_inj (by otype) (by otype)).mp (Thm.trans (by otype) (by otype) (by otype)
              (Thm.symm (by otype) (by otype) h1) hlk3)
          have hdel3 := Thm.weakL [(lookT (snd (.bvar 4)) (.bvar 2) =ₒ S (.bvar 0)), nat] hdel2; onorm_c at hdel3
          have hiS3 := Thm.weakL [(lookT (snd (.bvar 4)) (.bvar 2) =ₒ S (.bvar 0)), nat] hiS'; onorm_c at hiS3
          have ihw := Thm.weakL [(lookT (snd (.bvar 4)) (.bvar 2) =ₒ S (.bvar 0)), nat,
            (.bvar 5 =ₒ S (.bvar 0)), nat, (.bvar 4 =ₒ S (.bvar 0)), nat,
            (lookT (.bvar 2) (.bvar 1) =ₒ S (.bvar 0)), nat, nat, nat, nat] ih
          onorm_c at ihw
          have hpair := by
            have s1 := Thm.allE ihw (by otype : Tm env Δ3 (.bvar 10)); onorm_c at s1
            have s2 := Thm.allE s1 (by otype : Tm env Δ3 (snd (.bvar 5))); onorm_c at s2
            have s3 := Thm.allE s2 (by otype : Tm env Δ3 (.bvar 3)); onorm_c at s3
            have s4 := Thm.allE s3 (by otype : Tm env Δ3 (.bvar 1)); onorm_c at s4
            exact s4.mp hvS'
          have hlo := instT_liftT_lo (by otype : Tm env Δ3 (.bvar 1)) (by otype : Tm env Δ3 (.bvar 10))
            Obj.zeroTy (by otype : Tm env Δ3 (.bvar 12)) (zero_le (by otype))
          refine Thm.conjI (by otype) (by otype) ?_ ?_
          · ointro_c hlt
            have hlt' := hlt
            have hiSw := hiS3.weak (A := .bvar 8 <ₒ S (.bvar 12)); onorm_c at hiSw
            orw_ [hiSw] at hlt'
            have hlt1 := le_of_succ_le_succ (by otype) (by otype) hlt'
            have hp1 := (Thm.conjE1 (by otype) (by otype) hpair).weak (A := .bvar 8 <ₒ S (.bvar 12)); onorm_c at hp1
            have hsub := hp1.mp hlt1
            have hdelw := hdel3.weak (A := .bvar 8 <ₒ S (.bvar 12)); onorm_c at hdelw
            have hAeqw := hAeq.weak (A := .bvar 8 <ₒ S (.bvar 12)); onorm_c at hAeqw
            have hlow := hlo.weak (A := .bvar 8 <ₒ S (.bvar 12)); onorm_c at hlow
            orw_ [hiSw, hdelw, lookT_cons_succ_succ (hS := hsub), ← hlow, hAeqw]
          · ointro_c hgt
            have hgt' := hgt
            have hiSw := hiS3.weak (A := S (.bvar 12) <ₒ .bvar 8); onorm_c at hiSw
            orw_ [hiSw] at hgt'
            have hgt1 := le_of_succ_le_succ (by otype) (by otype) hgt'
            have hpos4 := lt_of_le_of_lt Obj.zeroTy (by otype) (by otype) (zero_le (by otype)) hgt1
            have hp2 := (Thm.conjE2 (by otype) (by otype) hpair).weak (A := S (.bvar 12) <ₒ .bvar 8); onorm_c at hp2
            have hsub := hp2.mp hgt1
            have hdelw := hdel3.weak (A := S (.bvar 12) <ₒ .bvar 8); onorm_c at hdelw
            have hAeqw := hAeq.weak (A := S (.bvar 12) <ₒ .bvar 8); onorm_c at hAeqw
            have hlow := hlo.weak (A := S (.bvar 12) <ₒ .bvar 8); onorm_c at hlow
            orw_ [hiSw, sub_one_succ, ← succ_sub_one_of_pos (h := hpos4),
              hdelw, lookT_cons_succ_succ (hS := hsub), ← hlow, hAeqw]

theorem lookT_delCtxT_lt {a g k i A : VExpr}
    (ha : Tm env Γ a) (hg : Tm env Γ g) (hk : Tm env Γ k) (hi : Tm env Γ i) (hA : Tm env Γ A)
    (hlk : Thm env Γ (lookT g i =ₒ S A)) (hlt : Thm env Γ (i <ₒ k)) :
    Thm env Γ (lookT (delCtxT a g k) i =ₒ S (instT A a k)) := by
  have h := (lookT_delCtxT_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h hk; onorm_c at s1
  have s2 := Thm.allE s1 ha; onorm_c at s2
  have s3 := Thm.allE s2 hg; onorm_c at s3
  have s4 := Thm.allE s3 hi; onorm_c at s4
  have s5 := Thm.allE s4 hA; onorm_c at s5
  exact (Thm.conjE1 (by otype) (by otype) (s5.mp hlk)).mp hlt

theorem lookT_delCtxT_gt {a g k i A : VExpr}
    (ha : Tm env Γ a) (hg : Tm env Γ g) (hk : Tm env Γ k) (hi : Tm env Γ i) (hA : Tm env Γ A)
    (hlk : Thm env Γ (lookT g i =ₒ S A)) (hgt : Thm env Γ (k <ₒ i)) :
    Thm env Γ (lookT (delCtxT a g k) (sub i (lit 1)) =ₒ S (instT A a k)) := by
  have h := (lookT_delCtxT_c (env := env)).weak0 (Γ := Γ)
  have s1 := Thm.allE h hk; onorm_c at s1
  have s2 := Thm.allE s1 ha; onorm_c at s2
  have s3 := Thm.allE s2 hg; onorm_c at s3
  have s4 := Thm.allE s3 hi; onorm_c at s4
  have s5 := Thm.allE s4 hA; onorm_c at s5
  exact (Thm.conjE2 (by otype) (by otype) (s5.mp hlk)).mp hgt

end
end Incomplete.CtxPR
