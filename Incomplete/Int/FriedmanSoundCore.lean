import Incomplete.Int.FriedmanCtxCore

/-!
# Internalized Friedman Soundness (Theorems 1, 2, and A)

Inside any `ObjEnv env` (in particular `bounded natEnv`), proves the first three internalized
pillars of the Friedman $A$-translation on bounded `clT`-certificates (`BDeriv clT`):

1. **Level, level-list, constant, and template evaluation helpers**: `levT_zero`, `levT_succ`,
   `le1T_iff_levT`, `levT_imax_of_le1`, `le1T_imax_of_le1`, `lenAt_zero_eq`, `lenAt_one_elim`,
   `le1At_one_elim`, `eqvAt_one_elim`, `flevelConstT_*`, `ev_tmplE_closed`, and concrete
   `recTyT` / `iotaZero*T` / `iotaSucc*T` encodings;
2. **`BDeriv` closed-derivation & `ElT` combinators**: `BDeriv_trueS_ty`, `BDeriv_trueI_ty`,
   `BDeriv_A_ty`, `BDeriv_sort_zero_of`, `BDeriv_to_sort_zero`, `BDeriv_pi_prop`,
   `BDeriv_ElT_defeq`, `BDeriv_ElT_ty`, plus `BInhabT` (object-level `Thm (bounded natEnv)`)
   and its `ElT` combinators;
3. **Theorem 1 (`bdefeq_sorts_ok_obj`)**: every `BDeriv clT` judgment in a `sortsOKT`-valid
   context has `sortsOKT = 0` on both sides and on the type;
4. **Theorem 2 (`bdefeq_flevel_obj`)**: every `BDeriv clT` judgment under `FLevelOKT g γ`
   preserves `flevelT` and satisfies `S (flevelT e1 γ) = flevelT T γ`;
5. **Theorem A (`er_sound_obj`)**: every `BDeriv clT` judgment with `1 ≤ flevelT e1 γ`
   translates under `erT` to a `BDeriv natT` judgment in `erCtxT`.
-/

namespace Incomplete.FriedmanSound
open Lean4Lean
open Obj hiding tlL
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct FriedmanObj FriedmanEr FriedmanCtx

/-! ### Part 1: Level, level-list, constant, and template evaluation -/

section LevelHelpers
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 800000

theorem bnd_levStep : bnd levStep ≤ 2 := by unfold levStep mulP maxP; obnd
theorem bnd_lenStep : bnd lenStep ≤ 2 := by unfold lenStep; obnd
theorem bnd_le1Step : bnd le1Step ≤ 2 := by unfold le1Step; obnd
theorem bnd_eqvStep : bnd eqvStep ≤ 2 := by unfold eqvStep; obnd

theorem tag7_1_zero : Thm env Γ (tagT 7 1 zero =ₒ lit 1) := by
  unfold tagT; orw_ [mul_zero (litTy 7), zero_add (litTy 1)]

private theorem ev_levAt {p : PR} {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev (levAt p) l =ₒ levT (ev p l)) := by
  unfold levAt
  have hp := ev_push (f := push p levC) rfl hl
  have hb : bnd levC ≤ 1 := by unfold levC; have := bnd_levStep; obnd
  rw [ev_take 1 hb (ev p l :: l)] at hp
  exact hp

private theorem ev_addP {a b : PR} {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev (addP a b) l =ₒ add (ev a l) (ev b l)) := by
  unfold addP; orw_ [ev_comp2 rfl hl, ev_fn2, add_comm]

private theorem ev_mulP {a b : PR} {l : List VExpr} (hl : Tms env Γ l) :
    Thm env Γ (ev (mulP a b) l =ₒ mul (ev a l) (ev b l)) := by
  unfold mulP; orw_ [ev_comp2 rfl hl, ev_fn2, mulC_eq_mul, mul_comm]

private theorem lit_mul (a : Nat) : ∀ b, Thm env Γ (mul (lit a) (lit b) =ₒ lit (a * b))
  | 0 => by rw [lit_zero]; exact mul_zero (litTy a)
  | b + 1 => by
      rw [show lit (b + 1) = S (lit b) from rfl]
      orw_ [mul_succ, lit_mul a b, add_lit]
      rw [Nat.mul_succ]; orefl

theorem levT_zero : Thm env Γ (levT zero =ₒ lit 1) := by
  have h := ev_lits (env := env) (Γ := Γ) levC [0]
  rw [levC_computes] at h
  simp only [List.getD_cons_zero, List.map_cons, List.map_nil, lit_zero] at h
  have hv : levNum 0 = 1 := by simpa [encLevel, VLevel.WF, VLevel.eval] using levNum_enc (l := .zero)
  rw [hv] at h; exact h

theorem levT_eq {n : VExpr} (hn : Tm env Γ n) :
    Thm env Γ (levT n =ₒ ev levStep [n, hist levStep n]) :=
  cov_eq bnd_levStep hn

theorem levT_succ {l : VExpr} (hl : Tm env Γ l) :
    Thm env Γ (levT (tagT 4 1 l) =ₒ ifzT (levT l) zero (S (levT l))) := by
  let n := tagT 4 1 l
  have hn : Tm env Γ n := by otype
  have hlt : Thm env Γ (l <ₒ n) := lt_tag (by decide) hl (litTy 0)
  have hpos : Thm env Γ (n =ₒ S (mul (lit 4) l)) := by
    unfold n tagT; rw [show lit 1 = S zero from rfl]; orw_ [add_succ, add_zero]
  have hsub : Thm env Γ (sub n (lit 1) =ₒ mul (lit 4) l) := by
    orw_ [hpos, sub_one_succ]
  have hmod : Thm env Γ (mod 4 (sub n (lit 1)) =ₒ zero) := by
    have hz : Thm env Γ (tagT 4 0 l =ₒ mul (lit 4) l) := add_zero (by otype)
    have hmt := mod_tag (env := env) (Γ := Γ) (k := 4) (by decide) hl (litTy 0) (lit_lt (by decide))
    rw [lit_zero] at hmt
    orw_ [hsub, ← hz, hmt]
  have hdiv : Thm env Γ (div 4 (sub n (lit 1)) =ₒ l) := by
    have hz : Thm env Γ (tagT 4 0 l =ₒ mul (lit 4) l) := add_zero (by otype)
    have hdt := div_tag (env := env) (Γ := Γ) (k := 4) (by decide) hl (litTy 0) (lit_lt (by decide))
    rw [lit_zero] at hdt
    orw_ [hsub, ← hz, hdt]
  have hhist : Thm env Γ (ev (histAt (divC 4 (leq (var 0) (num 1)))) [n, hist levStep n] =ₒ levT l) := by
    have h1 := ev_histAt (p := divC 4 (leq (var 0) (num 1))) hn (by otype : Tm env Γ (hist levStep n))
    have h2 : Thm env Γ (ev (divC 4 (leq (var 0) (num 1))) [n, hist levStep n] =ₒ l) := by
      orw_ [ev_divC, ev_leq rfl]
      exact otrans (osymm (div_eq (by otype))) hdiv
    have h3 := nth_hist_lt bnd_levStep hl hn hlt
    orw_ [h1, h2, h3]; orefl
  have hstep := levT_eq hn
  have hl2 : Tms env Γ [n, hist levStep n] := by otype
  have h0s : Thm env Γ (ev (var 0) [n, hist levStep n] =ₒ S (mul (lit 4) l)) := by
    rw [ev_var]; simp only [List.getD_cons_zero]; exact hpos
  have hstep1 := ev_ifz_succ (f := levStep) rfl hl2 (by otype : Tm env Γ (mul (lit 4) l)) h0s
  have hstep := otrans hstep hstep1
  have ht0 : Thm env Γ (ev (modC 4 (leq (var 0) (num 1))) [n, hist levStep n] =ₒ zero) := by
    orw_ [ev_modC, ev_leq rfl]
    exact otrans (osymm (mod_eq (by otype))) hmod
  orw_ [ev_ifz_zero rfl hl2 ht0] at hstep
  refine cases_zero_succ (by otype : Tm env Γ (levT l)) (by otype) ?_ ?_
  · ointro_c hz
    olift_c hstep; olift_c hhist
    have hh0 : Thm env _ (ev (histAt (divC 4 (leq (var 0) (num 1)))) [n.lift, hist levStep n.lift] =ₒ zero) :=
      otrans hhist hz
    have hstep' := otrans hstep (ev_ifz_zero rfl (by otype : Tms env _ [n.lift, hist levStep n.lift]) hh0)
    rw [ev_num, lit_zero] at hstep'
    orw_ [ifzT_eq_zero (h := hz)]
    exact hstep'
  · ointro_c; ointro_c hs
    olift_c hstep; olift_c hhist
    have hhS : Thm env _ (ev (histAt (divC 4 (leq (var 0) (num 1)))) [n.lift.lift, hist levStep n.lift.lift] =ₒ S (.bvar 1)) :=
      otrans hhist hs
    have hstep' := otrans hstep (ev_ifz_succ rfl (by otype : Tms env _ [n.lift.lift, hist levStep n.lift.lift]) (by otype : Tm env _ (.bvar 1)) hhS)
    rw [ev_succ] at hstep'
    orw_ [hhist] at hstep'
    orw_ [ifzT_eq_succ (h := hs)]
    exact hstep'

theorem le1T_iff_levT {l : VExpr} (hl : Tm env Γ l) :
    Thm env Γ (le1T l =ₒ zero ↔ₒ (levT l =ₒ lit 1 ∨ₒ levT l =ₒ lit 2)) := by
  have h1 : Thm env Γ (le1T l =ₒ zero →ₒ (levT l =ₒ lit 1 ∨ₒ levT l =ₒ lit 2)) := by
    ointro_c hle1
    have hle1' : Thm env _ (ev (andz (notz (levAt (var 0))) (leq (levAt (var 0)) (num 2))) [l.lift] =ₒ zero) := hle1
    obtain ⟨hnz, hle2⟩ := andz_zero (by otype) hle1'
    have hl1 : Tms env ((le1T l =ₒ zero) :: Γ) [l.lift] := by otype
    have hlev_eq : Thm env ((le1T l =ₒ zero) :: Γ) (ev (levAt (var 0)) [l.lift] =ₒ levT l.lift) := by
      have hp := ev_levAt (p := var 0) hl1
      rw [ev_var] at hp; simp only [List.getD_cons_zero] at hp; exact hp
    have hle2' : Thm env ((le1T l =ₒ zero) :: Γ) (levT l.lift ≤ₒ lit 2) := by
      orw_ [ev_leq rfl] at hle2
      orw_ [hlev_eq] at hle2
      exact hle2
    refine cases_zero_succ (by otype : Tm env _ (levT l.lift)) (by otype) ?_ ?_
    · ointro_c hz
      olift_c hnz; olift_c hlev_eq
      have hnz' := otrans (osymm (ev_ifz_zero (f := notz (levAt (var 0))) rfl (by otype : Tms env _ [l.lift.lift]) (otrans hlev_eq hz))) hnz
      rw [ev_num] at hnz'
      exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hnz') (by otype)
    · ointro_c; ointro_c hs
      olift_c hle2'
      orw_ [hs] at hle2'
      have hle1m := le_of_succ_le_succ (by otype) (litTy 1) hle2'
      refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
      · ointro_c hm0
        olift_c hs
        oleft; orw_ [hs, hm0]; orefl
      · ointro_c; ointro_c hmS
        olift_c hle1m; olift_c hs
        orw_ [hmS] at hle1m
        have hk0 := le_zero (by otype) (le_of_succ_le_succ (by otype) Obj.zeroTy hle1m)
        oright; orw_ [hs, hmS, hk0]; orefl
  have h2 : Thm env Γ ((levT l =ₒ lit 1 ∨ₒ levT l =ₒ lit 2) →ₒ le1T l =ₒ zero) := by
    ointro_c hdisj
    refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
      (fun h1 => by
        onorm_c at h1 ⊢
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h1
        have hl2 : Tms env Γc [l.lift.lift] := by otype
        have hlev : Thm env Γc (ev (levAt (var 0)) [l.lift.lift] =ₒ lit 1) := by
          have hp := ev_levAt (p := var 0) hl2
          rw [ev_var] at hp; simp only [List.getD_cons_zero] at hp
          exact otrans hp h1
        show Thm env Γc (ev (andz (notz (levAt (var 0))) (leq (levAt (var 0)) (num 2))) [l.lift.lift] =ₒ zero)
        refine ev_andz_zero rfl hl2 ?_ ?_
        · have hz := ev_ifz_succ (f := notz (levAt (var 0))) rfl hl2 Obj.zeroTy hlev
          rw [ev_num, lit_zero] at hz; exact hz
        · orw_ [ev_leq rfl hl2, hlev, lit_sub 1 2])
      (fun h2 => by
        onorm_c at h2 ⊢
        let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
        have hl2 : Tms env Γc [l.lift.lift] := by otype
        have hlev : Thm env Γc (ev (levAt (var 0)) [l.lift.lift] =ₒ lit 2) := by
          have hp := ev_levAt (p := var 0) hl2
          rw [ev_var] at hp; simp only [List.getD_cons_zero] at hp
          exact otrans hp h2
        show Thm env Γc (ev (andz (notz (levAt (var 0))) (leq (levAt (var 0)) (num 2))) [l.lift.lift] =ₒ zero)
        refine ev_andz_zero rfl hl2 ?_ ?_
        · have hz := ev_ifz_succ (f := notz (levAt (var 0))) rfl hl2 (litTy 1) hlev
          rw [ev_num, lit_zero] at hz; exact hz
        · orw_ [ev_leq rfl hl2, hlev, lit_sub 2 2])
  exact Thm.iffI (by otype) (by otype) h1 h2

theorem le1T_succ_of_lev1 {l : VExpr} (hl : Tm env Γ l) (h1 : Thm env Γ (levT l =ₒ lit 1)) :
    Thm env Γ (le1T (tagT 4 1 l) =ₒ zero) := by
  have hls : Thm env Γ (levT (tagT 4 1 l) =ₒ lit 2) := by
    orw_ [levT_succ hl, h1]
    rw [show lit 1 = S zero from rfl]
    orw_ [ifzT_succ]; orefl
  exact (Thm.iffE2 (by otype) (by otype) (le1T_iff_levT (by otype : Tm env Γ (tagT 4 1 l)))).mp
    (Thm.disjI2 (by otype) (by otype) hls)

theorem levT_imax_of_le1 {u v : VExpr} (hu : Tm env Γ u) (hv : Tm env Γ v)
    (h1 : Thm env Γ (le1T u =ₒ zero)) (h2 : Thm env Γ (le1T v =ₒ zero)) :
    Thm env Γ (levT (tagT 4 3 (pair u v)) =ₒ levT v) := by
  let n := tagT 4 3 (pair u v)
  have hn : Tm env Γ n := by otype
  have hpu : Thm env Γ (u <ₒ n) :=
    lt_of_le_of_lt hu (by otype : Tm env Γ (pair u v)) hn (le_pair_left hu hv) (lt_tag (by decide) (by otype) (litTy 2))
  have hpv : Thm env Γ (v <ₒ n) :=
    lt_of_le_of_lt hv (by otype : Tm env Γ (pair u v)) hn (le_pair_right hu hv) (lt_tag (by decide) (by otype) (litTy 2))
  have hns : Thm env Γ (n =ₒ S (tagT 4 2 (pair u v))) := by
    unfold n tagT; rw [show lit 3 = S (lit 2) from rfl]; exact add_succ (by otype) (litTy 2)
  have hsub : Thm env Γ (sub n (lit 1) =ₒ tagT 4 2 (pair u v)) := by
    orw_ [hns, sub_one_succ]
  have hmod : Thm env Γ (mod 4 (sub n (lit 1)) =ₒ lit 2) := by
    orw_ [hsub, mod_tag (by decide) (by otype : Tm env Γ (pair u v)) (litTy 2) (lit_lt (by decide))]
  have hdiv : Thm env Γ (div 4 (sub n (lit 1)) =ₒ pair u v) := by
    orw_ [hsub, div_tag (by decide) (by otype : Tm env Γ (pair u v)) (litTy 2) (lit_lt (by decide))]
  have hva : Thm env Γ (ev (histAt (fstC (divC 4 (leq (var 0) (num 1))))) [n, hist levStep n] =ₒ levT u) := by
    have ha := ev_histAt (p := fstC (divC 4 (leq (var 0) (num 1)))) hn (by otype : Tm env Γ (hist levStep n))
    have hf : Thm env Γ (ev (fstC (divC 4 (leq (var 0) (num 1)))) [n, hist levStep n] =ₒ u) := by
      orw_ [ev_fstC, ev_divC, ev_leq rfl]
      have hd' := otrans (osymm (div_eq (by otype : Tm env Γ (sub n (lit 1))))) hdiv
      orw_ [hd', fst_pair hu hv]
    orw_ [ha, hf, nth_hist_lt bnd_levStep hu hn hpu]; orefl
  have hvb : Thm env Γ (ev (histAt (sndC (divC 4 (leq (var 0) (num 1))))) [n, hist levStep n] =ₒ levT v) := by
    have ha := ev_histAt (p := sndC (divC 4 (leq (var 0) (num 1)))) hn (by otype : Tm env Γ (hist levStep n))
    have hf : Thm env Γ (ev (sndC (divC 4 (leq (var 0) (num 1)))) [n, hist levStep n] =ₒ v) := by
      orw_ [ev_sndC, ev_divC, ev_leq rfl]
      have hd' := otrans (osymm (div_eq (by otype : Tm env Γ (sub n (lit 1))))) hdiv
      orw_ [hd', snd_pair hu hv]
    orw_ [ha, hf, nth_hist_lt bnd_levStep hv hn hpv]; orefl
  have hstep := levT_eq hn
  have hl2 : Tms env Γ [n, hist levStep n] := by otype
  have h0s : Thm env Γ (ev (var 0) [n, hist levStep n] =ₒ S (tagT 4 2 (pair u v))) := by
    rw [ev_var]; simp only [List.getD_cons_zero]; exact hns
  have hstep := otrans hstep (ev_ifz_succ (f := levStep) rfl hl2 (by otype : Tm env Γ (tagT 4 2 (pair u v))) h0s)
  have ht2 : Thm env Γ (ev (modC 4 (leq (var 0) (num 1))) [n, hist levStep n] =ₒ lit 2) := by
    orw_ [ev_modC, ev_leq rfl]
    exact otrans (osymm (mod_eq (by otype))) hmod
  have hstep := otrans hstep (ev_ifz_succ rfl hl2 (litTy 1) ht2)
  have heq1 : Thm env Γ (ev (eqz (modC 4 (leq (var 0) (num 1))) (num 1)) [n, hist levStep n] =ₒ lit 1) := by
    orw_ [ev_eqz rfl hl2, ht2, lit_sub 1 2, lit_sub 2 1, zero_add]
  have hstep := otrans hstep (ev_ifz_succ rfl hl2 Obj.zeroTy heq1)
  have heq2 : Thm env Γ (ev (eqz (modC 4 (leq (var 0) (num 1))) (num 2)) [n, hist levStep n] =ₒ zero) := by
    refine ev_eqz_of_eq hl2 ?_; rw [ev_num]; exact ht2
  have hstep := otrans hstep (ev_ifz_zero rfl hl2 heq2)
  have hdu := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp h1
  have hdv := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hv)).mp h2
  have doCase : ∀ {Δ : List VExpr} {u' v' : VExpr} {a b : Nat}, (a = 1 ∨ a = 2) → (b = 1 ∨ b = 2) →
      Tm env Δ u' → Tm env Δ v' →
      Thm env Δ (levT u' =ₒ lit a) → Thm env Δ (levT v' =ₒ lit b) →
      Thm env Δ (ev (histAt (fstC (divC 4 (leq (var 0) (num 1))))) [tagT 4 3 (pair u' v'), hist levStep (tagT 4 3 (pair u' v'))] =ₒ levT u') →
      Thm env Δ (ev (histAt (sndC (divC 4 (leq (var 0) (num 1))))) [tagT 4 3 (pair u' v'), hist levStep (tagT 4 3 (pair u' v'))] =ₒ levT v') →
      Thm env Δ (levT (tagT 4 3 (pair u' v')) =ₒ
        ev (ifz (mulP (histAt (fstC (divC 4 (leq (var 0) (num 1))))) (histAt (sndC (divC 4 (leq (var 0) (num 1)))))) (num 0)
          (ifz (eqz (histAt (sndC (divC 4 (leq (var 0) (num 1))))) (num 1)) (num 1)
            (maxP (histAt (fstC (divC 4 (leq (var 0) (num 1))))) (histAt (sndC (divC 4 (leq (var 0) (num 1))))))))
          [tagT 4 3 (pair u' v'), hist levStep (tagT 4 3 (pair u' v'))]) →
      Thm env Δ (levT (tagT 4 3 (pair u' v')) =ₒ levT v') := by
    intro Δ u' v' a b ha hb hu' hv' hua hvb hva' hvb' hst
    have hl' : Tms env Δ [tagT 4 3 (pair u' v'), hist levStep (tagT 4 3 (pair u' v'))] := by otype
    have hmul : Thm env Δ (ev (mulP (histAt (fstC (divC 4 (leq (var 0) (num 1))))) (histAt (sndC (divC 4 (leq (var 0) (num 1))))))
        [tagT 4 3 (pair u' v'), hist levStep (tagT 4 3 (pair u' v'))] =ₒ lit (a * b)) := by
      orw_ [ev_mulP hl', hva', hvb', hua, hvb, lit_mul a b]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · have hst := otrans hst (ev_ifz_succ rfl hl' Obj.zeroTy hmul)
      have hq : Thm env Δ (ev (eqz (histAt (sndC (divC 4 (leq (var 0) (num 1))))) (num 1)) [tagT 4 3 (pair u' v'), hist levStep (tagT 4 3 (pair u' v'))] =ₒ zero) :=
        ev_eqz_of_eq hl' (by rw [ev_num]; orw_ [hvb', hvb])
      have hst := otrans hst (ev_ifz_zero rfl hl' hq); rw [ev_num] at hst; orw_ [hst, hvb]
    · have hst := otrans hst (ev_ifz_succ rfl hl' (litTy 1) hmul)
      have hq : Thm env Δ (ev (eqz (histAt (sndC (divC 4 (leq (var 0) (num 1))))) (num 1)) [tagT 4 3 (pair u' v'), hist levStep (tagT 4 3 (pair u' v'))] =ₒ lit 1) := by
        orw_ [ev_eqz rfl hl', hvb', hvb, lit_sub 1 2, lit_sub 2 1, zero_add]
      have hst := otrans hst (ev_ifz_succ rfl hl' Obj.zeroTy hq)
      unfold maxP at hst
      orw_ [ev_addP hl', ev_leq rfl hl', hva', hvb', hua, hvb, lit_sub 2 1, add_lit 1 1] at hst
      orw_ [hst, hvb]
    · have hst := otrans hst (ev_ifz_succ rfl hl' (litTy 1) hmul)
      have hq : Thm env Δ (ev (eqz (histAt (sndC (divC 4 (leq (var 0) (num 1))))) (num 1)) [tagT 4 3 (pair u' v'), hist levStep (tagT 4 3 (pair u' v'))] =ₒ zero) :=
        ev_eqz_of_eq hl' (by rw [ev_num]; orw_ [hvb', hvb])
      have hst := otrans hst (ev_ifz_zero rfl hl' hq); rw [ev_num] at hst; orw_ [hst, hvb]
    · have hst := otrans hst (ev_ifz_succ rfl hl' (litTy 3) hmul)
      have hq : Thm env Δ (ev (eqz (histAt (sndC (divC 4 (leq (var 0) (num 1))))) (num 1)) [tagT 4 3 (pair u' v'), hist levStep (tagT 4 3 (pair u' v'))] =ₒ lit 1) := by
        orw_ [ev_eqz rfl hl', hvb', hvb, lit_sub 1 2, lit_sub 2 1, zero_add]
      have hst := otrans hst (ev_ifz_succ rfl hl' Obj.zeroTy hq)
      unfold maxP at hst
      orw_ [ev_addP hl', ev_leq rfl hl', hva', hvb', hua, hvb, lit_sub 2 2, add_zero] at hst
      orw_ [hst, hvb]
  refine Thm.disjEH (by otype) (by otype) (by otype) hdu (fun hu1 => ?_) (fun hu2 => ?_)
  · olift_c hdv; olift_c hva; olift_c hvb; olift_c hstep
    refine Thm.disjEH (by otype) (by otype) (by otype) hdv (fun hv1 => ?_) (fun hv2 => ?_)
    · olift_c hu1; olift_c hva; olift_c hvb; olift_c hstep; onorm_c at hv1 ⊢
      exact doCase (.inl rfl) (.inl rfl) (by otype) (by otype) hu1 hv1 hva hvb hstep
    · olift_c hu1; olift_c hva; olift_c hvb; olift_c hstep; onorm_c at hv2 ⊢
      exact doCase (.inl rfl) (.inr rfl) (by otype) (by otype) hu1 hv2 hva hvb hstep
  · olift_c hdv; olift_c hva; olift_c hvb; olift_c hstep
    refine Thm.disjEH (by otype) (by otype) (by otype) hdv (fun hv1 => ?_) (fun hv2 => ?_)
    · olift_c hu2; olift_c hva; olift_c hvb; olift_c hstep; onorm_c at hv1 ⊢
      exact doCase (.inr rfl) (.inl rfl) (by otype) (by otype) hu2 hv1 hva hvb hstep
    · olift_c hu2; olift_c hva; olift_c hvb; olift_c hstep; onorm_c at hv2 ⊢
      exact doCase (.inr rfl) (.inr rfl) (by otype) (by otype) hu2 hv2 hva hvb hstep

theorem le1T_imax_of_le1 {u v : VExpr} (hu : Tm env Γ u) (hv : Tm env Γ v)
    (h1 : Thm env Γ (le1T u =ₒ zero)) (h2 : Thm env Γ (le1T v =ₒ zero)) :
    Thm env Γ (le1T (tagT 4 3 (pair u v)) =ₒ zero) := by
  have heq := levT_imax_of_le1 hu hv h1 h2
  have hdv := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hv)).mp h2
  refine (Thm.iffE2 (by otype) (by otype) (le1T_iff_levT (by otype : Tm env Γ (tagT 4 3 (pair u v))))).mp ?_
  orw_ [heq]; exact hdv

/-! ### Level-list evaluation (`lenAt`, `le1At`, `eqvAt`) -/

theorem lenAt_zero_eq {L : VExpr} (hL : Tm env Γ L)
    (h : Thm env Γ (ev (covC lenStep) [L] =ₒ zero)) : Thm env Γ (L =ₒ zero) := by
  refine cases_zero_succ hL (by otype) ?_ ?_
  · ointro_c hz; exact hz
  · ointro_c; ointro_c hs
    olift_c h
    let hyp := L.lift =ₒ S (.bvar 0)
    have hL2 : Tm env (hyp :: nat :: Γ) (L.liftN 2 0) := by
      simpa only [hyp, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := hyp) (weakNat (B := nat) hL)
    have hcov := cov_eq bnd_lenStep hL2
    have hl2 : Tms env (hyp :: nat :: Γ) [L.liftN 2 0, hist lenStep (L.liftN 2 0)] := by otype
    have h0s : Thm env (hyp :: nat :: Γ) (ev (var 0) [L.liftN 2 0, hist lenStep (L.liftN 2 0)] =ₒ S (.bvar 1)) := by
      rw [ev_var]; simp only [List.getD_cons_zero]
      simpa only [hyp, VExpr.lift, VExpr.liftN_liftN] using hs
    have hcov := otrans hcov (ev_ifz_succ (f := lenStep) rfl hl2 (by otype : Tm env _ (.bvar 1)) h0s)
    rw [ev_succ] at hcov
    have h' : Thm env (hyp :: nat :: Γ) (ev (covC lenStep) [L.liftN 2 0] =ₒ zero) := by
      simpa only [hyp, VExpr.lift, VExpr.liftN_liftN] using h
    have hbot := (succ_ne_zero (by otype)).mp (otrans (osymm hcov) h')
    exact Thm.exfalso hbot (by otype)

theorem lenAt_one_elim {L : VExpr} (hL : Tm env Γ L)
    (h : Thm env Γ (ev (covC lenStep) [L] =ₒ lit 1)) :
    Thm env Γ (L =ₒ S (pair (hdL L) zero)) := by
  refine cases_zero_succ hL (by otype) ?_ ?_
  · ointro_c hz
    olift_c h
    have hL1 : Tm env ((L =ₒ zero) :: Γ) L.lift := weakNat hL
    have hcov := cov_eq bnd_lenStep hL1
    have hl2 : Tms env ((L =ₒ zero) :: Γ) [L.lift, hist lenStep L.lift] := by otype
    have h0z : Thm env ((L =ₒ zero) :: Γ) (ev (var 0) [L.lift, hist lenStep L.lift] =ₒ zero) := by
      rw [ev_var]; simp only [List.getD_cons_zero]; exact hz
    have hcov := otrans hcov (ev_ifz_zero (f := lenStep) rfl hl2 h0z)
    rw [ev_num, lit_zero] at hcov
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp (osymm (otrans (osymm hcov) h))) (by otype)
  · ointro_c; ointro_c hs
    olift_c h
    let hyp := L.lift =ₒ S (.bvar 0)
    have hL2 : Tm env (hyp :: nat :: Γ) L.lift.lift :=
      weakNat (B := hyp) (weakNat (B := nat) hL)
    have hgp := eq_succ_pair_of_eq_succ hL2 (by otype) hs
    have hcov := cov_eq bnd_lenStep hL2
    have hl2 : Tms env (hyp :: nat :: Γ) [L.lift.lift, hist lenStep L.lift.lift] := by otype
    have h0s : Thm env (hyp :: nat :: Γ) (ev (var 0) [L.lift.lift, hist lenStep L.lift.lift] =ₒ S (.bvar 1)) := by
      rw [ev_var]; simp only [List.getD_cons_zero]; exact hs
    have hcov := otrans hcov (ev_ifz_succ (f := lenStep) rfl hl2 (by otype : Tm env _ (.bvar 1)) h0s)
    rw [ev_succ] at hcov
    have htl_lt : Thm env (hyp :: nat :: Γ) (snd (.bvar 1) <ₒ L.lift.lift) := by
      orw_ [hgp]; exact lt_succ_pair_right (by otype) (by otype)
    have hht : Thm env (hyp :: nat :: Γ) (ev (histAt (sndC (leq (var 0) (num 1)))) [L.lift.lift, hist lenStep L.lift.lift] =ₒ
        ev (covC lenStep) [snd (.bvar 1)]) := by
      have ha := ev_histAt (p := sndC (leq (var 0) (num 1))) hL2 (by otype : Tm env _ (hist lenStep L.lift.lift))
      have hsnd : Thm env (hyp :: nat :: Γ) (ev (sndC (leq (var 0) (num 1))) [L.lift.lift, hist lenStep L.lift.lift] =ₒ snd (.bvar 1)) := by
        orw_ [ev_sndC, ev_leq rfl, hs, sub_one_succ]
      orw_ [ha, hsnd, nth_hist_lt bnd_lenStep (by otype : Tm env _ (snd (.bvar 1))) hL2 htl_lt]
    orw_ [hht] at hcov
    have hcov0 := (succ_inj (by otype) Obj.zeroTy).mp (otrans (osymm hcov) h)
    have hsnd0 := lenAt_zero_eq (by otype) hcov0
    orw_ [hgp, hdL_cons, hsnd0]

theorem le1At_cons_hd {l : VExpr} (hl : Tm env Γ l)
    (h : Thm env Γ (ev (covC le1Step) [S (pair l zero)] =ₒ zero)) :
    Thm env Γ (le1T l =ₒ zero) := by
  have hcov := cov_eq bnd_le1Step (by otype : Tm env Γ (S (pair l zero)))
  have hl2 : Tms env Γ [S (pair l zero), hist le1Step (S (pair l zero))] := by otype
  have h0s : Thm env Γ (ev (var 0) [S (pair l zero), hist le1Step (S (pair l zero))] =ₒ S (pair l zero)) := by
    rw [ev_var]; simp only [List.getD_cons_zero]; orefl
  have hcov := otrans hcov (ev_ifz_succ (f := le1Step) rfl hl2 (by otype : Tm env Γ (pair l zero)) h0s)
  have h0 := otrans (osymm hcov) h
  obtain ⟨hle1, _⟩ := andz_zero (by otype) h0
  have hf : Thm env Γ (ev (fstC (leq (var 0) (num 1))) [S (pair l zero), hist le1Step (S (pair l zero))] =ₒ l) := by
    orw_ [ev_fstC, ev_leq rfl, sub_one_succ, fst_pair]
  have hlev_eq : Thm env Γ (ev (levAt (fstC (leq (var 0) (num 1)))) [S (pair l zero), hist le1Step (S (pair l zero))] =ₒ levT l) := by
    have hp := ev_levAt (p := fstC (leq (var 0) (num 1))) hl2
    orw_ [hp, hf]
  obtain ⟨hnz, hle2⟩ := andz_zero (by otype) hle1
  show Thm env Γ (ev (andz (notz (levAt (var 0))) (leq (levAt (var 0)) (num 2))) [l] =ₒ zero)
  have hlev1 : Thm env Γ (ev (levAt (var 0)) [l] =ₒ levT l) := by
    have hp := ev_levAt (p := var 0) (by otype : Tms env Γ [l])
    rw [ev_var] at hp; simp only [List.getD_cons_zero] at hp; exact hp
  refine ev_andz_zero rfl (by otype) ?_ ?_
  · refine cases_zero_succ (by otype : Tm env Γ (levT l)) (by otype) ?_ ?_
    · ointro_c hz
      olift_c hnz; olift_c hlev_eq
      have hnz' := otrans (osymm (ev_ifz_zero (f := notz (levAt (fstC (leq (var 0) (num 1))))) rfl (by otype : Tms env _ [S (pair l.lift zero), hist le1Step (S (pair l.lift zero))]) (otrans hlev_eq hz))) hnz
      rw [ev_num] at hnz'
      exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hnz') (by otype)
    · ointro_c; ointro_c hs
      olift_c hlev1
      have hz := ev_ifz_succ (f := notz (levAt (var 0))) rfl (by otype : Tms env _ [l.lift.lift]) (by otype : Tm env _ (.bvar 1)) (otrans hlev1 hs)
      rw [ev_num, lit_zero] at hz; exact hz
  · orw_ [ev_leq rfl] at hle2; orw_ [hlev_eq] at hle2
    orw_ [ev_leq rfl]; orw_ [hlev1, hle2]

theorem eqvAt_one_elim {l L2 : VExpr} (hl : Tm env Γ l) (hL2 : Tm env Γ L2)
    (h : Thm env Γ (ev (covC eqvStep) [pair (S (pair l zero)) L2] =ₒ zero)) :
    Thm env Γ (L2 =ₒ S (pair (hdL L2) zero) ∧ₒ levT l =ₒ levT (hdL L2)) := by
  let p := pair (S (pair l zero)) L2
  have hp : Tm env Γ p := by otype
  have hcov := cov_eq bnd_eqvStep hp
  have hl2 : Tms env Γ [p, hist eqvStep p] := by otype
  have hfL : Thm env Γ (ev (fstC (var 0)) [p, hist eqvStep p] =ₒ S (pair l zero)) := by
    orw_ [ev_fstC hl2, fst_pair (by otype) hL2]
  have hfL2 : Thm env Γ (ev (sndC (var 0)) [p, hist eqvStep p] =ₒ L2) := by
    orw_ [ev_sndC hl2, snd_pair (by otype) hL2]
  have hcov := otrans hcov (ev_ifz_succ (f := eqvStep) rfl hl2 (by otype : Tm env Γ (pair l zero)) hfL)
  refine cases_zero_succ hL2 (by otype) ?_ ?_
  · ointro_c hz
    olift_c hcov; olift_c h; olift_c hfL2
    have hcov := otrans hcov (ev_ifz_zero rfl (by otype : Tms env _ [p.lift, hist eqvStep p.lift]) (otrans hfL2 hz))
    rw [ev_num] at hcov
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp (otrans (osymm hcov) h)) (by otype)
  · ointro_c; ointro_c hs
    olift_c hcov; olift_c h; olift_c hfL; olift_c hfL2
    let Δ := (L2.lift =ₒ S (.bvar 0)) :: nat :: Γ
    have hgp := eq_succ_pair_of_eq_succ (by otype) (by otype) hs
    have hl2_2 : Tms env Δ [p.lift.lift, hist eqvStep p.lift.lift] := by otype
    have hcov := otrans hcov (ev_ifz_succ rfl hl2_2 (by otype : Tm env Δ (.bvar 1)) (otrans hfL2 hs))
    have h0 := otrans (osymm hcov) h
    obtain ⟨heq_lev, htl_eqv⟩ := andz_zero (by otype) h0
    have hlev1 : Thm env Δ (ev (levAt (fstC (leq (fstC (var 0)) (num 1)))) [p.lift.lift, hist eqvStep p.lift.lift] =ₒ levT l.lift.lift) := by
      have hp1 := ev_levAt (p := fstC (leq (fstC (var 0)) (num 1))) hl2_2
      orw_ [hp1, ev_fstC, ev_leq rfl, hfL, sub_one_succ, fst_pair]
    have hlev2 : Thm env Δ (ev (levAt (fstC (leq (sndC (var 0)) (num 1)))) [p.lift.lift, hist eqvStep p.lift.lift] =ₒ levT (fst (.bvar 1))) := by
      have hp2 := ev_levAt (p := fstC (leq (sndC (var 0)) (num 1))) hl2_2
      orw_ [hp2, ev_fstC, ev_leq rfl, hfL2, hgp, sub_one_succ, fst_pair]
    have hlev_eq : Thm env Δ (levT l.lift.lift =ₒ levT (fst (.bvar 1))) := by
      have hz := eqz_zero (by otype) heq_lev
      orw_ [hlev1, hlev2] at hz; exact hz
    have hlt_p : Thm env Δ (pair zero (snd (.bvar 1)) <ₒ p.lift.lift) := by
      have h1 : Thm env Δ (zero <ₒ S (pair l.lift.lift zero)) := succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
      have h2 : Thm env Δ (snd (.bvar 1) <ₒ L2.lift.lift) := by
        orw_ [hgp]; exact lt_succ_pair_right (by otype) (by otype)
      exact pair_lt_pair_of_lt Obj.zeroTy (by otype) (by otype) (by otype) h1 (le_of_lt (by otype) (by otype) h2)
    have hht : Thm env Δ (ev (histAt (cpair (sndC (leq (fstC (var 0)) (num 1))) (sndC (leq (sndC (var 0)) (num 1)))))
        [p.lift.lift, hist eqvStep p.lift.lift] =ₒ ev (covC eqvStep) [pair zero (snd (.bvar 1))]) := by
      have ha := ev_histAt (p := cpair (sndC (leq (fstC (var 0)) (num 1))) (sndC (leq (sndC (var 0)) (num 1)))) (by otype : Tm env Δ p.lift.lift) (by otype : Tm env Δ (hist eqvStep p.lift.lift))
      have hcp : Thm env Δ (ev (cpair (sndC (leq (fstC (var 0)) (num 1))) (sndC (leq (sndC (var 0)) (num 1))))
          [p.lift.lift, hist eqvStep p.lift.lift] =ₒ pair zero (snd (.bvar 1))) := by
        orw_ [ev_cpair, ev_sndC, ev_leq rfl, hfL, sub_one_succ, snd_pair,
              ev_sndC, ev_leq rfl, hfL2, hgp, sub_one_succ, snd_pair]
      orw_ [ha, hcp, nth_hist_lt bnd_eqvStep (by otype : Tm env Δ (pair zero (snd (.bvar 1)))) (by otype : Tm env Δ p.lift.lift) hlt_p]
    orw_ [hht] at htl_eqv
    have hsnd0 : Thm env Δ (snd (.bvar 1) =ₒ zero) := by
      refine cases_zero_succ (by otype : Tm env Δ (snd (.bvar 1))) (by otype) ?_ ?_
      · ointro_c hz; exact hz
      · ointro_c; ointro_c hs2
        let Δ2 := ((snd (.bvar 1)).lift =ₒ S (.bvar 0)) :: nat :: Δ
        have htl2 : Thm env Δ2 (ev (covC eqvStep) [pair zero (snd (.bvar 3))] =ₒ zero) := by
          have _h := (htl_eqv.weak (A := nat)).weak (A := (snd (.bvar 1)).lift =ₒ S (.bvar 0))
          onorm_c at _h; exact _h
        have hcov0 := cov_eq bnd_eqvStep (by otype : Tm env Δ2 (pair zero (snd (.bvar 3))))
        have hl0 : Tms env Δ2 [pair zero (snd (.bvar 3)), hist eqvStep (pair zero (snd (.bvar 3)))] := by otype
        have hf0 : Thm env Δ2 (ev (fstC (var 0)) [pair zero (snd (.bvar 3)), hist eqvStep (pair zero (snd (.bvar 3)))] =ₒ zero) := by
          orw_ [ev_fstC hl0, fst_pair]
        have hf1 : Thm env Δ2 (ev (sndC (var 0)) [pair zero (snd (.bvar 3)), hist eqvStep (pair zero (snd (.bvar 3)))] =ₒ S (.bvar 1)) := by
          orw_ [ev_sndC hl0, snd_pair, hs2]
        have hcov0 := otrans hcov0 (ev_ifz_zero (f := eqvStep) rfl hl0 hf0)
        have hcov0 := otrans hcov0 (ev_ifz_succ rfl hl0 (by otype : Tm env Δ2 (.bvar 1)) hf1)
        rw [ev_num] at hcov0
        exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp (otrans (osymm hcov0) htl2)) (by otype)
    refine Thm.conjI (by otype) (by otype) ?_ ?_
    · orw_ [hgp, hdL_cons, hsnd0]
    · orw_ [hgp, hdL_cons, hlev_eq]

/-! ### `flevelConstT` evaluation for the 5 `clEnv` constants -/

theorem ifzT_eqzT_numT_ne {a b : Nat} (hne : a ≠ b) {t f : VExpr}
    (ht : Tm env Γ t) (hf : Tm env Γ f) :
    Thm env Γ (ifzT (eqzT (numT a) (numT b)) t f =ₒ f) :=
  ifzT_eqzT_ne (by otype) (by otype) ht hf (Bimodal.numT_ne hne)

theorem flevelConstT_nat {ls : VExpr} (hls : Tm env Γ ls) :
    Thm env Γ (flevelConstT (numT (encName ``Nat)) ls =ₒ lit 2) := by
  unfold flevelConstT
  exact ifzT_eqzT_eq (by otype) (by otype) (litTy 2) (by otype) (Thm.refl (by otype))

theorem flevelConstT_zero {ls : VExpr} (hls : Tm env Γ ls) :
    Thm env Γ (flevelConstT (numT (encName ``Nat.zero)) ls =ₒ lit 1) := by
  unfold flevelConstT
  orw_ [ifzT_eqzT_numT_ne (a := encName ``Nat.zero) (b := encName ``Nat) (by decide),
        ifzT_eqzT_eq (h := Thm.refl (by otype : Tm env Γ (numT (encName ``Nat.zero))))]

theorem flevelConstT_succ {ls : VExpr} (hls : Tm env Γ ls) :
    Thm env Γ (flevelConstT (numT (encName ``Nat.succ)) ls =ₒ lit 1) := by
  unfold flevelConstT
  orw_ [ifzT_eqzT_numT_ne (a := encName ``Nat.succ) (b := encName ``Nat) (by decide),
        ifzT_eqzT_numT_ne (a := encName ``Nat.succ) (b := encName ``Nat.zero) (by decide),
        ifzT_eqzT_eq (h := Thm.refl (by otype : Tm env Γ (numT (encName ``Nat.succ))))]

theorem flevelConstT_rec {l : VExpr} (hl : Tm env Γ l) :
    Thm env Γ (flevelConstT (numT (encName ``Nat.rec)) (S (pair l zero)) =ₒ sub (levT l) (lit 1)) := by
  unfold flevelConstT
  orw_ [ifzT_eqzT_numT_ne (a := encName ``Nat.rec) (b := encName ``Nat) (by decide),
        ifzT_eqzT_numT_ne (a := encName ``Nat.rec) (b := encName ``Nat.zero) (by decide),
        ifzT_eqzT_numT_ne (a := encName ``Nat.rec) (b := encName ``Nat.succ) (by decide),
        ifzT_eqzT_eq (h := Thm.refl (by otype : Tm env Γ (numT (encName ``Nat.rec)))),
        ifzT_succ, hdL_cons]

theorem flevelConstT_dne {ls : VExpr} (hls : Tm env Γ ls) :
    Thm env Γ (flevelConstT (numT (encName dneName)) ls =ₒ zero) := by
  unfold flevelConstT
  orw_ [ifzT_eqzT_numT_ne (a := encName dneName) (b := encName ``Nat) (by decide),
        ifzT_eqzT_numT_ne (a := encName dneName) (b := encName ``Nat.zero) (by decide),
        ifzT_eqzT_numT_ne (a := encName dneName) (b := encName ``Nat.succ) (by decide),
        ifzT_eqzT_numT_ne (a := encName dneName) (b := encName ``Nat.rec) (by decide)]

/-! ### Closed template evaluation `ev_tmplE_closed` & parametric `recTy`/`iotaZero`/`iotaSucc` -/

theorem ev_tmplE_closed {p : PR} {e : VExpr} {l : List VExpr}
    (hb : bnd (tmplE p e) ≤ 0) (hinst : ∀ ls, e.instL ls = e) :
    Thm env Γ (ev (tmplE p e) l =ₒ numT (encExpr e)) := by
  rw [ev_take 0 hb l]
  simp only [List.take_zero]
  have h := ev_lits (env := env) (Γ := Γ) (tmplE p e) []
  rw [eval_tmplE, hinst] at h
  simp only [List.map_nil] at h
  exact otrans h (osymm (numT_lit (encExpr e)))

/-! ### Symbolic `numT (encExpr _)` decomposition & meta-level evaluation of `sortsOKT`, `flevelT`, `erT` -/

theorem numT_pair (a b : Nat) :
    Thm env Γ (numT (PR.pair a b) =ₒ pair (numT a) (numT b)) := by
  have h1 := numT_lit (env := env) (Γ := Γ) (PR.pair a b)
  have h2 := numT_lit (env := env) (Γ := Γ) a
  have h3 := numT_lit (env := env) (Γ := Γ) b
  have h4 := pair_lit (env := env) (Γ := Γ) a b
  orw_ [h1, h2, h3, h4]

theorem numT_encList_nil {α : Type} (f : α → Nat) :
    Thm env Γ (numT (encList f []) =ₒ zero) := by
  simp only [encList, numT, numC_zero, ev_zero]; exact Thm.refl Obj.zeroTy

theorem numT_encList_cons {α : Type} (f : α → Nat) (a : α) (as : List α) :
    Thm env Γ (numT (encList f (a :: as)) =ₒ S (pair (numT (f a)) (numT (encList f as)))) := by
  simp only [encList]
  have h1 := numT_lit (env := env) (Γ := Γ) (PR.pair (f a) (encList f as) + 1)
  have h2 := numT_lit (env := env) (Γ := Γ) (PR.pair (f a) (encList f as))
  have h3 := numT_pair (env := env) (Γ := Γ) (f a) (encList f as)
  rw [lit_eq_succ] at h1
  orw_ [h1, ← h2, h3]

theorem numT_enc_bvar_mul (i : Nat) :
    Thm env Γ (numT (encExpr (.bvar i)) =ₒ mul (lit 7) (numT i)) := by
  have h := numT_tag (env := env) (Γ := Γ) (k := 7) (by decide) i 0 (by decide)
  change Thm env Γ (numT (7 * i + 0) =ₒ add (mul (lit 7) (numT i)) zero) at h
  exact otrans h (add_zero (by otype : Tm env Γ (mul (lit 7) (numT i))))

theorem numT_enc_bvar (i : Nat) :
    Thm env Γ (numT (encExpr (.bvar i)) =ₒ tagT 7 0 (numT i)) := by
  change Thm env Γ (numT (7 * i + 0) =ₒ tagT 7 0 (numT i))
  exact numT_tag (by decide) i 0 (by decide)

theorem numT_enc_sort (l : VLevel) :
    Thm env Γ (numT (encExpr (.sort l)) =ₒ tagT 7 1 (numT (encLevel l))) :=
  numT_tag (by decide) (encLevel l) 1 (by decide)

theorem numT_enc_const (c : Name) (ls : List VLevel) :
    Thm env Γ (numT (encExpr (.const c ls)) =ₒ
      tagT 7 2 (pair (numT (encName c)) (numT (encList encLevel ls)))) := by
  have h1 := numT_const (env := env) (Γ := Γ) c ls
  have h2 := numT_pair (env := env) (Γ := Γ) (encName c) (encList encLevel ls)
  orw_ [h1, h2]

theorem numT_enc_app (f a : VExpr) :
    Thm env Γ (numT (encExpr (.app f a)) =ₒ
      tagT 7 3 (pair (numT (encExpr f)) (numT (encExpr a)))) := by
  change Thm env Γ (numT (7 * PR.pair (encExpr f) (encExpr a) + 3) =ₒ _)
  have h1 := numT_tag (env := env) (Γ := Γ) (k := 7) (by decide) (PR.pair (encExpr f) (encExpr a)) 3 (by decide)
  have h2 := numT_pair (env := env) (Γ := Γ) (encExpr f) (encExpr a)
  orw_ [h1, h2]

theorem numT_enc_lam (D b : VExpr) :
    Thm env Γ (numT (encExpr (.lam D b)) =ₒ
      tagT 7 4 (pair (numT (encExpr D)) (numT (encExpr b)))) := by
  change Thm env Γ (numT (7 * PR.pair (encExpr D) (encExpr b) + 4) =ₒ _)
  have h1 := numT_tag (env := env) (Γ := Γ) (k := 7) (by decide) (PR.pair (encExpr D) (encExpr b)) 4 (by decide)
  have h2 := numT_pair (env := env) (Γ := Γ) (encExpr D) (encExpr b)
  orw_ [h1, h2]

theorem numT_enc_forallE (D B : VExpr) :
    Thm env Γ (numT (encExpr (.forallE D B)) =ₒ
      tagT 7 5 (pair (numT (encExpr D)) (numT (encExpr B)))) := by
  change Thm env Γ (numT (7 * PR.pair (encExpr D) (encExpr B) + 5) =ₒ _)
  have h1 := numT_tag (env := env) (Γ := Γ) (k := 7) (by decide) (PR.pair (encExpr D) (encExpr B)) 5 (by decide)
  have h2 := numT_pair (env := env) (Γ := Γ) (encExpr D) (encExpr B)
  orw_ [h1, h2]

theorem numT_enc_proj (s : Name) (i : Nat) (e : VExpr) :
    Thm env Γ (numT (encExpr (.proj s i e)) =ₒ
      tagT 7 6 (pair (numT (encName s)) (pair (numT i) (numT (encExpr e))))) := by
  change Thm env Γ (numT (7 * PR.pair (encName s) (PR.pair i (encExpr e)) + 6) =ₒ _)
  have h1 := numT_tag (env := env) (Γ := Γ) (k := 7) (by decide) (PR.pair (encName s) (PR.pair i (encExpr e))) 6 (by decide)
  have h2 := numT_pair (env := env) (Γ := Γ) (encName s) (PR.pair i (encExpr e))
  have h3 := numT_pair (env := env) (Γ := Γ) i (encExpr e)
  orw_ [h1, h2, h3]

theorem numT_enc_El {A : VExpr} (hAc : A.ClosedN 0) (P : VExpr) :
    Thm env Γ (numT (encExpr (Friedman.El A P)) =ₒ ElT (encExpr A) (numT (encExpr P))) := by
  unfold Friedman.El Obj.imp ElT
  rw [VExpr.lift, hAc.liftN_eq (Nat.zero_le _)]
  orw_ [numT_enc_forallE, numT_enc_forallE]

theorem levT_numT_encLevel {l : VLevel} (hw : l.WF 0) :
    Thm env Γ (levT (numT (encLevel l)) =ₒ lit (l.eval [] + 1)) := by
  have h1 := ev_lits (env := env) (Γ := Γ) levC [encLevel l]
  rw [levC_computes] at h1
  simp only [List.getD_cons_zero, List.map_cons, List.map_nil, levNum_enc, ite_eq_left hw] at h1
  orw_ [numT_lit (encLevel l), h1]

theorem le1T_numT_encLevel {l : VLevel} (hw : l.WF 0) (hle : l.eval [] ≤ 1) :
    Thm env Γ (le1T (numT (encLevel l)) =ₒ zero) := by
  have hv := levT_numT_encLevel (env := env) (Γ := Γ) hw
  refine (Thm.iffE2 (by otype) (by otype) (le1T_iff_levT (by otype : Tm env Γ (numT (encLevel l))))).mp ?_
  rcases (by omega : l.eval [] = 0 ∨ l.eval [] = 1) with h0 | h1
  · rw [h0] at hv; exact Thm.disjI1 (by otype) (by otype) hv
  · rw [h1] at hv; exact Thm.disjI2 (by otype) (by otype) hv

theorem le1T_zero : Thm env Γ (le1T zero =ₒ zero) :=
  (Thm.iffE2 (by otype) (by otype) (le1T_iff_levT Obj.zeroTy)).mp
    (Thm.disjI1 (by otype) (by otype) levT_zero)

/-- `sortsOKT` vanishes on `numT (encExpr e)` for any concrete `e` with `Friedman.SortsOK e`. -/
theorem sortsOKT_of_expr : ∀ (e : VExpr), Friedman.SortsOK e →
    Thm env Γ (sortsOKT (numT (encExpr e)) =ₒ zero)
  | .bvar i, _ => by orw_ [numT_enc_bvar_mul i, sortsOKT_bvar0]
  | .sort l, ⟨hw, hle⟩ => by orw_ [numT_enc_sort l, sortsOKT_sort, le1T_numT_encLevel hw hle]
  | .const c ls, _ => by orw_ [numT_enc_const c ls, sortsOKT_const]
  | .app f a, ⟨hf, ha⟩ => by
    orw_ [numT_enc_app f a, sortsOKT_app, sortsOKT_of_expr f hf, sortsOKT_of_expr a ha, add_zero]
  | .lam D b, ⟨hD, hb⟩ => by
    orw_ [numT_enc_lam D b, sortsOKT_lam, sortsOKT_of_expr D hD, sortsOKT_of_expr b hb, add_zero]
  | .forallE D B, ⟨hD, hB⟩ => by
    orw_ [numT_enc_forallE D B, sortsOKT_forallE, sortsOKT_of_expr D hD, sortsOKT_of_expr B hB, add_zero]
  | .proj s i e, he => by
    orw_ [numT_enc_proj s i e, sortsOKT_proj, sortsOKT_of_expr e he]

/-- Helper: prepend a concrete list of literal level numbers onto an object level context `γ`. -/
def consLits : List Nat → VExpr → VExpr
  | [], γ => γ
  | k :: ks, γ => S (pair (lit k) (consLits ks γ))

@[obj_simp] theorem consLits_liftN (ks : List Nat) (γ : VExpr) (n j : Nat) :
    (consLits ks γ).liftN n j = consLits ks (γ.liftN n j) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [consLits, S_liftN_nr, pair_liftN_nr, lit_liftN, ih]

@[obj_simp] theorem consLits_inst (ks : List Nat) (γ x : VExpr) (j : Nat) :
    (consLits ks γ).inst x j = consLits ks (γ.inst x j) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [consLits, S_inst_nr, pair_inst_nr, lit_inst, ih]

theorem consLitsTy {γ : VExpr} (hγ : Tm env Γ γ) : ∀ ks, Tm env Γ (consLits ks γ)
  | [] => hγ
  | _ :: ks => STy (app2Ty (fnTy _) (consLitsTy hγ ks) (by otype))

end LevelHelpers

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine consLitsTy ?_ _) <;> otype))

section LevelHelpers2
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 800000

theorem nthLvlT_consLits {γ : VExpr} (hγ : Tm env Γ γ) :
    ∀ (ks : List Nat) (i : Nat), i < ks.length →
      Thm env Γ (nthLvlT (numT i) (consLits ks γ) =ₒ lit (ks.getD i 0))
  | [], _, hi => nomatch hi
  | k :: ks, 0, _ => by
    simp only [consLits, List.getD_cons_zero]
    have h0 := numT_lit (env := env) (Γ := Γ) 0; rw [lit_zero] at h0
    orw_ [h0, nthLvlT_zero_cons]
  | k :: ks, i + 1, hi => by
    simp only [consLits, List.getD_cons_succ]
    have hlt : i < ks.length := Nat.lt_of_succ_lt_succ hi
    have ih := nthLvlT_consLits hγ ks i hlt
    have hsi : Thm env Γ (numT (i + 1) =ₒ S (numT i)) := by
      have h1 := numT_lit (env := env) (Γ := Γ) (i + 1); rw [lit_eq_succ] at h1
      orw_ [h1, ← numT_lit i]
    orw_ [hsi, nthLvlT_succ_cons, ih]

/-- Constants allowed in `clEnv` with well-formed level arguments. -/
def ConstLevelsWF : VExpr → Prop
  | .bvar _ => True
  | .sort l => l.WF 0
  | .const c ls =>
      c = ``Nat ∨ c = ``Nat.zero ∨ c = ``Nat.succ ∨ c = dneName ∨
      (c = ``Nat.rec ∧ ∃ l, ls = [l] ∧ l.WF 0)
  | .app f a => ConstLevelsWF f ∧ ConstLevelsWF a
  | .lam D b => ConstLevelsWF D ∧ ConstLevelsWF b
  | .forallE D B => ConstLevelsWF D ∧ ConstLevelsWF B
  | .proj _ _ e => ConstLevelsWF e

theorem flevelConstT_of_const {c : Name} {ls : List VLevel}
    (hc : c = ``Nat ∨ c = ``Nat.zero ∨ c = ``Nat.succ ∨ c = dneName ∨
      (c = ``Nat.rec ∧ ∃ l, ls = [l] ∧ l.WF 0)) :
    Thm env Γ (flevelConstT (numT (encName c)) (numT (encList encLevel ls)) =ₒ
      lit (Friedman.flevel [] (.const c ls))) := by
  rcases hc with rfl | rfl | rfl | rfl | ⟨rfl, l, rfl, hlw⟩
  · simpa [Friedman.flevel] using flevelConstT_nat (by otype : Tm env Γ (numT (encList encLevel ls)))
  · simpa [Friedman.flevel] using flevelConstT_zero (by otype : Tm env Γ (numT (encList encLevel ls)))
  · simpa [Friedman.flevel] using flevelConstT_succ (by otype : Tm env Γ (numT (encList encLevel ls)))
  · have h := flevelConstT_dne (env := env) (Γ := Γ) (by otype : Tm env Γ (numT (encList encLevel ls)))
    have hv : Friedman.flevel [] (.const dneName ls) = 0 := by
      simp [Friedman.flevel, dneName]
    rw [hv, lit_zero]; exact h
  · have hv : Friedman.flevel [] (.const ``Nat.rec [l]) = l.eval [] := by
      simp [Friedman.flevel]
    rw [hv]
    orw_ [numT_encList_cons encLevel l [], numT_encList_nil encLevel,
          flevelConstT_rec (by otype : Tm env Γ (numT (encLevel l))),
          levT_numT_encLevel hlw, lit_sub (l.eval [] + 1) 1]
    rw [Nat.add_sub_cancel]; exact Thm.refl (litTy (l.eval []))

/-- `flevelT` agrees with `Friedman.flevel` on any concrete expression closed under `ks`. -/
theorem flevelT_of_expr : ∀ (e : VExpr) (ks : List Nat), e.ClosedN ks.length → ConstLevelsWF e →
    ∀ {γ : VExpr}, Tm env Γ γ →
      Thm env Γ (flevelT (numT (encExpr e)) (consLits ks γ) =ₒ lit (Friedman.flevel ks e))
  | .bvar i, ks, hi, _, γ, hγ => by
    simp only [Friedman.flevel]
    orw_ [numT_enc_bvar_mul i, flevelT_bvar0, nthLvlT_consLits hγ ks i hi]
  | .sort l, ks, _, hlw, γ, hγ => by
    simp only [Friedman.flevel]
    orw_ [numT_enc_sort l, flevelT_sort, levT_numT_encLevel hlw, lit_sub (l.eval [] + 1) 1, add_lit]
    rw [Nat.add_sub_cancel]; orefl
  | .const c ls, ks, _, hc, γ, hγ => by
    have hfl : Friedman.flevel ks (.const c ls) = Friedman.flevel [] (.const c ls) := rfl
    rw [hfl]
    orw_ [numT_enc_const c ls, flevelT_const, flevelConstT_of_const hc]
  | .app f a, ks, ⟨hf, _⟩, ⟨hwf, _⟩, γ, hγ => by
    simp only [Friedman.flevel]
    orw_ [numT_enc_app f a, flevelT_app, flevelT_of_expr f ks hf hwf hγ]
  | .lam D b, ks, ⟨hD, hb⟩, ⟨hwD, hwb⟩, γ, hγ => by
    simp only [Friedman.flevel]
    have ihD := flevelT_of_expr D ks hD hwD hγ
    have ihb := flevelT_of_expr b ((Friedman.flevel ks D - 1) :: ks) hb hwb hγ
    orw_ [numT_enc_lam D b, flevelT_lam, ihD, lit_sub (Friedman.flevel ks D) 1]
    exact ihb
  | .forallE D B, ks, ⟨hD, hB⟩, ⟨hwD, hwB⟩, γ, hγ => by
    simp only [Friedman.flevel]
    have ihD := flevelT_of_expr D ks hD hwD hγ
    have ihB := flevelT_of_expr B ((Friedman.flevel ks D - 1) :: ks) hB hwB hγ
    orw_ [numT_enc_forallE D B, flevelT_forallE, ihD, lit_sub (Friedman.flevel ks D) 1]
    exact ihB
  | .proj s i e, ks, he, hwe, γ, hγ => by
    simp only [Friedman.flevel]
    orw_ [numT_enc_proj s i e, flevelT_proj, flevelT_of_expr e ks he hwe hγ]

/-- `erT (encExpr A)` agrees with `Friedman.er A` on any concrete expression closed under `ks`. -/
theorem erT_of_expr {A : VExpr} (hAc : A.ClosedN 0) :
    ∀ (e : VExpr) (ks : List Nat), e.ClosedN ks.length → ConstLevelsWF e →
    ∀ {γ : VExpr}, Tm env Γ γ →
      Thm env Γ (erT (encExpr A) (numT (encExpr e)) (consLits ks γ) =ₒ numT (encExpr (Friedman.er A ks e)))
  | .bvar i, ks, hi, _, γ, hγ => by
    simp only [Friedman.er]
    have hnth := nthLvlT_consLits hγ ks i hi
    orw_ [numT_enc_bvar_mul i, erT_bvar_mul, hnth]
    rcases Nat.eq_zero_or_pos (ks.getD i 0) with h0 | hp
    · simp only [h0, ↓reduceIte, lit_zero]
      exact ifzT_zero trueITTy (by otype)
    · obtain ⟨m, hm⟩ : ∃ m, ks.getD i 0 = m + 1 := ⟨ks.getD i 0 - 1, by omega⟩
      simp only [hm, Nat.succ_ne_zero, ↓reduceIte]
      rw [lit_eq_succ (j := m)]
      orw_ [ifzT_succ, ← numT_enc_bvar_mul i]
  | .sort l, ks, _, _, γ, hγ => by
    simp only [Friedman.er]
    orw_ [numT_enc_sort l, erT_sort, ← numT_enc_sort l]
  | .const c ls, ks, _, hc, γ, hγ => by
    simp only [Friedman.er]
    have hfl := flevelConstT_of_const (env := env) (Γ := Γ) hc
    have hfl_eq : Friedman.flevel ks (.const c ls) = Friedman.flevel [] (.const c ls) := rfl
    rw [hfl_eq]
    orw_ [numT_enc_const c ls, erT_const, hfl]
    rcases Nat.eq_zero_or_pos (Friedman.flevel [] (.const c ls)) with h0 | hp
    · simp only [h0, ↓reduceIte, lit_zero]
      exact ifzT_zero trueITTy (by otype)
    · obtain ⟨m, hm⟩ : ∃ m, Friedman.flevel [] (.const c ls) = m + 1 := ⟨Friedman.flevel [] (.const c ls) - 1, by omega⟩
      simp only [hm, Nat.succ_ne_zero, ↓reduceIte]
      rw [lit_eq_succ (j := m)]
      orw_ [ifzT_succ, ← numT_enc_const c ls]
  | .app f a, ks, ⟨hf, ha⟩, ⟨hwf, hwa⟩, γ, hγ => by
    simp only [Friedman.er]
    have hfl := flevelT_of_expr f ks hf hwf hγ
    orw_ [numT_enc_app f a, erT_app, hfl]
    rcases Nat.eq_zero_or_pos (Friedman.flevel ks f) with h0 | hp
    · simp only [h0, ↓reduceIte, lit_zero]
      exact ifzT_zero trueITTy (by otype)
    · obtain ⟨m, hm⟩ : ∃ m, Friedman.flevel ks f = m + 1 := ⟨Friedman.flevel ks f - 1, by omega⟩
      simp only [hm, Nat.succ_ne_zero, ↓reduceIte]
      rw [lit_eq_succ (j := m)]
      orw_ [ifzT_succ, erT_of_expr hAc f ks hf hwf hγ, erT_of_expr hAc a ks ha hwa hγ, ← numT_enc_app]
  | .lam D b, ks, ⟨hD, hb⟩, ⟨hwD, hwb⟩, γ, hγ => by
    simp only [Friedman.er]
    have hflD := flevelT_of_expr D ks hD hwD hγ
    have hflb := flevelT_of_expr b ((Friedman.flevel ks D - 1) :: ks) hb hwb hγ
    simp only [consLits] at hflb
    orw_ [numT_enc_lam D b, erT_lam, hflD, lit_sub (Friedman.flevel ks D) 1]
    orw_ [hflb]
    rcases Nat.eq_zero_or_pos (Friedman.flevel ((Friedman.flevel ks D - 1) :: ks) b) with hb0 | hbp
    · simp only [hb0, ↓reduceIte, lit_zero]
      exact ifzT_zero trueITTy (by otype)
    · obtain ⟨mb, hmb⟩ : ∃ m, Friedman.flevel ((Friedman.flevel ks D - 1) :: ks) b = m + 1 :=
        ⟨Friedman.flevel ((Friedman.flevel ks D - 1) :: ks) b - 1, by omega⟩
      simp only [hmb, Nat.succ_ne_zero, ↓reduceIte]
      rw [lit_eq_succ (j := mb)]
      orw_ [ifzT_succ]
      by_cases hDle : Friedman.flevel ks D ≤ 1
      · simp only [hDle, ↓reduceIte]
        have hsub0 : Friedman.flevel ks D - 1 = 0 := by omega
        rw [hsub0, lit_zero]
        have ihb := erT_of_expr hAc b (0 :: ks) hb hwb hγ; simp only [consLits, lit_zero] at ihb
        orw_ [ifzT_zero, ihb]; unfold trueST; orw_ [← numT_enc_lam]
      · simp only [hDle, ↓reduceIte]
        obtain ⟨md, hmd⟩ : ∃ m, Friedman.flevel ks D - 1 = m + 1 := ⟨Friedman.flevel ks D - 1 - 1, by omega⟩
        rw [hmd]
        have ihb := erT_of_expr hAc b ((md + 1) :: ks) hb hwb hγ; simp only [consLits] at ihb
        rw [lit_eq_succ (j := md)] at ihb ⊢
        orw_ [ifzT_succ, erT_of_expr hAc D ks hD hwD hγ, ihb, ← numT_enc_lam]
  | .forallE D B, ks, ⟨hD, hB⟩, ⟨hwD, hwB⟩, γ, hγ => by
    simp only [Friedman.er]
    have hflD := flevelT_of_expr D ks hD hwD hγ
    have hflB := flevelT_of_expr B ((Friedman.flevel ks D - 1) :: ks) hB hwB hγ
    simp only [consLits] at hflB
    orw_ [numT_enc_forallE D B, erT_forallE, hflD, lit_sub (Friedman.flevel ks D) 1]
    orw_ [hflB]
    rcases Nat.eq_zero_or_pos (Friedman.flevel ((Friedman.flevel ks D - 1) :: ks) B) with hB0 | hBp
    · simp only [hB0, ↓reduceIte, lit_zero]
      exact ifzT_zero trueITTy (by otype)
    · obtain ⟨mB, hmB⟩ : ∃ m, Friedman.flevel ((Friedman.flevel ks D - 1) :: ks) B = m + 1 :=
        ⟨Friedman.flevel ((Friedman.flevel ks D - 1) :: ks) B - 1, by omega⟩
      simp only [hmB, Nat.succ_ne_zero, ↓reduceIte]
      rw [lit_eq_succ (j := mB)]
      orw_ [ifzT_succ]
      rw [← lit_eq_succ (j := mB)]
      orw_ [lit_sub (mB + 1) 1]
      rw [Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos mB with rfl | hmBp
      · simp only [↓reduceIte, lit_zero]
        orw_ [ifzT_zero]
        by_cases hDle : Friedman.flevel ks D ≤ 1
        · simp only [hDle, ↓reduceIte]
          have hsub0 : Friedman.flevel ks D - 1 = 0 := by omega
          rw [hsub0, lit_zero]
          have ihB := erT_of_expr hAc B (0 :: ks) hB hwB hγ; simp only [consLits, lit_zero] at ihB
          orw_ [ifzT_zero, erT_of_expr hAc D ks hD hwD hγ, ihB,
                ← numT_enc_El hAc, ← numT_enc_El hAc, ← numT_enc_forallE]
        · simp only [hDle, ↓reduceIte]
          obtain ⟨md, hmd⟩ : ∃ m, Friedman.flevel ks D - 1 = m + 1 := ⟨Friedman.flevel ks D - 1 - 1, by omega⟩
          rw [hmd]
          have ihB := erT_of_expr hAc B ((md + 1) :: ks) hB hwB hγ; simp only [consLits] at ihB
          rw [lit_eq_succ (j := md)] at ihB ⊢
          orw_ [ifzT_succ, erT_of_expr hAc D ks hD hwD hγ, ihB,
                ← numT_enc_El hAc, ← numT_enc_forallE]
      · obtain ⟨mB', rfl⟩ : ∃ k, mB = k + 1 := ⟨mB - 1, by omega⟩
        rw [ite_eq_right (by omega)]
        rw [lit_eq_succ (j := mB')]
        orw_ [ifzT_succ]
        by_cases hDle : Friedman.flevel ks D ≤ 1
        · simp only [hDle, ↓reduceIte]
          have hsub0 : Friedman.flevel ks D - 1 = 0 := by omega
          rw [hsub0, lit_zero]
          have ihB := erT_of_expr hAc B (0 :: ks) hB hwB hγ; simp only [consLits, lit_zero] at ihB
          orw_ [ifzT_zero, ihB]; unfold trueST; orw_ [← numT_enc_forallE]
        · simp only [hDle, ↓reduceIte]
          obtain ⟨md, hmd⟩ : ∃ m, Friedman.flevel ks D - 1 = m + 1 := ⟨Friedman.flevel ks D - 1 - 1, by omega⟩
          rw [hmd]
          have ihB := erT_of_expr hAc B ((md + 1) :: ks) hB hwB hγ; simp only [consLits] at ihB
          rw [lit_eq_succ (j := md)] at ihB ⊢
          orw_ [ifzT_succ, erT_of_expr hAc D ks hD hwD hγ, ihB,
                ← numT_enc_forallE]
  | .proj s i e, ks, he, hwe, γ, hγ => by
    simp only [Friedman.er]
    have hfl := flevelT_of_expr e ks he hwe hγ
    orw_ [numT_enc_proj s i e, erT_proj, hfl]
    rcases Nat.eq_zero_or_pos (Friedman.flevel ks e) with h0 | hp
    · simp only [h0, ↓reduceIte, lit_zero]
      exact ifzT_zero trueITTy (by otype)
    · obtain ⟨m, hm⟩ : ∃ m, Friedman.flevel ks e = m + 1 := ⟨Friedman.flevel ks e - 1, by omega⟩
      simp only [hm, Nat.succ_ne_zero, ↓reduceIte]
      rw [lit_eq_succ (j := m)]
      orw_ [ifzT_succ, erT_of_expr hAc e ks he hwe hγ, ← numT_enc_proj]

end LevelHelpers2

/-! ### Parametric encodings for `recTy`, `iotaZero`, `iotaSucc` -/

def motiveTyT (u : VExpr) : VExpr :=
  tagT 7 5 (pair (numT (encExpr nat)) (tagT 7 1 u))

def recConstT (u : VExpr) : VExpr :=
  tagT 7 2 (pair (numT (encName ``Nat.rec)) (S (pair u zero)))

def recTyT (u : VExpr) : VExpr :=
  tagT 7 5 (pair (motiveTyT u)
    (tagT 7 5 (pair (numT (encExpr zeroTy))
      (tagT 7 5 (pair (numT (encExpr succTy))
        (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))))))

def iotaZeroLhsT (u : VExpr) : VExpr :=
  tagT 7 4 (pair (motiveTyT u)
    (tagT 7 4 (pair (numT (encExpr zeroTy))
      (tagT 7 4 (pair (numT (encExpr succTy))
        (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 2)))))
          (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))) (numT (encExpr Incomplete.zero)))))))))

def iotaZeroRhsT (u : VExpr) : VExpr :=
  tagT 7 4 (pair (motiveTyT u)
    (tagT 7 4 (pair (numT (encExpr zeroTy))
      (tagT 7 4 (pair (numT (encExpr succTy)) (numT (encExpr (.bvar 1))))))))

def iotaZeroTyT (u : VExpr) : VExpr :=
  tagT 7 5 (pair (motiveTyT u)
    (tagT 7 5 (pair (numT (encExpr zeroTy))
      (tagT 7 5 (pair (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))))))

def iotaSuccLhsT (u : VExpr) : VExpr :=
  tagT 7 4 (pair (motiveTyT u)
    (tagT 7 4 (pair (numT (encExpr zeroTy))
      (tagT 7 4 (pair (numT (encExpr succTy))
        (tagT 7 4 (pair (numT (encExpr nat))
          (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3)))))
            (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.app Incomplete.succ (.bvar 0)))))))))))))

def iotaSuccRhsT (u : VExpr) : VExpr :=
  tagT 7 4 (pair (motiveTyT u)
    (tagT 7 4 (pair (numT (encExpr zeroTy))
      (tagT 7 4 (pair (numT (encExpr succTy))
        (tagT 7 4 (pair (numT (encExpr nat))
          (tagT 7 3 (pair (numT (encExpr (.app (.bvar 1) (.bvar 0))))
            (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3)))))
              (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))))))))))))

def iotaSuccTyT (u : VExpr) : VExpr :=
  tagT 7 5 (pair (motiveTyT u)
    (tagT 7 5 (pair (numT (encExpr zeroTy))
      (tagT 7 5 (pair (numT (encExpr succTy))
        (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))))))))

@[obj_simp] theorem motiveTyT_liftN {u : VExpr} {n k : Nat} : (motiveTyT u).liftN n k = motiveTyT (u.liftN n k) := by simp only [motiveTyT, obj_simp]
@[obj_simp] theorem motiveTyT_inst {u x : VExpr} {k : Nat} : (motiveTyT u).inst x k = motiveTyT (u.inst x k) := by simp only [motiveTyT, obj_simp]
@[obj_simp] theorem recConstT_liftN {u : VExpr} {n k : Nat} : (recConstT u).liftN n k = recConstT (u.liftN n k) := by simp only [recConstT, obj_simp]
@[obj_simp] theorem recConstT_inst {u x : VExpr} {k : Nat} : (recConstT u).inst x k = recConstT (u.inst x k) := by simp only [recConstT, obj_simp]
@[obj_simp] theorem recTyT_liftN {u : VExpr} {n k : Nat} : (recTyT u).liftN n k = recTyT (u.liftN n k) := by simp only [recTyT, motiveTyT_liftN, obj_simp]
@[obj_simp] theorem recTyT_inst {u x : VExpr} {k : Nat} : (recTyT u).inst x k = recTyT (u.inst x k) := by simp only [recTyT, motiveTyT_inst, obj_simp]
@[obj_simp] theorem iotaZeroLhsT_liftN {u : VExpr} {n k : Nat} : (iotaZeroLhsT u).liftN n k = iotaZeroLhsT (u.liftN n k) := by simp only [iotaZeroLhsT, motiveTyT_liftN, recConstT_liftN, obj_simp]
@[obj_simp] theorem iotaZeroLhsT_inst {u x : VExpr} {k : Nat} : (iotaZeroLhsT u).inst x k = iotaZeroLhsT (u.inst x k) := by simp only [iotaZeroLhsT, motiveTyT_inst, recConstT_inst, obj_simp]
@[obj_simp] theorem iotaZeroRhsT_liftN {u : VExpr} {n k : Nat} : (iotaZeroRhsT u).liftN n k = iotaZeroRhsT (u.liftN n k) := by simp only [iotaZeroRhsT, motiveTyT_liftN, obj_simp]
@[obj_simp] theorem iotaZeroRhsT_inst {u x : VExpr} {k : Nat} : (iotaZeroRhsT u).inst x k = iotaZeroRhsT (u.inst x k) := by simp only [iotaZeroRhsT, motiveTyT_inst, obj_simp]
@[obj_simp] theorem iotaZeroTyT_liftN {u : VExpr} {n k : Nat} : (iotaZeroTyT u).liftN n k = iotaZeroTyT (u.liftN n k) := by simp only [iotaZeroTyT, motiveTyT_liftN, obj_simp]
@[obj_simp] theorem iotaZeroTyT_inst {u x : VExpr} {k : Nat} : (iotaZeroTyT u).inst x k = iotaZeroTyT (u.inst x k) := by simp only [iotaZeroTyT, motiveTyT_inst, obj_simp]
@[obj_simp] theorem iotaSuccLhsT_liftN {u : VExpr} {n k : Nat} : (iotaSuccLhsT u).liftN n k = iotaSuccLhsT (u.liftN n k) := by simp only [iotaSuccLhsT, motiveTyT_liftN, recConstT_liftN, obj_simp]
@[obj_simp] theorem iotaSuccLhsT_inst {u x : VExpr} {k : Nat} : (iotaSuccLhsT u).inst x k = iotaSuccLhsT (u.inst x k) := by simp only [iotaSuccLhsT, motiveTyT_inst, recConstT_inst, obj_simp]
@[obj_simp] theorem iotaSuccRhsT_liftN {u : VExpr} {n k : Nat} : (iotaSuccRhsT u).liftN n k = iotaSuccRhsT (u.liftN n k) := by simp only [iotaSuccRhsT, motiveTyT_liftN, recConstT_liftN, obj_simp]
@[obj_simp] theorem iotaSuccRhsT_inst {u x : VExpr} {k : Nat} : (iotaSuccRhsT u).inst x k = iotaSuccRhsT (u.inst x k) := by simp only [iotaSuccRhsT, motiveTyT_inst, recConstT_inst, obj_simp]
@[obj_simp] theorem iotaSuccTyT_liftN {u : VExpr} {n k : Nat} : (iotaSuccTyT u).liftN n k = iotaSuccTyT (u.liftN n k) := by simp only [iotaSuccTyT, motiveTyT_liftN, obj_simp]
@[obj_simp] theorem iotaSuccTyT_inst {u x : VExpr} {k : Nat} : (iotaSuccTyT u).inst x k = iotaSuccTyT (u.inst x k) := by simp only [iotaSuccTyT, motiveTyT_inst, obj_simp]

section ParametricTemplatesTy
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem motiveTyT_ty {u : VExpr} (hu : Tm env Γ u) : Tm env Γ (motiveTyT u) := by unfold motiveTyT; otype
theorem recConstT_ty {u : VExpr} (hu : Tm env Γ u) : Tm env Γ (recConstT u) := by unfold recConstT; otype
theorem recTyT_ty {u : VExpr} (hu : Tm env Γ u) : Tm env Γ (recTyT u) := by unfold recTyT motiveTyT; otype
theorem iotaZeroLhsT_ty {u : VExpr} (hu : Tm env Γ u) : Tm env Γ (iotaZeroLhsT u) := by unfold iotaZeroLhsT motiveTyT recConstT; otype
theorem iotaZeroRhsT_ty {u : VExpr} (hu : Tm env Γ u) : Tm env Γ (iotaZeroRhsT u) := by unfold iotaZeroRhsT motiveTyT; otype
theorem iotaZeroTyT_ty {u : VExpr} (hu : Tm env Γ u) : Tm env Γ (iotaZeroTyT u) := by unfold iotaZeroTyT motiveTyT; otype
theorem iotaSuccLhsT_ty {u : VExpr} (hu : Tm env Γ u) : Tm env Γ (iotaSuccLhsT u) := by unfold iotaSuccLhsT motiveTyT recConstT; otype
theorem iotaSuccRhsT_ty {u : VExpr} (hu : Tm env Γ u) : Tm env Γ (iotaSuccRhsT u) := by unfold iotaSuccRhsT motiveTyT recConstT; otype
theorem iotaSuccTyT_ty {u : VExpr} (hu : Tm env Γ u) : Tm env Γ (iotaSuccTyT u) := by unfold iotaSuccTyT motiveTyT; otype

end ParametricTemplatesTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine motiveTyT_ty ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine recConstT_ty ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine recTyT_ty ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine iotaZeroLhsT_ty ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine iotaZeroRhsT_ty ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine iotaZeroTyT_ty ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine iotaSuccLhsT_ty ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine iotaSuccRhsT_ty ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine iotaSuccTyT_ty ?_) <;> otype))

section ParametricTemplates
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

theorem ev_tmplE_motiveTy {L : PR} {l : List VExpr} {u : VExpr}
    (hl : Tms env Γ l) (hu : Tm env Γ u) (hL : Thm env Γ (ev L l =ₒ S (pair u zero))) :
    Thm env Γ (ev (tmplE L motiveTy) l =ₒ motiveTyT u) := by
  unfold motiveTy motiveTyT
  rw [tmplE, tmplE, tmplL]
  have hnat : Thm env Γ (ev (tmplE L nat) l =ₒ numT (encExpr nat)) :=
    ev_tmplE_closed (by unfold nat; simp only [tmplE, tmplLs]; obnd) (fun _ => rfl)
  have h0 := numT_lit (env := env) (Γ := Γ) 0; rw [lit_zero] at h0
  orw_ [ev_tagC hl, ev_cpair hl, hnat, ev_tagC hl, ev_nthC hl, hL]
  simp only [ev_numC_ctx]; orw_ [h0, nth_zero]

theorem ev_tmplE_recC {L : PR} {l : List VExpr} {u : VExpr}
    (hl : Tms env Γ l) (hu : Tm env Γ u) (hL : Thm env Γ (ev L l =ₒ S (pair u zero))) :
    Thm env Γ (ev (tmplE L recC) l =ₒ recConstT u) := by
  unfold recC recConstT
  simp only [tmplE, tmplLs, tmplL]
  have h0 := numT_lit (env := env) (Γ := Γ) 0; rw [lit_zero] at h0
  orw_ [ev_tagC hl, ev_cpair hl, ev_cpair hl, ev_nthC hl, hL]
  simp only [ev_numC_ctx]; orw_ [h0, nth_zero]

private theorem tmplE_app_step {L : PR} {l : List VExpr} {f a fv av : VExpr}
    (hl : Tms env Γ l) (hf : Thm env Γ (ev (tmplE L f) l =ₒ fv))
    (ha : Thm env Γ (ev (tmplE L a) l =ₒ av))
    (hfv : Tm env Γ fv := by otype) (hav : Tm env Γ av := by otype) :
    Thm env Γ (ev (tmplE L (.app f a)) l =ₒ tagT 7 3 (pair fv av)) := by
  rw [tmplE]; orw_ [ev_tagC hl, ev_cpair hl, hf, ha]

private theorem tmplE_lam_step {L : PR} {l : List VExpr} {D b Dv bv : VExpr}
    (hl : Tms env Γ l) (hD : Thm env Γ (ev (tmplE L D) l =ₒ Dv))
    (hb : Thm env Γ (ev (tmplE L b) l =ₒ bv))
    (hDv : Tm env Γ Dv := by otype) (hbv : Tm env Γ bv := by otype) :
    Thm env Γ (ev (tmplE L (.lam D b)) l =ₒ tagT 7 4 (pair Dv bv)) := by
  rw [tmplE]; orw_ [ev_tagC hl, ev_cpair hl, hD, hb]

private theorem tmplE_forallE_step {L : PR} {l : List VExpr} {D B Dv Bv : VExpr}
    (hl : Tms env Γ l) (hD : Thm env Γ (ev (tmplE L D) l =ₒ Dv))
    (hB : Thm env Γ (ev (tmplE L B) l =ₒ Bv))
    (hDv : Tm env Γ Dv := by otype) (hBv : Tm env Γ Bv := by otype) :
    Thm env Γ (ev (tmplE L (.forallE D B)) l =ₒ tagT 7 5 (pair Dv Bv)) := by
  rw [tmplE]; orw_ [ev_tagC hl, ev_cpair hl, hD, hB]

theorem ev_tmplE_recTy {L : PR} {l : List VExpr} {u : VExpr}
    (hl : Tms env Γ l) (hu : Tm env Γ u) (hL : Thm env Γ (ev L l =ₒ S (pair u zero))) :
    Thm env Γ (ev (tmplE L recTy) l =ₒ recTyT u) := by
  dsimp only [recTy, recTyT, VExpr.foralls, List.foldr]
  have hm := ev_tmplE_motiveTy hl hu hL
  have hz : Thm env Γ (ev (tmplE L zeroTy) l =ₒ numT (encExpr zeroTy)) :=
    ev_tmplE_closed (by unfold zeroTy Incomplete.zero; simp only [tmplE, tmplLs]; obnd) (fun _ => rfl)
  have hs : Thm env Γ (ev (tmplE L succTy) l =ₒ numT (encExpr succTy)) :=
    ev_tmplE_closed (by unfold succTy nat Incomplete.succ; simp only [tmplE, tmplLs]; obnd) (fun _ => rfl)
  have hn : Thm env Γ (ev (tmplE L nat) l =ₒ numT (encExpr nat)) :=
    ev_tmplE_closed (by unfold nat; simp only [tmplE, tmplLs]; obnd) (fun _ => rfl)
  have ha : Thm env Γ (ev (tmplE L (.app (.bvar 3) (.bvar 0))) l =ₒ numT (encExpr (.app (.bvar 3) (.bvar 0)))) :=
    ev_tmplE_closed (by simp only [tmplE]; obnd) (fun _ => rfl)
  exact tmplE_forallE_step hl hm (tmplE_forallE_step hl hz (tmplE_forallE_step hl hs (tmplE_forallE_step hl hn ha)))

theorem ev_tmplE_iotaZero {L : PR} {l : List VExpr} {u : VExpr}
    (hl : Tms env Γ l) (hu : Tm env Γ u) (hL : Thm env Γ (ev L l =ₒ S (pair u zero))) :
    Thm env Γ (ev (tmplE L iotaZero.lhs) l =ₒ iotaZeroLhsT u) ∧
    Thm env Γ (ev (tmplE L iotaZero.rhs) l =ₒ iotaZeroRhsT u) ∧
    Thm env Γ (ev (tmplE L iotaZero.type) l =ₒ iotaZeroTyT u) := by
  have hm := ev_tmplE_motiveTy hl hu hL
  have hrc := ev_tmplE_recC hl hu hL
  have hz : Thm env Γ (ev (tmplE L zeroTy) l =ₒ numT (encExpr zeroTy)) :=
    ev_tmplE_closed (by unfold zeroTy Incomplete.zero; simp only [tmplE, tmplLs]; obnd) (fun _ => rfl)
  have hs : Thm env Γ (ev (tmplE L succTy) l =ₒ numT (encExpr succTy)) :=
    ev_tmplE_closed (by unfold succTy nat Incomplete.succ; simp only [tmplE, tmplLs]; obnd) (fun _ => rfl)
  have h0 : Thm env Γ (ev (tmplE L Incomplete.zero) l =ₒ numT (encExpr Incomplete.zero)) :=
    ev_tmplE_closed (by unfold Incomplete.zero; simp only [tmplE, tmplLs]; obnd) (fun _ => rfl)
  have hb0 : Thm env Γ (ev (tmplE L (.bvar 0)) l =ₒ numT (encExpr (.bvar 0))) :=
    ev_tmplE_closed (by simp only [tmplE]; obnd) (fun _ => rfl)
  have hb1 : Thm env Γ (ev (tmplE L (.bvar 1)) l =ₒ numT (encExpr (.bvar 1))) :=
    ev_tmplE_closed (by simp only [tmplE]; obnd) (fun _ => rfl)
  have hb2 : Thm env Γ (ev (tmplE L (.bvar 2)) l =ₒ numT (encExpr (.bvar 2))) :=
    ev_tmplE_closed (by simp only [tmplE]; obnd) (fun _ => rfl)
  have ha : Thm env Γ (ev (tmplE L (.app (.bvar 2) Incomplete.zero)) l =ₒ numT (encExpr (.app (.bvar 2) Incomplete.zero))) :=
    ev_tmplE_closed (by unfold Incomplete.zero; simp only [tmplE, tmplLs]; obnd) (fun _ => rfl)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [iotaZero, iotaZeroLhsT, VExpr.lams, VExpr.appN, List.foldr, List.foldl]
    exact tmplE_lam_step hl hm (tmplE_lam_step hl hz (tmplE_lam_step hl hs
      (tmplE_app_step hl (tmplE_app_step hl (tmplE_app_step hl (tmplE_app_step hl hrc hb2) hb1) hb0) h0)))
  · dsimp only [iotaZero, iotaZeroRhsT, VExpr.lams, List.foldr]
    exact tmplE_lam_step hl hm (tmplE_lam_step hl hz (tmplE_lam_step hl hs hb1))
  · dsimp only [iotaZero, iotaZeroTyT, VExpr.foralls, List.foldr]
    exact tmplE_forallE_step hl hm (tmplE_forallE_step hl hz (tmplE_forallE_step hl hs ha))

theorem ev_tmplE_iotaSucc {L : PR} {l : List VExpr} {u : VExpr}
    (hl : Tms env Γ l) (hu : Tm env Γ u) (hL : Thm env Γ (ev L l =ₒ S (pair u zero))) :
    Thm env Γ (ev (tmplE L iotaSucc.lhs) l =ₒ iotaSuccLhsT u) ∧
    Thm env Γ (ev (tmplE L iotaSucc.rhs) l =ₒ iotaSuccRhsT u) ∧
    Thm env Γ (ev (tmplE L iotaSucc.type) l =ₒ iotaSuccTyT u) := by
  have hm := ev_tmplE_motiveTy hl hu hL
  have hrc := ev_tmplE_recC hl hu hL
  have hz : Thm env Γ (ev (tmplE L zeroTy) l =ₒ numT (encExpr zeroTy)) :=
    ev_tmplE_closed (by unfold zeroTy Incomplete.zero; simp only [tmplE, tmplLs]; obnd) (fun _ => rfl)
  have hs : Thm env Γ (ev (tmplE L succTy) l =ₒ numT (encExpr succTy)) :=
    ev_tmplE_closed (by unfold succTy nat Incomplete.succ; simp only [tmplE, tmplLs]; obnd) (fun _ => rfl)
  have hn : Thm env Γ (ev (tmplE L nat) l =ₒ numT (encExpr nat)) :=
    ev_tmplE_closed (by unfold nat; simp only [tmplE, tmplLs]; obnd) (fun _ => rfl)
  have hb0 : Thm env Γ (ev (tmplE L (.bvar 0)) l =ₒ numT (encExpr (.bvar 0))) :=
    ev_tmplE_closed (by simp only [tmplE]; obnd) (fun _ => rfl)
  have hb1 : Thm env Γ (ev (tmplE L (.bvar 1)) l =ₒ numT (encExpr (.bvar 1))) :=
    ev_tmplE_closed (by simp only [tmplE]; obnd) (fun _ => rfl)
  have hb2 : Thm env Γ (ev (tmplE L (.bvar 2)) l =ₒ numT (encExpr (.bvar 2))) :=
    ev_tmplE_closed (by simp only [tmplE]; obnd) (fun _ => rfl)
  have hb3 : Thm env Γ (ev (tmplE L (.bvar 3)) l =ₒ numT (encExpr (.bvar 3))) :=
    ev_tmplE_closed (by simp only [tmplE]; obnd) (fun _ => rfl)
  have hs0 : Thm env Γ (ev (tmplE L (.app Incomplete.succ (.bvar 0))) l =ₒ numT (encExpr (.app Incomplete.succ (.bvar 0)))) :=
    ev_tmplE_closed (by unfold Incomplete.succ; simp only [tmplE, tmplLs]; obnd) (fun _ => rfl)
  have ha10 : Thm env Γ (ev (tmplE L (.app (.bvar 1) (.bvar 0))) l =ₒ numT (encExpr (.app (.bvar 1) (.bvar 0)))) :=
    ev_tmplE_closed (by simp only [tmplE]; obnd) (fun _ => rfl)
  have ha3s : Thm env Γ (ev (tmplE L (.app (.bvar 3) (.app Incomplete.succ (.bvar 0)))) l =ₒ
      numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) :=
    ev_tmplE_closed (by unfold Incomplete.succ; simp only [tmplE, tmplLs]; obnd) (fun _ => rfl)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [iotaSucc, iotaSuccLhsT, VExpr.lams, VExpr.appN, List.foldr, List.foldl]
    exact tmplE_lam_step hl hm (tmplE_lam_step hl hz (tmplE_lam_step hl hs (tmplE_lam_step hl hn
      (tmplE_app_step hl (tmplE_app_step hl (tmplE_app_step hl (tmplE_app_step hl hrc hb3) hb2) hb1) hs0))))
  · dsimp only [iotaSucc, iotaSuccRhsT, VExpr.lams, VExpr.appN, List.foldr, List.foldl]
    exact tmplE_lam_step hl hm (tmplE_lam_step hl hz (tmplE_lam_step hl hs (tmplE_lam_step hl hn
      (tmplE_app_step hl ha10
        (tmplE_app_step hl (tmplE_app_step hl (tmplE_app_step hl (tmplE_app_step hl hrc hb3) hb2) hb1) hb0)))))
  · dsimp only [iotaSucc, iotaSuccTyT, VExpr.foralls, List.foldr]
    exact tmplE_forallE_step hl hm (tmplE_forallE_step hl hz (tmplE_forallE_step hl hs (tmplE_forallE_step hl hn ha3s)))

theorem sortsOKT_motiveTyT {u : VExpr} (hu : Tm env Γ u) (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (sortsOKT (motiveTyT u) =ₒ zero) := by
  unfold motiveTyT
  have hn := sortsOKT_of_expr (env := env) (Γ := Γ) nat (by simp [nat, Friedman.SortsOK])
  orw_ [sortsOKT_forallE, hn, sortsOKT_sort, hle, add_zero]

private theorem sortsOKT_app_z {f a : VExpr}
    (hf : Thm env Γ (sortsOKT f =ₒ zero)) (ha : Thm env Γ (sortsOKT a =ₒ zero))
    (hfT : Tm env Γ f := by otype) (haT : Tm env Γ a := by otype) :
    Thm env Γ (sortsOKT (tagT 7 3 (pair f a)) =ₒ zero) := by
  orw_ [sortsOKT_app, hf, ha, add_zero]

private theorem sortsOKT_lam_z {D b : VExpr}
    (hD : Thm env Γ (sortsOKT D =ₒ zero)) (hb : Thm env Γ (sortsOKT b =ₒ zero))
    (hDT : Tm env Γ D := by otype) (hbT : Tm env Γ b := by otype) :
    Thm env Γ (sortsOKT (tagT 7 4 (pair D b)) =ₒ zero) := by
  orw_ [sortsOKT_lam, hD, hb, add_zero]

private theorem sortsOKT_forallE_z {D B : VExpr}
    (hD : Thm env Γ (sortsOKT D =ₒ zero)) (hB : Thm env Γ (sortsOKT B =ₒ zero))
    (hDT : Tm env Γ D := by otype) (hBT : Tm env Γ B := by otype) :
    Thm env Γ (sortsOKT (tagT 7 5 (pair D B)) =ₒ zero) := by
  orw_ [sortsOKT_forallE, hD, hB, add_zero]

theorem sortsOKT_recTyT {u : VExpr} (hu : Tm env Γ u) (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (sortsOKT (recTyT u) =ₒ zero) := by
  unfold recTyT
  have hm := sortsOKT_motiveTyT hu hle
  have hz := sortsOKT_of_expr (env := env) (Γ := Γ) zeroTy (by simp [zeroTy, Incomplete.zero, Friedman.SortsOK])
  have hs := sortsOKT_of_expr (env := env) (Γ := Γ) succTy (by simp [succTy, nat, Incomplete.succ, Friedman.SortsOK])
  have hn := sortsOKT_of_expr (env := env) (Γ := Γ) nat (by simp [nat, Friedman.SortsOK])
  have ha := sortsOKT_of_expr (env := env) (Γ := Γ) (.app (.bvar 3) (.bvar 0)) (by simp [Friedman.SortsOK])
  exact sortsOKT_forallE_z hm (sortsOKT_forallE_z hz (sortsOKT_forallE_z hs (sortsOKT_forallE_z hn ha)))

theorem sortsOKT_iotaZeroT {u : VExpr} (hu : Tm env Γ u) (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (sortsOKT (iotaZeroLhsT u) =ₒ zero) ∧
    Thm env Γ (sortsOKT (iotaZeroRhsT u) =ₒ zero) ∧
    Thm env Γ (sortsOKT (iotaZeroTyT u) =ₒ zero) := by
  have hm := sortsOKT_motiveTyT hu hle
  have hz := sortsOKT_of_expr (env := env) (Γ := Γ) zeroTy (by simp [zeroTy, Incomplete.zero, Friedman.SortsOK])
  have hs := sortsOKT_of_expr (env := env) (Γ := Γ) succTy (by simp [succTy, nat, Incomplete.succ, Friedman.SortsOK])
  have hrc : Thm env Γ (sortsOKT (recConstT u) =ₒ zero) := sortsOKT_const (by otype) (by otype)
  have h0 := sortsOKT_of_expr (env := env) (Γ := Γ) Incomplete.zero (by simp [Incomplete.zero, Friedman.SortsOK])
  have hb0 := sortsOKT_of_expr (env := env) (Γ := Γ) (.bvar 0) trivial
  have hb1 := sortsOKT_of_expr (env := env) (Γ := Γ) (.bvar 1) trivial
  have hb2 := sortsOKT_of_expr (env := env) (Γ := Γ) (.bvar 2) trivial
  have ha := sortsOKT_of_expr (env := env) (Γ := Γ) (.app (.bvar 2) Incomplete.zero) (by simp [Incomplete.zero, Friedman.SortsOK])
  refine ⟨?_, ?_, ?_⟩
  · unfold iotaZeroLhsT
    exact sortsOKT_lam_z hm (sortsOKT_lam_z hz (sortsOKT_lam_z hs
      (sortsOKT_app_z (sortsOKT_app_z (sortsOKT_app_z (sortsOKT_app_z hrc hb2) hb1) hb0) h0)))
  · unfold iotaZeroRhsT
    exact sortsOKT_lam_z hm (sortsOKT_lam_z hz (sortsOKT_lam_z hs hb1))
  · unfold iotaZeroTyT
    exact sortsOKT_forallE_z hm (sortsOKT_forallE_z hz (sortsOKT_forallE_z hs ha))

theorem sortsOKT_iotaSuccT {u : VExpr} (hu : Tm env Γ u) (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (sortsOKT (iotaSuccLhsT u) =ₒ zero) ∧
    Thm env Γ (sortsOKT (iotaSuccRhsT u) =ₒ zero) ∧
    Thm env Γ (sortsOKT (iotaSuccTyT u) =ₒ zero) := by
  have hm := sortsOKT_motiveTyT hu hle
  have hz := sortsOKT_of_expr (env := env) (Γ := Γ) zeroTy (by simp [zeroTy, Incomplete.zero, Friedman.SortsOK])
  have hs := sortsOKT_of_expr (env := env) (Γ := Γ) succTy (by simp [succTy, nat, Incomplete.succ, Friedman.SortsOK])
  have hn := sortsOKT_of_expr (env := env) (Γ := Γ) nat (by simp [nat, Friedman.SortsOK])
  have hrc : Thm env Γ (sortsOKT (recConstT u) =ₒ zero) := sortsOKT_const (by otype) (by otype)
  have hb0 := sortsOKT_of_expr (env := env) (Γ := Γ) (.bvar 0) trivial
  have hb1 := sortsOKT_of_expr (env := env) (Γ := Γ) (.bvar 1) trivial
  have hb2 := sortsOKT_of_expr (env := env) (Γ := Γ) (.bvar 2) trivial
  have hb3 := sortsOKT_of_expr (env := env) (Γ := Γ) (.bvar 3) trivial
  have hs0 := sortsOKT_of_expr (env := env) (Γ := Γ) (.app Incomplete.succ (.bvar 0)) (by simp [Incomplete.succ, Friedman.SortsOK])
  have ha10 := sortsOKT_of_expr (env := env) (Γ := Γ) (.app (.bvar 1) (.bvar 0)) (by simp [Friedman.SortsOK])
  have ha3s := sortsOKT_of_expr (env := env) (Γ := Γ) (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))) (by simp [Incomplete.succ, Friedman.SortsOK])
  have hrc3 := sortsOKT_app_z (sortsOKT_app_z (sortsOKT_app_z hrc hb3) hb2) hb1
  refine ⟨?_, ?_, ?_⟩
  · unfold iotaSuccLhsT
    exact sortsOKT_lam_z hm (sortsOKT_lam_z hz (sortsOKT_lam_z hs (sortsOKT_lam_z hn (sortsOKT_app_z hrc3 hs0))))
  · unfold iotaSuccRhsT
    exact sortsOKT_lam_z hm (sortsOKT_lam_z hz (sortsOKT_lam_z hs (sortsOKT_lam_z hn
      (sortsOKT_app_z ha10 (sortsOKT_app_z hrc3 hb0)))))
  · unfold iotaSuccTyT
    exact sortsOKT_forallE_z hm (sortsOKT_forallE_z hz (sortsOKT_forallE_z hs (sortsOKT_forallE_z hn ha3s)))

private theorem add_sub1_2_eq_add1 {u : VExpr} (hu : Tm env Γ u) (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (add (sub (levT u) (lit 1)) (lit 2) =ₒ add (levT u) (lit 1)) := by
  have hdisj := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp hle
  refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
    (fun h1 => by onorm_c at h1 ⊢; orw_ [h1, lit_sub 1 1, zero_add, add_lit 1 1])
    (fun h2 => by onorm_c at h2 ⊢; orw_ [h2, lit_sub 2 1, add_lit 1 2, add_lit 2 1])

private theorem sub_add_one {x : VExpr} (hx : Tm env Γ x) :
    Thm env Γ (sub (add x (lit 1)) (lit 1) =ₒ x) := by
  orw_ [add_lit_one hx, sub_one_succ hx]

theorem flevelT_motiveTyT {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (flevelT (motiveTyT u) γ =ₒ add (levT u) (lit 1)) := by
  unfold motiveTyT
  orw_ [flevelT_forallE, flevelT_sort, add_sub1_2_eq_add1 hu hle]

private theorem flevelT_app_step {f a γ r : VExpr}
    (hf : Thm env Γ (flevelT f γ =ₒ r))
    (hfT : Tm env Γ f := by otype) (haT : Tm env Γ a := by otype)
    (hγT : Tm env Γ γ := by otype) (hrT : Tm env Γ r := by otype) :
    Thm env Γ (flevelT (tagT 7 3 (pair f a)) γ =ₒ r) := by
  orw_ [flevelT_app, hf]

private theorem flevelT_lam_step {D b γ k r : VExpr}
    (hk : Thm env Γ (sub (flevelT D γ) (lit 1) =ₒ k))
    (hb : Thm env Γ (flevelT b (S (pair k γ)) =ₒ r))
    (hDT : Tm env Γ D := by otype) (hbT : Tm env Γ b := by otype)
    (hγT : Tm env Γ γ := by otype) (hkT : Tm env Γ k := by otype) (hrT : Tm env Γ r := by otype) :
    Thm env Γ (flevelT (tagT 7 4 (pair D b)) γ =ₒ r) := by
  orw_ [flevelT_lam, hk, hb]

private theorem flevelT_forallE_step {D B γ k r : VExpr}
    (hk : Thm env Γ (sub (flevelT D γ) (lit 1) =ₒ k))
    (hB : Thm env Γ (flevelT B (S (pair k γ)) =ₒ r))
    (hDT : Tm env Γ D := by otype) (hBT : Tm env Γ B := by otype)
    (hγT : Tm env Γ γ := by otype) (hkT : Tm env Γ k := by otype) (hrT : Tm env Γ r := by otype) :
    Thm env Γ (flevelT (tagT 7 5 (pair D B)) γ =ₒ r) := by
  orw_ [flevelT_forallE, hk, hB]

theorem flevelT_recTyT {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (flevelT (recTyT u) γ =ₒ levT u) := by
  unfold recTyT
  have hm : Thm env Γ (sub (flevelT (motiveTyT u) γ) (lit 1) =ₒ levT u) := by
    orw_ [flevelT_motiveTyT hu hγ hle, sub_add_one]
  have hleaf : ∀ {k1 k2 k3 : VExpr}, Tm env Γ k1 → Tm env Γ k2 → Tm env Γ k3 →
      Thm env Γ (flevelT (numT (encExpr (.app (.bvar 3) (.bvar 0))))
        (S (pair k3 (S (pair k2 (S (pair k1 (S (pair (levT u) γ)))))))) =ₒ levT u) := by
    intro k1 k2 k3 hk1 hk2 hk3
    orw_ [numT_enc_app (.bvar 3) (.bvar 0), flevelT_app, numT_enc_bvar_mul 3, flevelT_bvar0, numT_lit 3]
    rw [show lit 3 = S (lit 2) from rfl, show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]
    orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons]
  exact flevelT_forallE_step hm
    (flevelT_forallE_step (Thm.refl (by otype))
      (flevelT_forallE_step (Thm.refl (by otype))
        (flevelT_forallE_step (Thm.refl (by otype)) (hleaf (by otype) (by otype) (by otype)))))

theorem flevelT_iotaZeroT {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (flevelT (iotaZeroLhsT u) γ =ₒ sub (levT u) (lit 1)) ∧
    Thm env Γ (flevelT (iotaZeroRhsT u) γ =ₒ sub (levT u) (lit 1)) ∧
    Thm env Γ (flevelT (iotaZeroTyT u) γ =ₒ levT u) := by
  have hm : Thm env Γ (sub (flevelT (motiveTyT u) γ) (lit 1) =ₒ levT u) := by
    orw_ [flevelT_motiveTyT hu hγ hle, sub_add_one]
  have hfl_z : Thm env Γ (sub (flevelT (numT (encExpr zeroTy)) (S (pair (levT u) γ))) (lit 1) =ₒ sub (levT u) (lit 1)) := by
    unfold zeroTy
    have h0 := numT_lit (env := env) (Γ := Γ) 0; rw [lit_zero] at h0
    orw_ [numT_enc_app (.bvar 0) Incomplete.zero, flevelT_app,
          numT_enc_bvar_mul 0, flevelT_bvar0, h0, nthLvlT_zero_cons]
  refine ⟨?_, ?_, ?_⟩
  · unfold iotaZeroLhsT
    have hrc : ∀ {γ' : VExpr}, Tm env Γ γ' → Thm env Γ (flevelT (recConstT u) γ' =ₒ sub (levT u) (lit 1)) := by
      intro γ' hγ'; unfold recConstT; orw_ [flevelT_const, flevelConstT_rec]
    exact flevelT_lam_step hm
      (flevelT_lam_step (Thm.refl (by otype))
        (flevelT_lam_step (Thm.refl (by otype))
          (flevelT_app_step (flevelT_app_step (flevelT_app_step (flevelT_app_step (hrc (by otype))))))))
  · unfold iotaZeroRhsT
    have hb1 : ∀ {k2 : VExpr}, Tm env Γ k2 →
        Thm env Γ (flevelT (numT (encExpr (.bvar 1))) (S (pair k2 (S (pair (sub (levT u) (lit 1)) (S (pair (levT u) γ)))))) =ₒ sub (levT u) (lit 1)) := by
      intro k2 hk2
      orw_ [numT_enc_bvar_mul 1, flevelT_bvar0, numT_lit 1]
      rw [show lit 1 = S zero from rfl]
      orw_ [nthLvlT_succ_cons, nthLvlT_zero_cons]
    exact flevelT_lam_step hm (flevelT_lam_step hfl_z (flevelT_lam_step (Thm.refl (by otype)) (hb1 (by otype))))
  · unfold iotaZeroTyT
    have ha : ∀ {k1 k2 : VExpr}, Tm env Γ k1 → Tm env Γ k2 →
        Thm env Γ (flevelT (numT (encExpr (.app (.bvar 2) Incomplete.zero))) (S (pair k2 (S (pair k1 (S (pair (levT u) γ)))))) =ₒ levT u) := by
      intro k1 k2 hk1 hk2
      orw_ [numT_enc_app (.bvar 2) Incomplete.zero, flevelT_app, numT_enc_bvar_mul 2, flevelT_bvar0, numT_lit 2]
      rw [show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]
      orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons]
    exact flevelT_forallE_step hm (flevelT_forallE_step (Thm.refl (by otype)) (flevelT_forallE_step (Thm.refl (by otype)) (ha (by otype) (by otype))))

theorem flevelT_iotaSuccT {u γ : VExpr} (hu : Tm env Γ u) (hγ : Tm env Γ γ)
    (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (flevelT (iotaSuccLhsT u) γ =ₒ sub (levT u) (lit 1)) ∧
    Thm env Γ (flevelT (iotaSuccRhsT u) γ =ₒ sub (levT u) (lit 1)) ∧
    Thm env Γ (flevelT (iotaSuccTyT u) γ =ₒ levT u) := by
  have hm : Thm env Γ (sub (flevelT (motiveTyT u) γ) (lit 1) =ₒ levT u) := by
    orw_ [flevelT_motiveTyT hu hγ hle, sub_add_one]
  have hfl_z : Thm env Γ (sub (flevelT (numT (encExpr zeroTy)) (S (pair (levT u) γ))) (lit 1) =ₒ sub (levT u) (lit 1)) := by
    unfold zeroTy
    have h0 := numT_lit (env := env) (Γ := Γ) 0; rw [lit_zero] at h0
    orw_ [numT_enc_app (.bvar 0) Incomplete.zero, flevelT_app,
          numT_enc_bvar_mul 0, flevelT_bvar0, h0, nthLvlT_zero_cons]
  have hfl_s : ∀ {k1 : VExpr}, Tm env Γ k1 →
      Thm env Γ (sub (flevelT (numT (encExpr succTy)) (S (pair k1 (S (pair (levT u) γ))))) (lit 1) =ₒ sub (levT u) (lit 1)) := fun {k1} hk1 => by
    unfold succTy
    orw_ [numT_enc_forallE nat _, flevelT_forallE,
          numT_enc_forallE _ _, flevelT_forallE,
          numT_enc_app (.bvar 3) _, flevelT_app,
          numT_enc_bvar_mul 3, flevelT_bvar0, numT_lit 3]
    rw [show lit 3 = S (lit 2) from rfl, show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]
    orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons]
  refine ⟨?_, ?_, ?_⟩
  · unfold iotaSuccLhsT
    have hrc : ∀ {γ' : VExpr}, Tm env Γ γ' → Thm env Γ (flevelT (recConstT u) γ' =ₒ sub (levT u) (lit 1)) := by
      intro γ' hγ'; unfold recConstT; orw_ [flevelT_const, flevelConstT_rec]
    exact flevelT_lam_step hm
      (flevelT_lam_step (Thm.refl (by otype))
        (flevelT_lam_step (Thm.refl (by otype))
          (flevelT_lam_step (Thm.refl (by otype))
            (flevelT_app_step (flevelT_app_step (flevelT_app_step (flevelT_app_step (hrc (by otype)))))))))
  · unfold iotaSuccRhsT
    have ha10 : ∀ {k3 : VExpr}, Tm env Γ k3 →
        Thm env Γ (flevelT (numT (encExpr (.app (.bvar 1) (.bvar 0))))
          (S (pair k3 (S (pair (sub (levT u) (lit 1)) (S (pair (sub (levT u) (lit 1)) (S (pair (levT u) γ)))))))) =ₒ sub (levT u) (lit 1)) := by
      intro k3 hk3
      orw_ [numT_enc_app (.bvar 1) (.bvar 0), flevelT_app, numT_enc_bvar_mul 1, flevelT_bvar0, numT_lit 1]
      rw [show lit 1 = S zero from rfl]
      orw_ [nthLvlT_succ_cons, nthLvlT_zero_cons]
    exact flevelT_lam_step hm
      (flevelT_lam_step hfl_z
        (flevelT_lam_step (hfl_s (by otype))
          (flevelT_lam_step (Thm.refl (by otype)) (flevelT_app_step (ha10 (by otype))))))
  · unfold iotaSuccTyT
    have ha3s : ∀ {k1 k2 k3 : VExpr}, Tm env Γ k1 → Tm env Γ k2 → Tm env Γ k3 →
        Thm env Γ (flevelT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0)))))
          (S (pair k3 (S (pair k2 (S (pair k1 (S (pair (levT u) γ)))))))) =ₒ levT u) := by
      intro k1 k2 k3 hk1 hk2 hk3
      orw_ [numT_enc_app (.bvar 3) _, flevelT_app, numT_enc_bvar_mul 3, flevelT_bvar0, numT_lit 3]
      rw [show lit 3 = S (lit 2) from rfl, show lit 2 = S (lit 1) from rfl, show lit 1 = S zero from rfl]
      orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_succ_cons, nthLvlT_zero_cons]
    exact flevelT_forallE_step hm
      (flevelT_forallE_step (Thm.refl (by otype))
        (flevelT_forallE_step (Thm.refl (by otype))
          (flevelT_forallE_step (Thm.refl (by otype)) (ha3s (by otype) (by otype) (by otype)))))

private theorem ifzT_lit_succ (n : Nat) {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Thm env Γ (ifzT (lit (n + 1)) a b =ₒ b) :=
  ifzT_succ (litTy n) ha hb

theorem erT_motiveTyT_two {A : VExpr} (hAc : A.ClosedN 0) {u γ : VExpr}
    (hu : Tm env Γ u) (hγ : Tm env Γ γ) (h2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (erT (encExpr A) (motiveTyT u) γ =ₒ motiveTyT u) := by
  unfold motiveTyT
  have hflN : Thm env Γ (flevelT (numT (encExpr nat)) γ =ₒ lit 2) :=
    flevelT_of_expr nat [] trivial (.inl rfl) hγ
  have herN : Thm env Γ (erT (encExpr A) (numT (encExpr nat)) γ =ₒ numT (encExpr nat)) :=
    erT_of_expr hAc nat [] trivial (.inl rfl) hγ
  orw_ [erT_forallE, hflN, lit_sub 2 1,
        flevelT_sort, h2, lit_sub 2 1, add_lit 1 2,
        ifzT_lit_succ 2, lit_sub 3 1, ifzT_lit_succ 1, ifzT_lit_succ 0, herN, erT_sort]

private theorem erT_app_id {encA : Nat} {f a γ : VExpr}
    (hfl : Thm env Γ (flevelT f γ =ₒ lit 1))
    (herf : Thm env Γ (erT encA f γ =ₒ f))
    (hera : Thm env Γ (erT encA a γ =ₒ a))
    (hf : Tm env Γ f := by otype) (ha : Tm env Γ a := by otype) (hγ : Tm env Γ γ := by otype) :
    Thm env Γ (erT encA (tagT 7 3 (pair f a)) γ =ₒ tagT 7 3 (pair f a)) := by
  orw_ [erT_app, hfl, ifzT_lit_succ 0, herf, hera]

private theorem erT_lam_id {encA kD : Nat} {D b γ : VExpr}
    (hflD : Thm env Γ (flevelT D γ =ₒ lit (kD + 2)))
    (hflb : Thm env Γ (flevelT b (S (pair (lit (kD + 1)) γ)) =ₒ lit 1))
    (herD : Thm env Γ (erT encA D γ =ₒ D))
    (herb : Thm env Γ (erT encA b (S (pair (lit (kD + 1)) γ)) =ₒ b))
    (hD : Tm env Γ D := by otype) (hb : Tm env Γ b := by otype) (hγ : Tm env Γ γ := by otype) :
    Thm env Γ (erT encA (tagT 7 4 (pair D b)) γ =ₒ tagT 7 4 (pair D b)) := by
  have hsub := lit_sub (env := env) (Γ := Γ) (kD + 2) 1
  rw [show kD + 2 - 1 = kD + 1 by omega] at hsub
  orw_ [erT_lam, hflD, hsub, hflb, ifzT_lit_succ 0, ifzT_lit_succ kD, herD, herb]

private theorem erT_forallE_id {encA kD : Nat} {D B γ : VExpr}
    (hflD : Thm env Γ (flevelT D γ =ₒ lit (kD + 2)))
    (hflB : Thm env Γ (flevelT B (S (pair (lit (kD + 1)) γ)) =ₒ lit 2))
    (herD : Thm env Γ (erT encA D γ =ₒ D))
    (herB : Thm env Γ (erT encA B (S (pair (lit (kD + 1)) γ)) =ₒ B))
    (hD : Tm env Γ D := by otype) (hB : Tm env Γ B := by otype) (hγ : Tm env Γ γ := by otype) :
    Thm env Γ (erT encA (tagT 7 5 (pair D B)) γ =ₒ tagT 7 5 (pair D B)) := by
  have hsub := lit_sub (env := env) (Γ := Γ) (kD + 2) 1
  rw [show kD + 2 - 1 = kD + 1 by omega] at hsub
  orw_ [erT_forallE, hflD, hsub, hflB,
        ifzT_lit_succ 1, lit_sub 2 1, ifzT_lit_succ 0, ifzT_lit_succ kD, herD, herB]

theorem erT_recTyT_two {A : VExpr} (hAc : A.ClosedN 0) {u γ : VExpr}
    (hu : Tm env Γ u) (hγ : Tm env Γ γ) (h2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (erT (encExpr A) (recTyT u) γ =ₒ recTyT u) := by
  unfold recTyT
  have hle : Thm env Γ (le1T u =ₒ zero) :=
    (Thm.iffE2 (by otype) (by otype) (le1T_iff_levT hu)).mp (Thm.disjI2 (by otype) (by otype) h2)
  have hm_fl : Thm env Γ (flevelT (motiveTyT u) γ =ₒ lit 3) := by
    orw_ [flevelT_motiveTyT hu hγ hle, h2, add_lit 2 1]
  have hm_er := erT_motiveTyT_two hAc hu hγ h2
  have hz_fl : Thm env Γ (flevelT (numT (encExpr zeroTy)) (consLits [2] γ) =ₒ lit 2) :=
    flevelT_of_expr zeroTy [2] (by simp [zeroTy, Incomplete.zero, VExpr.ClosedN])
      (by simp [zeroTy, Incomplete.zero, ConstLevelsWF]) hγ
  have hz_er : Thm env Γ (erT (encExpr A) (numT (encExpr zeroTy)) (consLits [2] γ) =ₒ numT (encExpr zeroTy)) :=
    erT_of_expr hAc zeroTy [2] (by simp [zeroTy, Incomplete.zero, VExpr.ClosedN])
      (by simp [zeroTy, Incomplete.zero, ConstLevelsWF]) hγ
  have hs_fl : Thm env Γ (flevelT (numT (encExpr succTy)) (consLits [1, 2] γ) =ₒ lit 2) :=
    flevelT_of_expr succTy [1, 2] (by simp [succTy, nat, Incomplete.succ, VExpr.ClosedN])
      (by simp [succTy, nat, Incomplete.succ, ConstLevelsWF]) hγ
  have hs_er : Thm env Γ (erT (encExpr A) (numT (encExpr succTy)) (consLits [1, 2] γ) =ₒ numT (encExpr succTy)) :=
    erT_of_expr hAc succTy [1, 2] (by simp [succTy, nat, Incomplete.succ, VExpr.ClosedN])
      (by simp [succTy, nat, Incomplete.succ, ConstLevelsWF]) hγ
  have hn_fl : Thm env Γ (flevelT (numT (encExpr nat)) (consLits [1, 1, 2] γ) =ₒ lit 2) :=
    flevelT_of_expr nat [1, 1, 2] trivial (.inl rfl) hγ
  have hn_er : Thm env Γ (erT (encExpr A) (numT (encExpr nat)) (consLits [1, 1, 2] γ) =ₒ numT (encExpr nat)) :=
    erT_of_expr hAc nat [1, 1, 2] trivial (.inl rfl) hγ
  have ha_fl : Thm env Γ (flevelT (numT (encExpr (.app (.bvar 3) (.bvar 0)))) (consLits [1, 1, 1, 2] γ) =ₒ lit 2) :=
    flevelT_of_expr (.app (.bvar 3) (.bvar 0)) [1, 1, 1, 2] (by simp [VExpr.ClosedN]) (by simp [ConstLevelsWF]) hγ
  have ha_er : Thm env Γ (erT (encExpr A) (numT (encExpr (.app (.bvar 3) (.bvar 0)))) (consLits [1, 1, 1, 2] γ) =ₒ
      numT (encExpr (.app (.bvar 3) (.bvar 0)))) :=
    erT_of_expr hAc (.app (.bvar 3) (.bvar 0)) [1, 1, 1, 2] (by simp [VExpr.ClosedN]) (by simp [ConstLevelsWF]) hγ
  simp only [consLits] at hz_fl hz_er hs_fl hs_er hn_fl hn_er ha_fl ha_er
  have hstep3 : Thm env Γ (flevelT (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))) (S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) γ)))))) =ₒ lit 2) := by
    orw_ [flevelT_forallE, hn_fl, lit_sub 2 1, ha_fl]
  have hstep2 : Thm env Γ (flevelT (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))) (S (pair (lit 1) (S (pair (lit 2) γ)))) =ₒ lit 2) := by
    orw_ [flevelT_forallE, hs_fl, lit_sub 2 1, hstep3]
  have hstep1 : Thm env Γ (flevelT (tagT 7 5 (pair (numT (encExpr zeroTy)) (tagT 7 5 (pair (numT (encExpr succTy)) (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0)))))))))) (S (pair (lit 2) γ)) =ₒ lit 2) := by
    orw_ [flevelT_forallE, hz_fl, lit_sub 2 1, hstep2]
  exact erT_forallE_id (kD := 1) hm_fl hstep1 hm_er
    (erT_forallE_id (kD := 0) hz_fl hstep2 hz_er
      (erT_forallE_id (kD := 0) hs_fl hstep3 hs_er
        (erT_forallE_id (kD := 0) hn_fl ha_fl hn_er ha_er)))

theorem erT_iotaZeroT_two {A : VExpr} (hAc : A.ClosedN 0) {u γ : VExpr}
    (hu : Tm env Γ u) (hγ : Tm env Γ γ) (h2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (erT (encExpr A) (iotaZeroLhsT u) γ =ₒ iotaZeroLhsT u) ∧
    Thm env Γ (erT (encExpr A) (iotaZeroRhsT u) γ =ₒ iotaZeroRhsT u) ∧
    Thm env Γ (erT (encExpr A) (iotaZeroTyT u) γ =ₒ iotaZeroTyT u) := by
  have hle : Thm env Γ (le1T u =ₒ zero) :=
    (Thm.iffE2 (by otype) (by otype) (le1T_iff_levT hu)).mp (Thm.disjI2 (by otype) (by otype) h2)
  have hm_fl : Thm env Γ (flevelT (motiveTyT u) γ =ₒ lit 3) := by
    orw_ [flevelT_motiveTyT hu hγ hle, h2, add_lit 2 1]
  have hm_er := erT_motiveTyT_two hAc hu hγ h2
  have hz_fl : Thm env Γ (flevelT (numT (encExpr zeroTy)) (consLits [2] γ) =ₒ lit 2) :=
    flevelT_of_expr zeroTy [2] (by simp [zeroTy, Incomplete.zero, VExpr.ClosedN])
      (by simp [zeroTy, Incomplete.zero, ConstLevelsWF]) hγ
  have hz_er : Thm env Γ (erT (encExpr A) (numT (encExpr zeroTy)) (consLits [2] γ) =ₒ numT (encExpr zeroTy)) :=
    erT_of_expr hAc zeroTy [2] (by simp [zeroTy, Incomplete.zero, VExpr.ClosedN])
      (by simp [zeroTy, Incomplete.zero, ConstLevelsWF]) hγ
  have hs_fl : Thm env Γ (flevelT (numT (encExpr succTy)) (consLits [1, 2] γ) =ₒ lit 2) :=
    flevelT_of_expr succTy [1, 2] (by simp [succTy, nat, Incomplete.succ, VExpr.ClosedN])
      (by simp [succTy, nat, Incomplete.succ, ConstLevelsWF]) hγ
  have hs_er : Thm env Γ (erT (encExpr A) (numT (encExpr succTy)) (consLits [1, 2] γ) =ₒ numT (encExpr succTy)) :=
    erT_of_expr hAc succTy [1, 2] (by simp [succTy, nat, Incomplete.succ, VExpr.ClosedN])
      (by simp [succTy, nat, Incomplete.succ, ConstLevelsWF]) hγ
  have hrc_fl : Thm env Γ (flevelT (recConstT u) (consLits [1, 1, 2] γ) =ₒ lit 1) := by
    unfold recConstT
    orw_ [flevelT_const, flevelConstT_rec, h2, lit_sub 2 1]
  have hrc_er : Thm env Γ (erT (encExpr A) (recConstT u) (consLits [1, 1, 2] γ) =ₒ recConstT u) := by
    unfold recConstT
    orw_ [erT_const, flevelConstT_rec, h2, lit_sub 2 1, ifzT_lit_succ 0]
  have hb2_er : Thm env Γ (erT (encExpr A) (numT (encExpr (.bvar 2))) (consLits [1, 1, 2] γ) =ₒ numT (encExpr (.bvar 2))) :=
    erT_of_expr hAc (.bvar 2) [1, 1, 2] (by simp [VExpr.ClosedN]) trivial hγ
  have hb1_er : Thm env Γ (erT (encExpr A) (numT (encExpr (.bvar 1))) (consLits [1, 1, 2] γ) =ₒ numT (encExpr (.bvar 1))) :=
    erT_of_expr hAc (.bvar 1) [1, 1, 2] (by simp [VExpr.ClosedN]) trivial hγ
  have hb0_er : Thm env Γ (erT (encExpr A) (numT (encExpr (.bvar 0))) (consLits [1, 1, 2] γ) =ₒ numT (encExpr (.bvar 0))) :=
    erT_of_expr hAc (.bvar 0) [1, 1, 2] (by simp [VExpr.ClosedN]) trivial hγ
  have h0_er : Thm env Γ (erT (encExpr A) (numT (encExpr Incomplete.zero)) (consLits [1, 1, 2] γ) =ₒ numT (encExpr Incomplete.zero)) :=
    erT_of_expr hAc Incomplete.zero [1, 1, 2] trivial (by simp [Incomplete.zero, ConstLevelsWF]) hγ
  have hb1_fl : Thm env Γ (flevelT (numT (encExpr (.bvar 1))) (consLits [1, 1, 2] γ) =ₒ lit 1) :=
    flevelT_of_expr (.bvar 1) [1, 1, 2] (by simp [VExpr.ClosedN]) trivial hγ
  have ha_fl : Thm env Γ (flevelT (numT (encExpr (.app (.bvar 2) Incomplete.zero))) (consLits [1, 1, 2] γ) =ₒ lit 2) :=
    flevelT_of_expr (.app (.bvar 2) Incomplete.zero) [1, 1, 2] (by simp [Incomplete.zero, VExpr.ClosedN])
      (by simp [Incomplete.zero, ConstLevelsWF]) hγ
  have ha_er : Thm env Γ (erT (encExpr A) (numT (encExpr (.app (.bvar 2) Incomplete.zero))) (consLits [1, 1, 2] γ) =ₒ
      numT (encExpr (.app (.bvar 2) Incomplete.zero))) :=
    erT_of_expr hAc (.app (.bvar 2) Incomplete.zero) [1, 1, 2] (by simp [Incomplete.zero, VExpr.ClosedN])
      (by simp [Incomplete.zero, ConstLevelsWF]) hγ
  simp only [consLits] at hz_fl hz_er hs_fl hs_er hrc_fl hrc_er hb2_er hb1_er hb0_er h0_er hb1_fl ha_fl ha_er
  refine ⟨?_, ?_, ?_⟩
  · unfold iotaZeroLhsT
    let γ3 := S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) γ)))))
    let t4 := tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))) (numT (encExpr Incomplete.zero)))
    let t3 := tagT 7 4 (pair (numT (encExpr succTy)) t4)
    let t2 := tagT 7 4 (pair (numT (encExpr zeroTy)) t3)
    have ha1_fl : Thm env Γ (flevelT (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 2))))) γ3 =ₒ lit 1) := by
      orw_ [flevelT_app, hrc_fl]
    have ha2_fl : Thm env Γ (flevelT (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) γ3 =ₒ lit 1) := by
      orw_ [flevelT_app, ha1_fl]
    have ha3_fl : Thm env Γ (flevelT (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))) γ3 =ₒ lit 1) := by
      orw_ [flevelT_app, ha2_fl]
    have hf4 : Thm env Γ (flevelT t4 γ3 =ₒ lit 1) := by
      orw_ [flevelT_app, ha3_fl]
    have hf3 : Thm env Γ (flevelT t3 (S (pair (lit 1) (S (pair (lit 2) γ)))) =ₒ lit 1) := by
      orw_ [flevelT_lam, hs_fl, lit_sub 2 1, hf4]
    have hf2 : Thm env Γ (flevelT t2 (S (pair (lit 2) γ)) =ₒ lit 1) := by
      orw_ [flevelT_lam, hz_fl, lit_sub 2 1, hf3]
    have he1 := erT_app_id hrc_fl hrc_er hb2_er
    have he2 := erT_app_id ha1_fl he1 hb1_er
    have he3 := erT_app_id ha2_fl he2 hb0_er
    have he4 := erT_app_id ha3_fl he3 h0_er
    exact erT_lam_id (kD := 1) hm_fl hf2 hm_er
      (erT_lam_id (kD := 0) hz_fl hf3 hz_er
        (erT_lam_id (kD := 0) hs_fl hf4 hs_er he4))
  · unfold iotaZeroRhsT
    let t3 := tagT 7 4 (pair (numT (encExpr succTy)) (numT (encExpr (.bvar 1))))
    let t2 := tagT 7 4 (pair (numT (encExpr zeroTy)) t3)
    have hf3 : Thm env Γ (flevelT t3 (S (pair (lit 1) (S (pair (lit 2) γ)))) =ₒ lit 1) := by
      orw_ [flevelT_lam, hs_fl, lit_sub 2 1, hb1_fl]
    have hf2 : Thm env Γ (flevelT t2 (S (pair (lit 2) γ)) =ₒ lit 1) := by
      orw_ [flevelT_lam, hz_fl, lit_sub 2 1, hf3]
    exact erT_lam_id (kD := 1) hm_fl hf2 hm_er
      (erT_lam_id (kD := 0) hz_fl hf3 hz_er
        (erT_lam_id (kD := 0) hs_fl hb1_fl hs_er hb1_er))
  · unfold iotaZeroTyT
    let t3 := tagT 7 5 (pair (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))
    let t2 := tagT 7 5 (pair (numT (encExpr zeroTy)) t3)
    have hf3 : Thm env Γ (flevelT t3 (S (pair (lit 1) (S (pair (lit 2) γ)))) =ₒ lit 2) := by
      orw_ [flevelT_forallE, hs_fl, lit_sub 2 1, ha_fl]
    have hf2 : Thm env Γ (flevelT t2 (S (pair (lit 2) γ)) =ₒ lit 2) := by
      orw_ [flevelT_forallE, hz_fl, lit_sub 2 1, hf3]
    exact erT_forallE_id (kD := 1) hm_fl hf2 hm_er
      (erT_forallE_id (kD := 0) hz_fl hf3 hz_er
        (erT_forallE_id (kD := 0) hs_fl ha_fl hs_er ha_er))

theorem erT_iotaSuccT_two {A : VExpr} (hAc : A.ClosedN 0) {u γ : VExpr}
    (hu : Tm env Γ u) (hγ : Tm env Γ γ) (h2 : Thm env Γ (levT u =ₒ lit 2)) :
    Thm env Γ (erT (encExpr A) (iotaSuccLhsT u) γ =ₒ iotaSuccLhsT u) ∧
    Thm env Γ (erT (encExpr A) (iotaSuccRhsT u) γ =ₒ iotaSuccRhsT u) ∧
    Thm env Γ (erT (encExpr A) (iotaSuccTyT u) γ =ₒ iotaSuccTyT u) := by
  have hle : Thm env Γ (le1T u =ₒ zero) :=
    (Thm.iffE2 (by otype) (by otype) (le1T_iff_levT hu)).mp (Thm.disjI2 (by otype) (by otype) h2)
  have hm_fl : Thm env Γ (flevelT (motiveTyT u) γ =ₒ lit 3) := by
    orw_ [flevelT_motiveTyT hu hγ hle, h2, add_lit 2 1]
  have hm_er := erT_motiveTyT_two hAc hu hγ h2
  have hz_fl : Thm env Γ (flevelT (numT (encExpr zeroTy)) (consLits [2] γ) =ₒ lit 2) :=
    flevelT_of_expr zeroTy [2] (by simp [zeroTy, Incomplete.zero, VExpr.ClosedN])
      (by simp [zeroTy, Incomplete.zero, ConstLevelsWF]) hγ
  have hz_er : Thm env Γ (erT (encExpr A) (numT (encExpr zeroTy)) (consLits [2] γ) =ₒ numT (encExpr zeroTy)) :=
    erT_of_expr hAc zeroTy [2] (by simp [zeroTy, Incomplete.zero, VExpr.ClosedN])
      (by simp [zeroTy, Incomplete.zero, ConstLevelsWF]) hγ
  have hs_fl : Thm env Γ (flevelT (numT (encExpr succTy)) (consLits [1, 2] γ) =ₒ lit 2) :=
    flevelT_of_expr succTy [1, 2] (by simp [succTy, nat, Incomplete.succ, VExpr.ClosedN])
      (by simp [succTy, nat, Incomplete.succ, ConstLevelsWF]) hγ
  have hs_er : Thm env Γ (erT (encExpr A) (numT (encExpr succTy)) (consLits [1, 2] γ) =ₒ numT (encExpr succTy)) :=
    erT_of_expr hAc succTy [1, 2] (by simp [succTy, nat, Incomplete.succ, VExpr.ClosedN])
      (by simp [succTy, nat, Incomplete.succ, ConstLevelsWF]) hγ
  have hn_fl : Thm env Γ (flevelT (numT (encExpr nat)) (consLits [1, 1, 2] γ) =ₒ lit 2) :=
    flevelT_of_expr nat [1, 1, 2] trivial (.inl rfl) hγ
  have hn_er : Thm env Γ (erT (encExpr A) (numT (encExpr nat)) (consLits [1, 1, 2] γ) =ₒ numT (encExpr nat)) :=
    erT_of_expr hAc nat [1, 1, 2] trivial (.inl rfl) hγ
  have hrc_fl : Thm env Γ (flevelT (recConstT u) (consLits [1, 1, 1, 2] γ) =ₒ lit 1) := by
    unfold recConstT
    orw_ [flevelT_const, flevelConstT_rec, h2, lit_sub 2 1]
  have hrc_er : Thm env Γ (erT (encExpr A) (recConstT u) (consLits [1, 1, 1, 2] γ) =ₒ recConstT u) := by
    unfold recConstT
    orw_ [erT_const, flevelConstT_rec, h2, lit_sub 2 1, ifzT_lit_succ 0]
  have hb3_er : Thm env Γ (erT (encExpr A) (numT (encExpr (.bvar 3))) (consLits [1, 1, 1, 2] γ) =ₒ numT (encExpr (.bvar 3))) :=
    erT_of_expr hAc (.bvar 3) [1, 1, 1, 2] (by simp [VExpr.ClosedN]) trivial hγ
  have hb2_er : Thm env Γ (erT (encExpr A) (numT (encExpr (.bvar 2))) (consLits [1, 1, 1, 2] γ) =ₒ numT (encExpr (.bvar 2))) :=
    erT_of_expr hAc (.bvar 2) [1, 1, 1, 2] (by simp [VExpr.ClosedN]) trivial hγ
  have hb1_er : Thm env Γ (erT (encExpr A) (numT (encExpr (.bvar 1))) (consLits [1, 1, 1, 2] γ) =ₒ numT (encExpr (.bvar 1))) :=
    erT_of_expr hAc (.bvar 1) [1, 1, 1, 2] (by simp [VExpr.ClosedN]) trivial hγ
  have hb0_er : Thm env Γ (erT (encExpr A) (numT (encExpr (.bvar 0))) (consLits [1, 1, 1, 2] γ) =ₒ numT (encExpr (.bvar 0))) :=
    erT_of_expr hAc (.bvar 0) [1, 1, 1, 2] (by simp [VExpr.ClosedN]) trivial hγ
  have hs0_er : Thm env Γ (erT (encExpr A) (numT (encExpr (.app Incomplete.succ (.bvar 0)))) (consLits [1, 1, 1, 2] γ) =ₒ
      numT (encExpr (.app Incomplete.succ (.bvar 0)))) :=
    erT_of_expr hAc (.app Incomplete.succ (.bvar 0)) [1, 1, 1, 2] (by simp [Incomplete.succ, VExpr.ClosedN])
      (by simp [Incomplete.succ, ConstLevelsWF]) hγ
  have ha10_fl : Thm env Γ (flevelT (numT (encExpr (.app (.bvar 1) (.bvar 0)))) (consLits [1, 1, 1, 2] γ) =ₒ lit 1) :=
    flevelT_of_expr (.app (.bvar 1) (.bvar 0)) [1, 1, 1, 2] (by simp [VExpr.ClosedN]) (by simp [ConstLevelsWF]) hγ
  have ha10_er : Thm env Γ (erT (encExpr A) (numT (encExpr (.app (.bvar 1) (.bvar 0)))) (consLits [1, 1, 1, 2] γ) =ₒ
      numT (encExpr (.app (.bvar 1) (.bvar 0)))) :=
    erT_of_expr hAc (.app (.bvar 1) (.bvar 0)) [1, 1, 1, 2] (by simp [VExpr.ClosedN]) (by simp [ConstLevelsWF]) hγ
  have ha3s_fl : Thm env Γ (flevelT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) (consLits [1, 1, 1, 2] γ) =ₒ lit 2) :=
    flevelT_of_expr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))) [1, 1, 1, 2] (by simp [Incomplete.succ, VExpr.ClosedN])
      (by simp [Incomplete.succ, ConstLevelsWF]) hγ
  have ha3s_er : Thm env Γ (erT (encExpr A) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) (consLits [1, 1, 1, 2] γ) =ₒ
      numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) :=
    erT_of_expr hAc (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))) [1, 1, 1, 2] (by simp [Incomplete.succ, VExpr.ClosedN])
      (by simp [Incomplete.succ, ConstLevelsWF]) hγ
  simp only [consLits] at hz_fl hz_er hs_fl hs_er hn_fl hn_er hrc_fl hrc_er hb3_er hb2_er hb1_er hb0_er hs0_er ha10_fl ha10_er ha3s_fl ha3s_er
  let γ4 := S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) γ)))))))
  have ha1_fl : Thm env Γ (flevelT (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3))))) γ4 =ₒ lit 1) := by
    orw_ [flevelT_app, hrc_fl]
  have ha2_fl : Thm env Γ (flevelT (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3))))) (numT (encExpr (.bvar 2))))) γ4 =ₒ lit 1) := by
    orw_ [flevelT_app, ha1_fl]
  have ha3_fl : Thm env Γ (flevelT (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3))))) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) γ4 =ₒ lit 1) := by
    orw_ [flevelT_app, ha2_fl]
  have he1 := erT_app_id hrc_fl hrc_er hb3_er
  have he2 := erT_app_id ha1_fl he1 hb2_er
  have he3 := erT_app_id ha2_fl he2 hb1_er
  refine ⟨?_, ?_, ?_⟩
  · unfold iotaSuccLhsT
    let t5 := tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3))))) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.app Incomplete.succ (.bvar 0)))))
    let t4 := tagT 7 4 (pair (numT (encExpr nat)) t5)
    let t3 := tagT 7 4 (pair (numT (encExpr succTy)) t4)
    let t2 := tagT 7 4 (pair (numT (encExpr zeroTy)) t3)
    have hf5 : Thm env Γ (flevelT t5 γ4 =ₒ lit 1) := by
      orw_ [flevelT_app, ha3_fl]
    have hf4 : Thm env Γ (flevelT t4 (S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) γ)))))) =ₒ lit 1) := by
      orw_ [flevelT_lam, hn_fl, lit_sub 2 1, hf5]
    have hf3 : Thm env Γ (flevelT t3 (S (pair (lit 1) (S (pair (lit 2) γ)))) =ₒ lit 1) := by
      orw_ [flevelT_lam, hs_fl, lit_sub 2 1, hf4]
    have hf2 : Thm env Γ (flevelT t2 (S (pair (lit 2) γ)) =ₒ lit 1) := by
      orw_ [flevelT_lam, hz_fl, lit_sub 2 1, hf3]
    exact erT_lam_id (kD := 1) hm_fl hf2 hm_er
      (erT_lam_id (kD := 0) hz_fl hf3 hz_er
        (erT_lam_id (kD := 0) hs_fl hf4 hs_er
          (erT_lam_id (kD := 0) hn_fl hf5 hn_er (erT_app_id ha3_fl he3 hs0_er))))
  · unfold iotaSuccRhsT
    let t5 := tagT 7 3 (pair (numT (encExpr (.app (.bvar 1) (.bvar 0))))
        (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (tagT 7 3 (pair (recConstT u) (numT (encExpr (.bvar 3))))) (numT (encExpr (.bvar 2))))) (numT (encExpr (.bvar 1))))) (numT (encExpr (.bvar 0))))))
    let t4 := tagT 7 4 (pair (numT (encExpr nat)) t5)
    let t3 := tagT 7 4 (pair (numT (encExpr succTy)) t4)
    let t2 := tagT 7 4 (pair (numT (encExpr zeroTy)) t3)
    have hf5 : Thm env Γ (flevelT t5 γ4 =ₒ lit 1) := by
      orw_ [flevelT_app, ha10_fl]
    have hf4 : Thm env Γ (flevelT t4 (S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) γ)))))) =ₒ lit 1) := by
      orw_ [flevelT_lam, hn_fl, lit_sub 2 1, hf5]
    have hf3 : Thm env Γ (flevelT t3 (S (pair (lit 1) (S (pair (lit 2) γ)))) =ₒ lit 1) := by
      orw_ [flevelT_lam, hs_fl, lit_sub 2 1, hf4]
    have hf2 : Thm env Γ (flevelT t2 (S (pair (lit 2) γ)) =ₒ lit 1) := by
      orw_ [flevelT_lam, hz_fl, lit_sub 2 1, hf3]
    exact erT_lam_id (kD := 1) hm_fl hf2 hm_er
      (erT_lam_id (kD := 0) hz_fl hf3 hz_er
        (erT_lam_id (kD := 0) hs_fl hf4 hs_er
          (erT_lam_id (kD := 0) hn_fl hf5 hn_er (erT_app_id ha10_fl ha10_er (erT_app_id ha3_fl he3 hb0_er)))))
  · unfold iotaSuccTyT
    let t4 := tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))))
    let t3 := tagT 7 5 (pair (numT (encExpr succTy)) t4)
    let t2 := tagT 7 5 (pair (numT (encExpr zeroTy)) t3)
    have hf4 : Thm env Γ (flevelT t4 (S (pair (lit 1) (S (pair (lit 1) (S (pair (lit 2) γ)))))) =ₒ lit 2) := by
      orw_ [flevelT_forallE, hn_fl, lit_sub 2 1, ha3s_fl]
    have hf3 : Thm env Γ (flevelT t3 (S (pair (lit 1) (S (pair (lit 2) γ)))) =ₒ lit 2) := by
      orw_ [flevelT_forallE, hs_fl, lit_sub 2 1, hf4]
    have hf2 : Thm env Γ (flevelT t2 (S (pair (lit 2) γ)) =ₒ lit 2) := by
      orw_ [flevelT_forallE, hz_fl, lit_sub 2 1, hf3]
    exact erT_forallE_id (kD := 1) hm_fl hf2 hm_er
      (erT_forallE_id (kD := 0) hz_fl hf3 hz_er
        (erT_forallE_id (kD := 0) hs_fl hf4 hs_er
          (erT_forallE_id (kD := 0) hn_fl ha3s_fl hn_er ha3s_er)))

end ParametricTemplates

/-! ### Part 2: `BDeriv` combinators and object-level inhabitance `BInhabT` -/

/-- Object-level inhabitance in `natT` at context `g` and type `T`:
`∃ₒ e, BDeriv natT g.lift e e T.lift`. -/
noncomputable def BInhabT (g T : VExpr) : VExpr :=
  ∃ₒ e, BDeriv natT g.lift e e T.lift

@[obj_simp] theorem BInhabT_liftN {g T : VExpr} {n k : Nat} :
    (BInhabT g T).liftN n k = BInhabT (g.liftN n k) (T.liftN n k) := by
  simp only [BInhabT, ex_liftN, BDeriv_liftN, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem BInhabT_inst {g T x : VExpr} {k : Nat} :
    (BInhabT g T).inst x k = BInhabT (g.inst x k) (T.inst x k) := by
  simp only [BInhabT, ex_inst, BDeriv_inst, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, ite_true]

section BInhabCore
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

theorem BInhabTTy {g T : VExpr} (hg : Tm env Γ g) (hT : Tm env Γ T) :
    env.HasType Γ (BInhabT g T) (.sort .zero) := by
  unfold BInhabT; otype

end BInhabCore

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine BInhabTTy ?_ ?_) <;> otype))

section BDerivCombinators
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

private theorem bcongr {T : Tables} {g g' e1 e1' e2 e2' A A' : VExpr}
    (eg : Thm env Γ (g =ₒ g')) (ee1 : Thm env Γ (e1 =ₒ e1'))
    (ee2 : Thm env Γ (e2 =ₒ e2')) (eA : Thm env Γ (A =ₒ A'))
    (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (hg' : Tm env Γ g' := by otype)
    (he1 : Tm env Γ e1 := by otype) (he1' : Tm env Γ e1' := by otype)
    (he2 : Tm env Γ e2 := by otype) (he2' : Tm env Γ e2' := by otype)
    (hA : Tm env Γ A := by otype) (hA' : Tm env Γ A' := by otype) :
    Thm env Γ (BDeriv T g' e1' e2' A') :=
  BDeriv.congr hg hg' he1 he1' he2 he2' hA hA' eg ee1 ee2 eA h

private theorem bcongr_ctx {T : Tables} {g g' e1 e2 A : VExpr}
    (eg : Thm env Γ (g =ₒ g')) (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (hg' : Tm env Γ g' := by otype)
    (he1 : Tm env Γ e1 := by otype) (he2 : Tm env Γ e2 := by otype)
    (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv T g' e1 e2 A) :=
  BDeriv.congr hg hg' he1 he1 he2 he2 hA hA eg (Thm.refl he1) (Thm.refl he2) (Thm.refl hA) h

private theorem bcongr_ty {T : Tables} {g e1 e2 A A' : VExpr}
    (eA : Thm env Γ (A =ₒ A')) (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (he1 : Tm env Γ e1 := by otype)
    (he2 : Tm env Γ e2 := by otype) (hA : Tm env Γ A := by otype)
    (hA' : Tm env Γ A' := by otype) :
    Thm env Γ (BDeriv T g e1 e2 A') :=
  BDeriv.congr hg hg he1 he1 he2 he2 hA hA' (Thm.refl hg) (Thm.refl he1) (Thm.refl he2) eA h

private theorem bcongr_ctx_ty {T : Tables} {g g' e1 e2 A A' : VExpr}
    (eg : Thm env Γ (g =ₒ g')) (eA : Thm env Γ (A =ₒ A'))
    (h : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (hg' : Tm env Γ g' := by otype)
    (he1 : Tm env Γ e1 := by otype) (he2 : Tm env Γ e2 := by otype)
    (hA : Tm env Γ A := by otype) (hA' : Tm env Γ A' := by otype) :
    Thm env Γ (BDeriv T g' e1 e2 A') :=
  BDeriv.congr hg hg' he1 he1 he2 he2 hA hA' eg (Thm.refl he1) (Thm.refl he2) eA h

private theorem bweak1 {g e1 e2 A D k : VExpr}
    (hD : Tm env Γ D) (hk : Tm env Γ k)
    (hd : Thm env Γ (BDeriv natT g e1 e2 A))
    (hg : Tm env Γ g := by otype) (he1 : Tm env Γ e1 := by otype)
    (he2 : Tm env Γ e2 := by otype) (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv natT (insCtxT D g k) (liftT (lit 1) e1 k) (liftT (lit 1) e2 k) (liftT (lit 1) A k)) :=
  BDeriv.weak1 natT_consts_closed natT_rules_closed hg he1 he2 hA hD hk hd

private theorem bbvar {T : Tables} {g i A : VExpr}
    (hlook : Thm env Γ (lookT g i =ₒ S A))
    (hg : Tm env Γ g := by otype) (hi : Tm env Γ i := by otype) (hA : Tm env Γ A := by otype) :
    Thm env Γ (BDeriv T g (tagT 7 0 i) (tagT 7 0 i) A) :=
  BDeriv.bvar hg hi hA hlook

private theorem bdefeqDF {T : Tables} {g u A B e1 e2 : VExpr}
    (h1 : Thm env Γ (BDeriv T g A B (tagT 7 1 u)))
    (h2 : Thm env Γ (BDeriv T g e1 e2 A))
    (hg : Tm env Γ g := by otype) (hu : Tm env Γ u := by otype)
    (hA : Tm env Γ A := by otype) (hB : Tm env Γ B := by otype)
    (he1 : Tm env Γ e1 := by otype) (he2 : Tm env Γ e2 := by otype) :
    Thm env Γ (BDeriv T g e1 e2 B) :=
  BDeriv.defeqDF hg hu hA hB he1 he2 h1 h2

private theorem bappDF {T : Tables} {g A B f f' a a' : VExpr}
    (h1 : Thm env Γ (BDeriv T g f f' (tagT 7 5 (pair A B))))
    (h2 : Thm env Γ (BDeriv T g a a' A))
    (hg : Tm env Γ g := by otype) (hA : Tm env Γ A := by otype) (hB : Tm env Γ B := by otype)
    (hf : Tm env Γ f := by otype) (hf' : Tm env Γ f' := by otype)
    (ha : Tm env Γ a := by otype) (ha' : Tm env Γ a' := by otype) :
    Thm env Γ (BDeriv T g (tagT 7 3 (pair f a)) (tagT 7 3 (pair f' a')) (instT B a zero)) :=
  BDeriv.appDF hg hA hB hf hf' ha ha' h1 h2

private theorem blamDF {T : Tables} {g u A A' b b' B : VExpr}
    (h1 : Thm env Γ (BDeriv T g A A' (tagT 7 1 u)))
    (h2 : Thm env Γ (BDeriv T (S (pair A g)) b b' B))
    (hg : Tm env Γ g := by otype) (hu : Tm env Γ u := by otype)
    (hA : Tm env Γ A := by otype) (hA' : Tm env Γ A' := by otype)
    (hb : Tm env Γ b := by otype) (hb' : Tm env Γ b' := by otype)
    (hB : Tm env Γ B := by otype) :
    Thm env Γ (BDeriv T g (tagT 7 4 (pair A b)) (tagT 7 4 (pair A' b')) (tagT 7 5 (pair A B))) :=
  BDeriv.lamDF hg hu hA hA' hb hb' hB h1 h2

private theorem bdefeq_trueS_ty_closed : BDefEq natEnv [] trueS trueS (.sort .zero) := by
  have h0 : BDefEq natEnv [.sort .zero] (.bvar 0) (.bvar 0) (.sort .zero) := .bvar .zero
  have h1 : BDefEq natEnv [.bvar 0, .sort .zero] (.bvar 1) (.bvar 1) (.sort .zero) := .bvar (.succ .zero)
  have h2 : BDefEq natEnv [.sort .zero] (.forallE (.bvar 0) (.bvar 1)) (.forallE (.bvar 0) (.bvar 1))
      (.sort (.imax .zero .zero)) := .forallEDF h0 h1 trivial trivial (by decide) (by decide)
  have h3 : BDefEq natEnv [] trueS trueS (.sort (.imax (.succ .zero) (.imax .zero .zero))) :=
    .forallEDF (.sortDF (l := .zero) (l' := .zero) trivial trivial rfl rfl) h2
      trivial ⟨trivial, trivial⟩ (by decide) (by decide)
  have hse : BDefEq natEnv [] (.sort (.imax (.succ .zero) (.imax .zero .zero))) (.sort .zero) (.sort (.succ .zero)) :=
    (BDefEq.sortDF (l := .zero) (l' := .imax (.succ .zero) (.imax .zero .zero))
      trivial ⟨trivial, trivial, trivial⟩ (funext fun _ => rfl) rfl).symm
  exact .defeqDF hse h3

theorem numT_enc_sort0 : Thm env Γ (numT (encExpr (.sort .zero)) =ₒ lit 1) := by
  have hv : encExpr (.sort .zero) = 1 := rfl
  rw [hv]; exact numT_lit 1

theorem BDeriv_trueS_ty {g : VExpr} (hg : Tm env Γ g) :
    Thm env Γ (BDeriv natT g trueST trueST (lit 1)) := by
  have hcl : trueS.ClosedN 0 := by simp [trueS, VExpr.ClosedN]
  have h := BDeriv.of_closed (env := env) (Γ := Γ) hcl hcl (show VExpr.ClosedN (.sort .zero) 0 from trivial) bdefeq_trueS_ty_closed hg
  exact bcongr_ty numT_enc_sort0 h

theorem BDeriv_trueI_ty {g : VExpr} (hg : Tm env Γ g) :
    Thm env Γ (BDeriv natT g trueIT trueIT trueST) :=
  BDeriv_trueI hg

theorem BDeriv_A_ty {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero)) {g : VExpr} (hg : Tm env Γ g) :
    Thm env Γ (BDeriv natT g (numT (encExpr A)) (numT (encExpr A)) (lit 1)) := by
  have hAc : A.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  have h := BDeriv.of_closed (env := env) (Γ := Γ) hAc hAc (show VExpr.ClosedN (.sort .zero) 0 from trivial) hA hg
  exact bcongr_ty numT_enc_sort0 h

theorem BDeriv_sort_zero_of {g P1 P2 l : VExpr}
    (hg : Tm env Γ g) (hP1 : Tm env Γ P1) (hP2 : Tm env Γ P2) (hl : Tm env Γ l)
    (hl1 : Thm env Γ (levT l =ₒ lit 1))
    (h : Thm env Γ (BDeriv natT g P1 P2 (tagT 7 1 l))) :
    Thm env Γ (BDeriv natT g P1 P2 (lit 1)) := by
  have hs := BDeriv.sortDF (T := natT) hg hl Obj.zeroTy hl1 levT_zero
  exact bcongr_ty tag7_1_zero (bdefeqDF hs h)

theorem BDeriv_to_sort_zero {g P1 P2 l : VExpr}
    (hg : Tm env Γ g) (hP1 : Tm env Γ P1) (hP2 : Tm env Γ P2) (hl : Tm env Γ l)
    (hl1 : Thm env Γ (levT l =ₒ lit 1))
    (h : Thm env Γ (BDeriv natT g P1 P2 (lit 1))) :
    Thm env Γ (BDeriv natT g P1 P2 (tagT 7 1 l)) := by
  have hs := BDeriv.sortDF (T := natT) hg Obj.zeroTy hl levT_zero hl1
  exact bdefeqDF hs (bcongr_ty (osymm tag7_1_zero) h)

theorem BDeriv_pi_prop {g D1 D2 B1 B2 u : VExpr}
    (hg : Tm env Γ g) (hD1 : Tm env Γ D1) (hD2 : Tm env Γ D2)
    (hB1 : Tm env Γ B1) (hB2 : Tm env Γ B2) (hu : Tm env Γ u)
    (hlu : Thm env Γ (le1T u =ₒ zero))
    (hD : Thm env Γ (BDeriv natT g D1 D2 (tagT 7 1 u)))
    (hB : Thm env Γ (BDeriv natT (S (pair D1 g)) B1 B2 (lit 1))) :
    Thm env Γ (BDeriv natT g (tagT 7 5 (pair D1 B1)) (tagT 7 5 (pair D2 B2)) (lit 1)) := by
  have hB' := bcongr_ty (osymm tag7_1_zero) hB
  have hf := BDeriv.forallEDF hg hu Obj.zeroTy hD1 hD2 hB1 hB2 hlu le1T_zero hD hB'
  have him : Thm env Γ (levT (tagT 4 3 (pair u zero)) =ₒ lit 1) := by
    orw_ [levT_imax_of_le1 hu Obj.zeroTy hlu le1T_zero, levT_zero]
  exact BDeriv_sort_zero_of hg (by otype) (by otype) (by otype) him hf

theorem BDeriv_ElT_defeq {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {g P1 P2 : VExpr} (hg : Tm env Γ g) (hP1 : Tm env Γ P1) (hP2 : Tm env Γ P2)
    (hP : Thm env Γ (BDeriv natT g P1 P2 (lit 1))) :
    Thm env Γ (BDeriv natT g (ElT (encExpr A) P1) (ElT (encExpr A) P2) (lit 1)) := by
  have hP' := bcongr_ty (osymm tag7_1_zero) hP
  have h1 := BDeriv_pi_prop hg hP1 hP2 (by otype) (by otype) Obj.zeroTy le1T_zero hP'
    (BDeriv_A_ty hA (by otype : Tm env Γ (S (pair P1 g))))
  have h1' := bcongr_ty (osymm tag7_1_zero) h1
  exact BDeriv_pi_prop hg (by otype) (by otype) (by otype) (by otype) Obj.zeroTy le1T_zero h1'
    (BDeriv_A_ty hA (by otype : Tm env Γ (S (pair (tagT 7 5 (pair P1 (numT (encExpr A)))) g))))

theorem BDeriv_ElT_ty {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {g P : VExpr} (hg : Tm env Γ g) (hP : Tm env Γ P)
    (h : Thm env Γ (BDeriv natT g P P (lit 1))) :
    Thm env Γ (BDeriv natT g (ElT (encExpr A) P) (ElT (encExpr A) P) (lit 1)) :=
  BDeriv_ElT_defeq hA hg hP hP h

theorem BInhabT_intro {g e T : VExpr} (hg : Tm env Γ g) (he : Tm env Γ e) (hT : Tm env Γ T)
    (h : Thm env Γ (BDeriv natT g e e T)) : Thm env Γ (BInhabT g T) := by
  unfold BInhabT
  refine Thm.exI (by otype) he ?_
  have _h := h; simp only [VExpr_lift_nr, obj_simp] at _h ⊢; exact _h

theorem BInhabT_congr {g g' T T' : VExpr}
    (hg : Tm env Γ g) (hg' : Tm env Γ g') (hT : Tm env Γ T) (hT' : Tm env Γ T')
    (eg : Thm env Γ (g =ₒ g')) (eT : Thm env Γ (T =ₒ T'))
    (h : Thm env Γ (BInhabT g T)) : Thm env Γ (BInhabT g' T') := by
  orw_ [← eg, ← eT]; exact h

theorem BInhabT_defeq {g u T1 T2 : VExpr}
    (hg : Tm env Γ g) (hu : Tm env Γ u) (hT1 : Tm env Γ T1) (hT2 : Tm env Γ T2)
    (hEq : Thm env Γ (BDeriv natT g T1 T2 (tagT 7 1 u)))
    (h : Thm env Γ (BInhabT g T1)) : Thm env Γ (BInhabT g T2) := by
  unfold BInhabT at h
  refine Thm.exEHT (by otype) (by otype) h fun he hd => ?_
  let hyp := BDeriv natT g.lift (.bvar 0) (.bvar 0) T1.lift
  let Δ2 := hyp :: nat :: Γ
  have wkT2 : ∀ {X : VExpr}, Tm env Γ X → Tm env Δ2 (X.liftN 2 0) := fun hX => by
    simpa only [Δ2, hyp, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := hyp) (weakNat (B := nat) hX)
  have hg2 := wkT2 hg; have hu2 := wkT2 hu; have hT12 := wkT2 hT1; have hT22 := wkT2 hT2
  have hEq2 : Thm env Δ2 (BDeriv natT (g.liftN 2 0) (T1.liftN 2 0) (T2.liftN 2 0) (tagT 7 1 (u.liftN 2 0))) := by
    have _h := (hEq.weak (A := nat)).weak (A := hyp)
    simp only [Δ2, hyp, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hd2 : Thm env Δ2 (BDeriv natT (g.liftN 2 0) (.bvar 1) (.bvar 1) (T1.liftN 2 0)) := by
    have _h := hd; simp only [Δ2, hyp, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hres := bdefeqDF hEq2 hd2
  have hb := BInhabT_intro hg2 (by otype : Tm env Δ2 (.bvar 1)) hT22 hres
  have _h := hb; simp only [Δ2, hyp, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h

theorem BInhabT_weak1 {g D k T : VExpr}
    (hg : Tm env Γ g) (hD : Tm env Γ D) (hk : Tm env Γ k) (hT : Tm env Γ T)
    (h : Thm env Γ (BInhabT g T)) :
    Thm env Γ (BInhabT (insCtxT D g k) (liftT (lit 1) T k)) := by
  unfold BInhabT at h
  refine Thm.exEHT (by otype) (by otype) h fun he hd => ?_
  let hyp := BDeriv natT g.lift (.bvar 0) (.bvar 0) T.lift
  let Δ2 := hyp :: nat :: Γ
  have wkT2 : ∀ {X : VExpr}, Tm env Γ X → Tm env Δ2 (X.liftN 2 0) := fun hX => by
    simpa only [Δ2, hyp, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := hyp) (weakNat (B := nat) hX)
  have hg2 := wkT2 hg; have hD2 := wkT2 hD; have hk2 := wkT2 hk; have hT2 := wkT2 hT
  have hd2 : Thm env Δ2 (BDeriv natT (g.liftN 2 0) (.bvar 1) (.bvar 1) (T.liftN 2 0)) := by
    have _h := hd; simp only [Δ2, hyp, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hw := bweak1 hD2 hk2 hd2
  have hb := BInhabT_intro (by otype) (by otype) (by otype) hw
  have _h := hb; simp only [Δ2, hyp, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h

private theorem liftT_closed0 {e n k : VExpr} (he : e.ClosedN 0) (hn : Tm env Γ n) (hk : Tm env Γ k) :
    Thm env Γ (liftT n (numT (encExpr e)) k =ₒ numT (encExpr e)) :=
  liftT_closed_expr e 0 he hn hk (zero_le hk)

private theorem instT_closed0 {e a k : VExpr} (he : e.ClosedN 0) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (numT (encExpr e)) a k =ₒ numT (encExpr e)) :=
  instT_closed_expr e 0 he ha hk (zero_le hk)

theorem BInhabT_ElT_intro {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {g P : VExpr} (hg : Tm env Γ g) (hP : Tm env Γ P)
    (hPty : Thm env Γ (BDeriv natT g P P (lit 1)))
    (hp : Thm env Γ (BInhabT g P)) : Thm env Γ (BInhabT g (ElT (encExpr A) P)) := by
  have hAc : A.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  unfold BInhabT at hp
  refine Thm.exEHT (by otype) (by otype) hp fun hep hdp => ?_
  let hyp := BDeriv natT g.lift (.bvar 0) (.bvar 0) P.lift
  let Δ2 := hyp :: nat :: Γ
  have wkT2 : ∀ {X : VExpr}, Tm env Γ X → Tm env Δ2 (X.liftN 2 0) := fun hX => by
    simpa only [Δ2, hyp, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := hyp) (weakNat (B := nat) hX)
  have hg2 := wkT2 hg; have hP2 := wkT2 hP
  have hPty2 : Thm env Δ2 (BDeriv natT (g.liftN 2 0) (P.liftN 2 0) (P.liftN 2 0) (lit 1)) := by
    have _h := (hPty.weak (A := nat)).weak (A := hyp)
    simp only [Δ2, hyp, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hdp2 : Thm env Δ2 (BDeriv natT (g.liftN 2 0) (.bvar 1) (.bvar 1) (P.liftN 2 0)) := by
    have _h := hdp; simp only [Δ2, hyp, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  let impPA := tagT 7 5 (pair (P.liftN 2 0) (numT (encExpr A)))
  have hdom : Thm env Δ2 (BDeriv natT (g.liftN 2 0) impPA impPA (tagT 7 1 zero)) := by
    have hP0 := bcongr_ty (osymm tag7_1_zero) hPty2
    have h1 := BDeriv_pi_prop hg2 hP2 hP2 (by otype) (by otype) Obj.zeroTy le1T_zero hP0
      (BDeriv_A_ty hA (by otype : Tm env Δ2 (S (pair (P.liftN 2 0) (g.liftN 2 0)))))
    exact bcongr_ty (osymm tag7_1_zero) h1
  let g1 := S (pair impPA (g.liftN 2 0))
  have hk_lk : Thm env Δ2 (lookT g1 zero =ₒ S (tagT 7 5 (pair (liftT (lit 1) (P.liftN 2 0) zero) (numT (encExpr A))))) := by
    orw_ [lookT_cons_zero, liftT_forallE, liftT_closed0 hAc]
  have hk := bbvar (T := natT) hk_lk
  have hp_w := bweak1 (by otype : Tm env Δ2 impPA) Obj.zeroTy hdp2
  have hp_w' := bcongr_ctx (insCtxT_zero (by otype : Tm env Δ2 impPA) hg2) hp_w
  have happ := bappDF hk hp_w'
  have happ' := bcongr_ty (instT_closed0 hAc (by otype : Tm env Δ2 (liftT (lit 1) (.bvar 1) zero)) Obj.zeroTy) happ
  have hlam := blamDF hdom happ'
  have hb := BInhabT_intro hg2 (by otype) (by otype) hlam
  have _h := hb; simp only [Δ2, hyp, impPA, ElT, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h

theorem BInhabT_ElT_of_A {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {g P : VExpr} (hg : Tm env Γ g) (hP : Tm env Γ P)
    (hPty : Thm env Γ (BDeriv natT g P P (lit 1)))
    (ha : Thm env Γ (BInhabT g (numT (encExpr A)))) : Thm env Γ (BInhabT g (ElT (encExpr A) P)) := by
  have hAc : A.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  unfold BInhabT at ha
  refine Thm.exEHT (by otype) (by otype) ha fun hea hda => ?_
  let hyp := BDeriv natT g.lift (.bvar 0) (.bvar 0) (numT (encExpr A)).lift
  let Δ2 := hyp :: nat :: Γ
  have wkT2 : ∀ {X : VExpr}, Tm env Γ X → Tm env Δ2 (X.liftN 2 0) := fun hX => by
    simpa only [Δ2, hyp, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := hyp) (weakNat (B := nat) hX)
  have hg2 := wkT2 hg; have hP2 := wkT2 hP
  have hPty2 : Thm env Δ2 (BDeriv natT (g.liftN 2 0) (P.liftN 2 0) (P.liftN 2 0) (lit 1)) := by
    have _h := (hPty.weak (A := nat)).weak (A := hyp)
    simp only [Δ2, hyp, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hda2 : Thm env Δ2 (BDeriv natT (g.liftN 2 0) (.bvar 1) (.bvar 1) (numT (encExpr A))) := by
    have _h := hda; simp only [Δ2, hyp, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  let impPA := tagT 7 5 (pair (P.liftN 2 0) (numT (encExpr A)))
  have hdom : Thm env Δ2 (BDeriv natT (g.liftN 2 0) impPA impPA (tagT 7 1 zero)) := by
    have hP0 := bcongr_ty (osymm tag7_1_zero) hPty2
    have h1 := BDeriv_pi_prop hg2 hP2 hP2 (by otype) (by otype) Obj.zeroTy le1T_zero hP0
      (BDeriv_A_ty hA (by otype : Tm env Δ2 (S (pair (P.liftN 2 0) (g.liftN 2 0)))))
    exact bcongr_ty (osymm tag7_1_zero) h1
  have haw := bweak1 (by otype : Tm env Δ2 impPA) Obj.zeroTy hda2
  have haw' := bcongr_ctx_ty (insCtxT_zero (by otype : Tm env Δ2 impPA) hg2) (liftT_closed0 hAc (litTy 1) Obj.zeroTy) haw
  have hlam := blamDF hdom haw'
  have hb := BInhabT_intro hg2 (by otype) (by otype) hlam
  have _h := hb; simp only [Δ2, hyp, impPA, ElT, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h

theorem BInhabT_ElT_elim_A {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {g : VExpr} (hg : Tm env Γ g)
    (h : Thm env Γ (BInhabT g (ElT (encExpr A) (numT (encExpr A))))) :
    Thm env Γ (BInhabT g (numT (encExpr A))) := by
  have hAc : A.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  unfold BInhabT at h
  refine Thm.exEHT (by otype) (by otype) h fun he hd => ?_
  let hyp := BDeriv natT g.lift (.bvar 0) (.bvar 0) (ElT (encExpr A) (numT (encExpr A))).lift
  let Δ2 := hyp :: nat :: Γ
  have hg2 : Tm env Δ2 (g.liftN 2 0) := by
    simpa only [Δ2, hyp, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := hyp) (weakNat (B := nat) hg)
  have hd2 : Thm env Δ2 (BDeriv natT (g.liftN 2 0) (.bvar 1) (.bvar 1) (ElT (encExpr A) (numT (encExpr A)))) := by
    have _h := hd; simp only [Δ2, hyp, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hA0 := bcongr_ty (osymm tag7_1_zero) (BDeriv_A_ty hA hg2)
  have hb0_lk : Thm env Δ2 (lookT (S (pair (numT (encExpr A)) (g.liftN 2 0))) zero =ₒ S (numT (encExpr A))) := by
    orw_ [lookT_cons_zero, liftT_closed0 hAc]
  have hb0 := bbvar (T := natT) hb0_lk
  have hid := blamDF hA0 hb0
  have happ := bappDF hd2 hid
  have happ' := bcongr_ty (instT_closed0 hAc (by otype : Tm env Δ2 (tagT 7 4 (pair (numT (encExpr A)) (tagT 7 0 zero)))) Obj.zeroTy) happ
  have hb := BInhabT_intro hg2 (by otype) (by otype) happ'
  have _h := hb; simp only [Δ2, hyp, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h

theorem BInhabT_ElT_bind {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {g P Q : VExpr} (hg : Tm env Γ g) (hP : Tm env Γ P) (hQ : Tm env Γ Q)
    (hPty : Thm env Γ (BDeriv natT g P P (lit 1)))
    (hQty : Thm env Γ (BDeriv natT g Q Q (lit 1)))
    (hp : Thm env Γ (BInhabT g (ElT (encExpr A) P)))
    (hf : Thm env Γ (BInhabT (S (pair P g)) (ElT (encExpr A) (liftT (lit 1) Q zero)))) :
    Thm env Γ (BInhabT g (ElT (encExpr A) Q)) := by
  have hAc : A.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  unfold BInhabT at hp
  refine Thm.exEHT (by otype) (by otype) hp fun hep hdp => ?_
  let hyp2 := BDeriv natT g.lift (.bvar 0) (.bvar 0) (ElT (encExpr A) P).lift
  let Δ2 := hyp2 :: nat :: Γ
  have wkT2 : ∀ {X : VExpr}, Tm env Γ X → Tm env Δ2 (X.liftN 2 0) := fun hX => by
    simpa only [Δ2, hyp2, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := hyp2) (weakNat (B := nat) hX)
  have hg2 := wkT2 hg; have hP2 := wkT2 hP; have hQ2 := wkT2 hQ
  have hf2 : Thm env Δ2 (BInhabT (S (pair (P.liftN 2 0) (g.liftN 2 0))) (ElT (encExpr A) (liftT (lit 1) (Q.liftN 2 0) zero))) := by
    have _h := (hf.weak (A := nat)).weak (A := hyp2)
    simp only [Δ2, hyp2, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  unfold BInhabT at hf2
  refine Thm.exEHT (by otype) (by otype) hf2 fun hef hdf => ?_
  let hyp4 := BDeriv natT (S (pair (P.liftN 2 0) (g.liftN 2 0))).lift (.bvar 0) (.bvar 0)
      (ElT (encExpr A) (liftT (lit 1) (Q.liftN 2 0) zero)).lift
  let Δ4 := hyp4 :: nat :: Δ2
  have wkT4 : ∀ {X : VExpr}, Tm env Γ X → Tm env Δ4 (X.liftN 4 0) := fun hX => by
    simpa only [Δ4, hyp4, Δ2, hyp2, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := hyp4) (weakNat (B := nat) (wkT2 hX))
  have hg4 := wkT4 hg; have hP4 := wkT4 hP; have hQ4 := wkT4 hQ
  have hPty4 : Thm env Δ4 (BDeriv natT (g.liftN 4 0) (P.liftN 4 0) (P.liftN 4 0) (lit 1)) := by
    have _h := (((hPty.weak (A := nat)).weak (A := hyp2)).weak (A := nat)).weak (A := hyp4)
    simp only [Δ4, hyp4, Δ2, hyp2, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hQty4 : Thm env Δ4 (BDeriv natT (g.liftN 4 0) (Q.liftN 4 0) (Q.liftN 4 0) (lit 1)) := by
    have _h := (((hQty.weak (A := nat)).weak (A := hyp2)).weak (A := nat)).weak (A := hyp4)
    simp only [Δ4, hyp4, Δ2, hyp2, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hdp4 : Thm env Δ4 (BDeriv natT (g.liftN 4 0) (.bvar 3) (.bvar 3) (ElT (encExpr A) (P.liftN 4 0))) := by
    have _h := (hdp.weak (A := nat)).weak (A := hyp4)
    simp only [Δ4, hyp4, Δ2, hyp2, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hdf4 : Thm env Δ4 (BDeriv natT (S (pair (P.liftN 4 0) (g.liftN 4 0))) (.bvar 1) (.bvar 1)
      (ElT (encExpr A) (liftT (lit 1) (Q.liftN 4 0) zero))) := by
    have _h := hdf
    simp only [Δ4, hyp4, Δ2, hyp2, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hbind : ∀ (g4 P4 Q4 : VExpr),
      Tm env Δ4 g4 → Tm env Δ4 P4 → Tm env Δ4 Q4 →
      Thm env Δ4 (BDeriv natT g4 P4 P4 (lit 1)) →
      Thm env Δ4 (BDeriv natT g4 Q4 Q4 (lit 1)) →
      Thm env Δ4 (BDeriv natT g4 (.bvar 3) (.bvar 3) (ElT (encExpr A) P4)) →
      Thm env Δ4 (BDeriv natT (S (pair P4 g4)) (.bvar 1) (.bvar 1) (ElT (encExpr A) (liftT (lit 1) Q4 zero))) →
      Thm env Δ4 (BInhabT g4 (ElT (encExpr A) Q4)) := fun g4 P4 Q4 hg4 hP4 hQ4 hPty4 hQty4 hdp4 hdf4 => by
    -- Step 1: `impQA := Q4 → A` has sort 0 in `g4`:
    let impQA := tagT 7 5 (pair Q4 (numT (encExpr A)))
    have hdomQ : Thm env Δ4 (BDeriv natT g4 impQA impQA (tagT 7 1 zero)) := by
      have hQ0 := bcongr_ty (osymm tag7_1_zero) hQty4
      have h1 := BDeriv_pi_prop hg4 hQ4 hQ4 (by otype) (by otype) Obj.zeroTy le1T_zero hQ0
        (BDeriv_A_ty hA (by otype : Tm env Δ4 (S (pair Q4 g4))))
      exact bcongr_ty (osymm tag7_1_zero) h1
    -- Step 2: context `g1 := impQA :: g4`, weaken `hP4` and `hdp4` into `g1`:
    let g1 := S (pair impQA g4)
    have hP1 : Thm env Δ4 (BDeriv natT g1 (liftT (lit 1) P4 zero) (liftT (lit 1) P4 zero) (tagT 7 1 zero)) := by
      have hP0 := bcongr_ty (osymm tag7_1_zero) hPty4
      have hw' := bweak1 (by otype : Tm env Δ4 impQA) Obj.zeroTy hP0
      exact bcongr_ctx_ty (insCtxT_zero (by otype : Tm env Δ4 impQA) hg4) (liftT_sort (litTy 1) Obj.zeroTy Obj.zeroTy) hw'
    have hep1 : Thm env Δ4 (BDeriv natT g1 (liftT (lit 1) (.bvar 3) zero) (liftT (lit 1) (.bvar 3) zero)
        (ElT (encExpr A) (liftT (lit 1) P4 zero))) := by
      have hw := bweak1 (by otype : Tm env Δ4 impQA) Obj.zeroTy hdp4
      exact bcongr_ctx_ty (insCtxT_zero (by otype : Tm env Δ4 impQA) hg4) (liftT_ElT hAc (litTy 1) hP4 Obj.zeroTy) hw
    -- Step 3: context `g2 := (liftT 1 P4 0) :: impQA :: g4 = insCtxT impQA (P4 :: g4) 1`!
    let g2 := S (pair (liftT (lit 1) P4 zero) g1)
    have hg2_eq : Thm env Δ4 (insCtxT impQA (S (pair P4 g4)) (lit 1) =ₒ g2) := by
      show Thm env Δ4 (insCtxT impQA (S (pair P4 g4)) (S zero) =ₒ g2)
      orw_ [insCtxT_cons_succ, insCtxT_zero]
    have hef2_w := bweak1 (by otype : Tm env Δ4 impQA) (litTy 1) hdf4
    have hQ2_eq : Thm env Δ4 (liftT (lit 1) (ElT (encExpr A) (liftT (lit 1) Q4 zero)) (lit 1) =ₒ
        ElT (encExpr A) (liftT (lit 2) Q4 zero)) := by
      have habs := liftT_liftT_absorb (litTy 1) hQ4 Obj.zeroTy (litTy 1) (zero_le (litTy 1)) (by orw_ [zero_add (litTy 1)]; exact le_refl (litTy 1))
      show Thm env Δ4 (liftT (lit 1) (ElT (encExpr A) (liftT (lit 1) Q4 zero)) (lit 1) =ₒ
        ElT (encExpr A) (liftT (S (lit 1)) Q4 zero))
      orw_ [liftT_ElT hAc, habs]
    have hef2 := bcongr_ctx_ty hg2_eq hQ2_eq hef2_w
    -- `bvar 1` in `g2` has type `liftT 2 impQA 0 = (liftT 2 Q4 0) → A`:
    have hk2_lk : Thm env Δ4 (lookT g2 (lit 1) =ₒ S (tagT 7 5 (pair (liftT (lit 2) Q4 zero) (numT (encExpr A))))) := by
      have hlk0 : Thm env Δ4 (lookT g1 zero =ₒ S (liftT (lit 1) impQA zero)) := lookT_cons_zero (by otype) hg4
      have hlk1 := lookT_cons_succ_succ (by otype : Tm env Δ4 (liftT (lit 1) P4 zero)) (by otype) Obj.zeroTy (by otype) hlk0
      have habs := liftT_liftT_absorb (litTy 1) (by otype : Tm env Δ4 impQA) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
      show Thm env Δ4 (lookT g2 (S zero) =ₒ S (tagT 7 5 (pair (liftT (S (lit 1)) Q4 zero) (numT (encExpr A)))))
      orw_ [hlk1, habs, liftT_forallE, liftT_closed0 hAc]
    have hk2 := bbvar (T := natT) hk2_lk
    have happ2 := bappDF hef2 hk2
    have happ2' := bcongr_ty (instT_closed0 hAc (by otype : Tm env Δ4 (tagT 7 0 (lit 1))) Obj.zeroTy) happ2
    have hlamP := blamDF hP1 happ2'
    have happ1 := bappDF hep1 hlamP
    have happ1' := bcongr_ty (instT_closed0 hAc (by otype) Obj.zeroTy) happ1
    have hlamQ := blamDF hdomQ happ1'
    exact BInhabT_intro hg4 (by otype) (by otype) hlamQ
  have hb := hbind (g.liftN 4 0) (P.liftN 4 0) (Q.liftN 4 0) hg4 hP4 hQ4 hPty4 hQty4 hdp4 hdf4
  have _h := hb; simp only [Δ4, hyp4, Δ2, hyp2, ElT, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h

theorem BInhabT_ElT_join {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {g P : VExpr} (hg : Tm env Γ g) (hP : Tm env Γ P)
    (hPty : Thm env Γ (BDeriv natT g P P (lit 1)))
    (h : Thm env Γ (BInhabT g (ElT (encExpr A) (ElT (encExpr A) P)))) :
    Thm env Γ (BInhabT g (ElT (encExpr A) P)) := by
  have hAc : A.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  refine BInhabT_ElT_bind hA hg (by otype) hP (BDeriv_ElT_ty hA hg hP hPty) hPty h ?_
  have hlk : Thm env Γ (lookT (S (pair (ElT (encExpr A) P) g)) zero =ₒ S (ElT (encExpr A) (liftT (lit 1) P zero))) := by
    orw_ [lookT_cons_zero, liftT_ElT hAc]
  exact BInhabT_intro (by otype) (by otype) (by otype) (bbvar (T := natT) hlk)

theorem BInhabT_ElT_app {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {g D B a : VExpr} (hg : Tm env Γ g) (hD : Tm env Γ D) (hB : Tm env Γ B) (ha : Tm env Γ a)
    (hPi : Thm env Γ (BDeriv natT g (tagT 7 5 (pair D (ElT (encExpr A) B))) (tagT 7 5 (pair D (ElT (encExpr A) B))) (lit 1)))
    (hda : Thm env Γ (BDeriv natT g a a D))
    (hBa : Thm env Γ (BDeriv natT g (instT B a zero) (instT B a zero) (lit 1)))
    (hf : Thm env Γ (BInhabT g (ElT (encExpr A) (tagT 7 5 (pair D (ElT (encExpr A) B)))))) :
    Thm env Γ (BInhabT g (ElT (encExpr A) (instT B a zero))) := by
  have hAc : A.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hA).1
  refine BInhabT_ElT_bind hA hg (by otype) (by otype) hPi hBa hf ?_
  let piT := tagT 7 5 (pair D (ElT (encExpr A) B))
  let g1 := S (pair piT g)
  have hlk : Thm env Γ (lookT g1 zero =ₒ S (tagT 7 5 (pair (liftT (lit 1) D zero) (ElT (encExpr A) (liftT (lit 1) B (lit 1)))))) := by
    show Thm env Γ (lookT g1 zero =ₒ S (tagT 7 5 (pair (liftT (lit 1) D zero) (ElT (encExpr A) (liftT (lit 1) B (S zero))))))
    orw_ [lookT_cons_zero, liftT_forallE, liftT_ElT hAc]
  have hfn := bbvar (T := natT) hlk
  have haw := bweak1 (by otype : Tm env Γ piT) Obj.zeroTy hda
  have haw' := bcongr_ctx (insCtxT_zero (by otype : Tm env Γ piT) hg) haw
  have happ := bappDF hfn haw'
  have hty_eq : Thm env Γ (instT (ElT (encExpr A) (liftT (lit 1) B (lit 1))) (liftT (lit 1) a zero) zero =ₒ
      ElT (encExpr A) (liftT (lit 1) (instT B a zero) zero)) := by
    have hcomm := liftT_instT hB ha Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy)
    orw_ [sub_zero Obj.zeroTy] at hcomm
    show Thm env Γ (instT (ElT (encExpr A) (liftT (lit 1) B (S zero))) (liftT (lit 1) a zero) zero =ₒ
      ElT (encExpr A) (liftT (lit 1) (instT B a zero) zero))
    orw_ [instT_ElT hAc, ← hcomm]
  have happ' := bcongr_ty hty_eq happ
  exact BInhabT_intro (by otype) (by otype) (by otype) happ'

theorem BInhabT_ElT_lam {A : VExpr} (hA : BDefEq natEnv [] A A (.sort .zero))
    {g D B u : VExpr} (hg : Tm env Γ g) (hD : Tm env Γ D) (hB : Tm env Γ B) (hu : Tm env Γ u)
    (hlu : Thm env Γ (le1T u =ₒ zero))
    (hDty : Thm env Γ (BDeriv natT g D D (tagT 7 1 u)))
    (hBty : Thm env Γ (BDeriv natT (S (pair D g)) B B (lit 1)))
    (hb : Thm env Γ (BInhabT (S (pair D g)) (ElT (encExpr A) B))) :
    Thm env Γ (BInhabT g (ElT (encExpr A) (tagT 7 5 (pair D (ElT (encExpr A) B))))) := by
  have hPi := BDeriv_pi_prop hg hD hD (by otype) (by otype) hu hlu hDty
    (BDeriv_ElT_ty hA (by otype) hB hBty)
  refine BInhabT_ElT_intro hA hg (by otype) hPi ?_
  unfold BInhabT at hb
  refine Thm.exEHT (by otype) (by otype) hb fun heb hdb => ?_
  let hyp := BDeriv natT (S (pair D g)).lift (.bvar 0) (.bvar 0) (ElT (encExpr A) B).lift
  let Δ2 := hyp :: nat :: Γ
  have wkT2 : ∀ {X : VExpr}, Tm env Γ X → Tm env Δ2 (X.liftN 2 0) := fun hX => by
    simpa only [Δ2, hyp, VExpr.lift, VExpr.liftN_liftN] using weakNat (B := hyp) (weakNat (B := nat) hX)
  have hg2 := wkT2 hg; have hD2 := wkT2 hD; have hB2 := wkT2 hB; have hu2 := wkT2 hu
  have hDty2 : Thm env Δ2 (BDeriv natT (g.liftN 2 0) (D.liftN 2 0) (D.liftN 2 0) (tagT 7 1 (u.liftN 2 0))) := by
    have _h := (hDty.weak (A := nat)).weak (A := hyp)
    simp only [Δ2, hyp, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hdb2 : Thm env Δ2 (BDeriv natT (S (pair (D.liftN 2 0) (g.liftN 2 0))) (.bvar 1) (.bvar 1) (ElT (encExpr A) (B.liftN 2 0))) := by
    have _h := hdb; simp only [Δ2, hyp, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h
  have hlam := blamDF hDty2 hdb2
  have res := BInhabT_intro hg2 (by otype) (by otype) hlam
  have _h := res; simp only [Δ2, hyp, VExpr_lift_nr, obj_simp] at _h ⊢; try simp only [VExpr.liftN_liftN, Nat.reduceAdd] at _h ⊢; exact _h

end BDerivCombinators

/-! ### Reusable `clT` leaf eliminators (`cl_constDF_elim`, `cl_extra_elim`) -/

section LeafElims
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

/-- Eliminate `eqvAt L1 L2 = 0` when `L1 = 0`: then `L2 = 0`. -/
theorem eqvAt_zero_elim {L2 : VExpr} (hL2 : Tm env Γ L2)
    (h : Thm env Γ (ev (covC eqvStep) [pair zero L2] =ₒ zero)) :
    Thm env Γ (L2 =ₒ zero) := by
  refine cases_zero_succ hL2 (by otype) ?_ ?_
  · ointro_c hz; exact hz
  · ointro_c; ointro_c hs
    olift_c h
    let Δ := (L2.lift =ₒ S (.bvar 0)) :: nat :: Γ
    have hL2_2 : Tm env Δ (L2.liftN 2 0) := by
      simpa only [Δ, VExpr.lift, VExpr.liftN_liftN] using weakNat (weakNat hL2)
    have h' : Thm env Δ (ev (covC eqvStep) [pair zero (L2.liftN 2 0)] =ₒ zero) := by
      simpa only [Δ, VExpr.lift, VExpr.liftN_liftN] using h
    have hs' : Thm env Δ (L2.liftN 2 0 =ₒ S (.bvar 1)) := by
      simpa only [Δ, VExpr.lift, VExpr.liftN_liftN] using hs
    have hcov := cov_eq bnd_eqvStep (by otype : Tm env Δ (pair zero (L2.liftN 2 0)))
    have hl2 : Tms env Δ [pair zero (L2.liftN 2 0), hist eqvStep (pair zero (L2.liftN 2 0))] := by otype
    have hf0 : Thm env Δ (ev (fstC (var 0)) [pair zero (L2.liftN 2 0), hist eqvStep (pair zero (L2.liftN 2 0))] =ₒ zero) :=
      otrans (ev_fstC hl2) (fst_pair Obj.zeroTy hL2_2)
    have hf1 : Thm env Δ (ev (sndC (var 0)) [pair zero (L2.liftN 2 0), hist eqvStep (pair zero (L2.liftN 2 0))] =ₒ S (.bvar 1)) :=
      otrans (ev_sndC hl2) (otrans (snd_pair Obj.zeroTy hL2_2) hs')
    have hcov := otrans hcov (ev_ifz_zero (f := eqvStep) rfl hl2 hf0)
    have hcov := otrans hcov (ev_ifz_succ rfl hl2 (by otype : Tm env Δ (.bvar 1)) hf1)
    rw [ev_num] at hcov
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp (otrans (osymm hcov) h')) (by otype)

/-- Eliminate a tag-4 (`constDF`) `clT` certificate into the 5 constants of `clEnv`,
unpacking `e1, e2, A`, level bounds, and (for the 4 `natEnv` constants) `BDeriv natT` in any context `g'`. -/
theorem cl_constDF_elim {c g e1 e2 A Q : VExpr}
    (hc : Tm env Γ c) (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hQ : env.HasType Γ Q (.sort .zero))
    (htag : Thm env Γ (mod 16 c =ₒ lit 4))
    (hcert : Thm env Γ (certT clT (fun _ => true) c =ₒ zero))
    (hleaf : Thm env Γ (leafT c =ₒ zero))
    (hj : Thm env Γ (jT c =ₒ judgT g e1 e2 A))
    (hdne : ∀ (Δ' : List VExpr) (k : Nat),
      Thm env Δ' (e1.liftN k 0 =ₒ numT (encExpr (.const dneName []))) →
      Thm env Δ' (e2.liftN k 0 =ₒ numT (encExpr (.const dneName []))) →
      Thm env Δ' (A.liftN k 0 =ₒ numT (encExpr dneS)) →
      (∀ {X : VExpr}, Tm env Γ X → Tm env Δ' (X.liftN k 0)) →
      (∀ {P : VExpr}, Thm env Γ P → Thm env Δ' (P.liftN k 0)) →
      Thm env Δ' (Q.liftN k 0))
    (hrec : ∀ (Δ' : List VExpr) (k : Nat) (l1 l2 : VExpr),
      Tm env Δ' l1 → Tm env Δ' l2 →
      Thm env Δ' (le1T l1 =ₒ zero) →
      Thm env Δ' (levT l1 =ₒ levT l2) →
      Thm env Δ' (e1.liftN k 0 =ₒ recConstT l1) →
      Thm env Δ' (e2.liftN k 0 =ₒ recConstT l2) →
      Thm env Δ' (A.liftN k 0 =ₒ recTyT l1) →
      Thm env Δ' (∀ₒ g', BDeriv natT g' (e1.liftN (k + 1) 0) (e2.liftN (k + 1) 0) (A.liftN (k + 1) 0)) →
      (∀ {X : VExpr}, Tm env Γ X → Tm env Δ' (X.liftN k 0)) →
      (∀ {P : VExpr}, Thm env Γ P → Thm env Δ' (P.liftN k 0)) →
      Thm env Δ' (Q.liftN k 0))
    (hsucc : ∀ (Δ' : List VExpr) (k : Nat),
      Thm env Δ' (e1.liftN k 0 =ₒ numT (encExpr Incomplete.succ)) →
      Thm env Δ' (e2.liftN k 0 =ₒ numT (encExpr Incomplete.succ)) →
      Thm env Δ' (A.liftN k 0 =ₒ numT (encExpr (.forallE nat nat))) →
      Thm env Δ' (∀ₒ g', BDeriv natT g' (e1.liftN (k + 1) 0) (e2.liftN (k + 1) 0) (A.liftN (k + 1) 0)) →
      (∀ {X : VExpr}, Tm env Γ X → Tm env Δ' (X.liftN k 0)) →
      (∀ {P : VExpr}, Thm env Γ P → Thm env Δ' (P.liftN k 0)) →
      Thm env Δ' (Q.liftN k 0))
    (hzero : ∀ (Δ' : List VExpr) (k : Nat),
      Thm env Δ' (e1.liftN k 0 =ₒ numT (encExpr Incomplete.zero)) →
      Thm env Δ' (e2.liftN k 0 =ₒ numT (encExpr Incomplete.zero)) →
      Thm env Δ' (A.liftN k 0 =ₒ numT (encExpr nat)) →
      Thm env Δ' (∀ₒ g', BDeriv natT g' (e1.liftN (k + 1) 0) (e2.liftN (k + 1) 0) (A.liftN (k + 1) 0)) →
      (∀ {X : VExpr}, Tm env Γ X → Tm env Δ' (X.liftN k 0)) →
      (∀ {P : VExpr}, Thm env Γ P → Thm env Δ' (P.liftN k 0)) →
      Thm env Δ' (Q.liftN k 0))
    (hnat : ∀ (Δ' : List VExpr) (k : Nat),
      Thm env Δ' (e1.liftN k 0 =ₒ numT (encExpr nat)) →
      Thm env Δ' (e2.liftN k 0 =ₒ numT (encExpr nat)) →
      Thm env Δ' (A.liftN k 0 =ₒ numT (encExpr (.sort (.succ .zero)))) →
      Thm env Δ' (∀ₒ g', BDeriv natT g' (e1.liftN (k + 1) 0) (e2.liftN (k + 1) 0) (A.liftN (k + 1) 0)) →
      (∀ {X : VExpr}, Tm env Γ X → Tm env Δ' (X.liftN k 0)) →
      (∀ {P : VExpr}, Thm env Γ P → Thm env Δ' (P.liftN k 0)) →
      Thm env Δ' (Q.liftN k 0)) :
    Thm env Γ Q := by
  generalize hx : div 16 c = x
  have hxT : Tm env Γ x := by subst hx; otype
  have hc_eq : Thm env Γ (c =ₒ tagT 16 4 x) := by
    subst hx; have h := tagT_decomp hc; orw_ [htag] at h; exact h
  have hcert_tag : Thm env Γ (ev (constDFC clT.consts) [tagT 16 4 x, hist (certStep clT (fun _ => true)) (tagT 16 4 x)] =ₒ zero) := by
    have h := hcert; orw_ [hc_eq, certT_eq (by otype)] at h
    have hst := ev_certStep_tagT (T := clT) (R := fun _ => true) (t := 4) (by decide) hxT
      (by otype : Tm env Γ (hist (certStep clT (fun _ => true)) (tagT 16 4 x)))
    rw [ite_eq_left rfl] at hst; orw_ [hst] at h; exact h
  have hleaf_tag : Thm env Γ (ev (le1At (fldC 3 xC)) [tagT 16 4 x, hist leafStep (tagT 16 4 x)] =ₒ zero) := by
    have h := hleaf; orw_ [hc_eq, leafT_eq (by otype)] at h
    have hst := ev_leafStep_tagT (t := 4) (by decide) hxT
      (by otype : Tm env Γ (hist leafStep (tagT 16 4 x)))
    orw_ [hst] at h; exact h
  have hj_x : Thm env Γ (fldT 0 x =ₒ judgT g e1 e2 A) := by rw [← hx]; exact hj
  refine constDFC_elim clT.consts hxT (by otype) hQ hcert_tag fun nm ci hmem Δ' k hfld hent wkT _ wkP => ?_
  have hx' := wkT hxT
  have hH' := wkT (by otype : Tm env Γ (hist (certStep clT (fun _ => true)) (tagT 16 4 x)))
  have hl' : Tms env Δ' [tagT 16 4 (x.liftN k 0), (hist (certStep clT (fun _ => true)) (tagT 16 4 x)).liftN k 0] := by otype
  simp only [constEntryC, constHdC] at hent
  obtain ⟨_, c23⟩ := andz_zero hl' hent
  obtain ⟨c2, c34⟩ := andz_zero hl' c23
  obtain ⟨_, c45⟩ := andz_zero hl' c34
  obtain ⟨_, c56⟩ := andz_zero hl' c45
  obtain ⟨c5, c6⟩ := andz_zero hl' c56
  have hlen_c := eqz_zero hl' c2
  rw [ev_numC_ctx] at hlen_c
  have hF1 : Thm env Δ' (ev (fldC 1 xC) [tagT 16 4 (x.liftN k 0), (hist (certStep clT (fun _ => true)) (tagT 16 4 x)).liftN k 0] =ₒ numT (encName nm)) :=
    otrans (ev_fldC_xC (t := 4) (by decide) 1 hx' hH') hfld
  have hF3 : Thm env Δ' (ev (fldC 3 xC) [tagT 16 4 (x.liftN k 0), (hist (certStep clT (fun _ => true)) (tagT 16 4 x)).liftN k 0] =ₒ fldT 3 (x.liftN k 0)) :=
    ev_fldC_xC (by decide) 3 hx' hH'
  have hR4 : Thm env Δ' (ev (restC 4 xC) [tagT 16 4 (x.liftN k 0), (hist (certStep clT (fun _ => true)) (tagT 16 4 x)).liftN k 0] =ₒ restT 4 (x.liftN k 0)) :=
    ev_restC_xC (by decide) 4 hx' hH'
  have hc' := wkT hc; have hg' := wkT hg; have he1' := wkT he1; have he2' := wkT he2; have hA' := wkT hA
  have hj1 := wkP hj_x; simp only [obj_simp] at hj1
  have hJC : Thm env Δ' (ev jC [tagT 16 4 (x.liftN k 0), (hist (certStep clT (fun _ => true)) (tagT 16 4 x)).liftN k 0] =ₒ
      judgT (g.liftN k 0) (e1.liftN k 0) (e2.liftN k 0) (A.liftN k 0)) := by
    have he := ev_jC_eq (t := 4) (by decide) hx' hH'
    exact Thm.trans (evTy hl') (by otype) (by otype) he hj1
  obtain ⟨j0, _, _, _⟩ := tuple4 (wkT hg) (wkT he1) (wkT he2) (wkT hA)
    (x := judgT (g.liftN k 0) (e1.liftN k 0) (e2.liftN k 0) (A.liftN k 0)) rfl
  have h6 := eqz_zero hl' c6
  have hJC_n := hJC; simp only [tagT, hist, obj_simp] at hJC_n
  have hevJ := ev_judgC hl' (p := fldC 0 jC) (q := tagC 7 2 (cpair (fldC 1 xC) (fldC 3 xC)))
    (r := tagC 7 2 (cpair (fldC 1 xC) (restC 4 xC))) (s := tmplE (fldC 3 xC) ci.type)
  have hevF := ev_fldC hl' (i := 0) (p := jC)
  simp only [tagT, hist, obj_simp] at hevJ hevF h6
  orw_ [hJC_n, hevJ, hevF, hJC_n, j0] at h6
  obtain ⟨_, ee1, ee2, eA⟩ := judgT_inj (wkT hg) (wkT he1) (wkT he2) (wkT hA)
    (wkT hg) (by otype) (by otype) (by otype) h6
  have he1_eq : Thm env Δ' (e1.liftN k 0 =ₒ tagT 7 2 (pair (numT (encName nm)) (fldT 3 (x.liftN k 0)))) := by
    have h1 := ev_tagC (k := 7) (t := 2) (f := cpair (fldC 1 xC) (fldC 3 xC)) hl'
    have h2 := ev_cpair (p := fldC 1 xC) (q := fldC 3 xC) hl'
    simp only [tagT, hist, obj_simp] at h1 h2
    have hF1' := hF1; have hF3' := hF3; simp only [tagT, hist, obj_simp] at hF1' hF3'
    orw_ [ee1, h1, h2, hF1', hF3']
  have he2_eq : Thm env Δ' (e2.liftN k 0 =ₒ tagT 7 2 (pair (numT (encName nm)) (restT 4 (x.liftN k 0)))) := by
    have h1 := ev_tagC (k := 7) (t := 2) (f := cpair (fldC 1 xC) (restC 4 xC)) hl'
    have h2 := ev_cpair (p := fldC 1 xC) (q := restC 4 xC) hl'
    simp only [tagT, hist, obj_simp] at h1 h2
    have hF1' := hF1; have hR4' := hR4; simp only [tagT, hist, obj_simp] at hF1' hR4'
    orw_ [ee2, h1, h2, hF1', hR4']
  have hlen_cov : Thm env Δ' (ev (covC lenStep) [fldT 3 (x.liftN k 0)] =ₒ numT ci.uvars) := by
    unfold lenAt at hlen_c
    have hp := ev_push (f := push (fldC 3 xC) (covC lenStep)) rfl hl'
    rw [ev_take 1 (by unfold covC lenStep; obnd) (ev (fldC 3 xC) _ :: _)] at hp
    simp only [List.take_succ_cons, List.take_zero] at hp
    have hF3' := hF3; simp only [tagT, hist, obj_simp] at hp hF3' hlen_c
    orw_ [hp, hF3'] at hlen_c; exact hlen_c
  have heqv_cov : Thm env Δ' (ev (covC eqvStep) [pair (fldT 3 (x.liftN k 0)) (restT 4 (x.liftN k 0))] =ₒ zero) := by
    unfold eqvAt at c5
    have hp := ev_push (f := push (cpair (fldC 3 xC) (restC 4 xC)) (covC eqvStep)) rfl hl'
    rw [ev_take 1 (by unfold covC eqvStep; obnd) (ev (cpair (fldC 3 xC) (restC 4 xC)) _ :: _)] at hp
    simp only [List.take_succ_cons, List.take_zero] at hp
    have hcp := ev_cpair (p := fldC 3 xC) (q := restC 4 xC) hl'
    have hF3' := hF3; have hR4' := hR4; simp only [tagT, hist, obj_simp] at hp hcp hF3' hR4' c5
    orw_ [hp, hcp, hF3', hR4'] at c5; exact c5
  -- Helper to produce `∀ₒ g', BDeriv natT g' e1 e2 A` when `nm ≠ dneName`:
  have mkNat : encName nm ≠ encName dneName →
      Thm env Δ' (∀ₒ g', BDeriv natT g' (e1.liftN (k + 1) 0) (e2.liftN (k + 1) 0) (A.liftN (k + 1) 0)) := fun hne => by
    have htag' := wkP htag; simp only [obj_simp] at htag'
    have hleaf' := wkP hleaf; simp only [obj_simp] at hleaf'
    have hj' := wkP hj; simp only [obj_simp] at hj'
    have hcert' := wkP hcert_tag; simp only [obj_simp] at hcert'
    have hcnat_tag : Thm env Δ' (ev (constDFC natT.consts) [tagT 16 4 (x.liftN k 0), (hist (certStep clT (fun _ => true)) (tagT 16 4 x)).liftN k 0] =ₒ zero) := by
      have hne_obj : Thm env Δ' (neg (numT (encName nm) =ₒ numT (encName dneName))) := Bimodal.numT_ne hne
      refine cases_zero_succ (by otype : Tm env Δ' (ev (eqz (fldC 1 xC) (numC (encName dneName))) [tagT 16 4 (x.liftN k 0), (hist (certStep clT (fun _ => true)) (tagT 16 4 x)).liftN k 0])) (by otype) ?_ ?_
      · ointro_c hz; olift_c hne_obj; olift_c hF1
        exact Thm.exfalso (hne_obj.mp (by
          have h1 := eqz_zero (by otype) hz; rw [ev_numC_ctx] at h1
          exact otrans (osymm hF1) h1)) (by otype)
      · ointro_c; ointro_c hs
        olift_c hcert'
        have hstep := ev_ifz_succ (f := constDFC clT.consts) rfl (by otype) (by otype : Tm env _ (.bvar 1)) hs
        exact otrans (osymm hstep) hcert'
    have hcert_nat : Thm env Δ' (certT natT (fun _ => true) (c.liftN k 0) =ₒ zero) := by
      have hc_eq' := wkP hc_eq; simp only [obj_simp] at hc_eq'
      orw_ [hc_eq', certT_eq]
      have hst := ev_certStep_tagT (T := natT) (R := fun _ => true) (t := 4) (by decide) hx'
        (by otype : Tm env Δ' (hist (certStep natT (fun _ => true)) (tagT 16 4 (x.liftN k 0))))
      rw [ite_eq_left rfl] at hst; orw_ [hst]; simp only [ruleC]
      exact ev_constDFC_recontext natT.consts hx' hx' hH' (by otype) hg' hg' he1' he2' hA'
        hj1 hj1 (Thm.refl (by otype)) hcnat_tag
    ointro_c
    have hc1 : Tm env (nat :: Δ') (c.liftN (k + 1) 0) := by simpa only [VExpr.lift, VExpr.liftN_liftN, Nat.add_comm] using weakNat hc'
    have hg1 : Tm env (nat :: Δ') (g.liftN (k + 1) 0) := by simpa only [VExpr.lift, VExpr.liftN_liftN, Nat.add_comm] using weakNat hg'
    have he11 : Tm env (nat :: Δ') (e1.liftN (k + 1) 0) := by simpa only [VExpr.lift, VExpr.liftN_liftN, Nat.add_comm] using weakNat he1'
    have he21 : Tm env (nat :: Δ') (e2.liftN (k + 1) 0) := by simpa only [VExpr.lift, VExpr.liftN_liftN, Nat.add_comm] using weakNat he2'
    have hA1 : Tm env (nat :: Δ') (A.liftN (k + 1) 0) := by simpa only [VExpr.lift, VExpr.liftN_liftN, Nat.add_comm] using weakNat hA'
    have htag1 : Thm env (nat :: Δ') (mod 16 (c.liftN (k + 1) 0) =ₒ lit 4) :=
      (htag'.weak (A := nat)).cast (by simp only [VExpr_lift_nr, obj_simp, VExpr.liftN_liftN])
    have hcert1 : Thm env (nat :: Δ') (certT natT (fun _ => true) (c.liftN (k + 1) 0) =ₒ zero) :=
      (hcert_nat.weak (A := nat)).cast (by simp only [VExpr_lift_nr, obj_simp, VExpr.liftN_liftN])
    have hleaf1 : Thm env (nat :: Δ') (leafT (c.liftN (k + 1) 0) =ₒ zero) :=
      (hleaf'.weak (A := nat)).cast (by simp only [VExpr_lift_nr, obj_simp, VExpr.liftN_liftN])
    have hj1' : Thm env (nat :: Δ') (jT (c.liftN (k + 1) 0) =ₒ judgT (g.liftN (k + 1) 0) (e1.liftN (k + 1) 0) (e2.liftN (k + 1) 0) (A.liftN (k + 1) 0)) :=
      (hj'.weak (A := nat)).cast (by simp only [VExpr_lift_nr, obj_simp, VExpr.liftN_liftN])
    exact recontext_const_deriv hc1 hg1 (by otype : Tm env _ (.bvar 0)) he11 he21 hA1
      htag1 hcert1 hleaf1 hj1'
  -- Dispatch on the 5 entries of `clT.consts`:
  simp only [clT, natT, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- dneName
    have hL1 : Thm env Δ' (fldT 3 (x.liftN k 0) =ₒ zero) :=
      lenAt_zero_eq (by otype) (otrans hlen_cov (numT_lit 0))
    have hL2 : Thm env Δ' (restT 4 (x.liftN k 0) =ₒ zero) :=
      eqvAt_zero_elim (by otype) (by orw_ [hL1] at heqv_cov; exact heqv_cov)
    have he1' : Thm env Δ' (e1.liftN k 0 =ₒ numT (encExpr (.const dneName []))) := by
      orw_ [he1_eq, hL1, numT_enc_const dneName [], numT_encList_nil encLevel]
    have he2' : Thm env Δ' (e2.liftN k 0 =ₒ numT (encExpr (.const dneName []))) := by
      orw_ [he2_eq, hL2, numT_enc_const dneName [], numT_encList_nil encLevel]
    have hA' : Thm env Δ' (A.liftN k 0 =ₒ numT (encExpr dneS)) := by
      have ht := ev_tmplE_closed (env := env) (Γ := Δ') (p := fldC 3 xC) (e := dneS)
        (l := [tagT 16 4 (x.liftN k 0), (hist (certStep clT (fun _ => true)) (tagT 16 4 x)).liftN k 0])
        (by simp only [dneS, Obj.imp, Obj.neg, falseS, tmplE, tmplL, VExpr.lift, VExpr.liftN, liftVar]; obnd)
        (fun _ => rfl)
      simp only [tagT, hist, obj_simp] at ht
      orw_ [eA, ht]
    exact hdne Δ' k he1' he2' hA' wkT wkP
  · -- Nat.rec
    generalize hu1_def : hdL (fldT 3 (x.liftN k 0)) = u1
    generalize hu2_def : hdL (restT 4 (x.liftN k 0)) = u2
    have hu1 : Tm env Δ' u1 := by subst hu1_def; otype
    have hu2 : Tm env Δ' u2 := by subst hu2_def; otype
    have hL1 : Thm env Δ' (fldT 3 (x.liftN k 0) =ₒ S (pair u1 zero)) := by
      subst hu1_def; exact lenAt_one_elim (by otype) (otrans hlen_cov (numT_lit 1))
    orw_ [hL1] at heqv_cov
    have hpair := eqvAt_one_elim hu1 (by otype) heqv_cov
    have hL2 : Thm env Δ' (restT 4 (x.liftN k 0) =ₒ S (pair u2 zero)) := by
      subst hu2_def; exact Thm.conjE1 (by otype) (by otype) hpair
    have hlev_eq : Thm env Δ' (levT u1 =ₒ levT u2) := by
      subst hu2_def; exact Thm.conjE2 (by otype) (by otype) hpair
    have hle1_l1 : Thm env Δ' (le1T u1 =ₒ zero) := by
      have hlf := wkP hleaf_tag; simp only [obj_simp] at hlf
      unfold le1At at hlf
      have hHL : Tm env Δ' ((hist leafStep (tagT 16 4 x)).liftN k 0) :=
        wkT (by otype : Tm env Γ (hist leafStep (tagT 16 4 x)))
      have hlL : Tms env Δ' [tagT 16 4 (x.liftN k 0), (hist leafStep (tagT 16 4 x)).liftN k 0] := by otype
      have hp := ev_push (f := push (fldC 3 xC) (covC le1Step)) rfl hlL
      rw [ev_take 1 (by unfold covC le1Step; obnd) (ev (fldC 3 xC) _ :: _)] at hp
      simp only [List.take_succ_cons, List.take_zero] at hp
      have hF3L := ev_fldC_xC (t := 4) (by decide) 3 hx' hHL
      simp only [tagT, hist, obj_simp] at hp hF3L hlf
      orw_ [hp, hF3L, hL1] at hlf
      exact le1At_cons_hd hu1 hlf
    have he1' : Thm env Δ' (e1.liftN k 0 =ₒ recConstT u1) := by
      unfold recConstT; orw_ [he1_eq, hL1]
    have he2' : Thm env Δ' (e2.liftN k 0 =ₒ recConstT u2) := by
      unfold recConstT; orw_ [he2_eq, hL2]
    have hA' : Thm env Δ' (A.liftN k 0 =ₒ recTyT u1) := by
      have ht := ev_tmplE_recTy hl' hu1 (otrans hF3 hL1)
      simp only [tagT, hist, obj_simp] at ht
      orw_ [eA, ht]
    exact hrec Δ' k u1 u2 hu1 hu2 hle1_l1 hlev_eq he1' he2' hA' (mkNat (by decide)) wkT wkP
  · -- Nat.succ
    have hL1 : Thm env Δ' (fldT 3 (x.liftN k 0) =ₒ zero) :=
      lenAt_zero_eq (by otype) (otrans hlen_cov (numT_lit 0))
    have hL2 : Thm env Δ' (restT 4 (x.liftN k 0) =ₒ zero) :=
      eqvAt_zero_elim (by otype) (by orw_ [hL1] at heqv_cov; exact heqv_cov)
    have he1' : Thm env Δ' (e1.liftN k 0 =ₒ numT (encExpr Incomplete.succ)) := by
      unfold Incomplete.succ; orw_ [he1_eq, hL1, numT_enc_const ``Nat.succ [], numT_encList_nil encLevel]
    have he2' : Thm env Δ' (e2.liftN k 0 =ₒ numT (encExpr Incomplete.succ)) := by
      unfold Incomplete.succ; orw_ [he2_eq, hL2, numT_enc_const ``Nat.succ [], numT_encList_nil encLevel]
    have hA' : Thm env Δ' (A.liftN k 0 =ₒ numT (encExpr (.forallE nat nat))) := by
      have ht := ev_tmplE_closed (env := env) (Γ := Δ') (p := fldC 3 xC) (e := .forallE nat nat)
        (l := [tagT 16 4 (x.liftN k 0), (hist (certStep clT (fun _ => true)) (tagT 16 4 x)).liftN k 0])
        (by unfold nat; simp only [tmplE, tmplLs]; obnd) (fun _ => rfl)
      simp only [tagT, hist, obj_simp] at ht; orw_ [eA, ht]
    exact hsucc Δ' k he1' he2' hA' (mkNat (by decide)) wkT wkP
  · -- Nat.zero
    have hL1 : Thm env Δ' (fldT 3 (x.liftN k 0) =ₒ zero) :=
      lenAt_zero_eq (by otype) (otrans hlen_cov (numT_lit 0))
    have hL2 : Thm env Δ' (restT 4 (x.liftN k 0) =ₒ zero) :=
      eqvAt_zero_elim (by otype) (by orw_ [hL1] at heqv_cov; exact heqv_cov)
    have he1' : Thm env Δ' (e1.liftN k 0 =ₒ numT (encExpr Incomplete.zero)) := by
      unfold Incomplete.zero; orw_ [he1_eq, hL1, numT_enc_const ``Nat.zero [], numT_encList_nil encLevel]
    have he2' : Thm env Δ' (e2.liftN k 0 =ₒ numT (encExpr Incomplete.zero)) := by
      unfold Incomplete.zero; orw_ [he2_eq, hL2, numT_enc_const ``Nat.zero [], numT_encList_nil encLevel]
    have hA' : Thm env Δ' (A.liftN k 0 =ₒ numT (encExpr nat)) := by
      have ht := ev_tmplE_closed (env := env) (Γ := Δ') (p := fldC 3 xC) (e := nat)
        (l := [tagT 16 4 (x.liftN k 0), (hist (certStep clT (fun _ => true)) (tagT 16 4 x)).liftN k 0])
        (by unfold nat; simp only [tmplE, tmplLs]; obnd) (fun _ => rfl)
      simp only [tagT, hist, obj_simp] at ht; orw_ [eA, ht]
    exact hzero Δ' k he1' he2' hA' (mkNat (by decide)) wkT wkP
  · -- Nat
    have hL1 : Thm env Δ' (fldT 3 (x.liftN k 0) =ₒ zero) :=
      lenAt_zero_eq (by otype) (otrans hlen_cov (numT_lit 0))
    have hL2 : Thm env Δ' (restT 4 (x.liftN k 0) =ₒ zero) :=
      eqvAt_zero_elim (by otype) (by orw_ [hL1] at heqv_cov; exact heqv_cov)
    have he1' : Thm env Δ' (e1.liftN k 0 =ₒ numT (encExpr nat)) := by
      unfold nat; orw_ [he1_eq, hL1, numT_enc_const ``Nat [], numT_encList_nil encLevel]
    have he2' : Thm env Δ' (e2.liftN k 0 =ₒ numT (encExpr nat)) := by
      unfold nat; orw_ [he2_eq, hL2, numT_enc_const ``Nat [], numT_encList_nil encLevel]
    have hA' : Thm env Δ' (A.liftN k 0 =ₒ numT (encExpr (.sort (.succ .zero)))) := by
      have ht := ev_tmplE_closed (env := env) (Γ := Δ') (p := fldC 3 xC) (e := .sort (.succ .zero))
        (l := [tagT 16 4 (x.liftN k 0), (hist (certStep clT (fun _ => true)) (tagT 16 4 x)).liftN k 0])
        (by simp only [tmplE, tmplL]; obnd) (fun _ => rfl)
      simp only [tagT, hist, obj_simp] at ht; orw_ [eA, ht]
    exact hnat Δ' k he1' he2' hA' (mkNat (by decide)) wkT wkP

/-- Eliminate a tag-12 (`extra`) `clT` certificate into `iotaSucc` and `iotaZero`,
unpacking `u`, `le1T u = 0`, `e1, e2, A`, and `BDeriv natT` in any context `g'`. -/
theorem cl_extra_elim {c g e1 e2 A Q : VExpr}
    (hc : Tm env Γ c) (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hQ : env.HasType Γ Q (.sort .zero))
    (htag : Thm env Γ (mod 16 c =ₒ lit 12))
    (hcert : Thm env Γ (certT clT (fun _ => true) c =ₒ zero))
    (hleaf : Thm env Γ (leafT c =ₒ zero))
    (hj : Thm env Γ (jT c =ₒ judgT g e1 e2 A))
    (hiotaSucc : ∀ (Δ' : List VExpr) (k : Nat) (u : VExpr),
      Tm env Δ' u →
      Thm env Δ' (le1T u =ₒ zero) →
      Thm env Δ' (e1.liftN k 0 =ₒ iotaSuccLhsT u) →
      Thm env Δ' (e2.liftN k 0 =ₒ iotaSuccRhsT u) →
      Thm env Δ' (A.liftN k 0 =ₒ iotaSuccTyT u) →
      Thm env Δ' (∀ₒ g', BDeriv natT g' (e1.liftN (k + 1) 0) (e2.liftN (k + 1) 0) (A.liftN (k + 1) 0)) →
      (∀ {X : VExpr}, Tm env Γ X → Tm env Δ' (X.liftN k 0)) →
      (∀ {P : VExpr}, Thm env Γ P → Thm env Δ' (P.liftN k 0)) →
      Thm env Δ' (Q.liftN k 0))
    (hiotaZero : ∀ (Δ' : List VExpr) (k : Nat) (u : VExpr),
      Tm env Δ' u →
      Thm env Δ' (le1T u =ₒ zero) →
      Thm env Δ' (e1.liftN k 0 =ₒ iotaZeroLhsT u) →
      Thm env Δ' (e2.liftN k 0 =ₒ iotaZeroRhsT u) →
      Thm env Δ' (A.liftN k 0 =ₒ iotaZeroTyT u) →
      Thm env Δ' (∀ₒ g', BDeriv natT g' (e1.liftN (k + 1) 0) (e2.liftN (k + 1) 0) (A.liftN (k + 1) 0)) →
      (∀ {X : VExpr}, Tm env Γ X → Tm env Δ' (X.liftN k 0)) →
      (∀ {P : VExpr}, Thm env Γ P → Thm env Δ' (P.liftN k 0)) →
      Thm env Δ' (Q.liftN k 0)) :
    Thm env Γ Q := by
  generalize hx : div 16 c = x
  have hxT : Tm env Γ x := by subst hx; otype
  have hc_eq : Thm env Γ (c =ₒ tagT 16 12 x) := by
    subst hx; have h := tagT_decomp hc; orw_ [htag] at h; exact h
  have hcert_tag : Thm env Γ (ev (extraC clT.rules) [tagT 16 12 x, hist (certStep clT (fun _ => true)) (tagT 16 12 x)] =ₒ zero) := by
    have h := hcert; orw_ [hc_eq, certT_eq (by otype)] at h
    have hst := ev_certStep_tagT (T := clT) (R := fun _ => true) (t := 12) (by decide) hxT
      (by otype : Tm env Γ (hist (certStep clT (fun _ => true)) (tagT 16 12 x)))
    rw [ite_eq_left rfl] at hst; orw_ [hst] at h; exact h
  have hleaf_tag : Thm env Γ (ev (le1At (restC 2 xC)) [tagT 16 12 x, hist leafStep (tagT 16 12 x)] =ₒ zero) := by
    have h := hleaf; orw_ [hc_eq, leafT_eq (by otype)] at h
    have hst := ev_leafStep_tagT (t := 12) (by decide) hxT
      (by otype : Tm env Γ (hist leafStep (tagT 16 12 x)))
    orw_ [hst] at h; exact h
  have hj_x : Thm env Γ (fldT 0 x =ₒ judgT g e1 e2 A) := by rw [← hx]; exact hj
  refine extraC_elim clT.rules hxT (by otype) hQ hcert_tag fun d hmem Δ' k _ hent wkT _ wkP => ?_
  have hx' := wkT hxT
  have hH' := wkT (by otype : Tm env Γ (hist (certStep clT (fun _ => true)) (tagT 16 12 x)))
  have hl' : Tms env Δ' [tagT 16 12 (x.liftN k 0), (hist (certStep clT (fun _ => true)) (tagT 16 12 x)).liftN k 0] := by otype
  simp only [extraEntryC] at hent
  obtain ⟨c1, c23⟩ := andz_zero hl' hent
  obtain ⟨_, c3⟩ := andz_zero hl' c23
  have hlen_c := eqz_zero hl' c1
  rw [ev_numC_ctx] at hlen_c
  have hR2 : Thm env Δ' (ev (restC 2 xC) [tagT 16 12 (x.liftN k 0), (hist (certStep clT (fun _ => true)) (tagT 16 12 x)).liftN k 0] =ₒ restT 2 (x.liftN k 0)) :=
    ev_restC_xC (by decide) 2 hx' hH'
  have hc' := wkT hc; have hg' := wkT hg; have he1' := wkT he1; have he2' := wkT he2; have hA' := wkT hA
  have hj1 := wkP hj_x; simp only [obj_simp] at hj1
  have hJC : Thm env Δ' (ev jC [tagT 16 12 (x.liftN k 0), (hist (certStep clT (fun _ => true)) (tagT 16 12 x)).liftN k 0] =ₒ
      judgT (g.liftN k 0) (e1.liftN k 0) (e2.liftN k 0) (A.liftN k 0)) := by
    have he := ev_jC_eq (t := 12) (by decide) hx' hH'
    exact Thm.trans (evTy hl') (by otype) (by otype) he hj1
  obtain ⟨j0, _, _, _⟩ := tuple4 (wkT hg) (wkT he1) (wkT he2) (wkT hA)
    (x := judgT (g.liftN k 0) (e1.liftN k 0) (e2.liftN k 0) (A.liftN k 0)) rfl
  have h3 := eqz_zero hl' c3
  have hJC_n := hJC; simp only [tagT, hist, obj_simp] at hJC_n
  have hevJ := ev_judgC hl' (p := fldC 0 jC) (q := tmplE (restC 2 xC) d.lhs)
    (r := tmplE (restC 2 xC) d.rhs) (s := tmplE (restC 2 xC) d.type)
  have hevF := ev_fldC hl' (i := 0) (p := jC)
  simp only [tagT, hist, obj_simp] at hevJ hevF h3
  orw_ [hJC_n, hevJ, hevF, hJC_n, j0] at h3
  obtain ⟨_, ee1, ee2, eA⟩ := judgT_inj (wkT hg) (wkT he1) (wkT he2) (wkT hA)
    (wkT hg) (by otype) (by otype) (by otype) h3
  have hlen_cov : Thm env Δ' (ev (covC lenStep) [restT 2 (x.liftN k 0)] =ₒ numT d.uvars) := by
    unfold lenAt at hlen_c
    have hp := ev_push (f := push (restC 2 xC) (covC lenStep)) rfl hl'
    rw [ev_take 1 (by unfold covC lenStep; obnd) (ev (restC 2 xC) _ :: _)] at hp
    simp only [List.take_succ_cons, List.take_zero] at hp
    have hR2' := hR2; simp only [tagT, hist, obj_simp] at hp hR2' hlen_c
    orw_ [hp, hR2'] at hlen_c; exact hlen_c
  have mkNat : Thm env Δ' (∀ₒ g', BDeriv natT g' (e1.liftN (k + 1) 0) (e2.liftN (k + 1) 0) (A.liftN (k + 1) 0)) := by
    have htag' := wkP htag; simp only [obj_simp] at htag'
    have hcert' := wkP hcert; simp only [obj_simp] at hcert'
    have hleaf' := wkP hleaf; simp only [obj_simp] at hleaf'
    have hj' := wkP hj; simp only [obj_simp] at hj'
    ointro_c
    have hc1 : Tm env (nat :: Δ') (c.liftN (k + 1) 0) := by simpa only [VExpr.lift, VExpr.liftN_liftN, Nat.add_comm] using weakNat hc'
    have hg1 : Tm env (nat :: Δ') (g.liftN (k + 1) 0) := by simpa only [VExpr.lift, VExpr.liftN_liftN, Nat.add_comm] using weakNat hg'
    have he11 : Tm env (nat :: Δ') (e1.liftN (k + 1) 0) := by simpa only [VExpr.lift, VExpr.liftN_liftN, Nat.add_comm] using weakNat he1'
    have he21 : Tm env (nat :: Δ') (e2.liftN (k + 1) 0) := by simpa only [VExpr.lift, VExpr.liftN_liftN, Nat.add_comm] using weakNat he2'
    have hA1 : Tm env (nat :: Δ') (A.liftN (k + 1) 0) := by simpa only [VExpr.lift, VExpr.liftN_liftN, Nat.add_comm] using weakNat hA'
    have htag1 : Thm env (nat :: Δ') (mod 16 (c.liftN (k + 1) 0) =ₒ lit 12) :=
      (htag'.weak (A := nat)).cast (by simp only [VExpr_lift_nr, obj_simp, VExpr.liftN_liftN])
    have hcert1 : Thm env (nat :: Δ') (certT clT (fun _ => true) (c.liftN (k + 1) 0) =ₒ zero) :=
      (hcert'.weak (A := nat)).cast (by simp only [VExpr_lift_nr, obj_simp, VExpr.liftN_liftN])
    have hleaf1 : Thm env (nat :: Δ') (leafT (c.liftN (k + 1) 0) =ₒ zero) :=
      (hleaf'.weak (A := nat)).cast (by simp only [VExpr_lift_nr, obj_simp, VExpr.liftN_liftN])
    have hj1' : Thm env (nat :: Δ') (jT (c.liftN (k + 1) 0) =ₒ judgT (g.liftN (k + 1) 0) (e1.liftN (k + 1) 0) (e2.liftN (k + 1) 0) (A.liftN (k + 1) 0)) :=
      (hj'.weak (A := nat)).cast (by simp only [VExpr_lift_nr, obj_simp, VExpr.liftN_liftN])
    exact BDeriv.of_extra_cl_to_nat hc1 hg1 (by otype : Tm env _ (.bvar 0)) he11 he21 hA1
      htag1 hcert1 hleaf1 hj1'
  simp only [clT, natT, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · -- iotaSucc
    generalize hu_def : hdL (restT 2 (x.liftN k 0)) = u
    have hu : Tm env Δ' u := by subst hu_def; otype
    have hL : Thm env Δ' (restT 2 (x.liftN k 0) =ₒ S (pair u zero)) := by
      subst hu_def; exact lenAt_one_elim (by otype) (otrans hlen_cov (numT_lit 1))
    have hle1_u : Thm env Δ' (le1T u =ₒ zero) := by
      have hlf := wkP hleaf_tag; simp only [obj_simp] at hlf
      unfold le1At at hlf
      have hHL : Tm env Δ' ((hist leafStep (tagT 16 12 x)).liftN k 0) :=
        wkT (by otype : Tm env Γ (hist leafStep (tagT 16 12 x)))
      have hlL : Tms env Δ' [tagT 16 12 (x.liftN k 0), (hist leafStep (tagT 16 12 x)).liftN k 0] := by otype
      have hp := ev_push (f := push (restC 2 xC) (covC le1Step)) rfl hlL
      rw [ev_take 1 (by unfold covC le1Step; obnd) (ev (restC 2 xC) _ :: _)] at hp
      simp only [List.take_succ_cons, List.take_zero] at hp
      have hR2L := ev_restC_xC (t := 12) (by decide) 2 hx' hHL
      simp only [tagT, hist, obj_simp] at hp hR2L hlf
      orw_ [hp, hR2L, hL] at hlf
      exact le1At_cons_hd hu hlf
    obtain ⟨h1, h2, h3⟩ := ev_tmplE_iotaSucc hl' hu (otrans hR2 hL)
    simp only [tagT, hist, obj_simp] at h1 h2 h3
    exact hiotaSucc Δ' k u hu hle1_u
      (by orw_ [ee1, h1]) (by orw_ [ee2, h2]) (by orw_ [eA, h3]) mkNat wkT wkP
  · -- iotaZero
    generalize hu_def : hdL (restT 2 (x.liftN k 0)) = u
    have hu : Tm env Δ' u := by subst hu_def; otype
    have hL : Thm env Δ' (restT 2 (x.liftN k 0) =ₒ S (pair u zero)) := by
      subst hu_def; exact lenAt_one_elim (by otype) (otrans hlen_cov (numT_lit 1))
    have hle1_u : Thm env Δ' (le1T u =ₒ zero) := by
      have hlf := wkP hleaf_tag; simp only [obj_simp] at hlf
      unfold le1At at hlf
      have hHL : Tm env Δ' ((hist leafStep (tagT 16 12 x)).liftN k 0) :=
        wkT (by otype : Tm env Γ (hist leafStep (tagT 16 12 x)))
      have hlL : Tms env Δ' [tagT 16 12 (x.liftN k 0), (hist leafStep (tagT 16 12 x)).liftN k 0] := by otype
      have hp := ev_push (f := push (restC 2 xC) (covC le1Step)) rfl hlL
      rw [ev_take 1 (by unfold covC le1Step; obnd) (ev (restC 2 xC) _ :: _)] at hp
      simp only [List.take_succ_cons, List.take_zero] at hp
      have hR2L := ev_restC_xC (t := 12) (by decide) 2 hx' hHL
      simp only [tagT, hist, obj_simp] at hp hR2L hlf
      orw_ [hp, hR2L, hL] at hlf
      exact le1At_cons_hd hu hlf
    obtain ⟨h1, h2, h3⟩ := ev_tmplE_iotaZero hl' hu (otrans hR2 hL)
    simp only [tagT, hist, obj_simp] at h1 h2 h3
    exact hiotaZero Δ' k u hu hle1_u
      (by orw_ [ee1, h1]) (by orw_ [ee2, h2]) (by orw_ [eA, h3]) mkNat wkT wkP

end LeafElims


end Incomplete.FriedmanSound
