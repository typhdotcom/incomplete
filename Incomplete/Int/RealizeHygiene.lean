module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.RealizeSound

/-!
# Target `BDeriv natT` Hygiene (`RealizeHygiene`)

Proves that every `BDeriv natT` judgment under a hygienic context satisfies `HygieneT e = 0`,
meaning:
- no `.const .anonymous _` (`c = 0`);
- every `VLevel` occurring in any `sortE` or `constE` level list has `0 < levT l`, hence
  `instL1T e v = e` for all `v`.

These are the exact three side conditions required by `krT_inst_zero_small`,
`rzT_inst_zero_small`, and `krLevelT_inst_zero_small` from `RealizeObjSource`.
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
  NoLargeSortT isLargeFamT okTyT

/-! ### Part 1: `0 < levT l → instL1LvlT l v = l` -/

section LevInstL1
variable {env : Typing} [E : ObjEnv env]
set_option maxHeartbeats 1200000

private theorem osymm {Δ : List VExpr} {a b : VExpr}
    (h : Thm env Δ (a =ₒ b)) (ha : Tm env Δ a := by otype) (hb : Tm env Δ b := by otype) :
    Thm env Δ (b =ₒ a) := Thm.symm ha hb h

private theorem otrans {Δ : List VExpr} {a b c : VExpr}
    (h1 : Thm env Δ (a =ₒ b)) (h2 : Thm env Δ (b =ₒ c))
    (ha : Tm env Δ a := by otype) (hb : Tm env Δ b := by otype) (hc : Tm env Δ c := by otype) :
    Thm env Δ (a =ₒ c) := Thm.trans ha hb hc h1 h2

private theorem zero_lt_S {Δ : List VExpr} {x : VExpr} (hx : Tm env Δ x) :
    Thm env Δ (zero <ₒ S x) :=
  succ_le_succ Obj.zeroTy hx (zero_le hx)

private theorem S_congr {Δ : List VExpr} {a b : VExpr}
    (ha : Tm env Δ a) (hb : Tm env Δ b) (h : Thm env Δ (a =ₒ b)) :
    Thm env Δ (S a =ₒ S b) := by
  orw_ [h]

private theorem fst_le_pair_ {Δ : List VExpr} {a b : VExpr} (ha : Tm env Δ a) (hb : Tm env Δ b) :
    Thm env Δ (a ≤ₒ pair a b) := by
  have h := Obj.fst_le (by otype : Tm env Δ (pair a b))
  orw_ [fst_pair ha hb] at h; exact h

private theorem snd_le_pair_ {Δ : List VExpr} {a b : VExpr} (ha : Tm env Δ a) (hb : Tm env Δ b) :
    Thm env Δ (b ≤ₒ pair a b) := by
  have h := Obj.snd_le (by otype : Tm env Δ (pair a b))
  orw_ [snd_pair ha hb] at h; exact h

private theorem ev_mulP {Δ : List VExpr} {a b : PR} {l : List VExpr} (hl : Tms env Δ l) :
    Thm env Δ (ev (mulP a b) l =ₒ mul (ev a l) (ev b l)) := by
  unfold mulP; orw_ [ev_comp2 rfl hl, ev_fn2, mulC_eq_mul, mul_comm]

private theorem mul_pos_both {Δ : List VExpr} {a b : VExpr}
    (ha : Tm env Δ a) (hb : Tm env Δ b)
    (hpos : Thm env Δ (zero <ₒ mul a b)) :
    Thm env Δ (zero <ₒ a) ∧ Thm env Δ (zero <ₒ b) := by
  have h1 : Thm env Δ (zero <ₒ a) := by
    refine cases_zero_succ ha (by otype) ?_ ?_
    · ointro_c ha0; olift_c hpos
      orw_ [ha0, zero_mul (by otype)] at hpos
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype)
    · ointro_c; ointro_c haS
      orw_ [haS]; exact zero_lt_S (by otype)
  have h2 : Thm env Δ (zero <ₒ b) := by
    refine cases_zero_succ hb (by otype) ?_ ?_
    · ointro_c hb0; olift_c hpos
      orw_ [hb0, mul_zero (by otype)] at hpos
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype)
    · ointro_c; ointro_c hbS
      orw_ [hbS]; exact zero_lt_S (by otype)
  exact ⟨h1, h2⟩

private theorem levT_max_pos {Δ : List VExpr} {a b : VExpr}
    (ha : Tm env Δ a) (hb : Tm env Δ b)
    (hpos : Thm env Δ (zero <ₒ levT (tagT 4 2 (pair a b)))) :
    Thm env Δ (zero <ₒ levT a) ∧ Thm env Δ (zero <ₒ levT b) := by
  let x := pair a b
  let n := tagT 4 2 x
  have hx : Tm env Δ x := by otype
  have hn : Tm env Δ n := by otype
  have hlt_a : Thm env Δ (a <ₒ n) := lt_of_le_of_lt ha hx hn (fst_le_pair_ ha hb) (lt_tag (by decide) hx (litTy 1))
  have hlt_b : Thm env Δ (b <ₒ n) := lt_of_le_of_lt hb hx hn (snd_le_pair_ ha hb) (lt_tag (by decide) hx (litTy 1))
  have hposN : Thm env Δ (n =ₒ S (add (mul (lit 4) x) (lit 1))) := by
    unfold n tagT; rw [show lit 2 = S (lit 1) from rfl]; orw_ [add_succ]
  have hsub : Thm env Δ (sub n (lit 1) =ₒ tagT 4 1 x) := by
    orw_ [hposN, sub_one_succ]
  have hmod : Thm env Δ (mod 4 (sub n (lit 1)) =ₒ lit 1) := by
    orw_ [hsub, mod_tag (k := 4) (by decide) hx (litTy 1) (lit_lt (by decide))]
  have hdiv : Thm env Δ (div 4 (sub n (lit 1)) =ₒ x) := by
    orw_ [hsub, div_tag (k := 4) (by decide) hx (litTy 1) (lit_lt (by decide))]
  have hl2 : Tms env Δ [n, hist levStep n] := by otype
  have h0s : Thm env Δ (ev (var 0) [n, hist levStep n] =ₒ S (add (mul (lit 4) x) (lit 1))) := by
    rw [ev_var]; simp only [List.getD_cons_zero]; exact hposN
  have hstep := otrans (levT_eq hn) (ev_ifz_succ (f := levStep) rfl hl2 (by otype) h0s)
  have ht1 : Thm env Δ (ev (modC 4 (leq (var 0) (num 1))) [n, hist levStep n] =ₒ lit 1) := by
    orw_ [ev_modC, ev_leq rfl]
    exact otrans (osymm (mod_eq (by otype))) hmod
  have hstep1 := otrans hstep (ev_ifz_succ rfl hl2 Obj.zeroTy ht1)
  have heqz : Thm env Δ (ev (eqz (modC 4 (leq (var 0) (num 1))) (num 1)) [n, hist levStep n] =ₒ zero) := by
    orw_ [ev_eqz, ht1, sub_self (litTy 1), add_zero Obj.zeroTy]
  have hstep2 := otrans hstep1 (ev_ifz_zero rfl hl2 heqz)
  have hdivC : Thm env Δ (ev (divC 4 (leq (var 0) (num 1))) [n, hist levStep n] =ₒ x) := by
    orw_ [ev_divC, ev_leq rfl]; exact otrans (osymm (div_eq (by otype))) hdiv
  have hva : Thm env Δ (ev (histAt (fstC (divC 4 (leq (var 0) (num 1))))) [n, hist levStep n] =ₒ levT a) := by
    have h1 := ev_histAt (p := fstC (divC 4 (leq (var 0) (num 1)))) hn (by otype : Tm env Δ (hist levStep n))
    have h2 : Thm env Δ (ev (fstC (divC 4 (leq (var 0) (num 1)))) [n, hist levStep n] =ₒ a) := by
      orw_ [ev_fstC (by otype : Tms env Δ [n, hist levStep n]), hdivC, fst_pair ha hb]
    have h3 := nth_hist_lt Obj.bnd_levStep ha hn hlt_a
    orw_ [h1, h2, h3]; orefl
  have hvb : Thm env Δ (ev (histAt (sndC (divC 4 (leq (var 0) (num 1))))) [n, hist levStep n] =ₒ levT b) := by
    have h1 := ev_histAt (p := sndC (divC 4 (leq (var 0) (num 1)))) hn (by otype : Tm env Δ (hist levStep n))
    have h2 : Thm env Δ (ev (sndC (divC 4 (leq (var 0) (num 1)))) [n, hist levStep n] =ₒ b) := by
      orw_ [ev_sndC (by otype : Tms env Δ [n, hist levStep n]), hdivC, snd_pair ha hb]
    have h3 := nth_hist_lt Obj.bnd_levStep hb hn hlt_b
    orw_ [h1, h2, h3]; orefl
  have hmul_pos : Thm env Δ (zero <ₒ mul (levT a) (levT b)) := by
    refine cases_zero_succ (by otype : Tm env Δ (mul (levT a) (levT b))) (by otype) ?_ ?_
    · ointro_c hz; olift_c hpos; olift_c hstep2; olift_c hva; olift_c hvb
      ohave hmul0 : (ev (mulP (histAt (fstC (divC 4 (leq (var 0) (num 1)))))
          (histAt (sndC (divC 4 (leq (var 0) (num 1)))))) [n.lift, hist levStep n.lift] =ₒ zero) := by
        orw_ [ev_mulP (by otype : Tms env _ [n.lift, hist levStep n.lift]), hva, hvb, hz]
      have hstep3 := otrans hstep2 (ev_ifz_zero rfl (by otype : Tms env _ [n.lift, hist levStep n.lift]) hmul0)
      rw [ev_num, lit_zero] at hstep3
      dsimp only [n, x, tagT] at hstep3; onorm_c at hstep3
      orw_ [hstep3] at hpos
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype)
    · ointro_c; ointro_c hS; orw_ [hS]; exact zero_lt_S (by otype)
  exact mul_pos_both (by otype) (by otype) hmul_pos

private theorem levT_imax_pos {Δ : List VExpr} {a b : VExpr}
    (ha : Tm env Δ a) (hb : Tm env Δ b)
    (hpos : Thm env Δ (zero <ₒ levT (tagT 4 3 (pair a b)))) :
    Thm env Δ (zero <ₒ levT a) ∧ Thm env Δ (zero <ₒ levT b) := by
  let x := pair a b
  let n := tagT 4 3 x
  have hx : Tm env Δ x := by otype
  have hn : Tm env Δ n := by otype
  have hlt_a : Thm env Δ (a <ₒ n) := lt_of_le_of_lt ha hx hn (fst_le_pair_ ha hb) (lt_tag (by decide) hx (litTy 2))
  have hlt_b : Thm env Δ (b <ₒ n) := lt_of_le_of_lt hb hx hn (snd_le_pair_ ha hb) (lt_tag (by decide) hx (litTy 2))
  have hposN : Thm env Δ (n =ₒ S (add (mul (lit 4) x) (lit 2))) := by
    unfold n tagT; rw [show lit 3 = S (lit 2) from rfl]; orw_ [add_succ]
  have hsub : Thm env Δ (sub n (lit 1) =ₒ tagT 4 2 x) := by
    orw_ [hposN, sub_one_succ]
  have hmod : Thm env Δ (mod 4 (sub n (lit 1)) =ₒ lit 2) := by
    orw_ [hsub, mod_tag (k := 4) (by decide) hx (litTy 2) (lit_lt (by decide))]
  have hdiv : Thm env Δ (div 4 (sub n (lit 1)) =ₒ x) := by
    orw_ [hsub, div_tag (k := 4) (by decide) hx (litTy 2) (lit_lt (by decide))]
  have hl2 : Tms env Δ [n, hist levStep n] := by otype
  have h0s : Thm env Δ (ev (var 0) [n, hist levStep n] =ₒ S (add (mul (lit 4) x) (lit 2))) := by
    rw [ev_var]; simp only [List.getD_cons_zero]; exact hposN
  have hstep := otrans (levT_eq hn) (ev_ifz_succ (f := levStep) rfl hl2 (by otype) h0s)
  have ht2 : Thm env Δ (ev (modC 4 (leq (var 0) (num 1))) [n, hist levStep n] =ₒ lit 2) := by
    orw_ [ev_modC, ev_leq rfl]; exact otrans (osymm (mod_eq (by otype))) hmod
  have hstep1 := otrans hstep (ev_ifz_succ rfl hl2 (litTy 1) ht2)
  have heqz1 : Thm env Δ (ev (eqz (modC 4 (leq (var 0) (num 1))) (num 1)) [n, hist levStep n] =ₒ lit 1) := by
    orw_ [ev_eqz, ht2, lit_sub 1 2, lit_sub 2 1, zero_add (litTy 1)]
  have hstep2 := otrans hstep1 (ev_ifz_succ rfl hl2 Obj.zeroTy heqz1)
  have heqz2 : Thm env Δ (ev (eqz (modC 4 (leq (var 0) (num 1))) (num 2)) [n, hist levStep n] =ₒ zero) := by
    orw_ [ev_eqz, ht2, sub_self (litTy 2), add_zero Obj.zeroTy]
  have hstep3 := otrans hstep2 (ev_ifz_zero rfl hl2 heqz2)
  have hdivC : Thm env Δ (ev (divC 4 (leq (var 0) (num 1))) [n, hist levStep n] =ₒ x) := by
    orw_ [ev_divC, ev_leq rfl]; exact otrans (osymm (div_eq (by otype))) hdiv
  have hva : Thm env Δ (ev (histAt (fstC (divC 4 (leq (var 0) (num 1))))) [n, hist levStep n] =ₒ levT a) := by
    have h1 := ev_histAt (p := fstC (divC 4 (leq (var 0) (num 1)))) hn (by otype : Tm env Δ (hist levStep n))
    have h2 : Thm env Δ (ev (fstC (divC 4 (leq (var 0) (num 1)))) [n, hist levStep n] =ₒ a) := by
      orw_ [ev_fstC (by otype : Tms env Δ [n, hist levStep n]), hdivC, fst_pair ha hb]
    have h3 := nth_hist_lt Obj.bnd_levStep ha hn hlt_a
    orw_ [h1, h2, h3]; orefl
  have hvb : Thm env Δ (ev (histAt (sndC (divC 4 (leq (var 0) (num 1))))) [n, hist levStep n] =ₒ levT b) := by
    have h1 := ev_histAt (p := sndC (divC 4 (leq (var 0) (num 1)))) hn (by otype : Tm env Δ (hist levStep n))
    have h2 : Thm env Δ (ev (sndC (divC 4 (leq (var 0) (num 1)))) [n, hist levStep n] =ₒ b) := by
      orw_ [ev_sndC (by otype : Tms env Δ [n, hist levStep n]), hdivC, snd_pair ha hb]
    have h3 := nth_hist_lt Obj.bnd_levStep hb hn hlt_b
    orw_ [h1, h2, h3]; orefl
  have hmul_pos : Thm env Δ (zero <ₒ mul (levT a) (levT b)) := by
    refine cases_zero_succ (by otype : Tm env Δ (mul (levT a) (levT b))) (by otype) ?_ ?_
    · ointro_c hz; olift_c hpos; olift_c hstep3; olift_c hva; olift_c hvb
      ohave hmul0 : (ev (mulP (histAt (fstC (divC 4 (leq (var 0) (num 1)))))
          (histAt (sndC (divC 4 (leq (var 0) (num 1)))))) [n.lift, hist levStep n.lift] =ₒ zero) := by
        orw_ [ev_mulP (by otype : Tms env _ [n.lift, hist levStep n.lift]), hva, hvb, hz]
      have hstep4 := otrans hstep3 (ev_ifz_zero rfl (by otype : Tms env _ [n.lift, hist levStep n.lift]) hmul0)
      rw [ev_num, lit_zero] at hstep4
      dsimp only [n, x, tagT] at hstep4; onorm_c at hstep4
      orw_ [hstep4] at hpos
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype)
    · ointro_c; ointro_c hS; orw_ [hS]; exact zero_lt_S (by otype)
  exact mul_pos_both (by otype) (by otype) hmul_pos

private theorem levT_param_zero {Δ : List VExpr} {x : VExpr} (hx : Tm env Δ x) :
    Thm env Δ (levT (S (tagT 4 3 x)) =ₒ zero) := by
  let n := S (tagT 4 3 x)
  have hn : Tm env Δ n := by otype
  have hsub : Thm env Δ (sub n (lit 1) =ₒ tagT 4 3 x) := sub_one_succ (by otype)
  have hmod : Thm env Δ (mod 4 (sub n (lit 1)) =ₒ lit 3) := by
    orw_ [hsub, mod_tag (k := 4) (by decide) hx (litTy 3) (lit_lt (by decide))]
  have hl2 : Tms env Δ [n, hist levStep n] := by otype
  have h0s : Thm env Δ (ev (var 0) [n, hist levStep n] =ₒ S (tagT 4 3 x)) := by
    rw [ev_var]; simp only [List.getD_cons_zero]; orefl
  have hstep := otrans (levT_eq hn) (ev_ifz_succ (f := levStep) rfl hl2 (by otype) h0s)
  have ht3 : Thm env Δ (ev (modC 4 (leq (var 0) (num 1))) [n, hist levStep n] =ₒ lit 3) := by
    orw_ [ev_modC, ev_leq rfl]; exact otrans (osymm (mod_eq (by otype))) hmod
  have hstep1 := otrans hstep (ev_ifz_succ rfl hl2 (litTy 2) ht3)
  have heqz1 : Thm env Δ (ev (eqz (modC 4 (leq (var 0) (num 1))) (num 1)) [n, hist levStep n] =ₒ lit 2) := by
    orw_ [ev_eqz, ht3, lit_sub 1 3, lit_sub 3 1, zero_add (litTy 2)]
  have hstep2 := otrans hstep1 (ev_ifz_succ rfl hl2 (litTy 1) heqz1)
  have heqz2 : Thm env Δ (ev (eqz (modC 4 (leq (var 0) (num 1))) (num 2)) [n, hist levStep n] =ₒ lit 1) := by
    orw_ [ev_eqz, ht3, lit_sub 2 3, lit_sub 3 2, zero_add (litTy 1)]
  have hstep3 := otrans hstep2 (ev_ifz_succ rfl hl2 Obj.zeroTy heqz2)
  rw [ev_num, lit_zero] at hstep3
  exact hstep3

/-- Any encoded `VLevel` with `0 < levT l` is closed (has no `.param`), hence fixed by `instL1LvlT`. -/
theorem levT_pos_imp_instL1LvlT_self_c :
    Thm env [] (∀ₒ l, ∀ₒ v, zero <ₒ levT l →ₒ instL1LvlT l v =ₒ l) := by
  refine Thm.sind (P := ∀ₒ v, zero <ₒ levT (.bvar 1) →ₒ instL1LvlT (.bvar 1) v =ₒ .bvar 1) (by otype) ?_
  unfold below; onorm_c
  ointro_c ih; ointro_c; ointro_c hpos
  -- ctx: 0: hpos, 1: v, 2: ih, 3: l
  refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
  · ointro_c hl0
    orw_ [hl0, instL1LvlT_zero (by otype)]
  · ointro_c; ointro_c hlS
    olift_c ih; olift_c hpos
    -- ctx: 0: hlS (l = S m), 1: m, 2: hpos, 3: v, 4: ih, 5: l
    ohave hdm : (.bvar 1 =ₒ add (mul (lit 4) (div 4 (.bvar 1))) (mod 4 (.bvar 1)) ∧ₒ mod 4 (.bvar 1) <ₒ lit 4) :=
      div_mod_spec (k := 4) (by decide) (by otype)
    ohave hm_decomp : (.bvar 1 =ₒ add (mul (lit 4) (div 4 (.bvar 1))) (mod 4 (.bvar 1))) :=
      Thm.conjE1 (by otype) (by otype) hdm
    ohave hlt4 : (mod 4 (.bvar 1) <ₒ lit 4) := Thm.conjE2 (by otype) (by otype) hdm
    refine cases_zero_succ (by otype : Tm env _ (mod 4 (.bvar 1))) (by otype) ?_ ?_
    · -- r = 0: succ x
      ointro_c hr0; olift_c hlS; olift_c ih; olift_c hpos; olift_c hm_decomp
      orw_ [hr0, add_zero (by otype)] at hm_decomp
      ohave hl_eq : (.bvar 6 =ₒ tagT 4 1 (div 4 (.bvar 2))) := by
        refine otrans hlS (otrans (S_congr (by otype) (by otype) hm_decomp) ?_)
        unfold tagT; rw [show lit 1 = S zero from rfl]; orw_ [add_succ, add_zero]
      orw_ [hl_eq] at hpos
      ohave hx_pos : (zero <ₒ levT (div 4 (.bvar 2))) := by
        refine cases_zero_succ (by otype : Tm env _ (levT (div 4 (.bvar 2)))) (by otype) ?_ ?_
        · ointro_c hz; olift_c hpos
          orw_ [levT_succ (by otype), hz, ifzT_zero] at hpos
          exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype)
        · ointro_c; ointro_c hS; orw_ [hS]; exact zero_lt_S (by otype)
      ohave hx_lt : (div 4 (.bvar 2) <ₒ .bvar 6) := by
        orw_ [hl_eq]; exact lt_tag (by decide) (by otype) (litTy 0)
      have h1 := Thm.allE ih (by otype : Tm env _ (div 4 (.bvar 2))); onorm_c at h1
      have h2 := Thm.allE (h1.mp hx_lt) (by otype : Tm env _ (.bvar 4)); onorm_c at h2
      have hrec := h2.mp hx_pos
      orw_ [hl_eq, instL1LvlT_succ (by otype) (by otype), hrec]
    · ointro_c; ointro_c hrS
      olift_c hlS; olift_c ih; olift_c hpos; olift_c hm_decomp; olift_c hlt4
      refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
      · -- r = 1: max (fst x) (snd x)
        ointro_c hr1; olift_c hlS; olift_c ih; olift_c hpos; olift_c hm_decomp; olift_c hrS
        orw_ [hr1] at hrS; orw_ [hrS] at hm_decomp
        ohave hl_eq : (.bvar 8 =ₒ tagT 4 2 (pair (fst (div 4 (.bvar 4))) (snd (div 4 (.bvar 4))))) := by
          refine otrans hlS (otrans (S_congr (by otype) (by otype) hm_decomp) ?_)
          unfold tagT; rw [show lit 2 = S (S zero) from rfl]; orw_ [Obj.pair_fst_snd (by otype), ← add_succ]
        orw_ [hl_eq] at hpos
        obtain ⟨ha_pos, hb_pos⟩ := levT_max_pos (by otype) (by otype) hpos
        ohave hx_lt : (div 4 (.bvar 4) <ₒ .bvar 8) := by
          orw_ [hl_eq, Obj.pair_fst_snd (by otype)]; exact lt_tag (by decide) (by otype) (litTy 1)
        have ha_lt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hx_lt
        have hb_lt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hx_lt
        have h1a := Thm.allE ih (by otype : Tm env _ (fst (div 4 (.bvar 4)))); onorm_c at h1a
        have h2a := Thm.allE (h1a.mp ha_lt) (by otype : Tm env _ (.bvar 6)); onorm_c at h2a
        have h1b := Thm.allE ih (by otype : Tm env _ (snd (div 4 (.bvar 4)))); onorm_c at h1b
        have h2b := Thm.allE (h1b.mp hb_lt) (by otype : Tm env _ (.bvar 6)); onorm_c at h2b
        orw_ [hl_eq, instL1LvlT_max (by otype) (by otype) (by otype), h2a.mp ha_pos, h2b.mp hb_pos]
      · ointro_c; ointro_c hrSS
        olift_c hlS; olift_c ih; olift_c hpos; olift_c hm_decomp; olift_c hrS; olift_c hlt4
        refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
        · -- r = 2: imax (fst x) (snd x)
          ointro_c hr2; olift_c hlS; olift_c ih; olift_c hpos; olift_c hm_decomp; olift_c hrS; olift_c hrSS
          orw_ [hr2] at hrSS; orw_ [hrSS] at hrS; orw_ [hrS] at hm_decomp
          ohave hl_eq : (.bvar 10 =ₒ tagT 4 3 (pair (fst (div 4 (.bvar 6))) (snd (div 4 (.bvar 6))))) := by
            refine otrans hlS (otrans (S_congr (by otype) (by otype) hm_decomp) ?_)
            unfold tagT; rw [show lit 3 = S (S (S zero)) from rfl]; orw_ [Obj.pair_fst_snd (by otype), ← add_succ]
          orw_ [hl_eq] at hpos
          obtain ⟨ha_pos, hb_pos⟩ := levT_imax_pos (by otype) (by otype) hpos
          ohave hx_lt : (div 4 (.bvar 6) <ₒ .bvar 10) := by
            orw_ [hl_eq, Obj.pair_fst_snd (by otype)]; exact lt_tag (by decide) (by otype) (litTy 2)
          have ha_lt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hx_lt
          have hb_lt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hx_lt
          have h1a := Thm.allE ih (by otype : Tm env _ (fst (div 4 (.bvar 6)))); onorm_c at h1a
          have h2a := Thm.allE (h1a.mp ha_lt) (by otype : Tm env _ (.bvar 8)); onorm_c at h2a
          have h1b := Thm.allE ih (by otype : Tm env _ (snd (div 4 (.bvar 6)))); onorm_c at h1b
          have h2b := Thm.allE (h1b.mp hb_lt) (by otype : Tm env _ (.bvar 8)); onorm_c at h2b
          ohave hl_eq' : (.bvar 10 =ₒ imaxLT (fst (div 4 (.bvar 6))) (snd (div 4 (.bvar 6)))) := hl_eq
          orw_ [hl_eq', instL1LvlT_imax (by otype) (by otype) (by otype), h2a.mp ha_pos, h2b.mp hb_pos]
        · ointro_c; ointro_c hrSSS
          olift_c hlS; olift_c hpos; olift_c hm_decomp; olift_c hrS; olift_c hrSS; olift_c hlt4
          refine cases_zero_succ (by otype : Tm env _ (.bvar 1)) (by otype) ?_ ?_
          · -- r = 3: param x → levT = 0, contradiction!
            ointro_c hr3; olift_c hlS; olift_c hpos; olift_c hm_decomp; olift_c hrS; olift_c hrSS; olift_c hrSSS
            orw_ [hr3] at hrSSS; orw_ [hrSSS] at hrSS; orw_ [hrSS] at hrS; orw_ [hrS] at hm_decomp
            orw_ [hlS, hm_decomp] at hpos
            ohave h0 : (levT (S (tagT 4 3 (div 4 (.bvar 8)))) =ₒ zero) := levT_param_zero (by otype)
            have h0' : Thm env _ (ev levC [S (add (mul (lit 4) (app2 (fn (divC 4 (var 0))) zero (.bvar 8))) (S (S (S zero))))] =ₒ zero) := h0
            orw_ [h0'] at hpos
            exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype)
          · -- r ≥ 4: contradicts r < 4
            ointro_c; ointro_c hr4; olift_c hrS; olift_c hrSS; olift_c hrSSS; olift_c hlt4
            orw_ [hr4] at hrSSS; orw_ [hrSSS] at hrSS; orw_ [hrSS] at hrS; orw_ [hrS] at hlt4
            have h1 := le_of_succ_le_succ (by otype) (litTy 3) hlt4
            have h2 := le_of_succ_le_succ (by otype) (litTy 2) h1
            have h3 := le_of_succ_le_succ (by otype) (litTy 1) h2
            have h4 := le_of_succ_le_succ (by otype) Obj.zeroTy h3
            exact Thm.exfalso (not_lt_zero (by otype) h4) (by otype)

theorem levT_pos_imp_instL1LvlT_self {Γ : List VExpr} {l v : VExpr} (hl : Tm env Γ l) (hv : Tm env Γ v)
    (hpos : Thm env Γ (zero <ₒ levT l)) : Thm env Γ (instL1LvlT l v =ₒ l) := by
  have s := Thm.allE (Thm.allE (levT_pos_imp_instL1LvlT_self_c (env := env)).weak0 hl) hv
  onorm_c at s; exact s.mp hpos

end LevInstL1

/-! ### Part 2: `lsPosT`, `HygieneT`, and `CtxHygieneT` -/

def lsPosBody : VExpr :=
  ifzT (.bvar 1) zero
    (add (ifzT (levT (hdL (.bvar 1))) (lit 1) zero)
         (.app (.app (.bvar 2) (tlL (.bvar 1))) zero))

def lsPosStep : VExpr := .lam fn2Ty (.lam nat (.lam nat lsPosBody))

/-- `0` iff every encoded level in list `ls` satisfies `0 < levT l`. -/
def lsPosT (ls : VExpr) : VExpr := srecFn lsPosStep ls zero

def hygieneBody : VExpr :=
  disp7 (mod 7 (.bvar 1))
    zero
    (ifzT (levT (div 7 (.bvar 1))) (lit 1) zero)
    (add (ifzT (fst (div 7 (.bvar 1))) (lit 1) zero) (lsPosT (snd (div 7 (.bvar 1)))))
    (add (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) zero)
         (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) zero))
    (add (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) zero)
         (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) zero))
    (add (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) zero)
         (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) zero))
    (.app (.app (.bvar 2) (snd (snd (div 7 (.bvar 1))))) zero)

def hygieneStep : VExpr := .lam fn2Ty (.lam nat (.lam nat hygieneBody))

/-- `0` iff `e` contains no `.const .anonymous _` (`c = 0`) and every `VLevel` occurring in any
`sortE` or `constE` has `0 < levT l`. -/
def HygieneT (e : VExpr) : VExpr := srecFn hygieneStep e zero

/-- Context-level hygiene: every looked-up binding in `g` has `HygieneT U = 0`. -/
def CtxHygieneT (g : VExpr) : VExpr :=
  ∀ₒ i, ∀ₒ U, lookT g.lift.lift i =ₒ S U →ₒ HygieneT U =ₒ zero

section HygieneSimpTy

private theorem inert_lsPosStep : Inert lsPosStep :=
  inert_of_lift1_eq (by
    simp only [lsPosStep, lsPosBody, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, ifzT_liftN,
      zero_liftN, add_liftN, levT_liftN, hdL_liftN, tlL_liftN, lit_liftN,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem lsPosT_liftN {ls : VExpr} {m k : Nat} :
    (lsPosT ls).liftN m k = lsPosT (ls.liftN m k) := by
  simp only [lsPosT, srecFn_liftN inert_lsPosStep, zero_liftN]

@[obj_simp] theorem lsPosT_inst {ls x : VExpr} {k : Nat} :
    (lsPosT ls).inst x k = lsPosT (ls.inst x k) := by
  simp only [lsPosT, srecFn_inst inert_lsPosStep, zero_inst]

private theorem inert_hygieneStep : Inert hygieneStep :=
  inert_of_lift1_eq (by
    simp only [hygieneStep, hygieneBody, div, mod, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN,
      disp7_liftN, ifzT_liftN, levT_liftN, lsPosT_liftN, lit_liftN, zero_liftN, add_liftN,
      app2_liftN, fn_liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem HygieneT_liftN {e : VExpr} {m k : Nat} :
    (HygieneT e).liftN m k = HygieneT (e.liftN m k) := by
  simp only [HygieneT, srecFn_liftN inert_hygieneStep, zero_liftN]

@[obj_simp] theorem HygieneT_inst {e x : VExpr} {k : Nat} :
    (HygieneT e).inst x k = HygieneT (e.inst x k) := by
  simp only [HygieneT, srecFn_inst inert_hygieneStep, zero_inst]

@[obj_simp] theorem CtxHygieneT_liftN {g : VExpr} {m k : Nat} :
    (CtxHygieneT g).liftN m k = CtxHygieneT (g.liftN m k) := by
  simp only [CtxHygieneT, all_liftN_nr, imp_liftN, EqN_liftN, lookT_liftN, S_liftN_nr,
    HygieneT_liftN, zero_liftN, VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar,
    Nat.zero_lt_succ, show 1 < k + 1 + 1 by omega, ite_true]

@[obj_simp] theorem CtxHygieneT_inst {g x : VExpr} {k : Nat} :
    (CtxHygieneT g).inst x k = CtxHygieneT (g.inst x k) := by
  simp only [CtxHygieneT, all_inst_nr, imp_inst, EqN_inst, lookT_inst, S_inst_nr,
    HygieneT_inst, zero_inst, VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar,
    Nat.zero_lt_succ, show 1 < k + 1 + 1 by omega, ite_true]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

private theorem lsPosBody_ty {Δ : List VExpr} : Tm env (nat :: nat :: fn2Ty :: Δ) lsPosBody := by
  unfold lsPosBody
  exact ifzTTy (by otype) Obj.zeroTy (addTy (ifzTTy (by otype) (litTy 1) Obj.zeroTy)
    (app2_bvar2_ty (by otype) Obj.zeroTy))

private theorem lsPosStep_ty : env.HasType [] lsPosStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT lsPosBody_ty))

theorem lsPosTTy {ls : VExpr} (hls : Tm env Γ ls) : Tm env Γ (lsPosT ls) :=
  srecFn_ty lsPosStep_ty hls Obj.zeroTy

private theorem hygieneBody_ty {Δ : List VExpr} : Tm env (nat :: nat :: fn2Ty :: Δ) hygieneBody := by
  unfold hygieneBody
  exact disp7Ty (by otype) Obj.zeroTy
    (ifzTTy (by otype) (litTy 1) Obj.zeroTy)
    (addTy (ifzTTy (by otype) (litTy 1) Obj.zeroTy) (lsPosTTy (by otype)))
    (addTy (app2_bvar2_ty (by otype) Obj.zeroTy) (app2_bvar2_ty (by otype) Obj.zeroTy))
    (addTy (app2_bvar2_ty (by otype) Obj.zeroTy) (app2_bvar2_ty (by otype) Obj.zeroTy))
    (addTy (app2_bvar2_ty (by otype) Obj.zeroTy) (app2_bvar2_ty (by otype) Obj.zeroTy))
    (app2_bvar2_ty (by otype) Obj.zeroTy)

private theorem hygieneStep_ty : env.HasType [] hygieneStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT hygieneBody_ty))

theorem HygieneTTy {e : VExpr} (he : Tm env Γ e) : Tm env Γ (HygieneT e) :=
  srecFn_ty hygieneStep_ty he Obj.zeroTy

end Ty

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine lsPosTTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine HygieneTTy ?_) <;> otype))

theorem CtxHygieneT_ty {env : Typing} [ObjEnv env] {Γ : List VExpr} {g : VExpr} (hg : Tm env Γ g) :
    env.HasType Γ (CtxHygieneT g) (.sort .zero) := by
  unfold CtxHygieneT; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine CtxHygieneT_ty ?_) <;> otype))

end HygieneSimpTy

/-! ### Part 3: Unfolding and Structural Properties of `lsPosT` and `HygieneT` -/

section HygieneLaws
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

private theorem add_eq_zero_both {Δ : List VExpr} {a b : VExpr}
    (ha : Tm env Δ a) (hb : Tm env Δ b) (h : Thm env Δ (add a b =ₒ zero)) :
    Thm env Δ (a =ₒ zero) ∧ Thm env Δ (b =ₒ zero) :=
  (add_eq_zero_iff ha hb).1 h

private theorem pos_of_ifz_one_zero {Δ : List VExpr} {x : VExpr} (hx : Tm env Δ x)
    (h : Thm env Δ (ifzT x (lit 1) zero =ₒ zero)) : Thm env Δ (zero <ₒ x) := by
  refine cases_zero_succ hx (by otype) ?_ ?_
  · ointro_c hz; olift_c h
    orw_ [hz, ifzT_zero] at h
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h) (by otype)
  · ointro_c; ointro_c hS; orw_ [hS]; exact zero_lt_S (by otype)

private theorem ifz_one_zero_of_pos {Δ : List VExpr} {x : VExpr} (hx : Tm env Δ x)
    (h : Thm env Δ (zero <ₒ x)) : Thm env Δ (ifzT x (lit 1) zero =ₒ zero) := by
  refine cases_zero_succ hx (by otype) ?_ ?_
  · ointro_c hz; olift_c h
    orw_ [hz] at h
    exact Thm.exfalso (not_lt_zero Obj.zeroTy h) (by otype)
  · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]

private theorem app0_fn2_ty_ {Δ : List VExpr} {f a : VExpr}
    (hf : env.HasType Δ f fn2Ty) (ha : Tm env Δ a) :
    Tm env Δ (.app (.app f a) zero) :=
  .app' (.app' hf ha rfl) Obj.zeroTy rfl

private theorem lsPosBody_inst_red {f e γ : VExpr} :
    ((lsPosBody.inst f 2).inst e 1).inst γ 0 =
      ifzT e zero (add (ifzT (levT (hdL e)) (lit 1) zero) (.app (.app f (tlL e)) zero)) := by
  simp only [lsPosBody, ifzT_inst, zero_inst, add_inst, levT_inst, hdL_inst, tlL_inst,
    lit_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
    ite_true, ite_false, inst_lift, inst_inst_liftN2]

private theorem hygieneBody_inst_red {f e γ : VExpr} :
    ((hygieneBody.inst f 2).inst e 1).inst γ 0 =
      disp7 (mod 7 e)
        zero
        (ifzT (levT (div 7 e)) (lit 1) zero)
        (add (ifzT (fst (div 7 e)) (lit 1) zero) (lsPosT (snd (div 7 e))))
        (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
        (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
        (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
        (.app (.app f (snd (snd (div 7 e)))) zero) := by
  simp only [hygieneBody, div, mod, disp7_inst, ifzT_inst, levT_inst, lsPosT_inst,
    lit_inst, zero_inst, add_inst, app2_inst, fn_inst, VExpr.inst, instVar,
    Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, inst_lift, inst_inst_liftN2]

theorem lsPosT_unfold {ls : VExpr} (hls : Tm env Γ ls) :
    Thm env Γ (lsPosT ls =ₒ ifzT ls zero (add (ifzT (levT (hdL ls)) (lit 1) zero) (lsPosT (tlL ls)))) := by
  have hext : ∀ {Δ : List VExpr} {f g e γ : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ γ →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ γ', .app (.app f.lift.lift e') γ' =ₒ .app (.app g.lift.lift e') γ') →
      Thm env Δ (.app (.app (.app lsPosStep f) e) γ =ₒ .app (.app (.app lsPosStep g) e) γ) := by
    intro Δ f g e γ hf hg he hγ hagree
    have bf := beta_srecFn lsPosBody_ty hf he hγ; rw [lsPosBody_inst_red] at bf
    have bg := beta_srecFn lsPosBody_ty hg he hγ; rw [lsPosBody_inst_red] at bg
    have hft0 : Tm env Δ (ifzT e zero (add (ifzT (levT (hdL e)) (lit 1) zero) (.app (.app f (tlL e)) zero))) :=
      ifzTTy he Obj.zeroTy (addTy (by otype) (app0_fn2_ty_ hf (by otype)))
    have hgt0 : Tm env Δ (ifzT e zero (add (ifzT (levT (hdL e)) (lit 1) zero) (.app (.app g (tlL e)) zero))) :=
      ifzTTy he Obj.zeroTy (addTy (by otype) (app0_fn2_ty_ hg (by otype)))
    have hmid : Thm env Δ (ifzT e zero (add (ifzT (levT (hdL e)) (lit 1) zero) (.app (.app f (tlL e)) zero)) =ₒ
        ifzT e zero (add (ifzT (levT (hdL e)) (lit 1) zero) (.app (.app g (tlL e)) zero))) := by
      refine cases_zero_succ he (EqNTy hft0 hgt0) ?_ ?_
      · ointro_c hz
        have hf1 : env.HasType ((e =ₒ zero) :: Δ) f.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf.weak (B := e =ₒ zero)
        have hg1 : env.HasType ((e =ₒ zero) :: Δ) g.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hg.weak (B := e =ₒ zero)
        have hft : Tm env ((e =ₒ zero) :: Δ) (add (ifzT (levT (hdL e.lift)) (lit 1) zero) (.app (.app f.lift (tlL e.lift)) zero)) :=
          addTy (by otype) (app0_fn2_ty_ hf1 (by otype))
        have hgt : Tm env ((e =ₒ zero) :: Δ) (add (ifzT (levT (hdL e.lift)) (lit 1) zero) (.app (.app g.lift (tlL e.lift)) zero)) :=
          addTy (by otype) (app0_fn2_ty_ hg1 (by otype))
        have h1 := ifzT_eq_zero (weakNat he) Obj.zeroTy hft hz
        have h2 := ifzT_eq_zero (weakNat he) Obj.zeroTy hgt hz
        exact Thm.trans (ifzTTy (weakNat he) Obj.zeroTy hft) Obj.zeroTy (ifzTTy (weakNat he) Obj.zeroTy hgt) h1
          (Thm.symm (ifzTTy (weakNat he) Obj.zeroTy hgt) Obj.zeroTy h2)
      · ointro_c; ointro_c hS; olift_c hagree
        have hf2 : env.HasType ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) f.lift.lift fn2Ty := by
          simpa only [inert_fn2Ty.liftN, VExpr.lift] using (hf.weak (B := nat)).weak (B := e.lift =ₒ S (.bvar 0))
        have hg2 : env.HasType ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) g.lift.lift fn2Ty := by
          simpa only [inert_fn2Ty.liftN, VExpr.lift] using (hg.weak (B := nat)).weak (B := e.lift =ₒ S (.bvar 0))
        ohave htl_lt : (tlL e.lift.lift <ₒ e.lift.lift) := by
          orw_ [hS]; unfold tlL; orw_ [sub_one_succ (by otype)]
          exact lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (lt_succ (by otype))
        have hrec := agree_at (by otype) Obj.zeroTy hagree htl_lt
        have hft : Tm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (add (ifzT (levT (hdL e.lift.lift)) (lit 1) zero) (.app (.app f.lift.lift (tlL e.lift.lift)) zero)) :=
          addTy (by otype) (app0_fn2_ty_ hf2 (by otype))
        have hgt : Tm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (add (ifzT (levT (hdL e.lift.lift)) (lit 1) zero) (.app (.app g.lift.lift (tlL e.lift.lift)) zero)) :=
          addTy (by otype) (app0_fn2_ty_ hg2 (by otype))
        have h1 := ifzT_eq_succ (weakNat (weakNat he)) (by otype) Obj.zeroTy hft hS
        have h2 := ifzT_eq_succ (weakNat (weakNat he)) (by otype) Obj.zeroTy hgt hS
        have hhd_t : Tm env ((e.lift =ₒ S (.bvar 0)) :: nat :: Δ) (ifzT (levT (hdL e.lift.lift)) (lit 1) zero) := by otype
        have hadd := add_congr hhd_t (app0_fn2_ty_ hf2 (by otype)) hhd_t (app0_fn2_ty_ hg2 (by otype))
          (Thm.refl hhd_t) hrec
        exact Thm.trans (ifzTTy (weakNat (weakNat he)) Obj.zeroTy hft) hft (ifzTTy (weakNat (weakNat he)) Obj.zeroTy hgt) h1
          (Thm.trans hft hgt (ifzTTy (weakNat (weakNat he)) Obj.zeroTy hgt) hadd
            (Thm.symm (ifzTTy (weakNat (weakNat he)) Obj.zeroTy hgt) hgt h2))
    exact Thm.trans (srecStep_app_ty lsPosStep_ty hf he hγ) hft0 (srecStep_app_ty lsPosStep_ty hg he hγ) bf
      (Thm.trans hft0 hgt0 (srecStep_app_ty lsPosStep_ty hg he hγ) hmid (Thm.symm (srecStep_app_ty lsPosStep_ty hg he hγ) hgt0 bg))
  have huf := srecFn_unfold inert_lsPosStep lsPosStep_ty hext hls Obj.zeroTy
  have hlam : env.HasType Γ (srecFnLam lsPosStep) fn2Ty := srecFnLam_ty lsPosStep_ty
  have b1 := beta_srecFn lsPosBody_ty hlam hls Obj.zeroTy; rw [lsPosBody_inst_red] at b1
  have hst := srecStep_app_ty lsPosStep_ty hlam hls Obj.zeroTy
  have hhd_t : Tm env Γ (ifzT (levT (hdL ls)) (lit 1) zero) := by otype
  have hl_tl := app0_fn2_ty_ hlam (by otype : Tm env Γ (tlL ls))
  have hr_tl : Tm env Γ (lsPosT (tlL ls)) := by otype
  have hadd_l := addTy hhd_t hl_tl
  have hadd_r := addTy hhd_t hr_tl
  have hif_l := ifzTTy hls Obj.zeroTy hadd_l
  have hif_r := ifzTTy hls Obj.zeroTy hadd_r
  have huf2 := Thm.trans (lsPosTTy hls) hst hif_l huf b1
  have happ := srecLam_app inert_lsPosStep lsPosStep_ty (by otype : Tm env Γ (tlL ls)) Obj.zeroTy
  have hadd := add_congr hhd_t hl_tl hhd_t hr_tl (Thm.refl hhd_t) happ
  have hif := ifzT_congr hls Obj.zeroTy Obj.zeroTy hadd_l hadd_r (Thm.refl Obj.zeroTy) hadd
  exact Thm.trans (lsPosTTy hls) hif_l hif_r huf2 hif

theorem lsPosT_zero : Thm env Γ (lsPosT zero =ₒ zero) := by
  orw_ [lsPosT_unfold Obj.zeroTy, ifzT_zero]

theorem lsPosT_cons {l ls : VExpr} (hl : Tm env Γ l) (hls : Tm env Γ ls) :
    Thm env Γ (lsPosT (S (pair l ls)) =ₒ add (ifzT (levT l) (lit 1) zero) (lsPosT ls)) := by
  orw_ [lsPosT_unfold (by otype), ifzT_succ, hdL_cons hl hls, tlL_cons hl hls]

theorem instL1LsT_self_of_lsPosT_c :
    Thm env [] (∀ₒ ls, ∀ₒ v, lsPosT ls =ₒ zero →ₒ instL1LsT ls v =ₒ ls) := by
  refine Thm.sind (P := ∀ₒ v, lsPosT (.bvar 1) =ₒ zero →ₒ instL1LsT (.bvar 1) v =ₒ .bvar 1) (by otype) ?_
  unfold below; onorm_c
  ointro_c ih; ointro_c; ointro_c h0
  refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, instL1LsT_zero (by otype)]
  · ointro_c; ointro_c hS; olift_c ih; olift_c h0
    ohave hls_eq : (.bvar 5 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by
      orw_ [hS, Obj.pair_fst_snd (by otype)]
    orw_ [hls_eq, lsPosT_cons (by otype) (by otype)] at h0
    obtain ⟨h1, h2⟩ := add_eq_zero_both (by otype) (by otype) h0
    have hl_pos := pos_of_ifz_one_zero (by otype) h1
    have hl_fix := levT_pos_imp_instL1LvlT_self (by otype) (by otype : Tm env _ (.bvar 3)) hl_pos
    ohave hlt : (snd (.bvar 1) <ₒ .bvar 5) := by
      orw_ [hS]; exact lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (lt_succ (by otype))
    have s1 := Thm.allE ih (by otype : Tm env _ (snd (.bvar 1))); onorm_c at s1
    have s2 := Thm.allE (s1.mp hlt) (by otype : Tm env _ (.bvar 3)); onorm_c at s2
    have htl_fix := s2.mp h2
    orw_ [hls_eq, instL1LsT_cons (by otype) (by otype) (by otype), hl_fix, htl_fix]

theorem instL1LsT_self_of_lsPosT {ls v : VExpr} (hls : Tm env Γ ls) (hv : Tm env Γ v)
    (h0 : Thm env Γ (lsPosT ls =ₒ zero)) : Thm env Γ (instL1LsT ls v =ₒ ls) := by
  have s := Thm.allE (Thm.allE (instL1LsT_self_of_lsPosT_c (env := env)).weak0 hls) hv
  onorm_c at s; exact s.mp h0

theorem HygieneT_unfold {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (HygieneT e =ₒ disp7 (mod 7 e)
      zero
      (ifzT (levT (div 7 e)) (lit 1) zero)
      (add (ifzT (fst (div 7 e)) (lit 1) zero) (lsPosT (snd (div 7 e))))
      (add (HygieneT (fst (div 7 e))) (HygieneT (snd (div 7 e))))
      (add (HygieneT (fst (div 7 e))) (HygieneT (snd (div 7 e))))
      (add (HygieneT (fst (div 7 e))) (HygieneT (snd (div 7 e))))
      (HygieneT (snd (snd (div 7 e))))) := by
  have hext : ∀ {Δ : List VExpr} {f g e γ : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ γ →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ γ', .app (.app f.lift.lift e') γ' =ₒ .app (.app g.lift.lift e') γ') →
      Thm env Δ (.app (.app (.app hygieneStep f) e) γ =ₒ .app (.app (.app hygieneStep g) e) γ) := by
    intro Δ f g e γ hf hg he hγ hagree
    have bf := beta_srecFn hygieneBody_ty hf he hγ; rw [hygieneBody_inst_red] at bf
    have bg := beta_srecFn hygieneBody_ty hg he hγ; rw [hygieneBody_inst_red] at bg
    have hdf : Tm env Δ (disp7 (mod 7 e) zero (ifzT (levT (div 7 e)) (lit 1) zero)
        (add (ifzT (fst (div 7 e)) (lit 1) zero) (lsPosT (snd (div 7 e))))
        (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
        (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
        (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
        (.app (.app f (snd (snd (div 7 e)))) zero)) :=
      disp7Ty (by otype) Obj.zeroTy (by otype) (by otype)
        (addTy (app0_fn2_ty_ hf (by otype)) (app0_fn2_ty_ hf (by otype)))
        (addTy (app0_fn2_ty_ hf (by otype)) (app0_fn2_ty_ hf (by otype)))
        (addTy (app0_fn2_ty_ hf (by otype)) (app0_fn2_ty_ hf (by otype)))
        (app0_fn2_ty_ hf (by otype))
    have hdg : Tm env Δ (disp7 (mod 7 e) zero (ifzT (levT (div 7 e)) (lit 1) zero)
        (add (ifzT (fst (div 7 e)) (lit 1) zero) (lsPosT (snd (div 7 e))))
        (add (.app (.app g (fst (div 7 e))) zero) (.app (.app g (snd (div 7 e))) zero))
        (add (.app (.app g (fst (div 7 e))) zero) (.app (.app g (snd (div 7 e))) zero))
        (add (.app (.app g (fst (div 7 e))) zero) (.app (.app g (snd (div 7 e))) zero))
        (.app (.app g (snd (snd (div 7 e)))) zero)) :=
      disp7Ty (by otype) Obj.zeroTy (by otype) (by otype)
        (addTy (app0_fn2_ty_ hg (by otype)) (app0_fn2_ty_ hg (by otype)))
        (addTy (app0_fn2_ty_ hg (by otype)) (app0_fn2_ty_ hg (by otype)))
        (addTy (app0_fn2_ty_ hg (by otype)) (app0_fn2_ty_ hg (by otype)))
        (app0_fn2_ty_ hg (by otype))
    have hmod_lt : Thm env Δ (mod 7 e <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
    have hmid : Thm env Δ (disp7 (mod 7 e) zero (ifzT (levT (div 7 e)) (lit 1) zero)
        (add (ifzT (fst (div 7 e)) (lit 1) zero) (lsPosT (snd (div 7 e))))
        (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
        (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
        (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
        (.app (.app f (snd (snd (div 7 e)))) zero) =ₒ
        disp7 (mod 7 e) zero (ifzT (levT (div 7 e)) (lit 1) zero)
        (add (ifzT (fst (div 7 e)) (lit 1) zero) (lsPosT (snd (div 7 e))))
        (add (.app (.app g (fst (div 7 e))) zero) (.app (.app g (snd (div 7 e))) zero))
        (add (.app (.app g (fst (div 7 e))) zero) (.app (.app g (snd (div 7 e))) zero))
        (add (.app (.app g (fst (div 7 e))) zero) (.app (.app g (snd (div 7 e))) zero))
        (.app (.app g (snd (snd (div 7 e)))) zero)) := by
      refine Bimodal.cases_lt_lit 7 (by otype : Tm env Δ (mod 7 e)) (EqNTy hdf hdg) hmod_lt fun t ht => ?_
      have mkT : ∀ (t : Nat),
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (mod 7 e.lift) ∧
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (ifzT (levT (div 7 e.lift)) (lit 1) zero) ∧
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (add (ifzT (fst (div 7 e.lift)) (lit 1) zero) (lsPosT (snd (div 7 e.lift)))) ∧
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (add (.app (.app f.lift (fst (div 7 e.lift))) zero) (.app (.app f.lift (snd (div 7 e.lift))) zero)) ∧
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (add (.app (.app g.lift (fst (div 7 e.lift))) zero) (.app (.app g.lift (snd (div 7 e.lift))) zero)) ∧
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (.app (.app f.lift (snd (snd (div 7 e.lift)))) zero) ∧
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (.app (.app g.lift (snd (snd (div 7 e.lift)))) zero) := fun t => by
        have hf1 : env.HasType ((mod 7 e =ₒ lit t) :: Δ) f.lift fn2Ty := by
          simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf.weak (B := mod 7 e =ₒ lit t)
        have hg1 : env.HasType ((mod 7 e =ₒ lit t) :: Δ) g.lift fn2Ty := by
          simpa only [inert_fn2Ty.liftN, VExpr.lift] using hg.weak (B := mod 7 e =ₒ lit t)
        exact ⟨by otype, by otype, by otype,
               addTy (app0_fn2_ty_ hf1 (by otype)) (app0_fn2_ty_ hf1 (by otype)),
               addTy (app0_fn2_ty_ hg1 (by otype)) (app0_fn2_ty_ hg1 (by otype)),
               app0_fn2_ty_ hf1 (by otype), app0_fn2_ty_ hg1 (by otype)⟩
      have mkDivLt : ∀ (t : Nat) (_ : 0 < t),
          Thm env ((mod 7 e =ₒ lit t) :: Δ) (mod 7 e.lift =ₒ lit t) →
          Thm env ((mod 7 e =ₒ lit t) :: Δ) (div 7 e.lift <ₒ e.lift) := fun t htp htag => by
        have hdm := Thm.conjE1 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) (weakNat (B := mod 7 e =ₒ lit t) he))
        orw_ [htag] at hdm
        ohave hlt : (div 7 e.lift <ₒ tagT 7 t (div 7 e.lift)) := by
          have : t = (t - 1) + 1 := by omega
          rw [this]; exact lt_tag (by decide) (by otype) (litTy (t - 1))
        unfold tagT at hlt; orw_ [← hdm] at hlt; exact hlt
      match t, ht with
      | 0, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, h2t, hf3, hg3, hf6, hg6⟩ := mkT 0
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t h2t hf3 hf3 hf3 hf6
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t h2t hg3 hg3 hg3 hg6
        exact Thm.trans hdf1 Obj.zeroTy hdg1 (disp7_0 hm1 Obj.zeroTy h1t h2t hf3 hf3 hf3 hf6 htag)
          (Thm.symm hdg1 Obj.zeroTy (disp7_0 hm1 Obj.zeroTy h1t h2t hg3 hg3 hg3 hg6 htag))
      | 1, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, h2t, hf3, hg3, hf6, hg6⟩ := mkT 1
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t h2t hf3 hf3 hf3 hf6
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t h2t hg3 hg3 hg3 hg6
        exact Thm.trans hdf1 h1t hdg1 (disp7_1 hm1 Obj.zeroTy h1t h2t hf3 hf3 hf3 hf6 htag)
          (Thm.symm hdg1 h1t (disp7_1 hm1 Obj.zeroTy h1t h2t hg3 hg3 hg3 hg6 htag))
      | 2, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, h2t, hf3, hg3, hf6, hg6⟩ := mkT 2
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t h2t hf3 hf3 hf3 hf6
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t h2t hg3 hg3 hg3 hg6
        exact Thm.trans hdf1 h2t hdg1 (disp7_2 hm1 Obj.zeroTy h1t h2t hf3 hf3 hf3 hf6 htag)
          (Thm.symm hdg1 h2t (disp7_2 hm1 Obj.zeroTy h1t h2t hg3 hg3 hg3 hg6 htag))
      | 3, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, h2t, hf3, hg3, hf6, hg6⟩ := mkT 3
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t h2t hf3 hf3 hf3 hf6
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t h2t hg3 hg3 hg3 hg6
        have hf1 : env.HasType ((mod 7 e =ₒ lit 3) :: Δ) f.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf.weak (B := mod 7 e =ₒ lit 3)
        have hg1 : env.HasType ((mod 7 e =ₒ lit 3) :: Δ) g.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hg.weak (B := mod 7 e =ₒ lit 3)
        have hlt := mkDivLt 3 (by decide) htag
        olift_c hagree
        have h1 := agree_at (by otype) Obj.zeroTy hagree (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hlt)
        have h2 := agree_at (by otype) Obj.zeroTy hagree (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hlt)
        have hbr := add_congr (app0_fn2_ty_ hf1 (by otype)) (app0_fn2_ty_ hf1 (by otype)) (app0_fn2_ty_ hg1 (by otype)) (app0_fn2_ty_ hg1 (by otype)) h1 h2
        exact Thm.trans hdf1 hf3 hdg1 (disp7_3 hm1 Obj.zeroTy h1t h2t hf3 hf3 hf3 hf6 htag)
          (Thm.trans hf3 hg3 hdg1 hbr (Thm.symm hdg1 hg3 (disp7_3 hm1 Obj.zeroTy h1t h2t hg3 hg3 hg3 hg6 htag)))
      | 4, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, h2t, hf3, hg3, hf6, hg6⟩ := mkT 4
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t h2t hf3 hf3 hf3 hf6
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t h2t hg3 hg3 hg3 hg6
        have hf1 : env.HasType ((mod 7 e =ₒ lit 4) :: Δ) f.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf.weak (B := mod 7 e =ₒ lit 4)
        have hg1 : env.HasType ((mod 7 e =ₒ lit 4) :: Δ) g.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hg.weak (B := mod 7 e =ₒ lit 4)
        have hlt := mkDivLt 4 (by decide) htag
        olift_c hagree
        have h1 := agree_at (by otype) Obj.zeroTy hagree (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hlt)
        have h2 := agree_at (by otype) Obj.zeroTy hagree (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hlt)
        have hbr := add_congr (app0_fn2_ty_ hf1 (by otype)) (app0_fn2_ty_ hf1 (by otype)) (app0_fn2_ty_ hg1 (by otype)) (app0_fn2_ty_ hg1 (by otype)) h1 h2
        exact Thm.trans hdf1 hf3 hdg1 (disp7_4 hm1 Obj.zeroTy h1t h2t hf3 hf3 hf3 hf6 htag)
          (Thm.trans hf3 hg3 hdg1 hbr (Thm.symm hdg1 hg3 (disp7_4 hm1 Obj.zeroTy h1t h2t hg3 hg3 hg3 hg6 htag)))
      | 5, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, h2t, hf3, hg3, hf6, hg6⟩ := mkT 5
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t h2t hf3 hf3 hf3 hf6
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t h2t hg3 hg3 hg3 hg6
        have hf1 : env.HasType ((mod 7 e =ₒ lit 5) :: Δ) f.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf.weak (B := mod 7 e =ₒ lit 5)
        have hg1 : env.HasType ((mod 7 e =ₒ lit 5) :: Δ) g.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hg.weak (B := mod 7 e =ₒ lit 5)
        have hlt := mkDivLt 5 (by decide) htag
        olift_c hagree
        have h1 := agree_at (by otype) Obj.zeroTy hagree (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hlt)
        have h2 := agree_at (by otype) Obj.zeroTy hagree (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hlt)
        have hbr := add_congr (app0_fn2_ty_ hf1 (by otype)) (app0_fn2_ty_ hf1 (by otype)) (app0_fn2_ty_ hg1 (by otype)) (app0_fn2_ty_ hg1 (by otype)) h1 h2
        exact Thm.trans hdf1 hf3 hdg1 (disp7_5 hm1 Obj.zeroTy h1t h2t hf3 hf3 hf3 hf6 htag)
          (Thm.trans hf3 hg3 hdg1 hbr (Thm.symm hdg1 hg3 (disp7_5 hm1 Obj.zeroTy h1t h2t hg3 hg3 hg3 hg6 htag)))
      | 6, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, h2t, hf3, hg3, hf6, hg6⟩ := mkT 6
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t h2t hf3 hf3 hf3 hf6
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t h2t hg3 hg3 hg3 hg6
        have hf1 : env.HasType ((mod 7 e =ₒ lit 6) :: Δ) f.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf.weak (B := mod 7 e =ₒ lit 6)
        have hg1 : env.HasType ((mod 7 e =ₒ lit 6) :: Δ) g.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hg.weak (B := mod 7 e =ₒ lit 6)
        have hlt := mkDivLt 6 (by decide) htag
        olift_c hagree
        have hle := le_trans (by otype : Tm env ((mod 7 e =ₒ lit 6) :: Δ) (snd (snd (div 7 e.lift))))
          (by otype : Tm env ((mod 7 e =ₒ lit 6) :: Δ) (snd (div 7 e.lift)))
          (by otype : Tm env ((mod 7 e =ₒ lit 6) :: Δ) (div 7 e.lift))
          (Obj.snd_le (by otype : Tm env ((mod 7 e =ₒ lit 6) :: Δ) (snd (div 7 e.lift))))
          (Obj.snd_le (by otype : Tm env ((mod 7 e =ₒ lit 6) :: Δ) (div 7 e.lift)))
        have hbr := agree_at (by otype) Obj.zeroTy hagree (lt_of_le_of_lt (by otype) (by otype) (by otype) hle hlt)
        exact Thm.trans hdf1 hf6 hdg1 (disp7_6 hm1 Obj.zeroTy h1t h2t hf3 hf3 hf3 hf6 htag)
          (Thm.trans hf6 hg6 hdg1 hbr (Thm.symm hdg1 hg6 (disp7_6 hm1 Obj.zeroTy h1t h2t hg3 hg3 hg3 hg6 htag)))
    exact Thm.trans (srecStep_app_ty hygieneStep_ty hf he hγ) hdf (srecStep_app_ty hygieneStep_ty hg he hγ) bf
      (Thm.trans hdf hdg (srecStep_app_ty hygieneStep_ty hg he hγ) hmid (Thm.symm (srecStep_app_ty hygieneStep_ty hg he hγ) hdg bg))
  have huf := srecFn_unfold inert_hygieneStep hygieneStep_ty hext he Obj.zeroTy
  have hlam : env.HasType Γ (srecFnLam hygieneStep) fn2Ty := srecFnLam_ty hygieneStep_ty
  have b1 := beta_srecFn hygieneBody_ty hlam he Obj.zeroTy; rw [hygieneBody_inst_red] at b1
  have hst := srecStep_app_ty hygieneStep_ty hlam he Obj.zeroTy
  have h1t : Tm env Γ (ifzT (levT (div 7 e)) (lit 1) zero) := by otype
  have h2t : Tm env Γ (add (ifzT (fst (div 7 e)) (lit 1) zero) (lsPosT (snd (div 7 e)))) := by otype
  have hl1 := app0_fn2_ty_ hlam (by otype : Tm env Γ (fst (div 7 e)))
  have hl2 := app0_fn2_ty_ hlam (by otype : Tm env Γ (snd (div 7 e)))
  have hl3 := app0_fn2_ty_ hlam (by otype : Tm env Γ (snd (snd (div 7 e))))
  have hadd_l := addTy hl1 hl2
  have hdisp_l := disp7Ty (by otype : Tm env Γ (mod 7 e)) Obj.zeroTy h1t h2t hadd_l hadd_l hadd_l hl3
  have huf2 := Thm.trans (HygieneTTy he) hst hdisp_l huf b1
  have ha1 := srecLam_app inert_hygieneStep hygieneStep_ty (by otype : Tm env Γ (fst (div 7 e))) Obj.zeroTy
  have ha2 := srecLam_app inert_hygieneStep hygieneStep_ty (by otype : Tm env Γ (snd (div 7 e))) Obj.zeroTy
  have ha3 := srecLam_app inert_hygieneStep hygieneStep_ty (by otype : Tm env Γ (snd (snd (div 7 e)))) Obj.zeroTy
  have hr1 : Tm env Γ (HygieneT (fst (div 7 e))) := by otype
  have hr2 : Tm env Γ (HygieneT (snd (div 7 e))) := by otype
  have hr3 : Tm env Γ (HygieneT (snd (snd (div 7 e)))) := by otype
  have hadd_r := addTy hr1 hr2
  have hadd := add_congr hl1 hl2 hr1 hr2 ha1 ha2
  have hc := disp7_congr (by otype : Tm env Γ (mod 7 e)) Obj.zeroTy h1t h2t hadd_l hadd_l hadd_l hl3
    Obj.zeroTy h1t h2t hadd_r hadd_r hadd_r hr3
    (Thm.refl Obj.zeroTy) (Thm.refl h1t) (Thm.refl h2t) hadd hadd hadd ha3
  exact Thm.trans (HygieneTTy he) hdisp_l (by otype) huf2 hc

theorem HygieneT_bvar {i : VExpr} (hi : Tm env Γ i) :
    Thm env Γ (HygieneT (tagT 7 0 i) =ₒ zero) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) hi (litTy 0) (lit_lt (by decide))
  rw [lit_zero] at hm
  exact Thm.trans (by otype) (by otype) Obj.zeroTy (HygieneT_unfold (by otype))
    (disp7_0 (by otype) Obj.zeroTy (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm)

theorem HygieneT_bvar_mul {i : VExpr} (hi : Tm env Γ i) :
    Thm env Γ (HygieneT (mul (lit 7) i) =ₒ zero) := by
  have hz : Thm env Γ (add (mul (lit 7) i) zero =ₒ mul (lit 7) i) := add_zero (by otype)
  have hb := HygieneT_bvar hi; unfold tagT at hb; rw [lit_zero] at hb
  orw_ [← hz, hb]

theorem HygieneT_sort {l : VExpr} (hl : Tm env Γ l) :
    Thm env Γ (HygieneT (tagT 7 1 l) =ₒ ifzT (levT l) (lit 1) zero) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) hl (litTy 1) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) hl (litTy 1) (lit_lt (by decide))
  have h1 := Thm.trans (by otype) (by otype) (by otype) (HygieneT_unfold (by otype))
    (disp7_1 (by otype) Obj.zeroTy (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm)
  orw_ [hd] at h1; exact h1

theorem HygieneT_const {c ls : VExpr} (hc : Tm env Γ c) (hls : Tm env Γ ls) :
    Thm env Γ (HygieneT (tagT 7 2 (pair c ls)) =ₒ add (ifzT c (lit 1) zero) (lsPosT ls)) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair c ls)) (litTy 2) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair c ls)) (litTy 2) (lit_lt (by decide))
  have h1 := Thm.trans (by otype) (by otype) (by otype) (HygieneT_unfold (by otype))
    (disp7_2 (by otype) Obj.zeroTy (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm)
  orw_ [hd, fst_pair hc hls, snd_pair hc hls] at h1; exact h1

theorem HygieneT_app {f a : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) :
    Thm env Γ (HygieneT (tagT 7 3 (pair f a)) =ₒ add (HygieneT f) (HygieneT a)) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair f a)) (litTy 3) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair f a)) (litTy 3) (lit_lt (by decide))
  have h1 := Thm.trans (by otype) (by otype) (by otype) (HygieneT_unfold (by otype))
    (disp7_3 (by otype) Obj.zeroTy (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm)
  orw_ [hd, fst_pair hf ha, snd_pair hf ha] at h1; exact h1

theorem HygieneT_lam {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) :
    Thm env Γ (HygieneT (tagT 7 4 (pair D b)) =ₒ add (HygieneT D) (HygieneT b)) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide))
  have h1 := Thm.trans (by otype) (by otype) (by otype) (HygieneT_unfold (by otype))
    (disp7_4 (by otype) Obj.zeroTy (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm)
  orw_ [hd, fst_pair hD hb, snd_pair hD hb] at h1; exact h1

theorem HygieneT_pi {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) :
    Thm env Γ (HygieneT (tagT 7 5 (pair D B)) =ₒ add (HygieneT D) (HygieneT B)) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  have h1 := Thm.trans (by otype) (by otype) (by otype) (HygieneT_unfold (by otype))
    (disp7_5 (by otype) Obj.zeroTy (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm)
  orw_ [hd, fst_pair hD hB, snd_pair hD hB] at h1; exact h1

theorem HygieneT_proj {s i e : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) :
    Thm env Γ (HygieneT (tagT 7 6 (pair s (pair i e))) =ₒ HygieneT e) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair s (pair i e))) (litTy 6) (lit_lt (by decide))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair s (pair i e))) (litTy 6) (lit_lt (by decide))
  have h1 := Thm.trans (by otype) (by otype) (by otype) (HygieneT_unfold (by otype))
    (disp7_6 (by otype) Obj.zeroTy (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm)
  orw_ [hd, snd_pair hs (by otype), snd_pair hi he] at h1; exact h1

/-! ### Part 4: Consequence of `HygieneT e = 0` (`instL1T` invariance) -/

/-- A hygienic expression is fixed by `instL1T · v` for every `v`. -/
theorem instL1T_self_of_HygieneT_c :
    Thm env [] (∀ₒ e, ∀ₒ v, HygieneT e =ₒ zero →ₒ instL1T e v =ₒ e) := by
  refine expr_ind (Γ := []) (P := ∀ₒ v, HygieneT (.bvar 1) =ₒ zero →ₒ instL1T (.bvar 1) v =ₒ .bvar 1) (by otype)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c _h0
    ohave hz : (tagT 7 0 (.bvar 2) =ₒ mul (lit 7) (.bvar 2)) := add_zero (by otype)
    orw_ [← hz]; exact instL1T_bvar (by otype) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c h0
    ohave hs : (HygieneT (add (mul (lit 7) (.bvar 2)) (lit 1)) =ₒ ifzT (levT (.bvar 2)) (lit 1) zero) :=
      HygieneT_sort (by otype)
    orw_ [hs] at h0
    have hl_fix := levT_pos_imp_instL1LvlT_self (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 1)) (pos_of_ifz_one_zero (by otype) h0)
    ohave hi : (instL1T (add (mul (lit 7) (.bvar 2)) (lit 1)) (.bvar 1) =ₒ sortE (instL1LvlT (.bvar 2) (.bvar 1))) :=
      instL1T_sort (by otype) (by otype)
    orw_ [hi, hl_fix]; unfold sortE tagT; orefl
  · onorm_c; ointro_c; ointro_c; ointro_c h0
    ohave hp : (.bvar 2 =ₒ pair (fst (.bvar 2)) (snd (.bvar 2))) := osymm (Obj.pair_fst_snd (by otype))
    orw_ [hp] at h0; orw_ [hp]
    ohave hc : (HygieneT (add (mul (lit 7) (pair (fst (.bvar 2)) (snd (.bvar 2)))) (lit 2)) =ₒ
        add (ifzT (fst (.bvar 2)) (lit 1) zero) (lsPosT (snd (.bvar 2)))) := HygieneT_const (by otype) (by otype)
    orw_ [hc] at h0
    obtain ⟨_, hls0⟩ := add_eq_zero_both (by otype) (by otype) h0
    have hls_fix := instL1LsT_self_of_lsPosT (by otype) (by otype : Tm env _ (.bvar 1)) hls0
    ohave hi : (instL1T (add (mul (lit 7) (pair (fst (.bvar 2)) (snd (.bvar 2)))) (lit 2)) (.bvar 1) =ₒ
        constE (fst (.bvar 2)) (instL1LsT (snd (.bvar 2)) (.bvar 1))) := instL1T_const (by otype) (by otype) (by otype)
    orw_ [hi, hls_fix]; unfold constE tagT; orefl
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c h0
    olift_c ih1; olift_c ih2
    ohave ha : (HygieneT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 3)) =ₒ
        add (HygieneT (.bvar 5)) (HygieneT (.bvar 4))) := HygieneT_app (by otype) (by otype)
    orw_ [ha] at h0
    obtain ⟨h1, h2⟩ := add_eq_zero_both (by otype) (by otype) h0
    have s1 := Thm.allE ih1 (by otype : Tm env _ (.bvar 1)); onorm_c at s1
    have s2 := Thm.allE ih2 (by otype : Tm env _ (.bvar 1)); onorm_c at s2
    ohave hi : (instL1T (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 3)) (.bvar 1) =ₒ
        appE (instL1T (.bvar 5) (.bvar 1)) (instL1T (.bvar 4) (.bvar 1))) := instL1T_app (by otype) (by otype) (by otype)
    orw_ [hi, s1.mp h1, s2.mp h2]; unfold appE tagT; orefl
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c h0
    olift_c ih1; olift_c ih2
    ohave ha : (HygieneT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 4)) =ₒ
        add (HygieneT (.bvar 5)) (HygieneT (.bvar 4))) := HygieneT_lam (by otype) (by otype)
    orw_ [ha] at h0
    obtain ⟨h1, h2⟩ := add_eq_zero_both (by otype) (by otype) h0
    have s1 := Thm.allE ih1 (by otype : Tm env _ (.bvar 1)); onorm_c at s1
    have s2 := Thm.allE ih2 (by otype : Tm env _ (.bvar 1)); onorm_c at s2
    ohave hi : (instL1T (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 4)) (.bvar 1) =ₒ
        lamE (instL1T (.bvar 5) (.bvar 1)) (instL1T (.bvar 4) (.bvar 1))) := instL1T_lam (by otype) (by otype) (by otype)
    orw_ [hi, s1.mp h1, s2.mp h2]; unfold lamE tagT; orefl
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c h0
    olift_c ih1; olift_c ih2
    ohave ha : (HygieneT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 5)) =ₒ
        add (HygieneT (.bvar 5)) (HygieneT (.bvar 4))) := HygieneT_pi (by otype) (by otype)
    orw_ [ha] at h0
    obtain ⟨h1, h2⟩ := add_eq_zero_both (by otype) (by otype) h0
    have s1 := Thm.allE ih1 (by otype : Tm env _ (.bvar 1)); onorm_c at s1
    have s2 := Thm.allE ih2 (by otype : Tm env _ (.bvar 1)); onorm_c at s2
    ohave hi : (instL1T (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 5)) (.bvar 1) =ₒ
        piE (instL1T (.bvar 5) (.bvar 1)) (instL1T (.bvar 4) (.bvar 1))) := instL1T_pi (by otype) (by otype) (by otype)
    orw_ [hi, s1.mp h1, s2.mp h2]; unfold piE tagT; orefl
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih; ointro_c; ointro_c h0
    olift_c ih
    ohave hp : (HygieneT (add (mul (lit 7) (pair (.bvar 5) (pair (.bvar 4) (.bvar 3)))) (lit 6)) =ₒ HygieneT (.bvar 3)) :=
      HygieneT_proj (by otype) (by otype) (by otype)
    orw_ [hp] at h0
    have s := Thm.allE ih (by otype : Tm env _ (.bvar 1)); onorm_c at s
    ohave hi : (instL1T (add (mul (lit 7) (pair (.bvar 5) (pair (.bvar 4) (.bvar 3)))) (lit 6)) (.bvar 1) =ₒ
        projE (.bvar 5) (.bvar 4) (instL1T (.bvar 3) (.bvar 1))) :=
      instL1T_proj (by otype) (by otype) (by otype) (by otype)
    orw_ [hi, s.mp h0]; unfold projE tagT; orefl

theorem instL1T_self_of_HygieneT {e v : VExpr} (he : Tm env Γ e) (hv : Tm env Γ v)
    (hh : Thm env Γ (HygieneT e =ₒ zero)) : Thm env Γ (instL1T e v =ₒ e) := by
  have s := Thm.allE (Thm.allE (instL1T_self_of_HygieneT_c (env := env)).weak0 he) hv
  onorm_c at s; exact s.mp hh

/-! ### Part 5: `HygieneT` Under `liftT`, `instT`, and `BDeriv natT` -/

theorem HygieneT_liftT_c :
    Thm env [] (∀ₒ e, ∀ₒ m, ∀ₒ k, HygieneT (liftT m e k) =ₒ HygieneT e) := by
  refine expr_ind (Γ := []) (P := ∀ₒ m, ∀ₒ k, HygieneT (liftT m (.bvar 2) k) =ₒ HygieneT (.bvar 2)) (by otype)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 0)))
      (fun hl => by onorm_c at hl ⊢; orw_ [liftT_bvar_lt (by otype) (by otype) (by otype) hl])
      (fun hg => by onorm_c at hg ⊢; orw_ [liftT_bvar_ge (by otype) (by otype) (by otype) hg, HygieneT_bvar_mul, HygieneT_bvar_mul])
  · onorm_c; ointro_c; ointro_c; ointro_c; orw_ [liftT_sort]
  · onorm_c; ointro_c; ointro_c; ointro_c; orw_ [liftT_const]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c
    olift_c ih1; olift_c ih2
    have s1 := Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at s1
    have s2 := Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at s2
    ohave h1 : (HygieneT (add (mul (lit 7) (pair (liftT (.bvar 1) (.bvar 5) (.bvar 0)) (liftT (.bvar 1) (.bvar 4) (.bvar 0)))) (lit 3)) =ₒ
        add (HygieneT (liftT (.bvar 1) (.bvar 5) (.bvar 0))) (HygieneT (liftT (.bvar 1) (.bvar 4) (.bvar 0)))) :=
      HygieneT_app (by otype) (by otype)
    ohave h2 : (HygieneT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 3)) =ₒ add (HygieneT (.bvar 5)) (HygieneT (.bvar 4))) :=
      HygieneT_app (by otype) (by otype)
    orw_ [liftT_app, h1, h2, s1, s2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c
    olift_c ih1; olift_c ih2
    have s1 := Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at s1
    have s2 := Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 1))) (STy (by otype : Tm env _ (.bvar 0))); onorm_c at s2
    ohave h1 : (HygieneT (add (mul (lit 7) (pair (liftT (.bvar 1) (.bvar 5) (.bvar 0)) (liftT (.bvar 1) (.bvar 4) (S (.bvar 0))))) (lit 4)) =ₒ
        add (HygieneT (liftT (.bvar 1) (.bvar 5) (.bvar 0))) (HygieneT (liftT (.bvar 1) (.bvar 4) (S (.bvar 0))))) :=
      HygieneT_lam (by otype) (by otype)
    ohave h2 : (HygieneT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 4)) =ₒ add (HygieneT (.bvar 5)) (HygieneT (.bvar 4))) :=
      HygieneT_lam (by otype) (by otype)
    orw_ [liftT_lam, h1, h2, s1, s2]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c
    olift_c ih1; olift_c ih2
    have s1 := Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at s1
    have s2 := Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 1))) (STy (by otype : Tm env _ (.bvar 0))); onorm_c at s2
    ohave h1 : (HygieneT (add (mul (lit 7) (pair (liftT (.bvar 1) (.bvar 5) (.bvar 0)) (liftT (.bvar 1) (.bvar 4) (S (.bvar 0))))) (lit 5)) =ₒ
        add (HygieneT (liftT (.bvar 1) (.bvar 5) (.bvar 0))) (HygieneT (liftT (.bvar 1) (.bvar 4) (S (.bvar 0))))) :=
      HygieneT_pi (by otype) (by otype)
    ohave h2 : (HygieneT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 5)) =ₒ add (HygieneT (.bvar 5)) (HygieneT (.bvar 4))) :=
      HygieneT_pi (by otype) (by otype)
    orw_ [liftT_forallE, h1, h2, s1, s2]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih; ointro_c; ointro_c
    olift_c ih
    have s := Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at s
    ohave h1 : (HygieneT (add (mul (lit 7) (pair (.bvar 5) (pair (.bvar 4) (liftT (.bvar 1) (.bvar 3) (.bvar 0))))) (lit 6)) =ₒ
        HygieneT (liftT (.bvar 1) (.bvar 3) (.bvar 0))) := HygieneT_proj (by otype) (by otype) (by otype)
    ohave h2 : (HygieneT (add (mul (lit 7) (pair (.bvar 5) (pair (.bvar 4) (.bvar 3)))) (lit 6)) =ₒ HygieneT (.bvar 3)) :=
      HygieneT_proj (by otype) (by otype) (by otype)
    orw_ [liftT_proj, h1, h2, s]

theorem HygieneT_liftT {m e k : VExpr} (hm : Tm env Γ m) (he : Tm env Γ e) (hk : Tm env Γ k) :
    Thm env Γ (HygieneT (liftT m e k) =ₒ HygieneT e) := by
  have s := Thm.allE (Thm.allE (Thm.allE (HygieneT_liftT_c (env := env)).weak0 he) hm) hk
  onorm_c at s; exact s

theorem HygieneT_instT_c :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ k, HygieneT e =ₒ zero →ₒ HygieneT a =ₒ zero →ₒ HygieneT (instT e a k) =ₒ zero) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ a, ∀ₒ k, HygieneT (.bvar 2) =ₒ zero →ₒ HygieneT a =ₒ zero →ₒ HygieneT (instT (.bvar 2) a k) =ₒ zero)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _he0; ointro_c ha0
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 2)))
      (fun hl => by onorm_c at hl ⊢; orw_ [instT_bvar_lt (by otype) (by otype) (by otype) hl, HygieneT_bvar_mul])
      (fun hg => by
        olift_c ha0; onorm_c at hg ⊢
        refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (by otype) hg)
          (fun he => by
            olift_c ha0; onorm_c at he ⊢
            orw_ [← he, instT_bvar_eq (by otype) (by otype), HygieneT_liftT (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 5)) Obj.zeroTy, ha0])
          (fun hgt => by onorm_c at hgt ⊢; orw_ [instT_bvar_gt (by otype) (by otype) (by otype) hgt, HygieneT_bvar_mul]))
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c he0; ointro_c _ha0
    olift_c he0; orw_ [instT_sort]; exact he0
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c he0; ointro_c _ha0
    olift_c he0; orw_ [instT_const]; exact he0
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c he0; ointro_c ha0
    olift_c ih1; olift_c ih2; olift_c he0
    ohave ha : (HygieneT (add (mul (lit 7) (pair (.bvar 7) (.bvar 6))) (lit 3)) =ₒ add (HygieneT (.bvar 7)) (HygieneT (.bvar 6))) :=
      HygieneT_app (by otype) (by otype)
    orw_ [ha] at he0; obtain ⟨h1, h2⟩ := add_eq_zero_both (by otype) (by otype) he0
    have s1 := Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2)); onorm_c at s1
    have s2 := Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2)); onorm_c at s2
    ohave ha' : (HygieneT (add (mul (lit 7) (pair (instT (.bvar 7) (.bvar 3) (.bvar 2)) (instT (.bvar 6) (.bvar 3) (.bvar 2)))) (lit 3)) =ₒ
        add (HygieneT (instT (.bvar 7) (.bvar 3) (.bvar 2))) (HygieneT (instT (.bvar 6) (.bvar 3) (.bvar 2)))) :=
      HygieneT_app (by otype) (by otype)
    orw_ [instT_app, ha', (s1.mp h1).mp ha0, (s2.mp h2).mp ha0, add_zero]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c he0; ointro_c ha0
    olift_c ih1; olift_c ih2; olift_c he0
    ohave ha : (HygieneT (add (mul (lit 7) (pair (.bvar 7) (.bvar 6))) (lit 4)) =ₒ add (HygieneT (.bvar 7)) (HygieneT (.bvar 6))) :=
      HygieneT_lam (by otype) (by otype)
    orw_ [ha] at he0; obtain ⟨h1, h2⟩ := add_eq_zero_both (by otype) (by otype) he0
    have s1 := Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2)); onorm_c at s1
    have s2 := Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 3))) (STy (by otype : Tm env _ (.bvar 2))); onorm_c at s2
    ohave ha' : (HygieneT (add (mul (lit 7) (pair (instT (.bvar 7) (.bvar 3) (.bvar 2)) (instT (.bvar 6) (.bvar 3) (S (.bvar 2))))) (lit 4)) =ₒ
        add (HygieneT (instT (.bvar 7) (.bvar 3) (.bvar 2))) (HygieneT (instT (.bvar 6) (.bvar 3) (S (.bvar 2))))) :=
      HygieneT_lam (by otype) (by otype)
    orw_ [instT_lam, ha', (s1.mp h1).mp ha0, (s2.mp h2).mp ha0, add_zero]
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c he0; ointro_c ha0
    olift_c ih1; olift_c ih2; olift_c he0
    ohave ha : (HygieneT (add (mul (lit 7) (pair (.bvar 7) (.bvar 6))) (lit 5)) =ₒ add (HygieneT (.bvar 7)) (HygieneT (.bvar 6))) :=
      HygieneT_pi (by otype) (by otype)
    orw_ [ha] at he0; obtain ⟨h1, h2⟩ := add_eq_zero_both (by otype) (by otype) he0
    have s1 := Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2)); onorm_c at s1
    have s2 := Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 3))) (STy (by otype : Tm env _ (.bvar 2))); onorm_c at s2
    ohave ha' : (HygieneT (add (mul (lit 7) (pair (instT (.bvar 7) (.bvar 3) (.bvar 2)) (instT (.bvar 6) (.bvar 3) (S (.bvar 2))))) (lit 5)) =ₒ
        add (HygieneT (instT (.bvar 7) (.bvar 3) (.bvar 2))) (HygieneT (instT (.bvar 6) (.bvar 3) (S (.bvar 2))))) :=
      HygieneT_pi (by otype) (by otype)
    orw_ [instT_forallE, ha', (s1.mp h1).mp ha0, (s2.mp h2).mp ha0, add_zero]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ih; ointro_c; ointro_c; ointro_c he0; ointro_c ha0
    olift_c ih; olift_c he0
    ohave hp : (HygieneT (add (mul (lit 7) (pair (.bvar 7) (pair (.bvar 6) (.bvar 5)))) (lit 6)) =ₒ HygieneT (.bvar 5)) :=
      HygieneT_proj (by otype) (by otype) (by otype)
    orw_ [hp] at he0
    have s := Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2)); onorm_c at s
    ohave hp' : (HygieneT (add (mul (lit 7) (pair (.bvar 7) (pair (.bvar 6) (instT (.bvar 5) (.bvar 3) (.bvar 2))))) (lit 6)) =ₒ
        HygieneT (instT (.bvar 5) (.bvar 3) (.bvar 2))) := HygieneT_proj (by otype) (by otype) (by otype)
    orw_ [instT_proj, hp', (s.mp he0).mp ha0]

theorem HygieneT_instT {e a k : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a) (hk : Tm env Γ k)
    (he0 : Thm env Γ (HygieneT e =ₒ zero)) (ha0 : Thm env Γ (HygieneT a =ₒ zero)) :
    Thm env Γ (HygieneT (instT e a k) =ₒ zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (HygieneT_instT_c (env := env)).weak0 he) ha) hk
  onorm_c at s; exact (s.mp he0).mp ha0

theorem CtxHygieneT_zero : Thm env Γ (CtxHygieneT zero) := by
  unfold CtxHygieneT; ointro_c; ointro_c; ointro_c hlk
  orw_ [lookT_zero (by otype)] at hlk
  exact Thm.exfalso ((succ_ne_zero (by otype : Tm env _ (.bvar 1))).mp (osymm hlk)) (by otype)

theorem CtxHygieneT_cons {g D : VExpr} (hg : Tm env Γ g) (hD : Tm env Γ D)
    (hok : Thm env Γ (CtxHygieneT g)) (hD0 : Thm env Γ (HygieneT D =ₒ zero)) :
    Thm env Γ (CtxHygieneT (S (pair D g))) := by
  unfold CtxHygieneT; ointro_c; ointro_c; ointro_c hlk
  refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
  · ointro_c hi0; olift_c hlk; olift_c hD0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hi0
    have hD4 : Tm env Γc D.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat hD)))
    have hg4 : Tm env Γc g.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat hg)))
    orw_ [hi0, lookT_cons_zero hD4 hg4] at hlk
    have hUeq := (succ_inj (by otype) (by otype)).mp hlk
    orw_ [← hUeq, HygieneT_liftT (litTy 1) hD4 Obj.zeroTy, hD0]
  · ointro_c; ointro_c hiS; olift_c hlk; olift_c hok
    orw_ [hiS] at hlk
    refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
    · ointro_c hv0; olift_c hlk
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hv0
      have hD6 : Tm env Γc D.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hD)))))
      have hg6 : Tm env Γc g.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hg)))))
      have hz := lookT_cons_succ_zero hD6 hg6 (by otype) hv0
      exact Thm.exfalso ((succ_ne_zero (by otype : Tm env Γc (.bvar 4))).mp (otrans (osymm hlk) hz)) (by otype)
    · ointro_c; ointro_c hvS; olift_c hlk; olift_c hok
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hvS
      have hD7 : Tm env Γc D.lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hD))))))
      have hg7 : Tm env Γc g.lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hg))))))
      have hcs := lookT_cons_succ_succ hD7 hg7 (by otype) (by otype) hvS
      have hUeq := (succ_inj (by otype) (by otype)).mp (otrans (osymm hcs) hlk)
      have s := Thm.allE (Thm.allE hok (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 1)); onorm_c at s
      orw_ [← hUeq, HygieneT_liftT (litTy 1) (by otype) Obj.zeroTy, s.mp hvS]

private theorem ifz_pos_name {Δ : List VExpr} {nm : Name} (hpos : 0 < encName nm) :
    Thm env Δ (ifzT (numT (encName nm)) (lit 1) zero =ₒ zero) := by
  have heq : encName nm = (encName nm - 1) + 1 := by omega
  orw_ [numT_lit (encName nm)]; rw [heq, lit_eq_succ]
  exact ifzT_succ (litTy (encName nm - 1)) (litTy 1) Obj.zeroTy

private theorem HygieneT_nat_zero_succ {Δ : List VExpr} :
    Thm env Δ (HygieneT (numT (encExpr nat)) =ₒ zero) ∧
    Thm env Δ (HygieneT (numT (encExpr Incomplete.zero)) =ₒ zero) ∧
    Thm env Δ (HygieneT (numT (encExpr Incomplete.succ)) =ₒ zero) := by
  have h1 : Thm env Δ (HygieneT (numT (encExpr nat)) =ₒ zero) := by
    have heq : encExpr nat = encExpr (.const ``Nat []) := rfl
    rw [heq]; orw_ [numT_enc_const ``Nat [], HygieneT_const (by otype) (by otype),
      ifz_pos_name (nm := ``Nat) (by decide)]
    have h0 : encList encLevel [] = 0 := rfl
    rw [h0]; orw_ [numT_zero, lsPosT_zero, add_zero]
  have h2 : Thm env Δ (HygieneT (numT (encExpr Incomplete.zero)) =ₒ zero) := by
    have heq : encExpr Incomplete.zero = encExpr (.const ``Nat.zero []) := rfl
    rw [heq]; orw_ [numT_enc_const ``Nat.zero [], HygieneT_const (by otype) (by otype),
      ifz_pos_name (nm := ``Nat.zero) (by decide)]
    have h0 : encList encLevel [] = 0 := rfl
    rw [h0]; orw_ [numT_zero, lsPosT_zero, add_zero]
  have h3 : Thm env Δ (HygieneT (numT (encExpr Incomplete.succ)) =ₒ zero) := by
    have heq : encExpr Incomplete.succ = encExpr (.const ``Nat.succ []) := rfl
    rw [heq]; orw_ [numT_enc_const ``Nat.succ [], HygieneT_const (by otype) (by otype),
      ifz_pos_name (nm := ``Nat.succ) (by decide)]
    have h0 : encList encLevel [] = 0 := rfl
    rw [h0]; orw_ [numT_zero, lsPosT_zero, add_zero]
  exact ⟨h1, h2, h3⟩

private theorem HygieneT_bvar_lit {Δ : List VExpr} (i : Nat) :
    Thm env Δ (HygieneT (numT (encExpr (.bvar i))) =ₒ zero) := by
  orw_ [numT_bvar i, HygieneT_bvar_mul (by otype)]

private theorem HygieneT_rec_parts {Δ : List VExpr} {u : VExpr} (hu : Tm env Δ u)
    (hpos : Thm env Δ (zero <ₒ levT u)) :
    Thm env Δ (HygieneT (recConstT u) =ₒ zero) ∧
    Thm env Δ (HygieneT (motiveTyT u) =ₒ zero) ∧
    Thm env Δ (HygieneT (numT (encExpr zeroTy)) =ₒ zero) ∧
    Thm env Δ (HygieneT (numT (encExpr succTy)) =ₒ zero) := by
  obtain ⟨hnat, hzero, hsucc⟩ := HygieneT_nat_zero_succ (env := env) (Δ := Δ)
  have hrc : Thm env Δ (HygieneT (recConstT u) =ₒ zero) := by
    unfold recConstT
    orw_ [HygieneT_const (by otype) (by otype), ifz_pos_name (nm := ``Nat.rec) (by decide),
      lsPosT_cons hu Obj.zeroTy, ifz_one_zero_of_pos (by otype) hpos, lsPosT_zero, add_zero, add_zero]
  have hmot : Thm env Δ (HygieneT (motiveTyT u) =ₒ zero) := by
    unfold motiveTyT
    orw_ [HygieneT_pi (by otype) (by otype), hnat, HygieneT_sort hu, ifz_one_zero_of_pos (by otype) hpos, add_zero]
  have hzt : Thm env Δ (HygieneT (numT (encExpr zeroTy)) =ₒ zero) := by
    unfold zeroTy; orw_ [numT_enc_app (.bvar 0) Incomplete.zero, HygieneT_app (by otype) (by otype),
      HygieneT_bvar_lit 0, hzero, add_zero]
  have hst : Thm env Δ (HygieneT (numT (encExpr succTy)) =ₒ zero) := by
    have heq : succTy = .forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))) := rfl
    rw [heq]
    orw_ [numT_enc_forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))),
      HygieneT_pi (by otype) (by otype), hnat,
      numT_enc_forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))),
      HygieneT_pi (by otype) (by otype),
      numT_enc_app (.bvar 2) (.bvar 0), HygieneT_app (by otype) (by otype), HygieneT_bvar_lit 2, HygieneT_bvar_lit 0,
      numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1)), HygieneT_app (by otype) (by otype), HygieneT_bvar_lit 3,
      numT_enc_app Incomplete.succ (.bvar 1), HygieneT_app (by otype) (by otype), hsucc, HygieneT_bvar_lit 1,
      add_zero, add_zero, add_zero, add_zero]
  exact ⟨hrc, hmot, hzt, hst⟩

private theorem HygieneT_iotaSucc {Δ : List VExpr} {u : VExpr} (hu : Tm env Δ u)
    (hpos : Thm env Δ (zero <ₒ levT u)) :
    Thm env Δ (HygieneT (iotaSuccLhsT u) =ₒ zero) ∧
    Thm env Δ (HygieneT (iotaSuccRhsT u) =ₒ zero) ∧
    Thm env Δ (HygieneT (iotaSuccTyT u) =ₒ zero) := by
  obtain ⟨hrc, hmot, hzt, hst⟩ := HygieneT_rec_parts hu hpos
  obtain ⟨hnat, _, hsucc⟩ := HygieneT_nat_zero_succ (env := env) (Δ := Δ)
  have h1 : Thm env Δ (HygieneT (iotaSuccLhsT u) =ₒ zero) := by
    unfold iotaSuccLhsT
    orw_ [HygieneT_lam (by otype) (by otype), hmot, HygieneT_lam (by otype) (by otype), hzt,
      HygieneT_lam (by otype) (by otype), hst, HygieneT_lam (by otype) (by otype), hnat,
      HygieneT_app (by otype) (by otype), HygieneT_app (by otype) (by otype),
      HygieneT_app (by otype) (by otype), HygieneT_app (by otype) (by otype), hrc,
      HygieneT_bvar_lit 3, HygieneT_bvar_lit 2, HygieneT_bvar_lit 1,
      numT_enc_app Incomplete.succ (.bvar 0), HygieneT_app (by otype) (by otype), hsucc, HygieneT_bvar_lit 0,
      add_zero, add_zero, add_zero, add_zero, add_zero, add_zero, add_zero, add_zero]
  have h2 : Thm env Δ (HygieneT (iotaSuccRhsT u) =ₒ zero) := by
    unfold iotaSuccRhsT
    orw_ [HygieneT_lam (by otype) (by otype), hmot, HygieneT_lam (by otype) (by otype), hzt,
      HygieneT_lam (by otype) (by otype), hst, HygieneT_lam (by otype) (by otype), hnat,
      HygieneT_app (by otype) (by otype),
      numT_enc_app (.bvar 1) (.bvar 0), HygieneT_app (by otype) (by otype), HygieneT_bvar_lit 1, HygieneT_bvar_lit 0,
      HygieneT_app (by otype) (by otype), HygieneT_app (by otype) (by otype),
      HygieneT_app (by otype) (by otype), HygieneT_app (by otype) (by otype), hrc,
      HygieneT_bvar_lit 3, HygieneT_bvar_lit 2, HygieneT_bvar_lit 1, HygieneT_bvar_lit 0,
      add_zero, add_zero, add_zero, add_zero, add_zero, add_zero, add_zero, add_zero, add_zero]
  have h3 : Thm env Δ (HygieneT (iotaSuccTyT u) =ₒ zero) := by
    unfold iotaSuccTyT
    orw_ [HygieneT_pi (by otype) (by otype), hmot, HygieneT_pi (by otype) (by otype), hzt,
      HygieneT_pi (by otype) (by otype), hst, HygieneT_pi (by otype) (by otype), hnat,
      numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0)), HygieneT_app (by otype) (by otype), HygieneT_bvar_lit 3,
      numT_enc_app Incomplete.succ (.bvar 0), HygieneT_app (by otype) (by otype), hsucc, HygieneT_bvar_lit 0,
      add_zero, add_zero, add_zero, add_zero, add_zero, add_zero]
  exact ⟨h1, h2, h3⟩

private theorem HygieneT_iotaZero {Δ : List VExpr} {u : VExpr} (hu : Tm env Δ u)
    (hpos : Thm env Δ (zero <ₒ levT u)) :
    Thm env Δ (HygieneT (iotaZeroLhsT u) =ₒ zero) ∧
    Thm env Δ (HygieneT (iotaZeroRhsT u) =ₒ zero) ∧
    Thm env Δ (HygieneT (iotaZeroTyT u) =ₒ zero) := by
  obtain ⟨hrc, hmot, hzt, hst⟩ := HygieneT_rec_parts hu hpos
  obtain ⟨_, hzero, _⟩ := HygieneT_nat_zero_succ (env := env) (Δ := Δ)
  have h1 : Thm env Δ (HygieneT (iotaZeroLhsT u) =ₒ zero) := by
    unfold iotaZeroLhsT
    orw_ [HygieneT_lam (by otype) (by otype), hmot, HygieneT_lam (by otype) (by otype), hzt,
      HygieneT_lam (by otype) (by otype), hst,
      HygieneT_app (by otype) (by otype), HygieneT_app (by otype) (by otype),
      HygieneT_app (by otype) (by otype), HygieneT_app (by otype) (by otype), hrc,
      HygieneT_bvar_lit 2, HygieneT_bvar_lit 1, HygieneT_bvar_lit 0, hzero,
      add_zero, add_zero, add_zero, add_zero, add_zero, add_zero, add_zero]
  have h2 : Thm env Δ (HygieneT (iotaZeroRhsT u) =ₒ zero) := by
    unfold iotaZeroRhsT
    orw_ [HygieneT_lam (by otype) (by otype), hmot, HygieneT_lam (by otype) (by otype), hzt,
      HygieneT_lam (by otype) (by otype), hst, HygieneT_bvar_lit 1,
      add_zero, add_zero, add_zero]
  have h3 : Thm env Δ (HygieneT (iotaZeroTyT u) =ₒ zero) := by
    unfold iotaZeroTyT
    orw_ [HygieneT_pi (by otype) (by otype), hmot, HygieneT_pi (by otype) (by otype), hzt,
      HygieneT_pi (by otype) (by otype), hst,
      numT_enc_app (.bvar 2) Incomplete.zero, HygieneT_app (by otype) (by otype), HygieneT_bvar_lit 2, hzero,
      add_zero, add_zero, add_zero, add_zero]
  exact ⟨h1, h2, h3⟩

private theorem levT_pos_of_le1 {Δ : List VExpr} {u : VExpr} (hu : Tm env Δ u)
    (hle : Thm env Δ (le1T u =ₒ zero)) : Thm env Δ (zero <ₒ levT u) := by
  have hd := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp hle
  refine Thm.disjEH (by otype) (by otype) (by otype) hd
    (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact zero_lt_S Obj.zeroTy)
    (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact zero_lt_S (litTy 1))

private def hygieneP (g e1 e2 T : VExpr) : VExpr :=
  CtxHygieneT g →ₒ (HygieneT e1 =ₒ zero ∧ₒ HygieneT e2 =ₒ zero ∧ₒ HygieneT T =ₒ zero)

@[obj_simp] private theorem hygieneP_liftN (g e1 e2 T : VExpr) (n k : Nat) :
    (hygieneP g e1 e2 T).liftN n k = hygieneP (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (T.liftN n k) := by
  simp only [hygieneP, imp_liftN, CtxHygieneT_liftN, conj_liftN, EqN_liftN, HygieneT_liftN, zero_liftN]

@[obj_simp] private theorem hygieneP_inst (g e1 e2 T x : VExpr) (k : Nat) :
    (hygieneP g e1 e2 T).inst x k = hygieneP (g.inst x k) (e1.inst x k) (e2.inst x k) (T.inst x k) := by
  simp only [hygieneP, imp_inst, CtxHygieneT_inst, conj_inst, EqN_inst, HygieneT_inst, zero_inst]

private theorem hygiene_triple {Δ : List VExpr} {e1 e2 T : VExpr}
    (he1 : Tm env Δ e1) (he2 : Tm env Δ e2) (hT : Tm env Δ T)
    (h1 : Thm env Δ (HygieneT e1 =ₒ zero)) (h2 : Thm env Δ (HygieneT e2 =ₒ zero))
    (h3 : Thm env Δ (HygieneT T =ₒ zero)) :
    Thm env Δ (HygieneT e1 =ₒ zero ∧ₒ HygieneT e2 =ₒ zero ∧ₒ HygieneT T =ₒ zero) :=
  Thm.conjI (by otype) (by otype) h1 (Thm.conjI (by otype) (by otype) h2 h3)

private theorem hygiene_split {Δ : List VExpr} {e1 e2 T : VExpr}
    (he1 : Tm env Δ e1) (he2 : Tm env Δ e2) (hT : Tm env Δ T)
    (h : Thm env Δ (HygieneT e1 =ₒ zero ∧ₒ HygieneT e2 =ₒ zero ∧ₒ HygieneT T =ₒ zero)) :
    Thm env Δ (HygieneT e1 =ₒ zero) ∧ Thm env Δ (HygieneT e2 =ₒ zero) ∧ Thm env Δ (HygieneT T =ₒ zero) :=
  ⟨Thm.conjE1 (by otype) (by otype) h,
   Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h),
   Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h)⟩

/-- Every `BDeriv natT` judgment under `CtxHygieneT g` satisfies `HygieneT = 0` on both terms and the type. -/
theorem bdefeq_hygiene_nat {g e1 e2 T : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hT : Tm env Γ T)
    (hd : Thm env Γ (BDeriv natT g e1 e2 T)) (hctx : Thm env Γ (CtxHygieneT g)) :
    Thm env Γ (HygieneT e1 =ₒ zero ∧ₒ HygieneT e2 =ₒ zero ∧ₒ HygieneT T =ₒ zero) := by
  have hPty : ∀ {Δ g e1 e2 T}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ T →
      env.HasType Δ (hygieneP g e1 e2 T) (.sort .zero) := fun _ _ _ _ => by unfold hygieneP; otype
  have hP := BDeriv.ind hygieneP hPty hygieneP_liftN hygieneP_inst
    -- 0: bvar
    (fun {Δ g i A} hg hi hA hlk => by
      unfold hygieneP; ointro_c hc; olift_c hlk
      have s := Thm.allE (Thm.allE hc (weakNat hi)) (weakNat hA); onorm_c at s
      have hA0 := s.mp hlk
      exact hygiene_triple (by otype) (by otype) (weakNat hA) (HygieneT_bvar (weakNat hi)) (HygieneT_bvar (weakNat hi)) hA0)
    -- 1: symm
    (fun {Δ g e1 e2 A} _ he1 he2 hA _ ih => by
      unfold hygieneP at ih ⊢; ointro_c hc; olift_c ih
      obtain ⟨h2, h1, hAh⟩ := hygiene_split (weakNat he2) (weakNat he1) (weakNat hA) (ih.mp hc)
      exact hygiene_triple (weakNat he1) (weakNat he2) (weakNat hA) h1 h2 hAh)
    -- 2: trans
    (fun {Δ g e1 m e2 A} _ he1 hm he2 hA _ _ ih1 ih2 => by
      unfold hygieneP at ih1 ih2 ⊢; ointro_c hc; olift_c ih1; olift_c ih2
      obtain ⟨h1, _, hAh⟩ := hygiene_split (weakNat he1) (weakNat hm) (weakNat hA) (ih1.mp hc)
      obtain ⟨_, h2, _⟩ := hygiene_split (weakNat hm) (weakNat he2) (weakNat hA) (ih2.mp hc)
      exact hygiene_triple (weakNat he1) (weakNat he2) (weakNat hA) h1 h2 hAh)
    -- 3: sortDF
    (fun {Δ _ l1 l2} _ hl1 hl2 h1 h2 => by
      unfold hygieneP; ointro_c _hc; olift_c h1; olift_c h2
      ohave hp1 : (zero <ₒ levT l1.lift) := by orw_ [h1]; exact zero_lt_S Obj.zeroTy
      ohave hp2 : (zero <ₒ levT l2.lift) := by orw_ [h2]; exact zero_lt_S Obj.zeroTy
      ohave hpS : (zero <ₒ levT (tagT 4 1 l1.lift)) := by
        orw_ [levT_succ (weakNat hl1), h1, ifzT_eq_succ (litTy 1) Obj.zeroTy Obj.zeroTy (STy (litTy 1)) (Thm.refl (litTy 1))]
        exact zero_lt_S (litTy 1)
      exact hygiene_triple (by otype) (by otype) (by otype)
        (by orw_ [HygieneT_sort (weakNat hl1), ifz_one_zero_of_pos (by otype) hp1])
        (by orw_ [HygieneT_sort (weakNat hl2), ifz_one_zero_of_pos (by otype) hp2])
        (by orw_ [HygieneT_sort (by otype), ifz_one_zero_of_pos (by otype) hpS]))
    -- 4: constDF
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_constDF_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k l1 l2 hl1 hl2 hle1 hlev he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [hygieneP_liftN]; unfold hygieneP; ointro_c _hc
          olift_c he1'; olift_c he2'; olift_c hA'; olift_c hle1; olift_c hlev
          have hp1 := levT_pos_of_le1 (weakNat hl1) hle1
          ohave hp2 : (zero <ₒ levT l2.lift) := by orw_ [← hlev]; exact hp1
          obtain ⟨hrc1, hmot, hzt, hst⟩ := HygieneT_rec_parts (weakNat hl1) hp1
          obtain ⟨hrc2, _, _, _⟩ := HygieneT_rec_parts (weakNat hl2) hp2
          obtain ⟨hnat, _, _⟩ := HygieneT_nat_zero_succ (env := env) (Δ := CtxHygieneT (liftN k g) :: Δ')
          ohave hA0 : (HygieneT (recTyT l1.lift) =ₒ zero) := by
            unfold recTyT
            orw_ [HygieneT_pi (by otype) (by otype), hmot, HygieneT_pi (by otype) (by otype), hzt,
              HygieneT_pi (by otype) (by otype), hst, HygieneT_pi (by otype) (by otype), hnat,
              numT_enc_app (.bvar 3) (.bvar 0), HygieneT_app (by otype) (by otype),
              HygieneT_bvar_lit 3, HygieneT_bvar_lit 0,
              add_zero, add_zero, add_zero, add_zero, add_zero]
          exact hygiene_triple (weakNat _he1) (weakNat _he2) (weakNat _hA)
            (by orw_ [he1', hrc1]) (by orw_ [he2', hrc2]) (by orw_ [hA', hA0]))
        (fun Δ' k he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [hygieneP_liftN]; unfold hygieneP; ointro_c _hc
          olift_c he1'; olift_c he2'; olift_c hA'
          obtain ⟨hnat, _, hsucc⟩ := HygieneT_nat_zero_succ (env := env) (Δ := CtxHygieneT (liftN k g) :: Δ')
          exact hygiene_triple (weakNat _he1) (weakNat _he2) (weakNat _hA) (by orw_ [he1', hsucc]) (by orw_ [he2', hsucc])
            (by orw_ [hA', numT_enc_forallE nat nat, HygieneT_pi (by otype) (by otype), hnat, add_zero]))
        (fun Δ' k he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [hygieneP_liftN]; unfold hygieneP; ointro_c _hc
          olift_c he1'; olift_c he2'; olift_c hA'
          obtain ⟨hnat, hzero, _⟩ := HygieneT_nat_zero_succ (env := env) (Δ := CtxHygieneT (liftN k g) :: Δ')
          exact hygiene_triple (weakNat _he1) (weakNat _he2) (weakNat _hA)
            (by orw_ [he1', hzero]) (by orw_ [he2', hzero]) (by orw_ [hA', hnat]))
        (fun Δ' k he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [hygieneP_liftN]; unfold hygieneP; ointro_c _hc
          olift_c he1'; olift_c he2'; olift_c hA'
          obtain ⟨hnat, _, _⟩ := HygieneT_nat_zero_succ (env := env) (Δ := CtxHygieneT (liftN k g) :: Δ')
          ohave hs1 : (HygieneT (numT (encExpr (.sort (.succ .zero)))) =ₒ zero) := by
            orw_ [numT_enc_sort (.succ .zero), HygieneT_sort (by otype)]
            have h1 : encLevel (.succ .zero) = 1 := rfl
            rw [h1]
            ohave h1t : (tagT 4 1 zero =ₒ lit 1) := by unfold tagT; orw_ [mul_zero, zero_add]
            ohave hlv : (levT (numT 1) =ₒ lit 2) := by
              orw_ [numT_lit 1, ← h1t, levT_succ Obj.zeroTy, levT_zero]
              rw [lit_eq_succ (j := 0)]; exact ifzT_succ Obj.zeroTy Obj.zeroTy (litTy 2)
            orw_ [hlv]; rw [lit_eq_succ (j := 1)]; exact ifzT_succ (litTy 1) (litTy 1) Obj.zeroTy
          exact hygiene_triple (weakNat _he1) (weakNat _he2) (weakNat _hA)
            (by orw_ [he1', hnat]) (by orw_ [he2', hnat]) (by orw_ [hA', hs1])))
    -- 5: appDF
    (fun {Δ g D B f1 f2 a1 a2} _ hD hB hf1 hf2 ha1 ha2 _ _ ih1 ih2 => by
      unfold hygieneP at ih1 ih2 ⊢; ointro_c hc; olift_c ih1; olift_c ih2
      obtain ⟨hf1h, hf2h, hpi⟩ := hygiene_split (weakNat hf1) (weakNat hf2) (by otype) (ih1.mp hc)
      obtain ⟨ha1h, ha2h, _⟩ := hygiene_split (weakNat ha1) (weakNat ha2) (weakNat hD) (ih2.mp hc)
      ohave hp : (HygieneT (add (mul (lit 7) (pair D.lift B.lift)) (lit 5)) =ₒ add (HygieneT D.lift) (HygieneT B.lift)) :=
        HygieneT_pi (weakNat hD) (weakNat hB)
      simp only [VExpr.lift] at hp; orw_ [hp] at hpi
      obtain ⟨_, hBh⟩ := add_eq_zero_both (by otype) (by otype) hpi
      exact hygiene_triple (by otype) (by otype) (by otype)
        (by orw_ [HygieneT_app (weakNat hf1) (weakNat ha1), hf1h, ha1h, add_zero])
        (by orw_ [HygieneT_app (weakNat hf2) (weakNat ha2), hf2h, ha2h, add_zero])
        (HygieneT_instT (weakNat hB) (weakNat ha1) Obj.zeroTy hBh ha1h))
    -- 6: lamDF
    (fun {Δ g u D1 D2 b1 b2 B} hg _ hD1 hD2 hb1 hb2 hB _ _ ihD ihb => by
      unfold hygieneP at ihD ihb ⊢; ointro_c hc; olift_c ihD; olift_c ihb
      obtain ⟨hD1h, hD2h, _⟩ := hygiene_split (weakNat hD1) (weakNat hD2) (by otype) (ihD.mp hc)
      obtain ⟨hb1h, hb2h, hBh⟩ := hygiene_split (weakNat hb1) (weakNat hb2) (weakNat hB)
        (ihb.mp (CtxHygieneT_cons (weakNat hg) (weakNat hD1) hc hD1h))
      exact hygiene_triple (by otype) (by otype) (by otype)
        (by orw_ [HygieneT_lam (weakNat hD1) (weakNat hb1), hD1h, hb1h, add_zero])
        (by orw_ [HygieneT_lam (weakNat hD2) (weakNat hb2), hD2h, hb2h, add_zero])
        (by orw_ [HygieneT_pi (weakNat hD1) (weakNat hB), hD1h, hBh, add_zero]))
    -- 7: forallEDF
    (fun {Δ g u v D1 D2 B1 B2} hg hu hv hD1 hD2 hB1 hB2 hlu hlv _ _ ihD ihB => by
      unfold hygieneP at ihD ihB ⊢; ointro_c hc; olift_c ihD; olift_c ihB; olift_c hlu; olift_c hlv
      obtain ⟨hD1h, hD2h, _⟩ := hygiene_split (weakNat hD1) (weakNat hD2) (by otype) (ihD.mp hc)
      obtain ⟨hB1h, hB2h, _⟩ := hygiene_split (weakNat hB1) (weakNat hB2) (by otype)
        (ihB.mp (CtxHygieneT_cons (weakNat hg) (weakNat hD1) hc hD1h))
      have him_pos := levT_pos_of_le1 (by otype : Tm env _ (tagT 4 3 (pair u.lift v.lift)))
        (le1T_imax_of_le1 (weakNat hu) (weakNat hv) hlu hlv)
      exact hygiene_triple (by otype) (by otype) (by otype)
        (by orw_ [HygieneT_pi (weakNat hD1) (weakNat hB1), hD1h, hB1h, add_zero])
        (by orw_ [HygieneT_pi (weakNat hD2) (weakNat hB2), hD2h, hB2h, add_zero])
        (by orw_ [HygieneT_sort (by otype), ifz_one_zero_of_pos (by otype) him_pos]))
    -- 8: defeqDF
    (fun {Δ _ _ A1 A2 e1 e2} _ _ hA1 hA2 he1 he2 _ _ ihA ihe => by
      unfold hygieneP at ihA ihe ⊢; ointro_c hc; olift_c ihA; olift_c ihe
      obtain ⟨_, hA2h, _⟩ := hygiene_split (weakNat hA1) (weakNat hA2) (by otype) (ihA.mp hc)
      obtain ⟨he1h, he2h, _⟩ := hygiene_split (weakNat he1) (weakNat he2) (weakNat hA1) (ihe.mp hc)
      exact hygiene_triple (weakNat he1) (weakNat he2) (weakNat hA2) he1h he2h hA2h)
    -- 9: beta
    (fun {Δ g D b B a} hg hD hb hB ha _ _ ihb iha => by
      unfold hygieneP at ihb iha ⊢; ointro_c hc; olift_c ihb; olift_c iha
      obtain ⟨hah, _, hDh⟩ := hygiene_split (weakNat ha) (weakNat ha) (weakNat hD) (iha.mp hc)
      obtain ⟨hbh, _, hBh⟩ := hygiene_split (weakNat hb) (weakNat hb) (weakNat hB)
        (ihb.mp (CtxHygieneT_cons (weakNat hg) (weakNat hD) hc hDh))
      exact hygiene_triple (by otype) (by otype) (by otype)
        (by orw_ [HygieneT_app (by otype) (weakNat ha), HygieneT_lam (weakNat hD) (weakNat hb), hDh, hbh, hah, add_zero, add_zero])
        (HygieneT_instT (weakNat hb) (weakNat ha) Obj.zeroTy hbh hah)
        (HygieneT_instT (weakNat hB) (weakNat ha) Obj.zeroTy hBh hah))
    -- 10: eta
    (fun {Δ g e D B} _ he hD hB _ ihe => by
      unfold hygieneP at ihe ⊢; ointro_c hc; olift_c ihe
      obtain ⟨heh, _, hpi⟩ := hygiene_split (weakNat he) (weakNat he) (by otype) (ihe.mp hc)
      ohave hp : (HygieneT (add (mul (lit 7) (pair D.lift B.lift)) (lit 5)) =ₒ add (HygieneT D.lift) (HygieneT B.lift)) :=
        HygieneT_pi (weakNat hD) (weakNat hB)
      simp only [VExpr.lift] at hp
      have hpi_sum := otrans (osymm hp) hpi
      obtain ⟨hDh, _⟩ := add_eq_zero_both (by otype) (by otype) hpi_sum
      ohave hz0 : (HygieneT zero =ₒ zero) := by
        have h0 := HygieneT_bvar (env := env) (Γ := CtxHygieneT g :: Δ) Obj.zeroTy
        unfold tagT at h0; orw_ [mul_zero, zero_add] at h0; exact h0
      exact hygiene_triple (by otype) (weakNat he) (by otype)
        (by orw_ [HygieneT_lam (weakNat hD) (by otype), HygieneT_app (by otype) Obj.zeroTy,
                  hDh, HygieneT_liftT (litTy 1) (weakNat he) Obj.zeroTy, heh, hz0, add_zero, add_zero])
        heh hpi)
    -- 11: proofIrrel
    (fun {Δ _ p h1 h2} _ hp hh1 hh2 _ _ _ ihp ih1 ih2 => by
      unfold hygieneP at ihp ih1 ih2 ⊢; ointro_c hc; olift_c ihp; olift_c ih1; olift_c ih2
      obtain ⟨hph, _, _⟩ := hygiene_split (weakNat hp) (weakNat hp) (litTy 1) (ihp.mp hc)
      obtain ⟨h1h, _, _⟩ := hygiene_split (weakNat hh1) (weakNat hh1) (weakNat hp) (ih1.mp hc)
      obtain ⟨h2h, _, _⟩ := hygiene_split (weakNat hh2) (weakNat hh2) (weakNat hp) (ih2.mp hc)
      exact hygiene_triple (weakNat hh1) (weakNat hh2) (weakNat hp) h1h h2h hph)
    -- 12: extra
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_extra_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k u hu hle1 he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [hygieneP_liftN]; unfold hygieneP; ointro_c _hc
          olift_c he1'; olift_c he2'; olift_c hA'; olift_c hle1
          obtain ⟨h1, h2, h3⟩ := HygieneT_iotaSucc (weakNat hu) (levT_pos_of_le1 (weakNat hu) hle1)
          exact hygiene_triple (weakNat _he1) (weakNat _he2) (weakNat _hA)
            (by orw_ [he1', h1]) (by orw_ [he2', h2]) (by orw_ [hA', h3]))
        (fun Δ' k u hu hle1 he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [hygieneP_liftN]; unfold hygieneP; ointro_c _hc
          olift_c he1'; olift_c he2'; olift_c hA'; olift_c hle1
          obtain ⟨h1, h2, h3⟩ := HygieneT_iotaZero (weakNat hu) (levT_pos_of_le1 (weakNat hu) hle1)
          exact hygiene_triple (weakNat _he1) (weakNat _he2) (weakNat _hA)
            (by orw_ [he1', h1]) (by orw_ [he2', h2]) (by orw_ [hA', h3])))
    hg he1 he2 hT hd
  exact hP.mp hctx

end HygieneLaws

end Incomplete.RealizeObj
