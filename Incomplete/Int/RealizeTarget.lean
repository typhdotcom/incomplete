module
import all Init.Prelude
import all Lean.Level

public import Incomplete.Int.RealizeHygiene
public import Incomplete.Int.ElimDNEPrefix
public import Incomplete.Int.EvalClose

/-!
# Target `BDeriv natT` Combinators (`RealizeTarget`)

Provides the target-side `BDeriv natT` machinery for `RealizeSubCode`, `RealizeInhab`, and `RealizeMain`:
- **Part 1**: Direct `BDeriv natT` intros for `Nat.rec.{u}` (`BDeriv_rec_constDF`),
  `iotaSucc.{u}` (`BDeriv_iotaSucc_extra`), `iotaZero.{u}` (`BDeriv_iotaZero_extra`)
  at arbitrary symbolic levels `u` with `le1T u = 0`, plus closed `natEnv` lifts
  (`natCode`, `zero`, `succ`, `predTyCode`, `relTyCode`, `truePredCode`, `rzNatCode`, `litT`).
- **Part 2**: Generic 1-, 2-, and 3-hole template combinators (`BDeriv_tmpl1`, `BDeriv_tmpl2`, `BDeriv_tmpl3`),
  yielding target `BDeriv` congruence for `EvT`, `appTT`, `EqNT`, `lamTT`, `EvalTT`, `instTT`,
  `liftTT`, `bvarETT`, `constETT`, `leqS1TT`, plus `krPiPropSmallT`, `krPiPropLargeT`, `rzPiSmallT`, `rzPiLargeT`.
-/

@[expose] public section

namespace Incomplete.RealizeObj
open Lean4Lean
open Obj hiding tlL appT appT_liftN appT_inst
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct
  FriedmanObj FriedmanCtx FriedmanSound Realize EvalPR EvalLaws EvalClose
open ElimDNE (ClosedPrefix consNums BDeriv.of_closed_prefix)

attribute [local irreducible] krRzT flevelT nthLvlT nthExprT nthBvarT instL1T
  extSt liftListT instListT isLargeT
  krPiPropSmallT krPiPropLargeT rzPiSmallT rzPiLargeT
  krT rzT krLevelT packSt stγ stK stR stV stSh
  NoLargeSortT isLargeFamT okTyT lsPosT HygieneT

/-! ### Part 1: Singleton-List PR Helpers & `rec` / `iota` `BDeriv` Intros -/

section NatRecIotaIntros
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

private theorem osymm {Δ : List VExpr} {a b : VExpr}
    (h : Thm env Δ (a =ₒ b)) (ha : Tm env Δ a := by otype) (hb : Tm env Δ b := by otype) :
    Thm env Δ (b =ₒ a) := Thm.symm ha hb h

private theorem otrans {Δ : List VExpr} {a b c : VExpr}
    (h1 : Thm env Δ (a =ₒ b)) (h2 : Thm env Δ (b =ₒ c))
    (ha : Tm env Δ a := by otype) (hb : Tm env Δ b := by otype) (hc : Tm env Δ c := by otype) :
    Thm env Δ (a =ₒ c) := Thm.trans ha hb hc h1 h2

private theorem bnd_allStep : bnd allStep ≤ 2 := by unfold allStep; have := Obj.bnd_levStep; obnd
private theorem bnd_le1Step : bnd le1Step ≤ 2 := by unfold le1Step; have := Obj.bnd_levStep; obnd
private theorem bnd_eqvStep : bnd eqvStep ≤ 2 := by unfold eqvStep; have := Obj.bnd_levStep; obnd

private theorem cov_lenStep_zero : Thm env Γ (ev (covC lenStep) [zero] =ₒ zero) := by
  have h := cov_eq Obj.bnd_lenStep (env := env) (Γ := Γ) Obj.zeroTy
  have hl : Tms env Γ [zero, hist lenStep zero] := by otype
  have h0 : Thm env Γ (ev (var 0) [zero, hist lenStep zero] =ₒ zero) := by
    rw [ev_var]; simp only [List.getD_cons_zero]; orefl
  have h1 := otrans h (ev_ifz_zero (f := lenStep) rfl hl h0)
  rw [ev_num, lit_zero] at h1; exact h1

private theorem cov_lenStep_singleton {u : VExpr} (hu : Tm env Γ u) :
    Thm env Γ (ev (covC lenStep) [S (pair u zero)] =ₒ lit 1) := by
  let L := S (pair u zero)
  have hL : Tm env Γ L := by otype
  have h := cov_eq Obj.bnd_lenStep hL
  have hl : Tms env Γ [L, hist lenStep L] := by otype
  have h0 : Thm env Γ (ev (var 0) [L, hist lenStep L] =ₒ S (pair u zero)) := by
    rw [ev_var]; simp only [List.getD_cons_zero]; orefl
  have h1 := otrans h (ev_ifz_succ (f := lenStep) rfl hl (by otype : Tm env Γ (pair u zero)) h0)
  rw [ev_succ] at h1
  have hlt : Thm env Γ (zero <ₒ L) := succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
  have hh : Thm env Γ (ev (histAt (sndC (leq (var 0) (num 1)))) [L, hist lenStep L] =ₒ zero) := by
    have ha := ev_histAt (p := sndC (leq (var 0) (num 1))) hL (by otype : Tm env Γ (hist lenStep L))
    have hs : Thm env Γ (ev (sndC (leq (var 0) (num 1))) [L, hist lenStep L] =ₒ zero) := by
      orw_ [ev_sndC hl, ev_leq rfl hl, sub_one_succ (by otype), snd_pair hu Obj.zeroTy]
    orw_ [ha, hs, nth_hist_lt Obj.bnd_lenStep Obj.zeroTy hL hlt, cov_lenStep_zero]
  orw_ [hh] at h1; exact h1

private theorem cov_allStep_zero : Thm env Γ (ev (covC allStep) [zero] =ₒ zero) := by
  have h := cov_eq bnd_allStep (env := env) (Γ := Γ) Obj.zeroTy
  have hl : Tms env Γ [zero, hist allStep zero] := by otype
  have h0 : Thm env Γ (ev (var 0) [zero, hist allStep zero] =ₒ zero) := by
    rw [ev_var]; simp only [List.getD_cons_zero]; orefl
  have h1 := otrans h (ev_ifz_zero (f := allStep) rfl hl h0)
  rw [ev_num, lit_zero] at h1; exact h1

private theorem cov_allStep_singleton {u : VExpr} (hu : Tm env Γ u)
    (hpos : Thm env Γ (zero <ₒ levT u)) :
    Thm env Γ (ev (covC allStep) [S (pair u zero)] =ₒ zero) := by
  let L := S (pair u zero)
  have hL : Tm env Γ L := by otype
  have h := cov_eq bnd_allStep hL
  have hl : Tms env Γ [L, hist allStep L] := by otype
  have h0 : Thm env Γ (ev (var 0) [L, hist allStep L] =ₒ S (pair u zero)) := by
    rw [ev_var]; simp only [List.getD_cons_zero]; orefl
  have h1 := otrans h (ev_ifz_succ (f := allStep) rfl hl (by otype : Tm env Γ (pair u zero)) h0)
  have hlt : Thm env Γ (zero <ₒ L) := succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
  have hh : Thm env Γ (ev (histAt (sndC (leq (var 0) (num 1)))) [L, hist allStep L] =ₒ zero) := by
    have ha := ev_histAt (p := sndC (leq (var 0) (num 1))) hL (by otype : Tm env Γ (hist allStep L))
    have hs : Thm env Γ (ev (sndC (leq (var 0) (num 1))) [L, hist allStep L] =ₒ zero) := by
      orw_ [ev_sndC hl, ev_leq rfl hl, sub_one_succ (by otype), snd_pair hu Obj.zeroTy]
    orw_ [ha, hs, nth_hist_lt bnd_allStep Obj.zeroTy hL hlt, cov_allStep_zero]
  have hlev : Thm env Γ (ev (levAt (fstC (leq (var 0) (num 1)))) [L, hist allStep L] =ₒ levT u) := by
    have ha := ev_levAt (p := fstC (leq (var 0) (num 1))) hl
    have hf : Thm env Γ (ev (fstC (leq (var 0) (num 1))) [L, hist allStep L] =ₒ u) := by
      orw_ [ev_fstC hl, ev_leq rfl hl, sub_one_succ (by otype), fst_pair hu Obj.zeroTy]
    orw_ [ha, hf]
  have hnz : Thm env Γ (ev (notz (levAt (fstC (leq (var 0) (num 1))))) [L, hist allStep L] =ₒ zero) := by
    refine cases_zero_succ (by otype : Tm env Γ (levT u)) (by otype) ?_ ?_
    · ointro_c hz; olift_c hpos; orw_ [hz] at hpos
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype)
    · ointro_c; ointro_c hS; olift_c hlev
      exact ev_notz_succ (by otype : Tms env _ [L.lift.lift, hist allStep L.lift.lift]) (by otype) (otrans hlev hS)
  exact otrans h1 (ev_andz_zero rfl hl hnz hh)

private theorem cov_le1Step_zero : Thm env Γ (ev (covC le1Step) [zero] =ₒ zero) := by
  have h := cov_eq bnd_le1Step (env := env) (Γ := Γ) Obj.zeroTy
  have hl : Tms env Γ [zero, hist le1Step zero] := by otype
  have h0 : Thm env Γ (ev (var 0) [zero, hist le1Step zero] =ₒ zero) := by
    rw [ev_var]; simp only [List.getD_cons_zero]; orefl
  have h1 := otrans h (ev_ifz_zero (f := le1Step) rfl hl h0)
  rw [ev_num, lit_zero] at h1; exact h1

private theorem cov_le1Step_singleton {u : VExpr} (hu : Tm env Γ u)
    (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (ev (covC le1Step) [S (pair u zero)] =ₒ zero) := by
  let L := S (pair u zero)
  have hL : Tm env Γ L := by otype
  have h := cov_eq bnd_le1Step hL
  have hl : Tms env Γ [L, hist le1Step L] := by otype
  have h0 : Thm env Γ (ev (var 0) [L, hist le1Step L] =ₒ S (pair u zero)) := by
    rw [ev_var]; simp only [List.getD_cons_zero]; orefl
  have h1 := otrans h (ev_ifz_succ (f := le1Step) rfl hl (by otype : Tm env Γ (pair u zero)) h0)
  have hlt : Thm env Γ (zero <ₒ L) := succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
  have hh : Thm env Γ (ev (histAt (sndC (leq (var 0) (num 1)))) [L, hist le1Step L] =ₒ zero) := by
    have ha := ev_histAt (p := sndC (leq (var 0) (num 1))) hL (by otype : Tm env Γ (hist le1Step L))
    have hs : Thm env Γ (ev (sndC (leq (var 0) (num 1))) [L, hist le1Step L] =ₒ zero) := by
      orw_ [ev_sndC hl, ev_leq rfl hl, sub_one_succ (by otype), snd_pair hu Obj.zeroTy]
    orw_ [ha, hs, nth_hist_lt bnd_le1Step Obj.zeroTy hL hlt, cov_le1Step_zero]
  have hf : Thm env Γ (ev (fstC (leq (var 0) (num 1))) [L, hist le1Step L] =ₒ u) := by
    orw_ [ev_fstC hl, ev_leq rfl hl, sub_one_succ (by otype), fst_pair hu Obj.zeroTy]
  have hle' : Thm env Γ (ev (le1C (fstC (leq (var 0) (num 1)))) [L, hist le1Step L] =ₒ zero) := by
    have hlev : Thm env Γ (ev (levAt (fstC (leq (var 0) (num 1)))) [L, hist le1Step L] =ₒ levT u) := by
      orw_ [ev_levAt (p := fstC (leq (var 0) (num 1))) hl, hf]
    have hle1' : Thm env Γ (ev (andz (notz (levAt (var 0))) (leq (levAt (var 0)) (num 2))) [u] =ₒ zero) := hle
    obtain ⟨hnz0, hle20⟩ := andz_zero (by otype : Tms env Γ [u]) hle1'
    have hlu : Thm env Γ (ev (levAt (var 0)) [u] =ₒ levT u) := by
      have hp := ev_levAt (p := var 0) (by otype : Tms env Γ [u])
      rw [ev_var] at hp; simp only [List.getD_cons_zero] at hp; exact hp
    refine ev_andz_zero rfl hl ?_ ?_
    · refine cases_zero_succ (by otype : Tm env Γ (levT u)) (by otype) ?_ ?_
      · ointro_c hz; olift_c hnz0; olift_c hlu
        have hnz' := otrans (osymm (ev_ifz_zero (f := notz (levAt (var 0))) rfl (by otype : Tms env _ [u.lift]) (otrans hlu hz))) hnz0
        rw [ev_num] at hnz'
        exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp hnz') (by otype)
      · ointro_c; ointro_c hS; olift_c hlev
        exact ev_notz_succ (by otype : Tms env _ [L.lift.lift, hist le1Step L.lift.lift]) (by otype) (otrans hlev hS)
    · orw_ [ev_leq rfl (by otype : Tms env Γ [u]), hlu] at hle20
      orw_ [ev_leq rfl hl, hlev, hle20]
  exact otrans h1 (ev_andz_zero rfl hl hle' hh)

private theorem cov_eqvStep_zero : Thm env Γ (ev (covC eqvStep) [pair zero zero] =ₒ zero) := by
  let p := pair zero zero
  have hp : Tm env Γ p := by otype
  have h := cov_eq bnd_eqvStep hp
  have hl : Tms env Γ [p, hist eqvStep p] := by otype
  have hf : Thm env Γ (ev (fstC (var 0)) [p, hist eqvStep p] =ₒ zero) := by
    orw_ [ev_fstC hl, fst_pair Obj.zeroTy Obj.zeroTy]
  have hs : Thm env Γ (ev (sndC (var 0)) [p, hist eqvStep p] =ₒ zero) := by
    orw_ [ev_sndC hl, snd_pair Obj.zeroTy Obj.zeroTy]
  have h1 := otrans h (ev_ifz_zero (f := eqvStep) rfl hl hf)
  have h2 := otrans h1 (ev_ifz_zero rfl hl hs)
  rw [ev_num, lit_zero] at h2; exact h2

private theorem cov_eqvStep_singleton {u1 u2 : VExpr} (hu1 : Tm env Γ u1) (hu2 : Tm env Γ u2)
    (heq : Thm env Γ (levT u1 =ₒ levT u2)) :
    Thm env Γ (ev (covC eqvStep) [pair (S (pair u1 zero)) (S (pair u2 zero))] =ₒ zero) := by
  let p := pair (S (pair u1 zero)) (S (pair u2 zero))
  have hp : Tm env Γ p := by otype
  have h := cov_eq bnd_eqvStep hp
  have hl : Tms env Γ [p, hist eqvStep p] := by otype
  have hf : Thm env Γ (ev (fstC (var 0)) [p, hist eqvStep p] =ₒ S (pair u1 zero)) := by
    orw_ [ev_fstC hl, fst_pair (by otype) (by otype)]
  have hs : Thm env Γ (ev (sndC (var 0)) [p, hist eqvStep p] =ₒ S (pair u2 zero)) := by
    orw_ [ev_sndC hl, snd_pair (by otype) (by otype)]
  have h1 := otrans h (ev_ifz_succ (f := eqvStep) rfl hl (by otype) hf)
  have h2 := otrans h1 (ev_ifz_succ rfl hl (by otype) hs)
  have hlev1 : Thm env Γ (ev (levAt (fstC (leq (fstC (var 0)) (num 1)))) [p, hist eqvStep p] =ₒ levT u1) := by
    orw_ [ev_levAt (p := fstC (leq (fstC (var 0)) (num 1))) hl, ev_fstC hl, ev_leq rfl hl, hf, sub_one_succ (by otype), fst_pair hu1 Obj.zeroTy]
  have hlev2 : Thm env Γ (ev (levAt (fstC (leq (sndC (var 0)) (num 1)))) [p, hist eqvStep p] =ₒ levT u2) := by
    orw_ [ev_levAt (p := fstC (leq (sndC (var 0)) (num 1))) hl, ev_fstC hl, ev_leq rfl hl, hs, sub_one_succ (by otype), fst_pair hu2 Obj.zeroTy]
  have heqz : Thm env Γ (ev (eqz (levAt (fstC (leq (fstC (var 0)) (num 1)))) (levAt (fstC (leq (sndC (var 0)) (num 1))))) [p, hist eqvStep p] =ₒ zero) :=
    ev_eqz_of_eq hl (by orw_ [hlev1, hlev2, heq])
  have hlt : Thm env Γ (pair zero zero <ₒ p) := by
    refine pair_lt_pair Obj.zeroTy Obj.zeroTy (by otype) (by otype) ?_
    orw_ [add_zero Obj.zeroTy, add_succ (by otype) (by otype)]
    exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
  have hh : Thm env Γ (ev (histAt (cpair (sndC (leq (fstC (var 0)) (num 1))) (sndC (leq (sndC (var 0)) (num 1))))) [p, hist eqvStep p] =ₒ zero) := by
    have ha := ev_histAt (p := cpair (sndC (leq (fstC (var 0)) (num 1))) (sndC (leq (sndC (var 0)) (num 1)))) hp (by otype : Tm env Γ (hist eqvStep p))
    have hcp : Thm env Γ (ev (cpair (sndC (leq (fstC (var 0)) (num 1))) (sndC (leq (sndC (var 0)) (num 1)))) [p, hist eqvStep p] =ₒ pair zero zero) := by
      orw_ [ev_cpair hl, ev_sndC hl, ev_leq rfl hl, hf, sub_one_succ (by otype), snd_pair hu1 Obj.zeroTy,
            ev_sndC hl, ev_leq rfl hl, hs, sub_one_succ (by otype), snd_pair hu2 Obj.zeroTy]
    orw_ [ha, hcp, nth_hist_lt bnd_eqvStep (by otype : Tm env Γ (pair zero zero)) hp hlt, cov_eqvStep_zero]
  exact otrans h2 (ev_andz_zero rfl hl heqz hh)

private theorem levT_pos_of_le1' {u : VExpr} (hu : Tm env Γ u)
    (hle : Thm env Γ (le1T u =ₒ zero)) : Thm env Γ (zero <ₒ levT u) := by
  have hd := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp hle
  refine Thm.disjEH (by otype) (by otype) (by otype) hd
    (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact succ_le_succ Obj.zeroTy Obj.zeroTy (zero_le Obj.zeroTy))
    (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact succ_le_succ Obj.zeroTy (litTy 1) (zero_le (litTy 1)))

/-- Direct `BDeriv natT` introduction for `Nat.rec.{u1} ≡ Nat.rec.{u2} : recTyT u1`
at arbitrary symbolic levels `u1, u2` with `le1T u1 = 0` and `levT u1 = levT u2`. -/
theorem BDeriv_rec_constDF {g u1 u2 : VExpr} (hg : Tm env Γ g) (hu1 : Tm env Γ u1) (hu2 : Tm env Γ u2)
    (hle1 : Thm env Γ (le1T u1 =ₒ zero)) (heqv : Thm env Γ (levT u1 =ₒ levT u2)) :
    Thm env Γ (BDeriv natT g (recConstT u1) (recConstT u2) (recTyT u1)) := by
  let recCi : VConstant := ⟨1, recTy⟩
  let L1 := S (pair u1 zero)
  let L2 := S (pair u2 zero)
  let J := judgT g (recConstT u1) (recConstT u2) (recTyT u1)
  generalize hx : pair J (pair (numT (encName ``Nat.rec)) (pair (numT (encConst recCi)) (pair L1 L2))) = x
  have hxT : Tm env Γ x := by subst hx; otype
  obtain ⟨x0, x1, x2, x3, x4⟩ := tuple5 (by otype : Tm env Γ J) (by otype) (by otype) (by otype : Tm env Γ L1) (by otype : Tm env Γ L2) hx.symm
  have ⟨j0, _, _, _⟩ := tuple4 (x := J) hg (by otype) (by otype) (by otype) rfl
  refine BDeriv.intro hg (by otype) (by otype) (by otype) (by otype : Tm env Γ (tagT 16 4 x)) ?_ ?_ ?_
  · generalize hn : tagT 16 4 x = n
    have hnT : Tm env Γ n := by subst hn; otype
    generalize hH : hist (certStep natT (fun _ => true)) n = H
    have hHT : Tm env Γ H := by subst hH; otype
    have hL : Tms env Γ [n, H] := by otype
    have hX : Thm env Γ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw_ [ev_divC hL, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 4) (lit_lt (by decide))
    have hJ : Thm env Γ (ev jC [n, H] =ₒ J) := by
      show Thm env Γ (ev (fldC 0 xC) [n, H] =ₒ _); orw_ [ev_fldC hL, hX, x0]
    have hF1 : Thm env Γ (ev (fldC 1 xC) [n, H] =ₒ numT (encName ``Nat.rec)) := by orw_ [ev_fldC hL, hX, x1]
    have hF2 : Thm env Γ (ev (fldC 2 xC) [n, H] =ₒ numT (encConst recCi)) := by orw_ [ev_fldC hL, hX, x2]
    have hF3 : Thm env Γ (ev (fldC 3 xC) [n, H] =ₒ L1) := by orw_ [ev_fldC hL, hX, x3]
    have hR4 : Thm env Γ (ev (restC 4 xC) [n, H] =ₒ L2) := by orw_ [ev_restC hL, hX, x4]
    orw_ [certT_eq hnT]; rw [hH]
    have hstep := ev_certStep_tag (T := natT) (R := fun _ => true) (t := 4) (by decide) hxT hHT
    rw [ite_eq_left rfl, show add (mul (lit 16) x) (lit 4) = n from hn] at hstep
    orw_ [hstep]; unfold ruleC natT constDFC
    have hnm_eq : Thm env Γ (ev (eqz (fldC 1 xC) (numC (encName ``Nat.rec))) [n, H] =ₒ zero) :=
      ev_eqz_of_eq hL (by rw [ev_numC_ctx]; exact hF1)
    orw_ [ev_ifz_zero rfl hL hnm_eq]
    unfold constEntryC constHdC
    have hpos1 := levT_pos_of_le1' hu1 hle1
    have hpos2 : Thm env Γ (zero <ₒ levT u2) := by orw_ [← heqv]; exact hpos1
    have hlen1 : Thm env Γ (ev (lenAt (fldC 3 xC)) [n, H] =ₒ lit 1) := by
      unfold lenAt
      have hp := ev_push (f := push (fldC 3 xC) (covC lenStep)) rfl hL
      rw [ev_take 1 (by unfold covC lenStep; obnd) (ev (fldC 3 xC) [n, H] :: [n, H])] at hp
      simp only [List.take_succ_cons, List.take_zero] at hp
      orw_ [hp, hF3, cov_lenStep_singleton hu1]
    have hall1 : Thm env Γ (ev (allAt (fldC 3 xC)) [n, H] =ₒ zero) := by
      unfold allAt
      have hp := ev_push (f := push (fldC 3 xC) (covC allStep)) rfl hL
      rw [ev_take 1 (by unfold covC; have := bnd_allStep; obnd) (ev (fldC 3 xC) [n, H] :: [n, H])] at hp
      simp only [List.take_succ_cons, List.take_zero] at hp
      orw_ [hp, hF3, cov_allStep_singleton hu1 hpos1]
    have hall2 : Thm env Γ (ev (allAt (restC 4 xC)) [n, H] =ₒ zero) := by
      unfold allAt
      have hp := ev_push (f := push (restC 4 xC) (covC allStep)) rfl hL
      rw [ev_take 1 (by unfold covC; have := bnd_allStep; obnd) (ev (restC 4 xC) [n, H] :: [n, H])] at hp
      simp only [List.take_succ_cons, List.take_zero] at hp
      orw_ [hp, hR4, cov_allStep_singleton hu2 hpos2]
    have heqv12 : Thm env Γ (ev (eqvAt (fldC 3 xC) (restC 4 xC)) [n, H] =ₒ zero) := by
      unfold eqvAt
      have hp := ev_push (f := push (cpair (fldC 3 xC) (restC 4 xC)) (covC eqvStep)) rfl hL
      rw [ev_take 1 (by unfold covC; have := bnd_eqvStep; obnd) (ev (cpair (fldC 3 xC) (restC 4 xC)) [n, H] :: [n, H])] at hp
      simp only [List.take_succ_cons, List.take_zero] at hp
      orw_ [hp, ev_cpair hL, hF3, hR4, cov_eqvStep_singleton hu1 hu2 heqv]
    have htmpl := ev_tmplE_recTy hL hu1 hF3
    refine ev_andz_zero rfl hL (ev_eqz_of_eq hL (by rw [ev_numC_ctx]; exact hF2))
      (ev_andz_zero rfl hL (ev_eqz_of_eq hL (by rw [ev_numC_ctx]; orw_ [hlen1, numT_lit 1]))
        (ev_andz_zero rfl hL hall1 (ev_andz_zero rfl hL hall2 (ev_andz_zero rfl hL heqv12 ?_))))
    refine ev_eqz_of_eq hL ?_
    orw_ [hJ, ev_judgC hL, ev_fldC hL, hJ, j0, ev_tagC hL, ev_tagC hL, ev_cpair hL, ev_cpair hL, hF1, hF3, hR4, htmpl]
    unfold J recConstT L1 L2; orefl
  · generalize hn : tagT 16 4 x = n
    have hnT : Tm env Γ n := by subst hn; otype
    generalize hH : hist leafStep n = H
    have hHT : Tm env Γ H := by subst hH; otype
    have hL : Tms env Γ [n, H] := by otype
    have hX : Thm env Γ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw_ [ev_divC hL, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 4) (lit_lt (by decide))
    have hF3 : Thm env Γ (ev (fldC 3 xC) [n, H] =ₒ L1) := by orw_ [ev_fldC hL, hX, x3]
    orw_ [leafT_eq hnT]; rw [hH]
    have hstep := ev_leafStep_tag (t := 4) (by decide) hxT hHT
    rw [show add (mul (lit 16) x) (lit 4) = n from hn] at hstep
    orw_ [hstep]; simp only [leafRule, le1At]
    have hp := ev_push (f := push (fldC 3 xC) (covC le1Step)) rfl hL
    rw [ev_take 1 (by unfold covC; have := bnd_le1Step; obnd) (ev (fldC 3 xC) [n, H] :: [n, H])] at hp
    simp only [List.take_succ_cons, List.take_zero] at hp
    orw_ [hp, hF3, cov_le1Step_singleton hu1 hle1]
  · unfold jT; orw_ [div_tag (by decide) hxT (litTy 4) (lit_lt (by decide)), x0]

/-- Direct `BDeriv natT` introduction for `iotaSucc` at any symbolic level `u` with `le1T u = 0`. -/
theorem BDeriv_iotaSucc_extra {g u : VExpr} (hg : Tm env Γ g) (hu : Tm env Γ u)
    (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (BDeriv natT g (iotaSuccLhsT u) (iotaSuccRhsT u) (iotaSuccTyT u)) := by
  let L := S (pair u zero)
  let J := judgT g (iotaSuccLhsT u) (iotaSuccRhsT u) (iotaSuccTyT u)
  generalize hx : pair J (pair (numT (encDefEq iotaSucc)) L) = x
  have hxT : Tm env Γ x := by subst hx; otype
  obtain ⟨x0, x1, x2⟩ := tuple3 (by otype : Tm env Γ J) (by otype) (by otype : Tm env Γ L) hx.symm
  have ⟨j0, _, _, _⟩ := tuple4 (x := J) hg (by otype) (by otype) (by otype) rfl
  refine BDeriv.intro hg (by otype) (by otype) (by otype) (by otype : Tm env Γ (tagT 16 12 x)) ?_ ?_ ?_
  · generalize hn : tagT 16 12 x = n
    have hnT : Tm env Γ n := by subst hn; otype
    generalize hH : hist (certStep natT (fun _ => true)) n = H
    have hHT : Tm env Γ H := by subst hH; otype
    have hL : Tms env Γ [n, H] := by otype
    have hX : Thm env Γ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw_ [ev_divC hL, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 12) (lit_lt (by decide))
    have hJ : Thm env Γ (ev jC [n, H] =ₒ J) := by
      show Thm env Γ (ev (fldC 0 xC) [n, H] =ₒ _); orw_ [ev_fldC hL, hX, x0]
    have hF1 : Thm env Γ (ev (fldC 1 xC) [n, H] =ₒ numT (encDefEq iotaSucc)) := by orw_ [ev_fldC hL, hX, x1]
    have hR2 : Thm env Γ (ev (restC 2 xC) [n, H] =ₒ L) := by orw_ [ev_restC hL, hX, x2]
    orw_ [certT_eq hnT]; rw [hH]
    have hstep := ev_certStep_tag (T := natT) (R := fun _ => true) (t := 12) (by decide) hxT hHT
    rw [ite_eq_left rfl, show add (mul (lit 16) x) (lit 12) = n from hn] at hstep
    orw_ [hstep]; unfold ruleC natT extraC
    have hdf_eq : Thm env Γ (ev (eqz (fldC 1 xC) (numC (encDefEq iotaSucc))) [n, H] =ₒ zero) :=
      ev_eqz_of_eq hL (by rw [ev_numC_ctx]; exact hF1)
    orw_ [ev_ifz_zero rfl hL hdf_eq]; unfold extraEntryC
    have hpos := levT_pos_of_le1' hu hle
    have hlen1 : Thm env Γ (ev (lenAt (restC 2 xC)) [n, H] =ₒ lit 1) := by
      unfold lenAt
      have hp := ev_push (f := push (restC 2 xC) (covC lenStep)) rfl hL
      rw [ev_take 1 (by unfold covC lenStep; obnd) (ev (restC 2 xC) [n, H] :: [n, H])] at hp
      simp only [List.take_succ_cons, List.take_zero] at hp
      orw_ [hp, hR2, cov_lenStep_singleton hu]
    have hall1 : Thm env Γ (ev (allAt (restC 2 xC)) [n, H] =ₒ zero) := by
      unfold allAt
      have hp := ev_push (f := push (restC 2 xC) (covC allStep)) rfl hL
      rw [ev_take 1 (by unfold covC; have := bnd_allStep; obnd) (ev (restC 2 xC) [n, H] :: [n, H])] at hp
      simp only [List.take_succ_cons, List.take_zero] at hp
      orw_ [hp, hR2, cov_allStep_singleton hu hpos]
    obtain ⟨ht1, ht2, ht3⟩ := ev_tmplE_iotaSucc hL hu hR2
    refine ev_andz_zero rfl hL (ev_eqz_of_eq hL (by rw [show iotaSucc.uvars = 1 from rfl, ev_numC_ctx]; orw_ [hlen1, numT_lit 1]))
      (ev_andz_zero rfl hL hall1 (ev_eqz_of_eq hL ?_))
    orw_ [hJ, ev_judgC hL, ev_fldC hL, hJ, j0, ht1, ht2, ht3]
  · generalize hn : tagT 16 12 x = n
    have hnT : Tm env Γ n := by subst hn; otype
    generalize hH : hist leafStep n = H
    have hHT : Tm env Γ H := by subst hH; otype
    have hL : Tms env Γ [n, H] := by otype
    have hX : Thm env Γ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw_ [ev_divC hL, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 12) (lit_lt (by decide))
    have hR2 : Thm env Γ (ev (restC 2 xC) [n, H] =ₒ L) := by orw_ [ev_restC hL, hX, x2]
    orw_ [leafT_eq hnT]; rw [hH]
    have hstep := ev_leafStep_tag (t := 12) (by decide) hxT hHT
    rw [show add (mul (lit 16) x) (lit 12) = n from hn] at hstep
    orw_ [hstep]; simp only [leafRule, le1At]
    have hp := ev_push (f := push (restC 2 xC) (covC le1Step)) rfl hL
    rw [ev_take 1 (by unfold covC; have := bnd_le1Step; obnd) (ev (restC 2 xC) [n, H] :: [n, H])] at hp
    simp only [List.take_succ_cons, List.take_zero] at hp
    orw_ [hp, hR2, cov_le1Step_singleton hu hle]
  · unfold jT; orw_ [div_tag (by decide) hxT (litTy 12) (lit_lt (by decide)), x0]

/-- Direct `BDeriv natT` introduction for `iotaZero` at any symbolic level `u` with `le1T u = 0`. -/
theorem BDeriv_iotaZero_extra {g u : VExpr} (hg : Tm env Γ g) (hu : Tm env Γ u)
    (hle : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (BDeriv natT g (iotaZeroLhsT u) (iotaZeroRhsT u) (iotaZeroTyT u)) := by
  let L := S (pair u zero)
  let J := judgT g (iotaZeroLhsT u) (iotaZeroRhsT u) (iotaZeroTyT u)
  generalize hx : pair J (pair (numT (encDefEq iotaZero)) L) = x
  have hxT : Tm env Γ x := by subst hx; otype
  obtain ⟨x0, x1, x2⟩ := tuple3 (by otype : Tm env Γ J) (by otype) (by otype : Tm env Γ L) hx.symm
  have ⟨j0, _, _, _⟩ := tuple4 (x := J) hg (by otype) (by otype) (by otype) rfl
  refine BDeriv.intro hg (by otype) (by otype) (by otype) (by otype : Tm env Γ (tagT 16 12 x)) ?_ ?_ ?_
  · generalize hn : tagT 16 12 x = n
    have hnT : Tm env Γ n := by subst hn; otype
    generalize hH : hist (certStep natT (fun _ => true)) n = H
    have hHT : Tm env Γ H := by subst hH; otype
    have hL : Tms env Γ [n, H] := by otype
    have hX : Thm env Γ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw_ [ev_divC hL, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 12) (lit_lt (by decide))
    have hJ : Thm env Γ (ev jC [n, H] =ₒ J) := by
      show Thm env Γ (ev (fldC 0 xC) [n, H] =ₒ _); orw_ [ev_fldC hL, hX, x0]
    have hF1 : Thm env Γ (ev (fldC 1 xC) [n, H] =ₒ numT (encDefEq iotaZero)) := by orw_ [ev_fldC hL, hX, x1]
    have hR2 : Thm env Γ (ev (restC 2 xC) [n, H] =ₒ L) := by orw_ [ev_restC hL, hX, x2]
    orw_ [certT_eq hnT]; rw [hH]
    have hstep := ev_certStep_tag (T := natT) (R := fun _ => true) (t := 12) (by decide) hxT hHT
    rw [ite_eq_left rfl, show add (mul (lit 16) x) (lit 12) = n from hn] at hstep
    orw_ [hstep]; unfold ruleC natT extraC
    have hne_succ : encDefEq iotaZero ≠ encDefEq iotaSucc := by decide
    have hsucc_ne : Thm env Γ (ev (eqz (fldC 1 xC) (numC (encDefEq iotaSucc))) [n, H] =ₒ
        S (lit ((encDefEq iotaSucc - encDefEq iotaZero) + (encDefEq iotaZero - encDefEq iotaSucc) - 1))) := by
      have hv : Thm env Γ (ev (eqz (fldC 1 xC) (numC (encDefEq iotaSucc))) [n, H] =ₒ
          lit ((encDefEq iotaSucc - encDefEq iotaZero) + (encDefEq iotaZero - encDefEq iotaSucc))) := by
        orw_ [ev_eqz rfl hL]; rw [ev_numC_ctx]
        orw_ [hF1, numT_lit (encDefEq iotaZero), numT_lit (encDefEq iotaSucc),
              lit_sub (encDefEq iotaZero) (encDefEq iotaSucc), lit_sub (encDefEq iotaSucc) (encDefEq iotaZero),
              add_lit]
      have heq_n : (encDefEq iotaSucc - encDefEq iotaZero) + (encDefEq iotaZero - encDefEq iotaSucc) =
          ((encDefEq iotaSucc - encDefEq iotaZero) + (encDefEq iotaZero - encDefEq iotaSucc) - 1) + 1 := by omega
      orw_ [hv]; rw [heq_n, lit_eq_succ]; orefl
    orw_ [ev_ifz_succ rfl hL (by otype) hsucc_ne]
    unfold extraC
    have hdf_eq : Thm env Γ (ev (eqz (fldC 1 xC) (numC (encDefEq iotaZero))) [n, H] =ₒ zero) :=
      ev_eqz_of_eq hL (by rw [ev_numC_ctx]; exact hF1)
    orw_ [ev_ifz_zero rfl hL hdf_eq]; unfold extraEntryC
    have hpos := levT_pos_of_le1' hu hle
    have hlen1 : Thm env Γ (ev (lenAt (restC 2 xC)) [n, H] =ₒ lit 1) := by
      unfold lenAt
      have hp := ev_push (f := push (restC 2 xC) (covC lenStep)) rfl hL
      rw [ev_take 1 (by unfold covC lenStep; obnd) (ev (restC 2 xC) [n, H] :: [n, H])] at hp
      simp only [List.take_succ_cons, List.take_zero] at hp
      orw_ [hp, hR2, cov_lenStep_singleton hu]
    have hall1 : Thm env Γ (ev (allAt (restC 2 xC)) [n, H] =ₒ zero) := by
      unfold allAt
      have hp := ev_push (f := push (restC 2 xC) (covC allStep)) rfl hL
      rw [ev_take 1 (by unfold covC; have := bnd_allStep; obnd) (ev (restC 2 xC) [n, H] :: [n, H])] at hp
      simp only [List.take_succ_cons, List.take_zero] at hp
      orw_ [hp, hR2, cov_allStep_singleton hu hpos]
    obtain ⟨ht1, ht2, ht3⟩ := ev_tmplE_iotaZero hL hu hR2
    refine ev_andz_zero rfl hL (ev_eqz_of_eq hL (by rw [show iotaZero.uvars = 1 from rfl, ev_numC_ctx]; orw_ [hlen1, numT_lit 1]))
      (ev_andz_zero rfl hL hall1 (ev_eqz_of_eq hL ?_))
    orw_ [hJ, ev_judgC hL, ev_fldC hL, hJ, j0, ht1, ht2, ht3]
  · generalize hn : tagT 16 12 x = n
    have hnT : Tm env Γ n := by subst hn; otype
    generalize hH : hist leafStep n = H
    have hHT : Tm env Γ H := by subst hH; otype
    have hL : Tms env Γ [n, H] := by otype
    have hX : Thm env Γ (ev xC [n, H] =ₒ x) := by
      simp only [xC]; orw_ [ev_divC hL, ← div_eq]; rw [← hn]
      exact div_tag (by decide) hxT (litTy 12) (lit_lt (by decide))
    have hR2 : Thm env Γ (ev (restC 2 xC) [n, H] =ₒ L) := by orw_ [ev_restC hL, hX, x2]
    orw_ [leafT_eq hnT]; rw [hH]
    have hstep := ev_leafStep_tag (t := 12) (by decide) hxT hHT
    rw [show add (mul (lit 16) x) (lit 12) = n from hn] at hstep
    orw_ [hstep]; simp only [leafRule, le1At]
    have hp := ev_push (f := push (restC 2 xC) (covC le1Step)) rfl hL
    rw [ev_take 1 (by unfold covC; have := bnd_le1Step; obnd) (ev (restC 2 xC) [n, H] :: [n, H])] at hp
    simp only [List.take_succ_cons, List.take_zero] at hp
    orw_ [hp, hR2, cov_le1Step_singleton hu hle]
  · unfold jT; orw_ [div_tag (by decide) hxT (litTy 12) (lit_lt (by decide)), x0]

/-! ### Closed `natEnv` Typing Lifts & `BDeriv_litT_ty` -/

theorem BDeriv_natCode_ty {g : VExpr} (hg : Tm env Γ g) :
    Thm env Γ (BDeriv natT g natCode natCode (sortE lvl1Code)) := by
  have h := BDeriv.of_closed (env := env) (Γ := Γ) (by simp [nat, VExpr.ClosedN]) (by simp [nat, VExpr.ClosedN])
    (show (VExpr.sort (.succ .zero)).ClosedN 0 from trivial) hasNat_natEnv.bnatT hg
  have hs : Thm env Γ (numT (encExpr (.sort (.succ .zero))) =ₒ sortE lvl1Code) := by
    orw_ [numT_enc_sort (.succ .zero)]
    have h1 : encLevel (.succ .zero) = 1 := rfl
    rw [h1]; unfold sortE lvl1Code; orw_ [numT_lit 1]
  exact bcongr_ty hs h

theorem BDeriv_zero_ty {g : VExpr} (hg : Tm env Γ g) :
    Thm env Γ (BDeriv natT g (numT (encExpr Incomplete.zero)) (numT (encExpr Incomplete.zero)) natCode) :=
  BDeriv.of_closed (by simp [Incomplete.zero, VExpr.ClosedN]) (by simp [Incomplete.zero, VExpr.ClosedN])
    (by simp [nat, VExpr.ClosedN]) hasNat_natEnv.bzeroT hg

theorem BDeriv_succ_ty {g : VExpr} (hg : Tm env Γ g) :
    Thm env Γ (BDeriv natT g (numT (encExpr Incomplete.succ)) (numT (encExpr Incomplete.succ)) (piE natCode natCode)) := by
  have h := BDeriv.of_closed (env := env) (Γ := Γ) (by simp [Incomplete.succ, VExpr.ClosedN]) (by simp [Incomplete.succ, VExpr.ClosedN])
    (by simp [nat, VExpr.ClosedN]) hasNat_natEnv.bsuccT hg
  exact bcongr_ty (numT_enc_forallE nat nat) h

theorem BDeriv_predTyCode_ty {g : VExpr} (hg : Tm env Γ g) :
    Thm env Γ (BDeriv natT g predTyCode predTyCode (sortE lvlImax11Code)) := by
  have hcl : predTy.ClosedN 0 := by simp [predTy, nat, VExpr.ClosedN]
  have hty : BDefEq natEnv [] predTy predTy (.sort (.imax (.succ .zero) (.succ .zero))) :=
    .forallEDF hasNat_natEnv.bnatT (.sortDF trivial trivial rfl rfl) trivial trivial (by decide) (by decide)
  have h := BDeriv.of_closed (env := env) (Γ := Γ) hcl hcl (show (VExpr.sort _).ClosedN 0 from trivial) hty hg
  have hs : Thm env Γ (numT (encExpr (.sort (.imax (.succ .zero) (.succ .zero)))) =ₒ sortE lvlImax11Code) := by
    orw_ [numT_enc_sort (.imax (.succ .zero) (.succ .zero))]; unfold sortE lvlImax11Code; orefl
  exact bcongr_ty hs h

theorem BDeriv_relTyCode_ty {g : VExpr} (hg : Tm env Γ g) :
    Thm env Γ (BDeriv natT g relTyCode relTyCode (sortE (imaxLT lvl1Code lvlImax11Code))) := by
  have hcl : relTy.ClosedN 0 := by simp [relTy, predTy, nat, VExpr.ClosedN]
  have hpred : BDefEq natEnv [nat] predTy predTy (.sort (.imax (.succ .zero) (.succ .zero))) :=
    .forallEDF (hasNat_natEnv.bnatT.weak natEnv_ordered) (.sortDF trivial trivial rfl rfl) trivial trivial (by decide) (by decide)
  have hty : BDefEq natEnv [] relTy relTy (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))) :=
    .forallEDF hasNat_natEnv.bnatT hpred trivial ⟨trivial, trivial⟩ (by decide) (by decide)
  have h := BDeriv.of_closed (env := env) (Γ := Γ) hcl hcl (show (VExpr.sort _).ClosedN 0 from trivial) hty hg
  have hs : Thm env Γ (numT (encExpr (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))))) =ₒ
      sortE (imaxLT lvl1Code lvlImax11Code)) := by
    orw_ [numT_enc_sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))]
    have h1 : encLevel (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))) =
        4 * pair 1 (encLevel (.imax (.succ .zero) (.succ .zero))) + 3 := rfl
    rw [h1]; unfold sortE imaxLT lvl1Code lvlImax11Code tagT
    have hmul : Thm env Γ (numT (4 * pair 1 (encLevel (.imax (.succ .zero) (.succ .zero))) + 3) =ₒ
        add (mul (lit 4) (pair (lit 1) (numT (encLevel (.imax (.succ .zero) (.succ .zero)))))) (lit 3)) := by
      have hp := ev_lits (env := env) (Γ := Γ) (tagC 4 3 (cpair (num 1) (var 0))) [encLevel (.imax (.succ .zero) (.succ .zero))]
      simp only [eval_tagC, eval_cpair, eval_num, eval_var, List.getD_cons_zero, List.map_cons, List.map_nil] at hp
      have hev : Thm env Γ (ev (tagC 4 3 (cpair (num 1) (var 0))) [lit (encLevel (.imax (.succ .zero) (.succ .zero)))] =ₒ
          add (mul (lit 4) (pair (lit 1) (lit (encLevel (.imax (.succ .zero) (.succ .zero)))))) (lit 3)) := by
        orw_ [ev_tagC (by otype), ev_cpair (by otype)]
      orw_ [numT_lit, ← hp, hev, ← numT_lit (encLevel (.imax (.succ .zero) (.succ .zero)))]
    orw_ [hmul]
  exact bcongr_ty hs h

theorem BDeriv_truePredCode_ty {g : VExpr} (hg : Tm env Γ g) :
    Thm env Γ (BDeriv natT g truePredCode truePredCode predTyCode) := by
  have hcl : truePred.ClosedN 0 := by simp [truePred, nat, trueS, VExpr.ClosedN]
  have hpcl : predTy.ClosedN 0 := by simp [predTy, nat, VExpr.ClosedN]
  exact BDeriv.of_closed hcl hcl hpcl (truePredTy (env := bounded natEnv) (Γ := [])) hg

theorem BDeriv_rzNatCode_ty {g : VExpr} (hg : Tm env Γ g) :
    Thm env Γ (BDeriv natT g rzNatCode rzNatCode relTyCode) := by
  have hcl : rzNat.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) (rzNatTy (env := bounded natEnv) (Γ := []))).1
  have hrcl : relTy.ClosedN 0 := by simp [relTy, predTy, nat, VExpr.ClosedN]
  exact BDeriv.of_closed hcl hcl hrcl (rzNatTy (env := bounded natEnv) (Γ := [])) hg

theorem BDeriv_litT_ty {g n : VExpr} (hg : Tm env Γ g) (hn : Tm env Γ n) :
    Thm env Γ (BDeriv natT g (litT n) (litT n) natCode) := by
  have hgen : Thm env Γ (∀ₒ m, BDeriv natT g.lift (litT m) (litT m) natCode) := by
    refine Thm.ind (P := BDeriv natT g.lift (litT (.bvar 0)) (litT (.bvar 0)) natCode) (by otype) ?_ ?_
    · onorm_c
      have h0 := BDeriv_zero_ty hg
      exact bcongr (Thm.refl hg) (osymm litT_zero) (osymm litT_zero) (Thm.refl natCodeTy) h0
    · ointro_c ih
      refine bcongr (Thm.refl (by otype)) (osymm (litT_succ (by otype))) (osymm (litT_succ (by otype)))
        (instT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (by otype) Obj.zeroTy (zero_le Obj.zeroTy))
        (BDeriv.appDF (by otype) natCodeTy natCodeTy (by otype) (by otype) (by otype) (by otype) (BDeriv_succ_ty (by otype)) ih)
  have s := Thm.allE hgen hn; onorm_c at s; exact s

end NatRecIotaIntros

/-! ### Part 2: Template Codes, `BDeriv_tmpl2`/`BDeriv_tmpl3`, and `kr`/`rz` Pi Combinators -/

/-- Closed template encoding `EqN (.bvar 1) (.bvar 0)` (2 free `nat` vars). -/
noncomputable def eqNTmplCode : VExpr := numT (encExpr (EqN (.bvar 1) (.bvar 0)))
/-- Closed template encoding `EvalPR.lamT (.bvar 1) (.bvar 0)` (2 free `nat` vars). -/
noncomputable def lamTTmplCode : VExpr := numT (encExpr (EvalPR.lamT (.bvar 1) (.bvar 0)))
/-- Closed template encoding `EvalT (.bvar 1) (.bvar 0)` (2 free `nat` vars). -/
noncomputable def evalTTmplCode : VExpr := numT (encExpr (EvalT (.bvar 1) (.bvar 0)))
/-- Closed template encoding `instT (.bvar 2) (.bvar 1) (.bvar 0)` (3 free `nat` vars). -/
noncomputable def instTTmplCode : VExpr := numT (encExpr (instT (.bvar 2) (.bvar 1) (.bvar 0)))
/-- Closed template encoding `liftT (.bvar 2) (.bvar 1) (.bvar 0)` (3 free `nat` vars). -/
noncomputable def liftTTmplCode : VExpr := numT (encExpr (liftT (.bvar 2) (.bvar 1) (.bvar 0)))
/-- Closed template encoding `bvarE (.bvar 0)` (1 free `nat` var). -/
noncomputable def bvarETmplCode : VExpr := numT (encExpr (bvarE (.bvar 0)))
/-- Closed template encoding `constE (.bvar 1) (.bvar 0)` (2 free `nat` vars). -/
noncomputable def constETmplCode : VExpr := numT (encExpr (constE (.bvar 1) (.bvar 0)))
/-- Closed template encoding `sub (S (.bvar 1)) (.bvar 0)` (2 free `nat` vars). -/
noncomputable def leqS1TmplCode : VExpr := numT (encExpr (sub (S (.bvar 1)) (.bvar 0)))

/-- Object-level encoded `EqN a b`. -/
noncomputable def EqNT (a b : VExpr) : VExpr := instT (instT eqNTmplCode a (lit 1)) b zero
/-- Object-level encoded `EvalPR.lamT D b`. -/
noncomputable def lamTT (D b : VExpr) : VExpr := instT (instT lamTTmplCode D (lit 1)) b zero
/-- Object-level encoded `EvalT e v`. -/
noncomputable def EvalTT (e v : VExpr) : VExpr := instT (instT evalTTmplCode e (lit 1)) v zero
/-- Object-level encoded `instT e a k`. -/
noncomputable def instTT (e a k : VExpr) : VExpr := instT (instT (instT instTTmplCode e (lit 2)) a (lit 1)) k zero
/-- Object-level encoded `liftT m e k`. -/
noncomputable def liftTT (m e k : VExpr) : VExpr := instT (instT (instT liftTTmplCode m (lit 2)) e (lit 1)) k zero
/-- Object-level encoded `bvarE i`. -/
noncomputable def bvarETT (i : VExpr) : VExpr := instT bvarETmplCode i zero
/-- Object-level encoded `constE c ls`. -/
noncomputable def constETT (c ls : VExpr) : VExpr := instT (instT constETmplCode c (lit 1)) ls zero
/-- Object-level encoded `sub (S a) b`. -/
noncomputable def leqS1TT (a b : VExpr) : VExpr := instT (instT leqS1TmplCode a (lit 1)) b zero

section TmplSimpTy
variable {n k : Nat} {a b c x : VExpr}

@[obj_simp] theorem eqNTmplCode_liftN : eqNTmplCode.liftN n k = eqNTmplCode := numT_liftN _
@[obj_simp] theorem eqNTmplCode_inst : eqNTmplCode.inst x k = eqNTmplCode := numT_inst _
@[obj_simp] theorem lamTTmplCode_liftN : lamTTmplCode.liftN n k = lamTTmplCode := numT_liftN _
@[obj_simp] theorem lamTTmplCode_inst : lamTTmplCode.inst x k = lamTTmplCode := numT_inst _
@[obj_simp] theorem evalTTmplCode_liftN : evalTTmplCode.liftN n k = evalTTmplCode := numT_liftN _
@[obj_simp] theorem evalTTmplCode_inst : evalTTmplCode.inst x k = evalTTmplCode := numT_inst _
@[obj_simp] theorem instTTmplCode_liftN : instTTmplCode.liftN n k = instTTmplCode := numT_liftN _
@[obj_simp] theorem instTTmplCode_inst : instTTmplCode.inst x k = instTTmplCode := numT_inst _
@[obj_simp] theorem liftTTmplCode_liftN : liftTTmplCode.liftN n k = liftTTmplCode := numT_liftN _
@[obj_simp] theorem liftTTmplCode_inst : liftTTmplCode.inst x k = liftTTmplCode := numT_inst _
@[obj_simp] theorem bvarETmplCode_liftN : bvarETmplCode.liftN n k = bvarETmplCode := numT_liftN _
@[obj_simp] theorem bvarETmplCode_inst : bvarETmplCode.inst x k = bvarETmplCode := numT_inst _
@[obj_simp] theorem constETmplCode_liftN : constETmplCode.liftN n k = constETmplCode := numT_liftN _
@[obj_simp] theorem constETmplCode_inst : constETmplCode.inst x k = constETmplCode := numT_inst _
@[obj_simp] theorem leqS1TmplCode_liftN : leqS1TmplCode.liftN n k = leqS1TmplCode := numT_liftN _
@[obj_simp] theorem leqS1TmplCode_inst : leqS1TmplCode.inst x k = leqS1TmplCode := numT_inst _

@[obj_simp] theorem EqNT_liftN : (EqNT a b).liftN n k = EqNT (a.liftN n k) (b.liftN n k) := by
  simp only [EqNT, instT_liftN, eqNTmplCode_liftN, lit_liftN, zero_liftN]
@[obj_simp] theorem EqNT_inst : (EqNT a b).inst x k = EqNT (a.inst x k) (b.inst x k) := by
  simp only [EqNT, instT_inst, eqNTmplCode_inst, lit_inst, zero_inst]
@[obj_simp] theorem lamTT_liftN : (lamTT a b).liftN n k = lamTT (a.liftN n k) (b.liftN n k) := by
  simp only [lamTT, instT_liftN, lamTTmplCode_liftN, lit_liftN, zero_liftN]
@[obj_simp] theorem lamTT_inst : (lamTT a b).inst x k = lamTT (a.inst x k) (b.inst x k) := by
  simp only [lamTT, instT_inst, lamTTmplCode_inst, lit_inst, zero_inst]
@[obj_simp] theorem EvalTT_liftN : (EvalTT a b).liftN n k = EvalTT (a.liftN n k) (b.liftN n k) := by
  simp only [EvalTT, instT_liftN, evalTTmplCode_liftN, lit_liftN, zero_liftN]
@[obj_simp] theorem EvalTT_inst : (EvalTT a b).inst x k = EvalTT (a.inst x k) (b.inst x k) := by
  simp only [EvalTT, instT_inst, evalTTmplCode_inst, lit_inst, zero_inst]
@[obj_simp] theorem instTT_liftN : (instTT a b c).liftN n k = instTT (a.liftN n k) (b.liftN n k) (c.liftN n k) := by
  simp only [instTT, instT_liftN, instTTmplCode_liftN, lit_liftN, zero_liftN]
@[obj_simp] theorem instTT_inst : (instTT a b c).inst x k = instTT (a.inst x k) (b.inst x k) (c.inst x k) := by
  simp only [instTT, instT_inst, instTTmplCode_inst, lit_inst, zero_inst]
@[obj_simp] theorem liftTT_liftN : (liftTT a b c).liftN n k = liftTT (a.liftN n k) (b.liftN n k) (c.liftN n k) := by
  simp only [liftTT, instT_liftN, liftTTmplCode_liftN, lit_liftN, zero_liftN]
@[obj_simp] theorem liftTT_inst : (liftTT a b c).inst x k = liftTT (a.inst x k) (b.inst x k) (c.inst x k) := by
  simp only [liftTT, instT_inst, liftTTmplCode_inst, lit_inst, zero_inst]
@[obj_simp] theorem bvarETT_liftN : (bvarETT a).liftN n k = bvarETT (a.liftN n k) := by
  simp only [bvarETT, instT_liftN, bvarETmplCode_liftN, zero_liftN]
@[obj_simp] theorem bvarETT_inst : (bvarETT a).inst x k = bvarETT (a.inst x k) := by
  simp only [bvarETT, instT_inst, bvarETmplCode_inst, zero_inst]
@[obj_simp] theorem constETT_liftN : (constETT a b).liftN n k = constETT (a.liftN n k) (b.liftN n k) := by
  simp only [constETT, instT_liftN, constETmplCode_liftN, lit_liftN, zero_liftN]
@[obj_simp] theorem constETT_inst : (constETT a b).inst x k = constETT (a.inst x k) (b.inst x k) := by
  simp only [constETT, instT_inst, constETmplCode_inst, lit_inst, zero_inst]
@[obj_simp] theorem leqS1TT_liftN : (leqS1TT a b).liftN n k = leqS1TT (a.liftN n k) (b.liftN n k) := by
  simp only [leqS1TT, instT_liftN, leqS1TmplCode_liftN, lit_liftN, zero_liftN]
@[obj_simp] theorem leqS1TT_inst : (leqS1TT a b).inst x k = leqS1TT (a.inst x k) (b.inst x k) := by
  simp only [leqS1TT, instT_inst, leqS1TmplCode_inst, lit_inst, zero_inst]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
theorem eqNTmplCodeTy : Tm env Γ eqNTmplCode := by unfold eqNTmplCode; otype
theorem lamTTmplCodeTy : Tm env Γ lamTTmplCode := by unfold lamTTmplCode; otype
theorem evalTTmplCodeTy : Tm env Γ evalTTmplCode := by unfold evalTTmplCode; otype
theorem instTTmplCodeTy : Tm env Γ instTTmplCode := by unfold instTTmplCode; otype
theorem liftTTmplCodeTy : Tm env Γ liftTTmplCode := by unfold liftTTmplCode; otype
theorem bvarETmplCodeTy : Tm env Γ bvarETmplCode := by unfold bvarETmplCode; otype
theorem constETmplCodeTy : Tm env Γ constETmplCode := by unfold constETmplCode; otype
theorem leqS1TmplCodeTy : Tm env Γ leqS1TmplCode := by unfold leqS1TmplCode; otype
theorem EqNTTy (ha : Tm env Γ a) (hb : Tm env Γ b) : Tm env Γ (EqNT a b) := by unfold EqNT eqNTmplCode; otype
theorem lamTTTy (ha : Tm env Γ a) (hb : Tm env Γ b) : Tm env Γ (lamTT a b) := by unfold lamTT lamTTmplCode; otype
theorem EvalTTTy (ha : Tm env Γ a) (hb : Tm env Γ b) : Tm env Γ (EvalTT a b) := by unfold EvalTT evalTTmplCode; otype
theorem instTTTy (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c) : Tm env Γ (instTT a b c) := by unfold instTT instTTmplCode; otype
theorem liftTTTy (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c) : Tm env Γ (liftTT a b c) := by unfold liftTT liftTTmplCode; otype
theorem bvarETTTy (ha : Tm env Γ a) : Tm env Γ (bvarETT a) := by unfold bvarETT bvarETmplCode; otype
theorem constETTTy (ha : Tm env Γ a) (hb : Tm env Γ b) : Tm env Γ (constETT a b) := by unfold constETT constETmplCode; otype
theorem leqS1TTTy (ha : Tm env Γ a) (hb : Tm env Γ b) : Tm env Γ (leqS1TT a b) := by unfold leqS1TT leqS1TmplCode; otype
end Ty

macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact eqNTmplCodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact lamTTmplCodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact evalTTmplCodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact instTTmplCodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact liftTTmplCodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact bvarETmplCodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact constETmplCodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| with_reducible exact leqS1TmplCodeTy)
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine EqNTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine lamTTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine EvalTTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine instTTTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine liftTTTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine bvarETTTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine constETTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine leqS1TTTy ?_ ?_) <;> otype))

end TmplSimpTy

section TemplateDeriv
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

private theorem ctxClosed_replicate_nat : ∀ k, CtxClosed (List.replicate k nat)
  | 0 => ⟨⟩
  | k + 1 => ⟨ctxClosed_replicate_nat k, by simp [nat, VExpr.ClosedN]⟩

theorem bdefeq_closedN_nats {k : Nat} {e1 e2 A : VExpr}
    (h : BDefEq natEnv (List.replicate k nat) e1 e2 A) : e1.ClosedN k := by
  simpa [List.length_replicate] using ((Typing.IsDefEq.toFull (env := bounded natEnv) h).closedN' natEnv_ordered.closed (ctxClosed_replicate_nat k)).1

private theorem liftT_instT_m {m e a j k : VExpr}
    (hm : Tm env Γ m) (he : Tm env Γ e) (ha : Tm env Γ a) (hj : Tm env Γ j) (hk : Tm env Γ k)
    (hjk : Thm env Γ (j ≤ₒ k)) :
    Thm env Γ (liftT m (instT e a j) k =ₒ
      instT (liftT m e (S k)) (liftT m a (sub k j)) j) := by
  have hgen : Thm env Γ (∀ₒ n, liftT n (instT e.lift a.lift j.lift) k.lift =ₒ
      instT (liftT n e.lift (S k.lift)) (liftT n a.lift (sub k.lift j.lift)) j.lift) := by
    refine Thm.ind (P := liftT (.bvar 0) (instT e.lift a.lift j.lift) k.lift =ₒ
      instT (liftT (.bvar 0) e.lift (S k.lift)) (liftT (.bvar 0) a.lift (sub k.lift j.lift)) j.lift) (by otype) ?_ ?_
    · onorm_c; orw_ [liftT_zero_n (by otype) hk, liftT_zero_n he (STy hk), liftT_zero_n ha (by otype)]
    · ointro_c ih
      olift_c hjk
      ohave ha1 : (liftT (lit 1) (liftT (.bvar 1) (instT e.lift.lift a.lift.lift j.lift.lift) k.lift.lift) k.lift.lift =ₒ
          liftT (S (.bvar 1)) (instT e.lift.lift a.lift.lift j.lift.lift) k.lift.lift) :=
        liftT_liftT_absorb (by otype) (by otype) (by otype) (by otype) (le_refl (by otype)) (le_add_right (by otype) (by otype))
      ohave ha2 : (liftT (lit 1) (liftT (.bvar 1) e.lift.lift (S k.lift.lift)) (S k.lift.lift) =ₒ
          liftT (S (.bvar 1)) e.lift.lift (S k.lift.lift)) :=
        liftT_liftT_absorb (by otype) (by otype) (by otype) (by otype) (le_refl (by otype)) (le_add_right (by otype) (by otype))
      ohave ha3 : (liftT (lit 1) (liftT (.bvar 1) a.lift.lift (sub k.lift.lift j.lift.lift)) (sub k.lift.lift j.lift.lift) =ₒ
          liftT (S (.bvar 1)) a.lift.lift (sub k.lift.lift j.lift.lift)) :=
        liftT_liftT_absorb (by otype) (by otype) (by otype) (by otype) (le_refl (by otype)) (le_add_right (by otype) (by otype))
      orw_ [← ha1, ih, liftT_instT (by otype) (by otype) (by otype) (by otype) hjk, ha2, ha3]
  have s := Thm.allE hgen hm; onorm_c at s; exact s

private theorem liftT_tmpl2 {body : VExpr} (hcl : body.ClosedN 2) {m a b k : VExpr}
    (hm : Tm env Γ m) (ha : Tm env Γ a) (hb : Tm env Γ b) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (instT (instT (numT (encExpr body)) a (lit 1)) b zero) k =ₒ
      instT (instT (numT (encExpr body)) (liftT m a k) (lit 1)) (liftT m b k) zero) := by
  have h1 := liftT_instT_m hm (by otype : Tm env Γ (instT (numT (encExpr body)) a (lit 1))) hb Obj.zeroTy hk (zero_le hk)
  have h2 := liftT_instT_m hm (by otype : Tm env Γ (numT (encExpr body))) ha (litTy 1) (STy hk)
    (succ_le_succ Obj.zeroTy hk (zero_le hk))
  have h3 : Thm env Γ (liftT m (numT (encExpr body)) (S (S k)) =ₒ numT (encExpr body)) :=
    liftT_closed_expr body 2 hcl hm (STy (STy hk)) (succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk)))
  orw_ [h1, h2, h3, sub_zero hk, sub_one_succ hk]

private theorem instT_tmpl2 {body : VExpr} (hcl : body.ClosedN 2) {a b x k : VExpr}
    (ha : Tm env Γ a) (hb : Tm env Γ b) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (instT (instT (numT (encExpr body)) a (lit 1)) b zero) x k =ₒ
      instT (instT (numT (encExpr body)) (instT a x k) (lit 1)) (instT b x k) zero) := by
  have h1 := instT_instT (by otype : Tm env Γ (instT (numT (encExpr body)) a (lit 1))) hb hx Obj.zeroTy hk (zero_le hk)
  have h2 := instT_instT (by otype : Tm env Γ (numT (encExpr body))) ha hx (litTy 1) (STy hk)
    (succ_le_succ Obj.zeroTy hk (zero_le hk))
  have h3 : Thm env Γ (instT (numT (encExpr body)) x (S (S k)) =ₒ numT (encExpr body)) :=
    instT_closed_expr body 2 hcl hx (STy (STy hk)) (succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk)))
  orw_ [h1, h2, h3, sub_zero hk, sub_one_succ hk]

private theorem liftT_tmpl3 {body : VExpr} (hcl : body.ClosedN 3) {m a b c k : VExpr}
    (hm : Tm env Γ m) (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (instT (instT (instT (numT (encExpr body)) a (lit 2)) b (lit 1)) c zero) k =ₒ
      instT (instT (instT (numT (encExpr body)) (liftT m a k) (lit 2)) (liftT m b k) (lit 1)) (liftT m c k) zero) := by
  have h1 := liftT_instT_m hm (by otype : Tm env Γ (instT (instT (numT (encExpr body)) a (lit 2)) b (lit 1))) hc Obj.zeroTy hk (zero_le hk)
  have h2 := liftT_instT_m hm (by otype : Tm env Γ (instT (numT (encExpr body)) a (lit 2))) hb (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk))
  have h3 := liftT_instT_m hm (by otype : Tm env Γ (numT (encExpr body))) ha (litTy 2) (STy (STy hk)) (succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk)))
  have h4 : Thm env Γ (liftT m (numT (encExpr body)) (S (S (S k))) =ₒ numT (encExpr body)) :=
    liftT_closed_expr body 3 hcl hm (STy (STy (STy hk)))
      (succ_le_succ (litTy 2) (STy (STy hk)) (succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk))))
  have hsub2 : Thm env Γ (sub (S (S k)) (lit 2) =ₒ k) := by
    rw [show lit 2 = S (lit 1) from rfl]; orw_ [succ_sub_succ (STy hk) (litTy 1), sub_one_succ hk]
  orw_ [h1, h2, h3, h4, sub_zero hk, sub_one_succ hk, hsub2]

private theorem instT_tmpl3 {body : VExpr} (hcl : body.ClosedN 3) {a b c x k : VExpr}
    (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (instT (instT (instT (numT (encExpr body)) a (lit 2)) b (lit 1)) c zero) x k =ₒ
      instT (instT (instT (numT (encExpr body)) (instT a x k) (lit 2)) (instT b x k) (lit 1)) (instT c x k) zero) := by
  have h1 := instT_instT (by otype : Tm env Γ (instT (instT (numT (encExpr body)) a (lit 2)) b (lit 1))) hc hx Obj.zeroTy hk (zero_le hk)
  have h2 := instT_instT (by otype : Tm env Γ (instT (numT (encExpr body)) a (lit 2))) hb hx (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk))
  have h3 := instT_instT (by otype : Tm env Γ (numT (encExpr body))) ha hx (litTy 2) (STy (STy hk)) (succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk)))
  have h4 : Thm env Γ (instT (numT (encExpr body)) x (S (S (S k))) =ₒ numT (encExpr body)) :=
    instT_closed_expr body 3 hcl hx (STy (STy (STy hk)))
      (succ_le_succ (litTy 2) (STy (STy hk)) (succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk))))
  have hsub2 : Thm env Γ (sub (S (S k)) (lit 2) =ₒ k) := by
    rw [show lit 2 = S (lit 1) from rfl]; orw_ [succ_sub_succ (STy hk) (litTy 1), sub_one_succ hk]
  orw_ [h1, h2, h3, h4, sub_zero hk, sub_one_succ hk, hsub2]

theorem liftT_EqNT {m a b k : VExpr} (hm : Tm env Γ m) (ha : Tm env Γ a) (hb : Tm env Γ b) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (EqNT a b) k =ₒ EqNT (liftT m a k) (liftT m b k)) :=
  liftT_tmpl2 (bdefeq_closedN_nats (k := 2) (EqNTy (env := bounded natEnv) (Γ := [nat, nat]) (.bvar (.succ .zero)) (.bvar .zero))) hm ha hb hk

theorem instT_EqNT {a b x k : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (EqNT a b) x k =ₒ EqNT (instT a x k) (instT b x k)) :=
  instT_tmpl2 (bdefeq_closedN_nats (k := 2) (EqNTy (env := bounded natEnv) (Γ := [nat, nat]) (.bvar (.succ .zero)) (.bvar .zero))) ha hb hx hk

theorem liftT_lamTT {m a b k : VExpr} (hm : Tm env Γ m) (ha : Tm env Γ a) (hb : Tm env Γ b) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (lamTT a b) k =ₒ lamTT (liftT m a k) (liftT m b k)) :=
  liftT_tmpl2 (bdefeq_closedN_nats (k := 2) (lamTTy (env := bounded natEnv) (Γ := [nat, nat]) (.bvar (.succ .zero)) (.bvar .zero))) hm ha hb hk

theorem instT_lamTT {a b x k : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (lamTT a b) x k =ₒ lamTT (instT a x k) (instT b x k)) :=
  instT_tmpl2 (bdefeq_closedN_nats (k := 2) (lamTTy (env := bounded natEnv) (Γ := [nat, nat]) (.bvar (.succ .zero)) (.bvar .zero))) ha hb hx hk

theorem liftT_EvalTT {m a b k : VExpr} (hm : Tm env Γ m) (ha : Tm env Γ a) (hb : Tm env Γ b) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (EvalTT a b) k =ₒ EvalTT (liftT m a k) (liftT m b k)) :=
  liftT_tmpl2 (bdefeq_closedN_nats (k := 2) (EvalTTy (env := bounded natEnv) (Γ := [nat, nat]) (.bvar (.succ .zero)) (.bvar .zero))) hm ha hb hk

theorem instT_EvalTT {a b x k : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (EvalTT a b) x k =ₒ EvalTT (instT a x k) (instT b x k)) :=
  instT_tmpl2 (bdefeq_closedN_nats (k := 2) (EvalTTy (env := bounded natEnv) (Γ := [nat, nat]) (.bvar (.succ .zero)) (.bvar .zero))) ha hb hx hk

theorem liftT_instTT {m a b c k : VExpr} (hm : Tm env Γ m) (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (instTT a b c) k =ₒ instTT (liftT m a k) (liftT m b k) (liftT m c k)) :=
  liftT_tmpl3 (bdefeq_closedN_nats (k := 3) (by otype : Tm (bounded natEnv) [nat, nat, nat] (instT (.bvar 2) (.bvar 1) (.bvar 0)))) hm ha hb hc hk

theorem instT_instTT {a b c x k : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (instTT a b c) x k =ₒ instTT (instT a x k) (instT b x k) (instT c x k)) :=
  instT_tmpl3 (bdefeq_closedN_nats (k := 3) (by otype : Tm (bounded natEnv) [nat, nat, nat] (instT (.bvar 2) (.bvar 1) (.bvar 0)))) ha hb hc hx hk

theorem liftT_liftTT {m a b c k : VExpr} (hm : Tm env Γ m) (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (liftTT a b c) k =ₒ liftTT (liftT m a k) (liftT m b k) (liftT m c k)) :=
  liftT_tmpl3 (bdefeq_closedN_nats (k := 3) (by otype : Tm (bounded natEnv) [nat, nat, nat] (liftT (.bvar 2) (.bvar 1) (.bvar 0)))) hm ha hb hc hk

theorem instT_liftTT {a b c x k : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (liftTT a b c) x k =ₒ liftTT (instT a x k) (instT b x k) (instT c x k)) :=
  instT_tmpl3 (bdefeq_closedN_nats (k := 3) (by otype : Tm (bounded natEnv) [nat, nat, nat] (liftT (.bvar 2) (.bvar 1) (.bvar 0)))) ha hb hc hx hk

theorem instT_bvarETT {a x k : VExpr} (ha : Tm env Γ a) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (bvarETT a) x k =ₒ bvarETT (instT a x k)) := by
  have hcl : (bvarE (.bvar 0)).ClosedN 1 :=
    bdefeq_closedN_nats (k := 1) (bvarETy (env := bounded natEnv) (Γ := [nat]) (.bvar .zero))
  have h1 := instT_instT (by otype : Tm env Γ bvarETmplCode) ha hx Obj.zeroTy hk (zero_le hk)
  have h2 := instT_closed_expr (bvarE (.bvar 0)) 1 hcl hx (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk))
  unfold bvarETT; orw_ [h1]; unfold bvarETmplCode; orw_ [h2, sub_zero hk]

theorem instT_constETT {a b x k : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (constETT a b) x k =ₒ constETT (instT a x k) (instT b x k)) :=
  instT_tmpl2 (bdefeq_closedN_nats (k := 2) (constETy (env := bounded natEnv) (Γ := [nat, nat]) (.bvar (.succ .zero)) (.bvar .zero))) ha hb hx hk

theorem instT_leqS1TT {a b x k : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (leqS1TT a b) x k =ₒ leqS1TT (instT a x k) (instT b x k)) :=
  instT_tmpl2 (bdefeq_closedN_nats (k := 2) (subTy (env := bounded natEnv) (Γ := [nat, nat]) (STy (.bvar (.succ .zero))) (.bvar .zero))) ha hb hx hk

/-- Generic 2-hole template congruence in `BDeriv natT g`: lifts any external
`BDefEq natEnv [A0, A1] body body R` (with closed `A0, A1, R`) to congruence on
`instT (instT (numT (encExpr body)) x (lit 1)) y zero`. -/
theorem BDeriv_tmpl2 {A1 A0 body R : VExpr} {u1 u0 : VLevel}
    (hA1 : BDefEq natEnv [] A1 A1 (.sort u1))
    (hA0 : BDefEq natEnv [] A0 A0 (.sort u0))
    (hbody : BDefEq natEnv [A0, A1] body body R)
    (hRcl : R.ClosedN 0)
    {g x1 x2 y1 y2 : VExpr}
    (hg : Tm env Γ g) (hx1 : Tm env Γ x1) (hx2 : Tm env Γ x2) (hy1 : Tm env Γ y1) (hy2 : Tm env Γ y2)
    (hdx : Thm env Γ (BDeriv natT g x1 x2 (numT (encExpr A1))))
    (hdy : Thm env Γ (BDeriv natT g y1 y2 (numT (encExpr A0)))) :
    Thm env Γ (BDeriv natT g
      (instT (instT (numT (encExpr body)) x1 (lit 1)) y1 zero)
      (instT (instT (numT (encExpr body)) x2 (lit 1)) y2 zero)
      (numT (encExpr R))) := by
  have hA1cl : A1.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hA1).1
  have hA0cl : A0.ClosedN 0 := (Typing.HasType.closedN (env := bounded natEnv) hA0).1
  have hBcl : body.ClosedN 2 := ((Typing.IsDefEq.toFull (env := bounded natEnv) hbody).closedN' natEnv_ordered.closed ⟨⟨⟨⟩, hA1cl⟩, hA0cl.mono (by omega)⟩).1
  have hA1ty := BDeriv.of_closed hA1cl hA1cl (show (VExpr.sort u1).ClosedN 0 from trivial) hA1 hg
  have hA0ty := BDeriv.of_closed hA0cl hA0cl (show (VExpr.sort u0).ClosedN 0 from trivial) hA0 (by otype : Tm env Γ (S (pair (numT (encExpr A1)) g)))
  have hA1ty' := bcongr_ty (numT_enc_sort u1) hA1ty
  have hA0ty' := bcongr_ty (numT_enc_sort u0) hA0ty
  have hpref : ClosedPrefix [A0, A1] := ⟨hA0cl.mono (by omega), ⟨hA1cl, trivial⟩⟩
  have hbd : Thm env Γ (BDeriv natT (S (pair (numT (encExpr A0)) (S (pair (numT (encExpr A1)) g))))
      (numT (encExpr body)) (numT (encExpr body)) (numT (encExpr R))) := by
    have h := BDeriv.of_closed_prefix hpref hBcl hBcl (hRcl.mono (by omega)) hbody hg
    simp only [List.map_cons, List.map_nil, consNums] at h; exact h
  have hlam0 := BDeriv.lamDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hA0ty' hbd
  have hlam1 := BDeriv.lamDF hg (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hA1ty' hlam0
  -- Apply `lam1` to `x1 ≡ x2`, then to `y1 ≡ y2`:
  have hinst_pi : ∀ {x : VExpr}, Tm env Γ x →
      Thm env Γ (instT (piE (numT (encExpr A0)) (numT (encExpr R))) x zero =ₒ piE (numT (encExpr A0)) (numT (encExpr R))) := fun hx => by
    unfold piE; orw_ [instT_forallE, instT_closed_expr A0 0 hA0cl hx Obj.zeroTy (zero_le Obj.zeroTy),
      instT_closed_expr R 0 hRcl hx (STy Obj.zeroTy) (zero_le (STy Obj.zeroTy))]
  have hinst_R : ∀ {y : VExpr}, Tm env Γ y → Thm env Γ (instT (numT (encExpr R)) y zero =ₒ numT (encExpr R)) := fun hy =>
    instT_closed_expr R 0 hRcl hy Obj.zeroTy (zero_le Obj.zeroTy)
  have happ1 := bcongr_ty (hinst_pi hx1) (BDeriv.appDF hg (by otype) (by otype) (by otype) (by otype) hx1 hx2 hlam1 hdx)
  have happ2 := bcongr_ty (hinst_R hy1) (BDeriv.appDF hg (by otype) (by otype) (by otype) (by otype) hy1 hy2 happ1 hdy)
  -- Helper reducing `appE (appE (lam1) x) y ≡ instT (instT body x 1) y 0`:
  have hred : ∀ {x y : VExpr} (hx : Tm env Γ x) (hy : Tm env Γ y),
      Thm env Γ (BDeriv natT g x x (numT (encExpr A1))) →
      Thm env Γ (BDeriv natT g y y (numT (encExpr A0))) →
      Thm env Γ (BDeriv natT g
        (appE (appE (lamE (numT (encExpr A1)) (lamE (numT (encExpr A0)) (numT (encExpr body)))) x) y)
        (instT (instT (numT (encExpr body)) x (lit 1)) y zero) (numT (encExpr R))) := fun {x y} hx hy hxx hyy => by
    have hb1 := bcongr_ty (hinst_pi hx) (BDeriv.beta hg (by otype) (by otype) (by otype) hx hlam0 hxx)
    have hlam_eq : Thm env Γ (instT (lamE (numT (encExpr A0)) (numT (encExpr body))) x zero =ₒ
        lamE (numT (encExpr A0)) (instT (numT (encExpr body)) x (lit 1))) := by
      unfold lamE; orw_ [instT_lam, instT_closed_expr A0 0 hA0cl hx Obj.zeroTy (zero_le Obj.zeroTy)]; orefl
    have hb1' := bcongr (Thm.refl hg) (Thm.refl (by otype)) hlam_eq (Thm.refl (by otype)) hb1
    have happ_b1 := bcongr_ty (hinst_R hy) (BDeriv.appDF hg (by otype) (by otype) (by otype) (by otype) hy hy hb1' hyy)
    -- `BDeriv.inst1` on `hbd` at `k = 1` gives `BDeriv natT (A0 :: g) (instT body x 1) (instT body x 1) R`:
    have hsub1 : Thm env Γ (∀ₒ B, lookT (S (pair (numT (encExpr A0)) (S (pair (numT (encExpr A1)) g)))).lift (lit 1) =ₒ S B →ₒ
        BDeriv natT (delCtxT x.lift (S (pair (numT (encExpr A0)) (S (pair (numT (encExpr A1)) g)))).lift (lit 1))
          (liftT (lit 1) x.lift zero) (liftT (lit 1) x.lift zero) (instT B x.lift (lit 1))) := by
      ointro_c; ointro_c hlk
      ohave hlk_c : (lookT (S (pair (numT (encExpr A0)) (S (pair (numT (encExpr A1)) g.lift.lift)))) (lit 1) =ₒ
          S (numT (encExpr A1))) := by
        ohave hlk0 : (lookT (S (pair (numT (encExpr A1)) g.lift.lift)) zero =ₒ S (numT (encExpr A1))) := by
          orw_ [lookT_cons_zero (by otype) (by otype), liftT_closed_expr A1 0 hA1cl (litTy 1) Obj.zeroTy (zero_le Obj.zeroTy)]
        rw [lit_eq_succ (j := 0)]
        orw_ [lookT_cons_succ_succ (by otype) (by otype) Obj.zeroTy (by otype) hlk0,
          liftT_closed_expr A1 0 hA1cl (litTy 1) Obj.zeroTy (zero_le Obj.zeroTy)]
      have hBeq := (succ_inj (by otype) (by otype)).mp (otrans (osymm hlk) hlk_c)
      ohave hdel : (delCtxT x.lift.lift (S (pair (numT (encExpr A0)) (S (pair (numT (encExpr A1)) g.lift.lift)))) (lit 1) =ₒ
          S (pair (numT (encExpr A0)) g.lift.lift)) := by
        rw [lit_eq_succ (j := 0)]
        orw_ [delCtxT_cons_succ (by otype) (by otype) (by otype) Obj.zeroTy, delCtxT_cons_zero (by otype) (by otype) (by otype),
          instT_closed_expr A0 0 hA0cl (by otype) Obj.zeroTy (zero_le Obj.zeroTy)]
      olift_c hxx
      ohave hw' : (BDeriv natT (S (pair (numT (encExpr A0)) g.lift.lift)) (liftT (lit 1) x.lift.lift zero) (liftT (lit 1) x.lift.lift zero) (liftT (lit 1) (numT (encExpr A1)) zero)) :=
        bcongr_ctx (insCtxT_zero (by otype) (by otype)) (bweak1 (by otype) Obj.zeroTy hxx)
      ohave hty_eq : (liftT (lit 1) (numT (encExpr A1)) zero =ₒ instT (.bvar 1) x.lift.lift (lit 1)) := by
        orw_ [liftT_closed_expr A1 0 hA1cl (litTy 1) Obj.zeroTy (zero_le Obj.zeroTy), hBeq,
          instT_closed_expr A1 0 hA1cl (by otype) (litTy 1) (zero_le (litTy 1))]
      exact bcongr (osymm hdel) (Thm.refl (by otype)) (Thm.refl (by otype)) hty_eq hw'
    have hbd_x := BDeriv.inst1 natT_consts_closed natT_rules_closed (by otype) (by otype) (by otype) (by otype) hx (litTy 1) hbd hsub1
    have hdel0 : Thm env Γ (delCtxT x (S (pair (numT (encExpr A0)) (S (pair (numT (encExpr A1)) g)))) (lit 1) =ₒ S (pair (numT (encExpr A0)) g)) := by
      rw [lit_eq_succ (j := 0)]
      orw_ [delCtxT_cons_succ hx (by otype) (by otype) Obj.zeroTy, delCtxT_cons_zero hx (by otype) hg,
        instT_closed_expr A0 0 hA0cl hx Obj.zeroTy (zero_le Obj.zeroTy)]
    have hbd_x' := bcongr (hdel0) (Thm.refl (by otype)) (Thm.refl (by otype))
      (instT_closed_expr R 0 hRcl hx (litTy 1) (zero_le (litTy 1))) hbd_x
    have hb2 := bcongr_ty (hinst_R hy) (BDeriv.beta hg (by otype) (by otype) (by otype) hy hbd_x' hyy)
    exact BDeriv.trans hg (by otype) (by otype) (by otype) (by otype) happ_b1 hb2
  have hx11 := BDeriv.trans hg hx1 hx2 hx1 (by otype) hdx (BDeriv.symm hg hx2 hx1 (by otype) hdx)
  have hx22 := BDeriv.trans hg hx2 hx1 hx2 (by otype) (BDeriv.symm hg hx2 hx1 (by otype) hdx) hdx
  have hy11 := BDeriv.trans hg hy1 hy2 hy1 (by otype) hdy (BDeriv.symm hg hy2 hy1 (by otype) hdy)
  have hy22 := BDeriv.trans hg hy2 hy1 hy2 (by otype) (BDeriv.symm hg hy2 hy1 (by otype) hdy) hdy
  have hr1 := hred hx1 hy1 hx11 hy11
  have hr2 := hred hx2 hy2 hx22 hy22
  exact BDeriv.trans hg (by otype) (by otype) (by otype) (by otype)
    (BDeriv.symm hg (by otype) (by otype) (by otype) hr1)
    (BDeriv.trans hg (by otype) (by otype) (by otype) (by otype) happ2 hr2)

theorem lift1_natCode' : Thm env Γ (liftT (lit 1) natCode zero =ₒ natCode) :=
  liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (zero_le Obj.zeroTy)

private theorem instT_natCode' {w k : VExpr} (hw : Tm env Γ w) (hk : Tm env Γ k) :
    Thm env Γ (instT natCode w k =ₒ natCode) :=
  instT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) hw hk (zero_le hk)

/-- Generic 3-hole template congruence in `BDeriv natT g` for 3 `nat`-valued arguments. -/
theorem BDeriv_tmpl3 {body R : VExpr}
    (hbody : BDefEq natEnv [nat, nat, nat] body body R) (hRcl : R.ClosedN 0)
    {g x1 x2 y1 y2 z1 z2 : VExpr}
    (hg : Tm env Γ g) (hx1 : Tm env Γ x1) (hx2 : Tm env Γ x2)
    (hy1 : Tm env Γ y1) (hy2 : Tm env Γ y2) (hz1 : Tm env Γ z1) (hz2 : Tm env Γ z2)
    (hdx : Thm env Γ (BDeriv natT g x1 x2 natCode))
    (hdy : Thm env Γ (BDeriv natT g y1 y2 natCode))
    (hdz : Thm env Γ (BDeriv natT g z1 z2 natCode)) :
    Thm env Γ (BDeriv natT g
      (instT (instT (instT (numT (encExpr body)) x1 (lit 2)) y1 (lit 1)) z1 zero)
      (instT (instT (instT (numT (encExpr body)) x2 (lit 2)) y2 (lit 1)) z2 zero)
      (numT (encExpr R))) := by
  have hNcl : nat.ClosedN 0 := by simp [nat, VExpr.ClosedN]
  have hBcl : body.ClosedN 3 := bdefeq_closedN_nats (k := 3) hbody
  have hpref : ClosedPrefix [nat, nat, nat] := ⟨hNcl.mono (by omega), ⟨hNcl.mono (by omega), ⟨hNcl, trivial⟩⟩⟩
  have hbd : Thm env Γ (BDeriv natT (S (pair natCode (S (pair natCode (S (pair natCode g))))))
      (numT (encExpr body)) (numT (encExpr body)) (numT (encExpr R))) := by
    have h := BDeriv.of_closed_prefix hpref hBcl hBcl (hRcl.mono (by omega)) hbody hg
    simp only [List.map_cons, List.map_nil, consNums] at h; exact h
  have hlam0 := BDeriv.lamDF (by otype) lvl1CodeTy natCodeTy natCodeTy (by otype) (by otype) (by otype) (BDeriv_natCode_ty (by otype)) hbd
  have hlam1 := BDeriv.lamDF (by otype) lvl1CodeTy natCodeTy natCodeTy (by otype) (by otype) (by otype) (BDeriv_natCode_ty (by otype)) hlam0
  have hlam2 := BDeriv.lamDF hg lvl1CodeTy natCodeTy natCodeTy (by otype) (by otype) (by otype) (BDeriv_natCode_ty hg) hlam1
  have hinstN : ∀ {w k : VExpr}, Tm env Γ w → Tm env Γ k → Thm env Γ (instT natCode w k =ₒ natCode) := fun hw hk =>
    instT_closed_expr nat 0 hNcl hw hk (zero_le hk)
  have hinstR : ∀ {w k : VExpr}, Tm env Γ w → Tm env Γ k → Thm env Γ (instT (numT (encExpr R)) w k =ₒ numT (encExpr R)) := fun hw hk =>
    instT_closed_expr R 0 hRcl hw hk (zero_le hk)
  have hinst_pi1 : ∀ {w : VExpr}, Tm env Γ w →
      Thm env Γ (instT (piE natCode (numT (encExpr R))) w zero =ₒ piE natCode (numT (encExpr R))) := fun hw => by
    unfold piE; orw_ [instT_forallE, hinstN hw Obj.zeroTy, hinstR hw (STy Obj.zeroTy)]
  have hinst_pi2 : ∀ {w : VExpr}, Tm env Γ w →
      Thm env Γ (instT (piE natCode (piE natCode (numT (encExpr R)))) w zero =ₒ piE natCode (piE natCode (numT (encExpr R)))) := fun hw => by
    unfold piE; orw_ [instT_forallE, hinstN hw Obj.zeroTy, instT_forallE, hinstN hw (STy Obj.zeroTy), hinstR hw (STy (STy Obj.zeroTy))]
  have happ1 := bcongr_ty (hinst_pi2 hx1) (BDeriv.appDF hg natCodeTy (by otype) (by otype) (by otype) hx1 hx2 hlam2 hdx)
  have happ2 := bcongr_ty (hinst_pi1 hy1) (BDeriv.appDF hg natCodeTy (by otype) (by otype) (by otype) hy1 hy2 happ1 hdy)
  have happ3 := bcongr_ty (hinstR hz1 Obj.zeroTy) (BDeriv.appDF hg natCodeTy (by otype) (by otype) (by otype) hz1 hz2 happ2 hdz)
  have hred : ∀ {x y z : VExpr} (hx : Tm env Γ x) (hy : Tm env Γ y) (hz : Tm env Γ z),
      Thm env Γ (BDeriv natT g x x natCode) → Thm env Γ (BDeriv natT g y y natCode) → Thm env Γ (BDeriv natT g z z natCode) →
      Thm env Γ (BDeriv natT g
        (appE (appE (appE (lamE natCode (lamE natCode (lamE natCode (numT (encExpr body))))) x) y) z)
        (instT (instT (instT (numT (encExpr body)) x (lit 2)) y (lit 1)) z zero) (numT (encExpr R))) := fun {x y z} hx hy hz hxx hyy hzz => by
    -- Step 1: beta on x
    have hb1 := bcongr_ty (hinst_pi2 hx) (BDeriv.beta hg natCodeTy (by otype) (by otype) hx hlam1 hxx)
    have hl1_eq : Thm env Γ (instT (lamE natCode (lamE natCode (numT (encExpr body)))) x zero =ₒ
        lamE natCode (lamE natCode (instT (numT (encExpr body)) x (lit 2)))) := by
      unfold lamE; orw_ [instT_lam, hinstN hx Obj.zeroTy, instT_lam, hinstN hx (STy Obj.zeroTy)]; orefl
    have hb1' := bcongr (Thm.refl hg) (Thm.refl (by otype)) hl1_eq (Thm.refl (by otype)) hb1
    have happ_1 := bcongr_ty (hinst_pi1 hy) (BDeriv.appDF hg natCodeTy (by otype) (by otype) (by otype) hy hy hb1' hyy)
    have happ_1z := bcongr_ty (hinstR hz Obj.zeroTy) (BDeriv.appDF hg natCodeTy (by otype) (by otype) (by otype) hz hz happ_1 hzz)
    -- `inst1` on `hbd` at `k = 2` with `x`:
    have hsub2 : Thm env Γ (∀ₒ B, lookT (S (pair natCode (S (pair natCode (S (pair natCode g)))))).lift (lit 2) =ₒ S B →ₒ
        BDeriv natT (delCtxT x.lift (S (pair natCode (S (pair natCode (S (pair natCode g)))))).lift (lit 2))
          (liftT (lit 2) x.lift zero) (liftT (lit 2) x.lift zero) (instT B x.lift (lit 2))) := by
      ointro_c; ointro_c hlk
      ohave hlk_c : (lookT (S (pair natCode (S (pair natCode (S (pair natCode g.lift.lift)))))) (lit 2) =ₒ S natCode) := by
        ohave h0 : (lookT (S (pair natCode g.lift.lift)) zero =ₒ S natCode) := by
          orw_ [lookT_cons_zero natCodeTy (by otype), lift1_natCode']
        ohave h1 : (lookT (S (pair natCode (S (pair natCode g.lift.lift)))) (lit 1) =ₒ S natCode) := by
          rw [lit_eq_succ (j := 0)]
          orw_ [lookT_cons_succ_succ natCodeTy (by otype) Obj.zeroTy natCodeTy h0, lift1_natCode']
        rw [lit_eq_succ (j := 1)]
        orw_ [lookT_cons_succ_succ natCodeTy (by otype) (litTy 1) natCodeTy h1, lift1_natCode']
      have hBeq := (succ_inj (by otype) natCodeTy).mp (otrans (osymm hlk) hlk_c)
      ohave hdel : (delCtxT x.lift.lift (S (pair natCode (S (pair natCode (S (pair natCode g.lift.lift)))))) (lit 2) =ₒ
          S (pair natCode (S (pair natCode g.lift.lift)))) := by
        rw [lit_eq_succ (j := 1)]
        orw_ [delCtxT_cons_succ (by otype) natCodeTy (by otype) (litTy 1),
          instT_natCode' (by otype) (litTy 1)]
        rw [lit_eq_succ (j := 0)]
        orw_ [delCtxT_cons_succ (by otype) natCodeTy (by otype) Obj.zeroTy,
          delCtxT_cons_zero (by otype) natCodeTy (by otype),
          instT_natCode' (by otype) Obj.zeroTy]
      olift_c hxx
      ohave hw1 : (BDeriv natT (S (pair natCode g.lift.lift)) (liftT (lit 1) x.lift.lift zero) (liftT (lit 1) x.lift.lift zero) (liftT (lit 1) natCode zero)) :=
        bcongr_ctx (insCtxT_zero natCodeTy (by otype)) (bweak1 natCodeTy Obj.zeroTy hxx)
      have hw2 := bcongr_ctx (insCtxT_zero natCodeTy (by otype)) (bweak1 natCodeTy Obj.zeroTy hw1)
      ohave hxl2 : (liftT (lit 1) (liftT (lit 1) x.lift.lift zero) zero =ₒ liftT (lit 2) x.lift.lift zero) :=
        liftT_liftT_absorb (litTy 1) (by otype) Obj.zeroTy Obj.zeroTy (zero_le Obj.zeroTy) (by orw_ [zero_add]; exact zero_le (litTy 1))
      ohave hty_eq : (liftT (lit 1) (liftT (lit 1) natCode zero) zero =ₒ instT (.bvar 1) x.lift.lift (lit 2)) := by
        orw_ [lift1_natCode', lift1_natCode', hBeq, instT_natCode' (by otype) (litTy 2)]
      exact bcongr (osymm hdel) hxl2 hxl2 hty_eq hw2
    have hbd_x := BDeriv.inst1 natT_consts_closed natT_rules_closed (by otype) (by otype) (by otype) (by otype) hx (litTy 2) hbd hsub2
    have hdel2 : Thm env Γ (delCtxT x (S (pair natCode (S (pair natCode (S (pair natCode g)))))) (lit 2) =ₒ S (pair natCode (S (pair natCode g)))) := by
      rw [lit_eq_succ (j := 1)]
      orw_ [delCtxT_cons_succ hx natCodeTy (by otype) (litTy 1), hinstN hx (litTy 1)]
      rw [lit_eq_succ (j := 0)]
      orw_ [delCtxT_cons_succ hx natCodeTy (by otype) Obj.zeroTy, delCtxT_cons_zero hx natCodeTy hg, hinstN hx Obj.zeroTy]
    have hbd_x' := bcongr hdel2 (Thm.refl (by otype)) (Thm.refl (by otype)) (hinstR hx (litTy 2)) hbd_x
    have hlam0_x := BDeriv.lamDF (by otype) lvl1CodeTy natCodeTy natCodeTy (by otype) (by otype) (by otype) (BDeriv_natCode_ty (by otype)) hbd_x'
    -- Step 2: beta on y
    have hb2 := bcongr_ty (hinst_pi1 hy) (BDeriv.beta hg natCodeTy (by otype) (by otype) hy hlam0_x hyy)
    have hl2_eq : Thm env Γ (instT (lamE natCode (instT (numT (encExpr body)) x (lit 2))) y zero =ₒ
        lamE natCode (instT (instT (numT (encExpr body)) x (lit 2)) y (lit 1))) := by
      unfold lamE; orw_ [instT_lam, hinstN hy Obj.zeroTy]; orefl
    have hb2' := bcongr (Thm.refl hg) (Thm.refl (by otype)) hl2_eq (Thm.refl (by otype)) hb2
    have happ_2z := bcongr_ty (hinstR hz Obj.zeroTy) (BDeriv.appDF hg natCodeTy (by otype) (by otype) (by otype) hz hz hb2' hzz)
    -- `inst1` on `hbd_x'` at `k = 1` with `y`:
    have hsub1 : Thm env Γ (∀ₒ B, lookT (S (pair natCode (S (pair natCode g)))).lift (lit 1) =ₒ S B →ₒ
        BDeriv natT (delCtxT y.lift (S (pair natCode (S (pair natCode g)))).lift (lit 1))
          (liftT (lit 1) y.lift zero) (liftT (lit 1) y.lift zero) (instT B y.lift (lit 1))) := by
      ointro_c; ointro_c hlk
      ohave hlk_c : (lookT (S (pair natCode (S (pair natCode g.lift.lift)))) (lit 1) =ₒ S natCode) := by
        ohave h0 : (lookT (S (pair natCode g.lift.lift)) zero =ₒ S natCode) := by
          orw_ [lookT_cons_zero natCodeTy (by otype), lift1_natCode']
        rw [lit_eq_succ (j := 0)]
        orw_ [lookT_cons_succ_succ natCodeTy (by otype) Obj.zeroTy natCodeTy h0, lift1_natCode']
      have hBeq := (succ_inj (by otype) natCodeTy).mp (otrans (osymm hlk) hlk_c)
      ohave hdel : (delCtxT y.lift.lift (S (pair natCode (S (pair natCode g.lift.lift)))) (lit 1) =ₒ S (pair natCode g.lift.lift)) := by
        rw [lit_eq_succ (j := 0)]
        orw_ [delCtxT_cons_succ (by otype) natCodeTy (by otype) Obj.zeroTy, delCtxT_cons_zero (by otype) natCodeTy (by otype),
          instT_natCode' (by otype) Obj.zeroTy]
      olift_c hyy
      ohave hw : (BDeriv natT (S (pair natCode g.lift.lift)) (liftT (lit 1) y.lift.lift zero) (liftT (lit 1) y.lift.lift zero) (liftT (lit 1) natCode zero)) :=
        bcongr_ctx (insCtxT_zero natCodeTy (by otype)) (bweak1 natCodeTy Obj.zeroTy hyy)
      ohave hty_eq : (liftT (lit 1) natCode zero =ₒ instT (.bvar 1) y.lift.lift (lit 1)) := by
        orw_ [lift1_natCode', hBeq, instT_natCode' (by otype) (litTy 1)]
      exact bcongr (osymm hdel) (Thm.refl (by otype)) (Thm.refl (by otype)) hty_eq hw
    have hbd_xy := BDeriv.inst1 natT_consts_closed natT_rules_closed (by otype) (by otype) (by otype) (by otype) hy (litTy 1) hbd_x' hsub1
    have hdel1 : Thm env Γ (delCtxT y (S (pair natCode (S (pair natCode g)))) (lit 1) =ₒ S (pair natCode g)) := by
      rw [lit_eq_succ (j := 0)]
      orw_ [delCtxT_cons_succ hy natCodeTy (by otype) Obj.zeroTy, delCtxT_cons_zero hy natCodeTy hg, hinstN hy Obj.zeroTy]
    have hbd_xy' := bcongr hdel1 (Thm.refl (by otype)) (Thm.refl (by otype)) (hinstR hy (litTy 1)) hbd_xy
    -- Step 3: beta on z
    have hb3 := bcongr_ty (hinstR hz Obj.zeroTy) (BDeriv.beta hg natCodeTy (by otype) (by otype) hz hbd_xy' hzz)
    exact BDeriv.trans hg (by otype) (by otype) (by otype) (by otype) happ_1z
      (BDeriv.trans hg (by otype) (by otype) (by otype) (by otype) happ_2z hb3)
  have hx11 := BDeriv.trans hg hx1 hx2 hx1 natCodeTy hdx (BDeriv.symm hg hx2 hx1 natCodeTy hdx)
  have hx22 := BDeriv.trans hg hx2 hx1 hx2 natCodeTy (BDeriv.symm hg hx2 hx1 natCodeTy hdx) hdx
  have hy11 := BDeriv.trans hg hy1 hy2 hy1 natCodeTy hdy (BDeriv.symm hg hy2 hy1 natCodeTy hdy)
  have hy22 := BDeriv.trans hg hy2 hy1 hy2 natCodeTy (BDeriv.symm hg hy2 hy1 natCodeTy hdy) hdy
  have hz11 := BDeriv.trans hg hz1 hz2 hz1 natCodeTy hdz (BDeriv.symm hg hz2 hz1 natCodeTy hdz)
  have hz22 := BDeriv.trans hg hz2 hz1 hz2 natCodeTy (BDeriv.symm hg hz2 hz1 natCodeTy hdz) hdz
  exact BDeriv.trans hg (by otype) (by otype) (by otype) (by otype)
    (BDeriv.symm hg (by otype) (by otype) (by otype) (hred hx1 hy1 hz1 hx11 hy11 hz11))
    (BDeriv.trans hg (by otype) (by otype) (by otype) (by otype) happ3 (hred hx2 hy2 hz2 hx22 hy22 hz22))

/-! ### Instantiations for `EvT`, `appTT`, `EqNT`, `lamTT`, `EvalTT`, `instTT`, `liftTT` -/

private theorem predTy_bdefeq : BDefEq natEnv [] predTy predTy (.sort (.imax (.succ .zero) (.succ .zero))) :=
  .forallEDF hasNat_natEnv.bnatT (.sortDF trivial trivial rfl rfl) trivial trivial (by decide) (by decide)

theorem BDeriv_EvT_defeq {g P1 P2 e1 e2 : VExpr}
    (hg : Tm env Γ g) (hP1 : Tm env Γ P1) (hP2 : Tm env Γ P2) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2)
    (hdP : Thm env Γ (BDeriv natT g P1 P2 predTyCode))
    (hde : Thm env Γ (BDeriv natT g e1 e2 natCode)) :
    Thm env Γ (BDeriv natT g (EvT P1 e1) (EvT P2 e2) (lit 1)) :=
  bcongr_ty numT_enc_sort0 (BDeriv_tmpl2 predTy_bdefeq hasNat_natEnv.bnatT
    (EvTy (env := bounded natEnv) (Γ := [nat, predTy]) (.bvar (.succ .zero)) (.bvar .zero))
    trivial hg hP1 hP2 he1 he2 hdP hde)

theorem BDeriv_appTT_defeq {g a1 a2 b1 b2 : VExpr}
    (hg : Tm env Γ g) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2)
    (hda : Thm env Γ (BDeriv natT g a1 a2 natCode))
    (hdb : Thm env Γ (BDeriv natT g b1 b2 natCode)) :
    Thm env Γ (BDeriv natT g (appTT a1 b1) (appTT a2 b2) natCode) :=
  BDeriv_tmpl2 hasNat_natEnv.bnatT hasNat_natEnv.bnatT
    (appTTy (env := bounded natEnv) (Γ := [nat, nat]) (.bvar (.succ .zero)) (.bvar .zero))
    (by simp [nat, VExpr.ClosedN]) hg ha1 ha2 hb1 hb2 hda hdb

theorem BDeriv_EqNT_defeq {g a1 a2 b1 b2 : VExpr}
    (hg : Tm env Γ g) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2)
    (hda : Thm env Γ (BDeriv natT g a1 a2 natCode))
    (hdb : Thm env Γ (BDeriv natT g b1 b2 natCode)) :
    Thm env Γ (BDeriv natT g (EqNT a1 b1) (EqNT a2 b2) (lit 1)) :=
  bcongr_ty numT_enc_sort0 (BDeriv_tmpl2 hasNat_natEnv.bnatT hasNat_natEnv.bnatT
    (EqNTy (env := bounded natEnv) (Γ := [nat, nat]) (.bvar (.succ .zero)) (.bvar .zero))
    trivial hg ha1 ha2 hb1 hb2 hda hdb)

theorem BDeriv_lamTT_defeq {g a1 a2 b1 b2 : VExpr}
    (hg : Tm env Γ g) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2)
    (hda : Thm env Γ (BDeriv natT g a1 a2 natCode))
    (hdb : Thm env Γ (BDeriv natT g b1 b2 natCode)) :
    Thm env Γ (BDeriv natT g (lamTT a1 b1) (lamTT a2 b2) natCode) :=
  BDeriv_tmpl2 hasNat_natEnv.bnatT hasNat_natEnv.bnatT
    (lamTTy (env := bounded natEnv) (Γ := [nat, nat]) (.bvar (.succ .zero)) (.bvar .zero))
    (by simp [nat, VExpr.ClosedN]) hg ha1 ha2 hb1 hb2 hda hdb

theorem BDeriv_EvalTT_defeq {g a1 a2 b1 b2 : VExpr}
    (hg : Tm env Γ g) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2)
    (hda : Thm env Γ (BDeriv natT g a1 a2 natCode))
    (hdb : Thm env Γ (BDeriv natT g b1 b2 natCode)) :
    Thm env Γ (BDeriv natT g (EvalTT a1 b1) (EvalTT a2 b2) (lit 1)) :=
  bcongr_ty numT_enc_sort0 (BDeriv_tmpl2 hasNat_natEnv.bnatT hasNat_natEnv.bnatT
    (EvalTTy (env := bounded natEnv) (Γ := [nat, nat]) (.bvar (.succ .zero)) (.bvar .zero))
    trivial hg ha1 ha2 hb1 hb2 hda hdb)

theorem BDeriv_instTT_defeq {g a1 a2 b1 b2 c1 c2 : VExpr}
    (hg : Tm env Γ g) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2)
    (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2) (hc1 : Tm env Γ c1) (hc2 : Tm env Γ c2)
    (hda : Thm env Γ (BDeriv natT g a1 a2 natCode))
    (hdb : Thm env Γ (BDeriv natT g b1 b2 natCode))
    (hdc : Thm env Γ (BDeriv natT g c1 c2 natCode)) :
    Thm env Γ (BDeriv natT g (instTT a1 b1 c1) (instTT a2 b2 c2) natCode) :=
  BDeriv_tmpl3 (by otype : Tm (bounded natEnv) [nat, nat, nat] (instT (.bvar 2) (.bvar 1) (.bvar 0)))
    (by simp [nat, VExpr.ClosedN]) hg ha1 ha2 hb1 hb2 hc1 hc2 hda hdb hdc

theorem BDeriv_liftTT_defeq {g a1 a2 b1 b2 c1 c2 : VExpr}
    (hg : Tm env Γ g) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2)
    (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2) (hc1 : Tm env Γ c1) (hc2 : Tm env Γ c2)
    (hda : Thm env Γ (BDeriv natT g a1 a2 natCode))
    (hdb : Thm env Γ (BDeriv natT g b1 b2 natCode))
    (hdc : Thm env Γ (BDeriv natT g c1 c2 natCode)) :
    Thm env Γ (BDeriv natT g (liftTT a1 b1 c1) (liftTT a2 b2 c2) natCode) :=
  BDeriv_tmpl3 (by otype : Tm (bounded natEnv) [nat, nat, nat] (liftT (.bvar 2) (.bvar 1) (.bvar 0)))
    (by simp [nat, VExpr.ClosedN]) hg ha1 ha2 hb1 hb2 hc1 hc2 hda hdb hdc

/-- Generic 1-hole template congruence in `BDeriv natT g` for 1 `nat`-valued argument. -/
theorem BDeriv_tmpl1 {body R : VExpr}
    (hbody : BDefEq natEnv [nat] body body R) (hRcl : R.ClosedN 0)
    {g x1 x2 : VExpr} (hg : Tm env Γ g) (hx1 : Tm env Γ x1) (hx2 : Tm env Γ x2)
    (hdx : Thm env Γ (BDeriv natT g x1 x2 natCode)) :
    Thm env Γ (BDeriv natT g
      (instT (numT (encExpr body)) x1 zero)
      (instT (numT (encExpr body)) x2 zero)
      (numT (encExpr R))) := by
  have hNcl : nat.ClosedN 0 := by simp [nat, VExpr.ClosedN]
  have hBcl : body.ClosedN 1 := bdefeq_closedN_nats (k := 1) hbody
  have hpref : ClosedPrefix [nat] := ⟨hNcl, trivial⟩
  have hbd : Thm env Γ (BDeriv natT (S (pair natCode g)) (numT (encExpr body)) (numT (encExpr body)) (numT (encExpr R))) := by
    have h := BDeriv.of_closed_prefix hpref hBcl hBcl (hRcl.mono (by omega)) hbody hg
    simp only [List.map_cons, List.map_nil, consNums] at h; exact h
  have hlam := BDeriv.lamDF hg lvl1CodeTy natCodeTy natCodeTy (by otype) (by otype) (by otype) (BDeriv_natCode_ty hg) hbd
  have hinstR : ∀ {w : VExpr}, Tm env Γ w → Thm env Γ (instT (numT (encExpr R)) w zero =ₒ numT (encExpr R)) := fun hw =>
    instT_closed_expr R 0 hRcl hw Obj.zeroTy (zero_le Obj.zeroTy)
  have happ := bcongr_ty (hinstR hx1) (BDeriv.appDF hg natCodeTy (by otype) (by otype) (by otype) hx1 hx2 hlam hdx)
  have hx11 := BDeriv.trans hg hx1 hx2 hx1 natCodeTy hdx (BDeriv.symm hg hx2 hx1 natCodeTy hdx)
  have hx22 := BDeriv.trans hg hx2 hx1 hx2 natCodeTy (BDeriv.symm hg hx2 hx1 natCodeTy hdx) hdx
  have hb1 := bcongr_ty (hinstR hx1) (BDeriv.beta hg natCodeTy (by otype) (by otype) hx1 hbd hx11)
  have hb2 := bcongr_ty (hinstR hx2) (BDeriv.beta hg natCodeTy (by otype) (by otype) hx2 hbd hx22)
  exact BDeriv.trans hg (by otype) (by otype) (by otype) (by otype)
    (BDeriv.symm hg (by otype) (by otype) (by otype) hb1)
    (BDeriv.trans hg (by otype) (by otype) (by otype) (by otype) happ hb2)

theorem BDeriv_bvarETT_defeq {g a1 a2 : VExpr}
    (hg : Tm env Γ g) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2)
    (hda : Thm env Γ (BDeriv natT g a1 a2 natCode)) :
    Thm env Γ (BDeriv natT g (bvarETT a1) (bvarETT a2) natCode) :=
  BDeriv_tmpl1 (bvarETy (env := bounded natEnv) (Γ := [nat]) (.bvar .zero))
    (by simp [nat, VExpr.ClosedN]) hg ha1 ha2 hda

theorem BDeriv_constETT_defeq {g a1 a2 b1 b2 : VExpr}
    (hg : Tm env Γ g) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2) (hb1 : Tm env Γ b1) (hb2 : Tm env Γ b2)
    (hda : Thm env Γ (BDeriv natT g a1 a2 natCode)) (hdb : Thm env Γ (BDeriv natT g b1 b2 natCode)) :
    Thm env Γ (BDeriv natT g (constETT a1 b1) (constETT a2 b2) natCode) :=
  BDeriv_tmpl2 hasNat_natEnv.bnatT hasNat_natEnv.bnatT
    (constETy (env := bounded natEnv) (Γ := [nat, nat]) (.bvar (.succ .zero)) (.bvar .zero))
    (by simp [nat, VExpr.ClosedN]) hg ha1 ha2 hb1 hb2 hda hdb

/-! ### `krPiPropSmallT`, `krPiPropLargeT`, `rzPiSmallT`, `rzPiLargeT` Target DefEq -/

attribute [local irreducible] evTmplCode appTTmplCode eqNTmplCode lamTTmplCode
  evalTTmplCode instTTmplCode liftTTmplCode bvarETmplCode constETmplCode leqS1TmplCode

theorem bweak1_cons (D : VExpr) {g e1 e2 A : VExpr}
    (hg : Tm env Γ g) (hD : Tm env Γ D) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hd : Thm env Γ (BDeriv natT g e1 e2 A)) :
    Thm env Γ (BDeriv natT (S (pair D g)) (liftT (lit 1) e1 zero) (liftT (lit 1) e2 zero) (liftT (lit 1) A zero)) :=
  bcongr_ctx (insCtxT_zero hD hg) (bweak1 hD Obj.zeroTy hd)

theorem lift1_natCode : Thm env Γ (liftT (lit 1) natCode zero =ₒ natCode) :=
  liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (zero_le Obj.zeroTy)

theorem bvar_nat0 (g : VExpr) (hg : Tm env Γ g) :
    Thm env Γ (BDeriv natT (S (pair natCode g)) (bvarE zero) (bvarE zero) natCode) := by
  have hlk : Thm env Γ (lookT (S (pair natCode g)) zero =ₒ S natCode) := by
    orw_ [lookT_cons_zero natCodeTy hg, lift1_natCode]
  exact bbvar hlk

theorem bvar_nat1 (g D : VExpr) (hg : Tm env Γ g) (hD : Tm env Γ D) :
    Thm env Γ (BDeriv natT (S (pair D (S (pair natCode g)))) (bvarE (lit 1)) (bvarE (lit 1)) natCode) := by
  have hlk0 : Thm env Γ (lookT (S (pair natCode g)) zero =ₒ S natCode) := by
    orw_ [lookT_cons_zero natCodeTy hg, lift1_natCode]
  have hlk1 : Thm env Γ (lookT (S (pair D (S (pair natCode g)))) (lit 1) =ₒ S natCode) := by
    rw [lit_eq_succ (j := 0)]
    orw_ [lookT_cons_succ_succ hD (by otype) Obj.zeroTy natCodeTy hlk0, lift1_natCode]
  exact bbvar hlk1

theorem bvar_nat2 (g D1 D2 : VExpr) (hg : Tm env Γ g) (hD1 : Tm env Γ D1) (hD2 : Tm env Γ D2) :
    Thm env Γ (BDeriv natT (S (pair D1 (S (pair D2 (S (pair natCode g)))))) (bvarE (lit 2)) (bvarE (lit 2)) natCode) := by
  have hlk0 : Thm env Γ (lookT (S (pair natCode g)) zero =ₒ S natCode) := by
    orw_ [lookT_cons_zero natCodeTy hg, lift1_natCode]
  have hlk1 : Thm env Γ (lookT (S (pair D2 (S (pair natCode g)))) (lit 1) =ₒ S natCode) := by
    rw [lit_eq_succ (j := 0)]
    orw_ [lookT_cons_succ_succ hD2 (by otype) Obj.zeroTy natCodeTy hlk0, lift1_natCode]
  have hlk2 : Thm env Γ (lookT (S (pair D1 (S (pair D2 (S (pair natCode g)))))) (lit 2) =ₒ S natCode) := by
    rw [lit_eq_succ (j := 1)]
    orw_ [lookT_cons_succ_succ hD1 (by otype) (litTy 1) natCodeTy hlk1, lift1_natCode]
  exact bbvar hlk2

theorem lift1_predTyCode_at {k : VExpr} (hk : Tm env Γ k) :
    Thm env Γ (liftT (lit 1) predTyCode k =ₒ predTyCode) :=
  liftT_closed_expr predTy 0 (by simp [predTy, nat, VExpr.ClosedN]) (litTy 1) hk (zero_le hk)

theorem lift1_predTyCode : Thm env Γ (liftT (lit 1) predTyCode zero =ₒ predTyCode) :=
  lift1_predTyCode_at Obj.zeroTy

private theorem instT_predTyCode_at {x k : VExpr} (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT predTyCode x k =ₒ predTyCode) :=
  instT_closed_expr predTy 0 (by simp [predTy, nat, VExpr.ClosedN]) hx hk (zero_le hk)

theorem lift1_lit1 : Thm env Γ (liftT (lit 1) (lit 1) zero =ₒ lit 1) := by
  have h : Thm env Γ (liftT (lit 1) (numT (encExpr (.sort .zero))) zero =ₒ numT (encExpr (.sort .zero))) :=
    liftT_closed_expr (.sort .zero) 0 trivial (litTy 1) Obj.zeroTy (zero_le Obj.zeroTy)
  orw_ [numT_enc_sort0] at h; exact h

theorem lift2_eq_lift11 {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (liftT (lit 1) (liftT (lit 1) e zero) zero =ₒ liftT (lit 2) e zero) :=
  liftT_liftT_absorb (litTy 1) he Obj.zeroTy Obj.zeroTy (zero_le Obj.zeroTy) (by orw_ [zero_add]; exact zero_le (litTy 1))

theorem lift3_eq_lift12 {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (liftT (lit 1) (liftT (lit 2) e zero) zero =ₒ liftT (lit 3) e zero) :=
  liftT_liftT_absorb (litTy 2) he Obj.zeroTy Obj.zeroTy (zero_le Obj.zeroTy) (by orw_ [zero_add]; exact zero_le (litTy 2))

theorem lift4_eq_lift13 {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (liftT (lit 1) (liftT (lit 3) e zero) zero =ₒ liftT (lit 4) e zero) :=
  liftT_liftT_absorb (litTy 3) he Obj.zeroTy Obj.zeroTy (zero_le Obj.zeroTy) (by orw_ [zero_add]; exact zero_le (litTy 3))

theorem lift3_eq_lift111 {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (liftT (lit 1) (liftT (lit 1) (liftT (lit 1) e zero) zero) zero =ₒ liftT (lit 3) e zero) := by
  orw_ [lift2_eq_lift11 he, lift3_eq_lift12 he]

theorem lift4_eq_lift1111 {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (liftT (lit 1) (liftT (lit 1) (liftT (lit 1) (liftT (lit 1) e zero) zero) zero) zero =ₒ liftT (lit 4) e zero) := by
  orw_ [lift2_eq_lift11 he, lift3_eq_lift12 he, lift4_eq_lift13 he]

theorem le1T_lvl1 : Thm env Γ (le1T lvl1Code =ₒ zero) := by
  unfold lvl1Code
  have h := le1T_iff_levT (env := env) (Γ := Γ) (litTy 1)
  refine (Thm.iffE2 (by otype) (by otype) h).mp (Thm.disjI2 (by otype) (by otype) ?_)
  ohave h1t : (tagT 4 1 zero =ₒ lit 1) := by unfold tagT; orw_ [mul_zero, zero_add]
  orw_ [← h1t, levT_succ Obj.zeroTy, levT_zero]
  rw [lit_eq_succ (j := 0)]; exact ifzT_succ Obj.zeroTy Obj.zeroTy (litTy 2)

/-- Target definitional equality for `krPiPropSmallT` at type `predTyCode`. -/
theorem BDeriv_krPiPropSmallT_defeq {g kD1 kD2 kB1 kB2 : VExpr}
    (hg : Tm env Γ g) (hkD1 : Tm env Γ kD1) (hkD2 : Tm env Γ kD2) (hkB1 : Tm env Γ kB1) (hkB2 : Tm env Γ kB2)
    (hdD : Thm env Γ (BDeriv natT g kD1 kD2 predTyCode))
    (hdB : Thm env Γ (BDeriv natT (S (pair trueST g)) kB1 kB2 predTyCode)) :
    Thm env Γ (BDeriv natT g (krPiPropSmallT kD1 kB1) (krPiPropSmallT kD2 kB2) predTyCode) := by
  -- Instantiate `kB1, kB2` at `trueIT` in `g`:
  have hBinst : Thm env Γ (BDeriv natT g (instT kB1 trueIT zero) (instT kB2 trueIT zero) predTyCode) := by
    have h0 := BDeriv.inst0 natT_consts_closed natT_rules_closed hg trueSTTy hkB1 hkB2 predTyCodeTy trueITTy hdB (BDeriv_trueI_ty hg)
    exact bcongr_ty (instT_closed_expr predTy 0 (by simp [predTy, nat, VExpr.ClosedN]) trueITTy Obj.zeroTy (zero_le Obj.zeroTy)) h0
  let g1 := S (pair natCode g)
  let g2 := S (pair natCode g1)
  have hdD2 : Thm env Γ (BDeriv natT g2 (liftT (lit 2) kD1 zero) (liftT (lit 2) kD2 zero) predTyCode) := by
    have w1 := bcongr_ty lift1_predTyCode (bweak1_cons natCode hg natCodeTy hkD1 hkD2 predTyCodeTy hdD)
    have w2 := bcongr_ty lift1_predTyCode (bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) predTyCodeTy w1)
    exact bcongr (Thm.refl (by otype)) (lift2_eq_lift11 hkD1) (lift2_eq_lift11 hkD2) (Thm.refl predTyCodeTy) w2
  have hdB2 : Thm env Γ (BDeriv natT g2 (liftT (lit 2) (instT kB1 trueIT zero) zero) (liftT (lit 2) (instT kB2 trueIT zero) zero) predTyCode) := by
    have w1 := bcongr_ty lift1_predTyCode (bweak1_cons natCode hg natCodeTy (by otype) (by otype) predTyCodeTy hBinst)
    have w2 := bcongr_ty lift1_predTyCode (bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) predTyCodeTy w1)
    exact bcongr (Thm.refl (by otype)) (lift2_eq_lift11 (by otype)) (lift2_eq_lift11 (by otype)) (Thm.refl predTyCodeTy) w2
  have hEv1 := BDeriv_EvT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hdD2 (bvar_nat0 g1 (by otype))
  have hApp := BDeriv_appTT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) (bvar_nat1 g natCode hg natCodeTy) (bvar_nat0 g1 (by otype))
  have hEv2 := BDeriv_EvT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hdB2 hApp
  have hEv2w := bcongr_ty lift1_lit1 (bweak1_cons (EvT (liftT (lit 2) kD1 zero) (bvarE zero)) (by otype) (by otype) (by otype) (by otype) (litTy 1) hEv2)
  have himp := BDeriv_pi_prop (by otype) (by otype) (by otype) (by otype) (by otype) Obj.zeroTy le1T_zero
    (bcongr_ty (osymm tag7_1_zero) hEv1) hEv2w
  have hall := BDeriv_pi_prop (by otype) natCodeTy natCodeTy (by otype) (by otype) lvl1CodeTy le1T_lvl1 (BDeriv_natCode_ty (by otype)) himp
  have hlam := BDeriv.lamDF hg lvl1CodeTy natCodeTy natCodeTy (by otype) (by otype) (litTy 1) (BDeriv_natCode_ty hg) hall
  have hpty : Thm env Γ (piE natCode (lit 1) =ₒ predTyCode) := by
    rw [show predTyCode = numT (encExpr (.forallE nat (.sort .zero))) from rfl]
    orw_ [numT_enc_forallE nat (.sort .zero), numT_enc_sort0]; unfold piE natCode; orefl
  unfold krPiPropSmallT; exact bcongr_ty hpty hlam

/-- Target definitional equality for `krPiPropLargeT` at type `predTyCode`. -/
theorem BDeriv_krPiPropLargeT_defeq {g u kD1 kD2 rD1 rD2 kB1 kB2 : VExpr}
    (hg : Tm env Γ g) (hu : Tm env Γ u) (hlu : Thm env Γ (le1T u =ₒ zero))
    (hkD1 : Tm env Γ kD1) (hkD2 : Tm env Γ kD2) (hrD1 : Tm env Γ rD1) (hrD2 : Tm env Γ rD2)
    (hkB1 : Tm env Γ kB1) (hkB2 : Tm env Γ kB2)
    (hdD : Thm env Γ (BDeriv natT g kD1 kD2 (sortE u)))
    (hdrD : Thm env Γ (BDeriv natT g rD1 rD2 (piE kD1 predTyCode)))
    (hdB : Thm env Γ (BDeriv natT (S (pair kD1 g)) kB1 kB2 predTyCode)) :
    Thm env Γ (BDeriv natT g (krPiPropLargeT kD1 rD1 kB1) (krPiPropLargeT kD2 rD2 kB2) predTyCode) := by
  let g1 := S (pair natCode g)
  let g2 := S (pair (liftT (lit 1) kD1 zero) g1)
  let g3 := S (pair natCode g2)
  have hdD1 := bcongr_ty (liftT_sort (litTy 1) hu Obj.zeroTy) (bweak1_cons natCode hg natCodeTy hkD1 hkD2 (by otype) hdD)
  -- `rD1 ≡ rD2` weakened 3 times into `g3`:
  have hrD_w1 := bweak1_cons natCode hg natCodeTy hrD1 hrD2 (by otype) hdrD
  have hrD_w2 := bweak1_cons (liftT (lit 1) kD1 zero) (by otype) (by otype) (by otype) (by otype) (by otype) hrD_w1
  have hrD_w3 := bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) (by otype) hrD_w2
  have hpi3 : Thm env Γ (liftT (lit 1) (liftT (lit 1) (liftT (lit 1) (piE kD1 predTyCode) zero) zero) zero =ₒ
      piE (liftT (lit 3) kD1 zero) predTyCode) := by
    unfold piE
    orw_ [liftT_forallE, liftT_forallE, liftT_forallE,
      lift1_predTyCode_at (STy Obj.zeroTy), lift1_predTyCode_at (STy Obj.zeroTy), lift1_predTyCode_at (STy Obj.zeroTy),
      lift2_eq_lift11 hkD1, lift3_eq_lift12 hkD1]
  have hrD3 := bcongr (Thm.refl (by otype)) (lift3_eq_lift111 hrD1) (lift3_eq_lift111 hrD2) hpi3 hrD_w3
  -- `bvarE 1 : liftT 3 kD1 0` in `g3`:
  have hbx1 : Thm env Γ (BDeriv natT g3 (bvarE (lit 1)) (bvarE (lit 1)) (liftT (lit 3) kD1 zero)) := by
    have hlk0 : Thm env Γ (lookT g2 zero =ₒ S (liftT (lit 2) kD1 zero)) := by
      orw_ [lookT_cons_zero (by otype) (by otype), lift2_eq_lift11 hkD1]
    have hlk1 : Thm env Γ (lookT g3 (lit 1) =ₒ S (liftT (lit 3) kD1 zero)) := by
      rw [lit_eq_succ (j := 0)]
      orw_ [lookT_cons_succ_succ natCodeTy (by otype) Obj.zeroTy (by otype) hlk0, lift3_eq_lift12 hkD1]
    exact bbvar hlk1
  have hrD_app := bcongr_ty (instT_predTyCode_at (by otype) Obj.zeroTy)
    (BDeriv.appDF (by otype) (by otype) predTyCodeTy (by otype) (by otype) (by otype) (by otype) hrD3 hbx1)
  have hEv1 := BDeriv_EvT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hrD_app (bvar_nat0 g2 (by otype))
  -- `kB1 ≡ kB2` weakened at `k = 1` (inserting `natCode` below `kD1`) then at `k = 0` (pushing `natCode`):
  have hdB_w1 := bweak1 natCodeTy (litTy 1) hdB
  have hins1 : Thm env Γ (insCtxT natCode (S (pair kD1 g)) (lit 1) =ₒ g2) := by
    rw [lit_eq_succ (j := 0)]
    orw_ [insCtxT_cons_succ natCodeTy hkD1 hg Obj.zeroTy, insCtxT_zero natCodeTy hg]
  have hdB_w1' := bcongr (hins1) (Thm.refl (by otype)) (Thm.refl (by otype))
    (lift1_predTyCode_at (litTy 1)) hdB_w1
  have hdB_w2 := bcongr_ty lift1_predTyCode (bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) predTyCodeTy hdB_w1')
  have hApp := BDeriv_appTT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) (bvar_nat2 g natCode (liftT (lit 1) kD1 zero) hg natCodeTy (by otype)) (bvar_nat0 g2 (by otype))
  have hEv2 := BDeriv_EvT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hdB_w2 hApp
  have hEv2w := bcongr_ty lift1_lit1 (bweak1_cons (EvT (appE (liftT (lit 3) rD1 zero) (bvarE (lit 1))) (bvarE zero)) (by otype) (by otype) (by otype) (by otype) (litTy 1) hEv2)
  have himp := BDeriv_pi_prop (by otype) (by otype) (by otype) (by otype) (by otype) Obj.zeroTy le1T_zero
    (bcongr_ty (osymm tag7_1_zero) hEv1) hEv2w
  have hall := BDeriv_pi_prop (by otype) natCodeTy natCodeTy (by otype) (by otype) lvl1CodeTy le1T_lvl1 (BDeriv_natCode_ty (by otype)) himp
  have hpiD := BDeriv_pi_prop (by otype) (by otype) (by otype) (by otype) (by otype) hu hlu hdD1 hall
  have hlam := BDeriv.lamDF hg lvl1CodeTy natCodeTy natCodeTy (by otype) (by otype) (litTy 1) (BDeriv_natCode_ty hg) hpiD
  have hpty : Thm env Γ (piE natCode (lit 1) =ₒ predTyCode) := by
    rw [show predTyCode = numT (encExpr (.forallE nat (.sort .zero))) from rfl]
    orw_ [numT_enc_forallE nat (.sort .zero), numT_enc_sort0]; unfold piE natCode; orefl
  unfold krPiPropLargeT; exact bcongr_ty hpty hlam

/-- Target definitional equality for `rzPiSmallT` at type `piE (piE trueST kB1) predTyCode`. -/
theorem BDeriv_rzPiSmallT_defeq {g uB kD1 kD2 kB1 kB2 rB1 rB2 : VExpr}
    (hg : Tm env Γ g) (huB : Tm env Γ uB) (hluB : Thm env Γ (le1T uB =ₒ zero))
    (hkD1 : Tm env Γ kD1) (hkD2 : Tm env Γ kD2)
    (hkB1 : Tm env Γ kB1) (hkB2 : Tm env Γ kB2) (hrB1 : Tm env Γ rB1) (hrB2 : Tm env Γ rB2)
    (hdD : Thm env Γ (BDeriv natT g kD1 kD2 predTyCode))
    (hdB : Thm env Γ (BDeriv natT (S (pair trueST g)) kB1 kB2 (sortE uB)))
    (hdrB : Thm env Γ (BDeriv natT (S (pair trueST g)) rB1 rB2 (piE kB1 predTyCode))) :
    Thm env Γ (BDeriv natT g (rzPiSmallT kD1 kB1 rB1) (rzPiSmallT kD2 kB2 rB2) (piE (piE trueST kB1) predTyCode)) := by
  have hpi12 := BDeriv.forallEDF hg Obj.zeroTy huB trueSTTy trueSTTy hkB1 hkB2 le1T_zero hluB
    (bcongr_ty (osymm tag7_1_zero) (BDeriv_trueS_ty hg)) hdB
  let F := piE trueST kB1
  let g1 := S (pair F g)
  let g2 := S (pair natCode g1)
  let g3 := S (pair natCode g2)
  -- `kD1 ≡ kD2` weakened 3 times into `g3`:
  have hdD3 : Thm env Γ (BDeriv natT g3 (liftT (lit 3) kD1 zero) (liftT (lit 3) kD2 zero) predTyCode) := by
    have w1 := bcongr_ty lift1_predTyCode (bweak1_cons F hg (by otype) hkD1 hkD2 predTyCodeTy hdD)
    have w2 := bcongr_ty lift1_predTyCode (bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) predTyCodeTy w1)
    have w3 := bcongr_ty lift1_predTyCode (bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) predTyCodeTy w2)
    exact bcongr (Thm.refl (by otype)) (lift3_eq_lift111 hkD1) (lift3_eq_lift111 hkD2) (Thm.refl predTyCodeTy) w3
  -- `instT rB1 trueIT 0 ≡ instT rB2 trueIT 0 : piE (instT kB1 trueIT 0) predTyCode` in `g`:
  have hrBi : Thm env Γ (BDeriv natT g (instT rB1 trueIT zero) (instT rB2 trueIT zero) (piE (instT kB1 trueIT zero) predTyCode)) := by
    have h0 := BDeriv.inst0 natT_consts_closed natT_rules_closed hg trueSTTy hrB1 hrB2 (by otype) trueITTy hdrB (BDeriv_trueI_ty hg)
    have hty : Thm env Γ (instT (piE kB1 predTyCode) trueIT zero =ₒ piE (instT kB1 trueIT zero) predTyCode) := by
      unfold piE; orw_ [instT_forallE, instT_predTyCode_at trueITTy (STy Obj.zeroTy)]
    exact bcongr_ty hty h0
  have hrBi3 : Thm env Γ (BDeriv natT g3 (liftT (lit 3) (instT rB1 trueIT zero) zero) (liftT (lit 3) (instT rB2 trueIT zero) zero)
      (piE (liftT (lit 3) (instT kB1 trueIT zero) zero) predTyCode)) := by
    have w1 := bweak1_cons F hg (by otype) (by otype) (by otype) (by otype) hrBi
    have w2 := bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) (by otype) w1
    have w3 := bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) (by otype) w2
    have hpi3 : Thm env Γ (liftT (lit 1) (liftT (lit 1) (liftT (lit 1) (piE (instT kB1 trueIT zero) predTyCode) zero) zero) zero =ₒ
        piE (liftT (lit 3) (instT kB1 trueIT zero) zero) predTyCode) := by
      unfold piE
      orw_ [liftT_forallE, liftT_forallE, liftT_forallE,
        lift1_predTyCode_at (STy Obj.zeroTy), lift1_predTyCode_at (STy Obj.zeroTy), lift1_predTyCode_at (STy Obj.zeroTy),
        lift3_eq_lift111 (by otype : Tm env Γ (instT kB1 trueIT zero))]
    exact bcongr (Thm.refl (by otype)) (lift3_eq_lift111 (by otype)) (lift3_eq_lift111 (by otype)) hpi3 w3
  -- `bvarE 2 : piE trueST (liftT 3 kB1 1)` in `g3`, applied to `trueIT`:
  have hbf2 : Thm env Γ (BDeriv natT g3 (bvarE (lit 2)) (bvarE (lit 2)) (piE trueST (liftT (lit 3) kB1 (lit 1)))) := by
    have hlk0 : Thm env Γ (lookT g1 zero =ₒ S (liftT (lit 1) F zero)) := lookT_cons_zero (by otype) hg
    have hlk1 : Thm env Γ (lookT g2 (lit 1) =ₒ S (liftT (lit 2) F zero)) := by
      rw [lit_eq_succ (j := 0)]
      orw_ [lookT_cons_succ_succ natCodeTy (by otype) Obj.zeroTy (by otype) hlk0, lift2_eq_lift11 (by otype)]
    have hlk2 : Thm env Γ (lookT g3 (lit 2) =ₒ S (piE trueST (liftT (lit 3) kB1 (lit 1)))) := by
      rw [lit_eq_succ (j := 1)]
      orw_ [lookT_cons_succ_succ natCodeTy (by otype) (litTy 1) (by otype) hlk1, lift3_eq_lift12 (by otype)]
      unfold F piE; orw_ [liftT_forallE]; unfold trueST
      orw_ [liftT_closed_expr trueS 0 (by simp [trueS, VExpr.ClosedN]) (litTy 3) Obj.zeroTy (zero_le Obj.zeroTy)]; orefl
    exact bbvar hlk2
  have hbf_app := BDeriv.appDF (by otype) trueSTTy (by otype) (by otype) (by otype) trueITTy trueITTy hbf2 (BDeriv_trueI_ty (by otype))
  have hbf_ty : Thm env Γ (instT (liftT (lit 3) kB1 (lit 1)) trueIT zero =ₒ liftT (lit 3) (instT kB1 trueIT zero) zero) := by
    have h1 := liftT_instT_m (litTy 3) hkB1 trueITTy Obj.zeroTy Obj.zeroTy (zero_le Obj.zeroTy)
    have hti : Thm env Γ (liftT (lit 3) trueIT zero =ₒ trueIT) :=
      liftT_closed_expr trueI 0 (by simp [trueI, VExpr.ClosedN]) (litTy 3) Obj.zeroTy (zero_le Obj.zeroTy)
    orw_ [sub_zero Obj.zeroTy, hti] at h1; exact osymm h1
  have hbf_app' := bcongr_ty hbf_ty hbf_app
  have hrB_app := bcongr_ty (instT_predTyCode_at (by otype) Obj.zeroTy)
    (BDeriv.appDF (by otype) (by otype) predTyCodeTy (by otype) (by otype) (by otype) (by otype) hrBi3 hbf_app')
  have hEv1 := BDeriv_EvT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hdD3 (bvar_nat0 g2 (by otype))
  have hApp : Thm env Γ (BDeriv natT g3 (appTT (bvarE (lit 1)) (bvarE zero)) (appTT (bvarE (lit 1)) (bvarE zero)) natCode) :=
    BDeriv_appTT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) (bvar_nat1 g1 natCode (by otype) natCodeTy) (bvar_nat0 g2 (by otype))
  have hEv2 := BDeriv_EvT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hrB_app hApp
  have hEv2w := bcongr_ty lift1_lit1 (bweak1_cons (EvT (liftT (lit 3) kD1 zero) (bvarE zero)) (by otype) (by otype) (by otype) (by otype) (litTy 1) hEv2)
  have himp := BDeriv_pi_prop (by otype) (by otype) (by otype) (by otype) (by otype) Obj.zeroTy le1T_zero
    (bcongr_ty (osymm tag7_1_zero) hEv1) hEv2w
  have hall := BDeriv_pi_prop (by otype) natCodeTy natCodeTy (by otype) (by otype) lvl1CodeTy le1T_lvl1 (BDeriv_natCode_ty (by otype)) himp
  have hlam1 := BDeriv.lamDF (by otype) lvl1CodeTy natCodeTy natCodeTy (by otype) (by otype) (litTy 1) (BDeriv_natCode_ty (by otype)) hall
  have hpty : Thm env Γ (piE natCode (lit 1) =ₒ predTyCode) := by
    rw [show predTyCode = numT (encExpr (.forallE nat (.sort .zero))) from rfl]
    orw_ [numT_enc_forallE nat (.sort .zero), numT_enc_sort0]; unfold piE natCode; orefl
  have hlam1' := bcongr_ty hpty hlam1
  unfold rzPiSmallT; exact BDeriv.lamDF hg (by otype) (by otype) (by otype) (by otype) (by otype) predTyCodeTy hpi12 hlam1'

/-- Target definitional equality for `rzPiLargeT` at type `piE (piE kD1 kB1) predTyCode`. -/
theorem BDeriv_rzPiLargeT_defeq {g uD uB kD1 kD2 rD1 rD2 kB1 kB2 rB1 rB2 : VExpr}
    (hg : Tm env Γ g) (huD : Tm env Γ uD) (huB : Tm env Γ uB)
    (hluD : Thm env Γ (le1T uD =ₒ zero)) (hluB : Thm env Γ (le1T uB =ₒ zero))
    (hkD1 : Tm env Γ kD1) (hkD2 : Tm env Γ kD2) (hrD1 : Tm env Γ rD1) (hrD2 : Tm env Γ rD2)
    (hkB1 : Tm env Γ kB1) (hkB2 : Tm env Γ kB2) (hrB1 : Tm env Γ rB1) (hrB2 : Tm env Γ rB2)
    (hdD : Thm env Γ (BDeriv natT g kD1 kD2 (sortE uD)))
    (hdrD : Thm env Γ (BDeriv natT g rD1 rD2 (piE kD1 predTyCode)))
    (hdB : Thm env Γ (BDeriv natT (S (pair kD1 g)) kB1 kB2 (sortE uB)))
    (hdrB : Thm env Γ (BDeriv natT (S (pair kD1 g)) rB1 rB2 (piE kB1 predTyCode))) :
    Thm env Γ (BDeriv natT g (rzPiLargeT kD1 rD1 kB1 rB1) (rzPiLargeT kD2 rD2 kB2 rB2) (piE (piE kD1 kB1) predTyCode)) := by
  have hpi12 := BDeriv.forallEDF hg huD huB hkD1 hkD2 hkB1 hkB2 hluD hluB hdD hdB
  let F := piE kD1 kB1
  let g1 := S (pair F g)
  let g2 := S (pair natCode g1)
  let g3 := S (pair (liftT (lit 2) kD1 zero) g2)
  let g4 := S (pair natCode g3)
  -- `kD1 ≡ kD2` weakened twice into `g2`:
  have hdD2 : Thm env Γ (BDeriv natT g2 (liftT (lit 2) kD1 zero) (liftT (lit 2) kD2 zero) (sortE uD)) := by
    have w1 := bcongr_ty (liftT_sort (litTy 1) huD Obj.zeroTy) (bweak1_cons F hg (by otype) hkD1 hkD2 (by otype) hdD)
    have w2 := bcongr_ty (liftT_sort (litTy 1) huD Obj.zeroTy) (bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) (by otype) w1)
    exact bcongr (Thm.refl (by otype)) (lift2_eq_lift11 hkD1) (lift2_eq_lift11 hkD2) (Thm.refl (by otype)) w2
  -- `rD1 ≡ rD2` weakened 4 times into `g4`:
  have hrD4 : Thm env Γ (BDeriv natT g4 (liftT (lit 4) rD1 zero) (liftT (lit 4) rD2 zero) (piE (liftT (lit 4) kD1 zero) predTyCode)) := by
    have w1 := bweak1_cons F hg (by otype) hrD1 hrD2 (by otype) hdrD
    have w2 := bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) (by otype) w1
    have w3 := bweak1_cons (liftT (lit 2) kD1 zero) (by otype) (by otype) (by otype) (by otype) (by otype) w2
    have w4 := bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) (by otype) w3
    have hpi4 : Thm env Γ (liftT (lit 1) (liftT (lit 1) (liftT (lit 1) (liftT (lit 1) (piE kD1 predTyCode) zero) zero) zero) zero =ₒ
        piE (liftT (lit 4) kD1 zero) predTyCode) := by
      unfold piE
      orw_ [liftT_forallE, liftT_forallE, liftT_forallE, liftT_forallE,
        lift1_predTyCode_at (STy Obj.zeroTy), lift1_predTyCode_at (STy Obj.zeroTy),
        lift1_predTyCode_at (STy Obj.zeroTy), lift1_predTyCode_at (STy Obj.zeroTy),
        lift2_eq_lift11 hkD1, lift3_eq_lift12 hkD1, lift4_eq_lift13 hkD1]
    exact bcongr (Thm.refl (by otype)) (lift4_eq_lift1111 hrD1) (lift4_eq_lift1111 hrD2) hpi4 w4
  -- `bvarE 1 : liftT 4 kD1 0` in `g4`:
  have hbx1 : Thm env Γ (BDeriv natT g4 (bvarE (lit 1)) (bvarE (lit 1)) (liftT (lit 4) kD1 zero)) := by
    have hlk0 : Thm env Γ (lookT g3 zero =ₒ S (liftT (lit 3) kD1 zero)) := by
      orw_ [lookT_cons_zero (by otype) (by otype), lift3_eq_lift12 hkD1]
    have hlk1 : Thm env Γ (lookT g4 (lit 1) =ₒ S (liftT (lit 4) kD1 zero)) := by
      rw [lit_eq_succ (j := 0)]
      orw_ [lookT_cons_succ_succ natCodeTy (by otype) Obj.zeroTy (by otype) hlk0, lift4_eq_lift13 hkD1]
    exact bbvar hlk1
  have hrD_app := bcongr_ty (instT_predTyCode_at (by otype) Obj.zeroTy)
    (BDeriv.appDF (by otype) (by otype) predTyCodeTy (by otype) (by otype) (by otype) (by otype) hrD4 hbx1)
  have hEv1 := BDeriv_EvT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hrD_app (bvar_nat0 g3 (by otype))
  -- `rB1 ≡ rB2` weakened twice at `k = 1` (inserting `F` then `natCode` below `kD1`), then once at `k = 0`:
  have hrB_w1 := bweak1 (by otype : Tm env Γ F) (litTy 1) hdrB
  have hins1 : Thm env Γ (insCtxT F (S (pair kD1 g)) (lit 1) =ₒ S (pair (liftT (lit 1) kD1 zero) g1)) := by
    have h1 := insCtxT_cons_succ (by otype : Tm env Γ F) hkD1 hg Obj.zeroTy
    have h0 := insCtxT_zero (by otype : Tm env Γ F) hg
    change Thm env Γ (insCtxT F (S (pair kD1 g)) (S zero) =ₒ S (pair (liftT (lit 1) kD1 zero) g1))
    orw_ [h1, h0]
  have hrB_w1' := bcongr_ctx hins1 hrB_w1
  have hrB_w2 := bweak1 natCodeTy (litTy 1) hrB_w1'
  have hins2 : Thm env Γ (insCtxT natCode (S (pair (liftT (lit 1) kD1 zero) g1)) (lit 1) =ₒ g3) := by
    have h1 := insCtxT_cons_succ natCodeTy (by otype : Tm env Γ (liftT (lit 1) kD1 zero)) (by otype : Tm env Γ g1) Obj.zeroTy
    have h0 := insCtxT_zero natCodeTy (by otype : Tm env Γ g1)
    change Thm env Γ (insCtxT natCode (S (pair (liftT (lit 1) kD1 zero) g1)) (S zero) =ₒ g3)
    orw_ [h1, h0, lift2_eq_lift11 hkD1]
  have hpi_w2 : Thm env Γ (liftT (lit 1) (liftT (lit 1) (piE kB1 predTyCode) (lit 1)) (lit 1) =ₒ
      piE (liftT (lit 2) kB1 (lit 1)) predTyCode) := by
    unfold piE
    orw_ [liftT_forallE, liftT_forallE,
      lift1_predTyCode_at (STy (litTy 1)), lift1_predTyCode_at (STy (litTy 1)),
      liftT_liftT_absorb (litTy 1) hkB1 (litTy 1) (litTy 1) (le_refl (litTy 1)) (le_add_right (litTy 1) (litTy 1))]; orefl
  have hrB_w2' := bcongr hins2
    (liftT_liftT_absorb (litTy 1) hrB1 (litTy 1) (litTy 1) (le_refl (litTy 1)) (le_add_right (litTy 1) (litTy 1)))
    (liftT_liftT_absorb (litTy 1) hrB2 (litTy 1) (litTy 1) (le_refl (litTy 1)) (le_add_right (litTy 1) (litTy 1)))
    hpi_w2 hrB_w2
  have hrB_w3 := bweak1_cons natCode (by otype) natCodeTy (by otype) (by otype) (by otype) hrB_w2'
  have hpi_w3 : Thm env Γ (liftT (lit 1) (piE (liftT (lit 2) kB1 (lit 1)) predTyCode) zero =ₒ
      piE (liftT (lit 1) (liftT (lit 2) kB1 (lit 1)) zero) predTyCode) := by
    unfold piE; orw_ [liftT_forallE, lift1_predTyCode_at (STy Obj.zeroTy)]
  have hrB_w3' := bcongr_ty hpi_w3 hrB_w3
  -- `bvarE 3 : piE (liftT 4 kD1 0) (liftT 4 kB1 1)` in `g4`, applied to `bvarE 1`:
  have hbf3 : Thm env Γ (BDeriv natT g4 (bvarE (lit 3)) (bvarE (lit 3)) (piE (liftT (lit 4) kD1 zero) (liftT (lit 4) kB1 (lit 1)))) := by
    have hF : Tm env Γ F := by otype
    have hlk0 : Thm env Γ (lookT g1 zero =ₒ S (liftT (lit 1) F zero)) := lookT_cons_zero hF hg
    have hlk1 : Thm env Γ (lookT g2 (lit 1) =ₒ S (liftT (lit 2) F zero)) := by
      have h1 := lookT_cons_succ_succ natCodeTy (by otype : Tm env Γ g1) Obj.zeroTy (by otype : Tm env Γ (liftT (lit 1) F zero)) hlk0
      change Thm env Γ (lookT g2 (S zero) =ₒ S (liftT (lit 2) F zero))
      orw_ [h1, lift2_eq_lift11 hF]
    have hlk2 : Thm env Γ (lookT g3 (lit 2) =ₒ S (liftT (lit 3) F zero)) := by
      have h1 := lookT_cons_succ_succ (by otype : Tm env Γ (liftT (lit 2) kD1 zero)) (by otype : Tm env Γ g2) (litTy 1) (by otype : Tm env Γ (liftT (lit 2) F zero)) hlk1
      change Thm env Γ (lookT g3 (S (lit 1)) =ₒ S (liftT (lit 3) F zero))
      orw_ [h1, lift3_eq_lift12 hF]
    have hlk3 : Thm env Γ (lookT g4 (lit 3) =ₒ S (piE (liftT (lit 4) kD1 zero) (liftT (lit 4) kB1 (lit 1)))) := by
      have h1 := lookT_cons_succ_succ natCodeTy (by otype : Tm env Γ g3) (litTy 2) (by otype : Tm env Γ (liftT (lit 3) F zero)) hlk2
      change Thm env Γ (lookT g4 (S (lit 2)) =ₒ S (piE (liftT (lit 4) kD1 zero) (liftT (lit 4) kB1 (lit 1))))
      orw_ [h1, lift4_eq_lift13 hF]
      unfold F piE; orw_ [liftT_forallE]; orefl
    exact bbvar hlk3
  have hbf_app := BDeriv.appDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hbf3 hbx1
  have hbf_ty : Thm env Γ (instT (liftT (lit 4) kB1 (lit 1)) (bvarE (lit 1)) zero =ₒ liftT (lit 1) (liftT (lit 2) kB1 (lit 1)) zero) := by
    have hib : Thm env Γ (instT (liftT (lit 1) (liftT (lit 2) kB1 (lit 1)) (lit 1)) (bvarE zero) zero =ₒ liftT (lit 2) kB1 (lit 1)) := by
      have h := (instT_liftT_bvar0 (env := env)).weak0 (Γ := Γ)
      have s := Thm.allE (Thm.allE h (by otype : Tm env Γ (liftT (lit 2) kB1 (lit 1)))) Obj.zeroTy; onorm_c at s
      unfold bvarE tagT; exact s
    have hlif : Thm env Γ (liftT (lit 1) (instT (liftT (lit 1) (liftT (lit 2) kB1 (lit 1)) (lit 1)) (bvarE zero) zero) zero =ₒ
        instT (liftT (lit 1) (liftT (lit 1) (liftT (lit 2) kB1 (lit 1)) (lit 1)) (lit 1)) (liftT (lit 1) (bvarE zero) zero) zero) := by
      have h0 := liftT_instT (by otype : Tm env Γ (liftT (lit 1) (liftT (lit 2) kB1 (lit 1)) (lit 1))) (by otype : Tm env Γ (bvarE zero)) Obj.zeroTy Obj.zeroTy (zero_le Obj.zeroTy)
      orw_ [sub_zero Obj.zeroTy] at h0; exact h0
    have hlb0 : Thm env Γ (liftT (lit 1) (bvarE zero) zero =ₒ bvarE (lit 1)) := by
      orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
    have hll1 : Thm env Γ (liftT (lit 1) (liftT (lit 2) kB1 (lit 1)) (lit 1) =ₒ liftT (lit 3) kB1 (lit 1)) :=
      liftT_liftT_absorb (litTy 2) hkB1 (litTy 1) (litTy 1) (le_refl (litTy 1)) (le_add_right (litTy 1) (litTy 2))
    have hll2 : Thm env Γ (liftT (lit 1) (liftT (lit 3) kB1 (lit 1)) (lit 1) =ₒ liftT (lit 4) kB1 (lit 1)) :=
      liftT_liftT_absorb (litTy 3) hkB1 (litTy 1) (litTy 1) (le_refl (litTy 1)) (le_add_right (litTy 1) (litTy 3))
    have hll : Thm env Γ (liftT (lit 1) (liftT (lit 1) (liftT (lit 2) kB1 (lit 1)) (lit 1)) (lit 1) =ₒ liftT (lit 4) kB1 (lit 1)) := by
      orw_ [hll1, hll2]
    orw_ [← hll, ← hlb0, ← hlif, hib]
  have hbf_app' := bcongr_ty hbf_ty hbf_app
  have hrB_app := bcongr_ty (instT_predTyCode_at (by otype) Obj.zeroTy)
    (BDeriv.appDF (by otype) (by otype) predTyCodeTy (by otype) (by otype) (by otype) (by otype) hrB_w3' hbf_app')
  have hEv2 := BDeriv_EvT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hrB_app
    (BDeriv_appTT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) (bvar_nat2 g1 natCode (liftT (lit 2) kD1 zero) (by otype) natCodeTy (by otype)) (bvar_nat0 g3 (by otype)))
  have hEv2w := bcongr_ty lift1_lit1 (bweak1_cons (EvT (appE (liftT (lit 4) rD1 zero) (bvarE (lit 1))) (bvarE zero)) (by otype) (by otype) (by otype) (by otype) (litTy 1) hEv2)
  have himp := BDeriv_pi_prop (by otype) (by otype) (by otype) (by otype) (by otype) Obj.zeroTy le1T_zero
    (bcongr_ty (osymm tag7_1_zero) hEv1) hEv2w
  have hall := BDeriv_pi_prop (by otype) natCodeTy natCodeTy (by otype) (by otype) lvl1CodeTy le1T_lvl1 (BDeriv_natCode_ty (by otype)) himp
  have hpiD := BDeriv_pi_prop (by otype) (by otype) (by otype) (by otype) (by otype) huD hluD hdD2 hall
  have hlam1 := BDeriv.lamDF (by otype) lvl1CodeTy natCodeTy natCodeTy (by otype) (by otype) (litTy 1) (BDeriv_natCode_ty (by otype)) hpiD
  have hpty : Thm env Γ (piE natCode (lit 1) =ₒ predTyCode) := by
    rw [show predTyCode = numT (encExpr (.forallE nat (.sort .zero))) from rfl]
    orw_ [numT_enc_forallE nat (.sort .zero), numT_enc_sort0]; unfold piE natCode; orefl
  have hlam1' := bcongr_ty hpty hlam1
  unfold rzPiLargeT; exact BDeriv.lamDF hg (by otype) (by otype) (by otype) (by otype) (by otype) predTyCodeTy hpi12 hlam1'

end TemplateDeriv

end Incomplete.RealizeObj
