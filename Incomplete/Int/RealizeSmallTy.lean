module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.RealizeKrSound

/-!
# Target Small-Type Well-Formedness (`RealizeSmallTy`)

Proves the structural target-side typing invariant `BaseTyOK` and `SmallTyOK` over `BDeriv natT`
(using `srecProp` strong recursion on the `piE`-tree), providing the domain/codomain target typing
judgments (`krT D : predTy` / `krT D : sort u ∧ rzT D : krT D → predTy`) required by the
`krPiProp{Small,Large}T` and `rzPi{Small,Large}T` combinators in `RealizeMain.lean`:

- **Part 1**: `BaseTyOK`, `SmallTyOK` (via `srecProp`), unfolding, `BaseTyOK_pi`, `BaseTyOK_of_KrCase23`,
  and base-type witnesses (`Nat`, `Nat → Nat`, `recTyT u`, `iotaZeroTyT u`, `iotaSuccTyT u`).
- **Part 2**: Arbitrary-depth weakening (`SmallTyOK_lift1_at`, `SmallTyOK_lift1_ext`) and
  substitution (`SmallTyOK_inst_at`, `SmallTyOK_inst0`).
- **Part 3**: `EnvSmallTyOK` and `small_ty_wf_obj` (13-rule `BDeriv.ind` over `BDeriv natT`).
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
  NoLargeSortT isLargeFamT okTyT lsPosT HygieneT
  parSubT extSubN extSubT Case4HeadT Case4BaseT
  domT insLvlT insExprT replaceCtxT lenListT
  AppCompatAll TypeEnvRel EnvNonBasePos

/-! ### Part 1: `BaseTyOK` and `SmallTyOK` -/

/-- Target well-typedness of `krT A st` (and `rzT A st` when `flevel = 2, isLarge = 0`). -/
noncomputable def BaseTyOK (Δ A st : VExpr) : VExpr :=
  (flevelT A (stγ st) =ₒ lit 1 →ₒ BDeriv natT Δ (krT A st) (krT A st) predTyCode) ∧ₒ
  (flevelT A (stγ st) =ₒ lit 2 →ₒ isLargeT A (stγ st) =ₒ zero →ₒ
    ∃ₒ u, le1T u =ₒ zero ∧ₒ
      BDeriv natT Δ.lift (krT A.lift st.lift) (krT A.lift st.lift) (sortE u) ∧ₒ
      BDeriv natT Δ.lift (rzT A.lift st.lift) (rzT A.lift st.lift) (piE (krT A.lift st.lift) predTyCode))

@[obj_simp] theorem BaseTyOK_liftN {Δ A st : VExpr} {m k : Nat} :
    (BaseTyOK Δ A st).liftN m k = BaseTyOK (Δ.liftN m k) (A.liftN m k) (st.liftN m k) := by
  simp only [BaseTyOK, conj_liftN, imp_liftN, ex_liftN, EqN_liftN, flevelT_liftN, stγ_liftN,
    lit_liftN, BDeriv_liftN, krT_liftN, rzT_liftN, predTyCode_liftN, isLargeT_liftN, zero_liftN,
    le1T_liftN, sortE_liftN, piE_liftN, VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar,
    Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem BaseTyOK_inst {Δ A st x : VExpr} {k : Nat} :
    (BaseTyOK Δ A st).inst x k = BaseTyOK (Δ.inst x k) (A.inst x k) (st.inst x k) := by
  simp only [BaseTyOK, conj_inst, imp_inst, ex_inst, EqN_inst, flevelT_inst, stγ_inst,
    lit_inst, BDeriv_inst, krT_inst, rzT_inst, predTyCode_inst, isLargeT_inst, zero_inst,
    le1T_inst, sortE_inst, piE_inst, VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar,
    Nat.zero_lt_succ, ite_true]

theorem BaseTyOKTy {env : Typing} [ObjEnv env] {Γ : List VExpr} {Δ A st : VExpr}
    (hΔ : Tm env Γ Δ) (hA : Tm env Γ A) (hst : Tm env Γ st) :
    env.HasType Γ (BaseTyOK Δ A st) (.sort .zero) := by unfold BaseTyOK; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine BaseTyOKTy ?_ ?_ ?_) <;> otype))

noncomputable def smallTyBody : VExpr :=
  let A := VExpr.bvar 2
  let Δ := VExpr.bvar 1
  let st := VExpr.bvar 0
  let D := fst (div 7 A)
  let B := snd (div 7 A)
  let rc := fun a b c => VExpr.app (.app (.app (.bvar 3) a) b) c
  mod 7 A =ₒ lit 5 →ₒ
    NoLargeSortT D =ₒ zero →ₒ
      (flevelT A (stγ st) =ₒ lit 1 ∨ₒ
       (flevelT A (stγ st) =ₒ lit 2 ∧ₒ isLargeT A (stγ st) =ₒ zero)) →ₒ
        BaseTyOK Δ D st ∧ₒ
        BaseTyOK (S (pair (domT D st) Δ)) B (extSt D st) ∧ₒ
        (flevelT D (stγ st) =ₒ lit 1 ∨ₒ flevelT D (stγ st) =ₒ lit 2) ∧ₒ
        rc D Δ st ∧ₒ
        rc B (S (pair (domT D st) Δ)) (extSt D st)

noncomputable def smallTyStep : VExpr :=
  .lam rel3Ty (.lam nat (.lam nat (.lam nat smallTyBody)))

/-- Structural `srecProp` invariant on a type `A`: at every small-domain `piE D B` node along
    the `piE`-tree of `A`, both `D` and `B` satisfy `BaseTyOK` and recursively `SmallTyOK`. -/
noncomputable def SmallTyOK (A Δ st : VExpr) : VExpr := srecProp smallTyStep A Δ st

private theorem inert_smallTyStep : Inert smallTyStep :=
  inert_of_lift1_eq (by
    simp only [smallTyStep, smallTyBody, VExpr.liftN, inert_rel3Ty.liftN, nat_liftN,
      imp_liftN, conj_liftN, disj_liftN, EqN_liftN, mod, div, fst, snd, lit_liftN, zero_liftN,
      NoLargeSortT_liftN, flevelT_liftN, stγ_liftN, isLargeT_liftN, BaseTyOK_liftN,
      S_liftN_nr, Obj.pair, domT_liftN, extSt_liftN, app2_liftN, fn_liftN,
      liftVar, Nat.reduceLT, Nat.reduceAdd, ite_true])

private theorem inst_liftN_hi_eq_s : ∀ (e a : VExpr) (m k j : Nat), k ≤ j → j ≤ k + m →
    (e.liftN (m + 1) k).inst a j = e.liftN m k
  | .bvar i, _, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, liftVar, instVar]
    by_cases h1 : i < k
    · have h2 : i < j := by omega
      simp [h1, h2]
    · have h2 : ¬ (m + 1 + i < j) := by omega
      have h3 : m + 1 + i ≠ j := by omega
      simp only [h1, h2, h3, ite_false]; congr 1; omega
  | .sort _, _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _, _ => rfl
  | .app f b, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_s f a m k j hkj hjm,
      inst_liftN_hi_eq_s b a m k j hkj hjm]
  | .lam A b, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_s A a m k j hkj hjm,
      inst_liftN_hi_eq_s b a m (k + 1) (j + 1) (by omega) (by omega)]
  | .forallE A b, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_s A a m k j hkj hjm,
      inst_liftN_hi_eq_s b a m (k + 1) (j + 1) (by omega) (by omega)]
  | .proj _ _ e, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_s e a m k j hkj hjm]

private theorem inst_inst_liftN3 (x a b c : VExpr) :
    (((x.liftN 3 0).inst a 2).inst b 1).inst c 0 = x := by
  rw [inst_liftN_hi_eq_s x a 2 0 2 (Nat.zero_le _) (by omega), inst_inst_liftN2]

private theorem closed_predTy : predTy.ClosedN 0 := by simp [predTy, nat, VExpr.ClosedN]
private theorem closed_truePred : truePred.ClosedN 0 := by
  simp [truePred, nat, trueS, VExpr.ClosedN]
private theorem closed_zero' : Incomplete.zero.ClosedN 0 := by simp [Incomplete.zero, VExpr.ClosedN]

@[obj_simp] theorem SmallTyOK_liftN {A Δ st : VExpr} {m k : Nat} :
    (SmallTyOK A Δ st).liftN m k = SmallTyOK (A.liftN m k) (Δ.liftN m k) (st.liftN m k) :=
  srecProp_liftN inert_smallTyStep m k

@[obj_simp] theorem SmallTyOK_inst {A Δ st x : VExpr} {k : Nat} :
    (SmallTyOK A Δ st).inst x k = SmallTyOK (A.inst x k) (Δ.inst x k) (st.inst x k) :=
  srecProp_inst inert_smallTyStep k

section Part1
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 2400000

private theorem osymm {Δ : List VExpr} {a b : VExpr}
    (h : Thm env Δ (a =ₒ b)) (ha : Tm env Δ a := by otype) (hb : Tm env Δ b := by otype) :
    Thm env Δ (b =ₒ a) := Thm.symm ha hb h

private theorem numTTy (n : Nat) : Tm env Γ (numT n) := by otype

private theorem tagTy (k r : Nat) {x : VExpr} (hx : Tm env Γ x) : Tm env Γ (tagT k r x) := by
  unfold tagT; otype

private theorem liftTTy {m e k : VExpr} (hm : Tm env Γ m) (he : Tm env Γ e) (hk : Tm env Γ k) :
    Tm env Γ (liftT m e k) := by otype

private theorem instTTy {e a k : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Tm env Γ (instT e a k) := by otype

private theorem pairTy {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) :
    Tm env Γ (pair a b) := by otype

private theorem app3_rel_ty {f a b c : VExpr}
    (hf : env.HasType Γ f rel3Ty) (ha : Tm env Γ a) (hb : Tm env Γ b) (hc : Tm env Γ c) :
    env.HasType Γ (.app (.app (.app f a) b) c) (.sort .zero) := by
  have t1 := HasType.app hf ha; rw [inert_rel2Ty.inst] at t1
  have t2 := HasType.app t1 hb; simp only [VExpr.inst, nat_inst] at t2
  exact HasType.app t2 hc

private theorem BDeriv_appDF_piE {g D B f1 f2 a1 a2 : VExpr}
    (hg : Tm env Γ g) (hD : Tm env Γ D) (hB : Tm env Γ B)
    (hf1 : Tm env Γ f1) (hf2 : Tm env Γ f2) (ha1 : Tm env Γ a1) (ha2 : Tm env Γ a2)
    (hf : Thm env Γ (BDeriv natT g f1 f2 (piE D B)))
    (ha : Thm env Γ (BDeriv natT g a1 a2 D)) :
    Thm env Γ (BDeriv natT g (appE f1 a1) (appE f2 a2) (instT B a1 zero)) := by
  unfold piE at hf; unfold appE
  exact BDeriv.appDF hg hD hB hf1 hf2 ha1 ha2 hf ha

private theorem BDeriv_trueS_sort0 {g : VExpr} (hg : Tm env Γ g) :
    Thm env Γ (BDeriv natT g trueST trueST (tagT 7 1 zero)) :=
  bcongr_ty (osymm (by unfold tagT; orw_ [mul_zero, zero_add])) (BDeriv_trueS_ty hg)

private theorem krT_congr_krRzT {e1 s1 e2 s2 : VExpr}
    (he1 : Tm env Γ e1) (hs1 : Tm env Γ s1) (he2 : Tm env Γ e2) (hs2 : Tm env Γ s2)
    (h : Thm env Γ (krRzT e1 s1 =ₒ krRzT e2 s2)) :
    Thm env Γ (krT e1 s1 =ₒ krT e2 s2) := by
  unfold krT; orw_ [h]

private theorem rzT_congr_krRzT {e1 s1 e2 s2 : VExpr}
    (he1 : Tm env Γ e1) (hs1 : Tm env Γ s1) (he2 : Tm env Γ e2) (hs2 : Tm env Γ s2)
    (h : Thm env Γ (krRzT e1 s1 =ₒ krRzT e2 s2)) :
    Thm env Γ (rzT e1 s1 =ₒ rzT e2 s2) := by
  unfold rzT; orw_ [h]

private theorem mod7_tag_ne (r1 r2 : Nat) (hr1 : r1 < 7) (_hr2 : r2 < 7) (hne : r1 ≠ r2) {p : VExpr}
    (hp : Tm env Γ p) :
    Thm env Γ (¬ₒ (mod 7 (add (mul (lit 7) p) (lit r1)) =ₒ lit r2)) := by
  have hm := mod_tag (k := 7) (by decide) hp (litTy r1) (lit_lt hr1)
  unfold tagT at hm
  ointro_c h; olift_c hm; orw_ [hm] at h; exact (lit_ne hne).mp h

private theorem mod7_mul7_ne5 {x : VExpr} (hx : Tm env Γ x) :
    Thm env Γ (¬ₒ (mod 7 (mul (lit 7) x) =ₒ lit 5)) := by
  have h0m := mod_tag (k := 7) (by decide) hx Obj.zeroTy (lit_lt (by decide : 0 < 7))
  unfold tagT at h0m; orw_ [add_zero] at h0m
  ointro_c hm5; olift_c h0m; orw_ [h0m] at hm5; exact (lit_ne (by decide : 0 ≠ 5)).mp hm5

private theorem krT_nat_eq {st : VExpr} (hst : Tm env Γ st) :
    Thm env Γ (krT (numT (encExpr nat)) st =ₒ natCode) := by
  have hfl : Thm env Γ (flevelT (numT (encExpr nat)) (stγ st) =ₒ lit 2) := flevelT_nat_c (by otype)
  have hc : Thm env Γ (numT (encExpr nat) =ₒ constE (numT (encName ``Nat)) (numT (encList encLevel []))) := by
    unfold nat; exact numT_enc_const ``Nat []
  have hne : Thm env Γ (zero <ₒ eqzT (numT (encName ``Nat)) (numT (encName ``Nat.rec))) :=
    eqzT_pos_of_ne (numTTy _) (numTTy _) (Bimodal.numT_ne (by decide : encName ``Nat ≠ encName ``Nat.rec))
  unfold natCode; orw_ [hc, krT_const, ← hc, hfl]
  rw [show lit 2 = S (lit 1) from rfl]; orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]

private theorem rzT_nat_eq {st : VExpr} (hst : Tm env Γ st) :
    Thm env Γ (rzT (numT (encExpr nat)) st =ₒ rzNatCode) := by
  have hc : Thm env Γ (numT (encExpr nat) =ₒ constE (numT (encName ``Nat)) (numT (encList encLevel []))) := by
    unfold nat; exact numT_enc_const ``Nat []
  orw_ [hc, rzT_const, eqzT_eq_zero_of_eq (numTTy _) (numTTy _) (Thm.refl (numTTy _)), ifzT_zero]

private theorem domT_nat_eq {st : VExpr} (hst : Tm env Γ st) :
    Thm env Γ (domT (numT (encExpr nat)) st =ₒ natCode) := by
  unfold domT
  orw_ [flevelT_nat_c (stγTy hst), lit_sub 2 1, krT_nat_eq hst]
  rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]

private theorem flevelT_zero_eq {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (numT (encExpr Incomplete.zero)) γ =ₒ lit 1) := by
  have h := flevelT_of_expr (env := env) (Γ := Γ) Incomplete.zero []
    (by simp [Incomplete.zero, VExpr.ClosedN]) (by simp [Incomplete.zero, ConstLevelsWF]) hγ
  simpa [consLits, Friedman.flevel, Incomplete.zero] using h

private theorem flevelT_succ_eq {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (numT (encExpr Incomplete.succ)) γ =ₒ lit 1) := by
  have h := flevelT_of_expr (env := env) (Γ := Γ) Incomplete.succ []
    (by simp [Incomplete.succ, VExpr.ClosedN]) (by simp [Incomplete.succ, ConstLevelsWF]) hγ
  simpa [consLits, Friedman.flevel, Incomplete.succ] using h

private theorem krT_zero_eq {st : VExpr} (hst : Tm env Γ st) :
    Thm env Γ (krT (numT (encExpr Incomplete.zero)) st =ₒ numT (encExpr Incomplete.zero)) := by
  have hfl := flevelT_zero_eq (stγTy hst)
  have hc : Thm env Γ (numT (encExpr Incomplete.zero) =ₒ constE (numT (encName ``Nat.zero)) (numT (encList encLevel []))) := by
    have heq : encExpr Incomplete.zero = encExpr (.const ``Nat.zero []) := rfl
    rw [heq]; exact numT_enc_const ``Nat.zero []
  have hne : Thm env Γ (zero <ₒ eqzT (numT (encName ``Nat.zero)) (numT (encName ``Nat.rec))) :=
    eqzT_pos_of_ne (numTTy _) (numTTy _) (Bimodal.numT_ne (by decide : encName ``Nat.zero ≠ encName ``Nat.rec))
  orw_ [hc, krT_const, ← hc, hfl]
  rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]

private theorem krT_succ_eq {st : VExpr} (hst : Tm env Γ st) :
    Thm env Γ (krT (numT (encExpr Incomplete.succ)) st =ₒ numT (encExpr Incomplete.succ)) := by
  have hfl := flevelT_succ_eq (stγTy hst)
  have hc : Thm env Γ (numT (encExpr Incomplete.succ) =ₒ constE (numT (encName ``Nat.succ)) (numT (encList encLevel []))) := by
    have heq : encExpr Incomplete.succ = encExpr (.const ``Nat.succ []) := rfl
    rw [heq]; exact numT_enc_const ``Nat.succ []
  have hne : Thm env Γ (zero <ₒ eqzT (numT (encName ``Nat.succ)) (numT (encName ``Nat.rec))) :=
    eqzT_pos_of_ne (numTTy _) (numTTy _) (Bimodal.numT_ne (by decide : encName ``Nat.succ ≠ encName ``Nat.rec))
  orw_ [hc, krT_const, ← hc, hfl]
  rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_of_pos (hpos := hne)]

private theorem NoLargeSortT_nat_eq : Thm env Γ (NoLargeSortT (numT (encExpr nat)) =ₒ zero) := by
  have hc : Thm env Γ (numT (encExpr nat) =ₒ constE (numT (encName ``Nat)) (numT (encList encLevel []))) := by
    unfold nat; exact numT_enc_const ``Nat []
  orw_ [hc]; exact NoLargeSortT_const (numTTy _) (numTTy _)

private theorem NoLargeSortT_zero_eq : Thm env Γ (NoLargeSortT (numT (encExpr Incomplete.zero)) =ₒ zero) := by
  have hc : Thm env Γ (numT (encExpr Incomplete.zero) =ₒ constE (numT (encName ``Nat.zero)) (numT (encList encLevel []))) := by
    have heq : encExpr Incomplete.zero = encExpr (.const ``Nat.zero []) := rfl
    rw [heq]; exact numT_enc_const ``Nat.zero []
  orw_ [hc]; exact NoLargeSortT_const (numTTy _) (numTTy _)

private theorem NoLargeSortT_succ_eq : Thm env Γ (NoLargeSortT (numT (encExpr Incomplete.succ)) =ₒ zero) := by
  have hc : Thm env Γ (numT (encExpr Incomplete.succ) =ₒ constE (numT (encName ``Nat.succ)) (numT (encList encLevel []))) := by
    have heq : encExpr Incomplete.succ = encExpr (.const ``Nat.succ []) := rfl
    rw [heq]; exact numT_enc_const ``Nat.succ []
  orw_ [hc]; exact NoLargeSortT_const (numTTy _) (numTTy _)

private theorem bweak_ctxExtRel {m Δ Δ' e1 e2 A : VExpr}
    (hm : Tm env Γ m) (hΔ : Tm env Γ Δ) (hΔ' : Tm env Γ Δ')
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hctx : Thm env Γ (CtxExtRel m Δ Δ'))
    (h : Thm env Γ (BDeriv natT Δ e1 e2 A)) :
    Thm env Γ (BDeriv natT Δ' (liftT m e1 zero) (liftT m e2 zero) (liftT m A zero)) :=
  CtxExtRel_apply hm hΔ hΔ' he1 he2 hA hctx h

private theorem smallTyBody_ty :
    env.HasType (nat :: nat :: nat :: rel3Ty :: Γ) smallTyBody (.sort .zero) := by
  unfold smallTyBody
  have hf : env.HasType (nat :: nat :: nat :: rel3Ty :: Γ) (.bvar 3) rel3Ty := by
    simpa only [inert_rel3Ty.liftN] using HasType.bvar (Γ := nat :: nat :: nat :: rel3Ty :: Γ) (.succ (.succ (.succ .zero)))
  have hrc : ∀ {a b c : VExpr}, Tm env (nat :: nat :: nat :: rel3Ty :: Γ) a →
      Tm env (nat :: nat :: nat :: rel3Ty :: Γ) b → Tm env (nat :: nat :: nat :: rel3Ty :: Γ) c →
      env.HasType (nat :: nat :: nat :: rel3Ty :: Γ) (.app (.app (.app (.bvar 3) a) b) c) (.sort .zero) :=
    fun ha hb hc => .app' (.app' (.app' hf ha rfl) hb rfl) hc rfl
  refine impTy (by otype) (impTy (by otype) (impTy (by otype)
    (conjTy (by otype) (conjTy (by otype) (conjTy (by otype) (conjTy (hrc (by otype) (by otype) (by otype)) (hrc (by otype) (by otype) (by otype))))))))

private theorem smallTyStep_ty : env.HasType [] smallTyStep (.forallE rel3Ty rel3Ty) :=
  .lam rel3Ty_ty (.lam Obj.natT (.lam Obj.natT (.lam Obj.natT smallTyBody_ty)))

theorem SmallTyOKTy {A Δ st : VExpr} (hA : Tm env Γ A) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st) :
    env.HasType Γ (SmallTyOK A Δ st) (.sort .zero) :=
  srecProp_ty smallTyStep_ty hA hΔ hst

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine SmallTyOKTy ?_ ?_ ?_) <;> otype))

private theorem smallTyBody_inst_red {f A Δ st : VExpr} :
    (((smallTyBody.inst f 3).inst A 2).inst Δ 1).inst st 0 =
      (mod 7 A =ₒ lit 5 →ₒ
        NoLargeSortT (fst (div 7 A)) =ₒ zero →ₒ
          (flevelT A (stγ st) =ₒ lit 1 ∨ₒ
           (flevelT A (stγ st) =ₒ lit 2 ∧ₒ isLargeT A (stγ st) =ₒ zero)) →ₒ
            BaseTyOK Δ (fst (div 7 A)) st ∧ₒ
            BaseTyOK (S (pair (domT (fst (div 7 A)) st) Δ)) (snd (div 7 A)) (extSt (fst (div 7 A)) st) ∧ₒ
            (flevelT (fst (div 7 A)) (stγ st) =ₒ lit 1 ∨ₒ flevelT (fst (div 7 A)) (stγ st) =ₒ lit 2) ∧ₒ
            .app (.app (.app f (fst (div 7 A))) Δ) st ∧ₒ
            .app (.app (.app f (snd (div 7 A))) (S (pair (domT (fst (div 7 A)) st) Δ))) (extSt (fst (div 7 A)) st)) := by
  simp only [smallTyBody, imp_inst, conj_inst, disj_inst, EqN_inst, mod_inst', div_inst', fst_inst', snd_inst',
    lit_inst, zero_inst, NoLargeSortT_inst, flevelT_inst, stγ_inst, isLargeT_inst, BaseTyOK_inst,
    S_inst_nr, pair_inst_nr, domT_inst, extSt_inst,
    VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
    VExpr.liftN_zero, inst_lift, inst_inst_liftN2, inst_inst_liftN3]

private theorem beta_srecProp3 {Γ' : List VExpr} {f A Δ st : VExpr}
    (hf : env.HasType Γ' f rel3Ty) (hA : Tm env Γ' A) (hΔ : Tm env Γ' Δ) (hst : Tm env Γ' st) :
    Thm env Γ' (.app (.app (.app (.app smallTyStep f) A) Δ) st ↔ₒ
      ((((smallTyBody.inst f 3).inst A 2).inst Δ 1).inst st 0)) := by
  have hb := smallTyBody_ty (env := env) (Γ := Γ')
  have h1 := IsDefEq.beta (.lam Obj.natT (.lam Obj.natT (.lam Obj.natT hb))) hf
  simp only [VExpr.inst, nat_inst] at h1
  have hb1 : env.HasType (nat :: nat :: nat :: Γ') (smallTyBody.inst f 3) (.sort .zero) := by
    have := HasType.instN (.succ (.succ (.succ .zero))) hb hf
    simpa only [VExpr.inst, nat_inst] using this
  have h2 := (IsDefEq.appDF h1 hA).trans (IsDefEq.beta (.lam Obj.natT (.lam Obj.natT hb1)) hA)
  simp only [VExpr.inst, nat_inst] at h2
  have hb2 : env.HasType (nat :: nat :: Γ') ((smallTyBody.inst f 3).inst A 2) (.sort .zero) := by
    have := HasType.instN (.succ (.succ .zero)) hb1 hA
    simpa only [VExpr.inst, nat_inst] using this
  have h3 := (IsDefEq.appDF h2 hΔ).trans (IsDefEq.beta (.lam Obj.natT hb2) hΔ)
  simp only [VExpr.inst, nat_inst] at h3
  have hb3 : env.HasType (nat :: Γ') (((smallTyBody.inst f 3).inst A 2).inst Δ 1) (.sort .zero) := by
    have := HasType.instN (.succ .zero) hb2 hΔ
    simpa only [VExpr.inst, nat_inst] using this
  have h4 := (IsDefEq.appDF h3 hst).trans (IsDefEq.beta hb3 hst)
  have hty1 : env.HasType Γ' (.app (.app (.app (.app smallTyStep f) A) Δ) st) (.sort .zero) := by
    have a0 := HasType.app (.lam rel3Ty_ty (.lam Obj.natT (.lam Obj.natT (.lam Obj.natT hb)))) hf
    simp only [VExpr.inst, nat_inst] at a0
    have a1 := HasType.app a0 hA; simp only [VExpr.inst, nat_inst] at a1
    have a2 := HasType.app a1 hΔ; simp only [VExpr.inst, nat_inst] at a2
    exact HasType.app a2 hst
  have hty2 : env.HasType Γ' ((((smallTyBody.inst f 3).inst A 2).inst Δ 1).inst st 0) (.sort .zero) :=
    HasType.instN .zero hb3 hst
  exact Thm.iffI hty1 hty2
    (Thm.introH hty1 fun hh => by obtain ⟨t, ht⟩ := hh; exact ⟨t, .defeqDF h4.weak ht⟩)
    (Thm.introH hty2 fun hh => by obtain ⟨t, ht⟩ := hh; exact ⟨t, .defeqDF h4.symm.weak ht⟩)

private theorem iff_conj {P1 P2 Q1 Q2 : VExpr}
    (hP1 : env.HasType Γ P1 (.sort .zero)) (hP2 : env.HasType Γ P2 (.sort .zero))
    (hQ1 : env.HasType Γ Q1 (.sort .zero)) (hQ2 : env.HasType Γ Q2 (.sort .zero))
    (h1 : Thm env Γ (P1 ↔ₒ P2)) (h2 : Thm env Γ (Q1 ↔ₒ Q2)) :
    Thm env Γ ((P1 ∧ₒ Q1) ↔ₒ (P2 ∧ₒ Q2)) := by
  refine Thm.iffI (conjTy hP1 hQ1) (conjTy hP2 hQ2) ?_ ?_
  · refine Thm.introH (conjTy hP1 hQ1) fun h => ?_
    onorm_c at h ⊢; olift_c h1; olift_c h2
    let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) h
    have hP1w : env.HasType Γ1 P1.lift (.sort .zero) := by simpa only [VExpr.lift, VExpr.liftN] using hP1.weak
    have hP2w : env.HasType Γ1 P2.lift (.sort .zero) := by simpa only [VExpr.lift, VExpr.liftN] using hP2.weak
    have hQ1w : env.HasType Γ1 Q1.lift (.sort .zero) := by simpa only [VExpr.lift, VExpr.liftN] using hQ1.weak
    have hQ2w : env.HasType Γ1 Q2.lift (.sort .zero) := by simpa only [VExpr.lift, VExpr.liftN] using hQ2.weak
    exact Thm.conjI hP2w hQ2w
      ((Thm.iffE1 hP1w hP2w h1).mp (Thm.conjE1 hP1w hQ1w h))
      ((Thm.iffE1 hQ1w hQ2w h2).mp (Thm.conjE2 hP1w hQ1w h))
  · refine Thm.introH (conjTy hP2 hQ2) fun h => ?_
    onorm_c at h ⊢; olift_c h1; olift_c h2
    let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) h
    have hP1w : env.HasType Γ1 P1.lift (.sort .zero) := by simpa only [VExpr.lift, VExpr.liftN] using hP1.weak
    have hP2w : env.HasType Γ1 P2.lift (.sort .zero) := by simpa only [VExpr.lift, VExpr.liftN] using hP2.weak
    have hQ1w : env.HasType Γ1 Q1.lift (.sort .zero) := by simpa only [VExpr.lift, VExpr.liftN] using hQ1.weak
    have hQ2w : env.HasType Γ1 Q2.lift (.sort .zero) := by simpa only [VExpr.lift, VExpr.liftN] using hQ2.weak
    exact Thm.conjI hP1w hQ1w
      ((Thm.iffE2 hP1w hP2w h1).mp (Thm.conjE1 hP2w hQ2w h))
      ((Thm.iffE2 hQ1w hQ2w h2).mp (Thm.conjE2 hP2w hQ2w h))

private theorem iff_imp {P1 P2 Q1 Q2 : VExpr}
    (hP1 : env.HasType Γ P1 (.sort .zero)) (hP2 : env.HasType Γ P2 (.sort .zero))
    (hQ1 : env.HasType Γ Q1 (.sort .zero)) (hQ2 : env.HasType Γ Q2 (.sort .zero))
    (h1 : Thm env Γ (P1 ↔ₒ P2)) (h2 : Thm env Γ (Q1 ↔ₒ Q2)) :
    Thm env Γ ((P1 →ₒ Q1) ↔ₒ (P2 →ₒ Q2)) := by
  refine Thm.iffI (impTy hP1 hQ1) (impTy hP2 hQ2) ?_ ?_
  · refine Thm.introH (impTy hP1 hQ1) fun hf => ?_
    onorm_c at hf ⊢
    refine Thm.introH (by simpa only [VExpr.lift, VExpr.liftN] using hP2.weak) fun hp2 => ?_
    onorm_c at hp2 ⊢; olift_c hf; olift_c h1; olift_c h1; olift_c h2; olift_c h2
    let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hp2
    have hP1w : env.HasType Γ2 P1.lift.lift (.sort .zero) := by simpa only [VExpr.lift, VExpr.liftN] using hP1.weak.weak
    have hP2w : env.HasType Γ2 P2.lift.lift (.sort .zero) := by simpa only [VExpr.lift, VExpr.liftN] using hP2.weak.weak
    have hQ1w : env.HasType Γ2 Q1.lift.lift (.sort .zero) := by simpa only [VExpr.lift, VExpr.liftN] using hQ1.weak.weak
    have hQ2w : env.HasType Γ2 Q2.lift.lift (.sort .zero) := by simpa only [VExpr.lift, VExpr.liftN] using hQ2.weak.weak
    exact (Thm.iffE1 hQ1w hQ2w h2).mp (hf.mp ((Thm.iffE2 hP1w hP2w h1).mp hp2))
  · refine Thm.introH (impTy hP2 hQ2) fun hf => ?_
    onorm_c at hf ⊢
    refine Thm.introH (by simpa only [VExpr.lift, VExpr.liftN] using hP1.weak) fun hp1 => ?_
    onorm_c at hp1 ⊢; olift_c hf; olift_c h1; olift_c h1; olift_c h2; olift_c h2
    let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hp1
    have hP1w : env.HasType Γ2 P1.lift.lift (.sort .zero) := by simpa only [VExpr.lift, VExpr.liftN] using hP1.weak.weak
    have hP2w : env.HasType Γ2 P2.lift.lift (.sort .zero) := by simpa only [VExpr.lift, VExpr.liftN] using hP2.weak.weak
    have hQ1w : env.HasType Γ2 Q1.lift.lift (.sort .zero) := by simpa only [VExpr.lift, VExpr.liftN] using hQ1.weak.weak
    have hQ2w : env.HasType Γ2 Q2.lift.lift (.sort .zero) := by simpa only [VExpr.lift, VExpr.liftN] using hQ2.weak.weak
    exact (Thm.iffE2 hQ1w hQ2w h2).mp (hf.mp ((Thm.iffE1 hP1w hP2w h1).mp hp1))

private theorem iffE1' {P Q : VExpr} (h : Thm env Γ (P ↔ₒ Q))
    (hP : env.HasType Γ P (.sort .zero) := by otype) (hQ : env.HasType Γ Q (.sort .zero) := by otype) :
    Thm env Γ (P →ₒ Q) := Thm.iffE1 hP hQ h

private theorem iffE2' {P Q : VExpr} (h : Thm env Γ (P ↔ₒ Q))
    (hP : env.HasType Γ P (.sort .zero) := by otype) (hQ : env.HasType Γ Q (.sort .zero) := by otype) :
    Thm env Γ (Q →ₒ P) := Thm.iffE2 hP hQ h

theorem SmallTyOK_unfold {A Δ st : VExpr} (hA : Tm env Γ A) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st) :
    Thm env Γ (SmallTyOK A Δ st ↔ₒ
      (mod 7 A =ₒ lit 5 →ₒ
        NoLargeSortT (fst (div 7 A)) =ₒ zero →ₒ
          (flevelT A (stγ st) =ₒ lit 1 ∨ₒ
           (flevelT A (stγ st) =ₒ lit 2 ∧ₒ isLargeT A (stγ st) =ₒ zero)) →ₒ
            BaseTyOK Δ (fst (div 7 A)) st ∧ₒ
            BaseTyOK (S (pair (domT (fst (div 7 A)) st) Δ)) (snd (div 7 A)) (extSt (fst (div 7 A)) st) ∧ₒ
            (flevelT (fst (div 7 A)) (stγ st) =ₒ lit 1 ∨ₒ flevelT (fst (div 7 A)) (stγ st) =ₒ lit 2) ∧ₒ
            SmallTyOK (fst (div 7 A)) Δ st ∧ₒ
            SmallTyOK (snd (div 7 A)) (S (pair (domT (fst (div 7 A)) st) Δ)) (extSt (fst (div 7 A)) st))) := by
  have hty_step_app : ∀ {Γ' f A' Δ' st'}, env.HasType Γ' f rel3Ty → Tm env Γ' A' → Tm env Γ' Δ' → Tm env Γ' st' →
      env.HasType Γ' (.app (.app (.app (.app smallTyStep f) A') Δ') st') (.sort .zero) := fun {Γ' f A' Δ' st'} hf hA' hΔ' hst' => by
    have a0 := HasType.app ((smallTyStep_ty (env := env)).weak0 (Γ := Γ')) hf
    rw [inert_rel3Ty.inst] at a0
    have a1 := HasType.app a0 hA'; rw [inert_rel2Ty.inst] at a1
    have a2 := HasType.app a1 hΔ'; simp only [VExpr.inst, nat_inst] at a2
    exact HasType.app a2 hst'
  have hty_body : ∀ {Γ' f A' Δ' st'}, env.HasType Γ' f rel3Ty → Tm env Γ' A' → Tm env Γ' Δ' → Tm env Γ' st' →
      env.HasType Γ' (mod 7 A' =ₒ lit 5 →ₒ NoLargeSortT (fst (div 7 A')) =ₒ zero →ₒ
        (flevelT A' (stγ st') =ₒ lit 1 ∨ₒ (flevelT A' (stγ st') =ₒ lit 2 ∧ₒ isLargeT A' (stγ st') =ₒ zero)) →ₒ
          BaseTyOK Δ' (fst (div 7 A')) st' ∧ₒ
          BaseTyOK (S (pair (domT (fst (div 7 A')) st') Δ')) (snd (div 7 A')) (extSt (fst (div 7 A')) st') ∧ₒ
          (flevelT (fst (div 7 A')) (stγ st') =ₒ lit 1 ∨ₒ flevelT (fst (div 7 A')) (stγ st') =ₒ lit 2) ∧ₒ
          .app (.app (.app f (fst (div 7 A'))) Δ') st' ∧ₒ
          .app (.app (.app f (snd (div 7 A'))) (S (pair (domT (fst (div 7 A')) st') Δ'))) (extSt (fst (div 7 A')) st')) (.sort .zero) := fun {Γ' f A' Δ' st'} hf hA' hΔ' hst' => by
    exact impTy (by otype) (impTy (by otype) (impTy (by otype)
      (conjTy (by otype) (conjTy (by otype) (conjTy (by otype) (conjTy (app3_rel_ty hf (by otype) hΔ' hst') (app3_rel_ty hf (by otype) (by otype) (by otype))))))))
  have hext : ∀ {Γ' : List VExpr} {f g A Δ st : VExpr},
      env.HasType Γ' f rel3Ty → env.HasType Γ' g rel3Ty → Tm env Γ' A → Tm env Γ' Δ → Tm env Γ' st →
      Thm env Γ' (∀ₒ e', e' <ₒ A.lift →ₒ ∀ₒ a', ∀ₒ b',
        .app (.app (.app f.lift.lift.lift e') a') b' ↔ₒ .app (.app (.app g.lift.lift.lift e') a') b') →
      Thm env Γ' (.app (.app (.app (.app smallTyStep f) A) Δ) st ↔ₒ .app (.app (.app (.app smallTyStep g) A) Δ) st) := by
    intro Γ' f g A Δ st hf hg hA hΔ hst hagree
    have bf := beta_srecProp3 hf hA hΔ hst; rw [smallTyBody_inst_red] at bf
    have bg := beta_srecProp3 hg hA hΔ hst; rw [smallTyBody_inst_red] at bg
    have hdir : ∀ {f1 g1 : VExpr},
        env.HasType Γ' f1 rel3Ty → env.HasType Γ' g1 rel3Ty →
        Thm env Γ' (∀ₒ e', e' <ₒ A.lift →ₒ ∀ₒ a', ∀ₒ b',
          .app (.app (.app f1.lift.lift.lift e') a') b' →ₒ .app (.app (.app g1.lift.lift.lift e') a') b') →
        Thm env Γ' (
          (mod 7 A =ₒ lit 5 →ₒ NoLargeSortT (fst (div 7 A)) =ₒ zero →ₒ
            (flevelT A (stγ st) =ₒ lit 1 ∨ₒ (flevelT A (stγ st) =ₒ lit 2 ∧ₒ isLargeT A (stγ st) =ₒ zero)) →ₒ
              BaseTyOK Δ (fst (div 7 A)) st ∧ₒ
              BaseTyOK (S (pair (domT (fst (div 7 A)) st) Δ)) (snd (div 7 A)) (extSt (fst (div 7 A)) st) ∧ₒ
              (flevelT (fst (div 7 A)) (stγ st) =ₒ lit 1 ∨ₒ flevelT (fst (div 7 A)) (stγ st) =ₒ lit 2) ∧ₒ
              .app (.app (.app f1 (fst (div 7 A))) Δ) st ∧ₒ
              .app (.app (.app f1 (snd (div 7 A))) (S (pair (domT (fst (div 7 A)) st) Δ))) (extSt (fst (div 7 A)) st)) →ₒ
          (mod 7 A =ₒ lit 5 →ₒ NoLargeSortT (fst (div 7 A)) =ₒ zero →ₒ
            (flevelT A (stγ st) =ₒ lit 1 ∨ₒ (flevelT A (stγ st) =ₒ lit 2 ∧ₒ isLargeT A (stγ st) =ₒ zero)) →ₒ
              BaseTyOK Δ (fst (div 7 A)) st ∧ₒ
              BaseTyOK (S (pair (domT (fst (div 7 A)) st) Δ)) (snd (div 7 A)) (extSt (fst (div 7 A)) st) ∧ₒ
              (flevelT (fst (div 7 A)) (stγ st) =ₒ lit 1 ∨ₒ flevelT (fst (div 7 A)) (stγ st) =ₒ lit 2) ∧ₒ
              .app (.app (.app g1 (fst (div 7 A))) Δ) st ∧ₒ
              .app (.app (.app g1 (snd (div 7 A))) (S (pair (domT (fst (div 7 A)) st) Δ))) (extSt (fst (div 7 A)) st))) := by
      intro f1 g1 hf1 hg1 himp
      have hrc1 : ∀ {Γ''} {h1 : VExpr} {a b c : VExpr}, env.HasType Γ'' h1 rel3Ty → Tm env Γ'' a → Tm env Γ'' b → Tm env Γ'' c →
          env.HasType Γ'' (.app (.app (.app h1 a) b) c) (.sort .zero) := fun hh ha hb hc => by
        have t1 := HasType.app hh ha; rw [inert_rel2Ty.inst] at t1
        have t2 := HasType.app t1 hb; simp only [VExpr.inst, nat_inst] at t2
        exact HasType.app t2 hc
      refine Thm.introH (hty_body hf1 hA hΔ hst) fun hp => ?_
      onorm_c at hp ⊢
      refine Thm.introH (by otype) fun hm5 => ?_; onorm_c at hm5 ⊢
      refine Thm.introH (by otype) fun hns => ?_; onorm_c at hns ⊢
      refine Thm.introH (by otype) fun hfl => ?_; onorm_c at hfl ⊢
      olift_c hp; olift_c hp; olift_c hp; olift_c hm5; olift_c hm5; olift_c hns
      olift_c himp; olift_c himp; olift_c himp; olift_c himp
      let Γ4 := (fun {Γ} (_ : Thm env Γ _) => Γ) hfl
      have hf1' : env.HasType Γ4 f1.lift.lift.lift.lift rel3Ty := by
        unfold VExpr.lift; simpa only [inert_rel3Ty.liftN] using (((hf1.weak).weak).weak).weak
      have hg1' : env.HasType Γ4 g1.lift.lift.lift.lift rel3Ty := by
        unfold VExpr.lift; simpa only [inert_rel3Ty.liftN] using (((hg1.weak).weak).weak).weak
      dsimp only [Γ4] at hf1' hg1'
      have hres := ((hp.mp hm5).mp hns).mp hfl
      have h1 := Thm.conjE1 (by otype) (conjTy (by otype) (conjTy (by otype) (conjTy (hrc1 hf1' (by otype) (by otype) (by otype)) (hrc1 hf1' (by otype) (by otype) (by otype))))) hres
      have hr1 := Thm.conjE2 (by otype) (conjTy (by otype) (conjTy (by otype) (conjTy (hrc1 hf1' (by otype) (by otype) (by otype)) (hrc1 hf1' (by otype) (by otype) (by otype))))) hres
      have h2 := Thm.conjE1 (by otype) (conjTy (by otype) (conjTy (hrc1 hf1' (by otype) (by otype) (by otype)) (hrc1 hf1' (by otype) (by otype) (by otype)))) hr1
      have hr1b := Thm.conjE2 (by otype) (conjTy (by otype) (conjTy (hrc1 hf1' (by otype) (by otype) (by otype)) (hrc1 hf1' (by otype) (by otype) (by otype)))) hr1
      have h2b := Thm.conjE1 (by otype) (conjTy (hrc1 hf1' (by otype) (by otype) (by otype)) (hrc1 hf1' (by otype) (by otype) (by otype))) hr1b
      have hr2 := Thm.conjE2 (by otype) (conjTy (hrc1 hf1' (by otype) (by otype) (by otype)) (hrc1 hf1' (by otype) (by otype) (by otype))) hr1b
      have h3 := Thm.conjE1 (hrc1 hf1' (by otype) (by otype) (by otype)) (hrc1 hf1' (by otype) (by otype) (by otype)) hr2
      have h4 := Thm.conjE2 (hrc1 hf1' (by otype) (by otype) (by otype)) (hrc1 hf1' (by otype) (by otype) (by otype)) hr2
      have hltD := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) (tag7_sub_lt (by decide) (by decide) (by otype) hm5)
      have hltB := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (tag7_sub_lt (by decide) (by decide) (by otype) hm5)
      have sD0 := Thm.allE himp (by otype : Tm env _ (fst (div 7 A.lift.lift.lift.lift))); onorm_c at sD0
      have sD := Thm.allE (Thm.allE (sD0.mp hltD) (by otype : Tm env _ Δ.lift.lift.lift.lift)) (by otype : Tm env _ st.lift.lift.lift.lift); onorm_c at sD
      have sB0 := Thm.allE himp (by otype : Tm env _ (snd (div 7 A.lift.lift.lift.lift))); onorm_c at sB0
      have sB := Thm.allE (Thm.allE (sB0.mp hltB) (by otype : Tm env _ (S (pair (domT (fst (div 7 A.lift.lift.lift.lift)) st.lift.lift.lift.lift) Δ.lift.lift.lift.lift)))) (by otype : Tm env _ (extSt (fst (div 7 A.lift.lift.lift.lift)) st.lift.lift.lift.lift)); onorm_c at sB
      exact Thm.conjI (by otype) (conjTy (by otype) (conjTy (by otype) (conjTy (hrc1 hg1' (by otype) (by otype) (by otype)) (hrc1 hg1' (by otype) (by otype) (by otype))))) h1
        (Thm.conjI (by otype) (conjTy (by otype) (conjTy (hrc1 hg1' (by otype) (by otype) (by otype)) (hrc1 hg1' (by otype) (by otype) (by otype)))) h2
          (Thm.conjI (by otype) (conjTy (hrc1 hg1' (by otype) (by otype) (by otype)) (hrc1 hg1' (by otype) (by otype) (by otype))) h2b
            (Thm.conjI (hrc1 hg1' (by otype) (by otype) (by otype)) (hrc1 hg1' (by otype) (by otype) (by otype)) (sD.mp h3) (sB.mp h4))))
    have hfg : Thm env Γ' (∀ₒ e', e' <ₒ A.lift →ₒ ∀ₒ a', ∀ₒ b',
        .app (.app (.app f.lift.lift.lift e') a') b' →ₒ .app (.app (.app g.lift.lift.lift e') a') b') := by
      refine Thm.allI (Thm.introH (by otype) fun hlt => Thm.allI (Thm.allI ?_))
      onorm_c at hlt ⊢
      olift_c hagree; olift_c hagree; olift_c hagree; olift_c hagree; olift_c hlt; olift_c hlt
      let Γ4 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlt
      have s0 := Thm.allE hagree (by otype : Tm env Γ4 (.bvar 3)); onorm_c at s0
      have s := Thm.allE (Thm.allE (s0.mp hlt) (by otype : Tm env Γ4 (.bvar 1))) (by otype : Tm env Γ4 (.bvar 0)); onorm_c at s
      have hf4 : env.HasType Γ4 f.lift.lift.lift.lift rel3Ty := by unfold VExpr.lift; simpa only [inert_rel3Ty.liftN] using (((hf.weak).weak).weak).weak
      have hg4 : env.HasType Γ4 g.lift.lift.lift.lift rel3Ty := by unfold VExpr.lift; simpa only [inert_rel3Ty.liftN] using (((hg.weak).weak).weak).weak
      exact Thm.iffE1 (app3_rel_ty hf4 (by otype) (by otype) (by otype)) (app3_rel_ty hg4 (by otype) (by otype) (by otype)) s
    have hgf : Thm env Γ' (∀ₒ e', e' <ₒ A.lift →ₒ ∀ₒ a', ∀ₒ b',
        .app (.app (.app g.lift.lift.lift e') a') b' →ₒ .app (.app (.app f.lift.lift.lift e') a') b') := by
      refine Thm.allI (Thm.introH (by otype) fun hlt => Thm.allI (Thm.allI ?_))
      onorm_c at hlt ⊢
      olift_c hagree; olift_c hagree; olift_c hagree; olift_c hagree; olift_c hlt; olift_c hlt
      let Γ4 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlt
      have s0 := Thm.allE hagree (by otype : Tm env Γ4 (.bvar 3)); onorm_c at s0
      have s := Thm.allE (Thm.allE (s0.mp hlt) (by otype : Tm env Γ4 (.bvar 1))) (by otype : Tm env Γ4 (.bvar 0)); onorm_c at s
      have hf4 : env.HasType Γ4 f.lift.lift.lift.lift rel3Ty := by unfold VExpr.lift; simpa only [inert_rel3Ty.liftN] using (((hf.weak).weak).weak).weak
      have hg4 : env.HasType Γ4 g.lift.lift.lift.lift rel3Ty := by unfold VExpr.lift; simpa only [inert_rel3Ty.liftN] using (((hg.weak).weak).weak).weak
      exact Thm.iffE2 (app3_rel_ty hf4 (by otype) (by otype) (by otype)) (app3_rel_ty hg4 (by otype) (by otype) (by otype)) s
    have hmid := Thm.iffI (hty_body hf hA hΔ hst) (hty_body hg hA hΔ hst) (hdir hf hg hfg) (hdir hg hf hgf)
    exact iff_trans (hty_step_app hf hA hΔ hst) (hty_body hf hA hΔ hst) (hty_step_app hg hA hΔ hst) bf
      (iff_trans (hty_body hf hA hΔ hst) (hty_body hg hA hΔ hst) (hty_step_app hg hA hΔ hst) hmid
        (iff_symm (hty_step_app hg hA hΔ hst) (hty_body hg hA hΔ hst) bg))
  have hu := srecProp_unfold inert_smallTyStep smallTyStep_ty hext hA hΔ hst
  have hb := beta_srecProp3 (srecPropLam_ty smallTyStep_ty) hA hΔ hst
  rw [smallTyBody_inst_red] at hb
  have hlam : ∀ {a b c : VExpr}, Tm env Γ a → Tm env Γ b → Tm env Γ c →
      Thm env Γ (.app (.app (.app (srecPropLam smallTyStep) a) b) c ↔ₒ SmallTyOK a b c) := fun {a b c} ha hb' hc => by
    have h1 := IsDefEq.beta (.lam Obj.natT (.lam Obj.natT (SmallTyOKTy (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero)) (.bvar .zero)))) ha
    simp only [VExpr.inst, nat_inst, SmallTyOK_inst, instVar, Nat.lt_irrefl, Nat.lt_succ_self,
      Nat.zero_lt_succ, ite_true, ite_false] at h1
    have ha2 : Tm env (nat :: nat :: Γ) (a.liftN 2 0) := by
      simpa only [VExpr.lift, VExpr.liftN_liftN] using weakNat (B := nat) (weakNat (B := nat) ha)
    have h2 := (IsDefEq.appDF h1 hb').trans (IsDefEq.beta (.lam Obj.natT (SmallTyOKTy ha2 (.bvar (.succ .zero)) (.bvar .zero))) hb')
    simp only [VExpr.inst, nat_inst, SmallTyOK_inst, instVar,
      inst_liftN_hi_eq_s a b 1 0 1 (Nat.zero_le _) (by omega),
      Nat.lt_irrefl, Nat.zero_lt_succ, ite_true, ite_false] at h2
    have h3 := (IsDefEq.appDF h2 hc).trans (IsDefEq.beta (SmallTyOKTy (weakNat ha) (weakNat hb') (.bvar .zero)) hc)
    have hinst_a : (a.liftN 1 0).inst c 0 = a := inst_lift (e1 := a) (e2 := c)
    have hinst_b : (b.liftN (0 + 1) 0).inst c 0 = b := by simpa only [Nat.zero_add] using inst_lift (e1 := b) (e2 := c)
    simp only [VExpr.inst, SmallTyOK_inst, instVar, hinst_a, hinst_b, Nat.lt_irrefl, ite_true, ite_false, VExpr.liftN_zero] at h3
    have htyL := app3_rel_ty (srecPropLam_ty (env := env) smallTyStep_ty) ha hb' hc
    exact Thm.iffI htyL (SmallTyOKTy ha hb' hc)
      (Thm.introH htyL fun hh => by obtain ⟨t, ht⟩ := hh; exact ⟨t, .defeqDF h3.weak ht⟩)
      (Thm.introH (SmallTyOKTy ha hb' hc) fun hh => by obtain ⟨t, ht⟩ := hh; exact ⟨t, .defeqDF h3.symm.weak ht⟩)
  have hdD := hlam (by otype : Tm env Γ (fst (div 7 A))) hΔ hst
  have hdB := hlam (by otype : Tm env Γ (snd (div 7 A)))
    (by otype : Tm env Γ (S (pair (domT (fst (div 7 A)) st) Δ))) (by otype : Tm env Γ (extSt (fst (div 7 A)) st))
  have hfold : Thm env Γ (
      (mod 7 A =ₒ lit 5 →ₒ NoLargeSortT (fst (div 7 A)) =ₒ zero →ₒ
        (flevelT A (stγ st) =ₒ lit 1 ∨ₒ (flevelT A (stγ st) =ₒ lit 2 ∧ₒ isLargeT A (stγ st) =ₒ zero)) →ₒ
          BaseTyOK Δ (fst (div 7 A)) st ∧ₒ
          BaseTyOK (S (pair (domT (fst (div 7 A)) st) Δ)) (snd (div 7 A)) (extSt (fst (div 7 A)) st) ∧ₒ
          (flevelT (fst (div 7 A)) (stγ st) =ₒ lit 1 ∨ₒ flevelT (fst (div 7 A)) (stγ st) =ₒ lit 2) ∧ₒ
          .app (.app (.app (srecPropLam smallTyStep) (fst (div 7 A))) Δ) st ∧ₒ
          .app (.app (.app (srecPropLam smallTyStep) (snd (div 7 A))) (S (pair (domT (fst (div 7 A)) st) Δ))) (extSt (fst (div 7 A)) st)) ↔ₒ
      (mod 7 A =ₒ lit 5 →ₒ NoLargeSortT (fst (div 7 A)) =ₒ zero →ₒ
        (flevelT A (stγ st) =ₒ lit 1 ∨ₒ (flevelT A (stγ st) =ₒ lit 2 ∧ₒ isLargeT A (stγ st) =ₒ zero)) →ₒ
          BaseTyOK Δ (fst (div 7 A)) st ∧ₒ
          BaseTyOK (S (pair (domT (fst (div 7 A)) st) Δ)) (snd (div 7 A)) (extSt (fst (div 7 A)) st) ∧ₒ
          (flevelT (fst (div 7 A)) (stγ st) =ₒ lit 1 ∨ₒ flevelT (fst (div 7 A)) (stγ st) =ₒ lit 2) ∧ₒ
          SmallTyOK (fst (div 7 A)) Δ st ∧ₒ
          SmallTyOK (snd (div 7 A)) (S (pair (domT (fst (div 7 A)) st) Δ)) (extSt (fst (div 7 A)) st))) := by
    have htyLamD := app3_rel_ty (srecPropLam_ty (env := env) smallTyStep_ty) (by otype : Tm env Γ (fst (div 7 A))) hΔ hst
    have htyLamB := app3_rel_ty (srecPropLam_ty (env := env) smallTyStep_ty) (by otype : Tm env Γ (snd (div 7 A)))
      (by otype : Tm env Γ (S (pair (domT (fst (div 7 A)) st) Δ))) (by otype : Tm env Γ (extSt (fst (div 7 A)) st))
    have htySmD := SmallTyOKTy (by otype : Tm env Γ (fst (div 7 A))) hΔ hst
    have htySmB := SmallTyOKTy (by otype : Tm env Γ (snd (div 7 A)))
      (by otype : Tm env Γ (S (pair (domT (fst (div 7 A)) st) Δ))) (by otype : Tm env Γ (extSt (fst (div 7 A)) st))
    have htyB1 : env.HasType Γ (BaseTyOK Δ (fst (div 7 A)) st) (.sort .zero) := by otype
    have htyB2 : env.HasType Γ (BaseTyOK (S (pair (domT (fst (div 7 A)) st) Δ)) (snd (div 7 A)) (extSt (fst (div 7 A)) st)) (.sort .zero) := by otype
    have htyF12 : env.HasType Γ (flevelT (fst (div 7 A)) (stγ st) =ₒ lit 1 ∨ₒ flevelT (fst (div 7 A)) (stγ st) =ₒ lit 2) (.sort .zero) := by otype
    have htyM5 : env.HasType Γ (mod 7 A =ₒ lit 5) (.sort .zero) := by otype
    have htyNS : env.HasType Γ (NoLargeSortT (fst (div 7 A)) =ₒ zero) (.sort .zero) := by otype
    have htyFL : env.HasType Γ (flevelT A (stγ st) =ₒ lit 1 ∨ₒ (flevelT A (stγ st) =ₒ lit 2 ∧ₒ isLargeT A (stγ st) =ₒ zero)) (.sort .zero) := by otype
    have hconj := iff_conj htyLamD htySmD htyLamB htySmB hdD hdB
    have hconj1b := iff_conj htyF12 htyF12 (conjTy htyLamD htyLamB) (conjTy htySmD htySmB) (iff_refl htyF12) hconj
    have hconj2 := iff_conj htyB2 htyB2 (conjTy htyF12 (conjTy htyLamD htyLamB)) (conjTy htyF12 (conjTy htySmD htySmB)) (iff_refl htyB2) hconj1b
    have hconj3 := iff_conj htyB1 htyB1 (conjTy htyB2 (conjTy htyF12 (conjTy htyLamD htyLamB))) (conjTy htyB2 (conjTy htyF12 (conjTy htySmD htySmB))) (iff_refl htyB1) hconj2
    exact iff_imp htyM5 htyM5
      (impTy htyNS (impTy htyFL (conjTy htyB1 (conjTy htyB2 (conjTy htyF12 (conjTy htyLamD htyLamB))))))
      (impTy htyNS (impTy htyFL (conjTy htyB1 (conjTy htyB2 (conjTy htyF12 (conjTy htySmD htySmB)))))) (iff_refl htyM5)
      (iff_imp htyNS htyNS
        (impTy htyFL (conjTy htyB1 (conjTy htyB2 (conjTy htyF12 (conjTy htyLamD htyLamB)))))
        (impTy htyFL (conjTy htyB1 (conjTy htyB2 (conjTy htyF12 (conjTy htySmD htySmB))))) (iff_refl htyNS)
        (iff_imp htyFL htyFL
          (conjTy htyB1 (conjTy htyB2 (conjTy htyF12 (conjTy htyLamD htyLamB))))
          (conjTy htyB1 (conjTy htyB2 (conjTy htyF12 (conjTy htySmD htySmB)))) (iff_refl htyFL) hconj3))
  exact iff_trans (SmallTyOKTy hA hΔ hst) (hty_step_app (srecPropLam_ty smallTyStep_ty) hA hΔ hst) (by otype) hu
    (iff_trans (hty_step_app (srecPropLam_ty smallTyStep_ty) hA hΔ hst) (hty_body (srecPropLam_ty smallTyStep_ty) hA hΔ hst) (by otype) hb hfold)

attribute [local irreducible] BaseTyOK SmallTyOK

theorem SmallTyOK_pi {D B Δ st : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st) :
    Thm env Γ (SmallTyOK (piE D B) Δ st ↔ₒ
      (NoLargeSortT D =ₒ zero →ₒ
        (flevelT (piE D B) (stγ st) =ₒ lit 1 ∨ₒ
         (flevelT (piE D B) (stγ st) =ₒ lit 2 ∧ₒ isLargeT (piE D B) (stγ st) =ₒ zero)) →ₒ
          BaseTyOK Δ D st ∧ₒ
          BaseTyOK (S (pair (domT D st) Δ)) B (extSt D st) ∧ₒ
          (flevelT D (stγ st) =ₒ lit 1 ∨ₒ flevelT D (stγ st) =ₒ lit 2) ∧ₒ
          SmallTyOK D Δ st ∧ₒ
          SmallTyOK B (S (pair (domT D st) Δ)) (extSt D st))) := by
  have hu := SmallTyOK_unfold (piETy hD hB) hΔ hst
  have hm5 : Thm env Γ (mod 7 (piE D B) =ₒ lit 5) := by
    unfold piE; exact mod_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide))
  orw_ [fst_div7_pi hD hB, snd_div7_pi hD hB] at hu
  refine Thm.iffI (SmallTyOKTy (piETy hD hB) hΔ hst) (by otype) ?_ ?_
  · ointro_c h; olift_c hu; olift_c hm5
    exact ((iffE1' hu).mp h).mp hm5
  · ointro_c h; olift_c hu
    exact (iffE2' hu).mp (by ointro_c _h; olift_c h; exact h)

theorem SmallTyOK_pi_mp {D B Δ st : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st)
    (h : Thm env Γ (SmallTyOK (piE D B) Δ st)) :
    Thm env Γ
      (NoLargeSortT D =ₒ zero →ₒ
        (flevelT (piE D B) (stγ st) =ₒ lit 1 ∨ₒ
         (flevelT (piE D B) (stγ st) =ₒ lit 2 ∧ₒ isLargeT (piE D B) (stγ st) =ₒ zero)) →ₒ
          BaseTyOK Δ D st ∧ₒ
          BaseTyOK (S (pair (domT D st) Δ)) B (extSt D st) ∧ₒ
          (flevelT D (stγ st) =ₒ lit 1 ∨ₒ flevelT D (stγ st) =ₒ lit 2) ∧ₒ
          SmallTyOK D Δ st ∧ₒ
          SmallTyOK B (S (pair (domT D st) Δ)) (extSt D st)) :=
  (Thm.iffE1 (SmallTyOKTy (piETy hD hB) hΔ hst) (by otype) (SmallTyOK_pi hD hB hΔ hst)).mp h

theorem SmallTyOK_pi_mpr {D B Δ st : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st)
    (h : Thm env Γ
      (NoLargeSortT D =ₒ zero →ₒ
        (flevelT (piE D B) (stγ st) =ₒ lit 1 ∨ₒ
         (flevelT (piE D B) (stγ st) =ₒ lit 2 ∧ₒ isLargeT (piE D B) (stγ st) =ₒ zero)) →ₒ
          BaseTyOK Δ D st ∧ₒ
          BaseTyOK (S (pair (domT D st) Δ)) B (extSt D st) ∧ₒ
          (flevelT D (stγ st) =ₒ lit 1 ∨ₒ flevelT D (stγ st) =ₒ lit 2) ∧ₒ
          SmallTyOK D Δ st ∧ₒ
          SmallTyOK B (S (pair (domT D st) Δ)) (extSt D st))) :
    Thm env Γ (SmallTyOK (piE D B) Δ st) :=
  (Thm.iffE2 (SmallTyOKTy (piETy hD hB) hΔ hst) (by otype) (SmallTyOK_pi hD hB hΔ hst)).mp h

theorem SmallTyOK_of_ne5 {A Δ st : VExpr}
    (hA : Tm env Γ A) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st)
    (hne : Thm env Γ (¬ₒ (mod 7 A =ₒ lit 5))) :
    Thm env Γ (SmallTyOK A Δ st) := by
  have hu := SmallTyOK_unfold hA hΔ hst
  refine (Thm.iffE2 (SmallTyOKTy hA hΔ hst) (by otype) hu).mp ?_
  ointro_c hm5; olift_c hne
  exact Thm.exfalso (hne.mp hm5) (by otype)

theorem SmallTyOK_of_large {A Δ st : VExpr}
    (hA : Tm env Γ A) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st)
    (hlg : Thm env Γ (zero <ₒ isLargeT A (stγ st))) :
    Thm env Γ (SmallTyOK A Δ st) := by
  have hu := SmallTyOK_unfold hA hΔ hst
  refine (Thm.iffE2 (SmallTyOKTy hA hΔ hst) (by otype) hu).mp ?_
  ointro_c _h; ointro_c _h; ointro_c hdisj
  olift_c hlg; olift_c hlg; olift_c hlg
  refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
    (fun hf1 => by
      onorm_c at hf1 ⊢; olift_c hlg
      let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf1
      have hsm := isLargeT_zero_of_flevel_le1 (by otype : Tm env Γ1 A.lift.lift.lift.lift) (by otype : Tm env Γ1 (stγ st.lift.lift.lift.lift)) (by orw_ [hf1, lit_sub 1 1])
      orw_ [hsm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
    (fun h2s => by
      onorm_c at h2s ⊢; olift_c hlg
      orw_ [Thm.conjE2 (by otype) (by otype) h2s] at hlg
      exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))

theorem SmallTyOK_of_fl_ne12 {A Δ st : VExpr}
    (hA : Tm env Γ A) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st)
    (hne1 : Thm env Γ (¬ₒ (flevelT A (stγ st) =ₒ lit 1)))
    (hne2 : Thm env Γ (¬ₒ (flevelT A (stγ st) =ₒ lit 2))) :
    Thm env Γ (SmallTyOK A Δ st) := by
  have hu := SmallTyOK_unfold hA hΔ hst
  refine (Thm.iffE2 (SmallTyOKTy hA hΔ hst) (by otype) hu).mp ?_
  ointro_c _h; ointro_c _h; ointro_c hdisj
  olift_c hne1; olift_c hne1; olift_c hne1; olift_c hne2; olift_c hne2; olift_c hne2
  exact Thm.disjEH (by otype) (by otype) (by otype) hdisj
    (fun hf1 => by onorm_c at hf1 ⊢; olift_c hne1; exact Thm.exfalso (hne1.mp hf1) (by otype))
    (fun h2s => by onorm_c at h2s ⊢; olift_c hne2; exact Thm.exfalso (hne2.mp (Thm.conjE1 (by otype) (by otype) h2s)) (by otype))

theorem BaseTyOK_of_fl_ne12 {Δ A st : VExpr}
    (hΔ : Tm env Γ Δ) (hA : Tm env Γ A) (hst : Tm env Γ st)
    (hne1 : Thm env Γ (¬ₒ (flevelT A (stγ st) =ₒ lit 1)))
    (hne2 : Thm env Γ (¬ₒ (flevelT A (stγ st) =ₒ lit 2))) :
    Thm env Γ (BaseTyOK Δ A st) := by
  unfold BaseTyOK
  exact Thm.conjI (by otype) (by otype)
    (by ointro_c h1; olift_c hne1; exact Thm.exfalso (hne1.mp h1) (by otype))
    (by ointro_c h2; ointro_c _h; olift_c hne2; olift_c hne2; olift_c h2; exact Thm.exfalso (hne2.mp h2) (by otype))

theorem BaseTyOK_of_large {Δ A st : VExpr}
    (hΔ : Tm env Γ Δ) (hA : Tm env Γ A) (hst : Tm env Γ st)
    (hlg : Thm env Γ (zero <ₒ isLargeT A (stγ st))) :
    Thm env Γ (BaseTyOK Δ A st) := by
  unfold BaseTyOK
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · ointro_c hf1; olift_c hlg
    let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf1
    have hsm := isLargeT_zero_of_flevel_le1 (by otype : Tm env Γ1 A.lift) (by otype : Tm env Γ1 (stγ st.lift)) (by orw_ [hf1, lit_sub 1 1])
    orw_ [hsm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)
  · ointro_c _h; ointro_c hsm; olift_c hlg; olift_c hlg
    orw_ [hsm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype)

/-- Derive `BaseTyOK Δ (piE D B) st` from `BaseTyOK Δ D st` and `BaseTyOK (domT D st :: Δ) B (extSt D st)`
    when `1 ≤ flevel D ≤ 2` and `NoLargeSortT D = 0`. -/
theorem BaseTyOK_pi {Δ D B st : VExpr}
    (hΔ : Tm env Γ Δ) (hD : Tm env Γ D) (hB : Tm env Γ B) (hst : Tm env Γ st)
    (hDge1 : Thm env Γ (lit 1 ≤ₒ flevelT D (stγ st)))
    (hDle2 : Thm env Γ (flevelT D (stγ st) ≤ₒ lit 2))
    (hDns : Thm env Γ (NoLargeSortT D =ₒ zero))
    (hbD : Thm env Γ (BaseTyOK Δ D st))
    (hbB : Thm env Γ (BaseTyOK (S (pair (domT D st) Δ)) B (extSt D st))) :
    Thm env Γ (BaseTyOK Δ (piE D B) st) := by
  have hDsm := isLargeT_zero_of_NoLargeSortT hD (by otype : Tm env Γ (stγ st)) hDns
  have hγe : Thm env Γ (stγ (extSt D st) =ₒ S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st))) := by
    unfold extSt; orw_ [stγ_pack]
  have hflPi : Thm env Γ (flevelT (piE D B) (stγ st) =ₒ flevelT B (stγ (extSt D st))) := by
    unfold piE; orw_ [flevelT_forallE hD hB (by otype), ← hγe]
  have hD12 : Thm env Γ (flevelT D (stγ st) =ₒ lit 1 ∨ₒ flevelT D (stγ st) =ₒ lit 2) :=
    Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 2) hDle2)
      (fun h2 => by onorm_c at h2 ⊢; exact Thm.disjI2 (by otype) (by otype) h2)
      (fun hlt => by onorm_c at hlt ⊢; olift_c hDge1; exact Thm.disjI1 (by otype) (by otype) (le_antisymm (by otype) (litTy 1) (le_of_succ_le_succ (by otype) (litTy 1) hlt) hDge1))
  unfold BaseTyOK at hbD hbB ⊢
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · -- `flevel (piE D B) = 1`
    ointro_c hf1
    olift_c hflPi; olift_c hγe; olift_c hD12; olift_c hDsm; olift_c hbD; olift_c hbB
    let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf1
    orw_ [hflPi] at hf1
    have hdB := (Thm.conjE1 (by otype) (by otype) hbB).mp hf1
    have hkrPi := krT_pi (by otype : Tm env Γ1 D.lift) (by otype : Tm env Γ1 B.lift) (by otype : Tm env Γ1 st.lift)
    orw_ [← hγe, hf1, ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1)),
      eqzT_eq_zero_of_eq (litTy 1) (litTy 1) (Thm.refl (litTy 1)), ifzT_zero] at hkrPi
    dsimp only [Γ1] at hkrPi hbD hdB hDsm hD12 ⊢
    refine Thm.disjEH (by otype) (by otype) (by otype) hD12
      (fun hD1 => by
        onorm_c at hD1 ⊢; olift_c hkrPi; olift_c hbD; olift_c hdB
        let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hD1
        have hdD := (Thm.conjE1 (by otype) (by otype) hbD).mp hD1
        have hdom1 : Thm env Γ2 (domT D.lift.lift st.lift.lift =ₒ trueST) := by
          unfold domT; orw_ [hD1, lit_sub 1 1, ifzT_zero]
        orw_ [hdom1] at hdB
        orw_ [hkrPi, hD1, lit_sub 1 1, ifzT_zero]
        exact BDeriv_krPiPropSmallT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hdD hdB)
      (fun hD2 => by
        onorm_c at hD2 ⊢; olift_c hkrPi; olift_c hbD; olift_c hdB; olift_c hDsm
        have hexD := ((Thm.conjE2 (by otype) (by otype) hbD).mp hD2).mp hDsm
        refine Thm.exE (by otype) hexD ?_
        onorm_c; ointro_c hw; olift_c hkrPi; olift_c hkrPi; olift_c hdB; olift_c hdB; olift_c hD2; olift_c hD2
        let Γ4 := (fun {Γ} (_ : Thm env Γ _) => Γ) hw
        have hdom2 : Thm env Γ4 (domT D.lift.lift.lift.lift st.lift.lift.lift.lift =ₒ krT D.lift.lift.lift.lift st.lift.lift.lift.lift) := by
          unfold domT; orw_ [hD2, lit_sub 2 1, ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1))]
        orw_ [hdom2] at hdB
        orw_ [hkrPi, hD2, lit_sub 2 1, ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1))]
        exact BDeriv_krPiPropLargeT_defeq (by otype : Tm env Γ4 Δ.lift.lift.lift.lift) (by otype : Tm env Γ4 (.bvar 1))
          (Thm.conjE1 (by otype) (by otype) hw)
          (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
          (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw))
          (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw)) hdB)
  · -- `flevel (piE D B) = 2 ∧ isLarge (piE D B) = 0`
    ointro_c hf2; ointro_c hsm
    olift_c hflPi; olift_c hflPi; olift_c hγe; olift_c hγe; olift_c hD12; olift_c hD12
    olift_c hDsm; olift_c hDsm; olift_c hbD; olift_c hbD; olift_c hbB; olift_c hbB; olift_c hf2
    let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hsm
    orw_ [hflPi] at hf2
    have hBsm : Thm env Γ2 (isLargeT B.lift.lift (stγ (extSt D.lift.lift st.lift.lift)) =ₒ zero) := by
      orw_ [isLargeT_pi, ← hγe, hf2, lit_sub 2 1,
        ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1)), hDsm, ifzT_zero] at hsm
      exact hsm
    have hexB := ((Thm.conjE2 (by otype) (by otype) hbB).mp hf2).mp hBsm
    have hkrPi : Thm env Γ2 (krT (piE D.lift.lift B.lift.lift) st.lift.lift =ₒ
        piE (domT D.lift.lift st.lift.lift) (krT B.lift.lift (extSt D.lift.lift st.lift.lift))) := by
      have h := krT_pi (by otype : Tm env Γ2 D.lift.lift) (by otype : Tm env Γ2 B.lift.lift) (by otype : Tm env Γ2 st.lift.lift)
      have hne21 : Thm env Γ2 (zero <ₒ eqzT (lit 2) (lit 1)) :=
        eqzT_pos_of_ne (litTy 2) (litTy 1) (by ointro_c h1; exact (succ_ne_zero Obj.zeroTy).mp ((succ_inj (litTy 1) Obj.zeroTy).mp h1))
      unfold domT; orw_ [← hγe, hf2, ifzT_of_pos (hpos := lit_lt (by decide : 0 < 2)), ifzT_of_pos (hpos := hne21)] at h; exact h
    have hrzPi := rzT_pi (by otype : Tm env Γ2 D.lift.lift) (by otype : Tm env Γ2 B.lift.lift) (by otype : Tm env Γ2 st.lift.lift)
    orw_ [← hγe, hf2, lit_sub 2 1, ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1))] at hrzPi
    dsimp only [Γ2] at hexB hD12 hbD hDsm hkrPi hrzPi ⊢
    refine Thm.exE (by otype) hexB ?_
    onorm_c; ointro_c hwB
    olift_c hD12; olift_c hD12; olift_c hbD; olift_c hbD; olift_c hDsm; olift_c hDsm
    olift_c hkrPi; olift_c hkrPi; olift_c hrzPi; olift_c hrzPi
    have hluB := Thm.conjE1 (by otype) (by otype) hwB
    have hdkB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwB)
    have hdrB := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwB)
    refine Thm.disjEH (by otype) (by otype) (by otype) hD12
      (fun hD1 => by
        onorm_c at hD1 ⊢
        olift_c hbD; olift_c hkrPi; olift_c hrzPi; olift_c hluB; olift_c hdkB; olift_c hdrB
        let Γ5 := (fun {Γ} (_ : Thm env Γ _) => Γ) hD1
        have hdD := (Thm.conjE1 (by otype) (by otype) hbD).mp hD1
        have hdom1 : Thm env Γ5 (domT D.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift =ₒ trueST) := by
          unfold domT; orw_ [hD1, lit_sub 1 1, ifzT_zero]
        orw_ [hdom1] at hkrPi; orw_ [hdom1] at hdkB; orw_ [hdom1] at hdrB
        orw_ [hD1, lit_sub 1 1, ifzT_zero] at hrzPi
        refine Thm.exI (by otype) (by otype : Tm env Γ5 (tagT 4 3 (pair zero (.bvar 2)))) ?_
        onorm_c
        have hle_im := le1T_imax_of_le1 Obj.zeroTy (by otype : Tm env Γ5 (.bvar 2)) le1T_zero hluB
        have hd_kr : Thm env Γ5 (BDeriv natT Δ.lift.lift.lift.lift.lift
            (krT (piE D.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift)
            (krT (piE D.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift)
            (sortE (tagT 4 3 (pair zero (.bvar 2))))) := by
          orw_ [hkrPi]; unfold piE sortE
          exact BDeriv.forallEDF (by otype) Obj.zeroTy (by otype : Tm env Γ5 (.bvar 2)) trueSTTy trueSTTy (by otype) (by otype)
            le1T_zero hluB (BDeriv_trueS_sort0 (by otype)) hdkB
        have hd_rz : Thm env Γ5 (BDeriv natT Δ.lift.lift.lift.lift.lift
            (rzT (piE D.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift)
            (rzT (piE D.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift)
            (piE (krT (piE D.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift) predTyCode)) := by
          orw_ [hrzPi, hkrPi]
          exact BDeriv_rzPiSmallT_defeq (by otype : Tm env Γ5 Δ.lift.lift.lift.lift.lift) (by otype : Tm env Γ5 (.bvar 2))
            hluB (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdD hdkB hdrB
        exact Thm.conjI (by otype) (by otype) hle_im (Thm.conjI (by otype) (by otype) hd_kr hd_rz))
      (fun hD2 => by
        onorm_c at hD2 ⊢
        olift_c hbD; olift_c hDsm; olift_c hkrPi; olift_c hrzPi; olift_c hluB; olift_c hdkB; olift_c hdrB
        have hexD := ((Thm.conjE2 (by otype) (by otype) hbD).mp hD2).mp hDsm
        refine Thm.exE (by otype) hexD ?_
        onorm_c; ointro_c hwD
        olift_c hD2; olift_c hD2; olift_c hkrPi; olift_c hkrPi; olift_c hrzPi; olift_c hrzPi
        olift_c hluB; olift_c hluB; olift_c hdkB; olift_c hdkB; olift_c hdrB; olift_c hdrB
        let Γ7 := (fun {Γ} (_ : Thm env Γ _) => Γ) hwD
        have hluD := Thm.conjE1 (by otype) (by otype) hwD
        have hdkD := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwD)
        have hdrD := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hwD)
        have hdom2 : Thm env Γ7 (domT D.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift =ₒ
            krT D.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift) := by
          unfold domT; orw_ [hD2, lit_sub 2 1, ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1))]
        orw_ [hdom2] at hkrPi; orw_ [hdom2] at hdkB; orw_ [hdom2] at hdrB
        orw_ [hD2, lit_sub 2 1, ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1))] at hrzPi
        refine Thm.exI (by otype) (by otype : Tm env Γ7 (tagT 4 3 (pair (.bvar 1) (.bvar 4)))) ?_
        onorm_c
        have hle_im := le1T_imax_of_le1 (by otype : Tm env Γ7 (.bvar 1)) (by otype : Tm env Γ7 (.bvar 4)) hluD hluB
        have hd_kr : Thm env Γ7 (BDeriv natT Δ.lift.lift.lift.lift.lift.lift.lift
            (krT (piE D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift.lift)
            (krT (piE D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift.lift)
            (sortE (tagT 4 3 (pair (.bvar 1) (.bvar 4))))) := by
          orw_ [hkrPi]; unfold piE sortE
          exact BDeriv.forallEDF (by otype) (by otype : Tm env Γ7 (.bvar 1)) (by otype : Tm env Γ7 (.bvar 4))
            (by otype) (by otype) (by otype) (by otype) hluD hluB hdkD hdkB
        have hd_rz : Thm env Γ7 (BDeriv natT Δ.lift.lift.lift.lift.lift.lift.lift
            (rzT (piE D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift.lift)
            (rzT (piE D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift.lift)
            (piE (krT (piE D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift) st.lift.lift.lift.lift.lift.lift.lift) predTyCode)) := by
          orw_ [hrzPi, hkrPi]
          exact BDeriv_rzPiLargeT_defeq (by otype : Tm env Γ7 Δ.lift.lift.lift.lift.lift.lift.lift)
            (by otype : Tm env Γ7 (.bvar 1)) (by otype : Tm env Γ7 (.bvar 4)) hluD hluB
            (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
            hdkD hdrD hdkB hdrB
        exact Thm.conjI (by otype) (by otype) hle_im (Thm.conjI (by otype) (by otype) hd_kr hd_rz))

/-- Extract `BaseTyOK Δ A1 st` and `BaseTyOK Δ A2 st` directly from `KrCasesOKFull Δ A1 A2 (sortE u) st`
    when `le1T u = 0`. -/
theorem BaseTyOK_of_KrCases_sort {Δ A1 A2 u st : VExpr}
    (hΔ : Tm env Γ Δ) (hA1 : Tm env Γ A1) (hA2 : Tm env Γ A2) (hu : Tm env Γ u) (hst : Tm env Γ st)
    (hle1 : Thm env Γ (le1T u =ₒ zero))
    (hfl1 : Thm env Γ (flevelT A1 (stγ st) =ₒ levT u))
    (hfl2 : Thm env Γ (flevelT A2 (stγ st) =ₒ levT u))
    (hch : Thm env Γ (CtxHygieneT Δ))
    (hok : Thm env Γ (KrCasesOKFull Δ A1 A2 (sortE u) st)) :
    Thm env Γ (BaseTyOK Δ A1 st ∧ₒ BaseTyOK Δ A2 st) := by
  have hkr := Thm.conjE1 (by otype) (by otype) hok
  have hflS : Thm env Γ (flevelT (sortE u) (stγ st) =ₒ S (levT u)) := by
    unfold sortE; orw_ [flevelT_sort hu (by otype)]
    refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two hu hle1)
      (fun h1 => by onorm_c at h1 ⊢; orw_ [h1, lit_sub 1 1, zero_add (litTy 2)]; exact Thm.refl (litTy 2))
      (fun h2 => by onorm_c at h2 ⊢; orw_ [h2, lit_sub 2 1, add_lit 1 2]; exact Thm.refl (litTy 3))
  have h12 := levT_eq_one_or_two hu hle1
  refine Thm.disjEH (by otype) (by otype) (by otype) h12
    (fun hu1 => by
      onorm_c at hu1 ⊢; olift_c hkr; olift_c hflS; olift_c hfl1; olift_c hfl2
      let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hu1
      have hfS2 : Thm env Γ1 (flevelT (sortE u.lift) (stγ st.lift) =ₒ lit 2) := by orw_ [hflS, hu1]; exact Thm.refl (litTy 2)
      have hsmS : Thm env Γ1 (isLargeT (sortE u.lift) (stγ st.lift) =ₒ zero) := by
        orw_ [isLargeT_sort (by otype) (by otype), hu1, lit_sub 1 1, ifzT_zero]
      unfold KrCasesOK at hkr
      have hc2 := ((Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkr)).mp hfS2).mp hsmS
      unfold KrCase2OK at hc2
      have hbd := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc2)
      orw_ [krT_sort (by otype) (by otype), hu1, lit_sub 1 1, ifzT_zero] at hbd
      have hbd1 := bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) hbd
      have hbd2 := bdefeq_refl_right (by otype) (by otype) (by otype) (by otype) hbd
      have hne2 : ∀ {X : VExpr} (hX : Tm env Γ1 X), Thm env Γ1 (flevelT X (stγ st.lift) =ₒ lit 1) →
          Thm env Γ1 (flevelT X (stγ st.lift) =ₒ lit 2 →ₒ isLargeT X (stγ st.lift) =ₒ zero →ₒ
            ∃ₒ w, le1T w =ₒ zero ∧ₒ BDeriv natT Δ.lift.lift (krT X.lift st.lift.lift) (krT X.lift st.lift.lift) (sortE w) ∧ₒ
              BDeriv natT Δ.lift.lift (rzT X.lift st.lift.lift) (rzT X.lift st.lift.lift) (piE (krT X.lift st.lift.lift) predTyCode)) := fun hX h1 => by
        dsimp only [Γ1] at h1 ⊢
        ointro_c h2; ointro_c _h; olift_c h1; olift_c h1; olift_c h2
        orw_ [h1] at h2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp h2) (by otype)
      orw_ [hu1] at hfl1; orw_ [hu1] at hfl2
      dsimp only [Γ1] at hbd1 hbd2 hfl1 hfl2 hne2 ⊢
      unfold BaseTyOK
      exact Thm.conjI (by otype) (by otype)
        (Thm.conjI (by otype) (by otype) (by ointro_c _h; olift_c hbd1; exact hbd1) (hne2 (by otype) hfl1))
        (Thm.conjI (by otype) (by otype) (by ointro_c _h; olift_c hbd2; exact hbd2) (hne2 (by otype) hfl2)))
    (fun hu2 => by
      onorm_c at hu2 ⊢
      olift_c hkr; olift_c hflS; olift_c hfl1; olift_c hfl2; olift_c hch
      let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hu2
      have hfS3 : Thm env Γ2 (flevelT (sortE u.lift) (stγ st.lift) =ₒ lit 3) := by orw_ [hflS, hu2]; exact Thm.refl (litTy 3)
      unfold KrCasesOK at hkr
      have hc3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkr))).mp hfS3
      unfold KrCase3OK at hc3
      have hvl_eq := Thm.conjE1 (by otype) (by otype) hc3
      have hvl_le1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc3)
      have hfd := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc3))
      have hbd_kr := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc3)))
      have hbd_rz := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hc3)))
      have hkrS : Thm env Γ2 (instL1T (krT (sortE u.lift) st.lift) (krLevelT A1.lift st.lift) =ₒ sortE (krLevelT A1.lift st.lift)) := by
        have h1s : Thm env Γ2 (sub (lit 2) (lit 1) =ₒ S zero) := lit_sub 2 1
        orw_ [krT_sort (by otype : Tm env Γ2 u.lift) (by otype : Tm env Γ2 st.lift), hu2, h1s, ifzT_succ, instL1T_sort param0CodeTy (by otype), instL1LvlT_param0 (by otype)]
      orw_ [hkrS] at hbd_kr
      have hrf1 := rzFamTyT_sort (by otype : Tm env Γ2 u.lift) (by otype : Tm env Γ2 st.lift) (by otype : Tm env Γ2 (krT A1.lift st.lift))
      have hlfS : Thm env Γ2 (isLargeFamT (sortE u.lift) =ₒ zero) := by
        orw_ [isLargeFamT_sort (by otype : Tm env Γ2 u.lift), hu2, eqzT_eq_zero_of_eq (litTy 2) (litTy 2) (Thm.refl (litTy 2))]
      have hbd_rz2 := BDeriv_transport_rzFamTyT
        (by otype : Tm env Γ2 (sortE u.lift)) (by otype : Tm env Γ2 Δ.lift) (by otype : Tm env Γ2 st.lift)
        (by otype : Tm env Γ2 (krLevelT A1.lift st.lift))
        (by otype : Tm env Γ2 (krT A1.lift st.lift)) (by otype : Tm env Γ2 (krT A2.lift st.lift))
        (by otype : Tm env Γ2 (rzT A1.lift st.lift)) (by otype : Tm env Γ2 (rzT A2.lift st.lift))
        hlfS hch hfd hvl_le1 (by orw_ [hkrS]; exact hbd_kr) hbd_rz
      have hrf2 := rzFamTyT_sort (by otype : Tm env Γ2 u.lift) (by otype : Tm env Γ2 st.lift) (by otype : Tm env Γ2 (krT A2.lift st.lift))
      orw_ [hrf1] at hbd_rz; orw_ [hrf2] at hbd_rz2
      have hdk1 := bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) hbd_kr
      have hdk2 := bdefeq_refl_right (by otype) (by otype) (by otype) (by otype) hbd_kr
      have hdr1 := bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) hbd_rz
      have hdr2 := bdefeq_refl_right (by otype) (by otype) (by otype) (by otype) hbd_rz2
      orw_ [hu2] at hfl1; orw_ [hu2] at hfl2
      dsimp only [Γ2] at hvl_le1 hdk1 hdk2 hdr1 hdr2 hfl1 hfl2 ⊢
      unfold BaseTyOK
      refine Thm.conjI (by otype) (by otype) ?_ ?_
      · refine Thm.conjI (by otype) (by otype)
          (by ointro_c h1; olift_c hfl1; orw_ [hfl1] at h1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp h1) (by otype)) ?_
        ointro_c _h; ointro_c _h; olift_c hvl_le1; olift_c hvl_le1; olift_c hdk1; olift_c hdk1; olift_c hdr1; olift_c hdr1
        refine Thm.exI (by otype) (by otype : Tm env _ (krLevelT A1.lift.lift.lift st.lift.lift.lift)) ?_
        onorm_c; exact Thm.conjI (by otype) (by otype) hvl_le1 (Thm.conjI (by otype) (by otype) hdk1 hdr1)
      · refine Thm.conjI (by otype) (by otype)
          (by ointro_c h1; olift_c hfl2; orw_ [hfl2] at h1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp h1) (by otype)) ?_
        ointro_c _h; ointro_c _h; olift_c hvl_le1; olift_c hvl_le1; olift_c hdk2; olift_c hdk2; olift_c hdr2; olift_c hdr2
        refine Thm.exI (by otype) (by otype : Tm env _ (krLevelT A1.lift.lift.lift st.lift.lift.lift)) ?_
        onorm_c; exact Thm.conjI (by otype) (by otype) hvl_le1 (Thm.conjI (by otype) (by otype) hdk2 hdr2))

theorem BaseTyOK_nat {Δ st : VExpr} (hΔ : Tm env Γ Δ) (hst : Tm env Γ st) :
    Thm env Γ (BaseTyOK Δ (numT (encExpr nat)) st) := by
  have hflN : Thm env Γ (flevelT (numT (encExpr nat)) (stγ st) =ₒ lit 2) := flevelT_nat_c (by otype)
  have hkrN := krT_nat_eq hst
  have hrzN := rzT_nat_eq hst
  unfold BaseTyOK
  refine Thm.conjI (by otype) (by otype)
    (by ointro_c h1; olift_c hflN; orw_ [hflN] at h1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp h1) (by otype)) ?_
  ointro_c _h; ointro_c _h; olift_c hkrN; olift_c hkrN; olift_c hrzN; olift_c hrzN
  let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hkrN
  refine Thm.exI (by otype) lvl1CodeTy ?_
  onorm_c; orw_ [hkrN, hrzN]
  have hrel : Thm env Γ2 (relTyCode =ₒ piE natCode predTyCode) := by
    unfold relTyCode relTy piE natCode predTyCode; exact numT_enc_forallE nat predTy
  exact Thm.conjI (by otype) (by otype) le1T_lvl1
    (Thm.conjI (by otype) (by otype)
      (BDeriv_natCode_ty (by otype))
      (bcongr_ty hrel (BDeriv_rzNatCode_ty (by otype))))

end Part1

/-! ### Part 2: Weakening (`SmallTyOK_lift1_at`) and Substitution (`SmallTyOK_inst_at`) -/

section Part2
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 2400000

private theorem NoLargeSortT_le_inst_c :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ k, NoLargeSortT (instT e a k) =ₒ zero →ₒ NoLargeSortT e =ₒ zero) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ a, ∀ₒ k, NoLargeSortT (instT (.bvar 2) a k) =ₒ zero →ₒ NoLargeSortT (.bvar 2) =ₒ zero)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _h; exact NoLargeSortT_bvar_mul (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h; orw_ [instT_sort] at h; exact h
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h; orw_ [instT_const] at h; exact h
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c; ointro_c; ointro_c h
    let Γx := (fun {Γ} (_ : Thm env Γ _) => Γ) h
    have ha := NoLargeSortT_app (by otype : Tm env Γx (.bvar 6)) (by otype : Tm env Γx (.bvar 5))
    unfold appE tagT at ha; exact ha
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c; ointro_c; ointro_c h
    let Γx := (fun {Γ} (_ : Thm env Γ _) => Γ) h
    have hl := NoLargeSortT_lam (by otype : Tm env Γx (.bvar 6)) (by otype : Tm env Γx (.bvar 5))
    unfold lamE tagT at hl; exact hl
  · onorm_c; ointro_c; ointro_c; ointro_c ih1; ointro_c ih2; ointro_c; ointro_c; ointro_c h
    olift_c ih1; olift_c ih2
    let Γx := (fun {Γ} (_ : Thm env Γ _) => Γ) h
    have hnp := NoLargeSortT_pi (by otype : Tm env Γx (instT (.bvar 6) (.bvar 2) (.bvar 1))) (by otype : Tm env Γx (instT (.bvar 5) (.bvar 2) (S (.bvar 1))))
    unfold piE at hnp
    orw_ [instT_forallE, hnp] at h
    obtain ⟨h1, h2⟩ := add_eq_zero_both' (by otype) (by otype) h
    have s1 := Thm.allE (Thm.allE ih1 (by otype : Tm env Γx (.bvar 2))) (by otype : Tm env Γx (.bvar 1)); onorm_c at s1
    have s2 := Thm.allE (Thm.allE ih2 (by otype : Tm env Γx (.bvar 2))) (STy (by otype : Tm env Γx (.bvar 1))); onorm_c at s2
    have hnp0 := NoLargeSortT_pi (by otype : Tm env Γx (.bvar 6)) (by otype : Tm env Γx (.bvar 5))
    unfold piE tagT at hnp0
    orw_ [hnp0, s1.mp h1, s2.mp h2, add_zero]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ih; ointro_c; ointro_c; ointro_c h
    let Γx := (fun {Γ} (_ : Thm env Γ _) => Γ) h
    have hp := NoLargeSortT_proj (by otype : Tm env Γx (.bvar 6)) (by otype : Tm env Γx (.bvar 5)) (by otype : Tm env Γx (.bvar 4))
    unfold projE tagT at hp; exact hp

theorem NoLargeSortT_of_instT {e a k : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a) (hk : Tm env Γ k)
    (h : Thm env Γ (NoLargeSortT (instT e a k) =ₒ zero)) :
    Thm env Γ (NoLargeSortT e =ₒ zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (NoLargeSortT_le_inst_c (env := env)).weak0 he) ha) hk
  onorm_c at s; exact s.mp h

private theorem lift1_kr_rz_at {e k lk tk tr tv γ σk σr σv sh : VExpr}
    (he : Tm env Γ e) (hk : Tm env Γ k) (hlk : Tm env Γ lk)
    (htk : Tm env Γ tk) (htr : Tm env Γ tr) (htv : Tm env Γ tv)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (hsh_le : Thm env Γ (k ≤ₒ sh))
    (hlek : Thm env Γ (k ≤ₒ lenListT σk)) (hler : Thm env Γ (k ≤ₒ lenListT σr)) (hlev : Thm env Γ (k ≤ₒ lenListT σv)) :
    let st := packSt γ σk σr σv sh
    let st' := packSt (insLvlT lk k γ) (insExprT k tk (liftListT (lit 1) k σk)) (insExprT k tr (liftListT (lit 1) k σr)) (insExprT k tv σv) (S sh)
    Thm env Γ (flevelT (liftT (lit 1) e k) (stγ st') =ₒ flevelT e (stγ st)) ∧
    Thm env Γ (isLargeT (liftT (lit 1) e k) (stγ st') =ₒ isLargeT e (stγ st)) ∧
    Thm env Γ (krT (liftT (lit 1) e k) st' =ₒ liftT (lit 1) (krT e st) k) ∧
    Thm env Γ (rzT (liftT (lit 1) e k) st' =ₒ liftT (lit 1) (rzT e st) k) := by
  intro st st'
  have hfl : Thm env Γ (flevelT (liftT (lit 1) e k) (stγ st') =ₒ flevelT e (stγ st)) := by
    dsimp only [st, st']; orw_ [stγ_pack, stγ_pack]
    exact flevelT_lift1_at he hlk hk hγ
  have hlg : Thm env Γ (isLargeT (liftT (lit 1) e k) (stγ st') =ₒ isLargeT e (stγ st)) := by
    dsimp only [st, st']; orw_ [stγ_pack, stγ_pack]
    have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_lift1_c (env := env)).weak0 he) hlk) hk) hγ
    onorm_c at s; exact s
  have hkr1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
    (krRzT_lift1_c (env := env)).weak0 he) hk) hlk) htk) htr) htv) hγ) (liftListTTy (litTy 1) hk hσk)) (liftListTTy (litTy 1) hk hσr)) hσv) (STy hsh)
  onorm_c at hkr1
  have hkr1' := ((hkr1.mp (by orw_ [lenListT_liftListT (litTy 1) hk hσk]; exact hlek)).mp (by orw_ [lenListT_liftListT (litTy 1) hk hσr]; exact hler)).mp hlev
  have hge := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
    (liftT1_krRzT_ge_c (env := env)).weak0 he) hγ) hσk) hσr) hσv) hsh) hk
  onorm_c at hge
  have hge' := hge.mp hsh_le
  have hkr : Thm env Γ (krT (liftT (lit 1) e k) st' =ₒ liftT (lit 1) (krT e st) k) := by
    have h1 := krT_congr_krRzT (by otype) (by otype) (by otype) (by otype) hkr1'
    exact Thm.trans (by otype) (by otype) (by otype) h1 (osymm (Thm.conjE1 (by otype) (by otype) hge'))
  have hrz : Thm env Γ (rzT (liftT (lit 1) e k) st' =ₒ liftT (lit 1) (rzT e st) k) := by
    have h1 := rzT_congr_krRzT (by otype) (by otype) (by otype) (by otype) hkr1'
    exact Thm.trans (by otype) (by otype) (by otype) h1 (osymm (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hge')))
  exact ⟨hfl, hlg, hkr, hrz⟩

private theorem BaseTyOK_lift1_at {A Δ X k lk tk tr tv γ σk σr σv sh : VExpr}
    (hA : Tm env Γ A) (hΔ : Tm env Γ Δ) (hX : Tm env Γ X) (hk : Tm env Γ k) (hlk : Tm env Γ lk)
    (htk : Tm env Γ tk) (htr : Tm env Γ tr) (htv : Tm env Γ tv)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (hsh_le : Thm env Γ (k ≤ₒ sh))
    (hlek : Thm env Γ (k ≤ₒ lenListT σk)) (hler : Thm env Γ (k ≤ₒ lenListT σr)) (hlev : Thm env Γ (k ≤ₒ lenListT σv))
    (hb : Thm env Γ (BaseTyOK Δ A (packSt γ σk σr σv sh))) :
    Thm env Γ (BaseTyOK (insCtxT X Δ k) (liftT (lit 1) A k)
      (packSt (insLvlT lk k γ) (insExprT k tk (liftListT (lit 1) k σk)) (insExprT k tr (liftListT (lit 1) k σr)) (insExprT k tv σv) (S sh))) := by
  obtain ⟨hfl, hlg, hkr, hrz⟩ := lift1_kr_rz_at hA hk hlk htk htr htv hγ hσk hσr hσv hsh hsh_le hlek hler hlev
  unfold BaseTyOK at hb ⊢
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · ointro_c hf1; olift_c hfl; olift_c hkr; olift_c hb
    orw_ [hfl] at hf1
    have hbd := (Thm.conjE1 (by otype) (by otype) hb).mp hf1
    have hw := bweak1 (by otype : Tm env _ X.lift) (by otype : Tm env _ k.lift) hbd
    unfold predTyCode at hw ⊢
    orw_ [liftT_closed_expr predTy 0 closed_predTy (litTy 1) (by otype : Tm env _ k.lift) (zero_le (by otype))] at hw
    orw_ [hkr]; exact hw
  · ointro_c hf2; ointro_c hsm; olift_c hfl; olift_c hfl; olift_c hlg; olift_c hlg
    olift_c hkr; olift_c hkr; olift_c hrz; olift_c hrz; olift_c hb; olift_c hb; olift_c hf2
    orw_ [hfl] at hf2; orw_ [hlg] at hsm
    have hex := ((Thm.conjE2 (by otype) (by otype) hb).mp hf2).mp hsm
    refine Thm.exE (by otype) hex ?_
    onorm_c; ointro_c hw; olift_c hkr; olift_c hkr; olift_c hrz; olift_c hrz
    let Γw := (fun {Γ} (_ : Thm env Γ _) => Γ) hw
    have hlu := Thm.conjE1 (by otype) (by otype) hw
    have hdk := bweak1 (by otype : Tm env Γw X.lift.lift.lift.lift) (by otype : Tm env Γw k.lift.lift.lift.lift)
      (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw))
    have hdr := bweak1 (by otype : Tm env Γw X.lift.lift.lift.lift) (by otype : Tm env Γw k.lift.lift.lift.lift)
      (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw))
    unfold sortE at hdk ⊢; orw_ [liftT_sort] at hdk
    have hpiL : Thm env Γw (liftT (lit 1) (piE (krT A.lift.lift.lift.lift (packSt γ.lift.lift.lift.lift σk.lift.lift.lift.lift σr.lift.lift.lift.lift σv.lift.lift.lift.lift sh.lift.lift.lift.lift)) predTyCode) k.lift.lift.lift.lift =ₒ
        piE (liftT (lit 1) (krT A.lift.lift.lift.lift (packSt γ.lift.lift.lift.lift σk.lift.lift.lift.lift σr.lift.lift.lift.lift σv.lift.lift.lift.lift sh.lift.lift.lift.lift)) k.lift.lift.lift.lift) predTyCode) := by
      unfold piE predTyCode; orw_ [liftT_forallE,
        liftT_closed_expr predTy 0 closed_predTy (litTy 1) (by otype : Tm env Γw (S k.lift.lift.lift.lift)) (zero_le (by otype))]
    orw_ [hpiL] at hdr
    dsimp only [Γw] at hlu hdk hdr hkr hrz ⊢
    refine Thm.exI (by otype) (by otype : Tm env _ (.bvar 1)) ?_
    onorm_c; orw_ [hkr, hrz]
    exact Thm.conjI (by otype) (by otype) hlu (Thm.conjI (by otype) (by otype) hdk hdr)

private theorem domT_lift1_of_eq {D k st st' : VExpr}
    (hD : Tm env Γ D) (hk : Tm env Γ k) (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hfl : Thm env Γ (flevelT (liftT (lit 1) D k) (stγ st') =ₒ flevelT D (stγ st)))
    (hkr : Thm env Γ (krT (liftT (lit 1) D k) st' =ₒ liftT (lit 1) (krT D st) k)) :
    Thm env Γ (domT (liftT (lit 1) D k) st' =ₒ liftT (lit 1) (domT D st) k) := by
  unfold domT; orw_ [hfl, hkr]
  refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT D (stγ st)) (lit 1))) (by otype)
    (by ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, liftT_trueST])
    (by ointro_c; ointro_c hS; orw_ [hS, ifzT_succ, ifzT_succ])

private theorem extSt_lift1_of_fl {D k lk tk tr tv γ σk σr σv sh : VExpr}
    (hD : Tm env Γ D) (hk : Tm env Γ k) (hlk : Tm env Γ lk)
    (htk : Tm env Γ tk) (htr : Tm env Γ tr) (htv : Tm env Γ tv)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (hfl : Thm env Γ (flevelT (liftT (lit 1) D k) (stγ (packSt (insLvlT lk k γ) (insExprT k tk (liftListT (lit 1) k σk)) (insExprT k tr (liftListT (lit 1) k σr)) (insExprT k tv σv) (S sh))) =ₒ
      flevelT D (stγ (packSt γ σk σr σv sh)))) :
    Thm env Γ (extSt (liftT (lit 1) D k)
        (packSt (insLvlT lk k γ) (insExprT k tk (liftListT (lit 1) k σk))
          (insExprT k tr (liftListT (lit 1) k σr)) (insExprT k tv σv) (S sh)) =ₒ
      packSt (insLvlT lk (S k) (stγ (extSt D (packSt γ σk σr σv sh))))
        (insExprT (S k) (liftT (lit 1) tk zero) (liftListT (lit 1) (S k) (stK (extSt D (packSt γ σk σr σv sh)))))
        (insExprT (S k) (liftT (lit 1) tr zero) (liftListT (lit 1) (S k) (stR (extSt D (packSt γ σk σr σv sh)))))
        (insExprT (S k) tv (stV (extSt D (packSt γ σk σr σv sh))))
        (S (stSh (extSt D (packSt γ σk σr σv sh))))) := by
  have hltp : Thm env Γ (liftT (lit 1) truePredCode (S k) =ₒ truePredCode) := by
    unfold truePredCode; exact liftT_closed_expr truePred 0 closed_truePred (litTy 1) (STy hk) (zero_le (STy hk))
  orw_ [stγ_pack, stγ_pack] at hfl
  have h1 : Thm env Γ (S (pair (sub (flevelT (liftT (lit 1) D k) (insLvlT lk k γ)) (lit 1)) (insLvlT lk k γ)) =ₒ
      insLvlT lk (S k) (S (pair (sub (flevelT D γ) (lit 1)) γ))) := by
    orw_ [hfl, insLvlT_succ_cons]
  have h2 : Thm env Γ (S (pair (bvarE zero) (liftListT (lit 1) zero (insExprT k tk (liftListT (lit 1) k σk)))) =ₒ
      insExprT (S k) (liftT (lit 1) tk zero) (liftListT (lit 1) (S k) (S (pair (bvarE zero) (liftListT (lit 1) zero σk))))) := by
    orw_ [liftListT_insExprT, liftListT_comm (litTy 1) hσk Obj.zeroTy hk (zero_le hk),
      liftListT_cons, liftT_bvarE_lt (litTy 1) Obj.zeroTy (STy hk) (zero_lt_succ hk), insExprT_succ_cons]
  have h3 : Thm env Γ (S (pair truePredCode (liftListT (lit 1) zero (insExprT k tr (liftListT (lit 1) k σr)))) =ₒ
      insExprT (S k) (liftT (lit 1) tr zero) (liftListT (lit 1) (S k) (S (pair truePredCode (liftListT (lit 1) zero σr))))) := by
    orw_ [liftListT_insExprT, liftListT_comm (litTy 1) hσr Obj.zeroTy hk (zero_le hk),
      liftListT_cons, hltp, insExprT_succ_cons]
  have h4 : Thm env Γ (S (pair param0Code (insExprT k tv σv)) =ₒ
      insExprT (S k) tv (S (pair param0Code σv))) := by
    orw_ [insExprT_succ_cons]
  unfold extSt
  orw_ [stγ_pack, stK_pack, stR_pack, stV_pack, stSh_pack]
  orw_ [stγ_pack, stγ_pack, stK_pack, stR_pack, stV_pack, stSh_pack, h1, h2, h3, h4]
  orw_ [stK_pack, stR_pack, stV_pack, stSh_pack]

private theorem SmallTyOK_lift1_at_c :
    Thm env [] (∀ₒ A, ∀ₒ Δ, ∀ₒ X, ∀ₒ k, ∀ₒ lk, ∀ₒ tk, ∀ₒ tr, ∀ₒ tv, ∀ₒ γ, ∀ₒ σk, ∀ₒ σr, ∀ₒ σv, ∀ₒ sh,
      k ≤ₒ sh →ₒ k ≤ₒ lenListT σk →ₒ k ≤ₒ lenListT σr →ₒ k ≤ₒ lenListT σv →ₒ
      SmallTyOK A Δ (packSt γ σk σr σv sh) →ₒ
      SmallTyOK (liftT (lit 1) A k) (insCtxT X Δ k)
        (packSt (insLvlT lk k γ) (insExprT k tk (liftListT (lit 1) k σk)) (insExprT k tr (liftListT (lit 1) k σr)) (insExprT k tv σv) (S sh))) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c
  ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
  ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
  ointro_c hsh; ointro_c hlek; ointro_c hler; ointro_c hlev; ointro_c hok
  -- ctx: 0:hok, 1:hlev, 2:hler, 3:hlek, 4:hsh, 5:sh, 6:σv, 7:σr, 8:σk, 9:γ, 10:tv, 11:tr, 12:tk, 13:lk, 14:k, 15:X, 16:Δ, 17:ih, 18:A
  refine cases_zero_succ (by otype : Tm env _ (eqzT (mod 7 (.bvar 18)) (lit 5))) (by otype) ?_ ?_
  · ointro_c hm5z
    olift_c ih; olift_c hsh; olift_c hlek; olift_c hler; olift_c hlev; olift_c hok
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hm5z
    have hm5 := eq_of_eqzT_eq_zero (by otype) (litTy 5) hm5z
    have hpi := expr_decomp_pi (by otype : Tm env Γc (.bvar 19)) hm5
    have hltD := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) (tag7_sub_lt (by decide) (by decide) (by otype : Tm env Γc (.bvar 19)) hm5)
    have hltB := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (tag7_sub_lt (by decide) (by decide) (by otype : Tm env Γc (.bvar 19)) hm5)
    orw_ [hpi] at hok; orw_ [hpi]
    have hlp : Thm env Γc (liftT (lit 1) (piE (fst (div 7 (.bvar 19))) (snd (div 7 (.bvar 19)))) (.bvar 15) =ₒ
        piE (liftT (lit 1) (fst (div 7 (.bvar 19))) (.bvar 15)) (liftT (lit 1) (snd (div 7 (.bvar 19))) (S (.bvar 15)))) := by
      unfold piE tagT; exact liftT_forallE (litTy 1) (by otype) (by otype) (by otype)
    orw_ [hlp]
    have hpi_ok := SmallTyOK_pi_mp (by otype : Tm env Γc (fst (div 7 (.bvar 19)))) (by otype : Tm env Γc (snd (div 7 (.bvar 19))))
      (by otype : Tm env Γc (.bvar 17)) (by otype : Tm env Γc (packSt (.bvar 10) (.bvar 9) (.bvar 8) (.bvar 7) (.bvar 6))) hok
    refine SmallTyOK_pi_mpr (by otype : Tm env Γc (liftT (lit 1) (fst (div 7 (.bvar 19))) (.bvar 15)))
      (by otype : Tm env Γc (liftT (lit 1) (snd (div 7 (.bvar 19))) (S (.bvar 15))))
      (by otype : Tm env Γc (insCtxT (.bvar 16) (.bvar 17) (.bvar 15)))
      (by otype : Tm env Γc (packSt (insLvlT (.bvar 14) (.bvar 15) (.bvar 10)) (insExprT (.bvar 15) (.bvar 13) (liftListT (lit 1) (.bvar 15) (.bvar 9))) (insExprT (.bvar 15) (.bvar 12) (liftListT (lit 1) (.bvar 15) (.bvar 8))) (insExprT (.bvar 15) (.bvar 11) (.bvar 7)) (S (.bvar 6)))) ?_
    obtain ⟨hfl_p, hlg_p, _, _⟩ := lift1_kr_rz_at (by otype : Tm env Γc (piE (fst (div 7 (.bvar 19))) (snd (div 7 (.bvar 19)))))
      (by otype : Tm env Γc (.bvar 15)) (by otype : Tm env Γc (.bvar 14))
      (by otype : Tm env Γc (.bvar 13)) (by otype : Tm env Γc (.bvar 12)) (by otype : Tm env Γc (.bvar 11))
      (by otype : Tm env Γc (.bvar 10)) (by otype : Tm env Γc (.bvar 9)) (by otype : Tm env Γc (.bvar 8))
      (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) hsh hlek hler hlev
    obtain ⟨hfl_D, _, hkr_D, _⟩ := lift1_kr_rz_at (by otype : Tm env Γc (fst (div 7 (.bvar 19))))
      (by otype : Tm env Γc (.bvar 15)) (by otype : Tm env Γc (.bvar 14))
      (by otype : Tm env Γc (.bvar 13)) (by otype : Tm env Γc (.bvar 12)) (by otype : Tm env Γc (.bvar 11))
      (by otype : Tm env Γc (.bvar 10)) (by otype : Tm env Γc (.bvar 9)) (by otype : Tm env Γc (.bvar 8))
      (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) hsh hlek hler hlev
    have hdom_eq := domT_lift1_of_eq (by otype : Tm env Γc (fst (div 7 (.bvar 19)))) (by otype : Tm env Γc (.bvar 15))
      (by otype : Tm env Γc (packSt (.bvar 10) (.bvar 9) (.bvar 8) (.bvar 7) (.bvar 6)))
      (by otype : Tm env Γc (packSt (insLvlT (.bvar 14) (.bvar 15) (.bvar 10)) (insExprT (.bvar 15) (.bvar 13) (liftListT (lit 1) (.bvar 15) (.bvar 9))) (insExprT (.bvar 15) (.bvar 12) (liftListT (lit 1) (.bvar 15) (.bvar 8))) (insExprT (.bvar 15) (.bvar 11) (.bvar 7)) (S (.bvar 6))))
      hfl_D hkr_D
    have hins_cons : Thm env Γc (S (pair (domT (liftT (lit 1) (fst (div 7 (.bvar 19))) (.bvar 15))
          (packSt (insLvlT (.bvar 14) (.bvar 15) (.bvar 10)) (insExprT (.bvar 15) (.bvar 13) (liftListT (lit 1) (.bvar 15) (.bvar 9)))
            (insExprT (.bvar 15) (.bvar 12) (liftListT (lit 1) (.bvar 15) (.bvar 8))) (insExprT (.bvar 15) (.bvar 11) (.bvar 7)) (S (.bvar 6))))
          (insCtxT (.bvar 16) (.bvar 17) (.bvar 15))) =ₒ
        insCtxT (.bvar 16) (S (pair (domT (fst (div 7 (.bvar 19))) (packSt (.bvar 10) (.bvar 9) (.bvar 8) (.bvar 7) (.bvar 6))) (.bvar 17))) (S (.bvar 15))) := by
      orw_ [hdom_eq]
      exact osymm (insCtxT_cons_succ (by otype : Tm env Γc (.bvar 16))
        (by otype : Tm env Γc (domT (fst (div 7 (.bvar 19))) (packSt (.bvar 10) (.bvar 9) (.bvar 8) (.bvar 7) (.bvar 6))))
        (by otype : Tm env Γc (.bvar 17)) (by otype : Tm env Γc (.bvar 15)))
    have hext_eq := extSt_lift1_of_fl (by otype : Tm env Γc (fst (div 7 (.bvar 19))))
      (by otype : Tm env Γc (.bvar 15)) (by otype : Tm env Γc (.bvar 14))
      (by otype : Tm env Γc (.bvar 13)) (by otype : Tm env Γc (.bvar 12)) (by otype : Tm env Γc (.bvar 11))
      (by otype : Tm env Γc (.bvar 10)) (by otype : Tm env Γc (.bvar 9)) (by otype : Tm env Γc (.bvar 8))
      (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) hfl_D
    ointro_c hns; ointro_c hdisj
    olift_c ih; olift_c ih
    olift_c hsh; olift_c hsh; olift_c hlek; olift_c hlek; olift_c hler; olift_c hler; olift_c hlev; olift_c hlev; olift_c hns
    let Γc2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hdisj
    have hltD : Thm env Γc2 _ := hltD.weak.weak; onorm_c at hltD
    have hltB : Thm env Γc2 _ := hltB.weak.weak; onorm_c at hltB
    have hpi_ok : Thm env Γc2 _ := hpi_ok.weak.weak; onorm_c at hpi_ok
    have hfl_p : Thm env Γc2 _ := hfl_p.weak.weak; onorm_c at hfl_p
    have hlg_p : Thm env Γc2 _ := hlg_p.weak.weak; onorm_c at hlg_p
    have hfl_D : Thm env Γc2 _ := hfl_D.weak.weak; onorm_c at hfl_D
    have hlp : Thm env Γc2 _ := hlp.weak.weak; onorm_c at hlp
    have hins_cons : Thm env Γc2 _ := hins_cons.weak.weak; onorm_c at hins_cons
    have hext_eq : Thm env Γc2 _ := hext_eq.weak.weak; onorm_c at hext_eq
    orw_ [NoLargeSortT_liftT] at hns
    orw_ [← hlp, hfl_p, hlg_p] at hdisj
    have h4 := (hpi_ok.mp hns).mp hdisj
    have hbD := Thm.conjE1 (by otype) (by otype) h4
    have hbB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h4)
    have hD1or2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h4))
    have h4tail := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h4))
    have hsD := Thm.conjE1 (by otype) (by otype) h4tail
    have hsB := Thm.conjE2 (by otype) (by otype) h4tail
    have hbD' := BaseTyOK_lift1_at (by otype : Tm env Γc2 (fst (div 7 (.bvar 21))))
      (by otype : Tm env Γc2 (.bvar 19)) (by otype : Tm env Γc2 (.bvar 18)) (by otype : Tm env Γc2 (.bvar 17))
      (by otype : Tm env Γc2 (.bvar 16)) (by otype : Tm env Γc2 (.bvar 15)) (by otype : Tm env Γc2 (.bvar 14))
      (by otype : Tm env Γc2 (.bvar 13)) (by otype : Tm env Γc2 (.bvar 12)) (by otype : Tm env Γc2 (.bvar 11))
      (by otype : Tm env Γc2 (.bvar 10)) (by otype : Tm env Γc2 (.bvar 9)) (by otype : Tm env Γc2 (.bvar 8)) hsh hlek hler hlev hbD
    have hsh1 : Thm env Γc2 (S (.bvar 17) ≤ₒ stSh (extSt (fst (div 7 (.bvar 21))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8)))) := by
      unfold extSt; orw_ [stSh_pack, stSh_pack]; exact succ_le_succ (by otype) (by otype) hsh
    have hlek1 : Thm env Γc2 (S (.bvar 17) ≤ₒ lenListT (stK (extSt (fst (div 7 (.bvar 21))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8))))) := by
      unfold extSt; orw_ [stK_pack, stK_pack, lenListT_cons, lenListT_liftListT]; exact succ_le_succ (by otype) (by otype) hlek
    have hler1 : Thm env Γc2 (S (.bvar 17) ≤ₒ lenListT (stR (extSt (fst (div 7 (.bvar 21))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8))))) := by
      unfold extSt; orw_ [stR_pack, stR_pack, lenListT_cons, lenListT_liftListT]; exact succ_le_succ (by otype) (by otype) hler
    have hlev1 : Thm env Γc2 (S (.bvar 17) ≤ₒ lenListT (stV (extSt (fst (div 7 (.bvar 21))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8))))) := by
      unfold extSt; orw_ [stV_pack, stV_pack, lenListT_cons]; exact succ_le_succ (by otype) (by otype) hlev
    have hstE_eta := packSt_eta (by otype : Tm env Γc2 (extSt (fst (div 7 (.bvar 21))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8))))
    have hbB' := BaseTyOK_lift1_at (by otype : Tm env Γc2 (snd (div 7 (.bvar 21))))
      (by otype : Tm env Γc2 (S (pair (domT (fst (div 7 (.bvar 21))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8))) (.bvar 19))))
      (by otype : Tm env Γc2 (.bvar 18)) (STy (by otype : Tm env Γc2 (.bvar 17))) (by otype : Tm env Γc2 (.bvar 16))
      (by otype : Tm env Γc2 (liftT (lit 1) (.bvar 15) zero)) (by otype : Tm env Γc2 (liftT (lit 1) (.bvar 14) zero)) (by otype : Tm env Γc2 (.bvar 13))
      (by otype : Tm env Γc2 (stγ (extSt (fst (div 7 (.bvar 21))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8)))))
      (by otype : Tm env Γc2 (stK (extSt (fst (div 7 (.bvar 21))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8)))))
      (by otype : Tm env Γc2 (stR (extSt (fst (div 7 (.bvar 21))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8)))))
      (by otype : Tm env Γc2 (stV (extSt (fst (div 7 (.bvar 21))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8)))))
      (by otype : Tm env Γc2 (stSh (extSt (fst (div 7 (.bvar 21))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8)))))
      hsh1 hlek1 hler1 hlev1 (by orw_ [← hstE_eta]; exact hbB)
    have hbB'' : Thm env Γc2 (BaseTyOK
        (S (pair (domT (liftT (lit 1) (fst (div 7 (.bvar 21))) (.bvar 17))
            (packSt (insLvlT (.bvar 16) (.bvar 17) (.bvar 12)) (insExprT (.bvar 17) (.bvar 15) (liftListT (lit 1) (.bvar 17) (.bvar 11)))
              (insExprT (.bvar 17) (.bvar 14) (liftListT (lit 1) (.bvar 17) (.bvar 10))) (insExprT (.bvar 17) (.bvar 13) (.bvar 9)) (S (.bvar 8))))
          (insCtxT (.bvar 18) (.bvar 19) (.bvar 17))))
        (liftT (lit 1) (snd (div 7 (.bvar 21))) (S (.bvar 17)))
        (extSt (liftT (lit 1) (fst (div 7 (.bvar 21))) (.bvar 17))
          (packSt (insLvlT (.bvar 16) (.bvar 17) (.bvar 12)) (insExprT (.bvar 17) (.bvar 15) (liftListT (lit 1) (.bvar 17) (.bvar 11)))
            (insExprT (.bvar 17) (.bvar 14) (liftListT (lit 1) (.bvar 17) (.bvar 10))) (insExprT (.bvar 17) (.bvar 13) (.bvar 9)) (S (.bvar 8))))) := by
      orw_ [hins_cons, hext_eq]; exact hbB'
    have sD0 := Thm.allE ih (by otype : Tm env Γc2 (fst (div 7 (.bvar 21))))
    onorm_c at sD0
    have sD1 := Thm.allE (Thm.allE (Thm.allE (sD0.mp hltD)
      (by otype : Tm env Γc2 (.bvar 19))) (by otype : Tm env Γc2 (.bvar 18))) (by otype : Tm env Γc2 (.bvar 17))
    onorm_c at sD1
    have sD2 := Thm.allE (Thm.allE (Thm.allE sD1
      (by otype : Tm env Γc2 (.bvar 16))) (by otype : Tm env Γc2 (.bvar 15))) (by otype : Tm env Γc2 (.bvar 14))
    onorm_c at sD2
    have sD3 := Thm.allE (Thm.allE (Thm.allE sD2
      (by otype : Tm env Γc2 (.bvar 13))) (by otype : Tm env Γc2 (.bvar 12))) (by otype : Tm env Γc2 (.bvar 11))
    onorm_c at sD3
    have sD := Thm.allE (Thm.allE (Thm.allE sD3
      (by otype : Tm env Γc2 (.bvar 10))) (by otype : Tm env Γc2 (.bvar 9))) (by otype : Tm env Γc2 (.bvar 8))
    onorm_c at sD
    have sB0 := Thm.allE ih (by otype : Tm env Γc2 (snd (div 7 (.bvar 21))))
    onorm_c at sB0
    have sB1 := Thm.allE (Thm.allE (Thm.allE (sB0.mp hltB)
      (by otype : Tm env Γc2 (S (pair (domT (fst (div 7 (.bvar 21))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8))) (.bvar 19)))))
      (by otype : Tm env Γc2 (.bvar 18))) (STy (by otype : Tm env Γc2 (.bvar 17)))
    onorm_c at sB1
    have sB2 := Thm.allE (Thm.allE (Thm.allE sB1
      (by otype : Tm env Γc2 (.bvar 16))) (by otype : Tm env Γc2 (liftT (lit 1) (.bvar 15) zero)))
      (by otype : Tm env Γc2 (liftT (lit 1) (.bvar 14) zero))
    onorm_c at sB2
    have sB3 := Thm.allE (Thm.allE (Thm.allE sB2
      (by otype : Tm env Γc2 (.bvar 13)))
      (by otype : Tm env Γc2 (stγ (extSt (fst (div 7 (.bvar 21))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8))))))
      (by otype : Tm env Γc2 (stK (extSt (fst (div 7 (.bvar 21))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8)))))
    onorm_c at sB3
    have sB := Thm.allE (Thm.allE (Thm.allE sB3
      (by otype : Tm env Γc2 (stR (extSt (fst (div 7 (.bvar 21))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8))))))
      (by otype : Tm env Γc2 (stV (extSt (fst (div 7 (.bvar 21))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8))))))
      (by otype : Tm env Γc2 (stSh (extSt (fst (div 7 (.bvar 21))) (packSt (.bvar 12) (.bvar 11) (.bvar 10) (.bvar 9) (.bvar 8)))))
    onorm_c at sB
    have hsD' := ((((sD.mp hsh).mp hlek).mp hler).mp hlev).mp hsD
    have hsB' : Thm env Γc2 (SmallTyOK
        (liftT (lit 1) (snd (div 7 (.bvar 21))) (S (.bvar 17)))
        (S (pair (domT (liftT (lit 1) (fst (div 7 (.bvar 21))) (.bvar 17))
            (packSt (insLvlT (.bvar 16) (.bvar 17) (.bvar 12)) (insExprT (.bvar 17) (.bvar 15) (liftListT (lit 1) (.bvar 17) (.bvar 11)))
              (insExprT (.bvar 17) (.bvar 14) (liftListT (lit 1) (.bvar 17) (.bvar 10))) (insExprT (.bvar 17) (.bvar 13) (.bvar 9)) (S (.bvar 8))))
          (insCtxT (.bvar 18) (.bvar 19) (.bvar 17))))
        (extSt (liftT (lit 1) (fst (div 7 (.bvar 21))) (.bvar 17))
          (packSt (insLvlT (.bvar 16) (.bvar 17) (.bvar 12)) (insExprT (.bvar 17) (.bvar 15) (liftListT (lit 1) (.bvar 17) (.bvar 11)))
            (insExprT (.bvar 17) (.bvar 14) (liftListT (lit 1) (.bvar 17) (.bvar 10))) (insExprT (.bvar 17) (.bvar 13) (.bvar 9)) (S (.bvar 8))))) := by
      orw_ [hins_cons, hext_eq]
      exact ((((sB.mp hsh1).mp hlek1).mp hler1).mp hlev1).mp (by orw_ [← hstE_eta]; exact hsB)
    have hD1or2' : Thm env Γc2 ((flevelT (liftT (lit 1) (fst (div 7 (.bvar 21))) (.bvar 17))
        (stγ (packSt (insLvlT (.bvar 16) (.bvar 17) (.bvar 12)) (insExprT (.bvar 17) (.bvar 15) (liftListT (lit 1) (.bvar 17) (.bvar 11)))
          (insExprT (.bvar 17) (.bvar 14) (liftListT (lit 1) (.bvar 17) (.bvar 10))) (insExprT (.bvar 17) (.bvar 13) (.bvar 9)) (S (.bvar 8)))) =ₒ lit 1) ∨ₒ
        (flevelT (liftT (lit 1) (fst (div 7 (.bvar 21))) (.bvar 17))
        (stγ (packSt (insLvlT (.bvar 16) (.bvar 17) (.bvar 12)) (insExprT (.bvar 17) (.bvar 15) (liftListT (lit 1) (.bvar 17) (.bvar 11)))
          (insExprT (.bvar 17) (.bvar 14) (liftListT (lit 1) (.bvar 17) (.bvar 10))) (insExprT (.bvar 17) (.bvar 13) (.bvar 9)) (S (.bvar 8)))) =ₒ lit 2)) := by
      orw_ [hfl_D]; exact hD1or2
    exact Thm.conjI (by otype) (by otype) hbD'
      (Thm.conjI (by otype) (by otype) hbB''
        (Thm.conjI (by otype) (by otype) hD1or2'
          (Thm.conjI (by otype) (by otype) hsD' hsB')))
  · ointro_c; ointro_c hm5S
    refine SmallTyOK_of_ne5 (by otype) (by otype) (by otype) ?_
    ointro_c hm5; olift_c hm5S
    orw_ [mod7_liftT (litTy 1) (by otype) (by otype)] at hm5
    orw_ [hm5, eqzT_eq_zero_of_eq (litTy 5) (litTy 5) (Thm.refl (litTy 5))] at hm5S
    exact (succ_ne_zero (by otype)).mp (osymm hm5S)

theorem SmallTyOK_lift1_ext {A D Δ st : VExpr}
    (hA : Tm env Γ A) (hD : Tm env Γ D) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st)
    (hok : Thm env Γ (SmallTyOK A Δ st)) :
    Thm env Γ (SmallTyOK (liftT (lit 1) A zero) (S (pair (domT D st) Δ)) (extSt D st)) := by
  have hst_eta := packSt_eta hst
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
    (SmallTyOK_lift1_at_c (env := env)).weak0 hA) hΔ) (by otype : Tm env Γ (domT D st))) Obj.zeroTy)
    (by otype : Tm env Γ (sub (flevelT D (stγ st)) (lit 1)))) (bvarETy Obj.zeroTy)) truePredCodeTy) param0CodeTy)
    (by otype : Tm env Γ (stγ st))) (by otype : Tm env Γ (stK st))) (by otype : Tm env Γ (stR st))) (by otype : Tm env Γ (stV st))) (by otype : Tm env Γ (stSh st))
  onorm_c at s
  have hres := ((((s.mp (zero_le (by otype))).mp (zero_le (by otype))).mp (zero_le (by otype))).mp (zero_le (by otype))).mp (by orw_ [← hst_eta]; exact hok)
  have heq_ctx := insCtxT_zero (by otype : Tm env Γ (domT D st)) hΔ
  have heq_st : Thm env Γ (packSt (insLvlT (sub (flevelT D (stγ st)) (lit 1)) zero (stγ st))
      (insExprT zero (bvarE zero) (liftListT (lit 1) zero (stK st)))
      (insExprT zero truePredCode (liftListT (lit 1) zero (stR st)))
      (insExprT zero param0Code (stV st)) (S (stSh st)) =ₒ extSt D st) := by
    unfold extSt
    orw_ [insLvlT_zero (by otype) (by otype), insExprT_zero (bvarETy Obj.zeroTy) (by otype),
      insExprT_zero truePredCodeTy (by otype), insExprT_zero param0CodeTy (by otype)]
  orw_ [heq_ctx, heq_st] at hres; exact hres

theorem BaseTyOK_lift1_ext {A D Δ st : VExpr}
    (hA : Tm env Γ A) (hD : Tm env Γ D) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st)
    (hb : Thm env Γ (BaseTyOK Δ A st)) :
    Thm env Γ (BaseTyOK (S (pair (domT D st) Δ)) (liftT (lit 1) A zero) (extSt D st)) := by
  have hst_eta := packSt_eta hst
  have hres := BaseTyOK_lift1_at hA hΔ (by otype : Tm env Γ (domT D st)) Obj.zeroTy
    (by otype : Tm env Γ (sub (flevelT D (stγ st)) (lit 1))) (bvarETy Obj.zeroTy) truePredCodeTy param0CodeTy
    (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (stK st)) (by otype : Tm env Γ (stR st)) (by otype : Tm env Γ (stV st)) (by otype : Tm env Γ (stSh st))
    (zero_le (by otype)) (zero_le (by otype)) (zero_le (by otype)) (zero_le (by otype)) (by orw_ [← hst_eta]; exact hb)
  have heq_ctx := insCtxT_zero (by otype : Tm env Γ (domT D st)) hΔ
  have heq_st : Thm env Γ (packSt (insLvlT (sub (flevelT D (stγ st)) (lit 1)) zero (stγ st))
      (insExprT zero (bvarE zero) (liftListT (lit 1) zero (stK st)))
      (insExprT zero truePredCode (liftListT (lit 1) zero (stR st)))
      (insExprT zero param0Code (stV st)) (S (stSh st)) =ₒ extSt D st) := by
    unfold extSt
    orw_ [insLvlT_zero (by otype) (by otype), insExprT_zero (bvarETy Obj.zeroTy) (by otype),
      insExprT_zero truePredCodeTy (by otype), insExprT_zero param0CodeTy (by otype)]
  orw_ [heq_ctx, heq_st] at hres; exact hres

theorem SmallTyOK_lift1_ext_X {A D X Δ st : VExpr}
    (hA : Tm env Γ A) (hD : Tm env Γ D) (hX : Tm env Γ X) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st)
    (hok : Thm env Γ (SmallTyOK A Δ st)) :
    Thm env Γ (SmallTyOK (liftT (lit 1) A zero) (S (pair X Δ)) (extSt D st)) := by
  have hst_eta := packSt_eta hst
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
    (SmallTyOK_lift1_at_c (env := env)).weak0 hA) hΔ) hX) Obj.zeroTy)
    (by otype : Tm env Γ (sub (flevelT D (stγ st)) (lit 1)))) (bvarETy Obj.zeroTy)) truePredCodeTy) param0CodeTy)
    (by otype : Tm env Γ (stγ st))) (by otype : Tm env Γ (stK st))) (by otype : Tm env Γ (stR st))) (by otype : Tm env Γ (stV st))) (by otype : Tm env Γ (stSh st))
  onorm_c at s
  have hres := ((((s.mp (zero_le (by otype))).mp (zero_le (by otype))).mp (zero_le (by otype))).mp (zero_le (by otype))).mp (by orw_ [← hst_eta]; exact hok)
  have heq_ctx := insCtxT_zero hX hΔ
  have heq_st : Thm env Γ (packSt (insLvlT (sub (flevelT D (stγ st)) (lit 1)) zero (stγ st))
      (insExprT zero (bvarE zero) (liftListT (lit 1) zero (stK st)))
      (insExprT zero truePredCode (liftListT (lit 1) zero (stR st)))
      (insExprT zero param0Code (stV st)) (S (stSh st)) =ₒ extSt D st) := by
    unfold extSt
    orw_ [insLvlT_zero (by otype) (by otype), insExprT_zero (bvarETy Obj.zeroTy) (by otype),
      insExprT_zero truePredCodeTy (by otype), insExprT_zero param0CodeTy (by otype)]
  orw_ [heq_ctx, heq_st] at hres; exact hres

theorem BaseTyOK_lift1_ext_X {A D X Δ st : VExpr}
    (hA : Tm env Γ A) (hD : Tm env Γ D) (hX : Tm env Γ X) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st)
    (hb : Thm env Γ (BaseTyOK Δ A st)) :
    Thm env Γ (BaseTyOK (S (pair X Δ)) (liftT (lit 1) A zero) (extSt D st)) := by
  have hst_eta := packSt_eta hst
  have hres := BaseTyOK_lift1_at hA hΔ hX Obj.zeroTy
    (by otype : Tm env Γ (sub (flevelT D (stγ st)) (lit 1))) (bvarETy Obj.zeroTy) truePredCodeTy param0CodeTy
    (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (stK st)) (by otype : Tm env Γ (stR st)) (by otype : Tm env Γ (stV st)) (by otype : Tm env Γ (stSh st))
    (zero_le (by otype)) (zero_le (by otype)) (zero_le (by otype)) (zero_le (by otype)) (by orw_ [← hst_eta]; exact hb)
  have heq_ctx := insCtxT_zero hX hΔ
  have heq_st : Thm env Γ (packSt (insLvlT (sub (flevelT D (stγ st)) (lit 1)) zero (stγ st))
      (insExprT zero (bvarE zero) (liftListT (lit 1) zero (stK st)))
      (insExprT zero truePredCode (liftListT (lit 1) zero (stR st)))
      (insExprT zero param0Code (stV st)) (S (stSh st)) =ₒ extSt D st) := by
    unfold extSt
    orw_ [insLvlT_zero (by otype) (by otype), insExprT_zero (bvarETy Obj.zeroTy) (by otype),
      insExprT_zero truePredCodeTy (by otype), insExprT_zero param0CodeTy (by otype)]
  orw_ [heq_ctx, heq_st] at hres; exact hres

private theorem inst_kr_rz_at {e a t k γ σk σr σv sh σk' σr' : VExpr}
    (he : Tm env Γ e) (ha : Tm env Γ a) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (hσk' : Tm env Γ σk') (hσr' : Tm env Γ σr')
    (hsh_le : Thm env Γ (k ≤ₒ sh))
    (hlek : Thm env Γ (k ≤ₒ lenListT σk)) (hler : Thm env Γ (k ≤ₒ lenListT σr)) (hlev : Thm env Γ (k ≤ₒ lenListT σv))
    (hsm : Thm env Γ (isLargeT (liftT k a zero) γ =ₒ zero))
    (hle1 : Thm env Γ (flevelT (liftT k a zero) γ ≤ₒ lit 1))
    (hac : Thm env Γ (AppCompatAll a))
    (hwf : Thm env Γ (∀ₒ v, instL1T t.lift v =ₒ t.lift))
    (hsk : Thm env Γ (instListT t k σk' =ₒ insExprT k (krT (liftT k a zero) (packSt γ σk σr σv sh)) σk))
    (hsr : Thm env Γ (instListT t k σr' =ₒ insExprT k truePredCode σr)) :
    let st := packSt γ σk σr σv sh
    let st' := packSt (insLvlT (flevelT (liftT k a zero) γ) k γ) σk' σr' (insExprT k param0Code σv) (S sh)
    Thm env Γ (flevelT (instT e a k) (stγ st) =ₒ flevelT e (stγ st')) ∧
    Thm env Γ (isLargeT (instT e a k) (stγ st) =ₒ isLargeT e (stγ st')) ∧
    Thm env Γ (krT (instT e a k) st =ₒ instT (krT e st') t k) ∧
    Thm env Γ (rzT (instT e a k) st =ₒ instT (rzT e st') t k) := by
  intro st st'
  have hfl : Thm env Γ (flevelT (instT e a k) (stγ st) =ₒ flevelT e (stγ st')) := by
    dsimp only [st, st']; orw_ [stγ_pack, stγ_pack]; exact flevelT_inst_ins_at he ha hk hγ
  have hlg : Thm env Γ (isLargeT (instT e a k) (stγ st) =ₒ isLargeT e (stγ st')) := by
    dsimp only [st, st']; orw_ [stγ_pack, stγ_pack]
    have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_inst_c (env := env)).weak0 he) ha) hk) hγ
    onorm_c at s; exact s.mp hsm
  have hrz_tp : Thm env Γ (rzT (liftT k a zero) st =ₒ truePredCode) :=
    rzT_eq_truePred_of_flevel_le1 (by otype) (by otype) (by dsimp only [st]; orw_ [stγ_pack]; exact hle1)
  have hvl_p0 : Thm env Γ (krLevelT (liftT k a zero) st =ₒ param0Code) :=
    krLevelT_eq_param0_of_flevel_le1 (by otype) (by otype) (by dsimp only [st]; orw_ [stγ_pack]; exact hle1)
  have hkr1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
    (krRzT_inst_c (env := env)).weak0 he) ha) hk) hγ) hσk) hσr) hσv) hsh
  onorm_c at hkr1
  have hkr1' := ((((hkr1.mp hlek).mp hler).mp hlev).mp hsm).mp hac
  orw_ [hrz_tp, hvl_p0] at hkr1'
  have hge := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
    (instT_krRzT_ge_c (env := env)).weak0 he) (by otype : Tm env Γ (insLvlT (flevelT (liftT k a zero) γ) k γ)))
    hσk') hσr') (by otype : Tm env Γ (insExprT k param0Code σv))) hsh) ht) hk
  onorm_c at hge
  have hge' := (hge.mp hsh_le).mp hwf
  orw_ [hsk, hsr] at hge'
  have hkr : Thm env Γ (krT (instT e a k) st =ₒ instT (krT e st') t k) := by
    have h1 := krT_congr_krRzT (by otype) (by otype) (by otype) (by otype) hkr1'
    exact Thm.trans (by otype) (by otype) (by otype) h1 (osymm (Thm.conjE1 (by otype) (by otype) hge'))
  have hrz : Thm env Γ (rzT (instT e a k) st =ₒ instT (rzT e st') t k) := by
    have h1 := rzT_congr_krRzT (by otype) (by otype) (by otype) (by otype) hkr1'
    exact Thm.trans (by otype) (by otype) (by otype) h1 (osymm (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hge')))
  exact ⟨hfl, hlg, hkr, hrz⟩

private theorem instT_pi_predTyCode {K t k : VExpr}
    (hK : Tm env Γ K) (ht : Tm env Γ t) (hk : Tm env Γ k) :
    Thm env Γ (instT (piE K predTyCode) t k =ₒ piE (instT K t k) predTyCode) := by
  unfold piE predTyCode
  orw_ [instT_forallE hK (numTTy _) ht hk,
    instT_closed_expr predTy 0 closed_predTy ht (STy hk) (zero_le (STy hk))]

private theorem BaseTyOK_inst_at {A a t k Δ' γ σk σr σv sh σk' σr' : VExpr}
    (hA : Tm env Γ A) (ha : Tm env Γ a) (ht : Tm env Γ t) (hk : Tm env Γ k) (hΔ' : Tm env Γ Δ')
    (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh)
    (hσk' : Tm env Γ σk') (hσr' : Tm env Γ σr')
    (hsh_le : Thm env Γ (k ≤ₒ sh))
    (hlek : Thm env Γ (k ≤ₒ lenListT σk)) (hler : Thm env Γ (k ≤ₒ lenListT σr)) (hlev : Thm env Γ (k ≤ₒ lenListT σv))
    (hsm : Thm env Γ (isLargeT (liftT k a zero) γ =ₒ zero))
    (hle1 : Thm env Γ (flevelT (liftT k a zero) γ ≤ₒ lit 1))
    (hac : Thm env Γ (AppCompatAll a))
    (hwf : Thm env Γ (∀ₒ v, instL1T t.lift v =ₒ t.lift))
    (hsk : Thm env Γ (instListT t k σk' =ₒ insExprT k (krT (liftT k a zero) (packSt γ σk σr σv sh)) σk))
    (hsr : Thm env Γ (instListT t k σr' =ₒ insExprT k truePredCode σr))
    (hsub : Thm env Γ (∀ₒ B, lookT Δ'.lift k.lift =ₒ S B →ₒ
      BDeriv natT (delCtxT t.lift Δ'.lift k.lift) (liftT k.lift t.lift zero) (liftT k.lift t.lift zero) (instT B t.lift k.lift)))
    (hb : Thm env Γ (BaseTyOK Δ' A (packSt (insLvlT (flevelT (liftT k a zero) γ) k γ) σk' σr' (insExprT k param0Code σv) (S sh)))) :
    Thm env Γ (BaseTyOK (delCtxT t Δ' k) (instT A a k) (packSt γ σk σr σv sh)) := by
  obtain ⟨hfl, hlg, hkr, hrz⟩ := inst_kr_rz_at hA ha ht hk hγ hσk hσr hσv hsh hσk' hσr' hsh_le hlek hler hlev hsm hle1 hac hwf hsk hsr
  unfold BaseTyOK at hb ⊢
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · ointro_c hf1; olift_c hfl; olift_c hkr; olift_c hsub; olift_c hb
    orw_ [hfl] at hf1
    have hbd := (Thm.conjE1 (by otype) (by otype) hb).mp hf1
    have hi := binst1 (by otype : Tm env _ t.lift) (by otype : Tm env _ k.lift) hbd hsub
    unfold predTyCode at hi ⊢
    orw_ [instT_closed_expr predTy 0 closed_predTy (by otype : Tm env _ t.lift) (by otype : Tm env _ k.lift) (zero_le (by otype))] at hi
    orw_ [hkr]; exact hi
  · ointro_c hf2; ointro_c hsmA; olift_c hfl; olift_c hfl; olift_c hlg; olift_c hlg
    olift_c hkr; olift_c hkr; olift_c hrz; olift_c hrz; olift_c hsub; olift_c hsub; olift_c hb; olift_c hb; olift_c hf2
    orw_ [hfl] at hf2; orw_ [hlg] at hsmA
    have hex := ((Thm.conjE2 (by otype) (by otype) hb).mp hf2).mp hsmA
    refine Thm.exE (by otype) hex ?_
    onorm_c; ointro_c hw; olift_c hkr; olift_c hkr; olift_c hrz; olift_c hrz; olift_c hsub; olift_c hsub
    let Γw := (fun {Γ} (_ : Thm env Γ _) => Γ) hw
    have hlu := Thm.conjE1 (by otype) (by otype) hw
    have hdk := binst1 (by otype : Tm env Γw t.lift.lift.lift.lift) (by otype : Tm env Γw k.lift.lift.lift.lift)
      (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw))
      (hsub.cast (by simp only [VExpr_lift_nr, obj_simp]))
    have hdr := binst1 (by otype : Tm env Γw t.lift.lift.lift.lift) (by otype : Tm env Γw k.lift.lift.lift.lift)
      (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw))
      (hsub.cast (by simp only [VExpr_lift_nr, obj_simp]))
    unfold sortE at hdk ⊢; orw_ [instT_sort] at hdk
    have hpiI := instT_pi_predTyCode
      (by otype : Tm env Γw (krT A.lift.lift.lift.lift (packSt (insLvlT (flevelT (liftT k.lift.lift.lift.lift a.lift.lift.lift.lift zero) γ.lift.lift.lift.lift) k.lift.lift.lift.lift γ.lift.lift.lift.lift) σk'.lift.lift.lift.lift σr'.lift.lift.lift.lift (insExprT k.lift.lift.lift.lift param0Code σv.lift.lift.lift.lift) (S sh.lift.lift.lift.lift))))
      (by otype : Tm env Γw t.lift.lift.lift.lift) (by otype : Tm env Γw k.lift.lift.lift.lift)
    orw_ [hpiI] at hdr
    refine Thm.exI (by otype) (by otype : Tm env Γw (.bvar 1)) ?_
    onorm_c; orw_ [hkr, hrz]
    exact Thm.conjI (by otype) (by otype) hlu (Thm.conjI (by otype) (by otype) hdk hdr)

private theorem domT_inst_of_eq {D a t k st st' : VExpr}
    (hD : Tm env Γ D) (ha : Tm env Γ a) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (hst : Tm env Γ st) (hst' : Tm env Γ st')
    (hfl : Thm env Γ (flevelT (instT D a k) (stγ st) =ₒ flevelT D (stγ st')))
    (hkr : Thm env Γ (krT (instT D a k) st =ₒ instT (krT D st') t k)) :
    Thm env Γ (domT (instT D a k) st =ₒ instT (domT D st') t k) := by
  unfold domT; orw_ [hfl, hkr]
  refine cases_zero_succ (by otype : Tm env Γ (sub (flevelT D (stγ st')) (lit 1))) (by otype)
    (by ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero, instT_trueST (by otype) (by otype)])
    (by ointro_c; ointro_c hS; orw_ [hS, ifzT_succ, ifzT_succ])

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 2048 in
private theorem SmallTyOK_inst_at_c :
    Thm env [] (∀ₒ A, ∀ₒ a, ∀ₒ t, ∀ₒ k, ∀ₒ Δ', ∀ₒ γ, ∀ₒ σk, ∀ₒ σr, ∀ₒ σv, ∀ₒ sh, ∀ₒ σk', ∀ₒ σr',
      k ≤ₒ sh →ₒ k ≤ₒ lenListT σk →ₒ k ≤ₒ lenListT σr →ₒ k ≤ₒ lenListT σv →ₒ
      isLargeT (liftT k a zero) γ =ₒ zero →ₒ
      flevelT (liftT k a zero) γ ≤ₒ lit 1 →ₒ
      AppCompatAll a →ₒ
      (∀ₒ v, instL1T t v =ₒ t) →ₒ
      instListT t k σk' =ₒ insExprT k (krT (liftT k a zero) (packSt γ σk σr σv sh)) σk →ₒ
      instListT t k σr' =ₒ insExprT k truePredCode σr →ₒ
      (∀ₒ B, lookT Δ' k =ₒ S B →ₒ
        BDeriv natT (delCtxT t Δ' k) (liftT k t zero) (liftT k t zero) (instT B t k)) →ₒ
      SmallTyOK (liftT k a zero) (delCtxT t Δ' k) (packSt γ σk σr σv sh) →ₒ
      SmallTyOK A Δ' (packSt (insLvlT (flevelT (liftT k a zero) γ) k γ) σk' σr' (insExprT k param0Code σv) (S sh)) →ₒ
      SmallTyOK (instT A a k) (delCtxT t Δ' k) (packSt γ σk σr σv sh)) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c
  ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
  ointro_c; ointro_c; ointro_c; ointro_c
  ointro_c hsh; ointro_c hlek; ointro_c hler; ointro_c hlev; ointro_c hsm; ointro_c hle1
  ointro_c hac; ointro_c hwf; ointro_c hsk; ointro_c hsr; ointro_c hsub; ointro_c haok; ointro_c hok
  -- ctx: 0:hok, 1:haok, 2:hsub, 3:hsr, 4:hsk, 5:hwf, 6:hac, 7:hle1, 8:hsm, 9:hlev, 10:hler, 11:hlek, 12:hsh,
  --      13:σr', 14:σk', 15:sh, 16:σv, 17:σr, 18:σk, 19:γ, 20:Δ', 21:k, 22:t, 23:a, 24:ih, 25:A
  have hspec := div_mod_spec7 hok (by otype : Tm env _ (.bvar 25))
  have hlt := Thm.conjE2 (by otype) (by otype) hspec
  refine cases_lt7_h (by otype) hlt (by otype)
    (fun h0 => by
      olift_c haok; onorm_c at h0 ⊢
      have heq := expr_decomp_bvar (by otype : Tm env _ (.bvar 26)) h0
      orw_ [heq]; unfold bvarE tagT; rw [lit_zero]; orw_ [add_zero]
      refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (div 7 (.bvar 26))) (by otype : Tm env _ (.bvar 22)))
        (fun hlti => by
          onorm_c at hlti ⊢; orw_ [instT_bvar_lt (by otype) (by otype) (by otype) hlti]
          exact SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (mod7_mul7_ne5 (by otype)))
        (fun hgei => by
          olift_c haok; onorm_c at hgei ⊢
          refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (by otype) hgei)
            (fun heqi => by olift_c haok; onorm_c at heqi ⊢; orw_ [← heqi, instT_bvar_eq]; exact haok)
            (fun hgti => by
              onorm_c at hgti ⊢; orw_ [instT_bvar_gt (by otype) (by otype) (by otype) hgti]
              exact SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (mod7_mul7_ne5 (by otype)))))
    (fun h1 => by
      onorm_c at h1 ⊢; have heq := expr_decomp_sort (by otype : Tm env _ (.bvar 26)) h1
      orw_ [heq]; unfold sortE tagT; orw_ [instT_sort]
      exact SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (mod7_tag_ne 1 5 (by decide) (by decide) (by decide) (by otype)))
    (fun h2 => by
      onorm_c at h2 ⊢; have heq := expr_decomp_const (by otype : Tm env _ (.bvar 26)) h2
      orw_ [heq]; unfold constE tagT; orw_ [instT_const]
      exact SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (mod7_tag_ne 2 5 (by decide) (by decide) (by decide) (by otype)))
    (fun h3 => by
      onorm_c at h3 ⊢; have heq := expr_decomp_app (by otype : Tm env _ (.bvar 26)) h3
      orw_ [heq]; unfold appE tagT; orw_ [instT_app]
      exact SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (mod7_tag_ne 3 5 (by decide) (by decide) (by decide) (by otype)))
    (fun h4 => by
      onorm_c at h4 ⊢; have heq := expr_decomp_lam (by otype : Tm env _ (.bvar 26)) h4
      orw_ [heq]; unfold lamE tagT; orw_ [instT_lam]
      exact SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (mod7_tag_ne 4 5 (by decide) (by decide) (by decide) (by otype)))
    (fun h5 => by
      olift_c ih; olift_c hsh; olift_c hlek; olift_c hler; olift_c hlev; olift_c hsm; olift_c hle1
      olift_c hac; olift_c hwf; olift_c hsk; olift_c hsr; olift_c hsub; olift_c haok; olift_c hok
      onorm_c at h5 ⊢
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h5
      have hpi := expr_decomp_pi (by otype : Tm env Γc (.bvar 26)) h5
      have hltD := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) (tag7_sub_lt (by decide) (by decide) (by otype : Tm env Γc (.bvar 26)) h5)
      have hltB := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (tag7_sub_lt (by decide) (by decide) (by otype : Tm env Γc (.bvar 26)) h5)
      orw_ [hpi] at hok; orw_ [hpi]
      have hip : Thm env Γc (instT (piE (fst (div 7 (.bvar 26))) (snd (div 7 (.bvar 26)))) (.bvar 24) (.bvar 22) =ₒ
          piE (instT (fst (div 7 (.bvar 26))) (.bvar 24) (.bvar 22)) (instT (snd (div 7 (.bvar 26))) (.bvar 24) (S (.bvar 22)))) := by
        unfold piE tagT; exact instT_forallE (by otype) (by otype) (by otype) (by otype)
      orw_ [hip]
      have hpi_ok := SmallTyOK_pi_mp (by otype : Tm env Γc (fst (div 7 (.bvar 26)))) (by otype : Tm env Γc (snd (div 7 (.bvar 26))))
        (by otype : Tm env Γc (.bvar 21))
        (by otype : Tm env Γc (packSt (insLvlT (flevelT (liftT (.bvar 22) (.bvar 24) zero) (.bvar 20)) (.bvar 22) (.bvar 20)) (.bvar 15) (.bvar 14) (insExprT (.bvar 22) param0Code (.bvar 17)) (S (.bvar 16)))) hok
      refine SmallTyOK_pi_mpr (by otype : Tm env Γc (instT (fst (div 7 (.bvar 26))) (.bvar 24) (.bvar 22)))
        (by otype : Tm env Γc (instT (snd (div 7 (.bvar 26))) (.bvar 24) (S (.bvar 22))))
        (by otype : Tm env Γc (delCtxT (.bvar 23) (.bvar 21) (.bvar 22)))
        (by otype : Tm env Γc (packSt (.bvar 20) (.bvar 19) (.bvar 18) (.bvar 17) (.bvar 16))) ?_
      obtain ⟨hfl_p, hlg_p, _, _⟩ := inst_kr_rz_at
        (by otype : Tm env Γc (piE (fst (div 7 (.bvar 26))) (snd (div 7 (.bvar 26)))))
        (by otype : Tm env Γc (.bvar 24)) (by otype : Tm env Γc (.bvar 23)) (by otype : Tm env Γc (.bvar 22))
        (by otype : Tm env Γc (.bvar 20)) (by otype : Tm env Γc (.bvar 19)) (by otype : Tm env Γc (.bvar 18))
        (by otype : Tm env Γc (.bvar 17)) (by otype : Tm env Γc (.bvar 16))
        (by otype : Tm env Γc (.bvar 15)) (by otype : Tm env Γc (.bvar 14))
        hsh hlek hler hlev hsm hle1 hac hwf hsk hsr
      obtain ⟨hfl_D, _, hkr_D, _⟩ := inst_kr_rz_at
        (by otype : Tm env Γc (fst (div 7 (.bvar 26))))
        (by otype : Tm env Γc (.bvar 24)) (by otype : Tm env Γc (.bvar 23)) (by otype : Tm env Γc (.bvar 22))
        (by otype : Tm env Γc (.bvar 20)) (by otype : Tm env Γc (.bvar 19)) (by otype : Tm env Γc (.bvar 18))
        (by otype : Tm env Γc (.bvar 17)) (by otype : Tm env Γc (.bvar 16))
        (by otype : Tm env Γc (.bvar 15)) (by otype : Tm env Γc (.bvar 14))
        hsh hlek hler hlev hsm hle1 hac hwf hsk hsr
      have hD0_ty : Tm env Γc (fst (div 7 (.bvar 26))) := by otype
      have hst0_ty : Tm env Γc (packSt (.bvar 20) (.bvar 19) (.bvar 18) (.bvar 17) (.bvar 16)) := by otype
      have hst0'_ty : Tm env Γc (packSt (insLvlT (flevelT (liftT (.bvar 22) (.bvar 24) zero) (.bvar 20)) (.bvar 22) (.bvar 20)) (.bvar 15) (.bvar 14) (insExprT (.bvar 22) param0Code (.bvar 17)) (S (.bvar 16))) := by otype
      have hdom_eq := domT_inst_of_eq hD0_ty (by otype : Tm env Γc (.bvar 24))
        (by otype : Tm env Γc (.bvar 23)) (by otype : Tm env Γc (.bvar 22))
        hst0_ty hst0'_ty hfl_D hkr_D
      have hdel_cons : Thm env Γc (S (pair (domT (instT (fst (div 7 (.bvar 26))) (.bvar 24) (.bvar 22)) (packSt (.bvar 20) (.bvar 19) (.bvar 18) (.bvar 17) (.bvar 16))) (delCtxT (.bvar 23) (.bvar 21) (.bvar 22))) =ₒ
          delCtxT (.bvar 23) (S (pair (domT (fst (div 7 (.bvar 26))) (packSt (insLvlT (flevelT (liftT (.bvar 22) (.bvar 24) zero) (.bvar 20)) (.bvar 22) (.bvar 20)) (.bvar 15) (.bvar 14) (insExprT (.bvar 22) param0Code (.bvar 17)) (S (.bvar 16)))) (.bvar 21))) (S (.bvar 22))) := by
        orw_ [hdom_eq, delCtxT_cons_succ (by otype : Tm env Γc (.bvar 23))
          (domTTy hD0_ty hst0'_ty) (by otype : Tm env Γc (.bvar 21)) (by otype : Tm env Γc (.bvar 22))]
      ointro_c hns; ointro_c hdisj
      olift_c ih; olift_c ih
      olift_c hsh; olift_c hsh; olift_c hlek; olift_c hlek; olift_c hler; olift_c hler; olift_c hlev; olift_c hlev
      olift_c hsm; olift_c hsm; olift_c hle1; olift_c hle1; olift_c hac; olift_c hac; olift_c hwf; olift_c hwf
      olift_c hsk; olift_c hsk; olift_c hsr; olift_c hsr; olift_c hsub; olift_c hsub; olift_c haok; olift_c haok; olift_c hns
      let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hdisj
      have hltD : Thm env Γ2 _ := hltD.weak.weak; onorm_c at hltD
      have hltB : Thm env Γ2 _ := hltB.weak.weak; onorm_c at hltB
      have hpi_ok : Thm env Γ2 _ := hpi_ok.weak.weak; onorm_c at hpi_ok
      have hfl_p : Thm env Γ2 _ := hfl_p.weak.weak; onorm_c at hfl_p
      have hlg_p : Thm env Γ2 _ := hlg_p.weak.weak; onorm_c at hlg_p
      have hfl_D : Thm env Γ2 _ := hfl_D.weak.weak; onorm_c at hfl_D
      have hip : Thm env Γ2 _ := hip.weak.weak; onorm_c at hip
      have hdel_cons : Thm env Γ2 _ := hdel_cons.weak.weak; onorm_c at hdel_cons
      have hnsD := NoLargeSortT_of_instT (by otype : Tm env Γ2 (fst (div 7 (.bvar 28))))
        (by otype : Tm env Γ2 (.bvar 26)) (by otype : Tm env Γ2 (.bvar 24)) hns
      orw_ [← hip, hfl_p, hlg_p] at hdisj
      have h4 := (hpi_ok.mp hnsD).mp hdisj
      have hbD := Thm.conjE1 (by otype) (by otype) h4
      have hbB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h4)
      have hD1or2 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h4))
      have h4tail := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h4))
      have hsD := Thm.conjE1 (by otype) (by otype) h4tail
      have hsB := Thm.conjE2 (by otype) (by otype) h4tail
      have hbD' := BaseTyOK_inst_at
        (by otype : Tm env Γ2 (fst (div 7 (.bvar 28))))
        (by otype : Tm env Γ2 (.bvar 26)) (by otype : Tm env Γ2 (.bvar 25)) (by otype : Tm env Γ2 (.bvar 24))
        (by otype : Tm env Γ2 (.bvar 23)) (by otype : Tm env Γ2 (.bvar 22)) (by otype : Tm env Γ2 (.bvar 21))
        (by otype : Tm env Γ2 (.bvar 20)) (by otype : Tm env Γ2 (.bvar 19)) (by otype : Tm env Γ2 (.bvar 18))
        (by otype : Tm env Γ2 (.bvar 17)) (by otype : Tm env Γ2 (.bvar 16))
        hsh hlek hler hlev hsm hle1 hac hwf hsk hsr hsub hbD
      -- Build the stepped invariants at `S k` for `B`
      let D0 := fst (div 7 (.bvar 28))
      let D0i := instT D0 (.bvar 26) (.bvar 24)
      let st0 := packSt (.bvar 22) (.bvar 21) (.bvar 20) (.bvar 19) (.bvar 18)
      let st0' := packSt (insLvlT (flevelT (liftT (.bvar 24) (.bvar 26) zero) (.bvar 22)) (.bvar 24) (.bvar 22)) (.bvar 17) (.bvar 16) (insExprT (.bvar 24) param0Code (.bvar 19)) (S (.bvar 18))
      let st1 := extSt D0i st0
      let st1' := extSt D0 st0'
      have hb26 : Tm env Γ2 (.bvar 26) := by otype
      have hb25 : Tm env Γ2 (.bvar 25) := by otype
      have hb24 : Tm env Γ2 (.bvar 24) := by otype
      have hb23 : Tm env Γ2 (.bvar 23) := by otype
      have hb22 : Tm env Γ2 (.bvar 22) := by otype
      have hb21 : Tm env Γ2 (.bvar 21) := by otype
      have hb20 : Tm env Γ2 (.bvar 20) := by otype
      have hb19 : Tm env Γ2 (.bvar 19) := by otype
      have hb18 : Tm env Γ2 (.bvar 18) := by otype
      have hb17 : Tm env Γ2 (.bvar 17) := by otype
      have hb16 : Tm env Γ2 (.bvar 16) := by otype
      have hD0_t : Tm env Γ2 D0 := by dsimp only [D0]; otype
      have hD0i_t : Tm env Γ2 D0i := by dsimp only [D0i]; exact instTTy hD0_t hb26 hb24
      have hst0_t : Tm env Γ2 st0 := by dsimp only [st0]; exact packStTy hb22 hb21 hb20 hb19 hb18
      have hst0'_t : Tm env Γ2 st0' := by dsimp only [st0']; exact packStTy (insLvlTTy (flevelTTy (liftTTy hb24 hb26 Obj.zeroTy) hb22) hb24 hb22) hb17 hb16 (insExprTTy hb24 param0CodeTy hb19) (STy hb18)
      have hst1_t : Tm env Γ2 st1 := by dsimp only [st1]; exact extStTy hD0i_t hst0_t
      have hst1'_t : Tm env Γ2 st1' := by dsimp only [st1']; exact extStTy hD0_t hst0'_t
      have hlift_Sk : Thm env Γ2 (liftT (S (.bvar 24)) (.bvar 26) zero =ₒ liftT (lit 1) (liftT (.bvar 24) (.bvar 26) zero) zero) :=
        osymm (liftT_liftT_absorb hb24 hb26 Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (addTy Obj.zeroTy hb24)))
      have hγ1 : Thm env Γ2 (stγ st1 =ₒ S (pair (sub (flevelT D0i (.bvar 22)) (lit 1)) (.bvar 22))) := by
        dsimp only [st1, st0]; unfold extSt; orw_ [stγ_pack, stγ_pack]
      have hfl_a1 : Thm env Γ2 (flevelT (liftT (S (.bvar 24)) (.bvar 26) zero) (stγ st1) =ₒ flevelT (liftT (.bvar 24) (.bvar 26) zero) (.bvar 22)) := by
        orw_ [hlift_Sk, hγ1, flevelT_lift1_zero (liftTTy hb24 hb26 Obj.zeroTy) (subTy (flevelTTy hD0i_t hb22) (litTy 1)) hb22]
      have hsm1 : Thm env Γ2 (isLargeT (liftT (S (.bvar 24)) (.bvar 26) zero) (stγ st1) =ₒ zero) := by
        orw_ [hlift_Sk, hγ1, isLargeT_lift1_zero (liftTTy hb24 hb26 Obj.zeroTy) (subTy (flevelTTy hD0i_t hb22) (litTy 1)) hb22, hsm]
      have hle1_1 : Thm env Γ2 (flevelT (liftT (S (.bvar 24)) (.bvar 26) zero) (stγ st1) ≤ₒ lit 1) := by
        orw_ [hfl_a1]; exact hle1
      have hsh1 : Thm env Γ2 (S (.bvar 24) ≤ₒ stSh st1) := by dsimp only [st1, st0]; unfold extSt; orw_ [stSh_pack, stSh_pack]; exact succ_le_succ hb24 hb18 hsh
      have hlek1 : Thm env Γ2 (S (.bvar 24) ≤ₒ lenListT (stK st1)) := by
        dsimp only [st1, st0]; unfold extSt; orw_ [stK_pack, stK_pack, lenListT_cons (bvarETy Obj.zeroTy) (liftListTTy (litTy 1) Obj.zeroTy hb21), lenListT_liftListT (litTy 1) Obj.zeroTy hb21]; exact succ_le_succ hb24 (lenListTTy hb21) hlek
      have hler1 : Thm env Γ2 (S (.bvar 24) ≤ₒ lenListT (stR st1)) := by
        dsimp only [st1, st0]; unfold extSt; orw_ [stR_pack, stR_pack, lenListT_cons truePredCodeTy (liftListTTy (litTy 1) Obj.zeroTy hb20), lenListT_liftListT (litTy 1) Obj.zeroTy hb20]; exact succ_le_succ hb24 (lenListTTy hb20) hler
      have hlev1 : Thm env Γ2 (S (.bvar 24) ≤ₒ lenListT (stV st1)) := by
        dsimp only [st1, st0]; unfold extSt; orw_ [stV_pack, stV_pack, lenListT_cons param0CodeTy hb19]; exact succ_le_succ hb24 (lenListTTy hb19) hlev
      have hsk1 : Thm env Γ2 (instListT (.bvar 25) (S (.bvar 24)) (stK st1') =ₒ
          insExprT (S (.bvar 24)) (krT (liftT (S (.bvar 24)) (.bvar 26) zero) (packSt (stγ st1) (stK st1) (stR st1) (stV st1) (stSh st1))) (stK st1)) := by
        orw_ [← packSt_eta hst1_t, hlift_Sk]
        have hke := krT_lift1_ext (liftTTy hb24 hb26 Obj.zeroTy) hD0i_t hst0_t
        dsimp only [st1]
        orw_ [hke]
        dsimp only [st1', st0, st0']; unfold extSt
        orw_ [stK_pack, stK_pack, stK_pack, stK_pack,
          instListT_cons hb25 (STy hb24) (bvarETy Obj.zeroTy) (liftListTTy (litTy 1) Obj.zeroTy hb17),
          instT_bvarE_lt Obj.zeroTy hb25 (STy hb24) (zero_lt_succ hb24),
          instListT_liftListT_lo hb17 hb25 Obj.zeroTy hb24 (zero_le hb24),
          hsk, liftListT_insExprT (litTy 1) Obj.zeroTy hb24 (krTTy (liftTTy hb24 hb26 Obj.zeroTy) hst0_t) hb21,
          insExprT_succ_cons hb24 (liftTTy (litTy 1) (krTTy (liftTTy hb24 hb26 Obj.zeroTy) hst0_t) Obj.zeroTy) (bvarETy Obj.zeroTy) (liftListTTy (litTy 1) Obj.zeroTy hb21)]
      have hsr1 : Thm env Γ2 (instListT (.bvar 25) (S (.bvar 24)) (stR st1') =ₒ insExprT (S (.bvar 24)) truePredCode (stR st1)) := by
        have htp : Thm env Γ2 (instT truePredCode (.bvar 25) (S (.bvar 24)) =ₒ truePredCode) := by
          unfold truePredCode; exact instT_closed_expr truePred 0 closed_truePred hb25 (STy hb24) (zero_le (STy hb24))
        have htl : Thm env Γ2 (liftT (lit 1) truePredCode zero =ₒ truePredCode) := by
          unfold truePredCode; exact liftT_closed_expr truePred 0 closed_truePred (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)
        dsimp only [st1, st1', st0, st0']; unfold extSt
        orw_ [stR_pack, stR_pack, stR_pack, stR_pack,
          instListT_cons hb25 (STy hb24) truePredCodeTy (liftListTTy (litTy 1) Obj.zeroTy hb16),
          htp,
          instListT_liftListT_lo hb16 hb25 Obj.zeroTy hb24 (zero_le hb24),
          hsr, liftListT_insExprT (litTy 1) Obj.zeroTy hb24 truePredCodeTy hb20,
          htl,
          insExprT_succ_cons hb24 truePredCodeTy truePredCodeTy (liftListTTy (litTy 1) Obj.zeroTy hb20)]
      have hst1'_eq : Thm env Γ2 (st1' =ₒ
          packSt (insLvlT (flevelT (liftT (S (.bvar 24)) (.bvar 26) zero) (stγ st1)) (S (.bvar 24)) (stγ st1))
            (stK st1') (stR st1') (insExprT (S (.bvar 24)) param0Code (stV st1)) (S (stSh st1))) := by
        have hfl_D' := hfl_D
        orw_ [stγ_pack, stγ_pack] at hfl_D'
        have hD0_u : Tm env Γ2 (fst (div 7 (.bvar 28))) := hD0_t
        have hinsL := insLvlT_succ_cons (flevelTTy (liftTTy hb24 hb26 Obj.zeroTy) hb22) hb24
          (subTy (flevelTTy (instTTy hD0_u hb26 hb24) hb22) (litTy 1)) hb22
        have hγ_1' : Thm env Γ2 (stγ st1' =ₒ S (pair (sub (flevelT (fst (div 7 (.bvar 28))) (insLvlT (flevelT (liftT (.bvar 24) (.bvar 26) zero) (.bvar 22)) (.bvar 24) (.bvar 22))) (lit 1))
            (insLvlT (flevelT (liftT (.bvar 24) (.bvar 26) zero) (.bvar 22)) (.bvar 24) (.bvar 22)))) := by
          dsimp only [st1', st0', D0]; unfold extSt; orw_ [stγ_pack, stγ_pack]
        have hγ_eq : Thm env Γ2 (stγ st1' =ₒ insLvlT (flevelT (liftT (S (.bvar 24)) (.bvar 26) zero) (stγ st1)) (S (.bvar 24)) (stγ st1)) := by
          orw_ [hfl_a1, hγ_1', hγ1]; dsimp only [D0i, D0]; orw_ [hinsL, hfl_D']
        have hV_1' : Thm env Γ2 (stV st1' =ₒ S (pair param0Code (insExprT (.bvar 24) param0Code (.bvar 19)))) := by
          dsimp only [st1', st0']; unfold extSt; orw_ [stV_pack, stV_pack]
        have hV_1 : Thm env Γ2 (stV st1 =ₒ S (pair param0Code (.bvar 19))) := by
          dsimp only [st1, st0]; unfold extSt; orw_ [stV_pack, stV_pack]
        have hV_eq : Thm env Γ2 (stV st1' =ₒ insExprT (S (.bvar 24)) param0Code (stV st1)) := by
          orw_ [hV_1', hV_1, insExprT_succ_cons hb24 param0CodeTy param0CodeTy hb19]
        have hSh_1' : Thm env Γ2 (stSh st1' =ₒ S (S (.bvar 18))) := by
          dsimp only [st1', st0']; unfold extSt; orw_ [stSh_pack, stSh_pack]
        have hSh_1 : Thm env Γ2 (stSh st1 =ₒ S (.bvar 18)) := by
          dsimp only [st1, st0]; unfold extSt; orw_ [stSh_pack, stSh_pack]
        have hSh_eq : Thm env Γ2 (stSh st1' =ₒ S (stSh st1)) := by
          orw_ [hSh_1', hSh_1]
        orw_ [← hγ_eq, ← hV_eq, ← hSh_eq]; exact packSt_eta hst1'_t
      have hsub1 : Thm env Γ2 (∀ₒ B, lookT (S (pair (domT D0 st0') (.bvar 23))).lift (S (.bvar 24)).lift =ₒ S B →ₒ
          BDeriv natT (delCtxT (VExpr.bvar 25).lift (S (pair (domT D0 st0') (.bvar 23))).lift (S (.bvar 24)).lift)
            (liftT (S (.bvar 24)).lift (VExpr.bvar 25).lift zero) (liftT (S (.bvar 24)).lift (VExpr.bvar 25).lift zero)
            (instT B (VExpr.bvar 25).lift (S (.bvar 24)).lift)) := by
        dsimp only [Γ2, D0, st0'] at hsub hdel_cons ⊢
        ointro_c; ointro_c hlk; olift_c hsub; olift_c hsub; olift_c hdel_cons; olift_c hdel_cons
        let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlk
        orw_ [lookT_cons_succ (by otype : Tm env Γ1 (domT (fst (div 7 (.bvar 30))) (packSt (insLvlT (flevelT (liftT (.bvar 26) (.bvar 28) zero) (.bvar 24)) (.bvar 26) (.bvar 24)) (.bvar 19) (.bvar 18) (insExprT (.bvar 26) param0Code (.bvar 21)) (S (.bvar 20)))))
          (by otype : Tm env Γ1 (.bvar 25)) (by otype : Tm env Γ1 (.bvar 26))] at hlk
        refine cases_zero_succ (by otype : Tm env Γ1 (lookT (.bvar 25) (.bvar 26))) (by otype)
          (by ointro_c hz; olift_c hlk; orw_ [hz, ifzT_zero] at hlk; exact Thm.exfalso ((succ_ne_zero (by otype)).mp (osymm hlk)) (by otype)) ?_
        ointro_c; ointro_c hS0; olift_c hlk; olift_c hlk; olift_c hsub; olift_c hsub; olift_c hdel_cons; olift_c hdel_cons
        let Γs := (fun {Γ} (_ : Thm env Γ _) => Γ) hS0
        orw_ [hS0, ifzT_succ, sub_one_succ] at hlk
        have hBeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
        have s0 := Thm.allE hsub (by otype : Tm env Γs (.bvar 1)); onorm_c at s0
        have hbd0 := s0.mp hS0
        have hw0 := bweak1_cons (domT (instT (fst (div 7 (.bvar 32))) (.bvar 30) (.bvar 28)) (packSt (.bvar 26) (.bvar 25) (.bvar 24) (.bvar 23) (.bvar 22)))
          (by otype) (by otype) (by otype) (by otype) (by otype) hbd0
        have hlt1 : Thm env Γs (liftT (lit 1) (liftT (.bvar 28) (.bvar 29) zero) zero =ₒ liftT (S (.bvar 28)) (.bvar 29) zero) :=
          liftT_liftT_absorb (by otype : Tm env Γs (.bvar 28)) (by otype : Tm env Γs (.bvar 29)) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (addTy Obj.zeroTy (by otype : Tm env Γs (.bvar 28))))
        have hi_eq : Thm env Γs (instT (.bvar 3) (.bvar 29) (S (.bvar 28)) =ₒ liftT (lit 1) (instT (.bvar 1) (.bvar 29) (.bvar 28)) zero) := by
          orw_ [hBeq]; exact instT_liftT_lo (by otype) (by otype) Obj.zeroTy (by otype) (zero_le (by otype))
        orw_ [← hdel_cons, ← hlt1, hi_eq]; exact hw0
      have hsub1_n := hsub1; onorm_c at hsub1_n
      have haok1 : Thm env Γ2 (SmallTyOK (liftT (S (.bvar 24)) (.bvar 26) zero)
          (delCtxT (.bvar 25) (S (pair (domT D0 st0') (.bvar 23))) (S (.bvar 24)))
          (packSt (stγ st1) (stK st1) (stR st1) (stV st1) (stSh st1))) := by
        orw_ [← packSt_eta hst1_t, ← hdel_cons, hlift_Sk]
        dsimp only [st1, st0]
        exact SmallTyOK_lift1_ext (liftTTy hb24 hb26 Obj.zeroTy) hD0i_t
          (by otype : Tm env Γ2 (delCtxT (.bvar 25) (.bvar 23) (.bvar 24))) hst0_t haok
      have hbB' := BaseTyOK_inst_at
        (by otype : Tm env Γ2 (snd (div 7 (.bvar 28))))
        hb26 hb25 (STy hb24)
        (STy (pairTy (domTTy hD0_t hst0'_t) hb23))
        (stγTy hst1_t) (stKTy hst1_t) (stRTy hst1_t) (stVTy hst1_t) (stShTy hst1_t)
        (stKTy hst1'_t) (stRTy hst1'_t)
        hsh1 hlek1 hler1 hlev1 hsm1 hle1_1 hac hwf hsk1 hsr1 hsub1 (by orw_ [← hst1'_eq]; exact hbB)
      orw_ [← packSt_eta hst1_t, ← hdel_cons] at hbB'
      have sD0 := Thm.allE ih hD0_t
      onorm_c at sD0
      have sD1 := Thm.allE (Thm.allE (Thm.allE (sD0.mp hltD) hb26) hb25) hb24
      onorm_c at sD1
      have sD2 := Thm.allE (Thm.allE (Thm.allE sD1 hb23) hb22) hb21
      onorm_c at sD2
      have sD3 := Thm.allE (Thm.allE (Thm.allE sD2 hb20) hb19) hb18
      onorm_c at sD3
      have sD := Thm.allE (Thm.allE sD3 hb17) hb16
      onorm_c at sD
      have sB0 := Thm.allE ih (by otype : Tm env Γ2 (snd (div 7 (.bvar 28))))
      onorm_c at sB0
      have sB1 := Thm.allE (Thm.allE (Thm.allE (sB0.mp hltB) hb26) hb25) (STy hb24)
      onorm_c at sB1
      have sB2 := Thm.allE (Thm.allE (Thm.allE sB1 (STy (pairTy (domTTy hD0_t hst0'_t) hb23))) (stγTy hst1_t)) (stKTy hst1_t)
      onorm_c at sB2
      have sB3 := Thm.allE (Thm.allE (Thm.allE sB2 (stRTy hst1_t)) (stVTy hst1_t)) (stShTy hst1_t)
      onorm_c at sB3
      have sB := Thm.allE (Thm.allE sB3 (stKTy hst1'_t)) (stRTy hst1'_t)
      onorm_c at sB
      have hsB' := (((((((((((((sB.mp hsh1).mp hlek1).mp hler1).mp hlev1).mp hsm1).mp hle1_1).mp hac).mp hwf).mp hsk1).mp hsr1).mp hsub1_n).mp haok1).mp (by orw_ [← hst1'_eq]; exact hsB))
      orw_ [← packSt_eta hst1_t, ← hdel_cons] at hsB'
      have hsD' := (((((((((((((sD.mp hsh).mp hlek).mp hler).mp hlev).mp hsm).mp hle1).mp hac).mp hwf).mp hsk).mp hsr).mp hsub).mp haok).mp hsD)
      exact Thm.conjI (by otype) (by otype) hbD'
        (Thm.conjI (by otype) (by otype) hbB'
          (Thm.conjI (by otype) (by otype) (by orw_ [hfl_D]; exact hD1or2)
            (Thm.conjI (by otype) (by otype) hsD' hsB'))))
    (fun h6 => by
      onorm_c at h6 ⊢; have heq := expr_decomp_proj (by otype : Tm env _ (.bvar 26)) h6
      orw_ [heq]; unfold projE tagT; orw_ [instT_proj]
      exact SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (mod7_tag_ne 6 5 (by decide) (by decide) (by decide) (by otype)))

theorem SmallTyOK_inst0 {B D a Δ st : VExpr}
    (hB : Tm env Γ B) (hD : Tm env Γ D) (ha : Tm env Γ a) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st)
    (hfla_sub : Thm env Γ (flevelT a (stγ st) =ₒ sub (flevelT D (stγ st)) (lit 1)))
    (hfla_le1 : Thm env Γ (flevelT a (stγ st) ≤ₒ lit 1))
    (hasm : Thm env Γ (isLargeT a (stγ st) =ₒ zero))
    (haca : Thm env Γ (AppCompatAll a))
    (hwf : Thm env Γ (∀ₒ v, instL1T (krT a st).lift v =ₒ (krT a st).lift))
    (hbd_a : Thm env Γ (BDeriv natT Δ (krT a st) (krT a st) (domT D st)))
    (ha_ok : Thm env Γ (SmallTyOK a Δ st))
    (hB_ok : Thm env Γ (SmallTyOK B (S (pair (domT D st) Δ)) (extSt D st))) :
    Thm env Γ (SmallTyOK (instT B a zero) Δ st) := by
  have hst_eta := packSt_eta hst
  have hdel0 := delCtxT_cons_zero (by otype : Tm env Γ (krT a st)) (by otype : Tm env Γ (domT D st)) hΔ
  have hsk : Thm env Γ (instListT (krT a st) zero (stK (extSt D st)) =ₒ
      insExprT zero (krT (liftT zero a zero) (packSt (stγ st) (stK st) (stR st) (stV st) (stSh st))) (stK st)) := by
    unfold extSt
    orw_ [stK_pack, instListT_cons, instT_bvarE_eq, liftT_zero_n,
      instListT_liftListT_self, insExprT_zero, liftT_zero_n, ← hst_eta]
  have hsr : Thm env Γ (instListT (krT a st) zero (stR (extSt D st)) =ₒ insExprT zero truePredCode (stR st)) := by
    unfold extSt
    have htp : Thm env Γ (instT truePredCode (krT a st) zero =ₒ truePredCode) := by
      unfold truePredCode; exact instT_closed_expr truePred 0 closed_truePred (by otype) Obj.zeroTy (le_refl Obj.zeroTy)
    orw_ [stR_pack, instListT_cons, htp, instListT_liftListT_self, insExprT_zero]
  have hext_eq : Thm env Γ (extSt D st =ₒ
      packSt (insLvlT (flevelT (liftT zero a zero) (stγ st)) zero (stγ st))
        (stK (extSt D st)) (stR (extSt D st)) (insExprT zero param0Code (stV st)) (S (stSh st))) := by
    orw_ [liftT_zero_n ha Obj.zeroTy, hfla_sub]
    unfold extSt
    orw_ [stK_pack, stR_pack, insLvlT_zero, insExprT_zero]
  have hsub : Thm env Γ (∀ₒ X, lookT (S (pair (domT D st) Δ)).lift zero =ₒ S X →ₒ
      BDeriv natT (delCtxT (krT a st).lift (S (pair (domT D st) Δ)).lift zero)
        (liftT zero (krT a st).lift zero) (liftT zero (krT a st).lift zero) (instT X (krT a st).lift zero)) := by
    ointro_c; ointro_c hlk; olift_c hbd_a; olift_c hbd_a; olift_c hdel0; olift_c hdel0
    orw_ [lookT_cons_zero] at hlk
    have hX := (succ_inj (by otype) (by otype)).mp (osymm hlk)
    orw_ [hdel0, liftT_zero_n, hX, instT_liftT_self]
    exact hbd_a
  onorm_c at hsub
  have s1 := Thm.allE (Thm.allE (Thm.allE (SmallTyOK_inst_at_c (env := env)).weak0 hB) ha) (by otype : Tm env Γ (krT a st))
  onorm_c at s1
  have s2 := Thm.allE (Thm.allE (Thm.allE s1 Obj.zeroTy)
    (by otype : Tm env Γ (S (pair (domT D st) Δ)))) (by otype : Tm env Γ (stγ st))
  onorm_c at s2
  have s3 := Thm.allE (Thm.allE (Thm.allE s2
    (by otype : Tm env Γ (stK st))) (by otype : Tm env Γ (stR st))) (by otype : Tm env Γ (stV st))
  onorm_c at s3
  have s := Thm.allE (Thm.allE (Thm.allE s3
    (by otype : Tm env Γ (stSh st))) (by otype : Tm env Γ (stK (extSt D st)))) (by otype : Tm env Γ (stR (extSt D st)))
  onorm_c at s
  have hres1 := (((s.mp (zero_le (by otype))).mp (zero_le (by otype))).mp (zero_le (by otype))).mp (zero_le (by otype))
  have hres2 := ((hres1.mp (by orw_ [liftT_zero_n ha Obj.zeroTy]; exact hasm)).mp
    (by orw_ [liftT_zero_n ha Obj.zeroTy]; exact hfla_le1)).mp haca
  have hres3 := (((hres2.mp (hwf.cast (by simp only [krT_liftN]))).mp hsk).mp hsr).mp hsub
  have hres := (hres3.mp (by orw_ [liftT_zero_n ha Obj.zeroTy, hdel0, ← hst_eta]; exact ha_ok)).mp (by orw_ [← hext_eq]; exact hB_ok)
  orw_ [hdel0, ← hst_eta] at hres; exact hres

theorem BaseTyOK_inst0 {B D a Δ st : VExpr}
    (hB : Tm env Γ B) (hD : Tm env Γ D) (ha : Tm env Γ a) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st)
    (hfla_sub : Thm env Γ (flevelT a (stγ st) =ₒ sub (flevelT D (stγ st)) (lit 1)))
    (hfla_le1 : Thm env Γ (flevelT a (stγ st) ≤ₒ lit 1))
    (hasm : Thm env Γ (isLargeT a (stγ st) =ₒ zero))
    (haca : Thm env Γ (AppCompatAll a))
    (hwf : Thm env Γ (∀ₒ v, instL1T (krT a st).lift v =ₒ (krT a st).lift))
    (hbd_a : Thm env Γ (BDeriv natT Δ (krT a st) (krT a st) (domT D st)))
    (hbB : Thm env Γ (BaseTyOK (S (pair (domT D st) Δ)) B (extSt D st))) :
    Thm env Γ (BaseTyOK Δ (instT B a zero) st) := by
  have hst_eta := packSt_eta hst
  have hdel0 := delCtxT_cons_zero (by otype : Tm env Γ (krT a st)) (by otype : Tm env Γ (domT D st)) hΔ
  have hsk : Thm env Γ (instListT (krT a st) zero (stK (extSt D st)) =ₒ
      insExprT zero (krT (liftT zero a zero) (packSt (stγ st) (stK st) (stR st) (stV st) (stSh st))) (stK st)) := by
    unfold extSt
    orw_ [stK_pack, instListT_cons, instT_bvarE_eq, liftT_zero_n,
      instListT_liftListT_self, insExprT_zero, liftT_zero_n, ← hst_eta]
  have hsr : Thm env Γ (instListT (krT a st) zero (stR (extSt D st)) =ₒ insExprT zero truePredCode (stR st)) := by
    unfold extSt
    have htp : Thm env Γ (instT truePredCode (krT a st) zero =ₒ truePredCode) := by
      unfold truePredCode; exact instT_closed_expr truePred 0 closed_truePred (by otype) Obj.zeroTy (le_refl Obj.zeroTy)
    orw_ [stR_pack, instListT_cons, htp, instListT_liftListT_self, insExprT_zero]
  have hext_eq : Thm env Γ (extSt D st =ₒ
      packSt (insLvlT (flevelT (liftT zero a zero) (stγ st)) zero (stγ st))
        (stK (extSt D st)) (stR (extSt D st)) (insExprT zero param0Code (stV st)) (S (stSh st))) := by
    orw_ [liftT_zero_n ha Obj.zeroTy, hfla_sub]
    unfold extSt
    orw_ [stK_pack, stR_pack, insLvlT_zero, insExprT_zero]
  have hsub : Thm env Γ (∀ₒ X, lookT (S (pair (domT D st) Δ)).lift zero =ₒ S X →ₒ
      BDeriv natT (delCtxT (krT a st).lift (S (pair (domT D st) Δ)).lift zero)
        (liftT zero (krT a st).lift zero) (liftT zero (krT a st).lift zero) (instT X (krT a st).lift zero)) := by
    ointro_c; ointro_c hlk; olift_c hbd_a; olift_c hbd_a; olift_c hdel0; olift_c hdel0
    orw_ [lookT_cons_zero] at hlk
    have hX := (succ_inj (by otype) (by otype)).mp (osymm hlk)
    orw_ [hdel0, liftT_zero_n, hX, instT_liftT_self]
    exact hbd_a
  have hres := BaseTyOK_inst_at hB ha (by otype : Tm env Γ (krT a st)) Obj.zeroTy
    (by otype : Tm env Γ (S (pair (domT D st) Δ)))
    (by otype : Tm env Γ (stγ st)) (by otype : Tm env Γ (stK st)) (by otype : Tm env Γ (stR st))
    (by otype : Tm env Γ (stV st)) (by otype : Tm env Γ (stSh st))
    (by otype : Tm env Γ (stK (extSt D st))) (by otype : Tm env Γ (stR (extSt D st)))
    (zero_le (by otype)) (zero_le (by otype)) (zero_le (by otype)) (zero_le (by otype))
    (by orw_ [liftT_zero_n]; exact hasm) (by orw_ [liftT_zero_n]; exact hfla_le1)
    haca hwf hsk hsr hsub (by orw_ [← hext_eq]; exact hbB)
  orw_ [hdel0, ← hst_eta] at hres; exact hres

end Part2

/-! ### Part 3: Base Witnesses, `EnvSmallTyOK`, and `small_ty_wf_obj` -/

section Part3
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 2400000

private theorem le1T_lvl1_c : Thm env Γ (le1T lvl1Code =ₒ zero) := le1T_lvl1

private theorem BaseTyOK_sort_u1 {u Δ st : VExpr}
    (hu : Tm env Γ u) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st)
    (hu1 : Thm env Γ (levT u =ₒ lit 1)) :
    Thm env Γ (BaseTyOK Δ (sortE u) st) := by
  have hfl : Thm env Γ (flevelT (sortE u) (stγ st) =ₒ lit 2) := by
    unfold sortE tagT; orw_ [flevelT_sort hu (by otype), hu1, lit_sub 1 1, zero_add (litTy 2)]
  have hkr : Thm env Γ (krT (sortE u) st =ₒ predTyCode) := by
    orw_ [krT_sort hu hst, hu1, lit_sub 1 1, ifzT_zero]
  have hrz : Thm env Γ (rzT (sortE u) st =ₒ lamE predTyCode truePredCode) :=
    rzT_sort hu hst
  unfold BaseTyOK
  refine Thm.conjI (by otype) (by otype)
    (by ointro_c h1; olift_c hfl; orw_ [hfl] at h1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp h1) (by otype)) ?_
  ointro_c _h; ointro_c _h; olift_c hkr; olift_c hkr; olift_c hrz; olift_c hrz
  let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hkr
  refine Thm.exI (by otype) lvlImax11CodeTy ?_
  onorm_c; orw_ [hkr, hrz]
  have hdp : Thm env Γ2 (BDeriv natT Δ.lift.lift predTyCode predTyCode (sortE lvlImax11Code)) :=
    BDeriv_predTyCode_ty (env := env) (by otype : Tm env Γ2 Δ.lift.lift)
  have hdr : Thm env Γ2 (BDeriv natT Δ.lift.lift (lamE predTyCode truePredCode) (lamE predTyCode truePredCode) (piE predTyCode predTyCode)) := by
    unfold lamE piE
    exact BDeriv.lamDF (by otype) lvlImax11CodeTy predTyCodeTy predTyCodeTy truePredCodeTy truePredCodeTy predTyCodeTy
      (by unfold sortE at hdp; exact hdp) (BDeriv_truePredCode_ty (by otype))
  exact Thm.conjI (by otype) (by otype) le1T_lvlImax11 (Thm.conjI (by otype) (by otype) hdp hdr)

private theorem BaseTyOK_motive_u1 {u Δ st : VExpr}
    (hu : Tm env Γ u) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st)
    (hu1 : Thm env Γ (levT u =ₒ lit 1)) :
    Thm env Γ (BaseTyOK Δ (motiveTyT u) st ∧ₒ SmallTyOK (motiveTyT u) Δ st) := by
  have hnsN : Thm env Γ (NoLargeSortT (numT (encExpr nat)) =ₒ zero) := by
    have hc : Thm env Γ (numT (encExpr nat) =ₒ constE (numT (encName ``Nat)) (numT (encList encLevel []))) := by
      unfold nat; exact numT_enc_const ``Nat []
    orw_ [hc]; exact NoLargeSortT_const (numTTy _) (numTTy _)
  have hflN : Thm env Γ (flevelT (numT (encExpr nat)) (stγ st) =ₒ lit 2) := flevelT_nat_c (by otype)
  have hbN := BaseTyOK_nat hΔ hst
  have hbS := BaseTyOK_sort_u1 hu (by otype : Tm env Γ (S (pair (domT (numT (encExpr nat)) st) Δ))) (by otype : Tm env Γ (extSt (numT (encExpr nat)) st)) hu1
  have hsN : Thm env Γ (SmallTyOK (numT (encExpr nat)) Δ st) :=
    SmallTyOK_of_ne5 (numTTy _) hΔ hst (by
      have hc : Thm env Γ (numT (encExpr nat) =ₒ tagT 7 2 (pair (numT (encName ``Nat)) (numT (encList encLevel [])))) := by
        unfold nat; exact numT_enc_const ``Nat []
      orw_ [hc]; exact mod7_tag_ne 2 5 (by decide) (by decide) (by decide) (by otype))
  have hsS : Thm env Γ (SmallTyOK (sortE u) (S (pair (domT (numT (encExpr nat)) st) Δ)) (extSt (numT (encExpr nat)) st)) :=
    SmallTyOK_of_ne5 (sortETy hu) (by otype) (by otype) (mod7_tag_ne 1 5 (by decide) (by decide) (by decide) hu)
  have hbM : Thm env Γ (BaseTyOK Δ (motiveTyT u) st) := by
    unfold motiveTyT; exact BaseTyOK_pi hΔ (numTTy _) (sortETy hu) hst
      (by orw_ [hflN]; exact lit_le (by decide : 1 ≤ 2)) (by orw_ [hflN]; exact le_refl (litTy 2)) hnsN hbN hbS
  have hsM : Thm env Γ (SmallTyOK (motiveTyT u) Δ st) := by
    unfold motiveTyT
    refine SmallTyOK_pi_mpr (numTTy _) (sortETy hu) hΔ hst ?_
    ointro_c _h; ointro_c _h; olift_c hbN; olift_c hbN; olift_c hbS; olift_c hbS; olift_c hsN; olift_c hsN; olift_c hsS; olift_c hsS; olift_c hflN; olift_c hflN
    exact Thm.conjI (by otype) (by otype) hbN
      (Thm.conjI (by otype) (by otype) hbS
        (Thm.conjI (by otype) (by otype) (Thm.disjI2 (by otype) (by otype) hflN)
          (Thm.conjI (by otype) (by otype) hsN hsS)))
  exact Thm.conjI (by otype) (by otype) hbM hsM

/-- Generic helper: build `BaseTyOK` + `SmallTyOK` for a `Prop` application `appE f x` (`flevel = 1`)
    from `BDeriv natT Δ (krT (appE f x) st) (krT (appE f x) st) predTyCode`. -/
private theorem BaseSmallTyOK_prop_app {f x Δ st : VExpr}
    (hf : Tm env Γ f) (hx : Tm env Γ x) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st)
    (hfl : Thm env Γ (flevelT (appE f x) (stγ st) =ₒ lit 1))
    (hbd : Thm env Γ (BDeriv natT Δ (krT (appE f x) st) (krT (appE f x) st) predTyCode)) :
    Thm env Γ (BaseTyOK Δ (appE f x) st ∧ₒ SmallTyOK (appE f x) Δ st) := by
  have hb : Thm env Γ (BaseTyOK Δ (appE f x) st) := by
    unfold BaseTyOK
    exact Thm.conjI (by otype) (by otype) (by ointro_c _h; olift_c hbd; exact hbd)
      (by ointro_c h2; ointro_c _h; olift_c hfl; olift_c hfl; olift_c h2; orw_ [hfl] at h2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp h2) (by otype))
  have hs : Thm env Γ (SmallTyOK (appE f x) Δ st) :=
    SmallTyOK_of_ne5 (appETy hf hx) hΔ hst (mod7_tag_ne 3 5 (by decide) (by decide) (by decide) (by otype))
  exact Thm.conjI (by otype) (by otype) hb hs

/-- Generic helper: build `BaseTyOK` + `SmallTyOK` for a `piE D B` from `BaseTyOK`/`SmallTyOK` of `D` and `B`. -/
private theorem BaseSmallTyOK_pi {D B Δ st : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st)
    (hDge1 : Thm env Γ (lit 1 ≤ₒ flevelT D (stγ st)))
    (hDle2 : Thm env Γ (flevelT D (stγ st) ≤ₒ lit 2))
    (hDns : Thm env Γ (NoLargeSortT D =ₒ zero))
    (hDok : Thm env Γ (BaseTyOK Δ D st ∧ₒ SmallTyOK D Δ st))
    (hBok : Thm env Γ (BaseTyOK (S (pair (domT D st) Δ)) B (extSt D st) ∧ₒ SmallTyOK B (S (pair (domT D st) Δ)) (extSt D st))) :
    Thm env Γ (BaseTyOK Δ (piE D B) st ∧ₒ SmallTyOK (piE D B) Δ st) := by
  have hbD := Thm.conjE1 (by otype) (SmallTyOKTy hD hΔ hst) hDok
  have hsD := Thm.conjE2 (by otype) (SmallTyOKTy hD hΔ hst) hDok
  have hbB := Thm.conjE1 (by otype) (SmallTyOKTy hB (by otype) (by otype)) hBok
  have hsB := Thm.conjE2 (by otype) (SmallTyOKTy hB (by otype) (by otype)) hBok
  have hb := BaseTyOK_pi hΔ hD hB hst hDge1 hDle2 hDns hbD hbB
  have hD1or2 : Thm env Γ (flevelT D (stγ st) =ₒ lit 1 ∨ₒ flevelT D (stγ st) =ₒ lit 2) :=
    Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 2) hDle2)
      (fun h2 => by onorm_c at h2 ⊢; exact Thm.disjI2 (by otype) (by otype) h2)
      (fun hlt2 => by
        onorm_c at hlt2 ⊢; olift_c hDge1
        exact Thm.disjI1 (by otype) (by otype) (le_antisymm (by otype) (litTy 1) (le_of_succ_le_succ (by otype) (litTy 1) hlt2) hDge1))
  have hs : Thm env Γ (SmallTyOK (piE D B) Δ st) := by
    refine SmallTyOK_pi_mpr hD hB hΔ hst ?_
    ointro_c _h; ointro_c _h; olift_c hbD; olift_c hbD; olift_c hbB; olift_c hbB
    olift_c hD1or2; olift_c hD1or2; olift_c hsD; olift_c hsD; olift_c hsB; olift_c hsB
    exact Thm.conjI (by otype) (by otype) hbD
      (Thm.conjI (by otype) (by otype) hbB
        (Thm.conjI (by otype) (by otype) hD1or2
          (Thm.conjI (by otype) (by otype) hsD hsB)))
  exact Thm.conjI (by otype) (by otype) hb hs

set_option maxHeartbeats 4800000 in
/-- `BaseTyOK` + `SmallTyOK` for `recTyT u`, `iotaZeroTyT u`, `iotaSuccTyT u` when `levT u = 1` (`Prop` elim). -/
private theorem BaseSmallTyOK_rec_u1 {u Δ st : VExpr}
    (hu : Tm env Γ u) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st)
    (hu1 : Thm env Γ (levT u =ₒ lit 1)) :
    Thm env Γ (BaseTyOK Δ (recTyT u) st ∧ₒ SmallTyOK (recTyT u) Δ st) ∧
    Thm env Γ (BaseTyOK Δ (iotaZeroTyT u) st ∧ₒ SmallTyOK (iotaZeroTyT u) Δ st) ∧
    Thm env Γ (BaseTyOK Δ (iotaSuccTyT u) st ∧ₒ SmallTyOK (iotaSuccTyT u) Δ st) := by
  have hnsN : Thm env Γ (NoLargeSortT (numT (encExpr nat)) =ₒ zero) := by
    have hc : Thm env Γ (numT (encExpr nat) =ₒ constE (numT (encName ``Nat)) (numT (encList encLevel []))) := by
      unfold nat; exact numT_enc_const ``Nat []
    orw_ [hc]; exact NoLargeSortT_const (numTTy _) (numTTy _)
  have hns0 : Thm env Γ (NoLargeSortT (numT (encExpr Incomplete.zero)) =ₒ zero) := by
    have hc : Thm env Γ (numT (encExpr Incomplete.zero) =ₒ constE (numT (encName ``Nat.zero)) (numT (encList encLevel []))) := by
      have heq : encExpr Incomplete.zero = encExpr (.const ``Nat.zero []) := rfl
      rw [heq]; exact numT_enc_const ``Nat.zero []
    orw_ [hc]; exact NoLargeSortT_const (numTTy _) (numTTy _)
  have hnsS : Thm env Γ (NoLargeSortT (numT (encExpr Incomplete.succ)) =ₒ zero) := by
    have hc : Thm env Γ (numT (encExpr Incomplete.succ) =ₒ constE (numT (encName ``Nat.succ)) (numT (encList encLevel []))) := by
      have heq : encExpr Incomplete.succ = encExpr (.const ``Nat.succ []) := rfl
      rw [heq]; exact numT_enc_const ``Nat.succ []
    orw_ [hc]; exact NoLargeSortT_const (numTTy _) (numTTy _)
  have hnsB : ∀ i : Nat, Thm env Γ (NoLargeSortT (numT (encExpr (.bvar i))) =ₒ zero) := fun i => by
    orw_ [numT_enc_bvar_mul i, numT_lit i, NoLargeSortT_bvar_mul (litTy i)]
  have hnsM : Thm env Γ (NoLargeSortT (motiveTyT u) =ₒ zero) := by
    unfold motiveTyT
    have h1 := NoLargeSortT_pi (numTTy (encExpr nat)) (sortETy hu)
    have h2 := NoLargeSortT_sort hu
    unfold piE sortE at h1 h2
    orw_ [h1, hnsN, h2, hu1, eqzT_eq_zero_of_eq (litTy 1) (litTy 1) (Thm.refl (litTy 1)), add_zero]
  have hnsZ : Thm env Γ (NoLargeSortT (numT (encExpr zeroTy)) =ₒ zero) := by
    have hc : Thm env Γ (numT (encExpr zeroTy) =ₒ appE (numT (encExpr (.bvar 0))) (numT (encExpr Incomplete.zero))) := by
      unfold zeroTy; exact numT_enc_app (.bvar 0) Incomplete.zero
    orw_ [hc]; exact NoLargeSortT_app (numTTy _) (numTTy _)
  have hnsSc : Thm env Γ (NoLargeSortT (numT (encExpr succTy)) =ₒ zero) := by
    have h1 : Thm env Γ (numT (encExpr succTy) =ₒ piE (numT (encExpr nat)) (numT (encExpr (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))))) := by
      have heq : succTy = .forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))) := rfl
      rw [heq]; exact numT_enc_forallE nat _
    have h2 : Thm env Γ (numT (encExpr (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))) =ₒ
        piE (numT (encExpr (.app (.bvar 2) (.bvar 0)))) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))))) :=
      numT_enc_forallE (.app (.bvar 2) (.bvar 0)) _
    have h3 : Thm env Γ (numT (encExpr (.app (.bvar 2) (.bvar 0))) =ₒ appE (numT (encExpr (.bvar 2))) (numT (encExpr (.bvar 0)))) :=
      numT_enc_app (.bvar 2) (.bvar 0)
    have h4 : Thm env Γ (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))) =ₒ
        appE (numT (encExpr (.bvar 3))) (numT (encExpr (.app Incomplete.succ (.bvar 1))))) :=
      numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1))
    orw_ [h1, NoLargeSortT_pi, hnsN, h2, NoLargeSortT_pi, h3, NoLargeSortT_app, h4, NoLargeSortT_app, add_zero, add_zero]
  -- Helper: `st1 = extSt (motiveTyT u) st`, `st2 = extSt zeroTy st1`, `st3 = extSt succTy st2`, `st4 = extSt nat st3`
  let st1 := extSt (motiveTyT u) st
  let Δ1 := S (pair (domT (motiveTyT u) st) Δ)
  let st2 := extSt (numT (encExpr zeroTy)) st1
  let Δ2 := S (pair (domT (numT (encExpr zeroTy)) st1) Δ1)
  let st3 := extSt (numT (encExpr succTy)) st2
  let Δ3 := S (pair (domT (numT (encExpr succTy)) st2) Δ2)
  let st4 := extSt (numT (encExpr nat)) st3
  let Δ4 := S (pair (domT (numT (encExpr nat)) st3) Δ3)
  have hflM : Thm env Γ (flevelT (motiveTyT u) (stγ st) =ₒ lit 2) := by
    unfold motiveTyT; orw_ [flevelT_forallE (numTTy _) (tagTy 7 1 hu) (stγTy hst), flevelT_sort hu (by otype), hu1, lit_sub 1 1, zero_add (litTy 2)]
  have hkrM : Thm env Γ (krT (motiveTyT u) st =ₒ piE natCode predTyCode) := by
    unfold motiveTyT
    have hflS : Thm env Γ (flevelT (tagT 7 1 u) (S (pair (sub (flevelT (numT (encExpr nat)) (stγ st)) (lit 1)) (stγ st))) =ₒ lit 2) := by
      orw_ [flevelT_sort hu (by otype), hu1, lit_sub 1 1, zero_add (litTy 2)]
    have hne21 : Thm env Γ (zero <ₒ eqzT (lit 2) (lit 1)) :=
      eqzT_pos_of_ne (litTy 2) (litTy 1) (by ointro_c h; exact (succ_ne_zero Obj.zeroTy).mp ((succ_inj (litTy 1) Obj.zeroTy).mp h))
    have hkrN := krT_nat_eq hst
    have hks := krT_sort hu (by otype : Tm env Γ (extSt (numT (encExpr nat)) st))
    unfold sortE tagT at hks
    have h := krT_pi (numTTy (encExpr nat)) (tagTy 7 1 hu) hst
    orw_ [hflS, ifzT_of_pos (hpos := lit_lt (by decide : 0 < 2)), ifzT_of_pos (hpos := hne21),
      flevelT_nat_c (by otype), lit_sub 2 1, hkrN, hks, hu1, lit_sub 1 1, ifzT_zero,
      ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1))] at h
    exact h
  have hdomM : Thm env Γ (domT (motiveTyT u) st =ₒ piE natCode predTyCode) := by
    unfold domT; orw_ [hflM, lit_sub 2 1, hkrM, ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1))]
  -- Check `krT` of `bvar k` pointing to `motiveTyT u` (flevel = 1) at depths 0, 1, 2, 3, 4:
  have hγ1 : Thm env Γ (stγ st1 =ₒ S (pair (lit 1) (stγ st))) := by dsimp only [st1]; unfold extSt; orw_ [stγ_pack, hflM, lit_sub 2 1]
  have hflZ : Thm env Γ (flevelT (numT (encExpr zeroTy)) (stγ st1) =ₒ lit 1) := by
    unfold zeroTy; orw_ [numT_enc_app (.bvar 0) Incomplete.zero, flevelT_app (by otype) (by otype) (by otype),
      numT_enc_bvar_mul 0, numT_lit 0, flevelT_bvar0, hγ1, nthLvlT_zero_cons]
  have hγ2 : Thm env Γ (stγ st2 =ₒ S (pair zero (stγ st1))) := by dsimp only [st2]; unfold extSt; orw_ [stγ_pack, hflZ, lit_sub 1 1]
  have hflSc : Thm env Γ (flevelT (numT (encExpr succTy)) (stγ st2) =ₒ lit 1) := by
    have heq : succTy = .forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))) := rfl
    rw [heq]
    orw_ [numT_enc_forallE nat _, flevelT_forallE (by otype) (by otype) (by otype),
      numT_enc_forallE (.app (.bvar 2) (.bvar 0)) _, flevelT_forallE (by otype) (by otype) (by otype),
      numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1)), flevelT_app (by otype) (by otype) (by otype),
      numT_enc_bvar_mul 3, numT_lit 3, flevelT_bvar0]
    rw [show lit 3 = S (S (S zero)) from rfl]
    orw_ [nthLvlT_succ_cons, nthLvlT_succ_cons, hγ2, nthLvlT_succ_cons, hγ1, nthLvlT_zero_cons]
  have hγ3 : Thm env Γ (stγ st3 =ₒ S (pair zero (stγ st2))) := by dsimp only [st3]; unfold extSt; orw_ [stγ_pack, hflSc, lit_sub 1 1]
  have hγ4 : Thm env Γ (stγ st4 =ₒ S (pair (lit 1) (stγ st3))) := by dsimp only [st4]; unfold extSt; orw_ [stγ_pack, flevelT_nat_c (by otype), lit_sub 2 1]
  have hdomZ : Thm env Γ (domT (numT (encExpr zeroTy)) st1 =ₒ trueST) := by unfold domT; orw_ [hflZ, lit_sub 1 1, ifzT_zero]
  have hdomSc : Thm env Γ (domT (numT (encExpr succTy)) st2 =ₒ trueST) := by unfold domT; orw_ [hflSc, lit_sub 1 1, ifzT_zero]
  have hdomN : Thm env Γ (domT (numT (encExpr nat)) st3 =ₒ natCode) := domT_nat_eq (by otype)
  -- Helper for closed `BaseTyOK` + `SmallTyOK` of `appE (bvar k) arg` where `bvar k` is the motive (`piE natCode predTyCode`)
  have hmkApp : ∀ {Δ' st' : VExpr} (hΔ' : Tm env Γ Δ') (hst' : Tm env Γ st') (k : Nat) (arg karg : VExpr)
      (harg : Tm env Γ arg) (hkarg : Tm env Γ karg),
      Thm env Γ (flevelT (numT (encExpr (.bvar k))) (stγ st') =ₒ lit 1) →
      Thm env Γ (flevelT arg (stγ st') =ₒ lit 1) →
      Thm env Γ (krT (numT (encExpr (.bvar k))) st' =ₒ bvarE (lit k)) →
      Thm env Γ (krT arg st' =ₒ karg) →
      Thm env Γ (lookT Δ' (lit k) =ₒ S (piE natCode predTyCode)) →
      Thm env Γ (BDeriv natT Δ' karg karg natCode) →
      Thm env Γ (BaseTyOK Δ' (appE (numT (encExpr (.bvar k))) arg) st' ∧ₒ SmallTyOK (appE (numT (encExpr (.bvar k))) arg) Δ' st') := by
    intro Δ' st' hΔ' hst' k arg karg harg hkarg hflb hfla hkrb hkra hlk hbd_a
    have hfl_app : Thm env Γ (flevelT (appE (numT (encExpr (.bvar k))) arg) (stγ st') =ₒ lit 1) := by
      unfold appE tagT; orw_ [flevelT_app (numTTy _) harg (by otype), hflb]
    have hkr_app : Thm env Γ (krT (appE (numT (encExpr (.bvar k))) arg) st' =ₒ appE (bvarE (lit k)) karg) := by
      have hne4 : Thm env Γ (¬ₒ (mod 7 (numT (encExpr (.bvar k))) =ₒ lit 4)) := by
        orw_ [numT_enc_bvar_mul k, numT_lit k]
        have hm0 := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (litTy k) Obj.zeroTy (lit_lt (by decide : 0 < 7))
        unfold tagT at hm0; orw_ [add_zero] at hm0
        ointro_c h4; olift_c hm0; orw_ [hm0] at h4; exact (lit_ne (by decide : 0 ≠ 4)).mp h4
      have hk := krT_app_ne4 (numTTy (encExpr (.bvar k))) harg hst' hne4
      orw_ [hflb, hfla, lit_sub 2 1, hkrb, hkra,
        ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1)),
        ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1))] at hk
      exact hk
    have hbd_b : Thm env Γ (BDeriv natT Δ' (bvarE (lit k)) (bvarE (lit k)) (piE natCode predTyCode)) := bbvar hlk
    have hbd_app : Thm env Γ (BDeriv natT Δ' (appE (bvarE (lit k)) karg) (appE (bvarE (lit k)) karg) predTyCode) :=
      bcongr_ty (instT_closed_expr predTy 0 closed_predTy hkarg Obj.zeroTy (zero_le Obj.zeroTy))
        (BDeriv_appDF_piE hΔ' natCodeTy predTyCodeTy (bvarETy (litTy k)) (bvarETy (litTy k)) hkarg hkarg hbd_b hbd_a)
    exact BaseSmallTyOK_prop_app (numTTy _) harg hΔ' hst' hfl_app (by orw_ [hkr_app]; exact hbd_app)
  -- Helper for `krT` of `Incomplete.zero` and `Incomplete.succ`
  have hkr_z : ∀ {st' : VExpr}, Tm env Γ st' → Thm env Γ (krT (numT (encExpr Incomplete.zero)) st' =ₒ numT (encExpr Incomplete.zero)) := fun hst' => krT_zero_eq hst'
  have hkr_s : ∀ {st' : VExpr}, Tm env Γ st' → Thm env Γ (krT (numT (encExpr Incomplete.succ)) st' =ₒ numT (encExpr Incomplete.succ)) := fun hst' => krT_succ_eq hst'
  have hfl_z : ∀ {γ' : VExpr}, Tm env Γ γ' → Thm env Γ (flevelT (numT (encExpr Incomplete.zero)) γ' =ₒ lit 1) := fun hγ' => flevelT_zero_eq hγ'
  have hfl_s : ∀ {γ' : VExpr}, Tm env Γ γ' → Thm env Γ (flevelT (numT (encExpr Incomplete.succ)) γ' =ₒ lit 1) := fun hγ' => flevelT_succ_eq hγ'
  have hlift_m : ∀ {m k : VExpr}, Tm env Γ m → Tm env Γ k →
      Thm env Γ (liftT m (piE natCode predTyCode) k =ₒ piE natCode predTyCode) := fun hm hk => by
    unfold piE tagT natCode predTyCode; orw_ [liftT_forallE hm (numTTy (encExpr nat)) (numTTy (encExpr predTy)) hk,
      liftT_closed_expr nat 0 closed_nat' hm hk (zero_le hk),
      liftT_closed_expr predTy 0 closed_predTy hm (STy hk) (zero_le (STy hk))]
  -- Helper: `krT (bvar i)` under repeated `extSt`
  have hkr_b0_st1 : Thm env Γ (krT (numT (encExpr (.bvar 0))) st1 =ₒ bvarE zero) := by
    orw_ [numT_enc_bvar_mul 0, numT_lit 0]; have h := krT_bvar Obj.zeroTy (by otype : Tm env Γ st1)
    unfold bvarE tagT at h; rw [lit_zero] at h; orw_ [add_zero] at h
    have hfl_b0 : Thm env Γ (nthLvlT zero (stγ st1) =ₒ lit 1) := by
      dsimp only [st1]; unfold extSt; orw_ [stγ_pack, hflM, lit_sub 2 1, nthLvlT_zero_cons]
    have hnb_b0 : Thm env Γ (nthBvarT zero (stK st1) (stSh st1) =ₒ bvarE zero) := by
      dsimp only [st1]; unfold extSt; orw_ [stK_pack, stSh_pack, nthBvarT_zero_cons]
    orw_ [hfl_b0, hnb_b0, ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1))] at h; exact h
  have hkr_b1_st2 : Thm env Γ (krT (numT (encExpr (.bvar 1))) st2 =ₒ bvarE (lit 1)) := by
    have h1 : Thm env Γ (numT (encExpr (.bvar 1)) =ₒ liftT (lit 1) (numT (encExpr (.bvar 0))) zero) := by
      orw_ [numT_enc_bvar_mul 1, numT_enc_bvar_mul 0, numT_lit 1, numT_lit 0, liftT_bvar_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero]
    orw_ [h1, krT_lift1_ext (numTTy _) (by otype) (by otype : Tm env Γ st1), hkr_b0_st1, liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero]
  have hkr_b2_st3 : Thm env Γ (krT (numT (encExpr (.bvar 2))) st3 =ₒ bvarE (lit 2)) := by
    have h1 : Thm env Γ (numT (encExpr (.bvar 2)) =ₒ liftT (lit 1) (numT (encExpr (.bvar 1))) zero) := by
      orw_ [numT_enc_bvar_mul 2, numT_enc_bvar_mul 1, numT_lit 2, numT_lit 1, liftT_bvar_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1]
    orw_ [h1, krT_lift1_ext (numTTy _) (by otype) (by otype : Tm env Γ st2), hkr_b1_st2, liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1]
  have hkr_b3_st4 : Thm env Γ (krT (numT (encExpr (.bvar 3))) st4 =ₒ bvarE (lit 3)) := by
    have h1 : Thm env Γ (numT (encExpr (.bvar 3)) =ₒ liftT (lit 1) (numT (encExpr (.bvar 2))) zero) := by
      orw_ [numT_enc_bvar_mul 3, numT_enc_bvar_mul 2, numT_lit 3, numT_lit 2, liftT_bvar_ge (litTy 1) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 1 2]
    orw_ [h1, krT_lift1_ext (numTTy _) (by otype) (by otype : Tm env Γ st3), hkr_b2_st3, liftT_bvarE_ge (litTy 1) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 1 2]
  have hkr_b0_st4 : Thm env Γ (krT (numT (encExpr (.bvar 0))) st4 =ₒ bvarE zero) := by
    orw_ [numT_enc_bvar_mul 0, numT_lit 0]; have h := krT_bvar Obj.zeroTy (by otype : Tm env Γ st4)
    unfold bvarE tagT at h; rw [lit_zero] at h; orw_ [add_zero] at h
    have hfl_b0 : Thm env Γ (nthLvlT zero (stγ st4) =ₒ lit 1) := by
      dsimp only [st4]; unfold extSt; orw_ [stγ_pack, flevelT_nat_c (by otype), lit_sub 2 1, nthLvlT_zero_cons]
    have hnb_b0 : Thm env Γ (nthBvarT zero (stK st4) (stSh st4) =ₒ bvarE zero) := by
      dsimp only [st4]; unfold extSt; orw_ [stK_pack, stSh_pack, nthBvarT_zero_cons]
    orw_ [hfl_b0, hnb_b0, ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1))] at h; exact h
  -- `lookT` lemmas for the motive at `Δ1, Δ2, Δ3, Δ4`
  have hlk_Δ1 : Thm env Γ (lookT Δ1 zero =ₒ S (piE natCode predTyCode)) := by
    dsimp only [Δ1]; orw_ [lookT_cons_zero (by otype) hΔ, hdomM, hlift_m (litTy 1) Obj.zeroTy]
  have hlk_Δ2 : Thm env Γ (lookT Δ2 (lit 1) =ₒ S (piE natCode predTyCode)) := by
    dsimp only [Δ2]; rw [show lit 1 = S zero from rfl]; orw_ [lookT_cons_succ (by otype) (by otype) Obj.zeroTy, hlk_Δ1, ifzT_succ, sub_one_succ, hlift_m (litTy 1) Obj.zeroTy]
  have hlk_Δ3 : Thm env Γ (lookT Δ3 (lit 2) =ₒ S (piE natCode predTyCode)) := by
    dsimp only [Δ3]; rw [show lit 2 = S (lit 1) from rfl]; orw_ [lookT_cons_succ (by otype) (by otype) (litTy 1), hlk_Δ2, ifzT_succ, sub_one_succ, hlift_m (litTy 1) Obj.zeroTy]
  have hlk_Δ4 : Thm env Γ (lookT Δ4 (lit 3) =ₒ S (piE natCode predTyCode)) := by
    dsimp only [Δ4]; rw [show lit 3 = S (lit 2) from rfl]; orw_ [lookT_cons_succ (by otype) (by otype) (litTy 2), hlk_Δ3, ifzT_succ, sub_one_succ, hlift_m (litTy 1) Obj.zeroTy]
  -- 1. `zeroTy` at `(Δ1, st1)`
  have hok_Z : Thm env Γ (BaseTyOK Δ1 (numT (encExpr zeroTy)) st1 ∧ₒ SmallTyOK (numT (encExpr zeroTy)) Δ1 st1) := by
    unfold zeroTy; orw_ [numT_enc_app (.bvar 0) Incomplete.zero]
    have h := hmkApp (by otype : Tm env Γ Δ1) (by otype : Tm env Γ st1) 0 (numT (encExpr Incomplete.zero)) (numT (encExpr Incomplete.zero))
      (numTTy _) (numTTy _)
      (by orw_ [numT_enc_bvar_mul 0, numT_lit 0, flevelT_bvar0, hγ1, nthLvlT_zero_cons])
      (hfl_z (by otype)) hkr_b0_st1 (hkr_z (by otype)) hlk_Δ1 (BDeriv_zero_ty (by otype))
    unfold appE at h; exact h
  -- 2. `succTy` at `(Δ2, st2)`
  have hok_Sc : Thm env Γ (BaseTyOK Δ2 (numT (encExpr succTy)) st2 ∧ₒ SmallTyOK (numT (encExpr succTy)) Δ2 st2) := by
    let st2a := extSt (numT (encExpr nat)) st2
    let Δ2a := S (pair (domT (numT (encExpr nat)) st2) Δ2)
    let st2b := extSt (numT (encExpr (.app (.bvar 2) (.bvar 0)))) st2a
    let Δ2b := S (pair (domT (numT (encExpr (.app (.bvar 2) (.bvar 0)))) st2a) Δ2a)
    have hγ2a : Thm env Γ (stγ st2a =ₒ S (pair (lit 1) (stγ st2))) := by dsimp only [st2a]; unfold extSt; orw_ [stγ_pack, flevelT_nat_c (by otype), lit_sub 2 1]
    have hfl_20 : Thm env Γ (flevelT (numT (encExpr (.app (.bvar 2) (.bvar 0)))) (stγ st2a) =ₒ lit 1) := by
      orw_ [numT_enc_app (.bvar 2) (.bvar 0), flevelT_app (by otype) (by otype) (by otype),
        numT_enc_bvar_mul 2, numT_lit 2, flevelT_bvar0]
      rw [show lit 2 = S (S zero) from rfl]
      orw_ [hγ2a, nthLvlT_succ_cons, hγ2, nthLvlT_succ_cons, hγ1, nthLvlT_zero_cons]
    have hγ2b : Thm env Γ (stγ st2b =ₒ S (pair zero (stγ st2a))) := by dsimp only [st2b]; unfold extSt; orw_ [stγ_pack, hfl_20, lit_sub 1 1]
    have hdomN2 : Thm env Γ (domT (numT (encExpr nat)) st2 =ₒ natCode) := domT_nat_eq (by otype)
    have hlk_2a_m : Thm env Γ (lookT Δ2a (lit 2) =ₒ S (piE natCode predTyCode)) := by
      dsimp only [Δ2a]; rw [show lit 2 = S (lit 1) from rfl]; orw_ [lookT_cons_succ (by otype) (by otype) (litTy 1), hlk_Δ2, ifzT_succ, sub_one_succ, hlift_m (litTy 1) Obj.zeroTy]
    have hlk_2b_m : Thm env Γ (lookT Δ2b (lit 3) =ₒ S (piE natCode predTyCode)) := by
      dsimp only [Δ2b]; rw [show lit 3 = S (lit 2) from rfl]; orw_ [lookT_cons_succ (by otype) (by otype) (litTy 2), hlk_2a_m, ifzT_succ, sub_one_succ, hlift_m (litTy 1) Obj.zeroTy]
    have hlk_2a_n : Thm env Γ (lookT Δ2a zero =ₒ S natCode) := by
      dsimp only [Δ2a]; orw_ [lookT_cons_zero (by otype) (by otype), hdomN2]
      unfold natCode; orw_ [liftT_closed_expr nat 0 closed_nat' (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)]
    have hlk_2b_n : Thm env Γ (lookT Δ2b (lit 1) =ₒ S natCode) := by
      dsimp only [Δ2b]; rw [show lit 1 = S zero from rfl]; orw_ [lookT_cons_succ (by otype) (by otype) Obj.zeroTy, hlk_2a_n, ifzT_succ, sub_one_succ]
      unfold natCode; orw_ [liftT_closed_expr nat 0 closed_nat' (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)]
    have hkr_b2_2a : Thm env Γ (krT (numT (encExpr (.bvar 2))) st2a =ₒ bvarE (lit 2)) := by
      have h1 : Thm env Γ (numT (encExpr (.bvar 2)) =ₒ liftT (lit 1) (numT (encExpr (.bvar 1))) zero) := by
        orw_ [numT_enc_bvar_mul 2, numT_enc_bvar_mul 1, numT_lit 2, numT_lit 1, liftT_bvar_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1]
      orw_ [h1, krT_lift1_ext (numTTy _) (numTTy _) (by otype : Tm env Γ st2), hkr_b1_st2, liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1]
    have hkr_b3_2b : Thm env Γ (krT (numT (encExpr (.bvar 3))) st2b =ₒ bvarE (lit 3)) := by
      have h1 : Thm env Γ (numT (encExpr (.bvar 3)) =ₒ liftT (lit 1) (numT (encExpr (.bvar 2))) zero) := by
        orw_ [numT_enc_bvar_mul 3, numT_enc_bvar_mul 2, numT_lit 3, numT_lit 2, liftT_bvar_ge (litTy 1) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 1 2]
      orw_ [h1, krT_lift1_ext (numTTy _) (numTTy _) (by otype : Tm env Γ st2a), hkr_b2_2a, liftT_bvarE_ge (litTy 1) (litTy 2) Obj.zeroTy (zero_le (litTy 2)), add_lit 1 2]
    have hkr_b0_2a : Thm env Γ (krT (numT (encExpr (.bvar 0))) st2a =ₒ bvarE zero) := by
      orw_ [numT_enc_bvar_mul 0, numT_lit 0]; have h := krT_bvar Obj.zeroTy (by otype : Tm env Γ st2a)
      unfold bvarE tagT at h; rw [lit_zero] at h; orw_ [add_zero] at h
      have hfl_b0 : Thm env Γ (nthLvlT zero (stγ st2a) =ₒ lit 1) := by
        dsimp only [st2a]; unfold extSt; orw_ [stγ_pack, flevelT_nat_c (by otype), lit_sub 2 1, nthLvlT_zero_cons]
      have hnb_b0 : Thm env Γ (nthBvarT zero (stK st2a) (stSh st2a) =ₒ bvarE zero) := by
        dsimp only [st2a]; unfold extSt; orw_ [stK_pack, stSh_pack, nthBvarT_zero_cons]
      orw_ [hfl_b0, hnb_b0, ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1))] at h; exact h
    have hkr_b1_2b : Thm env Γ (krT (numT (encExpr (.bvar 1))) st2b =ₒ bvarE (lit 1)) := by
      have h1 : Thm env Γ (numT (encExpr (.bvar 1)) =ₒ liftT (lit 1) (numT (encExpr (.bvar 0))) zero) := by
        orw_ [numT_enc_bvar_mul 1, numT_enc_bvar_mul 0, numT_lit 1, numT_lit 0, liftT_bvar_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero]
      orw_ [h1, krT_lift1_ext (numTTy _) (numTTy _) (by otype : Tm env Γ st2a), hkr_b0_2a, liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero]
    have hok_20 : Thm env Γ (BaseTyOK Δ2a (numT (encExpr (.app (.bvar 2) (.bvar 0)))) st2a ∧ₒ SmallTyOK (numT (encExpr (.app (.bvar 2) (.bvar 0)))) Δ2a st2a) := by
      orw_ [numT_enc_app (.bvar 2) (.bvar 0)]
      have h := hmkApp (by otype : Tm env Γ Δ2a) (by otype : Tm env Γ st2a) 2 (numT (encExpr (.bvar 0))) (bvarE zero)
        (numTTy _) (bvarETy Obj.zeroTy)
        (by orw_ [numT_enc_bvar_mul 2, numT_lit 2, flevelT_bvar0]; rw [show lit 2 = S (S zero) from rfl]; orw_ [hγ2a, nthLvlT_succ_cons, hγ2, nthLvlT_succ_cons, hγ1, nthLvlT_zero_cons])
        (by orw_ [numT_enc_bvar_mul 0, numT_lit 0, flevelT_bvar0, hγ2a, nthLvlT_zero_cons])
        hkr_b2_2a hkr_b0_2a hlk_2a_m (bbvar hlk_2a_n)
      unfold appE at h; exact h
    have hkr_sn_2b : Thm env Γ (krT (numT (encExpr (.app Incomplete.succ (.bvar 1)))) st2b =ₒ appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) := by
      orw_ [numT_enc_app Incomplete.succ (.bvar 1)]
      have hne4 : Thm env Γ (¬ₒ (mod 7 (numT (encExpr Incomplete.succ)) =ₒ lit 4)) := by
        have heq : encExpr Incomplete.succ = encExpr (.const ``Nat.succ []) := rfl
        rw [heq]; orw_ [numT_enc_const ``Nat.succ []]; exact mod7_tag_ne 2 4 (by decide) (by decide) (by decide) (by otype)
      have hfl_b1 : Thm env Γ (flevelT (numT (encExpr (.bvar 1))) (stγ st2b) =ₒ lit 1) := by
        orw_ [numT_enc_bvar_mul 1, numT_lit 1, flevelT_bvar0, hγ2b]
        rw [show lit 1 = S zero from rfl]
        orw_ [nthLvlT_succ_cons, hγ2a, nthLvlT_zero_cons]
        exact Thm.refl (litTy 1)
      have hst2b_t : Tm env Γ st2b := by dsimp only [st2b, st2a, st2, st1]; exact extStTy (numTTy _) (extStTy (numTTy _) (extStTy (numTTy _) (extStTy (by otype) hst)))
      have hk := krT_app_ne4 (numTTy (encExpr Incomplete.succ)) (numTTy (encExpr (.bvar 1))) hst2b_t hne4
      orw_ [hfl_s (stγTy hst2b_t), hfl_b1, lit_sub 2 1,
        ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1)), ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1)),
        hkr_s hst2b_t, hkr_b1_2b] at hk
      unfold appE at hk ⊢; exact hk
    have hbd_sn : Thm env Γ (BDeriv natT Δ2b (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) natCode) := by
      have hs_ty := BDeriv_succ_ty (env := env) (by otype : Tm env Γ Δ2b)
      exact bcongr_ty (instT_closed_expr nat 0 closed_nat' (bvarETy (litTy 1)) Obj.zeroTy (zero_le Obj.zeroTy))
        (BDeriv_appDF_piE (by otype) natCodeTy natCodeTy (numTTy _) (numTTy _) (bvarETy (litTy 1)) (bvarETy (litTy 1)) hs_ty (bbvar hlk_2b_n))
    have hok_3s : Thm env Γ (BaseTyOK Δ2b (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))) st2b ∧ₒ
        SmallTyOK (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))) Δ2b st2b) := by
      orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1))]
      have h := hmkApp (by otype : Tm env Γ Δ2b) (by otype : Tm env Γ st2b) 3 (numT (encExpr (.app Incomplete.succ (.bvar 1))))
        (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) (numTTy _) (by otype)
        (by orw_ [numT_enc_bvar_mul 3, numT_lit 3, flevelT_bvar0]; rw [show lit 3 = S (S (S zero)) from rfl]; orw_ [hγ2b, nthLvlT_succ_cons, hγ2a, nthLvlT_succ_cons, hγ2, nthLvlT_succ_cons, hγ1, nthLvlT_zero_cons])
        (by orw_ [numT_enc_app Incomplete.succ (.bvar 1), flevelT_app (by otype) (by otype) (by otype), hfl_s (by otype)])
        hkr_b3_2b hkr_sn_2b hlk_2b_m hbd_sn
      unfold appE at h; exact h
    have hok_inner := BaseSmallTyOK_pi (numTTy (encExpr (.app (.bvar 2) (.bvar 0))))
      (numTTy (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))) (by otype : Tm env Γ Δ2a) (by otype : Tm env Γ st2a)
      (by orw_ [hfl_20]; exact le_refl (litTy 1)) (by orw_ [hfl_20]; exact lit_le (by decide : 1 ≤ 2))
      (by
        have hc : Thm env Γ (numT (encExpr (.app (.bvar 2) (.bvar 0))) =ₒ appE (numT (encExpr (.bvar 2))) (numT (encExpr (.bvar 0)))) :=
          numT_enc_app (.bvar 2) (.bvar 0)
        orw_ [hc]; exact NoLargeSortT_app (numTTy _) (numTTy _))
      hok_20 hok_3s
    have hok_N2 : Thm env Γ (BaseTyOK Δ2 (numT (encExpr nat)) st2 ∧ₒ SmallTyOK (numT (encExpr nat)) Δ2 st2) :=
      Thm.conjI (by otype) (by otype) (BaseTyOK_nat (by otype) (by otype))
        (SmallTyOK_of_ne5 (numTTy _) (by otype) (by otype) (by
          have heq : encExpr nat = encExpr (.const ``Nat []) := rfl
          rw [heq]; orw_ [numT_enc_const ``Nat []]; exact mod7_tag_ne 2 5 (by decide) (by decide) (by decide) (by otype)))
    have heq : succTy = .forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))) := rfl
    rw [heq]; orw_ [numT_enc_forallE nat _, numT_enc_forallE (.app (.bvar 2) (.bvar 0)) _]
    have h := BaseSmallTyOK_pi (numTTy (encExpr nat)) (piETy (numTTy _) (numTTy _)) (by otype : Tm env Γ Δ2) (by otype : Tm env Γ st2)
      (by orw_ [flevelT_nat_c (by otype)]; exact lit_le (by decide : 1 ≤ 2))
      (by orw_ [flevelT_nat_c (by otype)]; exact le_refl (litTy 2)) hnsN hok_N2 hok_inner
    unfold piE at h; exact h
  -- 3. Bodies for `recTyT`, `iotaZeroTyT`, `iotaSuccTyT`
  have hok_M := BaseTyOK_motive_u1 hu hΔ hst hu1
  have hok_N3 : Thm env Γ (BaseTyOK Δ3 (numT (encExpr nat)) st3 ∧ₒ SmallTyOK (numT (encExpr nat)) Δ3 st3) :=
    Thm.conjI (by otype) (by otype) (BaseTyOK_nat (by otype) (by otype))
      (SmallTyOK_of_ne5 (numTTy _) (by otype) (by otype) (by
        have heq : encExpr nat = encExpr (.const ``Nat []) := rfl
        rw [heq]; orw_ [numT_enc_const ``Nat []]; exact mod7_tag_ne 2 5 (by decide) (by decide) (by decide) (by otype)))
  have hlk_4_n : Thm env Γ (lookT Δ4 zero =ₒ S natCode) := by
    dsimp only [Δ4]; orw_ [lookT_cons_zero (by otype) (by otype), hdomN]
    unfold natCode; orw_ [liftT_closed_expr nat 0 closed_nat' (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)]
  have hok_rec_body : Thm env Γ (BaseTyOK Δ4 (numT (encExpr (.app (.bvar 3) (.bvar 0)))) st4 ∧ₒ SmallTyOK (numT (encExpr (.app (.bvar 3) (.bvar 0)))) Δ4 st4) := by
    orw_ [numT_enc_app (.bvar 3) (.bvar 0)]
    have h := hmkApp (by otype : Tm env Γ Δ4) (by otype : Tm env Γ st4) 3 (numT (encExpr (.bvar 0))) (bvarE zero)
      (numTTy _) (bvarETy Obj.zeroTy)
      (by orw_ [numT_enc_bvar_mul 3, numT_lit 3, flevelT_bvar0]; rw [show lit 3 = S (S (S zero)) from rfl]; orw_ [hγ4, nthLvlT_succ_cons, hγ3, nthLvlT_succ_cons, hγ2, nthLvlT_succ_cons, hγ1, nthLvlT_zero_cons])
      (by orw_ [numT_enc_bvar_mul 0, numT_lit 0, flevelT_bvar0, hγ4, nthLvlT_zero_cons])
      hkr_b3_st4 hkr_b0_st4 hlk_Δ4 (bbvar hlk_4_n)
    unfold appE at h; exact h
  have hok_iz_body : Thm env Γ (BaseTyOK Δ3 (numT (encExpr (.app (.bvar 2) Incomplete.zero))) st3 ∧ₒ SmallTyOK (numT (encExpr (.app (.bvar 2) Incomplete.zero))) Δ3 st3) := by
    orw_ [numT_enc_app (.bvar 2) Incomplete.zero]
    have h := hmkApp (by otype : Tm env Γ Δ3) (by otype : Tm env Γ st3) 2 (numT (encExpr Incomplete.zero)) (numT (encExpr Incomplete.zero))
      (numTTy _) (numTTy _)
      (by orw_ [numT_enc_bvar_mul 2, numT_lit 2, flevelT_bvar0]; rw [show lit 2 = S (S zero) from rfl]; orw_ [hγ3, nthLvlT_succ_cons, hγ2, nthLvlT_succ_cons, hγ1, nthLvlT_zero_cons])
      (hfl_z (by otype)) hkr_b2_st3 (hkr_z (by otype)) hlk_Δ3 (BDeriv_zero_ty (by otype))
    unfold appE at h; exact h
  have hkr_s0_4 : Thm env Γ (krT (numT (encExpr (.app Incomplete.succ (.bvar 0)))) st4 =ₒ appE (numT (encExpr Incomplete.succ)) (bvarE zero)) := by
    orw_ [numT_enc_app Incomplete.succ (.bvar 0)]
    have hne4 : Thm env Γ (¬ₒ (mod 7 (numT (encExpr Incomplete.succ)) =ₒ lit 4)) := by
      have heq : encExpr Incomplete.succ = encExpr (.const ``Nat.succ []) := rfl
      rw [heq]; orw_ [numT_enc_const ``Nat.succ []]; exact mod7_tag_ne 2 4 (by decide) (by decide) (by decide) (by otype)
    have hst4_t : Tm env Γ st4 := by dsimp only [st4, st3, st2, st1]; exact extStTy (numTTy _) (extStTy (numTTy _) (extStTy (numTTy _) (extStTy (by otype) hst)))
    have hfl_b0 : Thm env Γ (flevelT (numT (encExpr (.bvar 0))) (stγ st4) =ₒ lit 1) := by
      orw_ [numT_enc_bvar_mul 0, numT_lit 0, flevelT_bvar0, hγ4, nthLvlT_zero_cons]
    have hk := krT_app_ne4 (numTTy (encExpr Incomplete.succ)) (numTTy (encExpr (.bvar 0))) hst4_t hne4
    orw_ [hfl_s (stγTy hst4_t), hfl_b0, lit_sub 2 1,
      ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1)), ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1)),
      hkr_s hst4_t, hkr_b0_st4] at hk
    unfold appE at hk ⊢; exact hk
  have hbd_s0 : Thm env Γ (BDeriv natT Δ4 (appE (numT (encExpr Incomplete.succ)) (bvarE zero)) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)) natCode) := by
    have hs_ty := BDeriv_succ_ty (env := env) (by otype : Tm env Γ Δ4)
    exact bcongr_ty (instT_closed_expr nat 0 closed_nat' (bvarETy Obj.zeroTy) Obj.zeroTy (zero_le Obj.zeroTy))
      (BDeriv_appDF_piE (by otype) natCodeTy natCodeTy (numTTy _) (numTTy _) (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) hs_ty (bbvar hlk_4_n))
  have hok_is_body : Thm env Γ (BaseTyOK Δ4 (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) st4 ∧ₒ
      SmallTyOK (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) Δ4 st4) := by
    orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0))]
    have h := hmkApp (by otype : Tm env Γ Δ4) (by otype : Tm env Γ st4) 3 (numT (encExpr (.app Incomplete.succ (.bvar 0))))
      (appE (numT (encExpr Incomplete.succ)) (bvarE zero)) (numTTy _) (by otype)
      (by orw_ [numT_enc_bvar_mul 3, numT_lit 3, flevelT_bvar0]; rw [show lit 3 = S (S (S zero)) from rfl]; orw_ [hγ4, nthLvlT_succ_cons, hγ3, nthLvlT_succ_cons, hγ2, nthLvlT_succ_cons, hγ1, nthLvlT_zero_cons])
      (by orw_ [numT_enc_app Incomplete.succ (.bvar 0), flevelT_app (by otype) (by otype) (by otype), hfl_s (by otype)])
      hkr_b3_st4 hkr_s0_4 hlk_Δ4 hbd_s0
    unfold appE at h; exact h
  have wrap3 : ∀ {R : VExpr} (hR : Tm env Γ R),
      Thm env Γ (BaseTyOK Δ3 R st3 ∧ₒ SmallTyOK R Δ3 st3) →
      Thm env Γ (BaseTyOK Δ (piE (motiveTyT u) (piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy)) R))) st ∧ₒ
        SmallTyOK (piE (motiveTyT u) (piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy)) R))) Δ st) := fun {R} hR hokR =>
    BaseSmallTyOK_pi (by otype) (by otype) hΔ hst (by orw_ [hflM]; exact lit_le (by decide : 1 ≤ 2)) (by orw_ [hflM]; exact le_refl (litTy 2)) hnsM hok_M
      (BaseSmallTyOK_pi (numTTy _) (by otype) (by otype) (by otype) (by orw_ [hflZ]; exact le_refl (litTy 1)) (by orw_ [hflZ]; exact lit_le (by decide : 1 ≤ 2)) hnsZ hok_Z
        (BaseSmallTyOK_pi (numTTy _) hR (by otype) (by otype) (by orw_ [hflSc]; exact le_refl (litTy 1)) (by orw_ [hflSc]; exact lit_le (by decide : 1 ≤ 2)) hnsSc hok_Sc hokR))
  have hrec := wrap3 (by otype : Tm env Γ (piE (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0))))))
    (BaseSmallTyOK_pi (numTTy _) (numTTy _) (by otype) (by otype)
      (by orw_ [flevelT_nat_c (by otype)]; exact lit_le (by decide : 1 ≤ 2)) (by orw_ [flevelT_nat_c (by otype)]; exact le_refl (litTy 2)) hnsN hok_N3 hok_rec_body)
  have hiz := wrap3 (numTTy (encExpr (.app (.bvar 2) Incomplete.zero))) hok_iz_body
  have his := wrap3 (by otype : Tm env Γ (piE (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0)))))))
    (BaseSmallTyOK_pi (numTTy _) (numTTy _) (by otype) (by otype)
      (by orw_ [flevelT_nat_c (by otype)]; exact lit_le (by decide : 1 ≤ 2)) (by orw_ [flevelT_nat_c (by otype)]; exact le_refl (litTy 2)) hnsN hok_N3 hok_is_body)
  unfold recTyT iotaZeroTyT iotaSuccTyT; unfold piE at hrec hiz his
  exact ⟨hrec, hiz, his⟩

set_option maxHeartbeats 4800000 in
/-- `BaseTyOK` + `SmallTyOK` for `instT B P 0` when `Case4BaseT (piE D B) = 0` and `P` is a valid large motive (`Case 3`). -/
theorem BaseSmallTyOK_Case4BaseT_instP {D B P Δ st : VExpr}
    (hD : Tm env Γ D) (hB : Tm env Γ B) (hP : Tm env Γ P) (hΔ : Tm env Γ Δ) (hst : Tm env Γ st)
    (hcb : Thm env Γ (Case4BaseT (piE D B) =ₒ zero))
    (_hPns : Thm env Γ (NoLargeSortT P =ₒ zero))
    (hPfl : Thm env Γ (flevelT P (stγ st) =ₒ lit 2))
    (hPac : Thm env Γ (AppCompatAll P))
    (hvl_le1 : Thm env Γ (le1T (krLevelT P st) =ₒ zero))
    (hdkP : Thm env Γ (BDeriv natT Δ (krT P st) (krT P st) (motiveTyT (krLevelT P st))))
    (hdrP : Thm env Γ (BDeriv natT Δ (rzT P st) (rzT P st) (piE natCode (piE (appE (liftT (lit 1) (krT P st) zero) (bvarE zero)) predTyCode)))) :
    Thm env Γ (BaseTyOK Δ (instT B P zero) st ∧ₒ SmallTyOK (instT B P zero) Δ st) := by
  have hnsN : Thm env Γ (NoLargeSortT (numT (encExpr nat)) =ₒ zero) := NoLargeSortT_nat_eq
  have hns0 : Thm env Γ (NoLargeSortT (numT (encExpr Incomplete.zero)) =ₒ zero) := NoLargeSortT_zero_eq
  have hnsS : Thm env Γ (NoLargeSortT (numT (encExpr Incomplete.succ)) =ₒ zero) := NoLargeSortT_succ_eq
  have hnsB : ∀ i : Nat, Thm env Γ (NoLargeSortT (numT (encExpr (.bvar i))) =ₒ zero) := fun i => by
    orw_ [numT_enc_bvar_mul i, numT_lit i, NoLargeSortT_bvar_mul (litTy i)]
  have hfl_z : ∀ {γ' : VExpr}, Tm env Γ γ' → Thm env Γ (flevelT (numT (encExpr Incomplete.zero)) γ' =ₒ lit 1) := fun hγ' => flevelT_zero_eq hγ'
  have hfl_s : ∀ {γ' : VExpr}, Tm env Γ γ' → Thm env Γ (flevelT (numT (encExpr Incomplete.succ)) γ' =ₒ lit 1) := fun hγ' => flevelT_succ_eq hγ'
  have hkr_z : ∀ {st' : VExpr}, Tm env Γ st' → Thm env Γ (krT (numT (encExpr Incomplete.zero)) st' =ₒ numT (encExpr Incomplete.zero)) := fun hst' => krT_zero_eq hst'
  have hkr_s : ∀ {st' : VExpr}, Tm env Γ st' → Thm env Γ (krT (numT (encExpr Incomplete.succ)) st' =ₒ numT (encExpr Incomplete.succ)) := fun hst' => krT_succ_eq hst'
  -- Helper: given `P_m = liftT m P 0` in lifted `(Δ', st')` and `arg` (`flevel = 1`, `krT arg = karg : natCode`),
  -- `appE P_m arg` has `BaseTyOK` + `SmallTyOK`!
  have hmkPApp : ∀ {m Δ' st' arg karg : VExpr}
      (hm : Tm env Γ m) (hΔ' : Tm env Γ Δ') (hst' : Tm env Γ st') (harg : Tm env Γ arg) (hkarg : Tm env Γ karg),
      Thm env Γ (CtxExtRel m Δ Δ') → Thm env Γ (LiftStRel m st st') →
      Thm env Γ (flevelT arg (stγ st') =ₒ lit 1) →
      Thm env Γ (krT arg st' =ₒ karg) →
      Thm env Γ (BDeriv natT Δ' karg karg natCode) →
      Thm env Γ (BaseTyOK Δ' (appE (liftT m P zero) arg) st' ∧ₒ SmallTyOK (appE (liftT m P zero) arg) Δ' st') := by
    intro m Δ' st' arg karg hm hΔ' hst' harg hkarg hctx hlst hfla hkra hbd_a
    have hflPm : Thm env Γ (flevelT (liftT m P zero) (stγ st') =ₒ lit 2) := by
      orw_ [LiftStRel_flevel hm hst hst' hP hlst, hPfl]
    have hkrPm : Thm env Γ (krT (liftT m P zero) st' =ₒ liftT m (krT P st) zero) := LiftStRel_kr hm hst hst' hP hlst
    have hrzPm : Thm env Γ (rzT (liftT m P zero) st' =ₒ liftT m (rzT P st) zero) := LiftStRel_rz hm hst hst' hP hlst
    have hfl_app : Thm env Γ (flevelT (appE (liftT m P zero) arg) (stγ st') =ₒ lit 2) := by
      unfold appE tagT; orw_ [flevelT_app (by otype) harg (by otype), hflPm]
    have hkr_app : Thm env Γ (krT (appE (liftT m P zero) arg) st' =ₒ appE (liftT m (krT P st) zero) karg) := by
      have h := krT_app_of_AppCompatAll_small (by otype) harg hst' (AppCompatAll_liftT hm hP hPac)
        (by orw_ [hflPm]; exact lit_lt (by decide : 0 < 2)) (by orw_ [hfla]; exact le_refl (litTy 1))
      orw_ [hkrPm, hkra] at h; exact h
    have hrz_app : Thm env Γ (rzT (appE (liftT m P zero) arg) st' =ₒ appE (liftT m (rzT P st) zero) karg) := by
      have h := rzT_of_krRzT_app_norm (by otype) harg hst' (by otype) (AppCompatAll_elim0 (by otype) harg hst' (AppCompatAll_liftT hm hP hPac))
      orw_ [hflPm, lit_sub 2 1, hrzPm, hkra,
        ifzT_of_pos (hpos := lit_lt (by decide : 0 < 2)),
        ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1))] at h
      exact h
    have hdkPm : Thm env Γ (BDeriv natT Δ' (liftT m (krT P st) zero) (liftT m (krT P st) zero) (piE natCode (sortE (krLevelT P st)))) := by
      have hw := bweak_ctxExtRel hm hΔ hΔ' (by otype) (by otype) (by otype) hctx hdkP
      have hlm : Thm env Γ (liftT m (motiveTyT (krLevelT P st)) zero =ₒ piE natCode (sortE (krLevelT P st))) := by
        unfold motiveTyT piE sortE natCode; orw_ [liftT_forallE hm (numTTy (encExpr nat)) (by otype) Obj.zeroTy,
          liftT_closed_expr nat 0 closed_nat' hm Obj.zeroTy (le_refl Obj.zeroTy), liftT_sort hm (by otype) (STy Obj.zeroTy)]
      exact bcongr_ty hlm hw
    have hdrPm : Thm env Γ (BDeriv natT Δ' (liftT m (rzT P st) zero) (liftT m (rzT P st) zero)
        (piE natCode (piE (appE (liftT (lit 1) (liftT m (krT P st) zero) zero) (bvarE zero)) predTyCode))) := by
      have hw := bweak_ctxExtRel hm hΔ hΔ' (by otype) (by otype) (by otype) hctx hdrP
      have hcomm := liftT_liftT_comm hm (by otype : Tm env Γ (krT P st)) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy)
      rw [show S zero = lit 1 from rfl] at hcomm
      have hlr : Thm env Γ (liftT m (piE natCode (piE (appE (liftT (lit 1) (krT P st) zero) (bvarE zero)) predTyCode)) zero =ₒ
          piE natCode (piE (appE (liftT (lit 1) (liftT m (krT P st) zero) zero) (bvarE zero)) predTyCode)) := by
        unfold piE appE tagT natCode predTyCode
        orw_ [liftT_forallE hm (numTTy (encExpr nat)) (by otype) Obj.zeroTy]
        rw [show S zero = lit 1 from rfl]
        orw_ [liftT_closed_expr nat 0 closed_nat' hm Obj.zeroTy (le_refl Obj.zeroTy),
          liftT_forallE hm (by otype) (numTTy (encExpr predTy)) (litTy 1),
          liftT_app hm (by otype) (bvarETy Obj.zeroTy) (litTy 1),
          ← hcomm, liftT_bvarE_lt hm Obj.zeroTy (litTy 1) (zero_lt_succ Obj.zeroTy),
          liftT_closed_expr predTy 0 closed_predTy hm (STy (litTy 1)) (zero_le (STy (litTy 1)))]
      exact bcongr_ty hlr hw
    have hbd_k : Thm env Γ (BDeriv natT Δ' (appE (liftT m (krT P st) zero) karg) (appE (liftT m (krT P st) zero) karg) (sortE (krLevelT P st))) :=
      bcongr_ty (instT_sort (by otype) hkarg Obj.zeroTy)
        (BDeriv_appDF_piE hΔ' natCodeTy (by otype) (by otype) (by otype) hkarg hkarg hdkPm hbd_a)
    have hbd_r : Thm env Γ (BDeriv natT Δ' (appE (liftT m (rzT P st) zero) karg) (appE (liftT m (rzT P st) zero) karg)
        (piE (appE (liftT m (krT P st) zero) karg) predTyCode)) := by
      have hi_ty : Thm env Γ (instT (piE (appE (liftT (lit 1) (liftT m (krT P st) zero) zero) (bvarE zero)) predTyCode) karg zero =ₒ
          piE (appE (liftT m (krT P st) zero) karg) predTyCode) := by
        unfold piE appE tagT predTyCode
        orw_ [instT_forallE (by otype) (numTTy (encExpr predTy)) hkarg Obj.zeroTy, instT_app (by otype) (bvarETy Obj.zeroTy) hkarg Obj.zeroTy,
          instT_liftT_self (by otype : Tm env Γ (liftT m (krT P st) zero)) hkarg Obj.zeroTy, instT_bvarE_eq hkarg Obj.zeroTy, liftT_zero_n hkarg Obj.zeroTy,
          instT_closed_expr predTy 0 closed_predTy hkarg (STy Obj.zeroTy) (zero_le (STy Obj.zeroTy))]
      have hA_ty : Tm env Γ (instT (piE (appE (liftT (lit 1) (liftT m (krT P st) zero) zero) (bvarE zero)) predTyCode) karg zero) :=
        instTTy (piETy (appETy (liftTTy (litTy 1) (liftTTy hm (krTTy hP hst) Obj.zeroTy) Obj.zeroTy) (bvarETy Obj.zeroTy)) predTyCodeTy) hkarg Obj.zeroTy
      have hB_ty : Tm env Γ (piE (appE (liftT m (krT P st) zero) karg) predTyCode) :=
        piETy (appETy (liftTTy hm (krTTy hP hst) Obj.zeroTy) hkarg) predTyCodeTy
      have hE_ty : Tm env Γ (appE (liftT m (rzT P st) zero) karg) :=
        appETy (liftTTy hm (rzTTy hP hst) Obj.zeroTy) hkarg
      exact bcongr_ty (hg := hΔ') (he1 := hE_ty) (he2 := hE_ty) (hA := hA_ty) (hA' := hB_ty) hi_ty
        (BDeriv_appDF_piE hΔ' natCodeTy (piETy (appETy (liftTTy (litTy 1) (liftTTy hm (krTTy hP hst) Obj.zeroTy) Obj.zeroTy) (bvarETy Obj.zeroTy)) predTyCodeTy)
          (liftTTy hm (rzTTy hP hst) Obj.zeroTy) (liftTTy hm (rzTTy hP hst) Obj.zeroTy) hkarg hkarg hdrPm hbd_a)
    have hb : Thm env Γ (BaseTyOK Δ' (appE (liftT m P zero) arg) st') := by
      unfold BaseTyOK
      refine Thm.conjI (by otype) (by otype)
        (by ointro_c h1; olift_c hfl_app; orw_ [hfl_app] at h1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp h1) (by otype)) ?_
      ointro_c _h; ointro_c _h; olift_c hvl_le1; olift_c hvl_le1; olift_c hkr_app; olift_c hkr_app; olift_c hrz_app; olift_c hrz_app
      olift_c hbd_k; olift_c hbd_k; olift_c hbd_r; olift_c hbd_r
      refine Thm.exI (by otype) (by otype : Tm env _ (krLevelT P.lift.lift st.lift.lift)) ?_
      onorm_c; orw_ [hkr_app, hrz_app]
      exact Thm.conjI (by otype) (by otype) hvl_le1 (Thm.conjI (by otype) (by otype) hbd_k hbd_r)
    have hs := SmallTyOK_of_ne5 (appETy (liftTTy hm hP Obj.zeroTy) harg) hΔ' hst' (mod7_tag_ne 3 5 (by decide) (by decide) (by decide) (by otype))
    exact Thm.conjI (by otype) (by otype) hb hs
  -- Build the concrete instantiated domains `zP`, `sP` and states `st1`, `st2`, `st3`
  let zP := appE P (numT (encExpr Incomplete.zero))
  let sP := piE (numT (encExpr nat)) (piE (appE (liftT (lit 1) P zero) (numT (encExpr (.bvar 0))))
      (appE (liftT (lit 2) P zero) (numT (encExpr (.app Incomplete.succ (.bvar 1))))))
  have hiz_eq : Thm env Γ (instT (numT (encExpr zeroTy)) P zero =ₒ zP) := by
    unfold zeroTy zP appE tagT
    orw_ [numT_enc_app (.bvar 0) Incomplete.zero, instT_app (numTTy _) (numTTy _) hP Obj.zeroTy,
      numT_enc_bvar_mul 0, numT_lit 0, instT_bvar_eq hP Obj.zeroTy, liftT_zero_n hP Obj.zeroTy,
      instT_closed_expr Incomplete.zero 0 closed_zero' hP Obj.zeroTy (le_refl Obj.zeroTy)]
  have his_eq : Thm env Γ (instT (numT (encExpr succTy)) P (lit 1) =ₒ piE (numT (encExpr nat))
      (piE (appE (liftT (lit 2) P zero) (numT (encExpr (.bvar 0))))
           (appE (liftT (lit 3) P zero) (numT (encExpr (.app Incomplete.succ (.bvar 1))))))) := by
    have heq : succTy = .forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))) := rfl
    rw [heq]; unfold piE appE tagT
    orw_ [numT_enc_forallE nat _, instT_forallE (by otype) (by otype) hP (litTy 1),
      instT_closed_expr nat 0 closed_nat' hP (litTy 1) (zero_le (litTy 1))]
    rw [show S (lit 1) = lit 2 from rfl]
    orw_ [numT_enc_forallE (.app (.bvar 2) (.bvar 0)) _, instT_forallE (by otype) (by otype) hP (litTy 2),
      numT_enc_app (.bvar 2) (.bvar 0), instT_app (by otype) (by otype) hP (litTy 2),
      numT_enc_bvar_mul 2, numT_lit 2, instT_bvar_eq hP (litTy 2),
      numT_enc_bvar_mul 0, numT_lit 0, instT_bvar_lt Obj.zeroTy hP (litTy 2) (lit_lt (by decide : 0 < 2))]
    rw [show S (lit 2) = lit 3 from rfl]
    orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1)), instT_app (by otype) (by otype) hP (litTy 3),
      numT_enc_bvar_mul 3, numT_lit 3, instT_bvar_eq hP (litTy 3),
      instT_closed_expr (.app Incomplete.succ (.bvar 1)) 2 (by simp [Incomplete.succ, VExpr.ClosedN]) hP (litTy 3) (lit_le (by decide : 2 ≤ 3))]
  -- Step 0: `zP` at `(Δ, st)`
  have hok_zP : Thm env Γ (BaseTyOK Δ zP st ∧ₒ SmallTyOK zP Δ st) := by
    have h := hmkPApp Obj.zeroTy hΔ hst (numTTy (encExpr Incomplete.zero)) (numTTy (encExpr Incomplete.zero))
      (CtxExtRel_zero hΔ) (LiftStRel_zero hst) (hfl_z (by otype)) (hkr_z hst) (BDeriv_zero_ty hΔ)
    orw_ [liftT_zero_n hP Obj.zeroTy] at h; exact h
  have hfl_zP : Thm env Γ (flevelT zP (stγ st) =ₒ lit 2) := by
    dsimp only [zP]; unfold appE tagT; orw_ [flevelT_app hP (numTTy _) (by otype), hPfl]
  have hns_zP : Thm env Γ (NoLargeSortT zP =ₒ zero) := by
    dsimp only [zP]; exact NoLargeSortT_app hP (numTTy _)
  let st1 := extSt zP st
  let Δ1 := S (pair (domT zP st) Δ)
  have hctx1 : Thm env Γ (CtxExtRel (lit 1) Δ Δ1) := CtxExtRel_cons (by otype) hΔ
  have hlst1 : Thm env Γ (LiftStRel (lit 1) st st1) := LiftStRel_ext (by otype) hst
  -- Step 1: `instT succTy P 1` at `(Δ1, st1)`
  let sP1 := piE (numT (encExpr nat)) (piE (appE (liftT (lit 2) P zero) (numT (encExpr (.bvar 0))))
      (appE (liftT (lit 3) P zero) (numT (encExpr (.app Incomplete.succ (.bvar 1))))))
  let st1a := extSt (numT (encExpr nat)) st1
  let Δ1a := S (pair (domT (numT (encExpr nat)) st1) Δ1)
  have hctx2 : Thm env Γ (CtxExtRel (lit 2) Δ Δ1a) := by
    have h := CtxExtRel_trans (litTy 1) (litTy 1) hΔ (by otype : Tm env Γ Δ1) (by otype : Tm env Γ Δ1a) hctx1
      (CtxExtRel_cons (by otype : Tm env Γ (domT (numT (encExpr nat)) st1)) (by otype : Tm env Γ Δ1))
    orw_ [add_lit 1 1] at h; exact h
  have hlst2 : Thm env Γ (LiftStRel (lit 2) st st1a) := by
    have h := LiftStRel_trans (litTy 1) (litTy 1) hst (by otype : Tm env Γ st1) (by otype : Tm env Γ st1a) hlst1 (LiftStRel_ext (numTTy _) (by otype : Tm env Γ st1))
    orw_ [add_lit 1 1] at h; exact h
  have hγ1a : Thm env Γ (stγ st1a =ₒ S (pair (lit 1) (stγ st1))) := by dsimp only [st1a]; unfold extSt; orw_ [stγ_pack, flevelT_nat_c (by otype), lit_sub 2 1]
  have hdomN1 : Thm env Γ (domT (numT (encExpr nat)) st1 =ₒ natCode) := domT_nat_eq (by otype)
  have hlk_1a_n : Thm env Γ (lookT Δ1a zero =ₒ S natCode) := by
    dsimp only [Δ1a]; orw_ [lookT_cons_zero (by otype) (by otype), hdomN1]
    unfold natCode; orw_ [liftT_closed_expr nat 0 closed_nat' (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)]
  have hkr_b0_1a : Thm env Γ (krT (numT (encExpr (.bvar 0))) st1a =ₒ bvarE zero) := by
    orw_ [numT_enc_bvar_mul 0, numT_lit 0]; have h := krT_bvar Obj.zeroTy (by otype : Tm env Γ st1a)
    unfold bvarE tagT at h; rw [lit_zero] at h; orw_ [add_zero] at h
    have hfl_b0 : Thm env Γ (nthLvlT zero (stγ st1a) =ₒ lit 1) := by
      dsimp only [st1a]; unfold extSt; orw_ [stγ_pack, flevelT_nat_c (by otype), lit_sub 2 1, nthLvlT_zero_cons]
    have hnb_b0 : Thm env Γ (nthBvarT zero (stK st1a) (stSh st1a) =ₒ bvarE zero) := by
      dsimp only [st1a]; unfold extSt; orw_ [stK_pack, stSh_pack, nthBvarT_zero_cons]
    orw_ [hfl_b0, hnb_b0, ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1))] at h; exact h
  have hok_P20 := hmkPApp (litTy 2) (by otype : Tm env Γ Δ1a) (by otype : Tm env Γ st1a) (numTTy (encExpr (.bvar 0))) (bvarETy Obj.zeroTy)
    hctx2 hlst2 (by orw_ [numT_enc_bvar_mul 0, numT_lit 0, flevelT_bvar0, hγ1a, nthLvlT_zero_cons]) hkr_b0_1a (bbvar hlk_1a_n)
  let p20 := appE (liftT (lit 2) P zero) (numT (encExpr (.bvar 0)))
  let st1b := extSt p20 st1a
  let Δ1b := S (pair (domT p20 st1a) Δ1a)
  have hctx3 : Thm env Γ (CtxExtRel (lit 3) Δ Δ1b) := by
    have h := CtxExtRel_trans (litTy 2) (litTy 1) hΔ (by otype : Tm env Γ Δ1a) (by otype : Tm env Γ Δ1b) hctx2
      (CtxExtRel_cons (by otype : Tm env Γ (domT p20 st1a)) (by otype : Tm env Γ Δ1a))
    orw_ [add_lit 1 2] at h; exact h
  have hlst3 : Thm env Γ (LiftStRel (lit 3) st st1b) := by
    have h := LiftStRel_trans (litTy 2) (litTy 1) hst (by otype : Tm env Γ st1a) (by otype : Tm env Γ st1b) hlst2 (LiftStRel_ext (by otype : Tm env Γ p20) (by otype : Tm env Γ st1a))
    orw_ [add_lit 1 2] at h; exact h
  have hfl_p20 : Thm env Γ (flevelT p20 (stγ st1a) =ₒ lit 2) := by
    dsimp only [p20]; unfold appE tagT; orw_ [flevelT_app (by otype) (numTTy _) (by otype), LiftStRel_flevel (litTy 2) hst (by otype) hP hlst2, hPfl]
  have hγ1b : Thm env Γ (stγ st1b =ₒ S (pair (lit 1) (stγ st1a))) := by dsimp only [st1b]; unfold extSt; orw_ [stγ_pack, hfl_p20, lit_sub 2 1]
  have hlk_1b_n : Thm env Γ (lookT Δ1b (lit 1) =ₒ S natCode) := by
    dsimp only [Δ1b]; rw [show lit 1 = S zero from rfl]; orw_ [lookT_cons_succ (by otype) (by otype) Obj.zeroTy, hlk_1a_n, ifzT_succ, sub_one_succ]
    unfold natCode; orw_ [liftT_closed_expr nat 0 closed_nat' (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)]
  have hkr_b1_1b : Thm env Γ (krT (numT (encExpr (.bvar 1))) st1b =ₒ bvarE (lit 1)) := by
    have h1 : Thm env Γ (numT (encExpr (.bvar 1)) =ₒ liftT (lit 1) (numT (encExpr (.bvar 0))) zero) := by
      orw_ [numT_enc_bvar_mul 1, numT_enc_bvar_mul 0, numT_lit 1, numT_lit 0, liftT_bvar_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero]
    orw_ [h1, krT_lift1_ext (numTTy _) (by otype) (by otype : Tm env Γ st1a), hkr_b0_1a, liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero]
  have hkr_s1_1b : Thm env Γ (krT (numT (encExpr (.app Incomplete.succ (.bvar 1)))) st1b =ₒ appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) := by
    orw_ [numT_enc_app Incomplete.succ (.bvar 1)]
    have hne4 : Thm env Γ (¬ₒ (mod 7 (numT (encExpr Incomplete.succ)) =ₒ lit 4)) := by
      have heq : encExpr Incomplete.succ = encExpr (.const ``Nat.succ []) := rfl
      rw [heq]; orw_ [numT_enc_const ``Nat.succ []]; exact mod7_tag_ne 2 4 (by decide) (by decide) (by decide) (by otype)
    have hfl_b1 : Thm env Γ (flevelT (numT (encExpr (.bvar 1))) (stγ st1b) =ₒ lit 1) := by
      orw_ [numT_enc_bvar_mul 1, numT_lit 1, flevelT_bvar0, hγ1b]
      rw [show lit 1 = S zero from rfl]
      orw_ [nthLvlT_succ_cons, hγ1a, nthLvlT_zero_cons]
      exact Thm.refl (litTy 1)
    have hst1b_t : Tm env Γ st1b := by dsimp only [st1b, st1a, st1, p20, zP]; exact extStTy (appETy (liftTTy (litTy 2) hP Obj.zeroTy) (numTTy _)) (extStTy (numTTy _) (extStTy (appETy hP (numTTy _)) hst))
    have hk := krT_app_ne4 (numTTy (encExpr Incomplete.succ)) (numTTy (encExpr (.bvar 1))) hst1b_t hne4
    orw_ [hfl_s (stγTy hst1b_t), hfl_b1, lit_sub 2 1,
      ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1)), ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1)),
      hkr_s hst1b_t, hkr_b1_1b] at hk
    unfold appE at hk ⊢; exact hk
  have hbd_s1_1b : Thm env Γ (BDeriv natT Δ1b (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) (appE (numT (encExpr Incomplete.succ)) (bvarE (lit 1))) natCode) := by
    have hs_ty := BDeriv_succ_ty (env := env) (by otype : Tm env Γ Δ1b)
    exact bcongr_ty (instT_closed_expr nat 0 closed_nat' (bvarETy (litTy 1)) Obj.zeroTy (zero_le Obj.zeroTy))
      (BDeriv_appDF_piE (by otype) natCodeTy natCodeTy (numTTy _) (numTTy _) (bvarETy (litTy 1)) (bvarETy (litTy 1)) hs_ty (bbvar hlk_1b_n))
  have hok_P3s := hmkPApp (litTy 3) (by otype : Tm env Γ Δ1b) (by otype : Tm env Γ st1b) (numTTy (encExpr (.app Incomplete.succ (.bvar 1))))
    (by otype) hctx3 hlst3 (by orw_ [numT_enc_app Incomplete.succ (.bvar 1), flevelT_app (by otype) (by otype) (by otype), hfl_s (by otype)]) hkr_s1_1b hbd_s1_1b
  have hok_N1 : Thm env Γ (BaseTyOK Δ1 (numT (encExpr nat)) st1 ∧ₒ SmallTyOK (numT (encExpr nat)) Δ1 st1) :=
    Thm.conjI (by otype) (by otype) (BaseTyOK_nat (by otype) (by otype))
      (SmallTyOK_of_ne5 (numTTy _) (by otype) (by otype) (by
        have heq : encExpr nat = encExpr (.const ``Nat []) := rfl
        rw [heq]; orw_ [numT_enc_const ``Nat []]; exact mod7_tag_ne 2 5 (by decide) (by decide) (by decide) (by otype)))
  have hok_sP1 : Thm env Γ (BaseTyOK Δ1 sP1 st1 ∧ₒ SmallTyOK sP1 Δ1 st1) :=
    BaseSmallTyOK_pi (numTTy _) (by otype) (by otype) (by otype)
      (by orw_ [flevelT_nat_c (by otype)]; exact lit_le (by decide : 1 ≤ 2)) (by orw_ [flevelT_nat_c (by otype)]; exact le_refl (litTy 2)) hnsN hok_N1
      (BaseSmallTyOK_pi (by otype) (by otype) (by otype) (by otype)
        (by orw_ [hfl_p20]; exact lit_le (by decide : 1 ≤ 2)) (by orw_ [hfl_p20]; exact le_refl (litTy 2))
        (NoLargeSortT_app (by otype) (numTTy _))
        hok_P20 hok_P3s)
  have hfl_sP1 : Thm env Γ (flevelT sP1 (stγ st1) =ₒ lit 2) := by
    dsimp only [sP1]; unfold piE appE tagT
    orw_ [flevelT_forallE (numTTy _) (by otype) (by otype), flevelT_forallE (by otype) (by otype) (by otype),
      flevelT_app (by otype) (numTTy _) (by otype)]
    have hfl3 : Thm env Γ (flevelT (liftT (lit 3) P zero) (stγ st1b) =ₒ lit 2) := by
      orw_ [LiftStRel_flevel (litTy 3) hst (by otype) hP hlst3, hPfl]
    dsimp only [st1b, st1a] at hfl3; unfold extSt at hfl3; orw_ [stγ_pack, stγ_pack] at hfl3; exact hfl3
  have hns_sP1 : Thm env Γ (NoLargeSortT sP1 =ₒ zero) := by
    dsimp only [sP1]
    orw_ [NoLargeSortT_pi (numTTy _) (by otype), hnsN, NoLargeSortT_pi (by otype) (by otype),
      NoLargeSortT_app (by otype) (numTTy _), NoLargeSortT_app (by otype) (numTTy _), add_zero, add_zero]
  let st2 := extSt sP1 st1
  let Δ2 := S (pair (domT sP1 st1) Δ1)
  have hst1_t : Tm env Γ st1 := by dsimp only [st1, zP]; exact extStTy (appETy hP (numTTy _)) hst
  have hΔ1_t : Tm env Γ Δ1 := by dsimp only [Δ1, zP]; exact STy (pairTy (domTTy (appETy hP (numTTy _)) hst) hΔ)
  have hsP1_t : Tm env Γ sP1 := by dsimp only [sP1]; exact piETy (numTTy _) (piETy (appETy (liftTTy (litTy 2) hP Obj.zeroTy) (numTTy _)) (appETy (liftTTy (litTy 3) hP Obj.zeroTy) (numTTy _)))
  have hst2_t : Tm env Γ st2 := by dsimp only [st2]; exact extStTy hsP1_t hst1_t
  have hΔ2_t : Tm env Γ Δ2 := by dsimp only [Δ2]; exact STy (pairTy (domTTy hsP1_t hst1_t) hΔ1_t)
  have hctx2' : Thm env Γ (CtxExtRel (lit 2) Δ Δ2) := by
    have h := CtxExtRel_trans (litTy 1) (litTy 1) hΔ hΔ1_t hΔ2_t hctx1
      (CtxExtRel_cons (domTTy hsP1_t hst1_t) hΔ1_t)
    orw_ [add_lit 1 1] at h; exact h
  have hlst2' : Thm env Γ (LiftStRel (lit 2) st st2) := by
    have h := LiftStRel_trans (litTy 1) (litTy 1) hst hst1_t hst2_t hlst1 (LiftStRel_ext hsP1_t hst1_t)
    orw_ [add_lit 1 1] at h; exact h
  let st3 := extSt (numT (encExpr nat)) st2
  let Δ3 := S (pair (domT (numT (encExpr nat)) st2) Δ2)
  have hst3_t : Tm env Γ st3 := by dsimp only [st3]; exact extStTy (numTTy _) hst2_t
  have hΔ3_t : Tm env Γ Δ3 := by dsimp only [Δ3]; exact STy (pairTy (domTTy (numTTy _) hst2_t) hΔ2_t)
  have hctx3' : Thm env Γ (CtxExtRel (lit 3) Δ Δ3) := by
    have h := CtxExtRel_trans (litTy 2) (litTy 1) hΔ hΔ2_t hΔ3_t hctx2'
      (CtxExtRel_cons (domTTy (numTTy _) hst2_t) hΔ2_t)
    orw_ [add_lit 1 2] at h; exact h
  have hlst3' : Thm env Γ (LiftStRel (lit 3) st st3) := by
    have h := LiftStRel_trans (litTy 2) (litTy 1) hst hst2_t hst3_t hlst2' (LiftStRel_ext (numTTy _) hst2_t)
    orw_ [add_lit 1 2] at h; exact h
  have hγ3' : Thm env Γ (stγ st3 =ₒ S (pair (lit 1) (stγ st2))) := by dsimp only [st3]; unfold extSt; orw_ [stγ_pack, flevelT_nat_c (stγTy hst2_t), lit_sub 2 1]
  have hdomN2' : Thm env Γ (domT (numT (encExpr nat)) st2 =ₒ natCode) := domT_nat_eq hst2_t
  have hlk_3'_n : Thm env Γ (lookT Δ3 zero =ₒ S natCode) := by
    dsimp only [Δ3]; orw_ [lookT_cons_zero (domTTy (numTTy _) hst2_t) hΔ2_t, hdomN2']
    unfold natCode; orw_ [liftT_closed_expr nat 0 closed_nat' (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)]
  have hkr_b0_3' : Thm env Γ (krT (numT (encExpr (.bvar 0))) st3 =ₒ bvarE zero) := by
    orw_ [numT_enc_bvar_mul 0, numT_lit 0]; have h := krT_bvar Obj.zeroTy hst3_t
    unfold bvarE tagT at h; rw [lit_zero] at h; orw_ [add_zero] at h
    have hfl_b0 : Thm env Γ (nthLvlT zero (stγ st3) =ₒ lit 1) := by
      dsimp only [st3]; unfold extSt; orw_ [stγ_pack, flevelT_nat_c (stγTy hst2_t), lit_sub 2 1, nthLvlT_zero_cons]
    have hnb_b0 : Thm env Γ (nthBvarT zero (stK st3) (stSh st3) =ₒ bvarE zero) := by
      dsimp only [st3]; unfold extSt; orw_ [stK_pack, stSh_pack, nthBvarT_zero_cons]
    orw_ [hfl_b0, hnb_b0, ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1))] at h; exact h
  have hok_N2' : Thm env Γ (BaseTyOK Δ2 (numT (encExpr nat)) st2 ∧ₒ SmallTyOK (numT (encExpr nat)) Δ2 st2) :=
    Thm.conjI (by otype) (by otype) (BaseTyOK_nat hΔ2_t hst2_t)
      (SmallTyOK_of_ne5 (numTTy _) hΔ2_t hst2_t (by
        have heq : encExpr nat = encExpr (.const ``Nat []) := rfl
        rw [heq]; orw_ [numT_enc_const ``Nat []]; exact mod7_tag_ne 2 5 (by decide) (by decide) (by decide) (by otype)))
  have wrap2 : ∀ {R : VExpr} (hR : Tm env Γ R),
      Thm env Γ (BaseTyOK Δ2 R st2 ∧ₒ SmallTyOK R Δ2 st2) →
      Thm env Γ (BaseTyOK Δ (piE zP (piE sP1 R)) st ∧ₒ SmallTyOK (piE zP (piE sP1 R)) Δ st) := fun {R} hR hokR =>
    BaseSmallTyOK_pi (by dsimp only [zP]; exact appETy hP (numTTy _)) (piETy hsP1_t hR) hΔ hst
      (by orw_ [hfl_zP]; exact lit_le (by decide : 1 ≤ 2)) (by orw_ [hfl_zP]; exact le_refl (litTy 2)) hns_zP hok_zP
      (BaseSmallTyOK_pi hsP1_t hR hΔ1_t hst1_t (by orw_ [hfl_sP1]; exact lit_le (by decide : 1 ≤ 2)) (by orw_ [hfl_sP1]; exact le_refl (litTy 2)) hns_sP1 hok_sP1 hokR)
  -- Dispatch on the 3 `Case4BaseT` possibilities
  have his_eq' : Thm env Γ (instT (numT (encExpr succTy)) P (lit 1) =ₒ sP1) := his_eq
  obtain ⟨_, _, hdisj⟩ := Case4BaseT_elim (piETy hD hB) hcb
  refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
    (fun hr => by
      onorm_c at hr ⊢; olift_c hiz_eq; olift_c his_eq'
      let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) hr
      have hP1 : Tm env Γ1 (liftN 1 P) := by otype
      have hBeq : Thm env Γ1 (liftN 1 B =ₒ piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy)) (piE (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0))))))) := by
        unfold recTyT at hr; exact (piE_inj (by otype) (by otype) (by otype) (by otype) hr).2
      have hb0_lt3 : Thm env Γ1 (instT (numT (encExpr (.bvar 0))) (liftN 1 P) (lit 3) =ₒ numT (encExpr (.bvar 0))) := by
        orw_ [numT_enc_bvar_mul 0, numT_lit 0, instT_bvar_lt Obj.zeroTy hP1 (litTy 3) (lit_lt (by decide : 0 < 3))]
      have hinstB : Thm env Γ1 (instT (liftN 1 B) (liftN 1 P) zero =ₒ piE (liftN 1 zP) (piE (liftN 1 sP1) (piE (numT (encExpr nat)) (appE (liftT (lit 3) (liftN 1 P) zero) (numT (encExpr (.bvar 0))))))) := by
        orw_ [hBeq]; unfold piE appE tagT
        orw_ [instT_forallE (numTTy _) (by otype) hP1 Obj.zeroTy, hiz_eq]
        rw [show S zero = lit 1 from rfl]
        orw_ [instT_forallE (numTTy _) (by otype) hP1 (litTy 1), his_eq']
        rw [show S (lit 1) = lit 2 from rfl]
        orw_ [instT_forallE (numTTy _) (numTTy _) hP1 (litTy 2),
          instT_closed_expr nat 0 closed_nat' hP1 (litTy 2) (zero_le (litTy 2))]
        rw [show S (lit 2) = lit 3 from rfl]
        orw_ [numT_enc_app (.bvar 3) (.bvar 0), instT_app (numTTy _) (numTTy _) hP1 (litTy 3),
          numT_enc_bvar_mul 3, numT_lit 3, instT_bvar_eq hP1 (litTy 3), hb0_lt3]
      orw_ [hinstB]
      have hok_all := wrap2 (piETy (numTTy _) (appETy (liftTTy (litTy 3) hP Obj.zeroTy) (numTTy _)))
        (BaseSmallTyOK_pi (numTTy _) (appETy (liftTTy (litTy 3) hP Obj.zeroTy) (numTTy _)) hΔ2_t hst2_t
          (by orw_ [flevelT_nat_c (stγTy hst2_t)]; exact lit_le (by decide : 1 ≤ 2)) (by orw_ [flevelT_nat_c (stγTy hst2_t)]; exact le_refl (litTy 2)) hnsN hok_N2'
          (hmkPApp (litTy 3) hΔ3_t hst3_t (numTTy (encExpr (.bvar 0))) (bvarETy Obj.zeroTy)
            hctx3' hlst3' (by orw_ [numT_enc_bvar_mul 0, numT_lit 0, flevelT_bvar0, hγ3', nthLvlT_zero_cons]) hkr_b0_3' (bbvar hlk_3'_n)))
      olift_c hok_all; exact hok_all)
    (fun hrest => by
      onorm_c at hrest ⊢
      refine Thm.disjEH (by otype) (by otype) (by otype) hrest
        (fun hiz => by
          onorm_c at hiz ⊢; olift_c hiz_eq; olift_c his_eq'; olift_c hiz_eq; olift_c his_eq'
          let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hiz
          have hP2 : Tm env Γ2 (liftN 1 (liftN 1 P)) := by otype
          have hBeq : Thm env Γ2 (liftN 1 (liftN 1 B) =ₒ piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy)) (numT (encExpr (.app (.bvar 2) Incomplete.zero))))) := by
            unfold iotaZeroTyT at hiz; exact (piE_inj (by otype) (by otype) (by otype) (by otype) hiz).2
          have hinstB : Thm env Γ2 (instT (liftN 1 (liftN 1 B)) (liftN 1 (liftN 1 P)) zero =ₒ piE (liftN 1 (liftN 1 zP)) (piE (liftN 1 (liftN 1 sP1)) (appE (liftT (lit 2) (liftN 1 (liftN 1 P)) zero) (numT (encExpr Incomplete.zero))))) := by
            orw_ [hBeq]; unfold piE appE tagT
            orw_ [instT_forallE (numTTy _) (by otype) hP2 Obj.zeroTy, hiz_eq]
            rw [show S zero = lit 1 from rfl]
            orw_ [instT_forallE (numTTy _) (numTTy _) hP2 (litTy 1), his_eq']
            rw [show S (lit 1) = lit 2 from rfl]
            orw_ [numT_enc_app (.bvar 2) Incomplete.zero, instT_app (numTTy _) (numTTy _) hP2 (litTy 2),
              numT_enc_bvar_mul 2, numT_lit 2, instT_bvar_eq hP2 (litTy 2),
              instT_closed_expr Incomplete.zero 0 closed_zero' hP2 (litTy 2) (zero_le (litTy 2))]
          orw_ [hinstB]
          have hok_all := wrap2 (appETy (liftTTy (litTy 2) hP Obj.zeroTy) (numTTy _))
            (hmkPApp (litTy 2) hΔ2_t hst2_t (numTTy (encExpr Incomplete.zero)) (numTTy (encExpr Incomplete.zero))
              hctx2' hlst2' (hfl_z (stγTy hst2_t)) (hkr_z hst2_t) (BDeriv_zero_ty hΔ2_t))
          olift_c hok_all; olift_c hok_all; exact hok_all)
        (fun his => by
          onorm_c at his ⊢; olift_c hiz_eq; olift_c his_eq'; olift_c hiz_eq; olift_c his_eq'
          let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) his
          have hP2 : Tm env Γ2 (liftN 1 (liftN 1 P)) := by otype
          have hBeq : Thm env Γ2 (liftN 1 (liftN 1 B) =ₒ piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy)) (piE (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0)))))))) := by
            unfold iotaSuccTyT at his; exact (piE_inj (by otype) (by otype) (by otype) (by otype) his).2
          have hinstB : Thm env Γ2 (instT (liftN 1 (liftN 1 B)) (liftN 1 (liftN 1 P)) zero =ₒ
              piE (liftN 1 (liftN 1 zP)) (piE (liftN 1 (liftN 1 sP1)) (piE (numT (encExpr nat)) (appE (liftT (lit 3) (liftN 1 (liftN 1 P)) zero) (numT (encExpr (.app Incomplete.succ (.bvar 0)))))))) := by
            orw_ [hBeq]; unfold piE appE tagT
            orw_ [instT_forallE (numTTy _) (by otype) hP2 Obj.zeroTy, hiz_eq]
            rw [show S zero = lit 1 from rfl]
            orw_ [instT_forallE (numTTy _) (by otype) hP2 (litTy 1), his_eq']
            rw [show S (lit 1) = lit 2 from rfl]
            orw_ [instT_forallE (numTTy _) (numTTy _) hP2 (litTy 2),
              instT_closed_expr nat 0 closed_nat' hP2 (litTy 2) (zero_le (litTy 2))]
            rw [show S (lit 2) = lit 3 from rfl]
            orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0)), instT_app (numTTy _) (numTTy _) hP2 (litTy 3),
              numT_enc_bvar_mul 3, numT_lit 3, instT_bvar_eq hP2 (litTy 3),
              instT_closed_expr (.app Incomplete.succ (.bvar 0)) 1 (by simp [Incomplete.succ, VExpr.ClosedN]) hP2 (litTy 3) (lit_le (by decide : 1 ≤ 3))]
          orw_ [hinstB]
          have hkr_s0_3' : Thm env Γ (krT (numT (encExpr (.app Incomplete.succ (.bvar 0)))) st3 =ₒ appE (numT (encExpr Incomplete.succ)) (bvarE zero)) := by
            orw_ [numT_enc_app Incomplete.succ (.bvar 0)]
            have hne4 : Thm env Γ (¬ₒ (mod 7 (numT (encExpr Incomplete.succ)) =ₒ lit 4)) := by
              have heq : encExpr Incomplete.succ = encExpr (.const ``Nat.succ []) := rfl
              rw [heq]; orw_ [numT_enc_const ``Nat.succ []]; exact mod7_tag_ne 2 4 (by decide) (by decide) (by decide) (by otype)
            have hfl_b0 : Thm env Γ (flevelT (numT (encExpr (.bvar 0))) (stγ st3) =ₒ lit 1) := by
              orw_ [numT_enc_bvar_mul 0, numT_lit 0, flevelT_bvar0, hγ3', nthLvlT_zero_cons]
            have hk := krT_app_ne4 (numTTy (encExpr Incomplete.succ)) (numTTy (encExpr (.bvar 0))) hst3_t hne4
            orw_ [hfl_s (stγTy hst3_t), hfl_b0, lit_sub 2 1,
              ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1)), ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1)),
              hkr_s hst3_t, hkr_b0_3'] at hk
            unfold appE at hk ⊢; exact hk
          have hbd_s0_3' : Thm env Γ (BDeriv natT Δ3 (appE (numT (encExpr Incomplete.succ)) (bvarE zero)) (appE (numT (encExpr Incomplete.succ)) (bvarE zero)) natCode) := by
            have hs_ty := BDeriv_succ_ty (env := env) hΔ3_t
            exact bcongr_ty (instT_closed_expr nat 0 closed_nat' (bvarETy Obj.zeroTy) Obj.zeroTy (zero_le Obj.zeroTy))
              (BDeriv_appDF_piE hΔ3_t natCodeTy natCodeTy (numTTy _) (numTTy _) (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) hs_ty (bbvar hlk_3'_n))
          have hok_all := wrap2 (piETy (numTTy _) (appETy (liftTTy (litTy 3) hP Obj.zeroTy) (numTTy _)))
            (BaseSmallTyOK_pi (numTTy _) (appETy (liftTTy (litTy 3) hP Obj.zeroTy) (numTTy _)) hΔ2_t hst2_t
              (by orw_ [flevelT_nat_c (stγTy hst2_t)]; exact lit_le (by decide : 1 ≤ 2)) (by orw_ [flevelT_nat_c (stγTy hst2_t)]; exact le_refl (litTy 2)) hnsN hok_N2'
              (hmkPApp (litTy 3) hΔ3_t hst3_t (numTTy (encExpr (.app Incomplete.succ (.bvar 0))))
                (by otype) hctx3' hlst3' (by orw_ [numT_enc_app Incomplete.succ (.bvar 0), flevelT_app (numTTy _) (numTTy _) (stγTy hst3_t), hfl_s (stγTy hst3_t)]) hkr_s0_3' hbd_s0_3'))
          olift_c hok_all; olift_c hok_all; exact hok_all))

theorem BaseTyOK_ctx_conv_replace {Δ X1 X2 u k A st : VExpr}
    (hΔ : Tm env Γ Δ) (hX1 : Tm env Γ X1) (hX2 : Tm env Γ X2) (hu : Tm env Γ u) (hk : Tm env Γ k)
    (hA : Tm env Γ A) (hst : Tm env Γ st)
    (hk_lt : Thm env Γ (k <ₒ lenListT Δ))
    (hXeq : Thm env Γ (BDeriv natT (dropLvlT (S k) Δ) X1 X2 (tagT 7 1 u)))
    (hb : Thm env Γ (BaseTyOK (replaceCtxT X1 Δ k) A st)) :
    Thm env Γ (BaseTyOK (replaceCtxT X2 Δ k) A st) := by
  unfold BaseTyOK at hb ⊢
  have h1 := Thm.conjE1 (by otype) (by otype) hb
  have h2 := Thm.conjE2 (by otype) (by otype) hb
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · ointro_c hf1; olift_c h1; olift_c hk_lt; olift_c hXeq
    exact BDeriv.ctx_conv_replace (by otype) (by otype) (by otype) (by otype) (by otype)
      (by otype) (by otype) (by otype) hk_lt hXeq (h1.mp hf1)
  · ointro_c hf2; ointro_c hsm; olift_c h2; olift_c h2; olift_c hk_lt; olift_c hk_lt; olift_c hXeq; olift_c hXeq; olift_c hf2
    have c := (h2.mp hf2).mp hsm
    refine Thm.exE (by otype) c ?_
    onorm_c; ointro_c hu'
    olift_c hk_lt; olift_c hk_lt; olift_c hXeq; olift_c hXeq
    have hle := Thm.conjE1 (by otype) (by otype) hu'
    have hbd1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hu')
    have hbd2 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hu')
    refine Thm.exI (by otype) (by otype : Tm env _ (.bvar 1)) (by
      onorm_c
      exact Thm.conjI (by otype) (by otype) hle
        (Thm.conjI (by otype) (by otype)
          (BDeriv.ctx_conv_replace (by otype) (by otype) (by otype) (by otype) (by otype)
            (by otype) (by otype) (by otype) hk_lt hXeq hbd1)
          (BDeriv.ctx_conv_replace (by otype) (by otype) (by otype) (by otype) (by otype)
              (by otype) (by otype) (by otype) hk_lt hXeq hbd2)))

private theorem SmallTyOK_ctx_conv_replace_c :
    Thm env [] (∀ₒ A, ∀ₒ Δ, ∀ₒ st, ∀ₒ X1, ∀ₒ X2, ∀ₒ u, ∀ₒ k,
      k <ₒ lenListT Δ →ₒ
      BDeriv natT (dropLvlT (S k) Δ) X1 X2 (tagT 7 1 u) →ₒ
      SmallTyOK A (replaceCtxT X1 Δ k) st →ₒ
      SmallTyOK A (replaceCtxT X2 Δ k) st) := by
  refine Thm.sind (by otype) ?_
  unfold below; onorm_c
  ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hlt; ointro_c hXeq; ointro_c hok
  olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih
  olift_c hlt; olift_c hlt; olift_c hXeq
  -- ctx: 0:hok, 1:hXeq, 2:hlt, 3:k, 4:u, 5:X2, 6:X1, 7:st, 8:Δ, 9:ih, 10:A
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hok
  have hA : Tm env Γc (.bvar 10) := by otype
  have hΔ : Tm env Γc (.bvar 8) := by otype
  have hst : Tm env Γc (.bvar 7) := by otype
  have hX1 : Tm env Γc (.bvar 6) := by otype
  have hX2 : Tm env Γc (.bvar 5) := by otype
  have hu : Tm env Γc (.bvar 4) := by otype
  have hk : Tm env Γc (.bvar 3) := by otype
  have hunf := (Thm.iffE1 (SmallTyOKTy hA (by otype : Tm env Γc (replaceCtxT (.bvar 6) (.bvar 8) (.bvar 3))) hst) (by otype)
    (SmallTyOK_unfold hA (by otype : Tm env Γc (replaceCtxT (.bvar 6) (.bvar 8) (.bvar 3))) hst)).mp hok
  refine (Thm.iffE2 (SmallTyOKTy hA (by otype : Tm env Γc (replaceCtxT (.bvar 5) (.bvar 8) (.bvar 3))) hst) (by otype)
    (SmallTyOK_unfold hA (by otype : Tm env Γc (replaceCtxT (.bvar 5) (.bvar 8) (.bvar 3))) hst)).mp ?_
  dsimp only [Γc] at ih hlt hXeq hunf ⊢
  ointro_c hm5; ointro_c hDns; ointro_c hfl
  olift_c ih; olift_c ih; olift_c ih; olift_c hlt; olift_c hlt; olift_c hlt
  olift_c hXeq; olift_c hXeq; olift_c hXeq; olift_c hunf; olift_c hunf; olift_c hunf
  olift_c hm5; olift_c hm5; olift_c hDns
  have hdiv := tag7_sub_lt (by decide) (by decide) (by otype : Tm env _ (.bvar 13)) hm5
  have hDlt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.fst_le (by otype)) hdiv
  have hBlt := lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdiv
  have hr := ((hunf.mp hm5).mp hDns).mp hfl
  have hbD := Thm.conjE1 (by otype) (by otype) hr
  have r1 := Thm.conjE2 (by otype) (by otype) hr
  have hbB := Thm.conjE1 (by otype) (by otype) r1
  have r1b := Thm.conjE2 (by otype) (by otype) r1
  have hD1or2 := Thm.conjE1 (by otype) (by otype) r1b
  have r2 := Thm.conjE2 (by otype) (by otype) r1b
  have hsD := Thm.conjE1 (by otype) (by otype) r2
  have hsB := Thm.conjE2 (by otype) (by otype) r2
  -- For `B`, lift the replacement from `(Δ, k)` to `(S (pair (domT D st) Δ), S k)`.
  let Γc2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hfl
  have hltS : Thm env Γc2 (S (.bvar 6) <ₒ lenListT (S (pair (domT (fst (div 7 (.bvar 13))) (.bvar 10)) (.bvar 11)))) := by
    orw_ [lenListT_cons (by otype : Tm env Γc2 (domT (fst (div 7 (.bvar 13))) (.bvar 10))) (by otype : Tm env Γc2 (.bvar 11))]
    exact succ_le_succ (STy (by otype : Tm env Γc2 (.bvar 6))) (by otype : Tm env Γc2 (lenListT (.bvar 11))) hlt
  have hXeqS : Thm env Γc2 (BDeriv natT (dropLvlT (S (S (.bvar 6))) (S (pair (domT (fst (div 7 (.bvar 13))) (.bvar 10)) (.bvar 11)))) (.bvar 9) (.bvar 8) (tagT 7 1 (.bvar 7))) := by
    orw_ [dropLvlT_succ_cons (by otype : Tm env Γc2 (S (.bvar 6))) (by otype : Tm env Γc2 (domT (fst (div 7 (.bvar 13))) (.bvar 10))) (by otype : Tm env Γc2 (.bvar 11))]
    exact hXeq
  have hrep1 : Thm env Γc2 (replaceCtxT (.bvar 9) (S (pair (domT (fst (div 7 (.bvar 13))) (.bvar 10)) (.bvar 11))) (S (.bvar 6)) =ₒ
      S (pair (domT (fst (div 7 (.bvar 13))) (.bvar 10)) (replaceCtxT (.bvar 9) (.bvar 11) (.bvar 6)))) :=
    replaceCtxT_cons_succ (by otype : Tm env Γc2 (.bvar 9)) (by otype : Tm env Γc2 (domT (fst (div 7 (.bvar 13))) (.bvar 10))) (by otype : Tm env Γc2 (.bvar 11)) (by otype : Tm env Γc2 (.bvar 6))
  have hrep2 : Thm env Γc2 (replaceCtxT (.bvar 8) (S (pair (domT (fst (div 7 (.bvar 13))) (.bvar 10)) (.bvar 11))) (S (.bvar 6)) =ₒ
      S (pair (domT (fst (div 7 (.bvar 13))) (.bvar 10)) (replaceCtxT (.bvar 8) (.bvar 11) (.bvar 6)))) :=
    replaceCtxT_cons_succ (by otype : Tm env Γc2 (.bvar 8)) (by otype : Tm env Γc2 (domT (fst (div 7 (.bvar 13))) (.bvar 10))) (by otype : Tm env Γc2 (.bvar 11)) (by otype : Tm env Γc2 (.bvar 6))
  have hbD' := BaseTyOK_ctx_conv_replace (by otype : Tm env Γc2 (.bvar 11)) (by otype : Tm env Γc2 (.bvar 9))
    (by otype : Tm env Γc2 (.bvar 8)) (by otype : Tm env Γc2 (.bvar 7)) (by otype : Tm env Γc2 (.bvar 6))
    (by otype : Tm env Γc2 (fst (div 7 (.bvar 13)))) (by otype : Tm env Γc2 (.bvar 10)) hlt hXeq hbD
  have hbB' : Thm env Γc2 (BaseTyOK (S (pair (domT (fst (div 7 (.bvar 13))) (.bvar 10)) (replaceCtxT (.bvar 8) (.bvar 11) (.bvar 6))))
      (snd (div 7 (.bvar 13))) (extSt (fst (div 7 (.bvar 13))) (.bvar 10))) := by
    orw_ [← hrep1] at hbB
    have h := BaseTyOK_ctx_conv_replace (by otype : Tm env Γc2 (S (pair (domT (fst (div 7 (.bvar 13))) (.bvar 10)) (.bvar 11))))
      (by otype : Tm env Γc2 (.bvar 9)) (by otype : Tm env Γc2 (.bvar 8)) (by otype : Tm env Γc2 (.bvar 7))
      (by otype : Tm env Γc2 (S (.bvar 6))) (by otype : Tm env Γc2 (snd (div 7 (.bvar 13))))
      (by otype : Tm env Γc2 (extSt (fst (div 7 (.bvar 13))) (.bvar 10))) hltS hXeqS hbB
    orw_ [hrep2] at h; exact h
  have sD0 := Thm.allE ih (by otype : Tm env Γc2 (fst (div 7 (.bvar 13))))
  onorm_c at sD0
  have sD := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (sD0.mp hDlt)
    (by otype : Tm env Γc2 (.bvar 11))) (by otype : Tm env Γc2 (.bvar 10))) (by otype : Tm env Γc2 (.bvar 9))) (by otype : Tm env Γc2 (.bvar 8))) (by otype : Tm env Γc2 (.bvar 7))) (by otype : Tm env Γc2 (.bvar 6))
  onorm_c at sD
  have hsD' := ((sD.mp hlt).mp hXeq).mp hsD
  have sB0 := Thm.allE ih (by otype : Tm env Γc2 (snd (div 7 (.bvar 13))))
  onorm_c at sB0
  have sB := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (sB0.mp hBlt)
    (by otype : Tm env Γc2 (S (pair (domT (fst (div 7 (.bvar 13))) (.bvar 10)) (.bvar 11))))) (by otype : Tm env Γc2 (extSt (fst (div 7 (.bvar 13))) (.bvar 10))))
    (by otype : Tm env Γc2 (.bvar 9))) (by otype : Tm env Γc2 (.bvar 8))) (by otype : Tm env Γc2 (.bvar 7))) (by otype : Tm env Γc2 (S (.bvar 6)))
  onorm_c at sB
  have hsB' : Thm env Γc2 (SmallTyOK (snd (div 7 (.bvar 13))) (S (pair (domT (fst (div 7 (.bvar 13))) (.bvar 10)) (replaceCtxT (.bvar 8) (.bvar 11) (.bvar 6))))
      (extSt (fst (div 7 (.bvar 13))) (.bvar 10))) := by
    orw_ [← hrep1] at hsB
    have h := ((sB.mp hltS).mp hXeqS).mp hsB
    orw_ [hrep2] at h; exact h
  exact Thm.conjI (by otype) (by otype) hbD'
    (Thm.conjI (by otype) (by otype) hbB'
      (Thm.conjI (by otype) (by otype) hD1or2
        (Thm.conjI (by otype) (by otype) hsD' hsB')))

theorem BaseTyOK_ctx_conv0 {Δ X1 X2 u A st : VExpr}
    (hΔ : Tm env Γ Δ) (hX1 : Tm env Γ X1) (hX2 : Tm env Γ X2) (hu : Tm env Γ u)
    (hA : Tm env Γ A) (hst : Tm env Γ st)
    (hXeq : Thm env Γ (BDeriv natT Δ X1 X2 (tagT 7 1 u)))
    (hb : Thm env Γ (BaseTyOK (S (pair X1 Δ)) A st)) :
    Thm env Γ (BaseTyOK (S (pair X2 Δ)) A st) := by
  have hlt : Thm env Γ (zero <ₒ lenListT (S (pair X1 Δ))) := by
    orw_ [lenListT_cons hX1 hΔ]; exact zero_lt_succ (by otype)
  have hXeq' : Thm env Γ (BDeriv natT (dropLvlT (S zero) (S (pair X1 Δ))) X1 X2 (tagT 7 1 u)) := by
    orw_ [dropLvlT_succ_cons Obj.zeroTy hX1 hΔ, dropLvlT_zero hΔ]; exact hXeq
  have h1 := replaceCtxT_cons_zero hX1 hX1 hΔ
  have h2 := replaceCtxT_cons_zero hX2 hX1 hΔ
  orw_ [← h1] at hb
  have h := BaseTyOK_ctx_conv_replace (by otype) hX1 hX2 hu Obj.zeroTy hA hst hlt hXeq' hb
  orw_ [h2] at h; exact h

theorem SmallTyOK_ctx_conv0 {Δ X1 X2 u A st : VExpr}
    (hΔ : Tm env Γ Δ) (hX1 : Tm env Γ X1) (hX2 : Tm env Γ X2) (hu : Tm env Γ u)
    (hA : Tm env Γ A) (hst : Tm env Γ st)
    (hXeq : Thm env Γ (BDeriv natT Δ X1 X2 (tagT 7 1 u)))
    (hs : Thm env Γ (SmallTyOK A (S (pair X1 Δ)) st)) :
    Thm env Γ (SmallTyOK A (S (pair X2 Δ)) st) := by
  have hlt : Thm env Γ (zero <ₒ lenListT (S (pair X1 Δ))) := by
    orw_ [lenListT_cons hX1 hΔ]; exact zero_lt_succ (by otype)
  have hXeq' : Thm env Γ (BDeriv natT (dropLvlT (S zero) (S (pair X1 Δ))) X1 X2 (tagT 7 1 u)) := by
    orw_ [dropLvlT_succ_cons Obj.zeroTy hX1 hΔ, dropLvlT_zero hΔ]; exact hXeq
  have h1 := replaceCtxT_cons_zero hX1 hX1 hΔ
  have h2 := replaceCtxT_cons_zero hX2 hX1 hΔ
  orw_ [← h1] at hs
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (SmallTyOK_ctx_conv_replace_c (env := env)).weak0 hA)
    (by otype : Tm env Γ (S (pair X1 Δ)))) hst) hX1) hX2) hu) Obj.zeroTy
  onorm_c at s
  have h := ((s.mp hlt).mp hXeq').mp hs
  orw_ [h2] at h; exact h

/-- Environment-level `SmallTyOK`: every binding `i : A` in `g` has `BaseTyOK` + `SmallTyOK` on `A'`
    and unconditional `SmallTyOK` on `nthBvarT i θ sh`. -/
noncomputable def EnvSmallTyOK (Δ g θ sh st : VExpr) : VExpr :=
  ∀ₒ i, ∀ₒ A, lookT g.lift.lift i =ₒ S A →ₒ
    BaseTyOK Δ.lift.lift (parSubT θ.lift.lift sh.lift.lift A) st.lift.lift ∧ₒ
    SmallTyOK (parSubT θ.lift.lift sh.lift.lift A) Δ.lift.lift st.lift.lift ∧ₒ
    SmallTyOK (nthBvarT i θ.lift.lift sh.lift.lift) Δ.lift.lift st.lift.lift

@[obj_simp] theorem EnvSmallTyOK_liftN {Δ g θ sh st : VExpr} {m k : Nat} :
    (EnvSmallTyOK Δ g θ sh st).liftN m k =
      EnvSmallTyOK (Δ.liftN m k) (g.liftN m k) (θ.liftN m k) (sh.liftN m k) (st.liftN m k) := by
  simp only [EnvSmallTyOK, obj_simp, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] theorem EnvSmallTyOK_inst {Δ g θ sh st x : VExpr} {k : Nat} :
    (EnvSmallTyOK Δ g θ sh st).inst x k =
      EnvSmallTyOK (Δ.inst x k) (g.inst x k) (θ.inst x k) (sh.inst x k) (st.inst x k) := by
  simp only [EnvSmallTyOK, obj_simp, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

theorem EnvSmallTyOKTy {Δ g θ sh st : VExpr}
    (hΔ : Tm env Γ Δ) (hg : Tm env Γ g) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hst : Tm env Γ st) :
    env.HasType Γ (EnvSmallTyOK Δ g θ sh st) (.sort .zero) := by
  unfold EnvSmallTyOK; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine EnvSmallTyOKTy ?_ ?_ ?_ ?_ ?_) <;> otype))

theorem EnvSmallTyOK_elim {Δ g θ sh st i A : VExpr}
    (hi : Tm env Γ i) (hA : Tm env Γ A)
    (hest : Thm env Γ (EnvSmallTyOK Δ g θ sh st))
    (hlk : Thm env Γ (lookT g i =ₒ S A)) :
    Thm env Γ (BaseTyOK Δ (parSubT θ sh A) st ∧ₒ
      SmallTyOK (parSubT θ sh A) Δ st ∧ₒ SmallTyOK (nthBvarT i θ sh) Δ st) := by
  unfold EnvSmallTyOK at hest
  have s := Thm.allE (Thm.allE hest hi) hA; onorm_c at s
  exact s.mp hlk

attribute [local irreducible] EnvSmallTyOK

theorem EnvSmallTyOK_zero : Thm env Γ (EnvSmallTyOK zero zero zero zero (packSt zero zero zero zero zero)) := by
  unfold EnvSmallTyOK; ointro_c; ointro_c; ointro_c hlk
  orw_ [lookT_zero (by otype)] at hlk
  exact Thm.exfalso ((succ_ne_zero (by otype)).mp (osymm hlk)) (by otype)

theorem EnvSmallTyOK_ext_small {Δ g θ sh st D : VExpr}
    (hΔ : Tm env Γ Δ) (hg : Tm env Γ g) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hst : Tm env Γ st) (hD : Tm env Γ D)
    (hbD : Thm env Γ (BaseTyOK Δ (parSubT θ sh D) st))
    (hsD : Thm env Γ (SmallTyOK (parSubT θ sh D) Δ st))
    (henv : Thm env Γ (EnvSmallTyOK Δ g θ sh st)) :
    Thm env Γ (EnvSmallTyOK (S (pair (domT (parSubT θ sh D) st) Δ)) (S (pair D g)) (extSubT θ) (S sh) (extSt (parSubT θ sh D) st)) := by
  unfold EnvSmallTyOK at henv ⊢
  ointro_c; ointro_c; ointro_c hlk
  olift_c hbD; olift_c hbD; olift_c hbD; olift_c hsD; olift_c hsD; olift_c hsD
  olift_c henv; olift_c henv; olift_c henv
  refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hlk; olift_c hbD; olift_c hsD
    orw_ [hz, lookT_cons_zero (by otype) (by otype)] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
    orw_ [hAeq, parSubT_ext_lift1_zero (by otype) (by otype) (by otype), hz, nthBvarT_extSubT_zero (by otype) (by otype)]
    exact Thm.conjI (by otype) (by otype)
      (BaseTyOK_lift1_ext (by otype) (by otype) (by otype) (by otype) hbD)
      (Thm.conjI (by otype) (by otype)
        (SmallTyOK_lift1_ext (by otype) (by otype) (by otype) (by otype) hsD)
        (SmallTyOK_of_ne5 (bvarETy Obj.zeroTy) (by otype) (by otype) (mod7_tag_ne 0 5 (by decide) (by decide) (by decide) Obj.zeroTy)))
  · ointro_c; ointro_c hS; olift_c hlk; olift_c hlk; olift_c henv; olift_c henv
    orw_ [hS, lookT_cons_succ (by otype) (by otype) (by otype)] at hlk
    refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift (.bvar 1))) (by otype)
      (by ointro_c hz0; olift_c hlk; orw_ [hz0, ifzT_zero] at hlk; exact Thm.exfalso ((succ_ne_zero (by otype)).mp (osymm hlk)) (by otype)) ?_
    ointro_c; ointro_c hS0; olift_c hlk; olift_c hlk; olift_c hS; olift_c hS; olift_c henv; olift_c henv
    orw_ [hS0, ifzT_succ, sub_one_succ] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
    have s := Thm.allE (Thm.allE henv (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 1)); onorm_c at s
    have hr := s.mp hS0
    have hb0 := Thm.conjE1 (by otype) (by otype) hr
    have hs0 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hr)
    have hv0 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hr)
    orw_ [hAeq, parSubT_ext_lift1_zero (by otype) (by otype) (by otype), hS, nthBvarT_extSubT_succ (by otype) (by otype) (by otype)]
    exact Thm.conjI (by otype) (by otype)
      (BaseTyOK_lift1_ext (by otype) (by otype) (by otype) (by otype) hb0)
      (Thm.conjI (by otype) (by otype)
        (SmallTyOK_lift1_ext (by otype) (by otype) (by otype) (by otype) hs0)
        (SmallTyOK_lift1_ext (by otype) (by otype) (by otype) (by otype) hv0))

theorem EnvSmallTyOK_beta_cons {Δ g θ sh st D a' : VExpr}
    (hΔ : Tm env Γ Δ) (hg : Tm env Γ g) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hst : Tm env Γ st)
    (hD : Tm env Γ D) (ha' : Tm env Γ a')
    (hbD : Thm env Γ (BaseTyOK Δ (parSubT θ sh D) st))
    (hsD : Thm env Γ (SmallTyOK (parSubT θ sh D) Δ st))
    (ha'ok : Thm env Γ (SmallTyOK a' Δ st))
    (henv : Thm env Γ (EnvSmallTyOK Δ g θ sh st)) :
    Thm env Γ (EnvSmallTyOK Δ (S (pair D g)) (S (pair a' θ)) sh st) := by
  unfold EnvSmallTyOK at henv ⊢
  ointro_c; ointro_c; ointro_c hlk
  olift_c hbD; olift_c hbD; olift_c hbD; olift_c hsD; olift_c hsD; olift_c hsD
  olift_c ha'ok; olift_c ha'ok; olift_c ha'ok; olift_c henv; olift_c henv; olift_c henv
  refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hlk; olift_c hbD; olift_c hsD; olift_c ha'ok
    orw_ [hz, lookT_cons_zero (by otype) (by otype)] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
    orw_ [hAeq, parSubT_cons_lift1_zero (by otype) (by otype) (by otype) (by otype), hz, nthBvarT_zero_cons (by otype) (by otype) (by otype)]
    exact Thm.conjI (by otype) (by otype) hbD (Thm.conjI (by otype) (by otype) hsD ha'ok)
  · ointro_c; ointro_c hS; olift_c hlk; olift_c hlk; olift_c henv; olift_c henv
    orw_ [hS, lookT_cons_succ (by otype) (by otype) (by otype)] at hlk
    refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift (.bvar 1))) (by otype)
      (by ointro_c hz0; olift_c hlk; orw_ [hz0, ifzT_zero] at hlk; exact Thm.exfalso ((succ_ne_zero (by otype)).mp (osymm hlk)) (by otype)) ?_
    ointro_c; ointro_c hS0; olift_c hlk; olift_c hlk; olift_c hS; olift_c hS; olift_c henv; olift_c henv
    orw_ [hS0, ifzT_succ, sub_one_succ] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp (osymm hlk)
    orw_ [hAeq, parSubT_cons_lift1_zero (by otype) (by otype) (by otype) (by otype), hS, nthBvarT_succ_cons (by otype) (by otype) (by otype) (by otype)]
    have s := Thm.allE (Thm.allE henv (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 1)); onorm_c at s
    exact s.mp hS0

private theorem CtxOkTyT_of_TypeEnvRelFull {Δ g γ θ sh st : VExpr}
    (hΔ : Tm env Γ Δ) (hg : Tm env Γ g) (hγ : Tm env Γ γ) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hst : Tm env Γ st)
    (henvK : Thm env Γ (TypeEnvRelFull Δ g γ θ sh st ∧ₒ EnvNonBasePos g θ sh st)) :
    Thm env Γ (CtxOkTyT g) :=
  CtxOkTyT_of_EnvData hΔ hg hγ hθ hsh hst (unpackEnv hΔ hg hγ hθ hsh hst henvK)

theorem isLargeT_parSubT_st {θ sh γ st : VExpr}
    (hfv : Thm env Γ (∀ₒ i, flevelT (nthBvarT i θ.lift sh.lift) (stγ st.lift) =ₒ nthLvlT i γ.lift))
    (hnsv : Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero))
    (hθ : Tm env Γ θ := by otype) (hsh : Tm env Γ sh := by otype)
    (hγ : Tm env Γ γ := by otype) (hst : Tm env Γ st := by otype)
    {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (isLargeT (parSubT θ sh e) (stγ st) =ₒ isLargeT e γ) :=
  isLargeT_parSubT hθ hsh he hγ (stγTy hst)
    (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])) (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))

theorem Case4HeadT_parSubT' {e θ sh : VExpr}
    (h0 : Thm env Γ (Case4HeadT e =ₒ zero))
    (hnsv : Thm env Γ (∀ₒ i, NoLargeSortT (nthBvarT i θ.lift sh.lift) =ₒ zero))
    (he : Tm env Γ e := by otype) (hθ : Tm env Γ θ := by otype) (hsh : Tm env Γ sh := by otype) :
    Thm env Γ (Case4HeadT (parSubT θ sh e) =ₒ zero) :=
  Case4HeadT_parSubT he hθ hsh h0 hnsv

theorem Case4BaseT_of_largeDom_pi {g e1 e2 D B γ : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hD : Tm env Γ D) (hB : Tm env Γ B) (hγ : Tm env Γ γ)
    (hd : Thm env Γ (BDeriv natT g e1 e2 (tagT 7 5 (pair D B))))
    (hcs : Thm env Γ (CtxSortsOKT g)) (hfl : Thm env Γ (FLevelOKT g γ))
    (hle3 : Thm env Γ (CtxFLevelLe3T g γ)) (hc3 : Thm env Γ (CtxFLevel3IsLargeFamT g γ))
    (hc4 : Thm env Γ (CtxCase4HeadT g γ)) (hsn : Thm env Γ (CtxSmallNoLargeT g γ))
    (hDlf : Thm env Γ (isLargeFamT D =ₒ zero)) :
    Thm env Γ (Case4BaseT (tagT 7 5 (pair D B)) =ₒ zero) := by
  have hDlg := isLargeFamT_isLargeT_pos hD hγ hDlf
  have hpi_le3 := bdefeq_flevel_le3_nat hg he1 he2 (by otype) hγ hd hcs hfl hle3
  have hfe := (bdefeq_flevel_nat hg he1 he2 (by otype) hγ hd hcs hfl).2
  have hpi_ge1 : Thm env Γ (lit 1 ≤ₒ flevelT (tagT 7 5 (pair D B)) γ) := by
    orw_ [← hfe]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
  have hpi_fl2 : Thm env Γ (flevelT (tagT 7 5 (pair D B)) γ =ₒ lit 2) :=
    Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 3) hpi_le3)
      (fun hf3 => by
        onorm_c at hf3 ⊢; olift_c hd; olift_c hcs; olift_c hfl; olift_c hc3; olift_c hDlg
        let Γf3 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
        have hlf := bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hd hcs hfl hc3 hf3
        have hlf_p := isLargeFamT_pi (by otype : Tm env Γf3 D.lift) (by otype : Tm env Γf3 B.lift)
        unfold piE at hlf_p; orw_ [hlf_p] at hlf
        have hDsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γf3 γ.lift) (add_eq_zero_both' (by otype) (by otype) hlf).1
        orw_ [hDsm] at hDlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hDlg) (by otype))
      (fun hlt3 => by
        onorm_c at hlt3 ⊢
        olift_c hd; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn; olift_c hpi_ge1; olift_c hDlg
        exact Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 2) (le_of_succ_le_succ (by otype) (litTy 2) hlt3))
          (fun hf2 => hf2)
          (fun hlt2 => by
            onorm_c at hlt2 ⊢
            olift_c hd; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn; olift_c hpi_ge1; olift_c hDlg
            let Γlt2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hlt2
            have hf1 := le_antisymm (by otype) (litTy 1) (le_of_succ_le_succ (by otype) (litTy 1) hlt2) hpi_ge1
            have hsm_pi := isLargeT_zero_of_flevel_le1 (by otype : Tm env Γlt2 (tagT 7 5 (pair D.lift.lift B.lift.lift)))
              (by otype : Tm env Γlt2 γ.lift.lift) (by orw_ [hf1, lit_sub 1 1])
            have hns_pi := bdefeq_small_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hd hcs hfl hle3 hc3 hc4 hsn hsm_pi
            have hns_p := NoLargeSortT_pi (by otype : Tm env Γlt2 D.lift.lift) (by otype : Tm env Γlt2 B.lift.lift)
            unfold piE at hns_p; orw_ [hns_p] at hns_pi
            have hDsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γlt2 γ.lift.lift) (add_eq_zero_both' (by otype) (by otype) hns_pi).1
            orw_ [hDsm] at hDlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hDlg) (by otype)))
  have hpi_lg : Thm env Γ (zero <ₒ isLargeT (tagT 7 5 (pair D B)) γ) := by
    orw_ [flevelT_forallE hD hB hγ] at hpi_fl2
    have hlg_p := isLargeT_pi hD hB hγ
    unfold piE at hlg_p; orw_ [hlg_p, hpi_fl2, lit_sub 2 1]
    rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ, ifzT_of_pos (hpos := hDlg)]; exact zero_lt_succ Obj.zeroTy
  have hc4h := bdefeq_Case4HeadT_nat hg he1 he2 (by otype) hγ hd hcs hfl hc4 hpi_lg hpi_fl2
  exact Thm.disjEH (by otype) (by otype) (by otype) (Case4HeadT_pi_cases hD hB hc4h)
    (fun hb => hb)
    (fun hstep => by
      onorm_c at hstep ⊢; olift_c hDlg
      have hDsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env _ γ.lift) (Thm.conjE1 (by otype) (by otype) hstep)
      orw_ [hDsm] at hDlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hDlg) (by otype))

private noncomputable def smallTyP (g e1 e2 A : VExpr) : VExpr :=
  ∀ₒ Δ, ∀ₒ γ, ∀ₒ θ, ∀ₒ sh, ∀ₒ st,
    (TypeEnvRelFull Δ g.lift.lift.lift.lift.lift γ θ sh st ∧ₒ
     EnvNonBasePos g.lift.lift.lift.lift.lift θ sh st ∧ₒ
     EnvSmallTyOK Δ g.lift.lift.lift.lift.lift θ sh st) →ₒ
    BaseTyOK Δ (parSubT θ sh A.lift.lift.lift.lift.lift) st ∧ₒ
    SmallTyOK (parSubT θ sh A.lift.lift.lift.lift.lift) Δ st ∧ₒ
    SmallTyOK (parSubT θ sh e1.lift.lift.lift.lift.lift) Δ st ∧ₒ
    SmallTyOK (parSubT θ sh e2.lift.lift.lift.lift.lift) Δ st

@[obj_simp] private theorem smallTyP_liftN (g e1 e2 A : VExpr) (m k : Nat) :
    (smallTyP g e1 e2 A).liftN m k = smallTyP (g.liftN m k) (e1.liftN m k) (e2.liftN m k) (A.liftN m k) := by
  simp only [smallTyP, obj_simp, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]
  repeat (first | rfl | congr 1 | simp only [Nat.lt_succ_self, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true])

@[obj_simp] private theorem smallTyP_inst (g e1 e2 A x : VExpr) (k : Nat) :
    (smallTyP g e1 e2 A).inst x k = smallTyP (g.inst x k) (e1.inst x k) (e2.inst x k) (A.inst x k) := by
  simp only [smallTyP, obj_simp, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]
  repeat (first | rfl | congr 1 | simp only [Nat.lt_succ_self, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true])

private theorem smallTyPTy {g e1 e2 A : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A) :
    env.HasType Γ (smallTyP g e1 e2 A) (.sort .zero) := by
  unfold smallTyP; otype

private theorem small_ty_rule_appDF {Γ' : List VExpr} {g D B f1 f2 a1 a2 : VExpr}
    (hg : Tm env Γ' g) (hD : Tm env Γ' D) (hB : Tm env Γ' B)
    (hf1 : Tm env Γ' f1) (hf2 : Tm env Γ' f2) (ha1 : Tm env Γ' a1) (ha2 : Tm env Γ' a2)
    (hdf : Thm env Γ' (BDeriv natT g f1 f2 (tagT 7 5 (pair D B))))
    (hda : Thm env Γ' (BDeriv natT g a1 a2 D))
    (ihf : Thm env Γ' (smallTyP g f1 f2 (tagT 7 5 (pair D B))))
    (iha : Thm env Γ' (smallTyP g a1 a2 D)) :
    Thm env Γ' (smallTyP g (tagT 7 3 (pair f1 a1)) (tagT 7 3 (pair f2 a2)) (instT B a1 zero)) := by
  unfold smallTyP at ihf iha ⊢; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hdf; olift_c hdf; olift_c hdf; olift_c hdf; olift_c hdf; olift_c hdf
  olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda
  olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf; olift_c ihf
  olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
  have henvF := Thm.conjE1 (by otype) (by otype) henv
  have hnbp := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) henv)
  have henvK := Thm.conjI (by otype) (by otype) henvF hnbp
  have sf := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihf (by otype : Tm env Γc (.bvar 5)))
    (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at sf
  have sa := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE iha (by otype : Tm env Γc (.bvar 5)))
    (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at sa
  have hrf := sf.mp henv; have hra := sa.mp henv
  have hsPi := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hrf)
  have ha1_ok := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hra))
  have hps1 := parSubT_app (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc f1.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc a1.lift.lift.lift.lift.lift.lift)
  have hps2 := parSubT_app (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc f2.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc a2.lift.lift.lift.lift.lift.lift)
  have hpsA := parSubT_inst0_zero (by otype : Tm env Γc a1.lift.lift.lift.lift.lift.lift)
    (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift)
  have hpsA_inst := instT0_parSubT_ext_zero (by otype : Tm env Γc (parSubT (.bvar 3) (.bvar 2) a1.lift.lift.lift.lift.lift.lift))
    (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift)
  have hpsPi := parSubT_pi (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift)
  unfold appE at hps1 hps2; unfold piE at hpsPi
  orw_ [hps1, hps2, hpsA, ← hpsA_inst]
  orw_ [hpsPi] at hsPi
  have happ_ne : ∀ {x y : VExpr} (hx : Tm env Γc x) (hy : Tm env Γc y), Thm env Γc (SmallTyOK (tagT 7 3 (pair x y)) (.bvar 5) (.bvar 1)) := fun hx hy =>
    SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (mod7_tag_ne 3 5 (by decide) (by decide) (by decide) (by otype))
  have hoka := Thm.conjE1 (by otype) (by otype) (kr_sound_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hda henvK)
  have he := Thm.conjE1 (by otype) (by otype) henvF
  unfold TypeEnvRel at he
  have hcs := Thm.conjE1 (by otype) (by otype) he
  have r1 := Thm.conjE2 (by otype) (by otype) he; have hfl := Thm.conjE1 (by otype) (by otype) r1
  have r2 := Thm.conjE2 (by otype) (by otype) r1; have hle3 := Thm.conjE1 (by otype) (by otype) r2
  have r3 := Thm.conjE2 (by otype) (by otype) r2; have hc3 := Thm.conjE1 (by otype) (by otype) r3
  have r4 := Thm.conjE2 (by otype) (by otype) r3; have hc4 := Thm.conjE1 (by otype) (by otype) r4
  have r5 := Thm.conjE2 (by otype) (by otype) r4; have hsn := Thm.conjE1 (by otype) (by otype) r5
  have r6 := Thm.conjE2 (by otype) (by otype) r5; have hch := Thm.conjE1 (by otype) (by otype) r6
  have r7 := Thm.conjE2 (by otype) (by otype) r6; have hfv := Thm.conjE1 (by otype) (by otype) r7
  have r8 := Thm.conjE2 (by otype) (by otype) r7; have hnsv := Thm.conjE1 (by otype) (by otype) r8
  have hfa := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 4)) hda hcs hfl
  have hDle3 := bdefeq_flevel_le3_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 4)) hda hcs hfl hle3
  have ha1'ns := NoLargeSortT_parSubT' (Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hda)) hnsv
  have ha1'sm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γc (stγ (.bvar 1))) ha1'ns
  have hac_a1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hoka))
  have hok_ctx := CtxOkTyT_of_TypeEnvRelFull (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henvK
  have hpi_cases := okTyT_pi_cases (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift)
    (bdefeq_okTyT_nat (by otype) (by otype) (by otype) (by otype) hdf hok_ctx)
  have hfa1 := hfa.1; have hfa2 := hfa.2
  have hres_A : Thm env Γc (BaseTyOK (.bvar 5) (instT (parSubT (extSubT (.bvar 3)) (S (.bvar 2)) B.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 3) (.bvar 2) a1.lift.lift.lift.lift.lift.lift) zero) (.bvar 1) ∧ₒ
      SmallTyOK (instT (parSubT (extSubT (.bvar 3)) (S (.bvar 2)) B.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 3) (.bvar 2) a1.lift.lift.lift.lift.lift.lift) zero) (.bvar 5) (.bvar 1)) := by
    dsimp only [Γc] at hdf hda hsPi ha1_ok hoka hcs hfl hle3 hc3 hc4 hsn hch hfv hnsv hfa1 hfa2 hDle3 ha1'ns ha1'sm hac_a1 hpi_cases ⊢
    refine Thm.disjEH (by otype) (by otype) (by otype) hpi_cases
      (fun hsubA => by
        -- Subcase A: small domain `NoLargeSortT D = 0`
        onorm_c at hsubA ⊢
        olift_c hda; olift_c hsPi; olift_c ha1_ok; olift_c hoka
        olift_c hcs; olift_c hfl; olift_c hc3; olift_c hch; olift_c hfv; olift_c hnsv
        olift_c hfa1; olift_c hfa2; olift_c hDle3; olift_c ha1'ns; olift_c ha1'sm; olift_c hac_a1
        let Γa := (fun {Γ} (_ : Thm env Γ _) => Γ) hsubA
        have hDns := Thm.conjE1 (by otype) (by otype) hsubA
        have hD'ns := NoLargeSortT_parSubT' (θ := .bvar 4) (sh := .bvar 3) hDns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
        have hD'sm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γa (stγ (.bvar 2))) hD'ns
        have hDsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γa (.bvar 5)) hDns
        have hDge1 : Thm env Γa (lit 1 ≤ₒ flevelT D.lift.lift.lift.lift.lift.lift.lift (.bvar 5)) := by
          orw_ [← hfa2]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
        have hDle2 : Thm env Γa (flevelT D.lift.lift.lift.lift.lift.lift.lift (.bvar 5) ≤ₒ lit 2) := by
          dsimp only [Γa] at hDsm ⊢
          exact Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (litTy 3) hDle3)
            (fun h3 => by
              onorm_c at h3 ⊢
              olift_c hda; olift_c hcs; olift_c hfl; olift_c hc3; olift_c hDsm
              have hpos := isLargeFamT_isLargeT_pos (by otype) (by otype : Tm env _ (.bvar 6)) (bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hda hcs hfl hc3 h3)
              orw_ [hDsm] at hpos; exact Thm.exfalso (not_lt_zero Obj.zeroTy hpos) (by otype))
            (fun hlt => by onorm_c at hlt ⊢; exact le_of_succ_le_succ (by otype) (litTy 2) hlt)
        have hflD' : Thm env Γa (flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ flevelT D.lift.lift.lift.lift.lift.lift.lift (.bvar 5)) := by
          orw_ [flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))]
        have hD'ge1 : Thm env Γa (lit 1 ≤ₒ flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) := by orw_ [hflD']; exact hDge1
        have hD'le2 : Thm env Γa (flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) ≤ₒ lit 2) := by orw_ [hflD']; exact hDle2
        have hfla1' : Thm env Γa (S (flevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) =ₒ flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) := by
          orw_ [flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), hflD', hfa2]
        have hfla1_sub : Thm env Γa (flevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ
            sub (flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) (lit 1)) := by
          orw_ [← hfla1', sub_one_succ]
        have hfla1_le1 : Thm env Γa (flevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) ≤ₒ lit 1) :=
          le_of_succ_le_succ (by otype) (litTy 1) (by orw_ [hfla1']; exact hD'le2)
        have hoka_kr := Thm.conjE1 (by otype) (by otype) hoka
        have ha_bd := bdefeq_refl_left (by otype) (by otype) (by otype) (by otype)
          (BDeriv_krT_domT_small (by otype) (by otype) (by otype) (by otype) (by otype) hD'ge1 hD'le2 hD'sm hfla1'
            (by orw_ [flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), ← hfa1, hflD', hfa2])
            hoka_kr)
        have ha1_hyg := Thm.conjE1 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) ha_bd hch)
        have ha1_wf : Thm env Γa (∀ₒ v, instL1T (krT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)).lift v =ₒ
            (krT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)).lift) := by
          dsimp only [Γa] at ha1_hyg ⊢
          ointro_c; onorm_c; olift_c ha1_hyg; exact instL1T_self_of_HygieneT (by otype) (by otype) ha1_hyg
        -- Relate `flevel` and `isLarge` of `instT B' a1' 0` to `piE D' B'`.
        have hfl_inst_eq : Thm env Γa (flevelT (instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) zero) (stγ (.bvar 2)) =ₒ
            flevelT (piE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 2))) := by
          unfold piE tagT
          orw_ [flevelT_inst_ins_at (by otype) (by otype) Obj.zeroTy (by otype), liftT_zero_n (by otype) Obj.zeroTy,
            insLvlT_zero (by otype) (by otype), hfla1_sub, flevelT_forallE (by otype) (by otype) (by otype)]
        have hlg_inst_eq : Thm env Γa (flevelT (piE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 2)) =ₒ lit 2 →ₒ
            isLargeT (instT (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) zero) (stγ (.bvar 2)) =ₒ
            isLargeT (piE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 2))) := by
          dsimp only [Γa] at ha1'sm hfla1_sub hD'sm ⊢
          ointro_c hf2; olift_c ha1'sm; olift_c hfla1_sub; olift_c hD'sm
          let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hf2
          have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (isLargeT_inst_c (env := env)).weak0
            (by otype : Tm env Γ2 (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)))
            (by otype : Tm env Γ2 (parSubT (.bvar 5) (.bvar 4) a1.lift.lift.lift.lift.lift.lift.lift.lift))) Obj.zeroTy)
            (by otype : Tm env Γ2 (stγ (.bvar 3)))
          onorm_c at s
          have h1 := s.mp (by orw_ [liftT_zero_n (by otype) Obj.zeroTy]; exact ha1'sm)
          orw_ [liftT_zero_n (by otype) Obj.zeroTy, insLvlT_zero (by otype) (by otype), hfla1_sub] at h1
          unfold piE tagT at hf2
          orw_ [flevelT_forallE (by otype) (by otype) (by otype)] at hf2
          orw_ [isLargeT_pi (by otype) (by otype) (by otype), hf2, lit_sub 2 1, hD'sm,
            ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1)), ifzT_zero]; exact h1
        dsimp only [Γa] at hD'ns hfla1_sub hfla1_le1 ha1_wf ha_bd hfl_inst_eq hlg_inst_eq ⊢
        -- Case split on `flevel (piE D' B') = 1`, `= 2` (with `isLarge = 0` or `> 0`), or `∉ {1,2}`.
        refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_ne (by otype : Tm env _ (flevelT (piE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 2)))) (litTy 1))
          (fun hf1 => by
            onorm_c at hf1 ⊢
            olift_c hsPi; olift_c hD'ns; olift_c hfla1_sub; olift_c hfla1_le1; olift_c ha1'sm; olift_c hac_a1; olift_c ha1_wf; olift_c ha_bd; olift_c ha1_ok
            let Γf := (fun {Γ} (_ : Thm env Γ _) => Γ) hf1
            have hpi_ok := ((SmallTyOK_pi_mp (by otype : Tm env Γf (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift))
                (by otype : Tm env Γf (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift))
                (by otype : Tm env Γf (.bvar 7)) (by otype : Tm env Γf (.bvar 3)) hsPi).mp hD'ns).mp (Thm.disjI1 (by otype) (by otype) hf1)
            have hbB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hpi_ok)
            have hsB := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hpi_ok)))
            have ha1_wf' : Thm env Γf (∀ₒ v, instL1T (krT (parSubT (.bvar 5) (.bvar 4) a1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)).lift v =ₒ
                (krT (parSubT (.bvar 5) (.bvar 4) a1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 3)).lift) :=
              ha1_wf.cast (by simp only [VExpr_lift_nr, obj_simp])
            exact Thm.conjI (by otype) (by otype)
              (BaseTyOK_inst0 (by otype) (by otype) (by otype) (by otype) (by otype) hfla1_sub hfla1_le1 ha1'sm hac_a1 ha1_wf' ha_bd hbB)
              (SmallTyOK_inst0 (by otype) (by otype) (by otype) (by otype) (by otype) hfla1_sub hfla1_le1 ha1'sm hac_a1 ha1_wf' ha_bd ha1_ok hsB))
          (fun hne1 => by
            onorm_c at hne1 ⊢
            olift_c hsPi; olift_c hD'ns; olift_c hfla1_sub; olift_c hfla1_le1; olift_c ha1'sm; olift_c hac_a1; olift_c ha1_wf; olift_c ha_bd; olift_c ha1_ok; olift_c hfl_inst_eq; olift_c hlg_inst_eq
            refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_ne (by otype : Tm env _ (flevelT (piE (parSubT (.bvar 5) (.bvar 4) D.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (extSubT (.bvar 5)) (S (.bvar 4)) B.lift.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 3)))) (litTy 2))
              (fun hf2 => by
                onorm_c at hf2 ⊢
                olift_c hsPi; olift_c hD'ns; olift_c hfla1_sub; olift_c hfla1_le1; olift_c ha1'sm; olift_c hac_a1; olift_c ha1_wf; olift_c ha_bd; olift_c ha1_ok; olift_c hlg_inst_eq
                refine cases_zero_succ (by otype : Tm env _ (isLargeT (piE (parSubT (.bvar 6) (.bvar 5) D.lift.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 4)))) (by otype)
                  (by ointro_c hsm; olift_c hsPi; olift_c hD'ns; olift_c hf2; olift_c hfla1_sub; olift_c hfla1_le1; olift_c ha1'sm; olift_c hac_a1; olift_c ha1_wf; olift_c ha_bd; olift_c ha1_ok
                      let Γs := (fun {Γ} (_ : Thm env Γ _) => Γ) hsm
                      have hpi_ok := ((SmallTyOK_pi_mp (by otype : Tm env Γs (parSubT (.bvar 7) (.bvar 6) D.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
                          (by otype : Tm env Γs (parSubT (extSubT (.bvar 7)) (S (.bvar 6)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift))
                          (by otype : Tm env Γs (.bvar 9)) (by otype : Tm env Γs (.bvar 5)) hsPi).mp hD'ns).mp
                        (Thm.disjI2 (by otype) (by otype) (Thm.conjI (by otype) (by otype) hf2 hsm))
                      have hbB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hpi_ok)
                      have hsB := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hpi_ok)))
                      have ha1_wf' : Thm env Γs (∀ₒ v, instL1T (krT (parSubT (.bvar 7) (.bvar 6) a1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)).lift v =ₒ
                          (krT (parSubT (.bvar 7) (.bvar 6) a1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5)).lift) :=
                        ha1_wf.cast (by simp only [VExpr_lift_nr, obj_simp])
                      exact Thm.conjI (by otype) (by otype)
                        (BaseTyOK_inst0 (by otype) (by otype) (by otype) (by otype) (by otype) hfla1_sub hfla1_le1 ha1'sm hac_a1 ha1_wf' ha_bd hbB)
                        (SmallTyOK_inst0 (by otype) (by otype) (by otype) (by otype) (by otype) hfla1_sub hfla1_le1 ha1'sm hac_a1 ha1_wf' ha_bd ha1_ok hsB))
                  (by ointro_c; ointro_c hlgS; olift_c hlg_inst_eq; olift_c hlg_inst_eq; olift_c hf2; olift_c hf2
                      let Γlg := (fun {Γ} (_ : Thm env Γ _) => Γ) hlgS
                      have hlg : Thm env Γlg (zero <ₒ isLargeT (instT (parSubT (extSubT (.bvar 8)) (S (.bvar 7)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 8) (.bvar 7) a1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (stγ (.bvar 6))) := by
                        orw_ [hlg_inst_eq.mp hf2, hlgS]; exact zero_lt_succ (by otype)
                      exact Thm.conjI (by otype) (by otype)
                        (BaseTyOK_of_large (by otype) (by otype) (by otype) hlg)
                        (SmallTyOK_of_large (by otype) (by otype) (by otype) hlg)))
              (fun hne2 => by
                onorm_c at hne2 ⊢
                olift_c hne1; olift_c hfl_inst_eq
                let Γn2 := (fun {Γ} (_ : Thm env Γ _) => Γ) hne2
                have hn1 : Thm env Γn2 (¬ₒ (flevelT (instT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 6) (.bvar 5) a1.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (stγ (.bvar 4)) =ₒ lit 1)) := by
                  dsimp only [Γn2] at hne1 hfl_inst_eq ⊢
                  ointro_c h; olift_c hne1; olift_c hfl_inst_eq; orw_ [hfl_inst_eq] at h; exact hne1.mp h
                have hn2 : Thm env Γn2 (¬ₒ (flevelT (instT (parSubT (extSubT (.bvar 6)) (S (.bvar 5)) B.lift.lift.lift.lift.lift.lift.lift.lift.lift) (parSubT (.bvar 6) (.bvar 5) a1.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) (stγ (.bvar 4)) =ₒ lit 2)) := by
                  dsimp only [Γn2] at hne2 hfl_inst_eq ⊢
                  ointro_c h; olift_c hne2; olift_c hfl_inst_eq; orw_ [hfl_inst_eq] at h; exact hne2.mp h
                exact Thm.conjI (by otype) (by otype)
                  (BaseTyOK_of_fl_ne12 (by otype) (by otype) (by otype) hn1 hn2)
                  (SmallTyOK_of_fl_ne12 (by otype) (by otype) (by otype) hn1 hn2))))
      (fun hsubB => by
        -- Subcase B: large domain `isLargeFamT D = 0 ∧ NoLargeSortT B = 0` → `Case4BaseT (piE D B) = 0`!
        onorm_c at hsubB ⊢
        olift_c hdf; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn
        olift_c hoka; olift_c hfv; olift_c hnsv; olift_c hfa2; olift_c ha1'ns; olift_c hac_a1
        let Γb := (fun {Γ} (_ : Thm env Γ _) => Γ) hsubB
        have hcb := Case4BaseT_of_largeDom_pi (by otype) (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γb (.bvar 5))
          hdf hcs hfl hle3 hc3 hc4 hsn (Thm.conjE1 (by otype) (by otype) hsubB)
        have hcb' : Thm env Γb (Case4BaseT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) =ₒ zero) := by
          orw_ [Case4BaseT_closed_parSubT (by otype) (by otype) (by otype) hcb]; exact hcb
        have hpsPi2 := parSubT_pi (by otype : Tm env Γb (.bvar 4)) (by otype : Tm env Γb (.bvar 3))
          (by otype : Tm env Γb D.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γb B.lift.lift.lift.lift.lift.lift.lift)
        unfold piE at hpsPi2; orw_ [hpsPi2] at hcb'
        obtain ⟨hle_u, hu2, hdisj⟩ := Case4BaseT_elim (by otype : Tm env Γb (piE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift))) hcb'
        have hDeq : Thm env Γb (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift =ₒ motiveTyT (div 7 (snd (div 7 (fst (div 7 (piE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)))))))) :=
          Thm.disjEH (by otype) (by otype) (by otype) hdisj
            (fun h => by onorm_c at h ⊢; unfold recTyT at h; exact (piE_inj (by otype) (by otype) (by otype) (by otype) h).1)
            (fun h => by
              onorm_c at h ⊢
              exact Thm.disjEH (by otype) (by otype) (by otype) h
                (fun h1 => by onorm_c at h1 ⊢; unfold iotaZeroTyT at h1; exact (piE_inj (by otype) (by otype) (by otype) (by otype) h1).1)
                (fun h2 => by onorm_c at h2 ⊢; unfold iotaSuccTyT at h2; exact (piE_inj (by otype) (by otype) (by otype) (by otype) h2).1))
        have hflD3 : Thm env Γb (flevelT (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ lit 3) := by
          orw_ [hDeq]; exact flevelT_motiveTyT_u2 (by otype) (by otype) hu2
        have hfla1_2 : Thm env Γb (flevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ lit 2) := by
          orw_ [flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))]
          orw_ [flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))] at hflD3
          orw_ [← hfa2] at hflD3
          exact (succ_inj (by otype) (litTy 2)).mp hflD3
        have hoka3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hoka)))).mp hflD3
        unfold KrCase3OK at hoka3
        have hvl_le1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hoka3)
        have hdkP := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hoka3)))
        have hdrP := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hoka3)))
        have hdkP' : Thm env Γb (BDeriv natT (.bvar 6) (krT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))
            (krT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))
            (motiveTyT (krLevelT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))) := by
          have h := bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) hdkP
          orw_ [hDeq, krT_motiveTyT_u2 (by otype) (by otype) hu2, instL1T_motiveTyT_param0 (by otype)] at h; exact h
        have hdrP' : Thm env Γb (BDeriv natT (.bvar 6) (rzT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))
            (rzT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))
            (piE natCode (piE (appE (liftT (lit 1) (krT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) zero) (bvarE zero)) predTyCode))) := by
          have h := bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) hdrP
          have hrf : Thm env Γb (rzFamTyT (motiveTyT (div 7 (snd (div 7 (fst (div 7 (piE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift)))))))) (.bvar 2)
              (krT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) =ₒ
              piE natCode (piE (appE (liftT (lit 1) (krT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) zero) (bvarE zero)) predTyCode)) := by
            let uE := div 7 (snd (div 7 (fst (div 7 (piE (parSubT (.bvar 4) (.bvar 3) D.lift.lift.lift.lift.lift.lift.lift) (parSubT (extSubT (.bvar 4)) (S (.bvar 3)) B.lift.lift.lift.lift.lift.lift.lift))))))
            have hp := rzFamTyT_pi (numTTy (encExpr nat))
              (by otype : Tm env Γb (tagT 7 1 uE))
              (by otype : Tm env Γb (.bvar 2))
              (by otype : Tm env Γb (krT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))
            unfold piE at hp
            have hs := rzFamTyT_sort
              (by otype : Tm env Γb uE)
              (by otype : Tm env Γb (extSt (numT (encExpr nat)) (.bvar 2)))
              (by otype : Tm env Γb (appE (liftT (lit 1) (krT (parSubT (.bvar 4) (.bvar 3) a1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) zero) (bvarE zero)))
            unfold sortE at hs
            unfold motiveTyT
            orw_ [hp, hs]
            have hdomN : Thm env Γb (domT (numT (encExpr nat)) (.bvar 2) =ₒ natCode) := domT_nat_eq (by otype)
            orw_ [hdomN]; exact Thm.refl (by otype)
          orw_ [hDeq, hrf] at h; exact h
        exact BaseSmallTyOK_Case4BaseT_instP (by otype) (by otype) (by otype) (by otype) (by otype)
          hcb' ha1'ns hfla1_2 hac_a1 hvl_le1 hdkP' hdrP')
  exact Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hres_A)
    (Thm.conjI (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hres_A)
      (Thm.conjI (by otype) (by otype) (happ_ne (by otype) (by otype)) (happ_ne (by otype) (by otype))))

private theorem small_ty_rule_lamDF {Γ' : List VExpr} {g u D1 D2 b1 b2 B : VExpr}
    (hg : Tm env Γ' g) (hu : Tm env Γ' u) (hD1 : Tm env Γ' D1) (hD2 : Tm env Γ' D2)
    (hb1 : Tm env Γ' b1) (hb2 : Tm env Γ' b2) (hB : Tm env Γ' B)
    (hdD : Thm env Γ' (BDeriv natT g D1 D2 (tagT 7 1 u)))
    (hdb : Thm env Γ' (BDeriv natT (S (pair D1 g)) b1 b2 B))
    (ihD : Thm env Γ' (smallTyP g D1 D2 (tagT 7 1 u)))
    (ihb : Thm env Γ' (smallTyP (S (pair D1 g)) b1 b2 B)) :
    Thm env Γ' (smallTyP g (tagT 7 4 (pair D1 b1)) (tagT 7 4 (pair D2 b2)) (tagT 7 5 (pair D1 B))) := by
  unfold smallTyP at ihD ihb ⊢; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD
  olift_c hdb; olift_c hdb; olift_c hdb; olift_c hdb; olift_c hdb; olift_c hdb
  olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD
  olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
  have henvF := Thm.conjE1 (by otype) (by otype) henv
  have hnbp := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) henv)
  have hest := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) henv)
  have henvK := Thm.conjI (by otype) (by otype) henvF hnbp
  have hps1 := parSubT_lam (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc D1.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc b1.lift.lift.lift.lift.lift.lift)
  have hps2 := parSubT_lam (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc D2.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc b2.lift.lift.lift.lift.lift.lift)
  have hpsA := parSubT_pi (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc D1.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift)
  unfold lamE at hps1 hps2; unfold piE at hpsA
  orw_ [hps1, hps2, hpsA]
  have hlam_ne : ∀ {x y : VExpr} (hx : Tm env Γc x) (hy : Tm env Γc y), Thm env Γc (SmallTyOK (tagT 7 4 (pair x y)) (.bvar 5) (.bvar 1)) := fun hx hy =>
    SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (mod7_tag_ne 4 5 (by decide) (by decide) (by decide) (by otype))
  have he := Thm.conjE1 (by otype) (by otype) henvF
  unfold TypeEnvRel at he
  have hcs := Thm.conjE1 (by otype) (by otype) he
  have hle : Thm env Γc (le1T u.lift.lift.lift.lift.lift.lift =ₒ zero) := by
    have hsu := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
      (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdD hcs))
    orw_ [sortsOKT_sort (by otype : Tm env Γc u.lift.lift.lift.lift.lift.lift)] at hsu; exact hsu
  have r1 := Thm.conjE2 (by otype) (by otype) he; have hfl := Thm.conjE1 (by otype) (by otype) r1
  have r2 := Thm.conjE2 (by otype) (by otype) r1; have hle3 := Thm.conjE1 (by otype) (by otype) r2
  have r3 := Thm.conjE2 (by otype) (by otype) r2; have hc3 := Thm.conjE1 (by otype) (by otype) r3
  have r4 := Thm.conjE2 (by otype) (by otype) r3; have hc4 := Thm.conjE1 (by otype) (by otype) r4
  have r5 := Thm.conjE2 (by otype) (by otype) r4; have hsn := Thm.conjE1 (by otype) (by otype) r5
  have r6 := Thm.conjE2 (by otype) (by otype) r5; have hch := Thm.conjE1 (by otype) (by otype) r6
  have r7 := Thm.conjE2 (by otype) (by otype) r6; have hfv := Thm.conjE1 (by otype) (by otype) r7
  have r8 := Thm.conjE2 (by otype) (by otype) r7; have hnsv := Thm.conjE1 (by otype) (by otype) r8
  have hlam_bd := BDeriv.lamDF (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdD hdb
  have hok_ctx := CtxOkTyT_of_TypeEnvRelFull (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henvK
  have hpi_cases := okTyT_pi_cases (by otype : Tm env Γc D1.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift)
    (bdefeq_okTyT_nat (by otype) (by otype) (by otype) (by otype) hlam_bd hok_ctx)
  have hres_A : Thm env Γc (BaseTyOK (.bvar 5) (piE (parSubT (.bvar 3) (.bvar 2) D1.lift.lift.lift.lift.lift.lift) (parSubT (extSubT (.bvar 3)) (S (.bvar 2)) B.lift.lift.lift.lift.lift.lift)) (.bvar 1) ∧ₒ
      SmallTyOK (piE (parSubT (.bvar 3) (.bvar 2) D1.lift.lift.lift.lift.lift.lift) (parSubT (extSubT (.bvar 3)) (S (.bvar 2)) B.lift.lift.lift.lift.lift.lift)) (.bvar 5) (.bvar 1)) := by
    dsimp only [Γc] at hle hdD ihD ihb henv henvF hnbp hest henvK hlam_bd hcs hfl hle3 hc3 hc4 hsn hch hfv hnsv hpi_cases ⊢
    refine Thm.disjEH (by otype) (by otype) (by otype) hpi_cases
      (fun hsubA => by
        -- Small domain: extend env with `D1`, apply `ihb`, and combine via `BaseSmallTyOK_pi`
        onorm_c at hsubA ⊢
        olift_c hle; olift_c hdD; olift_c ihD; olift_c ihb; olift_c henv; olift_c henvF; olift_c hnbp; olift_c hest; olift_c henvK
        olift_c hcs; olift_c hfl; olift_c hch; olift_c hfv; olift_c hnsv
        let Γa := (fun {Γ} (_ : Thm env Γ _) => Γ) hsubA
        have hDns := Thm.conjE1 (by otype) (by otype) hsubA
        have hD'ns := NoLargeSortT_parSubT' (θ := .bvar 4) (sh := .bvar 3) hDns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
        have hDs := Thm.conjE1 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdD hcs)
        have hflD_eq : Thm env Γa (flevelT D1.lift.lift.lift.lift.lift.lift.lift (.bvar 5) =ₒ levT u.lift.lift.lift.lift.lift.lift.lift) := by
          have h := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γa (.bvar 5)) hdD hcs hfl).2
          orw_ [flevelT_sort_eq_succ (by otype) (by otype) hle] at h
          exact (succ_inj (by otype) (by otype)).mp h
        have hflD' : Thm env Γa (flevelT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ flevelT D1.lift.lift.lift.lift.lift.lift.lift (.bvar 5)) := by
          orw_ [flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp]))]
        have hDge1 : Thm env Γa (lit 1 ≤ₒ flevelT D1.lift.lift.lift.lift.lift.lift.lift (.bvar 5)) := by
          orw_ [hflD_eq]
          exact Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle)
            (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact le_refl (litTy 1))
            (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact lit_le (by decide : 1 ≤ 2))
        have hDle2 : Thm env Γa (flevelT D1.lift.lift.lift.lift.lift.lift.lift (.bvar 5) ≤ₒ lit 2) := by
          orw_ [hflD_eq]
          exact Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle)
            (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact lit_le (by decide : 1 ≤ 2))
            (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact le_refl (litTy 2))
        have hD'ge1 : Thm env Γa (lit 1 ≤ₒ flevelT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2))) := by orw_ [hflD']; exact hDge1
        have hD'le2 : Thm env Γa (flevelT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) ≤ₒ lit 2) := by orw_ [hflD']; exact hDle2
        have hokD := Thm.conjE1 (by otype) (by otype) (kr_sound_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdD henvK)
        have hpsU := parSubT_sort (by otype : Tm env Γa (.bvar 4)) (by otype : Tm env Γa (.bvar 3)) (by otype : Tm env Γa u.lift.lift.lift.lift.lift.lift.lift)
        unfold sortE at hpsU; orw_ [hpsU] at hokD
        have hbD1 := Thm.conjE1 (by otype) (by otype)
          (BaseTyOK_of_KrCases_sort (by otype) (by otype) (by otype) (by otype) (by otype) hle
            (by orw_ [hflD', hflD_eq])
            (by orw_ [flevelT_parSubT_st (θ := .bvar 4) (sh := .bvar 3) (γ := .bvar 5) (st := .bvar 2) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])),
                      ← (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γa (.bvar 5)) hdD hcs hfl).1, hflD_eq])
            hch hokD)
        have sD := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env Γa (.bvar 6)))
          (by otype : Tm env Γa (.bvar 5))) (by otype : Tm env Γa (.bvar 4))) (by otype : Tm env Γa (.bvar 3))) (by otype : Tm env Γa (.bvar 2)); onorm_c at sD
        have hsD1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (sD.mp henv)))
        -- Extract `HygieneT (domT D1' st) = 0` from `hbD1`!
        have hdom_hyg : Thm env Γa (HygieneT (domT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) =ₒ zero) := by
          dsimp only [Γa] at hflD' hflD_eq hD'ns hbD1 hch ⊢
          exact Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle)
            (fun h1 => by
              onorm_c at h1 ⊢
              olift_c hflD'; olift_c hflD_eq
              let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) h1
              have hf1 : Thm env Γ1 (flevelT (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3)) =ₒ lit 1) := by orw_ [hflD', hflD_eq, h1]
              unfold domT; orw_ [hf1, lit_sub 1 1, ifzT_zero]; exact HygieneT_trueST)
            (fun h2 => by
              onorm_c at h2 ⊢
              olift_c hflD'; olift_c hflD_eq; olift_c hD'ns; olift_c hbD1; olift_c hch
              let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
              have hf2 : Thm env Γ2 (flevelT (parSubT (.bvar 5) (.bvar 4) D1.lift.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 3)) =ₒ lit 2) := by orw_ [hflD', hflD_eq, h2]
              have hsm := isLargeT_zero_of_NoLargeSortT (by otype) (by otype : Tm env Γ2 (stγ (.bvar 3))) hD'ns
              unfold BaseTyOK at hbD1
              have hex := ((Thm.conjE2 (by otype) (by otype) hbD1).mp hf2).mp hsm
              dsimp only [Γ2] at hex hf2 hch ⊢
              refine Thm.exE (by otype) hex ?_
              onorm_c; ointro_c hu'
              olift_c hf2; olift_c hf2; olift_c hch; olift_c hch
              have hbd := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hu')
              let Γu := (fun {Γ} (_ : Thm env Γ _) => Γ) hu'
              have hdom := domT_of_flevel_ge2 (by otype : Tm env Γu (parSubT (.bvar 7) (.bvar 6) D1.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γu (.bvar 5)) (by orw_ [hf2]; exact le_refl (litTy 2))
              orw_ [hdom]; exact Thm.conjE1 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) hbd hch))
        have henv1 := Thm.conjI (by otype) (by otype)
          (TypeEnvRelFull_ext_small_hyg (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) henvF hDs hDns hDge1 hDle2 hdom_hyg)
          (Thm.conjI (by otype) (by otype)
            (EnvNonBasePos_ext_small (θ := .bvar 4) (sh := .bvar 3) (by otype) (by otype) (by otype) (by otype) (by otype) hDns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp])) hnbp)
            (EnvSmallTyOK_ext_small (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hbD1 hsD1 hest))
        have sb := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihb
          (by otype : Tm env _ (S (pair (domT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) (.bvar 6)))))
          (by otype : Tm env _ (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift.lift (.bvar 5)) (lit 1)) (.bvar 5)))))
          (by otype : Tm env _ (extSubT (.bvar 4)))) (by otype : Tm env _ (S (.bvar 3))))
          (by otype : Tm env _ (extSt (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))
        onorm_c at sb
        have hrb := sb.mp henv1
        have hbB := Thm.conjE1 (by otype) (by otype) hrb
        have hsB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hrb)
        exact BaseSmallTyOK_pi (by otype) (by otype) (by otype) (by otype) hD'ge1 hD'le2 hD'ns
          (Thm.conjI (by otype) (by otype) hbD1 hsD1) (Thm.conjI (by otype) (by otype) hbB hsB))
      (fun hsubB => by
        -- Large domain: `isLargeFamT D1 = 0 ∧ NoLargeSortT B = 0` → `Case4BaseT (piE D1 B) = 0` → `0 < isLarge (piE D1' B')`!
        onorm_c at hsubB ⊢
        olift_c hlam_bd; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn
        let Γb := (fun {Γ} (_ : Thm env Γ _) => Γ) hsubB
        have hcb := Case4BaseT_of_largeDom_pi (by otype) (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γb (.bvar 5))
          hlam_bd hcs hfl hle3 hc3 hc4 hsn (Thm.conjE1 (by otype) (by otype) hsubB)
        have hcb' : Thm env Γb (Case4BaseT (parSubT (.bvar 4) (.bvar 3) (tagT 7 5 (pair D1.lift.lift.lift.lift.lift.lift.lift B.lift.lift.lift.lift.lift.lift.lift))) =ₒ zero) := by
          orw_ [Case4BaseT_closed_parSubT (by otype) (by otype) (by otype) hcb]; exact hcb
        have hpsPi2 := parSubT_pi (by otype : Tm env Γb (.bvar 4)) (by otype : Tm env Γb (.bvar 3))
          (by otype : Tm env Γb D1.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γb B.lift.lift.lift.lift.lift.lift.lift)
        unfold piE at hpsPi2; orw_ [hpsPi2] at hcb'
        have hlg := Thm.conjE2 (by otype) (by otype) (Case4BaseT_flevel2_isLarge_pos (by otype) (by otype : Tm env Γb (stγ (.bvar 2))) hcb')
        exact Thm.conjI (by otype) (by otype)
          (BaseTyOK_of_large (by otype) (by otype) (by otype) hlg)
          (SmallTyOK_of_large (by otype) (by otype) (by otype) hlg))
  unfold piE at hres_A
  exact Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hres_A)
    (Thm.conjI (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hres_A)
      (Thm.conjI (by otype) (by otype) (hlam_ne (by otype) (by otype)) (hlam_ne (by otype) (by otype))))

private theorem small_ty_rule_forallEDF {Γ' : List VExpr} {g u v D1 D2 B1 B2 : VExpr}
    (hg : Tm env Γ' g) (hu : Tm env Γ' u) (hv : Tm env Γ' v)
    (hD1 : Tm env Γ' D1) (hD2 : Tm env Γ' D2) (hB1 : Tm env Γ' B1) (hB2 : Tm env Γ' B2)
    (hleu : Thm env Γ' (le1T u =ₒ zero)) (hlev : Thm env Γ' (le1T v =ₒ zero))
    (hdD : Thm env Γ' (BDeriv natT g D1 D2 (tagT 7 1 u)))
    (hdB : Thm env Γ' (BDeriv natT (S (pair D1 g)) B1 B2 (tagT 7 1 v)))
    (ihD : Thm env Γ' (smallTyP g D1 D2 (tagT 7 1 u)))
    (ihB : Thm env Γ' (smallTyP (S (pair D1 g)) B1 B2 (tagT 7 1 v))) :
    Thm env Γ' (smallTyP g (tagT 7 5 (pair D1 B1)) (tagT 7 5 (pair D2 B2)) (tagT 7 1 (tagT 4 3 (pair u v)))) := by
  unfold smallTyP at ihD ihB ⊢; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hleu; olift_c hleu; olift_c hleu; olift_c hleu; olift_c hleu; olift_c hleu
  olift_c hlev; olift_c hlev; olift_c hlev; olift_c hlev; olift_c hlev; olift_c hlev
  olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD; olift_c hdD
  olift_c hdB; olift_c hdB; olift_c hdB; olift_c hdB; olift_c hdB; olift_c hdB
  olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD; olift_c ihD
  olift_c ihB; olift_c ihB; olift_c ihB; olift_c ihB; olift_c ihB; olift_c ihB
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
  have henvF := Thm.conjE1 (by otype) (by otype) henv
  have hnbp := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) henv)
  have hest := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) henv)
  have henvK := Thm.conjI (by otype) (by otype) henvF hnbp
  have hps1 := parSubT_pi (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc D1.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc B1.lift.lift.lift.lift.lift.lift)
  have hps2 := parSubT_pi (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc D2.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc B2.lift.lift.lift.lift.lift.lift)
  have hpsA := parSubT_sort (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift)))
  unfold piE at hps1 hps2; unfold sortE at hpsA
  orw_ [hps1, hps2, hpsA]
  -- Type `sortE (imax u v)`
  have hle_im := le1T_imax_of_le1 (by otype : Tm env Γc u.lift.lift.lift.lift.lift.lift)
    (by otype : Tm env Γc v.lift.lift.lift.lift.lift.lift) hleu hlev
  have hbA : Thm env Γc (BaseTyOK (.bvar 5) (tagT 7 1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift))) (.bvar 1)) :=
    Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle_im)
      (fun h1 => by onorm_c at h1 ⊢; exact BaseTyOK_sort_u1 (by otype) (by otype) (by otype) h1)
      (fun h2 => by
        onorm_c at h2 ⊢
        let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
        have hfl3 : Thm env Γ2 (flevelT (tagT 7 1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift.lift))) (stγ (.bvar 2)) =ₒ lit 3) := by
          orw_ [flevelT_sort (by otype) (by otype), h2, lit_sub 2 1, add_lit 1 2]
        dsimp only [Γ2] at hfl3 ⊢
        exact BaseTyOK_of_fl_ne12 (by otype) (by otype) (by otype)
          (by ointro_c h; olift_c hfl3; orw_ [hfl3] at h; exact (lit_ne (by decide : 3 ≠ 1)).mp h)
          (by ointro_c h; olift_c hfl3; orw_ [hfl3] at h; exact (lit_ne (by decide : 3 ≠ 2)).mp h))
  have hsA : Thm env Γc (SmallTyOK (tagT 7 1 (tagT 4 3 (pair u.lift.lift.lift.lift.lift.lift v.lift.lift.lift.lift.lift.lift))) (.bvar 5) (.bvar 1)) :=
    SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (mod7_tag_ne 1 5 (by decide) (by decide) (by decide) (by otype))
  -- Terms `piE D1' B1'` and `piE D2' B2'`
  have he := Thm.conjE1 (by otype) (by otype) henvF
  unfold TypeEnvRel at he
  have hcs := Thm.conjE1 (by otype) (by otype) he
  have r1 := Thm.conjE2 (by otype) (by otype) he; have hfl := Thm.conjE1 (by otype) (by otype) r1
  have r2 := Thm.conjE2 (by otype) (by otype) r1; have r3 := Thm.conjE2 (by otype) (by otype) r2
  have r4 := Thm.conjE2 (by otype) (by otype) r3; have r5 := Thm.conjE2 (by otype) (by otype) r4
  have r6 := Thm.conjE2 (by otype) (by otype) r5; have hch := Thm.conjE1 (by otype) (by otype) r6
  have r7 := Thm.conjE2 (by otype) (by otype) r6; have hfv := Thm.conjE1 (by otype) (by otype) r7
  have r8 := Thm.conjE2 (by otype) (by otype) r7; have hnsv := Thm.conjE1 (by otype) (by otype) r8
  have hDs := Thm.conjE1 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdD hcs)
  have hflD12 := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 4)) hdD hcs hfl
  have hflD1_u : Thm env Γc (flevelT D1.lift.lift.lift.lift.lift.lift (.bvar 4) =ₒ levT u.lift.lift.lift.lift.lift.lift) := by
    have h := hflD12.2; orw_ [flevelT_sort_eq_succ (by otype) (by otype) hleu] at h
    exact (succ_inj (by otype) (by otype)).mp h
  have hflD1' : Thm env Γc (flevelT (parSubT (.bvar 3) (.bvar 2) D1.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) =ₒ levT u.lift.lift.lift.lift.lift.lift) := by
    orw_ [flevelT_parSubT_st (θ := .bvar 3) (sh := .bvar 2) (γ := .bvar 4) (st := .bvar 1) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), hflD1_u]
  have hflD2' : Thm env Γc (flevelT (parSubT (.bvar 3) (.bvar 2) D2.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) =ₒ levT u.lift.lift.lift.lift.lift.lift) := by
    orw_ [flevelT_parSubT_st (θ := .bvar 3) (sh := .bvar 2) (γ := .bvar 4) (st := .bvar 1) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), ← hflD12.1, hflD1_u]
  have hokD := Thm.conjE1 (by otype) (by otype) (kr_sound_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdD henvK)
  have hpsU := parSubT_sort (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc u.lift.lift.lift.lift.lift.lift)
  unfold sortE at hpsU; orw_ [hpsU] at hokD
  have hbD12 := BaseTyOK_of_KrCases_sort (by otype) (by otype) (by otype) (by otype) (by otype) hleu hflD1' hflD2' hch hokD
  have hbD1 := Thm.conjE1 (by otype) (by otype) hbD12
  have hbD2 := Thm.conjE2 (by otype) (by otype) hbD12
  have sD := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 5)))
    (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at sD
  have hrD := sD.mp henv
  have hsD1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hrD))
  have hsD2 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hrD))
  have hD1ns_src := bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hdD
  have hD1ns := Thm.conjE1 (by otype) (by otype) hD1ns_src
  have hD1'ns := NoLargeSortT_parSubT' (θ := .bvar 3) (sh := .bvar 2) hD1ns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp]))
  have hD1ge1 : Thm env Γc (lit 1 ≤ₒ flevelT D1.lift.lift.lift.lift.lift.lift (.bvar 4)) := by
    orw_ [hflD1_u]; exact Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hleu)
      (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact le_refl (litTy 1)) (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact lit_le (by decide : 1 ≤ 2))
  have hD1le2 : Thm env Γc (flevelT D1.lift.lift.lift.lift.lift.lift (.bvar 4) ≤ₒ lit 2) := by
    orw_ [hflD1_u]; exact Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hleu)
      (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact lit_le (by decide : 1 ≤ 2)) (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact le_refl (litTy 2))
  -- `domT D1' st ≡ domT D2' st : sort uD` (exists `uD`) and `HygieneT (domT D1' st) = 0`!
  have hdom_defeq : Thm env Γc (∃ₒ uD, BDeriv natT (.bvar 6)
      (domT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))
      (domT (parSubT (.bvar 4) (.bvar 3) D2.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) (tagT 7 1 uD)) := by
    dsimp only [Γc] at hleu hflD1' hflD2' hokD ⊢
    refine Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hleu)
      (fun h1 => by
        onorm_c at h1 ⊢; olift_c hflD1'; olift_c hflD2'
        let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) h1
        have hd1 : Thm env Γ1 (domT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2) =ₒ trueST) := by
          unfold domT; orw_ [hflD1', h1, lit_sub 1 1, ifzT_zero]
        have hd2 : Thm env Γ1 (domT (parSubT (.bvar 4) (.bvar 3) D2.lift.lift.lift.lift.lift.lift.lift) (.bvar 2) =ₒ trueST) := by
          unfold domT; orw_ [hflD2', h1, lit_sub 1 1, ifzT_zero]
        exact Thm.exI (by otype) Obj.zeroTy (by onorm_c; orw_ [hd1, hd2]; exact BDeriv_trueS_sort0 (by otype)))
      (fun h2 => by
        onorm_c at h2 ⊢; olift_c hflD1'; olift_c hflD2'; olift_c hokD
        let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
        have hd1 : Thm env Γ2 (domT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2) =ₒ krT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) :=
          domT_of_flevel_ge2 (by otype : Tm env Γ2 (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γ2 (.bvar 2)) (by orw_ [hflD1', h2]; exact le_refl (litTy 2))
        have hd2 : Thm env Γ2 (domT (parSubT (.bvar 4) (.bvar 3) D2.lift.lift.lift.lift.lift.lift.lift) (.bvar 2) =ₒ krT (parSubT (.bvar 4) (.bvar 3) D2.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) :=
          domT_of_flevel_ge2 (by otype : Tm env Γ2 (parSubT (.bvar 4) (.bvar 3) D2.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γ2 (.bvar 2)) (by orw_ [hflD2', h2]; exact le_refl (litTy 2))
        have hflU : Thm env Γ2 (flevelT (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift) (stγ (.bvar 2)) =ₒ lit 3) := by
          orw_ [flevelT_sort (by otype) (by otype), h2, lit_sub 2 1, add_lit 1 2]
        have h3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokD)))).mp hflU
        unfold KrCase3OK at h3
        have hbd := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) h3)))
        have hkrU : Thm env Γ2 (instL1T (krT (tagT 7 1 u.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) (krLevelT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)) =ₒ
            tagT 7 1 (krLevelT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))) := by
          have hk := krT_sort (by otype : Tm env Γ2 u.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γ2 (.bvar 2))
          unfold sortE at hk; orw_ [h2, lit_sub 2 1, ifzT_of_pos (hpos := lit_lt (by decide : 0 < 1))] at hk
          have hi := instL1T_sort (by otype : Tm env Γ2 param0Code) (by otype : Tm env Γ2 (krLevelT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2)))
          unfold sortE at hi
          orw_ [hk, hi, instL1LvlT_param0 (by otype)]
        orw_ [hkrU] at hbd
        exact Thm.exI (by otype) (by otype : Tm env Γ2 (krLevelT (parSubT (.bvar 4) (.bvar 3) D1.lift.lift.lift.lift.lift.lift.lift) (.bvar 2))) (by onorm_c; orw_ [hd1, hd2]; exact hbd))
  have hdom_hyg : Thm env Γc (HygieneT (domT (parSubT (.bvar 3) (.bvar 2) D1.lift.lift.lift.lift.lift.lift) (.bvar 1)) =ₒ zero) := by
    dsimp only [Γc] at hdom_defeq hch ⊢
    refine Thm.exE (by otype) hdom_defeq ?_
    onorm_c; ointro_c hbd
    olift_c hch; olift_c hch
    exact Thm.conjE1 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) (bdefeq_refl_left (by otype) (by otype) (by otype) (by otype) hbd) hch)
  -- Extend env with `D1`, get `SmallTyOK` and `BaseTyOK` for `B1'` and `B2'` in `(domT D1' st :: Δ, extSt D1' st)`.
  have henvF1 := TypeEnvRelFull_ext_small_hyg (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc g.lift.lift.lift.lift.lift.lift)
    (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc (.bvar 1)) (by otype : Tm env Γc D1.lift.lift.lift.lift.lift.lift) henvF hDs hD1ns hD1ge1 hD1le2 hdom_hyg
  have hnbp1 := EnvNonBasePos_ext_small (θ := .bvar 3) (sh := .bvar 2)
    (by otype : Tm env Γc g.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc (.bvar 1)) (by otype : Tm env Γc D1.lift.lift.lift.lift.lift.lift) hD1ns (hnsv.cast (by simp only [VExpr_lift_nr, obj_simp])) hnbp
  have hest1 := EnvSmallTyOK_ext_small (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc g.lift.lift.lift.lift.lift.lift)
    (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1))
    (by otype : Tm env Γc D1.lift.lift.lift.lift.lift.lift) hbD1 hsD1 hest
  have henv1 := Thm.conjI (by otype) (Obj.conjTy (by otype) (EnvSmallTyOKTy (by otype) (by otype) (by otype) (by otype) (by otype)))
    henvF1 (Thm.conjI (by otype) (EnvSmallTyOKTy (by otype) (by otype) (by otype) (by otype) (by otype)) hnbp1 hest1)
  have sB := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihB
    (by otype : Tm env Γc (S (pair (domT (parSubT (.bvar 3) (.bvar 2) D1.lift.lift.lift.lift.lift.lift) (.bvar 1)) (.bvar 5)))))
    (by otype : Tm env Γc (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift (.bvar 4)) (lit 1)) (.bvar 4)))))
    (by otype : Tm env Γc (extSubT (.bvar 3)))) (by otype : Tm env Γc (S (.bvar 2))))
    (by otype : Tm env Γc (extSt (parSubT (.bvar 3) (.bvar 2) D1.lift.lift.lift.lift.lift.lift) (.bvar 1)))
  onorm_c at sB
  have hrB := sB.mp henv1
  have hsB1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hrB))
  have hsB2 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hrB))
  have hokB := Thm.conjE1 (by otype) (by otype) (kr_sound_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdB
    (Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) henv1) (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) henv1))))
  have hpsV := parSubT_sort (by otype : Tm env Γc (extSubT (.bvar 3))) (by otype : Tm env Γc (S (.bvar 2))) (by otype : Tm env Γc v.lift.lift.lift.lift.lift.lift)
  unfold sortE at hpsV; orw_ [hpsV] at hokB
  have he1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) henv1)
  unfold TypeEnvRel at he1
  have hcs1 := Thm.conjE1 (by otype) (by otype) he1
  have hfl1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) he1)
  have hch1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) he1))))))
  have hfv1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) he1)))))))
  have hflB12 := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype) hdB hcs1 hfl1
  have hflB1_v : Thm env Γc (flevelT B1.lift.lift.lift.lift.lift.lift (S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift (.bvar 4)) (lit 1)) (.bvar 4))) =ₒ levT v.lift.lift.lift.lift.lift.lift) := by
    have h := hflB12.2; orw_ [flevelT_sort_eq_succ (by otype) (by otype) hlev] at h
    exact (succ_inj (by otype) (by otype)).mp h
  have hflB1' : Thm env Γc (flevelT (parSubT (extSubT (.bvar 3)) (S (.bvar 2)) B1.lift.lift.lift.lift.lift.lift) (stγ (extSt (parSubT (.bvar 3) (.bvar 2) D1.lift.lift.lift.lift.lift.lift) (.bvar 1))) =ₒ levT v.lift.lift.lift.lift.lift.lift) := by
    orw_ [flevelT_parSubT_st (θ := extSubT (.bvar 3)) (sh := S (.bvar 2))
      (γ := S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift (.bvar 4)) (lit 1)) (.bvar 4)))
      (st := extSt (parSubT (.bvar 3) (.bvar 2) D1.lift.lift.lift.lift.lift.lift) (.bvar 1))
      (hfv1.cast (by simp only [VExpr_lift_nr, obj_simp])), hflB1_v]
  have hflB2' : Thm env Γc (flevelT (parSubT (extSubT (.bvar 3)) (S (.bvar 2)) B2.lift.lift.lift.lift.lift.lift) (stγ (extSt (parSubT (.bvar 3) (.bvar 2) D1.lift.lift.lift.lift.lift.lift) (.bvar 1))) =ₒ levT v.lift.lift.lift.lift.lift.lift) := by
    orw_ [flevelT_parSubT_st (θ := extSubT (.bvar 3)) (sh := S (.bvar 2))
      (γ := S (pair (sub (flevelT D1.lift.lift.lift.lift.lift.lift (.bvar 4)) (lit 1)) (.bvar 4)))
      (st := extSt (parSubT (.bvar 3) (.bvar 2) D1.lift.lift.lift.lift.lift.lift) (.bvar 1))
      (hfv1.cast (by simp only [VExpr_lift_nr, obj_simp])), ← hflB12.1, hflB1_v]
  have hbB12 := BaseTyOK_of_KrCases_sort (by otype) (by otype) (by otype) (by otype) (by otype) hlev hflB1' hflB2' hch1 hokB
  have hbB1 := Thm.conjE1 (by otype) (by otype) hbB12
  have hbB2 := Thm.conjE2 (by otype) (by otype) hbB12
  have hD1'1or2 : Thm env Γc (flevelT (parSubT (.bvar 3) (.bvar 2) D1.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) =ₒ lit 1 ∨ₒ
      flevelT (parSubT (.bvar 3) (.bvar 2) D1.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) =ₒ lit 2) := by
    orw_ [hflD1']; exact levT_eq_one_or_two (by otype) hleu
  have hD2'1or2 : Thm env Γc (flevelT (parSubT (.bvar 3) (.bvar 2) D2.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) =ₒ lit 1 ∨ₒ
      flevelT (parSubT (.bvar 3) (.bvar 2) D2.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) =ₒ lit 2) := by
    orw_ [hflD2']; exact levT_eq_one_or_two (by otype) hleu
  -- Assemble `SmallTyOK (piE D1' B1')` directly, and `SmallTyOK (piE D2' B2')` via `extSt_eq_of_flevel_eq` + `ctx_conv0`!
  have hsPi1 : Thm env Γc (SmallTyOK (tagT 7 5 (pair (parSubT (.bvar 3) (.bvar 2) D1.lift.lift.lift.lift.lift.lift) (parSubT (extSubT (.bvar 3)) (S (.bvar 2)) B1.lift.lift.lift.lift.lift.lift))) (.bvar 5) (.bvar 1)) := by
    refine SmallTyOK_pi_mpr (by otype : Tm env Γc (parSubT (.bvar 3) (.bvar 2) D1.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γc (parSubT (extSubT (.bvar 3)) (S (.bvar 2)) B1.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 1)) ?_
    dsimp only [Γc] at hbD1 hbB1 hD1'1or2 hsD1 hsB1 ⊢
    ointro_c _h; ointro_c _h; olift_c hbD1; olift_c hbD1; olift_c hbB1; olift_c hbB1; olift_c hD1'1or2; olift_c hD1'1or2; olift_c hsD1; olift_c hsD1; olift_c hsB1; olift_c hsB1
    exact Thm.conjI (by otype) (by otype) hbD1 (Thm.conjI (by otype) (by otype) hbB1 (Thm.conjI (by otype) (by otype) hD1'1or2 (Thm.conjI (by otype) (by otype) hsD1 hsB1)))
  have hext_eq : Thm env Γc (extSt (parSubT (.bvar 3) (.bvar 2) D2.lift.lift.lift.lift.lift.lift) (.bvar 1) =ₒ extSt (parSubT (.bvar 3) (.bvar 2) D1.lift.lift.lift.lift.lift.lift) (.bvar 1)) := by
    unfold extSt; orw_ [hflD2', hflD1']
  have hbB2' : Thm env Γc (BaseTyOK (S (pair (domT (parSubT (.bvar 3) (.bvar 2) D2.lift.lift.lift.lift.lift.lift) (.bvar 1)) (.bvar 5)))
      (parSubT (extSubT (.bvar 3)) (S (.bvar 2)) B2.lift.lift.lift.lift.lift.lift)
      (extSt (parSubT (.bvar 3) (.bvar 2) D2.lift.lift.lift.lift.lift.lift) (.bvar 1))) := by
    orw_ [hext_eq]
    dsimp only [Γc] at hdom_defeq hbB2 ⊢
    refine Thm.exE (by otype) hdom_defeq ?_
    onorm_c; ointro_c hbd; olift_c hbB2; olift_c hbB2
    exact BaseTyOK_ctx_conv0 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hbd hbB2
  have hsB2' : Thm env Γc (SmallTyOK (parSubT (extSubT (.bvar 3)) (S (.bvar 2)) B2.lift.lift.lift.lift.lift.lift)
      (S (pair (domT (parSubT (.bvar 3) (.bvar 2) D2.lift.lift.lift.lift.lift.lift) (.bvar 1)) (.bvar 5)))
      (extSt (parSubT (.bvar 3) (.bvar 2) D2.lift.lift.lift.lift.lift.lift) (.bvar 1))) := by
    orw_ [hext_eq]
    dsimp only [Γc] at hdom_defeq hsB2 ⊢
    refine Thm.exE (by otype) hdom_defeq ?_
    onorm_c; ointro_c hbd; olift_c hsB2; olift_c hsB2
    exact SmallTyOK_ctx_conv0 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hbd hsB2
  have hsPi2 : Thm env Γc (SmallTyOK (tagT 7 5 (pair (parSubT (.bvar 3) (.bvar 2) D2.lift.lift.lift.lift.lift.lift) (parSubT (extSubT (.bvar 3)) (S (.bvar 2)) B2.lift.lift.lift.lift.lift.lift))) (.bvar 5) (.bvar 1)) := by
    refine SmallTyOK_pi_mpr (by otype : Tm env Γc (parSubT (.bvar 3) (.bvar 2) D2.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γc (parSubT (extSubT (.bvar 3)) (S (.bvar 2)) B2.lift.lift.lift.lift.lift.lift))
        (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 1)) ?_
    dsimp only [Γc] at hbD2 hbB2' hD2'1or2 hsD2 hsB2' ⊢
    ointro_c _h; ointro_c _h; olift_c hbD2; olift_c hbD2; olift_c hbB2'; olift_c hbB2'; olift_c hD2'1or2; olift_c hD2'1or2; olift_c hsD2; olift_c hsD2; olift_c hsB2'; olift_c hsB2'
    exact Thm.conjI (by otype) (by otype) hbD2 (Thm.conjI (by otype) (by otype) hbB2' (Thm.conjI (by otype) (by otype) hD2'1or2 (Thm.conjI (by otype) (by otype) hsD2 hsB2')))
  exact Thm.conjI (by otype) (by otype) hbA (Thm.conjI (by otype) (by otype) hsA (Thm.conjI (by otype) (by otype) hsPi1 hsPi2))

private theorem small_ty_rule_beta {Γ' : List VExpr} {g D b B a : VExpr}
    (hg : Tm env Γ' g) (hD : Tm env Γ' D) (hb : Tm env Γ' b) (hB : Tm env Γ' B) (ha : Tm env Γ' a)
    (_hdb : Thm env Γ' (BDeriv natT (S (pair D g)) b b B))
    (hda : Thm env Γ' (BDeriv natT g a a D))
    (ihb : Thm env Γ' (smallTyP (S (pair D g)) b b B))
    (iha : Thm env Γ' (smallTyP g a a D)) :
    Thm env Γ' (smallTyP g (tagT 7 3 (pair (tagT 7 4 (pair D b)) a)) (instT b a zero) (instT B a zero)) := by
  unfold smallTyP at ihb iha ⊢; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
  olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda; olift_c hda
  olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb; olift_c ihb
  olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha; olift_c iha
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
  have henvF := Thm.conjE1 (by otype) (by otype) henv
  have hnbp := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) henv)
  have hest := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) henv)
  have henvK := Thm.conjI (by otype) (by otype) henvF hnbp
  have sa := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE iha (by otype : Tm env Γc (.bvar 5)))
    (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at sa
  have hra := sa.mp henv
  have hbD := Thm.conjE1 (by otype) (by otype) hra
  have hsD := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hra)
  have hsa' := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hra))
  -- Build beta-extended environment `(Δ, D :: g, (fl D - 1) :: γ, a' :: θ, sh, st)`!
  have hkr_a := kr_sound_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hda henvK
  have hoka := Thm.conjE1 (by otype) (by otype) hkr_a
  have hnbpa := Thm.conjE2 (by otype) (by otype) hkr_a
  have he := Thm.conjE1 (by otype) (by otype) henvF
  unfold TypeEnvRel at he
  have hcs := Thm.conjE1 (by otype) (by otype) he
  have r1 := Thm.conjE2 (by otype) (by otype) he; have hfl := Thm.conjE1 (by otype) (by otype) r1
  have r2 := Thm.conjE2 (by otype) (by otype) r1; have hle3 := Thm.conjE1 (by otype) (by otype) r2
  have r3 := Thm.conjE2 (by otype) (by otype) r2; have hc3 := Thm.conjE1 (by otype) (by otype) r3
  have r4 := Thm.conjE2 (by otype) (by otype) r3; have hc4 := Thm.conjE1 (by otype) (by otype) r4
  have r5 := Thm.conjE2 (by otype) (by otype) r4; have hsn := Thm.conjE1 (by otype) (by otype) r5
  have r6 := Thm.conjE2 (by otype) (by otype) r5; have r7 := Thm.conjE2 (by otype) (by otype) r6
  have hfv := Thm.conjE1 (by otype) (by otype) r7
  have r8 := Thm.conjE2 (by otype) (by otype) r7; have hnsv := Thm.conjE1 (by otype) (by otype) r8
  have hDs := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hda hcs))
  have hfa := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 4)) hda hcs hfl
  have hDge1 : Thm env Γc (lit 1 ≤ₒ flevelT D.lift.lift.lift.lift.lift.lift (.bvar 4)) := by
    orw_ [← hfa.2]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
  have hDle3 := bdefeq_flevel_le3_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 4)) hda hcs hfl hle3
  have hD3 : Thm env Γc (flevelT D.lift.lift.lift.lift.lift.lift (.bvar 4) =ₒ lit 3 →ₒ isLargeFamT D.lift.lift.lift.lift.lift.lift =ₒ zero) := by
    dsimp only [Γc] at hda hcs hfl hc3 ⊢
    ointro_c h3; olift_c hda; olift_c hcs; olift_c hfl; olift_c hc3
    exact bdefeq_flevel3_isLargeFamT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hda hcs hfl hc3 h3
  have hD4 : Thm env Γc (zero <ₒ isLargeT D.lift.lift.lift.lift.lift.lift (.bvar 4) →ₒ flevelT D.lift.lift.lift.lift.lift.lift (.bvar 4) =ₒ lit 2 →ₒ Case4HeadT D.lift.lift.lift.lift.lift.lift =ₒ zero) := by
    dsimp only [Γc] at hda hcs hfl hc4 ⊢
    ointro_c hlg; ointro_c h2; olift_c hda; olift_c hda; olift_c hcs; olift_c hcs; olift_c hfl; olift_c hfl; olift_c hc4; olift_c hc4; olift_c hlg
    exact bdefeq_Case4HeadT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hda hcs hfl hc4 hlg h2
  have hDsn : Thm env Γc (isLargeT D.lift.lift.lift.lift.lift.lift (.bvar 4) =ₒ zero →ₒ NoLargeSortT D.lift.lift.lift.lift.lift.lift =ₒ zero) := by
    dsimp only [Γc] at hda hcs hfl hle3 hc3 hc4 hsn ⊢
    ointro_c hsm; olift_c hda; olift_c hcs; olift_c hfl; olift_c hle3; olift_c hc3; olift_c hc4; olift_c hsn
    exact bdefeq_small_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) (by otype) hda hcs hfl hle3 hc3 hc4 hsn hsm
  have ha'ns := NoLargeSortT_parSubT' (Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hda)) hnsv
  have ha'fl : Thm env Γc (flevelT (parSubT (.bvar 3) (.bvar 2) a.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) =ₒ sub (flevelT D.lift.lift.lift.lift.lift.lift (.bvar 4)) (lit 1)) := by
    orw_ [flevelT_parSubT_st (θ := .bvar 3) (sh := .bvar 2) (γ := .bvar 4) (st := .bvar 1) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), ← hfa.2, sub_one_succ]
  have ha'c4 : Thm env Γc (Case4HeadT D.lift.lift.lift.lift.lift.lift =ₒ zero →ₒ ∀ₒ m, ∀ₒ γ1, flevelT (liftT m (parSubT (.bvar 3) (.bvar 2) a.lift.lift.lift.lift.lift.lift).lift.lift zero) γ1 =ₒ lit 1) := by
    dsimp only [Γc] at hda henvK ⊢
    ointro_c hc4D; olift_c hda; olift_c henvK
    let Γc4 := (fun {Γ} (_ : Thm env Γ _) => Γ) hc4D
    have hfl_lg := Case4HeadT_flevel2_isLarge_pos (by otype : Tm env Γc4 D.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc4 (.bvar 5)) hc4D
    have hed' := unpackEnv (by otype : Tm env Γc4 (.bvar 6)) (by otype : Tm env Γc4 g.lift.lift.lift.lift.lift.lift.lift)
      (by otype : Tm env Γc4 (.bvar 5)) (by otype : Tm env Γc4 (.bvar 4)) (by otype : Tm env Γc4 (.bvar 3)) (by otype : Tm env Γc4 (.bvar 2)) henvK
    have hr := Thm.conjE1 (by otype) (by otype) (bdefeq_Case4_flevel1_lift
      (by otype : Tm env Γc4 (.bvar 6)) (by otype : Tm env Γc4 g.lift.lift.lift.lift.lift.lift.lift)
      (by otype : Tm env Γc4 (.bvar 5)) (by otype : Tm env Γc4 (.bvar 4)) (by otype : Tm env Γc4 (.bvar 3)) (by otype : Tm env Γc4 (.bvar 2))
      (by otype : Tm env Γc4 a.lift.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc4 a.lift.lift.lift.lift.lift.lift.lift)
      (by otype : Tm env Γc4 D.lift.lift.lift.lift.lift.lift.lift)
      hed' hda (Thm.conjE1 (by otype) (by otype) hfl_lg) (Thm.conjE2 (by otype) (by otype) hfl_lg))
    onorm_c at hr ⊢; exact hr
  have henvB := TypeEnvRelFull_beta_cons_raw (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    henvF hDs hDge1 hDle3 hD3 hD4 hDsn ha'ns ha'fl hoka ha'c4
  have hnbpB := EnvNonBasePos_beta_cons
    (by otype : Tm env Γc g.lift.lift.lift.lift.lift.lift)
    (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1))
    (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift)
    (by otype : Tm env Γc (parSubT (.bvar 3) (.bvar 2) a.lift.lift.lift.lift.lift.lift)) hnbp
    (by dsimp only [Γc] at hnbpa ⊢; unfold Case4NonBasePos at hnbpa
        ointro_c hf2; ointro_c hlg; olift_c hnbpa; olift_c hnbpa; olift_c hf2
        have hr := (hnbpa.mp hf2).mp hlg
        refine Thm.conjI (by otype) (by otype) ?_ (Thm.conjE2 (by otype) (by otype) hr)
        have hp := Thm.conjE1 (by otype) (by otype) hr
        ointro_c hcb; olift_c hp; exact Thm.conjE1 (by otype) (by otype) (hp.mp hcb))
  have hestB := EnvSmallTyOK_beta_cons (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hbD hsD hsa' hest
  have sb := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihb
    (by otype : Tm env Γc (.bvar 5)))
    (by otype : Tm env Γc (S (pair (sub (flevelT D.lift.lift.lift.lift.lift.lift (.bvar 4)) (lit 1)) (.bvar 4)))))
    (by otype : Tm env Γc (S (pair (parSubT (.bvar 3) (.bvar 2) a.lift.lift.lift.lift.lift.lift) (.bvar 3)))))
    (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1))
  onorm_c at sb
  have hrb := sb.mp (Thm.conjI (by otype) (by otype) henvB (Thm.conjI (by otype) (by otype) hnbpB hestB))
  have hps_b := parSubT_inst0_zero (by otype : Tm env Γc a.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc (.bvar 3))
    (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc b.lift.lift.lift.lift.lift.lift)
  have hps_B := parSubT_inst0_zero (by otype : Tm env Γc a.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc (.bvar 3))
    (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc B.lift.lift.lift.lift.lift.lift)
  have hps_lhs := parSubT_app (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    (by otype : Tm env Γc (tagT 7 4 (pair D.lift.lift.lift.lift.lift.lift b.lift.lift.lift.lift.lift.lift)))
    (by otype : Tm env Γc a.lift.lift.lift.lift.lift.lift)
  unfold appE at hps_lhs
  orw_ [← hps_b, ← hps_B] at hrb
  orw_ [hps_lhs]
  have hbB := Thm.conjE1 (by otype) (by otype) hrb
  have hsB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hrb)
  have hsb := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hrb))
  exact Thm.conjI (by otype) (by otype) hbB (Thm.conjI (by otype) (by otype) hsB
    (Thm.conjI (by otype) (by otype)
      (SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (mod7_tag_ne 3 5 (by decide) (by decide) (by decide) (by otype)))
      hsb))

/-- **Small-Type Well-Formedness Theorem (`small_ty_wf_obj`)**:
    every `BDeriv natT g e1 e2 A` satisfies `BaseTyOK Δ A' st`, `SmallTyOK A' Δ st`,
    `SmallTyOK e1' Δ st`, and `SmallTyOK e2' Δ st`. -/
theorem small_ty_wf_obj {g e1 e2 A Δ γ θ sh st : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hΔ : Tm env Γ Δ) (hγ : Tm env Γ γ) (hθ : Tm env Γ θ) (hsh : Tm env Γ sh) (hst : Tm env Γ st)
    (hd : Thm env Γ (BDeriv natT g e1 e2 A))
    (henv : Thm env Γ (TypeEnvRelFull Δ g γ θ sh st ∧ₒ EnvNonBasePos g θ sh st ∧ₒ EnvSmallTyOK Δ g θ sh st)) :
    Thm env Γ (BaseTyOK Δ (parSubT θ sh A) st ∧ₒ
      SmallTyOK (parSubT θ sh A) Δ st ∧ₒ
      SmallTyOK (parSubT θ sh e1) Δ st ∧ₒ
      SmallTyOK (parSubT θ sh e2) Δ st) := by
  have hPty : ∀ {Γ' g e1 e2 A}, Tm env Γ' g → Tm env Γ' e1 → Tm env Γ' e2 → Tm env Γ' A →
      env.HasType Γ' (smallTyP g e1 e2 A) (.sort .zero) := fun hg he1 he2 hA => smallTyPTy hg he1 he2 hA
  have hP := BDeriv.ind smallTyP hPty smallTyP_liftN smallTyP_inst
    -- 0: bvar
    (fun {Γ' g i A} hg hi hA hlk => by
      unfold smallTyP; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
      olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk; olift_c hlk
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
      have hest := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) henv)
      have hr := EnvSmallTyOK_elim (by otype : Tm env Γc i.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc A.lift.lift.lift.lift.lift.lift) hest hlk
      have hbA := Thm.conjE1 (by otype) (by otype) hr
      have hsA := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hr)
      have hv := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hr)
      have hpb := parSubT_bvar (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc i.lift.lift.lift.lift.lift.lift)
      unfold bvarE tagT at hpb; rw [lit_zero] at hpb
      orw_ [hpb]
      exact Thm.conjI (by otype) (by otype) hbA (Thm.conjI (by otype) (by otype) hsA (Thm.conjI (by otype) (by otype) hv hv)))
    -- 1: symm
    (fun {Γ' g e1 e2 A} _ _ _ _ _ ih => by
      unfold smallTyP at ih ⊢; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
      olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih
      have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm env _ (.bvar 5)))
        (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1)); onorm_c at s
      have hr := s.mp henv
      have hbA := Thm.conjE1 (by otype) (by otype) hr
      have r1 := Thm.conjE2 (by otype) (by otype) hr
      have hsA := Thm.conjE1 (by otype) (by otype) r1
      have r2 := Thm.conjE2 (by otype) (by otype) r1
      exact Thm.conjI (by otype) (by otype) hbA (Thm.conjI (by otype) (by otype) hsA
        (Thm.conjI (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) r2) (Thm.conjE1 (by otype) (by otype) r2))))
    -- 2: trans
    (fun {Γ' g e1 m e2 A} _ _ _ _ _ _ _ ih1 ih2 => by
      unfold smallTyP at ih1 ih2 ⊢; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
      olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1
      olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2
      have s1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 5)))
        (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1)); onorm_c at s1
      have s2 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 5)))
        (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1)); onorm_c at s2
      have hr1 := s1.mp henv; have hr2 := s2.mp henv
      have hbA := Thm.conjE1 (by otype) (by otype) hr1
      have r1 := Thm.conjE2 (by otype) (by otype) hr1
      have hsA := Thm.conjE1 (by otype) (by otype) r1
      have he1' := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) r1)
      have he2' := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hr2))
      exact Thm.conjI (by otype) (by otype) hbA (Thm.conjI (by otype) (by otype) hsA (Thm.conjI (by otype) (by otype) he1' he2')))
    -- 3: sortDF
    (fun {Γ' g l1 l2} hg hl1 hl2 h1 _ => by
      unfold smallTyP; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
      olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1; olift_c h1
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
      have ps1 := parSubT_sort (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc l1.lift.lift.lift.lift.lift.lift)
      have ps2 := parSubT_sort (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc l2.lift.lift.lift.lift.lift.lift)
      have psA := parSubT_sort (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (tagT 4 1 l1.lift.lift.lift.lift.lift.lift))
      unfold sortE at ps1 ps2 psA; orw_ [ps1, ps2, psA]
      have hlvA : Thm env Γc (levT (tagT 4 1 l1.lift.lift.lift.lift.lift.lift) =ₒ lit 2) := by
        orw_ [levT_succ (by otype), h1, ifzT_eq_succ (litTy 1) Obj.zeroTy Obj.zeroTy (STy (litTy 1)) (Thm.refl (litTy 1))]; exact Thm.refl (litTy 2)
      have hflA : Thm env Γc (flevelT (tagT 7 1 (tagT 4 1 l1.lift.lift.lift.lift.lift.lift)) (stγ (.bvar 1)) =ₒ lit 3) := by
        orw_ [flevelT_sort (by otype) (by otype), hlvA, lit_sub 2 1, add_lit 1 2]
      dsimp only [Γc] at hflA ⊢
      exact Thm.conjI (by otype) (by otype)
        (BaseTyOK_of_fl_ne12 (by otype) (by otype) (by otype)
          (by ointro_c h; olift_c hflA; orw_ [hflA] at h; exact (lit_ne (by decide : 3 ≠ 1)).mp h)
          (by ointro_c h; olift_c hflA; orw_ [hflA] at h; exact (lit_ne (by decide : 3 ≠ 2)).mp h))
        (Thm.conjI (by otype) (by otype)
          (SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (mod7_tag_ne 1 5 (by decide) (by decide) (by decide) (by otype)))
          (Thm.conjI (by otype) (by otype)
            (SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (mod7_tag_ne 1 5 (by decide) (by decide) (by decide) (by otype)))
            (SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (mod7_tag_ne 1 5 (by decide) (by decide) (by decide) (by otype))))))
    -- 4: constDF
    (fun {Γ' c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_constDF_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        -- Nat.rec
        (fun Δ' k l1 l2 hl1 hl2 hle1 _ he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [smallTyP_liftN]; unfold smallTyP; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
          olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1; olift_c hle1
          olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
          olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
          orw_ [he1', he2', hA', parSubT_recConstT (by otype) (by otype) (by otype),
            parSubT_recConstT (by otype) (by otype) (by otype), parSubT_recTyT (by otype) (by otype) (by otype)]
          have hce : ∀ {u : VExpr} (hu : Tm env Γc u), Thm env Γc (SmallTyOK (recConstT u) (.bvar 5) (.bvar 1)) := fun hu =>
            SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (by unfold recConstT; exact mod7_tag_ne 2 5 (by decide) (by decide) (by decide) (by otype))
          have hbot : Thm env _ (BaseTyOK (.bvar 5) (recTyT l1.lift.lift.lift.lift.lift.lift) (.bvar 1) ∧ₒ
              SmallTyOK (recTyT l1.lift.lift.lift.lift.lift.lift) (.bvar 5) (.bvar 1)) :=
            Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle1)
              (fun h1 => by onorm_c at h1 ⊢; exact (BaseSmallTyOK_rec_u1 (by otype) (by otype) (by otype) h1).1)
              (fun h2 => by
                onorm_c at h2 ⊢; olift_c hle1
                let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
                have hlg := Thm.conjE2 (by otype) (by otype) (Case4BaseT_flevel2_isLarge_pos (by otype : Tm env Γ2 (recTyT l1.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γ2 (stγ (.bvar 2))) (Case4BaseT_recTyT (by otype) hle1 h2))
                exact Thm.conjI (by otype) (by otype)
                  (BaseTyOK_of_large (by otype) (by otype) (by otype) hlg) (SmallTyOK_of_large (by otype) (by otype) (by otype) hlg))
          exact Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hbot)
            (Thm.conjI (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hbot)
              (Thm.conjI (by otype) (by otype) (hce (by otype)) (hce (by otype)))))
        -- Nat.succ
        (fun Δ' k he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [smallTyP_liftN]; unfold smallTyP; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
          olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
          olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
          orw_ [he1', he2', hA', parSubT_closed_expr Incomplete.succ (by simp [Incomplete.succ, VExpr.ClosedN]) (by otype) (by otype),
            parSubT_closed_expr (.forallE nat nat) (by simp [nat, VExpr.ClosedN]) (by otype) (by otype)]
          have hnsN : Thm env Γc (NoLargeSortT (numT (encExpr nat)) =ₒ zero) := NoLargeSortT_nat_eq
          have hokN : ∀ {Δ'' st'' : VExpr}, Tm env Γc Δ'' → Tm env Γc st'' → Thm env Γc (BaseTyOK Δ'' (numT (encExpr nat)) st'' ∧ₒ SmallTyOK (numT (encExpr nat)) Δ'' st'') := fun hΔ'' hst'' =>
            Thm.conjI (by otype) (by otype) (BaseTyOK_nat hΔ'' hst'')
              (SmallTyOK_of_ne5 (numTTy _) hΔ'' hst'' (by have heq : encExpr nat = encExpr (.const ``Nat []) := rfl; rw [heq]; orw_ [numT_enc_const ``Nat []]; exact mod7_tag_ne 2 5 (by decide) (by decide) (by decide) (by otype)))
          have hokNN : Thm env Γc (BaseTyOK (.bvar 5) (numT (encExpr (.forallE nat nat))) (.bvar 1) ∧ₒ SmallTyOK (numT (encExpr (.forallE nat nat))) (.bvar 5) (.bvar 1)) := by
            orw_ [numT_enc_forallE nat nat]
            have h := BaseSmallTyOK_pi (numTTy (encExpr nat)) (numTTy (encExpr nat)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 1))
              (by orw_ [flevelT_nat_c (by otype)]; exact lit_le (by decide : 1 ≤ 2)) (by orw_ [flevelT_nat_c (by otype)]; exact le_refl (litTy 2)) hnsN
              (hokN (by otype) (by otype)) (hokN (by otype) (by otype))
            unfold piE at h; exact h
          have hsS : Thm env Γc (SmallTyOK (numT (encExpr Incomplete.succ)) (.bvar 5) (.bvar 1)) :=
            SmallTyOK_of_ne5 (numTTy _) (by otype) (by otype) (by have heq : encExpr Incomplete.succ = encExpr (.const ``Nat.succ []) := rfl; rw [heq]; orw_ [numT_enc_const ``Nat.succ []]; exact mod7_tag_ne 2 5 (by decide) (by decide) (by decide) (by otype))
          exact Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hokNN)
            (Thm.conjI (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hokNN)
              (Thm.conjI (by otype) (by otype) hsS hsS)))
        -- Nat.zero
        (fun Δ' k he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [smallTyP_liftN]; unfold smallTyP; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
          olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
          olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
          orw_ [he1', he2', hA', parSubT_closed_expr Incomplete.zero closed_zero' (by otype) (by otype),
            parSubT_closed_expr nat closed_nat' (by otype) (by otype)]
          have hs0 : Thm env Γc (SmallTyOK (numT (encExpr Incomplete.zero)) (.bvar 5) (.bvar 1)) :=
            SmallTyOK_of_ne5 (numTTy _) (by otype) (by otype) (by have heq : encExpr Incomplete.zero = encExpr (.const ``Nat.zero []) := rfl; rw [heq]; orw_ [numT_enc_const ``Nat.zero []]; exact mod7_tag_ne 2 5 (by decide) (by decide) (by decide) (by otype))
          exact Thm.conjI (by otype) (by otype) (BaseTyOK_nat (by otype) (by otype))
            (Thm.conjI (by otype) (by otype)
              (SmallTyOK_of_ne5 (numTTy _) (by otype) (by otype) (by have heq : encExpr nat = encExpr (.const ``Nat []) := rfl; rw [heq]; orw_ [numT_enc_const ``Nat []]; exact mod7_tag_ne 2 5 (by decide) (by decide) (by decide) (by otype)))
              (Thm.conjI (by otype) (by otype) hs0 hs0)))
        -- Nat
        (fun Δ' k he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [smallTyP_liftN]; unfold smallTyP; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
          olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
          olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
          have hclN := parSubT_closed_expr nat closed_nat' (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
          have hclS := parSubT_closed_expr (.sort (.succ .zero)) (by simp [VExpr.ClosedN]) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
          orw_ [he1', he2', hA', hclN, hclS]
          have hfl3 : Thm env Γc (flevelT (numT (encExpr (.sort (.succ .zero)))) (stγ (.bvar 1)) =ₒ lit 3) := by
            have h1t : Thm env Γc (tagT 4 1 zero =ₒ lit 1) := by unfold tagT; orw_ [mul_zero, zero_add]
            have hl2 : Thm env Γc (levT (lit 1) =ₒ lit 2) := by
              orw_ [← h1t, levT_succ Obj.zeroTy, levT_zero]; rw [lit_eq_succ (j := 0)]; exact ifzT_succ Obj.zeroTy Obj.zeroTy (litTy 2)
            have he1 : encLevel (.succ .zero) = 1 := rfl
            orw_ [numT_enc_sort (.succ .zero), flevelT_sort (by otype) (by otype)]
            rw [he1]; orw_ [numT_lit 1, hl2, lit_sub 2 1, add_lit 1 2]
          have hsN : Thm env Γc (SmallTyOK (numT (encExpr nat)) (.bvar 5) (.bvar 1)) :=
            SmallTyOK_of_ne5 (numTTy _) (by otype) (by otype) (by have heq : encExpr nat = encExpr (.const ``Nat []) := rfl; rw [heq]; orw_ [numT_enc_const ``Nat []]; exact mod7_tag_ne 2 5 (by decide) (by decide) (by decide) (by otype))
          dsimp only [Γc] at hfl3 ⊢
          exact Thm.conjI (by otype) (by otype)
            (BaseTyOK_of_fl_ne12 (by otype) (by otype) (by otype)
              (by ointro_c h; olift_c hfl3; orw_ [hfl3] at h; exact (lit_ne (by decide : 3 ≠ 1)).mp h)
              (by ointro_c h; olift_c hfl3; orw_ [hfl3] at h; exact (lit_ne (by decide : 3 ≠ 2)).mp h))
            (Thm.conjI (by otype) (by otype)
              (SmallTyOK_of_ne5 (numTTy _) (by otype) (by otype) (by orw_ [numT_enc_sort (.succ .zero)]; exact mod7_tag_ne 1 5 (by decide) (by decide) (by decide) (by otype)))
              (Thm.conjI (by otype) (by otype) hsN hsN))))
    -- 5: appDF
    small_ty_rule_appDF
    -- 6: lamDF
    small_ty_rule_lamDF
    -- 7: forallEDF
    small_ty_rule_forallEDF
    -- 8: defeqDF
    (fun {Γ' g u A1 A2 e1 e2} hg hu hA1 hA2 he1 he2 hdA hde ihA ihe => by
      unfold smallTyP at ihA ihe ⊢; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
      olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA; olift_c hdA
      olift_c ihA; olift_c ihA; olift_c ihA; olift_c ihA; olift_c ihA; olift_c ihA
      olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
      have henvF := Thm.conjE1 (by otype) (by otype) henv
      have hnbp := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) henv)
      have henvK := Thm.conjI (by otype) (by otype) henvF hnbp
      have sA := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihA (by otype : Tm env Γc (.bvar 5)))
        (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at sA
      have se := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihe (by otype : Tm env Γc (.bvar 5)))
        (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at se
      have hrA := sA.mp henv; have hre := se.mp henv
      have hsA2 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hrA))
      have he12 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hre)
      have he := Thm.conjE1 (by otype) (by otype) henvF
      unfold TypeEnvRel at he
      have hcs := Thm.conjE1 (by otype) (by otype) he
      have hle : Thm env Γc (le1T u.lift.lift.lift.lift.lift.lift =ₒ zero) := by
        have hsu := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
          (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdA hcs))
        orw_ [sortsOKT_sort (by otype : Tm env Γc u.lift.lift.lift.lift.lift.lift)] at hsu; exact hsu
      have r1 := Thm.conjE2 (by otype) (by otype) he; have hfl := Thm.conjE1 (by otype) (by otype) r1
      have r2 := Thm.conjE2 (by otype) (by otype) r1; have r3 := Thm.conjE2 (by otype) (by otype) r2
      have r4 := Thm.conjE2 (by otype) (by otype) r3; have r5 := Thm.conjE2 (by otype) (by otype) r4
      have r6 := Thm.conjE2 (by otype) (by otype) r5; have hch := Thm.conjE1 (by otype) (by otype) r6
      have r7 := Thm.conjE2 (by otype) (by otype) r6; have hfv := Thm.conjE1 (by otype) (by otype) r7
      have hflA12 := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 4)) hdA hcs hfl
      have hflA1_u : Thm env Γc (flevelT A1.lift.lift.lift.lift.lift.lift (.bvar 4) =ₒ levT u.lift.lift.lift.lift.lift.lift) := by
        have h := hflA12.2; orw_ [flevelT_sort_eq_succ (by otype) (by otype) hle] at h
        exact (succ_inj (by otype) (by otype)).mp h
      have hflA1' : Thm env Γc (flevelT (parSubT (.bvar 3) (.bvar 2) A1.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) =ₒ levT u.lift.lift.lift.lift.lift.lift) := by
        orw_ [flevelT_parSubT_st (θ := .bvar 3) (sh := .bvar 2) (γ := .bvar 4) (st := .bvar 1) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), hflA1_u]
      have hflA2' : Thm env Γc (flevelT (parSubT (.bvar 3) (.bvar 2) A2.lift.lift.lift.lift.lift.lift) (stγ (.bvar 1)) =ₒ levT u.lift.lift.lift.lift.lift.lift) := by
        orw_ [flevelT_parSubT_st (θ := .bvar 3) (sh := .bvar 2) (γ := .bvar 4) (st := .bvar 1) (hfv.cast (by simp only [VExpr_lift_nr, obj_simp])), ← hflA12.1, hflA1_u]
      have hokA := Thm.conjE1 (by otype) (by otype) (kr_sound_obj (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hdA henvK)
      have hpsU := parSubT_sort (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc u.lift.lift.lift.lift.lift.lift)
      unfold sortE at hpsU; orw_ [hpsU] at hokA
      have hbA2 := Thm.conjE2 (by otype) (by otype) (BaseTyOK_of_KrCases_sort (by otype) (by otype) (by otype) (by otype) (by otype) hle hflA1' hflA2' hch hokA)
      exact Thm.conjI (by otype) (by otype) hbA2 (Thm.conjI (by otype) (by otype) hsA2 he12))
    -- 9: beta
    small_ty_rule_beta
    -- 10: eta
    (fun {Γ' g e D B} hg he hD hB hde ihe => by
      unfold smallTyP at ihe ⊢; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
      olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe; olift_c ihe
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) henv
      have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ihe (by otype : Tm env Γc (.bvar 5)))
        (by otype : Tm env Γc (.bvar 4))) (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at s
      have hr := s.mp henv
      have hbA := Thm.conjE1 (by otype) (by otype) hr
      have hsA := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hr)
      have hse := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hr))
      have hps := parSubT_lam (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
        (by otype : Tm env Γc D.lift.lift.lift.lift.lift.lift) (by otype : Tm env Γc (tagT 7 3 (pair (liftT (lit 1) e.lift.lift.lift.lift.lift.lift zero) zero)))
      unfold lamE tagT at hps; orw_ [hps]
      exact Thm.conjI (by otype) (by otype) hbA (Thm.conjI (by otype) (by otype) hsA
        (Thm.conjI (by otype) (by otype)
          (SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (mod7_tag_ne 4 5 (by decide) (by decide) (by decide) (by otype)))
          hse)))
    -- 11: proofIrrel
    (fun {Γ' g p h1 h2} hg hp hh1 hh2 hdp hd1 hd2 ihp ih1 ih2 => by
      unfold smallTyP at ih1 ih2 ⊢; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c henv
      olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1; olift_c ih1
      olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2; olift_c ih2
      have s1 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih1 (by otype : Tm env _ (.bvar 5)))
        (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1)); onorm_c at s1
      have s2 := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih2 (by otype : Tm env _ (.bvar 5)))
        (by otype : Tm env _ (.bvar 4))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2))) (by otype : Tm env _ (.bvar 1)); onorm_c at s2
      have hr1 := s1.mp henv; have hr2 := s2.mp henv
      have hbA := Thm.conjE1 (by otype) (by otype) hr1
      have hsA := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hr1)
      have hh1' := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hr1))
      have hh2' := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hr2))
      exact Thm.conjI (by otype) (by otype) hbA (Thm.conjI (by otype) (by otype) hsA (Thm.conjI (by otype) (by otype) hh1' hh2')))
    -- 12: extra
    (fun {Γ' c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_extra_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        -- iotaSucc
        (fun Δ' k u hu hle he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [smallTyP_liftN]; unfold smallTyP; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _h
          olift_c hle; olift_c hle; olift_c hle; olift_c hle; olift_c hle; olift_c hle
          olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
          olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          orw_ [he1', he2', hA', parSubT_iotaSuccLhsT (by otype) (by otype) (by otype),
            parSubT_iotaSuccRhsT (by otype) (by otype) (by otype), parSubT_iotaSuccTyT (by otype) (by otype) (by otype)]
          have hbot : Thm env _ (BaseTyOK (.bvar 5) (iotaSuccTyT u.lift.lift.lift.lift.lift.lift) (.bvar 1) ∧ₒ
              SmallTyOK (iotaSuccTyT u.lift.lift.lift.lift.lift.lift) (.bvar 5) (.bvar 1)) :=
            Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle)
              (fun h1 => by onorm_c at h1 ⊢; exact (BaseSmallTyOK_rec_u1 (by otype) (by otype) (by otype) h1).2.2)
              (fun h2 => by
                onorm_c at h2 ⊢; olift_c hle
                let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
                have hlg := Thm.conjE2 (by otype) (by otype) (Case4BaseT_flevel2_isLarge_pos (by otype : Tm env Γ2 (iotaSuccTyT u.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γ2 (stγ (.bvar 2))) (Case4BaseT_iotaSuccTyT (by otype) hle h2))
                exact Thm.conjI (by otype) (by otype)
                  (BaseTyOK_of_large (by otype) (by otype) (by otype) hlg) (SmallTyOK_of_large (by otype) (by otype) (by otype) hlg))
          exact Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hbot)
            (Thm.conjI (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hbot)
              (Thm.conjI (by otype) (by otype)
                (SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (by unfold iotaSuccLhsT; exact mod7_tag_ne 4 5 (by decide) (by decide) (by decide) (by otype)))
                (SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (by unfold iotaSuccRhsT; exact mod7_tag_ne 4 5 (by decide) (by decide) (by decide) (by otype))))))
        -- iotaZero
        (fun Δ' k u hu hle he1' he2' hA' _ wkT _ => by
          have _hg := wkT hg; have _he1 := wkT he1; have _he2 := wkT he2; have _hA := wkT hA
          rw [smallTyP_liftN]; unfold smallTyP; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c _h
          olift_c hle; olift_c hle; olift_c hle; olift_c hle; olift_c hle; olift_c hle
          olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'; olift_c he1'
          olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'; olift_c he2'
          olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'; olift_c hA'
          orw_ [he1', he2', hA', parSubT_iotaZeroLhsT (by otype) (by otype) (by otype),
            parSubT_iotaZeroRhsT (by otype) (by otype) (by otype), parSubT_iotaZeroTyT (by otype) (by otype) (by otype)]
          have hbot : Thm env _ (BaseTyOK (.bvar 5) (iotaZeroTyT u.lift.lift.lift.lift.lift.lift) (.bvar 1) ∧ₒ
              SmallTyOK (iotaZeroTyT u.lift.lift.lift.lift.lift.lift) (.bvar 5) (.bvar 1)) :=
            Thm.disjEH (by otype) (by otype) (by otype) (levT_eq_one_or_two (by otype) hle)
              (fun h1 => by onorm_c at h1 ⊢; exact (BaseSmallTyOK_rec_u1 (by otype) (by otype) (by otype) h1).2.1)
              (fun h2 => by
                onorm_c at h2 ⊢; olift_c hle
                let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) h2
                have hlg := Thm.conjE2 (by otype) (by otype) (Case4BaseT_flevel2_isLarge_pos (by otype : Tm env Γ2 (iotaZeroTyT u.lift.lift.lift.lift.lift.lift.lift)) (by otype : Tm env Γ2 (stγ (.bvar 2))) (Case4BaseT_iotaZeroTyT (by otype) hle h2))
                exact Thm.conjI (by otype) (by otype)
                  (BaseTyOK_of_large (by otype) (by otype) (by otype) hlg) (SmallTyOK_of_large (by otype) (by otype) (by otype) hlg))
          exact Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hbot)
            (Thm.conjI (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hbot)
              (Thm.conjI (by otype) (by otype)
                (SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (by unfold iotaZeroLhsT; exact mod7_tag_ne 4 5 (by decide) (by decide) (by decide) (by otype)))
                (SmallTyOK_of_ne5 (by otype) (by otype) (by otype) (by unfold iotaZeroRhsT; exact mod7_tag_ne 4 5 (by decide) (by decide) (by decide) (by otype)))))))
    hg he1 he2 hA hd
  unfold smallTyP at hP
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE hP hΔ) hγ) hθ) hsh) hst
  onorm_c at s; exact s.mp henv

theorem small_ty_wf_obj_closed {e1 e2 A : VExpr}
    (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hd : Thm env Γ (BDeriv natT zero e1 e2 A)) :
    Thm env Γ (BaseTyOK zero A (packSt zero zero zero zero zero) ∧ₒ
      SmallTyOK A zero (packSt zero zero zero zero zero) ∧ₒ
      SmallTyOK e1 zero (packSt zero zero zero zero zero) ∧ₒ
      SmallTyOK e2 zero (packSt zero zero zero zero zero)) := by
  have henv : Thm env Γ (TypeEnvRelFull zero zero zero zero zero (packSt zero zero zero zero zero) ∧ₒ
      EnvNonBasePos zero zero zero (packSt zero zero zero zero zero) ∧ₒ
      EnvSmallTyOK zero zero zero zero (packSt zero zero zero zero zero)) :=
    Thm.conjI (by otype) (by otype) TypeEnvRelFull_zero
      (Thm.conjI (by otype) (by otype) EnvNonBasePos_zero EnvSmallTyOK_zero)
  have h := small_ty_wf_obj Obj.zeroTy he1 he2 hA Obj.zeroTy Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype) hd henv
  orw_ [parSubT_zero_zero he1, parSubT_zero_zero he2, parSubT_zero_zero hA] at h; exact h

end Part3

end Incomplete.RealizeObj
