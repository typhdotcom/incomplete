module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.RealizeObjSource
public import Incomplete.Int.FriedmanSound

/-!
# Soundness prerequisites over `BDeriv natT` (`RealizeSound`)

Establishes the `natT`-specific structural invariants needed by `RealizeMain`:
- **Part 1**: `BDeriv_nat_to_cl`, `bdefeq_sorts_ok_nat`, `bdefeq_flevel_nat`,
  `nat_constDF_elim` (the 4 constants of `natEnv`, refuting `dneName`), and `nat_extra_elim`
  (`iotaSucc`, `iotaZero`).
- **Part 2**: `NoLargeSortT`, `isLargeFamT`, `okTyT`, and `CtxOkTyT`:
  - `bdefeq_NoLargeSortT_nat`: every `BDeriv natT g e1 e2 A` unconditionally satisfies
    `NoLargeSortT e1 = 0 ∧ NoLargeSortT e2 = 0`, hence `isLargeT (liftT m e1 0) γ = 0` for all `m, γ`.
  - `bdefeq_okTyT_nat`: every `BDeriv natT g e1 e2 A` under `CtxOkTyT g` satisfies `okTyT A = 0`.
  - `AppCompatAll_lam_of_NoLargeSortT`, discharging the `AppCompatAll` obligation of `lamDF` in `RealizeMain`.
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

/-! ### Part 1: `BDeriv_nat_to_cl`, `nat_constDF_elim`, and `nat_extra_elim` -/

section NatElim
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

/-- Lift any `BDeriv natT` derivation to `BDeriv clT` with the exact same certificate. -/
theorem BDeriv_nat_to_cl {g e1 e2 A : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hd : Thm env Γ (BDeriv natT g e1 e2 A)) :
    Thm env Γ (BDeriv clT g e1 e2 A) := by
  refine BDeriv.elim1 hg he1 he2 hA (by otype) hd fun {Δ} c hc hcert hleaf hj wkT _ _ => ?_
  have hcl : Thm env Δ (certT clT (fun _ => true) c =ₒ zero) := by
    have h := (Bimodal.certT_nat_imp_cl (env := env)).weak0 (Γ := Δ)
    have s := Thm.allE h hc; onorm_c at s
    exact (s.mp hcert).mp hleaf
  have hres := BDeriv.intro (T := clT) (wkT hg) (wkT he1) (wkT he2) (wkT hA) hc hcl hleaf hj
  simpa only [VExpr_lift_nr, obj_simp] using hres

/-- Every `BDeriv natT` judgment in a `CtxSortsOKT` context has `sortsOKT = 0` on both sides and type. -/
theorem bdefeq_sorts_ok_nat {g e1 e2 T : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hT : Tm env Γ T)
    (hd : Thm env Γ (BDeriv natT g e1 e2 T)) (hctx : Thm env Γ (CtxSortsOKT g)) :
    Thm env Γ (sortsOKT e1 =ₒ zero ∧ₒ sortsOKT e2 =ₒ zero ∧ₒ sortsOKT T =ₒ zero) :=
  bdefeq_sorts_ok_obj hg he1 he2 hT (BDeriv_nat_to_cl hg he1 he2 hT hd) hctx

/-- Every `BDeriv natT` judgment under `CtxSortsOKT g` and `FLevelOKT g γ` preserves `flevelT`
and satisfies `S (flevelT e1 γ) = flevelT T γ`. -/
theorem bdefeq_flevel_nat {g e1 e2 T γ : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hT : Tm env Γ T) (hγ : Tm env Γ γ)
    (hd : Thm env Γ (BDeriv natT g e1 e2 T))
    (hcs : Thm env Γ (CtxSortsOKT g)) (hfl : Thm env Γ (FLevelOKT g γ)) :
    Thm env Γ (flevelT e1 γ =ₒ flevelT e2 γ) ∧ Thm env Γ (S (flevelT e1 γ) =ₒ flevelT T γ) :=
  bdefeq_flevel_obj hg he1 he2 hT hγ (BDeriv_nat_to_cl hg he1 he2 hT hd) hcs hfl

/-- A tag-4 (`constDF`) `natT` certificate cannot have `e1 = .const dneName []`. -/
theorem nat_constDF_ne_dne {c g e1 e2 A : VExpr}
    (hc : Tm env Γ c) (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (htag : Thm env Γ (mod 16 c =ₒ lit 4))
    (hcert : Thm env Γ (certT natT (fun _ => true) c =ₒ zero))
    (hj : Thm env Γ (jT c =ₒ judgT g e1 e2 A))
    (hdne : Thm env Γ (e1 =ₒ numT (encExpr (.const dneName [])))) :
    Thm env Γ falseS := by
  generalize hx : div 16 c = x
  have hxT : Tm env Γ x := by subst hx; otype
  have hc_eq : Thm env Γ (c =ₒ tagT 16 4 x) := by
    subst hx; have h := tagT_decomp hc; orw_ [htag] at h; exact h
  have hcert_tag : Thm env Γ (ev (constDFC natT.consts) [tagT 16 4 x, hist (certStep natT (fun _ => true)) (tagT 16 4 x)] =ₒ zero) := by
    have h := hcert; orw_ [hc_eq, certT_eq (by otype)] at h
    have hst := ev_certStep_tagT (T := natT) (R := fun _ => true) (t := 4) (by decide) hxT
      (by otype : Tm env Γ (hist (certStep natT (fun _ => true)) (tagT 16 4 x)))
    rw [ite_eq_left rfl] at hst; orw_ [hst] at h; exact h
  have hj_x : Thm env Γ (fldT 0 x =ₒ judgT g e1 e2 A) := by rw [← hx]; exact hj
  refine constDFC_elim natT.consts hxT (by otype) (by otype : env.HasType Γ falseS (.sort .zero)) hcert_tag
    fun nm ci hmem Δ' k hfld hent wkT _ wkP => ?_
  have hx' := wkT hxT
  have hH' := wkT (by otype : Tm env Γ (hist (certStep natT (fun _ => true)) (tagT 16 4 x)))
  have hl' : Tms env Δ' [tagT 16 4 (x.liftN k 0), (hist (certStep natT (fun _ => true)) (tagT 16 4 x)).liftN k 0] := by otype
  simp only [constEntryC, constHdC] at hent
  obtain ⟨_, c23⟩ := andz_zero hl' hent
  obtain ⟨_, c34⟩ := andz_zero hl' c23
  obtain ⟨_, c45⟩ := andz_zero hl' c34
  obtain ⟨_, c56⟩ := andz_zero hl' c45
  obtain ⟨_, c6⟩ := andz_zero hl' c56
  have hF1 : Thm env Δ' (ev (fldC 1 xC) [tagT 16 4 (x.liftN k 0), (hist (certStep natT (fun _ => true)) (tagT 16 4 x)).liftN k 0] =ₒ numT (encName nm)) :=
    Thm.trans (by otype) (by otype) (by otype) (ev_fldC_xC (t := 4) (by decide) 1 hx' hH') hfld
  have hF3 : Thm env Δ' (ev (fldC 3 xC) [tagT 16 4 (x.liftN k 0), (hist (certStep natT (fun _ => true)) (tagT 16 4 x)).liftN k 0] =ₒ fldT 3 (x.liftN k 0)) :=
    ev_fldC_xC (by decide) 3 hx' hH'
  have _hg' := wkT hg; have _he1' := wkT he1; have _he2' := wkT he2; have _hA' := wkT hA
  have hj1 := wkP hj_x; simp only [obj_simp] at hj1
  have hJC : Thm env Δ' (ev jC [tagT 16 4 (x.liftN k 0), (hist (certStep natT (fun _ => true)) (tagT 16 4 x)).liftN k 0] =ₒ
      judgT (g.liftN k 0) (e1.liftN k 0) (e2.liftN k 0) (A.liftN k 0)) :=
    Thm.trans (evTy hl') (by otype) (by otype) (ev_jC_eq (t := 4) (by decide) hx' hH') hj1
  obtain ⟨j0, _, _, _⟩ := tuple4 (wkT hg) (wkT he1) (wkT he2) (wkT hA)
    (x := judgT (g.liftN k 0) (e1.liftN k 0) (e2.liftN k 0) (A.liftN k 0)) rfl
  have h6 := eqz_zero hl' c6
  have hJC_n := hJC; simp only [tagT, hist, obj_simp] at hJC_n
  have hevJ := ev_judgC hl' (p := fldC 0 jC) (q := tagC 7 2 (cpair (fldC 1 xC) (fldC 3 xC)))
    (r := tagC 7 2 (cpair (fldC 1 xC) (restC 4 xC))) (s := tmplE (fldC 3 xC) ci.type)
  have hevF := ev_fldC hl' (i := 0) (p := jC)
  simp only [tagT, hist, obj_simp] at hevJ hevF h6
  orw_ [hJC_n, hevJ, hevF, hJC_n, j0] at h6
  obtain ⟨_, ee1, _, _⟩ := judgT_inj (wkT hg) (wkT he1) (wkT he2) (wkT hA)
    (wkT hg) (by otype) (by otype) (by otype) h6
  have he1_eq : Thm env Δ' (e1.liftN k 0 =ₒ tagT 7 2 (pair (numT (encName nm)) (fldT 3 (x.liftN k 0)))) := by
    have h1 := ev_tagC (k := 7) (t := 2) (f := cpair (fldC 1 xC) (fldC 3 xC)) hl'
    have h2 := ev_cpair (p := fldC 1 xC) (q := fldC 3 xC) hl'
    simp only [tagT, hist, obj_simp] at h1 h2
    have hF1' := hF1; have hF3' := hF3; simp only [tagT, hist, obj_simp] at hF1' hF3'
    orw_ [ee1, h1, h2, hF1', hF3']
  have hdne' := wkP hdne; simp only [obj_simp] at hdne'
  have heq_const : Thm env Δ' (tagT 7 2 (pair (numT (encName nm)) (fldT 3 (x.liftN k 0))) =ₒ
      tagT 7 2 (pair (numT (encName dneName)) (numT (encList encLevel [])))) := by
    orw_ [← he1_eq, hdne', numT_enc_const dneName []]
  have hdiv1 := div_tag (k := 7) (by decide) (by otype : Tm env Δ' (pair (numT (encName nm)) (fldT 3 (x.liftN k 0)))) (litTy 2) (lit_lt (by decide))
  have hdiv2 := div_tag (k := 7) (by decide) (by otype : Tm env Δ' (pair (numT (encName dneName)) (numT (encList encLevel [])))) (litTy 2) (lit_lt (by decide))
  have hnm : Thm env Δ' (numT (encName nm) =ₒ numT (encName dneName)) := by
    have hd : Thm env Δ' (fst (div 7 (tagT 7 2 (pair (numT (encName nm)) (fldT 3 (x.liftN k 0))))) =ₒ
        fst (div 7 (tagT 7 2 (pair (numT (encName dneName)) (numT (encList encLevel [])))))) := by
      orw_ [heq_const]
    orw_ [hdiv1, hdiv2, fst_pair (by otype) (by otype), fst_pair (by otype) (by otype)] at hd
    exact hd
  simp only [natT, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hbot : Thm env Δ' falseS := by
    rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact (Bimodal.numT_ne (by decide : encName ``Nat.rec ≠ encName dneName)).mp hnm
    · exact (Bimodal.numT_ne (by decide : encName ``Nat.succ ≠ encName dneName)).mp hnm
    · exact (Bimodal.numT_ne (by decide : encName ``Nat.zero ≠ encName dneName)).mp hnm
    · exact (Bimodal.numT_ne (by decide : encName ``Nat ≠ encName dneName)).mp hnm
  simpa only [falseS_liftN] using hbot

/-- Eliminate a tag-4 (`constDF`) `natT` certificate into the 4 constants of `natEnv`
(`Nat.rec`, `Nat.succ`, `Nat.zero`, `Nat`). -/
theorem nat_constDF_elim {c g e1 e2 A Q : VExpr}
    (hc : Tm env Γ c) (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hQ : env.HasType Γ Q (.sort .zero))
    (htag : Thm env Γ (mod 16 c =ₒ lit 4))
    (hcert : Thm env Γ (certT natT (fun _ => true) c =ₒ zero))
    (hleaf : Thm env Γ (leafT c =ₒ zero))
    (hj : Thm env Γ (jT c =ₒ judgT g e1 e2 A))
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
  have hcl : Thm env Γ (certT clT (fun _ => true) c =ₒ zero) := by
    have h := (Bimodal.certT_nat_imp_cl (env := env)).weak0 (Γ := Γ)
    have s := Thm.allE h hc; onorm_c at s
    exact (s.mp hcert).mp hleaf
  refine cl_constDF_elim hc hg he1 he2 hA hQ htag hcl hleaf hj ?_ hrec hsucc hzero hnat
  intro Δ' k he1' _ _ wkT wkP
  have htag' := wkP htag; simp only [obj_simp] at htag'
  have hcert' := wkP hcert; simp only [obj_simp] at hcert'
  have hj' := wkP hj; simp only [obj_simp] at hj'
  have hbot := nat_constDF_ne_dne (wkT hc) (wkT hg) (wkT he1) (wkT he2) (wkT hA) htag' hcert' hj' he1'
  have himp : Thm env Γ (falseS →ₒ Q) := Thm.introH (by otype) fun hb => Thm.exfalso hb (weakTy hQ)
  have himp' := wkP himp; simp only [imp_liftN, falseS_liftN] at himp'
  exact himp'.mp hbot

/-- Eliminate a tag-12 (`extra`) `natT` certificate into `iotaSucc` and `iotaZero`. -/
theorem nat_extra_elim {c g e1 e2 A Q : VExpr}
    (hc : Tm env Γ c) (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hA : Tm env Γ A)
    (hQ : env.HasType Γ Q (.sort .zero))
    (htag : Thm env Γ (mod 16 c =ₒ lit 12))
    (hcert : Thm env Γ (certT natT (fun _ => true) c =ₒ zero))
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
  have hcl : Thm env Γ (certT clT (fun _ => true) c =ₒ zero) := by
    have h := (Bimodal.certT_nat_imp_cl (env := env)).weak0 (Γ := Γ)
    have s := Thm.allE h hc; onorm_c at s
    exact (s.mp hcert).mp hleaf
  exact cl_extra_elim hc hg he1 he2 hA hQ htag hcl hleaf hj hiotaSucc hiotaZero

end NatElim

/-! ### Part 2: `NoLargeSortT`, `isLargeFamT`, `okTyT`, and `CtxOkTyT` -/

/-- `0` iff every `sort l` at the head or inside any `pi` of `e` has `levT l = 1`. -/
def noLargeSortBody : VExpr :=
  disp7 (mod 7 (.bvar 1))
    zero
    (eqzT (levT (div 7 (.bvar 1))) (lit 1))
    zero
    zero
    zero
    (add (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) zero)
         (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) zero))
    zero

def noLargeSortStep : VExpr := .lam fn2Ty (.lam nat (.lam nat noLargeSortBody))

def NoLargeSortT (e : VExpr) : VExpr := srecFn noLargeSortStep e zero

/-- `0` iff `e` is a small-domain `Type 0`-family (`sort l` with `levT l = 2`, or
`pi D B` with `NoLargeSortT D = 0` and `isLargeFamT B = 0`). -/
def isLargeFamBody : VExpr :=
  disp7 (mod 7 (.bvar 1))
    (lit 1)
    (eqzT (levT (div 7 (.bvar 1))) (lit 2))
    (lit 1)
    (lit 1)
    (lit 1)
    (add (NoLargeSortT (fst (div 7 (.bvar 1))))
         (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) zero))
    (lit 1)

def isLargeFamStep : VExpr := .lam fn2Ty (.lam nat (.lam nat isLargeFamBody))

def isLargeFamT (e : VExpr) : VExpr := srecFn isLargeFamStep e zero

/-- `0` iff every `sort l` in the spine of `e` has `le1T l = 0`, and every `piE D B` in the
spine satisfies `(NoLargeSortT D = 0 ∧ okTyT B = 0) ∨ (isLargeFamT D = 0 ∧ NoLargeSortT B = 0)`. -/
def okTyBody : VExpr :=
  disp7 (mod 7 (.bvar 1))
    zero
    (le1T (div 7 (.bvar 1)))
    zero
    zero
    zero
    (mul (add (NoLargeSortT (fst (div 7 (.bvar 1)))) (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) zero))
         (add (isLargeFamT (fst (div 7 (.bvar 1)))) (NoLargeSortT (snd (div 7 (.bvar 1))))))
    zero

def okTyStep : VExpr := .lam fn2Ty (.lam nat (.lam nat okTyBody))

def okTyT (e : VExpr) : VExpr := srecFn okTyStep e zero

/-- Context-level `okTyT`: every looked-up binding in `g` has `okTyT U = 0`. -/
def CtxOkTyT (g : VExpr) : VExpr :=
  ∀ₒ i, ∀ₒ U, lookT g.lift.lift i =ₒ S U →ₒ okTyT U =ₒ zero

section PredSimpTy
private theorem inert_noLargeSortStep : Inert noLargeSortStep :=
  inert_of_lift1_eq (by
    simp only [noLargeSortStep, noLargeSortBody, div, mod, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN,
      disp7_liftN, eqzT_liftN, levT_liftN, lit_liftN, zero_liftN, add_liftN, app2_liftN, fn_liftN,
      liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem NoLargeSortT_liftN {e : VExpr} {m k : Nat} :
    (NoLargeSortT e).liftN m k = NoLargeSortT (e.liftN m k) := by
  simp only [NoLargeSortT, srecFn_liftN inert_noLargeSortStep, zero_liftN]

@[obj_simp] theorem NoLargeSortT_inst {e x : VExpr} {k : Nat} :
    (NoLargeSortT e).inst x k = NoLargeSortT (e.inst x k) := by
  simp only [NoLargeSortT, srecFn_inst inert_noLargeSortStep, zero_inst]

private theorem inert_isLargeFamStep : Inert isLargeFamStep :=
  inert_of_lift1_eq (by
    simp only [isLargeFamStep, isLargeFamBody, div, mod, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN,
      disp7_liftN, eqzT_liftN, levT_liftN, lit_liftN, zero_liftN, add_liftN, NoLargeSortT_liftN,
      app2_liftN, fn_liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem isLargeFamT_liftN {e : VExpr} {m k : Nat} :
    (isLargeFamT e).liftN m k = isLargeFamT (e.liftN m k) := by
  simp only [isLargeFamT, srecFn_liftN inert_isLargeFamStep, zero_liftN]

@[obj_simp] theorem isLargeFamT_inst {e x : VExpr} {k : Nat} :
    (isLargeFamT e).inst x k = isLargeFamT (e.inst x k) := by
  simp only [isLargeFamT, srecFn_inst inert_isLargeFamStep, zero_inst]

private theorem inert_okTyStep : Inert okTyStep :=
  inert_of_lift1_eq (by
    simp only [okTyStep, okTyBody, div, mod, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, disp7_liftN,
      le1T_liftN, zero_liftN, add_liftN, mul_liftN, NoLargeSortT_liftN, isLargeFamT_liftN,
      app2_liftN, fn_liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem okTyT_liftN {e : VExpr} {m k : Nat} :
    (okTyT e).liftN m k = okTyT (e.liftN m k) := by
  simp only [okTyT, srecFn_liftN inert_okTyStep, zero_liftN]

@[obj_simp] theorem okTyT_inst {e x : VExpr} {k : Nat} :
    (okTyT e).inst x k = okTyT (e.inst x k) := by
  simp only [okTyT, srecFn_inst inert_okTyStep, zero_inst]

@[obj_simp] theorem CtxOkTyT_liftN {g : VExpr} {m k : Nat} :
    (CtxOkTyT g).liftN m k = CtxOkTyT (g.liftN m k) := by
  simp only [CtxOkTyT, all_liftN_nr, imp_liftN, EqN_liftN, lookT_liftN, S_liftN_nr,
    okTyT_liftN, zero_liftN, VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar,
    Nat.zero_lt_succ, show 1 < k + 1 + 1 by omega, ite_true]

@[obj_simp] theorem CtxOkTyT_inst {g x : VExpr} {k : Nat} :
    (CtxOkTyT g).inst x k = CtxOkTyT (g.inst x k) := by
  simp only [CtxOkTyT, all_inst_nr, imp_inst, EqN_inst, lookT_inst, S_inst_nr,
    okTyT_inst, zero_inst, VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar,
    Nat.zero_lt_succ, show 1 < k + 1 + 1 by omega, ite_true]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}

private theorem app0_fn2_ty {Δ : List VExpr} {h a : VExpr}
    (hh : env.HasType Δ h fn2Ty) (ha : Tm env Δ a) : Tm env Δ (.app (.app h a) zero) := by
  have t1 := HasType.app hh ha; rw [inert_fn1Ty.inst] at t1
  have t2 := HasType.app t1 Obj.zeroTy; rwa [nat_inst] at t2

private theorem noLargeSortBody_ty {Δ : List VExpr} :
    Tm env (nat :: nat :: fn2Ty :: Δ) noLargeSortBody := by
  have hrec : ∀ {a : VExpr}, Tm env (nat :: nat :: fn2Ty :: Δ) a →
      Tm env (nat :: nat :: fn2Ty :: Δ) (.app (.app (.bvar 2) a) zero) :=
    fun ha => app0_fn2_ty (.bvar (.succ (.succ .zero))) ha
  exact disp7Ty (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy
    (addTy (hrec (by otype)) (hrec (by otype))) Obj.zeroTy

private theorem noLargeSortStep_ty : env.HasType Γ noLargeSortStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam natTy (.lam natTy noLargeSortBody_ty))

theorem NoLargeSortTTy {e : VExpr} (he : Tm env Γ e) : Tm env Γ (NoLargeSortT e) :=
  srecFn_ty noLargeSortStep_ty he Obj.zeroTy

private theorem isLargeFamBody_ty {Δ : List VExpr} :
    Tm env (nat :: nat :: fn2Ty :: Δ) isLargeFamBody := by
  have hrec : ∀ {a : VExpr}, Tm env (nat :: nat :: fn2Ty :: Δ) a →
      Tm env (nat :: nat :: fn2Ty :: Δ) (.app (.app (.bvar 2) a) zero) :=
    fun ha => app0_fn2_ty (.bvar (.succ (.succ .zero))) ha
  exact disp7Ty (by otype) (litTy 1) (by otype) (litTy 1) (litTy 1) (litTy 1)
    (addTy (NoLargeSortTTy (by otype)) (hrec (by otype))) (litTy 1)

private theorem isLargeFamStep_ty : env.HasType Γ isLargeFamStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam natTy (.lam natTy isLargeFamBody_ty))

theorem isLargeFamTTy {e : VExpr} (he : Tm env Γ e) : Tm env Γ (isLargeFamT e) :=
  srecFn_ty isLargeFamStep_ty he Obj.zeroTy

private theorem okTyBody_ty {Δ : List VExpr} :
    Tm env (nat :: nat :: fn2Ty :: Δ) okTyBody := by
  have hrec : ∀ {a : VExpr}, Tm env (nat :: nat :: fn2Ty :: Δ) a →
      Tm env (nat :: nat :: fn2Ty :: Δ) (.app (.app (.bvar 2) a) zero) :=
    fun ha => app0_fn2_ty (.bvar (.succ (.succ .zero))) ha
  exact disp7Ty (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy
    (mulTy (addTy (NoLargeSortTTy (by otype)) (hrec (by otype)))
           (addTy (isLargeFamTTy (by otype)) (NoLargeSortTTy (by otype)))) Obj.zeroTy

private theorem okTyStep_ty : env.HasType Γ okTyStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam natTy (.lam natTy okTyBody_ty))

theorem okTyTTy {e : VExpr} (he : Tm env Γ e) : Tm env Γ (okTyT e) :=
  srecFn_ty okTyStep_ty he Obj.zeroTy

theorem CtxOkTyTTy {g : VExpr} (hg : Tm env Γ g) : env.HasType Γ (CtxOkTyT g) (.sort .zero) := by
  unfold CtxOkTyT; exact allTy (allTy (impTy (by otype) (EqNTy (okTyTTy (by otype)) Obj.zeroTy)))

end Ty
end PredSimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine NoLargeSortTTy ?_); otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine isLargeFamTTy ?_); otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine okTyTTy ?_); otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine CtxOkTyTTy ?_); otype))

section PredLaws
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

private theorem add_eq_zero_iff_both {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (h : Thm env Γ (add a b =ₒ zero)) : Thm env Γ (a =ₒ zero) ∧ Thm env Γ (b =ₒ zero) := by
  have ha0 : Thm env Γ (a =ₒ zero) := by
    refine cases_zero_succ ha (by otype) (by ointro_c hz; exact hz) ?_
    ointro_c; ointro_c hS; olift_c h
    orw_ [hS, succ_add] at h
    exact Thm.exfalso ((succ_ne_zero (by otype)).mp h) (by otype)
  have hb0 : Thm env Γ (b =ₒ zero) := by
    orw_ [ha0, zero_add hb] at h; exact h
  exact ⟨ha0, hb0⟩

private theorem mul_eq_zero_disj {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (h : Thm env Γ (mul a b =ₒ zero)) : Thm env Γ (a =ₒ zero ∨ₒ b =ₒ zero) := by
  refine cases_zero_succ ha (by otype) (by ointro_c hz; exact Thm.disjI1 (by otype) (by otype) hz) ?_
  ointro_c; ointro_c haS; olift_c h
  refine cases_zero_succ (by otype : Tm env _ b.lift.lift) (by otype)
    (by ointro_c hz; exact Thm.disjI2 (by otype) (by otype) hz) ?_
  ointro_c; ointro_c hbS; olift_c h; olift_c haS
  orw_ [haS, hbS, mul_succ, add_succ] at h
  exact Thm.exfalso ((succ_ne_zero (by otype)).mp h) (by otype)

private theorem noLargeSortBody_inst_red {h e γ : VExpr} :
    (((noLargeSortBody.inst h 2).inst e 1).inst γ 0) =
      disp7 (mod 7 e) zero (eqzT (levT (div 7 e)) (lit 1)) zero zero zero
        (add (.app (.app h (fst (div 7 e))) zero) (.app (.app h (snd (div 7 e))) zero)) zero := by
  simp only [noLargeSortBody, div, mod, disp7_inst, eqzT_inst, levT_inst, lit_inst, zero_inst,
    add_inst, app2_inst, fn_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, ite_true, ite_false, inst_lift, inst_inst_liftN2]

private theorem isLargeFamBody_inst_red {h e γ : VExpr} :
    (((isLargeFamBody.inst h 2).inst e 1).inst γ 0) =
      disp7 (mod 7 e) (lit 1) (eqzT (levT (div 7 e)) (lit 2)) (lit 1) (lit 1) (lit 1)
        (add (NoLargeSortT (fst (div 7 e))) (.app (.app h (snd (div 7 e))) zero)) (lit 1) := by
  simp only [isLargeFamBody, div, mod, disp7_inst, eqzT_inst, levT_inst, lit_inst, zero_inst,
    add_inst, NoLargeSortT_inst, app2_inst, fn_inst, VExpr.inst, instVar, Nat.reduceLT,
    Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, inst_lift, inst_inst_liftN2]

private theorem okTyBody_inst_red {h e γ : VExpr} :
    (((okTyBody.inst h 2).inst e 1).inst γ 0) =
      disp7 (mod 7 e) zero (le1T (div 7 e)) zero zero zero
        (mul (add (NoLargeSortT (fst (div 7 e))) (.app (.app h (snd (div 7 e))) zero))
             (add (isLargeFamT (fst (div 7 e))) (NoLargeSortT (snd (div 7 e))))) zero := by
  simp only [okTyBody, div, mod, disp7_inst, le1T_inst, zero_inst, add_inst, mul_inst,
    NoLargeSortT_inst, isLargeFamT_inst, app2_inst, fn_inst, VExpr.inst, instVar, Nat.reduceLT,
    Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, inst_lift, inst_inst_liftN2]

private theorem NoLargeSortT_unfold {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (NoLargeSortT e =ₒ
      disp7 (mod 7 e) zero (eqzT (levT (div 7 e)) (lit 1)) zero zero zero
        (add (NoLargeSortT (fst (div 7 e))) (NoLargeSortT (snd (div 7 e)))) zero) := by
  have hext : ∀ {Δ : List VExpr} {f g e γ : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ γ →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ γ', .app (.app f.lift.lift e') γ' =ₒ .app (.app g.lift.lift e') γ') →
      Thm env Δ (.app (.app (.app noLargeSortStep f) e) γ =ₒ .app (.app (.app noLargeSortStep g) e) γ) := by
    intro Δ f g e γ hf hg he hγ hagree
    have bf := beta_srecFn noLargeSortBody_ty hf he hγ; rw [noLargeSortBody_inst_red] at bf
    have bg := beta_srecFn noLargeSortBody_ty hg he hγ; rw [noLargeSortBody_inst_red] at bg
    have hdf : Tm env Δ (disp7 (mod 7 e) zero (eqzT (levT (div 7 e)) (lit 1)) zero zero zero
        (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero)) zero) :=
      disp7Ty (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy
        (addTy (app0_fn2_ty hf (by otype)) (app0_fn2_ty hf (by otype))) Obj.zeroTy
    have hdg : Tm env Δ (disp7 (mod 7 e) zero (eqzT (levT (div 7 e)) (lit 1)) zero zero zero
        (add (.app (.app g (fst (div 7 e))) zero) (.app (.app g (snd (div 7 e))) zero)) zero) :=
      disp7Ty (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy
        (addTy (app0_fn2_ty hg (by otype)) (app0_fn2_ty hg (by otype))) Obj.zeroTy
    have hmod_lt : Thm env Δ (mod 7 e <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
    have hmid : Thm env Δ (disp7 (mod 7 e) zero (eqzT (levT (div 7 e)) (lit 1)) zero zero zero
          (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero)) zero =ₒ
        disp7 (mod 7 e) zero (eqzT (levT (div 7 e)) (lit 1)) zero zero zero
          (add (.app (.app g (fst (div 7 e))) zero) (.app (.app g (snd (div 7 e))) zero)) zero) := by
      refine Bimodal.cases_lt_lit 7 (by otype : Tm env Δ (mod 7 e)) (EqNTy hdf hdg) hmod_lt fun t ht => ?_
      have mk5 : ∀ (t : Nat),
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (mod 7 e.lift) ∧
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (eqzT (levT (div 7 e.lift)) (lit 1)) ∧
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (add (.app (.app f.lift (fst (div 7 e.lift))) zero) (.app (.app f.lift (snd (div 7 e.lift))) zero)) ∧
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (add (.app (.app g.lift (fst (div 7 e.lift))) zero) (.app (.app g.lift (snd (div 7 e.lift))) zero)) := fun t => by
        have hf1 : env.HasType ((mod 7 e =ₒ lit t) :: Δ) f.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf.weak (B := mod 7 e =ₒ lit t)
        have hg1 : env.HasType ((mod 7 e =ₒ lit t) :: Δ) g.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hg.weak (B := mod 7 e =ₒ lit t)
        exact ⟨by otype, by otype,
               addTy (app0_fn2_ty hf1 (by otype)) (app0_fn2_ty hf1 (by otype)),
               addTy (app0_fn2_ty hg1 (by otype)) (app0_fn2_ty hg1 (by otype))⟩
      match t, ht with
      | 0, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 0
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy
        exact Thm.trans hdf1 Obj.zeroTy hdg1 (disp7_0 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy htag)
          (Thm.symm hdg1 Obj.zeroTy (disp7_0 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy htag))
      | 1, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 1
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy
        exact Thm.trans hdf1 h1t hdg1 (disp7_1 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy htag)
          (Thm.symm hdg1 h1t (disp7_1 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy htag))
      | 2, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 2
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy
        exact Thm.trans hdf1 Obj.zeroTy hdg1 (disp7_2 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy htag)
          (Thm.symm hdg1 Obj.zeroTy (disp7_2 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy htag))
      | 3, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 3
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy
        exact Thm.trans hdf1 Obj.zeroTy hdg1 (disp7_3 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy htag)
          (Thm.symm hdg1 Obj.zeroTy (disp7_3 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy htag))
      | 4, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 4
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy
        exact Thm.trans hdf1 Obj.zeroTy hdg1 (disp7_4 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy htag)
          (Thm.symm hdg1 Obj.zeroTy (disp7_4 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy htag))
      | 5, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        let Δ5 := (mod 7 e =ₒ lit 5) :: Δ
        have hf1 : env.HasType Δ5 f.lift fn2Ty := by simpa only [Δ5, inert_fn2Ty.liftN, VExpr.lift] using hf.weak (B := mod 7 e =ₒ lit 5)
        have hg1 : env.HasType Δ5 g.lift fn2Ty := by simpa only [Δ5, inert_fn2Ty.liftN, VExpr.lift] using hg.weak (B := mod 7 e =ₒ lit 5)
        have he1 : Tm env Δ5 e.lift := weakNat he
        have useAg : ∀ {a : VExpr}, Tm env Δ5 a → Thm env Δ5 (a <ₒ e.lift) → Thm env Δ5 (.app (.app f.lift a) zero =ₒ .app (.app g.lift a) zero) := fun {a} ha hlt => by
          have s1 := Thm.allE (hagree.weak (A := mod 7 e =ₒ lit 5)) ha
          have s1' : Thm env Δ5 (a <ₒ e.lift →ₒ ∀ₒ γ', .app (.app f.lift.lift a.lift) γ' =ₒ .app (.app g.lift.lift a.lift) γ') := by
            simpa only [Δ5, obj_simp, inst_lift_succ, liftN_lift_succ, inst_lift] using s1
          simpa only [Δ5, obj_simp, inst_lift] using Thm.allE (s1'.mp hlt) Obj.zeroTy
        have hlt_x := tag7_sub_lt (env := env) (by decide) (by decide) he1 htag
        have h1 := useAg (by otype : Tm env Δ5 (fst (div 7 e.lift))) (lt_of_le_of_lt (by otype) (by otype) he1 (Obj.fst_le (by otype)) hlt_x)
        have h2 := useAg (by otype : Tm env Δ5 (snd (div 7 e.lift))) (lt_of_le_of_lt (by otype) (by otype) he1 (Obj.snd_le (by otype)) hlt_x)
        have hbr := add_congr (app0_fn2_ty hf1 (by otype)) (app0_fn2_ty hf1 (by otype)) (app0_fn2_ty hg1 (by otype)) (app0_fn2_ty hg1 (by otype)) h1 h2
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 5
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy
        exact Thm.trans hdf1 hf5 hdg1 (disp7_5 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy htag)
          (Thm.trans hf5 hg5 hdg1 hbr (Thm.symm hdg1 hg5 (disp7_5 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy htag)))
      | 6, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 6
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy
        exact Thm.trans hdf1 Obj.zeroTy hdg1 (disp7_6 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy htag)
          (Thm.symm hdg1 Obj.zeroTy (disp7_6 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy htag))
    exact Thm.trans (srecStep_app_ty noLargeSortStep_ty hf he hγ) hdf (srecStep_app_ty noLargeSortStep_ty hg he hγ) bf
      (Thm.trans hdf hdg (srecStep_app_ty noLargeSortStep_ty hg he hγ) hmid (Thm.symm (srecStep_app_ty noLargeSortStep_ty hg he hγ) hdg bg))
  have hu := srecFn_unfold inert_noLargeSortStep noLargeSortStep_ty hext he Obj.zeroTy
  have hb := beta_srecFn noLargeSortBody_ty (srecFnLam_ty noLargeSortStep_ty) he Obj.zeroTy
  rw [noLargeSortBody_inst_red] at hb
  have hlam : ∀ {a : VExpr}, Tm env Γ a → Thm env Γ (.app (.app (srecFnLam noLargeSortStep) a) zero =ₒ NoLargeSortT a) :=
    fun ha => srecLam_app inert_noLargeSortStep noLargeSortStep_ty ha Obj.zeroTy
  have hlam_ty := fun {a : VExpr} (ha : Tm env Γ a) => app0_fn2_ty (srecFnLam_ty noLargeSortStep_ty (Γ := Γ)) ha
  have hadd_l := addTy (hlam_ty (by otype : Tm env Γ (fst (div 7 e)))) (hlam_ty (by otype : Tm env Γ (snd (div 7 e))))
  have hadd_eq := add_congr (hlam_ty (by otype)) (hlam_ty (by otype)) (by otype : Tm env Γ (NoLargeSortT (fst (div 7 e))))
    (by otype : Tm env Γ (NoLargeSortT (snd (div 7 e)))) (hlam (by otype)) (hlam (by otype))
  have h1t : Tm env Γ (eqzT (levT (div 7 e)) (lit 1)) := by otype
  have hc := disp7_congr (by otype : Tm env Γ (mod 7 e)) Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hadd_l Obj.zeroTy
    Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype : Tm env Γ (add (NoLargeSortT (fst (div 7 e))) (NoLargeSortT (snd (div 7 e))))) Obj.zeroTy
    (Thm.refl Obj.zeroTy) (Thm.refl h1t) (Thm.refl Obj.zeroTy) (Thm.refl Obj.zeroTy) (Thm.refl Obj.zeroTy) hadd_eq (Thm.refl Obj.zeroTy)
  have hst := srecStep_app_ty noLargeSortStep_ty (srecFnLam_ty noLargeSortStep_ty) he Obj.zeroTy
  exact Thm.trans (by otype) hst (by otype) hu
    (Thm.trans hst (disp7Ty (by otype) Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hadd_l Obj.zeroTy) (by otype) hb hc)

private theorem isLargeFamT_unfold {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (isLargeFamT e =ₒ
      disp7 (mod 7 e) (lit 1) (eqzT (levT (div 7 e)) (lit 2)) (lit 1) (lit 1) (lit 1)
        (add (NoLargeSortT (fst (div 7 e))) (isLargeFamT (snd (div 7 e)))) (lit 1)) := by
  have hext : ∀ {Δ : List VExpr} {f g e γ : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ γ →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ γ', .app (.app f.lift.lift e') γ' =ₒ .app (.app g.lift.lift e') γ') →
      Thm env Δ (.app (.app (.app isLargeFamStep f) e) γ =ₒ .app (.app (.app isLargeFamStep g) e) γ) := by
    intro Δ f g e γ hf hg he hγ hagree
    have bf := beta_srecFn isLargeFamBody_ty hf he hγ; rw [isLargeFamBody_inst_red] at bf
    have bg := beta_srecFn isLargeFamBody_ty hg he hγ; rw [isLargeFamBody_inst_red] at bg
    have hdf : Tm env Δ (disp7 (mod 7 e) (lit 1) (eqzT (levT (div 7 e)) (lit 2)) (lit 1) (lit 1) (lit 1)
        (add (NoLargeSortT (fst (div 7 e))) (.app (.app f (snd (div 7 e))) zero)) (lit 1)) :=
      disp7Ty (by otype) (litTy 1) (by otype) (litTy 1) (litTy 1) (litTy 1)
        (addTy (by otype) (app0_fn2_ty hf (by otype))) (litTy 1)
    have hdg : Tm env Δ (disp7 (mod 7 e) (lit 1) (eqzT (levT (div 7 e)) (lit 2)) (lit 1) (lit 1) (lit 1)
        (add (NoLargeSortT (fst (div 7 e))) (.app (.app g (snd (div 7 e))) zero)) (lit 1)) :=
      disp7Ty (by otype) (litTy 1) (by otype) (litTy 1) (litTy 1) (litTy 1)
        (addTy (by otype) (app0_fn2_ty hg (by otype))) (litTy 1)
    have hmod_lt : Thm env Δ (mod 7 e <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
    have hmid : Thm env Δ (disp7 (mod 7 e) (lit 1) (eqzT (levT (div 7 e)) (lit 2)) (lit 1) (lit 1) (lit 1)
          (add (NoLargeSortT (fst (div 7 e))) (.app (.app f (snd (div 7 e))) zero)) (lit 1) =ₒ
        disp7 (mod 7 e) (lit 1) (eqzT (levT (div 7 e)) (lit 2)) (lit 1) (lit 1) (lit 1)
          (add (NoLargeSortT (fst (div 7 e))) (.app (.app g (snd (div 7 e))) zero)) (lit 1)) := by
      refine Bimodal.cases_lt_lit 7 (by otype : Tm env Δ (mod 7 e)) (EqNTy hdf hdg) hmod_lt fun t ht => ?_
      have mk5 : ∀ (t : Nat),
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (mod 7 e.lift) ∧
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (eqzT (levT (div 7 e.lift)) (lit 2)) ∧
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (add (NoLargeSortT (fst (div 7 e.lift))) (.app (.app f.lift (snd (div 7 e.lift))) zero)) ∧
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (add (NoLargeSortT (fst (div 7 e.lift))) (.app (.app g.lift (snd (div 7 e.lift))) zero)) := fun t => by
        have hf1 : env.HasType ((mod 7 e =ₒ lit t) :: Δ) f.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf.weak (B := mod 7 e =ₒ lit t)
        have hg1 : env.HasType ((mod 7 e =ₒ lit t) :: Δ) g.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hg.weak (B := mod 7 e =ₒ lit t)
        exact ⟨by otype, by otype,
               addTy (by otype) (app0_fn2_ty hf1 (by otype)),
               addTy (by otype) (app0_fn2_ty hg1 (by otype))⟩
      match t, ht with
      | 0, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 0
        have hdf1 := disp7Ty hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hf5 (litTy 1)
        have hdg1 := disp7Ty hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hg5 (litTy 1)
        exact Thm.trans hdf1 (litTy 1) hdg1 (disp7_0 hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hf5 (litTy 1) htag)
          (Thm.symm hdg1 (litTy 1) (disp7_0 hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hg5 (litTy 1) htag))
      | 1, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 1
        have hdf1 := disp7Ty hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hf5 (litTy 1)
        have hdg1 := disp7Ty hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hg5 (litTy 1)
        exact Thm.trans hdf1 h1t hdg1 (disp7_1 hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hf5 (litTy 1) htag)
          (Thm.symm hdg1 h1t (disp7_1 hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hg5 (litTy 1) htag))
      | 2, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 2
        have hdf1 := disp7Ty hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hf5 (litTy 1)
        have hdg1 := disp7Ty hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hg5 (litTy 1)
        exact Thm.trans hdf1 (litTy 1) hdg1 (disp7_2 hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hf5 (litTy 1) htag)
          (Thm.symm hdg1 (litTy 1) (disp7_2 hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hg5 (litTy 1) htag))
      | 3, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 3
        have hdf1 := disp7Ty hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hf5 (litTy 1)
        have hdg1 := disp7Ty hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hg5 (litTy 1)
        exact Thm.trans hdf1 (litTy 1) hdg1 (disp7_3 hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hf5 (litTy 1) htag)
          (Thm.symm hdg1 (litTy 1) (disp7_3 hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hg5 (litTy 1) htag))
      | 4, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 4
        have hdf1 := disp7Ty hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hf5 (litTy 1)
        have hdg1 := disp7Ty hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hg5 (litTy 1)
        exact Thm.trans hdf1 (litTy 1) hdg1 (disp7_4 hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hf5 (litTy 1) htag)
          (Thm.symm hdg1 (litTy 1) (disp7_4 hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hg5 (litTy 1) htag))
      | 5, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        let Δ5 := (mod 7 e =ₒ lit 5) :: Δ
        have hf1 : env.HasType Δ5 f.lift fn2Ty := by simpa only [Δ5, inert_fn2Ty.liftN, VExpr.lift] using hf.weak (B := mod 7 e =ₒ lit 5)
        have hg1 : env.HasType Δ5 g.lift fn2Ty := by simpa only [Δ5, inert_fn2Ty.liftN, VExpr.lift] using hg.weak (B := mod 7 e =ₒ lit 5)
        have he1 : Tm env Δ5 e.lift := weakNat he
        have useAg : ∀ {a : VExpr}, Tm env Δ5 a → Thm env Δ5 (a <ₒ e.lift) → Thm env Δ5 (.app (.app f.lift a) zero =ₒ .app (.app g.lift a) zero) := fun {a} ha hlt => by
          have s1 := Thm.allE (hagree.weak (A := mod 7 e =ₒ lit 5)) ha
          have s1' : Thm env Δ5 (a <ₒ e.lift →ₒ ∀ₒ γ', .app (.app f.lift.lift a.lift) γ' =ₒ .app (.app g.lift.lift a.lift) γ') := by
            simpa only [Δ5, obj_simp, inst_lift_succ, liftN_lift_succ, inst_lift] using s1
          simpa only [Δ5, obj_simp, inst_lift] using Thm.allE (s1'.mp hlt) Obj.zeroTy
        have hlt_x := tag7_sub_lt (env := env) (by decide) (by decide) he1 htag
        have h2 := useAg (by otype : Tm env Δ5 (snd (div 7 e.lift))) (lt_of_le_of_lt (by otype) (by otype) he1 (Obj.snd_le (by otype)) hlt_x)
        have hnl : Tm env Δ5 (NoLargeSortT (fst (div 7 e.lift))) := by otype
        have hbr := add_congr hnl (app0_fn2_ty hf1 (by otype)) hnl (app0_fn2_ty hg1 (by otype)) (Thm.refl hnl) h2
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 5
        have hdf1 := disp7Ty hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hf5 (litTy 1)
        have hdg1 := disp7Ty hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hg5 (litTy 1)
        exact Thm.trans hdf1 hf5 hdg1 (disp7_5 hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hf5 (litTy 1) htag)
          (Thm.trans hf5 hg5 hdg1 hbr (Thm.symm hdg1 hg5 (disp7_5 hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hg5 (litTy 1) htag)))
      | 6, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 6
        have hdf1 := disp7Ty hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hf5 (litTy 1)
        have hdg1 := disp7Ty hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hg5 (litTy 1)
        exact Thm.trans hdf1 (litTy 1) hdg1 (disp7_6 hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hf5 (litTy 1) htag)
          (Thm.symm hdg1 (litTy 1) (disp7_6 hm1 (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hg5 (litTy 1) htag))
    exact Thm.trans (srecStep_app_ty isLargeFamStep_ty hf he hγ) hdf (srecStep_app_ty isLargeFamStep_ty hg he hγ) bf
      (Thm.trans hdf hdg (srecStep_app_ty isLargeFamStep_ty hg he hγ) hmid (Thm.symm (srecStep_app_ty isLargeFamStep_ty hg he hγ) hdg bg))
  have hu := srecFn_unfold inert_isLargeFamStep isLargeFamStep_ty hext he Obj.zeroTy
  have hb := beta_srecFn isLargeFamBody_ty (srecFnLam_ty isLargeFamStep_ty) he Obj.zeroTy
  rw [isLargeFamBody_inst_red] at hb
  have hlam : ∀ {a : VExpr}, Tm env Γ a → Thm env Γ (.app (.app (srecFnLam isLargeFamStep) a) zero =ₒ isLargeFamT a) :=
    fun ha => srecLam_app inert_isLargeFamStep isLargeFamStep_ty ha Obj.zeroTy
  have hlam_ty := fun {a : VExpr} (ha : Tm env Γ a) => app0_fn2_ty (srecFnLam_ty isLargeFamStep_ty (Γ := Γ)) ha
  have hnl : Tm env Γ (NoLargeSortT (fst (div 7 e))) := by otype
  have hadd_l := addTy hnl (hlam_ty (by otype : Tm env Γ (snd (div 7 e))))
  have hadd_eq := add_congr hnl (hlam_ty (by otype)) hnl
    (by otype : Tm env Γ (isLargeFamT (snd (div 7 e)))) (Thm.refl hnl) (hlam (by otype))
  have h1t : Tm env Γ (eqzT (levT (div 7 e)) (lit 2)) := by otype
  have hc := disp7_congr (by otype : Tm env Γ (mod 7 e)) (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hadd_l (litTy 1)
    (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) (by otype : Tm env Γ (add (NoLargeSortT (fst (div 7 e))) (isLargeFamT (snd (div 7 e))))) (litTy 1)
    (Thm.refl (litTy 1)) (Thm.refl h1t) (Thm.refl (litTy 1)) (Thm.refl (litTy 1)) (Thm.refl (litTy 1)) hadd_eq (Thm.refl (litTy 1))
  have hst := srecStep_app_ty isLargeFamStep_ty (srecFnLam_ty isLargeFamStep_ty) he Obj.zeroTy
  exact Thm.trans (by otype) hst (by otype) hu
    (Thm.trans hst (disp7Ty (by otype) (litTy 1) h1t (litTy 1) (litTy 1) (litTy 1) hadd_l (litTy 1)) (by otype) hb hc)

private theorem okTyT_unfold {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (okTyT e =ₒ
      disp7 (mod 7 e) zero (le1T (div 7 e)) zero zero zero
        (mul (add (NoLargeSortT (fst (div 7 e))) (okTyT (snd (div 7 e))))
             (add (isLargeFamT (fst (div 7 e))) (NoLargeSortT (snd (div 7 e))))) zero) := by
  have hext : ∀ {Δ : List VExpr} {f g e γ : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ γ →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ γ', .app (.app f.lift.lift e') γ' =ₒ .app (.app g.lift.lift e') γ') →
      Thm env Δ (.app (.app (.app okTyStep f) e) γ =ₒ .app (.app (.app okTyStep g) e) γ) := by
    intro Δ f g e γ hf hg he hγ hagree
    have bf := beta_srecFn okTyBody_ty hf he hγ; rw [okTyBody_inst_red] at bf
    have bg := beta_srecFn okTyBody_ty hg he hγ; rw [okTyBody_inst_red] at bg
    have hdf : Tm env Δ (disp7 (mod 7 e) zero (le1T (div 7 e)) zero zero zero
        (mul (add (NoLargeSortT (fst (div 7 e))) (.app (.app f (snd (div 7 e))) zero))
             (add (isLargeFamT (fst (div 7 e))) (NoLargeSortT (snd (div 7 e))))) zero) :=
      disp7Ty (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy
        (mulTy (addTy (by otype) (app0_fn2_ty hf (by otype))) (by otype)) Obj.zeroTy
    have hdg : Tm env Δ (disp7 (mod 7 e) zero (le1T (div 7 e)) zero zero zero
        (mul (add (NoLargeSortT (fst (div 7 e))) (.app (.app g (snd (div 7 e))) zero))
             (add (isLargeFamT (fst (div 7 e))) (NoLargeSortT (snd (div 7 e))))) zero) :=
      disp7Ty (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy
        (mulTy (addTy (by otype) (app0_fn2_ty hg (by otype))) (by otype)) Obj.zeroTy
    have hmod_lt : Thm env Δ (mod 7 e <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
    have hmid : Thm env Δ (disp7 (mod 7 e) zero (le1T (div 7 e)) zero zero zero
          (mul (add (NoLargeSortT (fst (div 7 e))) (.app (.app f (snd (div 7 e))) zero))
               (add (isLargeFamT (fst (div 7 e))) (NoLargeSortT (snd (div 7 e))))) zero =ₒ
        disp7 (mod 7 e) zero (le1T (div 7 e)) zero zero zero
          (mul (add (NoLargeSortT (fst (div 7 e))) (.app (.app g (snd (div 7 e))) zero))
               (add (isLargeFamT (fst (div 7 e))) (NoLargeSortT (snd (div 7 e))))) zero) := by
      refine Bimodal.cases_lt_lit 7 (by otype : Tm env Δ (mod 7 e)) (EqNTy hdf hdg) hmod_lt fun t ht => ?_
      have mk5 : ∀ (t : Nat),
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (mod 7 e.lift) ∧
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (le1T (div 7 e.lift)) ∧
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (mul (add (NoLargeSortT (fst (div 7 e.lift))) (.app (.app f.lift (snd (div 7 e.lift))) zero))
               (add (isLargeFamT (fst (div 7 e.lift))) (NoLargeSortT (snd (div 7 e.lift))))) ∧
          Tm env ((mod 7 e =ₒ lit t) :: Δ) (mul (add (NoLargeSortT (fst (div 7 e.lift))) (.app (.app g.lift (snd (div 7 e.lift))) zero))
               (add (isLargeFamT (fst (div 7 e.lift))) (NoLargeSortT (snd (div 7 e.lift))))) := fun t => by
        have hf1 : env.HasType ((mod 7 e =ₒ lit t) :: Δ) f.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf.weak (B := mod 7 e =ₒ lit t)
        have hg1 : env.HasType ((mod 7 e =ₒ lit t) :: Δ) g.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hg.weak (B := mod 7 e =ₒ lit t)
        exact ⟨by otype, by otype,
               mulTy (addTy (by otype) (app0_fn2_ty hf1 (by otype))) (by otype),
               mulTy (addTy (by otype) (app0_fn2_ty hg1 (by otype))) (by otype)⟩
      match t, ht with
      | 0, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 0
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy
        exact Thm.trans hdf1 Obj.zeroTy hdg1 (disp7_0 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy htag)
          (Thm.symm hdg1 Obj.zeroTy (disp7_0 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy htag))
      | 1, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 1
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy
        exact Thm.trans hdf1 h1t hdg1 (disp7_1 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy htag)
          (Thm.symm hdg1 h1t (disp7_1 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy htag))
      | 2, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 2
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy
        exact Thm.trans hdf1 Obj.zeroTy hdg1 (disp7_2 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy htag)
          (Thm.symm hdg1 Obj.zeroTy (disp7_2 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy htag))
      | 3, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 3
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy
        exact Thm.trans hdf1 Obj.zeroTy hdg1 (disp7_3 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy htag)
          (Thm.symm hdg1 Obj.zeroTy (disp7_3 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy htag))
      | 4, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 4
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy
        exact Thm.trans hdf1 Obj.zeroTy hdg1 (disp7_4 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy htag)
          (Thm.symm hdg1 Obj.zeroTy (disp7_4 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy htag))
      | 5, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        let Δ5 := (mod 7 e =ₒ lit 5) :: Δ
        have hf1 : env.HasType Δ5 f.lift fn2Ty := by simpa only [Δ5, inert_fn2Ty.liftN, VExpr.lift] using hf.weak (B := mod 7 e =ₒ lit 5)
        have hg1 : env.HasType Δ5 g.lift fn2Ty := by simpa only [Δ5, inert_fn2Ty.liftN, VExpr.lift] using hg.weak (B := mod 7 e =ₒ lit 5)
        have he1 : Tm env Δ5 e.lift := weakNat he
        have useAg : ∀ {a : VExpr}, Tm env Δ5 a → Thm env Δ5 (a <ₒ e.lift) → Thm env Δ5 (.app (.app f.lift a) zero =ₒ .app (.app g.lift a) zero) := fun {a} ha hlt => by
          have s1 := Thm.allE (hagree.weak (A := mod 7 e =ₒ lit 5)) ha
          have s1' : Thm env Δ5 (a <ₒ e.lift →ₒ ∀ₒ γ', .app (.app f.lift.lift a.lift) γ' =ₒ .app (.app g.lift.lift a.lift) γ') := by
            simpa only [Δ5, obj_simp, inst_lift_succ, liftN_lift_succ, inst_lift] using s1
          simpa only [Δ5, obj_simp, inst_lift] using Thm.allE (s1'.mp hlt) Obj.zeroTy
        have hlt_x := tag7_sub_lt (env := env) (by decide) (by decide) he1 htag
        have h2 := useAg (by otype : Tm env Δ5 (snd (div 7 e.lift))) (lt_of_le_of_lt (by otype) (by otype) he1 (Obj.snd_le (by otype)) hlt_x)
        have hnl : Tm env Δ5 (NoLargeSortT (fst (div 7 e.lift))) := by otype
        have hrf : Tm env Δ5 (add (isLargeFamT (fst (div 7 e.lift))) (NoLargeSortT (snd (div 7 e.lift)))) := by otype
        have hba := add_congr hnl (app0_fn2_ty hf1 (by otype)) hnl (app0_fn2_ty hg1 (by otype)) (Thm.refl hnl) h2
        have hbr := mul_congr (addTy hnl (app0_fn2_ty hf1 (by otype))) hrf (addTy hnl (app0_fn2_ty hg1 (by otype))) hrf hba (Thm.refl hrf)
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 5
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy
        exact Thm.trans hdf1 hf5 hdg1 (disp7_5 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy htag)
          (Thm.trans hf5 hg5 hdg1 hbr (Thm.symm hdg1 hg5 (disp7_5 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy htag)))
      | 6, _ =>
        refine Thm.introH (by otype) fun htag => ?_; onorm_c at htag ⊢
        obtain ⟨hm1, h1t, hf5, hg5⟩ := mk5 6
        have hdf1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy
        have hdg1 := disp7Ty hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy
        exact Thm.trans hdf1 Obj.zeroTy hdg1 (disp7_6 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hf5 Obj.zeroTy htag)
          (Thm.symm hdg1 Obj.zeroTy (disp7_6 hm1 Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hg5 Obj.zeroTy htag))
    exact Thm.trans (srecStep_app_ty okTyStep_ty hf he hγ) hdf (srecStep_app_ty okTyStep_ty hg he hγ) bf
      (Thm.trans hdf hdg (srecStep_app_ty okTyStep_ty hg he hγ) hmid (Thm.symm (srecStep_app_ty okTyStep_ty hg he hγ) hdg bg))
  have hu := srecFn_unfold inert_okTyStep okTyStep_ty hext he Obj.zeroTy
  have hb := beta_srecFn okTyBody_ty (srecFnLam_ty okTyStep_ty) he Obj.zeroTy
  rw [okTyBody_inst_red] at hb
  have hlam : ∀ {a : VExpr}, Tm env Γ a → Thm env Γ (.app (.app (srecFnLam okTyStep) a) zero =ₒ okTyT a) :=
    fun ha => srecLam_app inert_okTyStep okTyStep_ty ha Obj.zeroTy
  have hlam_ty := fun {a : VExpr} (ha : Tm env Γ a) => app0_fn2_ty (srecFnLam_ty okTyStep_ty (Γ := Γ)) ha
  have hnl : Tm env Γ (NoLargeSortT (fst (div 7 e))) := by otype
  have hrf : Tm env Γ (add (isLargeFamT (fst (div 7 e))) (NoLargeSortT (snd (div 7 e)))) := by otype
  have hadd_l := mulTy (addTy hnl (hlam_ty (by otype : Tm env Γ (snd (div 7 e))))) hrf
  have hadd_eq := mul_congr (addTy hnl (hlam_ty (by otype))) hrf
    (by otype : Tm env Γ (add (NoLargeSortT (fst (div 7 e))) (okTyT (snd (div 7 e))))) hrf
    (add_congr hnl (hlam_ty (by otype)) hnl (by otype : Tm env Γ (okTyT (snd (div 7 e)))) (Thm.refl hnl) (hlam (by otype)))
    (Thm.refl hrf)
  have h1t : Tm env Γ (le1T (div 7 e)) := by otype
  have hc := disp7_congr (by otype : Tm env Γ (mod 7 e)) Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hadd_l Obj.zeroTy
    Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy
    (by otype : Tm env Γ (mul (add (NoLargeSortT (fst (div 7 e))) (okTyT (snd (div 7 e)))) (add (isLargeFamT (fst (div 7 e))) (NoLargeSortT (snd (div 7 e)))))) Obj.zeroTy
    (Thm.refl Obj.zeroTy) (Thm.refl h1t) (Thm.refl Obj.zeroTy) (Thm.refl Obj.zeroTy) (Thm.refl Obj.zeroTy) hadd_eq (Thm.refl Obj.zeroTy)
  have hst := srecStep_app_ty okTyStep_ty (srecFnLam_ty okTyStep_ty) he Obj.zeroTy
  exact Thm.trans (by otype) hst (by otype) hu
    (Thm.trans hst (disp7Ty (by otype) Obj.zeroTy h1t Obj.zeroTy Obj.zeroTy Obj.zeroTy hadd_l Obj.zeroTy) (by otype) hb hc)

-- Tag equations for `NoLargeSortT`, `isLargeFamT`, `okTyT`:
theorem NoLargeSortT_bvar {i : VExpr} (hi : Tm env Γ i) : Thm env Γ (NoLargeSortT (bvarE i) =ₒ zero) := by
  have hm := mod_tag (k := 7) (by decide) hi (litTy 0) (lit_lt (by decide))
  unfold bvarE; exact Thm.trans (by otype) (by otype) Obj.zeroTy (NoLargeSortT_unfold (by otype)) (disp7_0 (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype) Obj.zeroTy hm)

theorem NoLargeSortT_bvar_mul {i : VExpr} (hi : Tm env Γ i) : Thm env Γ (NoLargeSortT (mul (lit 7) i) =ₒ zero) := by
  have h := NoLargeSortT_bvar hi; unfold bvarE tagT at h; rw [lit_zero] at h; orw_ [add_zero] at h; exact h

theorem NoLargeSortT_sort {l : VExpr} (hl : Tm env Γ l) :
    Thm env Γ (NoLargeSortT (sortE l) =ₒ eqzT (levT l) (lit 1)) := by
  have hm := mod_tag (k := 7) (by decide) hl (litTy 1) (lit_lt (by decide))
  have hd := div_tag (k := 7) (by decide) hl (litTy 1) (lit_lt (by decide))
  unfold sortE; orw_ [NoLargeSortT_unfold (by otype), disp7_1 (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype) Obj.zeroTy hm, hd]

theorem NoLargeSortT_const_p {p : VExpr} (hp : Tm env Γ p) :
    Thm env Γ (NoLargeSortT (tagT 7 2 p) =ₒ zero) := by
  have hm := mod_tag (k := 7) (by decide) hp (litTy 2) (lit_lt (by decide))
  exact Thm.trans (by otype) (by otype) Obj.zeroTy (NoLargeSortT_unfold (by otype)) (disp7_2 (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype) Obj.zeroTy hm)

theorem NoLargeSortT_const {c ls : VExpr} (hc : Tm env Γ c) (hls : Tm env Γ ls) :
    Thm env Γ (NoLargeSortT (constE c ls) =ₒ zero) := NoLargeSortT_const_p (by otype)

theorem NoLargeSortT_app {f a : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) :
    Thm env Γ (NoLargeSortT (appE f a) =ₒ zero) := by
  have hm := mod_tag (k := 7) (by decide) (by otype : Tm env Γ (pair f a)) (litTy 3) (lit_lt (by decide))
  unfold appE; exact Thm.trans (by otype) (by otype) Obj.zeroTy (NoLargeSortT_unfold (by otype)) (disp7_3 (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype) Obj.zeroTy hm)

theorem NoLargeSortT_lam {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) :
    Thm env Γ (NoLargeSortT (lamE D b) =ₒ zero) := by
  have hm := mod_tag (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide))
  unfold lamE; exact Thm.trans (by otype) (by otype) Obj.zeroTy (NoLargeSortT_unfold (by otype)) (disp7_4 (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype) Obj.zeroTy hm)

theorem NoLargeSortT_pi {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) :
    Thm env Γ (NoLargeSortT (piE D B) =ₒ add (NoLargeSortT D) (NoLargeSortT B)) := by
  have hm := mod_tag (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  have hd := div_tag (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  unfold piE; orw_ [NoLargeSortT_unfold (by otype), disp7_5 (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype) Obj.zeroTy hm, hd, fst_pair hD hB, snd_pair hD hB]

theorem NoLargeSortT_proj {s i e : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) :
    Thm env Γ (NoLargeSortT (projE s i e) =ₒ zero) := by
  have hm := mod_tag (k := 7) (by decide) (by otype : Tm env Γ (pair s (pair i e))) (litTy 6) (lit_lt (by decide))
  unfold projE; exact Thm.trans (by otype) (by otype) Obj.zeroTy (NoLargeSortT_unfold (by otype)) (disp7_6 (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype) Obj.zeroTy hm)

theorem isLargeFamT_bvar_mul {i : VExpr} (hi : Tm env Γ i) :
    Thm env Γ (isLargeFamT (mul (lit 7) i) =ₒ lit 1) := by
  have hm := mod_tag (k := 7) (by decide) hi (litTy 0) (lit_lt (by decide))
  unfold tagT at hm; rw [lit_zero] at hm; orw_ [add_zero] at hm
  exact Thm.trans (by otype) (by otype) (litTy 1) (isLargeFamT_unfold (by otype)) (disp7_0 (by otype) (litTy 1) (by otype) (litTy 1) (litTy 1) (litTy 1) (by otype) (litTy 1) hm)

theorem isLargeFamT_sort {l : VExpr} (hl : Tm env Γ l) :
    Thm env Γ (isLargeFamT (sortE l) =ₒ eqzT (levT l) (lit 2)) := by
  have hm := mod_tag (k := 7) (by decide) hl (litTy 1) (lit_lt (by decide))
  have hd := div_tag (k := 7) (by decide) hl (litTy 1) (lit_lt (by decide))
  unfold sortE; orw_ [isLargeFamT_unfold (by otype), disp7_1 (by otype) (litTy 1) (by otype) (litTy 1) (litTy 1) (litTy 1) (by otype) (litTy 1) hm, hd]

theorem isLargeFamT_const_p {p : VExpr} (hp : Tm env Γ p) :
    Thm env Γ (isLargeFamT (tagT 7 2 p) =ₒ lit 1) := by
  have hm := mod_tag (k := 7) (by decide) hp (litTy 2) (lit_lt (by decide))
  exact Thm.trans (by otype) (by otype) (litTy 1) (isLargeFamT_unfold (by otype)) (disp7_2 (by otype) (litTy 1) (by otype) (litTy 1) (litTy 1) (litTy 1) (by otype) (litTy 1) hm)

theorem isLargeFamT_app {f a : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) :
    Thm env Γ (isLargeFamT (appE f a) =ₒ lit 1) := by
  have hm := mod_tag (k := 7) (by decide) (by otype : Tm env Γ (pair f a)) (litTy 3) (lit_lt (by decide))
  unfold appE; exact Thm.trans (by otype) (by otype) (litTy 1) (isLargeFamT_unfold (by otype)) (disp7_3 (by otype) (litTy 1) (by otype) (litTy 1) (litTy 1) (litTy 1) (by otype) (litTy 1) hm)

theorem isLargeFamT_lam {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) :
    Thm env Γ (isLargeFamT (lamE D b) =ₒ lit 1) := by
  have hm := mod_tag (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide))
  unfold lamE; exact Thm.trans (by otype) (by otype) (litTy 1) (isLargeFamT_unfold (by otype)) (disp7_4 (by otype) (litTy 1) (by otype) (litTy 1) (litTy 1) (litTy 1) (by otype) (litTy 1) hm)

theorem isLargeFamT_pi {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) :
    Thm env Γ (isLargeFamT (piE D B) =ₒ add (NoLargeSortT D) (isLargeFamT B)) := by
  have hm := mod_tag (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  have hd := div_tag (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  unfold piE; orw_ [isLargeFamT_unfold (by otype), disp7_5 (by otype) (litTy 1) (by otype) (litTy 1) (litTy 1) (litTy 1) (by otype) (litTy 1) hm, hd, fst_pair hD hB, snd_pair hD hB]

theorem isLargeFamT_proj {s i e : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) :
    Thm env Γ (isLargeFamT (projE s i e) =ₒ lit 1) := by
  have hm := mod_tag (k := 7) (by decide) (by otype : Tm env Γ (pair s (pair i e))) (litTy 6) (lit_lt (by decide))
  unfold projE; exact Thm.trans (by otype) (by otype) (litTy 1) (isLargeFamT_unfold (by otype)) (disp7_6 (by otype) (litTy 1) (by otype) (litTy 1) (litTy 1) (litTy 1) (by otype) (litTy 1) hm)

theorem okTyT_bvar {i : VExpr} (hi : Tm env Γ i) : Thm env Γ (okTyT (bvarE i) =ₒ zero) := by
  have hm := mod_tag (k := 7) (by decide) hi (litTy 0) (lit_lt (by decide))
  unfold bvarE; exact Thm.trans (by otype) (by otype) Obj.zeroTy (okTyT_unfold (by otype)) (disp7_0 (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype) Obj.zeroTy hm)

theorem okTyT_bvar_mul {i : VExpr} (hi : Tm env Γ i) : Thm env Γ (okTyT (mul (lit 7) i) =ₒ zero) := by
  have h := okTyT_bvar hi; unfold bvarE tagT at h; rw [lit_zero] at h; orw_ [add_zero] at h; exact h

theorem okTyT_sort {l : VExpr} (hl : Tm env Γ l) : Thm env Γ (okTyT (sortE l) =ₒ le1T l) := by
  have hm := mod_tag (k := 7) (by decide) hl (litTy 1) (lit_lt (by decide))
  have hd := div_tag (k := 7) (by decide) hl (litTy 1) (lit_lt (by decide))
  unfold sortE; orw_ [okTyT_unfold (by otype), disp7_1 (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype) Obj.zeroTy hm, hd]

theorem okTyT_const_p {p : VExpr} (hp : Tm env Γ p) :
    Thm env Γ (okTyT (tagT 7 2 p) =ₒ zero) := by
  have hm := mod_tag (k := 7) (by decide) hp (litTy 2) (lit_lt (by decide))
  exact Thm.trans (by otype) (by otype) Obj.zeroTy (okTyT_unfold (by otype)) (disp7_2 (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype) Obj.zeroTy hm)

theorem okTyT_const {c ls : VExpr} (hc : Tm env Γ c) (hls : Tm env Γ ls) :
    Thm env Γ (okTyT (constE c ls) =ₒ zero) := okTyT_const_p (by otype)

theorem okTyT_app {f a : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) :
    Thm env Γ (okTyT (appE f a) =ₒ zero) := by
  have hm := mod_tag (k := 7) (by decide) (by otype : Tm env Γ (pair f a)) (litTy 3) (lit_lt (by decide))
  unfold appE; exact Thm.trans (by otype) (by otype) Obj.zeroTy (okTyT_unfold (by otype)) (disp7_3 (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype) Obj.zeroTy hm)

theorem okTyT_lam {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) :
    Thm env Γ (okTyT (lamE D b) =ₒ zero) := by
  have hm := mod_tag (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide))
  unfold lamE; exact Thm.trans (by otype) (by otype) Obj.zeroTy (okTyT_unfold (by otype)) (disp7_4 (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype) Obj.zeroTy hm)

theorem okTyT_pi {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) :
    Thm env Γ (okTyT (piE D B) =ₒ mul (add (NoLargeSortT D) (okTyT B)) (add (isLargeFamT D) (NoLargeSortT B))) := by
  have hm := mod_tag (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  have hd := div_tag (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide))
  unfold piE; orw_ [okTyT_unfold (by otype), disp7_5 (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype) Obj.zeroTy hm, hd, fst_pair hD hB, snd_pair hD hB]

theorem okTyT_proj {s i e : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) :
    Thm env Γ (okTyT (projE s i e) =ₒ zero) := by
  have hm := mod_tag (k := 7) (by decide) (by otype : Tm env Γ (pair s (pair i e))) (litTy 6) (lit_lt (by decide))
  unfold projE; exact Thm.trans (by otype) (by otype) Obj.zeroTy (okTyT_unfold (by otype)) (disp7_6 (by otype) Obj.zeroTy (by otype) Obj.zeroTy Obj.zeroTy Obj.zeroTy (by otype) Obj.zeroTy hm)

attribute [local irreducible] NoLargeSortT isLargeFamT okTyT

/-- `NoLargeSortT e = 0` implies `isLargeT e γ = 0` for every `γ`. -/
theorem isLargeT_zero_of_NoLargeSortT_c :
    Thm env [] (∀ₒ e, ∀ₒ γ, NoLargeSortT e =ₒ zero →ₒ isLargeT e γ =ₒ zero) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ γ, NoLargeSortT (.bvar 1) =ₒ zero →ₒ isLargeT (.bvar 1) γ =ₒ zero)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c _h0; exact isLargeT_bvar_mul (by otype) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c h0
    ohave hs : (NoLargeSortT (add (mul (lit 7) (.bvar 2)) (lit 1)) =ₒ eqzT (levT (.bvar 2)) (lit 1)) := NoLargeSortT_sort (by otype)
    orw_ [hs] at h0
    have hlv1 := eq_of_eqzT_eq_zero (by otype) (litTy 1) h0
    ohave hl : (isLargeT (add (mul (lit 7) (.bvar 2)) (lit 1)) (.bvar 1) =ₒ ifzT (sub (levT (.bvar 2)) (lit 1)) zero (lit 1)) :=
      isLargeT_sort (by otype) (by otype)
    orw_ [hl, hlv1, lit_sub 1 1, ifzT_zero]
  · onorm_c; ointro_c; ointro_c; ointro_c _h0
    ohave hc : (isLargeT (add (mul (lit 7) (pair (fst (.bvar 2)) (snd (.bvar 2)))) (lit 2)) (.bvar 1) =ₒ zero) :=
      isLargeT_const (by otype) (by otype) (by otype)
    orw_ [Obj.pair_fst_snd (by otype : Tm env _ (.bvar 2))] at hc; exact hc
  · onorm_c; ointro_c; ointro_c; ointro_c _ihf; ointro_c _iha; ointro_c; ointro_c _h0
    exact isLargeT_app (by otype) (by otype) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ihD; ointro_c _ihb; ointro_c; ointro_c _h0
    exact isLargeT_lam (by otype) (by otype) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c h0
    olift_c ihD; olift_c ihB
    ohave hp : (NoLargeSortT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 5)) =ₒ add (NoLargeSortT (.bvar 5)) (NoLargeSortT (.bvar 4))) :=
      NoLargeSortT_pi (by otype) (by otype)
    orw_ [hp] at h0
    obtain ⟨hD0, hB0⟩ := add_eq_zero_iff_both (by otype) (by otype) h0
    have sD := Thm.allE ihD (by otype : Tm env _ (.bvar 1)); onorm_c at sD
    have rD := sD.mp hD0
    have sB := Thm.allE ihB (by otype : Tm env _ (S (pair (sub (flevelT (.bvar 5) (.bvar 1)) (lit 1)) (.bvar 1)))); onorm_c at sB
    have rB := sB.mp hB0
    ohave hip : (isLargeT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 5)) (.bvar 1) =ₒ
        ifzT (sub (flevelT (.bvar 4) (S (pair (sub (flevelT (.bvar 5) (.bvar 1)) (lit 1)) (.bvar 1)))) (lit 1))
          zero
          (ifzT (isLargeT (.bvar 5) (.bvar 1))
            (isLargeT (.bvar 4) (S (pair (sub (flevelT (.bvar 5) (.bvar 1)) (lit 1)) (.bvar 1)))) (lit 1))) :=
      isLargeT_pi (by otype) (by otype) (by otype)
    orw_ [hip, rD, ifzT_zero, rB]
    refine cases_zero_succ (by otype : Tm env _ (sub (flevelT (.bvar 4) (S (pair (sub (flevelT (.bvar 5) (.bvar 1)) (lit 1)) (.bvar 1)))) (lit 1))) (by otype) ?_ ?_
    · ointro_c hz; orw_ [hz, ifzT_zero]
    · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ihe; ointro_c; ointro_c _h0
    exact isLargeT_proj (by otype) (by otype) (by otype) (by otype)

theorem isLargeT_zero_of_NoLargeSortT {e γ : VExpr} (he : Tm env Γ e) (hγ : Tm env Γ γ)
    (h0 : Thm env Γ (NoLargeSortT e =ₒ zero)) : Thm env Γ (isLargeT e γ =ₒ zero) := by
  have s := Thm.allE (Thm.allE (isLargeT_zero_of_NoLargeSortT_c (env := env)).weak0 he) hγ
  onorm_c at s; exact s.mp h0

/-- `NoLargeSortT` is invariant under `liftT`. -/
theorem NoLargeSortT_liftT_c :
    Thm env [] (∀ₒ e, ∀ₒ m, ∀ₒ k, NoLargeSortT (liftT m e k) =ₒ NoLargeSortT e) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ m, ∀ₒ k, NoLargeSortT (liftT m (.bvar 2) k) =ₒ NoLargeSortT (.bvar 2))
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 0)))
      (fun hl => by onorm_c at hl ⊢; orw_ [liftT_bvar_lt (by otype) (by otype) (by otype) hl])
      (fun hg => by onorm_c at hg ⊢; orw_ [liftT_bvar_ge (by otype) (by otype) (by otype) hg, NoLargeSortT_bvar_mul, NoLargeSortT_bvar_mul])
  · onorm_c; ointro_c; ointro_c; ointro_c; orw_ [liftT_sort]
  · onorm_c; ointro_c; ointro_c; ointro_c; orw_ [liftT_const]
  · onorm_c; ointro_c; ointro_c; ointro_c _ihf; ointro_c _iha; ointro_c; ointro_c
    ohave h1 : (NoLargeSortT (add (mul (lit 7) (pair (liftT (.bvar 1) (.bvar 5) (.bvar 0)) (liftT (.bvar 1) (.bvar 4) (.bvar 0)))) (lit 3)) =ₒ zero) :=
      NoLargeSortT_app (by otype) (by otype)
    ohave h2 : (NoLargeSortT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 3)) =ₒ zero) :=
      NoLargeSortT_app (by otype) (by otype)
    orw_ [liftT_app, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c _ihD; ointro_c _ihb; ointro_c; ointro_c
    ohave h1 : (NoLargeSortT (add (mul (lit 7) (pair (liftT (.bvar 1) (.bvar 5) (.bvar 0)) (liftT (.bvar 1) (.bvar 4) (S (.bvar 0))))) (lit 4)) =ₒ zero) :=
      NoLargeSortT_lam (by otype) (by otype)
    ohave h2 : (NoLargeSortT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 4)) =ₒ zero) :=
      NoLargeSortT_lam (by otype) (by otype)
    orw_ [liftT_lam, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c
    olift_c ihD; olift_c ihB
    have sD := Thm.allE (Thm.allE ihD (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0)); onorm_c at sD
    have sB := Thm.allE (Thm.allE ihB (by otype : Tm env _ (.bvar 1))) (STy (by otype : Tm env _ (.bvar 0))); onorm_c at sB
    ohave h1 : (NoLargeSortT (add (mul (lit 7) (pair (liftT (.bvar 1) (.bvar 5) (.bvar 0)) (liftT (.bvar 1) (.bvar 4) (S (.bvar 0))))) (lit 5)) =ₒ
        add (NoLargeSortT (liftT (.bvar 1) (.bvar 5) (.bvar 0))) (NoLargeSortT (liftT (.bvar 1) (.bvar 4) (S (.bvar 0))))) :=
      NoLargeSortT_pi (by otype) (by otype)
    ohave h2 : (NoLargeSortT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 5)) =ₒ add (NoLargeSortT (.bvar 5)) (NoLargeSortT (.bvar 4))) :=
      NoLargeSortT_pi (by otype) (by otype)
    orw_ [liftT_forallE, h1, h2, sD, sB]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ihe; ointro_c; ointro_c
    ohave h1 : (NoLargeSortT (add (mul (lit 7) (pair (.bvar 5) (pair (.bvar 4) (liftT (.bvar 1) (.bvar 3) (.bvar 0))))) (lit 6)) =ₒ zero) :=
      NoLargeSortT_proj (by otype) (by otype) (by otype)
    ohave h2 : (NoLargeSortT (add (mul (lit 7) (pair (.bvar 5) (pair (.bvar 4) (.bvar 3)))) (lit 6)) =ₒ zero) :=
      NoLargeSortT_proj (by otype) (by otype) (by otype)
    orw_ [liftT_proj, h1, h2]

theorem NoLargeSortT_liftT {m e k : VExpr} (hm : Tm env Γ m) (he : Tm env Γ e) (hk : Tm env Γ k) :
    Thm env Γ (NoLargeSortT (liftT m e k) =ₒ NoLargeSortT e) := by
  have s := Thm.allE (Thm.allE (Thm.allE (NoLargeSortT_liftT_c (env := env)).weak0 he) hm) hk
  onorm_c at s; exact s

/-- `NoLargeSortT` is preserved by `instT`. -/
theorem NoLargeSortT_instT_c :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ k, NoLargeSortT e =ₒ zero →ₒ NoLargeSortT a =ₒ zero →ₒ NoLargeSortT (instT e a k) =ₒ zero) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ a, ∀ₒ k, NoLargeSortT (.bvar 2) =ₒ zero →ₒ NoLargeSortT a =ₒ zero →ₒ NoLargeSortT (instT (.bvar 2) a k) =ₒ zero)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _he0; ointro_c ha0
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 2)))
      (fun hl => by onorm_c at hl ⊢; orw_ [instT_bvar_lt (by otype) (by otype) (by otype) hl, NoLargeSortT_bvar_mul])
      (fun hg => by
        olift_c ha0; onorm_c at hg ⊢
        refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (by otype) hg)
          (fun he => by
            olift_c ha0; onorm_c at he ⊢
            orw_ [← he, instT_bvar_eq, NoLargeSortT_liftT, ha0])
          (fun hgt => by onorm_c at hgt ⊢; orw_ [instT_bvar_gt (by otype) (by otype) (by otype) hgt, NoLargeSortT_bvar_mul]))
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c he0; ointro_c _ha0; olift_c he0
    orw_ [instT_sort, he0]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c he0; ointro_c _ha0; olift_c he0
    orw_ [instT_const, he0]
  · onorm_c; ointro_c; ointro_c; ointro_c _ihf; ointro_c _iha; ointro_c; ointro_c; ointro_c _he0; ointro_c _ha0
    ohave h1 : (NoLargeSortT (add (mul (lit 7) (pair (instT (.bvar 7) (.bvar 3) (.bvar 2)) (instT (.bvar 6) (.bvar 3) (.bvar 2)))) (lit 3)) =ₒ zero) :=
      NoLargeSortT_app (by otype) (by otype)
    orw_ [instT_app, h1]
  · onorm_c; ointro_c; ointro_c; ointro_c _ihD; ointro_c _ihb; ointro_c; ointro_c; ointro_c _he0; ointro_c _ha0
    ohave h1 : (NoLargeSortT (add (mul (lit 7) (pair (instT (.bvar 7) (.bvar 3) (.bvar 2)) (instT (.bvar 6) (.bvar 3) (S (.bvar 2))))) (lit 4)) =ₒ zero) :=
      NoLargeSortT_lam (by otype) (by otype)
    orw_ [instT_lam, h1]
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c he0; ointro_c ha0
    olift_c ihD; olift_c ihB; olift_c he0
    ohave hp : (NoLargeSortT (add (mul (lit 7) (pair (.bvar 7) (.bvar 6))) (lit 5)) =ₒ add (NoLargeSortT (.bvar 7)) (NoLargeSortT (.bvar 6))) :=
      NoLargeSortT_pi (by otype) (by otype)
    orw_ [hp] at he0
    obtain ⟨hD0, hB0⟩ := add_eq_zero_iff_both (by otype) (by otype) he0
    have sD := Thm.allE (Thm.allE ihD (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2)); onorm_c at sD
    have sB := Thm.allE (Thm.allE ihB (by otype : Tm env _ (.bvar 3))) (STy (by otype : Tm env _ (.bvar 2))); onorm_c at sB
    ohave h1 : (NoLargeSortT (add (mul (lit 7) (pair (instT (.bvar 7) (.bvar 3) (.bvar 2)) (instT (.bvar 6) (.bvar 3) (S (.bvar 2))))) (lit 5)) =ₒ
        add (NoLargeSortT (instT (.bvar 7) (.bvar 3) (.bvar 2))) (NoLargeSortT (instT (.bvar 6) (.bvar 3) (S (.bvar 2))))) :=
      NoLargeSortT_pi (by otype) (by otype)
    orw_ [instT_forallE, h1, (sD.mp hD0).mp ha0, (sB.mp hB0).mp ha0, add_zero]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ihe; ointro_c; ointro_c; ointro_c _he0; ointro_c _ha0
    ohave h1 : (NoLargeSortT (add (mul (lit 7) (pair (.bvar 7) (pair (.bvar 6) (instT (.bvar 5) (.bvar 3) (.bvar 2))))) (lit 6)) =ₒ zero) :=
      NoLargeSortT_proj (by otype) (by otype) (by otype)
    orw_ [instT_proj, h1]

theorem NoLargeSortT_instT {e a k : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a) (hk : Tm env Γ k)
    (he0 : Thm env Γ (NoLargeSortT e =ₒ zero)) (ha0 : Thm env Γ (NoLargeSortT a =ₒ zero)) :
    Thm env Γ (NoLargeSortT (instT e a k) =ₒ zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (NoLargeSortT_instT_c (env := env)).weak0 he) ha) hk
  onorm_c at s; exact (s.mp he0).mp ha0

/-- Every `isLargeFamT e = 0` expression has `flevelT e γ = lit 3` for ALL `γ`. -/
theorem isLargeFamT_flevel_three_c :
    Thm env [] (∀ₒ e, ∀ₒ γ, isLargeFamT e =ₒ zero →ₒ flevelT e γ =ₒ lit 3) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ γ, isLargeFamT (.bvar 1) =ₒ zero →ₒ flevelT (.bvar 1) γ =ₒ lit 3)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c h0
    orw_ [isLargeFamT_bvar_mul (by otype)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c h0
    ohave hs : (isLargeFamT (add (mul (lit 7) (.bvar 2)) (lit 1)) =ₒ eqzT (levT (.bvar 2)) (lit 2)) :=
      isLargeFamT_sort (by otype)
    orw_ [hs] at h0
    have hlv2 := eq_of_eqzT_eq_zero (by otype) (litTy 2) h0
    orw_ [flevelT_sort (by otype) (by otype), hlv2, lit_sub 2 1, add_lit 1 2]
  · onorm_c; ointro_c; ointro_c; ointro_c h0
    orw_ [isLargeFamT_const_p (by otype)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ihf; ointro_c _iha; ointro_c; ointro_c h0
    ohave ha : (isLargeFamT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 3)) =ₒ lit 1) := isLargeFamT_app (by otype) (by otype)
    orw_ [ha] at h0; exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ihD; ointro_c _ihb; ointro_c; ointro_c h0
    ohave hl : (isLargeFamT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 4)) =ₒ lit 1) := isLargeFamT_lam (by otype) (by otype)
    orw_ [hl] at h0; exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ihD; ointro_c ihB; ointro_c; ointro_c h0
    olift_c ihB
    ohave hp : (isLargeFamT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 5)) =ₒ add (NoLargeSortT (.bvar 5)) (isLargeFamT (.bvar 4))) :=
      isLargeFamT_pi (by otype) (by otype)
    orw_ [hp] at h0
    obtain ⟨_, hB0⟩ := add_eq_zero_iff_both (by otype) (by otype) h0
    have sB := Thm.allE ihB (by otype : Tm env _ (S (pair (sub (flevelT (.bvar 5) (.bvar 1)) (lit 1)) (.bvar 1)))); onorm_c at sB
    orw_ [flevelT_forallE (by otype) (by otype) (by otype), sB.mp hB0]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ihe; ointro_c; ointro_c h0
    ohave hp : (isLargeFamT (add (mul (lit 7) (pair (.bvar 5) (pair (.bvar 4) (.bvar 3)))) (lit 6)) =ₒ lit 1) :=
      isLargeFamT_proj (by otype) (by otype) (by otype)
    orw_ [hp] at h0; exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)

theorem isLargeFamT_flevel_three {e γ : VExpr} (he : Tm env Γ e) (hγ : Tm env Γ γ)
    (h0 : Thm env Γ (isLargeFamT e =ₒ zero)) : Thm env Γ (flevelT e γ =ₒ lit 3) := by
  have s := Thm.allE (Thm.allE (isLargeFamT_flevel_three_c (env := env)).weak0 he) hγ
  onorm_c at s; exact s.mp h0

/-- `isLargeFamT` is invariant under `liftT`. -/
theorem isLargeFamT_liftT_c :
    Thm env [] (∀ₒ e, ∀ₒ m, ∀ₒ k, isLargeFamT (liftT m e k) =ₒ isLargeFamT e) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ m, ∀ₒ k, isLargeFamT (liftT m (.bvar 2) k) =ₒ isLargeFamT (.bvar 2))
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 0)))
      (fun hl => by onorm_c at hl ⊢; orw_ [liftT_bvar_lt (by otype) (by otype) (by otype) hl])
      (fun hg => by onorm_c at hg ⊢; orw_ [liftT_bvar_ge (by otype) (by otype) (by otype) hg, isLargeFamT_bvar_mul, isLargeFamT_bvar_mul])
  · onorm_c; ointro_c; ointro_c; ointro_c; orw_ [liftT_sort]
  · onorm_c; ointro_c; ointro_c; ointro_c; orw_ [liftT_const]
  · onorm_c; ointro_c; ointro_c; ointro_c _ihf; ointro_c _iha; ointro_c; ointro_c
    ohave h1 : (isLargeFamT (add (mul (lit 7) (pair (liftT (.bvar 1) (.bvar 5) (.bvar 0)) (liftT (.bvar 1) (.bvar 4) (.bvar 0)))) (lit 3)) =ₒ lit 1) :=
      isLargeFamT_app (by otype) (by otype)
    ohave h2 : (isLargeFamT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 3)) =ₒ lit 1) :=
      isLargeFamT_app (by otype) (by otype)
    orw_ [liftT_app, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c _ihD; ointro_c _ihb; ointro_c; ointro_c
    ohave h1 : (isLargeFamT (add (mul (lit 7) (pair (liftT (.bvar 1) (.bvar 5) (.bvar 0)) (liftT (.bvar 1) (.bvar 4) (S (.bvar 0))))) (lit 4)) =ₒ lit 1) :=
      isLargeFamT_lam (by otype) (by otype)
    ohave h2 : (isLargeFamT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 4)) =ₒ lit 1) :=
      isLargeFamT_lam (by otype) (by otype)
    orw_ [liftT_lam, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c _ihD; ointro_c ihB; ointro_c; ointro_c
    olift_c ihB
    have sB := Thm.allE (Thm.allE ihB (by otype : Tm env _ (.bvar 1))) (STy (by otype : Tm env _ (.bvar 0))); onorm_c at sB
    ohave h1 : (isLargeFamT (add (mul (lit 7) (pair (liftT (.bvar 1) (.bvar 5) (.bvar 0)) (liftT (.bvar 1) (.bvar 4) (S (.bvar 0))))) (lit 5)) =ₒ
        add (NoLargeSortT (liftT (.bvar 1) (.bvar 5) (.bvar 0))) (isLargeFamT (liftT (.bvar 1) (.bvar 4) (S (.bvar 0))))) :=
      isLargeFamT_pi (by otype) (by otype)
    ohave h2 : (isLargeFamT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 5)) =ₒ add (NoLargeSortT (.bvar 5)) (isLargeFamT (.bvar 4))) :=
      isLargeFamT_pi (by otype) (by otype)
    orw_ [liftT_forallE, h1, h2, NoLargeSortT_liftT, sB]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ihe; ointro_c; ointro_c
    ohave h1 : (isLargeFamT (add (mul (lit 7) (pair (.bvar 5) (pair (.bvar 4) (liftT (.bvar 1) (.bvar 3) (.bvar 0))))) (lit 6)) =ₒ lit 1) :=
      isLargeFamT_proj (by otype) (by otype) (by otype)
    ohave h2 : (isLargeFamT (add (mul (lit 7) (pair (.bvar 5) (pair (.bvar 4) (.bvar 3)))) (lit 6)) =ₒ lit 1) :=
      isLargeFamT_proj (by otype) (by otype) (by otype)
    orw_ [liftT_proj, h1, h2]

theorem isLargeFamT_liftT {m e k : VExpr} (hm : Tm env Γ m) (he : Tm env Γ e) (hk : Tm env Γ k) :
    Thm env Γ (isLargeFamT (liftT m e k) =ₒ isLargeFamT e) := by
  have s := Thm.allE (Thm.allE (Thm.allE (isLargeFamT_liftT_c (env := env)).weak0 he) hm) hk
  onorm_c at s; exact s

/-- `isLargeFamT e = 0` is preserved by `instT e a k` when `NoLargeSortT a = 0`. -/
theorem isLargeFamT_instT_c :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ k, isLargeFamT e =ₒ zero →ₒ NoLargeSortT a =ₒ zero →ₒ isLargeFamT (instT e a k) =ₒ zero) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ a, ∀ₒ k, isLargeFamT (.bvar 2) =ₒ zero →ₒ NoLargeSortT a =ₒ zero →ₒ isLargeFamT (instT (.bvar 2) a k) =ₒ zero)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h0; ointro_c _ha0; olift_c h0
    orw_ [isLargeFamT_bvar_mul (by otype)] at h0
    exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h0; ointro_c _ha0; olift_c h0; orw_ [instT_sort, h0]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h0; ointro_c _ha0; olift_c h0; orw_ [instT_const, h0]
  · onorm_c; ointro_c; ointro_c; ointro_c _ihf; ointro_c _iha; ointro_c; ointro_c; ointro_c h0; ointro_c _ha0; olift_c h0
    ohave ha : (isLargeFamT (add (mul (lit 7) (pair (.bvar 7) (.bvar 6))) (lit 3)) =ₒ lit 1) := isLargeFamT_app (by otype) (by otype)
    orw_ [ha] at h0; exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ihD; ointro_c _ihb; ointro_c; ointro_c; ointro_c h0; ointro_c _ha0; olift_c h0
    ohave hl : (isLargeFamT (add (mul (lit 7) (pair (.bvar 7) (.bvar 6))) (lit 4)) =ₒ lit 1) := isLargeFamT_lam (by otype) (by otype)
    orw_ [hl] at h0; exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c h0; ointro_c ha0
    olift_c ihB; olift_c h0
    ohave hp : (isLargeFamT (add (mul (lit 7) (pair (.bvar 7) (.bvar 6))) (lit 5)) =ₒ add (NoLargeSortT (.bvar 7)) (isLargeFamT (.bvar 6))) :=
      isLargeFamT_pi (by otype) (by otype)
    orw_ [hp] at h0
    obtain ⟨hD0, hB0⟩ := add_eq_zero_iff_both (by otype) (by otype) h0
    have sB := Thm.allE (Thm.allE ihB (by otype : Tm env _ (.bvar 3))) (STy (by otype : Tm env _ (.bvar 2))); onorm_c at sB
    ohave h1 : (isLargeFamT (add (mul (lit 7) (pair (instT (.bvar 7) (.bvar 3) (.bvar 2)) (instT (.bvar 6) (.bvar 3) (S (.bvar 2))))) (lit 5)) =ₒ
        add (NoLargeSortT (instT (.bvar 7) (.bvar 3) (.bvar 2))) (isLargeFamT (instT (.bvar 6) (.bvar 3) (S (.bvar 2))))) :=
      isLargeFamT_pi (by otype) (by otype)
    orw_ [instT_forallE, h1, NoLargeSortT_instT (by otype) (by otype) (by otype) hD0 ha0, (sB.mp hB0).mp ha0, add_zero]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ihe; ointro_c; ointro_c; ointro_c h0; ointro_c _ha0; olift_c h0
    ohave hp : (isLargeFamT (add (mul (lit 7) (pair (.bvar 7) (pair (.bvar 6) (.bvar 5)))) (lit 6)) =ₒ lit 1) :=
      isLargeFamT_proj (by otype) (by otype) (by otype)
    orw_ [hp] at h0; exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp h0) (by otype)

theorem isLargeFamT_instT {e a k : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a) (hk : Tm env Γ k)
    (he0 : Thm env Γ (isLargeFamT e =ₒ zero)) (ha0 : Thm env Γ (NoLargeSortT a =ₒ zero)) :
    Thm env Γ (isLargeFamT (instT e a k) =ₒ zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (isLargeFamT_instT_c (env := env)).weak0 he) ha) hk
  onorm_c at s; exact (s.mp he0).mp ha0

/-- `NoLargeSortT e = 0` implies `okTyT e = 0`. -/
theorem okTyT_of_NoLargeSortT_c :
    Thm env [] (∀ₒ e, NoLargeSortT e =ₒ zero →ₒ okTyT e =ₒ zero) := by
  refine expr_ind (Γ := [])
    (P := NoLargeSortT (.bvar 0) =ₒ zero →ₒ okTyT (.bvar 0) =ₒ zero)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c _h0; exact okTyT_bvar_mul (by otype)
  · onorm_c; ointro_c; ointro_c h0
    ohave hs : (NoLargeSortT (add (mul (lit 7) (.bvar 1)) (lit 1)) =ₒ eqzT (levT (.bvar 1)) (lit 1)) :=
      NoLargeSortT_sort (by otype)
    orw_ [hs] at h0
    have hlv1 := eq_of_eqzT_eq_zero (by otype) (litTy 1) h0
    ohave hok : (okTyT (add (mul (lit 7) (.bvar 1)) (lit 1)) =ₒ le1T (.bvar 1)) := okTyT_sort (by otype)
    orw_ [hok]
    exact (Thm.iffE2 (by otype) (by otype) (le1T_iff_levT (by otype))).mp (Thm.disjI1 (by otype) (by otype) hlv1)
  · onorm_c; ointro_c; ointro_c _h0; exact okTyT_const_p (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ihf; ointro_c _iha; ointro_c _h0
    exact okTyT_app (by otype) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ihD; ointro_c _ihb; ointro_c _h0
    exact okTyT_lam (by otype) (by otype)
  · onorm_c; ointro_c; ointro_c; ointro_c _ihD; ointro_c ihB; ointro_c h0
    olift_c ihB
    ohave hp : (NoLargeSortT (add (mul (lit 7) (pair (.bvar 4) (.bvar 3))) (lit 5)) =ₒ add (NoLargeSortT (.bvar 4)) (NoLargeSortT (.bvar 3))) :=
      NoLargeSortT_pi (by otype) (by otype)
    orw_ [hp] at h0
    obtain ⟨hD0, hB0⟩ := add_eq_zero_iff_both (by otype) (by otype) h0
    ohave hok : (okTyT (add (mul (lit 7) (pair (.bvar 4) (.bvar 3))) (lit 5)) =ₒ
        mul (add (NoLargeSortT (.bvar 4)) (okTyT (.bvar 3))) (add (isLargeFamT (.bvar 4)) (NoLargeSortT (.bvar 3)))) :=
      okTyT_pi (by otype) (by otype)
    orw_ [hok, hD0, ihB.mp hB0, add_zero, zero_mul]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ihe; ointro_c _h0
    exact okTyT_proj (by otype) (by otype) (by otype)

theorem okTyT_of_NoLargeSortT {e : VExpr} (he : Tm env Γ e) (h0 : Thm env Γ (NoLargeSortT e =ₒ zero)) :
    Thm env Γ (okTyT e =ₒ zero) := by
  have s := Thm.allE (okTyT_of_NoLargeSortT_c (env := env)).weak0 he
  onorm_c at s; exact s.mp h0

/-- `okTyT` is invariant under `liftT`. -/
theorem okTyT_liftT_c :
    Thm env [] (∀ₒ e, ∀ₒ m, ∀ₒ k, okTyT (liftT m e k) =ₒ okTyT e) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ m, ∀ₒ k, okTyT (liftT m (.bvar 2) k) =ₒ okTyT (.bvar 2))
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 0)))
      (fun hl => by onorm_c at hl ⊢; orw_ [liftT_bvar_lt (by otype) (by otype) (by otype) hl])
      (fun hg => by onorm_c at hg ⊢; orw_ [liftT_bvar_ge (by otype) (by otype) (by otype) hg, okTyT_bvar_mul, okTyT_bvar_mul])
  · onorm_c; ointro_c; ointro_c; ointro_c; orw_ [liftT_sort]
  · onorm_c; ointro_c; ointro_c; ointro_c; orw_ [liftT_const]
  · onorm_c; ointro_c; ointro_c; ointro_c _ihf; ointro_c _iha; ointro_c; ointro_c
    ohave h1 : (okTyT (add (mul (lit 7) (pair (liftT (.bvar 1) (.bvar 5) (.bvar 0)) (liftT (.bvar 1) (.bvar 4) (.bvar 0)))) (lit 3)) =ₒ zero) :=
      okTyT_app (by otype) (by otype)
    ohave h2 : (okTyT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 3)) =ₒ zero) :=
      okTyT_app (by otype) (by otype)
    orw_ [liftT_app, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c _ihD; ointro_c _ihb; ointro_c; ointro_c
    ohave h1 : (okTyT (add (mul (lit 7) (pair (liftT (.bvar 1) (.bvar 5) (.bvar 0)) (liftT (.bvar 1) (.bvar 4) (S (.bvar 0))))) (lit 4)) =ₒ zero) :=
      okTyT_lam (by otype) (by otype)
    ohave h2 : (okTyT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 4)) =ₒ zero) :=
      okTyT_lam (by otype) (by otype)
    orw_ [liftT_lam, h1, h2]
  · onorm_c; ointro_c; ointro_c; ointro_c _ihD; ointro_c ihB; ointro_c; ointro_c
    olift_c ihB
    have sB := Thm.allE (Thm.allE ihB (by otype : Tm env _ (.bvar 1))) (STy (by otype : Tm env _ (.bvar 0))); onorm_c at sB
    ohave h1 : (okTyT (add (mul (lit 7) (pair (liftT (.bvar 1) (.bvar 5) (.bvar 0)) (liftT (.bvar 1) (.bvar 4) (S (.bvar 0))))) (lit 5)) =ₒ
        mul (add (NoLargeSortT (liftT (.bvar 1) (.bvar 5) (.bvar 0))) (okTyT (liftT (.bvar 1) (.bvar 4) (S (.bvar 0)))))
            (add (isLargeFamT (liftT (.bvar 1) (.bvar 5) (.bvar 0))) (NoLargeSortT (liftT (.bvar 1) (.bvar 4) (S (.bvar 0)))))) :=
      okTyT_pi (by otype) (by otype)
    ohave h2 : (okTyT (add (mul (lit 7) (pair (.bvar 5) (.bvar 4))) (lit 5)) =ₒ
        mul (add (NoLargeSortT (.bvar 5)) (okTyT (.bvar 4))) (add (isLargeFamT (.bvar 5)) (NoLargeSortT (.bvar 4)))) :=
      okTyT_pi (by otype) (by otype)
    orw_ [liftT_forallE, h1, h2, NoLargeSortT_liftT, NoLargeSortT_liftT, isLargeFamT_liftT, sB]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ihe; ointro_c; ointro_c
    ohave h1 : (okTyT (add (mul (lit 7) (pair (.bvar 5) (pair (.bvar 4) (liftT (.bvar 1) (.bvar 3) (.bvar 0))))) (lit 6)) =ₒ zero) :=
      okTyT_proj (by otype) (by otype) (by otype)
    ohave h2 : (okTyT (add (mul (lit 7) (pair (.bvar 5) (pair (.bvar 4) (.bvar 3)))) (lit 6)) =ₒ zero) :=
      okTyT_proj (by otype) (by otype) (by otype)
    orw_ [liftT_proj, h1, h2]

theorem okTyT_liftT {m e k : VExpr} (hm : Tm env Γ m) (he : Tm env Γ e) (hk : Tm env Γ k) :
    Thm env Γ (okTyT (liftT m e k) =ₒ okTyT e) := by
  have s := Thm.allE (Thm.allE (Thm.allE (okTyT_liftT_c (env := env)).weak0 he) hm) hk
  onorm_c at s; exact s

/-- `okTyT e = 0` is preserved by `instT e a k` when `NoLargeSortT a = 0`. -/
theorem okTyT_instT_c :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ k, okTyT e =ₒ zero →ₒ NoLargeSortT a =ₒ zero →ₒ okTyT (instT e a k) =ₒ zero) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ a, ∀ₒ k, okTyT (.bvar 2) =ₒ zero →ₒ NoLargeSortT a =ₒ zero →ₒ okTyT (instT (.bvar 2) a k) =ₒ zero)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _h0; ointro_c ha0
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 2)))
      (fun hl => by onorm_c at hl ⊢; orw_ [instT_bvar_lt (by otype) (by otype) (by otype) hl, okTyT_bvar_mul])
      (fun hg => by
        olift_c ha0; onorm_c at hg ⊢
        refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (by otype) hg)
          (fun he => by
            olift_c ha0; onorm_c at he ⊢
            orw_ [← he, instT_bvar_eq, okTyT_liftT, okTyT_of_NoLargeSortT (by otype) ha0])
          (fun hgt => by onorm_c at hgt ⊢; orw_ [instT_bvar_gt (by otype) (by otype) (by otype) hgt, okTyT_bvar_mul]))
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h0; ointro_c _ha0; olift_c h0; orw_ [instT_sort, h0]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h0; ointro_c _ha0; olift_c h0; orw_ [instT_const, h0]
  · onorm_c; ointro_c; ointro_c; ointro_c _ihf; ointro_c _iha; ointro_c; ointro_c; ointro_c _h0; ointro_c _ha0
    ohave h1 : (okTyT (add (mul (lit 7) (pair (instT (.bvar 7) (.bvar 3) (.bvar 2)) (instT (.bvar 6) (.bvar 3) (.bvar 2)))) (lit 3)) =ₒ zero) :=
      okTyT_app (by otype) (by otype)
    orw_ [instT_app, h1]
  · onorm_c; ointro_c; ointro_c; ointro_c _ihD; ointro_c _ihb; ointro_c; ointro_c; ointro_c _h0; ointro_c _ha0
    ohave h1 : (okTyT (add (mul (lit 7) (pair (instT (.bvar 7) (.bvar 3) (.bvar 2)) (instT (.bvar 6) (.bvar 3) (S (.bvar 2))))) (lit 4)) =ₒ zero) :=
      okTyT_lam (by otype) (by otype)
    orw_ [instT_lam, h1]
  · onorm_c; ointro_c; ointro_c; ointro_c _ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c h0; ointro_c ha0
    olift_c ihB; olift_c h0
    ohave hp : (okTyT (add (mul (lit 7) (pair (.bvar 7) (.bvar 6))) (lit 5)) =ₒ
        mul (add (NoLargeSortT (.bvar 7)) (okTyT (.bvar 6))) (add (isLargeFamT (.bvar 7)) (NoLargeSortT (.bvar 6)))) :=
      okTyT_pi (by otype) (by otype)
    orw_ [hp] at h0
    have sB := Thm.allE (Thm.allE ihB (by otype : Tm env _ (.bvar 3))) (STy (by otype : Tm env _ (.bvar 2))); onorm_c at sB
    ohave h1 : (okTyT (add (mul (lit 7) (pair (instT (.bvar 7) (.bvar 3) (.bvar 2)) (instT (.bvar 6) (.bvar 3) (S (.bvar 2))))) (lit 5)) =ₒ
        mul (add (NoLargeSortT (instT (.bvar 7) (.bvar 3) (.bvar 2))) (okTyT (instT (.bvar 6) (.bvar 3) (S (.bvar 2)))))
            (add (isLargeFamT (instT (.bvar 7) (.bvar 3) (.bvar 2))) (NoLargeSortT (instT (.bvar 6) (.bvar 3) (S (.bvar 2)))))) :=
      okTyT_pi (by otype) (by otype)
    orw_ [instT_forallE, h1]
    refine Thm.disjEH (by otype) (by otype) (by otype) (mul_eq_zero_disj (by otype) (by otype) h0)
      (fun hL => by
        olift_c ha0; olift_c sB; onorm_c at hL ⊢
        obtain ⟨hD0, hB0⟩ := add_eq_zero_iff_both (by otype) (by otype) hL
        orw_ [NoLargeSortT_instT (by otype) (by otype) (by otype) hD0 ha0, (sB.mp hB0).mp ha0, add_zero, zero_mul])
      (fun hR => by
        olift_c ha0; onorm_c at hR ⊢
        obtain ⟨hD0, hB0⟩ := add_eq_zero_iff_both (by otype) (by otype) hR
        orw_ [isLargeFamT_instT (by otype) (by otype) (by otype) hD0 ha0, NoLargeSortT_instT (by otype) (by otype) (by otype) hB0 ha0, add_zero, mul_zero])
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ihe; ointro_c; ointro_c; ointro_c _h0; ointro_c _ha0
    ohave h1 : (okTyT (add (mul (lit 7) (pair (.bvar 7) (pair (.bvar 6) (instT (.bvar 5) (.bvar 3) (.bvar 2))))) (lit 6)) =ₒ zero) :=
      okTyT_proj (by otype) (by otype) (by otype)
    orw_ [instT_proj, h1]

theorem okTyT_instT {e a k : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a) (hk : Tm env Γ k)
    (he0 : Thm env Γ (okTyT e =ₒ zero)) (ha0 : Thm env Γ (NoLargeSortT a =ₒ zero)) :
    Thm env Γ (okTyT (instT e a k) =ₒ zero) := by
  have s := Thm.allE (Thm.allE (Thm.allE (okTyT_instT_c (env := env)).weak0 he) ha) hk
  onorm_c at s; exact (s.mp he0).mp ha0

theorem CtxOkTyT_zero : Thm env Γ (CtxOkTyT zero) := by
  unfold CtxOkTyT; ointro_c; ointro_c; ointro_c hlk
  orw_ [lookT_zero (by otype)] at hlk
  exact Thm.exfalso ((succ_ne_zero (by otype : Tm env _ (.bvar 1))).mp (Thm.symm Obj.zeroTy (by otype) hlk)) (by otype)

theorem CtxOkTyT_cons {g D : VExpr} (hg : Tm env Γ g) (hD : Tm env Γ D)
    (hctx : Thm env Γ (CtxOkTyT g)) (hD0 : Thm env Γ (okTyT D =ₒ zero)) :
    Thm env Γ (CtxOkTyT (S (pair D g))) := by
  unfold CtxOkTyT at hctx ⊢; ointro_c; ointro_c; ointro_c hlk
  refine cases_zero_succ (by otype : Tm env _ (.bvar 2)) (by otype) ?_ ?_
  · ointro_c hi0; olift_c hlk; olift_c hD0
    orw_ [hi0, lookT_cons_zero (by otype) (by otype)] at hlk
    have hU := (succ_inj (by otype) (by otype)).mp hlk
    orw_ [← hU, okTyT_liftT, hD0]
  · ointro_c; ointro_c hiS; olift_c hlk; olift_c hctx
    orw_ [hiS] at hlk
    refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
    · ointro_c hv0; olift_c hlk
      ohave hz : (lookT (S (pair D.lift.lift.lift.lift.lift.lift g.lift.lift.lift.lift.lift.lift)) (S (.bvar 2)) =ₒ zero) :=
        lookT_cons_succ_zero (by otype) (by otype) (by otype) hv0
      exact Thm.exfalso ((succ_ne_zero (by otype : Tm env _ (.bvar 4))).mp
        (Thm.trans (by otype) (by otype) Obj.zeroTy (Thm.symm (by otype) (by otype) hlk) hz)) (by otype)
    · ointro_c; ointro_c hvS; olift_c hlk; olift_c hctx
      ohave hcs : (lookT (S (pair D.lift.lift.lift.lift.lift.lift.lift g.lift.lift.lift.lift.lift.lift.lift)) (S (.bvar 3)) =ₒ S (liftT (lit 1) (.bvar 1) zero)) :=
        lookT_cons_succ_succ (by otype) (by otype) (by otype) (by otype) hvS
      have hU := (succ_inj (by otype) (by otype)).mp (Thm.trans (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) hcs) hlk)
      have s := Thm.allE (Thm.allE hctx (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 1)); onorm_c at s
      orw_ [← hU, okTyT_liftT, s.mp hvS]

/-! ### `bdefeq_NoLargeSortT_nat` and `bdefeq_okTyT_nat` -/

private def noLargeSortP (_g e1 e2 _T : VExpr) : VExpr :=
  NoLargeSortT e1 =ₒ zero ∧ₒ NoLargeSortT e2 =ₒ zero

private theorem noLargeSortP_liftN (g e1 e2 T : VExpr) (n k : Nat) :
    (noLargeSortP g e1 e2 T).liftN n k = noLargeSortP (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (T.liftN n k) := by
  simp only [noLargeSortP, obj_simp]

private theorem noLargeSortP_inst (g e1 e2 T x : VExpr) (k : Nat) :
    (noLargeSortP g e1 e2 T).inst x k = noLargeSortP (g.inst x k) (e1.inst x k) (e2.inst x k) (T.inst x k) := by
  simp only [noLargeSortP, obj_simp]

/-- **Unconditional `NoLargeSortT` invariant on `BDeriv natT`**: both sides of every `BDeriv natT`
derivation satisfy `NoLargeSortT e1 = 0 ∧ NoLargeSortT e2 = 0` (with zero context assumptions!). -/
theorem bdefeq_NoLargeSortT_nat {g e1 e2 T : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hT : Tm env Γ T)
    (hd : Thm env Γ (BDeriv natT g e1 e2 T)) :
    Thm env Γ (NoLargeSortT e1 =ₒ zero ∧ₒ NoLargeSortT e2 =ₒ zero) := by
  have hPty : ∀ {Δ g e1 e2 T}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ T →
      env.HasType Δ (noLargeSortP g e1 e2 T) (.sort .zero) := fun _ _ _ _ => by unfold noLargeSortP; otype
  exact BDeriv.ind noLargeSortP hPty noLargeSortP_liftN noLargeSortP_inst
    -- 0: bvar
    (fun {Δ g i A} _ hi _ _ =>
      Thm.conjI (by otype) (by otype) (by have h := NoLargeSortT_bvar hi; unfold bvarE at h; exact h)
        (by have h := NoLargeSortT_bvar hi; unfold bvarE at h; exact h))
    -- 1: symm
    (fun _ _ _ _ _ ih => Thm.conjI (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) ih) (Thm.conjE1 (by otype) (by otype) ih))
    -- 2: trans
    (fun _ _ _ _ _ _ _ ih1 ih2 => Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) ih1) (Thm.conjE2 (by otype) (by otype) ih2))
    -- 3: sortDF
    (fun {Δ _ l1 l2} _ hl1 hl2 h1 h2 =>
      have hs1 := NoLargeSortT_sort hl1; have hs2 := NoLargeSortT_sort hl2
      Thm.conjI (by otype) (by otype)
        (by unfold sortE at hs1; orw_ [hs1, h1, eqzT_eq_zero_of_eq (litTy 1) (litTy 1) (Thm.refl (litTy 1))])
        (by unfold sortE at hs2; orw_ [hs2, h2, eqzT_eq_zero_of_eq (litTy 1) (litTy 1) (Thm.refl (litTy 1))]))
    -- 4: constDF
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_constDF_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k l1 l2 hl1 hl2 _ _ he1' he2' _ _ wkT _ => by
          rw [noLargeSortP_liftN]; unfold noLargeSortP
          have _ := wkT he1; have _ := wkT he2
          refine Thm.conjI (by otype) (by otype) ?_ ?_
          · orw_ [he1']; unfold recConstT; exact NoLargeSortT_const (by otype) (by otype)
          · orw_ [he2']; unfold recConstT; exact NoLargeSortT_const (by otype) (by otype))
        (fun Δ' k he1' he2' _ _ wkT _ => by
          rw [noLargeSortP_liftN]; unfold noLargeSortP
          have _ := wkT he1; have _ := wkT he2
          have h0 : Thm env Δ' (NoLargeSortT (numT (encExpr Incomplete.succ)) =ₒ zero) := by
            unfold Incomplete.succ; orw_ [numT_enc_const ``Nat.succ []]; exact NoLargeSortT_const (by otype) (by otype)
          exact Thm.conjI (by otype) (by otype) (by orw_ [he1', h0]) (by orw_ [he2', h0]))
        (fun Δ' k he1' he2' _ _ wkT _ => by
          rw [noLargeSortP_liftN]; unfold noLargeSortP
          have _ := wkT he1; have _ := wkT he2
          have h0 : Thm env Δ' (NoLargeSortT (numT (encExpr Incomplete.zero)) =ₒ zero) := by
            have heq : encExpr Incomplete.zero = encExpr (.const ``Nat.zero []) := rfl
            rw [heq]; orw_ [numT_enc_const ``Nat.zero []]; exact NoLargeSortT_const (by otype) (by otype)
          exact Thm.conjI (by otype) (by otype) (by orw_ [he1', h0]) (by orw_ [he2', h0]))
        (fun Δ' k he1' he2' _ _ wkT _ => by
          rw [noLargeSortP_liftN]; unfold noLargeSortP
          have _ := wkT he1; have _ := wkT he2
          have h0 : Thm env Δ' (NoLargeSortT (numT (encExpr nat)) =ₒ zero) := by
            unfold nat; orw_ [numT_enc_const ``Nat []]; exact NoLargeSortT_const (by otype) (by otype)
          exact Thm.conjI (by otype) (by otype) (by orw_ [he1', h0]) (by orw_ [he2', h0])))
    -- 5: appDF
    (fun _ _ _ hf1 hf2 ha1 ha2 _ _ _ _ =>
      Thm.conjI (by otype) (by otype)
        (by have h := NoLargeSortT_app hf1 ha1; unfold appE at h; exact h)
        (by have h := NoLargeSortT_app hf2 ha2; unfold appE at h; exact h))
    -- 6: lamDF
    (fun _ _ hD1 hD2 hb1 hb2 _ _ _ _ _ =>
      Thm.conjI (by otype) (by otype)
        (by have h := NoLargeSortT_lam hD1 hb1; unfold lamE at h; exact h)
        (by have h := NoLargeSortT_lam hD2 hb2; unfold lamE at h; exact h))
    -- 7: forallEDF
    (fun _ _ _ hD1 hD2 hB1 hB2 _ _ _ _ ihD ihB =>
      have h1 := NoLargeSortT_pi hD1 hB1; have h2 := NoLargeSortT_pi hD2 hB2
      Thm.conjI (by otype) (by otype)
        (by unfold piE at h1; orw_ [h1, Thm.conjE1 (by otype) (by otype) ihD, Thm.conjE1 (by otype) (by otype) ihB, add_zero])
        (by unfold piE at h2; orw_ [h2, Thm.conjE2 (by otype) (by otype) ihD, Thm.conjE2 (by otype) (by otype) ihB, add_zero]))
    -- 8: defeqDF
    (fun _ _ _ _ _ _ _ _ _ ihe => ihe)
    -- 9: beta
    (fun {Δ _ D b _ a} _ hD hb _ ha _ _ ihb iha =>
      Thm.conjI (by otype) (by otype)
        (by have h := NoLargeSortT_app (by otype : Tm env Δ (tagT 7 4 (pair D b))) ha; unfold appE at h; exact h)
        (NoLargeSortT_instT hb ha Obj.zeroTy (Thm.conjE1 (by otype) (by otype) ihb) (Thm.conjE1 (by otype) (by otype) iha)))
    -- 10: eta
    (fun {Δ _ e D _} _ _ hD _ _ ihe =>
      Thm.conjI (by otype) (by otype)
        (by have h := NoLargeSortT_lam hD (by otype : Tm env Δ (tagT 7 3 (pair (liftT (lit 1) e zero) zero))); unfold lamE at h; exact h)
        (Thm.conjE1 (by otype) (by otype) ihe))
    -- 11: proofIrrel
    (fun _ _ _ _ _ _ _ _ ih1 ih2 =>
      Thm.conjI (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) ih1) (Thm.conjE1 (by otype) (by otype) ih2))
    -- 12: extra
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_extra_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k u hu _ he1' he2' _ _ wkT _ => by
          rw [noLargeSortP_liftN]; unfold noLargeSortP
          have _ := wkT he1; have _ := wkT he2
          refine Thm.conjI (by otype) (by otype) ?_ ?_
          · orw_ [he1']; unfold iotaSuccLhsT; exact NoLargeSortT_lam (by otype) (by otype)
          · orw_ [he2']; unfold iotaSuccRhsT; exact NoLargeSortT_lam (by otype) (by otype))
        (fun Δ' k u hu _ he1' he2' _ _ wkT _ => by
          rw [noLargeSortP_liftN]; unfold noLargeSortP
          have _ := wkT he1; have _ := wkT he2
          refine Thm.conjI (by otype) (by otype) ?_ ?_
          · orw_ [he1']; unfold iotaZeroLhsT; exact NoLargeSortT_lam (by otype) (by otype)
          · orw_ [he2']; unfold iotaZeroRhsT; exact NoLargeSortT_lam (by otype) (by otype)))
    hg he1 he2 hT hd

/-- `okTyT (piE (motiveTyT u) B) = 0` whenever `le1T u = 0` and `NoLargeSortT B = 0`. -/
theorem okTyT_pi_motive {u B : VExpr} (hu : Tm env Γ u) (hB : Tm env Γ B)
    (hle1 : Thm env Γ (le1T u =ₒ zero)) (hBns : Thm env Γ (NoLargeSortT B =ₒ zero)) :
    Thm env Γ (okTyT (piE (motiveTyT u) B) =ₒ zero) := by
  have hnat0 : Thm env Γ (NoLargeSortT (numT (encExpr nat)) =ₒ zero) := by
    unfold nat; orw_ [numT_enc_const ``Nat []]; exact NoLargeSortT_const (by otype) (by otype)
  have hBok := okTyT_of_NoLargeSortT hB hBns
  orw_ [okTyT_pi (by otype : Tm env Γ (motiveTyT u)) hB]
  have hd := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp hle1
  refine Thm.disjEH (by otype) (by otype) (by otype) hd
    (fun h1 => by
      olift_c hnat0; olift_c hBok; onorm_c at h1 ⊢
      ohave hm0 : (NoLargeSortT (motiveTyT u.lift) =ₒ zero) := by
        unfold motiveTyT
        ohave hp : (NoLargeSortT (tagT 7 5 (pair (numT (encExpr nat)) (tagT 7 1 u.lift))) =ₒ
            add (NoLargeSortT (numT (encExpr nat))) (NoLargeSortT (tagT 7 1 u.lift))) :=
          NoLargeSortT_pi (by otype) (by otype)
        ohave hs : (NoLargeSortT (tagT 7 1 u.lift) =ₒ eqzT (levT u.lift) (lit 1)) := NoLargeSortT_sort (by otype)
        orw_ [hp, hnat0, zero_add, hs, h1, eqzT_eq_zero_of_eq (litTy 1) (litTy 1) (Thm.refl (litTy 1))]
      orw_ [hm0, hBok, add_zero, zero_mul])
    (fun h2 => by
      olift_c hnat0; olift_c hBns; onorm_c at h2 ⊢
      ohave hm0 : (isLargeFamT (motiveTyT u.lift) =ₒ zero) := by
        unfold motiveTyT
        ohave hp : (isLargeFamT (tagT 7 5 (pair (numT (encExpr nat)) (tagT 7 1 u.lift))) =ₒ
            add (NoLargeSortT (numT (encExpr nat))) (isLargeFamT (tagT 7 1 u.lift))) :=
          isLargeFamT_pi (by otype) (by otype)
        ohave hs : (isLargeFamT (tagT 7 1 u.lift) =ₒ eqzT (levT u.lift) (lit 2)) := isLargeFamT_sort (by otype)
        orw_ [hp, hnat0, zero_add, hs, h2, eqzT_eq_zero_of_eq (litTy 2) (litTy 2) (Thm.refl (litTy 2))]
      orw_ [hm0, hBns, add_zero, mul_zero])

private theorem NoLargeSortT_rec_parts :
    Thm env Γ (NoLargeSortT (numT (encExpr nat)) =ₒ zero) ∧
    Thm env Γ (NoLargeSortT (numT (encExpr zeroTy)) =ₒ zero) ∧
    Thm env Γ (NoLargeSortT (numT (encExpr succTy)) =ₒ zero) := by
  have hnat0 : Thm env Γ (NoLargeSortT (numT (encExpr nat)) =ₒ zero) := by
    unfold nat; orw_ [numT_enc_const ``Nat []]; exact NoLargeSortT_const (by otype) (by otype)
  have hzt0 : Thm env Γ (NoLargeSortT (numT (encExpr zeroTy)) =ₒ zero) := by
    unfold zeroTy; orw_ [numT_enc_app (.bvar 0) Incomplete.zero]; exact NoLargeSortT_app (by otype) (by otype)
  have hst0 : Thm env Γ (NoLargeSortT (numT (encExpr succTy)) =ₒ zero) := by
    unfold succTy
    orw_ [numT_enc_forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))]
    have h1 := NoLargeSortT_pi (env := env) (Γ := Γ) (by otype : Tm env Γ (numT (encExpr nat))) (by otype : Tm env Γ (numT (encExpr (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))))))
    unfold piE at h1; orw_ [h1, hnat0, zero_add]
    orw_ [numT_enc_forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app Incomplete.succ (.bvar 1)))]
    have h2 := NoLargeSortT_pi (env := env) (Γ := Γ) (by otype : Tm env Γ (numT (encExpr (.app (.bvar 2) (.bvar 0))))) (by otype : Tm env Γ (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 1))))))
    unfold piE at h2; orw_ [h2]
    orw_ [numT_enc_app (.bvar 2) (.bvar 0), numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 1))]
    ohave ha1 : (NoLargeSortT (appE (numT (encExpr (.bvar 2))) (numT (encExpr (.bvar 0)))) =ₒ zero) := NoLargeSortT_app (by otype) (by otype)
    ohave ha2 : (NoLargeSortT (appE (numT (encExpr (.bvar 3))) (numT (encExpr (.app Incomplete.succ (.bvar 1))))) =ₒ zero) := NoLargeSortT_app (by otype) (by otype)
    unfold appE tagT at ha1 ha2; orw_ [ha1, ha2, add_zero]
  exact ⟨hnat0, hzt0, hst0⟩

/-- `okTyT (recTyT u) = 0` whenever `le1T u = 0`. -/
theorem okTyT_recTyT {u : VExpr} (hu : Tm env Γ u) (hle1 : Thm env Γ (le1T u =ₒ zero)) :
    Thm env Γ (okTyT (recTyT u) =ₒ zero) := by
  obtain ⟨hnat0, hzt0, hst0⟩ := NoLargeSortT_rec_parts (env := env) (Γ := Γ)
  have hbody0 : Thm env Γ (NoLargeSortT (numT (encExpr (.app (.bvar 3) (.bvar 0)))) =ₒ zero) := by
    orw_ [numT_enc_app (.bvar 3) (.bvar 0)]; exact NoLargeSortT_app (by otype) (by otype)
  have hBns : Thm env Γ (NoLargeSortT (piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy))
      (piE (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.bvar 0))))))) =ₒ zero) := by
    orw_ [NoLargeSortT_pi (by otype) (by otype), hzt0, zero_add,
      NoLargeSortT_pi (by otype) (by otype), hst0, zero_add,
      NoLargeSortT_pi (by otype) (by otype), hnat0, zero_add, hbody0]
  unfold recTyT; exact okTyT_pi_motive hu (by otype) hle1 hBns

private def okTyP (g _e1 _e2 T : VExpr) : VExpr :=
  CtxOkTyT g →ₒ okTyT T =ₒ zero

private theorem okTyP_liftN (g e1 e2 T : VExpr) (n k : Nat) :
    (okTyP g e1 e2 T).liftN n k = okTyP (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (T.liftN n k) := by
  simp only [okTyP, obj_simp]

private theorem okTyP_inst (g e1 e2 T x : VExpr) (k : Nat) :
    (okTyP g e1 e2 T).inst x k = okTyP (g.inst x k) (e1.inst x k) (e2.inst x k) (T.inst x k) := by
  simp only [okTyP, obj_simp]

/-- Every `BDeriv natT g e1 e2 T` under `CtxOkTyT g` has `okTyT T = 0`. -/
theorem bdefeq_okTyT_nat {g e1 e2 T : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hT : Tm env Γ T)
    (hd : Thm env Γ (BDeriv natT g e1 e2 T)) (hctx : Thm env Γ (CtxOkTyT g)) :
    Thm env Γ (okTyT T =ₒ zero) := by
  have hPty : ∀ {Δ g e1 e2 T}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ T →
      env.HasType Δ (okTyP g e1 e2 T) (.sort .zero) := fun _ _ _ _ => by unfold okTyP; otype
  have hP := BDeriv.ind okTyP hPty okTyP_liftN okTyP_inst
    -- 0: bvar
    (fun {Δ g i A} _ hi hA hlk => by
      unfold okTyP; ointro_c hc; olift_c hlk
      have s := Thm.allE (Thm.allE hc (weakNat hi)) (weakNat hA); onorm_c at s
      exact s.mp hlk)
    -- 1: symm
    (fun _ _ _ _ _ ih => ih)
    -- 2: trans
    (fun _ _ _ _ _ _ _ ih1 _ => ih1)
    -- 3: sortDF
    (fun {Δ _ l1 _} _ hl1 _ h1 _ => by
      unfold okTyP; ointro_c _hctx; olift_c h1
      ohave hs : (okTyT (tagT 7 1 (tagT 4 1 l1.lift)) =ₒ le1T (tagT 4 1 l1.lift)) := okTyT_sort (by otype)
      orw_ [hs, le1T_succ_of_lev1 (weakNat hl1) h1])
    -- 4: constDF
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_constDF_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k l1 _ hl1 _ hle1 _ _ _ hA' _ wkT _ => by
          rw [okTyP_liftN]; unfold okTyP; have _ := wkT hg; have _ := wkT hA; ointro_c _hctx; olift_c hA'; olift_c hle1
          orw_ [hA', okTyT_recTyT (weakNat hl1) hle1])
        (fun Δ' k _ _ hA' _ wkT _ => by
          rw [okTyP_liftN]; unfold okTyP; have _ := wkT hg; have _ := wkT hA; ointro_c _hctx; olift_c hA'
          ohave hnat0 : (NoLargeSortT (numT (encExpr nat)) =ₒ zero) := by
            unfold nat; orw_ [numT_enc_const ``Nat []]; exact NoLargeSortT_const (by otype) (by otype)
          orw_ [hA', numT_enc_forallE nat nat]
          ohave hp : (okTyT (tagT 7 5 (pair (numT (encExpr nat)) (numT (encExpr nat)))) =ₒ
              mul (add (NoLargeSortT (numT (encExpr nat))) (okTyT (numT (encExpr nat))))
                  (add (isLargeFamT (numT (encExpr nat))) (NoLargeSortT (numT (encExpr nat))))) :=
            okTyT_pi (by otype) (by otype)
          orw_ [hp, hnat0, okTyT_of_NoLargeSortT (by otype) hnat0, add_zero, zero_mul])
        (fun Δ' k _ _ hA' _ wkT _ => by
          rw [okTyP_liftN]; unfold okTyP; have _ := wkT hg; have _ := wkT hA; ointro_c _hctx; olift_c hA'
          orw_ [hA']; unfold nat; orw_ [numT_enc_const ``Nat []]
          exact okTyT_const (by otype) (by otype))
        (fun Δ' k _ _ hA' _ wkT _ => by
          rw [okTyP_liftN]; unfold okTyP; have _ := wkT hg; have _ := wkT hA; ointro_c _hctx; olift_c hA'
          orw_ [hA', numT_enc_sort (.succ .zero)]
          ohave hs : (okTyT (tagT 7 1 (numT (encLevel (.succ .zero)))) =ₒ le1T (numT (encLevel (.succ .zero)))) := okTyT_sort (by otype)
          orw_ [hs]
          ohave hlv : (levT (numT (encLevel (.succ .zero))) =ₒ lit 2) := by
            have h1 : encLevel (.succ .zero) = 1 := rfl
            rw [h1]
            ohave h1t : (tagT 4 1 zero =ₒ lit 1) := by unfold tagT; orw_ [mul_zero, zero_add]
            orw_ [numT_lit 1, ← h1t, levT_succ Obj.zeroTy, levT_zero]
            rw [lit_eq_succ (j := 0)]; exact ifzT_succ Obj.zeroTy Obj.zeroTy (litTy 2)
          exact (Thm.iffE2 (by otype) (by otype) (le1T_iff_levT (by otype))).mp (Thm.disjI2 (by otype) (by otype) hlv)))
    -- 5: appDF
    (fun {Δ g D B f1 f2 a1 a2} hg hD hB _ _ ha1 _ _ hda ih1 _ => by
      unfold okTyP at ih1 ⊢; ointro_c hc; olift_c ih1; olift_c hda
      have hpi := ih1.mp hc
      ohave hp : (okTyT (add (mul (lit 7) (pair D.lift B.lift)) (lit 5)) =ₒ
          mul (add (NoLargeSortT D.lift) (okTyT B.lift)) (add (isLargeFamT D.lift) (NoLargeSortT B.lift))) :=
        okTyT_pi (by otype) (by otype)
      simp only [VExpr.lift] at hp
      orw_ [hp] at hpi
      have ha_ns := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hda)
      refine Thm.disjEH (by otype) (by otype) (by otype) (mul_eq_zero_disj (by otype) (by otype) hpi)
        (fun hL => by
          olift_c ha_ns; onorm_c at hL ⊢
          obtain ⟨_, hB0⟩ := add_eq_zero_iff_both (by otype) (by otype) hL
          exact okTyT_instT (by otype) (by otype) Obj.zeroTy hB0 ha_ns)
        (fun hR => by
          olift_c ha_ns; onorm_c at hR ⊢
          obtain ⟨_, hBns⟩ := add_eq_zero_iff_both (by otype) (by otype) hR
          exact okTyT_of_NoLargeSortT (by otype) (NoLargeSortT_instT (by otype) (by otype) Obj.zeroTy hBns ha_ns)))
    -- 6: lamDF
    (fun {Δ g u D1 D2 b1 b2 B} hg hu hD1 hD2 _ _ hB hdD _ _ ihb => by
      unfold okTyP at ihb ⊢; ointro_c hc; olift_c ihb; olift_c hdD
      have hD_ns := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hdD)
      have hD_ok := okTyT_of_NoLargeSortT (by otype) hD_ns
      have hB_ok := ihb.mp (CtxOkTyT_cons (by otype) (by otype) hc hD_ok)
      ohave hp : (okTyT (add (mul (lit 7) (pair D1.lift B.lift)) (lit 5)) =ₒ
          mul (add (NoLargeSortT D1.lift) (okTyT B.lift)) (add (isLargeFamT D1.lift) (NoLargeSortT B.lift))) :=
        okTyT_pi (by otype) (by otype)
      simp only [VExpr.lift] at hp hD_ns
      orw_ [hp, hD_ns, hB_ok, add_zero, zero_mul])
    -- 7: forallEDF
    (fun {Δ _ u v _ _ _ _} _ hu hv _ _ _ _ hlu hlv _ _ _ _ => by
      unfold okTyP; ointro_c _hctx; olift_c hlu; olift_c hlv
      ohave hs : (okTyT (tagT 7 1 (tagT 4 3 (pair u.lift v.lift))) =ₒ le1T (tagT 4 3 (pair u.lift v.lift))) := okTyT_sort (by otype)
      orw_ [hs, le1T_imax_of_le1 (weakNat hu) (weakNat hv) hlu hlv])
    -- 8: defeqDF
    (fun {Δ g u A1 A2 _ _} hg hu hA1 hA2 _ _ hdA _ _ _ => by
      unfold okTyP; ointro_c _hctx; olift_c hdA
      have hA2_ns := Thm.conjE2 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (weakNat hg) (weakNat hA1) (weakNat hA2) (by otype) hdA)
      exact okTyT_of_NoLargeSortT (weakNat hA2) hA2_ns)
    -- 9: beta
    (fun {Δ g D b B a} hg hD _ hB ha _ hda ihb iha => by
      unfold okTyP at ihb iha ⊢; ointro_c hc; olift_c ihb; olift_c iha; olift_c hda
      have hD_ok := iha.mp hc
      have hB_ok := ihb.mp (CtxOkTyT_cons (weakNat hg) (weakNat hD) hc hD_ok)
      have ha_ns := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (weakNat hg) (weakNat ha) (weakNat ha) (weakNat hD) hda)
      exact okTyT_instT (weakNat hB) (weakNat ha) Obj.zeroTy hB_ok ha_ns)
    -- 10: eta
    (fun _ _ _ _ _ ihe => ihe)
    -- 11: proofIrrel
    (fun _ _ _ _ _ _ _ _ ih1 _ => ih1)
    -- 12: extra
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_extra_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k u hu hle1 _ _ hA' _ wkT _ => by
          rw [okTyP_liftN]; unfold okTyP; have _ := wkT hg; have _ := wkT hA; ointro_c _hctx; olift_c hA'; olift_c hle1
          obtain ⟨hnat0, hzt0, hst0⟩ := NoLargeSortT_rec_parts (env := env) (Γ := (CtxOkTyT (liftN k g)) :: Δ')
          ohave hbody0 : (NoLargeSortT (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0))))) =ₒ zero) := by
            orw_ [numT_enc_app (.bvar 3) (.app Incomplete.succ (.bvar 0))]; exact NoLargeSortT_app (by otype) (by otype)
          ohave hBns : (NoLargeSortT (piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy))
              (piE (numT (encExpr nat)) (numT (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0)))))))) =ₒ zero) := by
            orw_ [NoLargeSortT_pi (by otype) (by otype), hzt0, zero_add,
              NoLargeSortT_pi (by otype) (by otype), hst0, zero_add,
              NoLargeSortT_pi (by otype) (by otype), hnat0, zero_add, hbody0]
          orw_ [hA']; unfold iotaSuccTyT; exact okTyT_pi_motive (by otype) (by otype) hle1 hBns)
        (fun Δ' k u hu hle1 _ _ hA' _ wkT _ => by
          rw [okTyP_liftN]; unfold okTyP; have _ := wkT hg; have _ := wkT hA; ointro_c _hctx; olift_c hA'; olift_c hle1
          obtain ⟨_, hzt0, hst0⟩ := NoLargeSortT_rec_parts (env := env) (Γ := (CtxOkTyT (liftN k g)) :: Δ')
          ohave hbody0 : (NoLargeSortT (numT (encExpr (.app (.bvar 2) Incomplete.zero))) =ₒ zero) := by
            orw_ [numT_enc_app (.bvar 2) Incomplete.zero]; exact NoLargeSortT_app (by otype) (by otype)
          ohave hBns : (NoLargeSortT (piE (numT (encExpr zeroTy)) (piE (numT (encExpr succTy))
              (numT (encExpr (.app (.bvar 2) Incomplete.zero))))) =ₒ zero) := by
            orw_ [NoLargeSortT_pi (by otype) (by otype), hzt0, zero_add,
              NoLargeSortT_pi (by otype) (by otype), hst0, zero_add, hbody0]
          orw_ [hA']; unfold iotaZeroTyT; exact okTyT_pi_motive (by otype) (by otype) hle1 hBns))
    hg he1 he2 hT hd
  exact hP.mp hctx

/-- Structural case split for `okTyT (piE D B) = 0`. -/
theorem okTyT_pi_cases {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B)
    (hok : Thm env Γ (okTyT (piE D B) =ₒ zero)) :
    Thm env Γ ((NoLargeSortT D =ₒ zero ∧ₒ okTyT B =ₒ zero) ∨ₒ (isLargeFamT D =ₒ zero ∧ₒ NoLargeSortT B =ₒ zero)) := by
  orw_ [okTyT_pi hD hB] at hok
  refine Thm.disjEH (by otype) (by otype) (by otype) (mul_eq_zero_disj (by otype) (by otype) hok)
    (fun hL => by
      onorm_c at hL ⊢; obtain ⟨h1, h2⟩ := add_eq_zero_iff_both (by otype) (by otype) hL
      exact Thm.disjI1 (by otype) (by otype) (Thm.conjI (by otype) (by otype) h1 h2))
    (fun hR => by
      onorm_c at hR ⊢; obtain ⟨h1, h2⟩ := add_eq_zero_iff_both (by otype) (by otype) hR
      exact Thm.disjI2 (by otype) (by otype) (Thm.conjI (by otype) (by otype) h1 h2))

/-! ### `AppCompatAll` corollary for `lamDF` -/

/-- Any lambda whose domain satisfies `NoLargeSortT D = 0` satisfies `AppCompatAll`. -/
theorem AppCompatAll_lam_of_NoLargeSortT {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b)
    (hns : Thm env Γ (NoLargeSortT D =ₒ zero)) :
    Thm env Γ (AppCompatAll (lamE D b)) := by
  refine AppCompatAll_of_lam_small hD hb ?_
  ointro_c; ointro_c; olift_c hns
  exact isLargeT_zero_of_NoLargeSortT (by otype) (by otype) (by orw_ [NoLargeSortT_liftT, hns])

/-! ### `CtxFLevel3IsLargeFamT` and `bdefeq_flevel3_isLargeFamT_nat` -/

private theorem osymm {Δ : List VExpr} {a b : VExpr}
    (h : Thm env Δ (a =ₒ b)) (ha : Tm env Δ a := by otype) (hb : Tm env Δ b := by otype) :
    Thm env Δ (b =ₒ a) := Thm.symm ha hb h

private theorem otrans {Δ : List VExpr} {a b c : VExpr}
    (h1 : Thm env Δ (a =ₒ b)) (h2 : Thm env Δ (b =ₒ c))
    (ha : Tm env Δ a := by otype) (hb : Tm env Δ b := by otype) (hc : Tm env Δ c := by otype) :
    Thm env Δ (a =ₒ c) := Thm.trans ha hb hc h1 h2

private theorem eqzT_refl {Δ : List VExpr} {a : VExpr} (ha : Tm env Δ a) :
    Thm env Δ (eqzT a a =ₒ zero) := by
  unfold eqzT
  orw_ [sub_self ha, add_zero Obj.zeroTy]

/-- Every entry `A` of context `g` with `flevelT A γ = 3` is a `Type 0`-family (`isLargeFamT A = 0`). -/
def CtxFLevel3IsLargeFamT (g γ : VExpr) : VExpr :=
  ∀ₒ i, ∀ₒ A, lookT g.lift.lift i =ₒ S A →ₒ flevelT A γ.lift.lift =ₒ lit 3 →ₒ isLargeFamT A =ₒ zero

@[obj_simp] theorem CtxFLevel3IsLargeFamT_liftN {g γ : VExpr} {m k : Nat} :
    (CtxFLevel3IsLargeFamT g γ).liftN m k = CtxFLevel3IsLargeFamT (g.liftN m k) (γ.liftN m k) := by
  simp only [CtxFLevel3IsLargeFamT, all_liftN_nr, imp_liftN, EqN_liftN, lookT_liftN, S_liftN_nr,
    flevelT_liftN, lit_liftN, isLargeFamT_liftN, zero_liftN, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] theorem CtxFLevel3IsLargeFamT_inst {g γ x : VExpr} {k : Nat} :
    (CtxFLevel3IsLargeFamT g γ).inst x k = CtxFLevel3IsLargeFamT (g.inst x k) (γ.inst x k) := by
  simp only [CtxFLevel3IsLargeFamT, all_inst_nr, imp_inst, EqN_inst, lookT_inst, S_inst_nr,
    flevelT_inst, lit_inst, isLargeFamT_inst, zero_inst, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

theorem CtxFLevel3IsLargeFamT_ty {g γ : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) :
    env.HasType Γ (CtxFLevel3IsLargeFamT g γ) (.sort .zero) := by
  unfold CtxFLevel3IsLargeFamT; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine CtxFLevel3IsLargeFamT_ty ?_ ?_) <;> otype))

theorem CtxFLevel3IsLargeFamT_zero {γ : VExpr} (hγ : Tm env Γ γ) :
    Thm env Γ (CtxFLevel3IsLargeFamT zero γ) := by
  unfold CtxFLevel3IsLargeFamT; ointro_c; ointro_c; ointro_c hlk; ointro_c _hf3
  olift_c hlk
  orw_ [lookT_zero (by otype)] at hlk
  exact Thm.exfalso ((succ_ne_zero (by otype : Tm env _ (.bvar 2))).mp (osymm hlk)) (by otype)

theorem CtxFLevel3IsLargeFamT_cons {g γ D : VExpr} (hg : Tm env Γ g) (hγ : Tm env Γ γ) (hD : Tm env Γ D)
    (hok : Thm env Γ (CtxFLevel3IsLargeFamT g γ))
    (hDf3 : Thm env Γ (flevelT D γ =ₒ lit 3 →ₒ isLargeFamT D =ₒ zero)) :
    Thm env Γ (CtxFLevel3IsLargeFamT (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))) := by
  unfold CtxFLevel3IsLargeFamT; ointro_c; ointro_c; ointro_c hlk; ointro_c hf3
  -- ctx: 0: hf3, 1: hlk, 2: A, 3: i
  refine cases_zero_succ (by otype : Tm env _ (.bvar 3)) (by otype) ?_ ?_
  · ointro_c hi0
    olift_c hlk; olift_c hf3; olift_c hDf3
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hi0
    have hD5 : Tm env Γc D.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat hD))))
    have hg5 : Tm env Γc g.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat hg))))
    have hγ5 : Tm env Γc γ.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat hγ))))
    orw_ [hi0, lookT_cons_zero hD5 hg5] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp hlk
    orw_ [← hAeq, flevelT_lift1_zero hD5 (by otype) hγ5] at hf3
    orw_ [← hAeq, isLargeFamT_liftT (litTy 1) hD5 Obj.zeroTy, hDf3.mp hf3]
  · ointro_c; ointro_c hiS
    olift_c hlk; olift_c hf3; olift_c hok
    orw_ [hiS] at hlk
    refine cases_zero_succ (by otype : Tm env _ (lookT g.lift.lift.lift.lift.lift.lift (.bvar 1))) (by otype) ?_ ?_
    · ointro_c hv0
      olift_c hlk
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hv0
      have hD7 : Tm env Γc D.lift.lift.lift.lift.lift.lift.lift :=
        weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hD))))))
      have hg7 : Tm env Γc g.lift.lift.lift.lift.lift.lift.lift :=
        weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hg))))))
      have hz := lookT_cons_succ_zero hD7 hg7 (by otype) hv0
      have hbot := (succ_ne_zero (by otype : Tm env Γc (.bvar 5))).mp (otrans (osymm hlk) hz)
      exact Thm.exfalso hbot (by otype)
    · ointro_c; ointro_c hvS
      olift_c hlk; olift_c hf3; olift_c hok
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hvS
      have hD8 : Tm env Γc D.lift.lift.lift.lift.lift.lift.lift.lift :=
        weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hD)))))))
      have hg8 : Tm env Γc g.lift.lift.lift.lift.lift.lift.lift.lift :=
        weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hg)))))))
      have hγ8 : Tm env Γc γ.lift.lift.lift.lift.lift.lift.lift.lift :=
        weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hγ)))))))
      have hcs := lookT_cons_succ_succ hD8 hg8 (by otype) (by otype) hvS
      have hAeq := (succ_inj (by otype) (by otype)).mp (otrans (osymm hcs) hlk)
      orw_ [← hAeq, flevelT_lift1_zero (by otype) (by otype) hγ8] at hf3
      have s := Thm.allE (Thm.allE hok (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 1)); onorm_c at s
      orw_ [← hAeq, isLargeFamT_liftT (litTy 1) (by otype) Obj.zeroTy, (s.mp hvS).mp hf3]

private def flevel3FamP (g _e1 _e2 T : VExpr) : VExpr :=
  CtxSortsOKT g →ₒ ∀ₒ γ, FLevelOKT g.lift γ →ₒ CtxFLevel3IsLargeFamT g.lift γ →ₒ
    flevelT T.lift γ =ₒ lit 3 →ₒ isLargeFamT T.lift =ₒ zero

@[obj_simp] private theorem flevel3FamP_liftN (g e1 e2 T : VExpr) (n k : Nat) :
    (flevel3FamP g e1 e2 T).liftN n k = flevel3FamP (g.liftN n k) (e1.liftN n k) (e2.liftN n k) (T.liftN n k) := by
  simp only [flevel3FamP, imp_liftN, CtxSortsOKT_liftN, all_liftN_nr, FLevelOKT_liftN,
    CtxFLevel3IsLargeFamT_liftN, EqN_liftN, flevelT_liftN, lit_liftN, isLargeFamT_liftN, zero_liftN,
    VExpr_lift_nr, liftN_lift_succ, VExpr.liftN, liftVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] private theorem flevel3FamP_inst (g e1 e2 T x : VExpr) (k : Nat) :
    (flevel3FamP g e1 e2 T).inst x k = flevel3FamP (g.inst x k) (e1.inst x k) (e2.inst x k) (T.inst x k) := by
  simp only [flevel3FamP, imp_inst, CtxSortsOKT_inst, all_inst_nr, FLevelOKT_inst,
    CtxFLevel3IsLargeFamT_inst, EqN_inst, flevelT_inst, lit_inst, isLargeFamT_inst, zero_inst,
    VExpr_lift_nr, inst_lift_succ, VExpr.inst, instVar, Nat.zero_lt_succ, ite_true]

private theorem le1T_ne_three {Δ : List VExpr} {u : VExpr} (hu : Tm env Δ u)
    (hle : Thm env Δ (le1T u =ₒ zero)) (h3 : Thm env Δ (levT u =ₒ lit 3)) : Thm env Δ falseS := by
  have hd := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp hle
  refine Thm.disjEH (by otype) (by otype) (by otype) hd
    (fun h1 => by
      olift_c h3; onorm_c at h1 ⊢
      ohave h13 : (lit 1 =ₒ lit 3) := otrans (osymm h1) h3
      exact (succ_ne_zero (litTy 1)).mp (osymm ((succ_inj Obj.zeroTy (litTy 2)).mp h13)))
    (fun h2 => by
      olift_c h3; onorm_c at h2 ⊢
      ohave h23 : (lit 2 =ₒ lit 3) := otrans (osymm h2) h3
      have h12 := (succ_inj (litTy 1) (litTy 2)).mp h23
      exact (succ_ne_zero Obj.zeroTy).mp (osymm ((succ_inj Obj.zeroTy (litTy 1)).mp h12)))

private theorem levT_ge1_of_le1_nat {Δ : List VExpr} {u : VExpr} (hu : Tm env Δ u)
    (hle : Thm env Δ (le1T u =ₒ zero)) : Thm env Δ (lit 1 ≤ₒ levT u) := by
  have hd := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT hu)).mp hle
  refine Thm.disjEH (by otype) (by otype) (by otype) hd
    (fun h1 => by onorm_c at h1 ⊢; orw_ [h1]; exact le_refl (litTy 1))
    (fun h2 => by onorm_c at h2 ⊢; orw_ [h2]; exact le_succ (litTy 1))

private theorem flevelT_sort_eq_succ_nat {Δ : List VExpr} {u γ : VExpr}
    (hu : Tm env Δ u) (hγ : Tm env Δ γ) (hle : Thm env Δ (le1T u =ₒ zero)) :
    Thm env Δ (flevelT (tagT 7 1 u) γ =ₒ S (levT u)) := by
  have hadd2 : Thm env Δ (add (sub (levT u) (lit 1)) (lit 2) =ₒ S (S (sub (levT u) (lit 1)))) := by
    show Thm env Δ (add (sub (levT u) (lit 1)) (S (S zero)) =ₒ S (S (sub (levT u) (lit 1))))
    orw_ [add_succ (by otype) (STy Obj.zeroTy), add_succ (by otype) Obj.zeroTy, add_zero (by otype)]
  orw_ [flevelT_sort hu hγ, hadd2, succ_sub_one_of_pos (by otype) (levT_ge1_of_le1_nat hu hle)]

private theorem flevelT_inst_zero_nat {Δ : List VExpr} {B a γ : VExpr}
    (hB : Tm env Δ B) (ha : Tm env Δ a) (hγ : Tm env Δ γ) :
    Thm env Δ (flevelT (instT B a zero) γ =ₒ flevelT B (S (pair (flevelT a γ) γ))) := by
  have h := (flevelT_instT (env := env)).weak0 (Γ := Δ)
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE h hB) ha) Obj.zeroTy)
    (by otype : Tm env Δ (S (pair (flevelT a γ) γ)))
  onorm_c at s
  have hprem : Thm env Δ (nthLvlT zero (S (pair (flevelT a γ) γ)) =ₒ flevelT a (tlL (dropLvlT zero (S (pair (flevelT a γ) γ))))) := by
    orw_ [nthLvlT_zero_cons (by otype) hγ, dropLvlT_zero (by otype), tlL_cons (by otype) hγ]
  have res := s.mp hprem
  orw_ [delLvlT_zero_cons (by otype) hγ] at res
  exact res

/-- Every `BDeriv natT` judgment whose type `T` has `flevelT T γ = 3` (under `CtxSortsOKT`,
`FLevelOKT`, and `CtxFLevel3IsLargeFamT`) satisfies `isLargeFamT T = 0` (`T` is a small-domain
`Type 0`-family). -/
theorem bdefeq_flevel3_isLargeFamT_nat {g e1 e2 T γ : VExpr}
    (hg : Tm env Γ g) (he1 : Tm env Γ e1) (he2 : Tm env Γ e2) (hT : Tm env Γ T) (hγ : Tm env Γ γ)
    (hd : Thm env Γ (BDeriv natT g e1 e2 T))
    (hcs : Thm env Γ (CtxSortsOKT g)) (hfl : Thm env Γ (FLevelOKT g γ))
    (hc3 : Thm env Γ (CtxFLevel3IsLargeFamT g γ))
    (hf3 : Thm env Γ (flevelT T γ =ₒ lit 3)) :
    Thm env Γ (isLargeFamT T =ₒ zero) := by
  have hPty : ∀ {Δ g e1 e2 T}, Tm env Δ g → Tm env Δ e1 → Tm env Δ e2 → Tm env Δ T →
      env.HasType Δ (flevel3FamP g e1 e2 T) (.sort .zero) := fun _ _ _ _ => by unfold flevel3FamP; otype
  have hP := BDeriv.ind flevel3FamP hPty flevel3FamP_liftN flevel3FamP_inst
    -- 0: bvar
    (fun {Δ g i A} hg hi hA hlk => by
      unfold flevel3FamP; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c hc3; ointro_c hf3
      olift_c hlk; olift_c hc3
      have s := Thm.allE (Thm.allE hc3 (by otype : Tm env _ (i.lift.lift.lift.lift.lift)))
        (by otype : Tm env _ (A.lift.lift.lift.lift.lift)); onorm_c at s
      exact (s.mp hlk).mp hf3)
    -- 1: symm
    (fun _ _ _ _ _ ih => ih)
    -- 2: trans
    (fun _ _ _ _ _ _ _ ih1 _ => ih1)
    -- 3: sortDF
    (fun {Δ _ l1 _} _ hl1 _ h1 _ => by
      unfold flevel3FamP; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc3; ointro_c _hf3
      olift_c h1
      ohave hs : (isLargeFamT (tagT 7 1 (tagT 4 1 (l1.lift.lift.lift.lift.lift))) =ₒ
          eqzT (levT (tagT 4 1 (l1.lift.lift.lift.lift.lift))) (lit 2)) := isLargeFamT_sort (by otype)
      ohave hlv : (levT (tagT 4 1 (l1.lift.lift.lift.lift.lift)) =ₒ lit 2) := by
        orw_ [levT_succ (by otype), h1, ifzT_eq_succ (litTy 1) Obj.zeroTy Obj.zeroTy (STy (litTy 1)) (Thm.refl (litTy 1))]
        exact Thm.refl (litTy 2)
      orw_ [hs, hlv, eqzT_refl (litTy 2)])
    -- 4: constDF
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_constDF_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k l1 _ hl1 _ hle1 _ _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [flevel3FamP_liftN]; unfold flevel3FamP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc3; ointro_c hf3
          olift_c hA'; olift_c hle1
          orw_ [hA', flevelT_recTyT (by otype) (by otype : Tm env _ (.bvar 3)) hle1] at hf3
          exact Thm.exfalso (le1T_ne_three (by otype) hle1 hf3) (by otype))
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [flevel3FamP_liftN]; unfold flevel3FamP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc3; ointro_c hf3
          olift_c hA'
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
          have hT := flevelT_of_expr (.forallE nat nat) [] (by simp [nat, VExpr.ClosedN]) (by simp [nat, ConstLevelsWF]) (by otype : Tm env Γc (.bvar 3))
          have hvT : Friedman.flevel [] (.forallE nat nat) = 2 := rfl
          rw [hvT] at hT; simp only [consLits, numT] at hT
          orw_ [hA', hT] at hf3
          have h12 := (succ_inj (litTy 1) (litTy 2)).mp hf3
          exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp (osymm ((succ_inj Obj.zeroTy (litTy 1)).mp h12))) (by otype))
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [flevel3FamP_liftN]; unfold flevel3FamP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc3; ointro_c hf3
          olift_c hA'
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
          have hT := flevelT_of_expr nat [] trivial (by simp [nat, ConstLevelsWF]) (by otype : Tm env Γc (.bvar 3))
          have hvT : Friedman.flevel [] nat = 2 := rfl
          rw [hvT] at hT; simp only [consLits, numT] at hT
          orw_ [hA', hT] at hf3
          have h12 := (succ_inj (litTy 1) (litTy 2)).mp hf3
          exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp (osymm ((succ_inj Obj.zeroTy (litTy 1)).mp h12))) (by otype))
        (fun Δ' k _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [flevel3FamP_liftN]; unfold flevel3FamP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc3; ointro_c _hf3
          olift_c hA'
          orw_ [hA', numT_enc_sort (.succ .zero)]
          ohave hs : (isLargeFamT (tagT 7 1 (numT (encLevel (.succ .zero)))) =ₒ
              eqzT (levT (numT (encLevel (.succ .zero)))) (lit 2)) := isLargeFamT_sort (by otype)
          ohave hlv : (levT (numT (encLevel (.succ .zero))) =ₒ lit 2) := by
            have h1 : encLevel (.succ .zero) = 1 := rfl
            rw [h1]
            ohave h1t : (tagT 4 1 zero =ₒ lit 1) := by unfold tagT; orw_ [mul_zero, zero_add]
            orw_ [numT_lit 1, ← h1t, levT_succ Obj.zeroTy, levT_zero]
            rw [lit_eq_succ (j := 0)]; exact ifzT_succ Obj.zeroTy Obj.zeroTy (litTy 2)
          orw_ [hs, hlv, eqzT_refl (litTy 2)]))
    -- 5: appDF
    (fun {Δ g D B f1 f2 a1 a2} hg hD hB _ _ ha1 _ _ hda ih1 _ => by
      unfold flevel3FamP at ih1 ⊢
      ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hc3; ointro_c hf3
      olift_c ih1; olift_c hcs; olift_c hfl; olift_c hc3; olift_c hda
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
      have ha_ty := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 3)) hda hcs hfl).2
      ohave ha_sub : (flevelT (a1.lift.lift.lift.lift.lift) (.bvar 3) =ₒ sub (flevelT (D.lift.lift.lift.lift.lift) (.bvar 3)) (lit 1)) := by
        orw_ [← ha_ty, sub_one_succ (by otype)]
      ohave hpi3 : (flevelT (tagT 7 5 (pair (D.lift.lift.lift.lift.lift) (B.lift.lift.lift.lift.lift))) (.bvar 3) =ₒ lit 3) := by
        orw_ [flevelT_forallE (by otype) (by otype) (by otype), ← ha_sub, ← flevelT_inst_zero_nat (by otype) (by otype) (by otype)]
        exact hf3
      have s1 := Thm.allE (ih1.mp hcs) (by otype : Tm env Γc (.bvar 3)); onorm_c at s1
      have hpi_lf := ((s1.mp hfl).mp hc3).mp hpi3
      ohave hp : (isLargeFamT (add (mul (lit 7) (pair (D.lift.lift.lift.lift.lift) (B.lift.lift.lift.lift.lift))) (lit 5)) =ₒ
          add (NoLargeSortT (D.lift.lift.lift.lift.lift)) (isLargeFamT (B.lift.lift.lift.lift.lift))) :=
        isLargeFamT_pi (by otype) (by otype)
      orw_ [hp] at hpi_lf
      obtain ⟨_, hBlf⟩ := add_eq_zero_iff_both (by otype) (by otype) hpi_lf
      have ha_ns := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hda)
      exact isLargeFamT_instT (by otype) (by otype) Obj.zeroTy hBlf ha_ns)
    -- 6: lamDF
    (fun {Δ g u D1 D2 b1 b2 B} hg hu hD1 hD2 _ _ hB hdD _ _ ihb => by
      unfold flevel3FamP at ihb ⊢
      ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hc3; ointro_c hf3
      olift_c ihb; olift_c hcs; olift_c hfl; olift_c hc3; olift_c hdD
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
      have hD_ty := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 3)) hdD hcs hfl).2
      have hDs := bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdD hcs
      have hD1s := Thm.conjE1 (by otype) (by otype) hDs
      have hus := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hDs)
      orw_ [sortsOKT_sort (by otype)] at hus
      orw_ [flevelT_sort_eq_succ_nat (by otype) (by otype) hus] at hD_ty
      have hD_lev := (succ_inj (by otype) (by otype)).mp hD_ty
      ohave hD1_ge : (lit 1 ≤ₒ flevelT (D1.lift.lift.lift.lift.lift) (.bvar 3)) := by
        orw_ [hD_lev]; exact levT_ge1_of_le1_nat (by otype) hus
      have hcs' := CtxSortsOKT_cons (by otype) (by otype) hcs hD1s
      have hfl' := FLevelOKT_cons (by otype) (by otype) (by otype) hfl hD1_ge
      ohave hDf3 : (flevelT (D1.lift.lift.lift.lift.lift) (.bvar 3) =ₒ lit 3 →ₒ isLargeFamT (D1.lift.lift.lift.lift.lift) =ₒ zero) := by
        ointro_c h3
        let hyp := (flevelT (D1.lift.lift.lift.lift.lift) (.bvar 3) =ₒ lit 3)
        have hD_lev' : Thm env (hyp :: Γc) _ := hD_lev.weak (A := hyp)
        have hus' : Thm env (hyp :: Γc) _ := hus.weak (A := hyp)
        onorm_c at hD_lev' hus'
        orw_ [hD_lev'] at h3
        exact Thm.exfalso (le1T_ne_three (by otype) hus' h3) (by otype)
      have hc3' := CtxFLevel3IsLargeFamT_cons (by otype) (by otype) (by otype) hc3 hDf3
      orw_ [flevelT_forallE (by otype) (by otype) (by otype)] at hf3
      have sb := Thm.allE (ihb.mp hcs') (by otype : Tm env Γc (S (pair (sub (flevelT (D1.lift.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (.bvar 3))))
      onorm_c at sb
      have hBlf := ((sb.mp hfl').mp hc3').mp hf3
      have hD_ns := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hdD)
      ohave hp : (isLargeFamT (add (mul (lit 7) (pair (D1.lift.lift.lift.lift.lift) (B.lift.lift.lift.lift.lift))) (lit 5)) =ₒ
          add (NoLargeSortT (D1.lift.lift.lift.lift.lift)) (isLargeFamT (B.lift.lift.lift.lift.lift))) :=
        isLargeFamT_pi (by otype) (by otype)
      orw_ [hp, hD_ns, hBlf, add_zero])
    -- 7: forallEDF
    (fun {Δ _ u v _ _ _ _} _ hu hv _ _ _ _ hlu hlv _ _ _ _ => by
      unfold flevel3FamP; ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc3; ointro_c hf3
      olift_c hlu; olift_c hlv
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
      have him_le1 := le1T_imax_of_le1 (by otype) (by otype) hlu hlv
      have hd := (Thm.iffE1 (by otype) (by otype) (le1T_iff_levT (by otype : Tm env Γc (tagT 4 3 (pair (u.lift.lift.lift.lift.lift) (v.lift.lift.lift.lift.lift)))))).mp him_le1
      refine Thm.disjEH (by otype) (by otype) (by otype) hd
        (fun h1 => by
          olift_c hf3; onorm_c at h1 ⊢
          orw_ [flevelT_sort (by otype) (by otype), h1, lit_sub 1 1, zero_add (litTy 2)] at hf3
          have h12 := (succ_inj (litTy 1) (litTy 2)).mp hf3
          exact Thm.exfalso ((succ_ne_zero Obj.zeroTy).mp (osymm ((succ_inj Obj.zeroTy (litTy 1)).mp h12))) (by otype))
        (fun h2 => by
          onorm_c at h2 ⊢
          ohave hs : (isLargeFamT (tagT 7 1 (tagT 4 3 (pair (u.lift.lift.lift.lift.lift.lift) (v.lift.lift.lift.lift.lift.lift)))) =ₒ
              eqzT (levT (tagT 4 3 (pair (u.lift.lift.lift.lift.lift.lift) (v.lift.lift.lift.lift.lift.lift)))) (lit 2)) :=
            isLargeFamT_sort (by otype)
          orw_ [hs, h2, eqzT_refl (litTy 2)]))
    -- 8: defeqDF
    (fun {Δ g u A1 A2 _ _} hg hu hA1 hA2 _ _ hdA _ _ _ => by
      unfold flevel3FamP; ointro_c hcs; ointro_c; ointro_c hfl; ointro_c _hc3; ointro_c hf3
      olift_c hcs; olift_c hfl; olift_c hdA
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
      have hA_fl := bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 3)) hdA hcs hfl
      ohave hA2_ty : (S (flevelT (A2.lift.lift.lift.lift.lift) (.bvar 3)) =ₒ flevelT (tagT 7 1 (u.lift.lift.lift.lift.lift)) (.bvar 3)) := by
        orw_ [← hA_fl.1, hA_fl.2]
      have hus := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
        (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hdA hcs))
      orw_ [sortsOKT_sort (by otype)] at hus
      orw_ [flevelT_sort_eq_succ_nat (by otype) (by otype) hus] at hA2_ty
      have hlev3 := otrans (osymm ((succ_inj (by otype) (by otype)).mp hA2_ty)) hf3
      exact Thm.exfalso (le1T_ne_three (by otype) hus hlev3) (by otype))
    -- 9: beta
    (fun {Δ g D b B a} hg hD _ hB ha _ hda ihb iha => by
      unfold flevel3FamP at ihb iha ⊢
      ointro_c hcs; ointro_c; ointro_c hfl; ointro_c hc3; ointro_c hf3
      olift_c ihb; olift_c iha; olift_c hcs; olift_c hfl; olift_c hc3; olift_c hda
      let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
      have ha_ty := (bdefeq_flevel_nat (by otype) (by otype) (by otype) (by otype) (by otype : Tm env Γc (.bvar 3)) hda hcs hfl).2
      have hDs := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype)
        (bdefeq_sorts_ok_nat (by otype) (by otype) (by otype) (by otype) hda hcs))
      ohave hD1_ge : (lit 1 ≤ₒ flevelT (D.lift.lift.lift.lift.lift) (.bvar 3)) := by
        orw_ [← ha_ty]; exact succ_le_succ Obj.zeroTy (by otype) (zero_le (by otype))
      ohave ha_sub : (flevelT (a.lift.lift.lift.lift.lift) (.bvar 3) =ₒ sub (flevelT (D.lift.lift.lift.lift.lift) (.bvar 3)) (lit 1)) := by
        orw_ [← ha_ty, sub_one_succ (by otype)]
      have hcs' := CtxSortsOKT_cons (by otype) (by otype) hcs hDs
      have hfl' := FLevelOKT_cons (by otype) (by otype) (by otype) hfl hD1_ge
      have sa := Thm.allE (iha.mp hcs) (by otype : Tm env Γc (.bvar 3)); onorm_c at sa
      have hDf3 := (sa.mp hfl).mp hc3
      have hc3' := CtxFLevel3IsLargeFamT_cons (by otype) (by otype) (by otype) hc3 hDf3
      orw_ [flevelT_inst_zero_nat (by otype) (by otype) (by otype), ha_sub] at hf3
      have sb := Thm.allE (ihb.mp hcs') (by otype : Tm env Γc (S (pair (sub (flevelT (D.lift.lift.lift.lift.lift) (.bvar 3)) (lit 1)) (.bvar 3))))
      onorm_c at sb
      have hBlf := ((sb.mp hfl').mp hc3').mp hf3
      have ha_ns := Thm.conjE1 (by otype) (by otype) (bdefeq_NoLargeSortT_nat (by otype) (by otype) (by otype) (by otype) hda)
      exact isLargeFamT_instT (by otype) (by otype) Obj.zeroTy hBlf ha_ns)
    -- 10: eta
    (fun _ _ _ _ _ ihe => ihe)
    -- 11: proofIrrel
    (fun _ _ _ _ _ _ _ _ ih1 _ => ih1)
    -- 12: extra
    (fun {Δ c g e1 e2 A} hc hg he1 he2 hA htag hcert hleaf hj =>
      nat_extra_elim hc hg he1 he2 hA (hPty hg he1 he2 hA) htag hcert hleaf hj
        (fun Δ' k u hu hle1 _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [flevel3FamP_liftN]; unfold flevel3FamP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc3; ointro_c hf3
          olift_c hA'; olift_c hle1
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
          have h3 := (flevelT_iotaSuccT (by otype) (by otype : Tm env Γc (.bvar 3)) hle1).2.2
          orw_ [hA', h3] at hf3
          exact Thm.exfalso (le1T_ne_three (by otype) hle1 hf3) (by otype))
        (fun Δ' k u hu hle1 _ _ hA' _ wkT _ => by
          have _hg := wkT hg; have _hA := wkT hA
          rw [flevel3FamP_liftN]; unfold flevel3FamP
          ointro_c _hcs; ointro_c; ointro_c _hfl; ointro_c _hc3; ointro_c hf3
          olift_c hA'; olift_c hle1
          let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hf3
          have h3 := (flevelT_iotaZeroT (by otype) (by otype : Tm env Γc (.bvar 3)) hle1).2.2
          orw_ [hA', h3] at hf3
          exact Thm.exfalso (le1T_ne_three (by otype) hle1 hf3) (by otype)))
    hg he1 he2 hT hd
  have s := Thm.allE (hP.mp hcs) hγ; onorm_c at s
  exact ((s.mp hfl).mp hc3).mp hf3

end PredLaws

end Incomplete.RealizeObj
