module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.RealizeObjSub
public import Incomplete.Int.FriedmanObj

/-!
# Object-level Kleene realizability translation (`RealizeObj`)

Defines the internalized 1-track impredicative Kleene realizability compiler `krRzT`
inside any `ObjEnv env` (in particular `bounded natEnv`), returning the triple
`pair (pair kr rz) lvl`:

- **Builders & state packing**: `packSt`, `stγ`/`stK`/`stR`/`stV`/`stSh`, `extSt`,
  `packSt`, `extSt`, and the 4 Pi-type realizability
  builders `krPiPropSmallT`, `krPiPropLargeT`, `rzPiSmallT`, `rzPiLargeT`, with
  target `liftT`/`instT` commutation laws;
- **Simultaneous translator `krRzT`** (single `SRec.srecFn` on `e`) with accessors
  `krT`, `rzT`, `krLevelT`, unfolding theorem `krRzT_unfold`, and all 7 constructor
  equations (including large-domain beta-reduction in `.app` and clamping `rz`/`lvl`
  for `flevel ≤ 1`);
- **Large-type stability**: `isLargeT_lift1` and `isLargeT_inst`;
- **Closed exactness**: `krT_of_expr` for closed `VExpr`s with no large-domain lambdas,
  giving `krT (numT (encExpr X₀)) 0 0 0 0 0 =ₒ numT (encExpr (Realize.kr [] [] X₀))`.
-/

@[expose] public section

namespace Incomplete.RealizeObj
open Lean4Lean
open Obj hiding tlL appT appT_liftN appT_inst
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct FriedmanObj FriedmanSound Realize

/-! ### Part 1: State packing, sentinel lambdas, and Pi-type realizability builders -/

/-- Pack `(γ, σk, σr, σv, sh)` into a single `Nat` state argument for `srecFn`. -/
def packSt (γ σk σr σv sh : VExpr) : VExpr :=
  pair γ (pair σk (pair σr (pair σv sh)))

def stγ (st : VExpr) : VExpr := fst st
def stK (st : VExpr) : VExpr := fst (snd st)
def stR (st : VExpr) : VExpr := fst (snd (snd st))
def stV (st : VExpr) : VExpr := fst (snd (snd (snd st)))
def stSh (st : VExpr) : VExpr := snd (snd (snd (snd st)))

/-- Extend state `st` under a source binder of domain `D`. -/
def extSt (D st : VExpr) : VExpr :=
  let γ := stγ st
  let kD := sub (flevelT D γ) (lit 1)
  packSt (S (pair kD γ))
    (S (pair (bvarE zero) (liftListT (lit 1) zero (stK st))))
    (S (pair truePredCode (liftListT (lit 1) zero (stR st))))
    (S (pair param0Code (stV st)))
    (S (stSh st))

/-- `kr (∀ D B)` when `flevel B = 1` and `flevel D ≤ 1`. -/
noncomputable def krPiPropSmallT (kD kB : VExpr) : VExpr :=
  lamE natCode (allE (impE
    (EvT (liftT (lit 2) kD zero) (bvarE zero))
    (EvT (liftT (lit 2) (instT kB trueIT zero) zero) (appTT (bvarE (lit 1)) (bvarE zero)))))

/-- `kr (∀ D B)` when `flevel B = 1` and `flevel D ≥ 2`. -/
noncomputable def krPiPropLargeT (kD rD kB : VExpr) : VExpr :=
  lamE natCode (piE (liftT (lit 1) kD zero) (allE (impE
    (EvT (appE (liftT (lit 3) rD zero) (bvarE (lit 1))) (bvarE zero))
    (EvT (liftT (lit 1) (liftT (lit 1) kB (lit 1)) zero) (appTT (bvarE (lit 2)) (bvarE zero))))))

/-- `rz (∀ D B)` when `flevel B ≥ 2` and `flevel D ≤ 1`. -/
noncomputable def rzPiSmallT (kD kB rB : VExpr) : VExpr :=
  lamE (piE trueST kB) (lamE natCode (allE (impE
    (EvT (liftT (lit 3) kD zero) (bvarE zero))
    (EvT (appE (liftT (lit 3) (instT rB trueIT zero) zero) (appE (bvarE (lit 2)) trueIT))
         (appTT (bvarE (lit 1)) (bvarE zero))))))

/-- `rz (∀ D B)` when `flevel B ≥ 2` and `flevel D ≥ 2`. -/
noncomputable def rzPiLargeT (kD rD kB rB : VExpr) : VExpr :=
  lamE (piE kD kB) (lamE natCode (piE (liftT (lit 2) kD zero) (allE (impE
    (EvT (appE (liftT (lit 4) rD zero) (bvarE (lit 1))) (bvarE zero))
    (EvT (appE (liftT (lit 1) (liftT (lit 2) rB (lit 1)) zero) (appE (bvarE (lit 3)) (bvarE (lit 1))))
         (appTT (bvarE (lit 2)) (bvarE zero)))))))

/-- `0` iff `e` is a parametric motive-domain lambda `lamE (piE _ (sortE param0Code)) b`
(which ONLY occurs for `krT` of `iota*T u` (`levT u = 2`) and large `eta`). -/
def isParamMotiveLamT (e : VExpr) : VExpr :=
  add (eqzT (mod 7 e) (lit 4))
    (add (eqzT (mod 7 (fst (div 7 e))) (lit 5))
         (eqzT (snd (div 7 (fst (div 7 e)))) (sortE param0Code)))

/-- Apply `kf` at level `va` to `ka` in `normalApp`: if `kf` is a parametric motive-domain lambda
(`isParamMotiveLamT kf = 0`), instantiate `va` and immediately beta-reduce `instT (snd (div 7 (instL1T kf va))) ka 0`;
otherwise form `appE (instL1T kf va) ka`. -/
noncomputable def applyLargeT (kf va ka : VExpr) : VExpr :=
  ifzT (isParamMotiveLamT kf)
    (instT (snd (div 7 (instL1T kf va))) ka zero)
    (appE (instL1T kf va) ka)

/-- `0` iff large-beta reduction does NOT fire on `appE (lamE D b) a` in `γ`;
positive iff `0 < isLargeT D γ` and (`flevelT D γ = 3 → 2 ≤ flevelT a γ`). -/
noncomputable def isLargeBetaT (D a γ : VExpr) : VExpr :=
  ifzT (isLargeT D γ) zero
    (ifzT (eqzT (flevelT D γ) (lit 3))
      (ifzT (sub (lit 2) (flevelT a γ)) (lit 1) zero)
      (lit 1))

section BuilderSimpTy
variable {n k : Nat} {γ σk σr σv sh st D e f a kD rD kB rB kf va ka t x : VExpr}

@[obj_simp] theorem packSt_liftN : (packSt γ σk σr σv sh).liftN n k =
    packSt (γ.liftN n k) (σk.liftN n k) (σr.liftN n k) (σv.liftN n k) (sh.liftN n k) := by
  simp only [packSt, pair_liftN_nr]
@[obj_simp] theorem packSt_inst : (packSt γ σk σr σv sh).inst x k =
    packSt (γ.inst x k) (σk.inst x k) (σr.inst x k) (σv.inst x k) (sh.inst x k) := by
  simp only [packSt, pair_inst_nr]

@[obj_simp] theorem stγ_liftN : (stγ st).liftN n k = stγ (st.liftN n k) := by simp only [stγ, obj_simp]
@[obj_simp] theorem stγ_inst : (stγ st).inst x k = stγ (st.inst x k) := by simp only [stγ, fst_inst']
@[obj_simp] theorem stK_liftN : (stK st).liftN n k = stK (st.liftN n k) := by simp only [stK, obj_simp]
@[obj_simp] theorem stK_inst : (stK st).inst x k = stK (st.inst x k) := by simp only [stK, fst_inst', snd_inst']
@[obj_simp] theorem stR_liftN : (stR st).liftN n k = stR (st.liftN n k) := by simp only [stR, obj_simp]
@[obj_simp] theorem stR_inst : (stR st).inst x k = stR (st.inst x k) := by simp only [stR, fst_inst', snd_inst']
@[obj_simp] theorem stV_liftN : (stV st).liftN n k = stV (st.liftN n k) := by simp only [stV, obj_simp]
@[obj_simp] theorem stV_inst : (stV st).inst x k = stV (st.inst x k) := by simp only [stV, fst_inst', snd_inst']
@[obj_simp] theorem stSh_liftN : (stSh st).liftN n k = stSh (st.liftN n k) := by simp only [stSh, obj_simp]
@[obj_simp] theorem stSh_inst : (stSh st).inst x k = stSh (st.inst x k) := by simp only [stSh, snd_inst']

@[obj_simp] theorem extSt_liftN : (extSt D st).liftN n k = extSt (D.liftN n k) (st.liftN n k) := by
  simp only [extSt, packSt_liftN, S_liftN, pair_liftN_nr, sub_liftN, flevelT_liftN, lit_liftN,
    bvarE_liftN, zero_liftN, liftListT_liftN, truePredCode_liftN, param0Code_liftN,
    stγ_liftN, stK_liftN, stR_liftN, stV_liftN, stSh_liftN]
@[obj_simp] theorem extSt_inst : (extSt D st).inst x k = extSt (D.inst x k) (st.inst x k) := by
  simp only [extSt, packSt_inst, S_inst_nr, pair_inst_nr, sub_inst, flevelT_inst, lit_inst,
    bvarE_inst, zero_inst, liftListT_inst, truePredCode_inst, param0Code_inst,
    stγ_inst, stK_inst, stR_inst, stV_inst, stSh_inst]

@[obj_simp] theorem krPiPropSmallT_liftN : (krPiPropSmallT kD kB).liftN n k = krPiPropSmallT (kD.liftN n k) (kB.liftN n k) := by
  simp only [krPiPropSmallT, obj_simp]
@[obj_simp] theorem krPiPropSmallT_inst : (krPiPropSmallT kD kB).inst x k = krPiPropSmallT (kD.inst x k) (kB.inst x k) := by
  simp only [krPiPropSmallT, obj_simp]

@[obj_simp] theorem krPiPropLargeT_liftN : (krPiPropLargeT kD rD kB).liftN n k =
    krPiPropLargeT (kD.liftN n k) (rD.liftN n k) (kB.liftN n k) := by
  simp only [krPiPropLargeT, obj_simp]
@[obj_simp] theorem krPiPropLargeT_inst : (krPiPropLargeT kD rD kB).inst x k =
    krPiPropLargeT (kD.inst x k) (rD.inst x k) (kB.inst x k) := by
  simp only [krPiPropLargeT, obj_simp]

@[obj_simp] theorem rzPiSmallT_liftN : (rzPiSmallT kD kB rB).liftN n k =
    rzPiSmallT (kD.liftN n k) (kB.liftN n k) (rB.liftN n k) := by
  simp only [rzPiSmallT, obj_simp]
@[obj_simp] theorem rzPiSmallT_inst : (rzPiSmallT kD kB rB).inst x k =
    rzPiSmallT (kD.inst x k) (kB.inst x k) (rB.inst x k) := by
  simp only [rzPiSmallT, obj_simp]

@[obj_simp] theorem rzPiLargeT_liftN : (rzPiLargeT kD rD kB rB).liftN n k =
    rzPiLargeT (kD.liftN n k) (rD.liftN n k) (kB.liftN n k) (rB.liftN n k) := by
  simp only [rzPiLargeT, obj_simp]
@[obj_simp] theorem rzPiLargeT_inst : (rzPiLargeT kD rD kB rB).inst x k =
    rzPiLargeT (kD.inst x k) (rD.inst x k) (kB.inst x k) (rB.inst x k) := by
  simp only [rzPiLargeT, obj_simp]

@[obj_simp] theorem isParamMotiveLamT_liftN : (isParamMotiveLamT e).liftN n k = isParamMotiveLamT (e.liftN n k) := by
  simp only [isParamMotiveLamT, obj_simp]
@[obj_simp] theorem isParamMotiveLamT_inst : (isParamMotiveLamT e).inst x k = isParamMotiveLamT (e.inst x k) := by
  simp only [isParamMotiveLamT, add_inst, eqzT_inst, mod_inst', fst_inst', snd_inst', div_inst', lit_inst,
    sortE_inst, param0Code_inst]

@[obj_simp] theorem applyLargeT_liftN : (applyLargeT kf va ka).liftN n k = applyLargeT (kf.liftN n k) (va.liftN n k) (ka.liftN n k) := by
  simp only [applyLargeT, obj_simp]
@[obj_simp] theorem applyLargeT_inst : (applyLargeT kf va ka).inst x k = applyLargeT (kf.inst x k) (va.inst x k) (ka.inst x k) := by
  simp only [applyLargeT, ifzT_inst, isParamMotiveLamT_inst, instT_inst, instL1T_inst, snd_inst', div_inst', zero_inst, appE_inst]

@[obj_simp] theorem isLargeBetaT_liftN : (isLargeBetaT D a γ).liftN n k = isLargeBetaT (D.liftN n k) (a.liftN n k) (γ.liftN n k) := by
  simp only [isLargeBetaT, obj_simp]
@[obj_simp] theorem isLargeBetaT_inst : (isLargeBetaT D a γ).inst x k = isLargeBetaT (D.inst x k) (a.inst x k) (γ.inst x k) := by
  simp only [isLargeBetaT, ifzT_inst, isLargeT_inst, eqzT_inst, flevelT_inst, sub_inst, lit_inst, zero_inst]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

theorem packStTy (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) :
    Tm env Γ (packSt γ σk σr σv sh) := by unfold packSt; otype
theorem stγTy (hst : Tm env Γ st) : Tm env Γ (stγ st) := by unfold stγ; otype
theorem stKTy (hst : Tm env Γ st) : Tm env Γ (stK st) := by unfold stK; otype
theorem stRTy (hst : Tm env Γ st) : Tm env Γ (stR st) := by unfold stR; otype
theorem stVTy (hst : Tm env Γ st) : Tm env Γ (stV st) := by unfold stV; otype
theorem stShTy (hst : Tm env Γ st) : Tm env Γ (stSh st) := by unfold stSh; otype
theorem extStTy (hD : Tm env Γ D) (hst : Tm env Γ st) : Tm env Γ (extSt D st) := by
  unfold extSt packSt stγ stK stR stV stSh; otype
theorem krPiPropSmallTTy (hkD : Tm env Γ kD) (hkB : Tm env Γ kB) : Tm env Γ (krPiPropSmallT kD kB) := by
  unfold krPiPropSmallT; otype
theorem krPiPropLargeTTy (hkD : Tm env Γ kD) (hrD : Tm env Γ rD) (hkB : Tm env Γ kB) : Tm env Γ (krPiPropLargeT kD rD kB) := by
  unfold krPiPropLargeT; otype
theorem rzPiSmallTTy (hkD : Tm env Γ kD) (hkB : Tm env Γ kB) (hrB : Tm env Γ rB) : Tm env Γ (rzPiSmallT kD kB rB) := by
  unfold rzPiSmallT; otype
theorem rzPiLargeTTy (hkD : Tm env Γ kD) (hrD : Tm env Γ rD) (hkB : Tm env Γ kB) (hrB : Tm env Γ rB) : Tm env Γ (rzPiLargeT kD rD kB rB) := by
  unfold rzPiLargeT; otype
theorem isParamMotiveLamTTy (he : Tm env Γ e) : Tm env Γ (isParamMotiveLamT e) := by unfold isParamMotiveLamT; otype
theorem applyLargeTTy (hkf : Tm env Γ kf) (hva : Tm env Γ va) (hka : Tm env Γ ka) : Tm env Γ (applyLargeT kf va ka) := by
  unfold applyLargeT isParamMotiveLamT; otype
theorem isLargeBetaTTy (hD : Tm env Γ D) (ha : Tm env Γ a) (hγ : Tm env Γ γ) : Tm env Γ (isLargeBetaT D a γ) := by
  unfold isLargeBetaT; otype

end Ty
end BuilderSimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine packStTy ?_ ?_ ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine stγTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine stKTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine stRTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine stVTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine stShTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine extStTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine krPiPropSmallTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine krPiPropLargeTTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine rzPiSmallTTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine rzPiLargeTTy ?_ ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine isParamMotiveLamTTy ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine applyLargeTTy ?_ ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine isLargeBetaTTy ?_ ?_ ?_) <;> otype))

section BuilderLemmas
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

theorem stγ_pack {γ σk σr σv sh : VExpr} (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) : Thm env Γ (stγ (packSt γ σk σr σv sh) =ₒ γ) := by
  unfold stγ packSt; exact fst_pair hγ (by otype)

theorem stK_pack {γ σk σr σv sh : VExpr} (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) : Thm env Γ (stK (packSt γ σk σr σv sh) =ₒ σk) := by
  unfold stK packSt; orw_ [snd_pair hγ (by otype), fst_pair hσk (by otype)]

theorem stR_pack {γ σk σr σv sh : VExpr} (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) : Thm env Γ (stR (packSt γ σk σr σv sh) =ₒ σr) := by
  unfold stR packSt; orw_ [snd_pair hγ (by otype), snd_pair hσk (by otype), fst_pair hσr (by otype)]

theorem stV_pack {γ σk σr σv sh : VExpr} (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) : Thm env Γ (stV (packSt γ σk σr σv sh) =ₒ σv) := by
  unfold stV packSt; orw_ [snd_pair hγ (by otype), snd_pair hσk (by otype), snd_pair hσr (by otype), fst_pair hσv hsh]

theorem stSh_pack {γ σk σr σv sh : VExpr} (hγ : Tm env Γ γ) (hσk : Tm env Γ σk) (hσr : Tm env Γ σr)
    (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) : Thm env Γ (stSh (packSt γ σk σr σv sh) =ₒ sh) := by
  unfold stSh packSt; orw_ [snd_pair hγ (by otype), snd_pair hσk (by otype), snd_pair hσr (by otype), snd_pair hσv hsh]

theorem extSt_pack {D γ σk σr σv sh : VExpr} (hD : Tm env Γ D) (hγ : Tm env Γ γ) (hσk : Tm env Γ σk)
    (hσr : Tm env Γ σr) (hσv : Tm env Γ σv) (hsh : Tm env Γ sh) :
    Thm env Γ (extSt D (packSt γ σk σr σv sh) =ₒ
      packSt (S (pair (sub (flevelT D γ) (lit 1)) γ))
        (S (pair (bvarE zero) (liftListT (lit 1) zero σk)))
        (S (pair truePredCode (liftListT (lit 1) zero σr)))
        (S (pair param0Code σv)) (S sh)) := by
  unfold extSt
  orw_ [stγ_pack hγ hσk hσr hσv hsh, stK_pack hγ hσk hσr hσv hsh, stR_pack hγ hσk hσr hσv hsh,
    stV_pack hγ hσk hσr hσv hsh, stSh_pack hγ hσk hσr hσv hsh]

theorem cases_lt7_h {r P : VExpr} (hr : Tm env Γ r) (hlt : Thm env Γ (r <ₒ lit 7))
    (hP : env.HasType Γ P (.sort .zero))
    (h0 : Thm env ((r =ₒ lit 0) :: Γ) (r.lift =ₒ lit 0) → Thm env ((r =ₒ lit 0) :: Γ) P.lift)
    (h1 : Thm env ((r =ₒ lit 1) :: Γ) (r.lift =ₒ lit 1) → Thm env ((r =ₒ lit 1) :: Γ) P.lift)
    (h2 : Thm env ((r =ₒ lit 2) :: Γ) (r.lift =ₒ lit 2) → Thm env ((r =ₒ lit 2) :: Γ) P.lift)
    (h3 : Thm env ((r =ₒ lit 3) :: Γ) (r.lift =ₒ lit 3) → Thm env ((r =ₒ lit 3) :: Γ) P.lift)
    (h4 : Thm env ((r =ₒ lit 4) :: Γ) (r.lift =ₒ lit 4) → Thm env ((r =ₒ lit 4) :: Γ) P.lift)
    (h5 : Thm env ((r =ₒ lit 5) :: Γ) (r.lift =ₒ lit 5) → Thm env ((r =ₒ lit 5) :: Γ) P.lift)
    (h6 : Thm env ((r =ₒ lit 6) :: Γ) (r.lift =ₒ lit 6) → Thm env ((r =ₒ lit 6) :: Γ) P.lift) :
    Thm env Γ P := by
  have step : ∀ (k : Nat),
      Thm env Γ (r =ₒ lit k →ₒ P) →
      Thm env Γ (r <ₒ lit k →ₒ P) → Thm env Γ (r <ₒ lit (k + 1) →ₒ P) := fun k heq' hltprev =>
    Thm.introH (by otype) fun hlt' =>
      let hlt'' : Thm env ((r <ₒ lit (k + 1)) :: Γ) (r.lift <ₒ S (lit k)) :=
        by simpa only [VExpr_lift_nr, obj_simp, lit_eq_succ (j := k)] using hlt'
      Thm.disjEH (by otype) (by otype) hP.weak
        (eq_or_lt_of_le (weakNat hr) (litTy k) (le_of_succ_le_succ (weakNat hr) (litTy k) hlt''))
        (fun he => (by simpa only [VExpr_lift_nr, obj_simp] using heq'.weak.weak : Thm env _ (r.lift.lift =ₒ lit k →ₒ P.lift.lift)).mp (by simpa only [VExpr_lift_nr, obj_simp] using he))
        (fun hl => (by simpa only [VExpr_lift_nr, obj_simp] using hltprev.weak.weak : Thm env _ (r.lift.lift <ₒ lit k →ₒ P.lift.lift)).mp (by simpa only [VExpr_lift_nr, obj_simp] using hl))
  have mkImp : ∀ (k : Nat),
      (Thm env ((r =ₒ lit k) :: Γ) (r.lift =ₒ lit k) → Thm env ((r =ₒ lit k) :: Γ) P.lift) →
      Thm env Γ (r =ₒ lit k →ₒ P) := fun k f =>
    Thm.introH (EqNTy hr (litTy k)) fun hk => f (by simpa only [VExpr_lift_nr, obj_simp] using hk)
  have hlt0 : Thm env Γ (r <ₒ lit 0 →ₒ P) :=
    Thm.introH (by otype) fun h => Thm.exfalso (not_lt_zero (weakNat hr) (by simpa only [VExpr_lift_nr, obj_simp] using h)) hP.weak
  exact (step 6 (mkImp 6 h6) (step 5 (mkImp 5 h5) (step 4 (mkImp 4 h4)
    (step 3 (mkImp 3 h3) (step 2 (mkImp 2 h2) (step 1 (mkImp 1 h1) (step 0 (mkImp 0 h0) hlt0))))))).mp hlt

/-- `liftT` preserves the outer expression tag (`mod 7`). -/
theorem mod7_liftT_c :
    Thm env [] (∀ₒ e, ∀ₒ m, ∀ₒ k, mod 7 (liftT m e k) =ₒ mod 7 e) := by
  refine expr_ind (Γ := [])
    (P := ∀ₒ m, ∀ₒ k, mod 7 (liftT m (.bvar 2) k) =ₒ mod 7 (.bvar 2))
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c
    have hmb : Thm env [nat, nat, nat] (mod 7 (add (mul (lit 7) (.bvar 2)) zero) =ₒ zero) :=
      mod_tag (k := 7) (by decide) (by otype) Obj.zeroTy (lit_lt (by decide : 0 < 7))
    orw_ [add_zero] at hmb
    refine Thm.disjEH (by otype) (by otype) (by otype)
      (lt_or_ge (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 0)))
      (fun hl => by
        olift_c hmb; onorm_c at hl ⊢
        orw_ [liftT_bvar_lt (by otype) (by otype) (by otype) hl, hmb])
      (fun hg => by
        olift_c hmb; onorm_c at hg ⊢
        have hm2 : Thm env _ (mod 7 (add (mul (lit 7) (add (.bvar 2) (.bvar 3))) zero) =ₒ zero) :=
          mod_tag (k := 7) (by decide) (by otype : Tm env ((.bvar 0 ≤ₒ .bvar 2) :: [nat, nat, nat]) (add (.bvar 2) (.bvar 3))) Obj.zeroTy (lit_lt (by decide : 0 < 7))
        orw_ [add_zero] at hm2
        orw_ [liftT_bvar_ge (by otype) (by otype) (by otype) hg, hm2, hmb])
  · onorm_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_sort]
  · onorm_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_const]
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c; ointro_c
    orw_ [liftT_app, mod_tag (k := 7) (by decide) (by otype) (litTy 3) (lit_lt (by decide : 3 < 7)),
      mod_tag (k := 7) (by decide) (by otype) (litTy 3) (lit_lt (by decide : 3 < 7))]
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c; ointro_c
    orw_ [liftT_lam, mod_tag (k := 7) (by decide) (by otype) (litTy 4) (lit_lt (by decide : 4 < 7)),
      mod_tag (k := 7) (by decide) (by otype) (litTy 4) (lit_lt (by decide : 4 < 7))]
  · onorm_c; ointro_c; ointro_c; ointro_c _ih1; ointro_c _ih2; ointro_c; ointro_c
    orw_ [liftT_forallE, mod_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide : 5 < 7)),
      mod_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide : 5 < 7))]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _ih; ointro_c; ointro_c
    orw_ [liftT_proj, mod_tag (k := 7) (by decide) (by otype) (litTy 6) (lit_lt (by decide : 6 < 7)),
      mod_tag (k := 7) (by decide) (by otype) (litTy 6) (lit_lt (by decide : 6 < 7))]

theorem mod7_liftT {m e k : VExpr} (hm : Tm env Γ m) (he : Tm env Γ e) (hk : Tm env Γ k) :
    Thm env Γ (mod 7 (liftT m e k) =ₒ mod 7 e) := by
  have s := Thm.allE (Thm.allE (Thm.allE (mod7_liftT_c (env := env)).weak0 he) hm) hk
  onorm_c at s; exact s

theorem eqzT_pos_of_ne {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (hne : Thm env Γ (¬ₒ (a =ₒ b))) : Thm env Γ (zero <ₒ eqzT a b) :=
  cases_zero_succ (eqzTTy ha hb) (by otype)
    (by
      ointro_c hz
      have heq := eq_of_eqzT_eq_zero (weakNat ha) (weakNat hb) hz
      exact Thm.exfalso (hne.weak.mp (by simpa only [VExpr_lift_nr, obj_simp] using heq)) (by otype))
    (by ointro_c; ointro_c hS; orw_ [hS]; exact zero_lt_succ (by otype))

/-! #### Target `liftT` and `instT` commutation for the 4 Pi-type builders -/

private theorem liftT_natCode {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m natCode k =ₒ natCode) := by
  unfold natCode; exact liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) hm hk (zero_le hk)

private theorem instT_natCode {a k : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT natCode a k =ₒ natCode) := by
  unfold natCode; exact instT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) ha hk (zero_le hk)

private theorem liftT_trueST {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m trueST k =ₒ trueST) := by
  unfold trueST; exact liftT_closed_expr trueS 0 (by simp [trueS, VExpr.ClosedN]) hm hk (zero_le hk)

private theorem instT_trueST {a k : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT trueST a k =ₒ trueST) := by
  unfold trueST; exact instT_closed_expr trueS 0 (by simp [trueS, VExpr.ClosedN]) ha hk (zero_le hk)

private theorem liftT_trueIT {m k : VExpr} (hm : Tm env Γ m) (hk : Tm env Γ k) :
    Thm env Γ (liftT m trueIT k =ₒ trueIT) := by
  unfold trueIT; exact liftT_closed_expr trueI 0 (by simp [trueI, VExpr.ClosedN]) hm hk (zero_le hk)

private theorem instT_trueIT {a k : VExpr} (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT trueIT a k =ₒ trueIT) := by
  unfold trueIT; exact instT_closed_expr trueI 0 (by simp [trueI, VExpr.ClosedN]) ha hk (zero_le hk)

private theorem liftT1_liftT_zero_1 {e k : VExpr} (he : Tm env Γ e) (hk : Tm env Γ k) :
    Thm env Γ (liftT (lit 1) (liftT (lit 1) e zero) (S k) =ₒ liftT (lit 1) (liftT (lit 1) e k) zero) :=
  Thm.symm (by otype) (by otype) (liftT_liftT_comm (litTy 1) he Obj.zeroTy hk (zero_le hk))

private theorem liftT1_liftT_zero_2 {e k : VExpr} (he : Tm env Γ e) (hk : Tm env Γ k) :
    Thm env Γ (liftT (lit 1) (liftT (lit 2) e zero) (S (S k)) =ₒ liftT (lit 2) (liftT (lit 1) e k) zero) := by
  have habs1 : Thm env Γ (liftT (lit 1) (liftT (lit 1) e zero) zero =ₒ liftT (lit 2) e zero) :=
    liftT_liftT_absorb (litTy 1) he Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
  have habs2 : Thm env Γ (liftT (lit 1) (liftT (lit 1) (liftT (lit 1) e k) zero) zero =ₒ liftT (lit 2) (liftT (lit 1) e k) zero) :=
    liftT_liftT_absorb (litTy 1) (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
  orw_ [← habs1, liftT1_liftT_zero_1 (by otype) (STy hk), liftT1_liftT_zero_1 he hk, habs2]

private theorem liftT1_liftT_zero_3 {e k : VExpr} (he : Tm env Γ e) (hk : Tm env Γ k) :
    Thm env Γ (liftT (lit 1) (liftT (lit 3) e zero) (S (S (S k))) =ₒ liftT (lit 3) (liftT (lit 1) e k) zero) := by
  have habs1 : Thm env Γ (liftT (lit 1) (liftT (lit 2) e zero) zero =ₒ liftT (lit 3) e zero) :=
    liftT_liftT_absorb (litTy 2) he Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
  have habs2 : Thm env Γ (liftT (lit 1) (liftT (lit 2) (liftT (lit 1) e k) zero) zero =ₒ liftT (lit 3) (liftT (lit 1) e k) zero) :=
    liftT_liftT_absorb (litTy 2) (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
  orw_ [← habs1, liftT1_liftT_zero_1 (by otype) (STy (STy hk)), liftT1_liftT_zero_2 he hk, habs2]

private theorem liftT1_liftT_zero_4 {e k : VExpr} (he : Tm env Γ e) (hk : Tm env Γ k) :
    Thm env Γ (liftT (lit 1) (liftT (lit 4) e zero) (S (S (S (S k)))) =ₒ liftT (lit 4) (liftT (lit 1) e k) zero) := by
  have habs1 : Thm env Γ (liftT (lit 1) (liftT (lit 3) e zero) zero =ₒ liftT (lit 4) e zero) :=
    liftT_liftT_absorb (litTy 3) he Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
  have habs2 : Thm env Γ (liftT (lit 1) (liftT (lit 3) (liftT (lit 1) e k) zero) zero =ₒ liftT (lit 4) (liftT (lit 1) e k) zero) :=
    liftT_liftT_absorb (litTy 3) (by otype) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy) (zero_le (by otype))
  orw_ [← habs1, liftT1_liftT_zero_1 (by otype) (STy (STy (STy hk))), liftT1_liftT_zero_3 he hk, habs2]

private theorem liftT1_liftT_one_1 {e k : VExpr} (he : Tm env Γ e) (hk : Tm env Γ k) :
    Thm env Γ (liftT (lit 1) (liftT (lit 1) e (lit 1)) (S (S k)) =ₒ liftT (lit 1) (liftT (lit 1) e (S k)) (lit 1)) :=
  Thm.symm (by otype) (by otype) (liftT_liftT_comm (litTy 1) he (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk)))

private theorem liftT1_liftT_one_2 {e k : VExpr} (he : Tm env Γ e) (hk : Tm env Γ k) :
    Thm env Γ (liftT (lit 1) (liftT (lit 2) e (lit 1)) (S (S (S k))) =ₒ liftT (lit 2) (liftT (lit 1) e (S k)) (lit 1)) := by
  have h1le2 : Thm env Γ (lit 1 ≤ₒ add (lit 1) (lit 1)) := le_add_right (litTy 1) (litTy 1)
  have habs1 : Thm env Γ (liftT (lit 1) (liftT (lit 1) e (lit 1)) (lit 1) =ₒ liftT (lit 2) e (lit 1)) :=
    liftT_liftT_absorb (litTy 1) he (litTy 1) (litTy 1) (le_refl (litTy 1)) h1le2
  have habs2 : Thm env Γ (liftT (lit 1) (liftT (lit 1) (liftT (lit 1) e (S k)) (lit 1)) (lit 1) =ₒ liftT (lit 2) (liftT (lit 1) e (S k)) (lit 1)) :=
    liftT_liftT_absorb (litTy 1) (by otype) (litTy 1) (litTy 1) (le_refl (litTy 1)) h1le2
  orw_ [← habs1, liftT1_liftT_one_1 (by otype) (STy hk), liftT1_liftT_one_1 he hk, habs2]

private theorem instT_liftT_zero_n {e a k : VExpr} (n : Nat) (he : Tm env Γ e) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (liftT (lit n) e zero) a (add k (lit n)) =ₒ liftT (lit n) (instT e a k) zero) := by
  have hle : Thm env Γ (lit n ≤ₒ add k (lit n)) := le_add_left (litTy n) hk
  have hsub : Thm env Γ (sub (add k (lit n)) (lit n) =ₒ k) := add_sub_cancel hk (litTy n)
  orw_ [instT_liftT_zero (litTy n) he ha (by otype) hle, hsub]

private theorem instT_liftT_zero_2 {e a k : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (liftT (lit 2) e zero) a (S (S k)) =ₒ liftT (lit 2) (instT e a k) zero) := by
  have heq : Thm env Γ (add k (lit 2) =ₒ S (S k)) := by
    change Thm env Γ (add k (S (S zero)) =ₒ S (S k)); orw_ [add_succ, add_succ, add_zero]
  orw_ [← heq, instT_liftT_zero_n 2 he ha hk]

private theorem instT_liftT_zero_3 {e a k : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (liftT (lit 3) e zero) a (S (S (S k))) =ₒ liftT (lit 3) (instT e a k) zero) := by
  have heq : Thm env Γ (add k (lit 3) =ₒ S (S (S k))) := by
    change Thm env Γ (add k (S (S (S zero))) =ₒ S (S (S k))); orw_ [add_succ, add_succ, add_succ, add_zero]
  orw_ [← heq, instT_liftT_zero_n 3 he ha hk]

private theorem instT_liftT_zero_4 {e a k : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (liftT (lit 4) e zero) a (S (S (S (S k)))) =ₒ liftT (lit 4) (instT e a k) zero) := by
  have heq : Thm env Γ (add k (lit 4) =ₒ S (S (S (S k)))) := by
    change Thm env Γ (add k (S (S (S (S zero)))) =ₒ S (S (S (S k)))); orw_ [add_succ, add_succ, add_succ, add_succ, add_zero]
  orw_ [← heq, instT_liftT_zero_n 4 he ha hk]

private theorem instT_liftT_one_2 {e a k : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (liftT (lit 2) e (lit 1)) a (S (S (S k))) =ₒ liftT (lit 2) (instT e a (S k)) (lit 1)) := by
  have h1le2 : Thm env Γ (lit 1 ≤ₒ add (lit 1) (lit 1)) := le_add_right (litTy 1) (litTy 1)
  have habs1 : Thm env Γ (liftT (lit 1) (liftT (lit 1) e (lit 1)) (lit 1) =ₒ liftT (lit 2) e (lit 1)) :=
    liftT_liftT_absorb (litTy 1) he (litTy 1) (litTy 1) (le_refl (litTy 1)) h1le2
  have habs2 : Thm env Γ (liftT (lit 1) (liftT (lit 1) (instT e a (S k)) (lit 1)) (lit 1) =ₒ liftT (lit 2) (instT e a (S k)) (lit 1)) :=
    liftT_liftT_absorb (litTy 1) (by otype) (litTy 1) (litTy 1) (le_refl (litTy 1)) h1le2
  have hle1 : Thm env Γ (lit 1 ≤ₒ S (S k)) := succ_le_succ Obj.zeroTy (STy hk) (zero_le (STy hk))
  have hle2 : Thm env Γ (lit 1 ≤ₒ S k) := succ_le_succ Obj.zeroTy hk (zero_le hk)
  orw_ [← habs1, instT_liftT_lo (hjk := hle1), instT_liftT_lo (hjk := hle2), habs2]

theorem liftT1_krPiPropSmallT {kD kB k : VExpr} (hkD : Tm env Γ kD) (hkB : Tm env Γ kB) (hk : Tm env Γ k) :
    Thm env Γ (liftT (lit 1) (krPiPropSmallT kD kB) k =ₒ
      krPiPropSmallT (liftT (lit 1) kD k) (liftT (lit 1) kB (S k))) := by
  have h0lt2 : Thm env Γ (zero <ₒ S (S k)) := zero_lt_succ (STy hk)
  have h1lt2 : Thm env Γ (lit 1 <ₒ S (S k)) := succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk))
  have h0lek : Thm env Γ (zero ≤ₒ k) := zero_le hk
  unfold krPiPropSmallT lamE tagT
  orw_ [liftT_lam, liftT_natCode, liftT_allE, liftT_impE, liftT_EvT, liftT_EvT, liftT_appTT,
    liftT_bvarE_lt (hlt := h0lt2), liftT_bvarE_lt (hlt := h1lt2),
    liftT1_liftT_zero_2 hkD hk, liftT1_liftT_zero_2 (by otype) hk,
    liftT_instT (hjk := h0lek), sub_zero, liftT_trueIT]

theorem instT_krPiPropSmallT {kD kB a k : VExpr} (hkD : Tm env Γ kD) (hkB : Tm env Γ kB)
    (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (krPiPropSmallT kD kB) a k =ₒ
      krPiPropSmallT (instT kD a k) (instT kB a (S k))) := by
  have h0lt2 : Thm env Γ (zero <ₒ S (S k)) := zero_lt_succ (STy hk)
  have h1lt2 : Thm env Γ (lit 1 <ₒ S (S k)) := succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk))
  have h0lek : Thm env Γ (zero ≤ₒ k) := zero_le hk
  unfold krPiPropSmallT lamE tagT
  orw_ [instT_lam, instT_natCode, instT_allE, instT_impE, instT_EvT, instT_EvT, instT_appTT,
    instT_bvarE_lt (hlt := h0lt2), instT_bvarE_lt (hlt := h1lt2),
    instT_liftT_zero_2 hkD ha hk, instT_liftT_zero_2 (by otype) ha hk,
    instT_instT (hjk := h0lek), sub_zero, instT_trueIT]

theorem liftT1_krPiPropLargeT {kD rD kB k : VExpr} (hkD : Tm env Γ kD) (hrD : Tm env Γ rD)
    (hkB : Tm env Γ kB) (hk : Tm env Γ k) :
    Thm env Γ (liftT (lit 1) (krPiPropLargeT kD rD kB) k =ₒ
      krPiPropLargeT (liftT (lit 1) kD k) (liftT (lit 1) rD k) (liftT (lit 1) kB (S k))) := by
  have h0lt3 : Thm env Γ (zero <ₒ S (S (S k))) := zero_lt_succ (STy (STy hk))
  have h1lt3 : Thm env Γ (lit 1 <ₒ S (S (S k))) := succ_le_succ (litTy 1) (STy (STy hk)) (succ_le_succ Obj.zeroTy (STy hk) (zero_le (STy hk)))
  have h2lt3 : Thm env Γ (lit 2 <ₒ S (S (S k))) := succ_le_succ (litTy 2) (STy (STy hk)) (succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk)))
  unfold krPiPropLargeT lamE piE appE tagT
  orw_ [liftT_lam, liftT_natCode, liftT_forallE, liftT_allE, liftT_impE, liftT_EvT, liftT_EvT, liftT_app, liftT_appTT,
    liftT_bvarE_lt (hlt := h0lt3), liftT_bvarE_lt (hlt := h1lt3), liftT_bvarE_lt (hlt := h2lt3),
    liftT1_liftT_zero_1 hkD hk, liftT1_liftT_zero_3 hrD hk,
    liftT1_liftT_zero_1 (by otype) (STy (STy hk)), liftT1_liftT_one_1 hkB hk]

theorem instT_krPiPropLargeT {kD rD kB a k : VExpr} (hkD : Tm env Γ kD) (hrD : Tm env Γ rD)
    (hkB : Tm env Γ kB) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (krPiPropLargeT kD rD kB) a k =ₒ
      krPiPropLargeT (instT kD a k) (instT rD a k) (instT kB a (S k))) := by
  have h0lt3 : Thm env Γ (zero <ₒ S (S (S k))) := zero_lt_succ (STy (STy hk))
  have h1lt3 : Thm env Γ (lit 1 <ₒ S (S (S k))) := succ_le_succ (litTy 1) (STy (STy hk)) (succ_le_succ Obj.zeroTy (STy hk) (zero_le (STy hk)))
  have h2lt3 : Thm env Γ (lit 2 <ₒ S (S (S k))) := succ_le_succ (litTy 2) (STy (STy hk)) (succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk)))
  have h0lek : Thm env Γ (zero ≤ₒ k) := zero_le hk
  have h0le2 : Thm env Γ (zero ≤ₒ S (S k)) := zero_le (STy (STy hk))
  have h1le1 : Thm env Γ (lit 1 ≤ₒ S k) := succ_le_succ Obj.zeroTy hk (zero_le hk)
  unfold krPiPropLargeT lamE piE appE tagT
  orw_ [instT_lam, instT_natCode, instT_forallE, instT_allE, instT_impE, instT_EvT, instT_EvT, instT_app, instT_appTT,
    instT_bvarE_lt (hlt := h0lt3), instT_bvarE_lt (hlt := h1lt3), instT_bvarE_lt (hlt := h2lt3),
    instT_liftT_lo (hjk := h0lek), instT_liftT_zero_3 hrD ha hk,
    instT_liftT_lo (hjk := h0le2), instT_liftT_lo (hjk := h1le1)]

theorem liftT1_rzPiSmallT {kD kB rB k : VExpr} (hkD : Tm env Γ kD) (hkB : Tm env Γ kB)
    (hrB : Tm env Γ rB) (hk : Tm env Γ k) :
    Thm env Γ (liftT (lit 1) (rzPiSmallT kD kB rB) k =ₒ
      rzPiSmallT (liftT (lit 1) kD k) (liftT (lit 1) kB (S k)) (liftT (lit 1) rB (S k))) := by
  have h0lt3 : Thm env Γ (zero <ₒ S (S (S k))) := zero_lt_succ (STy (STy hk))
  have h1lt3 : Thm env Γ (lit 1 <ₒ S (S (S k))) := succ_le_succ (litTy 1) (STy (STy hk)) (succ_le_succ Obj.zeroTy (STy hk) (zero_le (STy hk)))
  have h2lt3 : Thm env Γ (lit 2 <ₒ S (S (S k))) := succ_le_succ (litTy 2) (STy (STy hk)) (succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk)))
  have h0lek : Thm env Γ (zero ≤ₒ k) := zero_le hk
  unfold rzPiSmallT lamE piE appE tagT
  orw_ [liftT_lam, liftT_forallE, liftT_trueST, liftT_lam, liftT_natCode, liftT_allE, liftT_impE,
    liftT_EvT, liftT_EvT, liftT_app, liftT_app, liftT_appTT, liftT_trueIT,
    liftT_bvarE_lt (hlt := h0lt3), liftT_bvarE_lt (hlt := h1lt3), liftT_bvarE_lt (hlt := h2lt3),
    liftT1_liftT_zero_3 hkD hk, liftT1_liftT_zero_3 (by otype) hk,
    liftT_instT (hjk := h0lek), sub_zero, liftT_trueIT]

theorem instT_rzPiSmallT {kD kB rB a k : VExpr} (hkD : Tm env Γ kD) (hkB : Tm env Γ kB)
    (hrB : Tm env Γ rB) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (rzPiSmallT kD kB rB) a k =ₒ
      rzPiSmallT (instT kD a k) (instT kB a (S k)) (instT rB a (S k))) := by
  have h0lt3 : Thm env Γ (zero <ₒ S (S (S k))) := zero_lt_succ (STy (STy hk))
  have h1lt3 : Thm env Γ (lit 1 <ₒ S (S (S k))) := succ_le_succ (litTy 1) (STy (STy hk)) (succ_le_succ Obj.zeroTy (STy hk) (zero_le (STy hk)))
  have h2lt3 : Thm env Γ (lit 2 <ₒ S (S (S k))) := succ_le_succ (litTy 2) (STy (STy hk)) (succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk)))
  have h0lek : Thm env Γ (zero ≤ₒ k) := zero_le hk
  unfold rzPiSmallT lamE piE appE tagT
  orw_ [instT_lam, instT_forallE, instT_trueST, instT_lam, instT_natCode, instT_allE, instT_impE,
    instT_EvT, instT_EvT, instT_app, instT_app, instT_appTT, instT_trueIT,
    instT_bvarE_lt (hlt := h0lt3), instT_bvarE_lt (hlt := h1lt3), instT_bvarE_lt (hlt := h2lt3),
    instT_liftT_zero_3 hkD ha hk, instT_liftT_zero_3 (by otype) ha hk,
    instT_instT (hjk := h0lek), sub_zero, instT_trueIT]

theorem liftT1_rzPiLargeT {kD rD kB rB k : VExpr} (hkD : Tm env Γ kD) (hrD : Tm env Γ rD)
    (hkB : Tm env Γ kB) (hrB : Tm env Γ rB) (hk : Tm env Γ k) :
    Thm env Γ (liftT (lit 1) (rzPiLargeT kD rD kB rB) k =ₒ
      rzPiLargeT (liftT (lit 1) kD k) (liftT (lit 1) rD k) (liftT (lit 1) kB (S k)) (liftT (lit 1) rB (S k))) := by
  have h0lt4 : Thm env Γ (zero <ₒ S (S (S (S k)))) := zero_lt_succ (STy (STy (STy hk)))
  have h1lt4 : Thm env Γ (lit 1 <ₒ S (S (S (S k)))) := succ_le_succ (litTy 1) (STy (STy (STy hk))) (succ_le_succ Obj.zeroTy (STy (STy hk)) (zero_le (STy (STy hk))))
  have h2lt4 : Thm env Γ (lit 2 <ₒ S (S (S (S k)))) := succ_le_succ (litTy 2) (STy (STy (STy hk))) (succ_le_succ (litTy 1) (STy (STy hk)) (succ_le_succ Obj.zeroTy (STy hk) (zero_le (STy hk))))
  have h3lt4 : Thm env Γ (lit 3 <ₒ S (S (S (S k)))) := succ_le_succ (litTy 3) (STy (STy (STy hk))) (succ_le_succ (litTy 2) (STy (STy hk)) (succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk))))
  unfold rzPiLargeT lamE piE appE tagT
  orw_ [liftT_lam, liftT_forallE, liftT_lam, liftT_natCode, liftT_forallE, liftT_allE, liftT_impE,
    liftT_EvT, liftT_EvT, liftT_app, liftT_app, liftT_app, liftT_appTT,
    liftT_bvarE_lt (hlt := h0lt4), liftT_bvarE_lt (hlt := h1lt4),
    liftT_bvarE_lt (hlt := h2lt4), liftT_bvarE_lt (hlt := h3lt4),
    liftT1_liftT_zero_2 hkD hk, liftT1_liftT_zero_4 hrD hk,
    liftT1_liftT_zero_1 (by otype) (STy (STy (STy hk))), liftT1_liftT_one_2 hrB hk]

theorem instT_rzPiLargeT {kD rD kB rB a k : VExpr} (hkD : Tm env Γ kD) (hrD : Tm env Γ rD)
    (hkB : Tm env Γ kB) (hrB : Tm env Γ rB) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (instT (rzPiLargeT kD rD kB rB) a k =ₒ
      rzPiLargeT (instT kD a k) (instT rD a k) (instT kB a (S k)) (instT rB a (S k))) := by
  have h0lt4 : Thm env Γ (zero <ₒ S (S (S (S k)))) := zero_lt_succ (STy (STy (STy hk)))
  have h1lt4 : Thm env Γ (lit 1 <ₒ S (S (S (S k)))) := succ_le_succ (litTy 1) (STy (STy (STy hk))) (succ_le_succ Obj.zeroTy (STy (STy hk)) (zero_le (STy (STy hk))))
  have h2lt4 : Thm env Γ (lit 2 <ₒ S (S (S (S k)))) := succ_le_succ (litTy 2) (STy (STy (STy hk))) (succ_le_succ (litTy 1) (STy (STy hk)) (succ_le_succ Obj.zeroTy (STy hk) (zero_le (STy hk))))
  have h3lt4 : Thm env Γ (lit 3 <ₒ S (S (S (S k)))) := succ_le_succ (litTy 3) (STy (STy (STy hk))) (succ_le_succ (litTy 2) (STy (STy hk)) (succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk))))
  have h0le3 : Thm env Γ (zero ≤ₒ S (S (S k))) := zero_le (STy (STy (STy hk)))
  unfold rzPiLargeT lamE piE appE tagT
  orw_ [instT_lam, instT_forallE, instT_lam, instT_natCode, instT_forallE, instT_allE, instT_impE,
    instT_EvT, instT_EvT, instT_app, instT_app, instT_app, instT_appTT,
    instT_bvarE_lt (hlt := h0lt4), instT_bvarE_lt (hlt := h1lt4),
    instT_bvarE_lt (hlt := h2lt4), instT_bvarE_lt (hlt := h3lt4),
    instT_liftT_zero_2 hkD ha hk, instT_liftT_zero_4 hrD ha hk,
    instT_liftT_lo (hjk := h0le3), instT_liftT_one_2 hrB ha hk]

theorem applyLargeT_of_zero {kf va ka : VExpr} (hkf : Tm env Γ kf) (hva : Tm env Γ va) (hka : Tm env Γ ka)
    (h0 : Thm env Γ (isParamMotiveLamT kf =ₒ zero)) :
    Thm env Γ (applyLargeT kf va ka =ₒ instT (snd (div 7 (instL1T kf va))) ka zero) := by
  unfold applyLargeT; orw_ [h0, ifzT_zero]

theorem applyLargeT_of_pos {kf va ka : VExpr} (hkf : Tm env Γ kf) (hva : Tm env Γ va) (hka : Tm env Γ ka)
    (hpos : Thm env Γ (zero <ₒ isParamMotiveLamT kf)) :
    Thm env Γ (applyLargeT kf va ka =ₒ appE (instL1T kf va) ka) := by
  unfold applyLargeT; orw_ [ifzT_of_pos (hpos := hpos)]

theorem isParamMotiveLamT_pos_of_mod_ne4 {e : VExpr} (he : Tm env Γ e)
    (hne : Thm env Γ (¬ₒ (mod 7 e =ₒ lit 4))) :
    Thm env Γ (zero <ₒ isParamMotiveLamT e) := by
  unfold isParamMotiveLamT
  have hp := eqzT_pos_of_ne (by otype : Tm env Γ (mod 7 e)) (litTy 4) hne
  exact lt_of_lt_of_le Obj.zeroTy (by otype) (by otype) hp (le_add_right (by otype) (by otype))

private theorem mod7_lamE {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) :
    Thm env Γ (mod 7 (lamE D b) =ₒ lit 4) := by
  unfold lamE; exact mod_tag (k := 7) (by decide) (by otype) (litTy 4) (lit_lt (by decide))

private theorem fst_div7_lamE {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) :
    Thm env Γ (fst (div 7 (lamE D b)) =ₒ D) := by
  unfold lamE; orw_ [div_tag (k := 7) (by decide) (by otype) (litTy 4) (lit_lt (by decide)), fst_pair hD hb]

private theorem snd_div7_lamE {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) :
    Thm env Γ (snd (div 7 (lamE D b)) =ₒ b) := by
  unfold lamE; orw_ [div_tag (k := 7) (by decide) (by otype) (litTy 4) (lit_lt (by decide)), snd_pair hD hb]

private theorem mod7_piE {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) :
    Thm env Γ (mod 7 (piE D B) =ₒ lit 5) := by
  unfold piE; exact mod_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide))

private theorem snd_div7_piE {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) :
    Thm env Γ (snd (div 7 (piE D B)) =ₒ B) := by
  unfold piE; orw_ [div_tag (k := 7) (by decide) (by otype) (litTy 5) (lit_lt (by decide)), snd_pair hD hB]

private theorem mod7_sortE {u : VExpr} (hu : Tm env Γ u) :
    Thm env Γ (mod 7 (sortE u) =ₒ lit 1) := by
  unfold sortE; exact mod_tag (k := 7) (by decide) hu (litTy 1) (lit_lt (by decide))

private theorem div7_sortE {u : VExpr} (hu : Tm env Γ u) :
    Thm env Γ (div 7 (sortE u) =ₒ u) := by
  unfold sortE; exact div_tag (k := 7) (by decide) hu (litTy 1) (lit_lt (by decide))

private theorem liftT_lamE {m D b k : VExpr} (hm : Tm env Γ m) (hD : Tm env Γ D) (hb : Tm env Γ b) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (lamE D b) k =ₒ lamE (liftT m D k) (liftT m b (S k))) := by
  unfold lamE tagT; exact liftT_lam hm hD hb hk

private theorem liftT_piE {m D B k : VExpr} (hm : Tm env Γ m) (hD : Tm env Γ D) (hB : Tm env Γ B) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (piE D B) k =ₒ piE (liftT m D k) (liftT m B (S k))) := by
  unfold piE tagT; exact liftT_forallE hm hD hB hk

private theorem liftT_sortE {m u k : VExpr} (hm : Tm env Γ m) (hu : Tm env Γ u) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (sortE u) k =ₒ sortE u) := by
  unfold sortE tagT; exact liftT_sort hm hu hk

private theorem instT_lamE {D b t k : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (ht : Tm env Γ t) (hk : Tm env Γ k) :
    Thm env Γ (instT (lamE D b) t k =ₒ lamE (instT D t k) (instT b t (S k))) := by
  unfold lamE tagT; exact instT_lam hD hb ht hk

private theorem instT_piE {D B t k : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) (ht : Tm env Γ t) (hk : Tm env Γ k) :
    Thm env Γ (instT (piE D B) t k =ₒ piE (instT D t k) (instT B t (S k))) := by
  unfold piE tagT; exact instT_forallE hD hB ht hk

private theorem instT_sortE {u t k : VExpr} (hu : Tm env Γ u) (ht : Tm env Γ t) (hk : Tm env Γ k) :
    Thm env Γ (instT (sortE u) t k =ₒ sortE u) := by
  unfold sortE tagT; exact instT_sort hu ht hk

private theorem instT_appE {f a t k : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (ht : Tm env Γ t) (hk : Tm env Γ k) :
    Thm env Γ (instT (appE f a) t k =ₒ appE (instT f t k) (instT a t k)) := by
  unfold appE tagT; exact instT_app hf ha ht hk

private theorem liftT_appE {m f a k : VExpr} (hm : Tm env Γ m) (hf : Tm env Γ f) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (appE f a) k =ₒ appE (liftT m f k) (liftT m a k)) := by
  unfold appE tagT; exact liftT_app hm hf ha hk

private theorem mod7_bvarE {i : VExpr} (hi : Tm env Γ i) :
    Thm env Γ (mod 7 (bvarE i) =ₒ zero) := by
  unfold bvarE; exact mod_tag (k := 7) (by decide) hi Obj.zeroTy (lit_lt (by decide))

private theorem mod7_instT_of_ne0 {e t k : VExpr} (he : Tm env Γ e) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (hne0 : Thm env Γ (¬ₒ (mod 7 e =ₒ zero))) :
    Thm env Γ (mod 7 (instT e t k) =ₒ mod 7 e) := by
  have hsp := div_mod_spec (k := 7) (by decide) he
  have hlt := Thm.conjE2 (by otype) (by otype) hsp
  refine cases_lt7_h (by otype : Tm env Γ (mod 7 e)) hlt (by otype)
    (fun c0 => by olift_c hne0; onorm_c at c0 ⊢; exact Thm.exfalso (hne0.mp c0) (by otype))
    (fun c1 => by
      olift_c hsp; onorm_c at c1 ⊢
      let Γ1 := (fun {Γ} (_ : Thm env Γ _) => Γ) c1
      have heq : Thm env Γ1 (e.lift =ₒ sortE (div 7 e.lift)) := by
        unfold sortE tagT; orw_ [c1] at hsp; exact Thm.conjE1 (by otype) (by otype) hsp
      have hi := instT_sortE (by otype : Tm env Γ1 (div 7 e.lift)) (by otype : Tm env Γ1 t.lift) (by otype : Tm env Γ1 k.lift)
      orw_ [← heq] at hi
      orw_ [hi])
    (fun c2 => by
      olift_c hsp; onorm_c at c2 ⊢
      let Γ2 := (fun {Γ} (_ : Thm env Γ _) => Γ) c2
      have heq : Thm env Γ2 (e.lift =ₒ constE (fst (div 7 e.lift)) (snd (div 7 e.lift))) := by
        unfold constE tagT; orw_ [c2, ← Obj.pair_fst_snd (by otype : Tm env Γ2 (div 7 e.lift))] at hsp
        exact Thm.conjE1 (by otype) (by otype) hsp
      have hi : Thm env Γ2 (instT (constE (fst (div 7 e.lift)) (snd (div 7 e.lift))) t.lift k.lift =ₒ constE (fst (div 7 e.lift)) (snd (div 7 e.lift))) := by
        unfold constE tagT; exact instT_const (by otype) (by otype) (by otype)
      orw_ [← heq] at hi
      orw_ [hi])
    (fun c3 => by
      olift_c hsp; onorm_c at c3 ⊢
      let Γ3 := (fun {Γ} (_ : Thm env Γ _) => Γ) c3
      have heq : Thm env Γ3 (e.lift =ₒ appE (fst (div 7 e.lift)) (snd (div 7 e.lift))) := by
        unfold appE tagT; orw_ [c3, ← Obj.pair_fst_snd (by otype : Tm env Γ3 (div 7 e.lift))] at hsp
        exact Thm.conjE1 (by otype) (by otype) hsp
      have hi := instT_appE (by otype : Tm env Γ3 (fst (div 7 e.lift))) (by otype : Tm env Γ3 (snd (div 7 e.lift))) (by otype : Tm env Γ3 t.lift) (by otype : Tm env Γ3 k.lift)
      orw_ [← heq] at hi
      orw_ [hi, c3]; unfold appE; exact mod_tag (k := 7) (by decide) (by otype) (litTy 3) (lit_lt (by decide)))
    (fun c4 => by
      olift_c hsp; onorm_c at c4 ⊢
      let Γ4 := (fun {Γ} (_ : Thm env Γ _) => Γ) c4
      have heq : Thm env Γ4 (e.lift =ₒ lamE (fst (div 7 e.lift)) (snd (div 7 e.lift))) := by
        unfold lamE tagT; orw_ [c4, ← Obj.pair_fst_snd (by otype : Tm env Γ4 (div 7 e.lift))] at hsp
        exact Thm.conjE1 (by otype) (by otype) hsp
      have hi := instT_lamE (by otype : Tm env Γ4 (fst (div 7 e.lift))) (by otype : Tm env Γ4 (snd (div 7 e.lift))) (by otype : Tm env Γ4 t.lift) (by otype : Tm env Γ4 k.lift)
      orw_ [← heq] at hi
      orw_ [hi, c4, mod7_lamE (by otype) (by otype)])
    (fun c5 => by
      olift_c hsp; onorm_c at c5 ⊢
      let Γ5 := (fun {Γ} (_ : Thm env Γ _) => Γ) c5
      have heq : Thm env Γ5 (e.lift =ₒ piE (fst (div 7 e.lift)) (snd (div 7 e.lift))) := by
        unfold piE tagT; orw_ [c5, ← Obj.pair_fst_snd (by otype : Tm env Γ5 (div 7 e.lift))] at hsp
        exact Thm.conjE1 (by otype) (by otype) hsp
      have hi := instT_piE (by otype : Tm env Γ5 (fst (div 7 e.lift))) (by otype : Tm env Γ5 (snd (div 7 e.lift))) (by otype : Tm env Γ5 t.lift) (by otype : Tm env Γ5 k.lift)
      orw_ [← heq] at hi
      orw_ [hi, c5, mod7_piE (by otype) (by otype)])
    (fun c6 => by
      olift_c hsp; onorm_c at c6 ⊢
      let Γ6 := (fun {Γ} (_ : Thm env Γ _) => Γ) c6
      have heq : Thm env Γ6 (e.lift =ₒ projE (fst (div 7 e.lift)) (fst (snd (div 7 e.lift))) (snd (snd (div 7 e.lift)))) := by
        unfold projE tagT
        orw_ [c6, ← Obj.pair_fst_snd (by otype : Tm env Γ6 (div 7 e.lift)), ← Obj.pair_fst_snd (by otype : Tm env Γ6 (snd (div 7 e.lift)))] at hsp
        exact Thm.conjE1 (by otype) (by otype) hsp
      have hi : Thm env Γ6 (instT (projE (fst (div 7 e.lift)) (fst (snd (div 7 e.lift))) (snd (snd (div 7 e.lift)))) t.lift k.lift =ₒ
          projE (fst (div 7 e.lift)) (fst (snd (div 7 e.lift))) (instT (snd (snd (div 7 e.lift))) t.lift k.lift)) := by
        unfold projE tagT; exact instT_proj (by otype) (by otype) (by otype) (by otype) (by otype)
      orw_ [← heq] at hi
      orw_ [hi, c6]; unfold projE; exact mod_tag (k := 7) (by decide) (by otype) (litTy 6) (lit_lt (by decide)))

theorem isParamMotiveLamT_zero_lam {X b : VExpr} (hX : Tm env Γ X) (hb : Tm env Γ b) :
    Thm env Γ (isParamMotiveLamT (lamE (piE X (sortE param0Code)) b) =ₒ zero) := by
  unfold isParamMotiveLamT
  orw_ [mod7_lamE (by otype) hb, fst_div7_lamE (by otype) hb, mod7_piE hX (by otype), snd_div7_piE hX (by otype),
    eqzT_eq_zero_of_eq (litTy 4) (litTy 4) (Thm.refl (litTy 4)),
    eqzT_eq_zero_of_eq (litTy 5) (litTy 5) (Thm.refl (litTy 5)),
    eqzT_eq_zero_of_eq (by otype) (by otype) (Thm.refl (by otype)),
    add_zero, add_zero]

private theorem add_eq_zero_both {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b)
    (h : Thm env Γ (add a b =ₒ zero)) : Thm env Γ (a =ₒ zero) ∧ Thm env Γ (b =ₒ zero) := by
  have ha0 : Thm env Γ (a =ₒ zero) := by
    refine cases_zero_succ ha (by otype) (by ointro_c hz; exact hz) ?_
    ointro_c; ointro_c hS; olift_c h
    orw_ [hS, succ_add] at h
    exact Thm.exfalso ((zero_ne_succ (by otype)).mp (Thm.symm (by otype) Obj.zeroTy h)) (by otype)
  have hb0 : Thm env Γ (b =ₒ zero) := by orw_ [ha0, zero_add hb] at h; exact h
  exact ⟨ha0, hb0⟩

theorem isParamMotiveLamT_zero_elim {e : VExpr} (he : Tm env Γ e)
    (h0 : Thm env Γ (isParamMotiveLamT e =ₒ zero)) :
    Thm env Γ (mod 7 e =ₒ lit 4) ∧
    Thm env Γ (mod 7 (fst (div 7 e)) =ₒ lit 5) ∧
    Thm env Γ (snd (div 7 (fst (div 7 e))) =ₒ sortE param0Code) := by
  unfold isParamMotiveLamT at h0
  obtain ⟨h1, hr⟩ := add_eq_zero_both (by otype) (by otype) h0
  obtain ⟨h2, h3⟩ := add_eq_zero_both (by otype) (by otype) hr
  exact ⟨eq_of_eqzT_eq_zero (by otype) (litTy 4) h1,
    eq_of_eqzT_eq_zero (by otype) (litTy 5) h2,
    eq_of_eqzT_eq_zero (by otype) (by otype) h3⟩

private theorem sortE_zero_ne_param0 :
    Thm env Γ (¬ₒ (sortE zero =ₒ sortE param0Code)) := by
  ointro_c hc
  have h1 := Thm.congr (f := div 7 (.bvar 0)) (by otype) (by otype) (by otype) hc
  onorm_c at h1
  orw_ [div7_sortE Obj.zeroTy, div7_sortE param0CodeTy] at h1
  unfold param0Code at h1
  rw [← lit_zero] at h1
  exact (lit_ne (by decide : 0 ≠ 4)).mp h1

theorem ne_sortE_param0_of_wf {t : VExpr} (ht : Tm env Γ t)
    (hwf : Thm env Γ (∀ₒ v, instL1T t.lift v =ₒ t.lift)) :
    Thm env Γ (¬ₒ (t =ₒ sortE param0Code)) := by
  ointro_c hc; olift_c hwf
  have s := Thm.allE hwf Obj.zeroTy; onorm_c at s
  orw_ [hc, instL1T_sort param0CodeTy Obj.zeroTy, instL1LvlT_param0 Obj.zeroTy] at s
  exact sortE_zero_ne_param0.mp s

theorem not_pi_sortE_param0_of_wf {t : VExpr} (ht : Tm env Γ t)
    (hwf : Thm env Γ (∀ₒ v, instL1T t.lift v =ₒ t.lift)) :
    Thm env Γ (¬ₒ (mod 7 t =ₒ lit 5 ∧ₒ snd (div 7 t) =ₒ sortE param0Code)) := by
  ointro_c hc; olift_c hwf
  let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hc
  have hm5 := Thm.conjE1 (by otype) (by otype) hc
  have hs := Thm.conjE2 (by otype) (by otype) hc
  have hsp := div_mod_spec (k := 7) (by decide) (by otype : Tm env Γc t.lift)
  have heq : Thm env Γc (t.lift =ₒ piE (fst (div 7 t.lift)) (sortE param0Code)) := by
    unfold piE tagT; orw_ [hm5, ← Obj.pair_fst_snd (by otype : Tm env Γc (div 7 t.lift)), hs] at hsp
    exact Thm.conjE1 (by otype) (by otype) hsp
  have sw := Thm.allE hwf Obj.zeroTy; onorm_c at sw
  orw_ [heq, instL1T_pi (by otype) (by otype) Obj.zeroTy, instL1T_sort param0CodeTy Obj.zeroTy, instL1LvlT_param0 Obj.zeroTy] at sw
  have h2 := Thm.congr (f := snd (div 7 (.bvar 0))) (by otype) (by otype) (by otype) sw
  onorm_c at h2
  orw_ [snd_div7_piE (by otype) (by otype), snd_div7_piE (by otype) (by otype)] at h2
  exact sortE_zero_ne_param0.mp h2

theorem isParamMotiveLamT_pos_of_wf {t : VExpr} (ht : Tm env Γ t)
    (hwf : Thm env Γ (∀ₒ v, instL1T t.lift v =ₒ t.lift)) :
    Thm env Γ (zero <ₒ isParamMotiveLamT t) := by
  refine cases_zero_succ (by otype : Tm env Γ (isParamMotiveLamT t)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hwf
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
    have ⟨hm4, hm5, hs⟩ := isParamMotiveLamT_zero_elim (by otype : Tm env Γc t.lift) hz
    have hsp := div_mod_spec (k := 7) (by decide) (by otype : Tm env Γc t.lift)
    have heq : Thm env Γc (t.lift =ₒ lamE (fst (div 7 t.lift)) (snd (div 7 t.lift))) := by
      unfold lamE tagT; orw_ [hm4, ← Obj.pair_fst_snd (by otype : Tm env Γc (div 7 t.lift))] at hsp
      exact Thm.conjE1 (by otype) (by otype) hsp
    have hspD := div_mod_spec (k := 7) (by decide) (by otype : Tm env Γc (fst (div 7 t.lift)))
    have hDeq : Thm env Γc (fst (div 7 t.lift) =ₒ piE (fst (div 7 (fst (div 7 t.lift)))) (sortE param0Code)) := by
      unfold piE tagT; orw_ [hm5, ← Obj.pair_fst_snd (by otype : Tm env Γc (div 7 (fst (div 7 t.lift)))), hs] at hspD
      exact Thm.conjE1 (by otype) (by otype) hspD
    have sw := Thm.allE hwf Obj.zeroTy; onorm_c at sw
    orw_ [heq, hDeq, instL1T_lam (by otype) (by otype) Obj.zeroTy, instL1T_pi (by otype) (by otype) Obj.zeroTy,
      instL1T_sort param0CodeTy Obj.zeroTy, instL1LvlT_param0 Obj.zeroTy] at sw
    have h2 := Thm.congr (f := snd (div 7 (fst (div 7 (.bvar 0))))) (by otype) (by otype) (by otype) sw
    onorm_c at h2
    orw_ [fst_div7_lamE (by otype) (by otype), fst_div7_lamE (by otype) (by otype),
      snd_div7_piE (by otype) (by otype), snd_div7_piE (by otype) (by otype)] at h2
    exact Thm.exfalso (sortE_zero_ne_param0.mp h2) (by otype)
  · ointro_c; ointro_c hS; orw_ [hS]; exact zero_lt_succ (by otype)

private theorem liftT_eq_sortE_param0 {m e k : VExpr} (hm : Tm env Γ m) (he : Tm env Γ e) (hk : Tm env Γ k)
    (heq : Thm env Γ (liftT m e k =ₒ sortE param0Code)) :
    Thm env Γ (e =ₒ sortE param0Code) := by
  have hm1 : Thm env Γ (mod 7 e =ₒ lit 1) := by
    have h := Thm.congr (f := mod 7 (.bvar 0)) (by otype) (by otype) (by otype) heq
    onorm_c at h
    orw_ [mod7_liftT hm he hk, mod7_sortE param0CodeTy] at h
    exact h
  have hsp := div_mod_spec (k := 7) (by decide) he
  have hse : Thm env Γ (e =ₒ sortE (div 7 e)) := by
    unfold sortE tagT; orw_ [hm1] at hsp; exact Thm.conjE1 (by otype) (by otype) hsp
  have hl : Thm env Γ (liftT m e k =ₒ e) := by
    orw_ [hse, liftT_sortE hm (by otype) hk]
  orw_ [hl] at heq; exact heq

theorem isParamMotiveLamT_liftT {m e k : VExpr} (hm : Tm env Γ m) (he : Tm env Γ e) (hk : Tm env Γ k) :
    Thm env Γ (isParamMotiveLamT (liftT m e k) =ₒ zero ↔ₒ isParamMotiveLamT e =ₒ zero) := by
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · ointro_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have ⟨hm4, hm5, hs⟩ := isParamMotiveLamT_zero_elim (by otype : Tm env Γc (liftT m.lift e.lift k.lift)) h0
    have hm4' : Thm env Γc (mod 7 e.lift =ₒ lit 4) := by orw_ [mod7_liftT (by otype) (by otype) (by otype)] at hm4; exact hm4
    have hsp := div_mod_spec (k := 7) (by decide) (by otype : Tm env Γc e.lift)
    have heq : Thm env Γc (e.lift =ₒ lamE (fst (div 7 e.lift)) (snd (div 7 e.lift))) := by
      unfold lamE tagT; orw_ [hm4', ← Obj.pair_fst_snd (by otype : Tm env Γc (div 7 e.lift))] at hsp
      exact Thm.conjE1 (by otype) (by otype) hsp
    have hll : Thm env Γc (liftT m.lift e.lift k.lift =ₒ
        lamE (liftT m.lift (fst (div 7 e.lift)) k.lift) (liftT m.lift (snd (div 7 e.lift)) (S k.lift))) := by
      have h := liftT_lamE (by otype : Tm env Γc m.lift) (by otype : Tm env Γc (fst (div 7 e.lift))) (by otype : Tm env Γc (snd (div 7 e.lift))) (by otype : Tm env Γc k.lift)
      orw_ [← heq] at h; exact h
    have hfd : Thm env Γc (fst (div 7 (liftT m.lift e.lift k.lift)) =ₒ liftT m.lift (fst (div 7 e.lift)) k.lift) := by
      orw_ [hll, fst_div7_lamE (by otype) (by otype)]
    orw_ [hfd, mod7_liftT (by otype) (by otype) (by otype)] at hm5
    have hspD := div_mod_spec (k := 7) (by decide) (by otype : Tm env Γc (fst (div 7 e.lift)))
    have hDeq : Thm env Γc (fst (div 7 e.lift) =ₒ piE (fst (div 7 (fst (div 7 e.lift)))) (snd (div 7 (fst (div 7 e.lift))))) := by
      unfold piE tagT; orw_ [hm5, ← Obj.pair_fst_snd (by otype : Tm env Γc (div 7 (fst (div 7 e.lift))))] at hspD
      exact Thm.conjE1 (by otype) (by otype) hspD
    have hlp : Thm env Γc (liftT m.lift (fst (div 7 e.lift)) k.lift =ₒ
        piE (liftT m.lift (fst (div 7 (fst (div 7 e.lift)))) k.lift) (liftT m.lift (snd (div 7 (fst (div 7 e.lift)))) (S k.lift))) := by
      have h := liftT_piE (by otype : Tm env Γc m.lift) (by otype : Tm env Γc (fst (div 7 (fst (div 7 e.lift))))) (by otype : Tm env Γc (snd (div 7 (fst (div 7 e.lift))))) (by otype : Tm env Γc k.lift)
      orw_ [← hDeq] at h; exact h
    orw_ [hfd, hlp, snd_div7_piE (by otype) (by otype)] at hs
    have hs' := liftT_eq_sortE_param0 (by otype) (by otype) (by otype) hs
    unfold isParamMotiveLamT
    orw_ [hm4', hm5, hs', eqzT_eq_zero_of_eq (litTy 4) (litTy 4) (Thm.refl (litTy 4)),
      eqzT_eq_zero_of_eq (litTy 5) (litTy 5) (Thm.refl (litTy 5)),
      eqzT_eq_zero_of_eq (by otype) (by otype) (Thm.refl (by otype)), add_zero, add_zero]
  · ointro_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have ⟨hm4, hm5, hs⟩ := isParamMotiveLamT_zero_elim (by otype : Tm env Γc e.lift) h0
    have hsp := div_mod_spec (k := 7) (by decide) (by otype : Tm env Γc e.lift)
    have heq : Thm env Γc (e.lift =ₒ lamE (fst (div 7 e.lift)) (snd (div 7 e.lift))) := by
      unfold lamE tagT; orw_ [hm4, ← Obj.pair_fst_snd (by otype : Tm env Γc (div 7 e.lift))] at hsp
      exact Thm.conjE1 (by otype) (by otype) hsp
    have hspD := div_mod_spec (k := 7) (by decide) (by otype : Tm env Γc (fst (div 7 e.lift)))
    have hDeq : Thm env Γc (fst (div 7 e.lift) =ₒ piE (fst (div 7 (fst (div 7 e.lift)))) (sortE param0Code)) := by
      unfold piE tagT; orw_ [hm5, ← Obj.pair_fst_snd (by otype : Tm env Γc (div 7 (fst (div 7 e.lift)))), hs] at hspD
      exact Thm.conjE1 (by otype) (by otype) hspD
    orw_ [heq, hDeq, liftT_lamE (by otype) (by otype) (by otype) (by otype),
      liftT_piE (by otype) (by otype) (by otype) (by otype),
      liftT_sortE (by otype) param0CodeTy (by otype)]
    exact isParamMotiveLamT_zero_lam (by otype) (by otype)

theorem liftT1_applyLargeT {kf va ka k : VExpr} (hkf : Tm env Γ kf) (hva : Tm env Γ va) (hka : Tm env Γ ka) (hk : Tm env Γ k) :
    Thm env Γ (liftT (lit 1) (applyLargeT kf va ka) k =ₒ
      applyLargeT (liftT (lit 1) kf k) va (liftT (lit 1) ka k)) := by
  have hiff := isParamMotiveLamT_liftT (litTy 1) hkf hk
  refine cases_zero_succ (by otype : Tm env Γ (isParamMotiveLamT kf)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hiff
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
    have hzL := (Thm.conjE2 (by otype) (by otype) hiff).mp hz
    have ⟨hm4, _, _⟩ := isParamMotiveLamT_zero_elim (by otype : Tm env Γc kf.lift) hz
    have hsp := div_mod_spec (k := 7) (by decide) (by otype : Tm env Γc kf.lift)
    have heq : Thm env Γc (kf.lift =ₒ lamE (fst (div 7 kf.lift)) (snd (div 7 kf.lift))) := by
      unfold lamE tagT; orw_ [hm4, ← Obj.pair_fst_snd (by otype : Tm env Γc (div 7 kf.lift))] at hsp
      exact Thm.conjE1 (by otype) (by otype) hsp
    have hsb1 : Thm env Γc (snd (div 7 (instL1T kf.lift va.lift)) =ₒ instL1T (snd (div 7 kf.lift)) va.lift) := by
      have hi := instL1T_lam (by otype : Tm env Γc (fst (div 7 kf.lift))) (by otype : Tm env Γc (snd (div 7 kf.lift))) (by otype : Tm env Γc va.lift)
      orw_ [← heq] at hi
      orw_ [hi, snd_div7_lamE (by otype) (by otype)]
    have hll : Thm env Γc (liftT (lit 1) kf.lift k.lift =ₒ
        lamE (liftT (lit 1) (fst (div 7 kf.lift)) k.lift) (liftT (lit 1) (snd (div 7 kf.lift)) (S k.lift))) := by
      have h := liftT_lamE (litTy 1) (by otype : Tm env Γc (fst (div 7 kf.lift))) (by otype : Tm env Γc (snd (div 7 kf.lift))) (by otype : Tm env Γc k.lift)
      orw_ [← heq] at h; exact h
    have hsb2 : Thm env Γc (snd (div 7 (instL1T (liftT (lit 1) kf.lift k.lift) va.lift)) =ₒ
        liftT (lit 1) (instL1T (snd (div 7 kf.lift)) va.lift) (S k.lift)) := by
      have hi : Thm env Γc (instL1T (liftT (lit 1) kf.lift k.lift) va.lift =ₒ
          lamE (instL1T (liftT (lit 1) (fst (div 7 kf.lift)) k.lift) va.lift)
               (instL1T (liftT (lit 1) (snd (div 7 kf.lift)) (S k.lift)) va.lift)) := by
        orw_ [hll, instL1T_lam (by otype) (by otype) (by otype)]
      orw_ [hi, snd_div7_lamE (by otype) (by otype), instL1T_liftT (litTy 1) (by otype) (by otype) (by otype)]
    orw_ [applyLargeT_of_zero (by otype) (by otype) (by otype) hz,
      applyLargeT_of_zero (by otype) (by otype) (by otype) hzL,
      hsb1, hsb2, liftT_instT (by otype) (by otype) Obj.zeroTy (by otype) (zero_le (by otype)), sub_zero (by otype)]
  · ointro_c; ointro_c hS; olift_c hiff
    let Γs := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
    have hpos : Thm env Γs (zero <ₒ isParamMotiveLamT kf.lift.lift) := by orw_ [hS]; exact zero_lt_succ (by otype)
    have hposL : Thm env Γs (zero <ₒ isParamMotiveLamT (liftT (lit 1) kf.lift.lift k.lift.lift)) := by
      dsimp only [Γs] at hiff hS ⊢
      refine cases_zero_succ (by otype : Tm env _ (isParamMotiveLamT (liftT (lit 1) kf.lift.lift k.lift.lift))) (by otype) ?_ ?_
      · ointro_c hzL; olift_c hiff; olift_c hS
        have hz := (Thm.conjE1 (by otype) (by otype) hiff).mp hzL
        orw_ [hS] at hz; exact Thm.exfalso ((zero_ne_succ (by otype)).mp (Thm.symm (by otype) Obj.zeroTy hz)) (by otype)
      · ointro_c; ointro_c hSL; orw_ [hSL]; exact zero_lt_succ (by otype)
    orw_ [applyLargeT_of_pos (by otype) (by otype) (by otype) hpos,
      applyLargeT_of_pos (by otype) (by otype) (by otype) hposL,
      liftT_appE (litTy 1) (by otype) (by otype) (by otype), instL1T_liftT (litTy 1) (by otype) (by otype) (by otype)]

theorem isParamMotiveLamT_instT_of_wf {e t k : VExpr}
    (he : Tm env Γ e) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (hwf : Thm env Γ (∀ₒ v, instL1T t.lift v =ₒ t.lift)) :
    Thm env Γ (isParamMotiveLamT (instT e t k) =ₒ zero ↔ₒ isParamMotiveLamT e =ₒ zero) := by
  have hneS := ne_sortE_param0_of_wf ht hwf
  have hneP := not_pi_sortE_param0_of_wf ht hwf
  have hposT := isParamMotiveLamT_pos_of_wf ht hwf
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · ointro_c h0; olift_c hneS; olift_c hneP; olift_c hposT
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have ⟨hm4, hm5, hs⟩ := isParamMotiveLamT_zero_elim (by otype : Tm env Γc (instT e.lift t.lift k.lift)) h0
    have hsp := div_mod_spec (k := 7) (by decide) (by otype : Tm env Γc e.lift)
    have hne0_e : Thm env Γc (¬ₒ (mod 7 e.lift =ₒ zero)) := by
      dsimp only [Γc] at hsp ⊢; ointro_c c0; olift_c hsp; olift_c h0; olift_c hposT
      let Γ0 := (fun {Γ} (_ : Thm env Γ _) => Γ) c0
      have heq : Thm env Γ0 (e.lift.lift =ₒ bvarE (div 7 e.lift.lift)) := by
        unfold bvarE tagT; orw_ [c0, add_zero] at hsp; orw_ [add_zero]; exact Thm.conjE1 (by otype) (by otype) hsp
      orw_ [heq] at h0
      refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env Γ0 (div 7 e.lift.lift)) (by otype : Tm env Γ0 k.lift.lift))
        (fun hlt' => by
          olift_c h0; onorm_c at hlt' ⊢; orw_ [instT_bvarE_lt (by otype) (by otype) (by otype) hlt'] at h0
          let Γl := (fun {Γ} (_ : Thm env Γ _) => Γ) hlt'
          have hne4 : Thm env Γl (¬ₒ (mod 7 (bvarE (div 7 e.lift.lift.lift)) =ₒ lit 4)) := by
            dsimp only [Γl]; ointro_c hc; orw_ [mod7_bvarE (by otype)] at hc; exact (lit_ne (by decide : 0 ≠ 4)).mp hc
          have hp := isParamMotiveLamT_pos_of_mod_ne4 (by otype) hne4
          orw_ [h0] at hp; exact not_lt_zero Obj.zeroTy hp)
        (fun hge' => by
          olift_c h0; olift_c hposT; onorm_c at hge' ⊢
          refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (by otype) hge')
            (fun heqk => by
              olift_c h0; olift_c hposT; onorm_c at heqk ⊢
              let Γk := (fun {Γ} (_ : Thm env Γ _) => Γ) heqk
              orw_ [← heqk, instT_bvarE_eq (by otype) (by otype)] at h0
              have hiff := isParamMotiveLamT_liftT (by otype : Tm env Γk k.lift.lift.lift.lift) (by otype : Tm env Γk t.lift.lift.lift.lift) Obj.zeroTy
              have htz := (Thm.conjE1 (by otype) (by otype) hiff).mp h0
              orw_ [htz] at hposT; exact not_lt_zero Obj.zeroTy hposT)
            (fun hgt' => by
              olift_c h0; onorm_c at hgt' ⊢; orw_ [instT_bvarE_gt (by otype) (by otype) (by otype) hgt'] at h0
              let Γg := (fun {Γ} (_ : Thm env Γ _) => Γ) hgt'
              have hne4 : Thm env Γg (¬ₒ (mod 7 (bvarE (sub (div 7 e.lift.lift.lift.lift) (lit 1))) =ₒ lit 4)) := by
                dsimp only [Γg]; ointro_c hc; orw_ [mod7_bvarE (by otype)] at hc; exact (lit_ne (by decide : 0 ≠ 4)).mp hc
              have hp := isParamMotiveLamT_pos_of_mod_ne4 (by otype) hne4
              orw_ [h0] at hp; exact not_lt_zero Obj.zeroTy hp))
    have hm4' : Thm env Γc (mod 7 e.lift =ₒ lit 4) := by
      orw_ [mod7_instT_of_ne0 (by otype) (by otype) (by otype) hne0_e] at hm4; exact hm4
    have heq : Thm env Γc (e.lift =ₒ lamE (fst (div 7 e.lift)) (snd (div 7 e.lift))) := by
      unfold lamE tagT; orw_ [hm4', ← Obj.pair_fst_snd (by otype : Tm env Γc (div 7 e.lift))] at hsp
      exact Thm.conjE1 (by otype) (by otype) hsp
    have hil : Thm env Γc (instT e.lift t.lift k.lift =ₒ
        lamE (instT (fst (div 7 e.lift)) t.lift k.lift) (instT (snd (div 7 e.lift)) t.lift (S k.lift))) := by
      have h := instT_lamE (by otype : Tm env Γc (fst (div 7 e.lift))) (by otype : Tm env Γc (snd (div 7 e.lift))) (by otype : Tm env Γc t.lift) (by otype : Tm env Γc k.lift)
      orw_ [← heq] at h; exact h
    have hfd : Thm env Γc (fst (div 7 (instT e.lift t.lift k.lift)) =ₒ instT (fst (div 7 e.lift)) t.lift k.lift) := by
      orw_ [hil, fst_div7_lamE (by otype) (by otype)]
    orw_ [hfd] at hm5; orw_ [hfd] at hs
    have hspD := div_mod_spec (k := 7) (by decide) (by otype : Tm env Γc (fst (div 7 e.lift)))
    have hne0_D : Thm env Γc (¬ₒ (mod 7 (fst (div 7 e.lift)) =ₒ zero)) := by
      dsimp only [Γc] at hspD hm5 hs ⊢; ointro_c d0; olift_c hspD; olift_c hm5; olift_c hs; olift_c hneP
      let Γd0 := (fun {Γ} (_ : Thm env Γ _) => Γ) d0
      have hDeq : Thm env Γd0 (fst (div 7 e.lift.lift) =ₒ bvarE (div 7 (fst (div 7 e.lift.lift)))) := by
        unfold bvarE tagT; orw_ [d0, add_zero] at hspD; orw_ [add_zero]; exact Thm.conjE1 (by otype) (by otype) hspD
      orw_ [hDeq] at hm5; orw_ [hDeq] at hs
      refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env Γd0 (div 7 (fst (div 7 e.lift.lift)))) (by otype : Tm env Γd0 k.lift.lift))
        (fun hl => by
          olift_c hm5; onorm_c at hl ⊢; orw_ [instT_bvarE_lt (by otype) (by otype) (by otype) hl, mod7_bvarE (by otype)] at hm5
          exact (lit_ne (by decide : 0 ≠ 5)).mp hm5)
        (fun hg => by
          olift_c hm5; olift_c hs; olift_c hneP; onorm_c at hg ⊢
          refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (by otype) hg)
            (fun heqk => by
              olift_c hm5; olift_c hs; olift_c hneP; onorm_c at heqk ⊢
              let Γk := (fun {Γ} (_ : Thm env Γ _) => Γ) heqk
              orw_ [← heqk, instT_bvarE_eq (by otype) (by otype), mod7_liftT (by otype) (by otype) Obj.zeroTy] at hm5
              orw_ [← heqk, instT_bvarE_eq (by otype) (by otype)] at hs
              have hspT := div_mod_spec (k := 7) (by decide) (by otype : Tm env Γk t.lift.lift.lift.lift)
              have hTeq : Thm env Γk (t.lift.lift.lift.lift =ₒ piE (fst (div 7 t.lift.lift.lift.lift)) (snd (div 7 t.lift.lift.lift.lift))) := by
                unfold piE tagT; orw_ [hm5, ← Obj.pair_fst_snd (by otype : Tm env Γk (div 7 t.lift.lift.lift.lift))] at hspT
                exact Thm.conjE1 (by otype) (by otype) hspT
              have hltT : Thm env Γk (liftT k.lift.lift.lift.lift t.lift.lift.lift.lift zero =ₒ
                  piE (liftT k.lift.lift.lift.lift (fst (div 7 t.lift.lift.lift.lift)) zero)
                      (liftT k.lift.lift.lift.lift (snd (div 7 t.lift.lift.lift.lift)) (lit 1))) := by
                have h := liftT_piE (by otype : Tm env Γk k.lift.lift.lift.lift) (by otype : Tm env Γk (fst (div 7 t.lift.lift.lift.lift))) (by otype : Tm env Γk (snd (div 7 t.lift.lift.lift.lift))) Obj.zeroTy
                orw_ [← hTeq] at h; exact h
              orw_ [hltT, snd_div7_piE (by otype) (by otype)] at hs
              have hs' := liftT_eq_sortE_param0 (by otype) (by otype) (litTy 1) hs
              exact hneP.mp (Thm.conjI (by otype) (by otype) hm5 hs'))
            (fun hgt' => by
              olift_c hm5; onorm_c at hgt' ⊢; orw_ [instT_bvarE_gt (by otype) (by otype) (by otype) hgt', mod7_bvarE (by otype)] at hm5
              exact (lit_ne (by decide : 0 ≠ 5)).mp hm5))
    have hm5' : Thm env Γc (mod 7 (fst (div 7 e.lift)) =ₒ lit 5) := by
      orw_ [mod7_instT_of_ne0 (by otype) (by otype) (by otype) hne0_D] at hm5; exact hm5
    have hDeq : Thm env Γc (fst (div 7 e.lift) =ₒ piE (fst (div 7 (fst (div 7 e.lift)))) (snd (div 7 (fst (div 7 e.lift))))) := by
      unfold piE tagT; orw_ [hm5', ← Obj.pair_fst_snd (by otype : Tm env Γc (div 7 (fst (div 7 e.lift))))] at hspD
      exact Thm.conjE1 (by otype) (by otype) hspD
    have hip : Thm env Γc (instT (fst (div 7 e.lift)) t.lift k.lift =ₒ
        piE (instT (fst (div 7 (fst (div 7 e.lift)))) t.lift k.lift)
            (instT (snd (div 7 (fst (div 7 e.lift)))) t.lift (S k.lift))) := by
      have h := instT_piE (by otype : Tm env Γc (fst (div 7 (fst (div 7 e.lift))))) (by otype : Tm env Γc (snd (div 7 (fst (div 7 e.lift))))) (by otype : Tm env Γc t.lift) (by otype : Tm env Γc k.lift)
      orw_ [← hDeq] at h; exact h
    orw_ [hip, snd_div7_piE (by otype) (by otype)] at hs
    have hspB := div_mod_spec (k := 7) (by decide) (by otype : Tm env Γc (snd (div 7 (fst (div 7 e.lift)))))
    have hne0_B : Thm env Γc (¬ₒ (mod 7 (snd (div 7 (fst (div 7 e.lift)))) =ₒ zero)) := by
      dsimp only [Γc] at hspB hs ⊢; ointro_c b0; olift_c hspB; olift_c hs; olift_c hneS
      let Γb0 := (fun {Γ} (_ : Thm env Γ _) => Γ) b0
      have hBeq : Thm env Γb0 (snd (div 7 (fst (div 7 e.lift.lift))) =ₒ bvarE (div 7 (snd (div 7 (fst (div 7 e.lift.lift)))))) := by
        unfold bvarE tagT; orw_ [b0, add_zero] at hspB; orw_ [add_zero]; exact Thm.conjE1 (by otype) (by otype) hspB
      orw_ [hBeq] at hs
      refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env Γb0 (div 7 (snd (div 7 (fst (div 7 e.lift.lift)))))) (by otype : Tm env Γb0 (S k.lift.lift)))
        (fun hl => by
          olift_c hs; onorm_c at hl ⊢; orw_ [instT_bvarE_lt (by otype) (by otype) (by otype) hl] at hs
          have hm := Thm.congr (f := mod 7 (.bvar 0)) (by otype) (by otype) (by otype) hs
          onorm_c at hm; orw_ [mod7_bvarE (by otype), mod7_sortE param0CodeTy] at hm
          exact (lit_ne (by decide : 0 ≠ 1)).mp hm)
        (fun hg => by
          olift_c hs; olift_c hneS; onorm_c at hg ⊢
          refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype) (by otype) hg)
            (fun heqk => by
              olift_c hs; olift_c hneS; onorm_c at heqk ⊢
              orw_ [← heqk, instT_bvarE_eq (by otype) (by otype)] at hs
              exact hneS.mp (liftT_eq_sortE_param0 (by otype) (by otype) Obj.zeroTy hs))
            (fun hgt' => by
              olift_c hs; onorm_c at hgt' ⊢; orw_ [instT_bvarE_gt (by otype) (by otype) (by otype) hgt'] at hs
              have hm := Thm.congr (f := mod 7 (.bvar 0)) (by otype) (by otype) (by otype) hs
              onorm_c at hm; orw_ [mod7_bvarE (by otype), mod7_sortE param0CodeTy] at hm
              exact (lit_ne (by decide : 0 ≠ 1)).mp hm))
    have hm1_B : Thm env Γc (mod 7 (snd (div 7 (fst (div 7 e.lift)))) =ₒ lit 1) := by
      have hm := Thm.congr (f := mod 7 (.bvar 0)) (by otype) (by otype) (by otype) hs
      onorm_c at hm
      orw_ [mod7_instT_of_ne0 (by otype) (by otype) (by otype) hne0_B, mod7_sortE param0CodeTy] at hm
      exact hm
    have hBeq : Thm env Γc (snd (div 7 (fst (div 7 e.lift))) =ₒ sortE (div 7 (snd (div 7 (fst (div 7 e.lift)))))) := by
      unfold sortE tagT; orw_ [hm1_B] at hspB; exact Thm.conjE1 (by otype) (by otype) hspB
    have hBi : Thm env Γc (instT (snd (div 7 (fst (div 7 e.lift)))) t.lift (S k.lift) =ₒ snd (div 7 (fst (div 7 e.lift)))) := by
      have h := instT_sortE (by otype : Tm env Γc (div 7 (snd (div 7 (fst (div 7 e.lift)))))) (by otype : Tm env Γc t.lift) (STy (by otype : Tm env Γc k.lift))
      orw_ [← hBeq] at h; exact h
    orw_ [hBi] at hs
    unfold isParamMotiveLamT
    orw_ [hm4', hm5', hs, eqzT_eq_zero_of_eq (litTy 4) (litTy 4) (Thm.refl (litTy 4)),
      eqzT_eq_zero_of_eq (litTy 5) (litTy 5) (Thm.refl (litTy 5)),
      eqzT_eq_zero_of_eq (by otype) (by otype) (Thm.refl (by otype)), add_zero, add_zero]
  · ointro_c h0
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h0
    have ⟨hm4, hm5, hs⟩ := isParamMotiveLamT_zero_elim (by otype : Tm env Γc e.lift) h0
    have hsp := div_mod_spec (k := 7) (by decide) (by otype : Tm env Γc e.lift)
    have heq : Thm env Γc (e.lift =ₒ lamE (fst (div 7 e.lift)) (snd (div 7 e.lift))) := by
      unfold lamE tagT; orw_ [hm4, ← Obj.pair_fst_snd (by otype : Tm env Γc (div 7 e.lift))] at hsp
      exact Thm.conjE1 (by otype) (by otype) hsp
    have hspD := div_mod_spec (k := 7) (by decide) (by otype : Tm env Γc (fst (div 7 e.lift)))
    have hDeq : Thm env Γc (fst (div 7 e.lift) =ₒ piE (fst (div 7 (fst (div 7 e.lift)))) (sortE param0Code)) := by
      unfold piE tagT; orw_ [hm5, ← Obj.pair_fst_snd (by otype : Tm env Γc (div 7 (fst (div 7 e.lift)))), hs] at hspD
      exact Thm.conjE1 (by otype) (by otype) hspD
    orw_ [heq, hDeq, instT_lamE (by otype) (by otype) (by otype) (by otype),
      instT_piE (by otype) (by otype) (by otype) (by otype),
      instT_sortE param0CodeTy (by otype) (by otype)]
    exact isParamMotiveLamT_zero_lam (by otype) (by otype)

theorem instT_applyLargeT {kf va ka t k : VExpr}
    (hkf : Tm env Γ kf) (hva : Tm env Γ va) (hka : Tm env Γ ka) (ht : Tm env Γ t) (hk : Tm env Γ k)
    (hwf : Thm env Γ (∀ₒ v, instL1T t.lift v =ₒ t.lift)) :
    Thm env Γ (instT (applyLargeT kf va ka) t k =ₒ
      applyLargeT (instT kf t k) va (instT ka t k)) := by
  have hiff := isParamMotiveLamT_instT_of_wf hkf ht hk hwf
  have htw := Thm.allE hwf hva; onorm_c at htw
  refine cases_zero_succ (by otype : Tm env Γ (isParamMotiveLamT kf)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hiff; olift_c htw
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hz
    have hzI := (Thm.conjE2 (by otype) (by otype) hiff).mp hz
    have ⟨hm4, _, _⟩ := isParamMotiveLamT_zero_elim (by otype : Tm env Γc kf.lift) hz
    have hsp := div_mod_spec (k := 7) (by decide) (by otype : Tm env Γc kf.lift)
    have heq : Thm env Γc (kf.lift =ₒ lamE (fst (div 7 kf.lift)) (snd (div 7 kf.lift))) := by
      unfold lamE tagT; orw_ [hm4, ← Obj.pair_fst_snd (by otype : Tm env Γc (div 7 kf.lift))] at hsp
      exact Thm.conjE1 (by otype) (by otype) hsp
    have hsb1 : Thm env Γc (snd (div 7 (instL1T kf.lift va.lift)) =ₒ instL1T (snd (div 7 kf.lift)) va.lift) := by
      have hi := instL1T_lam (by otype : Tm env Γc (fst (div 7 kf.lift))) (by otype : Tm env Γc (snd (div 7 kf.lift))) (by otype : Tm env Γc va.lift)
      orw_ [← heq] at hi
      orw_ [hi, snd_div7_lamE (by otype) (by otype)]
    have hil : Thm env Γc (instT kf.lift t.lift k.lift =ₒ
        lamE (instT (fst (div 7 kf.lift)) t.lift k.lift) (instT (snd (div 7 kf.lift)) t.lift (S k.lift))) := by
      have h := instT_lamE (by otype : Tm env Γc (fst (div 7 kf.lift))) (by otype : Tm env Γc (snd (div 7 kf.lift))) (by otype : Tm env Γc t.lift) (by otype : Tm env Γc k.lift)
      orw_ [← heq] at h; exact h
    have hcomm := instL1T_instT (by otype : Tm env Γc (snd (div 7 kf.lift))) (by otype : Tm env Γc t.lift) (STy (by otype : Tm env Γc k.lift)) (by otype : Tm env Γc va.lift)
    orw_ [htw] at hcomm
    have hsb2 : Thm env Γc (snd (div 7 (instL1T (instT kf.lift t.lift k.lift) va.lift)) =ₒ
        instT (instL1T (snd (div 7 kf.lift)) va.lift) t.lift (S k.lift)) := by
      have hi : Thm env Γc (instL1T (instT kf.lift t.lift k.lift) va.lift =ₒ
          lamE (instL1T (instT (fst (div 7 kf.lift)) t.lift k.lift) va.lift)
               (instL1T (instT (snd (div 7 kf.lift)) t.lift (S k.lift)) va.lift)) := by
        orw_ [hil, instL1T_lam (by otype) (by otype) (by otype)]
      orw_ [hi, snd_div7_lamE (by otype) (by otype), hcomm]
    orw_ [applyLargeT_of_zero (by otype) (by otype) (by otype) hz,
      applyLargeT_of_zero (by otype) (by otype) (by otype) hzI,
      hsb1, hsb2, instT_instT (by otype) (by otype) (by otype) Obj.zeroTy (by otype) (zero_le (by otype)), sub_zero (by otype)]
  · ointro_c; ointro_c hS; olift_c hiff; olift_c htw
    let Γs := (fun {Γ} (_ : Thm env Γ _) => Γ) hS
    have hpos : Thm env Γs (zero <ₒ isParamMotiveLamT kf.lift.lift) := by orw_ [hS]; exact zero_lt_succ (by otype)
    have hposI : Thm env Γs (zero <ₒ isParamMotiveLamT (instT kf.lift.lift t.lift.lift k.lift.lift)) := by
      dsimp only [Γs] at hiff hS ⊢
      refine cases_zero_succ (by otype : Tm env _ (isParamMotiveLamT (instT kf.lift.lift t.lift.lift k.lift.lift))) (by otype) ?_ ?_
      · ointro_c hzI; olift_c hiff; olift_c hS
        have hz := (Thm.conjE1 (by otype) (by otype) hiff).mp hzI
        orw_ [hS] at hz; exact Thm.exfalso ((zero_ne_succ (by otype)).mp (Thm.symm (by otype) Obj.zeroTy hz)) (by otype)
      · ointro_c; ointro_c hSI; orw_ [hSI]; exact zero_lt_succ (by otype)
    have hcomm := instL1T_instT (by otype : Tm env Γs kf.lift.lift) (by otype : Tm env Γs t.lift.lift) (by otype : Tm env Γs k.lift.lift) (by otype : Tm env Γs va.lift.lift)
    orw_ [htw] at hcomm
    orw_ [applyLargeT_of_pos (by otype) (by otype) (by otype) hpos,
      applyLargeT_of_pos (by otype) (by otype) (by otype) hposI,
      instT_appE (by otype) (by otype) (by otype) (by otype), ← hcomm]
theorem isLargeBetaT_zero_of_small {D a γ : VExpr} (hD : Tm env Γ D) (ha : Tm env Γ a) (hγ : Tm env Γ γ)
    (hsm : Thm env Γ (isLargeT D γ =ₒ zero)) :
    Thm env Γ (isLargeBetaT D a γ =ₒ zero) := by
  unfold isLargeBetaT; orw_ [hsm, ifzT_zero]

theorem isLargeBetaT_zero_of_fl3_smallArg {D a γ : VExpr} (hD : Tm env Γ D) (ha : Tm env Γ a) (hγ : Tm env Γ γ)
    (hfl3 : Thm env Γ (flevelT D γ =ₒ lit 3))
    (hsa : Thm env Γ (zero <ₒ sub (lit 2) (flevelT a γ))) :
    Thm env Γ (isLargeBetaT D a γ =ₒ zero) := by
  unfold isLargeBetaT
  refine cases_zero_succ (by otype : Tm env Γ (isLargeT D γ)) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, ifzT_zero]
  · ointro_c; ointro_c hS; olift_c hfl3; olift_c hsa
    orw_ [hS, ifzT_succ, hfl3, eqzT_eq_zero_of_eq (litTy 3) (litTy 3) (Thm.refl (litTy 3)),
      ifzT_zero, ifzT_of_pos (hpos := hsa)]

theorem isLargeBetaT_pos_of_largeArg {D a γ : VExpr} (hD : Tm env Γ D) (ha : Tm env Γ a) (hγ : Tm env Γ γ)
    (hlg : Thm env Γ (zero <ₒ isLargeT D γ))
    (hla : Thm env Γ (sub (lit 2) (flevelT a γ) =ₒ zero)) :
    Thm env Γ (zero <ₒ isLargeBetaT D a γ) := by
  unfold isLargeBetaT
  orw_ [ifzT_of_pos (hpos := hlg), hla, ifzT_zero]
  refine cases_zero_succ (by otype : Tm env Γ (eqzT (flevelT D γ) (lit 3))) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, ifzT_zero]; exact zero_lt_succ Obj.zeroTy
  · ointro_c; ointro_c hS; orw_ [hS, ifzT_succ]; exact zero_lt_succ Obj.zeroTy

theorem isLargeBetaT_pos_of_ne3 {D a γ : VExpr} (hD : Tm env Γ D) (ha : Tm env Γ a) (hγ : Tm env Γ γ)
    (hlg : Thm env Γ (zero <ₒ isLargeT D γ))
    (hne3 : Thm env Γ (¬ₒ (flevelT D γ =ₒ lit 3))) :
    Thm env Γ (zero <ₒ isLargeBetaT D a γ) := by
  unfold isLargeBetaT
  have hp := eqzT_pos_of_ne (by otype : Tm env Γ (flevelT D γ)) (litTy 3) hne3
  orw_ [ifzT_of_pos (hpos := hlg), ifzT_of_pos (hpos := hp)]
  exact zero_lt_succ Obj.zeroTy

end BuilderLemmas

/-! ### Part 2: Simultaneous realizability translator `krRzT` -/

/-- Step function for `krRzT`: returns `pair (pair kr rz) lvl`. -/
noncomputable def krRzStep : VExpr :=
  .lam fn2Ty (.lam nat (.lam nat (
    let e := VExpr.bvar 1
    let st := VExpr.bvar 0
    let x := div 7 e
    let r := mod 7 e
    let γ := stγ st
    let σk := stK st
    let σr := stR st
    let σv := stV st
    let sh := stSh st
    let rc := fun a b => VExpr.app (.app (.bvar 2) a) b
    -- Tag 0: bvar
    let lv0 := nthLvlT x γ
    let b0 := pair (pair (ifzT lv0 trueIT (nthBvarT x σk sh))
                         (ifzT (sub lv0 (lit 1)) truePredCode (nthExprT x σr truePredCode)))
                   (ifzT (sub lv0 (lit 1)) param0Code (nthExprT x σv param0Code))
    -- Tag 1: sort
    let b1 := pair (pair (ifzT (sub (levT x) (lit 1)) predTyCode (sortE param0Code))
                         (lamE predTyCode truePredCode))
                   lvlImax11Code
    -- Tag 2: const
    let fl2 := flevelT e γ
    let b2 := pair (pair (ifzT fl2 trueIT (ifzT (eqzT (fst x) (numT (encName ``Nat.rec))) (recConstT param0Code) e))
                         (ifzT (eqzT (fst x) (numT (encName ``Nat))) rzNatCode truePredCode))
                   (ifzT (sub fl2 (lit 1)) param0Code lvl1Code)
    -- Tag 3: app
    let f := fst x
    let a := snd x
    let pa := rc a st
    let ka := fst (fst pa)
    let ra := snd (fst pa)
    let va := snd pa
    let pf := rc f st
    let kf := fst (fst pf)
    let rf := snd (fst pf)
    let vf := snd pf
    let flf := flevelT f γ
    let normalApp :=
      ifzT flf
        (pair (pair trueIT truePredCode) param0Code)
        (pair (pair (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT kf va ka) (appE kf ka))
                    (ifzT (sub flf (lit 1)) truePredCode (appE rf ka)))
              (ifzT (sub flf (lit 1)) param0Code vf))
    let Df := fst (div 7 f)
    let bf := snd (div 7 f)
    let stBeta := packSt (S (pair (sub (flevelT Df γ) (lit 1)) γ))
      (S (pair ka σk)) (S (pair ra σr)) (S (pair va σv)) sh
    let largeBeta := ifzT (isLargeBetaT Df a γ) normalApp (rc bf stBeta)
    let b3 := disp7 (mod 7 f) normalApp normalApp normalApp normalApp largeBeta normalApp normalApp
    -- Tag 4: lam
    let D4 := fst x
    let b4e := snd x
    let kD4 := sub (flevelT D4 γ) (lit 1)
    let flb4 := flevelT b4e (S (pair kD4 γ))
    let pD4 := rc D4 st
    let pb4 := rc b4e (extSt D4 st)
    let dom4 := ifzT kD4 trueST (fst (fst pD4))
    let b4 := pair (pair (ifzT flb4 trueIT (lamE dom4 (fst (fst pb4))))
                         (ifzT (sub flb4 (lit 1)) truePredCode (lamE dom4 (snd (fst pb4)))))
                   (ifzT (sub flb4 (lit 1)) param0Code (snd pb4))
    -- Tag 5: forallE
    let D5 := fst x
    let B5 := snd x
    let kD5 := sub (flevelT D5 γ) (lit 1)
    let flB5 := flevelT B5 (S (pair kD5 γ))
    let pD5 := rc D5 st
    let pB5 := rc B5 (extSt D5 st)
    let kD5k := fst (fst pD5)
    let rD5 := snd (fst pD5)
    let vD5 := snd pD5
    let kB5 := fst (fst pB5)
    let rB5 := snd (fst pB5)
    let vB5 := snd pB5
    let kr5 :=
      ifzT flB5 trueIT
        (ifzT (eqzT flB5 (lit 1))
          (ifzT kD5 (krPiPropSmallT kD5k kB5) (krPiPropLargeT kD5k rD5 kB5))
          (piE (ifzT kD5 trueST kD5k) kB5))
    let rz5 :=
      ifzT (sub flB5 (lit 1)) truePredCode
        (ifzT kD5 (rzPiSmallT kD5k kB5 rB5) (rzPiLargeT kD5k rD5 kB5 rB5))
    let vl5 := ifzT (sub flB5 (lit 1)) param0Code (imaxLT (ifzT kD5 zero vD5) vB5)
    let b5 := pair (pair kr5 rz5) vl5
    -- Tag 6: proj
    let pe6 := rc (snd (snd x)) st
    let b6 := pair (pair trueIT truePredCode)
      (ifzT (sub (flevelT (snd (snd x)) γ) (lit 1)) param0Code (snd pe6))
    disp7 r b0 b1 b2 b3 b4 b5 b6)))

/-- Simultaneous object-level realizability translator returning `pair (pair kr rz) lvl`. -/
noncomputable def krRzT (e st : VExpr) : VExpr := srecFn krRzStep e st
noncomputable def krT (e st : VExpr) : VExpr := fst (fst (krRzT e st))
noncomputable def rzT (e st : VExpr) : VExpr := snd (fst (krRzT e st))
noncomputable def krLevelT (e st : VExpr) : VExpr := snd (krRzT e st)

section KrRzSimpTy
private theorem inert_krRzStep : Inert krRzStep :=
  inert_of_lift1_eq (by
    simp only [krRzStep, div, mod, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, disp7_liftN,
      ifzT_liftN, eqzT_liftN, flevelT_liftN, isLargeBetaT_liftN, levT_liftN, nthLvlT_liftN,
      nthBvarT_liftN, nthExprT_liftN, appE_liftN, applyLargeT_liftN,
      krPiPropSmallT_liftN, krPiPropLargeT_liftN, rzPiSmallT_liftN, rzPiLargeT_liftN,
      packSt_liftN, extSt_liftN, stγ_liftN, stK_liftN, stR_liftN, stV_liftN, stSh_liftN,
      recConstT_liftN, sortE_liftN, lamE_liftN, piE_liftN, imaxLT_liftN,
      predTyCode_liftN, truePredCode_liftN, rzNatCode_liftN, param0Code_liftN, lvl1Code_liftN,
      lvlImax11Code_liftN, trueST_liftN, trueIT_liftN, numT_liftN, lit_liftN,
      zero_liftN, S_liftN, app2_liftN, fn_liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem krRzT_liftN {e st : VExpr} {m k : Nat} :
    (krRzT e st).liftN m k = krRzT (e.liftN m k) (st.liftN m k) := srecFn_liftN inert_krRzStep m k
@[obj_simp] theorem krRzT_inst {e st x : VExpr} {k : Nat} :
    (krRzT e st).inst x k = krRzT (e.inst x k) (st.inst x k) := srecFn_inst inert_krRzStep k
@[obj_simp] theorem krT_liftN {e st : VExpr} {m k : Nat} :
    (krT e st).liftN m k = krT (e.liftN m k) (st.liftN m k) := by simp only [krT, obj_simp]
@[obj_simp] theorem krT_inst {e st x : VExpr} {k : Nat} :
    (krT e st).inst x k = krT (e.inst x k) (st.inst x k) := by simp only [krT, fst_inst', krRzT_inst]
@[obj_simp] theorem rzT_liftN {e st : VExpr} {m k : Nat} :
    (rzT e st).liftN m k = rzT (e.liftN m k) (st.liftN m k) := by simp only [rzT, obj_simp]
@[obj_simp] theorem rzT_inst {e st x : VExpr} {k : Nat} :
    (rzT e st).inst x k = rzT (e.inst x k) (st.inst x k) := by simp only [rzT, fst_inst', snd_inst', krRzT_inst]
@[obj_simp] theorem krLevelT_liftN {e st : VExpr} {m k : Nat} :
    (krLevelT e st).liftN m k = krLevelT (e.liftN m k) (st.liftN m k) := by simp only [krLevelT, obj_simp]
@[obj_simp] theorem krLevelT_inst {e st x : VExpr} {k : Nat} :
    (krLevelT e st).inst x k = krLevelT (e.inst x k) (st.inst x k) := by simp only [krLevelT, snd_inst', krRzT_inst]

section Ty
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

/-- Parameterized body of `krRzStep` for a given recursive function `rc`, expression `e`, and state `st`. -/
noncomputable def krRzBody (rc e st : VExpr) : VExpr :=
  let x := div 7 e
  let r := mod 7 e
  let γ := stγ st
  let σk := stK st
  let σr := stR st
  let σv := stV st
  let sh := stSh st
  let lv0 := nthLvlT x γ
  let b0 := pair (pair (ifzT lv0 trueIT (nthBvarT x σk sh))
                       (ifzT (sub lv0 (lit 1)) truePredCode (nthExprT x σr truePredCode)))
                 (ifzT (sub lv0 (lit 1)) param0Code (nthExprT x σv param0Code))
  let b1 := pair (pair (ifzT (sub (levT x) (lit 1)) predTyCode (sortE param0Code))
                       (lamE predTyCode truePredCode))
                 lvlImax11Code
  let fl2 := flevelT e γ
  let b2 := pair (pair (ifzT fl2 trueIT (ifzT (eqzT (fst x) (numT (encName ``Nat.rec))) (recConstT param0Code) e))
                       (ifzT (eqzT (fst x) (numT (encName ``Nat))) rzNatCode truePredCode))
                 (ifzT (sub fl2 (lit 1)) param0Code lvl1Code)
  let f := fst x
  let a := snd x
  let pa := VExpr.app (.app rc a) st
  let ka := fst (fst pa)
  let ra := snd (fst pa)
  let va := snd pa
  let pf := VExpr.app (.app rc f) st
  let kf := fst (fst pf)
  let rf := snd (fst pf)
  let vf := snd pf
  let flf := flevelT f γ
  let normalApp :=
    ifzT flf
      (pair (pair trueIT truePredCode) param0Code)
      (pair (pair (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT kf va ka) (appE kf ka))
                  (ifzT (sub flf (lit 1)) truePredCode (appE rf ka)))
            (ifzT (sub flf (lit 1)) param0Code vf))
  let Df := fst (div 7 f)
  let bf := snd (div 7 f)
  let stBeta := packSt (S (pair (sub (flevelT Df γ) (lit 1)) γ))
    (S (pair ka σk)) (S (pair ra σr)) (S (pair va σv)) sh
  let largeBeta := ifzT (isLargeBetaT Df a γ) normalApp (VExpr.app (.app rc bf) stBeta)
  let b3 := disp7 (mod 7 f) normalApp normalApp normalApp normalApp largeBeta normalApp normalApp
  let D4 := fst x
  let b4e := snd x
  let kD4 := sub (flevelT D4 γ) (lit 1)
  let flb4 := flevelT b4e (S (pair kD4 γ))
  let pD4 := VExpr.app (.app rc D4) st
  let pb4 := VExpr.app (.app rc b4e) (extSt D4 st)
  let dom4 := ifzT kD4 trueST (fst (fst pD4))
  let b4 := pair (pair (ifzT flb4 trueIT (lamE dom4 (fst (fst pb4))))
                       (ifzT (sub flb4 (lit 1)) truePredCode (lamE dom4 (snd (fst pb4)))))
                 (ifzT (sub flb4 (lit 1)) param0Code (snd pb4))
  let D5 := fst x
  let B5 := snd x
  let kD5 := sub (flevelT D5 γ) (lit 1)
  let flB5 := flevelT B5 (S (pair kD5 γ))
  let pD5 := VExpr.app (.app rc D5) st
  let pB5 := VExpr.app (.app rc B5) (extSt D5 st)
  let kD5k := fst (fst pD5)
  let rD5 := snd (fst pD5)
  let vD5 := snd pD5
  let kB5 := fst (fst pB5)
  let rB5 := snd (fst pB5)
  let vB5 := snd pB5
  let kr5 :=
    ifzT flB5 trueIT
      (ifzT (eqzT flB5 (lit 1))
        (ifzT kD5 (krPiPropSmallT kD5k kB5) (krPiPropLargeT kD5k rD5 kB5))
        (piE (ifzT kD5 trueST kD5k) kB5))
  let rz5 :=
    ifzT (sub flB5 (lit 1)) truePredCode
      (ifzT kD5 (rzPiSmallT kD5k kB5 rB5) (rzPiLargeT kD5k rD5 kB5 rB5))
  let vl5 := ifzT (sub flB5 (lit 1)) param0Code (imaxLT (ifzT kD5 zero vD5) vB5)
  let b5 := pair (pair kr5 rz5) vl5
  let pe6 := VExpr.app (.app rc (snd (snd x))) st
  let b6 := pair (pair trueIT truePredCode)
    (ifzT (sub (flevelT (snd (snd x)) γ) (lit 1)) param0Code (snd pe6))
  disp7 r b0 b1 b2 b3 b4 b5 b6

private theorem krRzBody_ty {Δ : List VExpr} {rc e st : VExpr}
    (hrc : env.HasType Δ rc fn2Ty) (he : Tm env Δ e) (hst : Tm env Δ st) :
    Tm env Δ (krRzBody rc e st) := by
  unfold krRzBody
  have hfd : Tm env Δ (fst (div 7 e)) := by otype
  have hsd : Tm env Δ (snd (div 7 e)) := by otype
  have hssd : Tm env Δ (snd (snd (div 7 e))) := by otype
  have _hpa : Tm env Δ (.app (.app rc (snd (div 7 e))) st) := app2_fn_ty' hrc hsd hst
  have _hpf : Tm env Δ (.app (.app rc (fst (div 7 e))) st) := app2_fn_ty' hrc hfd hst
  have _hpb : Tm env Δ (.app (.app rc (snd (div 7 (fst (div 7 e)))))
      (packSt (S (pair (sub (flevelT (fst (div 7 (fst (div 7 e)))) (stγ st)) (lit 1)) (stγ st)))
        (S (pair (fst (fst (.app (.app rc (snd (div 7 e))) st))) (stK st)))
        (S (pair (snd (fst (.app (.app rc (snd (div 7 e))) st))) (stR st)))
        (S (pair (snd (.app (.app rc (snd (div 7 e))) st)) (stV st))) (stSh st))) :=
    app2_fn_ty' hrc (by otype) (by otype)
  have _hpext : Tm env Δ (.app (.app rc (snd (div 7 e))) (extSt (fst (div 7 e)) st)) :=
    app2_fn_ty' hrc hsd (extStTy hfd hst)
  have _hpe6 : Tm env Δ (.app (.app rc (snd (snd (div 7 e)))) st) := app2_fn_ty' hrc hssd hst
  otype

private theorem krRzStep_body_ty {Δ : List VExpr} :
    Tm env (nat :: nat :: fn2Ty :: Δ) (krRzBody (.bvar 2) (.bvar 1) (.bvar 0)) :=
  krRzBody_ty (by
      have h : env.HasType (nat :: nat :: fn2Ty :: Δ) (.bvar 2) (fn2Ty.lift.lift.lift) :=
        HasType.bvar (.succ (.succ .zero))
      simpa only [VExpr.lift, inert_fn2Ty.liftN 1 0] using h)
    (by otype) (by otype)

private theorem krRzStep_ty : env.HasType [] krRzStep (.forallE fn2Ty fn2Ty) :=
  .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT krRzStep_body_ty))

theorem krRzTTy {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st) :
    Tm env Γ (krRzT e st) := srecFn_ty krRzStep_ty he hst
theorem krTTy {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st) :
    Tm env Γ (krT e st) := by unfold krT; have _ := krRzTTy he hst; otype
theorem rzTTy {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st) :
    Tm env Γ (rzT e st) := by unfold rzT; have _ := krRzTTy he hst; otype
theorem krLevelTTy {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st) :
    Tm env Γ (krLevelT e st) := by unfold krLevelT; have _ := krRzTTy he hst; otype

end Ty
end KrRzSimpTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine krRzTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine krTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine rzTTy ?_ ?_) <;> otype))
macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine krLevelTTy ?_ ?_) <;> otype))

section KrRzLemmas
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 1200000

/-- Two-hole congruence: given `eq1 : a1 = b1` and `eq2 : a2 = b2`, rewrite `C[a1, a2] = C[b1, b2]`. -/
private theorem cong2 {Δ' : List VExpr} {C : VExpr} {a1 b1 a2 b2 : VExpr}
    (hC : Tm env (nat :: nat :: Δ') C)
    (ha1 : Tm env Δ' a1) (hb1 : Tm env Δ' b1) (ha2 : Tm env Δ' a2) (hb2 : Tm env Δ' b2)
    (e1 : Thm env Δ' (a1 =ₒ b1)) (e2 : Thm env Δ' (a2 =ₒ b2)) :
    Thm env Δ' ((C.inst a1 1).inst a2 0 =ₒ (C.inst b1 1).inst b2 0) := by
  have h1 := Thm.congr (f := C.inst a2.lift 0)
    (by simpa only [nat_inst] using hC.instN .zero (weakNat ha2)) ha1 hb1 e1
  have h2 := Thm.congr (f := C.inst b1 1)
    (by simpa only [nat_inst] using hC.instN (.succ .zero) hb1) ha2 hb2 e2
  have eqL : (C.inst a2.lift 0).inst a1 0 = (C.inst a1 1).inst a2 0 := by
    simpa only [VExpr.lift] using (VExpr.inst_inst_lo C a1 a2 0 0).symm
  have eqM : (C.inst a2.lift 0).inst b1 0 = (C.inst b1 1).inst a2 0 := by
    simpa only [VExpr.lift] using (VExpr.inst_inst_lo C b1 a2 0 0).symm
  rw [eqL, eqM] at h1
  exact Thm.trans (by simpa only [nat_inst] using (hC.instN (.succ .zero) ha1).instN .zero ha2)
    (by simpa only [nat_inst] using (hC.instN (.succ .zero) hb1).instN .zero ha2)
    (by simpa only [nat_inst] using (hC.instN (.succ .zero) hb1).instN .zero hb2) h1 h2

private theorem pairTy {Δ' : List VExpr} {a b : VExpr} (ha : Tm env Δ' a) (hb : Tm env Δ' b) :
    Tm env Δ' (pair a b) := by otype

private theorem pair_congr {Δ' : List VExpr} {a1 b1 a2 b2 : VExpr}
    (e1 : Thm env Δ' (a1 =ₒ b1)) (e2 : Thm env Δ' (a2 =ₒ b2))
    (ha1 : Tm env Δ' a1 := by otype) (hb1 : Tm env Δ' b1 := by otype)
    (ha2 : Tm env Δ' a2 := by otype) (hb2 : Tm env Δ' b2 := by otype) :
    Thm env Δ' (pair a1 a2 =ₒ pair b1 b2) := by
  have h := cong2 (C := pair (.bvar 1) (.bvar 0)) (by otype) ha1 hb1 ha2 hb2 e1 e2
  simpa only [pair_inst_nr, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift] using h

set_option maxHeartbeats 4000000 in
/-- Congruence for `krRzBody` on each tag given equalities on the recursive calls. -/
private theorem krRzBody_congr {Δ : List VExpr} {f g e st : VExpr}
    (hf : env.HasType Δ f fn2Ty) (hg : env.HasType Δ g fn2Ty)
    (he : Tm env Δ e) (hst : Tm env Δ st)
    (hApp : Thm env Δ (mod 7 e =ₒ lit 3 →ₒ
      .app (.app f (fst (div 7 e))) st =ₒ .app (.app g (fst (div 7 e))) st ∧ₒ
      .app (.app f (snd (div 7 e))) st =ₒ .app (.app g (snd (div 7 e))) st ∧ₒ
      (mod 7 (fst (div 7 e)) =ₒ lit 4 →ₒ
        ∀ₒ st', .app (.app f.lift (snd (div 7 (fst (div 7 e.lift))))) st' =ₒ
                .app (.app g.lift (snd (div 7 (fst (div 7 e.lift))))) st')))
    (hLam : Thm env Δ (mod 7 e =ₒ lit 4 →ₒ
      .app (.app f (fst (div 7 e))) st =ₒ .app (.app g (fst (div 7 e))) st ∧ₒ
      .app (.app f (snd (div 7 e))) (extSt (fst (div 7 e)) st) =ₒ
      .app (.app g (snd (div 7 e))) (extSt (fst (div 7 e)) st)))
    (hPi : Thm env Δ (mod 7 e =ₒ lit 5 →ₒ
      .app (.app f (fst (div 7 e))) st =ₒ .app (.app g (fst (div 7 e))) st ∧ₒ
      .app (.app f (snd (div 7 e))) (extSt (fst (div 7 e)) st) =ₒ
      .app (.app g (snd (div 7 e))) (extSt (fst (div 7 e)) st)))
    (hProj : Thm env Δ (mod 7 e =ₒ lit 6 →ₒ
      .app (.app f (snd (snd (div 7 e)))) st =ₒ .app (.app g (snd (snd (div 7 e)))) st)) :
    Thm env Δ (krRzBody f e st =ₒ krRzBody g e st) := by
  unfold krRzBody
  have hfd : Tm env Δ (fst (div 7 e)) := by otype
  have hsd : Tm env Δ (snd (div 7 e)) := by otype
  have hssd : Tm env Δ (snd (snd (div 7 e))) := by otype
  have _hpa_f := app2_fn_ty' hf hsd hst
  have _hpf_f := app2_fn_ty' hf hfd hst
  have _hpb_f : Tm env Δ (.app (.app f (snd (div 7 (fst (div 7 e)))))
      (packSt (S (pair (sub (flevelT (fst (div 7 (fst (div 7 e)))) (stγ st)) (lit 1)) (stγ st)))
        (S (pair (fst (fst (.app (.app f (snd (div 7 e))) st))) (stK st)))
        (S (pair (snd (fst (.app (.app f (snd (div 7 e))) st))) (stR st)))
        (S (pair (snd (.app (.app f (snd (div 7 e))) st)) (stV st))) (stSh st))) :=
    app2_fn_ty' hf (by otype) (by otype)
  have _hpext_f := app2_fn_ty' hf hsd (extStTy hfd hst)
  have _hpe6_f := app2_fn_ty' hf hssd hst
  have _hpa_g := app2_fn_ty' hg hsd hst
  have _hpf_g := app2_fn_ty' hg hfd hst
  have _hpb_g : Tm env Δ (.app (.app g (snd (div 7 (fst (div 7 e)))))
      (packSt (S (pair (sub (flevelT (fst (div 7 (fst (div 7 e)))) (stγ st)) (lit 1)) (stγ st)))
        (S (pair (fst (fst (.app (.app g (snd (div 7 e))) st))) (stK st)))
        (S (pair (snd (fst (.app (.app g (snd (div 7 e))) st))) (stR st)))
        (S (pair (snd (.app (.app g (snd (div 7 e))) st)) (stV st))) (stSh st))) :=
    app2_fn_ty' hg (by otype) (by otype)
  have _hpext_g := app2_fn_ty' hg hsd (extStTy hfd hst)
  have _hpe6_g := app2_fn_ty' hg hssd hst
  refine disp7_tag7_congr he (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    (Thm.introH (by otype) fun _ => by onorm_c; orefl)
    (Thm.introH (by otype) fun _ => by onorm_c; orefl)
    (Thm.introH (by otype) fun _ => by onorm_c; orefl)
    ?_ ?_ ?_ ?_
  · refine Thm.introH (by otype) fun h3 => ?_
    let Δ1 := (mod 7 e =ₒ lit 3) :: Δ
    have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
    have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
    have he1 : Tm env Δ1 e.lift := weakNat he
    have hst1 : Tm env Δ1 st.lift := weakNat hst
    have hpf_f := app2_fn_ty' hf1 (by otype : Tm env Δ1 (fst (div 7 e.lift))) hst1
    have hpf_g := app2_fn_ty' hg1 (by otype : Tm env Δ1 (fst (div 7 e.lift))) hst1
    have hpa_f := app2_fn_ty' hf1 (by otype : Tm env Δ1 (snd (div 7 e.lift))) hst1
    have hpa_g := app2_fn_ty' hg1 (by otype : Tm env Δ1 (snd (div 7 e.lift))) hst1
    have hApp1 := hApp.weak (A := mod 7 e =ₒ lit 3); onorm_c at hApp1 h3
    have h3' := hApp1.mp h3
    have hty_f : env.HasType Δ1 (.app (.app f.lift (fst (div 7 e.lift))) st.lift =ₒ .app (.app g.lift (fst (div 7 e.lift))) st.lift) (.sort .zero) :=
      EqNTy hpf_f hpf_g
    have hty_a : env.HasType Δ1 (.app (.app f.lift (snd (div 7 e.lift))) st.lift =ₒ .app (.app g.lift (snd (div 7 e.lift))) st.lift) (.sort .zero) :=
      EqNTy hpa_f hpa_g
    have hf1w : env.HasType (nat :: Δ1) f.lift.lift fn2Ty := by
      simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf1.weak
    have hg1w : env.HasType (nat :: Δ1) g.lift.lift fn2Ty := by
      simpa only [inert_fn2Ty.liftN, VExpr.lift] using hg1.weak
    have hty_b : env.HasType Δ1 (mod 7 (fst (div 7 e.lift)) =ₒ lit 4 →ₒ
        ∀ₒ st', .app (.app f.lift.lift (snd (div 7 (fst (div 7 e.lift.lift))))) st' =ₒ
                .app (.app g.lift.lift (snd (div 7 (fst (div 7 e.lift.lift))))) st') (.sort .zero) :=
      impTy (by otype) (allTy (EqNTy (app2_fn_ty' hf1w (by otype) (by otype)) (app2_fn_ty' hg1w (by otype) (by otype))))
    have eqf := Thm.conjE1 hty_f (conjTy hty_a hty_b) h3'
    have hrest := Thm.conjE2 hty_f (conjTy hty_a hty_b) h3'
    have eqa := Thm.conjE1 hty_a hty_b hrest
    have hbeta := Thm.conjE2 hty_a hty_b hrest
    let Cnorm : VExpr :=
      let flf := flevelT (fst (div 7 e.lift.lift.lift)) (stγ st.lift.lift.lift)
      let fla := flevelT (snd (div 7 e.lift.lift.lift)) (stγ st.lift.lift.lift)
      let kf := fst (fst (.bvar 1)); let rf := snd (fst (.bvar 1)); let vf := snd (.bvar 1)
      let ka := fst (fst (.bvar 0)); let va := snd (.bvar 0)
      ifzT flf (pair (pair trueIT truePredCode) param0Code)
        (pair (pair (ifzT (sub (lit 2) fla) (applyLargeT kf va ka) (appE kf ka)) (ifzT (sub flf (lit 1)) truePredCode (appE rf ka)))
              (ifzT (sub flf (lit 1)) param0Code vf))
    have hnormEq := cong2 (C := Cnorm) (by unfold Cnorm; otype) hpf_f hpf_g hpa_f hpa_g eqf eqa
    simp only [Cnorm, ifzT_inst, flevelT_inst, stγ_inst, fst_inst', snd_inst', div_inst',
      pair_inst_nr, appE_inst, applyLargeT_inst, sub_inst, lit_inst, trueIT_inst,
      truePredCode_inst, param0Code_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
      Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift_succ, inst_lift] at hnormEq
    let mkNorm : VExpr → VExpr := fun fn =>
      let pf := .app (.app fn (fst (div 7 e.lift))) st.lift
      let pa := .app (.app fn (snd (div 7 e.lift))) st.lift
      let flf := flevelT (fst (div 7 e.lift)) (stγ st.lift)
      let fla := flevelT (snd (div 7 e.lift)) (stγ st.lift)
      ifzT flf (pair (pair trueIT truePredCode) param0Code)
        (pair (pair (ifzT (sub (lit 2) fla) (applyLargeT (fst (fst pf)) (snd pa) (fst (fst pa))) (appE (fst (fst pf)) (fst (fst pa)))) (ifzT (sub flf (lit 1)) truePredCode (appE (snd (fst pf)) (fst (fst pa)))))
              (ifzT (sub flf (lit 1)) param0Code (snd pf)))
    have hnormT_f : Tm env Δ1 (mkNorm f.lift) := by dsimp only [mkNorm]; otype
    have hnormT_g : Tm env Δ1 (mkNorm g.lift) := by dsimp only [mkNorm]; otype
    have hcond1 : Tm env Δ1 (isLargeBetaT (fst (div 7 (fst (div 7 e.lift)))) (snd (div 7 e.lift)) (stγ st.lift)) := by otype
    have hdisp := disp7_tag7_congr (by otype : Tm env Δ1 (fst (div 7 e.lift)))
      hnormT_f hnormT_f hnormT_f hnormT_f
      (ifzTTy hcond1 hnormT_f (app2_fn_ty' hf1 (by otype : Tm env Δ1 (snd (div 7 (fst (div 7 e.lift))))) (by otype : Tm env Δ1
        (packSt (S (pair (sub (flevelT (fst (div 7 (fst (div 7 e.lift)))) (stγ st.lift)) (lit 1)) (stγ st.lift)))
          (S (pair (fst (fst (.app (.app f.lift (snd (div 7 e.lift))) st.lift))) (stK st.lift)))
          (S (pair (snd (fst (.app (.app f.lift (snd (div 7 e.lift))) st.lift))) (stR st.lift)))
          (S (pair (snd (.app (.app f.lift (snd (div 7 e.lift))) st.lift)) (stV st.lift))) (stSh st.lift)))))
      hnormT_f hnormT_f
      hnormT_g hnormT_g hnormT_g hnormT_g
      (ifzTTy hcond1 hnormT_g (app2_fn_ty' hg1 (by otype : Tm env Δ1 (snd (div 7 (fst (div 7 e.lift))))) (by otype : Tm env Δ1
        (packSt (S (pair (sub (flevelT (fst (div 7 (fst (div 7 e.lift)))) (stγ st.lift)) (lit 1)) (stγ st.lift)))
          (S (pair (fst (fst (.app (.app g.lift (snd (div 7 e.lift))) st.lift))) (stK st.lift)))
          (S (pair (snd (fst (.app (.app g.lift (snd (div 7 e.lift))) st.lift))) (stR st.lift)))
          (S (pair (snd (.app (.app g.lift (snd (div 7 e.lift))) st.lift)) (stV st.lift))) (stSh st.lift)))))
      hnormT_g hnormT_g
      (Thm.introH (by otype) fun _ => by exact (hnormEq.weak (A := mod 7 (fst (div 7 e.lift)) =ₒ lit 0)).cast (by simp only [mkNorm, VExpr_lift_nr, obj_simp, fst, snd, div]))
      (Thm.introH (by otype) fun _ => by exact (hnormEq.weak (A := mod 7 (fst (div 7 e.lift)) =ₒ lit 1)).cast (by simp only [mkNorm, VExpr_lift_nr, obj_simp, fst, snd, div]))
      (Thm.introH (by otype) fun _ => by exact (hnormEq.weak (A := mod 7 (fst (div 7 e.lift)) =ₒ lit 2)).cast (by simp only [mkNorm, VExpr_lift_nr, obj_simp, fst, snd, div]))
      (Thm.introH (by otype) fun _ => by exact (hnormEq.weak (A := mod 7 (fst (div 7 e.lift)) =ₒ lit 3)).cast (by simp only [mkNorm, VExpr_lift_nr, obj_simp, fst, snd, div]))
      (by
        refine Thm.introH (by otype) fun h4 => ?_
        let Δ2 := (mod 7 (fst (div 7 e.lift)) =ₒ lit 4) :: Δ1
        have hf2 : env.HasType Δ2 f.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using hf1.weak
        have hg2 : env.HasType Δ2 g.lift.lift fn2Ty := by simpa only [Δ2, inert_fn2Ty.liftN, VExpr.lift] using hg1.weak
        have he2 : Tm env Δ2 e.lift.lift := weakNat he1
        have hst2 : Tm env Δ2 st.lift.lift := weakNat hst1
        have eqa2 := eqa.weak (A := mod 7 (fst (div 7 e.lift)) =ₒ lit 4); onorm_c at eqa2
        have hnormEq2 := hnormEq.weak (A := mod 7 (fst (div 7 e.lift)) =ₒ lit 4); onorm_c at hnormEq2
        have hbeta1 := hbeta.weak (A := mod 7 (fst (div 7 e.lift)) =ₒ lit 4); onorm_c at hbeta1 h4
        have hbf_all := hbeta1.mp h4
        let mkStB : VExpr → VExpr := fun pa =>
          packSt (S (pair (sub (flevelT (fst (div 7 (fst (div 7 e.lift.lift)))) (stγ st.lift.lift)) (lit 1)) (stγ st.lift.lift)))
            (S (pair (fst (fst pa)) (stK st.lift.lift)))
            (S (pair (snd (fst pa)) (stR st.lift.lift)))
            (S (pair (snd pa) (stV st.lift.lift))) (stSh st.lift.lift)
        have hpa_f2 := app2_fn_ty' hf2 (by otype : Tm env Δ2 (snd (div 7 e.lift.lift))) hst2
        have hpa_g2 := app2_fn_ty' hg2 (by otype : Tm env Δ2 (snd (div 7 e.lift.lift))) hst2
        have hstB_f : Tm env Δ2 (mkStB (.app (.app f.lift.lift (snd (div 7 e.lift.lift))) st.lift.lift)) := by
          dsimp only [mkStB]; otype
        have hstB_g : Tm env Δ2 (mkStB (.app (.app g.lift.lift (snd (div 7 e.lift.lift))) st.lift.lift)) := by
          dsimp only [mkStB]; otype
        have hstB_eq : Thm env Δ2 (mkStB (.app (.app f.lift.lift (snd (div 7 e.lift.lift))) st.lift.lift) =ₒ
            mkStB (.app (.app g.lift.lift (snd (div 7 e.lift.lift))) st.lift.lift)) := by
          have h := Thm.congr (f := packSt (S (pair (sub (flevelT (fst (div 7 (fst (div 7 e.lift.lift.lift)))) (stγ st.lift.lift.lift)) (lit 1)) (stγ st.lift.lift.lift)))
              (S (pair (fst (fst (.bvar 0))) (stK st.lift.lift.lift)))
              (S (pair (snd (fst (.bvar 0))) (stR st.lift.lift.lift)))
              (S (pair (snd (.bvar 0)) (stV st.lift.lift.lift))) (stSh st.lift.lift.lift))
            (by otype) hpa_f2 hpa_g2 eqa2
          simpa only [mkStB, packSt_inst, S_inst_nr, pair_inst_nr, sub_inst, flevelT_inst, lit_inst,
            fst_inst', snd_inst', div_inst', stγ_inst, stK_inst, stR_inst, stV_inst, stSh_inst,
            VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] using h
        have hbf_step1 := Thm.allE hbf_all hstB_f
        simp only [VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero,
          inst_lift, EqN_inst, snd_inst', fst_inst', div_inst'] at hbf_step1
        have hbf_step2 : Thm env Δ2 (.app (.app g.lift.lift (snd (div 7 (fst (div 7 e.lift.lift))))) (mkStB (.app (.app f.lift.lift (snd (div 7 e.lift.lift))) st.lift.lift)) =ₒ
            .app (.app g.lift.lift (snd (div 7 (fst (div 7 e.lift.lift))))) (mkStB (.app (.app g.lift.lift (snd (div 7 e.lift.lift))) st.lift.lift))) := by
          have hg3 : env.HasType (nat :: Δ2) g.lift.lift.lift fn2Ty := by
            simpa only [inert_fn2Ty.liftN, VExpr.lift] using hg2.weak
          have h := Thm.congr (f := .app (.app g.lift.lift.lift (snd (div 7 (fst (div 7 e.lift.lift.lift))))) (.bvar 0))
            (app2_fn_ty' hg3 (by otype) (by otype)) hstB_f hstB_g hstB_eq
          simpa only [VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero,
            inst_lift, snd_inst', fst_inst', div_inst'] using h
        have hbf_eq := Thm.trans (app2_fn_ty' hf2 (by otype) hstB_f) (app2_fn_ty' hg2 (by otype) hstB_f)
          (app2_fn_ty' hg2 (by otype) hstB_g) hbf_step1 hbf_step2
        have hnormT_f2 : Tm env Δ2 (mkNorm f.lift).lift := weakNat hnormT_f
        have hnormT_g2 : Tm env Δ2 (mkNorm g.lift).lift := weakNat hnormT_g
        simp only [mkNorm, VExpr_lift_nr, obj_simp] at hnormT_f2 hnormT_g2
        have hcond2 : Tm env Δ2 (isLargeBetaT (fst (div 7 (fst (div 7 e.lift.lift)))) (snd (div 7 e.lift.lift)) (stγ st.lift.lift)) := by otype
        have hbf2_f := app2_fn_ty' hf2 (by otype : Tm env Δ2 (snd (div 7 (fst (div 7 e.lift.lift))))) hstB_f
        have hbf2_g := app2_fn_ty' hg2 (by otype : Tm env Δ2 (snd (div 7 (fst (div 7 e.lift.lift))))) hstB_g
        have hres := Thm.trans
          (ifzTTy hcond2 hnormT_f2 hbf2_f)
          (ifzTTy hcond2 hnormT_g2 hbf2_f)
          (ifzTTy hcond2 hnormT_g2 hbf2_g)
          (ifzT_congr_a hcond2 hnormT_f2 hnormT_g2 hbf2_f hnormEq2)
          (ifzT_congr_b hcond2 hnormT_g2 hbf2_f hbf2_g hbf_eq)
        exact hres.cast (by simp only [mkNorm, mkStB, VExpr_lift_nr, obj_simp, fst, snd, div]))
      (Thm.introH (by otype) fun _ => by exact (hnormEq.weak (A := mod 7 (fst (div 7 e.lift)) =ₒ lit 5)).cast (by simp only [mkNorm, VExpr_lift_nr, obj_simp, fst, snd, div]))
      (Thm.introH (by otype) fun _ => by exact (hnormEq.weak (A := mod 7 (fst (div 7 e.lift)) =ₒ lit 6)).cast (by simp only [mkNorm, VExpr_lift_nr, obj_simp, fst, snd, div]))
    exact hdisp.cast (by simp only [mkNorm, VExpr_lift_nr, obj_simp, fst, snd, div, mod])
  · refine Thm.introH (by otype) fun h4 => ?_
    let Δ1 := (mod 7 e =ₒ lit 4) :: Δ
    have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
    have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
    have hpD_f := app2_fn_ty' hf1 (by otype : Tm env Δ1 (fst (div 7 e.lift))) (weakNat hst)
    have hpD_g := app2_fn_ty' hg1 (by otype : Tm env Δ1 (fst (div 7 e.lift))) (weakNat hst)
    have hpb_f := app2_fn_ty' hf1 (by otype : Tm env Δ1 (snd (div 7 e.lift))) (extStTy (by otype : Tm env Δ1 (fst (div 7 e.lift))) (weakNat hst))
    have hpb_g := app2_fn_ty' hg1 (by otype : Tm env Δ1 (snd (div 7 e.lift))) (extStTy (by otype : Tm env Δ1 (fst (div 7 e.lift))) (weakNat hst))
    have hLam1 := hLam.weak (A := mod 7 e =ₒ lit 4); onorm_c at hLam1 h4
    have h4' := hLam1.mp h4
    have eqD := Thm.conjE1 (EqNTy hpD_f hpD_g) (EqNTy hpb_f hpb_g) h4'
    have eqb := Thm.conjE2 (EqNTy hpD_f hpD_g) (EqNTy hpb_f hpb_g) h4'
    let D3 := fst (div 7 e.lift.lift.lift); let b3 := snd (div 7 e.lift.lift.lift); let γ3 := stγ st.lift.lift.lift
    let kD3 := sub (flevelT D3 γ3) (lit 1); let flb3 := flevelT b3 (S (pair kD3 γ3))
    let dom3 := ifzT kD3 trueST (fst (fst (.bvar 1)))
    let C4k : VExpr := ifzT flb3 trueIT (lamE dom3 (fst (fst (.bvar 0))))
    let C4r : VExpr := ifzT (sub flb3 (lit 1)) truePredCode (lamE dom3 (snd (fst (.bvar 0))))
    let C4v : VExpr := ifzT (sub flb3 (lit 1)) param0Code (snd (.bvar 0))
    have hk4 := cong2 (C := C4k) (by dsimp only [C4k, dom3, flb3, kD3, D3, b3, γ3]; otype) hpD_f hpD_g hpb_f hpb_g eqD eqb
    have hr4 := cong2 (C := C4r) (by dsimp only [C4r, dom3, flb3, kD3, D3, b3, γ3]; otype) hpD_f hpD_g hpb_f hpb_g eqD eqb
    have hv4 := cong2 (C := C4v) (by dsimp only [C4v, flb3, kD3, D3, b3, γ3]; otype) hpD_f hpD_g hpb_f hpb_g eqD eqb
    simp only [C4k, C4r, C4v, dom3, flb3, kD3, D3, b3, γ3, ifzT_inst, flevelT_inst,
      stγ_inst, sub_inst, lit_inst, S_inst_nr, pair_inst_nr, trueST_inst, trueIT_inst,
      truePredCode_inst, param0Code_inst, lamE_inst, fst_inst', snd_inst',
      div_inst', VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true,
      ite_false, VExpr.liftN_zero, inst_lift_succ, inst_lift] at hk4 hr4 hv4
    have hres := pair_congr (pair_congr hk4 hr4) hv4
    exact hres.cast (by simp only [VExpr_lift_nr, obj_simp, fst, snd, div])
  · refine Thm.introH (by otype) fun h5 => ?_
    let Δ1 := (mod 7 e =ₒ lit 5) :: Δ
    have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
    have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
    have hpD_f := app2_fn_ty' hf1 (by otype : Tm env Δ1 (fst (div 7 e.lift))) (weakNat hst)
    have hpD_g := app2_fn_ty' hg1 (by otype : Tm env Δ1 (fst (div 7 e.lift))) (weakNat hst)
    have hpB_f := app2_fn_ty' hf1 (by otype : Tm env Δ1 (snd (div 7 e.lift))) (extStTy (by otype : Tm env Δ1 (fst (div 7 e.lift))) (weakNat hst))
    have hpB_g := app2_fn_ty' hg1 (by otype : Tm env Δ1 (snd (div 7 e.lift))) (extStTy (by otype : Tm env Δ1 (fst (div 7 e.lift))) (weakNat hst))
    have hPi1 := hPi.weak (A := mod 7 e =ₒ lit 5); onorm_c at hPi1 h5
    have h5' := hPi1.mp h5
    have eqD := Thm.conjE1 (EqNTy hpD_f hpD_g) (EqNTy hpB_f hpB_g) h5'
    have eqB := Thm.conjE2 (EqNTy hpD_f hpD_g) (EqNTy hpB_f hpB_g) h5'
    let D3 := fst (div 7 e.lift.lift.lift); let B3 := snd (div 7 e.lift.lift.lift); let γ3 := stγ st.lift.lift.lift
    let kD3 := sub (flevelT D3 γ3) (lit 1); let flB3 := flevelT B3 (S (pair kD3 γ3))
    let C5k : VExpr :=
      ifzT flB3 trueIT (ifzT (eqzT flB3 (lit 1))
        (ifzT kD3 (krPiPropSmallT (fst (fst (.bvar 1))) (fst (fst (.bvar 0))))
                  (krPiPropLargeT (fst (fst (.bvar 1))) (snd (fst (.bvar 1))) (fst (fst (.bvar 0)))))
        (piE (ifzT kD3 trueST (fst (fst (.bvar 1)))) (fst (fst (.bvar 0)))))
    let C5r : VExpr :=
      ifzT (sub flB3 (lit 1)) truePredCode
        (ifzT kD3 (rzPiSmallT (fst (fst (.bvar 1))) (fst (fst (.bvar 0))) (snd (fst (.bvar 0))))
                  (rzPiLargeT (fst (fst (.bvar 1))) (snd (fst (.bvar 1))) (fst (fst (.bvar 0))) (snd (fst (.bvar 0)))))
    let C5v : VExpr :=
      ifzT (sub flB3 (lit 1)) param0Code (imaxLT (ifzT kD3 zero (snd (.bvar 1))) (snd (.bvar 0)))
    have hk5 := cong2 (C := C5k) (by dsimp only [C5k, flB3, kD3, D3, B3, γ3]; otype) hpD_f hpD_g hpB_f hpB_g eqD eqB
    have hr5 := cong2 (C := C5r) (by dsimp only [C5r, flB3, kD3, D3, B3, γ3]; otype) hpD_f hpD_g hpB_f hpB_g eqD eqB
    have hv5 := cong2 (C := C5v) (by dsimp only [C5v, flB3, kD3, D3, B3, γ3]; otype) hpD_f hpD_g hpB_f hpB_g eqD eqB
    simp only [C5k, C5r, C5v, flB3, kD3, D3, B3, γ3, ifzT_inst, eqzT_inst, flevelT_inst, stγ_inst,
      sub_inst, lit_inst, zero_inst, S_inst_nr, pair_inst_nr, trueST_inst, trueIT_inst,
      truePredCode_inst, param0Code_inst, piE_inst, imaxLT_inst, krPiPropSmallT_inst,
      krPiPropLargeT_inst, rzPiSmallT_inst, rzPiLargeT_inst, fst_inst', snd_inst', div_inst',
      VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
      VExpr.liftN_zero, inst_lift_succ, inst_lift] at hk5 hr5 hv5
    have hkr5 := pair_congr hk5 hr5
    have hres := pair_congr hkr5 hv5
    exact hres.cast (by simp only [VExpr_lift_nr, obj_simp, fst, snd, div])
  · refine Thm.introH (by otype) fun h6 => ?_
    let Δ1 := (mod 7 e =ₒ lit 6) :: Δ
    have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
    have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
    have hProj1 := hProj.weak (A := mod 7 e =ₒ lit 6); onorm_c at hProj1 h6
    have eq6 := hProj1.mp h6
    have hres := Thm.congr (f := pair (pair trueIT truePredCode)
        (ifzT (sub (flevelT (snd (snd (div 7 e.lift.lift))) (stγ st.lift.lift)) (lit 1)) param0Code (snd (.bvar 0))))
      (by otype) (app2_fn_ty' hf1 (by otype) (weakNat hst)) (app2_fn_ty' hg1 (by otype) (weakNat hst)) eq6
    simpa only [Δ1, pair_inst_nr, ifzT_inst, sub_inst, flevelT_inst, stγ_inst, lit_inst,
      trueIT_inst, truePredCode_inst, param0Code_inst, snd_inst', div_inst', VExpr.inst, instVar,
      Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift, VExpr_lift_nr, obj_simp] using hres

noncomputable def krRzLam : VExpr := .lam nat (.lam nat (krRzT (.bvar 1) (.bvar 0)))

private theorem inert_krRzLam : Inert krRzLam :=
  inert_of_lift1_eq (by
    simp only [krRzLam, VExpr.liftN, nat_liftN, krRzT_liftN, liftVar, Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem inert_srecFnLam_krRz : Inert (srecFnLam krRzStep) :=
  inert_of_lift1_eq (by
    simp only [srecFnLam, VExpr.liftN, nat_liftN, srecFn_liftN inert_krRzStep, liftVar,
      Nat.reduceAdd, Nat.reduceLT, ite_true])

private theorem krRzLam_ty {Δ : List VExpr} : env.HasType Δ krRzLam fn2Ty :=
  .lam Obj.natT (.lam Obj.natT (by otype))

private theorem krRzLam_app_ty {Δ : List VExpr} {a b : VExpr} (ha : Tm env Δ a) (hb : Tm env Δ b) :
    Tm env Δ (.app (.app krRzLam a) b) := app2_fn_ty' krRzLam_ty ha hb

private theorem krRzLam_app {Δ : List VExpr} {a b : VExpr} (ha : Tm env Δ a) (hb : Tm env Δ b) :
    Thm env Δ (.app (.app krRzLam a) b =ₒ krRzT a b) := by
  have h := beta2_nat (by otype : Tm env (nat :: nat :: Δ) (krRzT (.bvar 1) (.bvar 0))) ha hb
  simpa only [krRzLam, krRzT_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift] using h

theorem krRzT_unfold {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st) :
    Thm env Γ (krRzT e st =ₒ krRzBody krRzLam e st) := by
  have hext : ∀ {Δ : List VExpr} {f g e st : VExpr},
      env.HasType Δ f fn2Ty → env.HasType Δ g fn2Ty → Tm env Δ e → Tm env Δ st →
      Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ w, .app (.app f.lift.lift e') w =ₒ .app (.app g.lift.lift e') w) →
      Thm env Δ (.app (.app (.app krRzStep f) e) st =ₒ .app (.app (.app krRzStep g) e) st) := by
    intro Δ f g e st hf hg he hst hagree
    have bf := beta_srecFn krRzStep_body_ty hf he hst
    have bg := beta_srecFn krRzStep_body_ty hg he hst
    have simpBody : ∀ {h : VExpr}, ((krRzBody (.bvar 2) (.bvar 1) (.bvar 0)).inst h 2 |>.inst e 1 |>.inst st 0) = krRzBody h e st := by
      intro h
      simp only [krRzBody, disp7_inst, ifzT_inst, eqzT_inst, flevelT_inst, isLargeBetaT_inst,
        levT_inst, nthLvlT_inst, nthBvarT_inst, nthExprT_inst, appE_inst, applyLargeT_inst,
        krPiPropSmallT_inst, krPiPropLargeT_inst, rzPiSmallT_inst, rzPiLargeT_inst,
        packSt_inst, extSt_inst, stγ_inst, stK_inst, stR_inst, stV_inst, stSh_inst,
        recConstT_inst, sortE_inst, lamE_inst, piE_inst, imaxLT_inst,
        predTyCode_inst, truePredCode_inst, rzNatCode_inst, param0Code_inst, lvl1Code_inst,
        lvlImax11Code_inst, trueST_inst, trueIT_inst, numT_inst, sub_inst, lit_inst,
        zero_inst, S_inst_nr, pair_inst_nr, fst_inst', snd_inst', div_inst', mod_inst',
        VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
        VExpr.liftN_zero, inst_lift, inst_inst_liftN2]
    rw [simpBody] at bf bg
    have hApp : Thm env Δ (mod 7 e =ₒ lit 3 →ₒ
        .app (.app f (fst (div 7 e))) st =ₒ .app (.app g (fst (div 7 e))) st ∧ₒ
        .app (.app f (snd (div 7 e))) st =ₒ .app (.app g (snd (div 7 e))) st ∧ₒ
        (mod 7 (fst (div 7 e)) =ₒ lit 4 →ₒ
          ∀ₒ st', .app (.app f.lift (snd (div 7 (fst (div 7 e.lift))))) st' =ₒ
                  .app (.app g.lift (snd (div 7 (fst (div 7 e.lift))))) st')) := by
      refine Thm.introH (by otype) fun htag => ?_
      let Δ1 := (mod 7 e =ₒ lit 3) :: Δ
      onorm_c at htag
      have he1 : Tm env Δ1 e.lift := weakNat he
      have hst1 : Tm env Δ1 st.lift := weakNat hst
      have hdiv := tag7_sub_lt (by decide) (by decide) he1 htag
      have hlt_f := lt_of_le_of_lt (by otype) (by otype) he1 (Obj.fst_le (by otype)) hdiv
      have hlt_a := lt_of_le_of_lt (by otype) (by otype) he1 (Obj.snd_le (by otype)) hdiv
      have hag1 := weaken_agree1 (A := mod 7 e =ₒ lit 3) hagree
      have eqf := agree_at (by otype : Tm env Δ1 (fst (div 7 e.lift))) hst1 hag1 hlt_f
      have eqa := agree_at (by otype : Tm env Δ1 (snd (div 7 e.lift))) hst1 hag1 hlt_a
      have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
      have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
      have hbeta : Thm env Δ1 (mod 7 (fst (div 7 e.lift)) =ₒ lit 4 →ₒ
          ∀ₒ st', .app (.app f.lift.lift (snd (div 7 (fst (div 7 e.lift.lift))))) st' =ₒ
                  .app (.app g.lift.lift (snd (div 7 (fst (div 7 e.lift.lift))))) st') := by
        refine Thm.introH (by otype) fun h4 => ?_
        ointro_c
        let Δ3 := nat :: (mod 7 (fst (div 7 e.lift)) =ₒ lit 4) :: Δ1
        have hlt_f3 : Thm env Δ3 (fst (div 7 e.lift.lift.lift) <ₒ e.lift.lift.lift) := by
          simpa only [Δ3, VExpr_lift_nr, obj_simp] using (hlt_f.weak (A := mod 7 (fst (div 7 e.lift)) =ₒ lit 4)).weak (A := nat)
        have h4_3 : Thm env Δ3 (mod 7 (fst (div 7 e.lift.lift.lift)) =ₒ lit 4) := by
          simpa only [Δ3, VExpr_lift_nr, obj_simp] using h4.weak (A := nat)
        have hdivf := tag7_sub_lt (by decide) (by decide) (by otype : Tm env Δ3 (fst (div 7 e.lift.lift.lift))) h4_3
        have hlt_bf := lt_trans (by otype) (by otype) (by otype)
          (lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) hdivf) hlt_f3
        have hag3 := weaken_agree2 (A := mod 7 (fst (div 7 e.lift)) =ₒ lit 4) (B := nat) hag1
        have eqbf := agree_at (by otype : Tm env Δ3 (snd (div 7 (fst (div 7 e.lift.lift.lift))))) (by otype : Tm env Δ3 (.bvar 0)) hag3 hlt_bf
        simpa only [Δ3, VExpr_lift_nr, obj_simp] using eqbf
      have hpf_ty : env.HasType Δ1 (.app (.app f.lift (fst (div 7 e.lift))) st.lift =ₒ .app (.app g.lift (fst (div 7 e.lift))) st.lift) (.sort .zero) :=
        EqNTy (app2_fn_ty' hf1 (by otype) hst1) (app2_fn_ty' hg1 (by otype) hst1)
      have hpa_ty : env.HasType Δ1 (.app (.app f.lift (snd (div 7 e.lift))) st.lift =ₒ .app (.app g.lift (snd (div 7 e.lift))) st.lift) (.sort .zero) :=
        EqNTy (app2_fn_ty' hf1 (by otype) hst1) (app2_fn_ty' hg1 (by otype) hst1)
      have hf2 : env.HasType (nat :: Δ1) f.lift.lift fn2Ty := by
        simpa only [VExpr.lift, inert_fn2Ty.liftN] using hf1.weak
      have hg2 : env.HasType (nat :: Δ1) g.lift.lift fn2Ty := by
        simpa only [VExpr.lift, inert_fn2Ty.liftN] using hg1.weak
      have hpb_ty : env.HasType Δ1 (mod 7 (fst (div 7 e.lift)) =ₒ lit 4 →ₒ
          ∀ₒ st', .app (.app f.lift.lift (snd (div 7 (fst (div 7 e.lift.lift))))) st' =ₒ
                  .app (.app g.lift.lift (snd (div 7 (fst (div 7 e.lift.lift))))) st') (.sort .zero) :=
        impTy (by otype) (allTy (EqNTy (app2_fn_ty' hf2 (by otype) (by otype)) (app2_fn_ty' hg2 (by otype) (by otype))))
      simpa only [Δ1, VExpr_lift_nr, obj_simp] using
        Thm.conjI hpf_ty (conjTy hpa_ty hpb_ty)
          (by simpa only [Δ1, VExpr_lift_nr, obj_simp] using eqf)
          (Thm.conjI hpa_ty hpb_ty (by simpa only [Δ1, VExpr_lift_nr, obj_simp] using eqa) hbeta)
    have mkTwo : ∀ (t : Nat), 1 ≤ t → t < 7 →
        Thm env Δ (mod 7 e =ₒ lit t →ₒ
          .app (.app f (fst (div 7 e))) st =ₒ .app (.app g (fst (div 7 e))) st ∧ₒ
          .app (.app f (snd (div 7 e))) (extSt (fst (div 7 e)) st) =ₒ
          .app (.app g (snd (div 7 e))) (extSt (fst (div 7 e)) st)) := fun t ht1 ht7 => by
      refine Thm.introH (by otype) fun htag => ?_
      let Δ1 := (mod 7 e =ₒ lit t) :: Δ
      onorm_c at htag
      have he1 : Tm env Δ1 e.lift := weakNat he
      have hst1 : Tm env Δ1 st.lift := weakNat hst
      have hfd1 : Tm env Δ1 (fst (div 7 e.lift)) := by otype
      have hsd1 : Tm env Δ1 (snd (div 7 e.lift)) := by otype
      have hdiv := tag7_sub_lt ht1 ht7 he1 htag
      have hlt_f := lt_of_le_of_lt (by otype) (by otype) he1 (Obj.fst_le (by otype)) hdiv
      have hlt_s := lt_of_le_of_lt (by otype) (by otype) he1 (Obj.snd_le (by otype)) hdiv
      have hag1 := weaken_agree1 (A := mod 7 e =ₒ lit t) hagree
      have eqf := agree_at hfd1 hst1 hag1 hlt_f
      have eqs := agree_at hsd1 (extStTy hfd1 hst1) hag1 hlt_s
      have hf1 : env.HasType Δ1 f.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hf.weak
      have hg1 : env.HasType Δ1 g.lift fn2Ty := by simpa only [Δ1, inert_fn2Ty.liftN, VExpr.lift] using hg.weak
      have hpf_ty : env.HasType Δ1 (.app (.app f.lift (fst (div 7 e.lift))) st.lift =ₒ .app (.app g.lift (fst (div 7 e.lift))) st.lift) (.sort .zero) :=
        EqNTy (app2_fn_ty' hf1 hfd1 hst1) (app2_fn_ty' hg1 hfd1 hst1)
      have hps_ty : env.HasType Δ1 (.app (.app f.lift (snd (div 7 e.lift))) (extSt (fst (div 7 e.lift)) st.lift) =ₒ .app (.app g.lift (snd (div 7 e.lift))) (extSt (fst (div 7 e.lift)) st.lift)) (.sort .zero) :=
        EqNTy (app2_fn_ty' hf1 hsd1 (extStTy hfd1 hst1)) (app2_fn_ty' hg1 hsd1 (extStTy hfd1 hst1))
      simpa only [Δ1, VExpr_lift_nr, obj_simp] using
        Thm.conjI hpf_ty hps_ty (by simpa only [Δ1, VExpr_lift_nr, obj_simp] using eqf)
          (by simpa only [Δ1, VExpr_lift_nr, obj_simp] using eqs)
    have hProj : Thm env Δ (mod 7 e =ₒ lit 6 →ₒ
        .app (.app f (snd (snd (div 7 e)))) st =ₒ .app (.app g (snd (snd (div 7 e)))) st) := by
      refine Thm.introH (by otype) fun htag => ?_
      let Δ1 := (mod 7 e =ₒ lit 6) :: Δ
      onorm_c at htag
      have he1 : Tm env Δ1 e.lift := weakNat he
      have hst1 : Tm env Δ1 st.lift := weakNat hst
      have hdiv := tag7_sub_lt (by decide) (by decide) he1 htag
      have hlt_ss := lt_of_le_of_lt (by otype) (by otype) he1
        (le_trans (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (Obj.snd_le (by otype))) hdiv
      have hag1 := weaken_agree1 (A := mod 7 e =ₒ lit 6) hagree
      have eqss := agree_at (by otype : Tm env Δ1 (snd (snd (div 7 e.lift)))) hst1 hag1 hlt_ss
      simpa only [Δ1, VExpr_lift_nr, obj_simp] using eqss
    have hmid := krRzBody_congr hf hg he hst hApp (mkTwo 4 (by decide) (by decide)) (mkTwo 5 (by decide) (by decide)) hProj
    exact Thm.trans (srecStep_app_ty krRzStep_ty hf he hst) (krRzBody_ty hf he hst) (srecStep_app_ty krRzStep_ty hg he hst)
      bf (Thm.trans (krRzBody_ty hf he hst) (krRzBody_ty hg he hst) (srecStep_app_ty krRzStep_ty hg he hst)
        hmid (Thm.symm (srecStep_app_ty krRzStep_ty hg he hst) (krRzBody_ty hg he hst) bg))
  have hu := srecFn_unfold inert_krRzStep krRzStep_ty hext he hst
  have hb := beta_srecFn krRzStep_body_ty (srecFnLam_ty krRzStep_ty) he hst
  have simpBody : ((krRzBody (.bvar 2) (.bvar 1) (.bvar 0)).inst (srecFnLam krRzStep) 2 |>.inst e 1 |>.inst st 0) =
      krRzBody (srecFnLam krRzStep) e st := by
    simp only [krRzBody, disp7_inst, ifzT_inst, eqzT_inst, flevelT_inst, isLargeBetaT_inst,
      levT_inst, nthLvlT_inst, nthBvarT_inst, nthExprT_inst, appE_inst, applyLargeT_inst,
      krPiPropSmallT_inst, krPiPropLargeT_inst, rzPiSmallT_inst, rzPiLargeT_inst,
      packSt_inst, extSt_inst, stγ_inst, stK_inst, stR_inst, stV_inst, stSh_inst,
      recConstT_inst, sortE_inst, lamE_inst, piE_inst, imaxLT_inst,
      predTyCode_inst, truePredCode_inst, rzNatCode_inst, param0Code_inst, lvl1Code_inst,
      lvlImax11Code_inst, trueST_inst, trueIT_inst, numT_inst, sub_inst, lit_inst,
      zero_inst, S_inst_nr, pair_inst_nr, fst_inst', snd_inst', div_inst', mod_inst',
      VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
      VExpr.liftN_zero, inst_lift, inst_inst_liftN2]
  rw [simpBody] at hb
  have fl := srecFnLam_ty (env := env) (Γ := Γ) krRzStep_ty
  have eqAt : ∀ {Δ' : List VExpr} {a b : VExpr}, Tm env Δ' a → Tm env Δ' b →
      Thm env Δ' (.app (.app (srecFnLam krRzStep) a) b =ₒ .app (.app krRzLam a) b) := fun ha hb =>
    Thm.trans (app2_fn_ty' (srecFnLam_ty krRzStep_ty) ha hb) (krRzTTy ha hb) (app2_fn_ty' krRzLam_ty ha hb)
      (srecLam_app inert_krRzStep krRzStep_ty ha hb)
      (Thm.symm (app2_fn_ty' krRzLam_ty ha hb) (krRzTTy ha hb) (krRzLam_app ha hb))
  have hmidApp : Thm env Γ (mod 7 e =ₒ lit 3 →ₒ
      .app (.app (srecFnLam krRzStep) (fst (div 7 e))) st =ₒ .app (.app krRzLam (fst (div 7 e))) st ∧ₒ
      .app (.app (srecFnLam krRzStep) (snd (div 7 e))) st =ₒ .app (.app krRzLam (snd (div 7 e))) st ∧ₒ
      (mod 7 (fst (div 7 e)) =ₒ lit 4 →ₒ
        ∀ₒ st', .app (.app (srecFnLam krRzStep).lift (snd (div 7 (fst (div 7 e.lift))))) st' =ₒ
                .app (.app krRzLam.lift (snd (div 7 (fst (div 7 e.lift))))) st')) := by
    refine Thm.introH (by otype) fun _ => ?_
    let Δ1 := (mod 7 e =ₒ lit 3) :: Γ
    have hfd1 : Tm env Δ1 (fst (div 7 e.lift)) := by otype
    have hsd1 : Tm env Δ1 (snd (div 7 e.lift)) := by otype
    have h1 := eqAt hfd1 (weakNat hst)
    have h2 := eqAt hsd1 (weakNat hst)
    have hkL : ∀ m k, krRzLam.liftN m k = krRzLam := inert_krRzLam.liftN
    have hsL : ∀ m k, (srecFnLam krRzStep).liftN m k = srecFnLam krRzStep := inert_srecFnLam_krRz.liftN
    have h3 : Thm env Δ1 (mod 7 (fst (div 7 e.lift)) =ₒ lit 4 →ₒ
        ∀ₒ st', .app (.app (srecFnLam krRzStep) (snd (div 7 (fst (div 7 e.lift.lift))))) st' =ₒ
                .app (.app krRzLam (snd (div 7 (fst (div 7 e.lift.lift))))) st') := by
      refine Thm.introH (by otype) fun _ => ?_
      simp only [VExpr.lift, hsL, hkL, obj_simp, VExpr.liftN, liftVar, Nat.zero_lt_succ, ite_true]
      refine Thm.allI ?_
      let Δ2 := nat :: (mod 7 (fst (div 7 e.lift)) =ₒ lit 4) :: Δ1
      have he3 : Tm env Δ2 e.lift.lift.lift := weakNat (weakNat (weakNat he))
      exact eqAt (by otype : Tm env Δ2 (snd (div 7 (fst (div 7 e.lift.lift.lift))))) (by otype : Tm env Δ2 (.bvar 0))
    have ht1 : env.HasType Δ1 (.app (.app (srecFnLam krRzStep) (fst (div 7 e.lift))) st.lift =ₒ .app (.app krRzLam (fst (div 7 e.lift))) st.lift) (.sort .zero) :=
      EqNTy (app2_fn_ty' (srecFnLam_ty krRzStep_ty) hfd1 (weakNat hst)) (krRzLam_app_ty hfd1 (weakNat hst))
    have ht2 : env.HasType Δ1 (.app (.app (srecFnLam krRzStep) (snd (div 7 e.lift))) st.lift =ₒ .app (.app krRzLam (snd (div 7 e.lift))) st.lift) (.sort .zero) :=
      EqNTy (app2_fn_ty' (srecFnLam_ty krRzStep_ty) hsd1 (weakNat hst)) (krRzLam_app_ty hsd1 (weakNat hst))
    have ht3 : env.HasType Δ1 (mod 7 (fst (div 7 e.lift)) =ₒ lit 4 →ₒ
        ∀ₒ st', .app (.app (srecFnLam krRzStep) (snd (div 7 (fst (div 7 e.lift.lift))))) st' =ₒ
                .app (.app krRzLam (snd (div 7 (fst (div 7 e.lift.lift))))) st') (.sort .zero) :=
      impTy (by otype) (allTy (EqNTy (app2_fn_ty' (srecFnLam_ty krRzStep_ty) (by otype) (by otype)) (krRzLam_app_ty (by otype) (by otype))))
    simpa only [Δ1, VExpr.lift, hkL, hsL, VExpr_lift_nr, obj_simp] using
      Thm.conjI ht1 (conjTy ht2 ht3) h1 (Thm.conjI ht2 ht3 h2 h3)
  have hmidTwo : ∀ t : Nat, Thm env Γ (mod 7 e =ₒ lit t →ₒ
      .app (.app (srecFnLam krRzStep) (fst (div 7 e))) st =ₒ .app (.app krRzLam (fst (div 7 e))) st ∧ₒ
      .app (.app (srecFnLam krRzStep) (snd (div 7 e))) (extSt (fst (div 7 e)) st) =ₒ
      .app (.app krRzLam (snd (div 7 e))) (extSt (fst (div 7 e)) st)) := fun t => by
    have hkL : ∀ m k, krRzLam.liftN m k = krRzLam := inert_krRzLam.liftN
    have hsL : ∀ m k, (srecFnLam krRzStep).liftN m k = srecFnLam krRzStep := inert_srecFnLam_krRz.liftN
    refine Thm.introH (by otype) fun _ => ?_
    let Δ1 := (mod 7 e =ₒ lit t) :: Γ
    have hfd1 : Tm env Δ1 (fst (div 7 e.lift)) := by otype
    have hsd1 : Tm env Δ1 (snd (div 7 e.lift)) := by otype
    have h1 := eqAt hfd1 (weakNat hst)
    have h2 := eqAt hsd1 (extStTy hfd1 (weakNat hst))
    have ht1 : env.HasType Δ1 (.app (.app (srecFnLam krRzStep) (fst (div 7 e.lift))) st.lift =ₒ .app (.app krRzLam (fst (div 7 e.lift))) st.lift) (.sort .zero) :=
      EqNTy (app2_fn_ty' (srecFnLam_ty krRzStep_ty) hfd1 (weakNat hst)) (krRzLam_app_ty hfd1 (weakNat hst))
    have ht2 : env.HasType Δ1 (.app (.app (srecFnLam krRzStep) (snd (div 7 e.lift))) (extSt (fst (div 7 e.lift)) st.lift) =ₒ .app (.app krRzLam (snd (div 7 e.lift))) (extSt (fst (div 7 e.lift)) st.lift)) (.sort .zero) :=
      EqNTy (app2_fn_ty' (srecFnLam_ty krRzStep_ty) hsd1 (extStTy hfd1 (weakNat hst))) (krRzLam_app_ty hsd1 (extStTy hfd1 (weakNat hst)))
    simpa only [Δ1, VExpr.lift, hkL, hsL, VExpr_lift_nr, obj_simp] using
      Thm.conjI ht1 ht2 h1 h2
  have hmidProj : Thm env Γ (mod 7 e =ₒ lit 6 →ₒ
      .app (.app (srecFnLam krRzStep) (snd (snd (div 7 e)))) st =ₒ .app (.app krRzLam (snd (snd (div 7 e)))) st) := by
    have hkL : ∀ m k, krRzLam.liftN m k = krRzLam := inert_krRzLam.liftN
    have hsL : ∀ m k, (srecFnLam krRzStep).liftN m k = srecFnLam krRzStep := inert_srecFnLam_krRz.liftN
    refine Thm.introH (by otype) fun _ => ?_
    simpa only [VExpr.lift, hkL, hsL, VExpr_lift_nr, obj_simp] using
      eqAt (by otype : Tm env _ (snd (snd (div 7 e.lift)))) (weakNat hst)
  have hmid := krRzBody_congr fl krRzLam_ty he hst hmidApp (hmidTwo 4) (hmidTwo 5) hmidProj
  exact Thm.trans (krRzTTy he hst) (srecStep_app_ty krRzStep_ty fl he hst) (krRzBody_ty krRzLam_ty he hst)
    hu (Thm.trans (srecStep_app_ty krRzStep_ty fl he hst) (krRzBody_ty fl he hst) (krRzBody_ty krRzLam_ty he hst) hb hmid)

/-! #### Constructor unfolding equations for `krRzT` -/

private theorem krRzBody_lam_tys {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st) :
    let x := div 7 e
    let _pa := VExpr.app (.app krRzLam (snd x)) st
    let _pf := VExpr.app (.app krRzLam (fst x)) st
    let _pb := VExpr.app (.app krRzLam (snd (div 7 (fst x))))
      (packSt (S (pair (sub (flevelT (fst (div 7 (fst x))) (stγ st)) (lit 1)) (stγ st)))
        (S (pair (fst (fst _pa)) (stK st))) (S (pair (snd (fst _pa)) (stR st))) (S (pair (snd _pa) (stV st))) (stSh st))
    let _pext := VExpr.app (.app krRzLam (snd x)) (extSt (fst x) st)
    let _pe6 := VExpr.app (.app krRzLam (snd (snd x))) st
    Tm env Γ _pa ∧ Tm env Γ _pf ∧ Tm env Γ _pb ∧ Tm env Γ _pext ∧ Tm env Γ _pe6 := by
  have hfd : Tm env Γ (fst (div 7 e)) := by otype
  have hsd : Tm env Γ (snd (div 7 e)) := by otype
  have hssd : Tm env Γ (snd (snd (div 7 e))) := by otype
  have hpa := krRzLam_app_ty hsd hst
  have hpf := krRzLam_app_ty hfd hst
  have hpb : Tm env Γ (.app (.app krRzLam (snd (div 7 (fst (div 7 e)))))
      (packSt (S (pair (sub (flevelT (fst (div 7 (fst (div 7 e)))) (stγ st)) (lit 1)) (stγ st)))
        (S (pair (fst (fst (.app (.app krRzLam (snd (div 7 e))) st))) (stK st)))
        (S (pair (snd (fst (.app (.app krRzLam (snd (div 7 e))) st))) (stR st)))
        (S (pair (snd (.app (.app krRzLam (snd (div 7 e))) st)) (stV st))) (stSh st))) :=
    krRzLam_app_ty (by otype) (packStTy (by otype) (by otype) (by otype) (by otype) (by otype))
  have hpext := krRzLam_app_ty hsd (extStTy hfd hst)
  have hpe6 := krRzLam_app_ty hssd hst
  exact ⟨hpa, hpf, hpb, hpext, hpe6⟩

private theorem krRzT_tag0 {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st)
    (hm : Thm env Γ (mod 7 e =ₒ lit 0)) :
    Thm env Γ (krRzT e st =ₒ
      let x := div 7 e; let lv := nthLvlT x (stγ st)
      pair (pair (ifzT lv trueIT (nthBvarT x (stK st) (stSh st)))
                 (ifzT (sub lv (lit 1)) truePredCode (nthExprT x (stR st) truePredCode)))
           (ifzT (sub lv (lit 1)) param0Code (nthExprT x (stV st) param0Code))) := by
  have ⟨_hpa, _hpf, _hpb, _hpext, _hpe6⟩ := krRzBody_lam_tys he hst
  have hu := krRzT_unfold he hst; unfold krRzBody at hu
  exact Thm.trans (krRzTTy he hst) (by otype) (by otype) hu (disp7_0 (heq := hm) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype))

private theorem krRzT_tag1 {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st)
    (hm : Thm env Γ (mod 7 e =ₒ lit 1)) :
    Thm env Γ (krRzT e st =ₒ
      pair (pair (ifzT (sub (levT (div 7 e)) (lit 1)) predTyCode (sortE param0Code))
                 (lamE predTyCode truePredCode))
           lvlImax11Code) := by
  have ⟨_hpa, _hpf, _hpb, _hpext, _hpe6⟩ := krRzBody_lam_tys he hst
  have hu := krRzT_unfold he hst; unfold krRzBody at hu
  exact Thm.trans (krRzTTy he hst) (by otype) (by otype) hu (disp7_1 (heq := hm) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype))

private theorem krRzT_tag2 {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st)
    (hm : Thm env Γ (mod 7 e =ₒ lit 2)) :
    Thm env Γ (krRzT e st =ₒ
      let fl := flevelT e (stγ st)
      pair (pair (ifzT fl trueIT (ifzT (eqzT (fst (div 7 e)) (numT (encName ``Nat.rec))) (recConstT param0Code) e))
                 (ifzT (eqzT (fst (div 7 e)) (numT (encName ``Nat))) rzNatCode truePredCode))
           (ifzT (sub fl (lit 1)) param0Code lvl1Code)) := by
  have ⟨_hpa, _hpf, _hpb, _hpext, _hpe6⟩ := krRzBody_lam_tys he hst
  have hu := krRzT_unfold he hst; unfold krRzBody at hu
  exact Thm.trans (krRzTTy he hst) (by otype) (by otype) hu (disp7_2 (heq := hm) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype))

private theorem krRzT_tag3 {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st)
    (hm : Thm env Γ (mod 7 e =ₒ lit 3)) :
    Thm env Γ (krRzT e st =ₒ
      let x := div 7 e; let f := fst x; let a := snd x; let γ := stγ st
      let pa := krRzT a st; let pf := krRzT f st
      let ka := fst (fst pa); let ra := snd (fst pa); let va := snd pa
      let kf := fst (fst pf); let rf := snd (fst pf); let vf := snd pf
      let flf := flevelT f γ
      let normalApp := ifzT flf (pair (pair trueIT truePredCode) param0Code)
        (pair (pair (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT kf va ka) (appE kf ka)) (ifzT (sub flf (lit 1)) truePredCode (appE rf ka)))
              (ifzT (sub flf (lit 1)) param0Code vf))
      let Df := fst (div 7 f); let bf := snd (div 7 f)
      let stBeta := packSt (S (pair (sub (flevelT Df γ) (lit 1)) γ)) (S (pair ka (stK st))) (S (pair ra (stR st))) (S (pair va (stV st))) (stSh st)
      let largeBeta := ifzT (isLargeBetaT Df a γ) normalApp (krRzT bf stBeta)
      disp7 (mod 7 f) normalApp normalApp normalApp normalApp largeBeta normalApp normalApp) := by
  have ⟨_hpa, _hpf, _hpb, _hpext, _hpe6⟩ := krRzBody_lam_tys he hst
  have hu := krRzT_unfold he hst; unfold krRzBody at hu
  let x := div 7 e; let f := fst x; let a := snd x; let γ := stγ st
  let paL := VExpr.app (.app krRzLam a) st; let pfL := VExpr.app (.app krRzLam f) st
  let normalAppL :=
    let flf := flevelT f γ
    ifzT flf (pair (pair trueIT truePredCode) param0Code)
      (pair (pair (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT (fst (fst pfL)) (snd paL) (fst (fst paL))) (appE (fst (fst pfL)) (fst (fst paL)))) (ifzT (sub flf (lit 1)) truePredCode (appE (snd (fst pfL)) (fst (fst paL)))))
            (ifzT (sub flf (lit 1)) param0Code (snd pfL)))
  let Df := fst (div 7 f); let bf := snd (div 7 f)
  let stBetaL := packSt (S (pair (sub (flevelT Df γ) (lit 1)) γ)) (S (pair (fst (fst paL)) (stK st))) (S (pair (snd (fst paL)) (stR st))) (S (pair (snd paL) (stV st))) (stSh st)
  let largeBetaL := ifzT (isLargeBetaT Df a γ) normalAppL (VExpr.app (.app krRzLam bf) stBetaL)
  have hnormTL : Tm env Γ normalAppL := by dsimp only [normalAppL, paL, pfL, f, a, x, γ]; otype
  have hlgTL : Tm env Γ largeBetaL := by dsimp only [largeBetaL, stBetaL, Df, bf]; exact ifzTTy (by otype) hnormTL _hpb
  have h3TL : Tm env Γ (disp7 (mod 7 f) normalAppL normalAppL normalAppL normalAppL largeBetaL normalAppL normalAppL) :=
    disp7Ty (by otype) hnormTL hnormTL hnormTL hnormTL hlgTL hnormTL hnormTL
  have hstep1 : Thm env Γ (krRzT e st =ₒ disp7 (mod 7 f) normalAppL normalAppL normalAppL normalAppL largeBetaL normalAppL normalAppL) := by
    refine Thm.trans (krRzTTy he hst) (krRzBody_ty krRzLam_ty he hst) h3TL hu ?_
    exact disp7_3 (by otype) (by otype) (by otype) (by otype) h3TL (by otype) (by otype) (by otype) hm
  have eqf := krRzLam_app (by otype : Tm env Γ f) hst
  have eqa := krRzLam_app (by otype : Tm env Γ a) hst
  let Cnorm : VExpr :=
    let flf := flevelT f.lift.lift (stγ st.lift.lift)
    let fla := flevelT a.lift.lift (stγ st.lift.lift)
    ifzT flf (pair (pair trueIT truePredCode) param0Code)
      (pair (pair (ifzT (sub (lit 2) fla) (applyLargeT (fst (fst (.bvar 1))) (snd (.bvar 0)) (fst (fst (.bvar 0)))) (appE (fst (fst (.bvar 1))) (fst (fst (.bvar 0))))) (ifzT (sub flf (lit 1)) truePredCode (appE (snd (fst (.bvar 1))) (fst (fst (.bvar 0))))))
            (ifzT (sub flf (lit 1)) param0Code (snd (.bvar 1))))
  have hnormEq := cong2 (C := Cnorm) (by dsimp only [Cnorm, f, a, x]; otype) _hpf (krRzTTy (by otype) hst) _hpa (krRzTTy (by otype) hst) eqf eqa
  simp only [Cnorm, f, a, x, ifzT_inst, flevelT_inst, stγ_inst, fst_inst', snd_inst',
    pair_inst_nr, appE_inst, applyLargeT_inst, sub_inst, lit_inst, trueIT_inst,
    truePredCode_inst, param0Code_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift_succ, inst_lift] at hnormEq
  let paR := krRzT a st; let pfR := krRzT f st
  let normalAppR :=
    let flf := flevelT f γ
    ifzT flf (pair (pair trueIT truePredCode) param0Code)
      (pair (pair (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT (fst (fst pfR)) (snd paR) (fst (fst paR))) (appE (fst (fst pfR)) (fst (fst paR)))) (ifzT (sub flf (lit 1)) truePredCode (appE (snd (fst pfR)) (fst (fst paR)))))
            (ifzT (sub flf (lit 1)) param0Code (snd pfR)))
  let stBetaR := packSt (S (pair (sub (flevelT Df γ) (lit 1)) γ)) (S (pair (fst (fst paR)) (stK st))) (S (pair (snd (fst paR)) (stR st))) (S (pair (snd paR) (stV st))) (stSh st)
  let largeBetaR := ifzT (isLargeBetaT Df a γ) normalAppR (krRzT bf stBetaR)
  have hnormTR : Tm env Γ normalAppR := by dsimp only [normalAppR, paR, pfR, f, a, x, γ]; otype
  have hstBL_eq : Thm env Γ (stBetaL =ₒ stBetaR) := by
    have h := Thm.congr (f := packSt (S (pair (sub (flevelT Df.lift (stγ st.lift)) (lit 1)) (stγ st.lift)))
        (S (pair (fst (fst (.bvar 0))) (stK st.lift))) (S (pair (snd (fst (.bvar 0))) (stR st.lift)))
        (S (pair (snd (.bvar 0)) (stV st.lift))) (stSh st.lift)) (by dsimp only [Df, f, x]; otype) _hpa (krRzTTy (by otype) hst) eqa
    simpa only [stBetaL, stBetaR, paL, paR, Df, f, a, x, γ, packSt_inst, S_inst_nr, pair_inst_nr,
      sub_inst, flevelT_inst, lit_inst, fst_inst', snd_inst', div_inst', stγ_inst, stK_inst,
      stR_inst, stV_inst, stSh_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true,
      VExpr.liftN_zero, inst_lift] using h
  have hpb_eq : Thm env Γ (VExpr.app (.app krRzLam bf) stBetaL =ₒ krRzT bf stBetaR) := by
    have h1 := krRzLam_app (by otype : Tm env Γ bf) (by dsimp only [stBetaL, Df, f, x, γ]; otype : Tm env Γ stBetaL)
    have h2 : Thm env Γ (krRzT bf stBetaL =ₒ krRzT bf stBetaR) := by
      have h := Thm.congr (f := krRzT bf.lift (.bvar 0)) (by dsimp only [bf, f, x]; otype)
        (by dsimp only [stBetaL, Df, f, x, γ]; otype) (by dsimp only [stBetaR, paR, Df, f, a, x, γ]; otype) hstBL_eq
      simpa only [krRzT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] using h
    exact Thm.trans _hpb (krRzTTy (by otype) (by dsimp only [stBetaL, Df, f, x, γ]; otype)) (krRzTTy (by otype) (by dsimp only [stBetaR, paR, Df, f, a, x, γ]; otype)) h1 h2
  have hlgEq : Thm env Γ (largeBetaL =ₒ largeBetaR) :=
    Thm.trans hlgTL (ifzTTy (by otype) hnormTR _hpb) (ifzTTy (by otype) hnormTR (krRzTTy (by otype) (by dsimp only [stBetaR, paR, Df, f, a, x, γ]; otype)))
      (ifzT_congr_a (by otype) hnormTL hnormTR _hpb hnormEq)
      (ifzT_congr_b (by otype) hnormTR _hpb (krRzTTy (by otype) (by dsimp only [stBetaR, paR, Df, f, a, x, γ]; otype)) hpb_eq)
  have h3TR : Tm env Γ (disp7 (mod 7 f) normalAppR normalAppR normalAppR normalAppR largeBetaR normalAppR normalAppR) :=
    disp7Ty (by otype) hnormTR hnormTR hnormTR hnormTR (ifzTTy (by otype) hnormTR (krRzTTy (by otype) (by dsimp only [stBetaR, paR, Df, f, a, x, γ]; otype))) hnormTR hnormTR
  have hstep2 : Thm env Γ (disp7 (mod 7 f) normalAppL normalAppL normalAppL normalAppL largeBetaL normalAppL normalAppL =ₒ
      disp7 (mod 7 f) normalAppR normalAppR normalAppR normalAppR largeBetaR normalAppR normalAppR) :=
    disp7_tag7_congr (by otype : Tm env Γ f) hnormTL hnormTL hnormTL hnormTL hlgTL hnormTL hnormTL
      hnormTR hnormTR hnormTR hnormTR (ifzTTy (by otype) hnormTR (krRzTTy (by otype) (by dsimp only [stBetaR, paR, Df, f, a, x, γ]; otype))) hnormTR hnormTR
      (Thm.introH (by otype) fun _ => by simpa only [normalAppL, normalAppR, paL, pfL, paR, pfR, f, a, x, γ, VExpr_lift_nr, obj_simp] using hnormEq.weak (A := mod 7 f =ₒ lit 0))
      (Thm.introH (by otype) fun _ => by simpa only [normalAppL, normalAppR, paL, pfL, paR, pfR, f, a, x, γ, VExpr_lift_nr, obj_simp] using hnormEq.weak (A := mod 7 f =ₒ lit 1))
      (Thm.introH (by otype) fun _ => by simpa only [normalAppL, normalAppR, paL, pfL, paR, pfR, f, a, x, γ, VExpr_lift_nr, obj_simp] using hnormEq.weak (A := mod 7 f =ₒ lit 2))
      (Thm.introH (by otype) fun _ => by simpa only [normalAppL, normalAppR, paL, pfL, paR, pfR, f, a, x, γ, VExpr_lift_nr, obj_simp] using hnormEq.weak (A := mod 7 f =ₒ lit 3))
      (Thm.introH (by otype) fun _ => by simpa only [largeBetaL, largeBetaR, normalAppL, normalAppR, stBetaL, stBetaR, paL, pfL, paR, pfR, Df, bf, f, a, x, γ, VExpr_lift_nr, obj_simp] using hlgEq.weak (A := mod 7 f =ₒ lit 4))
      (Thm.introH (by otype) fun _ => by simpa only [normalAppL, normalAppR, paL, pfL, paR, pfR, f, a, x, γ, VExpr_lift_nr, obj_simp] using hnormEq.weak (A := mod 7 f =ₒ lit 5))
      (Thm.introH (by otype) fun _ => by simpa only [normalAppL, normalAppR, paL, pfL, paR, pfR, f, a, x, γ, VExpr_lift_nr, obj_simp] using hnormEq.weak (A := mod 7 f =ₒ lit 6))
  exact Thm.trans (krRzTTy he hst) h3TL h3TR hstep1 hstep2

private theorem krRzT_tag4 {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st)
    (hm : Thm env Γ (mod 7 e =ₒ lit 4)) :
    Thm env Γ (krRzT e st =ₒ
      let D := fst (div 7 e); let b := snd (div 7 e); let γ := stγ st
      let kD := sub (flevelT D γ) (lit 1); let flb := flevelT b (S (pair kD γ))
      let pD := krRzT D st; let pb := krRzT b (extSt D st)
      let dom := ifzT kD trueST (fst (fst pD))
      pair (pair (ifzT flb trueIT (lamE dom (fst (fst pb))))
                 (ifzT (sub flb (lit 1)) truePredCode (lamE dom (snd (fst pb)))))
           (ifzT (sub flb (lit 1)) param0Code (snd pb))) := by
  have ⟨_hpa, _hpf, _hpb, _hpext, _hpe6⟩ := krRzBody_lam_tys he hst
  have hu := krRzT_unfold he hst; unfold krRzBody at hu
  have h1 : Thm env Γ (krRzT e st =ₒ
      let D := fst (div 7 e); let b := snd (div 7 e); let γ := stγ st
      let kD := sub (flevelT D γ) (lit 1); let flb := flevelT b (S (pair kD γ))
      let pD := VExpr.app (.app krRzLam D) st; let pb := VExpr.app (.app krRzLam b) (extSt D st)
      let dom := ifzT kD trueST (fst (fst pD))
      pair (pair (ifzT flb trueIT (lamE dom (fst (fst pb))))
                 (ifzT (sub flb (lit 1)) truePredCode (lamE dom (snd (fst pb)))))
           (ifzT (sub flb (lit 1)) param0Code (snd pb))) := by
    refine Thm.trans (krRzTTy he hst) (krRzBody_ty krRzLam_ty he hst) (by otype) hu ?_
    exact disp7_4 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm
  let C4 : VExpr :=
    let D := fst (div 7 e.lift.lift); let b := snd (div 7 e.lift.lift); let γ := stγ st.lift.lift
    let kD := sub (flevelT D γ) (lit 1); let flb := flevelT b (S (pair kD γ))
    let dom := ifzT kD trueST (fst (fst (.bvar 1)))
    pair (pair (ifzT flb trueIT (lamE dom (fst (fst (.bvar 0)))))
               (ifzT (sub flb (lit 1)) truePredCode (lamE dom (snd (fst (.bvar 0))))))
         (ifzT (sub flb (lit 1)) param0Code (snd (.bvar 0)))
  have h2 := cong2 (C := C4) (by unfold C4; otype) _hpf (krRzTTy (by otype) hst)
    _hpext (krRzTTy (by otype) (extStTy (by otype) hst))
    (krRzLam_app (by otype : Tm env Γ (fst (div 7 e))) hst)
    (krRzLam_app (by otype : Tm env Γ (snd (div 7 e))) (extStTy (by otype : Tm env Γ (fst (div 7 e))) hst))
  simp only [C4, pair_inst_nr, ifzT_inst, flevelT_inst, stγ_inst, sub_inst,
    lit_inst, S_inst_nr, trueST_inst, trueIT_inst, truePredCode_inst, param0Code_inst,
    lamE_inst, fst_inst', snd_inst', div_inst', VExpr.inst, instVar,
    Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero,
    inst_lift_succ, inst_lift] at h2
  exact Thm.trans (krRzTTy he hst) (by otype) (by otype) h1 h2

private theorem krRzT_tag5 {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st)
    (hm : Thm env Γ (mod 7 e =ₒ lit 5)) :
    Thm env Γ (krRzT e st =ₒ
      let D := fst (div 7 e); let B := snd (div 7 e); let γ := stγ st
      let kD := sub (flevelT D γ) (lit 1); let flB := flevelT B (S (pair kD γ))
      let pD := krRzT D st; let pB := krRzT B (extSt D st)
      let kDk := fst (fst pD); let rD := snd (fst pD); let vD := snd pD
      let kB := fst (fst pB); let rB := snd (fst pB); let vB := snd pB
      let kr5 := ifzT flB trueIT (ifzT (eqzT flB (lit 1)) (ifzT kD (krPiPropSmallT kDk kB) (krPiPropLargeT kDk rD kB)) (piE (ifzT kD trueST kDk) kB))
      let rz5 := ifzT (sub flB (lit 1)) truePredCode (ifzT kD (rzPiSmallT kDk kB rB) (rzPiLargeT kDk rD kB rB))
      let vl5 := ifzT (sub flB (lit 1)) param0Code (imaxLT (ifzT kD zero vD) vB)
      pair (pair kr5 rz5) vl5) := by
  have ⟨_hpa, _hpf, _hpb, _hpext, _hpe6⟩ := krRzBody_lam_tys he hst
  have hu := krRzT_unfold he hst; unfold krRzBody at hu
  have h1 : Thm env Γ (krRzT e st =ₒ
      let D := fst (div 7 e); let B := snd (div 7 e); let γ := stγ st
      let kD := sub (flevelT D γ) (lit 1); let flB := flevelT B (S (pair kD γ))
      let pD := VExpr.app (.app krRzLam D) st; let pB := VExpr.app (.app krRzLam B) (extSt D st)
      let kDk := fst (fst pD); let rD := snd (fst pD); let vD := snd pD
      let kB := fst (fst pB); let rB := snd (fst pB); let vB := snd pB
      let kr5 := ifzT flB trueIT (ifzT (eqzT flB (lit 1)) (ifzT kD (krPiPropSmallT kDk kB) (krPiPropLargeT kDk rD kB)) (piE (ifzT kD trueST kDk) kB))
      let rz5 := ifzT (sub flB (lit 1)) truePredCode (ifzT kD (rzPiSmallT kDk kB rB) (rzPiLargeT kDk rD kB rB))
      let vl5 := ifzT (sub flB (lit 1)) param0Code (imaxLT (ifzT kD zero vD) vB)
      pair (pair kr5 rz5) vl5) := by
    refine Thm.trans (krRzTTy he hst) (krRzBody_ty krRzLam_ty he hst) (by otype) hu ?_
    exact disp7_5 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm
  let D2 := fst (div 7 e.lift.lift); let B2 := snd (div 7 e.lift.lift); let γ2 := stγ st.lift.lift
  let kD2 := sub (flevelT D2 γ2) (lit 1); let flB2 := flevelT B2 (S (pair kD2 γ2))
  let C5k : VExpr :=
    ifzT flB2 trueIT (ifzT (eqzT flB2 (lit 1))
      (ifzT kD2 (krPiPropSmallT (fst (fst (.bvar 1))) (fst (fst (.bvar 0))))
                (krPiPropLargeT (fst (fst (.bvar 1))) (snd (fst (.bvar 1))) (fst (fst (.bvar 0)))))
      (piE (ifzT kD2 trueST (fst (fst (.bvar 1)))) (fst (fst (.bvar 0)))))
  let C5r : VExpr :=
    ifzT (sub flB2 (lit 1)) truePredCode
      (ifzT kD2 (rzPiSmallT (fst (fst (.bvar 1))) (fst (fst (.bvar 0))) (snd (fst (.bvar 0))))
                (rzPiLargeT (fst (fst (.bvar 1))) (snd (fst (.bvar 1))) (fst (fst (.bvar 0))) (snd (fst (.bvar 0)))))
  let C5v : VExpr :=
    ifzT (sub flB2 (lit 1)) param0Code (imaxLT (ifzT kD2 zero (snd (.bvar 1))) (snd (.bvar 0)))
  have eqD := krRzLam_app (by otype : Tm env Γ (fst (div 7 e))) hst
  have eqB := krRzLam_app (by otype : Tm env Γ (snd (div 7 e))) (extStTy (by otype : Tm env Γ (fst (div 7 e))) hst)
  have hkrB_R := krRzTTy (by otype : Tm env Γ (snd (div 7 e))) (extStTy (by otype : Tm env Γ (fst (div 7 e))) hst)
  have hkrD_R := krRzTTy (by otype : Tm env Γ (fst (div 7 e))) hst
  have hk5 := cong2 (C := C5k) (by dsimp only [C5k, flB2, kD2, D2, B2, γ2]; otype) _hpf hkrD_R _hpext hkrB_R eqD eqB
  have hr5 := cong2 (C := C5r) (by dsimp only [C5r, flB2, kD2, D2, B2, γ2]; otype) _hpf hkrD_R _hpext hkrB_R eqD eqB
  have hv5 := cong2 (C := C5v) (by dsimp only [C5v, flB2, kD2, D2, B2, γ2]; otype) _hpf hkrD_R _hpext hkrB_R eqD eqB
  simp only [C5k, C5r, C5v, flB2, kD2, D2, B2, γ2, ifzT_inst, eqzT_inst, flevelT_inst, stγ_inst,
    sub_inst, lit_inst, zero_inst, S_inst_nr, pair_inst_nr, trueST_inst, trueIT_inst,
    truePredCode_inst, param0Code_inst, piE_inst, imaxLT_inst, krPiPropSmallT_inst,
    krPiPropLargeT_inst, rzPiSmallT_inst, rzPiLargeT_inst, fst_inst', snd_inst', div_inst',
    VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false,
    VExpr.liftN_zero, inst_lift_succ, inst_lift] at hk5 hr5 hv5
  let D := fst (div 7 e); let B := snd (div 7 e); let γ := stγ st
  let kD := sub (flevelT D γ) (lit 1); let flB := flevelT B (S (pair kD γ))
  let pDL := VExpr.app (.app krRzLam D) st; let pBL := VExpr.app (.app krRzLam B) (extSt D st)
  let pDR := krRzT D st; let pBR := krRzT B (extSt D st)
  have hkL : Tm env Γ (ifzT flB trueIT (ifzT (eqzT flB (lit 1)) (ifzT kD (krPiPropSmallT (fst (fst pDL)) (fst (fst pBL))) (krPiPropLargeT (fst (fst pDL)) (snd (fst pDL)) (fst (fst pBL)))) (piE (ifzT kD trueST (fst (fst pDL))) (fst (fst pBL))))) := by
    dsimp only [flB, kD, pDL, pBL, D, B, γ]; otype
  have hrL : Tm env Γ (ifzT (sub flB (lit 1)) truePredCode (ifzT kD (rzPiSmallT (fst (fst pDL)) (fst (fst pBL)) (snd (fst pBL))) (rzPiLargeT (fst (fst pDL)) (snd (fst pDL)) (fst (fst pBL)) (snd (fst pBL))))) := by
    dsimp only [flB, kD, pDL, pBL, D, B, γ]; otype
  have hvL : Tm env Γ (ifzT (sub flB (lit 1)) param0Code (imaxLT (ifzT kD zero (snd pDL)) (snd pBL))) := by
    dsimp only [flB, kD, pDL, pBL, D, B, γ]; otype
  have hkR : Tm env Γ (ifzT flB trueIT (ifzT (eqzT flB (lit 1)) (ifzT kD (krPiPropSmallT (fst (fst pDR)) (fst (fst pBR))) (krPiPropLargeT (fst (fst pDR)) (snd (fst pDR)) (fst (fst pBR)))) (piE (ifzT kD trueST (fst (fst pDR))) (fst (fst pBR))))) := by
    dsimp only [flB, kD, pDR, pBR, D, B, γ]; otype
  have hrR : Tm env Γ (ifzT (sub flB (lit 1)) truePredCode (ifzT kD (rzPiSmallT (fst (fst pDR)) (fst (fst pBR)) (snd (fst pBR))) (rzPiLargeT (fst (fst pDR)) (snd (fst pDR)) (fst (fst pBR)) (snd (fst pBR))))) := by
    dsimp only [flB, kD, pDR, pBR, D, B, γ]; otype
  have hvR : Tm env Γ (ifzT (sub flB (lit 1)) param0Code (imaxLT (ifzT kD zero (snd pDR)) (snd pBR))) := by
    dsimp only [flB, kD, pDR, pBR, D, B, γ]; otype
  have h2 := pair_congr (pair_congr hk5 hr5 hkL hkR hrL hrR) hv5 (pairTy hkL hrL) (pairTy hkR hrR) hvL hvR
  exact Thm.trans (krRzTTy he hst) (pairTy (pairTy hkL hrL) hvL) (pairTy (pairTy hkR hrR) hvR) h1 h2

private theorem krRzT_tag6 {e st : VExpr} (he : Tm env Γ e) (hst : Tm env Γ st)
    (hm : Thm env Γ (mod 7 e =ₒ lit 6)) :
    Thm env Γ (krRzT e st =ₒ
      pair (pair trueIT truePredCode)
           (ifzT (sub (flevelT (snd (snd (div 7 e))) (stγ st)) (lit 1)) param0Code (snd (krRzT (snd (snd (div 7 e))) st)))) := by
  have ⟨_hpa, _hpf, _hpb, _hpext, _hpe6⟩ := krRzBody_lam_tys he hst
  have hu := krRzT_unfold he hst; unfold krRzBody at hu
  have h1 : Thm env Γ (krRzT e st =ₒ
      pair (pair trueIT truePredCode)
           (ifzT (sub (flevelT (snd (snd (div 7 e))) (stγ st)) (lit 1)) param0Code (snd (VExpr.app (.app krRzLam (snd (snd (div 7 e)))) st)))) := by
    refine Thm.trans (krRzTTy he hst) (krRzBody_ty krRzLam_ty he hst) (by otype) hu ?_
    exact disp7_6 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hm
  have h2 := Thm.congr (f := pair (pair trueIT truePredCode)
      (ifzT (sub (flevelT (snd (snd (div 7 e.lift))) (stγ st.lift)) (lit 1)) param0Code (snd (.bvar 0))))
    (by otype) _hpe6 (krRzTTy (by otype) hst) (krRzLam_app (by otype : Tm env Γ (snd (snd (div 7 e)))) hst)
  simp only [pair_inst_nr, trueIT_inst, truePredCode_inst, ifzT_inst, sub_inst, flevelT_inst,
    stγ_inst, lit_inst, param0Code_inst, snd_inst', div_inst', VExpr.inst, instVar,
    Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero, inst_lift] at h2
  exact Thm.trans (krRzTTy he hst) (by otype) (by otype) h1 h2

theorem krRzT_bvar {i st : VExpr} (hi : Tm env Γ i) (hst : Tm env Γ st) :
    Thm env Γ (krRzT (bvarE i) st =ₒ
      let lv := nthLvlT i (stγ st)
      pair (pair (ifzT lv trueIT (nthBvarT i (stK st) (stSh st)))
                 (ifzT (sub lv (lit 1)) truePredCode (nthExprT i (stR st) truePredCode)))
           (ifzT (sub lv (lit 1)) param0Code (nthExprT i (stV st) param0Code))) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) hi Obj.zeroTy (lit_lt (by decide : 0 < 7))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) hi Obj.zeroTy (lit_lt (by decide : 0 < 7))
  have h1 := krRzT_tag0 (bvarETy hi) hst (by unfold bvarE tagT; rw [lit_zero]; exact hm)
  unfold bvarE tagT at h1 ⊢; rw [lit_zero] at h1; orw_ [h1, hd]

theorem krRzT_sort {l st : VExpr} (hl : Tm env Γ l) (hst : Tm env Γ st) :
    Thm env Γ (krRzT (sortE l) st =ₒ
      pair (pair (ifzT (sub (levT l) (lit 1)) predTyCode (sortE param0Code))
                 (lamE predTyCode truePredCode))
           lvlImax11Code) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) hl (litTy 1) (lit_lt (by decide : 1 < 7))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) hl (litTy 1) (lit_lt (by decide : 1 < 7))
  have h1 := krRzT_tag1 (sortETy hl) hst (by unfold sortE; exact hm)
  unfold sortE at h1 ⊢; orw_ [h1, hd]

theorem krRzT_const {c ls st : VExpr} (hc : Tm env Γ c) (hls : Tm env Γ ls) (hst : Tm env Γ st) :
    Thm env Γ (krRzT (constE c ls) st =ₒ
      let fl := flevelT (constE c ls) (stγ st)
      pair (pair (ifzT fl trueIT (ifzT (eqzT c (numT (encName ``Nat.rec))) (recConstT param0Code) (constE c ls)))
                 (ifzT (eqzT c (numT (encName ``Nat))) rzNatCode truePredCode))
           (ifzT (sub fl (lit 1)) param0Code lvl1Code)) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair c ls)) (litTy 2) (lit_lt (by decide : 2 < 7))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair c ls)) (litTy 2) (lit_lt (by decide : 2 < 7))
  have h1 := krRzT_tag2 (constETy hc hls) hst (by unfold constE; exact hm)
  have hf : Thm env Γ (fst (div 7 (constE c ls)) =ₒ c) := by unfold constE; orw_ [hd, fst_pair hc hls]
  orw_ [h1, hf]

set_option maxHeartbeats 2400000 in
/-- Application constructor equation in full (both `largeBeta` and `normalApp` cases). -/
theorem krRzT_app {f a st : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st) :
    Thm env Γ (krRzT (appE f a) st =ₒ
      let γ := stγ st
      let ka := krT a st; let ra := rzT a st; let va := krLevelT a st
      let kf := krT f st; let rf := rzT f st; let vf := krLevelT f st
      let flf := flevelT f γ
      let normalApp :=
        ifzT flf
          (pair (pair trueIT truePredCode) param0Code)
          (pair (pair (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT kf va ka) (appE kf ka))
                      (ifzT (sub flf (lit 1)) truePredCode (appE rf ka)))
                (ifzT (sub flf (lit 1)) param0Code vf))
      let Df := fst (div 7 f); let bf := snd (div 7 f)
      let stBeta := packSt (S (pair (sub (flevelT Df γ) (lit 1)) γ))
        (S (pair ka (stK st))) (S (pair ra (stR st))) (S (pair va (stV st))) (stSh st)
      let largeBeta := ifzT (isLargeBetaT Df a γ) normalApp (krRzT bf stBeta)
      disp7 (mod 7 f) normalApp normalApp normalApp normalApp largeBeta normalApp normalApp) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair f a)) (litTy 3) (lit_lt (by decide : 3 < 7))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair f a)) (litTy 3) (lit_lt (by decide : 3 < 7))
  have h1 := krRzT_tag3 (appETy hf ha) hst (by unfold appE; exact hm)
  have hf0 : Thm env Γ (fst (div 7 (appE f a)) =ₒ f) := by unfold appE; orw_ [hd, fst_pair hf ha]
  have ha0 : Thm env Γ (snd (div 7 (appE f a)) =ₒ a) := by unfold appE; orw_ [hd, snd_pair hf ha]
  orw_ [h1, hf0, ha0]
  unfold krT rzT krLevelT; orefl

theorem krRzT_app_largeBeta {D b a st : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a)
    (hst : Tm env Γ st) (hlg : Thm env Γ (zero <ₒ isLargeBetaT D a (stγ st))) :
    Thm env Γ (krRzT (appE (lamE D b) a) st =ₒ
      krRzT b (packSt (S (pair (sub (flevelT D (stγ st)) (lit 1)) (stγ st)))
        (S (pair (krT a st) (stK st))) (S (pair (rzT a st) (stR st)))
        (S (pair (krLevelT a st) (stV st))) (stSh st))) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide : 4 < 7))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide : 4 < 7))
  have h1 := krRzT_app (lamETy hD hb) ha hst
  have hD0 : Thm env Γ (fst (div 7 (lamE D b)) =ₒ D) := by unfold lamE; orw_ [hd, fst_pair hD hb]
  have hb0 : Thm env Γ (snd (div 7 (lamE D b)) =ₒ b) := by unfold lamE; orw_ [hd, snd_pair hD hb]
  have hm' : Thm env Γ (mod 7 (lamE D b) =ₒ lit 4) := by unfold lamE; exact hm
  orw_ [h1, disp7_4 (heq := hm'), hD0, hb0, ifzT_of_pos (hpos := hlg)]

theorem krRzT_app_of_mod_ne4 {f a st : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) (hst : Tm env Γ st)
    (hne : Thm env Γ (¬ₒ (mod 7 f =ₒ lit 4))) :
    Thm env Γ (krRzT (appE f a) st =ₒ
      let γ := stγ st
      let ka := krT a st; let va := krLevelT a st
      let kf := krT f st; let rf := rzT f st; let vf := krLevelT f st
      let flf := flevelT f γ
      ifzT flf
        (pair (pair trueIT truePredCode) param0Code)
        (pair (pair (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT kf va ka) (appE kf ka))
                    (ifzT (sub flf (lit 1)) truePredCode (appE rf ka)))
              (ifzT (sub flf (lit 1)) param0Code vf))) := by
  let γ := stγ st
  let ka := krT a st; let ra := rzT a st; let va := krLevelT a st
  let kf := krT f st; let rf := rzT f st; let vf := krLevelT f st
  let flf := flevelT f γ
  let normalApp := ifzT flf (pair (pair trueIT truePredCode) param0Code)
    (pair (pair (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT kf va ka) (appE kf ka)) (ifzT (sub flf (lit 1)) truePredCode (appE rf ka)))
          (ifzT (sub flf (lit 1)) param0Code vf))
  let Df := fst (div 7 f); let bf := snd (div 7 f)
  let stBeta := packSt (S (pair (sub (flevelT Df γ) (lit 1)) γ))
    (S (pair ka (stK st))) (S (pair ra (stR st))) (S (pair va (stV st))) (stSh st)
  let largeBeta := ifzT (isLargeBetaT Df a γ) normalApp (krRzT bf stBeta)
  have hnormT : Tm env Γ normalApp := by dsimp only [normalApp, flf, kf, rf, vf, ka, va, γ]; otype
  have hlgT : Tm env Γ largeBeta := by dsimp only [largeBeta, stBeta, Df, bf, ka, ra, va, γ]; exact ifzTTy (by otype) hnormT (by otype)
  have hdispT : Tm env Γ (disp7 (mod 7 f) normalApp normalApp normalApp normalApp largeBeta normalApp normalApp) :=
    disp7Ty (by otype) hnormT hnormT hnormT hnormT hlgT hnormT hnormT
  have h1 : Thm env Γ (krRzT (appE f a) st =ₒ disp7 (mod 7 f) normalApp normalApp normalApp normalApp largeBeta normalApp normalApp) :=
    krRzT_app hf ha hst
  have hlt : Thm env Γ (mod 7 f <ₒ lit 7) := Thm.conjE2 (by otype) (by otype) (div_mod_spec (by decide : 0 < 7) hf)
  have h2 : Thm env Γ (disp7 (mod 7 f) normalApp normalApp normalApp normalApp largeBeta normalApp normalApp =ₒ normalApp) :=
    cases_lt7_h (by otype) hlt (EqNTy hdispT hnormT)
      (fun h0 => by
        let Δ0 := (mod 7 f =ₒ lit 0) :: Γ
        have h0' : Thm env Δ0 (mod 7 f.lift =ₒ lit 0) := by simpa only [Δ0, VExpr_lift_nr, obj_simp] using h0
        simpa only [Δ0, VExpr_lift_nr, obj_simp] using
          disp7_0 (by otype : Tm env Δ0 (mod 7 f.lift)) (weakNat hnormT) (weakNat hnormT) (weakNat hnormT) (weakNat hnormT) (weakNat hlgT) (weakNat hnormT) (weakNat hnormT) h0')
      (fun h1 => by
        let Δ1 := (mod 7 f =ₒ lit 1) :: Γ
        have h1' : Thm env Δ1 (mod 7 f.lift =ₒ lit 1) := by simpa only [Δ1, VExpr_lift_nr, obj_simp] using h1
        simpa only [Δ1, VExpr_lift_nr, obj_simp] using
          disp7_1 (by otype : Tm env Δ1 (mod 7 f.lift)) (weakNat hnormT) (weakNat hnormT) (weakNat hnormT) (weakNat hnormT) (weakNat hlgT) (weakNat hnormT) (weakNat hnormT) h1')
      (fun h2 => by
        let Δ2 := (mod 7 f =ₒ lit 2) :: Γ
        have h2' : Thm env Δ2 (mod 7 f.lift =ₒ lit 2) := by simpa only [Δ2, VExpr_lift_nr, obj_simp] using h2
        simpa only [Δ2, VExpr_lift_nr, obj_simp] using
          disp7_2 (by otype : Tm env Δ2 (mod 7 f.lift)) (weakNat hnormT) (weakNat hnormT) (weakNat hnormT) (weakNat hnormT) (weakNat hlgT) (weakNat hnormT) (weakNat hnormT) h2')
      (fun h3 => by
        let Δ3 := (mod 7 f =ₒ lit 3) :: Γ
        have h3' : Thm env Δ3 (mod 7 f.lift =ₒ lit 3) := by simpa only [Δ3, VExpr_lift_nr, obj_simp] using h3
        simpa only [Δ3, VExpr_lift_nr, obj_simp] using
          disp7_3 (by otype : Tm env Δ3 (mod 7 f.lift)) (weakNat hnormT) (weakNat hnormT) (weakNat hnormT) (weakNat hnormT) (weakNat hlgT) (weakNat hnormT) (weakNat hnormT) h3')
      (fun h4 => Thm.exfalso (hne.weak.mp (by simpa only [VExpr_lift_nr, obj_simp] using h4))
        (by simpa only [VExpr_lift_nr, obj_simp] using (EqNTy hdispT hnormT).weak))
      (fun h5 => by
        let Δ5 := (mod 7 f =ₒ lit 5) :: Γ
        have h5' : Thm env Δ5 (mod 7 f.lift =ₒ lit 5) := by simpa only [Δ5, VExpr_lift_nr, obj_simp] using h5
        simpa only [Δ5, VExpr_lift_nr, obj_simp] using
          disp7_5 (by otype : Tm env Δ5 (mod 7 f.lift)) (weakNat hnormT) (weakNat hnormT) (weakNat hnormT) (weakNat hnormT) (weakNat hlgT) (weakNat hnormT) (weakNat hnormT) h5')
      (fun h6 => by
        let Δ6 := (mod 7 f =ₒ lit 6) :: Γ
        have h6' : Thm env Δ6 (mod 7 f.lift =ₒ lit 6) := by simpa only [Δ6, VExpr_lift_nr, obj_simp] using h6
        simpa only [Δ6, VExpr_lift_nr, obj_simp] using
          disp7_6 (by otype : Tm env Δ6 (mod 7 f.lift)) (weakNat hnormT) (weakNat hnormT) (weakNat hnormT) (weakNat hnormT) (weakNat hlgT) (weakNat hnormT) (weakNat hnormT) h6')
  exact Thm.trans (krRzTTy (appETy hf ha) hst) hdispT hnormT h1 h2

theorem krRzT_app_lam_normal {D b a st : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a)
    (hst : Tm env Γ st) (h0 : Thm env Γ (isLargeBetaT D a (stγ st) =ₒ zero)) :
    Thm env Γ (krRzT (appE (lamE D b) a) st =ₒ
      let γ := stγ st
      let ka := krT a st; let va := krLevelT a st
      let kf := krT (lamE D b) st; let rf := rzT (lamE D b) st; let vf := krLevelT (lamE D b) st
      let flf := flevelT (lamE D b) γ
      ifzT flf
        (pair (pair trueIT truePredCode) param0Code)
        (pair (pair (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT kf va ka) (appE kf ka))
                    (ifzT (sub flf (lit 1)) truePredCode (appE rf ka)))
              (ifzT (sub flf (lit 1)) param0Code vf))) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide : 4 < 7))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide : 4 < 7))
  have h1 := krRzT_app (lamETy hD hb) ha hst
  have hD0 : Thm env Γ (fst (div 7 (lamE D b)) =ₒ D) := by unfold lamE; orw_ [hd, fst_pair hD hb]
  have hm' : Thm env Γ (mod 7 (lamE D b) =ₒ lit 4) := by unfold lamE; exact hm
  orw_ [h1, disp7_4 (heq := hm'), hD0, h0, ifzT_zero]

theorem krRzT_app_lam_small {D b a st : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (ha : Tm env Γ a)
    (hst : Tm env Γ st) (hsm : Thm env Γ (isLargeT D (stγ st) =ₒ zero)) :
    Thm env Γ (krRzT (appE (lamE D b) a) st =ₒ
      let γ := stγ st
      let ka := krT a st; let va := krLevelT a st
      let kf := krT (lamE D b) st; let rf := rzT (lamE D b) st; let vf := krLevelT (lamE D b) st
      let flf := flevelT (lamE D b) γ
      ifzT flf
        (pair (pair trueIT truePredCode) param0Code)
        (pair (pair (ifzT (sub (lit 2) (flevelT a γ)) (applyLargeT kf va ka) (appE kf ka))
                    (ifzT (sub flf (lit 1)) truePredCode (appE rf ka)))
              (ifzT (sub flf (lit 1)) param0Code vf))) :=
  krRzT_app_lam_normal hD hb ha hst (isLargeBetaT_zero_of_small hD ha (by otype) hsm)

theorem krRzT_lam {D b st : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) (hst : Tm env Γ st) :
    Thm env Γ (krRzT (lamE D b) st =ₒ
      let γ := stγ st
      let kD := sub (flevelT D γ) (lit 1)
      let flb := flevelT b (S (pair kD γ))
      let dom := ifzT kD trueST (krT D st)
      pair (pair (ifzT flb trueIT (lamE dom (krT b (extSt D st))))
                 (ifzT (sub flb (lit 1)) truePredCode (lamE dom (rzT b (extSt D st)))))
           (ifzT (sub flb (lit 1)) param0Code (krLevelT b (extSt D st)))) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide : 4 < 7))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D b)) (litTy 4) (lit_lt (by decide : 4 < 7))
  have h1 := krRzT_tag4 (lamETy hD hb) hst (by unfold lamE; exact hm)
  have hD0 : Thm env Γ (fst (div 7 (lamE D b)) =ₒ D) := by unfold lamE; orw_ [hd, fst_pair hD hb]
  have hb0 : Thm env Γ (snd (div 7 (lamE D b)) =ₒ b) := by unfold lamE; orw_ [hd, snd_pair hD hb]
  orw_ [h1, hD0, hb0]
  unfold krT rzT krLevelT; orefl

theorem krRzT_pi {D B st : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) (hst : Tm env Γ st) :
    Thm env Γ (krRzT (piE D B) st =ₒ
      let γ := stγ st
      let kD := sub (flevelT D γ) (lit 1)
      let flB := flevelT B (S (pair kD γ))
      let kDk := krT D st; let rD := rzT D st; let vD := krLevelT D st
      let kB := krT B (extSt D st); let rB := rzT B (extSt D st); let vB := krLevelT B (extSt D st)
      let kr5 := ifzT flB trueIT (ifzT (eqzT flB (lit 1))
        (ifzT kD (krPiPropSmallT kDk kB) (krPiPropLargeT kDk rD kB))
        (piE (ifzT kD trueST kDk) kB))
      let rz5 := ifzT (sub flB (lit 1)) truePredCode
        (ifzT kD (rzPiSmallT kDk kB rB) (rzPiLargeT kDk rD kB rB))
      let vl5 := ifzT (sub flB (lit 1)) param0Code (imaxLT (ifzT kD zero vD) vB)
      pair (pair kr5 rz5) vl5) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide : 5 < 7))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair D B)) (litTy 5) (lit_lt (by decide : 5 < 7))
  have h1 := krRzT_tag5 (piETy hD hB) hst (by unfold piE; exact hm)
  have hD0 : Thm env Γ (fst (div 7 (piE D B)) =ₒ D) := by unfold piE; orw_ [hd, fst_pair hD hB]
  have hB0 : Thm env Γ (snd (div 7 (piE D B)) =ₒ B) := by unfold piE; orw_ [hd, snd_pair hD hB]
  orw_ [h1, hD0, hB0]
  unfold krT rzT krLevelT; orefl

theorem krRzT_proj {s i e st : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) (hst : Tm env Γ st) :
    Thm env Γ (krRzT (projE s i e) st =ₒ
      pair (pair trueIT truePredCode)
           (ifzT (sub (flevelT e (stγ st)) (lit 1)) param0Code (krLevelT e st))) := by
  have hm := mod_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair s (pair i e))) (litTy 6) (lit_lt (by decide : 6 < 7))
  have hd := div_tag (env := env) (Γ := Γ) (k := 7) (by decide) (by otype : Tm env Γ (pair s (pair i e))) (litTy 6) (lit_lt (by decide : 6 < 7))
  have h1 := krRzT_tag6 (projETy hs hi he) hst (by unfold projE; exact hm)
  have he0 : Thm env Γ (snd (snd (div 7 (projE s i e))) =ₒ e) := by unfold projE; orw_ [hd, snd_pair hs (by otype), snd_pair hi he]
  orw_ [h1, he0]
  unfold krLevelT; orefl

end KrRzLemmas

end Incomplete.RealizeObj
