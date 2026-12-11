module
import all Lean.Level
import all Init.Prelude

public import Incomplete.Int.RealizeSmallTy
public import Incomplete.Int.RealizeInhab
public import Incomplete.Int.EvalClose

/-!
# Evaluation Inclusion and Realizability Invariants (`RealizeEv`)

Defines the object-level evaluation inclusion and realizability invariants over `bounded natEnv`
used to prove `ev_sound_obj` in `RealizeMain.lean`:
- **Part 1**: backward evaluation inclusion (`EvalSub`, `EvalSubT`) and its closure laws;
- **Part 2**: prefix context/state lifts (`StepLiftRel`, `PrefixLiftRel`), the realizability
  invariants (`EvCasesSmallOK`, `EvCase4At`, `EvCase4OK`, `EvCasesOK`), and the environment
  relation (`EvEnvRel`) with transport, lifting, and extension lemmas.
-/

@[expose] public section

namespace Incomplete.RealizeObj

open Lean4Lean
open Incomplete
open Incomplete.Obj hiding tlL appT appT_liftN appT_inst
open Incomplete.Bimodal
open Incomplete.EvalPR
open Incomplete.EvalLaws
open Incomplete.EvalClose
open Incomplete.FriedmanObj

noncomputable section

/-! ### Part 1: Backward Evaluation Inclusion (`EvalSub`, `EvalSubT`) -/

section EvalSubClosed

open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct
  FriedmanCtx FriedmanSound Realize

set_option maxHeartbeats 2400000

abbrev envB : Typing := bounded natEnv

private theorem closed_nat : nat.ClosedN 0 := closed_nat'
theorem closed_predTy : predTy.ClosedN 0 := by simp [predTy, nat, VExpr.ClosedN]

private theorem fstTy' {Γ : List VExpr} {x : VExpr} (hx : Tm envB Γ x) : Tm envB Γ (fst x) :=
  app2Ty (fnTy _) Obj.zeroTy hx
private theorem sndTy' {Γ : List VExpr} {x : VExpr} (hx : Tm envB Γ x) : Tm envB Γ (snd x) :=
  app2Ty (fnTy _) Obj.zeroTy hx
private theorem div7Ty' {Γ : List VExpr} {x : VExpr} (hx : Tm envB Γ x) : Tm envB Γ (Obj.div 7 x) :=
  app2Ty (fnTy _) Obj.zeroTy hx
private theorem mod7Ty' {Γ : List VExpr} {x : VExpr} (hx : Tm envB Γ x) : Tm envB Γ (Obj.mod 7 x) :=
  app2Ty (fnTy _) Obj.zeroTy hx

private theorem evalT_app_split_tag6 {a v t vf : VExpr}
    (ha : Tm envB Γ a) (hv : Tm envB Γ v) (ht : Tm envB Γ t) (hvf : Tm envB Γ vf)
    (hvf_id : Thm envB Γ (EvalT vf vf)) (hrec : Thm envB Γ (IsRec3T vf))
    (ha_ev : Thm envB Γ (EvalT a (trVT (fst (snd (trBT t))))))
    (hcs3 : Thm envB Γ (evalChkT (snd (snd (trBT t))) =ₒ zero))
    (hV : Thm envB Γ (trVT t =ₒ v))
    (hbr : Thm envB Γ (
      (trVT (fst (snd (trBT t))) =ₒ numT zeroCode ∧ₒ (trET (snd (snd (trBT t))) =ₒ snd (Obj.div 7 (fst (Obj.div 7 vf))) ∧ₒ trVT (snd (snd (trBT t))) =ₒ trVT t)) ∨ₒ
      (Obj.mod 7 (trVT (fst (snd (trBT t)))) =ₒ lit 3 ∧ₒ (fst (Obj.div 7 (trVT (fst (snd (trBT t))))) =ₒ numT succCode ∧ₒ
        (trET (snd (snd (trBT t))) =ₒ appT (appT (snd (Obj.div 7 vf)) (snd (Obj.div 7 (trVT (fst (snd (trBT t))))))) (appT vf (snd (Obj.div 7 (trVT (fst (snd (trBT t))))))) ∧ₒ
          trVT (snd (snd (trBT t))) =ₒ trVT t))))) :
    Thm envB Γ (EvalT (appT vf a) v) := by
  have ht3 : Tm envB Γ (snd (snd (trBT t))) := sndTy' (sndTy' (trBTTy ht))
  have hvn : Tm envB Γ (trVT (fst (snd (trBT t)))) := trVTTy (fstTy' (sndTy' (trBTTy ht)))
  have hA1 : envB.HasType Γ (trVT (fst (snd (trBT t))) =ₒ numT zeroCode ∧ₒ
      (trET (snd (snd (trBT t))) =ₒ snd (Obj.div 7 (fst (Obj.div 7 vf))) ∧ₒ trVT (snd (snd (trBT t))) =ₒ trVT t)) (.sort .zero) :=
    conjTy (EqNTy hvn (numTTy _)) (conjTy (EqNTy (trETTy ht3) (sndTy' (div7Ty' (fstTy' (div7Ty' hvf))))) (EqNTy (trVTTy ht3) (trVTTy ht)))
  have hB1 : envB.HasType Γ (Obj.mod 7 (trVT (fst (snd (trBT t)))) =ₒ lit 3 ∧ₒ
      (fst (Obj.div 7 (trVT (fst (snd (trBT t))))) =ₒ numT succCode ∧ₒ
        (trET (snd (snd (trBT t))) =ₒ appT (appT (snd (Obj.div 7 vf)) (snd (Obj.div 7 (trVT (fst (snd (trBT t))))))) (appT vf (snd (Obj.div 7 (trVT (fst (snd (trBT t))))))) ∧ₒ
          trVT (snd (snd (trBT t))) =ₒ trVT t))) (.sort .zero) :=
    conjTy (EqNTy (mod7Ty' hvn) (litTy 3)) (conjTy (EqNTy (fstTy' (div7Ty' hvn)) (numTTy _))
      (conjTy (EqNTy (trETTy ht3) (appTTy (appTTy (sndTy' (div7Ty' hvf)) (sndTy' (div7Ty' hvn))) (appTTy hvf (sndTy' (div7Ty' hvn)))))
        (EqNTy (trVTTy ht3) (trVTTy ht))))
  refine Thm.disjEH hA1 hB1 (EvalTTy (appTTy hvf ha) hv) hbr
    (fun hb => by
      let Γ1 := (fun {Γ} (_ : Thm envB Γ _) => Γ) hb
      have hvf_l : Tm envB Γ1 vf.lift := weakNat hvf
      have ha_l : Tm envB Γ1 a.lift := weakNat ha
      have hv_l : Tm envB Γ1 v.lift := weakNat hv
      have ht_l : Tm envB Γ1 t.lift := weakNat ht
      have ht3_l : Tm envB Γ1 (snd (snd (trBT t.lift))) := sndTy' (sndTy' (trBTTy ht_l))
      have hvn_l : Tm envB Γ1 (trVT (fst (snd (trBT t.lift)))) := trVTTy (fstTy' (sndTy' (trBTTy ht_l)))
      have hvf_id1 : Thm envB Γ1 (EvalT vf.lift vf.lift) := hvf_id.weak.cast (by simp only [VExpr.lift, obj_simp])
      have hrec1 : Thm envB Γ1 (IsRec3T vf.lift) := hrec.weak.cast (by simp only [VExpr.lift, obj_simp])
      have ha_ev1 : Thm envB Γ1 (EvalT a.lift (trVT (fst (snd (trBT t.lift))))) := ha_ev.weak.cast (by simp only [VExpr.lift, obj_simp])
      have hcs3_1 : Thm envB Γ1 (evalChkT (snd (snd (trBT t.lift))) =ₒ zero) := hcs3.weak.cast (by simp only [VExpr.lift, obj_simp])
      have hV1 : Thm envB Γ1 (trVT t.lift =ₒ v.lift) := hV.weak.cast (by simp only [VExpr.lift, obj_simp])
      have hb' := hb.cast (by simp only [VExpr.lift, obj_simp]; rfl)
      have hT_vn0 := EqNTy hvn_l (numTTy zeroCode)
      have hT_3e := EqNTy (trETTy ht3_l) (sndTy' (div7Ty' (fstTy' (div7Ty' hvf_l))))
      have hT_3v := EqNTy (trVTTy ht3_l) (trVTTy ht_l)
      have hvn0 : Thm envB Γ1 (trVT (fst (snd (trBT t.lift))) =ₒ numT zeroCode) :=
        (Thm.conjE1 hT_vn0 (conjTy hT_3e hT_3v) hb').cast (by simp only [VExpr.lift, obj_simp])
      have hb2 := Thm.conjE2 hT_vn0 (conjTy hT_3e hT_3v) hb'
      have h3e : Thm envB Γ1 (trET (snd (snd (trBT t.lift))) =ₒ snd (Obj.div 7 (fst (Obj.div 7 vf.lift)))) :=
        (Thm.conjE1 hT_3e hT_3v hb2).cast (by simp only [VExpr.lift, obj_simp])
      have h3v : Thm envB Γ1 (trVT (snd (snd (trBT t.lift))) =ₒ trVT t.lift) :=
        (Thm.conjE2 hT_3e hT_3v hb2).cast (by simp only [VExpr.lift, obj_simp])
      have h3_ev : Thm envB Γ1 (EvalT (snd (Obj.div 7 (fst (Obj.div 7 vf.lift)))) v.lift) :=
        EvalT.intro (sndTy' (div7Ty' (fstTy' (div7Ty' hvf_l)))) hv_l ht3_l hcs3_1 h3e
          (Thm.trans (trVTTy ht3_l) (trVTTy ht_l) hv_l h3v hV1)
      have ha_ev0 : Thm envB Γ1 (EvalT a.lift (numT zeroCode)) :=
        EvalT.congr ha_l ha_l hvn_l (numTTy _) (Thm.refl ha_l) hvn0 ha_ev1
      exact (EvalT_app_rec_zero hvf_l ha_l hvf_l hv_l hvf_id1 hrec1 ha_ev0 h3_ev).cast (by simp only [VExpr.lift, obj_simp]))
    (fun hb => by
      let Γ1 := (fun {Γ} (_ : Thm envB Γ _) => Γ) hb
      have hvf_l : Tm envB Γ1 vf.lift := weakNat hvf
      have ha_l : Tm envB Γ1 a.lift := weakNat ha
      have hv_l : Tm envB Γ1 v.lift := weakNat hv
      have ht_l : Tm envB Γ1 t.lift := weakNat ht
      have ht3_l : Tm envB Γ1 (snd (snd (trBT t.lift))) := sndTy' (sndTy' (trBTTy ht_l))
      have hvn_l : Tm envB Γ1 (trVT (fst (snd (trBT t.lift)))) := trVTTy (fstTy' (sndTy' (trBTTy ht_l)))
      have hvf_id1 : Thm envB Γ1 (EvalT vf.lift vf.lift) := hvf_id.weak.cast (by simp only [VExpr.lift, obj_simp])
      have hrec1 : Thm envB Γ1 (IsRec3T vf.lift) := hrec.weak.cast (by simp only [VExpr.lift, obj_simp])
      have ha_ev1 : Thm envB Γ1 (EvalT a.lift (trVT (fst (snd (trBT t.lift))))) := ha_ev.weak.cast (by simp only [VExpr.lift, obj_simp])
      have hcs3_1 : Thm envB Γ1 (evalChkT (snd (snd (trBT t.lift))) =ₒ zero) := hcs3.weak.cast (by simp only [VExpr.lift, obj_simp])
      have hV1 : Thm envB Γ1 (trVT t.lift =ₒ v.lift) := hV.weak.cast (by simp only [VExpr.lift, obj_simp])
      have hb' := hb.cast (by simp only [VExpr.lift, obj_simp]; rfl)
      let kArg := snd (Obj.div 7 (trVT (fst (snd (trBT t.lift)))))
      have hkArg : Tm envB Γ1 kArg := by dsimp only [kArg]; exact sndTy' (div7Ty' hvn_l)
      have hT_m3 := EqNTy (mod7Ty' hvn_l) (litTy 3)
      have hT_fs := EqNTy (fstTy' (div7Ty' hvn_l)) (numTTy succCode)
      have hT_3e := EqNTy (trETTy ht3_l) (appTTy (appTTy (sndTy' (div7Ty' hvf_l)) hkArg) (appTTy hvf_l hkArg))
      have hT_3v := EqNTy (trVTTy ht3_l) (trVTTy ht_l)
      have hvm3 : Thm envB Γ1 (Obj.mod 7 (trVT (fst (snd (trBT t.lift)))) =ₒ lit 3) :=
        (Thm.conjE1 hT_m3 (conjTy hT_fs (conjTy hT_3e hT_3v)) hb').cast (by simp only [VExpr.lift, obj_simp])
      have hb1 := Thm.conjE2 hT_m3 (conjTy hT_fs (conjTy hT_3e hT_3v)) hb'
      have hvfs : Thm envB Γ1 (fst (Obj.div 7 (trVT (fst (snd (trBT t.lift))))) =ₒ numT succCode) :=
        (Thm.conjE1 hT_fs (conjTy hT_3e hT_3v) hb1).cast (by simp only [VExpr.lift, obj_simp])
      have hb2 := Thm.conjE2 hT_fs (conjTy hT_3e hT_3v) hb1
      have h3e : Thm envB Γ1 (trET (snd (snd (trBT t.lift))) =ₒ appT (appT (snd (Obj.div 7 vf.lift)) kArg) (appT vf.lift kArg)) :=
        (Thm.conjE1 hT_3e hT_3v hb2).cast (by simp only [kArg, VExpr.lift, obj_simp])
      have h3v : Thm envB Γ1 (trVT (snd (snd (trBT t.lift))) =ₒ trVT t.lift) :=
        (Thm.conjE2 hT_3e hT_3v hb2).cast (by simp only [VExpr.lift, obj_simp])
      have hvn_app : Thm envB Γ1 (trVT (fst (snd (trBT t.lift))) =ₒ appT (numT succCode) kArg) :=
        Thm.trans hvn_l (appTTy (fstTy' (div7Ty' hvn_l)) hkArg) (appTTy (numTTy _) hkArg)
          (eq_appT_of_mod3 hvn_l hvm3)
          (appT_congr (fstTy' (div7Ty' hvn_l)) (numTTy _) hkArg hkArg hvfs (Thm.refl hkArg))
      have ha_evs : Thm envB Γ1 (EvalT a.lift (appT (numT succCode) kArg)) :=
        EvalT.congr ha_l ha_l hvn_l (appTTy (numTTy _) hkArg) (Thm.refl ha_l) hvn_app ha_ev1
      have h3_ev : Thm envB Γ1 (EvalT (appT (appT (snd (Obj.div 7 vf.lift)) kArg) (appT vf.lift kArg)) v.lift) :=
        EvalT.intro (appTTy (appTTy (sndTy' (div7Ty' hvf_l)) hkArg) (appTTy hvf_l hkArg)) hv_l ht3_l hcs3_1 h3e
          (Thm.trans (trVTTy ht3_l) (trVTTy ht_l) hv_l h3v hV1)
      exact (EvalT_app_rec_succ hvf_l ha_l hvf_l hkArg hv_l hvf_id1 hrec1 ha_evs h3_ev).cast (by simp only [VExpr.lift, obj_simp]))

private theorem evalT_app_split_tag {f a v t : VExpr} {k : Nat} (hk : k < 7)
    (hf : Tm envB Γ f) (ha : Tm envB Γ a) (hv : Tm envB Γ v) (ht : Tm envB Γ t)
    (hchk : Thm envB Γ (evalChkT t =ₒ zero)) (hm : Thm envB Γ (Obj.mod 7 t =ₒ lit k))
    (hE : Thm envB Γ (trET t =ₒ appT f a)) (hV : Thm envB Γ (trVT t =ₒ v)) :
    Thm envB Γ (∃ₒ vf, EvalT f.lift vf ∧ₒ EvalT (appT vf a.lift) v.lift) := by
  obtain ⟨he_mod, he_fst, he_snd⟩ := appT_mod_div hf ha
  match k, hk with
  | 0, _ =>
    have ⟨hne, _⟩ := evalChkT_inv0 ht hchk hm
    have h3 : Thm envB Γ (Obj.mod 7 (trET t) =ₒ lit 3) := by orw [hE, he_mod]
    exact Thm.exfalso (hne.mp h3) (by otype)
  | 1, _ =>
    obtain ⟨_, _, _, hcs1, hcs2, hEs1, hm4, hEs2, hv2⟩ := evalChkT_inv1 ht hchk hm
    let vf := trVT (fst (trBT t))
    have hvf : Tm envB Γ vf := by otype
    have hf_ev : Thm envB Γ (EvalT f vf) :=
      EvalT.intro hf hvf (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (Thm.refl hvf)
    have hvf_id : Thm envB Γ (EvalT vf vf) := EvalT_val_id hf hvf hf_ev
    have hb_ev : Thm envB Γ (EvalT (instT (snd (Obj.div 7 vf)) a zero) v) :=
      EvalT.intro (by otype) hv (by otype) hcs2 (by orw [hEs2, hE, he_snd]) (by orw [hv2, hV])
    have happ : Thm envB Γ (EvalT (appT vf a) v) :=
      EvalT_app_lam_gen hvf ha hvf hv hvf_id hm4 hb_ev
    exact Thm.exI (by otype) hvf (by onorm_c; exact Thm.conjI (by otype) (by otype) hf_ev happ)
  | 2, _ =>
    obtain ⟨_, _, hcs1, hEs1, hvs, hv_eq⟩ := evalChkT_inv2 ht hchk hm
    have hf_ev : Thm envB Γ (EvalT f (numT succCode)) :=
      EvalT.intro hf (numTTy _) (by otype) hcs1 (by orw [hEs1, hE, he_fst]) hvs
    have happ : Thm envB Γ (EvalT (appT (numT succCode) a) v) := by
      have hv' : Thm envB Γ (v =ₒ appT (numT succCode) a) := by orw [← hV, hv_eq, hE, he_snd]
      orw [hv']; exact EvalT_app_succ (numTTy _) ha EvalT_succCode
    exact Thm.exI (by otype) (numTTy succCode) (by onorm_c; exact Thm.conjI (by otype) (by otype) hf_ev happ)
  | 3, _ =>
    obtain ⟨_, _, hcs1, hEs1, hrec, hv_eq⟩ := evalChkT_inv3 ht hchk hm
    let vf := trVT (trBT t)
    have hvf : Tm envB Γ vf := by otype
    have hf_ev : Thm envB Γ (EvalT f vf) :=
      EvalT.intro hf hvf (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (Thm.refl hvf)
    have hvf_id : Thm envB Γ (EvalT vf vf) := EvalT_val_id hf hvf hf_ev
    have happ : Thm envB Γ (EvalT (appT vf a) v) := by
      have hv' : Thm envB Γ (v =ₒ appT vf a) := by orw [← hV, hv_eq, hE, he_snd]
      orw [hv']; exact EvalT_app_rec1 hvf ha hvf hvf_id hrec
    exact Thm.exI (by otype) hvf (by onorm_c; exact Thm.conjI (by otype) (by otype) hf_ev happ)
  | 4, _ =>
    obtain ⟨_, _, hcs1, hEs1, hrec, hv_eq⟩ := evalChkT_inv4 ht hchk hm
    let vf := trVT (trBT t)
    have hvf : Tm envB Γ vf := by otype
    have hf_ev : Thm envB Γ (EvalT f vf) :=
      EvalT.intro hf hvf (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (Thm.refl hvf)
    have hvf_id : Thm envB Γ (EvalT vf vf) := EvalT_val_id hf hvf hf_ev
    have happ : Thm envB Γ (EvalT (appT vf a) v) := by
      have hv' : Thm envB Γ (v =ₒ appT vf a) := by orw [← hV, hv_eq, hE, he_snd]
      orw [hv']; exact EvalT_app_rec2 hvf ha hvf hvf_id hrec
    exact Thm.exI (by otype) hvf (by onorm_c; exact Thm.conjI (by otype) (by otype) hf_ev happ)
  | 5, _ =>
    obtain ⟨_, _, hcs1, hEs1, hrec, hv_eq⟩ := evalChkT_inv5 ht hchk hm
    let vf := trVT (trBT t)
    have hvf : Tm envB Γ vf := by otype
    have hf_ev : Thm envB Γ (EvalT f vf) :=
      EvalT.intro hf hvf (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (Thm.refl hvf)
    have hvf_id : Thm envB Γ (EvalT vf vf) := EvalT_val_id hf hvf hf_ev
    have happ : Thm envB Γ (EvalT (appT vf a) v) := by
      have hv' : Thm envB Γ (v =ₒ appT vf a) := by orw [← hV, hv_eq, hE, he_snd]
      orw [hv']; exact EvalT_app_rec3 hvf ha hvf hvf_id hrec
    exact Thm.exI (by otype) hvf (by onorm_c; exact Thm.conjI (by otype) (by otype) hf_ev happ)
  | 6, _ =>
    obtain ⟨_, _, _, _, hcs1, hcs2, hcs3, hEs1, hrec, hEs2, hbr⟩ := evalChkT_inv6 ht hchk hm
    have hvf : Tm envB Γ (trVT (fst (trBT t))) := by otype
    have hf_ev : Thm envB Γ (EvalT f (trVT (fst (trBT t)))) :=
      EvalT.intro hf hvf (by otype) hcs1 (by orw [hEs1, hE, he_fst]) (Thm.refl hvf)
    have hvf_id : Thm envB Γ (EvalT (trVT (fst (trBT t))) (trVT (fst (trBT t)))) := EvalT_val_id hf hvf hf_ev
    have ha_ev : Thm envB Γ (EvalT a (trVT (fst (snd (trBT t))))) :=
      EvalT.intro ha (by otype) (by otype) hcs2 (by orw [hEs2, hE, he_snd]) (by orefl)
    have happ : Thm envB Γ (EvalT (appT (trVT (fst (trBT t))) a) v) :=
      evalT_app_split_tag6 ha hv ht hvf hvf_id hrec ha_ev hcs3 hV hbr
    refine Thm.exI (by otype) hvf ?_
    onorm_c; exact Thm.conjI (EvalTTy hf hvf) (EvalTTy (appTTy hvf ha) hv) hf_ev happ

/-- Split an application evaluation `appT f a ⇓ v` into `∃ vf, f ⇓ vf ∧ appT vf a ⇓ v`. -/
theorem EvalT_app_split {f a v : VExpr}
    (hf : Tm envB Γ f) (ha : Tm envB Γ a) (hv : Tm envB Γ v)
    (h : Thm envB Γ (EvalT (appT f a) v)) :
    Thm envB Γ (∃ₒ vf, EvalT f.lift vf ∧ₒ EvalT (appT vf a.lift) v.lift) := by
  refine EvalT.elim (by otype) hv (by otype) h fun Δ t ht hchk hE hV wk _ _ => ?_
  have hf' := wk hf; have ha' := wk ha; have hv' := wk hv
  have hE' : Thm envB Δ (trET t =ₒ appT (f.liftN 2 0) (a.liftN 2 0)) := by simpa only [obj_simp] using hE
  have hm_lt : Thm envB Δ (Obj.mod 7 t <ₒ lit 7) :=
    Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) ht)
  refine (cases_lt_lit 7 (by otype)
    (by otype : envB.HasType Δ (∃ₒ vf, EvalT (f.liftN 2 0).lift vf ∧ₒ EvalT (appT vf (a.liftN 2 0).lift) (v.liftN 2 0).lift) (.sort .zero))
    hm_lt fun k hk => ?_).cast (by simp only [VExpr.lift, obj_simp])
  ointro hm
  let A0 := Obj.mod 7 t =ₒ lit k
  have hres := evalT_app_split_tag hk (weakNat (B := A0) hf') (weakNat (B := A0) ha')
    (weakNat (B := A0) hv') (weakNat (B := A0) ht)
    (by simpa only [obj_simp] using hchk.weak (A := A0))
    (by simpa only [obj_simp] using hm)
    (by simpa only [obj_simp] using hE'.weak (A := A0))
    (by simpa only [obj_simp] using hV.weak (A := A0))
  simpa only [VExpr.lift, obj_simp] using hres

/-- Backward evaluation inclusion: every value reached by `f2` is also reached by `f1`. -/
def EvalSub (f1 f2 : VExpr) : VExpr :=
  ∀ₒ v, EvalT f2.lift v →ₒ EvalT f1.lift v

@[obj_simp] theorem EvalSub_liftN {f1 f2 : VExpr} {m k : Nat} :
    (EvalSub f1 f2).liftN m k = EvalSub (f1.liftN m k) (f2.liftN m k) := by
  simp only [EvalSub, obj_simp, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, ite_true]

@[obj_simp] theorem EvalSub_inst {f1 f2 x : VExpr} {k : Nat} :
    (EvalSub f1 f2).inst x k = EvalSub (f1.inst x k) (f2.inst x k) := by
  simp only [EvalSub, obj_simp, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, ite_true]

theorem EvalSubTy {env : Typing} [ObjEnv env] {Γ : List VExpr} {f1 f2 : VExpr}
    (hf1 : Tm env Γ f1) (hf2 : Tm env Γ f2) :
    env.HasType Γ (EvalSub f1 f2) (.sort .zero) := by
  unfold EvalSub; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine EvalSubTy ?_ ?_) <;> otype))

theorem EvalSub_app_left_mono {f1 f2 a : VExpr}
    (hf1 : Tm envB Γ f1) (hf2 : Tm envB Γ f2) (ha : Tm envB Γ a)
    (hsub : Thm envB Γ (EvalSub f1 f2)) :
    Thm envB Γ (EvalSub (appT f1 a) (appT f2 a)) := by
  unfold EvalSub at hsub ⊢
  ointro_c; ointro_c hev; olift_c hsub; olift_c hsub
  have hsp := EvalT_app_split (by otype) (by otype) (by otype) hev
  refine Thm.exE (by otype) hsp ?_
  onorm_c; ointro_c hconj
  olift_c hsub; olift_c hsub
  have hf2_ev := Thm.conjE1 (by otype) (by otype) hconj
  have hv_ev := Thm.conjE2 (by otype) (by otype) hconj
  have s := Thm.allE hsub (by otype : Tm envB _ (.bvar 1)); onorm_c at s
  exact EvalT_app_left (by otype) (by otype) (by otype) (by otype) (s.mp hf2_ev) hv_ev

/-- Target-level code for `EvalSub f1 f2`. -/
def evalSubTmplCode : VExpr := numT (encExpr (EvalSub (.bvar 1) (.bvar 0)))

def EvalSubT (f1 f2 : VExpr) : VExpr := instT (instT evalSubTmplCode f1 (lit 1)) f2 zero

@[obj_simp] theorem evalSubTmplCode_liftN {m k : Nat} : evalSubTmplCode.liftN m k = evalSubTmplCode := by
  unfold evalSubTmplCode; simp only [obj_simp]

@[obj_simp] theorem evalSubTmplCode_inst {x : VExpr} {k : Nat} : evalSubTmplCode.inst x k = evalSubTmplCode := by
  unfold evalSubTmplCode; simp only [obj_simp]

theorem evalSubTmplCodeTy {env : Typing} [ObjEnv env] {Γ : List VExpr} : Tm env Γ evalSubTmplCode := by
  unfold evalSubTmplCode; otype

@[obj_simp] theorem EvalSubT_liftN {f1 f2 : VExpr} {m k : Nat} :
    (EvalSubT f1 f2).liftN m k = EvalSubT (f1.liftN m k) (f2.liftN m k) := by
  simp only [EvalSubT, obj_simp]

@[obj_simp] theorem EvalSubT_inst {f1 f2 x : VExpr} {k : Nat} :
    (EvalSubT f1 f2).inst x k = EvalSubT (f1.inst x k) (f2.inst x k) := by
  simp only [EvalSubT, obj_simp]

theorem EvalSubTTy {env : Typing} [ObjEnv env] {Γ : List VExpr} {f1 f2 : VExpr}
    (hf1 : Tm env Γ f1) (hf2 : Tm env Γ f2) : Tm env Γ (EvalSubT f1 f2) := by
  unfold EvalSubT evalSubTmplCode; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine EvalSubTTy ?_ ?_) <;> otype))

theorem liftT_appE {env : Typing} [ObjEnv env] {Γ : List VExpr} {m f a k : VExpr}
    (hm : Tm env Γ m) (hf : Tm env Γ f) (ha : Tm env Γ a) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (appE f a) k =ₒ appE (liftT m f k) (liftT m a k)) := by
  unfold appE tagT; exact liftT_app hm hf ha hk

private theorem liftT_lamE {env : Typing} [ObjEnv env] {Γ : List VExpr} {m D b k : VExpr}
    (hm : Tm env Γ m) (hD : Tm env Γ D) (hb : Tm env Γ b) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (lamE D b) k =ₒ lamE (liftT m D k) (liftT m b (S k))) := by
  unfold lamE tagT; exact liftT_lam hm hD hb hk

theorem liftT_piE {env : Typing} [ObjEnv env] {Γ : List VExpr} {m D B k : VExpr}
    (hm : Tm env Γ m) (hD : Tm env Γ D) (hB : Tm env Γ B) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (piE D B) k =ₒ piE (liftT m D k) (liftT m B (S k))) := by
  unfold piE tagT; exact liftT_forallE hm hD hB hk

private theorem liftT_sortE {env : Typing} [ObjEnv env] {Γ : List VExpr} {m u k : VExpr}
    (hm : Tm env Γ m) (hu : Tm env Γ u) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (sortE u) k =ₒ sortE u) := by
  unfold sortE tagT; exact liftT_sort hm hu hk

private theorem liftT_instT_ge {env : Typing} [ObjEnv env] {Γ : List VExpr} {m e a j k : VExpr}
    (hm : Tm env Γ m) (he : Tm env Γ e) (ha : Tm env Γ a) (hj : Tm env Γ j) (hk : Tm env Γ k)
    (hjk : Thm env Γ (j ≤ₒ k)) :
    Thm env Γ (liftT m (instT e a j) k =ₒ
      instT (liftT m e (S k)) (liftT m a (sub k j)) j) := by
  have hgen : Thm env Γ (∀ₒ n, liftT n (instT e.lift a.lift j.lift) k.lift =ₒ
      instT (liftT n e.lift (S k.lift)) (liftT n a.lift (sub k.lift j.lift)) j.lift) := by
    refine Thm.ind (P := liftT (.bvar 0) (instT e.lift a.lift j.lift) k.lift =ₒ
        instT (liftT (.bvar 0) e.lift (S k.lift)) (liftT (.bvar 0) a.lift (sub k.lift j.lift)) j.lift)
      (by otype) ?_ ?_
    · onorm_c; orw_ [liftT_zero_n (by otype) hk, liftT_zero_n he (STy hk), liftT_zero_n ha (by otype)]
    · ointro_c ih; olift_c hjk; olift_c hjk
      let Γs := (fun {Γ} (_ : Thm env Γ _) => Γ) ih
      have hstep : ∀ {x c : VExpr}, Tm env Γs x → Tm env Γs c →
          Thm env Γs (liftT (S (.bvar 1)) x c =ₒ liftT (lit 1) (liftT (.bvar 1) x c) c) := fun hx hc => by
        have h := liftT_liftT_absorb (HasType.bvar (.succ .zero)) hx hc hc (le_refl hc)
          (le_add_right hc (HasType.bvar (.succ .zero)))
        exact Thm.symm (liftTTy (litTy 1) (liftTTy (HasType.bvar (.succ .zero)) hx hc) hc)
          (liftTTy (STy (HasType.bvar (.succ .zero))) hx hc) h
      have hcomm := ExprComm.liftT_instT (env := env)
        (liftTTy (HasType.bvar (.succ .zero)) (weakNat (weakNat he)) (STy (weakNat (weakNat hk))))
        (liftTTy (HasType.bvar (.succ .zero)) (weakNat (weakNat ha)) (subTy (weakNat (weakNat hk)) (weakNat (weakNat hj))))
        (weakNat (weakNat hj)) (weakNat (weakNat hk)) hjk
      orw_ [hstep (instTTy (weakNat (weakNat he)) (weakNat (weakNat ha)) (weakNat (weakNat hj))) (weakNat (weakNat hk)),
        ih, hcomm,
        ← hstep (weakNat (weakNat he)) (STy (weakNat (weakNat hk))),
        ← hstep (weakNat (weakNat ha)) (subTy (weakNat (weakNat hk)) (weakNat (weakNat hj)))]
  have s := Thm.allE hgen hm; onorm_c at s; exact s

theorem liftT_instT_zero {env : Typing} [ObjEnv env] {Γ : List VExpr} {m e a : VExpr}
    (hm : Tm env Γ m) (he : Tm env Γ e) (ha : Tm env Γ a) :
    Thm env Γ (liftT m (instT e a zero) zero =ₒ
      instT (liftT m e (lit 1)) (liftT m a zero) zero) := by
  have h := liftT_instT_ge hm he ha Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy)
  orw_ [sub_zero Obj.zeroTy] at h; exact h

private theorem closed_EvalSub2 : (EvalSub (.bvar 1) (.bvar 0)).ClosedN 2 :=
  bdefeq_closedN_nats (k := 2)
    (EvalSubTy (env := bounded natEnv) (Γ := [nat, nat]) (HasType.bvar (.succ .zero)) (HasType.bvar .zero))

theorem liftT_EvalSubT {env : Typing} [ObjEnv env] {Γ : List VExpr} {m f1 f2 k : VExpr}
    (hm : Tm env Γ m) (hf1 : Tm env Γ f1) (hf2 : Tm env Γ f2) (hk : Tm env Γ k) :
    Thm env Γ (liftT m (EvalSubT f1 f2) k =ₒ EvalSubT (liftT m f1 k) (liftT m f2 k)) := by
  unfold EvalSubT evalSubTmplCode
  have ht0 : Tm env Γ (numT (encExpr (EvalSub (.bvar 1) (.bvar 0)))) := numTTy _
  have h1 := liftT_instT_ge hm (instTTy ht0 hf1 (litTy 1)) hf2 Obj.zeroTy hk (zero_le hk)
  have h2 := liftT_instT_ge hm ht0 hf1 (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk))
  have h3 := liftT_closed_expr (EvalSub (.bvar 1) (.bvar 0)) 2 closed_EvalSub2 hm (STy (STy hk))
    (succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk)))
  orw_ [h1, h2, h3, sub_zero hk, sub_one_succ hk]

theorem instT_EvalSubT {env : Typing} [ObjEnv env] {Γ : List VExpr} {f1 f2 x k : VExpr}
    (hf1 : Tm env Γ f1) (hf2 : Tm env Γ f2) (hx : Tm env Γ x) (hk : Tm env Γ k) :
    Thm env Γ (instT (EvalSubT f1 f2) x k =ₒ EvalSubT (instT f1 x k) (instT f2 x k)) := by
  unfold EvalSubT evalSubTmplCode
  have ht0 : Tm env Γ (numT (encExpr (EvalSub (.bvar 1) (.bvar 0)))) := numTTy _
  have h1 := instT_instT (instTTy ht0 hf1 (litTy 1)) hf2 hx Obj.zeroTy hk (zero_le hk)
  have h2 := instT_instT ht0 hf1 hx (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk))
  have h3 := instT_closed_expr (EvalSub (.bvar 1) (.bvar 0)) 2 closed_EvalSub2 hx (STy (STy hk))
    (succ_le_succ (litTy 1) (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk)))
  orw_ [h1, h2, h3, sub_zero hk, sub_one_succ hk]

private theorem EvalSubT_numT {env : Typing} [ObjEnv env] {Γ : List VExpr} (a b : VExpr) :
    Thm env Γ (EvalSubT (numT (encExpr a)) (numT (encExpr b)) =ₒ numT (encExpr (EvalSub a b))) := by
  unfold EvalSubT evalSubTmplCode
  have heq : ((EvalSub (.bvar 1) (.bvar 0)).inst a 1).inst b 0 = EvalSub a b := by
    simp only [EvalSub_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      ite_true, ite_false, VExpr.liftN_zero, ← VExpr_lift_nr, VExpr.inst_lift]
  rw [← heq]; orw_ [instT_numT 1 (EvalSub (.bvar 1) (.bvar 0)) a, instT_numT0 _ b]

private theorem EvT_numT_l {env : Typing} [ObjEnv env] {Γ : List VExpr} (P e : VExpr) :
    Thm env Γ (EvT (numT (encExpr P)) (numT (encExpr e)) =ₒ numT (encExpr (Ev P e))) := by
  unfold EvT evTmplCode
  have heq : ((Ev (.bvar 1) (.bvar 0)).inst P 1).inst e 0 = Ev P e := by
    simp only [Ev_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      ite_true, ite_false, VExpr.liftN_zero, ← VExpr_lift_nr, VExpr.inst_lift]
  rw [← heq]; orw_ [instT_numT 1 (Ev (.bvar 1) (.bvar 0)) P, instT_numT0 _ e]

private theorem instArgsT_EvalSubT {env : Typing} [ObjEnv env] {Γ : List VExpr} (as : List VExpr) : ∀ {a b : VExpr},
    Tms env Γ as → Tm env Γ a → Tm env Γ b →
    Thm env Γ (instArgsT as (EvalSubT a b) =ₒ EvalSubT (instArgsT as a) (instArgsT as b)) := by
  induction as with
  | nil => intro a b _ ha hb; rw [instArgsT_nil, instArgsT_nil, instArgsT_nil]; exact Thm.refl (EvalSubTTy ha hb)
  | cons x as ih =>
    intro a b h ha hb
    cases h with | cons hx has =>
      rw [instArgsT_cons, instArgsT_cons, instArgsT_cons]
      have ha' := instTTy ha hx (litTy as.length)
      have hb' := instTTy hb hx (litTy as.length)
      exact Thm.trans
        (instArgsTTy as has (instTTy (EvalSubTTy ha hb) hx (litTy as.length)))
        (instArgsTTy as has (EvalSubTTy ha' hb'))
        (EvalSubTTy (instArgsTTy as has ha') (instArgsTTy as has hb'))
        (instArgsT_congr as has (instT_EvalSubT ha hb hx (litTy as.length)) (instTTy (EvalSubTTy ha hb) hx (litTy as.length)) (EvalSubTTy ha' hb'))
        (ih has ha' hb')

theorem BInhabT_EvalSub_refl {Δ f : VExpr}
    (hΔ : Tm envB Γ Δ) (hf : Tm envB Γ f) (hdf : Thm envB Γ (BDeriv natT Δ f f natCode)) :
    Thm envB Γ (BInhabT Δ (EvalSubT f f)) := by
  have hc : Thm envB [] (.forallE nat (EvalSub (.bvar 0) (.bvar 0))) := by
    refine Thm.allI (Thm.allI (Thm.introH (by otype) fun h => h.cast (by simp only [VExpr.lift, obj_simp])))
  have has : Tms envB Γ [f] := .cons hf .nil
  have hl := BInhabT_closed_apply (As := [nat])
    (fun A hA => by rcases List.mem_singleton.1 hA with rfl; exact closed_nat)
    hc hΔ has rfl (fun i hi => by match i with | 0 => exact hdf)
  have hred : Thm envB Γ (instArgsT [f] (numT (encExpr (EvalSub (.bvar 0) (.bvar 0)))) =ₒ EvalSubT f f) := by
    orw_ [← EvalSubT_numT, numT_bvarE_lit 0, instArgsT_EvalSubT _ has, instArgsT_bvarE_val0 _ has f]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl

theorem BInhabT_EvalSub_trans {Δ f1 f2 f3 : VExpr}
    (hΔ : Tm envB Γ Δ) (hf1 : Tm envB Γ f1) (hf2 : Tm envB Γ f2) (hf3 : Tm envB Γ f3)
    (hd1 : Thm envB Γ (BDeriv natT Δ f1 f1 natCode))
    (hd2 : Thm envB Γ (BDeriv natT Δ f2 f2 natCode))
    (hd3 : Thm envB Γ (BDeriv natT Δ f3 f3 natCode))
    (h12 : Thm envB Γ (BInhabT Δ (EvalSubT f1 f2)))
    (h23 : Thm envB Γ (BInhabT Δ (EvalSubT f2 f3))) :
    Thm envB Γ (BInhabT Δ (EvalSubT f1 f3)) := by
  have hc : Thm envB [] (.forallE nat (.forallE nat (.forallE nat
      (Obj.imp (EvalSub (.bvar 2) (.bvar 1)) (Obj.imp (EvalSub (.bvar 1) (.bvar 0)) (EvalSub (.bvar 2) (.bvar 0))))))) := by
    refine Thm.allI (Thm.allI (Thm.allI ?_))
    ointro_c h1; ointro_c h2; olift_c h1
    unfold EvalSub; ointro_c; ointro_c hev
    let Γ2 := (fun {Γ} (_ : Thm envB Γ _) => Γ) hev
    have h1' : Thm envB Γ2 (EvalSub (.bvar 6) (.bvar 5)) :=
      (h1.weak (A := nat) |>.weak (A := EvalT (.bvar 3) (.bvar 0))).cast (by simp only [VExpr.lift, obj_simp])
    have h2' : Thm envB Γ2 (EvalSub (.bvar 5) (.bvar 4)) :=
      (h2.weak (A := nat) |>.weak (A := EvalT (.bvar 3) (.bvar 0))).cast (by simp only [VExpr.lift, obj_simp])
    unfold EvalSub at h1' h2'
    have s2 := Thm.allE h2' (HasType.bvar (.succ .zero)); onorm_c at s2
    have s1 := Thm.allE h1' (HasType.bvar (.succ .zero)); onorm_c at s1
    exact s1.mp (s2.mp hev)
  have has : Tms envB Γ [f1, f2, f3] := .cons hf1 (.cons hf2 (.cons hf3 .nil))
  have hl := BInhabT_closed_apply (As := [nat, nat, nat])
    (fun A hA => by rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_singleton.1 hA with rfl; exact closed_nat)
    hc hΔ has rfl (fun i hi => by match i with | 0 => exact hd1 | 1 => exact hd2 | 2 => exact hd3)
  have hred : Thm envB Γ (instArgsT [f1, f2, f3] (numT (encExpr
      (Obj.imp (EvalSub (.bvar 2) (.bvar 1)) (Obj.imp (EvalSub (.bvar 1) (.bvar 0)) (EvalSub (.bvar 2) (.bvar 0)))))) =ₒ
      impE (EvalSubT f1 f2) (impE (EvalSubT f2 f3) (EvalSubT f1 f3))) := by
    orw_ [← impE_numT, ← impE_numT, ← EvalSubT_numT, ← EvalSubT_numT, ← EvalSubT_numT,
      numT_bvarE_lit 2, numT_bvarE_lit 1, numT_bvarE_lit 0,
      instArgsT_impE _ has, instArgsT_impE _ has,
      instArgsT_EvalSubT _ has, instArgsT_EvalSubT _ has, instArgsT_EvalSubT _ has,
      instArgsT_bvarE_val _ has 2 f1, instArgsT_bvarE_val _ has 1 f2, instArgsT_bvarE_val0 _ has f3]
  have h1 := BInhabT_mp hΔ (by otype) (by otype) (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl) h12
  exact BInhabT_mp hΔ (by otype) (by otype) h1 h23

theorem BInhabT_EvalSub_beta_bw {Δ D b a : VExpr}
    (hΔ : Tm envB Γ Δ) (hD : Tm envB Γ D) (hb : Tm envB Γ b) (ha : Tm envB Γ a)
    (hdD : Thm envB Γ (BDeriv natT Δ D D natCode))
    (hdb : Thm envB Γ (BDeriv natT Δ b b natCode))
    (hda : Thm envB Γ (BDeriv natT Δ a a natCode)) :
    Thm envB Γ (BInhabT Δ (EvalSubT (appTT (lamTT D b) a) (instTT b a (litT zero)))) := by
  have hc : Thm envB [] (.forallE nat (.forallE nat (.forallE nat
      (EvalSub (EvalPR.appT (EvalPR.lamT (.bvar 2) (.bvar 1)) (.bvar 0)) (instT (.bvar 1) (.bvar 0) zero))))) := by
    refine Thm.allI (Thm.allI (Thm.allI ?_))
    unfold EvalSub; ointro_c; ointro_c hev
    exact EvalT_beta_bw (by otype) (by otype) (by otype) (by otype) hev
  have has : Tms envB Γ [D, b, a] := .cons hD (.cons hb (.cons ha .nil))
  have hl := BInhabT_closed_apply (As := [nat, nat, nat])
    (fun A hA => by rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_singleton.1 hA with rfl; exact closed_nat)
    hc hΔ has rfl (fun i hi => by match i with | 0 => exact hdD | 1 => exact hdb | 2 => exact hda)
  have hred : Thm envB Γ (instArgsT [D, b, a] (numT (encExpr
      (EvalSub (EvalPR.appT (EvalPR.lamT (.bvar 2) (.bvar 1)) (.bvar 0)) (instT (.bvar 1) (.bvar 0) zero)))) =ₒ
      EvalSubT (appTT (lamTT D b) a) (instTT b a (litT zero))) := by
    orw_ [← EvalSubT_numT, ← appTT_numT, ← lamTT_numT, ← instTT_numT,
      numT_bvarE_lit 2, numT_bvarE_lit 1, numT_bvarE_lit 0, numT_zero_litT,
      instArgsT_EvalSubT _ has, instArgsT_appTT _ has, instArgsT_lamTT _ has, instArgsT_instTT _ has,
      instArgsT_litT _ has, instArgsT_bvarE_val _ has 2 D, instArgsT_bvarE_val _ has 1 b, instArgsT_bvarE_val0 _ has a]
  exact BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl

theorem BInhabT_EvalSub_app_left {Δ f1 f2 a : VExpr}
    (hΔ : Tm envB Γ Δ) (hf1 : Tm envB Γ f1) (hf2 : Tm envB Γ f2) (ha : Tm envB Γ a)
    (hd1 : Thm envB Γ (BDeriv natT Δ f1 f1 natCode))
    (hd2 : Thm envB Γ (BDeriv natT Δ f2 f2 natCode))
    (hda : Thm envB Γ (BDeriv natT Δ a a natCode))
    (hsub : Thm envB Γ (BInhabT Δ (EvalSubT f1 f2))) :
    Thm envB Γ (BInhabT Δ (EvalSubT (appTT f1 a) (appTT f2 a))) := by
  have hc : Thm envB [] (.forallE nat (.forallE nat (.forallE nat
      (Obj.imp (EvalSub (.bvar 2) (.bvar 1)) (EvalSub (EvalPR.appT (.bvar 2) (.bvar 0)) (EvalPR.appT (.bvar 1) (.bvar 0))))))) := by
    refine Thm.allI (Thm.allI (Thm.allI (Thm.introH (by otype) fun h => ?_)))
    have h' : Thm envB _ (EvalSub (.bvar 3) (.bvar 2)) := h.cast (by simp only [VExpr.lift, obj_simp])
    exact (EvalSub_app_left_mono (by otype : Tm envB _ (.bvar 3)) (by otype : Tm envB _ (.bvar 2))
      (by otype : Tm envB _ (.bvar 1)) h').cast (by simp only [VExpr.lift, obj_simp])
  have has : Tms envB Γ [f1, f2, a] := .cons hf1 (.cons hf2 (.cons ha .nil))
  have hl := BInhabT_closed_apply (As := [nat, nat, nat])
    (fun A hA => by rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_singleton.1 hA with rfl; exact closed_nat)
    hc hΔ has rfl (fun i hi => by match i with | 0 => exact hd1 | 1 => exact hd2 | 2 => exact hda)
  have hred : Thm envB Γ (instArgsT [f1, f2, a] (numT (encExpr
      (Obj.imp (EvalSub (.bvar 2) (.bvar 1)) (EvalSub (EvalPR.appT (.bvar 2) (.bvar 0)) (EvalPR.appT (.bvar 1) (.bvar 0)))))) =ₒ
      impE (EvalSubT f1 f2) (EvalSubT (appTT f1 a) (appTT f2 a))) := by
    orw_ [← impE_numT, ← EvalSubT_numT, ← EvalSubT_numT, ← appTT_numT, ← appTT_numT,
      numT_bvarE_lit 2, numT_bvarE_lit 1, numT_bvarE_lit 0,
      instArgsT_impE _ has, instArgsT_EvalSubT _ has, instArgsT_EvalSubT _ has,
      instArgsT_appTT _ has, instArgsT_appTT _ has,
      instArgsT_bvarE_val _ has 2 f1, instArgsT_bvarE_val _ has 1 f2, instArgsT_bvarE_val0 _ has a]
  exact BInhabT_mp hΔ (by otype) (by otype) (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl) hsub

theorem BInhabT_EvalSub_Ev {Δ P f1 f2 : VExpr}
    (hΔ : Tm envB Γ Δ) (hP : Tm envB Γ P) (hf1 : Tm envB Γ f1) (hf2 : Tm envB Γ f2)
    (hdP : Thm envB Γ (BDeriv natT Δ P P predTyCode))
    (hd1 : Thm envB Γ (BDeriv natT Δ f1 f1 natCode))
    (hd2 : Thm envB Γ (BDeriv natT Δ f2 f2 natCode))
    (hsub : Thm envB Γ (BInhabT Δ (EvalSubT f1 f2)))
    (hev : Thm envB Γ (BInhabT Δ (EvT P f2))) :
    Thm envB Γ (BInhabT Δ (EvT P f1)) := by
  have hc : Thm envB [] (.forallE predTy (.forallE nat (.forallE nat
      (Obj.imp (EvalSub (.bvar 1) (.bvar 0)) (Obj.imp (Ev (.bvar 2) (.bvar 0)) (Ev (.bvar 2) (.bvar 1))))))) := by
    refine Thm.predAllI (Thm.allI (Thm.allI ?_))
    ointro_c h1; ointro_c h2; olift_c h1
    let Γ2 := (fun {Γ} (_ : Thm envB Γ _) => Γ) h2
    have hEvT : envB.HasType Γ2 (Ev (.bvar 4) (.bvar 3)) (.sort .zero) := by
      unfold Ev
      exact exTy (conjTy (EvalTTy (HasType.bvar (.succ (.succ (.succ (.succ .zero))))) (HasType.bvar .zero))
        (.app' (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero)))))) (HasType.bvar .zero) rfl))
    have h2' : Thm envB Γ2 (∃ₒ v, EvalT (.bvar 3) v ∧ₒ .app (.bvar 5) v) := h2
    refine Thm.exE hEvT h2' ?_
    onorm_c; ointro_c hv
    let Γ4 := (fun {Γ} (_ : Thm envB Γ _) => Γ) hv
    have h1' : Thm envB Γ4 (EvalSub (.bvar 5) (.bvar 4)) :=
      (h1.weak (A := nat) |>.weak (A := EvalT (.bvar 3) (.bvar 0) ∧ₒ .app (.bvar 5) (.bvar 0))).cast (by simp only [VExpr.lift, obj_simp])
    have hEvT2 : envB.HasType Γ4 (.app (.bvar 6) (.bvar 1)) (.sort .zero) :=
      .app' (HasType.bvar (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (HasType.bvar (.succ .zero)) rfl
    have hEvalT2 : envB.HasType Γ4 (EvalT (.bvar 4) (.bvar 1)) (.sort .zero) :=
      EvalTTy (HasType.bvar (.succ (.succ (.succ (.succ .zero))))) (HasType.bvar (.succ .zero))
    have hev2 := Thm.conjE1 hEvalT2 hEvT2 hv
    have hPv := Thm.conjE2 hEvalT2 hEvT2 hv
    unfold EvalSub at h1'
    have s := Thm.allE h1' (HasType.bvar (.succ .zero)); onorm_c at s
    unfold Ev
    refine Thm.exI (conjTy (EvalTTy (HasType.bvar (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (HasType.bvar .zero))
        (.app' (HasType.bvar (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (HasType.bvar .zero) rfl))
      (HasType.bvar (.succ .zero)) ?_
    onorm_c
    exact Thm.conjI (EvalTTy (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero)))))) (HasType.bvar (.succ .zero))) hEvT2 (s.mp hev2) hPv
  have has : Tms envB Γ [P, f1, f2] := .cons hP (.cons hf1 (.cons hf2 .nil))
  have hl := BInhabT_closed_apply (As := [predTy, nat, nat])
    (fun A hA => by rcases List.mem_cons.1 hA with rfl | hA; exact closed_predTy; rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_singleton.1 hA with rfl; exact closed_nat)
    hc hΔ has rfl (fun i hi => by match i with | 0 => exact hdP | 1 => exact hd1 | 2 => exact hd2)
  have hred : Thm envB Γ (instArgsT [P, f1, f2] (numT (encExpr
      (Obj.imp (EvalSub (.bvar 1) (.bvar 0)) (Obj.imp (Ev (.bvar 2) (.bvar 0)) (Ev (.bvar 2) (.bvar 1)))))) =ₒ
      impE (EvalSubT f1 f2) (impE (EvT P f2) (EvT P f1))) := by
    orw_ [← impE_numT, ← impE_numT, ← EvalSubT_numT, ← EvT_numT_l, ← EvT_numT_l,
      numT_bvarE_lit 2, numT_bvarE_lit 1, numT_bvarE_lit 0,
      instArgsT_impE _ has, instArgsT_impE _ has,
      instArgsT_EvalSubT _ has, instArgsT_EvT _ has, instArgsT_EvT _ has,
      instArgsT_bvarE_val _ has 2 P, instArgsT_bvarE_val _ has 1 f1, instArgsT_bvarE_val0 _ has f2]
  have h1 := BInhabT_mp hΔ (by otype) (by otype) (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl) hsub
  exact BInhabT_mp hΔ (by otype) (by otype) h1 hev

theorem BInhabT_EvalSub_eqN {Δ f1 f2 : VExpr}
    (hΔ : Tm envB Γ Δ) (hf1 : Tm envB Γ f1) (hf2 : Tm envB Γ f2)
    (hd1 : Thm envB Γ (BDeriv natT Δ f1 f1 natCode))
    (hd2 : Thm envB Γ (BDeriv natT Δ f2 f2 natCode))
    (heq : Thm envB Γ (BInhabT Δ (EqNT f1 f2))) :
    Thm envB Γ (BInhabT Δ (EvalSubT f1 f2)) := by
  have hc : Thm envB [] (.forallE nat (.forallE nat
      (Obj.imp (.bvar 1 =ₒ .bvar 0) (EvalSub (.bvar 1) (.bvar 0))))) := by
    refine Thm.allI (Thm.allI ?_)
    ointro_c h
    unfold EvalSub; ointro_c; ointro_c hev; olift_c h; olift_c h
    orw_ [h]; exact hev
  have has : Tms envB Γ [f1, f2] := .cons hf1 (.cons hf2 .nil)
  have hl := BInhabT_closed_apply (As := [nat, nat])
    (fun A hA => by rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat; rcases List.mem_singleton.1 hA with rfl; exact closed_nat)
    hc hΔ has rfl (fun i hi => by match i with | 0 => exact hd1 | 1 => exact hd2)
  have hred : Thm envB Γ (instArgsT [f1, f2] (numT (encExpr
      (Obj.imp (.bvar 1 =ₒ .bvar 0) (EvalSub (.bvar 1) (.bvar 0))))) =ₒ
      impE (EqNT f1 f2) (EvalSubT f1 f2)) := by
    orw_ [← impE_numT, ← EqNT_numT, ← EvalSubT_numT,
      numT_bvarE_lit 1, numT_bvarE_lit 0,
      instArgsT_impE _ has, instArgsT_EqNT _ has, instArgsT_EvalSubT _ has,
      instArgsT_bvarE_val _ has 1 f1, instArgsT_bvarE_val0 _ has f2]
  exact BInhabT_mp hΔ (by otype) (by otype) (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl) heq

theorem BInhabT_EvalT_congr {Δ f1 f2 v1 v2 : VExpr}
    (hΔ : Tm envB Γ Δ) (hf1 : Tm envB Γ f1) (hf2 : Tm envB Γ f2) (hv1 : Tm envB Γ v1) (hv2 : Tm envB Γ v2)
    (hdf1 : Thm envB Γ (BDeriv natT Δ f1 f1 natCode))
    (hdf2 : Thm envB Γ (BDeriv natT Δ f2 f2 natCode))
    (hdv1 : Thm envB Γ (BDeriv natT Δ v1 v1 natCode))
    (hdv2 : Thm envB Γ (BDeriv natT Δ v2 v2 natCode))
    (heqf : Thm envB Γ (BInhabT Δ (EqNT f1 f2)))
    (heqv : Thm envB Γ (BInhabT Δ (EqNT v1 v2)))
    (hev : Thm envB Γ (BInhabT Δ (EvalTT f1 v1))) :
    Thm envB Γ (BInhabT Δ (EvalTT f2 v2)) := by
  have hc : Thm envB [] (.forallE nat (.forallE nat (.forallE nat (.forallE nat
      (Obj.imp (.bvar 3 =ₒ .bvar 2) (Obj.imp (.bvar 1 =ₒ .bvar 0) (Obj.imp (EvalT (.bvar 3) (.bvar 1)) (EvalT (.bvar 2) (.bvar 0))))))))) := by
    refine Thm.allI (Thm.allI (Thm.allI (Thm.allI ?_)))
    ointro_c hf; ointro_c hv; ointro_c he; olift_c hf; olift_c hf; olift_c hv
    orw_ [← hf, ← hv]; exact he
  have has : Tms envB Γ [f1, f2, v1, v2] := .cons hf1 (.cons hf2 (.cons hv1 (.cons hv2 .nil)))
  have hl := BInhabT_closed_apply (As := [nat, nat, nat, nat])
    (fun A hA => by
      rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat
      rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat
      rcases List.mem_cons.1 hA with rfl | hA; exact closed_nat
      rcases List.mem_singleton.1 hA with rfl; exact closed_nat)
    hc hΔ has rfl (fun i _ => by match i with | 0 => exact hdf1 | 1 => exact hdf2 | 2 => exact hdv1 | 3 => exact hdv2)
  have hred : Thm envB Γ (instArgsT [f1, f2, v1, v2] (numT (encExpr
      (Obj.imp (.bvar 3 =ₒ .bvar 2) (Obj.imp (.bvar 1 =ₒ .bvar 0) (Obj.imp (EvalT (.bvar 3) (.bvar 1)) (EvalT (.bvar 2) (.bvar 0))))))) =ₒ
      impE (EqNT f1 f2) (impE (EqNT v1 v2) (impE (EvalTT f1 v1) (EvalTT f2 v2)))) := by
    orw_ [← impE_numT, ← impE_numT, ← impE_numT, ← EqNT_numT, ← EqNT_numT, ← EvalTT_numT, ← EvalTT_numT,
      numT_bvarE_lit 3, numT_bvarE_lit 2, numT_bvarE_lit 1, numT_bvarE_lit 0,
      instArgsT_impE _ has, instArgsT_impE _ has, instArgsT_impE _ has,
      instArgsT_EqNT _ has, instArgsT_EqNT _ has, instArgsT_EvalTT _ has, instArgsT_EvalTT _ has,
      instArgsT_bvarE_val _ has 3 f1, instArgsT_bvarE_val _ has 2 f2,
      instArgsT_bvarE_val _ has 1 v1, instArgsT_bvarE_val0 _ has v2]
  have h1 := BInhabT_mp hΔ (by otype) (by otype) (BInhabT_congr hΔ hΔ (by otype) (by otype) (Thm.refl hΔ) hred hl) heqf
  have h2 := BInhabT_mp hΔ (by otype) (by otype) h1 heqv
  exact BInhabT_mp hΔ (by otype) (by otype) h2 hev

end EvalSubClosed

/-! ### Part 2: Prefix Context/State Lifts, Realizability Invariants, and Environment Relation -/

section RealizeMainPart2

open Lean4Lean
open VExpr Typing PR CertRules ExprPR ExprComm CtxPR SRec CertStruct
  FriedmanCtx FriedmanSound Realize

set_option maxHeartbeats 2400000

attribute [local irreducible] krRzT flevelT nthLvlT nthExprT nthBvarT instL1T
  extSt liftListT instListT isLargeT
  krPiPropSmallT krPiPropLargeT rzPiSmallT rzPiLargeT
  krT rzT krLevelT packSt stγ stK stR stV stSh
  NoLargeSortT isLargeFamT okTyT lsPosT HygieneT
  parSubT extSubN extSubT Case4HeadT Case4BaseT
  BaseTyOK SmallTyOK EnvSmallTyOK domT insLvlT insExprT replaceCtxT lenListT
  AppCompatAll TypeEnvRel EnvNonBasePos

abbrev envM : Typing := bounded natEnv

private theorem closed_trueI : trueI.ClosedN 0 := by simp [trueI, VExpr.ClosedN]

private theorem inst_liftN_hi_eq_m : ∀ (e a : VExpr) (m k j : Nat), k ≤ j → j ≤ k + m →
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
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_m f a m k j hkj hjm,
      inst_liftN_hi_eq_m b a m k j hkj hjm]
  | .lam A b, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_m A a m k j hkj hjm,
      inst_liftN_hi_eq_m b a m (k + 1) (j + 1) (by omega) (by omega)]
  | .forallE A b, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_m A a m k j hkj hjm,
      inst_liftN_hi_eq_m b a m (k + 1) (j + 1) (by omega) (by omega)]
  | .proj _ _ e, a, m, k, j, hkj, hjm => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi_eq_m e a m k j hkj hjm]

private theorem inst_inst_liftN3 (x a b c : VExpr) :
    (((x.liftN 3 0).inst a 2).inst b 1).inst c 0 = x := by
  rw [inst_liftN_hi_eq_m x a 2 0 2 (Nat.zero_le _) (by omega), inst_inst_liftN2]

private theorem inst_liftN_2_1 (x a : VExpr) : (x.liftN 2 0).inst a 1 = x.liftN 1 0 :=
  inst_liftN_hi_eq_m x a 1 0 1 (Nat.zero_le _) (by omega)
private theorem inst_liftN_3_2 (x a : VExpr) : (x.liftN 3 0).inst a 2 = x.liftN 2 0 :=
  inst_liftN_hi_eq_m x a 2 0 2 (Nat.zero_le _) (by omega)
private theorem inst_liftN_4_3 (x a : VExpr) : (x.liftN 4 0).inst a 3 = x.liftN 3 0 :=
  inst_liftN_hi_eq_m x a 3 0 3 (Nat.zero_le _) (by omega)
private theorem inst_liftN_5_4 (x a : VExpr) : (x.liftN 5 0).inst a 4 = x.liftN 4 0 :=
  inst_liftN_hi_eq_m x a 4 0 4 (Nat.zero_le _) (by omega)
private theorem inst_liftN_6_5 (x a : VExpr) : (x.liftN 6 0).inst a 5 = x.liftN 5 0 :=
  inst_liftN_hi_eq_m x a 5 0 5 (Nat.zero_le _) (by omega)

theorem lt_succ_self {Γ : List VExpr} {a : VExpr} (ha : Tm envM Γ a) :
    Thm envM Γ (a <ₒ S a) := lt_succ ha

private theorem right_lt_succ_pair {Γ : List VExpr} {a b : VExpr} (ha : Tm envM Γ a) (hb : Tm envM Γ b) :
    Thm envM Γ (b <ₒ S (pair a b)) := by
  have h := Obj.lt_of_le_of_lt (sndTy' (pairTy ha hb)) (pairTy ha hb) (STy (pairTy ha hb))
    (Obj.snd_le (pairTy ha hb)) (lt_succ_self (pairTy ha hb))
  orw_ [snd_pair ha hb] at h; exact h

private theorem iff_symm_m {Γ : List VExpr} {P Q : VExpr}
    (hP : envM.HasType Γ P (.sort .zero)) (hQ : envM.HasType Γ Q (.sort .zero))
    (h : Thm envM Γ (P ↔ₒ Q)) : Thm envM Γ (Q ↔ₒ P) :=
  Thm.iffI hQ hP (Thm.iffE2 hP hQ h) (Thm.iffE1 hP hQ h)

private theorem iff_trans_m {Γ : List VExpr} {P Q R : VExpr}
    (hP : envM.HasType Γ P (.sort .zero)) (hQ : envM.HasType Γ Q (.sort .zero)) (hR : envM.HasType Γ R (.sort .zero))
    (h1 : Thm envM Γ (P ↔ₒ Q)) (h2 : Thm envM Γ (Q ↔ₒ R)) : Thm envM Γ (P ↔ₒ R) :=
  Thm.iffI hP hR
    (Thm.introH hP fun hp =>
      (Thm.iffE1 (by simpa only [VExpr.lift, VExpr.liftN] using hQ.weak) (by simpa only [VExpr.lift, VExpr.liftN] using hR.weak)
        (h2.weak.cast (by simp only [VExpr.lift, obj_simp]))).mp
        ((Thm.iffE1 (by simpa only [VExpr.lift, VExpr.liftN] using hP.weak) (by simpa only [VExpr.lift, VExpr.liftN] using hQ.weak)
          (h1.weak.cast (by simp only [VExpr.lift, obj_simp]))).mp hp))
    (Thm.introH hR fun hr =>
      (Thm.iffE2 (by simpa only [VExpr.lift, VExpr.liftN] using hP.weak) (by simpa only [VExpr.lift, VExpr.liftN] using hQ.weak)
        (h1.weak.cast (by simp only [VExpr.lift, obj_simp]))).mp
        ((Thm.iffE2 (by simpa only [VExpr.lift, VExpr.liftN] using hQ.weak) (by simpa only [VExpr.lift, VExpr.liftN] using hR.weak)
          (h2.weak.cast (by simp only [VExpr.lift, obj_simp]))).mp hr))

theorem osymmM {Γ : List VExpr} {a b : VExpr}
    (h : Thm envM Γ (a =ₒ b)) (ha : Tm envM Γ a := by otype) (hb : Tm envM Γ b := by otype) :
    Thm envM Γ (b =ₒ a) := Thm.symm ha hb h

theorem BDeriv_inst0 {Γ : List VExpr} {Δ D e1 e2 B a : VExpr}
    (hΔ : Tm envM Γ Δ) (hD : Tm envM Γ D) (he1 : Tm envM Γ e1) (he2 : Tm envM Γ e2)
    (hB : Tm envM Γ B) (ha : Tm envM Γ a)
    (hd : Thm envM Γ (BDeriv natT (S (pair D Δ)) e1 e2 B))
    (hda : Thm envM Γ (BDeriv natT Δ a a D)) :
    Thm envM Γ (BDeriv natT Δ (instT e1 a zero) (instT e2 a zero) (instT B a zero)) := by
  have hsub : Thm envM Γ (∀ₒ T, lookT (S (pair D Δ)).lift zero =ₒ S T →ₒ
      BDeriv natT (delCtxT a.lift (S (pair D Δ)).lift zero) (liftT zero a.lift zero) (liftT zero a.lift zero)
        (instT T a.lift zero)) := by
    ointro_c; ointro_c hlk; olift_c hda; olift_c hda
    orw_ [lookT_cons_zero (by otype) (by otype)] at hlk
    have hTeq := (succ_inj (by otype) (by otype)).mp (osymmM hlk)
    orw_ [delCtxT_cons_zero (by otype) (by otype) (by otype), liftT_zero_n (by otype) Obj.zeroTy,
      hTeq, instT_liftT_self (by otype) (by otype) Obj.zeroTy]
    exact hda
  have hi := FriedmanCtx.binst1 ha Obj.zeroTy hd hsub (by otype) he1 he2 hB
  orw_ [delCtxT_cons_zero ha hD hΔ] at hi; exact hi

theorem bsubst0_nat {Γ : List VExpr} {Δ D e1 e2 B a : VExpr}
    (hd : Thm envM Γ (BDeriv natT (S (pair D Δ)) e1 e2 B))
    (hda : Thm envM Γ (BDeriv natT Δ a a D))
    (hΔ : Tm envM Γ Δ := by otype) (hD : Tm envM Γ D := by otype)
    (he1 : Tm envM Γ e1 := by otype) (he2 : Tm envM Γ e2 := by otype)
    (hB : Tm envM Γ B := by otype) (ha : Tm envM Γ a := by otype) :
    Thm envM Γ (BDeriv natT Δ (instT e1 a zero) (instT e2 a zero) (instT B a zero)) :=
  BDeriv_inst0 hΔ hD he1 he2 hB ha hd hda

theorem BDeriv_trueIT {Γ : List VExpr} {Δ : VExpr} (hΔ : Tm envM Γ Δ) :
    Thm envM Γ (BDeriv natT Δ trueIT trueIT trueST) :=
  BDeriv_trueI_ty hΔ

theorem bcongr_r {Γ : List VExpr} {Δ e1 e2 e2' A : VExpr}
    (he2 : Thm envM Γ (e2 =ₒ e2')) (hd : Thm envM Γ (BDeriv natT Δ e1 e2 A))
    (hΔ : Tm envM Γ Δ := by otype) (he1 : Tm envM Γ e1 := by otype)
    (he2t : Tm envM Γ e2 := by otype) (he2't : Tm envM Γ e2' := by otype) (hA : Tm envM Γ A := by otype) :
    Thm envM Γ (BDeriv natT Δ e1 e2' A) := by
  exact bcongr_lr (Thm.refl he1) he2 hd

theorem bweak_at1 {Γ : List VExpr} {Δ X D e1 e2 A : VExpr}
    (hΔ : Tm envM Γ Δ) (hX : Tm envM Γ X) (hD : Tm envM Γ D)
    (he1 : Tm envM Γ e1) (he2 : Tm envM Γ e2) (hA : Tm envM Γ A)
    (hd : Thm envM Γ (BDeriv natT (S (pair X Δ)) e1 e2 A)) :
    Thm envM Γ (BDeriv natT (S (pair (liftT (lit 1) X zero) (S (pair D Δ))))
      (liftT (lit 1) e1 (lit 1)) (liftT (lit 1) e2 (lit 1)) (liftT (lit 1) A (lit 1))) := by
  have hw := FriedmanCtx.bweak1 hD (litTy 1) hd (by otype) he1 he2 hA
  have hins : Thm envM Γ (insCtxT D (S (pair X Δ)) (lit 1) =ₒ S (pair (liftT (lit 1) X zero) (S (pair D Δ)))) := by
    change Thm envM Γ (insCtxT D (S (pair X Δ)) (S zero) =ₒ S (pair (liftT (lit 1) X zero) (S (pair D Δ))))
    orw_ [insCtxT_cons_succ, insCtxT_zero]
  orw_ [hins] at hw; exact hw

private theorem lift2_at1_eq {Γ : List VExpr} {x : VExpr} (hx : Tm envM Γ x) :
    Thm envM Γ (liftT (lit 1) (liftT (lit 1) x (lit 1)) (lit 1) =ₒ liftT (lit 2) x (lit 1)) := by
  have h := liftT_liftT_absorb (litTy 1) hx (litTy 1) (litTy 1) (le_refl (litTy 1))
    (by orw_ [add_lit 1 1]; exact lit_le (by decide : 1 ≤ 2))
  simpa only [show S (lit 1) = lit 2 from rfl] using h

private theorem lift3_at1_eq {Γ : List VExpr} {x : VExpr} (hx : Tm envM Γ x) :
    Thm envM Γ (liftT (lit 1) (liftT (lit 2) x (lit 1)) (lit 1) =ₒ liftT (lit 3) x (lit 1)) := by
  have h := liftT_liftT_absorb (litTy 2) hx (litTy 1) (litTy 1) (le_refl (litTy 1))
    (by orw_ [add_lit 1 2]; exact lit_le (by decide : 1 ≤ 3))
  simpa only [show S (lit 2) = lit 3 from rfl] using h

theorem bweak2_at1 {Γ : List VExpr} {Δ X D1 D2 e1 e2 A : VExpr}
    (hΔ : Tm envM Γ Δ) (hX : Tm envM Γ X) (hD1 : Tm envM Γ D1) (hD2 : Tm envM Γ D2)
    (he1 : Tm envM Γ e1) (he2 : Tm envM Γ e2) (hA : Tm envM Γ A)
    (hd : Thm envM Γ (BDeriv natT (S (pair X Δ)) e1 e2 A)) :
    Thm envM Γ (BDeriv natT (S (pair (liftT (lit 2) X zero) (S (pair D2 (S (pair D1 Δ))))))
      (liftT (lit 2) e1 (lit 1)) (liftT (lit 2) e2 (lit 1)) (liftT (lit 2) A (lit 1))) := by
  have h1 := bweak_at1 hΔ hX hD1 he1 he2 hA hd
  have h2 := bweak_at1 (by otype) (by otype) hD2 (by otype) (by otype) (by otype) h1
  orw_ [liftT_add_zero (litTy 1) (litTy 1) hX, add_lit 1 1,
    lift2_at1_eq he1, lift2_at1_eq he2, lift2_at1_eq hA] at h2
  exact h2

theorem bweak3_at1 {Γ : List VExpr} {Δ X D1 D2 D3 e1 e2 A : VExpr}
    (hΔ : Tm envM Γ Δ) (hX : Tm envM Γ X) (hD1 : Tm envM Γ D1) (hD2 : Tm envM Γ D2) (hD3 : Tm envM Γ D3)
    (he1 : Tm envM Γ e1) (he2 : Tm envM Γ e2) (hA : Tm envM Γ A)
    (hd : Thm envM Γ (BDeriv natT (S (pair X Δ)) e1 e2 A)) :
    Thm envM Γ (BDeriv natT (S (pair (liftT (lit 3) X zero) (S (pair D3 (S (pair D2 (S (pair D1 Δ))))))))
      (liftT (lit 3) e1 (lit 1)) (liftT (lit 3) e2 (lit 1)) (liftT (lit 3) A (lit 1))) := by
  have h2 := bweak2_at1 hΔ hX hD1 hD2 he1 he2 hA hd
  have h3 := bweak_at1 (by otype) (by otype) hD3 (by otype) (by otype) (by otype) h2
  orw_ [liftT_add_zero (litTy 1) (litTy 2) hX, add_lit 1 2,
    lift3_at1_eq he1, lift3_at1_eq he2, lift3_at1_eq hA] at h3
  exact h3

theorem lift2_natCode {Γ : List VExpr} : Thm envM Γ (liftT (lit 2) natCode zero =ₒ natCode) :=
  liftT_natCode (litTy 2) Obj.zeroTy
theorem lift3_natCode {Γ : List VExpr} : Thm envM Γ (liftT (lit 3) natCode zero =ₒ natCode) :=
  liftT_natCode (litTy 3) Obj.zeroTy
theorem lift2_predTyCode {Γ : List VExpr} {k : VExpr} (hk : Tm envM Γ k := by otype) :
    Thm envM Γ (liftT (lit 2) predTyCode k =ₒ predTyCode) :=
  liftT_predTyCode (litTy 2) hk
theorem lift3_predTyCode {Γ : List VExpr} {k : VExpr} (hk : Tm envM Γ k := by otype) :
    Thm envM Γ (liftT (lit 3) predTyCode k =ₒ predTyCode) :=
  liftT_predTyCode (litTy 3) hk

theorem BInhabT_bvar0 {Γ : List VExpr} {Δ P : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P) :
    Thm envM Γ (BInhabT (S (pair P Δ)) (liftT (lit 1) P zero)) := by
  unfold BInhabT
  have hd := bbvar (T := natT) (lookT_cons_zero hP hΔ)
  exact Thm.exI (by otype) (bvarETy Obj.zeroTy) (by onorm_c; exact hd)

theorem bvar_hyp0_ {Γ : List VExpr} {g A : VExpr} (hg : Tm envM Γ g) (hA : Tm envM Γ A) :
    Thm envM Γ (BInhabT (S (pair A g)) (liftT (lit 1) A zero)) :=
  BInhabT_bvar0 hg hA

theorem CtxExtRel_cons2 {Γ : List VExpr} {Δ A1 A2 : VExpr}
    (hΔ : Tm envM Γ Δ) (h1 : Tm envM Γ A1) (h2 : Tm envM Γ A2) :
    Thm envM Γ (CtxExtRel (lit 2) Δ (S (pair A2 (S (pair A1 Δ))))) := by
  have h := CtxExtRel_trans (litTy 1) (litTy 1) hΔ (by otype) (by otype) (CtxExtRel_cons h1 hΔ) (CtxExtRel_cons h2 (by otype))
  orw_ [add_lit 1 1] at h; exact h

theorem CtxExtRel_cons3 {Γ : List VExpr} {Δ A1 A2 A3 : VExpr}
    (hΔ : Tm envM Γ Δ) (h1 : Tm envM Γ A1) (h2 : Tm envM Γ A2) (h3 : Tm envM Γ A3) :
    Thm envM Γ (CtxExtRel (lit 3) Δ (S (pair A3 (S (pair A2 (S (pair A1 Δ))))))) := by
  have h := CtxExtRel_trans (litTy 2) (litTy 1) hΔ (by otype) (by otype) (CtxExtRel_cons2 hΔ h1 h2) (CtxExtRel_cons h3 (by otype))
  orw_ [add_lit 1 2] at h; exact h

theorem CtxExtRel_cons4 {Γ : List VExpr} {Δ A1 A2 A3 A4 : VExpr}
    (hΔ : Tm envM Γ Δ) (h1 : Tm envM Γ A1) (h2 : Tm envM Γ A2) (h3 : Tm envM Γ A3) (h4 : Tm envM Γ A4) :
    Thm envM Γ (CtxExtRel (lit 4) Δ (S (pair A4 (S (pair A3 (S (pair A2 (S (pair A1 Δ))))))))) := by
  have h := CtxExtRel_trans (litTy 3) (litTy 1) hΔ (by otype) (by otype) (CtxExtRel_cons3 hΔ h1 h2 h3) (CtxExtRel_cons h4 (by otype))
  orw_ [add_lit 1 3] at h; exact h

theorem CtxExtRel_cons5 {Γ : List VExpr} {Δ A1 A2 A3 A4 A5 : VExpr}
    (hΔ : Tm envM Γ Δ) (h1 : Tm envM Γ A1) (h2 : Tm envM Γ A2) (h3 : Tm envM Γ A3) (h4 : Tm envM Γ A4) (h5 : Tm envM Γ A5) :
    Thm envM Γ (CtxExtRel (lit 5) Δ (S (pair A5 (S (pair A4 (S (pair A3 (S (pair A2 (S (pair A1 Δ))))))))))) := by
  have h := CtxExtRel_trans (litTy 4) (litTy 1) hΔ (by otype) (by otype) (CtxExtRel_cons4 hΔ h1 h2 h3 h4) (CtxExtRel_cons h5 (by otype))
  orw_ [add_lit 1 4] at h; exact h

theorem krT_eq_trueIT_of_flevel_zero {Γ : List VExpr} {e st : VExpr}
    (he : Tm envM Γ e) (hst : Tm envM Γ st) (hfl : Thm envM Γ (flevelT e (stγ st) =ₒ zero)) :
    Thm envM Γ (krT e st =ₒ trueIT) :=
  krT_eq_trueI_of_flevel_zero he hst hfl

theorem liftT_numT_eq {env : Typing} [ObjEnv env] {Γ : List VExpr} (e : VExpr) (n k : Nat) :
    Thm env Γ (liftT (lit n) (numT (encExpr e)) (lit k) =ₒ numT (encExpr (e.liftN n k))) :=
  liftT_numT n k e

theorem instT_numT_eq {env : Typing} [ObjEnv env] {Γ : List VExpr} (e a : VExpr) (k : Nat) :
    Thm env Γ (instT (numT (encExpr e)) (numT (encExpr a)) (lit k) =ₒ numT (encExpr (e.inst a k))) :=
  instT_numT k e a

theorem liftT_krPiPropSmallT {Γ : List VExpr} {m kD kB k : VExpr}
    (hm : Tm envM Γ m) (hkD : Tm envM Γ kD) (hkB : Tm envM Γ kB) (hk : Tm envM Γ k) :
    Thm envM Γ (liftT m (krPiPropSmallT kD kB) k =ₒ krPiPropSmallT (liftT m kD k) (liftT m kB (S k))) :=
  liftTm_krPiPropSmallT hm hkD hkB hk

theorem liftT_krPiPropLargeT {Γ : List VExpr} {m kD rD kB k : VExpr}
    (hm : Tm envM Γ m) (hkD : Tm envM Γ kD) (hrD : Tm envM Γ rD) (hkB : Tm envM Γ kB) (hk : Tm envM Γ k) :
    Thm envM Γ (liftT m (krPiPropLargeT kD rD kB) k =ₒ krPiPropLargeT (liftT m kD k) (liftT m rD k) (liftT m kB (S k))) :=
  liftTm_krPiPropLargeT hm hkD hrD hkB hk

theorem liftT_rzPiSmallT {Γ : List VExpr} {m kD kB rB k : VExpr}
    (hm : Tm envM Γ m) (hkD : Tm envM Γ kD) (hkB : Tm envM Γ kB) (hrB : Tm envM Γ rB) (hk : Tm envM Γ k) :
    Thm envM Γ (liftT m (rzPiSmallT kD kB rB) k =ₒ rzPiSmallT (liftT m kD k) (liftT m kB (S k)) (liftT m rB (S k))) :=
  liftTm_rzPiSmallT hm hkD hkB hrB hk

theorem liftT_rzPiLargeT {Γ : List VExpr} {m kD rD kB rB k : VExpr}
    (hm : Tm envM Γ m) (hkD : Tm envM Γ kD) (hrD : Tm envM Γ rD) (hkB : Tm envM Γ kB) (hrB : Tm envM Γ rB) (hk : Tm envM Γ k) :
    Thm envM Γ (liftT m (rzPiLargeT kD rD kB rB) k =ₒ rzPiLargeT (liftT m kD k) (liftT m rD k) (liftT m kB (S k)) (liftT m rB (S k))) :=
  liftTm_rzPiLargeT hm hkD hrD hkB hrB hk

private theorem Case4BaseT_parSubT {Γ : List VExpr} {A θ sh : VExpr}
    (hA : Tm envM Γ A) (hθ : Tm envM Γ θ) (hsh : Tm envM Γ sh)
    (hb : Thm envM Γ (Case4BaseT A =ₒ zero)) :
    Thm envM Γ (Case4BaseT (parSubT θ sh A) =ₒ zero) := by
  orw_ [Case4BaseT_closed_parSubT hA hθ hsh hb]; exact hb

theorem parSubT_cons_inst0 {Γ : List VExpr} {a θ sh e : VExpr}
    (ha : Tm envM Γ a) (hθ : Tm envM Γ θ) (hsh : Tm envM Γ sh) (he : Tm envM Γ e) :
    Thm envM Γ (parSubT (S (pair a θ)) sh e =ₒ instT (parSubT (extSubT θ) (S sh) e) a zero) :=
  osymmM (instT0_parSubT_ext_zero ha hθ hsh he)

theorem parSubT_ext_liftListT {Γ : List VExpr} {m θ sh e : VExpr}
    (hm : Tm envM Γ m) (hθ : Tm envM Γ θ) (hsh : Tm envM Γ sh) (he : Tm envM Γ e) :
    Thm envM Γ (parSubT (extSubT (liftListT m zero θ)) (S (add m sh)) e =ₒ
      liftT m (parSubT (extSubT θ) (S sh) e) (lit 1)) := by
  have h1 := parSubT_liftListT hm hθ hsh (piETy Obj.zeroTy he)
  have h2 := parSubT_pi (by otype : Tm envM Γ (liftListT m zero θ)) (by otype : Tm envM Γ (add m sh)) Obj.zeroTy he
  have h3 := parSubT_pi hθ hsh Obj.zeroTy he
  have h4 : Thm envM Γ (liftT m (piE (parSubT θ sh zero) (parSubT (extSubT θ) (S sh) e)) zero =ₒ
      piE (liftT m (parSubT θ sh zero) zero) (liftT m (parSubT (extSubT θ) (S sh) e) (lit 1))) := by
    unfold piE tagT; rw [show lit 1 = S zero from rfl]; exact liftT_forallE hm (by otype) (by otype) Obj.zeroTy
  orw_ [h2, h3, h4] at h1
  have h5 : Thm envM Γ (snd (Obj.div 7 (piE (parSubT (liftListT m zero θ) (add m sh) zero) (parSubT (extSubT (liftListT m zero θ)) (S (add m sh)) e))) =ₒ
      snd (Obj.div 7 (piE (liftT m (parSubT θ sh zero) zero) (liftT m (parSubT (extSubT θ) (S sh) e) (lit 1))))) := by
    orw_ [h1]
  orw_ [snd_div7_pi (by otype) (by otype), snd_div7_pi (by otype) (by otype)] at h5
  exact h5

theorem LiftStRelAt_ext {Γ : List VExpr} {m D st st' : VExpr}
    (hm : Tm envM Γ m) (hD : Tm envM Γ D) (hst : Tm envM Γ st) (hst' : Tm envM Γ st')
    (hl : Thm envM Γ (LiftStRel m st st')) :
    Thm envM Γ (LiftStRelAt m (lit 1) (lit 1) (extSt D st) (extSt (liftT m D zero) st')) :=
  LiftStRelAt_extSt hm Obj.zeroTy Obj.zeroTy hD hst hst' (LiftStRelAt_zero_of_LiftStRel hm hst hst' hl)

theorem LiftStRel_ext2 {Γ : List VExpr} {D1 D2 st : VExpr}
    (h1 : Tm envM Γ D1) (h2 : Tm envM Γ D2) (hst : Tm envM Γ st) :
    Thm envM Γ (LiftStRel (lit 2) st (extSt D2 (extSt D1 st))) := by
  have h := LiftStRel_trans (litTy 1) (litTy 1) hst (by otype) (by otype) (LiftStRel_ext h1 hst) (LiftStRel_ext h2 (by otype))
  orw_ [add_lit 1 1] at h; exact h

theorem LiftStRel_ext3 {Γ : List VExpr} {D1 D2 D3 st : VExpr}
    (h1 : Tm envM Γ D1) (h2 : Tm envM Γ D2) (h3 : Tm envM Γ D3) (hst : Tm envM Γ st) :
    Thm envM Γ (LiftStRel (lit 3) st (extSt D3 (extSt D2 (extSt D1 st)))) := by
  have h := LiftStRel_trans (litTy 2) (litTy 1) hst (by otype) (by otype) (LiftStRel_ext2 h1 h2 hst) (LiftStRel_ext h3 (by otype))
  orw_ [add_lit 1 2] at h; exact h

theorem liftT_recCodeTT {Γ : List VExpr} {m ls k : VExpr}
    (hm : Tm envM Γ m) (hls : Tm envM Γ ls) (hk : Tm envM Γ k) :
    Thm envM Γ (liftT m (recCodeTT ls) k =ₒ recCodeTT (liftT m ls k)) := by
  have hcl : (recCode (.bvar 0)).ClosedN 1 :=
    bdefeq_closedN_nats (k := 1) (recCodeTy (env := bounded natEnv) (Γ := [nat]) (HasType.bvar .zero))
  unfold recCodeTT recCodeTmplCode
  have h1 := liftT_instT_ge hm (numTTy (encExpr (recCode (.bvar 0)))) hls Obj.zeroTy hk (zero_le hk)
  have h2 := liftT_closed_expr (recCode (.bvar 0)) 1 hcl hm (STy hk) (succ_le_succ Obj.zeroTy hk (zero_le hk))
  orw_ [h1, h2, sub_zero hk]

private theorem liftListT_liftListT_absorb_c :
    Thm envM [] (∀ₒ σ, ∀ₒ m, ∀ₒ n, liftListT m zero (liftListT n zero σ) =ₒ liftListT (add m n) zero σ) := by
  refine Thm.sind (P := ∀ₒ m, ∀ₒ n, liftListT m zero (liftListT n zero (.bvar 2)) =ₒ liftListT (add m n) zero (.bvar 2)) (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; olift_c ih; olift_c ih
  refine cases_zero_succ (n := .bvar 3) (by otype) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, liftListT_zero (by otype) Obj.zeroTy, liftListT_zero (by otype) Obj.zeroTy, liftListT_zero (by otype) Obj.zeroTy]
  · ointro_c; ointro_c hS; olift_c ih; olift_c ih
    let Γs := (fun {Γ} (_ : Thm envM Γ _) => Γ) hS
    have hσp : Thm envM Γs (.bvar 5 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by orw_ [hS, Obj.pair_fst_snd (by otype)]
    have hlt : Thm envM Γs (snd (.bvar 1) <ₒ .bvar 5) := by
      orw_ [hS]; exact Obj.lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (lt_succ_self (by otype))
    have s0 := Thm.allE ih (by otype : Tm envM Γs (snd (.bvar 1))); onorm_c at s0
    have s := Thm.allE (Thm.allE (s0.mp hlt) (by otype : Tm envM Γs (.bvar 3))) (by otype : Tm envM Γs (.bvar 2))
    onorm_c at s
    orw_ [hσp, liftListT_cons (by otype) Obj.zeroTy (by otype) (by otype),
      liftListT_cons (by otype) Obj.zeroTy (by otype) (by otype),
      liftListT_cons (by otype) Obj.zeroTy (by otype) (by otype),
      liftT_add_zero (by otype) (by otype) (by otype), s]

theorem liftListT_liftListT_absorb {Γ : List VExpr} {m n σ : VExpr}
    (hm : Tm envM Γ m) (hn : Tm envM Γ n) (hσ : Tm envM Γ σ) :
    Thm envM Γ (liftListT m zero (liftListT n zero σ) =ₒ liftListT (add m n) zero σ) := by
  have s := Thm.allE (Thm.allE (Thm.allE liftListT_liftListT_absorb_c.weak0 hσ) hm) hn
  onorm_c at s; exact s

/-! #### 2.1 Basic `BInhabT` and `HygieneT` helpers -/

theorem BInhabT_inst0 {Γ : List VExpr} {Δ A P a : VExpr}
    (hΔ : Tm envM Γ Δ) (hA : Tm envM Γ A) (hP : Tm envM Γ P) (ha : Tm envM Γ a)
    (h : Thm envM Γ (BInhabT (S (pair A Δ)) P))
    (hda : Thm envM Γ (BDeriv natT Δ a a A)) :
    Thm envM Γ (BInhabT Δ (instT P a zero)) := by
  unfold BInhabT at h ⊢
  refine Thm.exEHT (by otype) (by otype) h (fun _ hd => ?_)
  onorm_c at hd ⊢; olift_c hda; olift_c hda
  have hi := BDeriv_inst0 (by otype : Tm envM _ Δ.lift.lift) (by otype) (by otype) (by otype) (by otype) (by otype) hd hda
  exact Thm.exI (by otype) (by otype : Tm envM _ (instT (.bvar 1) a.lift.lift zero)) (by onorm_c; exact hi)

theorem BInhabT_weak_CtxExtRel {Γ : List VExpr} {m Δ Δ' P : VExpr}
    (hm : Tm envM Γ m) (hΔ : Tm envM Γ Δ) (hΔ' : Tm envM Γ Δ') (hP : Tm envM Γ P)
    (hctx : Thm envM Γ (CtxExtRel m Δ Δ'))
    (h : Thm envM Γ (BInhabT Δ P)) :
    Thm envM Γ (BInhabT Δ' (liftT m P zero)) := by
  unfold BInhabT at h ⊢
  refine Thm.exEHT (by otype) (by otype) h (fun _ hd => ?_)
  onorm_c at hd ⊢; olift_c hctx; olift_c hctx
  have hw := CtxExtRel_apply (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hctx hd
  exact Thm.exI (by otype) (by otype : Tm envM _ (liftT m.lift.lift (.bvar 1) zero)) (by onorm_c; exact hw)

theorem HygieneT_natCode {Γ : List VExpr} : Thm envM Γ (HygieneT natCode =ₒ zero) :=
  Thm.conjE1 (by otype) (by otype)
    (bdefeq_hygiene_nat Obj.zeroTy natCodeTy natCodeTy (by otype) (BDeriv_natCode_ty Obj.zeroTy) CtxHygieneT_zero)

theorem HygieneT_EvT {Γ : List VExpr} {Δ P c : VExpr}
    (hΔ : Tm envM Γ Δ) (hP : Tm envM Γ P) (hc : Tm envM Γ c)
    (hch : Thm envM Γ (CtxHygieneT Δ))
    (hdP : Thm envM Γ (BDeriv natT Δ P P predTyCode))
    (hdc : Thm envM Γ (BDeriv natT Δ c c natCode)) :
    Thm envM Γ (HygieneT (EvT P c) =ₒ zero) :=
  Thm.conjE1 (by otype) (by otype)
    (bdefeq_hygiene_nat hΔ (by otype) (by otype) (by otype) (BDeriv_EvT_defeq hΔ hP hP hc hc hdP hdc) hch)

theorem CtxNatCodeT_lift_CtxExtRel_c :
    Thm envM [] (∀ₒ ρ, ∀ₒ m, ∀ₒ Δ, ∀ₒ Δ',
      CtxExtRel m Δ Δ' →ₒ CtxNatCodeT Δ ρ →ₒ CtxNatCodeT Δ' (liftListT m zero ρ)) := by
  refine Thm.sind (P := ∀ₒ m, ∀ₒ Δ, ∀ₒ Δ',
      CtxExtRel m Δ Δ' →ₒ CtxNatCodeT Δ (.bvar 3) →ₒ CtxNatCodeT Δ' (liftListT m zero (.bvar 3))) (by otype) ?_
  unfold below; onorm_c
  ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hctx; ointro_c hnc
  olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih
  olift_c hctx
  -- ctx: 0:hnc, 1:hctx, 2:Δ', 3:Δ, 4:m, 5:ih, 6:ρ
  refine cases_zero_succ (n := .bvar 6) (by otype) (by otype) ?_ ?_
  · ointro_c hz; orw_ [hz, liftListT_zero (by otype) Obj.zeroTy]; exact CtxNatCodeT_zero (by otype)
  · ointro_c; ointro_c hS; olift_c ih; olift_c ih; olift_c hctx; olift_c hctx; olift_c hnc; olift_c hnc
    let Γs := (fun {Γ} (_ : Thm envM Γ _) => Γ) hS
    have hρeq : Thm envM Γs (.bvar 8 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by orw_ [hS, Obj.pair_fst_snd (by otype)]
    orw_ [hρeq] at hnc; orw_ [hρeq]
    have hhd := CtxNatCodeT_head hnc
    have htl := CtxNatCodeT_tail hnc
    have hw := CtxExtRel_apply (by otype) (by otype) (by otype) (by otype) (by otype) natCodeTy hctx hhd
    have hnatL : Thm envM Γs (liftT (.bvar 6) natCode zero =ₒ natCode) := by
      unfold natCode; exact liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (by otype) Obj.zeroTy (le_refl Obj.zeroTy)
    have hw' := bcongr_ty hnatL hw
    have hlt : Thm envM Γs (snd (.bvar 1) <ₒ .bvar 8) := by
      orw_ [hS]; exact Obj.lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (lt_succ_self (by otype))
    have s0 := Thm.allE ih (by otype : Tm envM Γs (snd (.bvar 1))); onorm_c at s0
    have s := Thm.allE (Thm.allE (Thm.allE (s0.mp hlt) (by otype : Tm envM Γs (.bvar 6)))
      (by otype : Tm envM Γs (.bvar 5))) (by otype : Tm envM Γs (.bvar 4))
    onorm_c at s
    have htl' := (s.mp hctx).mp htl
    orw_ [liftListT_cons (by otype) Obj.zeroTy (by otype) (by otype)]
    exact CtxNatCodeT_cons (by otype) (by otype) (by otype) hw' htl'

theorem CtxNatCodeT_lift_CtxExtRel {Γ : List VExpr} {m Δ Δ' ρ : VExpr}
    (hm : Tm envM Γ m) (hΔ : Tm envM Γ Δ) (hΔ' : Tm envM Γ Δ') (hρ : Tm envM Γ ρ)
    (hctx : Thm envM Γ (CtxExtRel m Δ Δ'))
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (CtxNatCodeT Δ' (liftListT m zero ρ)) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE CtxNatCodeT_lift_CtxExtRel_c.weak0 hρ) hm) hΔ) hΔ'
  onorm_c at s; exact (s.mp hctx).mp hnc

theorem CtxNatCodeT_weak_CtxExtRel {Γ : List VExpr} {m Δ Δ' ρ : VExpr}
    (hm : Tm envM Γ m) (hΔ : Tm envM Γ Δ) (hΔ' : Tm envM Γ Δ') (hρ : Tm envM Γ ρ)
    (hctx : Thm envM Γ (CtxExtRel m Δ Δ'))
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (CtxNatCodeT Δ' (liftListT m zero ρ)) :=
  CtxNatCodeT_lift_CtxExtRel hm hΔ hΔ' hρ hctx hnc

theorem CtxNatCodeT_weak2 {Γ : List VExpr} {Δ A1 A2 ρ : VExpr}
    (hΔ : Tm envM Γ Δ) (h1 : Tm envM Γ A1) (h2 : Tm envM Γ A2) (hρ : Tm envM Γ ρ)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (CtxNatCodeT (S (pair A2 (S (pair A1 Δ)))) (liftListT (lit 2) zero ρ)) :=
  CtxNatCodeT_lift_CtxExtRel (litTy 2) hΔ (by otype) hρ (CtxExtRel_cons2 hΔ h1 h2) hnc

theorem CtxNatCodeT_weak3 {Γ : List VExpr} {Δ A1 A2 A3 ρ : VExpr}
    (hΔ : Tm envM Γ Δ) (h1 : Tm envM Γ A1) (h2 : Tm envM Γ A2) (h3 : Tm envM Γ A3) (hρ : Tm envM Γ ρ)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ)) :
    Thm envM Γ (CtxNatCodeT (S (pair A3 (S (pair A2 (S (pair A1 Δ)))))) (liftListT (lit 3) zero ρ)) :=
  CtxNatCodeT_lift_CtxExtRel (litTy 3) hΔ (by otype) hρ (CtxExtRel_cons3 hΔ h1 h2 h3) hnc

theorem lenListT_liftListT_eq {Γ : List VExpr} {n k σ : VExpr}
    (hn : Tm envM Γ n) (hk : Tm envM Γ k) (hσ : Tm envM Γ σ) :
    Thm envM Γ (lenListT (liftListT n k σ) =ₒ lenListT σ) :=
  lenListT_liftListT hn hk hσ

private theorem lookT_lt_lenListT_c :
    Thm envM [] (∀ₒ g, ∀ₒ i, ∀ₒ A, lookT g i =ₒ S A →ₒ i <ₒ lenListT g) := by
  refine Thm.sind (P := ∀ₒ i, ∀ₒ A, lookT (.bvar 2) i =ₒ S A →ₒ i <ₒ lenListT (.bvar 2)) (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c hlk; olift_c ih; olift_c ih; olift_c ih
  refine cases_zero_succ (n := .bvar 4) (by otype) (by otype) ?_ ?_
  · ointro_c hz; olift_c hlk; orw_ [hz, lookT_zero (by otype)] at hlk
    exact Thm.exfalso ((zero_ne_succ (by otype)).mp hlk) (by otype)
  · ointro_c; ointro_c hS; olift_c ih; olift_c ih; olift_c hlk; olift_c hlk
    let Γs0 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hS
    have hgp : Thm envM Γs0 (.bvar 6 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by orw_ [hS, Obj.pair_fst_snd (by otype)]
    orw_ [hgp] at hlk; orw_ [hgp]; orw_ [lenListT_cons (by otype) (by otype)]
    refine cases_zero_succ (n := .bvar 4) (by otype) (by otype) ?_ ?_
    · ointro_c hiz; orw_ [hiz]; exact zero_lt_succ (by otype)
    · ointro_c; ointro_c hiS; olift_c ih; olift_c ih; olift_c hS; olift_c hS; olift_c hlk; olift_c hlk
      orw_ [hiS, lookT_cons_succ (by otype) (by otype) (by otype)] at hlk
      refine cases_zero_succ (n := lookT (snd (.bvar 3)) (.bvar 1)) (by otype) (by otype)
        (by ointro_c hz; olift_c hlk; orw_ [hz, ifzT_zero] at hlk; exact Thm.exfalso ((zero_ne_succ (by otype)).mp hlk) (by otype)) ?_
      ointro_c; ointro_c hS0; olift_c ih; olift_c ih; olift_c hS; olift_c hS; olift_c hiS; olift_c hiS
      let Γs := (fun {Γ} (_ : Thm envM Γ _) => Γ) hS0
      have hlt : Thm envM Γs (snd (.bvar 5) <ₒ .bvar 10) := by
        orw_ [hS]; exact Obj.lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (lt_succ_self (by otype))
      have s0 := Thm.allE ih (by otype : Tm envM Γs (snd (.bvar 5))); onorm_c at s0
      have s := Thm.allE (Thm.allE (s0.mp hlt) (by otype : Tm envM Γs (.bvar 3))) (by otype : Tm envM Γs (.bvar 1))
      onorm_c at s
      orw_ [hiS]; exact succ_le_succ (STy (by otype)) (by otype) (s.mp hS0)

theorem lookT_lt_lenListT {Γ : List VExpr} {g i A : VExpr}
    (hg : Tm envM Γ g) (hi : Tm envM Γ i) (hA : Tm envM Γ A)
    (hlk : Thm envM Γ (lookT g i =ₒ S A)) :
    Thm envM Γ (i <ₒ lenListT g) := by
  have s := Thm.allE (Thm.allE (Thm.allE lookT_lt_lenListT_c.weak0 hg) hi) hA
  onorm_c at s; exact s.mp hlk

private theorem nthExprT_indep_d_c :
    Thm envM [] (∀ₒ σ, ∀ₒ i, ∀ₒ d1, ∀ₒ d2, i <ₒ lenListT σ →ₒ nthExprT i σ d1 =ₒ nthExprT i σ d2) := by
  refine Thm.sind (P := ∀ₒ i, ∀ₒ d1, ∀ₒ d2, i <ₒ lenListT (.bvar 3) →ₒ nthExprT i (.bvar 3) d1 =ₒ nthExprT i (.bvar 3) d2) (by otype) ?_
  unfold below; onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c hlt
  olift_c ih; olift_c ih; olift_c ih; olift_c ih
  refine cases_zero_succ (n := .bvar 5) (by otype) (by otype) ?_ ?_
  · ointro_c hz; olift_c hlt; orw_ [hz, lenListT_zero] at hlt
    exact Thm.exfalso (not_lt_zero (by otype) hlt) (by otype)
  · ointro_c; ointro_c hS; olift_c ih; olift_c ih; olift_c hlt; olift_c hlt
    let Γs0 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hS
    have hσp : Thm envM Γs0 (.bvar 7 =ₒ S (pair (fst (.bvar 1)) (snd (.bvar 1)))) := by orw_ [hS, Obj.pair_fst_snd (by otype)]
    orw_ [hσp] at hlt; orw_ [hσp]; orw_ [lenListT_cons (by otype) (by otype)] at hlt
    refine cases_zero_succ (n := .bvar 5) (by otype) (by otype) ?_ ?_
    · ointro_c hiz; orw_ [hiz, nthExprT_zero_cons (by otype) (by otype) (by otype), nthExprT_zero_cons (by otype) (by otype) (by otype)]
    · ointro_c; ointro_c hiS; olift_c ih; olift_c ih; olift_c hS; olift_c hS; olift_c hlt; olift_c hlt
      orw_ [hiS] at hlt
      have hlt' := le_of_succ_le_succ (by otype) (by otype) hlt
      let Γs := (fun {Γ} (_ : Thm envM Γ _) => Γ) hiS
      have hσlt : Thm envM Γs (snd (.bvar 3) <ₒ .bvar 9) := by
        orw_ [hS]; exact Obj.lt_of_le_of_lt (by otype) (by otype) (by otype) (Obj.snd_le (by otype)) (lt_succ_self (by otype))
      have s0 := Thm.allE ih (by otype : Tm envM Γs (snd (.bvar 3))); onorm_c at s0
      have s := Thm.allE (Thm.allE (Thm.allE (s0.mp hσlt) (by otype : Tm envM Γs (.bvar 1)))
        (by otype : Tm envM Γs (.bvar 6))) (by otype : Tm envM Γs (.bvar 5))
      onorm_c at s
      orw_ [hiS, nthExprT_succ_cons (by otype) (by otype) (by otype) (by otype),
        nthExprT_succ_cons (by otype) (by otype) (by otype) (by otype), s.mp hlt']

theorem nthExprT_liftListT_zero_lt {Γ : List VExpr} {i n ρ : VExpr}
    (hi : Tm envM Γ i) (hn : Tm envM Γ n) (hρ : Tm envM Γ ρ)
    (hlt : Thm envM Γ (i <ₒ lenListT ρ)) :
    Thm envM Γ (nthExprT i (liftListT n zero ρ) zero =ₒ liftT n (nthExprT i ρ zero) zero) := by
  have hltL : Thm envM Γ (i <ₒ lenListT (liftListT n zero ρ)) := by
    orw_ [lenListT_liftListT_eq hn Obj.zeroTy hρ]; exact hlt
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE nthExprT_indep_d_c.weak0 (by otype : Tm envM Γ (liftListT n zero ρ))) hi)
    Obj.zeroTy) (by otype : Tm envM Γ (liftT n zero zero))
  onorm_c at s
  orw_ [s.mp hltL, nthExprT_liftListT hi hρ hn Obj.zeroTy Obj.zeroTy]

theorem BDeriv_nthExprT_natCode {Γ : List VExpr} {Δ ρ i : VExpr}
    (_hΔ : Tm envM Γ Δ) (_hρ : Tm envM Γ ρ) (hi : Tm envM Γ i)
    (hnc : Thm envM Γ (CtxNatCodeT Δ ρ))
    (hlt : Thm envM Γ (i <ₒ lenListT ρ)) :
    Thm envM Γ (BDeriv natT Δ (nthExprT i ρ zero) (nthExprT i ρ zero) natCode) := by
  unfold CtxNatCodeT at hnc
  have s := Thm.allE hnc hi; onorm_c at s; exact s.mp hlt

/-! #### 2.2 Uniform Small Argument Translation (`argT`) -/

/-- Target argument term for a small-domain application: `trueIT` when `flevel D = 1`, `krT a st` when `flevel D ≥ 2`. -/
def argT (D a st : VExpr) : VExpr :=
  ifzT (sub (flevelT D (stγ st)) (lit 1)) trueIT (krT a st)

@[obj_simp] theorem argT_liftN {D a st : VExpr} {m k : Nat} :
    (argT D a st).liftN m k = argT (D.liftN m k) (a.liftN m k) (st.liftN m k) := by
  simp only [argT, obj_simp]

@[obj_simp] theorem argT_inst {D a st x : VExpr} {k : Nat} :
    (argT D a st).inst x k = argT (D.inst x k) (a.inst x k) (st.inst x k) := by
  simp only [argT, obj_simp]

theorem argTTy {env : Typing} [ObjEnv env] {Γ : List VExpr} {D a st : VExpr}
    (hD : Tm env Γ D) (ha : Tm env Γ a) (hst : Tm env Γ st) : Tm env Γ (argT D a st) := by
  unfold argT; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine argTTy ?_ ?_ ?_) <;> otype))

theorem argT_fl1 {Γ : List VExpr} {D a st : VExpr}
    (hD : Tm envM Γ D) (ha : Tm envM Γ a) (hst : Tm envM Γ st)
    (hfl : Thm envM Γ (flevelT D (stγ st) =ₒ lit 1)) :
    Thm envM Γ (argT D a st =ₒ trueIT) := by
  unfold argT; orw_ [hfl, lit_sub 1 1, ifzT_zero]

theorem argT_fl2 {Γ : List VExpr} {D a st : VExpr}
    (hD : Tm envM Γ D) (ha : Tm envM Γ a) (hst : Tm envM Γ st)
    (hfl : Thm envM Γ (flevelT D (stγ st) =ₒ lit 2)) :
    Thm envM Γ (argT D a st =ₒ krT a st) := by
  unfold argT; orw_ [hfl, lit_sub 2 1]; rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]

theorem LiftStRel_argT {Γ : List VExpr} {m D a st st' : VExpr}
    (hm : Tm envM Γ m) (hD : Tm envM Γ D) (ha : Tm envM Γ a) (hst : Tm envM Γ st) (hst' : Tm envM Γ st')
    (hlst : Thm envM Γ (LiftStRel m st st')) :
    Thm envM Γ (argT (liftT m D zero) (liftT m a zero) st' =ₒ liftT m (argT D a st) zero) := by
  unfold argT
  orw_ [LiftStRel_flevel hm hst hst' hD hlst, LiftStRel_kr hm hst hst' ha hlst]
  refine cases_zero_succ (by otype : Tm envM Γ (sub (flevelT D (stγ st)) (lit 1))) (by otype)
    (by ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero]; unfold trueIT; orw_ [liftT_closed_expr trueI 0 closed_trueI (by otype) Obj.zeroTy (le_refl Obj.zeroTy)])
    (by ointro_c; ointro_c hS; orw_ [hS, ifzT_succ, ifzT_succ])

/-! #### 2.3 Prefix Context/State Extensions (`StepLiftRel`, `PrefixLiftRel`) -/

/-- Single prefix extension step: push an arbitrary target binding `X` onto `Δ1` and extend `st1` via `extSt D`. -/
def StepLiftRel (Δ1 Δ2 st1 st2 : VExpr) : VExpr :=
  ∃ₒ X, ∃ₒ D, Δ2.lift.lift =ₒ S (pair X Δ1.lift.lift) ∧ₒ st2.lift.lift =ₒ extSt D st1.lift.lift

@[obj_simp] theorem StepLiftRel_liftN {Δ1 Δ2 st1 st2 : VExpr} {m k : Nat} :
    (StepLiftRel Δ1 Δ2 st1 st2).liftN m k =
      StepLiftRel (Δ1.liftN m k) (Δ2.liftN m k) (st1.liftN m k) (st2.liftN m k) := by
  simp only [StepLiftRel, obj_simp, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] theorem StepLiftRel_inst {Δ1 Δ2 st1 st2 x : VExpr} {k : Nat} :
    (StepLiftRel Δ1 Δ2 st1 st2).inst x k =
      StepLiftRel (Δ1.inst x k) (Δ2.inst x k) (st1.inst x k) (st2.inst x k) := by
  simp only [StepLiftRel, obj_simp, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

theorem StepLiftRelTy {env : Typing} [ObjEnv env] {Γ : List VExpr} {Δ1 Δ2 st1 st2 : VExpr}
    (h1 : Tm env Γ Δ1) (h2 : Tm env Γ Δ2) (hs1 : Tm env Γ st1) (hs2 : Tm env Γ st2) :
    env.HasType Γ (StepLiftRel Δ1 Δ2 st1 st2) (.sort .zero) := by
  unfold StepLiftRel; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine StepLiftRelTy ?_ ?_ ?_ ?_) <;> otype))

theorem StepLiftRel_intro {Γ : List VExpr} {Δ X D st : VExpr}
    (hΔ : Tm envM Γ Δ) (hX : Tm envM Γ X) (hD : Tm envM Γ D) (hst : Tm envM Γ st) :
    Thm envM Γ (StepLiftRel Δ (S (pair X Δ)) st (extSt D st)) := by
  unfold StepLiftRel
  refine Thm.exI (by otype) hX (by onorm_c; refine Thm.exI (by otype) hD (by onorm_c; exact Thm.conjI (by otype) (by otype) (Thm.refl (by otype)) (Thm.refl (by otype))))

noncomputable def prefixLiftBody : VExpr :=
  -- ctx: 0:stP=(pair st st'), 1:ctxP=(pair Δ Δ'), 2:m, 3:f
  let m := VExpr.bvar 2
  let Δ := fst (VExpr.bvar 1); let Δ' := snd (VExpr.bvar 1)
  let st := fst (VExpr.bvar 0); let st' := snd (VExpr.bvar 0)
  Obj.conj
    (Obj.imp (m =ₒ zero) (Obj.conj (Δ' =ₒ Δ) (st' =ₒ st)))
    (∀ₒ m', Obj.imp (m.lift =ₒ S m')
      (∃ₒ Δ1, ∃ₒ st1,
        Obj.conj
          (.app (.app (.app (.bvar 6) (.bvar 2)) (pair (fst (.bvar 4)) (.bvar 1))) (pair (fst (.bvar 3)) (.bvar 0)))
          (StepLiftRel (.bvar 1) (snd (.bvar 4)) (.bvar 0) (snd (.bvar 3)))))

noncomputable def prefixLiftStep : VExpr :=
  .lam rel3Ty (.lam nat (.lam nat (.lam nat prefixLiftBody)))

/-- `m`-step prefix context/state lift relation (`Δ'` pushes `m` binders onto `Δ`, `st'` applies `m` `extSt` steps to `st`). -/
noncomputable def PrefixLiftRel (m Δ Δ' st st' : VExpr) : VExpr :=
  srecProp prefixLiftStep m (pair Δ Δ') (pair st st')

private theorem inert_prefixLiftStep : Inert prefixLiftStep :=
  inert_of_lift1_eq (by
    simp only [prefixLiftStep, prefixLiftBody, VExpr.liftN, VExpr.lift, inert_rel3Ty.liftN, nat_liftN,
      imp_liftN, conj_liftN, all_liftN_nr, ex_liftN, EqN_liftN, zero_liftN, S_liftN_nr,
      Obj.pair, fst, snd, StepLiftRel_liftN, app2_liftN, fn_liftN,
      liftVar, Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false])

@[obj_simp] theorem PrefixLiftRel_liftN {m Δ Δ' st st' : VExpr} {n k : Nat} :
    (PrefixLiftRel m Δ Δ' st st').liftN n k =
      PrefixLiftRel (m.liftN n k) (Δ.liftN n k) (Δ'.liftN n k) (st.liftN n k) (st'.liftN n k) := by
  simp only [PrefixLiftRel, srecProp_liftN inert_prefixLiftStep, pair_liftN_nr]

@[obj_simp] theorem PrefixLiftRel_inst {m Δ Δ' st st' x : VExpr} {k : Nat} :
    (PrefixLiftRel m Δ Δ' st st').inst x k =
      PrefixLiftRel (m.inst x k) (Δ.inst x k) (Δ'.inst x k) (st.inst x k) (st'.inst x k) := by
  simp only [PrefixLiftRel, srecProp_inst inert_prefixLiftStep, pair_inst_nr]

private theorem prefixLiftBody_ty {Γ : List VExpr} :
    envM.HasType (nat :: nat :: nat :: rel3Ty :: Γ) prefixLiftBody (.sort .zero) := by
  unfold prefixLiftBody
  have hf : envM.HasType (nat :: nat :: nat :: nat :: nat :: nat :: rel3Ty :: Γ) (.bvar 6) rel3Ty := by
    simpa only [inert_rel3Ty.liftN] using HasType.bvar (Γ := nat :: nat :: nat :: nat :: nat :: nat :: rel3Ty :: Γ)
      (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
  have hrc : ∀ {a b c : VExpr}, Tm envM (nat :: nat :: nat :: nat :: nat :: nat :: rel3Ty :: Γ) a →
      Tm envM (nat :: nat :: nat :: nat :: nat :: nat :: rel3Ty :: Γ) b →
      Tm envM (nat :: nat :: nat :: nat :: nat :: nat :: rel3Ty :: Γ) c →
      envM.HasType (nat :: nat :: nat :: nat :: nat :: nat :: rel3Ty :: Γ) (.app (.app (.app (.bvar 6) a) b) c) (.sort .zero) :=
    fun ha hb hc => .app' (.app' (.app' hf ha rfl) hb rfl) hc rfl
  refine conjTy (impTy (by otype) (conjTy (by otype) (by otype)))
    (allTy (impTy (by otype) (exTy (exTy (conjTy
      (hrc (by otype) (by otype) (by otype))
      (by otype))))))

private theorem prefixLiftStep_ty : envM.HasType [] prefixLiftStep (.forallE rel3Ty rel3Ty) :=
  .lam rel3Ty_ty (.lam Obj.natT (.lam Obj.natT (.lam Obj.natT prefixLiftBody_ty)))

theorem PrefixLiftRelTy {Γ : List VExpr} {m Δ Δ' st st' : VExpr}
    (hm : Tm envM Γ m) (hΔ : Tm envM Γ Δ) (hΔ' : Tm envM Γ Δ') (hst : Tm envM Γ st) (hst' : Tm envM Γ st') :
    envM.HasType Γ (PrefixLiftRel m Δ Δ' st st') (.sort .zero) :=
  srecProp_ty prefixLiftStep_ty hm (pairTy hΔ hΔ') (pairTy hst hst')

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine PrefixLiftRelTy ?_ ?_ ?_ ?_ ?_) <;> otype))

private theorem prefixLiftBody_inst_red {f m p1 p2 : VExpr} :
    (((prefixLiftBody.inst f 3).inst m 2).inst p1 1).inst p2 0 =
      Obj.conj
        (Obj.imp (m =ₒ zero) (Obj.conj (snd p1 =ₒ fst p1) (snd p2 =ₒ fst p2)))
        (∀ₒ m', Obj.imp (m.lift =ₒ S m')
          (∃ₒ Δ1, ∃ₒ st1,
            Obj.conj
              (.app (.app (.app f.lift.lift.lift (.bvar 2)) (pair (fst p1.lift.lift.lift) (.bvar 1))) (pair (fst p2.lift.lift.lift) (.bvar 0)))
              (StepLiftRel (.bvar 1) (snd p1.lift.lift.lift) (.bvar 0) (snd p2.lift.lift.lift)))) := by
  simp only [prefixLiftBody, imp_inst, conj_inst, all_inst_nr, ex_inst, EqN_inst, zero_inst, S_inst_nr,
    pair_inst_nr, fst_inst', snd_inst', StepLiftRel_inst, VExpr_lift_nr, VExpr.liftN_zero,
    VExpr.liftN_liftN, inst_lift_succ,
    VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false,
    inst_lift,
    inst_liftN_2_1, inst_liftN_3_2, inst_liftN_4_3, inst_liftN_5_4, inst_liftN_6_5]

private theorem beta_prefixLift {Γ : List VExpr} {f m p1 p2 : VExpr}
    (hf : envM.HasType Γ f rel3Ty) (hm : Tm envM Γ m) (hp1 : Tm envM Γ p1) (hp2 : Tm envM Γ p2) :
    Thm envM Γ (.app (.app (.app (.app prefixLiftStep f) m) p1) p2 ↔ₒ
      ((((prefixLiftBody.inst f 3).inst m 2).inst p1 1).inst p2 0)) := by
  have hb := prefixLiftBody_ty (Γ := Γ)
  have h1 := IsDefEq.beta (.lam Obj.natT (.lam Obj.natT (.lam Obj.natT hb))) hf
  simp only [VExpr.inst, nat_inst] at h1
  have hb1 : envM.HasType (nat :: nat :: nat :: Γ) (prefixLiftBody.inst f 3) (.sort .zero) := by
    have := HasType.instN (.succ (.succ (.succ .zero))) hb hf
    simpa only [VExpr.inst, nat_inst] using this
  have h2 := (IsDefEq.appDF h1 hm).trans (IsDefEq.beta (.lam Obj.natT (.lam Obj.natT hb1)) hm)
  simp only [VExpr.inst, nat_inst] at h2
  have hb2 : envM.HasType (nat :: nat :: Γ) ((prefixLiftBody.inst f 3).inst m 2) (.sort .zero) := by
    have := HasType.instN (.succ (.succ .zero)) hb1 hm
    simpa only [VExpr.inst, nat_inst] using this
  have h3 := (IsDefEq.appDF h2 hp1).trans (IsDefEq.beta (.lam Obj.natT hb2) hp1)
  simp only [VExpr.inst, nat_inst] at h3
  have hb3 : envM.HasType (nat :: Γ) (((prefixLiftBody.inst f 3).inst m 2).inst p1 1) (.sort .zero) := by
    have := HasType.instN (.succ .zero) hb2 hp1
    simpa only [VExpr.inst, nat_inst] using this
  have h4 := (IsDefEq.appDF h3 hp2).trans (IsDefEq.beta hb3 hp2)
  have hty1 : envM.HasType Γ (.app (.app (.app (.app prefixLiftStep f) m) p1) p2) (.sort .zero) := by
    have a0 := HasType.app (.lam rel3Ty_ty (.lam Obj.natT (.lam Obj.natT (.lam Obj.natT hb)))) hf
    simp only [VExpr.inst, nat_inst] at a0
    have a1 := HasType.app a0 hm; simp only [VExpr.inst, nat_inst] at a1
    have a2 := HasType.app a1 hp1; simp only [VExpr.inst, nat_inst] at a2
    exact HasType.app a2 hp2
  have hty2 : envM.HasType Γ ((((prefixLiftBody.inst f 3).inst m 2).inst p1 1).inst p2 0) (.sort .zero) :=
    HasType.instN .zero hb3 hp2
  exact Thm.iffI hty1 hty2
    (Thm.introH hty1 fun hh => by obtain ⟨t, ht⟩ := hh; exact ⟨t, .defeqDF h4.weak ht⟩)
    (Thm.introH hty2 fun hh => by obtain ⟨t, ht⟩ := hh; exact ⟨t, .defeqDF h4.symm.weak ht⟩)

private theorem srecPropLam_liftN {step : VExpr} (hI : Inert step) (m k : Nat) :
    (srecPropLam step).liftN m k = srecPropLam step := by
  have h2 : 2 < k + 1 + 1 + 1 := by omega
  simp only [srecPropLam, VExpr.liftN, nat_liftN, srecProp_liftN hI, liftVar, Nat.zero_lt_succ,
    Nat.succ_lt_succ, h2, ite_true]

theorem PrefixLiftRel_unfold {Γ : List VExpr} {m Δ Δ' st st' : VExpr}
    (hm : Tm envM Γ m) (hΔ : Tm envM Γ Δ) (hΔ' : Tm envM Γ Δ') (hst : Tm envM Γ st) (hst' : Tm envM Γ st') :
    Thm envM Γ (PrefixLiftRel m Δ Δ' st st' ↔ₒ
      ((m =ₒ zero →ₒ Δ' =ₒ Δ ∧ₒ st' =ₒ st) ∧ₒ
       (∀ₒ m', m.lift =ₒ S m' →ₒ
         ∃ₒ Δ1, ∃ₒ st1,
           PrefixLiftRel m' Δ.lift.lift.lift Δ1 st.lift.lift.lift st1 ∧ₒ
           StepLiftRel Δ1 Δ'.lift.lift.lift st1 st'.lift.lift.lift))) := by
  have hrc : ∀ {Γ'' : List VExpr} {fn a b c : VExpr},
      envM.HasType Γ'' fn rel3Ty → Tm envM Γ'' a → Tm envM Γ'' b → Tm envM Γ'' c →
      envM.HasType Γ'' (.app (.app (.app fn a) b) c) (.sort .zero) :=
    fun hfn ha hb hc => .app' (.app' (.app' hfn ha rfl) hb rfl) hc rfl
  have hweak_rel : ∀ {Γ'' : List VExpr} {fn A : VExpr},
      envM.HasType Γ'' fn rel3Ty → envM.HasType (A :: Γ'') fn.lift rel3Ty :=
    fun hfn => by simpa only [VExpr.lift, inert_rel3Ty.liftN] using hfn.weak
  have hstep_app_ty : ∀ {Γ'' : List VExpr} {fn m' p1' p2' : VExpr},
      envM.HasType Γ'' fn rel3Ty → Tm envM Γ'' m' → Tm envM Γ'' p1' → Tm envM Γ'' p2' →
      envM.HasType Γ'' (.app (.app (.app (.app prefixLiftStep fn) m') p1') p2') (.sort .zero) := by
    intro Γ'' fn m' p1' p2' hfn hm' hp1' hp2'
    have a0 := HasType.app (.lam rel3Ty_ty (.lam Obj.natT (.lam Obj.natT (.lam Obj.natT (prefixLiftBody_ty (Γ := Γ'')))))) hfn
    simp only [VExpr.inst, nat_inst] at a0
    have a1 := HasType.app a0 hm'; simp only [VExpr.inst, nat_inst] at a1
    have a2 := HasType.app a1 hp1'; simp only [VExpr.inst, nat_inst] at a2
    exact HasType.app a2 hp2'
  have hbody_ty : ∀ {Γ'' : List VExpr} {fn m' p1' p2' : VExpr},
      envM.HasType Γ'' fn rel3Ty → Tm envM Γ'' m' → Tm envM Γ'' p1' → Tm envM Γ'' p2' →
      envM.HasType Γ'' (Obj.conj (Obj.imp (m' =ₒ zero) (Obj.conj (snd p1' =ₒ fst p1') (snd p2' =ₒ fst p2')))
        (∀ₒ k', Obj.imp (m'.lift =ₒ S k') (∃ₒ Δ1, ∃ₒ st1,
          Obj.conj (.app (.app (.app fn.lift.lift.lift (.bvar 2)) (pair (fst p1'.lift.lift.lift) (.bvar 1))) (pair (fst p2'.lift.lift.lift) (.bvar 0)))
            (StepLiftRel (.bvar 1) (snd p1'.lift.lift.lift) (.bvar 0) (snd p2'.lift.lift.lift))))) (.sort .zero) := by
    intro Γ'' fn m' p1' p2' hfn hm' hp1' hp2'
    exact conjTy (impTy (EqNTy hm' Obj.zeroTy) (conjTy (EqNTy (by otype) (by otype)) (EqNTy (by otype) (by otype))))
      (allTy (impTy (by otype) (exTy (exTy (conjTy
        (hrc (hweak_rel (hweak_rel (hweak_rel hfn))) (by otype) (by otype) (by otype)) (by otype))))))
  have htail_ty : ∀ {Γ'' : List VExpr} {fn m' p1' p2' : VExpr},
      envM.HasType Γ'' fn rel3Ty → Tm envM Γ'' m' → Tm envM Γ'' p1' → Tm envM Γ'' p2' →
      envM.HasType Γ'' (∀ₒ k', Obj.imp (m'.lift =ₒ S k') (∃ₒ Δ1, ∃ₒ st1,
          Obj.conj (.app (.app (.app fn.lift.lift.lift (.bvar 2)) (pair (fst p1'.lift.lift.lift) (.bvar 1))) (pair (fst p2'.lift.lift.lift) (.bvar 0)))
            (StepLiftRel (.bvar 1) (snd p1'.lift.lift.lift) (.bvar 0) (snd p2'.lift.lift.lift)))) (.sort .zero) := by
    intro Γ'' fn m' p1' p2' hfn hm' hp1' hp2'
    exact allTy (impTy (by otype) (exTy (exTy (conjTy
      (hrc (hweak_rel (hweak_rel (hweak_rel hfn))) (by otype) (by otype) (by otype)) (by otype)))))
  have hext : ∀ {Γ' : List VExpr} {f g m p1 p2 : VExpr},
      envM.HasType Γ' f rel3Ty → envM.HasType Γ' g rel3Ty → Tm envM Γ' m → Tm envM Γ' p1 → Tm envM Γ' p2 →
      Thm envM Γ' (∀ₒ e', e' <ₒ m.lift →ₒ ∀ₒ a', ∀ₒ b',
        .app (.app (.app f.lift.lift.lift e') a') b' ↔ₒ .app (.app (.app g.lift.lift.lift e') a') b') →
      Thm envM Γ' (.app (.app (.app (.app prefixLiftStep f) m) p1) p2 ↔ₒ .app (.app (.app (.app prefixLiftStep g) m) p1) p2) := by
    intro Γ' f g m p1 p2 hf hg hm hp1 hp2 hagree
    have bf := beta_prefixLift hf hm hp1 hp2; rw [prefixLiftBody_inst_red] at bf
    have bg := beta_prefixLift hg hm hp1 hp2; rw [prefixLiftBody_inst_red] at bg
    have hdir : ∀ {f1 f2 : VExpr}, envM.HasType Γ' f1 rel3Ty → envM.HasType Γ' f2 rel3Ty →
        Thm envM Γ' (∀ₒ e', e' <ₒ m.lift →ₒ ∀ₒ a', ∀ₒ b',
          .app (.app (.app f1.lift.lift.lift e') a') b' ↔ₒ .app (.app (.app f2.lift.lift.lift e') a') b') →
        Thm envM Γ' ((((prefixLiftBody.inst f1 3).inst m 2).inst p1 1).inst p2 0 →ₒ
                     (((prefixLiftBody.inst f2 3).inst m 2).inst p1 1).inst p2 0) := fun {f1 f2} hf1 hf2 hag => by
      rw [prefixLiftBody_inst_red, prefixLiftBody_inst_red]
      refine Thm.introH (hbody_ty hf1 hm hp1 hp2) fun h => ?_
      onorm_c at h ⊢
      let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) h
      have hf1_1 : envM.HasType Γ1 f1.lift rel3Ty := hweak_rel hf1
      have hf2_1 : envM.HasType Γ1 f2.lift rel3Ty := hweak_rel hf2
      have hm_1 : Tm envM Γ1 m.lift := weakNat hm
      have hp1_1 : Tm envM Γ1 p1.lift := weakNat hp1
      have hp2_1 : Tm envM Γ1 p2.lift := weakNat hp2
      have hp_ty1 := htail_ty hf1_1 hm_1 hp1_1 hp2_1
      have hp_ty2 := htail_ty hf2_1 hm_1 hp1_1 hp2_1
      have h1 := Thm.conjE1 (by otype) hp_ty1 h
      have h2 := Thm.conjE2 (by otype) hp_ty1 h
      dsimp only [Γ1] at h1 h2
      refine Thm.conjI (by otype) hp_ty2 h1 ?_
      ointro_c; ointro_c hS
      olift_c h2; olift_c h2; olift_c hag; olift_c hag; olift_c hag
      let Γ3 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hS
      have hf1_3 : envM.HasType Γ3 f1.lift.lift.lift rel3Ty := hweak_rel (hweak_rel hf1_1)
      have hf2_3 : envM.HasType Γ3 f2.lift.lift.lift rel3Ty := hweak_rel (hweak_rel hf2_1)
      have hp1_3 : Tm envM Γ3 p1.lift.lift.lift := weakNat (weakNat hp1_1)
      have hp2_3 : Tm envM Γ3 p2.lift.lift.lift := weakNat (weakNat hp2_1)
      have hex0 := Thm.allE h2 (HasType.bvar (.succ .zero)); onorm_c at hex0
      have hex := hex0.mp hS
      have hgoal2 : envM.HasType Γ3 (∃ₒ Δ1, ∃ₒ st1,
          Obj.conj (.app (.app (.app f2.lift.lift.lift.lift.lift (.bvar 3)) (pair (fst p1.lift.lift.lift.lift.lift) (.bvar 1))) (pair (fst p2.lift.lift.lift.lift.lift) (.bvar 0)))
            (StepLiftRel (.bvar 1) (snd p1.lift.lift.lift.lift.lift) (.bvar 0) (snd p2.lift.lift.lift.lift.lift))) (.sort .zero) :=
        exTy (exTy (conjTy
          (hrc (hweak_rel (hweak_rel hf2_3)) (HasType.bvar (.succ (.succ (.succ .zero))))
            (pairTy (fstTy' (weakNat (weakNat hp1_3))) (HasType.bvar (.succ .zero)))
            (pairTy (fstTy' (weakNat (weakNat hp2_3))) (HasType.bvar .zero)))
          (StepLiftRelTy (HasType.bvar (.succ .zero)) (sndTy' (weakNat (weakNat hp1_3)))
            (HasType.bvar .zero) (sndTy' (weakNat (weakNat hp2_3))))))
      have hP1 : envM.HasType (nat :: Γ3) (∃ₒ st1,
          Obj.conj (.app (.app (.app f1.lift.lift.lift.lift.lift (.bvar 3)) (pair (fst p1.lift.lift.lift.lift.lift) (.bvar 1))) (pair (fst p2.lift.lift.lift.lift.lift) (.bvar 0)))
            (StepLiftRel (.bvar 1) (snd p1.lift.lift.lift.lift.lift) (.bvar 0) (snd p2.lift.lift.lift.lift.lift))) (.sort .zero) :=
        exTy (conjTy
          (hrc (hweak_rel (hweak_rel hf1_3)) (HasType.bvar (.succ (.succ (.succ .zero))))
            (pairTy (fstTy' (weakNat (weakNat hp1_3))) (HasType.bvar (.succ .zero)))
            (pairTy (fstTy' (weakNat (weakNat hp2_3))) (HasType.bvar .zero)))
          (StepLiftRelTy (HasType.bvar (.succ .zero)) (sndTy' (weakNat (weakNat hp1_3)))
            (HasType.bvar .zero) (sndTy' (weakNat (weakNat hp2_3)))))
      refine Thm.exEHT hP1 hgoal2 hex (fun _ hex2 => ?_)
      onorm_c at hex2 ⊢; olift_c hS; olift_c hS; olift_c hag; olift_c hag
      let Γ5 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hex2
      have hf1_5 : envM.HasType Γ5 f1.lift.lift.lift.lift.lift rel3Ty := hweak_rel (hweak_rel hf1_3)
      have hf2_5 : envM.HasType Γ5 f2.lift.lift.lift.lift.lift rel3Ty := hweak_rel (hweak_rel hf2_3)
      have hp1_5 : Tm envM Γ5 p1.lift.lift.lift.lift.lift := weakNat (weakNat hp1_3)
      have hp2_5 : Tm envM Γ5 p2.lift.lift.lift.lift.lift := weakNat (weakNat hp2_3)
      have hP2 : envM.HasType (nat :: Γ5) (Obj.conj (.app (.app (.app f1.lift.lift.lift.lift.lift.lift (.bvar 4)) (pair (fst p1.lift.lift.lift.lift.lift.lift) (.bvar 2))) (pair (fst p2.lift.lift.lift.lift.lift.lift) (.bvar 0)))
            (StepLiftRel (.bvar 2) (snd p1.lift.lift.lift.lift.lift.lift) (.bvar 0) (snd p2.lift.lift.lift.lift.lift.lift))) (.sort .zero) :=
        conjTy
          (hrc (hweak_rel hf1_5) (HasType.bvar (.succ (.succ (.succ (.succ .zero)))))
            (pairTy (fstTy' (weakNat hp1_5)) (HasType.bvar (.succ (.succ .zero))))
            (pairTy (fstTy' (weakNat hp2_5)) (HasType.bvar .zero)))
          (StepLiftRelTy (HasType.bvar (.succ (.succ .zero))) (sndTy' (weakNat hp1_5))
            (HasType.bvar .zero) (sndTy' (weakNat hp2_5)))
      have hgoal2_5 : envM.HasType Γ5 (∃ₒ Δ1, ∃ₒ st1,
          Obj.conj (.app (.app (.app f2.lift.lift.lift.lift.lift.lift.lift (.bvar 5)) (pair (fst p1.lift.lift.lift.lift.lift.lift.lift) (.bvar 1))) (pair (fst p2.lift.lift.lift.lift.lift.lift.lift) (.bvar 0)))
            (StepLiftRel (.bvar 1) (snd p1.lift.lift.lift.lift.lift.lift.lift) (.bvar 0) (snd p2.lift.lift.lift.lift.lift.lift.lift))) (.sort .zero) :=
        exTy (exTy (conjTy
          (hrc (hweak_rel (hweak_rel hf2_5)) (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))
            (pairTy (fstTy' (weakNat (weakNat hp1_5))) (HasType.bvar (.succ .zero)))
            (pairTy (fstTy' (weakNat (weakNat hp2_5))) (HasType.bvar .zero)))
          (StepLiftRelTy (HasType.bvar (.succ .zero)) (sndTy' (weakNat (weakNat hp1_5)))
            (HasType.bvar .zero) (sndTy' (weakNat (weakNat hp2_5))))))
      refine Thm.exEHT hP2 hgoal2_5 hex2 (fun _ hpair => ?_)
      onorm_c at hpair ⊢; olift_c hS; olift_c hS; olift_c hag; olift_c hag
      let Γ7 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hpair
      have hf1_7 : envM.HasType Γ7 f1.lift.lift.lift.lift.lift.lift.lift rel3Ty := hweak_rel (hweak_rel hf1_5)
      have hf2_7 : envM.HasType Γ7 f2.lift.lift.lift.lift.lift.lift.lift rel3Ty := hweak_rel (hweak_rel hf2_5)
      have hp1_7 : Tm envM Γ7 p1.lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat hp1_5)
      have hp2_7 : Tm envM Γ7 p2.lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat hp2_5)
      have ha1 := hrc hf1_7 (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))
        (pairTy (fstTy' hp1_7) (HasType.bvar (.succ (.succ (.succ .zero)))))
        (pairTy (fstTy' hp2_7) (HasType.bvar (.succ .zero)))
      have ha2 := hrc hf2_7 (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))
        (pairTy (fstTy' hp1_7) (HasType.bvar (.succ (.succ (.succ .zero)))))
        (pairTy (fstTy' hp2_7) (HasType.bvar (.succ .zero)))
      have hst_ty := StepLiftRelTy (HasType.bvar (.succ (.succ (.succ .zero)))) (sndTy' hp1_7)
        (HasType.bvar (.succ .zero)) (sndTy' hp2_7)
      have hrec := Thm.conjE1 ha1 hst_ty hpair
      have hst := Thm.conjE2 ha1 hst_ty hpair
      have hlt : Thm envM Γ7 (.bvar 5 <ₒ m.lift.lift.lift.lift.lift.lift.lift) := by
        orw_ [hS]; exact lt_succ_self (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))
      have sa0 := Thm.allE hag (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero)))))); onorm_c at sa0
      have sa := Thm.allE (sa0.mp hlt) (pairTy (fstTy' hp1_7) (HasType.bvar (.succ (.succ (.succ .zero)))))
      have sb := Thm.allE sa (pairTy (fstTy' hp2_7) (HasType.bvar (.succ .zero)))
      onorm_c at sb
      have hrec2 := (Thm.iffE1 ha1 ha2 sb).mp hrec
      have hQ1 : envM.HasType (nat :: Γ7) (∃ₒ st1,
          Obj.conj (.app (.app (.app f2.lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 7)) (pair (fst p1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 1))) (pair (fst p2.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 0)))
            (StepLiftRel (.bvar 1) (snd p1.lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 0) (snd p2.lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.sort .zero) :=
        exTy (conjTy
          (hrc (hweak_rel (hweak_rel hf2_7)) (HasType.bvar (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
            (pairTy (fstTy' (weakNat (weakNat hp1_7))) (HasType.bvar (.succ .zero)))
            (pairTy (fstTy' (weakNat (weakNat hp2_7))) (HasType.bvar .zero)))
          (StepLiftRelTy (HasType.bvar (.succ .zero)) (sndTy' (weakNat (weakNat hp1_7)))
            (HasType.bvar .zero) (sndTy' (weakNat (weakNat hp2_7)))))
      refine Thm.exI hQ1 (HasType.bvar (.succ (.succ (.succ .zero)))) ?_
      onorm_c
      have hQ2 : envM.HasType (nat :: Γ7) (Obj.conj (.app (.app (.app f2.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6)) (pair (fst p1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))) (pair (fst p2.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 0)))
            (StepLiftRel (.bvar 4) (snd p1.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 0) (snd p2.lift.lift.lift.lift.lift.lift.lift.lift))) (.sort .zero) :=
        conjTy
          (hrc (hweak_rel hf2_7) (HasType.bvar (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
            (pairTy (fstTy' (weakNat hp1_7)) (HasType.bvar (.succ (.succ (.succ (.succ .zero))))))
            (pairTy (fstTy' (weakNat hp2_7)) (HasType.bvar .zero)))
          (StepLiftRelTy (HasType.bvar (.succ (.succ (.succ (.succ .zero))))) (sndTy' (weakNat hp1_7))
            (HasType.bvar .zero) (sndTy' (weakNat hp2_7)))
      refine Thm.exI hQ2 (HasType.bvar (.succ .zero)) ?_
      onorm_c
      exact Thm.conjI ha2 hst_ty hrec2 hst
    have hag_symm : Thm envM Γ' (∀ₒ e', e' <ₒ m.lift →ₒ ∀ₒ a', ∀ₒ b',
        .app (.app (.app g.lift.lift.lift e') a') b' ↔ₒ .app (.app (.app f.lift.lift.lift e') a') b') := by
      ointro_c; ointro_c hlt; ointro_c; ointro_c
      olift_c hagree; olift_c hagree; olift_c hagree; olift_c hagree; olift_c hlt; olift_c hlt
      let Γ4 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hlt
      have s0 := Thm.allE hagree (by otype : Tm envM Γ4 (.bvar 3)); onorm_c at s0
      have s := Thm.allE (Thm.allE (s0.mp hlt) (by otype : Tm envM Γ4 (.bvar 1))) (by otype : Tm envM Γ4 (.bvar 0))
      onorm_c at s
      have hf4 : envM.HasType Γ4 (.app (.app (.app f.lift.lift.lift.lift (.bvar 3)) (.bvar 1)) (.bvar 0)) (.sort .zero) :=
        hrc (hweak_rel (hweak_rel (hweak_rel (hweak_rel hf)))) (HasType.bvar (.succ (.succ (.succ .zero)))) (HasType.bvar (.succ .zero)) (HasType.bvar .zero)
      have hg4 : envM.HasType Γ4 (.app (.app (.app g.lift.lift.lift.lift (.bvar 3)) (.bvar 1)) (.bvar 0)) (.sort .zero) :=
        hrc (hweak_rel (hweak_rel (hweak_rel (hweak_rel hg)))) (HasType.bvar (.succ (.succ (.succ .zero)))) (HasType.bvar (.succ .zero)) (HasType.bvar .zero)
      exact Thm.iffI hg4 hf4 (Thm.iffE2 hf4 hg4 s) (Thm.iffE1 hf4 hg4 s)
    have h1 := hdir hf hg hagree
    have h2 := hdir hg hf hag_symm
    rw [prefixLiftBody_inst_red, prefixLiftBody_inst_red] at h1 h2
    have hmid := Thm.iffI (hbody_ty hf hm hp1 hp2) (hbody_ty hg hm hp1 hp2) h1 h2
    exact iff_trans_m (hstep_app_ty hf hm hp1 hp2) (hbody_ty hf hm hp1 hp2) (hstep_app_ty hg hm hp1 hp2) bf
      (iff_trans_m (hbody_ty hf hm hp1 hp2) (hbody_ty hg hm hp1 hp2) (hstep_app_ty hg hm hp1 hp2) hmid
        (iff_symm_m (hstep_app_ty hg hm hp1 hp2) (hbody_ty hg hm hp1 hp2) bg))
  have hu := srecProp_unfold inert_prefixLiftStep prefixLiftStep_ty hext hm (pairTy hΔ hΔ') (pairTy hst hst')
  have b1 := beta_prefixLift (srecPropLam_ty prefixLiftStep_ty) hm (pairTy hΔ hΔ') (pairTy hst hst')
  rw [prefixLiftBody_inst_red] at b1
  have hu' := iff_trans_m (PrefixLiftRelTy hm hΔ hΔ' hst hst')
    (hstep_app_ty (srecPropLam_ty prefixLiftStep_ty) hm (pairTy hΔ hΔ') (pairTy hst hst'))
    (hbody_ty (srecPropLam_ty prefixLiftStep_ty) hm (pairTy hΔ hΔ') (pairTy hst hst')) hu b1
  have hlam : ∀ {Γ'' : List VExpr} {a d1 d2 s1 s2 : VExpr},
      Tm envM Γ'' a → Tm envM Γ'' d1 → Tm envM Γ'' d2 → Tm envM Γ'' s1 → Tm envM Γ'' s2 →
      Thm envM Γ'' (.app (.app (.app (srecPropLam prefixLiftStep) a) (pair d1 d2)) (pair s1 s2) ↔ₒ PrefixLiftRel a d1 d2 s1 s2) := by
    intro Γ'' a d1 d2 s1 s2 ha hd1 hd2 hs1 hs2
    have h1 := IsDefEq.beta (.lam Obj.natT (.lam Obj.natT (srecProp_ty prefixLiftStep_ty (HasType.bvar (.succ (.succ .zero))) (HasType.bvar (.succ .zero)) (HasType.bvar .zero)))) ha
    simp only [VExpr.inst, nat_inst, srecProp_inst inert_prefixLiftStep, instVar, Nat.lt_irrefl, Nat.lt_succ_self,
      Nat.zero_lt_succ, ite_true, ite_false] at h1
    have ha2 : Tm envM (nat :: nat :: Γ'') (a.liftN 2 0) := by
      simpa only [VExpr.lift, VExpr.liftN_liftN] using weakNat (B := nat) (weakNat (B := nat) ha)
    have h2 := (IsDefEq.appDF h1 (pairTy hd1 hd2)).trans (IsDefEq.beta (.lam Obj.natT (srecProp_ty prefixLiftStep_ty ha2 (HasType.bvar (.succ .zero)) (HasType.bvar .zero))) (pairTy hd1 hd2))
    simp only [VExpr.inst, nat_inst, srecProp_inst inert_prefixLiftStep, instVar,
      inst_liftN_hi_eq_m a (pair d1 d2) 1 0 1 (Nat.zero_le _) (by omega),
      Nat.lt_irrefl, Nat.zero_lt_succ, ite_true, ite_false] at h2
    have h3 := (IsDefEq.appDF h2 (pairTy hs1 hs2)).trans (IsDefEq.beta (srecProp_ty prefixLiftStep_ty (weakNat ha) (weakNat (pairTy hd1 hd2)) (HasType.bvar .zero)) (pairTy hs1 hs2))
    have hinst_a : (a.liftN 1 0).inst (pair s1 s2) 0 = a := inst_lift (e1 := a) (e2 := pair s1 s2)
    have hinst_b : ((pair d1 d2).liftN (0 + 1) 0).inst (pair s1 s2) 0 = pair d1 d2 := by
      simpa only [Nat.zero_add] using inst_lift (e1 := pair d1 d2) (e2 := pair s1 s2)
    simp only [VExpr.inst, srecProp_inst inert_prefixLiftStep, instVar, hinst_a, hinst_b, Nat.lt_irrefl, ite_true, ite_false, VExpr.liftN_zero] at h3
    have htyL := hrc (srecPropLam_ty prefixLiftStep_ty) ha (pairTy hd1 hd2) (pairTy hs1 hs2)
    exact Thm.iffI htyL (PrefixLiftRelTy ha hd1 hd2 hs1 hs2)
      (Thm.introH htyL fun hh => by obtain ⟨t, ht⟩ := hh; exact ⟨t, .defeqDF h3.weak ht⟩)
      (Thm.introH (PrefixLiftRelTy ha hd1 hd2 hs1 hs2) fun hh => by obtain ⟨t, ht⟩ := hh; exact ⟨t, .defeqDF h3.symm.weak ht⟩)
  have hfold : Thm envM Γ (
      (Obj.conj (Obj.imp (m =ₒ zero) (Obj.conj (snd (pair Δ Δ') =ₒ fst (pair Δ Δ')) (snd (pair st st') =ₒ fst (pair st st'))))
        (∀ₒ k', Obj.imp (m.lift =ₒ S k') (∃ₒ Δ1, ∃ₒ st1,
          Obj.conj (.app (.app (.app (srecPropLam prefixLiftStep).lift.lift.lift (.bvar 2)) (pair (fst (pair Δ Δ').lift.lift.lift) (.bvar 1))) (pair (fst (pair st st').lift.lift.lift) (.bvar 0)))
            (StepLiftRel (.bvar 1) (snd (pair Δ Δ').lift.lift.lift) (.bvar 0) (snd (pair st st').lift.lift.lift))))) ↔ₒ
      ((m =ₒ zero →ₒ Δ' =ₒ Δ ∧ₒ st' =ₒ st) ∧ₒ
       (∀ₒ m', m.lift =ₒ S m' →ₒ
         ∃ₒ Δ1, ∃ₒ st1,
           PrefixLiftRel m' Δ.lift.lift.lift Δ1 st.lift.lift.lift st1 ∧ₒ
           StepLiftRel Δ1 Δ'.lift.lift.lift st1 st'.lift.lift.lift))) := by
    have hlam0 := srecPropLam_ty (env := envM) (Γ := Γ) prefixLiftStep_ty
    refine Thm.iffI (hbody_ty hlam0 hm (pairTy hΔ hΔ') (pairTy hst hst')) (by otype) ?_ ?_
    · refine Thm.introH (hbody_ty hlam0 hm (pairTy hΔ hΔ') (pairTy hst hst')) fun h => ?_
      onorm_c at h ⊢
      let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) h
      have hlam1 : envM.HasType Γ1 (srecPropLam prefixLiftStep).lift rel3Ty := hweak_rel hlam0
      have ht1 := htail_ty hlam1 (weakNat hm) (weakNat (pairTy hΔ hΔ')) (weakNat (pairTy hst hst'))
      have h1 := Thm.conjE1 (by otype) ht1 h
      have h2 := Thm.conjE2 (by otype) ht1 h
      dsimp only [Γ1] at h1 h2
      refine Thm.conjI (by otype) (by otype)
        (by ointro_c hz; olift_c h1; have r := h1.mp hz; orw_ [fst_pair, snd_pair, fst_pair, snd_pair] at r; exact r) ?_
      ointro_c; ointro_c hS; olift_c h2; olift_c h2
      let Γ3 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hS
      have hlam3 : envM.HasType Γ3 (srecPropLam prefixLiftStep).lift.lift.lift rel3Ty := hweak_rel (hweak_rel hlam1)
      have hΔp3 : Tm envM Γ3 (pair Δ Δ').lift.lift.lift := weakNat (weakNat (weakNat (pairTy hΔ hΔ')))
      have hstp3 : Tm envM Γ3 (pair st st').lift.lift.lift := weakNat (weakNat (weakNat (pairTy hst hst')))
      have hex0 := Thm.allE h2 (HasType.bvar (.succ .zero)); onorm_c at hex0
      have hex := hex0.mp hS
      have hP1 : envM.HasType (nat :: Γ3) (∃ₒ st1,
          Obj.conj (.app (.app (.app (srecPropLam prefixLiftStep).lift.lift.lift.lift.lift (.bvar 3)) (pair (fst (pair Δ Δ').lift.lift.lift.lift.lift) (.bvar 1))) (pair (fst (pair st st').lift.lift.lift.lift.lift) (.bvar 0)))
            (StepLiftRel (.bvar 1) (snd (pair Δ Δ').lift.lift.lift.lift.lift) (.bvar 0) (snd (pair st st').lift.lift.lift.lift.lift))) (.sort .zero) :=
        exTy (conjTy
          (hrc (hweak_rel (hweak_rel hlam3)) (HasType.bvar (.succ (.succ (.succ .zero))))
            (pairTy (fstTy' (weakNat (weakNat hΔp3))) (HasType.bvar (.succ .zero)))
            (pairTy (fstTy' (weakNat (weakNat hstp3))) (HasType.bvar .zero)))
          (StepLiftRelTy (HasType.bvar (.succ .zero)) (sndTy' (weakNat (weakNat hΔp3)))
            (HasType.bvar .zero) (sndTy' (weakNat (weakNat hstp3)))))
      refine Thm.exEHT hP1 (by otype) hex (fun _ hex2 => ?_)
      onorm_c at hex2 ⊢
      let Γ5 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hex2
      have hlam5 : envM.HasType Γ5 (srecPropLam prefixLiftStep).lift.lift.lift.lift.lift rel3Ty := hweak_rel (hweak_rel hlam3)
      have hΔp5 : Tm envM Γ5 (pair Δ Δ').lift.lift.lift.lift.lift := weakNat (weakNat hΔp3)
      have hstp5 : Tm envM Γ5 (pair st st').lift.lift.lift.lift.lift := weakNat (weakNat hstp3)
      have hP2 : envM.HasType (nat :: Γ5) (Obj.conj (.app (.app (.app (srecPropLam prefixLiftStep).lift.lift.lift.lift.lift.lift (.bvar 4)) (pair (fst (pair Δ Δ').lift.lift.lift.lift.lift.lift) (.bvar 2))) (pair (fst (pair st st').lift.lift.lift.lift.lift.lift) (.bvar 0)))
            (StepLiftRel (.bvar 2) (snd (pair Δ Δ').lift.lift.lift.lift.lift.lift) (.bvar 0) (snd (pair st st').lift.lift.lift.lift.lift.lift))) (.sort .zero) :=
        conjTy
          (hrc (hweak_rel hlam5) (HasType.bvar (.succ (.succ (.succ (.succ .zero)))))
            (pairTy (fstTy' (weakNat hΔp5)) (HasType.bvar (.succ (.succ .zero))))
            (pairTy (fstTy' (weakNat hstp5)) (HasType.bvar .zero)))
          (StepLiftRelTy (HasType.bvar (.succ (.succ .zero))) (sndTy' (weakNat hΔp5))
            (HasType.bvar .zero) (sndTy' (weakNat hstp5)))
      refine Thm.exEHT hP2 (by otype) hex2 (fun _ hpair => ?_)
      onorm_c at hpair ⊢
      let Γ7 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hpair
      have hlam7 : envM.HasType Γ7 (srecPropLam prefixLiftStep).lift.lift.lift.lift.lift.lift.lift rel3Ty := hweak_rel (hweak_rel hlam5)
      have hΔp7 : Tm envM Γ7 (pair Δ Δ').lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat hΔp5)
      have hstp7 : Tm envM Γ7 (pair st st').lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat hstp5)
      have hΔp7' : Tm envM Γ7 (pair Δ.lift.lift.lift.lift.lift.lift.lift Δ'.lift.lift.lift.lift.lift.lift.lift) := by
        simpa only [VExpr.lift, obj_simp] using hΔp7
      have hstp7' : Tm envM Γ7 (pair st.lift.lift.lift.lift.lift.lift.lift st'.lift.lift.lift.lift.lift.lift.lift) := by
        simpa only [VExpr.lift, obj_simp] using hstp7
      have ha1 := hrc hlam7 (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))
        (pairTy (fstTy' hΔp7') (HasType.bvar (.succ (.succ (.succ .zero)))))
        (pairTy (fstTy' hstp7') (HasType.bvar (.succ .zero)))
      have hst_ty := StepLiftRelTy (HasType.bvar (.succ (.succ (.succ .zero)))) (sndTy' hΔp7')
        (HasType.bvar (.succ .zero)) (sndTy' hstp7')
      have hrec := Thm.conjE1 ha1 hst_ty hpair
      have hst0 := Thm.conjE2 ha1 hst_ty hpair
      have hrec' : Thm envM Γ7 (PrefixLiftRel (.bvar 5) (fst (pair Δ.lift.lift.lift.lift.lift.lift.lift Δ'.lift.lift.lift.lift.lift.lift.lift)) (.bvar 3)
          (fst (pair st.lift.lift.lift.lift.lift.lift.lift st'.lift.lift.lift.lift.lift.lift.lift)) (.bvar 1)) := by
        have hl := hlam (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))
          (fstTy' hΔp7') (HasType.bvar (.succ (.succ (.succ .zero))))
          (fstTy' hstp7') (HasType.bvar (.succ .zero))
        have hrec_n : Thm envM Γ7 (.app (.app (.app (srecPropLam prefixLiftStep) (.bvar 5))
            (pair (fst (pair Δ.lift.lift.lift.lift.lift.lift.lift Δ'.lift.lift.lift.lift.lift.lift.lift)) (.bvar 3)))
            (pair (fst (pair st.lift.lift.lift.lift.lift.lift.lift st'.lift.lift.lift.lift.lift.lift.lift)) (.bvar 1))) :=
          hrec.cast (by simp only [VExpr.lift, srecPropLam_liftN inert_prefixLiftStep, obj_simp])
        exact (Thm.iffE1 (hrc (srecPropLam_ty prefixLiftStep_ty) (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))
            (pairTy (fstTy' hΔp7') (HasType.bvar (.succ (.succ (.succ .zero)))))
            (pairTy (fstTy' hstp7') (HasType.bvar (.succ .zero))))
          (PrefixLiftRelTy (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))
            (fstTy' hΔp7') (HasType.bvar (.succ (.succ (.succ .zero))))
            (fstTy' hstp7') (HasType.bvar (.succ .zero))) hl).mp hrec_n
      orw_ [fst_pair, fst_pair] at hrec'
      orw_ [snd_pair, snd_pair] at hst0
      refine Thm.exI (by otype) (HasType.bvar (.succ (.succ (.succ .zero)))) ?_
      onorm_c
      refine Thm.exI (by otype) (HasType.bvar (.succ .zero)) ?_
      onorm_c
      exact Thm.conjI (by otype) (by otype) hrec' hst0
    · refine Thm.introH (by otype) fun h => ?_
      onorm_c at h ⊢
      let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) h
      have hlam1 : envM.HasType Γ1 (srecPropLam prefixLiftStep).lift rel3Ty := hweak_rel hlam0
      have ht1 := htail_ty hlam1 (weakNat hm) (weakNat (pairTy hΔ hΔ')) (weakNat (pairTy hst hst'))
      have h1 := Thm.conjE1 (by otype) (by otype) h
      have h2 := Thm.conjE2 (by otype) (by otype) h
      refine Thm.conjI (by otype) ht1
        (by ointro_c hz; olift_c h1; have r := h1.mp hz; orw_ [fst_pair, snd_pair, fst_pair, snd_pair]; exact r) ?_
      ointro_c; ointro_c hS; olift_c h2; olift_c h2
      let Γ3 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hS
      have hlam3 : envM.HasType Γ3 (srecPropLam prefixLiftStep).lift.lift.lift rel3Ty := hweak_rel (hweak_rel hlam1)
      have hΔp3 : Tm envM Γ3 (pair Δ Δ').lift.lift.lift := weakNat (weakNat (weakNat (pairTy hΔ hΔ')))
      have hstp3 : Tm envM Γ3 (pair st st').lift.lift.lift := weakNat (weakNat (weakNat (pairTy hst hst')))
      have hex0 := Thm.allE h2 (HasType.bvar (.succ .zero)); onorm_c at hex0
      have hex := hex0.mp hS
      have hgoal2 : envM.HasType Γ3 (∃ₒ Δ1, ∃ₒ st1,
          Obj.conj (.app (.app (.app (srecPropLam prefixLiftStep).lift.lift.lift.lift.lift (.bvar 3)) (pair (fst (pair Δ Δ').lift.lift.lift.lift.lift) (.bvar 1))) (pair (fst (pair st st').lift.lift.lift.lift.lift) (.bvar 0)))
            (StepLiftRel (.bvar 1) (snd (pair Δ Δ').lift.lift.lift.lift.lift) (.bvar 0) (snd (pair st st').lift.lift.lift.lift.lift))) (.sort .zero) :=
        exTy (exTy (conjTy
          (hrc (hweak_rel (hweak_rel hlam3)) (HasType.bvar (.succ (.succ (.succ .zero))))
            (pairTy (fstTy' (weakNat (weakNat hΔp3))) (HasType.bvar (.succ .zero)))
            (pairTy (fstTy' (weakNat (weakNat hstp3))) (HasType.bvar .zero)))
          (StepLiftRelTy (HasType.bvar (.succ .zero)) (sndTy' (weakNat (weakNat hΔp3)))
            (HasType.bvar .zero) (sndTy' (weakNat (weakNat hstp3))))))
      refine Thm.exEHT (by otype) hgoal2 hex (fun _ hex2 => ?_)
      onorm_c at hex2 ⊢
      let Γ5 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hex2
      have hlam5 : envM.HasType Γ5 (srecPropLam prefixLiftStep).lift.lift.lift.lift.lift rel3Ty := hweak_rel (hweak_rel hlam3)
      have hΔp5 : Tm envM Γ5 (pair Δ Δ').lift.lift.lift.lift.lift := weakNat (weakNat hΔp3)
      have hstp5 : Tm envM Γ5 (pair st st').lift.lift.lift.lift.lift := weakNat (weakNat hstp3)
      have hgoal2_5 : envM.HasType Γ5 (∃ₒ Δ1, ∃ₒ st1,
          Obj.conj (.app (.app (.app (srecPropLam prefixLiftStep).lift.lift.lift.lift.lift.lift.lift (.bvar 5)) (pair (fst (pair Δ Δ').lift.lift.lift.lift.lift.lift.lift) (.bvar 1))) (pair (fst (pair st st').lift.lift.lift.lift.lift.lift.lift) (.bvar 0)))
            (StepLiftRel (.bvar 1) (snd (pair Δ Δ').lift.lift.lift.lift.lift.lift.lift) (.bvar 0) (snd (pair st st').lift.lift.lift.lift.lift.lift.lift))) (.sort .zero) :=
        exTy (exTy (conjTy
          (hrc (hweak_rel (hweak_rel hlam5)) (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))
            (pairTy (fstTy' (weakNat (weakNat hΔp5))) (HasType.bvar (.succ .zero)))
            (pairTy (fstTy' (weakNat (weakNat hstp5))) (HasType.bvar .zero)))
          (StepLiftRelTy (HasType.bvar (.succ .zero)) (sndTy' (weakNat (weakNat hΔp5)))
            (HasType.bvar .zero) (sndTy' (weakNat (weakNat hstp5))))))
      refine Thm.exEHT (by otype) hgoal2_5 hex2 (fun _ hpair => ?_)
      onorm_c at hpair ⊢
      let Γ7 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hpair
      have hlam7 : envM.HasType Γ7 (srecPropLam prefixLiftStep).lift.lift.lift.lift.lift.lift.lift rel3Ty := hweak_rel (hweak_rel hlam5)
      have hΔp7 : Tm envM Γ7 (pair Δ Δ').lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat hΔp5)
      have hstp7 : Tm envM Γ7 (pair st st').lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat hstp5)
      have hΔp7' : Tm envM Γ7 (pair Δ.lift.lift.lift.lift.lift.lift.lift Δ'.lift.lift.lift.lift.lift.lift.lift) := by
        simpa only [VExpr.lift, obj_simp] using hΔp7
      have hstp7' : Tm envM Γ7 (pair st.lift.lift.lift.lift.lift.lift.lift st'.lift.lift.lift.lift.lift.lift.lift) := by
        simpa only [VExpr.lift, obj_simp] using hstp7
      have hrec := Thm.conjE1 (by otype) (by otype) hpair
      have hst0 := Thm.conjE2 (by otype) (by otype) hpair
      have hrec_p : Thm envM Γ7 (PrefixLiftRel (.bvar 5) (fst (pair Δ.lift.lift.lift.lift.lift.lift.lift Δ'.lift.lift.lift.lift.lift.lift.lift)) (.bvar 3)
          (fst (pair st.lift.lift.lift.lift.lift.lift.lift st'.lift.lift.lift.lift.lift.lift.lift)) (.bvar 1)) := by
        orw_ [fst_pair, fst_pair]; exact hrec
      have hl := hlam (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))
        (fstTy' hΔp7') (HasType.bvar (.succ (.succ (.succ .zero))))
        (fstTy' hstp7') (HasType.bvar (.succ .zero))
      have hrec2 : Thm envM Γ7 (.app (.app (.app (srecPropLam prefixLiftStep).lift.lift.lift.lift.lift.lift.lift (.bvar 5))
          (pair (fst (pair Δ.lift.lift.lift.lift.lift.lift.lift Δ'.lift.lift.lift.lift.lift.lift.lift)) (.bvar 3)))
          (pair (fst (pair st.lift.lift.lift.lift.lift.lift.lift st'.lift.lift.lift.lift.lift.lift.lift)) (.bvar 1))) :=
        ((Thm.iffE2 (hrc (srecPropLam_ty prefixLiftStep_ty) (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))
            (pairTy (fstTy' hΔp7') (HasType.bvar (.succ (.succ (.succ .zero)))))
            (pairTy (fstTy' hstp7') (HasType.bvar (.succ .zero))))
          (PrefixLiftRelTy (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))
            (fstTy' hΔp7') (HasType.bvar (.succ (.succ (.succ .zero))))
            (fstTy' hstp7') (HasType.bvar (.succ .zero))) hl).mp hrec_p).cast
          (by simp only [VExpr.lift, srecPropLam_liftN inert_prefixLiftStep, obj_simp])
      have hst2 : Thm envM Γ7 (StepLiftRel (.bvar 3) (snd (pair Δ.lift.lift.lift.lift.lift.lift.lift Δ'.lift.lift.lift.lift.lift.lift.lift))
          (.bvar 1) (snd (pair st.lift.lift.lift.lift.lift.lift.lift st'.lift.lift.lift.lift.lift.lift.lift))) := by
        orw_ [snd_pair, snd_pair]; exact hst0
      have hQ1 : envM.HasType (nat :: Γ7) (∃ₒ st1,
          Obj.conj (.app (.app (.app (srecPropLam prefixLiftStep).lift.lift.lift.lift.lift.lift.lift.lift.lift (.bvar 7)) (pair (fst (pair Δ Δ').lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 1))) (pair (fst (pair st st').lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 0)))
            (StepLiftRel (.bvar 1) (snd (pair Δ Δ').lift.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 0) (snd (pair st st').lift.lift.lift.lift.lift.lift.lift.lift.lift))) (.sort .zero) :=
        exTy (conjTy
          (hrc (hweak_rel (hweak_rel hlam7)) (HasType.bvar (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
            (pairTy (fstTy' (weakNat (weakNat hΔp7))) (HasType.bvar (.succ .zero)))
            (pairTy (fstTy' (weakNat (weakNat hstp7))) (HasType.bvar .zero)))
          (StepLiftRelTy (HasType.bvar (.succ .zero)) (sndTy' (weakNat (weakNat hΔp7)))
            (HasType.bvar .zero) (sndTy' (weakNat (weakNat hstp7)))))
      refine Thm.exI hQ1 (HasType.bvar (.succ (.succ (.succ .zero)))) ?_
      onorm_c
      have hQ2 : envM.HasType (nat :: Γ7) (Obj.conj (.app (.app (.app (srecPropLam prefixLiftStep).lift.lift.lift.lift.lift.lift.lift.lift (.bvar 6)) (pair (fst (pair Δ Δ').lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 4))) (pair (fst (pair st st').lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 0)))
            (StepLiftRel (.bvar 4) (snd (pair Δ Δ').lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 0) (snd (pair st st').lift.lift.lift.lift.lift.lift.lift.lift))) (.sort .zero) :=
        conjTy
          (hrc (hweak_rel hlam7) (HasType.bvar (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
            (pairTy (fstTy' (weakNat hΔp7)) (HasType.bvar (.succ (.succ (.succ (.succ .zero))))))
            (pairTy (fstTy' (weakNat hstp7)) (HasType.bvar .zero)))
          (StepLiftRelTy (HasType.bvar (.succ (.succ (.succ (.succ .zero))))) (sndTy' (weakNat hΔp7))
            (HasType.bvar .zero) (sndTy' (weakNat hstp7)))
      refine Thm.exI hQ2 (HasType.bvar (.succ .zero)) ?_
      onorm_c
      exact Thm.conjI (hrc hlam7 (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))
          (pairTy (fstTy' hΔp7') (HasType.bvar (.succ (.succ (.succ .zero)))))
          (pairTy (fstTy' hstp7') (HasType.bvar (.succ .zero))))
        (StepLiftRelTy (HasType.bvar (.succ (.succ (.succ .zero)))) (sndTy' hΔp7')
          (HasType.bvar (.succ .zero)) (sndTy' hstp7')) hrec2 hst2
  exact iff_trans_m (PrefixLiftRelTy hm hΔ hΔ' hst hst')
    (hbody_ty (srecPropLam_ty prefixLiftStep_ty) hm (pairTy hΔ hΔ') (pairTy hst hst')) (by otype) hu' hfold

theorem PrefixLiftRel_zero {Γ : List VExpr} {Δ st : VExpr} (hΔ : Tm envM Γ Δ) (hst : Tm envM Γ st) :
    Thm envM Γ (PrefixLiftRel zero Δ Δ st st) := by
  refine (Thm.iffE2 (by otype) (by otype) (PrefixLiftRel_unfold Obj.zeroTy hΔ hΔ hst hst)).mp ?_
  refine Thm.conjI (by otype) (by otype)
    (by ointro_c _h; exact Thm.conjI (by otype) (by otype) (Thm.refl (by otype)) (Thm.refl (by otype)))
    (by ointro_c; ointro_c hS; exact Thm.exfalso ((zero_ne_succ (by otype)).mp hS) (by otype))

theorem PrefixLiftRel_succ {Γ : List VExpr} {m Δ Δ1 Δ2 st st1 st2 : VExpr}
    (hm : Tm envM Γ m) (hΔ : Tm envM Γ Δ) (hΔ1 : Tm envM Γ Δ1) (hΔ2 : Tm envM Γ Δ2)
    (hst : Tm envM Γ st) (hst1 : Tm envM Γ st1) (hst2 : Tm envM Γ st2)
    (hpre : Thm envM Γ (PrefixLiftRel m Δ Δ1 st st1))
    (hstep : Thm envM Γ (StepLiftRel Δ1 Δ2 st1 st2)) :
    Thm envM Γ (PrefixLiftRel (S m) Δ Δ2 st st2) := by
  refine (Thm.iffE2 (by otype) (by otype) (PrefixLiftRel_unfold (STy hm) hΔ hΔ2 hst hst2)).mp ?_
  refine Thm.conjI (by otype) (by otype)
    (by ointro_c hz; exact Thm.exfalso ((succ_ne_zero (by otype)).mp hz) (by otype))
    (by
      ointro_c; ointro_c hS; olift_c hpre; olift_c hpre; olift_c hstep; olift_c hstep
      have hm' := (succ_inj (by otype) (by otype)).mp hS
      orw_ [← hm']
      refine Thm.exI (by otype) (by otype : Tm envM _ Δ1.lift.lift) ?_
      onorm_c
      refine Thm.exI (by otype) (by otype : Tm envM _ st1.lift.lift) ?_
      onorm_c
      exact Thm.conjI (by otype) (by otype) hpre hstep)

theorem PrefixLiftRel_step1 {Γ : List VExpr} {Δ Δ' st st' : VExpr}
    (hΔ : Tm envM Γ Δ) (hΔ' : Tm envM Γ Δ') (hst : Tm envM Γ st) (hst' : Tm envM Γ st')
    (hstep : Thm envM Γ (StepLiftRel Δ Δ' st st')) :
    Thm envM Γ (PrefixLiftRel (lit 1) Δ Δ' st st') := by
  rw [show lit 1 = S zero from rfl]
  exact PrefixLiftRel_succ Obj.zeroTy hΔ hΔ hΔ' hst hst hst' (PrefixLiftRel_zero hΔ hst) hstep

theorem PrefixLiftRel_trans_c :
    Thm envM [] (∀ₒ m2, ∀ₒ m1, ∀ₒ Δ0, ∀ₒ Δ1, ∀ₒ Δ2, ∀ₒ st0, ∀ₒ st1, ∀ₒ st2,
      PrefixLiftRel m1 Δ0 Δ1 st0 st1 →ₒ PrefixLiftRel m2 Δ1 Δ2 st1 st2 →ₒ
      PrefixLiftRel (add m2 m1) Δ0 Δ2 st0 st2) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c h1; ointro_c h2
    olift_c h1
    have hu := (Thm.iffE1 (by otype) (by otype) (PrefixLiftRel_unfold Obj.zeroTy (by otype) (by otype) (by otype) (by otype))).mp h2
    have heq := (Thm.conjE1 (by otype) (by otype) hu).mp (Thm.refl Obj.zeroTy)
    have hΔeq := Thm.conjE1 (by otype) (by otype) heq
    have hsteq := Thm.conjE2 (by otype) (by otype) heq
    orw_ [zero_add (by otype), hΔeq, hsteq]; exact h1
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c h1; ointro_c h2
    olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c h1
    have hu := (Thm.iffE1 (by otype) (by otype) (PrefixLiftRel_unfold (by otype) (by otype) (by otype) (by otype) (by otype))).mp h2
    have hex0 := Thm.allE (Thm.conjE2 (by otype) (by otype) hu) (by otype : Tm envM _ (.bvar 10)); onorm_c at hex0
    have hex := hex0.mp (Thm.refl (by otype))
    refine Thm.exEHT (by otype) (by otype) hex (fun _ hex2 => ?_)
    onorm_c at hex2 ⊢; olift_c ih; olift_c ih; olift_c h1; olift_c h1
    refine Thm.exEHT (by otype) (by otype) hex2 (fun _ hpair => ?_)
    onorm_c at hpair ⊢; olift_c ih; olift_c ih; olift_c h1; olift_c h1
    have hpre := Thm.conjE1 (by otype) (by otype) hpair
    have hst := Thm.conjE2 (by otype) (by otype) hpair
    have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE ih
      (by otype : Tm envM _ (.bvar 12))) (by otype : Tm envM _ (.bvar 11))) (by otype : Tm envM _ (.bvar 10)))
      (by otype : Tm envM _ (.bvar 3))) (by otype : Tm envM _ (.bvar 8))) (by otype : Tm envM _ (.bvar 7)))
      (by otype : Tm envM _ (.bvar 1))
    onorm_c at s
    have htr := (s.mp h1).mp hpre
    orw_ [succ_add (by otype) (by otype)]
    exact PrefixLiftRel_succ (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) htr hst

theorem PrefixLiftRel_trans {Γ : List VExpr} {m1 m2 Δ0 Δ1 Δ2 st0 st1 st2 : VExpr}
    (hm1 : Tm envM Γ m1) (hm2 : Tm envM Γ m2)
    (hΔ0 : Tm envM Γ Δ0) (hΔ1 : Tm envM Γ Δ1) (hΔ2 : Tm envM Γ Δ2)
    (hst0 : Tm envM Γ st0) (hst1 : Tm envM Γ st1) (hst2 : Tm envM Γ st2)
    (h1 : Thm envM Γ (PrefixLiftRel m1 Δ0 Δ1 st0 st1))
    (h2 : Thm envM Γ (PrefixLiftRel m2 Δ1 Δ2 st1 st2)) :
    Thm envM Γ (PrefixLiftRel (add m2 m1) Δ0 Δ2 st0 st2) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
    PrefixLiftRel_trans_c.weak0 hm2) hm1) hΔ0) hΔ1) hΔ2) hst0) hst1) hst2
  onorm_c at s; exact (s.mp h1).mp h2

theorem PrefixLiftRel_props_c :
    Thm envM [] (∀ₒ m, ∀ₒ Δ, ∀ₒ Δ', ∀ₒ st, ∀ₒ st',
      PrefixLiftRel m Δ Δ' st st' →ₒ
      CtxExtRel m Δ Δ' ∧ₒ
      LiftStRel m st st' ∧ₒ
      (∀ₒ A, BaseTyOK Δ A st →ₒ BaseTyOK Δ' (liftT m A zero) st') ∧ₒ
      (∀ₒ A, SmallTyOK A Δ st →ₒ SmallTyOK (liftT m A zero) Δ' st')) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hpre
    have hu := (Thm.iffE1 (by otype) (by otype) (PrefixLiftRel_unfold Obj.zeroTy (by otype) (by otype) (by otype) (by otype))).mp hpre
    have heq := (Thm.conjE1 (by otype) (by otype) hu).mp (Thm.refl Obj.zeroTy)
    have hΔeq := Thm.conjE1 (by otype) (by otype) heq
    have hsteq := Thm.conjE2 (by otype) (by otype) heq
    orw_ [hΔeq, hsteq]
    refine Thm.conjI (by otype) (by otype) (CtxExtRel_zero (by otype))
      (Thm.conjI (by otype) (by otype) (LiftStRel_zero (by otype))
        (Thm.conjI (by otype) (by otype)
          (by ointro_c; ointro_c h; orw_ [liftT_zero_n (by otype) Obj.zeroTy]; exact h)
          (by ointro_c; ointro_c h; orw_ [liftT_zero_n (by otype) Obj.zeroTy]; exact h)))
  · onorm_c; ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c hpre
    olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih
    have hu := (Thm.iffE1 (by otype) (by otype) (PrefixLiftRel_unfold (by otype) (by otype) (by otype) (by otype) (by otype))).mp hpre
    have hex0 := Thm.allE (Thm.conjE2 (by otype) (by otype) hu) (by otype : Tm envM _ (.bvar 6)); onorm_c at hex0
    have hex := hex0.mp (Thm.refl (by otype))
    refine Thm.exEHT (by otype) (by otype) hex (fun _ hex2 => ?_)
    onorm_c at hex2 ⊢; olift_c ih; olift_c ih
    refine Thm.exEHT (by otype) (by otype) hex2 (fun _ hpair => ?_)
    onorm_c at hpair ⊢; olift_c ih; olift_c ih
    have hpre1 := Thm.conjE1 (by otype) (by otype) hpair
    have hstep := Thm.conjE2 (by otype) (by otype) hpair
    have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE ih (by otype : Tm envM _ (.bvar 8))) (by otype : Tm envM _ (.bvar 3)))
      (by otype : Tm envM _ (.bvar 6))) (by otype : Tm envM _ (.bvar 1))
    onorm_c at s
    have hih := s.mp hpre1
    have hctx1 := Thm.conjE1 (by otype) (by otype) hih
    have hlst1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hih)
    have hbt1 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hih))
    have hst1 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hih))
    unfold StepLiftRel at hstep
    refine Thm.exEHT (by otype) (by otype) hstep (fun _ hstep2 => ?_)
    onorm_c at hstep2 ⊢; olift_c hctx1; olift_c hctx1; olift_c hlst1; olift_c hlst1; olift_c hbt1; olift_c hbt1; olift_c hst1; olift_c hst1
    refine Thm.exEHT (by otype) (by otype) hstep2 (fun _ heqs => ?_)
    onorm_c at heqs ⊢; olift_c hctx1; olift_c hctx1; olift_c hlst1; olift_c hlst1; olift_c hbt1; olift_c hbt1; olift_c hst1; olift_c hst1
    have hΔeq := Thm.conjE1 (by otype) (by otype) heqs
    have hsteq := Thm.conjE2 (by otype) (by otype) heqs
    let Γs := (fun {Γ} (_ : Thm envM Γ _) => Γ) heqs
    have h1m : Thm envM Γs (add (lit 1) (.bvar 14) =ₒ S (.bvar 14)) := by
      rw [show lit 1 = S zero from rfl]; orw_ [succ_add Obj.zeroTy (by otype), zero_add (by otype)]
    dsimp only [Γs] at h1m
    orw_ [hΔeq, hsteq]
    refine Thm.conjI (by otype) (by otype) ?_
      (Thm.conjI (by otype) (by otype) ?_
        (Thm.conjI (by otype) (by otype) ?_ ?_))
    · have htr := CtxExtRel_trans (by otype) (litTy 1) (by otype) (by otype) (by otype) hctx1
        (CtxExtRel_cons (by otype : Tm envM _ (.bvar 3)) (by otype : Tm envM _ (.bvar 7)))
      orw_ [h1m] at htr; exact htr
    · have htr := LiftStRel_trans (by otype) (litTy 1) (by otype) (by otype) (by otype) hlst1
        (LiftStRel_ext (by otype : Tm envM _ (.bvar 1)) (by otype : Tm envM _ (.bvar 5)))
      orw_ [h1m] at htr; exact htr
    · ointro_c; ointro_c hb; olift_c hbt1; olift_c hbt1; olift_c h1m; olift_c h1m
      have s0 := Thm.allE hbt1 (by otype : Tm envM _ (.bvar 1)); onorm_c at s0
      have s1 := s0.mp hb
      have s2 := BaseTyOK_lift1_ext_X (by otype) (by otype : Tm envM _ (.bvar 3)) (by otype : Tm envM _ (.bvar 5)) (by otype) (by otype) s1
      orw_ [liftT_add_zero (litTy 1) (by otype) (by otype), h1m] at s2; exact s2
    · ointro_c; ointro_c hs; olift_c hst1; olift_c hst1; olift_c h1m; olift_c h1m
      have s0 := Thm.allE hst1 (by otype : Tm envM _ (.bvar 1)); onorm_c at s0
      have s1 := s0.mp hs
      have s2 := SmallTyOK_lift1_ext_X (by otype) (by otype : Tm envM _ (.bvar 3)) (by otype : Tm envM _ (.bvar 5)) (by otype) (by otype) s1
      orw_ [liftT_add_zero (litTy 1) (by otype) (by otype), h1m] at s2; exact s2

theorem PrefixLiftRel_to_CtxExtRel {Γ : List VExpr} {m Δ Δ' st st' : VExpr}
    (hm : Tm envM Γ m) (hΔ : Tm envM Γ Δ) (hΔ' : Tm envM Γ Δ') (hst : Tm envM Γ st) (hst' : Tm envM Γ st')
    (hpre : Thm envM Γ (PrefixLiftRel m Δ Δ' st st')) :
    Thm envM Γ (CtxExtRel m Δ Δ') := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE PrefixLiftRel_props_c.weak0 hm) hΔ) hΔ') hst) hst'
  onorm_c at s; exact Thm.conjE1 (by otype) (by otype) (s.mp hpre)

theorem PrefixLiftRel_to_LiftStRel {Γ : List VExpr} {m Δ Δ' st st' : VExpr}
    (hm : Tm envM Γ m) (hΔ : Tm envM Γ Δ) (hΔ' : Tm envM Γ Δ') (hst : Tm envM Γ st) (hst' : Tm envM Γ st')
    (hpre : Thm envM Γ (PrefixLiftRel m Δ Δ' st st')) :
    Thm envM Γ (LiftStRel m st st') := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE PrefixLiftRel_props_c.weak0 hm) hΔ) hΔ') hst) hst'
  onorm_c at s; exact Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (s.mp hpre))

theorem PrefixLiftRel_BaseTyOK {Γ : List VExpr} {m Δ Δ' st st' A : VExpr}
    (hm : Tm envM Γ m) (hΔ : Tm envM Γ Δ) (hΔ' : Tm envM Γ Δ') (hst : Tm envM Γ st) (hst' : Tm envM Γ st') (hA : Tm envM Γ A)
    (hpre : Thm envM Γ (PrefixLiftRel m Δ Δ' st st'))
    (hb : Thm envM Γ (BaseTyOK Δ A st)) :
    Thm envM Γ (BaseTyOK Δ' (liftT m A zero) st') := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE PrefixLiftRel_props_c.weak0 hm) hΔ) hΔ') hst) hst'
  onorm_c at s
  have hbt := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (s.mp hpre)))
  exact (Thm.allE hbt hA).cast (by simp only [obj_simp]) |>.mp hb

theorem PrefixLiftRel_SmallTyOK {Γ : List VExpr} {m Δ Δ' st st' A : VExpr}
    (hm : Tm envM Γ m) (hΔ : Tm envM Γ Δ) (hΔ' : Tm envM Γ Δ') (hst : Tm envM Γ st) (hst' : Tm envM Γ st') (hA : Tm envM Γ A)
    (hpre : Thm envM Γ (PrefixLiftRel m Δ Δ' st st'))
    (hs : Thm envM Γ (SmallTyOK A Δ st)) :
    Thm envM Γ (SmallTyOK (liftT m A zero) Δ' st') := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE PrefixLiftRel_props_c.weak0 hm) hΔ) hΔ') hst) hst'
  onorm_c at s
  have hst0 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (s.mp hpre)))
  exact (Thm.allE hst0 hA).cast (by simp only [obj_simp]) |>.mp hs

theorem PrefixLiftRel_EnvSmallTyOK {Γ : List VExpr} {m Δ Δ' g θ sh st st' : VExpr}
    (hm : Tm envM Γ m) (hΔ : Tm envM Γ Δ) (hΔ' : Tm envM Γ Δ') (hg : Tm envM Γ g)
    (hθ : Tm envM Γ θ) (hsh : Tm envM Γ sh) (hst : Tm envM Γ st) (hst' : Tm envM Γ st')
    (hpre : Thm envM Γ (PrefixLiftRel m Δ Δ' st st'))
    (henv : Thm envM Γ (EnvSmallTyOK Δ g θ sh st)) :
    Thm envM Γ (EnvSmallTyOK Δ' g (liftListT m zero θ) (add m sh) st') := by
  unfold EnvSmallTyOK at henv ⊢
  ointro_c; ointro_c; ointro_c hlk
  olift_c hpre; olift_c hpre; olift_c hpre; olift_c henv; olift_c henv; olift_c henv
  have s0 := Thm.allE (Thm.allE henv (by otype : Tm envM _ (.bvar 2))) (by otype : Tm envM _ (.bvar 1)); onorm_c at s0
  have s := s0.mp hlk
  have hb := Thm.conjE1 (by otype) (by otype) s
  have hsA := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s)
  have hsv := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) s)
  orw_ [parSubT_liftListT, nthBvarT_liftListT_zero]
  exact Thm.conjI (by otype) (by otype)
    (PrefixLiftRel_BaseTyOK (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hpre hb)
    (Thm.conjI (by otype) (by otype)
      (PrefixLiftRel_SmallTyOK (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hpre hsA)
      (PrefixLiftRel_SmallTyOK (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hpre hsv))

/-! #### 2.4 Realizability Invariants (`EvCasesSmallOK`, `ValidMotive`, `ValidSmallArg`, `EvCase4At`, `EvCase4OK`, `EvCasesOK`, `EvEnvRel`) -/

/-- Small-type realizability (`flevel = 1` or `flevel = 2 ∧ isLarge = 0`). -/
def EvCasesSmallOK (Δ e A st c : VExpr) : VExpr :=
  (flevelT A (stγ st) =ₒ lit 1 →ₒ BInhabT Δ (EvT (krT A st) c)) ∧ₒ
  (flevelT A (stγ st) =ₒ lit 2 →ₒ isLargeT A (stγ st) =ₒ zero →ₒ
    BInhabT Δ (EvT (appE (rzT A st) (krT e st)) c))

@[obj_simp] theorem EvCasesSmallOK_liftN {Δ e A st c : VExpr} {m k : Nat} :
    (EvCasesSmallOK Δ e A st c).liftN m k =
      EvCasesSmallOK (Δ.liftN m k) (e.liftN m k) (A.liftN m k) (st.liftN m k) (c.liftN m k) := by
  simp only [EvCasesSmallOK, obj_simp]

@[obj_simp] theorem EvCasesSmallOK_inst {Δ e A st c x : VExpr} {k : Nat} :
    (EvCasesSmallOK Δ e A st c).inst x k =
      EvCasesSmallOK (Δ.inst x k) (e.inst x k) (A.inst x k) (st.inst x k) (c.inst x k) := by
  simp only [EvCasesSmallOK, obj_simp]

theorem EvCasesSmallOKTy {env : Typing} [ObjEnv env] {Γ : List VExpr} {Δ e A st c : VExpr}
    (hΔ : Tm env Γ Δ) (he : Tm env Γ e) (hA : Tm env Γ A) (hst : Tm env Γ st) (hc : Tm env Γ c) :
    env.HasType Γ (EvCasesSmallOK Δ e A st c) (.sort .zero) := by
  unfold EvCasesSmallOK; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine EvCasesSmallOKTy ?_ ?_ ?_ ?_ ?_) <;> otype))

/-- Valid large motive `(P, cP)` for a `Case4BaseT` domain `D` (`P : Nat → Sort u`). -/
noncomputable def ValidMotive (Δ st D P cP : VExpr) : VExpr :=
  NoLargeSortT P =ₒ zero ∧ₒ
  flevelT P (stγ st) =ₒ lit 2 ∧ₒ
  KrCasesOKFull Δ P P D st ∧ₒ
  SmallTyOK P Δ st ∧ₒ
  BDeriv natT Δ cP cP natCode

@[obj_simp] theorem ValidMotive_liftN {Δ st D P cP : VExpr} {m k : Nat} :
    (ValidMotive Δ st D P cP).liftN m k =
      ValidMotive (Δ.liftN m k) (st.liftN m k) (D.liftN m k) (P.liftN m k) (cP.liftN m k) := by
  simp only [ValidMotive, obj_simp]

@[obj_simp] theorem ValidMotive_inst {Δ st D P cP x : VExpr} {k : Nat} :
    (ValidMotive Δ st D P cP).inst x k =
      ValidMotive (Δ.inst x k) (st.inst x k) (D.inst x k) (P.inst x k) (cP.inst x k) := by
  simp only [ValidMotive, obj_simp]

theorem ValidMotiveTy {Γ : List VExpr} {Δ st D P cP : VExpr}
    (hΔ : Tm envM Γ Δ) (hst : Tm envM Γ st) (hD : Tm envM Γ D) (hP : Tm envM Γ P) (hcP : Tm envM Γ cP) :
    envM.HasType Γ (ValidMotive Δ st D P cP) (.sort .zero) := by
  unfold ValidMotive; otype

theorem ValidMotive_elim {Γ : List VExpr} {Δ st D P cP : VExpr}
    (h : Thm envM Γ (ValidMotive Δ st D P cP)) :
    Thm envM Γ (NoLargeSortT P =ₒ zero ∧ₒ
      flevelT P (stγ st) =ₒ lit 2 ∧ₒ
      KrCasesOKFull Δ P P D st ∧ₒ
      SmallTyOK P Δ st ∧ₒ
      BDeriv natT Δ cP cP natCode) := h

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine ValidMotiveTy ?_ ?_ ?_ ?_ ?_) <;> otype))

/-- Valid small argument `(a, ca)` for a non-base Case-4 spine step with small domain `D`. -/
noncomputable def ValidSmallArg (Δ st D a ca : VExpr) : VExpr :=
  NoLargeSortT a =ₒ zero ∧ₒ
  flevelT a (stγ st) =ₒ sub (flevelT D (stγ st)) (lit 1) ∧ₒ
  KrCasesOKFull Δ a a D st ∧ₒ
  SmallTyOK a Δ st ∧ₒ
  BDeriv natT Δ ca ca natCode ∧ₒ
  EvCasesSmallOK Δ a D st ca ∧ₒ
  flevelT D (stγ st) ≤ₒ lit 2

@[obj_simp] theorem ValidSmallArg_liftN {Δ st D a ca : VExpr} {m k : Nat} :
    (ValidSmallArg Δ st D a ca).liftN m k =
      ValidSmallArg (Δ.liftN m k) (st.liftN m k) (D.liftN m k) (a.liftN m k) (ca.liftN m k) := by
  simp only [ValidSmallArg, obj_simp]

@[obj_simp] theorem ValidSmallArg_inst {Δ st D a ca x : VExpr} {k : Nat} :
    (ValidSmallArg Δ st D a ca).inst x k =
      ValidSmallArg (Δ.inst x k) (st.inst x k) (D.inst x k) (a.inst x k) (ca.inst x k) := by
  simp only [ValidSmallArg, obj_simp]

theorem ValidSmallArgTy {Γ : List VExpr} {Δ st D a ca : VExpr}
    (hΔ : Tm envM Γ Δ) (hst : Tm envM Γ st) (hD : Tm envM Γ D) (ha : Tm envM Γ a) (hca : Tm envM Γ ca) :
    envM.HasType Γ (ValidSmallArg Δ st D a ca) (.sort .zero) := by
  unfold ValidSmallArg; otype

theorem ValidSmallArg_elim {Γ : List VExpr} {Δ st D a ca : VExpr}
    (h : Thm envM Γ (ValidSmallArg Δ st D a ca)) :
    Thm envM Γ (NoLargeSortT a =ₒ zero ∧ₒ
      flevelT a (stγ st) =ₒ sub (flevelT D (stγ st)) (lit 1) ∧ₒ
      KrCasesOKFull Δ a a D st ∧ₒ
      SmallTyOK a Δ st ∧ₒ
      BDeriv natT Δ ca ca natCode ∧ₒ
      EvCasesSmallOK Δ a D st ca ∧ₒ
      flevelT D (stγ st) ≤ₒ lit 2) := h

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine ValidSmallArgTy ?_ ?_ ?_ ?_ ?_) <;> otype))

noncomputable def evCase4Body : VExpr :=
  -- ctx: 0:p2=(pair ke c), 1:p1=(pair (pair Δ st) A), 2:sp, 3:f
  let sp := VExpr.bvar 2
  let p1 := VExpr.bvar 1
  let A := snd p1
  Obj.conj
    -- sp = 0 (Case4BaseT motive instantiation):
    (Obj.imp (sp =ₒ zero)
      (Obj.imp (Case4BaseT A =ₒ zero)
        (∀ₒ P, ∀ₒ cP,
          -- ctx: 0:cP, 1:P, 2:p2, 3:p1, 4:sp, 5:f
          let Δ2 := fst (fst (.bvar 3)); let st2 := snd (fst (.bvar 3)); let A2 := snd (.bvar 3)
          let ke2 := fst (.bvar 2); let c2 := snd (.bvar 2)
          let D2 := fst (Obj.div 7 A2); let B2 := snd (Obj.div 7 A2)
          Obj.imp (ValidMotive Δ2 st2 D2 (.bvar 1) (.bvar 0))
            (Obj.conj
              (Obj.imp (flevelT (instT B2 (.bvar 1) zero) (stγ st2) =ₒ lit 1)
                (BInhabT Δ2 (EvT (krT (instT B2 (.bvar 1) zero) st2) (appTT c2 (.bvar 0)))))
              (Obj.imp (flevelT (instT B2 (.bvar 1) zero) (stγ st2) =ₒ lit 2)
                (BInhabT Δ2 (EvT (appE (rzT (instT B2 (.bvar 1) zero) st2)
                  (appE (instL1T ke2 (krLevelT (.bvar 1) st2)) (krT (.bvar 1) st2))) (appTT c2 (.bvar 0)))))))))
    -- sp = S (pair (pair a ca) sp_tail) (small spine argument step):
    (∀ₒ a, ∀ₒ ca, ∀ₒ sp_tail,
      -- ctx: 0:sp_tail, 1:ca, 2:a, 3:p2, 4:p1, 5:sp, 6:f
      let Δ3 := fst (fst (.bvar 4)); let st3 := snd (fst (.bvar 4)); let A3 := snd (.bvar 4)
      let ke3 := fst (.bvar 3); let c3 := snd (.bvar 3)
      let D3 := fst (Obj.div 7 A3); let B3 := snd (Obj.div 7 A3)
      Obj.imp (.bvar 5 =ₒ S (pair (pair (.bvar 2) (.bvar 1)) (.bvar 0)))
        (Obj.imp (Obj.mod 7 A3 =ₒ lit 5)
          (Obj.imp (¬ₒ (Case4BaseT A3 =ₒ zero))
            (Obj.imp (ValidSmallArg Δ3 st3 D3 (.bvar 2) (.bvar 1))
              (.app (.app (.app (.bvar 6) (.bvar 0))
                (pair (pair Δ3 st3) (instT B3 (.bvar 2) zero)))
                (pair (appE ke3 (argT D3 (.bvar 2) st3)) (appTT c3 (.bvar 1))))))))

noncomputable def evCase4Step : VExpr :=
  .lam rel3Ty (.lam nat (.lam nat (.lam nat evCase4Body)))

/-- Spine-indexed Case-4 realizability: `EvCase4At sp Δ st A ke c`. -/
noncomputable def EvCase4At (sp Δ st A ke c : VExpr) : VExpr :=
  srecProp evCase4Step sp (pair (pair Δ st) A) (pair ke c)

private theorem inert_evCase4Step : Inert evCase4Step :=
  inert_of_lift1_eq (by
    simp only [evCase4Step, evCase4Body, VExpr.liftN, inert_rel3Ty.liftN, nat_liftN,
      imp_liftN, conj_liftN, all_liftN_nr, neg_liftN, EqN_liftN, zero_liftN, lit_liftN, S_liftN_nr,
      Obj.pair, fst, snd, Obj.mod, Obj.div, Case4BaseT_liftN, ValidMotive_liftN, ValidSmallArg_liftN,
      flevelT_liftN, instT_liftN, stγ_liftN, BInhabT_liftN, EvT_liftN, krT_liftN, rzT_liftN,
      appE_liftN, appTT_liftN, instL1T_liftN, krLevelT_liftN, argT_liftN, app2_liftN, fn_liftN,
      liftVar, Nat.reduceLT, Nat.reduceAdd, ite_true])

@[obj_simp] theorem EvCase4At_liftN {sp Δ st A ke c : VExpr} {m k : Nat} :
    (EvCase4At sp Δ st A ke c).liftN m k =
      EvCase4At (sp.liftN m k) (Δ.liftN m k) (st.liftN m k) (A.liftN m k) (ke.liftN m k) (c.liftN m k) := by
  simp only [EvCase4At, srecProp_liftN inert_evCase4Step, pair_liftN_nr]

@[obj_simp] theorem EvCase4At_inst {sp Δ st A ke c x : VExpr} {k : Nat} :
    (EvCase4At sp Δ st A ke c).inst x k =
      EvCase4At (sp.inst x k) (Δ.inst x k) (st.inst x k) (A.inst x k) (ke.inst x k) (c.inst x k) := by
  simp only [EvCase4At, srecProp_inst inert_evCase4Step, pair_inst_nr]

private theorem evCase4Body_ty {Γ : List VExpr} :
    envM.HasType (nat :: nat :: nat :: rel3Ty :: Γ) evCase4Body (.sort .zero) := by
  unfold evCase4Body
  have hf : envM.HasType (nat :: nat :: nat :: nat :: nat :: nat :: rel3Ty :: Γ) (.bvar 6) rel3Ty := by
    simpa only [inert_rel3Ty.liftN] using HasType.bvar (Γ := nat :: nat :: nat :: nat :: nat :: nat :: rel3Ty :: Γ)
      (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
  have hrc : ∀ {a b c : VExpr}, Tm envM (nat :: nat :: nat :: nat :: nat :: nat :: rel3Ty :: Γ) a →
      Tm envM (nat :: nat :: nat :: nat :: nat :: nat :: rel3Ty :: Γ) b →
      Tm envM (nat :: nat :: nat :: nat :: nat :: nat :: rel3Ty :: Γ) c →
      envM.HasType (nat :: nat :: nat :: nat :: nat :: nat :: rel3Ty :: Γ) (.app (.app (.app (.bvar 6) a) b) c) (.sort .zero) :=
    fun ha hb hc => .app' (.app' (.app' hf ha rfl) hb rfl) hc rfl
  refine conjTy
    (impTy (by otype) (impTy (by otype) (allTy (allTy (impTy (by otype)
      (conjTy (impTy (by otype) (by otype)) (impTy (by otype) (by otype))))))))
    (allTy (allTy (allTy (impTy (by otype) (impTy (by otype) (impTy (by otype) (impTy (by otype)
      (hrc (by otype) (by otype) (by otype)))))))))

private theorem evCase4Step_ty : envM.HasType [] evCase4Step (.forallE rel3Ty rel3Ty) :=
  .lam rel3Ty_ty (.lam Obj.natT (.lam Obj.natT (.lam Obj.natT evCase4Body_ty)))

theorem EvCase4AtTy {Γ : List VExpr} {sp Δ st A ke c : VExpr}
    (hsp : Tm envM Γ sp) (hΔ : Tm envM Γ Δ) (hst : Tm envM Γ st) (hA : Tm envM Γ A) (hke : Tm envM Γ ke) (hc : Tm envM Γ c) :
    envM.HasType Γ (EvCase4At sp Δ st A ke c) (.sort .zero) :=
  srecProp_ty evCase4Step_ty hsp (pairTy (pairTy hΔ hst) hA) (pairTy hke hc)

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine EvCase4AtTy ?_ ?_ ?_ ?_ ?_ ?_) <;> otype))

private theorem evCase4Body_inst_red {f sp p1 p2 : VExpr} :
    (((evCase4Body.inst f 3).inst sp 2).inst p1 1).inst p2 0 =
      Obj.conj
        (Obj.imp (sp =ₒ zero)
          (Obj.imp (Case4BaseT (snd p1) =ₒ zero)
            (∀ₒ P, ∀ₒ cP,
              let Δ2 := fst (fst p1.lift.lift); let st2 := snd (fst p1.lift.lift); let A2 := snd p1.lift.lift
              let ke2 := fst p2.lift.lift; let c2 := snd p2.lift.lift
              let D2 := fst (Obj.div 7 A2); let B2 := snd (Obj.div 7 A2)
              Obj.imp (ValidMotive Δ2 st2 D2 (.bvar 1) (.bvar 0))
                (Obj.conj
                  (Obj.imp (flevelT (instT B2 (.bvar 1) zero) (stγ st2) =ₒ lit 1)
                    (BInhabT Δ2 (EvT (krT (instT B2 (.bvar 1) zero) st2) (appTT c2 (.bvar 0)))))
                  (Obj.imp (flevelT (instT B2 (.bvar 1) zero) (stγ st2) =ₒ lit 2)
                    (BInhabT Δ2 (EvT (appE (rzT (instT B2 (.bvar 1) zero) st2)
                      (appE (instL1T ke2 (krLevelT (.bvar 1) st2)) (krT (.bvar 1) st2))) (appTT c2 (.bvar 0)))))))))
        (∀ₒ a, ∀ₒ ca, ∀ₒ sp_tail,
          let Δ3 := fst (fst p1.lift.lift.lift); let st3 := snd (fst p1.lift.lift.lift); let A3 := snd p1.lift.lift.lift
          let ke3 := fst p2.lift.lift.lift; let c3 := snd p2.lift.lift.lift
          let D3 := fst (Obj.div 7 A3); let B3 := snd (Obj.div 7 A3)
          Obj.imp (sp.lift.lift.lift =ₒ S (pair (pair (.bvar 2) (.bvar 1)) (.bvar 0)))
            (Obj.imp (Obj.mod 7 A3 =ₒ lit 5)
              (Obj.imp (¬ₒ (Case4BaseT A3 =ₒ zero))
                (Obj.imp (ValidSmallArg Δ3 st3 D3 (.bvar 2) (.bvar 1))
                  (.app (.app (.app f.lift.lift.lift (.bvar 0))
                    (pair (pair Δ3 st3) (instT B3 (.bvar 2) zero)))
                    (pair (appE ke3 (argT D3 (.bvar 2) st3)) (appTT c3 (.bvar 1)))))))) := by
  simp only [evCase4Body, imp_inst, conj_inst, all_inst_nr, neg_inst, EqN_inst, zero_inst, lit_inst, S_inst_nr,
    pair_inst_nr, fst_inst', snd_inst', mod_inst', div_inst', Case4BaseT_inst, ValidMotive_inst, ValidSmallArg_inst,
    flevelT_inst, instT_inst, stγ_inst, BInhabT_inst, EvT_inst, krT_inst, rzT_inst,
    appE_inst, appTT_inst, instL1T_inst, krLevelT_inst, argT_inst, VExpr_lift_nr,
    VExpr.liftN_liftN,
    VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false,
    inst_lift,
    inst_liftN_2_1, inst_liftN_3_2, inst_liftN_4_3, inst_liftN_5_4, inst_liftN_6_5]

private theorem beta_evCase4 {Γ : List VExpr} {f sp p1 p2 : VExpr}
    (hf : envM.HasType Γ f rel3Ty) (hsp : Tm envM Γ sp) (hp1 : Tm envM Γ p1) (hp2 : Tm envM Γ p2) :
    Thm envM Γ (.app (.app (.app (.app evCase4Step f) sp) p1) p2 ↔ₒ
      ((((evCase4Body.inst f 3).inst sp 2).inst p1 1).inst p2 0)) := by
  have hb := evCase4Body_ty (Γ := Γ)
  have h1 := IsDefEq.beta (.lam Obj.natT (.lam Obj.natT (.lam Obj.natT hb))) hf
  simp only [VExpr.inst, nat_inst] at h1
  have hb1 : envM.HasType (nat :: nat :: nat :: Γ) (evCase4Body.inst f 3) (.sort .zero) := by
    have := HasType.instN (.succ (.succ (.succ .zero))) hb hf
    simpa only [VExpr.inst, nat_inst] using this
  have h2 := (IsDefEq.appDF h1 hsp).trans (IsDefEq.beta (.lam Obj.natT (.lam Obj.natT hb1)) hsp)
  simp only [VExpr.inst, nat_inst] at h2
  have hb2 : envM.HasType (nat :: nat :: Γ) ((evCase4Body.inst f 3).inst sp 2) (.sort .zero) := by
    have := HasType.instN (.succ (.succ .zero)) hb1 hsp
    simpa only [VExpr.inst, nat_inst] using this
  have h3 := (IsDefEq.appDF h2 hp1).trans (IsDefEq.beta (.lam Obj.natT hb2) hp1)
  simp only [VExpr.inst, nat_inst] at h3
  have hb3 : envM.HasType (nat :: Γ) (((evCase4Body.inst f 3).inst sp 2).inst p1 1) (.sort .zero) := by
    have := HasType.instN (.succ .zero) hb2 hp1
    simpa only [VExpr.inst, nat_inst] using this
  have h4 := (IsDefEq.appDF h3 hp2).trans (IsDefEq.beta hb3 hp2)
  have hty1 : envM.HasType Γ (.app (.app (.app (.app evCase4Step f) sp) p1) p2) (.sort .zero) := by
    have a0 := HasType.app (.lam rel3Ty_ty (.lam Obj.natT (.lam Obj.natT (.lam Obj.natT hb)))) hf
    simp only [VExpr.inst, nat_inst] at a0
    have a1 := HasType.app a0 hsp; simp only [VExpr.inst, nat_inst] at a1
    have a2 := HasType.app a1 hp1; simp only [VExpr.inst, nat_inst] at a2
    exact HasType.app a2 hp2
  have hty2 : envM.HasType Γ ((((evCase4Body.inst f 3).inst sp 2).inst p1 1).inst p2 0) (.sort .zero) :=
    HasType.instN .zero hb3 hp2
  exact Thm.iffI hty1 hty2
    (Thm.introH hty1 fun hh => by obtain ⟨t, ht⟩ := hh; exact ⟨t, .defeqDF h4.weak ht⟩)
    (Thm.introH hty2 fun hh => by obtain ⟨t, ht⟩ := hh; exact ⟨t, .defeqDF h4.symm.weak ht⟩)

theorem EvCase4At_unfold {Γ : List VExpr} {sp Δ st A ke c : VExpr}
    (hsp : Tm envM Γ sp) (hΔ : Tm envM Γ Δ) (hst : Tm envM Γ st) (hA : Tm envM Γ A) (hke : Tm envM Γ ke) (hc : Tm envM Γ c) :
    Thm envM Γ (EvCase4At sp Δ st A ke c ↔ₒ
      ((sp =ₒ zero →ₒ Case4BaseT A =ₒ zero →ₒ
        ∀ₒ P, ∀ₒ cP,
          ValidMotive Δ.lift.lift st.lift.lift (fst (Obj.div 7 A.lift.lift)) P cP →ₒ
          (flevelT (instT (snd (Obj.div 7 A.lift.lift)) P zero) (stγ st.lift.lift) =ₒ lit 1 →ₒ
            BInhabT Δ.lift.lift (EvT (krT (instT (snd (Obj.div 7 A.lift.lift)) P zero) st.lift.lift) (appTT c.lift.lift cP))) ∧ₒ
          (flevelT (instT (snd (Obj.div 7 A.lift.lift)) P zero) (stγ st.lift.lift) =ₒ lit 2 →ₒ
            BInhabT Δ.lift.lift (EvT (appE (rzT (instT (snd (Obj.div 7 A.lift.lift)) P zero) st.lift.lift)
              (appE (instL1T ke.lift.lift (krLevelT P st.lift.lift)) (krT P st.lift.lift))) (appTT c.lift.lift cP)))) ∧ₒ
       (∀ₒ a, ∀ₒ ca, ∀ₒ sp_tail,
          sp.lift.lift.lift =ₒ S (pair (pair a ca) sp_tail) →ₒ
          Obj.mod 7 A.lift.lift.lift =ₒ lit 5 →ₒ
          ¬ₒ (Case4BaseT A.lift.lift.lift =ₒ zero) →ₒ
          ValidSmallArg Δ.lift.lift.lift st.lift.lift.lift (fst (Obj.div 7 A.lift.lift.lift)) a ca →ₒ
          EvCase4At sp_tail Δ.lift.lift.lift st.lift.lift.lift
            (instT (snd (Obj.div 7 A.lift.lift.lift)) a zero)
            (appE ke.lift.lift.lift (argT (fst (Obj.div 7 A.lift.lift.lift)) a st.lift.lift.lift))
            (appTT c.lift.lift.lift ca)))) := by
  have hrc : ∀ {Γ'' : List VExpr} {fn a b c : VExpr},
      envM.HasType Γ'' fn rel3Ty → Tm envM Γ'' a → Tm envM Γ'' b → Tm envM Γ'' c →
      envM.HasType Γ'' (.app (.app (.app fn a) b) c) (.sort .zero) :=
    fun hfn ha hb hc => .app' (.app' (.app' hfn ha rfl) hb rfl) hc rfl
  have hweak_rel : ∀ {Γ'' : List VExpr} {fn A : VExpr},
      envM.HasType Γ'' fn rel3Ty → envM.HasType (A :: Γ'') fn.lift rel3Ty :=
    fun hfn => by simpa only [VExpr.lift, inert_rel3Ty.liftN] using hfn.weak
  have hstep_app_ty : ∀ {Γ'' : List VExpr} {fn sp' p1' p2' : VExpr},
      envM.HasType Γ'' fn rel3Ty → Tm envM Γ'' sp' → Tm envM Γ'' p1' → Tm envM Γ'' p2' →
      envM.HasType Γ'' (.app (.app (.app (.app evCase4Step fn) sp') p1') p2') (.sort .zero) := by
    intro Γ'' fn sp' p1' p2' hfn hsp' hp1' hp2'
    have a0 := HasType.app (.lam rel3Ty_ty (.lam Obj.natT (.lam Obj.natT (.lam Obj.natT (evCase4Body_ty (Γ := Γ'')))))) hfn
    simp only [VExpr.inst, nat_inst] at a0
    have a1 := HasType.app a0 hsp'; simp only [VExpr.inst, nat_inst] at a1
    have a2 := HasType.app a1 hp1'; simp only [VExpr.inst, nat_inst] at a2
    exact HasType.app a2 hp2'
  have hbase_ty : ∀ {Γ'' : List VExpr} {sp' p1' p2' : VExpr},
      Tm envM Γ'' sp' → Tm envM Γ'' p1' → Tm envM Γ'' p2' →
      envM.HasType Γ'' (Obj.imp (sp' =ₒ zero)
        (Obj.imp (Case4BaseT (snd p1') =ₒ zero)
          (∀ₒ P, ∀ₒ cP,
            let Δ2 := fst (fst p1'.lift.lift); let st2 := snd (fst p1'.lift.lift); let A2 := snd p1'.lift.lift
            let ke2 := fst p2'.lift.lift; let c2 := snd p2'.lift.lift
            let D2 := fst (Obj.div 7 A2); let B2 := snd (Obj.div 7 A2)
            Obj.imp (ValidMotive Δ2 st2 D2 (.bvar 1) (.bvar 0))
              (Obj.conj
                (Obj.imp (flevelT (instT B2 (.bvar 1) zero) (stγ st2) =ₒ lit 1)
                  (BInhabT Δ2 (EvT (krT (instT B2 (.bvar 1) zero) st2) (appTT c2 (.bvar 0)))))
                (Obj.imp (flevelT (instT B2 (.bvar 1) zero) (stγ st2) =ₒ lit 2)
                  (BInhabT Δ2 (EvT (appE (rzT (instT B2 (.bvar 1) zero) st2)
                    (appE (instL1T ke2 (krLevelT (.bvar 1) st2)) (krT (.bvar 1) st2))) (appTT c2 (.bvar 0))))))))) (.sort .zero) := by
    intro Γ'' sp' p1' p2' hsp' hp1' hp2'
    otype
  have hstep_ty : ∀ {Γ'' : List VExpr} {fn sp' p1' p2' : VExpr},
      envM.HasType Γ'' fn rel3Ty → Tm envM Γ'' sp' → Tm envM Γ'' p1' → Tm envM Γ'' p2' →
      envM.HasType Γ'' (∀ₒ a, ∀ₒ ca, ∀ₒ sp_tail,
        let Δ3 := fst (fst p1'.lift.lift.lift); let st3 := snd (fst p1'.lift.lift.lift); let A3 := snd p1'.lift.lift.lift
        let ke3 := fst p2'.lift.lift.lift; let c3 := snd p2'.lift.lift.lift
        let D3 := fst (Obj.div 7 A3); let B3 := snd (Obj.div 7 A3)
        Obj.imp (sp'.lift.lift.lift =ₒ S (pair (pair (.bvar 2) (.bvar 1)) (.bvar 0)))
          (Obj.imp (Obj.mod 7 A3 =ₒ lit 5)
            (Obj.imp (¬ₒ (Case4BaseT A3 =ₒ zero))
              (Obj.imp (ValidSmallArg Δ3 st3 D3 (.bvar 2) (.bvar 1))
                (.app (.app (.app fn.lift.lift.lift (.bvar 0))
                  (pair (pair Δ3 st3) (instT B3 (.bvar 2) zero)))
                  (pair (appE ke3 (argT D3 (.bvar 2) st3)) (appTT c3 (.bvar 1)))))))) (.sort .zero) := by
    intro Γ'' fn sp' p1' p2' hfn hsp' hp1' hp2'
    exact allTy (allTy (allTy (impTy (by otype) (impTy (by otype) (impTy (by otype) (impTy (by otype)
      (hrc (hweak_rel (hweak_rel (hweak_rel hfn))) (by otype) (by otype) (by otype))))))))
  have hext : ∀ {Γ' : List VExpr} {f g sp p1 p2 : VExpr},
      envM.HasType Γ' f rel3Ty → envM.HasType Γ' g rel3Ty → Tm envM Γ' sp → Tm envM Γ' p1 → Tm envM Γ' p2 →
      Thm envM Γ' (∀ₒ e', e' <ₒ sp.lift →ₒ ∀ₒ a', ∀ₒ b',
        .app (.app (.app f.lift.lift.lift e') a') b' ↔ₒ .app (.app (.app g.lift.lift.lift e') a') b') →
      Thm envM Γ' (.app (.app (.app (.app evCase4Step f) sp) p1) p2 ↔ₒ .app (.app (.app (.app evCase4Step g) sp) p1) p2) := by
    intro Γ' f g sp p1 p2 hf hg hsp hp1 hp2 hagree
    have bf := beta_evCase4 hf hsp hp1 hp2; rw [evCase4Body_inst_red] at bf
    have bg := beta_evCase4 hg hsp hp1 hp2; rw [evCase4Body_inst_red] at bg
    have hdir : ∀ {f1 f2 : VExpr}, envM.HasType Γ' f1 rel3Ty → envM.HasType Γ' f2 rel3Ty →
        Thm envM Γ' (∀ₒ e', e' <ₒ sp.lift →ₒ ∀ₒ a', ∀ₒ b',
          .app (.app (.app f1.lift.lift.lift e') a') b' ↔ₒ .app (.app (.app f2.lift.lift.lift e') a') b') →
        Thm envM Γ' ((((evCase4Body.inst f1 3).inst sp 2).inst p1 1).inst p2 0 →ₒ
                     (((evCase4Body.inst f2 3).inst sp 2).inst p1 1).inst p2 0) := fun {f1 f2} hf1 hf2 hag => by
      rw [evCase4Body_inst_red, evCase4Body_inst_red]
      refine Thm.introH (conjTy (hbase_ty hsp hp1 hp2) (hstep_ty hf1 hsp hp1 hp2)) fun h => ?_
      onorm_c at h ⊢
      let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) h
      have hf1_1 : envM.HasType Γ1 f1.lift rel3Ty := hweak_rel hf1
      have hf2_1 : envM.HasType Γ1 f2.lift rel3Ty := hweak_rel hf2
      have hsp_1 : Tm envM Γ1 sp.lift := weakNat hsp
      have hp1_1 : Tm envM Γ1 p1.lift := weakNat hp1
      have hp2_1 : Tm envM Γ1 p2.lift := weakNat hp2
      have hb1_ty := hbase_ty hsp_1 hp1_1 hp2_1
      have hst1_ty := hstep_ty hf1_1 hsp_1 hp1_1 hp2_1
      have hst2_ty := hstep_ty hf2_1 hsp_1 hp1_1 hp2_1
      have h1 := Thm.conjE1 hb1_ty hst1_ty h
      have h2 := Thm.conjE2 hb1_ty hst1_ty h
      dsimp only [Γ1] at h1 h2
      refine Thm.conjI hb1_ty hst2_ty h1 ?_
      ointro_c; ointro_c; ointro_c; ointro_c hS; ointro_c hm5; ointro_c hnc; ointro_c hva
      olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2
      olift_c hag; olift_c hag; olift_c hag; olift_c hag; olift_c hag; olift_c hag; olift_c hag; olift_c hag
      olift_c hS; olift_c hS; olift_c hS; olift_c hm5; olift_c hm5; olift_c hnc
      let Γ8 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hva
      have hr0 := Thm.allE (Thm.allE (Thm.allE h2 (by otype : Tm envM Γ8 (.bvar 6)))
        (by otype : Tm envM Γ8 (.bvar 5))) (by otype : Tm envM Γ8 (.bvar 4))
      onorm_c at hr0
      have hr := (((hr0.mp hS).mp hm5).mp hnc).mp hva
      have hlt : Thm envM Γ8 (.bvar 4 <ₒ sp.lift.lift.lift.lift.lift.lift.lift.lift) := by
        orw_ [hS]
        exact right_lt_succ_pair (pairTy (HasType.bvar (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
          (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))) (HasType.bvar (.succ (.succ (.succ (.succ .zero)))))
      have sa0 := Thm.allE hag (by otype : Tm envM Γ8 (.bvar 4)); onorm_c at sa0
      have sa := Thm.allE (Thm.allE (sa0.mp hlt)
        (by otype : Tm envM Γ8 (pair (pair (fst (fst p1.lift.lift.lift.lift.lift.lift.lift.lift)) (snd (fst p1.lift.lift.lift.lift.lift.lift.lift.lift)))
          (instT (snd (Obj.div 7 (snd p1.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 6) zero))))
        (by otype : Tm envM Γ8 (pair (appE (fst p2.lift.lift.lift.lift.lift.lift.lift.lift)
          (argT (fst (Obj.div 7 (snd p1.lift.lift.lift.lift.lift.lift.lift.lift))) (.bvar 6) (snd (fst p1.lift.lift.lift.lift.lift.lift.lift.lift))))
          (appTT (snd p2.lift.lift.lift.lift.lift.lift.lift.lift) (.bvar 5))))
      onorm_c at sa
      have hf1_8 : envM.HasType Γ8 f1.lift.lift.lift.lift.lift.lift.lift.lift rel3Ty :=
        hweak_rel (hweak_rel (hweak_rel (hweak_rel (hweak_rel (hweak_rel (hweak_rel hf1_1))))))
      have hf2_8 : envM.HasType Γ8 f2.lift.lift.lift.lift.lift.lift.lift.lift rel3Ty :=
        hweak_rel (hweak_rel (hweak_rel (hweak_rel (hweak_rel (hweak_rel (hweak_rel hf2_1))))))
      exact (Thm.iffE1 (hrc hf1_8 (by otype) (by otype) (by otype)) (hrc hf2_8 (by otype) (by otype) (by otype)) sa).mp hr
    have hag_symm : Thm envM Γ' (∀ₒ e', e' <ₒ sp.lift →ₒ ∀ₒ a', ∀ₒ b',
        .app (.app (.app g.lift.lift.lift e') a') b' ↔ₒ .app (.app (.app f.lift.lift.lift e') a') b') := by
      ointro_c; ointro_c hlt; ointro_c; ointro_c
      olift_c hagree; olift_c hagree; olift_c hagree; olift_c hagree; olift_c hlt; olift_c hlt
      let Γ4 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hlt
      have s0 := Thm.allE hagree (by otype : Tm envM Γ4 (.bvar 3)); onorm_c at s0
      have s := Thm.allE (Thm.allE (s0.mp hlt) (by otype : Tm envM Γ4 (.bvar 1))) (by otype : Tm envM Γ4 (.bvar 0))
      onorm_c at s
      have hf4 : envM.HasType Γ4 (.app (.app (.app f.lift.lift.lift.lift (.bvar 3)) (.bvar 1)) (.bvar 0)) (.sort .zero) :=
        hrc (hweak_rel (hweak_rel (hweak_rel (hweak_rel hf)))) (HasType.bvar (.succ (.succ (.succ .zero)))) (HasType.bvar (.succ .zero)) (HasType.bvar .zero)
      have hg4 : envM.HasType Γ4 (.app (.app (.app g.lift.lift.lift.lift (.bvar 3)) (.bvar 1)) (.bvar 0)) (.sort .zero) :=
        hrc (hweak_rel (hweak_rel (hweak_rel (hweak_rel hg)))) (HasType.bvar (.succ (.succ (.succ .zero)))) (HasType.bvar (.succ .zero)) (HasType.bvar .zero)
      exact Thm.iffI hg4 hf4 (Thm.iffE2 hf4 hg4 s) (Thm.iffE1 hf4 hg4 s)
    have h1 := hdir hf hg hagree
    have h2 := hdir hg hf hag_symm
    rw [evCase4Body_inst_red, evCase4Body_inst_red] at h1 h2
    have hty_bf := conjTy (hbase_ty hsp hp1 hp2) (hstep_ty hf hsp hp1 hp2)
    have hty_bg := conjTy (hbase_ty hsp hp1 hp2) (hstep_ty hg hsp hp1 hp2)
    have hmid := Thm.iffI hty_bf hty_bg h1 h2
    exact iff_trans_m (hstep_app_ty hf hsp hp1 hp2) hty_bf (hstep_app_ty hg hsp hp1 hp2) bf
      (iff_trans_m hty_bf hty_bg (hstep_app_ty hg hsp hp1 hp2) hmid
        (iff_symm_m (hstep_app_ty hg hsp hp1 hp2) hty_bg bg))
  have hp1_ty := pairTy (pairTy hΔ hst) hA
  have hp2_ty := pairTy hke hc
  have hu := srecProp_unfold inert_evCase4Step evCase4Step_ty hext hsp hp1_ty hp2_ty
  have hlam0 := srecPropLam_ty (env := envM) (Γ := Γ) evCase4Step_ty
  have b1 := beta_evCase4 hlam0 hsp hp1_ty hp2_ty
  rw [evCase4Body_inst_red] at b1
  have hty_blam := conjTy (hbase_ty hsp hp1_ty hp2_ty) (hstep_ty hlam0 hsp hp1_ty hp2_ty)
  have hu' := iff_trans_m (EvCase4AtTy hsp hΔ hst hA hke hc) (hstep_app_ty hlam0 hsp hp1_ty hp2_ty) hty_blam hu b1
  have hlam : ∀ {Γ'' : List VExpr} {sp' Δ' st' A' ke' c' : VExpr},
      Tm envM Γ'' sp' → Tm envM Γ'' Δ' → Tm envM Γ'' st' → Tm envM Γ'' A' → Tm envM Γ'' ke' → Tm envM Γ'' c' →
      Thm envM Γ'' (.app (.app (.app (srecPropLam evCase4Step) sp') (pair (pair Δ' st') A')) (pair ke' c') ↔ₒ EvCase4At sp' Δ' st' A' ke' c') := by
    intro Γ'' sp' Δ' st' A' ke' c' hsp' hΔ' hst' hA' hke' hc'
    have hq1 := pairTy (pairTy hΔ' hst') hA'
    have hq2 := pairTy hke' hc'
    have h1 := IsDefEq.beta (.lam Obj.natT (.lam Obj.natT (srecProp_ty evCase4Step_ty (HasType.bvar (.succ (.succ .zero))) (HasType.bvar (.succ .zero)) (HasType.bvar .zero)))) hsp'
    simp only [VExpr.inst, nat_inst, srecProp_inst inert_evCase4Step, instVar, Nat.lt_irrefl, Nat.lt_succ_self,
      Nat.zero_lt_succ, ite_true, ite_false] at h1
    have hsp2 : Tm envM (nat :: nat :: Γ'') (sp'.liftN 2 0) := by
      simpa only [VExpr.lift, VExpr.liftN_liftN] using weakNat (B := nat) (weakNat (B := nat) hsp')
    have h2 := (IsDefEq.appDF h1 hq1).trans (IsDefEq.beta (.lam Obj.natT (srecProp_ty evCase4Step_ty hsp2 (HasType.bvar (.succ .zero)) (HasType.bvar .zero))) hq1)
    simp only [VExpr.inst, nat_inst, srecProp_inst inert_evCase4Step, instVar,
      inst_liftN_hi_eq_m sp' (pair (pair Δ' st') A') 1 0 1 (Nat.zero_le _) (by omega),
      Nat.lt_irrefl, Nat.zero_lt_succ, ite_true, ite_false] at h2
    have h3 := (IsDefEq.appDF h2 hq2).trans (IsDefEq.beta (srecProp_ty evCase4Step_ty (weakNat hsp') (weakNat hq1) (HasType.bvar .zero)) hq2)
    have hinst_a : (sp'.liftN 1 0).inst (pair ke' c') 0 = sp' := inst_lift (e1 := sp') (e2 := pair ke' c')
    have hinst_b : ((pair (pair Δ' st') A').liftN (0 + 1) 0).inst (pair ke' c') 0 = pair (pair Δ' st') A' := by
      simpa only [Nat.zero_add] using inst_lift (e1 := pair (pair Δ' st') A') (e2 := pair ke' c')
    simp only [VExpr.inst, srecProp_inst inert_evCase4Step, instVar, hinst_a, hinst_b, Nat.lt_irrefl, ite_true, ite_false, VExpr.liftN_zero] at h3
    have htyL := hrc (srecPropLam_ty evCase4Step_ty) hsp' hq1 hq2
    exact Thm.iffI htyL (EvCase4AtTy hsp' hΔ' hst' hA' hke' hc')
      (Thm.introH htyL fun hh => by obtain ⟨t, ht⟩ := hh; exact ⟨t, .defeqDF h3.weak ht⟩)
      (Thm.introH (EvCase4AtTy hsp' hΔ' hst' hA' hke' hc') fun hh => by obtain ⟨t, ht⟩ := hh; exact ⟨t, .defeqDF h3.symm.weak ht⟩)
  have hfold : Thm envM Γ (
      ((((evCase4Body.inst (srecPropLam evCase4Step) 3).inst sp 2).inst (pair (pair Δ st) A) 1).inst (pair ke c) 0) ↔ₒ
      ((sp =ₒ zero →ₒ Case4BaseT A =ₒ zero →ₒ
        ∀ₒ P, ∀ₒ cP,
          ValidMotive Δ.lift.lift st.lift.lift (fst (Obj.div 7 A.lift.lift)) P cP →ₒ
          (flevelT (instT (snd (Obj.div 7 A.lift.lift)) P zero) (stγ st.lift.lift) =ₒ lit 1 →ₒ
            BInhabT Δ.lift.lift (EvT (krT (instT (snd (Obj.div 7 A.lift.lift)) P zero) st.lift.lift) (appTT c.lift.lift cP))) ∧ₒ
          (flevelT (instT (snd (Obj.div 7 A.lift.lift)) P zero) (stγ st.lift.lift) =ₒ lit 2 →ₒ
            BInhabT Δ.lift.lift (EvT (appE (rzT (instT (snd (Obj.div 7 A.lift.lift)) P zero) st.lift.lift)
              (appE (instL1T ke.lift.lift (krLevelT P st.lift.lift)) (krT P st.lift.lift))) (appTT c.lift.lift cP)))) ∧ₒ
       (∀ₒ a, ∀ₒ ca, ∀ₒ sp_tail,
          sp.lift.lift.lift =ₒ S (pair (pair a ca) sp_tail) →ₒ
          Obj.mod 7 A.lift.lift.lift =ₒ lit 5 →ₒ
          ¬ₒ (Case4BaseT A.lift.lift.lift =ₒ zero) →ₒ
          ValidSmallArg Δ.lift.lift.lift st.lift.lift.lift (fst (Obj.div 7 A.lift.lift.lift)) a ca →ₒ
          EvCase4At sp_tail Δ.lift.lift.lift st.lift.lift.lift
            (instT (snd (Obj.div 7 A.lift.lift.lift)) a zero)
            (appE ke.lift.lift.lift (argT (fst (Obj.div 7 A.lift.lift.lift)) a st.lift.lift.lift))
            (appTT c.lift.lift.lift ca)))) := by
    rw [evCase4Body_inst_red]
    refine Thm.iffI hty_blam (by otype) ?_ ?_
    · refine Thm.introH hty_blam fun h => ?_
      onorm_c at h ⊢
      let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) h
      have hlam1 : envM.HasType Γ1 (srecPropLam evCase4Step).lift rel3Ty := hweak_rel hlam0
      have hsp1 : Tm envM Γ1 sp.lift := weakNat hsp
      have hp1_1 : Tm envM Γ1 (pair (pair Δ st) A).lift := weakNat hp1_ty
      have hp2_1 : Tm envM Γ1 (pair ke c).lift := weakNat hp2_ty
      have hb1_ty := hbase_ty hsp1 hp1_1 hp2_1
      have hst1_ty := hstep_ty hlam1 hsp1 hp1_1 hp2_1
      have h1 := Thm.conjE1 hb1_ty hst1_ty h
      have h2 := Thm.conjE2 hb1_ty hst1_ty h
      dsimp only [Γ1] at h1 h2
      refine Thm.conjI (by otype) (by otype) ?_ ?_
      · onorm_c at h1; orw_ [fst_pair, snd_pair, fst_pair, snd_pair, fst_pair, snd_pair] at h1; exact h1
      · ointro_c; ointro_c; ointro_c; ointro_c hS; ointro_c hm5; ointro_c hnc; ointro_c hva
        olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2
        olift_c hS; olift_c hS; olift_c hS; olift_c hm5; olift_c hm5; olift_c hnc
        let Γ8 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hva
        have hΔ8 : Tm envM Γ8 Δ.lift.lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hΔ)))))))
        have hst8 : Tm envM Γ8 st.lift.lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hst)))))))
        have hA8 : Tm envM Γ8 A.lift.lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hA)))))))
        have hke8 : Tm envM Γ8 ke.lift.lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hke)))))))
        have hc8 : Tm envM Γ8 c.lift.lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hc)))))))
        have hp1_8 : Tm envM Γ8 (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift) :=
          pairTy (pairTy hΔ8 hst8) hA8
        have hp2_8 : Tm envM Γ8 (pair ke.lift.lift.lift.lift.lift.lift.lift.lift c.lift.lift.lift.lift.lift.lift.lift.lift) := pairTy hke8 hc8
        have hΔ_eq : Thm envM Γ8 (fst (fst (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift)) =ₒ Δ.lift.lift.lift.lift.lift.lift.lift.lift) := by
          orw_ [fst_pair (pairTy hΔ8 hst8) hA8, fst_pair hΔ8 hst8]
        have hst_eq : Thm envM Γ8 (snd (fst (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift)) =ₒ st.lift.lift.lift.lift.lift.lift.lift.lift) := by
          orw_ [fst_pair (pairTy hΔ8 hst8) hA8, snd_pair hΔ8 hst8]
        have hA_eq : Thm envM Γ8 (snd (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift) =ₒ A.lift.lift.lift.lift.lift.lift.lift.lift) :=
          snd_pair (pairTy hΔ8 hst8) hA8
        have hke_eq : Thm envM Γ8 (fst (pair ke.lift.lift.lift.lift.lift.lift.lift.lift c.lift.lift.lift.lift.lift.lift.lift.lift) =ₒ ke.lift.lift.lift.lift.lift.lift.lift.lift) :=
          fst_pair hke8 hc8
        have hc_eq : Thm envM Γ8 (snd (pair ke.lift.lift.lift.lift.lift.lift.lift.lift c.lift.lift.lift.lift.lift.lift.lift.lift) =ₒ c.lift.lift.lift.lift.lift.lift.lift.lift) :=
          snd_pair hke8 hc8
        have hr0 := Thm.allE (Thm.allE (Thm.allE h2 (HasType.bvar (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
          (HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))) (HasType.bvar (.succ (.succ (.succ (.succ .zero)))))
        onorm_c at hr0
        have hm5_p : Thm envM Γ8 (Obj.mod 7 (snd (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift)) =ₒ lit 5) := by
          orw_ [hA_eq]; exact hm5
        have hnc_p : Thm envM Γ8 (¬ₒ (Case4BaseT (snd (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift)) =ₒ zero)) := by
          orw_ [hA_eq]; exact hnc
        have hva_p : Thm envM Γ8 (ValidSmallArg
            (fst (fst (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift)))
            (snd (fst (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift)))
            (fst (Obj.div 7 (snd (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift))))
            (.bvar 6) (.bvar 5)) := by
          orw_ [hΔ_eq, hst_eq, hA_eq]; exact hva
        have hr := (((hr0.mp hS).mp hm5_p).mp hnc_p).mp hva_p
        have hb6 : Tm envM Γ8 (.bvar 6) := HasType.bvar (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
        have hb5 : Tm envM Γ8 (.bvar 5) := HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero)))))
        have hb4 : Tm envM Γ8 (.bvar 4) := HasType.bvar (.succ (.succ (.succ (.succ .zero))))
        have hΔp := fstTy' (fstTy' hp1_8); have hstp := sndTy' (fstTy' hp1_8); have hAp := sndTy' hp1_8
        have hkep := fstTy' hp2_8; have hcp := sndTy' hp2_8
        have hBp := instTTy (sndTy' (div7Ty' hAp)) hb6 Obj.zeroTy
        have hke_ap := appETy hkep (argTTy (fstTy' (div7Ty' hAp)) hb6 hstp)
        have hc_ap := appTTTy hcp hb5
        have hr_n : Thm envM Γ8 (.app (.app (.app (srecPropLam evCase4Step) (.bvar 4))
            (pair (pair (fst (fst (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift)))
              (snd (fst (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift))))
              (instT (snd (Obj.div 7 (snd (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift)))) (.bvar 6) zero)))
            (pair (appE (fst (pair ke.lift.lift.lift.lift.lift.lift.lift.lift c.lift.lift.lift.lift.lift.lift.lift.lift))
                (argT (fst (Obj.div 7 (snd (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift)))) (.bvar 6)
                  (snd (fst (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift)))))
              (appTT (snd (pair ke.lift.lift.lift.lift.lift.lift.lift.lift c.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 5)))) :=
          hr.cast (by simp only [VExpr.lift, srecPropLam_liftN inert_evCase4Step, obj_simp])
        have hl := hlam hb4 hΔp hstp hBp hke_ap hc_ap
        have hev := (Thm.iffE1 (hrc (srecPropLam_ty evCase4Step_ty) hb4 (pairTy (pairTy hΔp hstp) hBp) (pairTy hke_ap hc_ap))
          (EvCase4AtTy hb4 hΔp hstp hBp hke_ap hc_ap) hl).mp hr_n
        orw_ [hΔ_eq, hst_eq, hA_eq, hke_eq, hc_eq] at hev
        exact hev
    · refine Thm.introH (by otype) fun h => ?_
      onorm_c at h ⊢
      let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) h
      have hlam1 : envM.HasType Γ1 (srecPropLam evCase4Step).lift rel3Ty := hweak_rel hlam0
      have hsp1 : Tm envM Γ1 sp.lift := weakNat hsp
      have hp1_1 : Tm envM Γ1 (pair (pair Δ st) A).lift := weakNat hp1_ty
      have hp2_1 : Tm envM Γ1 (pair ke c).lift := weakNat hp2_ty
      have hb1_ty := hbase_ty hsp1 hp1_1 hp2_1
      have hst1_ty := hstep_ty hlam1 hsp1 hp1_1 hp2_1
      have h1 := Thm.conjE1 (by otype) (by otype) h
      have h2 := Thm.conjE2 (by otype) (by otype) h
      refine Thm.conjI hb1_ty hst1_ty ?_ ?_
      · orw_ [fst_pair, snd_pair, fst_pair, snd_pair, fst_pair, snd_pair]; exact h1
      · ointro_c; ointro_c; ointro_c; ointro_c hS; ointro_c hm5; ointro_c hnc; ointro_c hva
        olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2; olift_c h2
        olift_c hS; olift_c hS; olift_c hS; olift_c hm5; olift_c hm5; olift_c hnc
        let Γ8 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hva
        have hΔ8 : Tm envM Γ8 Δ.lift.lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hΔ)))))))
        have hst8 : Tm envM Γ8 st.lift.lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hst)))))))
        have hA8 : Tm envM Γ8 A.lift.lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hA)))))))
        have hke8 : Tm envM Γ8 ke.lift.lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hke)))))))
        have hc8 : Tm envM Γ8 c.lift.lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hc)))))))
        have hp1_8 : Tm envM Γ8 (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift) :=
          pairTy (pairTy hΔ8 hst8) hA8
        have hp2_8 : Tm envM Γ8 (pair ke.lift.lift.lift.lift.lift.lift.lift.lift c.lift.lift.lift.lift.lift.lift.lift.lift) := pairTy hke8 hc8
        have hΔ_eq : Thm envM Γ8 (fst (fst (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift)) =ₒ Δ.lift.lift.lift.lift.lift.lift.lift.lift) := by
          orw_ [fst_pair (pairTy hΔ8 hst8) hA8, fst_pair hΔ8 hst8]
        have hst_eq : Thm envM Γ8 (snd (fst (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift)) =ₒ st.lift.lift.lift.lift.lift.lift.lift.lift) := by
          orw_ [fst_pair (pairTy hΔ8 hst8) hA8, snd_pair hΔ8 hst8]
        have hA_eq : Thm envM Γ8 (snd (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift) =ₒ A.lift.lift.lift.lift.lift.lift.lift.lift) :=
          snd_pair (pairTy hΔ8 hst8) hA8
        have hke_eq : Thm envM Γ8 (fst (pair ke.lift.lift.lift.lift.lift.lift.lift.lift c.lift.lift.lift.lift.lift.lift.lift.lift) =ₒ ke.lift.lift.lift.lift.lift.lift.lift.lift) :=
          fst_pair hke8 hc8
        have hc_eq : Thm envM Γ8 (snd (pair ke.lift.lift.lift.lift.lift.lift.lift.lift c.lift.lift.lift.lift.lift.lift.lift.lift) =ₒ c.lift.lift.lift.lift.lift.lift.lift.lift) :=
          snd_pair hke8 hc8
        orw_ [hA_eq] at hm5; orw_ [hA_eq] at hnc; orw_ [hΔ_eq, hst_eq, hA_eq] at hva
        have hb6 : Tm envM Γ8 (.bvar 6) := HasType.bvar (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
        have hb5 : Tm envM Γ8 (.bvar 5) := HasType.bvar (.succ (.succ (.succ (.succ (.succ .zero)))))
        have hb4 : Tm envM Γ8 (.bvar 4) := HasType.bvar (.succ (.succ (.succ (.succ .zero))))
        have hr0 := Thm.allE (Thm.allE (Thm.allE h2 hb6) hb5) hb4
        onorm_c at hr0
        have hr := (((hr0.mp hS).mp hm5).mp hnc).mp hva
        have hΔp := fstTy' (fstTy' hp1_8); have hstp := sndTy' (fstTy' hp1_8); have hAp := sndTy' hp1_8
        have hkep := fstTy' hp2_8; have hcp := sndTy' hp2_8
        have hBp := instTTy (sndTy' (div7Ty' hAp)) hb6 Obj.zeroTy
        have hke_ap := appETy hkep (argTTy (fstTy' (div7Ty' hAp)) hb6 hstp)
        have hc_ap := appTTTy hcp hb5
        have hr_p : Thm envM Γ8 (EvCase4At (.bvar 4)
            (fst (fst (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift)))
            (snd (fst (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift)))
            (instT (snd (Obj.div 7 (snd (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift)))) (.bvar 6) zero)
            (appE (fst (pair ke.lift.lift.lift.lift.lift.lift.lift.lift c.lift.lift.lift.lift.lift.lift.lift.lift))
              (argT (fst (Obj.div 7 (snd (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift)))) (.bvar 6)
                (snd (fst (pair (pair Δ.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift) A.lift.lift.lift.lift.lift.lift.lift.lift)))))
            (appTT (snd (pair ke.lift.lift.lift.lift.lift.lift.lift.lift c.lift.lift.lift.lift.lift.lift.lift.lift)) (.bvar 5))) := by
          orw_ [hΔ_eq, hst_eq, hA_eq, hke_eq, hc_eq]; exact hr
        have hl := hlam hb4 hΔp hstp hBp hke_ap hc_ap
        exact ((Thm.iffE2 (hrc (srecPropLam_ty evCase4Step_ty) hb4 (pairTy (pairTy hΔp hstp) hBp) (pairTy hke_ap hc_ap))
          (EvCase4AtTy hb4 hΔp hstp hBp hke_ap hc_ap) hl).mp hr_p).cast
          (by simp only [VExpr.lift, srecPropLam_liftN inert_evCase4Step, obj_simp])
  rw [evCase4Body_inst_red] at hfold
  exact iff_trans_m (EvCase4AtTy hsp hΔ hst hA hke hc) hty_blam (by otype) hu' hfold

/-- Full Case-4 realizability: `EvCase4At` holds at every spine `sp` in every hygienic prefix extension `(m, Δ', st')`. -/
noncomputable def EvCase4OK (Δ e A st c : VExpr) : VExpr :=
  ∀ₒ m, ∀ₒ Δ', ∀ₒ st',
    PrefixLiftRel m Δ.lift.lift.lift Δ' st.lift.lift.lift st' →ₒ
    CtxHygieneT Δ' →ₒ
    ∀ₒ sp, EvCase4At sp Δ' st' (liftT m A.lift.lift.lift.lift zero)
      (liftT m (krT e.lift.lift.lift.lift st.lift.lift.lift.lift) zero) (liftT m c.lift.lift.lift.lift zero)

@[obj_simp] theorem EvCase4OK_liftN {Δ e A st c : VExpr} {m k : Nat} :
    (EvCase4OK Δ e A st c).liftN m k =
      EvCase4OK (Δ.liftN m k) (e.liftN m k) (A.liftN m k) (st.liftN m k) (c.liftN m k) := by
  have h3 : 3 < k + 1 + 1 + 1 + 1 := by omega
  simp only [EvCase4OK, obj_simp, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, h3, ite_true]

@[obj_simp] theorem EvCase4OK_inst {Δ e A st c x : VExpr} {k : Nat} :
    (EvCase4OK Δ e A st c).inst x k =
      EvCase4OK (Δ.inst x k) (e.inst x k) (A.inst x k) (st.inst x k) (c.inst x k) := by
  have h3 : 3 < k + 1 + 1 + 1 + 1 := by omega
  simp only [EvCase4OK, obj_simp, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, h3, ite_true]

theorem EvCase4OKTy {Γ : List VExpr} {Δ e A st c : VExpr}
    (hΔ : Tm envM Γ Δ) (he : Tm envM Γ e) (hA : Tm envM Γ A) (hst : Tm envM Γ st) (hc : Tm envM Γ c) :
    envM.HasType Γ (EvCase4OK Δ e A st c) (.sort .zero) := by
  unfold EvCase4OK; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine EvCase4OKTy ?_ ?_ ?_ ?_ ?_) <;> otype))

/-- Combined realizability invariant for `e : A` with code `c` in `(Δ, st)`. -/
noncomputable def EvCasesOK (Δ e A st c : VExpr) : VExpr :=
  EvCasesSmallOK Δ e A st c ∧ₒ
  (flevelT A (stγ st) =ₒ lit 2 →ₒ zero <ₒ isLargeT A (stγ st) →ₒ EvCase4OK Δ e A st c)

@[obj_simp] theorem EvCasesOK_liftN {Δ e A st c : VExpr} {m k : Nat} :
    (EvCasesOK Δ e A st c).liftN m k =
      EvCasesOK (Δ.liftN m k) (e.liftN m k) (A.liftN m k) (st.liftN m k) (c.liftN m k) := by
  simp only [EvCasesOK, obj_simp]

@[obj_simp] theorem EvCasesOK_inst {Δ e A st c x : VExpr} {k : Nat} :
    (EvCasesOK Δ e A st c).inst x k =
      EvCasesOK (Δ.inst x k) (e.inst x k) (A.inst x k) (st.inst x k) (c.inst x k) := by
  simp only [EvCasesOK, obj_simp]

theorem EvCasesOKTy {Γ : List VExpr} {Δ e A st c : VExpr}
    (hΔ : Tm envM Γ Δ) (he : Tm envM Γ e) (hA : Tm envM Γ A) (hst : Tm envM Γ st) (hc : Tm envM Γ c) :
    envM.HasType Γ (EvCasesOK Δ e A st c) (.sort .zero) := by
  unfold EvCasesOK; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine EvCasesOKTy ?_ ?_ ?_ ?_ ?_) <;> otype))

/-- Full environment relation for `ev_sound_obj`: type-level `TypeEnvRelFull`, `EnvNonBasePos`, `EnvSmallTyOK`,
    target code typing `CtxNatCodeT Δ ρ`, length agreement `lenListT ρ = lenListT g`, and per-variable realizability `EvCasesOK`. -/
noncomputable def EvEnvRel (Δ g γ θ sh st ρ : VExpr) : VExpr :=
  TypeEnvRelFull Δ g γ θ sh st ∧ₒ
  EnvNonBasePos g θ sh st ∧ₒ
  EnvSmallTyOK Δ g θ sh st ∧ₒ
  CtxNatCodeT Δ ρ ∧ₒ
  lenListT ρ =ₒ lenListT g ∧ₒ
  (∀ₒ i, ∀ₒ A, lookT g.lift.lift i =ₒ S A →ₒ
    EvCasesOK Δ.lift.lift (nthBvarT i θ.lift.lift sh.lift.lift)
      (parSubT θ.lift.lift sh.lift.lift A) st.lift.lift (nthExprT i ρ.lift.lift zero))

@[obj_simp] theorem EvEnvRel_liftN {Δ g γ θ sh st ρ : VExpr} {m k : Nat} :
    (EvEnvRel Δ g γ θ sh st ρ).liftN m k =
      EvEnvRel (Δ.liftN m k) (g.liftN m k) (γ.liftN m k) (θ.liftN m k) (sh.liftN m k) (st.liftN m k) (ρ.liftN m k) := by
  simp only [EvEnvRel, obj_simp, VExpr_lift_nr, liftN_lift_succ,
    VExpr.liftN, liftVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

@[obj_simp] theorem EvEnvRel_inst {Δ g γ θ sh st ρ x : VExpr} {k : Nat} :
    (EvEnvRel Δ g γ θ sh st ρ).inst x k =
      EvEnvRel (Δ.inst x k) (g.inst x k) (γ.inst x k) (θ.inst x k) (sh.inst x k) (st.inst x k) (ρ.inst x k) := by
  simp only [EvEnvRel, obj_simp, VExpr_lift_nr, inst_lift_succ,
    VExpr.inst, instVar, Nat.zero_lt_succ, Nat.succ_lt_succ, ite_true]

theorem EvEnvRelTy {Γ : List VExpr} {Δ g γ θ sh st ρ : VExpr}
    (hΔ : Tm envM Γ Δ) (hg : Tm envM Γ g) (hγ : Tm envM Γ γ) (hθ : Tm envM Γ θ)
    (hsh : Tm envM Γ sh) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ) :
    envM.HasType Γ (EvEnvRel Δ g γ θ sh st ρ) (.sort .zero) := by
  unfold EvEnvRel; otype

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine EvEnvRelTy ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> otype))

/-! #### 2.5 Transport (`EvalSubT`) and Lifting (`PrefixLiftRel`) of Realizability Invariants -/

theorem BInhabT_EvalSub_EvCasesSmallOK {Γ : List VExpr} {Δ e1 e2 A st c1 c2 : VExpr}
    (hΔ : Tm envM Γ Δ) (he1 : Tm envM Γ e1) (he2 : Tm envM Γ e2) (hA : Tm envM Γ A)
    (hst : Tm envM Γ st) (hc1 : Tm envM Γ c1) (hc2 : Tm envM Γ c2)
    (hbA : Thm envM Γ (BaseTyOK Δ A st))
    (hkr : Thm envM Γ (KrCasesOK Δ e1 e2 A st))
    (hdc1 : Thm envM Γ (BDeriv natT Δ c1 c1 natCode))
    (hdc2 : Thm envM Γ (BDeriv natT Δ c2 c2 natCode))
    (hsub : Thm envM Γ (BInhabT Δ (EvalSubT c1 c2)))
    (hev : Thm envM Γ (EvCasesSmallOK Δ e2 A st c2)) :
    Thm envM Γ (EvCasesSmallOK Δ e1 A st c1) := by
  unfold EvCasesSmallOK at hev ⊢
  unfold BaseTyOK at hbA; unfold KrCasesOK at hkr
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · ointro_c hf1; olift_c hbA; olift_c hdc1; olift_c hdc2; olift_c hsub; olift_c hev
    have hdP := (Thm.conjE1 (by otype) (by otype) hbA).mp hf1
    have hev2 := (Thm.conjE1 (by otype) (by otype) hev).mp hf1
    exact BInhabT_EvalSub_Ev (by otype) (by otype) (by otype) (by otype) hdP hdc1 hdc2 hsub hev2
  · ointro_c hf2; ointro_c hsm
    olift_c hbA; olift_c hbA; olift_c hkr; olift_c hkr
    olift_c hdc1; olift_c hdc1; olift_c hdc2; olift_c hdc2
    olift_c hsub; olift_c hsub; olift_c hev; olift_c hev; olift_c hf2
    have hex := ((Thm.conjE2 (by otype) (by otype) hbA).mp hf2).mp hsm
    have hk2 := ((Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkr)).mp hf2).mp hsm
    unfold KrCase2OK at hk2
    have hkeq := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk2)
    have hev2 := ((Thm.conjE2 (by otype) (by otype) hev).mp hf2).mp hsm
    refine Thm.exEHT (by otype) (by otype) hex (fun _ hw => ?_)
    onorm_c at hw ⊢; olift_c hkeq; olift_c hkeq; olift_c hdc1; olift_c hdc1; olift_c hdc2; olift_c hdc2; olift_c hsub; olift_c hsub; olift_c hev2; olift_c hev2
    have hdr := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw)
    have happ12 := bcongr_ty (instT_closed_expr predTy 0 closed_predTy (by otype) Obj.zeroTy (le_refl Obj.zeroTy))
      (BDeriv.appDF (by otype) (by otype) predTyCodeTy (by otype) (by otype) (by otype) (by otype) hdr hkeq)
    have happ11 := BDeriv.trans (by otype) (by otype) (by otype) (by otype) predTyCodeTy happ12
      (BDeriv.symm (by otype) (by otype) (by otype) predTyCodeTy happ12)
    have hev2' := BInhabT_Ev_defeq (by otype) (by otype) (by otype) (by otype) (by otype)
      (BDeriv.symm (by otype) (by otype) (by otype) predTyCodeTy happ12) hdc2 hev2
    exact BInhabT_EvalSub_Ev (by otype) (by otype) (by otype) (by otype) happ11 hdc1 hdc2 hsub hev2'

private theorem fst_div7_recTyT {Γ : List VExpr} {u : VExpr} (hu : Tm envM Γ u) :
    Thm envM Γ (fst (Obj.div 7 (recTyT u)) =ₒ motiveTyT u) :=
  fst_div7_pi (motiveTyT_ty hu) (piETy (numTTy _) (piETy (numTTy _) (piETy (numTTy _) (numTTy _))))

private theorem fst_div7_iotaZeroTyT {Γ : List VExpr} {u : VExpr} (hu : Tm envM Γ u) :
    Thm envM Γ (fst (Obj.div 7 (iotaZeroTyT u)) =ₒ motiveTyT u) :=
  fst_div7_pi (motiveTyT_ty hu) (piETy (numTTy _) (piETy (numTTy _) (numTTy _)))

private theorem fst_div7_iotaSuccTyT {Γ : List VExpr} {u : VExpr} (hu : Tm envM Γ u) :
    Thm envM Γ (fst (Obj.div 7 (iotaSuccTyT u)) =ₒ motiveTyT u) :=
  fst_div7_pi (motiveTyT_ty hu) (piETy (numTTy _) (piETy (numTTy _) (piETy (numTTy _) (numTTy _))))

private theorem recTyT_pi_eq {Γ : List VExpr} {u : VExpr} (hu : Tm envM Γ u) :
    Thm envM Γ (recTyT u =ₒ piE (motiveTyT u) (snd (Obj.div 7 (recTyT u)))) := by
  have hm := motiveTyT_ty hu
  have hb := piETy (env := envM) (Γ := Γ) (numTTy (encExpr zeroTy))
    (piETy (numTTy (encExpr succTy)) (piETy (numTTy (encExpr nat)) (numTTy (encExpr (.app (.bvar 3) (.bvar 0))))))
  have hs := snd_div7_pi hm hb
  exact piE_congr hm hm hb (sndTy' (div7Ty' (piETy hm hb))) (Thm.refl hm)
    (Thm.symm (sndTy' (div7Ty' (piETy hm hb))) hb hs)

private theorem iotaZeroTyT_pi_eq {Γ : List VExpr} {u : VExpr} (hu : Tm envM Γ u) :
    Thm envM Γ (iotaZeroTyT u =ₒ piE (motiveTyT u) (snd (Obj.div 7 (iotaZeroTyT u)))) := by
  have hm := motiveTyT_ty hu
  have hb := piETy (env := envM) (Γ := Γ) (numTTy (encExpr zeroTy))
    (piETy (numTTy (encExpr succTy)) (numTTy (encExpr (.app (.bvar 2) Incomplete.zero))))
  have hs := snd_div7_pi hm hb
  exact piE_congr hm hm hb (sndTy' (div7Ty' (piETy hm hb))) (Thm.refl hm)
    (Thm.symm (sndTy' (div7Ty' (piETy hm hb))) hb hs)

private theorem iotaSuccTyT_pi_eq {Γ : List VExpr} {u : VExpr} (hu : Tm envM Γ u) :
    Thm envM Γ (iotaSuccTyT u =ₒ piE (motiveTyT u) (snd (Obj.div 7 (iotaSuccTyT u)))) := by
  have hm := motiveTyT_ty hu
  have hb := piETy (env := envM) (Γ := Γ) (numTTy (encExpr zeroTy))
    (piETy (numTTy (encExpr succTy)) (piETy (numTTy (encExpr nat)) (numTTy (encExpr (.app (.bvar 3) (.app Incomplete.succ (.bvar 0)))))))
  have hs := snd_div7_pi hm hb
  exact piE_congr hm hm hb (sndTy' (div7Ty' (piETy hm hb))) (Thm.refl hm)
    (Thm.symm (sndTy' (div7Ty' (piETy hm hb))) hb hs)

theorem Case4BaseT_dom_eq {Γ : List VExpr} {A : VExpr}
    (hA : Tm envM Γ A) (hcb : Thm envM Γ (Case4BaseT A =ₒ zero)) :
    Thm envM Γ (fst (Obj.div 7 A) =ₒ motiveTyT (Obj.div 7 (snd (Obj.div 7 (fst (Obj.div 7 A)))))) := by
  obtain ⟨_, _, hdisj⟩ := Case4BaseT_elim hA hcb
  refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
    (fun hrec => by
      onorm_c at hrec ⊢
      let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hrec
      have hA1 : Tm envM Γ1 A.lift := weakNat hA
      have h1 := fst_div7_recTyT (div7Ty' (sndTy' (div7Ty' (fstTy' (div7Ty' hA1)))))
      orw_ [← hrec] at h1; exact h1)
    (fun hrest => by
      onorm_c at hrest ⊢
      refine Thm.disjEH (by otype) (by otype) (by otype) hrest
        (fun hiz => by
          onorm_c at hiz ⊢
          let Γ2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hiz
          have hA2 : Tm envM Γ2 A.lift.lift := weakNat (weakNat hA)
          have h1 := fst_div7_iotaZeroTyT (div7Ty' (sndTy' (div7Ty' (fstTy' (div7Ty' hA2)))))
          orw_ [← hiz] at h1; exact h1)
        (fun his => by
          onorm_c at his ⊢
          let Γ2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) his
          have hA2 : Tm envM Γ2 A.lift.lift := weakNat (weakNat hA)
          have h1 := fst_div7_iotaSuccTyT (div7Ty' (sndTy' (div7Ty' (fstTy' (div7Ty' hA2)))))
          orw_ [← his] at h1; exact h1))

theorem Case4BaseT_instL1T_krT_pi {Γ : List VExpr} {A st v : VExpr}
    (hA : Tm envM Γ A) (hst : Tm envM Γ st) (hv : Tm envM Γ v)
    (hcb : Thm envM Γ (Case4BaseT A =ₒ zero)) :
    Thm envM Γ (instL1T (krT A st) v =ₒ
      piE (motiveTyT v) (snd (Obj.div 7 (instL1T (krT A st) v)))) := by
  obtain ⟨_, hu2, hdisj⟩ := Case4BaseT_elim hA hcb
  refine Thm.disjEH (by otype) (by otype) (by otype) hdisj
    (fun hrec => by
      olift_c hu2; onorm_c at hrec
      let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hrec
      have h1 : Thm envM Γ1 (instL1T (krT A.lift st.lift) v.lift =ₒ recTyT v.lift) := by
        orw_ [hrec, krT_recTyT_u2 (by otype) (by otype) hu2, instL1T_recTyT_param0 (by otype)]
      orw_ [h1]; exact recTyT_pi_eq (weakNat hv))
    (fun hrest => by
      olift_c hu2; onorm_c at hrest
      refine Thm.disjEH (by otype) (by otype) (by otype) hrest
        (fun hiz => by
          olift_c hu2; onorm_c at hiz
          let Γ2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hiz
          have h1 : Thm envM Γ2 (instL1T (krT A.lift.lift st.lift.lift) v.lift.lift =ₒ iotaZeroTyT v.lift.lift) := by
            orw_ [hiz, krT_iotaZeroTyT_u2 (by otype) (by otype) hu2, instL1T_iotaZeroTyT_param0 (by otype)]
          orw_ [h1]; exact iotaZeroTyT_pi_eq (weakNat (weakNat hv)))
        (fun his => by
          olift_c hu2; onorm_c at his
          let Γ2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) his
          have h1 : Thm envM Γ2 (instL1T (krT A.lift.lift st.lift.lift) v.lift.lift =ₒ iotaSuccTyT v.lift.lift) := by
            orw_ [his, krT_iotaSuccTyT_u2 (by otype) (by otype) hu2, instL1T_iotaSuccTyT_param0 (by otype)]
          orw_ [h1]; exact iotaSuccTyT_pi_eq (weakNat (weakNat hv))))

theorem instL1T_krT_pi_nonbase {Γ : List VExpr} {A st v : VExpr}
    (hA : Tm envM Γ A) (hst : Tm envM Γ st) (hv : Tm envM Γ v)
    (hc4 : Thm envM Γ (Case4HeadT A =ₒ zero))
    (hnc : Thm envM Γ (¬ₒ (Case4BaseT A =ₒ zero)))
    (hdom_hyg : Thm envM Γ (HygieneT (domT (fst (Obj.div 7 A)) st) =ₒ zero)) :
    Thm envM Γ (instL1T (krT A st) v =ₒ
      piE (domT (fst (Obj.div 7 A)) st)
          (instL1T (krT (snd (Obj.div 7 A)) (extSt (fst (Obj.div 7 A)) st)) v)) ∧
    Thm envM Γ (NoLargeSortT (fst (Obj.div 7 A)) =ₒ zero) ∧
    Thm envM Γ (Case4HeadT (snd (Obj.div 7 A)) =ₒ zero) := by
  have hpi := Case4HeadT_is_pi hA hc4
  have hc4_pi : Thm envM Γ (Case4HeadT (piE (fst (Obj.div 7 A)) (snd (Obj.div 7 A))) =ₒ zero) := by
    orw_ [← hpi]; exact hc4
  have hcases := Case4HeadT_pi_cases (by otype : Tm envM Γ (fst (Obj.div 7 A))) (by otype : Tm envM Γ (snd (Obj.div 7 A))) hc4_pi
  have hstep : Thm envM Γ (NoLargeSortT (fst (Obj.div 7 A)) =ₒ zero ∧ₒ Case4HeadT (snd (Obj.div 7 A)) =ₒ zero) :=
    Thm.disjEH (by otype) (by otype) (by otype) hcases
      (fun hcb => by onorm_c at hcb; olift_c hnc; olift_c hpi; orw_ [← hpi] at hcb; exact Thm.exfalso (hnc.mp hcb) (by otype))
      (fun hs => hs)
  have hDns := Thm.conjE1 (by otype) (by otype) hstep
  have hBc4 := Thm.conjE2 (by otype) (by otype) hstep
  have hBfl := Thm.conjE1 (by otype) (by otype) (Case4HeadT_flevel2_isLarge_pos (by otype)
    (by otype : Tm envM Γ (stγ (extSt (fst (Obj.div 7 A)) st))) hBc4)
  have hkr_pi : Thm envM Γ (krT A st =ₒ piE (domT (fst (Obj.div 7 A)) st) (krT (snd (Obj.div 7 A)) (extSt (fst (Obj.div 7 A)) st))) := by
    have hkr := krT_pi (by otype : Tm envM Γ (fst (Obj.div 7 A))) (by otype : Tm envM Γ (snd (Obj.div 7 A))) hst
    have hγe : Thm envM Γ (S (pair (sub (flevelT (fst (Obj.div 7 A)) (stγ st)) (lit 1)) (stγ st)) =ₒ stγ (extSt (fst (Obj.div 7 A)) st)) := by
      unfold extSt; orw_ [stγ_pack]
    have hne21 : Thm envM Γ (zero <ₒ eqzT (lit 2) (lit 1)) := eqzT_pos_of_ne (litTy 2) (litTy 1) (lit_ne (by decide : 2 ≠ 1))
    orw_ [hγe, hBfl, ifzT_of_pos (litTy 2) (by otype) (by otype) (lit_lt (by decide : 0 < 2)),
      ifzT_of_pos (by otype) (by otype) (by otype) hne21] at hkr
    orw_ [← hpi] at hkr
    unfold domT; exact hkr
  have hinst : Thm envM Γ (instL1T (krT A st) v =ₒ
      piE (domT (fst (Obj.div 7 A)) st) (instL1T (krT (snd (Obj.div 7 A)) (extSt (fst (Obj.div 7 A)) st)) v)) := by
    orw_ [hkr_pi, instL1T_pi (by otype) (by otype) hv, instL1T_self_of_HygieneT (by otype) hv hdom_hyg]
  exact ⟨hinst, hDns, hBc4⟩

theorem Case4HeadT_nonbase_parts {Γ : List VExpr} {A : VExpr}
    (hA : Tm envM Γ A)
    (hc4 : Thm envM Γ (Case4HeadT A =ₒ zero))
    (hnc : Thm envM Γ (¬ₒ (Case4BaseT A =ₒ zero))) :
    Thm envM Γ (NoLargeSortT (fst (Obj.div 7 A)) =ₒ zero) ∧
    Thm envM Γ (Case4HeadT (snd (Obj.div 7 A)) =ₒ zero) := by
  have hpi := Case4HeadT_is_pi hA hc4
  have hc4_pi : Thm envM Γ (Case4HeadT (piE (fst (Obj.div 7 A)) (snd (Obj.div 7 A))) =ₒ zero) := by
    orw_ [← hpi]; exact hc4
  have hcases := Case4HeadT_pi_cases (by otype : Tm envM Γ (fst (Obj.div 7 A))) (by otype : Tm envM Γ (snd (Obj.div 7 A))) hc4_pi
  have hstep : Thm envM Γ (NoLargeSortT (fst (Obj.div 7 A)) =ₒ zero ∧ₒ Case4HeadT (snd (Obj.div 7 A)) =ₒ zero) :=
    Thm.disjEH (by otype) (by otype) (by otype) hcases
      (fun hcb => by onorm_c at hcb; olift_c hnc; olift_c hpi; orw_ [← hpi] at hcb; exact Thm.exfalso (hnc.mp hcb) (by otype))
      (fun hs => hs)
  exact ⟨Thm.conjE1 (by otype) (by otype) hstep, Thm.conjE2 (by otype) (by otype) hstep⟩

theorem bcongr_inst_predTy {Γ : List VExpr} {g e1 e2 a : VExpr}
    (h : Thm envM Γ (BDeriv natT g e1 e2 (instT predTyCode a zero)))
    (hg : Tm envM Γ g := by otype) (he1 : Tm envM Γ e1 := by otype)
    (he2 : Tm envM Γ e2 := by otype) (ha : Tm envM Γ a := by otype) :
    Thm envM Γ (BDeriv natT g e1 e2 predTyCode) :=
  bcongr_ty (instT_closed_expr predTy 0 closed_predTy ha Obj.zeroTy (le_refl Obj.zeroTy)) h

theorem bcongr_lift_natCode {Γ : List VExpr} {g e1 e2 k : VExpr}
    (h : Thm envM Γ (BDeriv natT g e1 e2 (liftT k natCode zero)))
    (hg : Tm envM Γ g := by otype) (he1 : Tm envM Γ e1 := by otype)
    (he2 : Tm envM Γ e2 := by otype) (hk : Tm envM Γ k := by otype) :
    Thm envM Γ (BDeriv natT g e1 e2 natCode) :=
  bcongr_ty (liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) hk Obj.zeroTy (le_refl Obj.zeroTy)) h

private theorem BInhabT_EvalSub_EvCase4At_zero {Γ : List VExpr} {Δ st A ke1 ke2 c1 c2 P cP : VExpr}
    (hΔ : Tm envM Γ Δ) (hst : Tm envM Γ st) (hA : Tm envM Γ A)
    (hke1 : Tm envM Γ ke1) (hke2 : Tm envM Γ ke2) (hc1 : Tm envM Γ c1) (hc2 : Tm envM Γ c2)
    (hP : Tm envM Γ P) (hcP : Tm envM Γ cP)
    (hc4 : Thm envM Γ (Case4HeadT A =ₒ zero))
    (hkeq : Thm envM Γ (∀ₒ v, le1T v =ₒ zero →ₒ
      BDeriv natT Δ.lift (instL1T ke1.lift v) (instL1T ke2.lift v) (instL1T (krT A.lift st.lift) v)))
    (hdc1 : Thm envM Γ (BDeriv natT Δ c1 c1 natCode))
    (hdc2 : Thm envM Γ (BDeriv natT Δ c2 c2 natCode))
    (hsub : Thm envM Γ (BInhabT Δ (EvalSubT c1 c2)))
    (hcb : Thm envM Γ (Case4BaseT A =ₒ zero))
    (hvm : Thm envM Γ (ValidMotive Δ st (fst (Obj.div 7 A)) P cP))
    (h2p : Thm envM Γ
      ((flevelT (instT (snd (Obj.div 7 A)) P zero) (stγ st) =ₒ lit 1 →ₒ
          BInhabT Δ (EvT (krT (instT (snd (Obj.div 7 A)) P zero) st) (appTT c2 cP))) ∧ₒ
       (flevelT (instT (snd (Obj.div 7 A)) P zero) (stγ st) =ₒ lit 2 →ₒ
          BInhabT Δ (EvT (appE (rzT (instT (snd (Obj.div 7 A)) P zero) st)
            (appE (instL1T ke2 (krLevelT P st)) (krT P st))) (appTT c2 cP))))) :
    Thm envM Γ
      ((flevelT (instT (snd (Obj.div 7 A)) P zero) (stγ st) =ₒ lit 1 →ₒ
          BInhabT Δ (EvT (krT (instT (snd (Obj.div 7 A)) P zero) st) (appTT c1 cP))) ∧ₒ
       (flevelT (instT (snd (Obj.div 7 A)) P zero) (stγ st) =ₒ lit 2 →ₒ
          BInhabT Δ (EvT (appE (rzT (instT (snd (Obj.div 7 A)) P zero) st)
            (appE (instL1T ke1 (krLevelT P st)) (krT P st))) (appTT c1 cP)))) := by
  have hvm' := ValidMotive_elim hvm
  have hPns := Thm.conjE1 (by otype) (by otype) hvm'
  have hvm1 := Thm.conjE2 (by otype) (by otype) hvm'
  have hPfl := Thm.conjE1 (by otype) (by otype) hvm1
  have hvm2 := Thm.conjE2 (by otype) (by otype) hvm1
  have hPok := Thm.conjE1 (by otype) (by otype) hvm2
  have hvm3 := Thm.conjE2 (by otype) (by otype) hvm2
  have hdcP := Thm.conjE2 (by otype) (by otype) hvm3
  have hPac := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hPok))
  obtain ⟨_, hu2cb, _⟩ := Case4BaseT_elim hA hcb
  have hpiA := Case4HeadT_is_pi hA hc4
  have hcb_pi : Thm envM Γ (Case4BaseT (piE (fst (Obj.div 7 A)) (snd (Obj.div 7 A))) =ₒ zero) := by
    orw_ [← hpiA]; exact hcb
  have hD_eq := Case4BaseT_dom_eq hA hcb
  have hD_fl3 : Thm envM Γ (flevelT (fst (Obj.div 7 A)) (stγ st) =ₒ lit 3) := by
    orw_ [hD_eq]; exact flevelT_motiveTyT_u2 (by otype) (by otype) hu2cb
  have hk3 := (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) hPok)))).mp hD_fl3
  unfold KrCase3OK at hk3
  have hvl := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk3)
  have hkrP_raw := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk3)))
  have hrzP_raw := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk3)))
  have hkrD_eq : Thm envM Γ (instL1T (krT (fst (Obj.div 7 A)) st) (krLevelT P st) =ₒ motiveTyT (krLevelT P st)) := by
    orw_ [hD_eq, krT_motiveTyT_u2 (by otype) (by otype) hu2cb, instL1T_motiveTyT_param0 (by otype)]
  have hdkP := bcongr_ty hkrD_eq hkrP_raw
  have hrzD_eq : Thm envM Γ (rzFamTyT (fst (Obj.div 7 A)) st (krT P st) =ₒ
      piE natCode (piE (appE (liftT (lit 1) (krT P st) zero) (bvarE zero)) predTyCode)) := by
    orw_ [hD_eq]; exact rzFamTyT_motiveTyT (by otype) (by otype) (by otype)
  have hdrP := bcongr_ty hrzD_eq hrzP_raw
  have hbsB := BaseSmallTyOK_Case4BaseT_instP (fstTy' (div7Ty' hA)) (sndTy' (div7Ty' hA)) hP hΔ hst hcb_pi hPns hPfl hPac hvl hdkP hdrP
  have hbB := Thm.conjE1 (by otype) (by otype) hbsB
  unfold BaseTyOK at hbB
  have hsub_app := BInhabT_EvalSub_app_left hΔ hc1 hc2 hcP hdc1 hdc2 hdcP hsub
  have hdapp1 := BDeriv_appTT_defeq hΔ hc1 hc1 hcP hcP hdc1 hdcP
  have hdapp2 := BDeriv_appTT_defeq hΔ hc2 hc2 hcP hcP hdc2 hdcP
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · ointro_c hf1; olift_c hbB; olift_c h2p; olift_c hdapp1; olift_c hdapp2; olift_c hsub_app
    have hdP := (Thm.conjE1 (by otype) (by otype) hbB).mp hf1
    have hev := (Thm.conjE1 (by otype) (by otype) h2p).mp hf1
    exact BInhabT_EvalSub_Ev (weakNat hΔ) (by otype) (by otype) (by otype) hdP hdapp1 hdapp2 hsub_app hev
  · ointro_c hf2; olift_c hbB; olift_c h2p; olift_c hdapp1; olift_c hdapp2; olift_c hsub_app
    olift_c hkeq; olift_c hvl; olift_c hdkP; olift_c hcb; olift_c hPfl; olift_c hPac
    let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hf2
    have hΔ1 : Tm envM Γ1 Δ.lift := weakNat hΔ
    have hst1 : Tm envM Γ1 st.lift := weakNat hst
    have hA1 : Tm envM Γ1 A.lift := weakNat hA
    have hke1_1 : Tm envM Γ1 ke1.lift := weakNat hke1
    have hke2_1 : Tm envM Γ1 ke2.lift := weakNat hke2
    have hP1 : Tm envM Γ1 P.lift := weakNat hP
    have hinst := krT_inst_Case4BaseT_body hA1 hP1 hst1 hcb hPfl hPac
    have hsmB := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hinst)
    have hkrB_eq := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hinst))
    have hex := ((Thm.conjE2 (by otype) (by otype) hbB).mp hf2).mp hsmB
    have hke_v0 := Thm.allE hkeq (krLevelTTy hP1 hst1); onorm_c at hke_v0
    have hke_v := hke_v0.mp hvl
    have hA_v_pi := Case4BaseT_instL1T_krT_pi hA1 hst1 (krLevelTTy hP1 hst1) hcb
    have hke_app := BDeriv.appDF hΔ1 (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
      (bcongr_ty hA_v_pi hke_v) hdkP
    have hke_app' := bcongr_ty (osymmM hkrB_eq) hke_app
    have hev := (Thm.conjE2 (by otype) (by otype) h2p).mp hf2
    dsimp only [Γ1] at hke_app' hev hex ⊢
    refine Thm.exEHT (by otype) (by otype) hex (fun _ hw => ?_)
    onorm_c at hw ⊢; olift_c hke_app'; olift_c hke_app'; olift_c hdapp1; olift_c hdapp1
    olift_c hdapp2; olift_c hdapp2; olift_c hsub_app; olift_c hsub_app; olift_c hev; olift_c hev
    let Γ3 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hw
    have hΔ3 : Tm envM Γ3 Δ.lift.lift.lift := weakNat (weakNat hΔ1)
    have hst3 : Tm envM Γ3 st.lift.lift.lift := weakNat (weakNat hst1)
    have hA3 : Tm envM Γ3 A.lift.lift.lift := weakNat (weakNat hA1)
    have hke1_3 : Tm envM Γ3 ke1.lift.lift.lift := weakNat (weakNat hke1_1)
    have hke2_3 : Tm envM Γ3 ke2.lift.lift.lift := weakNat (weakNat hke2_1)
    have hP3 : Tm envM Γ3 P.lift.lift.lift := weakNat (weakNat hP1)
    have hc1_3 : Tm envM Γ3 c1.lift.lift.lift := weakNat (weakNat (weakNat hc1))
    have hc2_3 : Tm envM Γ3 c2.lift.lift.lift := weakNat (weakNat (weakNat hc2))
    have hcP3 : Tm envM Γ3 cP.lift.lift.lift := weakNat (weakNat (weakNat hcP))
    have hdr := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw)
    have ha1t := appETy (instL1TTy hke1_3 (krLevelTTy hP3 hst3)) (krTTy hP3 hst3)
    have ha2t := appETy (instL1TTy hke2_3 (krLevelTTy hP3 hst3)) (krTTy hP3 hst3)
    have hkrB3 := krTTy (instTTy (sndTy' (div7Ty' hA3)) hP3 Obj.zeroTy) hst3
    have hrz3 := rzTTy (instTTy (sndTy' (div7Ty' hA3)) hP3 Obj.zeroTy) hst3
    have happ12 := bcongr_inst_predTy
      (BDeriv.appDF hΔ3 hkrB3 predTyCodeTy hrz3 hrz3 ha1t ha2t hdr hke_app')
      hΔ3 (appETy hrz3 ha1t) (appETy hrz3 ha2t) ha1t
    have happ21 := BDeriv.symm hΔ3 (appETy hrz3 ha2t) (appETy hrz3 ha1t) predTyCodeTy happ12
    have happ11 := BDeriv.trans hΔ3 (appETy hrz3 ha1t) (appETy hrz3 ha2t) (appETy hrz3 ha1t) predTyCodeTy happ12 happ21
    have hev' := BInhabT_Ev_defeq hΔ3 (appETy hrz3 ha2t) (appETy hrz3 ha1t) (appTTTy hc2_3 hcP3) (appTTTy hc2_3 hcP3) happ21 hdapp2 hev
    exact BInhabT_EvalSub_Ev hΔ3 (appETy hrz3 ha1t) (appTTTy hc1_3 hcP3) (appTTTy hc2_3 hcP3) happ11 hdapp1 hdapp2 hsub_app hev'

theorem EvCase4At_step_keq {Γ : List VExpr} {Δ st A ke1 ke2 a ca : VExpr}
    (hΔ : Tm envM Γ Δ) (hst : Tm envM Γ st) (hA : Tm envM Γ A)
    (hke1 : Tm envM Γ ke1) (hke2 : Tm envM Γ ke2) (ha : Tm envM Γ a) (hca : Tm envM Γ ca)
    (hch : Thm envM Γ (CtxHygieneT Δ))
    (hc4 : Thm envM Γ (Case4HeadT A =ₒ zero))
    (hnc : Thm envM Γ (¬ₒ (Case4BaseT A =ₒ zero)))
    (hkeq : Thm envM Γ (∀ₒ v, le1T v =ₒ zero →ₒ
      BDeriv natT Δ.lift (instL1T ke1.lift v) (instL1T ke2.lift v) (instL1T (krT A.lift st.lift) v)))
    (hva : Thm envM Γ (ValidSmallArg Δ st (fst (Obj.div 7 A)) a ca)) :
    Thm envM Γ (∀ₒ v, le1T v =ₒ zero →ₒ
      BDeriv natT Δ.lift
        (instL1T (appE ke1 (argT (fst (Obj.div 7 A)) a st)).lift v)
        (instL1T (appE ke2 (argT (fst (Obj.div 7 A)) a st)).lift v)
        (instL1T (krT (instT (snd (Obj.div 7 A)) a zero) st).lift v)) := by
  have hva' := ValidSmallArg_elim hva
  have hans := Thm.conjE1 (by otype) (by otype) hva'
  have hva1 := Thm.conjE2 (by otype) (by otype) hva'
  have hafl := Thm.conjE1 (by otype) (by otype) hva1
  have hva2 := Thm.conjE2 (by otype) (by otype) hva1
  have haok := Thm.conjE1 (by otype) (by otype) hva2
  have hva3 := Thm.conjE2 (by otype) (by otype) hva2
  have hva4 := Thm.conjE2 (by otype) (by otype) hva3
  have hDle2_0 := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hva4)
  obtain ⟨hDns, _⟩ := Case4HeadT_nonbase_parts hA hc4 hnc
  ointro_c; ointro_c hlv
  olift_c hkeq; olift_c hkeq; olift_c hc4; olift_c hc4; olift_c hnc; olift_c hnc
  olift_c haok; olift_c haok; olift_c hch; olift_c hch; olift_c hans; olift_c hans
  olift_c hafl; olift_c hafl; olift_c hDns; olift_c hDns; olift_c hDle2_0; olift_c hDle2_0
  let Γ2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hlv
  have hΔ2 : Tm envM Γ2 Δ.lift.lift := weakNat (weakNat hΔ)
  have hst2 : Tm envM Γ2 st.lift.lift := weakNat (weakNat hst)
  have hA2 : Tm envM Γ2 A.lift.lift := weakNat (weakNat hA)
  have hke1_2 : Tm envM Γ2 ke1.lift.lift := weakNat (weakNat hke1)
  have hke2_2 : Tm envM Γ2 ke2.lift.lift := weakNat (weakNat hke2)
  have ha2 : Tm envM Γ2 a.lift.lift := weakNat (weakNat ha)
  have hv2 : Tm envM Γ2 (.bvar 1) := HasType.bvar (.succ .zero)
  have hD2 := fstTy' (div7Ty' hA2)
  have hB2 := sndTy' (div7Ty' hA2)
  have harg2 := argTTy hD2 ha2 hst2
  have hdom2 := domTTy hD2 hst2
  have hkv0 := Thm.allE hkeq hv2; onorm_c at hkv0
  have hkv := hkv0.mp hlv
  have hDsm := isLargeT_zero_of_NoLargeSortT hD2 (stγTy hst2) hDns
  have hDle2 := hDle2_0
  have hd_arg : Thm envM Γ2 (BDeriv natT Δ.lift.lift
      (argT (fst (Obj.div 7 A.lift.lift)) a.lift.lift st.lift.lift)
      (argT (fst (Obj.div 7 A.lift.lift)) a.lift.lift st.lift.lift)
      (domT (fst (Obj.div 7 A.lift.lift)) st.lift.lift)) := by
    dsimp only [Γ2] at hDsm ⊢; unfold argT domT
    refine cases_zero_succ (subTy (flevelTTy hD2 (stγTy hst2)) (litTy 1)) (by otype)
      (by ointro_c hz; orw_ [hz, ifzT_zero, ifzT_zero]; exact BDeriv_trueI_ty (weakNat hΔ2))
      (by ointro_c; ointro_c hS1; olift_c haok; olift_c haok; olift_c hDsm; olift_c hDsm; olift_c hDle2; olift_c hDle2
          let Γ4 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hS1
          orw_ [hS1, ifzT_succ, ifzT_succ]
          have hDf2 : Thm envM Γ4 (flevelT (fst (Obj.div 7 A.lift.lift.lift.lift)) (stγ st.lift.lift.lift.lift) =ₒ lit 2) := by
            have hgt1 : Thm envM Γ4 (lit 1 <ₒ flevelT (fst (Obj.div 7 A.lift.lift.lift.lift)) (stγ st.lift.lift.lift.lift)) :=
              lt_of_sub_eq_succ (by otype) (litTy 1) (by otype) hS1
            exact le_antisymm (by otype) (litTy 2) hDle2 hgt1
          have hk2 := ((Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) haok))).mp hDf2).mp hDsm
          unfold KrCase2OK at hk2; exact Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hk2))
  have harg_eq_kr : Thm envM Γ2 (argT (fst (Obj.div 7 A.lift.lift)) a.lift.lift st.lift.lift =ₒ krT a.lift.lift st.lift.lift) := by
    dsimp only [Γ2]; unfold argT
    refine cases_zero_succ (subTy (flevelTTy hD2 (stγTy hst2)) (litTy 1)) (by otype)
      (by ointro_c hz; olift_c hafl; orw_ [hz, ifzT_zero]
          orw_ [hz] at hafl; exact osymmM (krT_eq_trueIT_of_flevel_zero (weakNat ha2) (weakNat hst2) hafl))
      (by ointro_c; ointro_c hS1; orw_ [hS1, ifzT_succ])
  have hhyg_arg := bdefeq_hygiene_nat hΔ2 harg2 harg2 hdom2 hd_arg hch
  have harg_hyg := Thm.conjE1 (by otype) (by otype) hhyg_arg
  have hdom_hyg := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hhyg_arg)
  obtain ⟨hA_kr, _, _⟩ := instL1T_krT_pi_nonbase hA2 hst2 hv2 hc4 hnc hdom_hyg
  have happ := BDeriv.appDF hΔ2 hdom2 (instL1TTy (krTTy hB2 (extStTy hD2 hst2)) hv2)
    (instL1TTy hke1_2 hv2) (instL1TTy hke2_2 hv2) harg2 harg2 (bcongr_ty hA_kr hkv) hd_arg
  have hl_app1 : Thm envM Γ2 (instL1T (appE ke1.lift.lift (argT (fst (Obj.div 7 A.lift.lift)) a.lift.lift st.lift.lift)) (.bvar 1) =ₒ
      appE (instL1T ke1.lift.lift (.bvar 1)) (argT (fst (Obj.div 7 A.lift.lift)) a.lift.lift st.lift.lift)) := by
    orw_ [instL1T_app hke1_2 harg2 hv2, instL1T_self_of_HygieneT harg2 hv2 harg_hyg]
  have hl_app2 : Thm envM Γ2 (instL1T (appE ke2.lift.lift (argT (fst (Obj.div 7 A.lift.lift)) a.lift.lift st.lift.lift)) (.bvar 1) =ₒ
      appE (instL1T ke2.lift.lift (.bvar 1)) (argT (fst (Obj.div 7 A.lift.lift)) a.lift.lift st.lift.lift)) := by
    orw_ [instL1T_app hke2_2 harg2 hv2, instL1T_self_of_HygieneT harg2 hv2 harg_hyg]
  have hwf_a : Thm envM Γ2 (∀ₒ v', instL1T (krT a.lift.lift st.lift.lift).lift v' =ₒ (krT a.lift.lift st.lift.lift).lift) := by
    dsimp only [Γ2] at harg_eq_kr harg_hyg ⊢; ointro_c; olift_c harg_eq_kr; olift_c harg_hyg
    orw_ [← harg_eq_kr]; exact instL1T_self_of_HygieneT (by otype) (HasType.bvar .zero) harg_hyg
  have ha_le1 : Thm envM Γ2 (sub (flevelT a.lift.lift (stγ st.lift.lift)) (lit 1) =ₒ zero) := by
    orw_ [hafl, sub_sub (flevelTTy hD2 (stγTy hst2)) (litTy 1) (litTy 1), add_lit 1 1]
    exact hDle2
  have ha_sm := isLargeT_zero_of_NoLargeSortT ha2 (stγTy hst2) hans
  have ha_ac := Thm.conjE1 (by otype) (by otype) (Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) haok))
  have hkr_inst := krT_inst_zero_small hB2 hD2 ha2 hst2 hafl ha_le1 ha_sm ha_ac hwf_a
  have hty_eq : Thm envM Γ2 (instT (instL1T (krT (snd (Obj.div 7 A.lift.lift)) (extSt (fst (Obj.div 7 A.lift.lift)) st.lift.lift)) (.bvar 1))
        (argT (fst (Obj.div 7 A.lift.lift)) a.lift.lift st.lift.lift) zero =ₒ
      instL1T (krT (instT (snd (Obj.div 7 A.lift.lift)) a.lift.lift zero) st.lift.lift) (.bvar 1)) := by
    orw_ [hkr_inst, instL1T_instT (krTTy hB2 (extStTy hD2 hst2)) (krTTy ha2 hst2) Obj.zeroTy hv2,
      ← harg_eq_kr, instL1T_self_of_HygieneT harg2 hv2 harg_hyg]
  have hres := bcongr_ty hty_eq (bcongr_lr (osymmM hl_app1) (osymmM hl_app2) happ)
  exact hres.cast (by simp only [VExpr.lift, obj_simp])

theorem BInhabT_EvalSub_EvCase4At_c :
    Thm envM [] (∀ₒ sp, ∀ₒ Δ, ∀ₒ st, ∀ₒ A, ∀ₒ ke1, ∀ₒ ke2, ∀ₒ c1, ∀ₒ c2,
      CtxHygieneT Δ →ₒ
      Case4HeadT A =ₒ zero →ₒ
      (∀ₒ v, le1T v =ₒ zero →ₒ
        BDeriv natT Δ (instL1T ke1 v) (instL1T ke2 v) (instL1T (krT A st) v)) →ₒ
      BDeriv natT Δ c1 c1 natCode →ₒ
      BDeriv natT Δ c2 c2 natCode →ₒ
      BInhabT Δ (EvalSubT c1 c2) →ₒ
      EvCase4At sp Δ st A ke2 c2 →ₒ
      EvCase4At sp Δ st A ke1 c1) := by
  refine Thm.sind (P := ∀ₒ Δ, ∀ₒ st, ∀ₒ A, ∀ₒ ke1, ∀ₒ ke2, ∀ₒ c1, ∀ₒ c2,
      CtxHygieneT Δ →ₒ
      Case4HeadT A =ₒ zero →ₒ
      (∀ₒ v, le1T v =ₒ zero →ₒ
        BDeriv natT Δ (instL1T ke1 v) (instL1T ke2 v) (instL1T (krT A st) v)) →ₒ
      BDeriv natT Δ c1 c1 natCode →ₒ
      BDeriv natT Δ c2 c2 natCode →ₒ
      BInhabT Δ (EvalSubT c1 c2) →ₒ
      EvCase4At (.bvar 7) Δ st A ke2 c2 →ₒ
      EvCase4At (.bvar 7) Δ st A ke1 c1) (by otype) ?_
  unfold below; onorm_c
  ointro_c ih; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c
  ointro_c hch; ointro_c hc4; ointro_c hkeq; ointro_c hdc1; ointro_c hdc2; ointro_c hsub; ointro_c hev2
  -- ctx: 0:hev2, 1:hsub, 2:hdc2, 3:hdc1, 4:hkeq, 5:hc4, 6:hch, 7:c2, 8:c1, 9:ke2, 10:ke1, 11:A, 12:st, 13:Δ, 14:ih, 15:sp
  olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih
  olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih
  olift_c hch; olift_c hch; olift_c hch; olift_c hch; olift_c hch; olift_c hch
  olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4
  olift_c hkeq; olift_c hkeq; olift_c hkeq; olift_c hkeq
  olift_c hdc1; olift_c hdc1; olift_c hdc1; olift_c hdc2; olift_c hdc2; olift_c hsub
  have hu2 := (Thm.iffE1 (by otype) (by otype) (EvCase4At_unfold (by otype) (by otype) (by otype) (by otype) (by otype) (by otype))).mp hev2
  refine (Thm.iffE2 (by otype) (by otype) (EvCase4At_unfold (by otype) (by otype) (by otype) (by otype) (by otype) (by otype))).mp ?_
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · -- sp = 0
    ointro_c hsp0; ointro_c hcb; ointro_c; ointro_c; ointro_c hvm
    olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2
    olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4
    olift_c hkeq; olift_c hkeq; olift_c hkeq; olift_c hkeq; olift_c hkeq
    olift_c hdc1; olift_c hdc1; olift_c hdc1; olift_c hdc1; olift_c hdc1
    olift_c hdc2; olift_c hdc2; olift_c hdc2; olift_c hdc2; olift_c hdc2
    olift_c hsub; olift_c hsub; olift_c hsub; olift_c hsub; olift_c hsub
    olift_c hsp0; olift_c hsp0; olift_c hsp0; olift_c hsp0
    olift_c hcb; olift_c hcb; olift_c hcb
    -- ctx +5: 0:hvm, 1:cP, 2:P, 3:hcb, 4:hsp0, ... 12:c2, 13:c1, 14:ke2, 15:ke1, 16:A, 17:st, 18:Δ
    have h2b := (((Thm.conjE1 (by otype) (by otype) hu2).mp hsp0).mp hcb)
    have h2p0 := Thm.allE (Thm.allE h2b (by otype : Tm envM _ (.bvar 2))) (by otype : Tm envM _ (.bvar 1)); onorm_c at h2p0
    have h2p := h2p0.mp hvm
    exact BInhabT_EvalSub_EvCase4At_zero
      (by otype : Tm envM _ (.bvar 18)) (by otype : Tm envM _ (.bvar 17)) (by otype : Tm envM _ (.bvar 16))
      (by otype : Tm envM _ (.bvar 15)) (by otype : Tm envM _ (.bvar 14))
      (by otype : Tm envM _ (.bvar 13)) (by otype : Tm envM _ (.bvar 12))
      (by otype : Tm envM _ (.bvar 2)) (by otype : Tm envM _ (.bvar 1))
      hc4 hkeq hdc1 hdc2 hsub hcb hvm h2p
  · -- sp = S (pair (pair a ca) sp_tail)
    ointro_c; ointro_c; ointro_c; ointro_c hS; ointro_c hm5; ointro_c hnc; ointro_c hva
    olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih; olift_c ih
    olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2; olift_c hu2
    olift_c hch; olift_c hch; olift_c hch; olift_c hch; olift_c hch; olift_c hch; olift_c hch
    olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4; olift_c hc4
    olift_c hkeq; olift_c hkeq; olift_c hkeq; olift_c hkeq; olift_c hkeq; olift_c hkeq; olift_c hkeq
    olift_c hdc1; olift_c hdc1; olift_c hdc1; olift_c hdc1; olift_c hdc1; olift_c hdc1; olift_c hdc1
    olift_c hdc2; olift_c hdc2; olift_c hdc2; olift_c hdc2; olift_c hdc2; olift_c hdc2; olift_c hdc2
    olift_c hsub; olift_c hsub; olift_c hsub; olift_c hsub; olift_c hsub; olift_c hsub; olift_c hsub
    olift_c hS; olift_c hS; olift_c hS; olift_c hm5; olift_c hm5; olift_c hnc
    -- ctx +7: 0:hva, 1:hnc, 2:hm5, 3:hS, 4:sp_tail, 5:ca, 6:a, ... 14:c2, 15:c1, 16:ke2, 17:ke1, 18:A, 19:st, 20:Δ, 21:ih, 22:sp
    have hrec2_0 := Thm.allE (Thm.allE (Thm.allE (Thm.conjE2 (by otype) (by otype) hu2)
      (by otype : Tm envM _ (.bvar 6))) (by otype : Tm envM _ (.bvar 5))) (by otype : Tm envM _ (.bvar 4))
    onorm_c at hrec2_0
    have hrec2 := (((hrec2_0.mp hS).mp hm5).mp hnc).mp hva
    let Γ7 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hva
    have hva' := ValidSmallArg_elim hva
    have hans := Thm.conjE1 (by otype) (by otype) hva'
    have hva1 := Thm.conjE2 (by otype) (by otype) hva'
    have hva2 := Thm.conjE2 (by otype) (by otype) hva1
    have hva3 := Thm.conjE2 (by otype) (by otype) hva2
    have hva4 := Thm.conjE2 (by otype) (by otype) hva3
    have hdca := Thm.conjE1 (by otype) (by otype) hva4
    have hlt : Thm envM Γ7 (.bvar 4 <ₒ .bvar 22) := by
      orw_ [hS]; exact right_lt_succ_pair (by otype) (by otype)
    obtain ⟨_, hBc4⟩ := Case4HeadT_nonbase_parts (by otype : Tm envM Γ7 (.bvar 18)) hc4 hnc
    have hc4_inst : Thm envM Γ7 (Case4HeadT (instT (snd (Obj.div 7 (.bvar 18))) (.bvar 6) zero) =ₒ zero) :=
      Case4HeadT_instT (by otype) (by otype) Obj.zeroTy hBc4 hans
    have hkeq' := EvCase4At_step_keq
      (by otype : Tm envM Γ7 (.bvar 20)) (by otype : Tm envM Γ7 (.bvar 19)) (by otype : Tm envM Γ7 (.bvar 18))
      (by otype : Tm envM Γ7 (.bvar 17)) (by otype : Tm envM Γ7 (.bvar 16))
      (by otype : Tm envM Γ7 (.bvar 6)) (by otype : Tm envM Γ7 (.bvar 5))
      hch hc4 hnc hkeq hva
    onorm_c at hkeq'
    dsimp only [Γ7] at hlt hc4_inst hkeq'
    have hdapp1 := BDeriv_appTT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hdc1 hdca
    have hdapp2 := BDeriv_appTT_defeq (by otype) (by otype) (by otype) (by otype) (by otype) hdc2 hdca
    have hsub_app := BInhabT_EvalSub_app_left (by otype) (by otype) (by otype) (by otype) hdc1 hdc2 hdca hsub
    have ih0 := Thm.allE ih (by otype : Tm envM _ (.bvar 4)); onorm_c at ih0
    have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
      (ih0.mp hlt)
      (by otype : Tm envM _ (.bvar 20))) (by otype : Tm envM _ (.bvar 19)))
      (by otype : Tm envM _ (instT (snd (Obj.div 7 (.bvar 18))) (.bvar 6) zero)))
      (by otype : Tm envM _ (appE (.bvar 17) (argT (fst (Obj.div 7 (.bvar 18))) (.bvar 6) (.bvar 19)))))
      (by otype : Tm envM _ (appE (.bvar 16) (argT (fst (Obj.div 7 (.bvar 18))) (.bvar 6) (.bvar 19)))))
      (by otype : Tm envM _ (appTT (.bvar 15) (.bvar 5))))
      (by otype : Tm envM _ (appTT (.bvar 14) (.bvar 5)))
    onorm_c at s
    exact ((((((s.mp hch).mp hc4_inst).mp hkeq').mp hdapp1).mp hdapp2).mp hsub_app).mp hrec2

theorem BInhabT_EvalSub_EvCase4At {Γ : List VExpr} {sp Δ st A ke1 ke2 c1 c2 : VExpr}
    (hsp : Tm envM Γ sp) (hΔ : Tm envM Γ Δ) (hst : Tm envM Γ st) (hA : Tm envM Γ A)
    (hke1 : Tm envM Γ ke1) (hke2 : Tm envM Γ ke2) (hc1 : Tm envM Γ c1) (hc2 : Tm envM Γ c2)
    (hch : Thm envM Γ (CtxHygieneT Δ))
    (hc4 : Thm envM Γ (Case4HeadT A =ₒ zero))
    (hkeq : Thm envM Γ (∀ₒ v, le1T v =ₒ zero →ₒ
      BDeriv natT Δ.lift (instL1T ke1.lift v) (instL1T ke2.lift v) (instL1T (krT A.lift st.lift) v)))
    (hdc1 : Thm envM Γ (BDeriv natT Δ c1 c1 natCode))
    (hdc2 : Thm envM Γ (BDeriv natT Δ c2 c2 natCode))
    (hsub : Thm envM Γ (BInhabT Δ (EvalSubT c1 c2)))
    (hev2 : Thm envM Γ (EvCase4At sp Δ st A ke2 c2)) :
    Thm envM Γ (EvCase4At sp Δ st A ke1 c1) := by
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE (Thm.allE
    BInhabT_EvalSub_EvCase4At_c.weak0 hsp) hΔ) hst) hA) hke1) hke2) hc1) hc2
  onorm_c at s; exact ((((((s.mp hch).mp hc4).mp hkeq).mp hdc1).mp hdc2).mp hsub).mp hev2

theorem BInhabT_EvalSub_EvCasesOK {Γ : List VExpr} {Δ e1 e2 A st c1 c2 : VExpr}
    (hΔ : Tm envM Γ Δ) (he1 : Tm envM Γ e1) (he2 : Tm envM Γ e2) (hA : Tm envM Γ A)
    (hst : Tm envM Γ st) (hc1 : Tm envM Γ c1) (hc2 : Tm envM Γ c2)
    (hbA : Thm envM Γ (BaseTyOK Δ A st))
    (hc4 : Thm envM Γ (flevelT A (stγ st) =ₒ lit 2 →ₒ zero <ₒ isLargeT A (stγ st) →ₒ Case4HeadT A =ₒ zero))
    (hkr : Thm envM Γ (KrCasesOK Δ e1 e2 A st))
    (hdc1 : Thm envM Γ (BDeriv natT Δ c1 c1 natCode))
    (hdc2 : Thm envM Γ (BDeriv natT Δ c2 c2 natCode))
    (hsub : Thm envM Γ (BInhabT Δ (EvalSubT c1 c2)))
    (hev2 : Thm envM Γ (EvCasesOK Δ e2 A st c2)) :
    Thm envM Γ (EvCasesOK Δ e1 A st c1) := by
  unfold EvCasesOK at hev2 ⊢
  refine Thm.conjI (by otype) (by otype)
    (BInhabT_EvalSub_EvCasesSmallOK hΔ he1 he2 hA hst hc1 hc2 hbA hkr hdc1 hdc2 hsub (Thm.conjE1 (by otype) (by otype) hev2)) ?_
  ointro_c hf2; ointro_c hlg
  olift_c hc4; olift_c hc4; olift_c hkr; olift_c hkr
  olift_c hdc1; olift_c hdc1; olift_c hdc2; olift_c hdc2; olift_c hsub; olift_c hsub; olift_c hev2; olift_c hev2; olift_c hf2
  have hc4A := (hc4.mp hf2).mp hlg
  have hk4 := ((Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hkr))).mp hf2).mp hlg
  have hk4_bd := Thm.conjE1 (by otype) (by otype) hk4
  have hev4 := ((Thm.conjE2 (by otype) (by otype) hev2).mp hf2).mp hlg
  unfold EvCase4OK at hev4 ⊢
  ointro_c; ointro_c; ointro_c; ointro_c hpre; ointro_c hch'; ointro_c
  olift_c hc4A; olift_c hc4A; olift_c hc4A; olift_c hc4A; olift_c hc4A; olift_c hc4A
  olift_c hk4_bd; olift_c hk4_bd; olift_c hk4_bd; olift_c hk4_bd; olift_c hk4_bd; olift_c hk4_bd
  olift_c hdc1; olift_c hdc1; olift_c hdc1; olift_c hdc1; olift_c hdc1; olift_c hdc1
  olift_c hdc2; olift_c hdc2; olift_c hdc2; olift_c hdc2; olift_c hdc2; olift_c hdc2
  olift_c hsub; olift_c hsub; olift_c hsub; olift_c hsub; olift_c hsub; olift_c hsub
  olift_c hev4; olift_c hev4; olift_c hev4; olift_c hev4; olift_c hev4; olift_c hev4
  olift_c hpre; olift_c hpre; olift_c hch'
  have hctx := PrefixLiftRel_to_CtxExtRel (by otype) (by otype) (by otype) (by otype) (by otype) hpre
  have hlst := PrefixLiftRel_to_LiftStRel (by otype) (by otype) (by otype) (by otype) (by otype) hpre
  have hev4_0 := Thm.allE (Thm.allE (Thm.allE hev4 (by otype : Tm envM _ (.bvar 5)))
    (by otype : Tm envM _ (.bvar 4))) (by otype : Tm envM _ (.bvar 3))
  onorm_c at hev4_0
  have hev4_sp := Thm.allE ((hev4_0.mp hpre).mp hch') (by otype : Tm envM _ (.bvar 0))
  onorm_c at hev4_sp
  let Γc := (fun {Γ} (_ : Thm envM Γ _) => Γ) hctx
  have hnatL : Thm envM Γc (liftT (.bvar 5) natCode zero =ₒ natCode) := by
    unfold natCode; exact liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (by otype) Obj.zeroTy (le_refl Obj.zeroTy)
  have hdc1' := bcongr_ty hnatL (CtxExtRel_apply (by otype) (by otype) (by otype) (by otype) (by otype) natCodeTy hctx hdc1)
  have hdc2' := bcongr_ty hnatL (CtxExtRel_apply (by otype) (by otype) (by otype) (by otype) (by otype) natCodeTy hctx hdc2)
  have hsub' := BInhabT_congr (by otype) (by otype) (by otype) (by otype) (Thm.refl (by otype))
    (liftT_EvalSubT (by otype) (by otype) (by otype) Obj.zeroTy)
    (BInhabT_weak_CtxExtRel (by otype) (by otype) (by otype) (by otype) hctx hsub)
  have hkeq' : Thm envM Γc (∀ₒ v, le1T v =ₒ zero →ₒ
      BDeriv natT (.bvar 5)
        (instL1T (liftT (.bvar 6) (krT e1.lift.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) v)
        (instL1T (liftT (.bvar 6) (krT e2.lift.lift.lift.lift.lift.lift.lift.lift.lift st.lift.lift.lift.lift.lift.lift.lift.lift.lift) zero) v)
        (instL1T (krT (liftT (.bvar 6) A.lift.lift.lift.lift.lift.lift.lift.lift.lift zero) (.bvar 4)) v)) := by
    dsimp only [Γc]
    ointro_c; ointro_c hlv
    olift_c hk4_bd; olift_c hk4_bd; olift_c hctx; olift_c hctx; olift_c hlst; olift_c hlst
    have hbd0 := Thm.allE hk4_bd (by otype : Tm envM _ (.bvar 1)); onorm_c at hbd0
    have hbd := hbd0.mp hlv
    have hw := CtxExtRel_apply (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hctx hbd
    orw_ [LiftStRel_kr (by otype) (by otype) (by otype) (by otype) hlst,
      instL1T_liftT (by otype) (by otype) Obj.zeroTy (by otype),
      instL1T_liftT (by otype) (by otype) Obj.zeroTy (by otype),
      instL1T_liftT (by otype) (by otype) Obj.zeroTy (by otype)]
    exact hw
  dsimp only [Γc] at hnatL hdc1' hdc2' hsub' hkeq'
  exact BInhabT_EvalSub_EvCase4At (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype)
    hch' (Case4HeadT_liftT (by otype) (by otype) Obj.zeroTy hc4A)
    (hkeq'.cast (by simp only [VExpr.lift, obj_simp])) hdc1' hdc2' hsub' hev4_sp

theorem EvCasesSmallOK_lift {Γ : List VExpr} {m Δ Δ' e A st st' c : VExpr}
    (hm : Tm envM Γ m) (hΔ : Tm envM Γ Δ) (hΔ' : Tm envM Γ Δ') (he : Tm envM Γ e) (hA : Tm envM Γ A)
    (hst : Tm envM Γ st) (hst' : Tm envM Γ st') (hc : Tm envM Γ c)
    (hctx : Thm envM Γ (CtxExtRel m Δ Δ'))
    (hlst : Thm envM Γ (LiftStRel m st st'))
    (hev : Thm envM Γ (EvCasesSmallOK Δ e A st c)) :
    Thm envM Γ (EvCasesSmallOK Δ' (liftT m e zero) (liftT m A zero) st' (liftT m c zero)) := by
  unfold EvCasesSmallOK at hev ⊢
  refine Thm.conjI (by otype) (by otype) ?_ ?_
  · ointro_c hf1; olift_c hctx; olift_c hlst; olift_c hev
    orw_ [LiftStRel_flevel (by otype) (by otype) (by otype) (by otype) hlst] at hf1
    have h1 := (Thm.conjE1 (by otype) (by otype) hev).mp hf1
    have hw := BInhabT_weak_CtxExtRel (by otype) (by otype) (by otype) (by otype) hctx h1
    orw_ [liftT_EvT (by otype) (by otype) (by otype) Obj.zeroTy, ← LiftStRel_kr (by otype) (by otype) (by otype) (by otype) hlst] at hw
    exact hw
  · ointro_c hf2; ointro_c hsm; olift_c hctx; olift_c hctx; olift_c hlst; olift_c hlst; olift_c hev; olift_c hev; olift_c hf2
    orw_ [LiftStRel_flevel (by otype) (by otype) (by otype) (by otype) hlst] at hf2
    orw_ [LiftStRel_isLarge (by otype) (by otype) (by otype) (by otype) hlst] at hsm
    have h2 := ((Thm.conjE2 (by otype) (by otype) hev).mp hf2).mp hsm
    have hw := BInhabT_weak_CtxExtRel (by otype) (by otype) (by otype) (by otype) hctx h2
    let Γ2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hsm
    have hEq : Thm envM Γ2 (liftT m.lift.lift (EvT (appE (rzT A.lift.lift st.lift.lift) (krT e.lift.lift st.lift.lift)) c.lift.lift) zero =ₒ
        EvT (appE (rzT (liftT m.lift.lift A.lift.lift zero) st'.lift.lift) (krT (liftT m.lift.lift e.lift.lift zero) st'.lift.lift)) (liftT m.lift.lift c.lift.lift zero)) := by
      orw_ [liftT_EvT (by otype) (by otype) (by otype) Obj.zeroTy, liftT_appE (by otype) (by otype) (by otype) Obj.zeroTy,
        ← LiftStRel_rz (by otype) (by otype) (by otype) (by otype) hlst,
        ← LiftStRel_kr (by otype) (by otype) (by otype) (by otype) hlst]
    exact BInhabT_congr (by otype) (by otype) (by otype) (by otype) (Thm.refl (by otype)) hEq hw

theorem EvCasesOK_lift {Γ : List VExpr} {m Δ Δ' e A st st' c : VExpr}
    (hm : Tm envM Γ m) (hΔ : Tm envM Γ Δ) (hΔ' : Tm envM Γ Δ') (he : Tm envM Γ e) (hA : Tm envM Γ A)
    (hst : Tm envM Γ st) (hst' : Tm envM Γ st') (hc : Tm envM Γ c)
    (hpre : Thm envM Γ (PrefixLiftRel m Δ Δ' st st'))
    (hev : Thm envM Γ (EvCasesOK Δ e A st c)) :
    Thm envM Γ (EvCasesOK Δ' (liftT m e zero) (liftT m A zero) st' (liftT m c zero)) := by
  have hctx := PrefixLiftRel_to_CtxExtRel hm hΔ hΔ' hst hst' hpre
  have hlst := PrefixLiftRel_to_LiftStRel hm hΔ hΔ' hst hst' hpre
  unfold EvCasesOK at hev ⊢
  refine Thm.conjI (by otype) (by otype)
    (EvCasesSmallOK_lift hm hΔ hΔ' he hA hst hst' hc hctx hlst (Thm.conjE1 (by otype) (by otype) hev)) ?_
  ointro_c hf2; ointro_c hlg; olift_c hpre; olift_c hpre; olift_c hlst; olift_c hlst; olift_c hev; olift_c hev; olift_c hf2
  orw_ [LiftStRel_flevel (by otype) (by otype) (by otype) (by otype) hlst] at hf2
  orw_ [LiftStRel_isLarge (by otype) (by otype) (by otype) (by otype) hlst] at hlg
  have h4 := ((Thm.conjE2 (by otype) (by otype) hev).mp hf2).mp hlg
  unfold EvCase4OK at h4 ⊢
  ointro_c; ointro_c; ointro_c; ointro_c hpre2; ointro_c hch2; ointro_c
  olift_c hpre; olift_c hpre; olift_c hpre; olift_c hpre; olift_c hpre; olift_c hpre
  olift_c hlst; olift_c hlst; olift_c hlst; olift_c hlst; olift_c hlst; olift_c hlst
  olift_c h4; olift_c h4; olift_c h4; olift_c h4; olift_c h4; olift_c h4
  olift_c hpre2; olift_c hpre2; olift_c hch2
  have htr := PrefixLiftRel_trans (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hpre hpre2
  have s0 := Thm.allE (Thm.allE (Thm.allE h4 (by otype : Tm envM _ (add (.bvar 5) m.lift.lift.lift.lift.lift.lift.lift.lift)))
    (by otype : Tm envM _ (.bvar 4))) (by otype : Tm envM _ (.bvar 3))
  onorm_c at s0
  have s := Thm.allE ((s0.mp htr).mp hch2) (by otype : Tm envM _ (.bvar 0))
  onorm_c at s
  orw_ [LiftStRel_kr (by otype) (by otype) (by otype) (by otype) hlst,
    liftT_add_zero (by otype) (by otype) (by otype),
    liftT_add_zero (by otype) (by otype) (by otype),
    liftT_add_zero (by otype) (by otype) (by otype)]
  exact s

/-! #### 2.6 Environment Relation Constructions (`EvEnvRel_zero`, `_lift`, `_beta_cons`) -/

theorem EvEnvRel_zero {Γ : List VExpr} :
    Thm envM Γ (EvEnvRel zero zero zero zero zero (packSt zero zero zero zero zero) zero) := by
  unfold EvEnvRel
  refine Thm.conjI (by otype) (by otype) TypeEnvRelFull_zero
    (Thm.conjI (by otype) (by otype) EnvNonBasePos_zero
      (Thm.conjI (by otype) (by otype) EnvSmallTyOK_zero
        (Thm.conjI (by otype) (by otype) (CtxNatCodeT_zero Obj.zeroTy)
          (Thm.conjI (by otype) (by otype) (Thm.refl (by otype)) ?_))))
  ointro_c; ointro_c; ointro_c hlk
  orw_ [lookT_zero (by otype)] at hlk
  exact Thm.exfalso ((zero_ne_succ (by otype)).mp hlk) (by otype)

theorem EvEnvRel_lift {Γ : List VExpr} {m Δ Δ' g γ θ sh st st' ρ : VExpr}
    (hm : Tm envM Γ m) (hΔ : Tm envM Γ Δ) (hΔ' : Tm envM Γ Δ') (hg : Tm envM Γ g)
    (hγ : Tm envM Γ γ) (hθ : Tm envM Γ θ) (hsh : Tm envM Γ sh) (hst : Tm envM Γ st) (hst' : Tm envM Γ st') (hρ : Tm envM Γ ρ)
    (hpre : Thm envM Γ (PrefixLiftRel m Δ Δ' st st'))
    (hch' : Thm envM Γ (CtxHygieneT Δ'))
    (henv : Thm envM Γ (EvEnvRel Δ g γ θ sh st ρ)) :
    Thm envM Γ (EvEnvRel Δ' g γ (liftListT m zero θ) (add m sh) st' (liftListT m zero ρ)) := by
  have hctx := PrefixLiftRel_to_CtxExtRel hm hΔ hΔ' hst hst' hpre
  have hlst := PrefixLiftRel_to_LiftStRel hm hΔ hΔ' hst hst' hpre
  unfold EvEnvRel at henv ⊢
  have htf := Thm.conjE1 (by otype) (by otype) henv
  have r1 := Thm.conjE2 (by otype) (by otype) henv
  have hnbp := Thm.conjE1 (by otype) (by otype) r1
  have r2 := Thm.conjE2 (by otype) (by otype) r1
  have hst0 := Thm.conjE1 (by otype) (by otype) r2
  have r3 := Thm.conjE2 (by otype) (by otype) r2
  have hnc := Thm.conjE1 (by otype) (by otype) r3
  have r4 := Thm.conjE2 (by otype) (by otype) r3
  have hlen := Thm.conjE1 (by otype) (by otype) r4
  have hevs := Thm.conjE2 (by otype) (by otype) r4
  have hlen' : Thm envM Γ (lenListT (liftListT m zero ρ) =ₒ lenListT g) := by
    orw_ [lenListT_liftListT_eq hm Obj.zeroTy hρ]; exact hlen
  refine Thm.conjI (by otype) (by otype) (TypeEnvRelFull_lift hm hΔ hΔ' hg hγ hθ hsh hst hst' hctx hch' hlst htf)
    (Thm.conjI (by otype) (by otype) (EnvNonBasePos_lift hm hg hθ hsh hst hst' hlst hnbp)
      (Thm.conjI (by otype) (by otype) (PrefixLiftRel_EnvSmallTyOK hm hΔ hΔ' hg hθ hsh hst hst' hpre hst0)
        (Thm.conjI (by otype) (by otype) (CtxNatCodeT_lift_CtxExtRel hm hΔ hΔ' hρ hctx hnc)
          (Thm.conjI (by otype) (by otype) hlen' ?_))))
  ointro_c; ointro_c; ointro_c hlk
  olift_c hpre; olift_c hpre; olift_c hpre; olift_c hlen; olift_c hlen; olift_c hlen; olift_c hevs; olift_c hevs; olift_c hevs
  let Γ3 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hlk
  have hltρ : Thm envM Γ3 (.bvar 2 <ₒ lenListT ρ.lift.lift.lift) := by
    orw_ [hlen]; exact lookT_lt_lenListT (by otype) (by otype) (by otype) hlk
  have s0 := Thm.allE (Thm.allE hevs (by otype : Tm envM Γ3 (.bvar 2))) (by otype : Tm envM Γ3 (.bvar 1)); onorm_c at s0
  have s := s0.mp hlk
  orw_ [nthBvarT_liftListT_zero (by otype) (by otype) (by otype) (by otype),
    parSubT_liftListT (by otype) (by otype) (by otype) (by otype),
    nthExprT_liftListT_zero_lt (by otype) (by otype) (by otype) hltρ]
  exact EvCasesOK_lift (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hpre s

theorem EvEnvRel_beta_cons {Γ : List VExpr} {Δ g γ θ sh st ρ D a' ca : VExpr}
    (hΔ : Tm envM Γ Δ) (hg : Tm envM Γ g) (hγ : Tm envM Γ γ) (hθ : Tm envM Γ θ)
    (hsh : Tm envM Γ sh) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ)
    (hD : Tm envM Γ D) (ha' : Tm envM Γ a') (hca : Tm envM Γ ca)
    (henv : Thm envM Γ (EvEnvRel Δ g γ θ sh st ρ))
    (hDs : Thm envM Γ (sortsOKT D =ₒ zero))
    (hDge1 : Thm envM Γ (lit 1 ≤ₒ flevelT D γ))
    (hDle3 : Thm envM Γ (flevelT D γ ≤ₒ lit 3))
    (hD3 : Thm envM Γ (flevelT D γ =ₒ lit 3 →ₒ isLargeFamT D =ₒ zero))
    (hD4 : Thm envM Γ (zero <ₒ isLargeT D γ →ₒ flevelT D γ =ₒ lit 2 →ₒ Case4HeadT D =ₒ zero))
    (hDsn : Thm envM Γ (isLargeT D γ =ₒ zero →ₒ NoLargeSortT D =ₒ zero))
    (hbD : Thm envM Γ (BaseTyOK Δ (parSubT θ sh D) st))
    (hsD : Thm envM Γ (SmallTyOK (parSubT θ sh D) Δ st))
    (ha'ns : Thm envM Γ (NoLargeSortT a' =ₒ zero))
    (ha'fl : Thm envM Γ (flevelT a' (stγ st) =ₒ sub (flevelT D γ) (lit 1)))
    (ha'ok : Thm envM Γ (KrCasesOKFull Δ a' a' (parSubT θ sh D) st))
    (ha'c4 : Thm envM Γ (Case4HeadT D =ₒ zero →ₒ ∀ₒ m, ∀ₒ γ1, flevelT (liftT m a'.lift.lift zero) γ1 =ₒ lit 1))
    (ha'nbp : Thm envM Γ (flevelT (parSubT θ sh D) (stγ st) =ₒ lit 2 →ₒ
      zero <ₒ isLargeT (parSubT θ sh D) (stγ st) →ₒ
      (zero <ₒ Case4BaseT (parSubT θ sh D) →ₒ zero <ₒ isParamMotiveLamT (krT a' st)) ∧ₒ
      HygieneT (krT (parSubT θ sh D) st) =ₒ lit 1))
    (ha'sm : Thm envM Γ (SmallTyOK a' Δ st))
    (hdca : Thm envM Γ (BDeriv natT Δ ca ca natCode))
    (ha'ev : Thm envM Γ (EvCasesOK Δ a' (parSubT θ sh D) st ca)) :
    Thm envM Γ (EvEnvRel Δ (S (pair D g)) (S (pair (sub (flevelT D γ) (lit 1)) γ))
      (S (pair a' θ)) sh st (S (pair ca ρ))) := by
  unfold EvEnvRel at henv ⊢
  have htf := Thm.conjE1 (by otype) (by otype) henv
  have r1 := Thm.conjE2 (by otype) (by otype) henv
  have hnbp := Thm.conjE1 (by otype) (by otype) r1
  have r2 := Thm.conjE2 (by otype) (by otype) r1
  have hst0 := Thm.conjE1 (by otype) (by otype) r2
  have r3 := Thm.conjE2 (by otype) (by otype) r2
  have hnc := Thm.conjE1 (by otype) (by otype) r3
  have r4 := Thm.conjE2 (by otype) (by otype) r3
  have hlen := Thm.conjE1 (by otype) (by otype) r4
  have hevs := Thm.conjE2 (by otype) (by otype) r4
  have hlen' : Thm envM Γ (lenListT (S (pair ca ρ)) =ₒ lenListT (S (pair D g))) := by
    orw_ [lenListT_cons hca hρ, lenListT_cons hD hg, hlen]
  refine Thm.conjI (by otype) (by otype)
    (TypeEnvRelFull_beta_cons_raw hΔ hg hγ hθ hsh hst hD ha' htf hDs hDge1 hDle3 hD3 hD4 hDsn ha'ns ha'fl ha'ok ha'c4)
    (Thm.conjI (by otype) (by otype) (EnvNonBasePos_beta_cons hg hθ hsh hst hD ha' hnbp ha'nbp)
      (Thm.conjI (by otype) (by otype) (EnvSmallTyOK_beta_cons hΔ hg hθ hsh hst hD ha' hbD hsD ha'sm hst0)
        (Thm.conjI (by otype) (by otype) (CtxNatCodeT_cons hΔ hca hρ hdca hnc)
          (Thm.conjI (by otype) (by otype) hlen' ?_))))
  ointro_c; ointro_c; ointro_c hlk
  olift_c ha'ev; olift_c ha'ev; olift_c ha'ev; olift_c hevs; olift_c hevs; olift_c hevs
  refine cases_zero_succ (by otype : Tm envM _ (.bvar 2)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hlk; olift_c ha'ev
    orw_ [hz, lookT_cons_zero (by otype) (by otype)] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp (osymmM hlk)
    orw_ [hAeq, hz, nthBvarT_zero_cons (by otype) (by otype) (by otype),
      parSubT_cons_lift1_zero (by otype) (by otype) (by otype) (by otype),
      nthExprT_zero_cons (by otype) (by otype) Obj.zeroTy]
    exact ha'ev
  · ointro_c; ointro_c hiS; olift_c hlk; olift_c hlk; olift_c hevs; olift_c hevs
    orw_ [hiS, lookT_cons_succ (by otype) (by otype) (by otype)] at hlk
    refine cases_zero_succ (by otype : Tm envM _ (lookT g.lift.lift.lift.lift.lift (.bvar 1))) (by otype)
      (by ointro_c hz; olift_c hlk; orw_ [hz, ifzT_zero] at hlk; exact Thm.exfalso ((zero_ne_succ (by otype)).mp hlk) (by otype)) ?_
    ointro_c; ointro_c hS0; olift_c hlk; olift_c hlk; olift_c hiS; olift_c hiS; olift_c hevs; olift_c hevs
    orw_ [hS0, ifzT_succ, sub_one_succ] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp (osymmM hlk)
    orw_ [hAeq, hiS, nthBvarT_succ_cons (by otype) (by otype) (by otype) (by otype),
      parSubT_cons_lift1_zero (by otype) (by otype) (by otype) (by otype),
      nthExprT_succ_cons (by otype) (by otype) (by otype) Obj.zeroTy]
    have s := Thm.allE (Thm.allE hevs (by otype : Tm envM _ (.bvar 3))) (by otype : Tm envM _ (.bvar 1))
    onorm_c at s
    exact s.mp hS0

/-- Extension for `lamDF` / `eta` when `flevel D' = 1`: builds `Δ3 = trueST :: EvT (lift 1 kD 0) (bvar 0) :: natCode :: Δ`. -/
theorem EvEnvRel_ext_small_prop {Γ : List VExpr} {Δ g γ θ sh st ρ D : VExpr}
    (hΔ : Tm envM Γ Δ) (hg : Tm envM Γ g) (hγ : Tm envM Γ γ) (hθ : Tm envM Γ θ)
    (hsh : Tm envM Γ sh) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ) (hD : Tm envM Γ D)
    (henv : Thm envM Γ (EvEnvRel Δ g γ θ sh st ρ))
    (hDs : Thm envM Γ (sortsOKT D =ₒ zero))
    (hDfl1 : Thm envM Γ (flevelT D γ =ₒ lit 1))
    (hDns : Thm envM Γ (NoLargeSortT D =ₒ zero))
    (hbD : Thm envM Γ (BaseTyOK Δ (parSubT θ sh D) st))
    (hsD : Thm envM Γ (SmallTyOK (parSubT θ sh D) Δ st)) :
    let D' := parSubT θ sh D
    let kD := krT D' st
    let Δ1 := S (pair natCode Δ)
    let st1 := extSt zero st
    let Δ2 := S (pair (EvT (liftT (lit 1) kD zero) (bvarE zero)) Δ1)
    let st2 := extSt zero st1
    let Δ3 := S (pair trueST Δ2)
    let st3 := extSt (liftT (lit 2) D' zero) st2
    Thm envM Γ (EvEnvRel Δ3 (S (pair D g)) (S (pair zero γ))
      (extSubT (liftListT (lit 2) zero θ)) (S (add (lit 2) sh)) st3
      (S (pair (bvarE (lit 2)) (liftListT (lit 3) zero ρ)))) := by
  intro D' kD Δ1 st1 Δ2 st2 Δ3 st3
  have hD' : Tm envM Γ D' := parSubTTy hθ hsh hD
  have hkD : Tm envM Γ kD := krTTy hD' hst
  have hΔ1 : Tm envM Γ Δ1 := STy (pairTy natCodeTy hΔ)
  have hst1 : Tm envM Γ st1 := extStTy Obj.zeroTy hst
  have hEv0 : Tm envM Γ (EvT (liftT (lit 1) kD zero) (bvarE zero)) := EvTTy (liftTTy (litTy 1) hkD Obj.zeroTy) (bvarETy Obj.zeroTy)
  have hΔ2 : Tm envM Γ Δ2 := STy (pairTy hEv0 hΔ1)
  have hst2 : Tm envM Γ st2 := extStTy Obj.zeroTy hst1
  have hΔ3 : Tm envM Γ Δ3 := STy (pairTy trueSTTy hΔ2)
  have hst3 : Tm envM Γ st3 := extStTy (liftTTy (litTy 2) hD' Obj.zeroTy) hst2
  have hθ2 : Tm envM Γ (liftListT (lit 2) zero θ) := liftListTTy (litTy 2) Obj.zeroTy hθ
  have hsh2 : Tm envM Γ (add (lit 2) sh) := addTy (litTy 2) hsh
  have htf0 := Thm.conjE1 (by otype) (by otype) henv
  have hnbp0 := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) henv)
  have ed0 := unpackEnv hΔ hg hγ hθ hsh hst (Thm.conjI (by otype) (by otype) htf0 hnbp0)
  have hD'fl1 : Thm envM Γ (flevelT D' (stγ st) =ₒ lit 1) := by
    dsimp only [D']; orw_ [flevelT_parSubT hθ hsh hD hγ (stγTy hst) (ed0.hfv.cast (by simp only [obj_simp])), hDfl1]
  have hdkD : Thm envM Γ (BDeriv natT Δ kD kD predTyCode) := by
    unfold BaseTyOK at hbD; exact (Thm.conjE1 (by otype) (by otype) hbD).mp hD'fl1
  have hch1 : Thm envM Γ (CtxHygieneT Δ1) := CtxHygieneT_cons hΔ natCodeTy ed0.hch HygieneT_natCode
  have hdkD1 : Thm envM Γ (BDeriv natT Δ1 (liftT (lit 1) kD zero) (liftT (lit 1) kD zero) predTyCode) := by
    have hw := bweak1_cons natCode hΔ natCodeTy hkD hkD predTyCodeTy hdkD
    exact bcongr_ty (liftT_closed_expr predTy 0 closed_predTy (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)) hw
  have hhyg_ev := HygieneT_EvT hΔ1 (liftTTy (litTy 1) hkD Obj.zeroTy) (bvarETy Obj.zeroTy) hch1 hdkD1 (bvar_nat0 Δ hΔ)
  have hch2 : Thm envM Γ (CtxHygieneT Δ2) := CtxHygieneT_cons hΔ1 hEv0 hch1 hhyg_ev
  have hpre1 : Thm envM Γ (PrefixLiftRel (lit 1) Δ Δ1 st st1) :=
    PrefixLiftRel_step1 hΔ hΔ1 hst hst1 (StepLiftRel_intro hΔ natCodeTy Obj.zeroTy hst)
  have hpre12 : Thm envM Γ (PrefixLiftRel (lit 1) Δ1 Δ2 st1 st2) :=
    PrefixLiftRel_step1 hΔ1 hΔ2 hst1 hst2 (StepLiftRel_intro hΔ1 hEv0 Obj.zeroTy hst1)
  have hpre2 : Thm envM Γ (PrefixLiftRel (lit 2) Δ Δ2 st st2) := by
    have htr := PrefixLiftRel_trans (litTy 1) (litTy 1) hΔ hΔ1 hΔ2 hst hst1 hst2 hpre1 hpre12
    orw_ [add_lit 1 1] at htr; exact htr
  have hpre23 : Thm envM Γ (PrefixLiftRel (lit 1) Δ2 Δ3 st2 st3) :=
    PrefixLiftRel_step1 hΔ2 hΔ3 hst2 hst3 (StepLiftRel_intro hΔ2 trueSTTy (liftTTy (litTy 2) hD' Obj.zeroTy) hst2)
  have hpre3 : Thm envM Γ (PrefixLiftRel (lit 3) Δ Δ3 st st3) := by
    have htr := PrefixLiftRel_trans (litTy 2) (litTy 1) hΔ hΔ2 hΔ3 hst hst2 hst3 hpre2 hpre23
    orw_ [add_lit 1 2] at htr; exact htr
  have henv2 := EvEnvRel_lift (litTy 2) hΔ hΔ2 hg hγ hθ hsh hst hst2 hρ hpre2 hch2 henv
  unfold EvEnvRel at henv2
  have htf2 := Thm.conjE1 (by otype) (by otype) henv2
  have r1 := Thm.conjE2 (by otype) (by otype) henv2
  have hnbp2 := Thm.conjE1 (by otype) (by otype) r1
  have r2 := Thm.conjE2 (by otype) (by otype) r1
  have hst2_ok := Thm.conjE1 (by otype) (by otype) r2
  have r3 := Thm.conjE2 (by otype) (by otype) r2
  have hnc2 := Thm.conjE1 (by otype) (by otype) r3
  have r4 := Thm.conjE2 (by otype) (by otype) r3
  have hlen2 := Thm.conjE1 (by otype) (by otype) r4
  have hevs2 := Thm.conjE2 (by otype) (by otype) r4
  have hD2eq : Thm envM Γ (parSubT (liftListT (lit 2) zero θ) (add (lit 2) sh) D =ₒ liftT (lit 2) D' zero) :=
    parSubT_liftListT (litTy 2) hθ hsh hD
  have hlst2 := PrefixLiftRel_to_LiftStRel (litTy 2) hΔ hΔ2 hst hst2 hpre2
  have hD2fl1 : Thm envM Γ (flevelT (liftT (lit 2) D' zero) (stγ st2) =ₒ lit 1) := by
    orw_ [LiftStRel_flevel (litTy 2) hst hst2 hD' hlst2, hD'fl1]
  have hdom2 : Thm envM Γ (domT (parSubT (liftListT (lit 2) zero θ) (add (lit 2) sh) D) st2 =ₒ trueST) := by
    orw_ [hD2eq]; unfold domT; orw_ [hD2fl1, lit_sub 1 1, ifzT_zero]
  have hst3_eq : Thm envM Γ (extSt (parSubT (liftListT (lit 2) zero θ) (add (lit 2) sh) D) st2 =ₒ st3) := by
    dsimp only [st3]; orw_ [hD2eq]
  have hbD2 : Thm envM Γ (BaseTyOK Δ2 (parSubT (liftListT (lit 2) zero θ) (add (lit 2) sh) D) st2) := by
    orw_ [hD2eq]; exact PrefixLiftRel_BaseTyOK (litTy 2) hΔ hΔ2 hst hst2 hD' hpre2 hbD
  have hsD2 : Thm envM Γ (SmallTyOK (parSubT (liftListT (lit 2) zero θ) (add (lit 2) sh) D) Δ2 st2) := by
    orw_ [hD2eq]; exact PrefixLiftRel_SmallTyOK (litTy 2) hΔ hΔ2 hst hst2 hD' hpre2 hsD
  have htf3_raw := TypeEnvRelFull_ext_small_hyg hΔ2 hg hγ hθ2 hsh2 hst2 hD htf2 hDs hDns
    (by orw_ [hDfl1]; exact le_refl (litTy 1)) (by orw_ [hDfl1]; exact lit_le (by decide : 1 ≤ 2))
    (by orw_ [hdom2]; exact HygieneT_trueST)
  have hsub1 : Thm envM Γ (sub (flevelT D γ) (lit 1) =ₒ zero) := by orw_ [hDfl1, lit_sub 1 1]
  have htf3 : Thm envM Γ (TypeEnvRelFull Δ3 (S (pair D g)) (S (pair zero γ))
      (extSubT (liftListT (lit 2) zero θ)) (S (add (lit 2) sh)) st3) := by
    orw_ [hdom2, hst3_eq, hsub1] at htf3_raw; exact htf3_raw
  have ed2 := unpackEnv hΔ2 hg hγ hθ2 hsh2 hst2 (Thm.conjI (by otype) (by otype) htf2 hnbp2)
  have hnbp3_raw := EnvNonBasePos_ext_small hg hθ2 hsh2 hst2 hD hDns ed2.hnsv hnbp2
  have hnbp3 : Thm envM Γ (EnvNonBasePos (S (pair D g)) (extSubT (liftListT (lit 2) zero θ)) (S (add (lit 2) sh)) st3) := by
    orw_ [hst3_eq] at hnbp3_raw; exact hnbp3_raw
  have hst3_raw := EnvSmallTyOK_ext_small hΔ2 hg hθ2 hsh2 hst2 hD hbD2 hsD2 hst2_ok
  have hst3_ok : Thm envM Γ (EnvSmallTyOK Δ3 (S (pair D g)) (extSubT (liftListT (lit 2) zero θ)) (S (add (lit 2) sh)) st3) := by
    orw_ [hdom2, hst3_eq] at hst3_raw; exact hst3_raw
  -- Code list typing for `S (pair (bvarE 2) (liftListT 3 0 ρ))`:
  have hctx23 := PrefixLiftRel_to_CtxExtRel (litTy 1) hΔ2 hΔ3 hst2 hst3 hpre23
  have hnc3_tail : Thm envM Γ (CtxNatCodeT Δ3 (liftListT (lit 3) zero ρ)) := by
    have h := CtxNatCodeT_lift_CtxExtRel (litTy 1) hΔ2 hΔ3 (liftListTTy (litTy 2) Obj.zeroTy hρ) hctx23 hnc2
    orw_ [liftListT_add_zero (litTy 1) (litTy 2) hρ, add_lit 1 2] at h; exact h
  have hdb2 : Thm envM Γ (BDeriv natT Δ3 (bvarE (lit 2)) (bvarE (lit 2)) natCode) := by
    have h0 := bvar_nat0 Δ hΔ
    have h1 := bweak1_cons (EvT (liftT (lit 1) kD zero) (bvarE zero)) hΔ1 hEv0 (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) natCodeTy h0
    have h2 := bweak1_cons trueST hΔ2 trueSTTy (liftTTy (litTy 1) (bvarETy Obj.zeroTy) Obj.zeroTy)
      (liftTTy (litTy 1) (bvarETy Obj.zeroTy) Obj.zeroTy) (liftTTy (litTy 1) natCodeTy Obj.zeroTy) h1
    have hb : Thm envM Γ (liftT (lit 1) (liftT (lit 1) (bvarE zero) zero) zero =ₒ bvarE (lit 2)) := by
      orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1),
        liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1]
    have hn : Thm envM Γ (liftT (lit 1) (liftT (lit 1) natCode zero) zero =ₒ natCode) := by
      unfold natCode; orw_ [liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy),
        liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)]
    exact bcongr_ty hn (bcongr_lr hb hb h2)
  have hnc3 := CtxNatCodeT_cons hΔ3 (bvarETy (litTy 2)) (liftListTTy (litTy 3) Obj.zeroTy hρ) hdb2 hnc3_tail
  -- EvCasesOK for variable 0 (`bvar 0 : liftT 3 D' 0` with code `bvarE 2` in `Δ3`):
  have hlst3 := PrefixLiftRel_to_LiftStRel (litTy 3) hΔ hΔ3 hst hst3 hpre3
  have hD3fl1 : Thm envM Γ (flevelT (liftT (lit 3) D' zero) (stγ st3) =ₒ lit 1) := by
    orw_ [LiftStRel_flevel (litTy 3) hst hst3 hD' hlst3, hD'fl1]
  have hev0 : Thm envM Γ (EvCasesOK Δ3 (bvarE zero) (liftT (lit 3) D' zero) st3 (bvarE (lit 2))) := by
    unfold EvCasesOK EvCasesSmallOK
    refine Thm.conjI (by otype) (by otype)
      (Thm.conjI (by otype) (by otype) ?_
        (by ointro_c hf2; ointro_c _h; olift_c hD3fl1; olift_c hD3fl1; olift_c hf2; orw_ [hD3fl1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype)))
      (by ointro_c hf2; ointro_c _h; olift_c hD3fl1; olift_c hD3fl1; olift_c hf2; orw_ [hD3fl1] at hf2; exact Thm.exfalso ((lit_ne (by decide : 1 ≠ 2)).mp hf2) (by otype))
    ointro_c _h; olift_c hlst3
    let Γ1 := (fun {Γ} (_ : Thm envM Γ _) => Γ) _h
    have hD'1 : Tm envM Γ1 D'.lift := weakNat (parSubTTy hθ hsh hD)
    have hkD1 : Tm envM Γ1 kD.lift := weakNat (krTTy (parSubTTy hθ hsh hD) hst)
    have hΔ1' : Tm envM Γ1 Δ1.lift := weakNat (STy (pairTy natCodeTy hΔ))
    have hst1' : Tm envM Γ1 st.lift := weakNat hst
    have hst3' : Tm envM Γ1 st3.lift := weakNat (extStTy (liftTTy (litTy 2) (parSubTTy hθ hsh hD) Obj.zeroTy) (extStTy Obj.zeroTy (extStTy Obj.zeroTy hst)))
    have hEv1 : Tm envM Γ1 (EvT (liftT (lit 1) kD.lift zero) (bvarE zero)) :=
      EvTTy (liftTTy (litTy 1) hkD1 Obj.zeroTy) (bvarETy Obj.zeroTy)
    have hb0_2 := BInhabT_bvar0 hΔ1' hEv1
    have hb0_3 := BInhabT_weak1_cons (STy (pairTy hEv1 hΔ1')) trueSTTy (liftTTy (litTy 1) hEv1 Obj.zeroTy) hb0_2
    have hL1kD : Tm envM Γ1 (liftT (lit 1) kD.lift zero) := liftTTy (litTy 1) hkD1 Obj.zeroTy
    have hL2kD : Tm envM Γ1 (liftT (lit 1) (liftT (lit 1) kD.lift zero) zero) := liftTTy (litTy 1) hL1kD Obj.zeroTy
    have hL1b0 : Tm envM Γ1 (liftT (lit 1) (bvarE zero) zero) := liftTTy (litTy 1) (bvarETy Obj.zeroTy) Obj.zeroTy
    have heq : Thm envM Γ1 (liftT (lit 1) (liftT (lit 1) (EvT (liftT (lit 1) kD.lift zero) (bvarE zero)) zero) zero =ₒ
        EvT (krT (liftT (lit 3) D'.lift zero) st3.lift) (bvarE (lit 2))) := by
      have hkr3 := LiftStRel_kr (litTy 3) hst1' hst3' hD'1 hlst3
      have hkr3' : Thm envM Γ1 (krT (liftT (lit 3) D'.lift zero) st3.lift =ₒ liftT (lit 3) kD.lift zero) := by
        simpa only [kD, VExpr.lift, krT_liftN] using hkr3
      orw_ [liftT_EvT (litTy 1) hL1kD (bvarETy Obj.zeroTy) Obj.zeroTy,
        liftT_EvT (litTy 1) hL2kD hL1b0 Obj.zeroTy,
        liftT_add_zero (litTy 1) (litTy 1) hkD1, add_lit 1 1,
        liftT_add_zero (litTy 1) (litTy 2) hkD1, add_lit 1 2,
        liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1),
        liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1,
        hkr3']
    have hΔ3' : Tm envM Γ1 Δ3.lift :=
      weakNat (STy (pairTy trueSTTy (STy (pairTy (EvTTy (liftTTy (litTy 1) (krTTy (parSubTTy hθ hsh hD) hst) Obj.zeroTy) (bvarETy Obj.zeroTy)) (STy (pairTy natCodeTy hΔ))))))
    have hb0_3' : Thm envM Γ1 (BInhabT Δ3.lift (liftT (lit 1) (liftT (lit 1) (EvT (liftT (lit 1) kD.lift zero) (bvarE zero)) zero) zero)) :=
      hb0_3.cast (by simp only [Δ3, Δ2, Δ1, kD, D', VExpr.lift, obj_simp])
    exact BInhabT_congr hΔ3' hΔ3' (liftTTy (litTy 1) (liftTTy (litTy 1) hEv1 Obj.zeroTy) Obj.zeroTy)
      (EvTTy (krTTy (liftTTy (litTy 3) hD'1 Obj.zeroTy) hst3') (bvarETy (litTy 2)))
      (Thm.refl hΔ3') heq hb0_3'
  have hlen3 : Thm envM Γ (lenListT (S (pair (bvarE (lit 2)) (liftListT (lit 3) zero ρ))) =ₒ lenListT (S (pair D g))) := by
    orw_ [lenListT_cons (bvarETy (litTy 2)) (by otype), lenListT_cons hD hg, lenListT_liftListT_eq (litTy 3) Obj.zeroTy hρ,
      ← lenListT_liftListT_eq (litTy 2) Obj.zeroTy hρ, hlen2]
  unfold EvEnvRel
  refine Thm.conjI (by otype) (by otype) htf3
    (Thm.conjI (by otype) (by otype) hnbp3
      (Thm.conjI (by otype) (by otype) hst3_ok
        (Thm.conjI (by otype) (by otype) hnc3
          (Thm.conjI (by otype) (by otype) hlen3 ?_))))
  ointro_c; ointro_c; ointro_c hlk
  olift_c hev0; olift_c hev0; olift_c hev0; olift_c hevs2; olift_c hevs2; olift_c hevs2
  olift_c hlen2; olift_c hlen2; olift_c hlen2
  olift_c hpre23; olift_c hpre23; olift_c hpre23; olift_c hD2eq; olift_c hD2eq; olift_c hD2eq
  refine cases_zero_succ (by otype : Tm envM _ (.bvar 2)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hlk; olift_c hev0; olift_c hD2eq
    orw_ [hz, lookT_cons_zero (by otype) (by otype)] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp (osymmM hlk)
    orw_ [hAeq, hz, nthBvarT_extSubT_zero (by otype) (by otype),
      parSubT_ext_lift1_zero (by otype) (by otype) (by otype), hD2eq,
      liftT_add_zero (litTy 1) (litTy 2) (by otype), add_lit 1 2,
      nthExprT_zero_cons (by otype) (by otype) Obj.zeroTy]
    exact hev0
  · ointro_c; ointro_c hiS; olift_c hlk; olift_c hlk; olift_c hevs2; olift_c hevs2; olift_c hlen2; olift_c hlen2; olift_c hpre23; olift_c hpre23
    orw_ [hiS, lookT_cons_succ (by otype) (by otype) (by otype)] at hlk
    refine cases_zero_succ (by otype : Tm envM _ (lookT g.lift.lift.lift.lift.lift (.bvar 1))) (by otype)
      (by ointro_c hz; olift_c hlk; orw_ [hz, ifzT_zero] at hlk; exact Thm.exfalso ((zero_ne_succ (by otype)).mp hlk) (by otype)) ?_
    ointro_c; ointro_c hS0; olift_c hlk; olift_c hlk; olift_c hiS; olift_c hiS; olift_c hevs2; olift_c hevs2; olift_c hlen2; olift_c hlen2; olift_c hpre23; olift_c hpre23
    let Γ7 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hS0
    orw_ [hS0, ifzT_succ, sub_one_succ] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp (osymmM hlk)
    have hltρ : Thm envM Γ7 (.bvar 3 <ₒ lenListT ρ.lift.lift.lift.lift.lift.lift.lift) := by
      orw_ [← lenListT_liftListT_eq (litTy 2) Obj.zeroTy (by otype), hlen2]
      exact lookT_lt_lenListT (by otype) (by otype) (by otype) hS0
    have s0 := Thm.allE (Thm.allE hevs2 (by otype : Tm envM _ (.bvar 3))) (by otype : Tm envM _ (.bvar 1)); onorm_c at s0
    have s := s0.mp hS0
    have hl := EvCasesOK_lift (litTy 1) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hpre23 s
    have hρ7 : Tm envM Γ7 ρ.lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hρ))))))
    have hθ7 : Tm envM Γ7 θ.lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hθ))))))
    have hsh7 : Tm envM Γ7 sh.lift.lift.lift.lift.lift.lift.lift := weakNat (weakNat (weakNat (weakNat (weakNat (weakNat (weakNat hsh))))))
    have hb3 : Tm envM Γ7 (.bvar 3) := HasType.bvar (.succ (.succ (.succ .zero)))
    have hb1 : Tm envM Γ7 (.bvar 1) := HasType.bvar (.succ .zero)
    have hcode : Thm envM Γ7 (nthExprT (S (.bvar 3)) (S (pair (bvarE (lit 2)) (liftListT (lit 3) zero ρ.lift.lift.lift.lift.lift.lift.lift))) zero =ₒ
        liftT (lit 1) (nthExprT (.bvar 3) (liftListT (lit 2) zero ρ.lift.lift.lift.lift.lift.lift.lift) zero) zero) := by
      orw_ [nthExprT_succ_cons hb3 (bvarETy (litTy 2)) (liftListTTy (litTy 3) Obj.zeroTy hρ7) Obj.zeroTy,
        nthExprT_liftListT_zero_lt hb3 (litTy 3) hρ7 hltρ,
        nthExprT_liftListT_zero_lt hb3 (litTy 2) hρ7 hltρ,
        liftT_add_zero (litTy 1) (litTy 2) (nthExprTTy hb3 hρ7 Obj.zeroTy), add_lit 1 2]
    have hbv : Thm envM Γ7 (nthBvarT (S (.bvar 3)) (extSubT (liftListT (lit 2) zero θ.lift.lift.lift.lift.lift.lift.lift)) (S (add (lit 2) sh.lift.lift.lift.lift.lift.lift.lift)) =ₒ
        liftT (lit 1) (nthBvarT (.bvar 3) (liftListT (lit 2) zero θ.lift.lift.lift.lift.lift.lift.lift) (add (lit 2) sh.lift.lift.lift.lift.lift.lift.lift)) zero) :=
      nthBvarT_extSubT_succ hb3 (liftListTTy (litTy 2) Obj.zeroTy hθ7) (addTy (litTy 2) hsh7)
    have hps : Thm envM Γ7 (parSubT (extSubT (liftListT (lit 2) zero θ.lift.lift.lift.lift.lift.lift.lift)) (S (add (lit 2) sh.lift.lift.lift.lift.lift.lift.lift)) (liftT (lit 1) (.bvar 1) zero) =ₒ
        liftT (lit 1) (parSubT (liftListT (lit 2) zero θ.lift.lift.lift.lift.lift.lift.lift) (add (lit 2) sh.lift.lift.lift.lift.lift.lift.lift) (.bvar 1)) zero) :=
      parSubT_ext_lift1_zero (liftListTTy (litTy 2) Obj.zeroTy hθ7) (addTy (litTy 2) hsh7) hb1
    dsimp only [Γ7] at hcode hbv hps
    orw_ [hAeq, hiS, hbv, hps, hcode]
    exact hl

/-- Extension for `lamDF` / `eta` when `flevel D' = 2, isLarge D' = 0`:
    builds `Δ3 = EvT (appE (lift 2 rD 0) (bvar 1)) (bvar 0) :: natCode :: kD :: Δ`. -/
theorem EvEnvRel_ext_small_type {Γ : List VExpr} {Δ g γ θ sh st ρ D : VExpr}
    (hΔ : Tm envM Γ Δ) (hg : Tm envM Γ g) (hγ : Tm envM Γ γ) (hθ : Tm envM Γ θ)
    (hsh : Tm envM Γ sh) (hst : Tm envM Γ st) (hρ : Tm envM Γ ρ) (hD : Tm envM Γ D)
    (henv : Thm envM Γ (EvEnvRel Δ g γ θ sh st ρ))
    (hDs : Thm envM Γ (sortsOKT D =ₒ zero))
    (hDfl2 : Thm envM Γ (flevelT D γ =ₒ lit 2))
    (hDns : Thm envM Γ (NoLargeSortT D =ₒ zero))
    (hbD : Thm envM Γ (BaseTyOK Δ (parSubT θ sh D) st))
    (hsD : Thm envM Γ (SmallTyOK (parSubT θ sh D) Δ st)) :
    let D' := parSubT θ sh D
    let kD := krT D' st
    let rD := rzT D' st
    let Δ1 := S (pair kD Δ)
    let st1 := extSt D' st
    let Δ2 := S (pair natCode Δ1)
    let st2 := extSt zero st1
    let Δ3 := S (pair (EvT (appE (liftT (lit 2) rD zero) (bvarE (lit 1))) (bvarE zero)) Δ2)
    let st3 := extSt zero st2
    Thm envM Γ (EvEnvRel Δ3 (S (pair D g)) (S (pair (lit 1) γ))
      (liftListT (lit 2) zero (extSubT θ)) (add (lit 2) (S sh)) st3
      (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ)))) := by
  intro D' kD rD Δ1 st1 Δ2 st2 Δ3 st3
  have htf0 := Thm.conjE1 (by otype) (by otype) henv
  have r1 := Thm.conjE2 (by otype) (by otype) henv
  have hnbp0 := Thm.conjE1 (by otype) (by otype) r1
  have r2 := Thm.conjE2 (by otype) (by otype) r1
  have hst0 := Thm.conjE1 (by otype) (by otype) r2
  have r3 := Thm.conjE2 (by otype) (by otype) r2
  have hnc0 := Thm.conjE1 (by otype) (by otype) r3
  have r4 := Thm.conjE2 (by otype) (by otype) r3
  have hlen0 := Thm.conjE1 (by otype) (by otype) r4
  have hevs0 := Thm.conjE2 (by otype) (by otype) r4
  have ed0 := unpackEnv hΔ hg hγ hθ hsh hst (Thm.conjI (by otype) (by otype) htf0 hnbp0)
  have hD'fl2 : Thm envM Γ (flevelT D' (stγ st) =ₒ lit 2) := by
    dsimp only [D']; orw_ [flevelT_parSubT hθ hsh hD hγ (stγTy hst) (ed0.hfv.cast (by simp only [obj_simp])), hDfl2]
  have hD'ns : Thm envM Γ (NoLargeSortT D' =ₒ zero) := NoLargeSortT_parSubT hθ hsh hD hDns ed0.hnsv
  have hD'sm : Thm envM Γ (isLargeT D' (stγ st) =ₒ zero) := isLargeT_zero_of_NoLargeSortT (by otype) (stγTy hst) hD'ns
  have hdom0 : Thm envM Γ (domT D' st =ₒ kD) := by
    unfold domT; orw_ [hD'fl2, lit_sub 2 1]; rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
  -- Extract `BDeriv natT Δ kD kD (sortE u)` and `BDeriv natT Δ rD rD (piE kD predTyCode)` from `hbD`:
  have hexD : Thm envM Γ (∃ₒ u, le1T u =ₒ zero ∧ₒ BDeriv natT Δ.lift kD.lift kD.lift (sortE u) ∧ₒ BDeriv natT Δ.lift rD.lift rD.lift (piE kD.lift predTyCode)) := by
    unfold BaseTyOK at hbD
    exact (((Thm.conjE2 (by otype) (by otype) hbD).mp hD'fl2).mp hD'sm).cast (by simp only [D', kD, rD, VExpr.lift, obj_simp])
  have hch123 : Thm envM Γ (HygieneT kD =ₒ zero ∧ₒ CtxHygieneT Δ3) := by
    have hch0 := ed0.hch
    refine Thm.exEHT (by otype) (by otype) hexD (fun _ hw => ?_)
    onorm_c at hw ⊢; olift_c hch0; olift_c hch0
    have hdk := Thm.conjE1 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw)
    have hdr := Thm.conjE2 (by otype) (by otype) (Thm.conjE2 (by otype) (by otype) hw)
    have hhyg_k := Thm.conjE1 (by otype) (by otype) (bdefeq_hygiene_nat (by otype) (by otype) (by otype) (by otype) hdk hch0)
    have hch1 := CtxHygieneT_cons (by otype) (by otype) hch0 hhyg_k
    have hch2 := CtxHygieneT_cons (by otype) natCodeTy hch1 HygieneT_natCode
    let Γw := (fun {Γ} (_ : Thm envM Γ _) => Γ) hw
    have hΔw : Tm envM Γw Δ.lift.lift := weakNat (weakNat hΔ)
    have hkDw : Tm envM Γw kD.lift.lift := weakNat (weakNat (krTTy (parSubTTy hθ hsh hD) hst))
    have hΔ1w : Tm envM Γw Δ1.lift.lift := weakNat (weakNat (STy (pairTy (krTTy (parSubTTy hθ hsh hD) hst) hΔ)))
    have hΔ2w : Tm envM Γw Δ2.lift.lift := weakNat (weakNat (STy (pairTy natCodeTy (STy (pairTy (krTTy (parSubTTy hθ hsh hD) hst) hΔ)))))
    have hctx2 : Thm envM Γw (CtxExtRel (lit 2) Δ.lift.lift Δ2.lift.lift) := by
      have htr := CtxExtRel_trans (litTy 1) (litTy 1) hΔw (STy (pairTy hkDw hΔw)) (STy (pairTy natCodeTy (STy (pairTy hkDw hΔw))))
        (CtxExtRel_cons hkDw hΔw) (CtxExtRel_cons natCodeTy (STy (pairTy hkDw hΔw)))
      orw_ [add_lit 1 1] at htr
      exact htr.cast (by simp only [Δ2, Δ1, kD, D', VExpr.lift, obj_simp])
    have hdr2 := CtxExtRel_apply (litTy 2) hΔw hΔ2w (weakNat (weakNat (rzTTy (parSubTTy hθ hsh hD) hst)))
      (weakNat (weakNat (rzTTy (parSubTTy hθ hsh hD) hst))) (piETy hkDw predTyCodeTy) hctx2 hdr
    have hpiL : Thm envM Γw (liftT (lit 2) (piE kD.lift.lift predTyCode) zero =ₒ piE (liftT (lit 2) kD.lift.lift zero) predTyCode) := by
      unfold piE tagT; orw_ [liftT_forallE (litTy 2) hkDw predTyCodeTy Obj.zeroTy,
        liftT_predTyCode (litTy 2) (STy Obj.zeroTy)]
    have hdr2' := bcongr_ty hpiL hdr2
    have hb1_k : Thm envM Γw (BDeriv natT Δ2.lift.lift (bvarE (lit 1)) (bvarE (lit 1)) (liftT (lit 2) kD.lift.lift zero)) := by
      have h0 := bbvar (T := natT) (lookT_cons_zero hkDw hΔw)
      have h1 := bweak1_cons natCode (STy (pairTy hkDw hΔw)) natCodeTy (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) (liftTTy (litTy 1) hkDw Obj.zeroTy) h0
      have hb : Thm envM Γw (liftT (lit 1) (bvarE zero) zero =ₒ bvarE (lit 1)) := by
        orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
      have h2k : Thm envM Γw (liftT (lit 1) (liftT (lit 1) kD.lift.lift zero) zero =ₒ liftT (lit 2) kD.lift.lift zero) := by
        orw_ [liftT_add_zero (litTy 1) (litTy 1) hkDw, add_lit 1 1]
      exact (bcongr_ty h2k (bcongr_lr hb hb h1)).cast (by simp only [Δ2, Δ1, kD, D', VExpr.lift, obj_simp])
    have happ_r := bcongr_ty (instT_closed_expr predTy 0 closed_predTy (bvarETy (litTy 1)) Obj.zeroTy (le_refl Obj.zeroTy))
      (BDeriv.appDF hΔ2w (liftTTy (litTy 2) hkDw Obj.zeroTy) predTyCodeTy (liftTTy (litTy 2) (weakNat (weakNat (rzTTy (parSubTTy hθ hsh hD) hst))) Obj.zeroTy)
        (liftTTy (litTy 2) (weakNat (weakNat (rzTTy (parSubTTy hθ hsh hD) hst))) Obj.zeroTy) (bvarETy (litTy 1)) (bvarETy (litTy 1)) hdr2' hb1_k)
    have hbn0 : Thm envM Γw (BDeriv natT Δ2.lift.lift (bvarE zero) (bvarE zero) natCode) :=
      (bvar_nat0 Δ1.lift.lift hΔ1w).cast (by simp only [Δ2, Δ1, kD, D', VExpr.lift, obj_simp])
    have hch2' : Thm envM Γw (CtxHygieneT Δ2.lift.lift) :=
      hch2.cast (by simp only [Δ2, Δ1, kD, D', VExpr.lift, obj_simp])
    have hEvw : Tm envM Γw (EvT (appE (liftT (lit 2) rD.lift.lift zero) (bvarE (lit 1))) (bvarE zero)) :=
      EvTTy (appETy (liftTTy (litTy 2) (weakNat (weakNat (rzTTy (parSubTTy hθ hsh hD) hst))) Obj.zeroTy) (bvarETy (litTy 1))) (bvarETy Obj.zeroTy)
    have hhyg_ev := HygieneT_EvT hΔ2w (appETy (liftTTy (litTy 2) (weakNat (weakNat (rzTTy (parSubTTy hθ hsh hD) hst))) Obj.zeroTy) (bvarETy (litTy 1)))
      (bvarETy Obj.zeroTy) hch2' happ_r hbn0
    exact (Thm.conjI (EqNTy (HygieneTTy hkDw) Obj.zeroTy) (CtxHygieneT_ty (STy (pairTy hEvw hΔ2w)))
      hhyg_k (CtxHygieneT_cons hΔ2w hEvw hch2' hhyg_ev)).cast (by simp only [Δ3, Δ2, Δ1, rD, kD, D', VExpr.lift, obj_simp])
  have hhyg_k := Thm.conjE1 (by otype) (by otype) hch123
  have hch3 := Thm.conjE2 (by otype) (by otype) hch123
  have hpre01 : Thm envM Γ (PrefixLiftRel (lit 1) Δ Δ1 st st1) :=
    PrefixLiftRel_step1 hΔ (by otype) hst (by otype) (StepLiftRel_intro hΔ (by otype) (by otype) hst)
  have hpre12 : Thm envM Γ (PrefixLiftRel (lit 1) Δ1 Δ2 st1 st2) :=
    PrefixLiftRel_step1 (by otype) (by otype) (by otype) (by otype) (StepLiftRel_intro (by otype) natCodeTy Obj.zeroTy (by otype))
  have hpre23 : Thm envM Γ (PrefixLiftRel (lit 1) Δ2 Δ3 st2 st3) :=
    PrefixLiftRel_step1 (by otype) (by otype) (by otype) (by otype) (StepLiftRel_intro (by otype) (by otype) Obj.zeroTy (by otype))
  have hpre13 : Thm envM Γ (PrefixLiftRel (lit 2) Δ1 Δ3 st1 st3) := by
    have htr := PrefixLiftRel_trans (litTy 1) (litTy 1) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hpre12 hpre23
    orw_ [add_lit 1 1] at htr; exact htr
  have hpre03 : Thm envM Γ (PrefixLiftRel (lit 3) Δ Δ3 st st3) := by
    have htr := PrefixLiftRel_trans (litTy 1) (litTy 2) hΔ (by otype) (by otype) hst (by otype) (by otype) hpre01 hpre13
    orw_ [add_lit 2 1] at htr; exact htr
  -- Step 1: extend `(Δ, g, γ, θ, sh, st)` to `(Δ1, D::g, 1::γ, extSubT θ, S sh, st1)`
  have hsub21 : Thm envM Γ (sub (flevelT D γ) (lit 1) =ₒ lit 1) := by orw_ [hDfl2, lit_sub 2 1]
  have htf1_raw := TypeEnvRelFull_ext_small_hyg hΔ hg hγ hθ hsh hst hD htf0 hDs hDns
    (by orw_ [hDfl2]; exact lit_le (by decide : 1 ≤ 2)) (by orw_ [hDfl2]; exact le_refl (litTy 2))
    (by orw_ [hdom0]; exact hhyg_k)
  have htf1 : Thm envM Γ (TypeEnvRelFull Δ1 (S (pair D g)) (S (pair (lit 1) γ)) (extSubT θ) (S sh) st1) := by
    orw_ [hdom0, hsub21] at htf1_raw; exact htf1_raw
  have hnbp1 := EnvNonBasePos_ext_small hg hθ hsh hst hD hDns ed0.hnsv hnbp0
  have hst1_raw := EnvSmallTyOK_ext_small hΔ hg hθ hsh hst hD hbD hsD hst0
  have hst1_ok : Thm envM Γ (EnvSmallTyOK Δ1 (S (pair D g)) (extSubT θ) (S sh) st1) := by
    orw_ [hdom0] at hst1_raw; exact hst1_raw
  -- Step 2: lift `(Δ1, st1) → (Δ3, st3)` by `m = 2`:
  have hctx13 := PrefixLiftRel_to_CtxExtRel (litTy 2) (by otype) (by otype) (by otype) (by otype) hpre13
  have hlst13 := PrefixLiftRel_to_LiftStRel (litTy 2) (by otype) (by otype) (by otype) (by otype) hpre13
  have hctx03 := PrefixLiftRel_to_CtxExtRel (litTy 3) hΔ (by otype) hst (by otype) hpre03
  have hlst03 := PrefixLiftRel_to_LiftStRel (litTy 3) hΔ (by otype) hst (by otype) hpre03
  have htf3 := TypeEnvRelFull_lift (litTy 2) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hctx13 hch3 hlst13 htf1
  have hnbp3 := EnvNonBasePos_lift (litTy 2) (by otype) (by otype) (by otype) (by otype) (by otype) hlst13 hnbp1
  have hst3_ok := PrefixLiftRel_EnvSmallTyOK (litTy 2) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hpre13 hst1_ok
  -- Step 3: code list typing for `S (pair (bvarE 1) (liftListT 3 0 ρ))`:
  have hnc3_tail := CtxNatCodeT_lift_CtxExtRel (litTy 3) hΔ (by otype) hρ hctx03 hnc0
  have hdb1 : Thm envM Γ (BDeriv natT Δ3 (bvarE (lit 1)) (bvarE (lit 1)) natCode) := by
    have hΔ1t : Tm envM Γ Δ1 := STy (pairTy (krTTy (parSubTTy hθ hsh hD) hst) hΔ)
    have h0 := bvar_nat0 Δ1 hΔ1t
    have h1 := bweak1_cons (EvT (appE (liftT (lit 2) rD zero) (bvarE (lit 1))) (bvarE zero)) (by otype) (by otype) (bvarETy Obj.zeroTy) (bvarETy Obj.zeroTy) natCodeTy h0
    have hb : Thm envM Γ (liftT (lit 1) (bvarE zero) zero =ₒ bvarE (lit 1)) := by
      orw_ [liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1)]
    have hn : Thm envM Γ (liftT (lit 1) natCode zero =ₒ natCode) := by
      unfold natCode; exact liftT_closed_expr nat 0 (by simp [nat, VExpr.ClosedN]) (litTy 1) Obj.zeroTy (le_refl Obj.zeroTy)
    exact bcongr_ty hn (bcongr_lr hb hb h1)
  have hnc3 := CtxNatCodeT_cons (by otype) (bvarETy (litTy 1)) (by otype) hdb1 hnc3_tail
  -- Step 4: EvCasesOK for variable 0 (`bvar 2 : liftT 3 D' 0` with code `bvarE 1` in `Δ3`):
  have hD3fl2 : Thm envM Γ (flevelT (liftT (lit 3) D' zero) (stγ st3) =ₒ lit 2) := by
    orw_ [LiftStRel_flevel (litTy 3) hst (by otype) (by otype) hlst03, hD'fl2]
  have hD3sm : Thm envM Γ (isLargeT (liftT (lit 3) D' zero) (stγ st3) =ₒ zero) := by
    orw_ [LiftStRel_isLarge (litTy 3) hst (by otype) (by otype) hlst03, hD'sm]
  have hkrb2 : Thm envM Γ (krT (bvarE (lit 2)) st3 =ₒ bvarE (lit 2)) := by
    have hb2_eq : Thm envM Γ (bvarE (lit 2) =ₒ liftT (lit 2) (bvarE zero) zero) := by
      orw_ [liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
    have hkb0 : Thm envM Γ (krT (bvarE zero) st1 =ₒ bvarE zero) := by
      dsimp only [st1]; unfold extSt
      orw_ [krT_bvar Obj.zeroTy (by otype), stγ_pack, stK_pack, stSh_pack, nthLvlT_zero_cons, nthBvarT_zero_cons, hD'fl2, lit_sub 2 1]
      rw [show lit 1 = S zero from rfl]; orw_ [ifzT_succ]
    orw_ [hb2_eq, LiftStRel_kr (litTy 2) (by otype) (by otype) (bvarETy Obj.zeroTy) hlst13, hkb0, ← hb2_eq]
  have hev0 : Thm envM Γ (EvCasesOK Δ3 (bvarE (lit 2)) (liftT (lit 3) D' zero) st3 (bvarE (lit 1))) := by
    unfold EvCasesOK EvCasesSmallOK
    refine Thm.conjI (by otype) (by otype)
      (Thm.conjI (by otype) (by otype)
        (by ointro_c hf1; olift_c hD3fl2; orw_ [hD3fl2] at hf1; exact Thm.exfalso ((lit_ne (by decide : 2 ≠ 1)).mp hf1) (by otype)) ?_)
      (by ointro_c _h; ointro_c hlg; olift_c hD3sm; olift_c hD3sm; orw_ [hD3sm] at hlg; exact Thm.exfalso (not_lt_zero Obj.zeroTy hlg) (by otype))
    ointro_c _h; ointro_c _h; olift_c hlst03; olift_c hlst03; olift_c hkrb2; olift_c hkrb2
    let Γ2 := (fun {Γ} (_ : Thm envM Γ _) => Γ) _h
    have hD'2 : Tm envM Γ2 D'.lift.lift := weakNat (weakNat (parSubTTy hθ hsh hD))
    have hrD2 : Tm envM Γ2 rD.lift.lift := weakNat (weakNat (rzTTy (parSubTTy hθ hsh hD) hst))
    have hst2_0 : Tm envM Γ2 st.lift.lift := weakNat (weakNat hst)
    have hst3_2 : Tm envM Γ2 st3.lift.lift := weakNat (weakNat (extStTy Obj.zeroTy (extStTy Obj.zeroTy (extStTy (parSubTTy hθ hsh hD) hst))))
    have hΔ2_2 : Tm envM Γ2 Δ2.lift.lift := weakNat (weakNat (STy (pairTy natCodeTy (STy (pairTy (krTTy (parSubTTy hθ hsh hD) hst) hΔ)))))
    have hL2rD : Tm envM Γ2 (liftT (lit 2) rD.lift.lift zero) := liftTTy (litTy 2) hrD2 Obj.zeroTy
    have hApp2 : Tm envM Γ2 (appE (liftT (lit 2) rD.lift.lift zero) (bvarE (lit 1))) := appETy hL2rD (bvarETy (litTy 1))
    have hEv2 : Tm envM Γ2 (EvT (appE (liftT (lit 2) rD.lift.lift zero) (bvarE (lit 1))) (bvarE zero)) := EvTTy hApp2 (bvarETy Obj.zeroTy)
    have hb0_3 := BInhabT_bvar0 hΔ2_2 hEv2
    have heq : Thm envM Γ2 (liftT (lit 1) (EvT (appE (liftT (lit 2) rD.lift.lift zero) (bvarE (lit 1))) (bvarE zero)) zero =ₒ
        EvT (appE (rzT (liftT (lit 3) D'.lift.lift zero) st3.lift.lift) (krT (bvarE (lit 2)) st3.lift.lift)) (bvarE (lit 1))) := by
      have hrz3 := LiftStRel_rz (litTy 3) hst2_0 hst3_2 hD'2 hlst03
      have hrz3' : Thm envM Γ2 (rzT (liftT (lit 3) D'.lift.lift zero) st3.lift.lift =ₒ liftT (lit 3) rD.lift.lift zero) := by
        simpa only [rD, VExpr.lift, rzT_liftN] using hrz3
      orw_ [liftT_EvT (litTy 1) hApp2 (bvarETy Obj.zeroTy) Obj.zeroTy,
        liftT_appE (litTy 1) hL2rD (bvarETy (litTy 1)) Obj.zeroTy,
        liftT_add_zero (litTy 1) (litTy 2) hrD2, add_lit 1 2,
        liftT_bvarE_ge (litTy 1) (litTy 1) Obj.zeroTy (zero_le (litTy 1)), add_lit 1 1,
        liftT_bvarE_ge (litTy 1) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 1),
        hrz3', hkrb2]
    have hΔ3_2 : Tm envM Γ2 Δ3.lift.lift :=
      weakNat (weakNat (STy (pairTy (EvTTy (appETy (liftTTy (litTy 2) (rzTTy (parSubTTy hθ hsh hD) hst) Obj.zeroTy) (bvarETy (litTy 1))) (bvarETy Obj.zeroTy))
        (STy (pairTy natCodeTy (STy (pairTy (krTTy (parSubTTy hθ hsh hD) hst) hΔ)))))))
    have hb0_3' : Thm envM Γ2 (BInhabT Δ3.lift.lift (liftT (lit 1) (EvT (appE (liftT (lit 2) rD.lift.lift zero) (bvarE (lit 1))) (bvarE zero)) zero)) :=
      hb0_3.cast (by simp only [Δ3, Δ2, Δ1, rD, kD, D', VExpr.lift, obj_simp])
    exact BInhabT_congr hΔ3_2 hΔ3_2 (liftTTy (litTy 1) hEv2 Obj.zeroTy)
      (EvTTy (appETy (rzTTy (liftTTy (litTy 3) hD'2 Obj.zeroTy) hst3_2) (krTTy (bvarETy (litTy 2)) hst3_2)) (bvarETy (litTy 1)))
      (Thm.refl hΔ3_2) heq hb0_3'
  have hlen3 : Thm envM Γ (lenListT (S (pair (bvarE (lit 1)) (liftListT (lit 3) zero ρ))) =ₒ lenListT (S (pair D g))) := by
    orw_ [lenListT_cons (bvarETy (litTy 1)) (by otype), lenListT_cons hD hg, lenListT_liftListT_eq (litTy 3) Obj.zeroTy hρ, hlen0]
  unfold EvEnvRel
  refine Thm.conjI (by otype) (by otype) htf3
    (Thm.conjI (by otype) (by otype) hnbp3
      (Thm.conjI (by otype) (by otype) hst3_ok
        (Thm.conjI (by otype) (by otype) hnc3
          (Thm.conjI (by otype) (by otype) hlen3 ?_))))
  ointro_c; ointro_c; ointro_c hlk
  olift_c hev0; olift_c hev0; olift_c hev0; olift_c hevs0; olift_c hevs0; olift_c hevs0
  olift_c hlen0; olift_c hlen0; olift_c hlen0; olift_c hpre03; olift_c hpre03; olift_c hpre03
  refine cases_zero_succ (by otype : Tm envM _ (.bvar 2)) (by otype) ?_ ?_
  · ointro_c hz; olift_c hlk; olift_c hev0
    let Γ4 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hz
    orw_ [hz, lookT_cons_zero (by otype) (by otype)] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp (osymmM hlk)
    have hbv : Thm envM Γ4 (nthBvarT zero (liftListT (lit 2) zero (extSubT θ.lift.lift.lift.lift)) (add (lit 2) (S sh.lift.lift.lift.lift)) =ₒ bvarE (lit 2)) := by
      orw_ [nthBvarT_liftListT_zero Obj.zeroTy (litTy 2) (by otype) (by otype),
        nthBvarT_extSubT_zero (by otype) (by otype),
        liftT_bvarE_ge (litTy 2) Obj.zeroTy Obj.zeroTy (le_refl Obj.zeroTy), add_zero (litTy 2)]
    have hps : Thm envM Γ4 (parSubT (liftListT (lit 2) zero (extSubT θ.lift.lift.lift.lift)) (add (lit 2) (S sh.lift.lift.lift.lift)) (liftT (lit 1) D.lift.lift.lift.lift zero) =ₒ
        liftT (lit 3) D'.lift.lift.lift.lift zero) := by
      dsimp only [D']; onorm_c
      orw_ [parSubT_liftListT (litTy 2) (by otype) (by otype) (by otype),
        parSubT_ext_lift1_zero (by otype) (by otype) (by otype),
        liftT_add_zero (litTy 2) (litTy 1) (by otype), add_lit 2 1]
    orw_ [hAeq, hz, hbv, hps, nthExprT_zero_cons (by otype) (by otype) Obj.zeroTy]
    exact hev0
  · ointro_c; ointro_c hiS; olift_c hlk; olift_c hlk; olift_c hevs0; olift_c hevs0; olift_c hlen0; olift_c hlen0; olift_c hpre03; olift_c hpre03
    orw_ [hiS, lookT_cons_succ (by otype) (by otype) (by otype)] at hlk
    refine cases_zero_succ (by otype : Tm envM _ (lookT g.lift.lift.lift.lift.lift (.bvar 1))) (by otype)
      (by ointro_c hz; olift_c hlk; orw_ [hz, ifzT_zero] at hlk; exact Thm.exfalso ((zero_ne_succ (by otype)).mp hlk) (by otype)) ?_
    ointro_c; ointro_c hS0; olift_c hlk; olift_c hlk; olift_c hiS; olift_c hiS; olift_c hevs0; olift_c hevs0; olift_c hlen0; olift_c hlen0; olift_c hpre03; olift_c hpre03
    let Γ7 := (fun {Γ} (_ : Thm envM Γ _) => Γ) hS0
    orw_ [hS0, ifzT_succ, sub_one_succ] at hlk
    have hAeq := (succ_inj (by otype) (by otype)).mp (osymmM hlk)
    have hltρ : Thm envM Γ7 (.bvar 3 <ₒ lenListT ρ.lift.lift.lift.lift.lift.lift.lift) := by
      orw_ [hlen0]; exact lookT_lt_lenListT (by otype) (by otype) (by otype) hS0
    have s0 := Thm.allE (Thm.allE hevs0 (by otype : Tm envM Γ7 (.bvar 3))) (by otype : Tm envM Γ7 (.bvar 1)); onorm_c at s0
    have s := s0.mp hS0
    have hl := EvCasesOK_lift (litTy 3) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) (by otype) hpre03 s
    have hbv : Thm envM Γ7 (nthBvarT (S (.bvar 3)) (liftListT (lit 2) zero (extSubT θ.lift.lift.lift.lift.lift.lift.lift)) (add (lit 2) (S sh.lift.lift.lift.lift.lift.lift.lift)) =ₒ
        liftT (lit 3) (nthBvarT (.bvar 3) θ.lift.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift.lift) zero) := by
      orw_ [nthBvarT_liftListT_zero (STy (by otype)) (litTy 2) (by otype) (by otype),
        nthBvarT_extSubT_succ (by otype) (by otype) (by otype),
        liftT_add_zero (litTy 2) (litTy 1) (by otype), add_lit 2 1]
    have hps : Thm envM Γ7 (parSubT (liftListT (lit 2) zero (extSubT θ.lift.lift.lift.lift.lift.lift.lift)) (add (lit 2) (S sh.lift.lift.lift.lift.lift.lift.lift)) (liftT (lit 1) (.bvar 1) zero) =ₒ
        liftT (lit 3) (parSubT θ.lift.lift.lift.lift.lift.lift.lift sh.lift.lift.lift.lift.lift.lift.lift (.bvar 1)) zero) := by
      orw_ [parSubT_liftListT (litTy 2) (by otype) (by otype) (by otype),
        parSubT_ext_lift1_zero (by otype) (by otype) (by otype),
        liftT_add_zero (litTy 2) (litTy 1) (by otype), add_lit 2 1]
    orw_ [hAeq, hiS, hbv, hps, nthExprT_succ_cons (by otype) (by otype) (by otype) Obj.zeroTy,
      nthExprT_liftListT_zero_lt (by otype) (litTy 3) (by otype) hltρ]
    exact hl

end RealizeMainPart2

end

end Incomplete.RealizeObj
