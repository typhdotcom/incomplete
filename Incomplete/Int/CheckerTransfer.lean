module

public import Incomplete.Int.ElimDNE

/-!
# Internal conservation for implications between checker sentences

With answer A, a raw checker witness introduces its Friedman translation.
Conversely the translation of the conclusion extracts into A whenever the
conclusion implies A. Take A to be the whole implication.
-/

@[expose] public section

namespace Incomplete
open Lean4Lean Obj PR Friedman

local notation "E" => bounded natEnv
local notation "Ty" => Typing.HasType (bounded natEnv)
local notation "N" => BProvable natEnv

namespace ElimDNE

private theorem at_one {P : VExpr} (hp : Ty [] P (.sort .zero)) : flevel [] P = 1 := by
  have t := (bdefeq_flevel (bdefeq_mono natEnv_le_clEnv hp) FLevelOK.nil).2
  simp only [flevel, VLevel.eval] at t
  omega

private theorem erasedTy {A P : VExpr} (ha : Ty [] A (.sort .zero)) (hp : Ty [] P (.sort .zero)) :
    Ty [] (er A [] P) (.sort .zero) :=
  er_sound ha (bdefeq_mono natEnv_le_clEnv hp) FLevelOK.nil (by rw [at_one hp]; exact Nat.le_refl _)

private theorem erased_imp {A P Q : VExpr} (ha : Ty [] A (.sort .zero))
    (hp : Ty [] P (.sort .zero)) (hq : Ty [] Q (.sort .zero)) :
    er A [] (imp P Q) = imp (El A (er A [] P)) (El A (er A [] Q)) := by
  have ac := closedN_of_ty ha
  simp only [imp, er, at_one hp, flevel_lift, at_one hq, er_lift ac, El_lift ac]
  rfl

private theorem erased_nat_body {A Q : VExpr} (ha : Ty [] A (.sort .zero))
    (hq : Ty [nat] Q (.sort .zero)) :
    flevel [1] Q = 1 ∧ Ty [nat] (er A [1] Q) (.sort .zero) := by
  have ok : FLevelOK [nat] [1] := by
    simpa [flevel, nat] using FLevelOK.nil.cons (A := nat) (by simp [flevel, nat])
  have he := bdefeq_mono natEnv_le_clEnv hq
  have l := (bdefeq_flevel he ok).2
  simp only [flevel, VLevel.eval] at l
  refine ⟨by omega, ?_⟩
  simpa [erCtx, er, flevel, nat] using! er_sound ha he ok (by omega)

private theorem erased_eq_intro {A a b : VExpr} (hA : Ty [] A (.sort .zero))
    (ha : Ty [nat] a nat) (hb : Ty [nat] b nat)
    (ea : er A [1] a = a) (eb : er A [1] b = b) :
    Thm E [nat] (imp (EqN a b) (El A (er A [1] (EqN a b)))) := by
  have ac := closedN_of_ty hA
  have te := (erased_nat_body hA (EqNTy (env := E) ha hb)).2
  have e : er A [1] (EqN a b) = .forallE predTy (El A
      (imp (El A (.app (.bvar 0) a.lift)) (El A (.app (.bvar 0) b.lift)))) := by
    simp [EqN, predTy, imp, er, flevel, nat, VLevel.eval, er_lift ac, ea, eb,
      El_lift ac, flevel_lift]
  rw [e] at te ⊢
  refine Thm.introH (env := E) (EqNTy ha hb) fun eq => ?_
  rw [El_lift ac]
  refine El_intro hA (weakTy (env := E) te) ?_
  let Γ := [EqN a b, nat]
  -- The Leibniz eliminator supplies the ordinary implication at an arbitrary predicate.
  have ta := predAppTy (env := E) (Γ := Γ) (weakTy ha)
  have tb := predAppTy (env := E) (Γ := Γ) (weakTy hb)
  have eab : Thm E (predTy :: Γ)
      (imp (.app (.bvar 0) a.lift.lift) (.app (.bvar 0) b.lift.lift)) := by
    obtain ⟨p, h⟩ := eq.weak (A := predTy)
    refine ⟨.app p (.bvar 0), ?_⟩
    simp only [EqN_lift] at h
    exact .app' h (.bvar .zero) (by simp only [imp_inst, VExpr.inst, VExpr.inst_lift, obj_simp]; rfl)
  have impl : Thm E (predTy :: Γ)
      (imp (El A (.app (.bvar 0) a.lift.lift)) (El A (.app (.bvar 0) b.lift.lift))) := by
    refine Thm.introH (El_ty hA ta) fun x => ?_
    rw [El_lift ac] at x ⊢
    refine El_bind hA (weakTy (env := E) ta) (weakTy (env := E) tb) x ?_
    apply El_intro hA (weakTy (env := E) (weakTy (env := E) tb))
    exact (eab.weak.weak.cast (by simp only [imp_liftN, VExpr.lift])).mp (Thm.hyp .zero)
  obtain ⟨q, hq⟩ := El_intro hA (impTy (env := E) (El_ty hA ta) (El_ty hA tb)) impl
  refine ⟨.lam predTy q, ?_⟩
  simp only [VExpr.lift, VExpr.liftN, predTy, nat_liftN, El_liftN ac, imp_liftN, liftVar,
    VExpr.liftN'_liftN' (k1 := 0) (k2 := 1) (n1 := 1) (by decide) (by decide),
    VExpr.liftN_liftN, Nat.reduceLT, ↓reduceIte, Nat.reduceAdd] at hq ⊢
  exact .lam predTyTy hq

private theorem el_mp {A P Q : VExpr} {Γ : List VExpr} (ha : Ty [] A (.sort .zero))
    (hp : Ty Γ P (.sort .zero)) (hq : Ty Γ Q (.sort .zero))
    (f : Thm E Γ (El A (imp P (El A Q)))) (x : Thm E Γ P) : Thm E Γ (El A Q) := by
  refine El_bind ha (impTy (env := E) hp (El_ty ha hq)) hq f ?_
  have h := Thm.hyp (env := E) (Γ := imp P (El A Q) :: Γ) .zero
  rw [show (imp P (El A Q)).lift = imp P.lift (El A Q.lift) by
    rw [← El_lift (closedN_of_ty ha)]; simp only [VExpr.lift, imp_liftN]] at h
  exact h.mp x.weak

/-- Introduce a translated checker sentence using the same certificate.
Translate the closed introduction rule, then apply it to the actual equality. -/
theorem er_provC_intro {A : VExpr} (ha : Ty [] A (.sort .zero)) (T : PR) (P : VExpr) :
    N (imp (ProvC T P) (El A (er A [] (ProvC T P)))) := by
  let p := ProvC T P
  let a := prf T (numT (encExpr P)) (.bvar 0)
  let q := EqN a zero
  let r := er A [] p
  have ac := closedN_of_ty ha
  have tp := ProvTy (env := E) (Γ := []) T P
  have tr : Ty [] r (.sort .zero) := erasedTy ha tp
  have rc : r.ClosedN := closedN_of_ty tr
  have ta : Ty [nat] a nat := by unfold a; otype
  have tq := EqNTy (env := E) ta Obj.zeroTy
  have eq := flevel_er_ev ac T [numT (encExpr P), .bvar 0] [1] fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact flevel_er_numT ac (encExpr P) [1]
    · exact ⟨by simp [flevel], by simp [er]⟩
  have iq : Thm E [nat] (imp q (El A (er A [1] q))) :=
    erased_eq_intro ha ta Obj.zeroTy eq.2 (by simp [zero, er, flevel])
  have rule : Thm E [] (all (imp q p.lift)) := by
    refine Thm.allI (Thm.introH tq fun x => ?_)
    simp only [p, VExpr.lift, Prov_liftN]
    exact prov_intro (env := E) (k := .bvar 1) (by otype) (x.cast (by simp only [q, a, obj_simp]))
  have tRule := allTy (env := E) (impTy tq (weakTy tp))
  have erule := friedman_closed ha (bdefeq_mono natEnv_le_clEnv tRule)
    (by obtain ⟨e, he⟩ := rule; exact ⟨e, bdefeq_mono natEnv_le_clEnv he⟩)
  obtain ⟨lq, teq⟩ := erased_nat_body ha (Q := q) tq
  let d := imp (El A (er A [1] q)) (El A r.lift)
  have td : Ty [nat] d (.sort .zero) :=
    impTy (env := E) (El_ty ha teq) (El_ty ha (weakTy (env := E) tr))
  have ee : er A [] (all (imp q p.lift)) = all (El A d) := by
    have lp : flevel [] p = 1 := at_one tp
    simp [d, r, all, imp, er, flevel, nat, flevel_lift, lp, lq,
      El_lift ac, er_lift ac]
  change Thm E [] (El A (er A [] (all (imp q p.lift)))) at erule
  rw [ee] at erule
  have introQ : Thm E [nat] (imp q (El A r)) := by
    have step : Thm E [nat] (El A d) := by
      have td0 := allTy (env := E) (El_ty ha td)
      have dc : d.ClosedN 1 := (closedN_of_ty (allTy td)).2
      have di : d.inst (.bvar 0) = d := (inst_bvar_of_closedN 0 d 0 dc).trans (VExpr.liftN_zero _ _)
      have s := El_app ha (closedTy (env := E) (Γ := [nat]) td0)
        (show Ty [nat] (.bvar 0) nat from .bvar .zero) (by
          rw [di]; exact td) erule.weak0
      simpa only [di] using s
    refine Thm.introH tq fun x => ?_
    have b := el_mp ha (weakTy (env := E) (El_ty ha teq))
      (weakTy (env := E) (weakTy (env := E) tr)) (step.weak.cast (by
        simp only [d, VExpr.lift, imp_liftN, El_liftN ac])) ((iq.weak.cast (by
          simp only [VExpr.lift, imp_liftN])).mp x)
    simpa only [El_lift ac, rc.lift_eq] using b
  refine Thm.introH (env := E) tp fun x => ?_
  have introAll := Thm.allI introQ
  have res := Thm.exE (env := E) (closedTy (El_ty ha tr))
    (P := q) (x.cast (by simp only [VExpr.lift, Prov_liftN]; rfl)) ?_
  · exact res.cast (by rw [El_lift ac, rc.lift_eq])
  · rw [El_lift ac, rc.lift_eq]
    have hi : (imp q (El A r)).ClosedN 1 :=
      (closedN_of_ty (allTy (env := E) (impTy tq (closedTy (El_ty ha tr))))).2
    have hi0 := Thm.allE (env := E) (Γ := [nat, ProvC T P]) introAll.weak0 (t := .bvar 0) (.bvar .zero)
    rw [inst_bvar_of_closedN 0 _ 0 hi, VExpr.liftN_zero] at hi0
    exact hi0

private theorem checker_imp_extractor (S T : PR) (P Q : VExpr) :
    let A := imp (ProvC S P) (ProvC T Q)
    N (imp (El A (er A [] A)) A) := by
  intro A
  have tp := ProvTy (env := E) (Γ := []) S P
  have tq := ProvTy (env := E) (Γ := []) T Q
  have ta : Ty [] A (.sort .zero) := impTy tp tq
  have tr := erasedTy ta tp
  have ts := erasedTy ta tq
  have tw := El_ty ta (erasedTy ta ta)
  have wrap : Thm E [] (imp (ProvC T Q) A) := imp_k1 tq tp
  have enter : Thm E [] (imp (ProvC S P) (El A (er A [] (ProvC S P)))) := er_provC_intro ta S P
  have leave : Thm E [] (imp (El A (er A [] (ProvC T Q))) A) := er_provC_into ta T Q wrap
  refine Thm.introH (env := E) tw fun x => ?_
  rw [(closedN_of_ty (env := E) tw).lift_eq] at x
  rw [(closedN_of_ty ta).lift_eq]
  refine Thm.introH (env := E) (closedTy tp) fun p => ?_
  rw [(closedN_of_ty tp).lift_eq] at p
  rw [(closedN_of_ty tq).lift_eq]
  change Thm E _ (El A (er A [] (imp (ProvC S P) (ProvC T Q)))) at x
  have f := x.cast (congrArg (El A) (erased_imp ta tp tq))
  have y := f.weak (A := ProvC S P)
  rw [(closedN_of_ty (env := E) (El_ty ta (impTy (env := E) (El_ty ta tr) (El_ty ta ts)))).lift_eq] at y
  have z := el_mp ta (closedTy (env := E) (El_ty ta tr)) (closedTy (env := E) ts) y
    (enter.weak0.mp p)
  exact (leave.weak0.mp z).mp p

end ElimDNE

/-- **Internalized conservation for checker implications.** Both checking codes
and their quoted payloads are arbitrary. No soundness of either code is needed. -/
theorem bprov_cl_imp_nat_checker_imp (S T : PR) (P Q : VExpr) :
    let A := imp (ProvC S P) (ProvC T Q)
    N (imp (BProv A) (BProvN A)) := by
  have ta := impTy (env := E) (Γ := []) (ProvTy S P) (ProvTy T Q)
  exact ElimDNE.bprov_cl_imp_nat_of_extractor ta (ElimDNE.at_one ta)
    (ElimDNE.checker_imp_extractor S T P Q)

end Incomplete
