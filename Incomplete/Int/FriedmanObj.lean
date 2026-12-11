module

public import Incomplete.Int.FriedmanObjCore

/-!
# Object-level `flevelT` extensionality, substitution, and `sortsOKT`

Continues `Incomplete.Int.FriedmanObjCore` with `flevelT_ext`, `flevelT_lift_zero`, `flevelT_instT`,
and the `sortsOKT` predicate and its `liftT`/`instT` preservation laws.
-/

@[expose] public section

namespace Incomplete.FriedmanObj
open Lean4Lean
open VExpr Typing Obj PR CertRules ExprPR ExprComm CtxPR SRec CertStruct

@[obj_simp high] theorem pair_liftN_nr {a b : VExpr} {n k : Nat} :
    (Obj.pair a b).liftN n k = Obj.pair (a.liftN n k) (b.liftN n k) := by
  rw [Obj.pair, Obj.pair, app2_liftN, fn_liftN]
@[obj_simp high] theorem pair_inst_nr {a b x : VExpr} {k : Nat} :
    (Obj.pair a b).inst x k = Obj.pair (a.inst x k) (b.inst x k) := by
  rw [Obj.pair, Obj.pair, app2_inst, fn_inst]
@[obj_simp high] theorem sub_liftN_nr {a b : VExpr} {n k : Nat} :
    (sub a b).liftN n k = sub (a.liftN n k) (b.liftN n k) := by
  rw [sub, sub, app2_liftN, fn_liftN]
@[obj_simp high] theorem sub_inst_nr {a b x : VExpr} {k : Nat} :
    (sub a b).inst x k = sub (a.inst x k) (b.inst x k) := by
  rw [sub, sub, app2_inst, fn_inst]
@[obj_simp high] theorem add_liftN_nr {a b : VExpr} {n k : Nat} :
    (add a b).liftN n k = add (a.liftN n k) (b.liftN n k) := add_liftN
@[obj_simp high] theorem add_inst_nr {a b x : VExpr} {k : Nat} :
    (add a b).inst x k = add (a.inst x k) (b.inst x k) := add_inst
@[obj_simp high] theorem mul_liftN_nr {a b : VExpr} {n k : Nat} :
    (mul a b).liftN n k = mul (a.liftN n k) (b.liftN n k) := mul_liftN
@[obj_simp high] theorem mul_inst_nr {a b x : VExpr} {k : Nat} :
    (mul a b).inst x k = mul (a.inst x k) (b.inst x k) := mul_inst

section FLevelLemmas
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 600000

/-- Extensionality of `flevelT` in the level context `γ`: if `γ₁` and `γ₂` agree on all
`nthLvlT i`, then `flevelT e γ₁ =ₒ flevelT e γ₂`. -/
theorem flevelT_ext :
    Thm env [] (∀ₒ e, ∀ₒ γ₁, ∀ₒ γ₂,
      (∀ₒ i, nthLvlT i γ₁ =ₒ nthLvlT i γ₂) →ₒ flevelT e γ₁ =ₒ flevelT e γ₂) := by
  refine expr_ind (P := ∀ₒ γ₁, ∀ₒ γ₂,
      (∀ₒ i, nthLvlT i γ₁ =ₒ nthLvlT i γ₂) →ₒ flevelT (.bvar 2) γ₁ =ₒ flevelT (.bvar 2) γ₂)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- bvar
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c hagree
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hagree
    have s := Thm.allE hagree (by otype : Tm env Γc (.bvar 3)); onorm_c at s
    have h1 := flevelT_bvar0 (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have h2 := flevelT_bvar0 (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 1))
    exact Thm.trans (by otype) (by otype) (by otype) h1
      (Thm.trans (by otype) (by otype) (by otype) s (Thm.symm (by otype) (by otype) h2))
  · -- sort
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h
    have h1 := flevelT_sort (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have h2 := flevelT_sort (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 1))
    exact Thm.trans (by otype) (by otype) (by otype) h1 (Thm.symm (by otype) (by otype) h2)
  · -- const
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c h
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h
    have h1 := flevelT_const_p (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have h2 := flevelT_const_p (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 1))
    exact Thm.trans (by otype) (by otype) (by otype) h1 (Thm.symm (by otype) (by otype) h2)
  · -- app
    onorm_c; ointro_c; ointro_c; ointro_c ihf; ointro_c _iha; ointro_c; ointro_c; ointro_c hagree
    olift_c ihf
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hagree
    have s := Thm.allE (Thm.allE ihf (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at s
    have h1 := flevelT_app (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 2))
    have h2 := flevelT_app (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 1))
    exact Thm.trans (by otype) (by otype) (by otype) h1
      (Thm.trans (by otype) (by otype) (by otype) (s.mp hagree) (Thm.symm (by otype) (by otype) h2))
  · -- lam
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihb; ointro_c; ointro_c; ointro_c hagree
    olift_c ihD; olift_c ihb
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hagree
    have hD := Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1))
    onorm_c at hD; have hDeq := hD.mp hagree
    have hsub : Thm env Γc (sub (flevelT (.bvar 6) (.bvar 2)) (lit 1) =ₒ sub (flevelT (.bvar 6) (.bvar 1)) (lit 1)) := by
      have hc := Thm.congr (f := sub (.bvar 0) (lit 1)) (by otype) (by otype) (by otype) hDeq
      simpa only [obj_simp, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] using hc
    have hb := Thm.allE (Thm.allE ihb
        (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 6) (.bvar 2)) (lit 1)) (.bvar 2)))))
        (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 6) (.bvar 1)) (lit 1)) (.bvar 1))))
    onorm_c at hb
    have hag' := nthLvlT_agree_cons (by otype) (by otype) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) hsub hagree
    onorm_c at hag'
    have h1 := flevelT_lam (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 2))
    have h2 := flevelT_lam (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 1))
    exact Thm.trans (by otype) (by otype) (by otype) h1
      (Thm.trans (by otype) (by otype) (by otype) (hb.mp hag') (Thm.symm (by otype) (by otype) h2))
  · -- forallE
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c hagree
    olift_c ihD; olift_c ihB
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hagree
    have hD := Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1))
    onorm_c at hD; have hDeq := hD.mp hagree
    have hsub : Thm env Γc (sub (flevelT (.bvar 6) (.bvar 2)) (lit 1) =ₒ sub (flevelT (.bvar 6) (.bvar 1)) (lit 1)) := by
      have hc := Thm.congr (f := sub (.bvar 0) (lit 1)) (by otype) (by otype) (by otype) hDeq
      simpa only [obj_simp, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] using hc
    have hB := Thm.allE (Thm.allE ihB
        (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 6) (.bvar 2)) (lit 1)) (.bvar 2)))))
        (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 6) (.bvar 1)) (lit 1)) (.bvar 1))))
    onorm_c at hB
    have hag' := nthLvlT_agree_cons (by otype) (by otype) (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (.bvar 1)) hsub hagree
    onorm_c at hag'
    have h1 := flevelT_forallE (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 2))
    have h2 := flevelT_forallE (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 1))
    exact Thm.trans (by otype) (by otype) (by otype) h1
      (Thm.trans (by otype) (by otype) (by otype) (hB.mp hag') (Thm.symm (by otype) (by otype) h2))
  · -- proj
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ihe; ointro_c; ointro_c; ointro_c hagree
    olift_c ihe
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) hagree
    have s := Thm.allE (Thm.allE ihe (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1)); onorm_c at s
    have h1 := flevelT_proj (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 2))
    have h2 := flevelT_proj (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 1))
    exact Thm.trans (by otype) (by otype) (by otype) h1
      (Thm.trans (by otype) (by otype) (by otype) (s.mp hagree) (Thm.symm (by otype) (by otype) h2))

theorem flevelT_zero_pad {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (flevelT e (S (pair zero zero)) =ₒ flevelT e zero) := by
  have h := (flevelT_ext (env := env)).weak0 (Γ := Γ)
  have s := Thm.allE (Thm.allE (Thm.allE h he) (by otype : Tm env Γ (S (pair zero zero)))) Obj.zeroTy
  onorm_c at s
  refine s.mp ?_
  ointro_c
  refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
  · ointro_c hi0; orw_ [hi0, nthLvlT_zero_cons Obj.zeroTy Obj.zeroTy, nthLvlT_zero_zero]
  · ointro_c; ointro_c hiS; orw_ [hiS, nthLvlT_succ_cons (by otype) Obj.zeroTy Obj.zeroTy, nthLvlT_any_zero (by otype), nthLvlT_succ_zero (by otype)]

/-- `flevelT (liftT n e zero) γ = flevelT e (dropLvlT n γ)`. -/
theorem flevelT_lift_zero :
    Thm env [] (∀ₒ n, ∀ₒ e, ∀ₒ γ, flevelT (liftT n e zero) γ =ₒ flevelT e (dropLvlT n γ)) := by
  refine Thm.ind (by otype) ?_ ?_
  · onorm_c; ointro_c; ointro_c
    orw_ [liftT_zero_n (by otype) Obj.zeroTy, dropLvlT_zero (by otype)]
  · onorm_c; ointro_c ih; ointro_c; ointro_c
    have ihw := (ih.weak (A := nat)).weak (A := nat); onorm_c at ihw
    let Γ2 : List VExpr := [nat, nat,
      all (all (flevelT (liftT (.bvar 2) (.bvar 1) zero) (.bvar 0) =ₒ flevelT (.bvar 1) (dropLvlT (.bvar 2) (.bvar 0)))), nat]
    have h1 := liftT_liftT_absorb (Γ := Γ2) (by otype : Tm env Γ2 (.bvar 3)) (by otype : Tm env Γ2 (.bvar 1))
      Obj.zeroTy Obj.zeroTy (zero_le Obj.zeroTy) (zero_le (by otype))
    have hsplit := Thm.symm (by otype) (by otype) h1
    refine cases_zero_succ (by otype : Tm env _ (.bvar 0)) (by otype) ?_ ?_
    · ointro_c hγ0
      have s := Thm.allE (Thm.allE (ihw.weak (A := .bvar 0 =ₒ zero)) (by otype : Tm env _ (.bvar 2))) Obj.zeroTy
      onorm_c at s
      have hsp1 := hsplit.weak (A := .bvar 0 =ₒ zero); onorm_c at hsp1
      have hpad := flevelT_zero_pad (by otype : Tm env ((.bvar 0 =ₒ zero) :: Γ2) (liftT (lit 1) (liftT (.bvar 4) (.bvar 2) zero) zero))
      orw_ [flevelT_lift1_zero (by otype : Tm env ((.bvar 0 =ₒ zero) :: Γ2) (liftT (.bvar 4) (.bvar 2) zero)) Obj.zeroTy Obj.zeroTy] at hpad
      orw_ [hγ0, hsp1, Thm.symm (by otype) (by otype) hpad,
        s, dropLvlT_any_zero (by otype), dropLvlT_succ_zero (by otype)]
    · ointro_c; ointro_c hγS
      have s := Thm.allE (Thm.allE ((ihw.weak (A := nat)).weak (A := .bvar 1 =ₒ S (.bvar 0))) (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (snd (.bvar 1)))
      onorm_c at s
      have hsp2 := (hsplit.weak (A := nat)).weak (A := .bvar 1 =ₒ S (.bvar 0)); onorm_c at hsp2
      have hγp := eq_succ_pair_of_eq_succ (by otype) (by otype) hγS
      orw_ [hsp2, hγp, flevelT_lift1_zero (by otype) (by otype) (by otype), s,
        dropLvlT_succ_cons (by otype) (by otype) (by otype)]

/-- `flevelT` commutes with substitution `instT e a j` under `delLvlT j γ`. -/
theorem flevelT_instT :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ j, ∀ₒ γ,
      nthLvlT j γ =ₒ flevelT a (tlL (dropLvlT j γ)) →ₒ
      flevelT (instT e a j) (delLvlT j γ) =ₒ flevelT e γ) := by
  refine expr_ind (P := ∀ₒ a, ∀ₒ j, ∀ₒ γ,
      nthLvlT j γ =ₒ flevelT a (tlL (dropLvlT j γ)) →ₒ
      flevelT (instT (.bvar 3) a j) (delLvlT j γ) =ₒ flevelT (.bvar 3) γ)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- bvar
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c ha_fl
    -- ctx: 0: ha_fl, 1: γ, 2: j, 3: a, 4: i
    let Γ0 : List VExpr := [nthLvlT (.bvar 1) (.bvar 0) =ₒ flevelT (.bvar 2) (tlL (dropLvlT (.bvar 1) (.bvar 0))), nat, nat, nat, nat]
    refine Thm.disjEH (by otype) (by otype) (by otype)
      (lt_or_ge (by otype : Tm env Γ0 (.bvar 4)) (by otype : Tm env Γ0 (.bvar 2)))
      (fun hlt => by
        onorm_c at hlt ⊢
        let Γ1 := (.bvar 4 <ₒ .bvar 2) :: Γ0
        have hnth := (nthLvlT_delLvlT_lt (env := env)).weak0 (Γ := Γ1)
        have s := Thm.allE (Thm.allE (Thm.allE hnth (by otype : Tm env Γ1 (.bvar 3))) (by otype : Tm env Γ1 (.bvar 5))) (by otype : Tm env Γ1 (.bvar 2))
        onorm_c at s
        orw_ [instT_bvar_lt (by otype) (by otype) (by otype) hlt,
              flevelT_bvar0 (by otype) (by otype), flevelT_bvar0 (by otype) (by otype), s.mp hlt])
      (fun hle => by
        onorm_c at hle ⊢
        let Γ1 := (.bvar 2 ≤ₒ .bvar 4) :: Γ0
        refine Thm.disjEH (by otype) (by otype) (by otype)
          (eq_or_lt_of_le (by otype : Tm env Γ1 (.bvar 3)) (by otype : Tm env Γ1 (.bvar 5)) hle)
          (fun heq => by
            onorm_c at heq ⊢
            let Γ2 := (.bvar 3 =ₒ .bvar 5) :: Γ1
            have ha2 := (ha_fl.weak (A := .bvar 2 ≤ₒ .bvar 4)).weak (A := .bvar 3 =ₒ .bvar 5); onorm_c at ha2
            have hlf := (flevelT_lift_zero (env := env)).weak0 (Γ := Γ2)
            have sl := Thm.allE (Thm.allE (Thm.allE hlf (by otype : Tm env Γ2 (.bvar 4))) (by otype : Tm env Γ2 (.bvar 5))) (by otype : Tm env Γ2 (delLvlT (.bvar 4) (.bvar 3)))
            onorm_c at sl
            have hdd := (dropLvlT_delLvlT (env := env)).weak0 (Γ := Γ2)
            have sd := Thm.allE (Thm.allE hdd (by otype : Tm env Γ2 (.bvar 4))) (by otype : Tm env Γ2 (.bvar 3))
            onorm_c at sd
            orw_ [← heq, instT_bvar_eq (by otype) (by otype), sl, sd, ← ha2, flevelT_bvar0 (by otype) (by otype)])
          (fun hgt => by
            onorm_c at hgt ⊢
            let Γ2 := (.bvar 3 <ₒ .bvar 5) :: Γ1
            have hpos := lt_of_le_of_lt Obj.zeroTy (by otype : Tm env Γ2 (.bvar 4)) (by otype : Tm env Γ2 (.bvar 6)) (zero_le (by otype)) hgt
            have hsub_ge := le_of_succ_le_succ (by otype : Tm env Γ2 (.bvar 4)) (by otype : Tm env Γ2 (sub (.bvar 6) (lit 1)))
              (by show Thm env Γ2 (.bvar 4 <ₒ S (sub (.bvar 6) (lit 1)))
                  orw_ [succ_sub_one_of_pos (by otype : Tm env Γ2 (.bvar 6)) hpos]; exact hgt)
            have hnth := (nthLvlT_delLvlT_ge (env := env)).weak0 (Γ := Γ2)
            have s := Thm.allE (Thm.allE (Thm.allE hnth (by otype : Tm env Γ2 (.bvar 4))) (by otype : Tm env Γ2 (sub (.bvar 6) (lit 1)))) (by otype : Tm env Γ2 (.bvar 3))
            onorm_c at s
            orw_ [instT_bvar_gt (by otype) (by otype) (by otype) hgt,
                  flevelT_bvar0 (by otype) (by otype), flevelT_bvar0 (by otype) (by otype),
                  s.mp hsub_ge, succ_sub_one_of_pos (by otype : Tm env Γ2 (.bvar 6)) hpos]))
  · -- sort
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c h
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h
    have hi := instT_sort (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have hc0 : Thm env Γc (flevelT (ev instC [tagT 7 1 (.bvar 4), .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1)) =ₒ
        flevelT (tagT 7 1 (.bvar 4)) (delLvlT (.bvar 2) (.bvar 1))) := by
      have hc := Thm.congr (f := flevelT (.bvar 0) (delLvlT (.bvar 3) (.bvar 2))) (by otype) (by otype) (by otype) hi
      simpa only [obj_simp, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have h1 := flevelT_sort (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (delLvlT (.bvar 2) (.bvar 1)))
    have h2 := flevelT_sort (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 1))
    exact Thm.trans (by otype) (by otype) (by otype) hc0
      (Thm.trans (by otype) (by otype) (by otype) h1 (Thm.symm (by otype) (by otype) h2))
  · -- const
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c; ointro_c h
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) h
    have hi := instT_const (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have hc0 : Thm env Γc (flevelT (ev instC [tagT 7 2 (.bvar 4), .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1)) =ₒ
        flevelT (tagT 7 2 (.bvar 4)) (delLvlT (.bvar 2) (.bvar 1))) := by
      have hc := Thm.congr (f := flevelT (.bvar 0) (delLvlT (.bvar 3) (.bvar 2))) (by otype) (by otype) (by otype) hi
      simpa only [obj_simp, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have h1 := flevelT_const_p (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (delLvlT (.bvar 2) (.bvar 1)))
    have h2 := flevelT_const_p (by otype : Tm env Γc (.bvar 4)) (by otype : Tm env Γc (.bvar 1))
    exact Thm.trans (by otype) (by otype) (by otype) hc0
      (Thm.trans (by otype) (by otype) (by otype) h1 (Thm.symm (by otype) (by otype) h2))
  · -- app
    onorm_c; ointro_c; ointro_c; ointro_c ihf; ointro_c _iha; ointro_c; ointro_c; ointro_c; ointro_c ha_fl
    olift_c ihf
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ha_fl
    have s := Thm.allE (Thm.allE (Thm.allE ihf (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1))
    onorm_c at s
    have hi := instT_app (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have hc0 : Thm env Γc (flevelT (ev instC [tagT 7 3 (pair (.bvar 7) (.bvar 6)), .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1)) =ₒ
        flevelT (tagT 7 3 (pair (ev instC [.bvar 7, .bvar 3, .bvar 2]) (ev instC [.bvar 6, .bvar 3, .bvar 2]))) (delLvlT (.bvar 2) (.bvar 1))) := by
      have hc := Thm.congr (f := flevelT (.bvar 0) (delLvlT (.bvar 3) (.bvar 2))) (by otype) (by otype) (by otype) hi
      simpa only [obj_simp, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have h1 := flevelT_app (by otype : Tm env Γc (ev instC [.bvar 7, .bvar 3, .bvar 2]))
      (by otype : Tm env Γc (ev instC [.bvar 6, .bvar 3, .bvar 2])) (by otype : Tm env Γc (delLvlT (.bvar 2) (.bvar 1)))
    have h2 := flevelT_app (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 1))
    exact Thm.trans (by otype) (by otype) (by otype) hc0
      (Thm.trans (by otype) (by otype) (by otype) h1
        (Thm.trans (by otype) (by otype) (by otype) (s.mp ha_fl) (Thm.symm (by otype) (by otype) h2)))
  · -- lam
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihb; ointro_c; ointro_c; ointro_c; ointro_c ha_fl
    olift_c ihD; olift_c ihb
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ha_fl
    have d1 := Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1))
    onorm_c at d1; have hD := d1.mp ha_fl
    have b1 := Thm.allE (Thm.allE (Thm.allE ihb (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (S (.bvar 2))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))))
    onorm_c at b1
    have h1n := nthLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))) (by otype : Tm env Γc (.bvar 1))
    have h1d := dropLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))) (by otype : Tm env Γc (.bvar 1))
    have h2d := Thm.congr (f := flevelT (.bvar 4) (tlL (.bvar 0))) (by otype) (by otype) (by otype) h1d
    simp only [flevelT_inst, tlL_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at h2d
    have ha_fl' := Thm.trans (by otype) (by otype) (by otype) h1n
      (Thm.trans (by otype) (by otype) (by otype) ha_fl (Thm.symm (by otype) (by otype) h2d))
    have hb1 := b1.mp ha_fl'
    have hinst := instT_lam (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have hc0 : Thm env Γc (flevelT (ev instC [tagT 7 4 (pair (.bvar 7) (.bvar 6)), .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1)) =ₒ
        flevelT (tagT 7 4 (pair (ev instC [.bvar 7, .bvar 3, .bvar 2]) (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]))) (delLvlT (.bvar 2) (.bvar 1))) := by
      have hc := Thm.congr (f := flevelT (.bvar 0) (delLvlT (.bvar 3) (.bvar 2))) (by otype) (by otype) (by otype) hinst
      simpa only [obj_simp, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hc1 := flevelT_lam (by otype : Tm env Γc (ev instC [.bvar 7, .bvar 3, .bvar 2]))
      (by otype : Tm env Γc (ev instC [.bvar 6, .bvar 3, S (.bvar 2)])) (by otype : Tm env Γc (delLvlT (.bvar 2) (.bvar 1)))
    have hc2 : Thm env Γc (flevelT (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]) (S (pair (sub (flevelT (ev instC [.bvar 7, .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1))) (lit 1)) (delLvlT (.bvar 2) (.bvar 1)))) =ₒ
        flevelT (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (delLvlT (.bvar 2) (.bvar 1))))) := by
      have hc := Thm.congr (f := flevelT (ev instC [.bvar 7, .bvar 4, S (.bvar 3)]) (S (pair (sub (.bvar 0) (lit 1)) (delLvlT (.bvar 3) (.bvar 2))))) (by otype) (by otype) (by otype) hD
      simpa only [obj_simp, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hdel := delLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))) (by otype : Tm env Γc (.bvar 1))
    have hc3 : Thm env Γc (flevelT (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (delLvlT (.bvar 2) (.bvar 1)))) =ₒ
        flevelT (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]) (delLvlT (S (.bvar 2)) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))))) := by
      have hc := Thm.congr (f := flevelT (ev instC [.bvar 7, .bvar 4, S (.bvar 3)]) (.bvar 0)) (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) hdel)
      simpa only [obj_simp, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hc4 := flevelT_lam (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 1))
    exact Thm.trans (by otype) (by otype) (by otype) hc0
      (Thm.trans (by otype) (by otype) (by otype) hc1
        (Thm.trans (by otype) (by otype) (by otype) hc2
          (Thm.trans (by otype) (by otype) (by otype) hc3
            (Thm.trans (by otype) (by otype) (by otype) hb1 (Thm.symm (by otype) (by otype) hc4)))))
  · -- forallE
    onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c; ointro_c ha_fl
    olift_c ihD; olift_c ihB
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ha_fl
    have d1 := Thm.allE (Thm.allE (Thm.allE ihD (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1))
    onorm_c at d1; have hD := d1.mp ha_fl
    have b1 := Thm.allE (Thm.allE (Thm.allE ihB (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (S (.bvar 2))))
      (by otype : Tm env Γc (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))))
    onorm_c at b1
    have h1n := nthLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))) (by otype : Tm env Γc (.bvar 1))
    have h1d := dropLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))) (by otype : Tm env Γc (.bvar 1))
    have h2d := Thm.congr (f := flevelT (.bvar 4) (tlL (.bvar 0))) (by otype) (by otype) (by otype) h1d
    simp only [flevelT_inst, tlL_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] at h2d
    have ha_fl' := Thm.trans (by otype) (by otype) (by otype) h1n
      (Thm.trans (by otype) (by otype) (by otype) ha_fl (Thm.symm (by otype) (by otype) h2d))
    have hb1 := b1.mp ha_fl'
    have hinst := instT_forallE (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have hc0 : Thm env Γc (flevelT (ev instC [tagT 7 5 (pair (.bvar 7) (.bvar 6)), .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1)) =ₒ
        flevelT (tagT 7 5 (pair (ev instC [.bvar 7, .bvar 3, .bvar 2]) (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]))) (delLvlT (.bvar 2) (.bvar 1))) := by
      have hc := Thm.congr (f := flevelT (.bvar 0) (delLvlT (.bvar 3) (.bvar 2))) (by otype) (by otype) (by otype) hinst
      simpa only [obj_simp, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hc1 := flevelT_forallE (by otype : Tm env Γc (ev instC [.bvar 7, .bvar 3, .bvar 2]))
      (by otype : Tm env Γc (ev instC [.bvar 6, .bvar 3, S (.bvar 2)])) (by otype : Tm env Γc (delLvlT (.bvar 2) (.bvar 1)))
    have hc2 : Thm env Γc (flevelT (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]) (S (pair (sub (flevelT (ev instC [.bvar 7, .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1))) (lit 1)) (delLvlT (.bvar 2) (.bvar 1)))) =ₒ
        flevelT (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (delLvlT (.bvar 2) (.bvar 1))))) := by
      have hc := Thm.congr (f := flevelT (ev instC [.bvar 7, .bvar 4, S (.bvar 3)]) (S (pair (sub (.bvar 0) (lit 1)) (delLvlT (.bvar 3) (.bvar 2))))) (by otype) (by otype) (by otype) hD
      simpa only [obj_simp, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hdel := delLvlT_succ_cons (by otype : Tm env Γc (.bvar 2)) (by otype : Tm env Γc (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1))) (by otype : Tm env Γc (.bvar 1))
    have hc3 : Thm env Γc (flevelT (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (delLvlT (.bvar 2) (.bvar 1)))) =ₒ
        flevelT (ev instC [.bvar 6, .bvar 3, S (.bvar 2)]) (delLvlT (S (.bvar 2)) (S (pair (sub (flevelT (.bvar 7) (.bvar 1)) (lit 1)) (.bvar 1))))) := by
      have hc := Thm.congr (f := flevelT (ev instC [.bvar 7, .bvar 4, S (.bvar 3)]) (.bvar 0)) (by otype) (by otype) (by otype) (Thm.symm (by otype) (by otype) hdel)
      simpa only [obj_simp, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have hc4 := flevelT_forallE (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 1))
    exact Thm.trans (by otype) (by otype) (by otype) hc0
      (Thm.trans (by otype) (by otype) (by otype) hc1
        (Thm.trans (by otype) (by otype) (by otype) hc2
          (Thm.trans (by otype) (by otype) (by otype) hc3
            (Thm.trans (by otype) (by otype) (by otype) hb1 (Thm.symm (by otype) (by otype) hc4)))))
  · -- proj
    onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ihe; ointro_c; ointro_c; ointro_c; ointro_c ha_fl
    olift_c ihe
    let Γc := (fun {Γ} (_ : Thm env Γ _) => Γ) ha_fl
    have e1 := Thm.allE (Thm.allE (Thm.allE ihe (by otype : Tm env Γc (.bvar 3))) (by otype : Tm env Γc (.bvar 2))) (by otype : Tm env Γc (.bvar 1))
    onorm_c at e1
    have hi := instT_proj (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 3)) (by otype : Tm env Γc (.bvar 2))
    have hc0 : Thm env Γc (flevelT (ev instC [tagT 7 6 (pair (.bvar 7) (pair (.bvar 6) (.bvar 5))), .bvar 3, .bvar 2]) (delLvlT (.bvar 2) (.bvar 1)) =ₒ
        flevelT (tagT 7 6 (pair (.bvar 7) (pair (.bvar 6) (ev instC [.bvar 5, .bvar 3, .bvar 2])))) (delLvlT (.bvar 2) (.bvar 1))) := by
      have hc := Thm.congr (f := flevelT (.bvar 0) (delLvlT (.bvar 3) (.bvar 2))) (by otype) (by otype) (by otype) hi
      simpa only [obj_simp, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero] using hc
    have h1 := flevelT_proj (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6))
      (by otype : Tm env Γc (ev instC [.bvar 5, .bvar 3, .bvar 2])) (by otype : Tm env Γc (delLvlT (.bvar 2) (.bvar 1)))
    have h2 := flevelT_proj (by otype : Tm env Γc (.bvar 7)) (by otype : Tm env Γc (.bvar 6)) (by otype : Tm env Γc (.bvar 5)) (by otype : Tm env Γc (.bvar 1))
    exact Thm.trans (by otype) (by otype) (by otype) hc0
      (Thm.trans (by otype) (by otype) (by otype) h1
        (Thm.trans (by otype) (by otype) (by otype) (e1.mp ha_fl) (Thm.symm (by otype) (by otype) h2)))

theorem flevelT_inst_zero {e a γ : VExpr} (he : Tm env Γ e) (ha : Tm env Γ a) (hγ : Tm env Γ γ) :
    Thm env Γ (flevelT (instT e a zero) γ =ₒ flevelT e (S (pair (flevelT a γ) γ))) := by
  have h := (flevelT_instT (env := env)).weak0 (Γ := Γ)
  have s := Thm.allE (Thm.allE (Thm.allE (Thm.allE h he) ha) Obj.zeroTy) (by otype : Tm env Γ (S (pair (flevelT a γ) γ)))
  onorm_c at s
  have hpre : Thm env Γ (nthLvlT zero (S (pair (flevelT a γ) γ)) =ₒ
      flevelT a (tlL (dropLvlT zero (S (pair (flevelT a γ) γ))))) := by
    orw_ [nthLvlT_zero_cons (by otype) hγ, dropLvlT_zero (by otype), tlL_cons (by otype) hγ]
  have hres := s.mp hpre
  orw_ [delLvlT_zero_cons (by otype) hγ] at hres
  exact hres

end FLevelLemmas

/-! ### `sortsOKT e`: every `.sort l` in `e` has `le1T l =ₒ zero` (`l.WF 0 ∧ l.eval [] ≤ 1`) -/

def sortsOKStep : VExpr :=
  .lam fn2Ty (.lam nat (.lam nat (
    let e := VExpr.bvar 1
    let x := div 7 e
    let r := mod 7 e
    let rec0 := fun a => VExpr.app (.app (.bvar 2) a) zero
    disp7 r
      zero
      (le1T x)
      zero
      (add (rec0 (fst x)) (rec0 (snd x)))
      (add (rec0 (fst x)) (rec0 (snd x)))
      (add (rec0 (fst x)) (rec0 (snd x)))
      (rec0 (snd (snd x))))))

/-- `sortsOKT e =ₒ zero` iff every `.sort l` occurring in `e` has `le1T l =ₒ zero`. -/
def sortsOKT (e : VExpr) : VExpr := srecFn sortsOKStep e zero

private theorem inert_sortsOKStep : Inert sortsOKStep :=
  inert_of_lift1_eq (by
    simp only [sortsOKStep, div, mod, VExpr.liftN, inert_fn2Ty.liftN, nat_liftN, disp7_liftN,
      zero_liftN, le1T_liftN, add_liftN, app2_liftN, fn_liftN, liftVar,
      Nat.reduceAdd, Nat.reduceLT, ite_true])

@[obj_simp] theorem sortsOKT_liftN {e : VExpr} {m k : Nat} :
    (sortsOKT e).liftN m k = sortsOKT (e.liftN m k) := by
  simp only [sortsOKT, srecFn_liftN inert_sortsOKStep, zero_liftN]

@[obj_simp] theorem sortsOKT_inst {e x : VExpr} {k : Nat} :
    (sortsOKT e).inst x k = sortsOKT (e.inst x k) := by
  simp only [sortsOKT, srecFn_inst inert_sortsOKStep, zero_inst]

private theorem sortsOKStep_ty {env : Typing} [ObjEnv env] :
    env.HasType [] sortsOKStep (.forallE fn2Ty fn2Ty) := by
  refine .lam fn2Ty_ty (.lam Obj.natT (.lam Obj.natT ?_))
  have hrec : ∀ {a : VExpr}, Tm env [nat, nat, fn2Ty] a →
      Tm env [nat, nat, fn2Ty] (.app (.app (.bvar 2) a) zero) := fun ha => by
    have h1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType [nat, nat, fn2Ty] (.bvar 2) fn2Ty) ha
    rw [inert_fn1Ty.inst] at h1
    have h2 := HasType.app h1 Obj.zeroTy; rwa [nat_inst] at h2
  exact disp7Ty (by otype) Obj.zeroTy (by otype) Obj.zeroTy
    (addTy (hrec (by otype)) (hrec (by otype)))
    (addTy (hrec (by otype)) (hrec (by otype)))
    (addTy (hrec (by otype)) (hrec (by otype)))
    (hrec (by otype))

theorem sortsOKTTy {env : Typing} [ObjEnv env] {Γ : List VExpr} {e : VExpr} (he : Tm env Γ e) :
    Tm env Γ (sortsOKT e) :=
  srecFn_ty sortsOKStep_ty he Obj.zeroTy

macro_rules | `(tactic| otype_rules) => `(tactic| ((with_reducible refine sortsOKTTy ?_) <;> otype))

section SortsOKLemmas
variable {env : Typing} [E : ObjEnv env] {Γ : List VExpr}
set_option maxHeartbeats 600000

theorem add_eq_zero_iff {a b : VExpr} (ha : Tm env Γ a) (hb : Tm env Γ b) :
    (Thm env Γ (add a b =ₒ zero) → Thm env Γ (a =ₒ zero) ∧ Thm env Γ (b =ₒ zero)) ∧
    (Thm env Γ (a =ₒ zero) → Thm env Γ (b =ₒ zero) → Thm env Γ (add a b =ₒ zero)) :=
  ⟨fun h => ⟨le_zero ha (by have := le_add_right ha hb; orw_ [h] at this; exact this),
             le_zero hb (by have := le_add_left hb ha; orw_ [h] at this; exact this)⟩,
   fun ha0 hb0 => by orw_ [ha0, hb0, add_zero Obj.zeroTy]⟩

private theorem sortsOKStep_body {Δ : List VExpr} : Tm env (nat :: nat :: fn2Ty :: Δ)
    (disp7 (mod 7 (.bvar 1)) zero (le1T (div 7 (.bvar 1))) zero
      (add (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) zero) (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) zero))
      (add (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) zero) (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) zero))
      (add (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) zero) (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) zero))
      (.app (.app (.bvar 2) (snd (snd (div 7 (.bvar 1))))) zero)) := by
  have hrec : ∀ {a : VExpr}, Tm env (nat :: nat :: fn2Ty :: Δ) a →
      Tm env (nat :: nat :: fn2Ty :: Δ) (.app (.app (.bvar 2) a) zero) := fun ha => by
    have h1 := HasType.app (.bvar (.succ (.succ .zero)) : env.HasType (nat :: nat :: fn2Ty :: Δ) (.bvar 2) fn2Ty) ha
    rw [inert_fn1Ty.inst] at h1
    have h2 := HasType.app h1 Obj.zeroTy; rwa [nat_inst] at h2
  exact disp7Ty (by otype) Obj.zeroTy (by otype) Obj.zeroTy
    (addTy (hrec (by otype)) (hrec (by otype)))
    (addTy (hrec (by otype)) (hrec (by otype)))
    (addTy (hrec (by otype)) (hrec (by otype)))
    (hrec (by otype))

private theorem sortsOKStep_inst_red {h e γ : VExpr} :
    ((((disp7 (mod 7 (.bvar 1)) zero (le1T (div 7 (.bvar 1))) zero
      (add (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) zero) (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) zero))
      (add (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) zero) (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) zero))
      (add (.app (.app (.bvar 2) (fst (div 7 (.bvar 1)))) zero) (.app (.app (.bvar 2) (snd (div 7 (.bvar 1)))) zero))
      (.app (.app (.bvar 2) (snd (snd (div 7 (.bvar 1))))) zero)).inst h 2).inst e 1).inst γ 0) =
    disp7 (mod 7 e) zero (le1T (div 7 e)) zero
      (add (.app (.app h (fst (div 7 e))) zero) (.app (.app h (snd (div 7 e))) zero))
      (add (.app (.app h (fst (div 7 e))) zero) (.app (.app h (snd (div 7 e))) zero))
      (add (.app (.app h (fst (div 7 e))) zero) (.app (.app h (snd (div 7 e))) zero))
      (.app (.app h (snd (snd (div 7 e)))) zero) := by
  simp only [div, mod, disp7_inst, zero_inst, le1T_inst, add_inst, app2_inst,
    fn_inst, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
    ite_true, ite_false, inst_lift, inst_inst_liftN2]

private theorem sortsOKStep_ext {Δ : List VExpr} {f g e γ : VExpr}
    (hf : env.HasType Δ f fn2Ty) (hg : env.HasType Δ g fn2Ty) (he : Tm env Δ e) (hγ : Tm env Δ γ)
    (hagree : Thm env Δ (∀ₒ e', e' <ₒ e.lift →ₒ ∀ₒ γ', .app (.app f.lift.lift e') γ' =ₒ .app (.app g.lift.lift e') γ')) :
    Thm env Δ (.app (.app (.app sortsOKStep f) e) γ =ₒ .app (.app (.app sortsOKStep g) e) γ) := by
  have app0_ty : ∀ {Δ' : List VExpr} {h a : VExpr}, env.HasType Δ' h fn2Ty → Tm env Δ' a →
      Tm env Δ' (.app (.app h a) zero) := fun hh ha => by
    have t1 := HasType.app hh ha; rw [inert_fn1Ty.inst] at t1
    have t2 := HasType.app t1 Obj.zeroTy; rwa [nat_inst] at t2
  have bf := beta_srecFn sortsOKStep_body hf he hγ
  have bg := beta_srecFn sortsOKStep_body hg he hγ
  rw [sortsOKStep_inst_red] at bf bg
  have hdf : Tm env Δ (disp7 (mod 7 e) zero (le1T (div 7 e)) zero
      (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
      (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
      (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
      (.app (.app f (snd (snd (div 7 e)))) zero)) :=
    disp7Ty (by otype) Obj.zeroTy (by otype) Obj.zeroTy
      (addTy (app0_ty hf (by otype)) (app0_ty hf (by otype)))
      (addTy (app0_ty hf (by otype)) (app0_ty hf (by otype)))
      (addTy (app0_ty hf (by otype)) (app0_ty hf (by otype)))
      (app0_ty hf (by otype))
  have hdg : Tm env Δ (disp7 (mod 7 e) zero (le1T (div 7 e)) zero
      (add (.app (.app g (fst (div 7 e))) zero) (.app (.app g (snd (div 7 e))) zero))
      (add (.app (.app g (fst (div 7 e))) zero) (.app (.app g (snd (div 7 e))) zero))
      (add (.app (.app g (fst (div 7 e))) zero) (.app (.app g (snd (div 7 e))) zero))
      (.app (.app g (snd (snd (div 7 e)))) zero)) :=
    disp7Ty (by otype) Obj.zeroTy (by otype) Obj.zeroTy
      (addTy (app0_ty hg (by otype)) (app0_ty hg (by otype)))
      (addTy (app0_ty hg (by otype)) (app0_ty hg (by otype)))
      (addTy (app0_ty hg (by otype)) (app0_ty hg (by otype)))
      (app0_ty hg (by otype))
  have hmid : Thm env Δ (disp7 (mod 7 e) zero (le1T (div 7 e)) zero
        (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
        (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
        (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
        (.app (.app f (snd (snd (div 7 e)))) zero) =ₒ
      disp7 (mod 7 e) zero (le1T (div 7 e)) zero
        (add (.app (.app g (fst (div 7 e))) zero) (.app (.app g (snd (div 7 e))) zero))
        (add (.app (.app g (fst (div 7 e))) zero) (.app (.app g (snd (div 7 e))) zero))
        (add (.app (.app g (fst (div 7 e))) zero) (.app (.app g (snd (div 7 e))) zero))
        (.app (.app g (snd (snd (div 7 e)))) zero)) := by
    have hmod_lt : Thm env Δ (mod 7 e <ₒ lit 7) :=
      Thm.conjE2 (by otype) (by otype) (div_mod_spec (k := 7) (by decide) he)
    refine Bimodal.cases_lt_lit 7 (by otype : Tm env Δ (mod 7 e)) (EqNTy hdf hdg) hmod_lt fun t ht => ?_
    refine Thm.introH (by otype) fun htag => ?_
    onorm_c at htag
    have hgoal_eq : (disp7 (mod 7 e) zero (le1T (div 7 e)) zero
          (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
          (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
          (add (.app (.app f (fst (div 7 e))) zero) (.app (.app f (snd (div 7 e))) zero))
          (.app (.app f (snd (snd (div 7 e)))) zero) =ₒ
        disp7 (mod 7 e) zero (le1T (div 7 e)) zero
          (add (.app (.app g (fst (div 7 e))) zero) (.app (.app g (snd (div 7 e))) zero))
          (add (.app (.app g (fst (div 7 e))) zero) (.app (.app g (snd (div 7 e))) zero))
          (add (.app (.app g (fst (div 7 e))) zero) (.app (.app g (snd (div 7 e))) zero))
          (.app (.app g (snd (snd (div 7 e)))) zero)).lift =
        (disp7 (mod 7 e.lift) zero (le1T (div 7 e.lift)) zero
          (add (.app (.app f.lift (fst (div 7 e.lift))) zero) (.app (.app f.lift (snd (div 7 e.lift))) zero))
          (add (.app (.app f.lift (fst (div 7 e.lift))) zero) (.app (.app f.lift (snd (div 7 e.lift))) zero))
          (add (.app (.app f.lift (fst (div 7 e.lift))) zero) (.app (.app f.lift (snd (div 7 e.lift))) zero))
          (.app (.app f.lift (snd (snd (div 7 e.lift)))) zero) =ₒ
        disp7 (mod 7 e.lift) zero (le1T (div 7 e.lift)) zero
          (add (.app (.app g.lift (fst (div 7 e.lift))) zero) (.app (.app g.lift (snd (div 7 e.lift))) zero))
          (add (.app (.app g.lift (fst (div 7 e.lift))) zero) (.app (.app g.lift (snd (div 7 e.lift))) zero))
          (add (.app (.app g.lift (fst (div 7 e.lift))) zero) (.app (.app g.lift (snd (div 7 e.lift))) zero))
          (.app (.app g.lift (snd (snd (div 7 e.lift)))) zero)) := by
      simp only [VExpr_lift_nr, obj_simp]
    rw [hgoal_eq]
    have hf1 : env.HasType ((mod 7 e =ₒ lit t) :: Δ) f.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hf.weak (B := mod 7 e =ₒ lit t)
    have hg1 : env.HasType ((mod 7 e =ₒ lit t) :: Δ) g.lift fn2Ty := by simpa only [inert_fn2Ty.liftN, VExpr.lift] using hg.weak (B := mod 7 e =ₒ lit t)
    have he1 : Tm env ((mod 7 e =ₒ lit t) :: Δ) e.lift := weakNat he
    have useAg : ∀ {a : VExpr}, Tm env ((mod 7 e =ₒ lit t) :: Δ) a → Thm env ((mod 7 e =ₒ lit t) :: Δ) (a <ₒ e.lift) →
        Thm env ((mod 7 e =ₒ lit t) :: Δ) (.app (.app f.lift a) zero =ₒ .app (.app g.lift a) zero) := fun {a} ha hlt => by
      have ha1 := hagree.weak (A := mod 7 e =ₒ lit t)
      have s1 := Thm.allE ha1 ha
      have s1' : Thm env ((mod 7 e =ₒ lit t) :: Δ) (a <ₒ e.lift →ₒ ∀ₒ γ', .app (.app f.lift.lift a.lift) γ' =ₒ .app (.app g.lift.lift a.lift) γ') := by
        simpa only [obj_simp, inst_lift_succ, liftN_lift_succ, inst_lift] using s1
      have s2 := Thm.allE (s1'.mp hlt) Obj.zeroTy
      simpa only [obj_simp, inst_lift] using s2
    have htf : ∀ {a : VExpr}, Tm env ((mod 7 e =ₒ lit t) :: Δ) a → Tm env ((mod 7 e =ₒ lit t) :: Δ) (.app (.app f.lift a) zero) := fun ha => app0_ty hf1 ha
    have htg : ∀ {a : VExpr}, Tm env ((mod 7 e =ₒ lit t) :: Δ) a → Tm env ((mod 7 e =ₒ lit t) :: Δ) (.app (.app g.lift a) zero) := fun ha => app0_ty hg1 ha
    have hmod_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (mod 7 e.lift) := by otype
    have hle1_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (le1T (div 7 e.lift)) := by otype
    have hfst_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (fst (div 7 e.lift)) := by otype
    have hsnd_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (snd (div 7 e.lift)) := by otype
    have hss_ty : Tm env ((mod 7 e =ₒ lit t) :: Δ) (snd (snd (div 7 e.lift))) := by otype
    have hadd_f : Tm env ((mod 7 e =ₒ lit t) :: Δ) (add (.app (.app f.lift (fst (div 7 e.lift))) zero) (.app (.app f.lift (snd (div 7 e.lift))) zero)) :=
      addTy (htf hfst_ty) (htf hsnd_ty)
    have hadd_g : Tm env ((mod 7 e =ₒ lit t) :: Δ) (add (.app (.app g.lift (fst (div 7 e.lift))) zero) (.app (.app g.lift (snd (div 7 e.lift))) zero)) :=
      addTy (htg hfst_ty) (htg hsnd_ty)
    have hdisp_f : Tm env ((mod 7 e =ₒ lit t) :: Δ) (disp7 (mod 7 e.lift) zero (le1T (div 7 e.lift)) zero
        (add (.app (.app f.lift (fst (div 7 e.lift))) zero) (.app (.app f.lift (snd (div 7 e.lift))) zero))
        (add (.app (.app f.lift (fst (div 7 e.lift))) zero) (.app (.app f.lift (snd (div 7 e.lift))) zero))
        (add (.app (.app f.lift (fst (div 7 e.lift))) zero) (.app (.app f.lift (snd (div 7 e.lift))) zero))
        (.app (.app f.lift (snd (snd (div 7 e.lift)))) zero)) :=
      disp7Ty hmod_ty Obj.zeroTy hle1_ty Obj.zeroTy hadd_f hadd_f hadd_f (htf hss_ty)
    have hdisp_g : Tm env ((mod 7 e =ₒ lit t) :: Δ) (disp7 (mod 7 e.lift) zero (le1T (div 7 e.lift)) zero
        (add (.app (.app g.lift (fst (div 7 e.lift))) zero) (.app (.app g.lift (snd (div 7 e.lift))) zero))
        (add (.app (.app g.lift (fst (div 7 e.lift))) zero) (.app (.app g.lift (snd (div 7 e.lift))) zero))
        (add (.app (.app g.lift (fst (div 7 e.lift))) zero) (.app (.app g.lift (snd (div 7 e.lift))) zero))
        (.app (.app g.lift (snd (snd (div 7 e.lift)))) zero)) :=
      disp7Ty hmod_ty Obj.zeroTy hle1_ty Obj.zeroTy hadd_g hadd_g hadd_g (htg hss_ty)
    have htag1 : Thm env ((mod 7 e =ₒ lit t) :: Δ) (mod 7 e.lift =ₒ lit t) := by simpa only [VExpr_lift_nr, obj_simp] using htag
    match t, ht with
    | 0, _ =>
      have df := disp7_0 hmod_ty Obj.zeroTy hle1_ty Obj.zeroTy hadd_f hadd_f hadd_f (htf hss_ty) htag1
      have dg := disp7_0 hmod_ty Obj.zeroTy hle1_ty Obj.zeroTy hadd_g hadd_g hadd_g (htg hss_ty) htag1
      exact Thm.trans hdisp_f Obj.zeroTy hdisp_g df (Thm.symm hdisp_g Obj.zeroTy dg)
    | 1, _ =>
      have df := disp7_1 hmod_ty Obj.zeroTy hle1_ty Obj.zeroTy hadd_f hadd_f hadd_f (htf hss_ty) htag1
      have dg := disp7_1 hmod_ty Obj.zeroTy hle1_ty Obj.zeroTy hadd_g hadd_g hadd_g (htg hss_ty) htag1
      exact Thm.trans hdisp_f hle1_ty hdisp_g df (Thm.symm hdisp_g hle1_ty dg)
    | 2, _ =>
      have df := disp7_2 hmod_ty Obj.zeroTy hle1_ty Obj.zeroTy hadd_f hadd_f hadd_f (htf hss_ty) htag1
      have dg := disp7_2 hmod_ty Obj.zeroTy hle1_ty Obj.zeroTy hadd_g hadd_g hadd_g (htg hss_ty) htag1
      exact Thm.trans hdisp_f Obj.zeroTy hdisp_g df (Thm.symm hdisp_g Obj.zeroTy dg)
    | 3, _ =>
      have hlt_x := tag7_sub_lt (by decide) (by decide) he1 htag1
      have h1 := useAg hfst_ty (lt_of_le_of_lt hfst_ty (by otype) he1 (Obj.fst_le (by otype)) hlt_x)
      have h2 := useAg hsnd_ty (lt_of_le_of_lt hsnd_ty (by otype) he1 (Obj.snd_le (by otype)) hlt_x)
      have hbr := add_congr (htf hfst_ty) (htf hsnd_ty) (htg hfst_ty) (htg hsnd_ty) h1 h2
      have df := disp7_3 hmod_ty Obj.zeroTy hle1_ty Obj.zeroTy hadd_f hadd_f hadd_f (htf hss_ty) htag1
      have dg := disp7_3 hmod_ty Obj.zeroTy hle1_ty Obj.zeroTy hadd_g hadd_g hadd_g (htg hss_ty) htag1
      exact Thm.trans hdisp_f hadd_f hdisp_g df (Thm.trans hadd_f hadd_g hdisp_g hbr (Thm.symm hdisp_g hadd_g dg))
    | 4, _ =>
      have hlt_x := tag7_sub_lt (by decide) (by decide) he1 htag1
      have h1 := useAg hfst_ty (lt_of_le_of_lt hfst_ty (by otype) he1 (Obj.fst_le (by otype)) hlt_x)
      have h2 := useAg hsnd_ty (lt_of_le_of_lt hsnd_ty (by otype) he1 (Obj.snd_le (by otype)) hlt_x)
      have hbr := add_congr (htf hfst_ty) (htf hsnd_ty) (htg hfst_ty) (htg hsnd_ty) h1 h2
      have df := disp7_4 hmod_ty Obj.zeroTy hle1_ty Obj.zeroTy hadd_f hadd_f hadd_f (htf hss_ty) htag1
      have dg := disp7_4 hmod_ty Obj.zeroTy hle1_ty Obj.zeroTy hadd_g hadd_g hadd_g (htg hss_ty) htag1
      exact Thm.trans hdisp_f hadd_f hdisp_g df (Thm.trans hadd_f hadd_g hdisp_g hbr (Thm.symm hdisp_g hadd_g dg))
    | 5, _ =>
      have hlt_x := tag7_sub_lt (by decide) (by decide) he1 htag1
      have h1 := useAg hfst_ty (lt_of_le_of_lt hfst_ty (by otype) he1 (Obj.fst_le (by otype)) hlt_x)
      have h2 := useAg hsnd_ty (lt_of_le_of_lt hsnd_ty (by otype) he1 (Obj.snd_le (by otype)) hlt_x)
      have hbr := add_congr (htf hfst_ty) (htf hsnd_ty) (htg hfst_ty) (htg hsnd_ty) h1 h2
      have df := disp7_5 hmod_ty Obj.zeroTy hle1_ty Obj.zeroTy hadd_f hadd_f hadd_f (htf hss_ty) htag1
      have dg := disp7_5 hmod_ty Obj.zeroTy hle1_ty Obj.zeroTy hadd_g hadd_g hadd_g (htg hss_ty) htag1
      exact Thm.trans hdisp_f hadd_f hdisp_g df (Thm.trans hadd_f hadd_g hdisp_g hbr (Thm.symm hdisp_g hadd_g dg))
    | 6, _ =>
      have hlt_x := tag7_sub_lt (by decide) (by decide) he1 htag1
      have hbr := useAg hss_ty (lt_of_le_of_lt hss_ty (by otype) he1 (le_trans hss_ty hsnd_ty (by otype) (Obj.snd_le hsnd_ty) (Obj.snd_le (by otype))) hlt_x)
      have df := disp7_6 hmod_ty Obj.zeroTy hle1_ty Obj.zeroTy hadd_f hadd_f hadd_f (htf hss_ty) htag1
      have dg := disp7_6 hmod_ty Obj.zeroTy hle1_ty Obj.zeroTy hadd_g hadd_g hadd_g (htg hss_ty) htag1
      exact Thm.trans hdisp_f (htf hss_ty) hdisp_g df (Thm.trans (htf hss_ty) (htg hss_ty) hdisp_g hbr (Thm.symm hdisp_g (htg hss_ty) dg))
  exact Thm.trans (srecStep_app_ty sortsOKStep_ty hf he hγ) hdf (srecStep_app_ty sortsOKStep_ty hg he hγ) bf
    (Thm.trans hdf hdg (srecStep_app_ty sortsOKStep_ty hg he hγ) hmid
      (Thm.symm (srecStep_app_ty sortsOKStep_ty hg he hγ) hdg bg))

theorem sortsOKT_unfold {e : VExpr} (he : Tm env Γ e) :
    Thm env Γ (sortsOKT e =ₒ
      disp7 (mod 7 e)
        zero
        (le1T (div 7 e))
        zero
        (add (sortsOKT (fst (div 7 e))) (sortsOKT (snd (div 7 e))))
        (add (sortsOKT (fst (div 7 e))) (sortsOKT (snd (div 7 e))))
        (add (sortsOKT (fst (div 7 e))) (sortsOKT (snd (div 7 e))))
        (sortsOKT (snd (snd (div 7 e))))) := by
  have app0_ty : ∀ {Δ' : List VExpr} {h a : VExpr}, env.HasType Δ' h fn2Ty → Tm env Δ' a →
      Tm env Δ' (.app (.app h a) zero) := fun hh ha => by
    have t1 := HasType.app hh ha; rw [inert_fn1Ty.inst] at t1
    have t2 := HasType.app t1 Obj.zeroTy; rwa [nat_inst] at t2
  have hu := srecFn_unfold inert_sortsOKStep sortsOKStep_ty sortsOKStep_ext he Obj.zeroTy
  have hb := beta_srecFn sortsOKStep_body (srecFnLam_ty sortsOKStep_ty) he Obj.zeroTy
  rw [sortsOKStep_inst_red] at hb
  have hlam : ∀ {a : VExpr}, Tm env Γ a →
      Thm env Γ (.app (.app (srecFnLam sortsOKStep) a) zero =ₒ sortsOKT a) := fun ha => by
    have h := beta2_nat (srecFn_ty sortsOKStep_ty (.bvar (.succ .zero) : Tm env (nat :: nat :: Γ) (.bvar 1))
      (.bvar .zero : Tm env (nat :: nat :: Γ) (.bvar 0))) ha Obj.zeroTy
    simp only [srecFn_inst inert_sortsOKStep, VExpr.inst, instVar, Nat.reduceLT, Nat.reduceEqDiff,
      Nat.reduceSub, ite_true, ite_false, VExpr.liftN_zero, inst_lift] at h
    exact h
  have hlam_ty := fun {a : VExpr} (ha : Tm env Γ a) => app0_ty (srecFnLam_ty sortsOKStep_ty (Γ := Γ)) ha
  have hadd_l := addTy (hlam_ty (by otype : Tm env Γ (fst (div 7 e)))) (hlam_ty (by otype : Tm env Γ (snd (div 7 e))))
  have hadd_eq := add_congr (hlam_ty (by otype : Tm env Γ (fst (div 7 e)))) (hlam_ty (by otype : Tm env Γ (snd (div 7 e))))
    (by otype : Tm env Γ (sortsOKT (fst (div 7 e)))) (by otype : Tm env Γ (sortsOKT (snd (div 7 e))))
    (hlam (by otype : Tm env Γ (fst (div 7 e)))) (hlam (by otype : Tm env Γ (snd (div 7 e))))
  have hle1_ty : Tm env Γ (le1T (div 7 e)) := by otype
  have hadd_r : Tm env Γ (add (sortsOKT (fst (div 7 e))) (sortsOKT (snd (div 7 e)))) := by otype
  have hc := disp7_congr (by otype : Tm env Γ (mod 7 e))
    Obj.zeroTy hle1_ty Obj.zeroTy hadd_l hadd_l hadd_l (hlam_ty (by otype : Tm env Γ (snd (snd (div 7 e)))))
    Obj.zeroTy hle1_ty Obj.zeroTy hadd_r hadd_r hadd_r (by otype : Tm env Γ (sortsOKT (snd (snd (div 7 e)))))
    (Thm.refl Obj.zeroTy) (Thm.refl hle1_ty) (Thm.refl Obj.zeroTy)
    hadd_eq hadd_eq hadd_eq (hlam (by otype : Tm env Γ (snd (snd (div 7 e)))))
  have hm1 := srecStep_app_ty sortsOKStep_ty (srecFnLam_ty sortsOKStep_ty) he Obj.zeroTy
  have hm2 : Tm env Γ (disp7 (mod 7 e) zero (le1T (div 7 e)) zero
      (add (.app (.app (srecFnLam sortsOKStep) (fst (div 7 e))) zero) (.app (.app (srecFnLam sortsOKStep) (snd (div 7 e))) zero))
      (add (.app (.app (srecFnLam sortsOKStep) (fst (div 7 e))) zero) (.app (.app (srecFnLam sortsOKStep) (snd (div 7 e))) zero))
      (add (.app (.app (srecFnLam sortsOKStep) (fst (div 7 e))) zero) (.app (.app (srecFnLam sortsOKStep) (snd (div 7 e))) zero))
      (.app (.app (srecFnLam sortsOKStep) (snd (snd (div 7 e)))) zero)) :=
    disp7Ty (by otype) Obj.zeroTy hle1_ty Obj.zeroTy hadd_l hadd_l hadd_l (hlam_ty (by otype))
  exact Thm.trans (by otype) hm1 (by otype) hu (Thm.trans hm1 hm2 (by otype) hb hc)

theorem sortsOKT_bvar {i : VExpr} (hi : Tm env Γ i) : Thm env Γ (sortsOKT (tagT 7 0 i) =ₒ zero) := by
  have hm : Thm env Γ (mod 7 (tagT 7 0 i) =ₒ lit 0) :=
    mod_tag (by decide) hi (litTy 0) (lit_lt (by decide))
  have hu := sortsOKT_unfold (by otype : Tm env Γ (tagT 7 0 i))
  exact Thm.trans (by otype) (by otype) Obj.zeroTy hu
    (disp7_0 (by otype) Obj.zeroTy (by otype) Obj.zeroTy (by otype) (by otype) (by otype) (by otype) hm)

theorem sortsOKT_bvar0 {i : VExpr} (hi : Tm env Γ i) : Thm env Γ (sortsOKT (mul (lit 7) i) =ₒ zero) := by
  have hz : Thm env Γ (tagT 7 0 i =ₒ mul (lit 7) i) := add_zero (by otype : Tm env Γ (mul (lit 7) i))
  have hc := Thm.congr (f := sortsOKT (.bvar 0)) (by otype)
    (by otype : Tm env Γ (tagT 7 0 i)) (by otype : Tm env Γ (mul (lit 7) i)) hz
  simp only [sortsOKT_inst, VExpr.inst, instVar, Nat.lt_irrefl, ite_false, ite_true, VExpr.liftN_zero] at hc
  exact Thm.trans (by otype) (by otype) Obj.zeroTy (Thm.symm (by otype) (by otype) hc) (sortsOKT_bvar hi)

theorem sortsOKT_sort {l : VExpr} (hl : Tm env Γ l) : Thm env Γ (sortsOKT (tagT 7 1 l) =ₒ le1T l) := by
  orw_ [sortsOKT_unfold (by otype), disp7_1 (by otype) Obj.zeroTy (by otype) Obj.zeroTy (by otype) (by otype) (by otype) (by otype) (mod_tag (by decide) hl (litTy 1) (lit_lt (by decide))), div_tag (by decide) hl (litTy 1) (lit_lt (by decide))]

theorem sortsOKT_const_p {p : VExpr} (hp : Tm env Γ p) :
    Thm env Γ (sortsOKT (tagT 7 2 p) =ₒ zero) := by
  orw_ [sortsOKT_unfold (by otype), disp7_2 (by otype) Obj.zeroTy (by otype) Obj.zeroTy (by otype) (by otype) (by otype) (by otype) (mod_tag (by decide) hp (litTy 2) (lit_lt (by decide)))]

theorem sortsOKT_const {c ls : VExpr} (hc : Tm env Γ c) (hls : Tm env Γ ls) :
    Thm env Γ (sortsOKT (tagT 7 2 (pair c ls)) =ₒ zero) :=
  sortsOKT_const_p (by otype)

theorem sortsOKT_app {f a : VExpr} (hf : Tm env Γ f) (ha : Tm env Γ a) :
    Thm env Γ (sortsOKT (tagT 7 3 (pair f a)) =ₒ add (sortsOKT f) (sortsOKT a)) := by
  orw_ [sortsOKT_unfold (by otype), disp7_3 (by otype) Obj.zeroTy (by otype) Obj.zeroTy (by otype) (by otype) (by otype) (by otype) (mod_tag (by decide) (by otype) (litTy 3) (lit_lt (by decide))), div_tag (by decide) (by otype) (litTy 3) (lit_lt (by decide)), fst_pair hf ha, snd_pair hf ha]

theorem sortsOKT_lam {D b : VExpr} (hD : Tm env Γ D) (hb : Tm env Γ b) :
    Thm env Γ (sortsOKT (tagT 7 4 (pair D b)) =ₒ add (sortsOKT D) (sortsOKT b)) := by
  orw_ [sortsOKT_unfold (by otype), disp7_4 (by otype) Obj.zeroTy (by otype) Obj.zeroTy (by otype) (by otype) (by otype) (by otype) (mod_tag (by decide) (by otype) (litTy 4) (lit_lt (by decide))), div_tag (by decide) (by otype) (litTy 4) (lit_lt (by decide)), fst_pair hD hb, snd_pair hD hb]

theorem sortsOKT_forallE {D B : VExpr} (hD : Tm env Γ D) (hB : Tm env Γ B) :
    Thm env Γ (sortsOKT (tagT 7 5 (pair D B)) =ₒ add (sortsOKT D) (sortsOKT B)) := by
  orw_ [sortsOKT_unfold (by otype), disp7_5 (by otype) Obj.zeroTy (by otype) Obj.zeroTy (by otype) (by otype) (by otype) (by otype) (mod_tag (by decide) (by otype) (litTy 5) (lit_lt (by decide))), div_tag (by decide) (by otype) (litTy 5) (lit_lt (by decide)), fst_pair hD hB, snd_pair hD hB]

theorem sortsOKT_proj {s i e : VExpr} (hs : Tm env Γ s) (hi : Tm env Γ i) (he : Tm env Γ e) :
    Thm env Γ (sortsOKT (tagT 7 6 (pair s (pair i e))) =ₒ sortsOKT e) := by
  orw_ [sortsOKT_unfold (by otype), disp7_6 (by otype) Obj.zeroTy (by otype) Obj.zeroTy (by otype) (by otype) (by otype) (by otype) (mod_tag (by decide) (by otype) (litTy 6) (lit_lt (by decide))), div_tag (by decide) (by otype) (litTy 6) (lit_lt (by decide)), snd_pair hs (by otype), snd_pair hi he]

theorem sortsOKT_liftT :
    Thm env [] (∀ₒ e, ∀ₒ n, ∀ₒ k, sortsOKT (liftT n e k) =ₒ sortsOKT e) := by
  refine expr_ind (P := ∀ₒ n, ∀ₒ k, sortsOKT (liftT n (.bvar 2) k) =ₒ sortsOKT (.bvar 2))
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 0)))
      (fun hlt => by
        onorm_c at hlt ⊢
        orw_ [liftT_bvar_lt (by otype) (by otype) (by otype) hlt, sortsOKT_bvar0 (by otype)])
      (fun hle => by
        onorm_c at hle ⊢
        orw_ [liftT_bvar_ge (by otype) (by otype) (by otype) hle, sortsOKT_bvar0 (by otype), sortsOKT_bvar0 (by otype)])
  · onorm_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_sort (by otype : Tm env _ (.bvar 1)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 0))]
  · onorm_c; ointro_c; ointro_c; ointro_c
    orw_ [liftT_const (by otype : Tm env _ (.bvar 1)) (by otype : Tm env _ (.bvar 2)) (by otype : Tm env _ (.bvar 0))]
  · onorm_c; ointro_c; ointro_c; ointro_c ihf; ointro_c iha; ointro_c; ointro_c
    olift_c ihf; olift_c iha
    have hf := Thm.allE (Thm.allE ihf (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0))
    have ha := Thm.allE (Thm.allE iha (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0))
    onorm_c at hf ha
    orw_ [liftT_app (by otype) (by otype) (by otype) (by otype), sortsOKT_app (by otype) (by otype), sortsOKT_app (by otype) (by otype), hf, ha]
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihb; ointro_c; ointro_c
    olift_c ihD; olift_c ihb
    have hD := Thm.allE (Thm.allE ihD (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0))
    have hb := Thm.allE (Thm.allE ihb (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (S (.bvar 0)))
    onorm_c at hD hb
    orw_ [liftT_lam (by otype) (by otype) (by otype) (by otype), sortsOKT_lam (by otype) (by otype), sortsOKT_lam (by otype) (by otype), hD, hb]
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c
    olift_c ihD; olift_c ihB
    have hD := Thm.allE (Thm.allE ihD (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0))
    have hB := Thm.allE (Thm.allE ihB (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (S (.bvar 0)))
    onorm_c at hD hB
    orw_ [liftT_forallE (by otype) (by otype) (by otype) (by otype), sortsOKT_forallE (by otype) (by otype), sortsOKT_forallE (by otype) (by otype), hD, hB]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ihe; ointro_c; ointro_c
    have he := Thm.allE (Thm.allE ((ihe.weak (A := nat)).weak (A := nat)) (by otype : Tm env _ (.bvar 1))) (by otype : Tm env _ (.bvar 0))
    onorm_c at he
    orw_ [liftT_proj (by otype) (by otype) (by otype) (by otype) (by otype), sortsOKT_proj (by otype) (by otype) (by otype), sortsOKT_proj (by otype) (by otype) (by otype), he]

theorem sortsOKT_instT :
    Thm env [] (∀ₒ e, ∀ₒ a, ∀ₒ k, sortsOKT e =ₒ zero →ₒ sortsOKT a =ₒ zero →ₒ sortsOKT (instT e a k) =ₒ zero) := by
  refine expr_ind (P := ∀ₒ a, ∀ₒ k, sortsOKT (.bvar 2) =ₒ zero →ₒ sortsOKT a =ₒ zero →ₒ sortsOKT (instT (.bvar 2) a k) =ₒ zero)
    (by otype) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _he0; ointro_c ha0
    refine Thm.disjEH (by otype) (by otype) (by otype) (lt_or_ge (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 2)))
      (fun hlt => by
        onorm_c at hlt ⊢
        orw_ [instT_bvar_lt (by otype) (by otype) (by otype) hlt, sortsOKT_bvar0 (by otype)])
      (fun hle => by
        onorm_c at hle ⊢
        refine Thm.disjEH (by otype) (by otype) (by otype) (eq_or_lt_of_le (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 5)) hle)
          (fun heq => by
            onorm_c at heq ⊢
            let Γ2 : List VExpr := [.bvar 3 =ₒ .bvar 5, .bvar 2 ≤ₒ .bvar 4, sortsOKT (.bvar 2) =ₒ zero,
              sortsOKT (mul (lit 7) (.bvar 2)) =ₒ zero, nat, nat, nat]
            have ha2 := (ha0.weak (A := .bvar 2 ≤ₒ .bvar 4)).weak (A := .bvar 3 =ₒ .bvar 5); onorm_c at ha2
            have hl := Thm.allE (Thm.allE (Thm.allE (sortsOKT_liftT (env := env)).weak0 (by otype : Tm env Γ2 (.bvar 5))) (by otype : Tm env Γ2 (.bvar 4))) Obj.zeroTy
            onorm_c at hl
            orw_ [← heq, instT_bvar_eq (by otype) (by otype), hl, ha2])
          (fun hgt => by
            onorm_c at hgt ⊢
            orw_ [instT_bvar_gt (by otype) (by otype) (by otype) hgt, sortsOKT_bvar0 (by otype)]))
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c he0; ointro_c _ha0
    have he1 := he0.weak (A := sortsOKT (.bvar 2) =ₒ zero); onorm_c at he1
    orw_ [instT_sort (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)), he1]
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c _he0; ointro_c _ha0
    orw_ [instT_const (by otype : Tm env _ (.bvar 4)) (by otype : Tm env _ (.bvar 3)) (by otype : Tm env _ (.bvar 2)), sortsOKT_const_p (by otype)]
  · onorm_c; ointro_c; ointro_c; ointro_c ihf; ointro_c iha; ointro_c; ointro_c; ointro_c he0; ointro_c ha0
    olift_c he0; olift_c ihf; olift_c iha
    orw_ [sortsOKT_app (by otype) (by otype)] at he0
    obtain ⟨hf0, hb0⟩ := (add_eq_zero_iff (by otype) (by otype)).1 he0
    have sf := Thm.allE (Thm.allE ihf (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2)); onorm_c at sf
    have sa := Thm.allE (Thm.allE iha (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2)); onorm_c at sa
    orw_ [instT_app (by otype) (by otype) (by otype) (by otype), sortsOKT_app (by otype) (by otype)]
    exact (add_eq_zero_iff (by otype) (by otype)).2 ((sf.mp hf0).mp ha0) ((sa.mp hb0).mp ha0)
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihb; ointro_c; ointro_c; ointro_c he0; ointro_c ha0
    olift_c he0; olift_c ihD; olift_c ihb
    orw_ [sortsOKT_lam (by otype) (by otype)] at he0
    obtain ⟨hD0, hb0⟩ := (add_eq_zero_iff (by otype) (by otype)).1 he0
    have sD := Thm.allE (Thm.allE ihD (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2)); onorm_c at sD
    have sb := Thm.allE (Thm.allE ihb (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (S (.bvar 2))); onorm_c at sb
    orw_ [instT_lam (by otype) (by otype) (by otype) (by otype), sortsOKT_lam (by otype) (by otype)]
    exact (add_eq_zero_iff (by otype) (by otype)).2 ((sD.mp hD0).mp ha0) ((sb.mp hb0).mp ha0)
  · onorm_c; ointro_c; ointro_c; ointro_c ihD; ointro_c ihB; ointro_c; ointro_c; ointro_c he0; ointro_c ha0
    olift_c he0; olift_c ihD; olift_c ihB
    orw_ [sortsOKT_forallE (by otype) (by otype)] at he0
    obtain ⟨hD0, hB0⟩ := (add_eq_zero_iff (by otype) (by otype)).1 he0
    have sD := Thm.allE (Thm.allE ihD (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2)); onorm_c at sD
    have sB := Thm.allE (Thm.allE ihB (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (S (.bvar 2))); onorm_c at sB
    orw_ [instT_forallE (by otype) (by otype) (by otype) (by otype), sortsOKT_forallE (by otype) (by otype)]
    exact (add_eq_zero_iff (by otype) (by otype)).2 ((sD.mp hD0).mp ha0) ((sB.mp hB0).mp ha0)
  · onorm_c; ointro_c; ointro_c; ointro_c; ointro_c ihe; ointro_c; ointro_c; ointro_c he0; ointro_c ha0
    olift_c he0; olift_c ihe
    orw_ [sortsOKT_proj (by otype) (by otype) (by otype)] at he0
    have se := Thm.allE (Thm.allE ihe (by otype : Tm env _ (.bvar 3))) (by otype : Tm env _ (.bvar 2)); onorm_c at se
    orw_ [instT_proj (by otype) (by otype) (by otype) (by otype) (by otype), sortsOKT_proj (by otype) (by otype) (by otype)]
    exact (se.mp he0).mp ha0

end SortsOKLemmas

end Incomplete.FriedmanObj
