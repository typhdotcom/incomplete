module

public import Incomplete.Rosser
public import Incomplete.Obj.GL

/-!
# Rosser's theorem under a hypothesis

`rosser_under`: if a closed proposition `A` is consistent with a well-formed extension `env` of
`natEnv`, some closed proposition `R` has neither `A → R` nor `A → ¬R` provable. It is
`rosser_of_pred` at the predicate "`A → Q` is provable", whose certificates are those of `env`
for `A → Q`.
-/

@[expose] public section

namespace Incomplete
open Lean4Lean Obj

/-- **Rosser under a hypothesis.** A consistent closed proposition `A` leaves the sentence
`notHalts d ⌜d⌝` of some machine `d` undecided: neither it nor `halts d ⌜d⌝`, its negation,
follows from `A`. -/
theorem rosser_under (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {A : VExpr}
    (hA : env.HasType 0 [] A (.sort .zero)) (hC : ¬Provable env (.forallE A falseS)) :
    ∃ d : PR, env.HasType 0 [] (notHalts d d.code) (.sort .zero) ∧
      ¬Provable env (.forallE A (notHalts d d.code)) ∧
      ¬Provable env (.forallE A (halts d d.code)) := by
  have E : ObjEnv env := .full (hasNat_natEnv.mono hext) hwf.ordered
  have hF : (falseS : VExpr).ClosedN := closedN_of_ty (env := env) falseTy
  have hAc : A.ClosedN := closedN_of_ty (env := env) hA
  obtain ⟨T, hT⟩ := hwf.checkable.tables
  obtain ⟨G, hG1, hG2⟩ := checkDecidable_of_tables hT
  -- the checker for `A → Q`
  let GA : PR := PR.comp2 G (PR.tagC 7 5 (PR.cpair (PR.numC (encExpr A)) (.var 0))) (.var 1)
  have hev : ∀ Q k ρ, ∃ ρ', GA.eval (vcons (encExpr Q) (vcons k ρ)) =
      G.eval (vcons (encExpr (.forallE A Q)) (vcons k ρ')) := by
    intro Q k ρ
    obtain ⟨ν', h0, h1, e⟩ := PR.eval_comp2' G
      (PR.tagC 7 5 (PR.cpair (PR.numC (encExpr A)) (.var 0))) (.var 1)
      (vcons (encExpr Q) (vcons k ρ))
    refine ⟨tl (tl ν'), ?_⟩
    have h0' : ν' 0 = encExpr (.forallE A Q) := by
      rw [h0]; simp [PR.eval, encExpr]
    have h1' : ν' 1 = k := by rw [h1]; rfl
    rw [e, ← h0', ← h1']
    congr 1
    funext i
    rcases i with _ | _ | i <;> rfl
  have weak : ∀ Q, Provable env Q → Provable env (.forallE A Q) := by
    intro Q h
    have hQ : Thm env [] Q := h
    obtain ⟨p, hp⟩ := hQ
    have hQc : Q.ClosedN := hp.closedN.2
    have : Thm env [] (Obj.imp A Q) := by
      refine Thm.intro hA ?_
      rw [hQc.lift_eq]
      exact (show Thm env [] Q from ⟨p, hp⟩).weak0
    rw [imp_eq_forallE hQc] at this
    exact this.provable
  obtain ⟨d, hd, -, h1, h2⟩ := rosser_of_pred (hasNat_natEnv.mono hext) hwf.ordered
    (Pr := fun Q => Provable env (.forallE A Q))
    ⟨GA, fun Q k ρ h => by
        obtain ⟨ρ', e⟩ := hev Q k ρ
        exact hG1 _ _ _ (e ▸ h),
      fun Q h => by
        obtain ⟨k, hk⟩ := hG2 _ h
        exact ⟨k, fun ρ => by obtain ⟨ρ', e⟩ := hev Q k ρ; rw [e]; exact hk _⟩⟩
    weak
    (fun f n hh hn => hC (by
      obtain ⟨_, hN⟩ := notHaltsT (hasNat_natEnv.mono hext) hwf.ordered f n
      have hNc : (notHalts f n).ClosedN := hN.closedN hwf.ordered trivial
      have hHc : (halts f n).ClosedN := ⟨hNc, hF.mono (Nat.zero_le _)⟩
      have th : Thm env [] (Obj.imp A (halts f n)) := by
        rw [imp_eq_forallE hHc]; exact hh
      have tn : Thm env [] (Obj.imp A (notHalts f n)) := by
        rw [imp_eq_forallE hNc]; exact hn
      have hyp : Thm env [A] A := Thm.hyp (lookup_closed hAc (i := 0) rfl)
      have tH : Thm env [A] (Obj.imp (notHalts f n) falseS) := by
        rw [imp_eq_forallE hF]; exact th.weak0.mp hyp
      have tF : Thm env [] (Obj.imp A falseS) := by
        refine Thm.intro hA ?_
        rw [hF.lift_eq]
        exact tH.mp (tn.weak0.mp hyp)
      rw [imp_eq_forallE hF] at tF
      exact tF.provable))
  exact ⟨d, hd, h1, h2⟩

end Incomplete
