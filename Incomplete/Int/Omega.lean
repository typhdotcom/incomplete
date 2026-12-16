module

public import Incomplete.Int.Gluing

/-!
# A consistent, ω-inconsistent context in bounded arithmetic

The checker still checks proofs in the empty context. Assuming that it
accepts some proof of falsehood does not give it any new certificates.
-/

@[expose] public section

namespace Incomplete
open Lean4Lean Obj

/-- The context asserting bounded inconsistency proves the existential
and refutes each numeral individually, without deriving falsehood. -/
theorem bomega_inconsistent :
    let Δ := [BProvN falseS]
    ¬Thm (bounded natEnv) Δ falseS ∧
    Thm (bounded natEnv) Δ (BProvN falseS) ∧
    ∀ k : Nat, Thm (bounded natEnv) Δ
      (neg (prf (bchkT natT) (numT (encExpr falseS)) (lit k) =ₒ zero)) := by
  refine ⟨bprov_false_ctx_consistent,
    (Thm.hyp .zero).cast (Prov_closed (bchkT natT) falseS).lift_eq, fun k => ?_⟩
  refine Thm.intro (by otype) ?_
  let test := prf (bchkT natT) (numT (encExpr falseS)) (lit k)
  let Γ := (test =ₒ zero) :: [BProvN falseS]
  have h : Thm (bounded natEnv) Γ (test =ₒ zero) :=
    (Thm.hyp .zero).cast (by simp only [test, obj_simp])
  have e : Thm (bounded natEnv) Γ (test =ₒ lit (bchkNum natT (encExpr falseS) k)) := by
    unfold test
    orw [numT_lit]
    have ev := ev_lits (env := bounded natEnv) (Γ := Γ) (bchkT natT) [encExpr falseS, k]
    rw [bchkT_computes natT] at ev
    exact ev
  have ne : bchkNum natT (encExpr falseS) k ≠ 0 :=
    fun he => bconsistent (bchkNat_sound falseS k he)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ne
  rw [hm] at e
  orw [e] at h
  exact (succ_ne_zero (litTy m)).mp h

end Incomplete
