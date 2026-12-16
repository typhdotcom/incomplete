import Incomplete
import comparator.Solution
import VersoBlueprint.Informal.Block
import VersoBlueprint.Realizations.Authoring
import VersoBlueprint.Realizations.Capture

open Lean Elab Command Informal
open Verso.Genre Verso.Genre.Manual

set_option verso.blueprint.project "incomplete"
set_option verso.blueprint.policies "[{\"kind\":\"formalization\",\"sourceOrigin\":\"incomplete\",\"targetOrigin\":\"incomplete\",\"sourceFormat\":\"verso\",\"targetFormat\":\"lean\"}]"
set_option maxHeartbeats 8000000

run_cmd liftCoreM do
  Realizations.Authoring.configureProject `incomplete

#docs (Manual) incompleteDoc "Incompleteness and provability logic for Lean's type theory" :=
:::::::
:::theorem "rosser" (lean := "Incomplete.incomplete_rosser")
For every consistent, well-formed extension of `natEnv`, there is a
machine that runs forever on its own code. The theory proves neither
that the machine runs forever nor the negation of that sentence.
:::

:::theorem "loeb" (lean := "Incomplete.loeb, Incomplete.loeb_formalized")
For every well-formed extension of `natEnv` with matching checker
tables, if the theory proves `□P → P` then it proves `P`, and it
proves the internalized schema `□(□P → P) → □P` without assuming
consistency, halting soundness, or classical logic.
:::

:::theorem "second_incompleteness" (lean := "Headline.second_incompleteness, Incomplete.second_incompleteness") (uses := "rosser, loeb")
Every consistent, well-formed extension of `natEnv` admits checking
tables `T` whose consistency sentence `Con T` holds if and only if the
theory is consistent, and does not prove `Con T`.
:::

:::theorem "omega" (lean := "Incomplete.bomega_inconsistent, Incomplete.omega_inconsistent_exists") (uses := "second_incompleteness")
Assume that some number codes a proof of falsehood in the bounded
constructive theory (or in any consistent well-formed extension of
`natEnv`). The resulting context is consistent: it proves that such a
number exists while ruling out every numeral in turn.
:::

:::theorem "solovay_gl" (lean := "Headline.solovay_gl, Incomplete.GL_iff_bprovable, Incomplete.GL_iff_provable") (uses := "loeb")
A modal formula is a theorem of Gödel–Löb logic `GL` if and only if
the bounded classical fragment `clEnv` proves every realization of it
with `□` interpreted by its bounded proof checker. The same
equivalence holds for full well-formed extensions of `natEnv` that
prove double-negation elimination and are sound for halting claims.
:::

:::theorem "levels" (lean := "Incomplete.bprovable_iff_dec, Incomplete.btr_iff_lim") (uses := "solovay_gl")
For sentences built from falsehood, implication and “has a proof,”
truth and provability in the bounded classical theory admit a finite
test. Evaluate the sentence at each level from zero to its nesting
depth. The last value gives its truth. It is provable exactly when
every value is true.
:::

:::theorem "fixed_points" (lean := "Incomplete.fixedPoint_arith, Incomplete.solution_arith") (uses := "loeb")
Every modal fixed-point equation (or finite system) in which each
unknown occurs only inside boxes has an explicit box-free solution in
`GL`, and any closed proposition that provably satisfies the realized
equation is provably equivalent to that solution.
:::

:::theorem "complexity" (lean := "Headline.complexity, Incomplete.chaitin_independent")
Fix any sufficiently large bit budget. For every sufficiently large
number, no program within that budget can print it. For each such
number the bounded classical theory can neither prove nor refute
that claim.
:::

:::theorem "gluing" (lean := "Incomplete.bdisj_property, Incomplete.bex_property, Incomplete.bnot_internal_dp")
An Artin gluing model gives the bounded constructive theory `natEnv`
the disjunction property and the numerical existence property, while
the internalized disjunction schema `I(A ∨ B) → I A ∨ I B` fails in
general.
:::

:::theorem "friedman" (lean := "Incomplete.bsigma_conservative_provC, Incomplete.bprov_cl_imp_nat_provC, Incomplete.bcon_iterated_lock")
Proof-erasing Friedman translation converts classical proofs of
checker claims into constructive ones both externally and inside
`natEnv`, yielding Σ₁-conservativity and the iterated equiconsistency
lock `Cⁿ ⊥ ↔ Iⁿ ⊥` at every depth.
:::

:::theorem "incomparability" (lean := "Headline.own_checker_incomparability, Incomplete.strict_fixed_checker_hierarchy, Incomplete.PL_cl_iff_GL") (uses := "gluing, friedman, solovay_gl")
With the constructive checker held fixed, `iGL ⊊ PL_nat ⊊ PL_cl_natBox`.
With each theory using its own checker, `PL_cl` coincides with `GL`
and the two provability logics are incomparable (`PL_nat ∥ PL_cl`),
witnessed by `□(□⊥ ∨ ¬□⊥) → □□⊥` and `¬¬□⊥ → □⊥`.
:::

:::theorem "stacks" (lean := "Headline.stack_order, Incomplete.CheckerStack.entails_iff, Incomplete.CheckerStack.classical_entails_iff") (uses := "friedman, levels")
For nonempty stacks, the implication holds uniformly exactly when
the right stack is at least as deep as the left and the innermost
checker stays the same or changes from `I` to `C`. The empty stack
is comparable only to itself.
:::

:::theorem "collapse" (lean := "Incomplete.CheckerStack.equivalent_iff") (uses := "stacks")
At depth `d > 0` there are `2^d` ways to nest the two provability
operators. They fall into exactly two classes. Two stacks are provably
equivalent for every closed proposition of the constructive theory
if and only if they have the same innermost operator.
:::

:::proposition "leivant" (tags := "question") (uses := "gluing, incomparability")
*Does Leivant’s principle `□(p ∨ q) → □(□p ∨ □q)` belong to `PL_nat`?*
Finite countermodels refute it in both `iGL` and `GL`, leaving its
status in the constructive fragment open.
:::
:::::::
