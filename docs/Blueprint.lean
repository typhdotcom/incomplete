import comparator.Solution
import Incomplete.Rosser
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

#docs (Manual) incompleteDoc "What a theory can prove about proofs" :=
:::::::
:::theorem "collapse" (lean := "Incomplete.CheckerStack.equivalent_iff")
At depth `d > 0` there are `2^d` ways to nest the two provability
operators. They fall into exactly two classes. Two stacks are provably
equivalent for every closed proposition of the constructive theory
if and only if they have the same innermost operator.
:::

:::theorem "omega" (lean := "Headline.omega")
Assume that some number codes a proof of falsehood in the bounded
constructive theory. The resulting context is consistent. It proves
that such a number exists and rules out every numeral in turn.
:::

:::theorem "rosser" (lean := "Incomplete.incomplete_rosser")
For every consistent, well-formed extension of `natEnv`, there is a
machine that runs forever on its own code. The theory proves neither
that the machine runs forever nor the negation of that sentence.
:::

:::theorem "stacks" (lean := "Headline.stack_order, Incomplete.CheckerStack.entails_iff, Incomplete.CheckerStack.classical_entails_iff")
For nonempty stacks, the implication holds uniformly exactly when
the right stack is at least as deep as the left and the innermost
checker stays the same or changes from `I` to `C`. The empty stack
is comparable only to itself.
:::

:::theorem "levels" (lean := "Headline.finite_test, Incomplete.btr_iff_lim")
For sentences built from falsehood, implication and “has a proof,”
truth and provability in the bounded classical theory admit a finite
test. Evaluate the sentence at each level from zero to its nesting
depth. The last value gives its truth. It is provable exactly when
every value is true.
:::

:::theorem "complexity" (lean := "Headline.complexity")
Fix any sufficiently large bit budget. For every sufficiently large
number, no program within that budget can print it. For each such
number the bounded classical theory can neither prove nor refute
that claim.
:::
:::::::
