# Unprovable bounds on program length

This guide covers Chaitin's incompleteness theorem and Kolmogorov
complexity `K` via a universal primitive-recursive machine with an
invariance bound. For full well-formed extensions of `natEnv` it proves
unprovability under consistency and independence under halting soundness;
for the bounded classical fragment `clEnv` it proves cofinite independence
unconditionally.

<!-- finding:complexity -->

Fix any sufficiently large bit budget. For every sufficiently large
number, no program within that budget can print it. For each such
number the bounded classical theory can neither prove nor refute
that claim.

<!-- /finding -->

The [challenge statement](../comparator/Challenge.lean#L25-L28 "lean:Headline.complexity")
and [solution](../comparator/Solution.lean#L20-L23 "lean:Headline.complexity")
put the bit budget first. For a fixed budget `L`, the
[proof](../Incomplete/Chaitin.lean#L206-L209 "lean:Incomplete.chaitin_cofinite")
combines two facts. Counting limits how many numbers can have short
descriptions. A proof search limits what the theory can say about
any individual number.

## Counting short programs

Write [`K n`](../Incomplete/UnivPR.lean#L238 "lean:Incomplete.K") for the
minimum length in bits of a program that outputs `n`. Each program
[has at most one output](../Incomplete/UnivPR.lean#L211 "lean:Incomplete.describes_unique").
There are [fewer than `2^(L + 1)` distinct numbers](../Incomplete/UnivPR.lean#L329-L330 "lean:Incomplete.K_le_length_lt")
with `K n ≤ L`. Beyond the largest exception,
[every number has complexity greater than `L`](../Incomplete/UnivPR.lean#L337 "lean:Incomplete.K_eventually").

To express that inequality inside the theory, build a machine that
searches for a short program together with evidence that it outputs
`n`. The sentence [`Complex L n`](../Incomplete/Chaitin.lean#L41 "lean:Incomplete.Complex")
says this search never halts. It is [true exactly when `L < K n`](../Incomplete/Chaitin.lean#L43 "lean:Incomplete.complex_true_iff").
If the search succeeds, the theory can verify the computation and
[refute the sentence](../Incomplete/Chaitin.lean#L88-L89 "lean:Incomplete.bcomplex_refute").

## A program that searches proofs

Give [a second machine](../Incomplete/Chaitin.lean#L122 "lean:Incomplete.chaitinM")
the input `L`. It searches pairs of a number `n` and a certificate
for `Complex L n`. At the first success it outputs the number in that
pair. The program contains the proof checker and the budget. It
doesn't need to contain `n`.

If the machine has code `e`, the program with input `L`
[fits in `L` bits](../Incomplete/UnivPR.lean#L197 "lean:Incomplete.bitLen_prog_self_le")
as soon as `L ≥ 2 * e + 3`. So a successful search would give both a
proof that no program of that length outputs the number and an actual
program of that length that does. The theory could refute the very
sentence it proved. [Consistency rules this out](../Incomplete/Chaitin.lean#L131-L136 "lean:Incomplete.chaitin_core").

For the full typing judgment, [Chaitin's theorem](../Incomplete/Chaitin.lean#L167-L169 "lean:Incomplete.chaitin")
therefore needs only consistency in a well-formed extension of `natEnv`.
To get [independence of each true instance](../Incomplete/Chaitin.lean#L183-L186 "lean:Incomplete.chaitin_independent"),
we also need soundness for halting claims. For the bounded classical
theory, the [set model](incompleteness.md) supplies both hypotheses,
giving [independence without assumptions](../Incomplete/Chaitin.lean#L192-L195 "lean:Incomplete.chaitin_unconditional").

## Which programs count?

A [program](../Incomplete/UnivPR.lean#L52 "lean:Incomplete.prog") encodes
a primitive recursive test and its input. A machine searches for the
least number making its test return zero, then decodes its output from
that number. The [universal machine](../Incomplete/UnivPR.lean#L467 "lean:Incomplete.univM_outputs_iff")
runs those descriptions. For each machine in this class,
[the extra bits needed to simulate it](../Incomplete/UnivPR.lean#L483-L484 "lean:Incomplete.univM_optimal")
are bounded independently of the input. Identifying this class with
all partial computable functions uses Kleene's normal form theorem,
which is outside the formalization.

The argument comes from G. J. Chaitin, “Information-theoretic limitations
of formal systems” (*Journal of the ACM*, 1974). For a Lean treatment
using Mathlib's `Partrec` and abstract formal systems, see A. Milovanov's
[kolmogorov-complexity-lean](https://github.com/AlexeyMilovanov/kolmogorov-complexity-lean).
