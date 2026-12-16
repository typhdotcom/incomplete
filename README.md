# incomplete

In a fragment of Lean’s type theory, a classical proof can establish
something no constructive proof can. Yet a classical proof that *a proof
exists* always has a constructive counterpart, even when the proof
whose existence it asserts is classical.

## Which proof is classical?

Both theories start with the natural numbers, use only
`Prop` and `Type`, and omit primitive projections. The classical
theory adds double-negation elimination.

Write `I P` for “there is a constructive proof of `P`” and `C P` for
“there is a classical proof of `P`.” The constructive theory can
[prove both equivalences](Incomplete/Int/CheckerStack.lean#L104-L105 "lean:Incomplete.CheckerStack.normalize").

- `C(I P) ↔ I(I P)`
- `C(C P) ↔ I(C P)`

The **inner** distinction survives. Take `P` to be “the constructive
theory proves a contradiction or it doesn’t.” The constructive
theory [can verify a classical proof of this disjunction](Incomplete/Int/Bimodal.lean#L605-L607 "lean:Incomplete.bhole_lem_boxBot")
but cannot prove the disjunction itself.

<!-- finding:collapse -->

At depth `d > 0` there are `2^d` ways to nest the two provability
operators. They fall into exactly two classes. Two stacks are provably
equivalent for every closed proposition of the constructive theory
if and only if they have the same innermost operator.

<!-- /finding -->

The [classification](Incomplete/Int/CheckerStack.lean#L329-L331 "lean:Incomplete.CheckerStack.equivalent_iff")
also shows that no two stacks of different depths are uniformly
equivalent. For example, the theory proves `I P → I(I P)`, but the
reverse implication fails at falsehood by [Löb’s theorem](docs/provability.md).

## Results

<!-- subjects -->

- **[Unprovable bounds on program length](docs/complexity.md)**\
  Fix any sufficiently large bit budget. For every sufficiently large
  number, no program within that budget can print it. For each such number
  the bounded classical theory can neither prove nor refute that claim.
  [Challenge statement](comparator/Challenge.lean#L38-L41 "lean:Headline.complexity")
- **[When changing the proof checker changes the logic](docs/constructive.md)**\
  The classical theory proves every theorem of the constructive one. Yet
  each has a law about its own proofs that fails for the other. The
  difference comes from changing which proofs the theory accepts and which
  proofs its internal checker recognizes.
  [Challenge statement](comparator/Challenge.lean#L21-L26 "lean:Headline.stack_order")
- **[Incompleteness and the proof checker](docs/incompleteness.md)**\
  Assume that some number codes a proof of falsehood in the bounded
  constructive theory. The resulting context is consistent. It proves that
  such a number exists and rules out every numeral in turn.
  [Challenge statement](comparator/Challenge.lean#L10-L15 "lean:Headline.omega")
- **[Löb, Solovay and the logic of provability](docs/provability.md)**\
  For sentences built from falsehood, implication and “has a proof,” truth
  and provability in the bounded classical theory admit a finite test.
  Evaluate the sentence at each level from zero to its nesting depth. The
  last value gives its truth. It is provable exactly when every value is
  true.
  [Challenge statement](comparator/Challenge.lean#L31-L33 "lean:Headline.finite_test")

<!-- /subjects -->

## Scope and verification

The underlying judgment is the declarative specification of typing in
[lean4lean](https://github.com/digama0/lean4lean). The
[pinned fork](lakefile.toml) adds rules for inductive declarations and
primitive projections. The full judgment supports the
[Rosser theorem](Incomplete/Rosser.lean#L448-L450 "lean:Incomplete.incomplete_rosser")
under a consistency hypothesis. For the two bounded fragments above,
a [set model](Incomplete/ModelSound.lean#L241 "lean:Incomplete.bconsistent")
supplies consistency. These results concern the specification.
They do not verify Lean’s C++ kernel.

Build the library and the [challenge](comparator/Challenge.lean) and
[solution](comparator/Solution.lean) modules with the
[pinned Lean toolchain](lean-toolchain). The [axiom audit](comparator/axiom-audit.lean)
reports the Lean axioms behind each solution.

```nu
lake build Incomplete Headlines
lake env lean comparator/axiom-audit.lean
```

On x86-64 Linux, [Comparator](comparator/config.json) checks that the
statements match and that Lean and nanoda accept the proofs. The
challenge imports project modules defining the theories, proof checker,
modal formulas and program complexity. Those imports form the common
basis of the comparison. The `sorry` placeholders belong to the challenge.

```nu
nix develop -c math-verify
```

[Formalization metadata](comparator/formalization.yaml) · [Apache License 2.0](LICENSE)
