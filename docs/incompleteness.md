# Incompleteness and the proof checker

This guide covers Gödel–Kleene first incompleteness, Rosser's theorem,
Gödel's second incompleteness theorem, and consistent ω-inconsistency for
Lean's type theory as specified by `lean4lean`. It develops the bijective
Gödel numbering and primitive-recursive certificate checker for full
well-formed environments alongside the ZF set model proving consistency
and halting soundness unconditionally for the bounded `{Prop, Type}`
fragment.

<!-- finding:omega -->

Assume that some number codes a proof of falsehood in the bounded
constructive theory (or in any consistent well-formed extension of
`natEnv`). The resulting context is consistent: it proves that such a
number exists while ruling out every numeral in turn.

<!-- /finding -->

In this [example of ω-inconsistency](../Incomplete/Int/Omega.lean#L19-L24 "lean:Incomplete.bomega_inconsistent"),
the extra hypothesis belongs to the context in which we reason.
The checker still checks proofs in the original fragment.
That fragment can verify the rejection of any particular candidate.
A *single* proof that the checker rejects every candidate would
prove the fragment's own consistency. That is the step Gödel's
second theorem rules out.

The [bounded ω-inconsistency theorem](../Incomplete/Int/Omega.lean#L19-L24 "lean:Incomplete.bomega_inconsistent")
uses the same checker for the existential and for each numerical test.
The extra hypothesis changes what one can infer from an existence
proof. With no hypotheses, the [constructive fragment](constructive.md)
has the numerical existence property. If it proves that some number
passes a test, it proves that a particular numeral passes.

## What counts as a proof?

The object theory is Lean's type theory as specified by lean4lean.
[Provability](../Incomplete/Sentences.lean#L38 "lean:Incomplete.Provable")
means that some closed term has the given type under `VEnv.HasType`.
The results concern this declarative judgment. They make no assumption
that Lean's C++ kernel implements it correctly.

Start with [`natEnv`](../Incomplete/NatEnv.lean#L90 "lean:Incomplete.addInduct_natDecl"),
the empty environment extended by the single inductive declaration
`Nat`. How can it talk about proofs? It can express False as
`∀ P : Prop, P`, encode the logical connectives in `Prop`, and compute
on numbers by recursion.

A [certificate](../Incomplete/Cert.lean#L49 "lean:Incomplete.Cert") records
an entire derivation tree, including the intermediate judgments of
definitional equality. To check a conversion, the checker can follow
the supplied derivation one rule at a time. The numbering is bijective.
[Every number decodes to a tree](../Incomplete/Encode.lean#L713 "lean:Incomplete.encCert_dec")
and [every tree survives encoding](../Incomplete/Encode.lean#L678 "lean:Incomplete.decCert_enc").
The checker still has to verify that the rules justify each judgment.

[Every well-formed environment](../Incomplete/Extend.lean#L211 "lean:Lean4Lean.VEnv.WF.checkable")
supplies finite tables `T` of constants, definitional equalities and
inductive blocks. With those tables, checking one certificate is
[primitive recursive](../Incomplete/CheckPR.lean#L211-L212 "lean:Incomplete.checkDecidable_of_tables"),
even for derivations using primitive projections. The search for a
certificate can run forever. A proposition has a proof
[exactly when some check returns zero](../Incomplete/Second.lean#L44-L45 "lean:Incomplete.chkNum_eq_zero").
The sentence [`Prov T P`](../Incomplete/Obj/Loeb.lean#L23 "lean:Incomplete.Prov")
expresses that existential claim inside the theory.

### Axioms of the checker

The distinction between constructive and classical proofs concerns
the theory being checked. Lean's own dependencies are a separate
question. The underlying equality judgments `Lean4Lean.VEnv.IsDefEq`
and [`BDefEq`](../Incomplete/Bounded.lean#L27 "lean:Incomplete.BDefEq"),
as well as the bijective encoders and decoders in
[Encode.lean](../Incomplete/Encode.lean), depend on no Lean axioms.
The checker [`Cert.check`](../Incomplete/Cert.lean#L122 "lean:Incomplete.Cert.check")
and its soundness and completeness proofs depend only on `propext` and
`Quot.sound`, without `Classical.choice`, and these bounds are enforced
at build time. To inspect them directly after building the library, run

```nu
'import Incomplete.Bounded
#print axioms Lean4Lean.VEnv.IsDefEq
#print axioms Incomplete.BDefEq
#print axioms Incomplete.Cert.check
#print axioms Incomplete.Cert.check_sound
#print axioms Incomplete.Cert.check_complete
#print axioms Incomplete.Cert.check_bsound
#print axioms Incomplete.Cert.check_bcomplete' | lake env lean --stdin
```

## Where consistency comes from

[Bounded provability](../Incomplete/Bounded.lean#L55 "lean:Incomplete.BProvable")
restricts the derivation to `Prop` and `Type` and omits primitive
projection rules. Proofs can still be arbitrarily long. The
[bounded checker](../Incomplete/Obj/BChecker.lean#L23 "lean:Incomplete.Obj.bchkT")
checks these restrictions on the same certificates. Every bounded
proof [is a full proof](../Incomplete/Bounded.lean#L74 "lean:Incomplete.BProvable.provable").
This implication goes the wrong way to deduce consistency of the full
theory from consistency of the fragment.

The [set model](../Incomplete/Model.lean) interprets `Prop` by two truth
values, `Type` by a universe of small sets, and `Nat` by the ordinary
natural numbers. [Soundness](../Incomplete/ModelSound.lean#L131-L133 "lean:Incomplete.BDefEq.sound")
gives [consistency](../Incomplete/ModelSound.lean#L239 "lean:Incomplete.bconsistent")
and [soundness for halting claims](../Incomplete/ModelSound.lean#L303 "lean:Incomplete.bhaltsSound")
for bounded `natEnv` without any hypothesis about its consistency.
Both hold also for bounded [`clEnv`](../Incomplete/ClEnv.lean#L22 "lean:Incomplete.clEnv"),
since two truth values suffice to interpret its additional axiom of
double-negation elimination.

## Gödel–Kleene and Rosser

A machine searches for a number `k` making a primitive recursive test
return zero. The theory [computes the test on numerals](../Incomplete/Adequacy.lean#L132-L133 "lean:Incomplete.PR.adequate"),
so a successful search gives a [proof of halting](../Incomplete/Sentences.lean#L86 "lean:Incomplete.halts_provable").
The sentence `notHalts f n` says that every candidate fails.
[`halts f n`](../Incomplete/Sentences.lean#L32 "lean:Incomplete.halts") is
its negation. In intuitionistic logic we distinguish this from the
positive existential [`haltsE`](../Incomplete/Obj/Loeb.lean#L51 "lean:Incomplete.Obj.haltsE").

Give a machine `d` the [code of a machine](../Incomplete/Main.lean#L26 "lean:Incomplete.PR.code")
`f`. Have `d` [search for a proof](../Incomplete/Second.lean#L63-L64 "lean:Incomplete.dg_halts_iff")
that `f` runs forever on its own code. Now give `d` its own code.
If the search succeeds, the proof it finds says the search never
succeeds, and the successful computation proves the opposite.

Thus in a consistent, well-formed extension of `natEnv`, this search
runs forever and the theory cannot prove that fact. To exclude a
spurious proof of halting, the [Gödel–Kleene argument](../Incomplete/Extend.lean#L221-L223 "lean:Incomplete.incomplete_of_wf")
uses halting soundness. For bounded `natEnv` the model supplies both
hypotheses, giving [independence unconditionally](../Incomplete/Unconditional.lean#L69-L71 "lean:Incomplete.incomplete_unconditional").

<!-- finding:rosser -->

For every consistent, well-formed extension of `natEnv`, there is a
machine that runs forever on its own code. The theory proves neither
that the machine runs forever nor the negation of that sentence.

<!-- /finding -->

[Rosser's machine](../Incomplete/Rosser.lean#L448-L450 "lean:Incomplete.incomplete_rosser")
gets both conclusions from consistency alone by changing the search.
It halts at `k` if `k` proves non-halting and no certificate up to and
including `k` proves halting.

- A proof of non-halting would win the race by consistency. The machine
  would halt, giving a proof of halting.
- A proof of halting at `q` would permanently block the search from
  `q` onward. The theory can prove this by induction and check each of
  the finitely many earlier candidates. Together these prove non-halting.

The [same argument](../Incomplete/Rosser.lean#L358-L364 "lean:Incomplete.rosser_of_pred")
works for any predicate with a primitive recursive certificate checker
that includes every theorem and never accepts both sides of a halting
question. Checking proofs of `A → P` gives
[Rosser under a consistent hypothesis](../Incomplete/Obj/RosserUnder.lean#L23-L27 "lean:Incomplete.rosser_under").
One can also [race arbitrary sentences](../Incomplete/Race.lean#L114-L119 "lean:Incomplete.race_spec").
When one search wins, the theory can prove that the reverse search
runs forever.

## Gödel's second theorem

<!-- finding:second_incompleteness -->

Every consistent, well-formed extension of `natEnv` admits checking
tables `T` whose consistency sentence `Con T` holds if and only if the
theory is consistent, and does not prove `Con T`.

<!-- /finding -->

The [challenge statement](../comparator/Challenge.lean#L10-L13 "lean:Headline.second_incompleteness")
and [solution](../comparator/Solution.lean#L9-L12 "lean:Headline.second_incompleteness")
verify this full-theory theorem with Comparator.

Return to the original diagonal sentence `G₀` about the search for its
own proof. A certificate `k` for `G₀` would itself witness halting.
The crucial step is to [prove inside the theory](../Incomplete/Obj/Second.lean#L175-L177 "lean:Incomplete.sigma_dg")
that a primitive recursive function turns **any** such `k` into a
certificate for `G₀ → ⊥`. Combining the two certificates would give
one for `⊥`. So the theory proves
[`Con T → G₀`](../Incomplete/Obj/Second.lean#L192-L193 "lean:Incomplete.con_imp_G0_provable").

Here `Con T` says the search for a proof of `⊥` never halts. For
[any tables describing the environment](../Incomplete/Obj/Second.lean#L208-L209 "lean:Incomplete.con_unprovable"),
a proof of `Con T` would yield the forbidden proof of `G₀`. The
[second incompleteness theorem](../Incomplete/Obj/Second.lean#L225-L228 "lean:Incomplete.second_incompleteness")
constructs the tables for any consistent, well-formed extension of
`natEnv`. The [external equivalence](../Incomplete/Second.lean#L57 "lean:Incomplete.con_true_iff")
holds even without assuming consistency. The search runs forever
exactly when the theory is consistent.

The theory itself proves [`Con T ↔ ¬Prov T ⊥`](../Incomplete/Obj/Loeb.lean#L373-L374 "lean:Incomplete.con_iff_not_prov").
So if assuming `Prov T ⊥` led to a contradiction, discharging that
hypothesis would prove consistency. For each numeral, direct evaluation
[rules it out](../Incomplete/Obj/Omega.lean#L37-L38 "lean:Incomplete.not_prf_false_lit")
as a proof of `⊥`. This recovers the opening example for the
[full judgment under a consistency assumption](../Incomplete/Obj/Omega.lean#L64-L68 "lean:Incomplete.omega_inconsistent_exists").
The formal proof uses [Löb's theorem](provability.md) at `⊥`.

Now we can see exactly what can go wrong with halting soundness.
In this consistent context, `Prov T ⊥` [implies that the search halts](../Incomplete/Obj/Loeb.lean#L378-L379 "lean:Incomplete.prov_imp_halts").
It searches for a proof of `⊥` in the original theory, which we assumed
consistent. So the context proves a false halting claim.
