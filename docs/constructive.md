# When changing the proof checker changes the logic

This guide compares constructive and classical provability logic for the
bounded fragments `natEnv` and `clEnv`: intuitionistic Gödel–Löb logic
(`iGL`), an Artin gluing model giving the disjunction and numerical
existence properties, external and internalized Friedman translations, an
internalized Kleene realizability compiler proving own-checker
incomparability (`PL_nat ∥ PL_cl`), and an exact classification of mixed
proof-checker stacks.

The classical theory proves every theorem of the constructive one, yet
each has a law about its own proofs that fails for the other. The
difference comes from changing both which proofs the theory accepts and
which proofs its internal checker recognizes.

## Recognizing a classical proof

Start with the natural numbers in [`natEnv`](../Incomplete/NatEnv.lean#L85 "lean:Incomplete.natEnv").
Add double-negation elimination to get [`clEnv`](../Incomplete/ClEnv.lean#L22 "lean:Incomplete.clEnv").
Both use the [bounded judgment](../Incomplete/Bounded.lean#L55 "lean:Incomplete.BProvable")
with sorts `Prop` and `Type` and no primitive projections. Write `⊥`
for falsehood. Both theories can talk about both kinds of proof.

- [`I P`](../Incomplete/Int/Modal.lean#L33 "lean:Incomplete.BProvN") says the constructive checker accepts some proof certificate for `P`.
- [`C P`](../Incomplete/BProvLogic.lean#L33 "lean:Incomplete.BProv") says the same about the classical checker.

The constructive theory proves [`I P → C P`](../Incomplete/Int/Bimodal.lean#L465 "lean:Incomplete.bprovN_imp_bprov").
The classical checker accepts the very same certificate. Try the reverse
direction on one instance of excluded middle,

**`L = I ⊥ ∨ ¬I ⊥`**.

Either the constructive theory proves a contradiction or it doesn’t.
The classical theory proves this disjunction. The constructive theory
can [verify a classical proof of `L` (`I(C L)`)](../Incomplete/Int/Bimodal.lean#L605-L607 "lean:Incomplete.bhole_lem_boxBot")
but cannot prove `L` itself; in fact, even the classical theory
[cannot prove `I L` or `I(I L)`](../Incomplete/Int/CheckerStack.lean#L152-L153 "lean:Incomplete.CheckerStack.separate"),
isolating the inner checker at matching depth.

Why does the disjunction cause trouble? An Artin gluing model pairs
syntactic terms with values in a [set model](incompleteness.md).

<!-- finding:gluing -->

An Artin gluing model gives the bounded constructive theory `natEnv`
the disjunction property and the numerical existence property, while
the internalized disjunction schema `I(A ∨ B) → I A ∨ I B` fails in
general.

<!-- /finding -->

Specifically, the gluing model gives the constructive theory two properties.

- If it proves a [closed disjunction](../Incomplete/Int/Gluing.lean#L3099-L3102 "lean:Incomplete.bdisj_property"),
  it proves at least one disjunct.
- If it proves that [a natural number exists](../Incomplete/Int/Gluing.lean#L3192-L3194 "lean:Incomplete.bex_property")
  with a given property, it proves the property of some particular numeral.

So a proof of `L` would give either a particular certificate for a
contradiction or a proof of the theory’s own consistency.
[Consistency rules out the first and Löb’s theorem rules out the second](../Incomplete/Int/Gluing.lean#L3204 "lean:Incomplete.bnot_lem").

## A law that disappears

Let `□` mean provability in the theory doing the reasoning. Consider

**`□(□⊥ ∨ ¬□⊥) → □□⊥`**.

With the constructive checker this says `I L → I(I ⊥)`. The constructive
theory [proves it](../Incomplete/Int/ElimDNE.lean#L1011-L1012 "lean:Incomplete.PL_nat_lem_imp_box2Bot").
With the classical checker the premise holds by excluded middle, but
[`C(C ⊥)` is unprovable](../Incomplete/BProvLogic.lean#L111-L114 "lean:Incomplete.bcon_iterated").
You can see [the failure](../Incomplete/Int/ElimDNE.lean#L997-L998 "lean:Incomplete.not_PL_cl_lem_imp_box2Bot")
at level two of the [classical truth table](provability.md).
In the other direction, `¬¬□⊥ → □⊥` is classical and
[fails constructively](../Incomplete/Int/Gluing.lean#L3225-L3226 "lean:Incomplete.bnot_dne_boxBot").
The two [provability logics are incomparable](../Incomplete/Int/ElimDNE.lean#L1022-L1023 "lean:Incomplete.own_checker_incomparability").
Neither witness needs a propositional variable.

It’s tempting to prove the constructive law by applying the disjunction
property inside the theory. That move [fails in general](../Incomplete/Int/Gluing.lean#L3290-L3293 "lean:Incomplete.bnot_internal_dp").
There are closed `A` and `B` for which the theory cannot prove
`I(A ∨ B) → (I A ∨ I B)`. We know what follows from having an actual
proof of a disjunction. Inside the implication we have only a hypothesis
that such a proof exists.

Instead, the theory reasons about the computation encoded by a proof
of `L`. An [internal Kleene realizability compiler](../Incomplete/Int/RealizeMain.lean#L1861-L1867 "lean:Incomplete.RealizeObj.ev_sound_obj")
yields a proof of a [more informative disjunction](../Incomplete/Int/EvalClose.lean#L30 "lean:Incomplete.EvalClose.LemEvalProp").
Either a particular program returns zero and `I ⊥` holds, or it returns
one and `¬I ⊥` holds. A trace returning one can itself be certified,
and determinism rules out zero. Together
with the proof of the disjunction this gives a proof of consistency.
[Löb’s theorem](../Incomplete/Int/EvalClose.lean#L294-L295 "lean:Incomplete.EvalClose.lemEval_provSym_imp_bprov")
turns that case back into `I ⊥`. The [closing argument](../Incomplete/Int/EvalClose.lean#L430-L431 "lean:Incomplete.EvalClose.blem_of_prov_lemEval")
combines the certificates to obtain `I(I ⊥)`.

## Two tests for any stack of checkers

Does `C(I P) → I(C P)` hold for every closed proposition `P` of the
constructive theory? Yes. Can we reverse the implication if we add
another checker on the right? Even `I(C P) → C(C(I P))` fails at `L`.

The [challenge statement](../comparator/Challenge.lean#L53-L58 "lean:Headline.stack_order")
and [solution](../comparator/Solution.lean#L58-L63 "lean:Headline.stack_order")
use two lists of booleans for nonempty stacks. Here is the full
[decision procedure](../Incomplete/Int/CheckerStack.lean#L158 "lean:Incomplete.CheckerStack.fits")
for implications `u(P) → v(P)` between stacks. A
[`stack`](../Incomplete/Int/CheckerStack.lean#L41 "lean:Incomplete.CheckerStack.stack")
lists checkers from the inside out, so `[.c, .i]` means `I(C P)`.

<!-- finding:stacks -->

For nonempty stacks, the implication holds uniformly exactly when
the right stack is at least as deep as the left and the innermost
checker stays the same or changes from `I` to `C`. The empty stack
is comparable only to itself.

<!-- /finding -->

The answer is the same [constructively](../Incomplete/Int/CheckerStack.lean#L312 "lean:Incomplete.CheckerStack.entails_iff")
and [classically](../Incomplete/Int/CheckerStack.lean#L316 "lean:Incomplete.CheckerStack.classical_entails_iff").

<!-- finding:collapse -->

At depth `d > 0` there are `2^d` ways to nest the two provability
operators. They fall into exactly two classes. Two stacks are provably
equivalent for every closed proposition of the constructive theory
if and only if they have the same innermost operator.

<!-- /finding -->

By the [classification](../Incomplete/Int/CheckerStack.lean#L329-L331 "lean:Incomplete.CheckerStack.equivalent_iff"),
once a checker has been applied, [every outer checker can be replaced by `I`](../Incomplete/Int/CheckerStack.lean#L104-L105 "lean:Incomplete.CheckerStack.normalize").
On `⊥` even the innermost checker [makes no difference](../Incomplete/Int/CheckerStack.lean#L109-L110 "lean:Incomplete.CheckerStack.normalize_false").
In particular the constructive theory proves
[`Cⁿ ⊥ ↔ Iⁿ ⊥` for every depth](../Incomplete/Int/ElimDNE.lean#L612 "lean:Incomplete.bcon_iterated_lock").

To establish the full constructive implication, it suffices to prove
[two instances classically](../Incomplete/Int/CheckerStack.lean#L321-L323 "lean:Incomplete.CheckerStack.two_tests").

1. **Classical consistency, `¬C ⊥`**, [tests the depth](../Incomplete/Int/CheckerStack.lean#L378-L379 "lean:Incomplete.CheckerStack.consistency_iff")
   and isolates the empty stack. The argument uses the
   [classical semantics of formulas without variables](provability.md).
2. **Excluded middle, `L`**, catches any change from an innermost
   `C` to an innermost `I`. Add as many outer checkers as you like.
   The left side remains provable constructively and the right side
   remains unprovable even classically.

[Neither test suffices alone](../Incomplete/Int/CheckerStack.lean#L403-L405 "lean:Incomplete.CheckerStack.tests_irredundant").
The consistency test lets `C P → I P` through. The excluded middle test
lets `C(C P) → C P` through.

Depth matters only because we asked for a proof of the implication.
Ask from outside whether a nonempty stack is a theorem and
[only its innermost checker matters](../Incomplete/Int/CheckerStack.lean#L131-L133 "lean:Incomplete.CheckerStack.provable_iff").
For example, `I P` and `I(I P)` always agree on theoremhood, yet
`I(I ⊥) → I ⊥` would violate Löb’s theorem.

## Why a second transfer always works

Write `T(P) = C P → I P`. A constructive proof of `T(P)` is
[exactly what it takes](../Incomplete/Int/CheckerStack.lean#L98-L99 "lean:Incomplete.CheckerStack.normalize_iff")
to replace **all** checkers on that sentence by `I`. We saw that
`T(L)` fails even classically. In fact it is constructively
[equivalent to `I(I ⊥)`](../Incomplete/Int/CheckerStack.lean#L423 "lean:Incomplete.CheckerStack.transfer_lemBot").

Yet the constructive theory proves [`T(T(P))` for every `P`](../Incomplete/Int/CheckerStack.lean#L437-L438 "lean:Incomplete.CheckerStack.transfer_sharp").
If the classical theory can prove that proofs of `P` transfer, then
the constructive theory can prove that they transfer too.

The key is the form of the sentence.

<!-- finding:friedman -->

Proof-erasing Friedman translation converts classical proofs of
checker claims into constructive ones both externally and inside
`natEnv`, yielding Σ₁-conservativity and the iterated equiconsistency
lock `Cⁿ ⊥ ↔ Iⁿ ⊥` at every depth.

<!-- /finding -->

[`ProvC S P`](../Incomplete/Obj/Loeb.lean#L29 "lean:Incomplete.ProvC")
says some certificate passes the primitive recursive test `S` on the
code of `P`. This is a Σ₁ sentence. A purely syntactic
[Friedman translation](../Incomplete/Int/Friedman.lean#L3248-L3249 "lean:Incomplete.bsigma_conservative_provC")
converts a classical proof of such a sentence into a constructive proof.
The [internal compiler](../Incomplete/Int/ElimDNEMain.lean#L1120-L1130 "lean:Incomplete.ElimDNE.friedman_main_obj")
lets the constructive theory [prove the transfer itself](../Incomplete/Int/ElimDNE.lean#L543-L544 "lean:Incomplete.bprov_cl_imp_nat_provC").
This explains why the outer checkers in a stack are interchangeable.

The translation also works for
[implications between checker sentences](../Incomplete/Int/CheckerTransfer.lean#L194-L196 "lean:Incomplete.bprov_cl_imp_nat_checker_imp").
Take the entire implication `A = ProvC S P → ProvC U Q` as the answer
proposition in Friedman’s translation. A certificate for the premise
[introduces its translation](../Incomplete/Int/CheckerTransfer.lean#L100-L101 "lean:Incomplete.ElimDNE.er_provC_intro").
Use the translated implication, then [extract the answer](../Incomplete/Int/ElimDNE.lean#L521-L523 "lean:Incomplete.er_provC_into")
from the translated conclusion, since the conclusion by itself implies
`A`. The two programs and quoted expressions may differ. Neither program
needs to be sound.

Taking `A = T(P)` gives double transfer. More generally, for any two
nonempty stacks, even on unrelated sentences, the two theories
[agree on whether the implication is provable](../Incomplete/Int/CheckerStack.lean#L369-L371 "lean:Incomplete.CheckerStack.imp_conservative").

## Where intuitionistic Gödel–Löb logic fits

<!-- finding:incomparability -->

With the constructive checker held fixed, `iGL ⊊ PL_nat ⊊ PL_cl_natBox`.
With each theory using its own checker, `PL_cl` coincides with `GL`
and the two provability logics are incomparable (`PL_nat ∥ PL_cl`),
witnessed by `□(□⊥ ∨ ¬□⊥) → □□⊥` and `¬¬□⊥ → □⊥`.

<!-- /finding -->

The [challenge statement](../comparator/Challenge.lean#L33-L47 "lean:Headline.own_checker_incomparability")
and [solution](../comparator/Solution.lean#L26-L40 "lean:Headline.own_checker_incomparability")
verify own-checker incomparability with Comparator.

The modal language here has explicit conjunction and disjunction.
A formula belongs to a theory’s provability logic if the theory proves
every instance obtained by substituting closed propositions for the
variables and interpreting the box with the specified checker.

Keep the constructive checker and the constructive substitutions fixed.
Changing just the theory proving the instances gives the
[strict inclusions](../Incomplete/Int/ElimDNE.lean#L936-L938 "lean:Incomplete.strict_fixed_checker_hierarchy")

**`iGL ⊊ PL_nat ⊊ PL_cl_natBox`**.

The witnesses are two versions of Markov’s principle. From a constructive
proof of `¬¬I P` one can [obtain a proof of `I P`](../Incomplete/Int/Friedman.lean#L3304-L3305 "lean:Incomplete.bmarkov_rule_provC").
The constructive theory can even [formalize this rule](../Incomplete/Int/ElimDNE.lean#L647-L648 "lean:Incomplete.bmarkov_formalized")
as `I(¬¬I P) → I(I P)`. A [finite Heyting modal algebra](../Incomplete/Modal/Int.lean#L231 "lean:Incomplete.IModal.not_iGL_markov_boxBot")
refutes the corresponding formula in iGL at `P = ⊥`. Remove the outer
boxes and `¬¬I ⊥ → I ⊥` [separates the two theories](../Incomplete/Int/ElimDNE.lean#L1032-L1036 "lean:Incomplete.strict_modal_separation").

Switch to the classical checker and classical substitutions as well,
and [`PL_cl` is exactly GL](../Incomplete/Int/ElimDNE.lean#L909 "lean:Incomplete.PL_cl_iff_GL")
under the classical translation of the connectives. The single formula
[`□(□⊥ ∨ ¬□⊥)`](../Incomplete/Int/ElimDNE.lean#L956 "lean:Incomplete.not_PL_cl_subset_PL_cl_natBox")
already distinguishes the two checkers in the classical theory.

What about putting an extra box around the conclusion of the
disjunction property? This gives Leivant’s principle,
`□(p ∨ q) → □(□p ∨ □q)`.

<!-- finding:leivant -->

*Does Leivant’s principle `□(p ∨ q) → □(□p ∨ □q)` belong to `PL_nat`?*
Finite countermodels refute it in both `iGL` and `GL`, leaving its
status in the constructive fragment open.

<!-- /finding -->

The finite countermodels for
[iGL](../Incomplete/Modal/Int.lean#L284 "lean:Incomplete.IModal.not_iGL_leivant")
and [GL](../Incomplete/Int/ElimDNE.lean#L990-L991 "lean:Incomplete.not_PL_cl_leivant")
rule it out in both neighboring logics.

The [soundness of iGL](../Incomplete/Int/Modal.lean#L177-L179 "lean:Incomplete.IModal.iGL_bsound")
also [extends beyond the bounded fragment](../Incomplete/Int/Modal.lean#L183-L186 "lean:Incomplete.IModal.iGL_sound")
to any well-formed extension of `natEnv` with matching checking tables.
The separations above concern the bounded pair.
