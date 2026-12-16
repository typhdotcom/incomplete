# Löb, Solovay and the logic of provability

This guide covers Löb's theorem, the Hilbert–Bernays–Löb derivability
conditions, Solovay's arithmetical completeness theorem for Gödel–Löb
logic (`GL`), the de Jongh–Sambin fixed point theorem, and a finite
decision and truth test for letterless modal formulas. Each result holds
both for full well-formed extensions of `natEnv` (under explicit
hypotheses) and unconditionally in the bounded classical fragment `clEnv`.

<!-- finding:levels -->

For sentences built from falsehood, implication and “has a proof,”
truth and provability in the bounded classical theory admit a finite
test. Evaluate the sentence at each level from zero to its nesting
depth. The last value gives its truth. It is provable exactly when
every value is true.

<!-- /finding -->

## Read the row

Write `□A` for “there is a proof of `A`” and `⊥` for falsehood. At
each [level](../Incomplete/Modal/Letterless.lean#L37 "lean:Incomplete.Modal.lvl"),
evaluate implication as usual. A box is true if its contents are true
at **every lower level**. At level zero every box is true, even `□⊥`.

| Sentence   | 0   | 1   | 2   |
| ---------- | --- | --- | --- |
| `⊥`        | F   | F   | F   |
| `□⊥`       | T   | F   | F   |
| `□□⊥`      | T   | T   | F   |
| `□□⊥ → □⊥` | T   | F   | T   |

The last sentence says that if the theory proves it has a proof of
falsehood, then it has a proof of falsehood. The sentence is true and
unprovable. Level one is the only obstruction.

More generally, [`□ⁿ⊥` holds exactly below level `n`](../Incomplete/Modal/Letterless.lean#L284 "lean:Incomplete.Modal.lvl_boxBot").
So `□ⁿ⁺¹⊥ → □ⁿ⊥` fails exactly at level `n`. Lean proves the
[whole family true and unprovable](../Incomplete/BProvLogic.lean#L111-L114 "lean:Incomplete.bcon_iterated").
At `n = 0` we get `□⊥ → ⊥`, the theory's own consistency statement.

Here's a consequence you can check by hand. **Every pattern of
`d + 1` entries occurs at depth at most `d`.** For each unwanted
entry `n < d`, take the implication above. To turn off the last
entry, take `□ᵈ⊥`. Conjoin the chosen formulas, using `⊥ → ⊥` for
an empty conjunction. So no level can be dropped from the test.

The precise setting is [`clEnv`](../Incomplete/ClEnv.lean#L22 "lean:Incomplete.clEnv"),
the natural numbers with double-negation elimination. Its
[bounded derivations](../Incomplete/Bounded.lean#L27 "lean:Incomplete.BDefEq")
use `Prop` and `Type` and omit primitive projection rules. There is
no bound on proof length. For a formula without propositional variables,
called a *letterless* formula, Lean proves both readings of its row.

- To test [truth](../Incomplete/BProvLogic.lean#L95 "lean:Incomplete.btr_iff_lim"),
  read `□A` externally as “the fragment proves the translation of `A`.”
  The value [stabilizes](../Incomplete/Modal/Letterless.lean#L84 "lean:Incomplete.Modal.lvl_eq_lim")
  at the maximum number of nested boxes.
- To test [provability](../Incomplete/BProvLogic.lean#L84-L85 "lean:Incomplete.bprovable_iff_dec"),
  translate each box into the [internal sentence](../Incomplete/BProvLogic.lean#L33 "lean:Incomplete.BProv")
  asserting that some certificate passes the fragment's proof checker.
  [`Modal.dec`](../Incomplete/Modal/Letterless.lean#L88 "lean:Incomplete.Modal.dec")
  tests every entry through that same depth, inclusive.

## Why a table can decide a question about proofs

<!-- finding:solovay_gl -->

A modal formula is a theorem of Gödel–Löb logic `GL` if and only if
the bounded classical fragment `clEnv` proves every realization of it
with `□` interpreted by its bounded proof checker. The same
equivalence holds for full well-formed extensions of `natEnv` that
prove double-negation elimination and are sound for halting claims.

<!-- /finding -->

The [challenge statement](../comparator/Challenge.lean#L18-L20 "lean:Headline.solovay_gl")
and [solution](../comparator/Solution.lean#L15-L17 "lean:Headline.solovay_gl")
verify Solovay's arithmetical completeness for the bounded classical
fragment with Comparator.

Allow variables now. A *realization* replaces each variable by a
closed proposition of the theory and interprets each box using that
theory's checker. For any modal formula `A`, three conditions coincide.

1. The classical fragment proves [every realization](../Incomplete/BProvLogic.lean#L62-L64 "lean:Incomplete.GL_iff_bprovable")
   of `A`.
2. The Gödel–Löb logic [GL](../Incomplete/Modal/Basic.lean#L39 "lean:Incomplete.Modal.Deriv")
   proves `A`.
3. `A` holds at every world of every
   [finite transitive irreflexive Kripke model](../Incomplete/Modal/Complete.lean#L270 "lean:Incomplete.Modal.GL_iff").

In a Kripke model, `□B` holds at a world when `B` holds at every world
it sees. A world's height is the length of the longest chain starting
there. It sees worlds of every smaller height and no others. Without
variables, [height determines the answer](../Incomplete/Modal/Letterless.lean#L198-L199 "lean:Incomplete.Modal.FinModel.forces_iff_lvl").
Finite chains realize every height. This gives the
[level test for GL](../Incomplete/Modal/Letterless.lean#L255 "lean:Incomplete.Modal.GL_iff_lvl").
And with no variables to replace, “every realization” is just one
sentence.

The same [equivalence with GL](../Incomplete/Obj/Solovay.lean#L338-L341 "lean:Incomplete.GL_iff_provable")
holds for full typing in any well-formed extension of
[`natEnv`](../Incomplete/NatEnv.lean#L85 "lean:Incomplete.natEnv") with
[matching checker tables](../Incomplete/CertNat.lean#L89 "lean:Incomplete.TablesFor"),
provided it proves double-negation elimination and is
[sound for halting claims](../Incomplete/Main.lean#L33 "lean:Incomplete.HaltsSound").
Under those hypotheses the [truth](../Incomplete/Obj/Letterless.lean#L101-L103 "lean:Incomplete.tr_iff_lim")
and [provability](../Incomplete/Obj/Letterless.lean#L94-L97 "lean:Incomplete.provable_iff_dec")
tests carry over. For the bounded classical fragment the
[set model supplies halting soundness](../Incomplete/ClEnv.lean#L93 "lean:Incomplete.clEnv_bhaltsSound")
outright.

## From the checker to Löb's theorem

<!-- finding:loeb -->

For every well-formed extension of `natEnv` with matching checker
tables, if the theory proves `□P → P` then it proves `P`, and it
proves the internalized schema `□(□P → P) → □P` without assuming
consistency, halting soundness, or classical logic.

<!-- /finding -->

Both the [full](../Incomplete/Obj/Checker.lean#L92 "lean:Incomplete.Obj.IsChecker.full")
and [bounded](../Incomplete/Obj/BChecker.lean#L105-L106 "lean:Incomplete.Obj.IsChecker.bounded")
checkers support the same [operations on certificates](../Incomplete/Obj/Checker.lean#L37 "lean:Incomplete.Obj.IsChecker").
For the full theory, write `□P` for [`Prov T P`](../Incomplete/Obj/Loeb.lean#L23 "lean:Incomplete.Prov"),
where `T` gives the checker's tables.

What would it take for a theory to prove `□P → P`? By
[Löb's theorem](../Incomplete/Obj/Loeb.lean#L398-L400 "lean:Incomplete.loeb"),
it would have to prove `P` itself. This works for the full theory
above even without classical logic, consistency or halting soundness.
At `P = ⊥` it gives [second incompleteness](incompleteness.md)
as soon as we assume consistency.
With halting soundness alone the full theory also leaves
[`□ⁿ⁺¹⊥ → □ⁿ⊥` unprovable](../Incomplete/Obj/Letterless.lean#L136-L138 "lean:Incomplete.boxBot_succ_imp_unprovable")
for every `n`.

The proof builds a [machine](../Incomplete/Obj/Loeb.lean#L99 "lean:Incomplete.Obj.loebM")
whose run on its own code searches for a certificate of `H → P`,
where `H` says that this very search succeeds. Inside the theory,
assume a witness to `H`. It supplies a proof of `H → P`, and the
theory can certify the successful check to get a proof of `H`.
Combining them gives `□P`. By the assumed reflection principle
`□P → P`, we get `P`. Discharging the assumption gives a proof of
`H → P`. Its certificate witnesses `H`, so we can apply the implication
and conclude `P`.

Three operations on proofs give the Hilbert–Bernays–Löb derivability
conditions. From a proof of `P` obtain [a proof of `□P`](../Incomplete/Obj/Loeb.lean#L329-L330 "lean:Incomplete.prov_of_provable").
Inside the theory, [combine certificates](../Incomplete/Obj/Derivability.lean#L144-L146 "lean:Incomplete.prov_mp_provable")
to prove `□(P → Q) → □P → □Q`, and
[certify a successful check](../Incomplete/Obj/Derivability.lean#L157-L159 "lean:Incomplete.prov_prov_provable")
to prove `□P → □□P`. These let us
[internalize Löb](../Incomplete/Obj/Derivability.lean#L168-L171 "lean:Incomplete.loeb_formalized")
as `□(□P → P) → □P`, the characteristic axiom of GL.

For example, suppose the theory proves `A ↔ □B` and `B ↔ □A`.
From `□A` obtain `□□A`, then `□B` by boxing `□A → B`, then `A`.
Löb gives `A` outright and `B` follows. This is
[FairBot](../Incomplete/Obj/GL.lean#L207-L210 "lean:Incomplete.fairbot").

These arguments already give [soundness of iGL](../Incomplete/Obj/GL.lean#L198-L200 "lean:Incomplete.iGL_sound")
in the language of `⊥`, `→` and `□`. Adding double-negation elimination
gives [GL soundness](../Incomplete/Obj/GL.lean#L188-L191 "lean:Incomplete.GL_sound").
Even without variables the difference matters. `¬¬□⊥ → □⊥` passes
every level, yet [iGL misses it](../Incomplete/Modal/Letterless.lean#L336-L337 "lean:Incomplete.Modal.not_iGL_dne_box")
and the bounded [constructive theory](constructive.md)
[cannot prove it for its own checker](../Incomplete/Int/Gluing.lean#L3225-L3226 "lean:Incomplete.bnot_dne_boxBot").

## How a countermodel becomes a sentence

For the reverse implication, suppose GL fails to prove `A`. Take a
[finite model](../Incomplete/Modal/Complete.lean#L205-L207 "lean:Incomplete.Modal.GL_complete")
where `A` fails at the root. Add a new starting world that sees all
the original worlds. [Solovay's machine](../Incomplete/Obj/SolovayCode.lean#L182 "lean:Incomplete.Obj.hM")
starts there. For each world `b`, let [`S(b)`](../Incomplete/Obj/SolovayStep.lean#L158 "lean:Incomplete.Obj.Ss")
say that the walk reaches `b` and never leaves.

At each step the machine tries a candidate certificate against
`¬S(b)` for the worlds `b` it can see. It moves to the first world
whose refutation checks, or stays put. Every certificate gets tried
arbitrarily late. The machine [uses its own code](../Incomplete/Obj/SolovayStep.lean#L424-L425 "lean:Incomplete.Obj.hM_test")
to make the sentences describe this very walk.

Why move **toward** a world the theory refutes? It lets the theory
prove two implications about its own checker.

- If `a` sees `b`, [`S(a) → ¬□¬S(b)`](../Incomplete/Obj/SolovayLemmas.lean#L180-L182 "lean:Incomplete.Obj.Ss_not_prov").
  A certificate ruling out `b` would force another move.
- At an original world `a`, [`S(a) → □(⋁ S(b))`](../Incomplete/Obj/SolovayLemmas.lean#L351-L353 "lean:Incomplete.Obj.Ss_prov"),
  where `b` ranges over worlds visible from `a`. Reaching `a` can
  itself be certified, so there is a proof that the walk settles at
  `a` or farther on. But entering `a` also supplied a certificate of
  `¬S(a)`, leaving only the worlds beyond it inside the box.

Realize each variable by the disjunction of the sentences for the
original worlds where it holds. The [truth lemma](../Incomplete/Obj/Solovay.lean#L155-L157 "lean:Incomplete.Obj.truth")
says that under each original world's sentence, the theory proves or
refutes the translation of *every* formula according to that world.
The [Solovay atlas](../Incomplete/Obj/Atlas.lean#L24-L38 "lean:Incomplete.solovay_atlas")
packages this for any nonempty finite model in the full classical
theory. The cases, including the extra starting world, are mutually
exclusive and exhaustive. Under halting soundness none is refutable.

If the theory proved the translation of `A`, it would refute the
original root's sentence and hence the starting world's sentence.
Here [halting soundness enters](../Incomplete/Obj/Solovay.lean#L251-L254 "lean:Incomplete.Obj.no_refuted").
For a world actually reached, a refutation proves that a search for
the step leaving it halts. So the walk really leaves, entering another
refuted world. That would force an infinite climb in a finite strict
order. This gives an [unprovable realization](../Incomplete/Obj/Solovay.lean#L276-L281 "lean:Incomplete.Obj.arith_complete_of_model").

## Solving equations about one's own proof

<!-- finding:fixed_points -->

Every modal fixed-point equation (or finite system) in which each
unknown occurs only inside boxes has an explicit box-free solution in
`GL`, and any closed proposition that provably satisfies the realized
equation is provably equivalent to that solution.

<!-- /finding -->

What if two different constructions each give a sentence `S` that
provably says “I have no proof”? In the classical full theory above,
even without halting soundness, both are
[provably equivalent to consistency](../Incomplete/Obj/FixedPoint.lean#L131-L134 "lean:Incomplete.godel_iff_con").

The general principle is the de Jongh–Sambin fixed point theorem.
In `p ↔ A(p)`, suppose every occurrence of `p` on the right lies
inside a box. At each world the equation reads `p` only at smaller
heights, so its value is forced recursively. The
[construction](../Incomplete/Modal/FixedPoint.lean#L88 "lean:Incomplete.Modal.fixedPoint")
produces a single formula `H` free of `p` that
[solves the equation](../Incomplete/Modal/FixedPoint.lean#L365 "lean:Incomplete.Modal.isFixedPoint_fixedPoint")
in GL. [Uniqueness](../Incomplete/Modal/FixedPoint.lean#L392-L393 "lean:Incomplete.Modal.IsFixedPoint.unique")
requires the equation to hold here and at all visible worlds.
For a provable equation, necessitation supplies the boxed premise.
Thus any closed proposition that provably solves the equation is
[provably equivalent to the realization of `H`](../Incomplete/Obj/FixedPoint.lean#L88-L94 "lean:Incomplete.fixedPoint_arith").
For `p ↔ ¬□p`, [`¬□⊥` is a solution](../Incomplete/Modal/FixedPoint.lean#L698 "lean:Incomplete.Modal.isFixedPoint_godel").

For a finite system, require every unknown to occur only under boxes
in every right-hand side. [Solve one equation](../Incomplete/Modal/FixedPoint.lean#L449 "lean:Incomplete.Modal.solve"),
substitute into the others, then substitute back. The resulting
[simultaneous solution](../Incomplete/Modal/FixedPoint.lean#L582-L583 "lean:Incomplete.Modal.IsSolution.solve")
[works under realization](../Incomplete/Obj/FixedPoint.lean#L145-L149 "lean:Incomplete.solution_arith_exists")
and [agrees with every provable solution](../Incomplete/Obj/FixedPoint.lean#L166-L172 "lean:Incomplete.solution_arith")
for the same parameters.
