# incomplete

Lean 4 formalizations of incompleteness, provability logic, Kolmogorov
complexity, and constructive/bimodal provability logic for Lean's formal
type theory, defined directly against the declarative typing judgment
(`VEnv.HasType` / `VEnv.IsDefEq`) of
[lean4lean](https://github.com/digama0/lean4lean) (extended with concrete
inductive declarations and primitive projections in the
[pinned fork](lakefile.toml)). The results concern this declarative
specification of Lean's type theory, not Lean's C++ kernel or lean4lean's
executable kernel replica.

## Headline results

- **Incompleteness and certificate checking** ([guide](docs/incompleteness.md))\
  Gödel–Kleene first incompleteness
  ([`incomplete_of_wf`](Incomplete/Extend.lean#L221-L223),
  [`incomplete_unconditional`](Incomplete/Unconditional.lean#L69-L71)),
  [Rosser's theorem](Incomplete/Rosser.lean#L448-L450 "lean:Incomplete.incomplete_rosser"),
  [Gödel's second incompleteness theorem](Incomplete/Obj/Second.lean#L225-L228 "lean:Incomplete.second_incompleteness")
  ([comparator challenge](comparator/Challenge.lean#L10-L13 "lean:Headline.second_incompleteness")),
  and consistent ω-inconsistency in the context assuming a proof of
  falsehood ([`omega_inconsistent_exists`](Incomplete/Obj/Omega.lean#L64-L68),
  [`bomega_inconsistent`](Incomplete/Int/Omega.lean#L19-L24)).
- **Classical provability logic (GL)** ([guide](docs/provability.md))\
  [Löb's theorem](Incomplete/Obj/Loeb.lean#L398-L400 "lean:Incomplete.loeb"),
  Hilbert–Bernays–Löb derivability conditions (D1–D3) and formalized Löb
  ([`loeb_formalized`](Incomplete/Obj/Derivability.lean#L168-L171)), FairBot,
  finite Kripke completeness and **Solovay's arithmetical completeness
  theorem** for GL
  ([`GL_iff_provable`](Incomplete/Obj/Solovay.lean#L338-L341),
  [`GL_iff_bprovable`](Incomplete/BProvLogic.lean#L62-L64);
  [comparator challenge](comparator/Challenge.lean#L18-L20 "lean:Headline.solovay_gl")),
  the de Jongh–Sambin fixed point theorem
  ([`fixedPoint_arith`](Incomplete/Obj/FixedPoint.lean#L88-L94),
  [`solution_arith`](Incomplete/Obj/FixedPoint.lean#L166-L172)),
  and a finite level test for truth and provability of letterless modal
  sentences ([`btr_iff_lim`](Incomplete/BProvLogic.lean#L95),
  [`bcon_iterated`](Incomplete/BProvLogic.lean#L111-L114)).
- **Chaitin's incompleteness and Kolmogorov complexity** ([guide](docs/complexity.md))\
  A universal primitive-recursive search machine with an invariance bound
  ([`univM_optimal`](Incomplete/UnivPR.lean#L483-L484)) for Kolmogorov complexity
  [`K`](Incomplete/UnivPR.lean#L238), yielding Chaitin's incompleteness theorem
  for full extensions ([`chaitin`](Incomplete/Chaitin.lean#L167-L169),
  [`chaitin_independent`](Incomplete/Chaitin.lean#L183-L186)) and unconditional
  cofinite independence in bounded `clEnv`
  ([`chaitin_cofinite`](Incomplete/Chaitin.lean#L206-L209);
  [comparator challenge](comparator/Challenge.lean#L25-L28 "lean:Headline.complexity")).
- **Constructive and bimodal provability logic** ([guide](docs/constructive.md))\
  For the constructive fragment [`natEnv`](Incomplete/NatEnv.lean#L85) and its
  classical extension [`clEnv`](Incomplete/ClEnv.lean#L22) (`natEnv` plus
  double-negation elimination): intuitionistic `iGL` soundness
  ([`IModal.iGL_sound`](Incomplete/Int/Modal.lean#L183-L186)) and finite Heyting
  countermodels; an Artin gluing model proving the disjunction and
  numerical existence properties
  ([`bdisj_property`](Incomplete/Int/Gluing.lean#L3099-L3102),
  [`bex_property`](Incomplete/Int/Gluing.lean#L3192-L3194)) and refuting internal DP;
  external and internalized proof-erasing Friedman translations giving
  Σ₁-conservativity, formalized Markov, and the iterated equiconsistency
  lock `Cⁿ⊥ ↔ Iⁿ⊥` ([`bcon_iterated_lock`](Incomplete/Int/ElimDNE.lean#L612));
  an internalized Kleene realizability compiler proving
  `I(I⊥ ∨ ¬I⊥) → I(I⊥)` ([`PL_nat_lem_imp_box2Bot`](Incomplete/Int/ElimDNE.lean#L1011-L1012)),
  yielding `iGL ⊊ PL_nat ⊊ PL_cl_natBox`
  ([`strict_fixed_checker_hierarchy`](Incomplete/Int/ElimDNE.lean#L936-L938)),
  `PL_cl ↔ GL` ([`PL_cl_iff_GL`](Incomplete/Int/ElimDNE.lean#L909)), and
  own-checker incomparability `PL_nat ∥ PL_cl`
  ([`own_checker_incomparability`](Incomplete/Int/ElimDNE.lean#L1022-L1023);
  [comparator challenge](comparator/Challenge.lean#L33-L47 "lean:Headline.own_checker_incomparability")); and
  the exact order and two-class collapse of mixed checker stacks
  ([`CheckerStack.equivalent_iff`](Incomplete/Int/CheckerStack.lean#L329-L331);
  [comparator challenge](comparator/Challenge.lean#L53-L58 "lean:Headline.stack_order")).

## Scope: full typing vs. bounded fragment

The library works across two distinct provability regimes:

1. **Full typing ([`Provable`](Incomplete/Sentences.lean#L38))**: applies to
   any well-formed environment (`env.WF`) extending `natEnv`—arbitrary
   axioms, definitions, mutual blocks, quotients, inductive families, and
   structures with primitive projections. Hypotheses are explicit:
   - **None** (beyond `env.WF`, `natEnv ≤ env`, and checker tables):
     Löb's theorem, D1–D3, FairBot, `iGL` soundness, and (with
     `Provable env dneS`) GL soundness and de Jongh–Sambin uniqueness.
   - **`Consistent env`**: Rosser's theorem, Gödel's second
     incompleteness theorem, consistent ω-inconsistency, and Chaitin
     unprovability.
   - **`HaltsSound env`** (+ `Provable env dneS` for modal results):
     Gödel–Kleene and Chaitin irrefutability, Solovay arithmetical
     completeness for GL, and letterless provability/truth tests.
2. **Unconditional bounded fragment ([`BProvable`](Incomplete/Bounded.lean#L55))**:
   restricts derivations to sorts `Prop` and `Type` (`u ≤ 1`) without
   primitive projections, with no bound on proof length. A ZF set model
   ([ModelSound.lean](Incomplete/ModelSound.lean)) proves consistency
   ([`bconsistent`](Incomplete/ModelSound.lean#L239 "lean:Incomplete.bconsistent")) and halting soundness
   ([`bhaltsSound`](Incomplete/ModelSound.lean#L303 "lean:Incomplete.bhaltsSound")) outright for both
   `natEnv` and `clEnv`, making all bounded incompleteness, GL/letterless,
   Chaitin, and constructive/bimodal theorems unconditional.

## Design and layout

Four design choices keep the formalization compact despite targeting
dependent type theory:

- **`Nat` is the sole inductive type.** Connectives, quantifiers, and
  Leibniz equality are impredicatively encoded in `Prop`, with `0 ≠ succ n`
  via large elimination into `Prop`; base arithmetic (`natEnv`) is a single
  inductive declaration added to the empty environment.
- **Kleene normal form via primitive recursion.** Machines are total
  primitive-recursive terms ([`PR`](Incomplete/PR.lean#L18)) with one outer
  `∃ k` search; the object theory evaluates `PR` terms on numerals purely
  by β/ι-conversion ([`PR.adequate`](Incomplete/Adequacy.lean#L132-L133)).
- **Bijective Gödel numbering.** Names, levels, expressions, judgments,
  and 16-rule derivation trees ([`Cert`](Incomplete/Cert.lean#L49)) map
  bijectively to `Nat` ([`decCert_enc`](Incomplete/Encode.lean#L678),
  [`encCert_dec`](Incomplete/Encode.lean#L713)), so every natural number is a
  valid syntactic object.
- **Shared object-level proof theory.** Internal proofs in
  [Incomplete/Obj/](Incomplete/Obj) are parameterized over abstract typing
  ([`ObjEnv`](Incomplete/Obj/Typing.lean#L46)) and checker
  ([`IsChecker`](Incomplete/Obj/Checker.lean#L37)) interfaces, instantiated
  once for full `VEnv` typing and once for bounded `BDefEq`.

Directory map:

- `Incomplete/` — environment setup (`NatEnv`, `ClEnv`, `Extend`),
  bijective encodings & primitive-recursive certificate checker (`Cert`,
  `Encode`, `CheckPR`, `Bounded`), ZF set model (`Model`, `ModelSound`),
  incompleteness & Chaitin (`Rosser`, `Second`, `UnivPR`, `Chaitin`,
  `BProvLogic`, `Unconditional`).
- `Incomplete/Obj/` — object-level natural deduction, Σ₁-completeness,
  Löb, D1–D3, second incompleteness, ω-inconsistency, Solovay walk and
  atlas, de Jongh–Sambin fixed points.
- `Incomplete/Modal/` — propositional GL, Kripke and finite completeness,
  fixed points, letterless decision procedure, intuitionistic `iGL` and
  finite Heyting modal algebras.
- `Incomplete/Int/` — constructive `BProvN`, Artin gluing, external and
  internalized Friedman translations, internalized Kleene realizability
  compiler, bimodal separation, and mixed checker stacks.

## Build, axioms, and verification

The codebase uses Lean `v4.37.0-rc1` ([lean-toolchain](lean-toolchain))
with no `sorry`, `native_decide`, or custom axioms. Build the library and
the [comparator challenge](comparator/Challenge.lean) /
[solution](comparator/Solution.lean) modules and run the
[headline axiom audit](comparator/axiom-audit.lean):

```nu
lake build Incomplete Headlines
lake env lean comparator/axiom-audit.lean
```

Two distinct axiom boundaries are checked:

- **Choice-free core (build-time guarded):** `Lean4Lean.VEnv.IsDefEq`,
  `BDefEq`, and the bijective encoders/decoders in
  [Encode.lean](Incomplete/Encode.lean) use no Lean axioms. The checker
  [`Cert.check`](Incomplete/Cert.lean#L122) and its soundness/completeness
  theorems depend only on `propext` and `Quot.sound` (no
  `Classical.choice`), and the core Friedman translation theorems in
  [Friedman.lean](Incomplete/Int/Friedman.lean) are guarded against
  direct `Classical.*` references at build time.
- **Comparator headlines:** on x86-64 Linux,
  [Comparator](comparator/config.json) independently checks that the five
  `Headline.*` statements in `Challenge.lean` and `Solution.lean` match
  and are accepted by Lean and nanoda under `propext`, `Classical.choice`,
  and `Quot.sound` (the `sorry` placeholders live only in `Challenge.lean`,
  which imports the project modules defining the theories, checker, modal
  formulas, and complexity; every challenged proof lives outside those
  imports):

```nu
nix develop -c math-verify
```

[Formalization metadata](comparator/formalization.yaml) · [Apache License 2.0](LICENSE)
