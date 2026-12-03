State: RETURNED
Turn: worker
Candidate: nqnktsxmtxounrorvwpmxrzlltpksxxm / 71d695be4ac0d1032a96d5c1d69f31f673d7c823

# Constructive and bimodal provability review

## Objective and meaning

Review version 0.19.0 since the last recorded GitHub push,
`main@github` at `75c117619107`: constructive metatheorems for bounded
`natEnv`, the external and internalized Friedman translations, and the
comparison with bounded `clEnv`. The candidate adds 24 Lean modules and
updates the library imports, README, and version.

Verdict: returned. The checked theorem statements pass, but the advertised
modal hierarchy and axiom boundary exceed the evidence, and the supported
build regresses its accepted warning-free state.

## Accepted foundation

- Preserve the full/bounded distinction and the formal typing target in
  [README.md](README.md#scope).
- Preserve the DP/NEP, conservativity, internalized Markov, iterated lock,
  and bimodal witness statements already checked in this candidate.
- Preserve the checker axiom boundary documented in
  [README.md](README.md#build-and-audit).
- Preserve the warning-free build accepted in `67e8246bb82e`, whose parent
  review submission `fa7254474ec1` records the D7 repair and this requirement.
- Historical D1–D7 remain closed. This round opens D8–D10.

## Current drawers

### D8 — The headline theorem does not establish the advertised modal inclusion

Status: open

Priority: P1. In [ElimDNE.lean](Incomplete/Int/ElimDNE.lean), lines 642–655,
`strict_modal_separation` is advertised as
`iGL ⊊ PL(natEnv) ⊊ PL(clEnv)`. Its conclusion supplies two separating
letterless formulas. In its classical clause it still uses `brealN`, which
interprets every box using `bchkT natT`, rather than `bchkT clT`.
The proof at line 655 explicitly uses the constructive checker.

Neither this statement nor another definition in the candidate defines
the two `PL` classes or proves their containment with each theory's own
provability predicate. Extending the ambient theory proves monotonicity
for a fixed arithmetical sentence; it does not by itself justify changing
the checker inside every nested box. Thus the README's principal hierarchy
claim is not established by its cited theorem.

Required end state: define the intended modal validity classes, their
admissible valuations, and their realization checkers explicitly, and
establish the claimed containments as well as strictness. Distinguish
fixed-checker validity in two ambient theories from each theory's own
provability logic. If the advertised comparison fails, preserve a concrete
counterexample and report the precise obstacle for a decision on the claim.
Do not silently replace the advertised comparison with the weaker one.

Evidence for closure: Lean statements quantify over arbitrary modal
formulas for containment and expose the checker on both sides; the
README and theorem documentation refer to exactly those statements.

### D9 — The advertised choice-free proofs have classical dependencies

Status: open

Priority: P2. [Friedman.lean](Incomplete/Int/Friedman.lean), lines 7–9,
27–28, and 2563–2565, claims zero `Classical.choice`. The same claim is
repeated for the internalized results in
[ElimDNE.lean](Incomplete/Int/ElimDNE.lean),
[ElimDNEPrefix.lean](Incomplete/Int/ElimDNEPrefix.lean), and
[ElimDNEMain.lean](Incomplete/Int/ElimDNEMain.lean).

The candidate's axiom audit reports
`[propext, Classical.choice, Quot.sound]` for `friedman_closed`,
`friedman_main_obj`, all listed conservativity results, `bcon_iterated_lock`,
and `bmarkov_formalized`. A dependency probe found, for example:

- `friedman_closed → bdefeq_flevel → clEnv_const → natEnv_const → natEnv_tables → String.ofList_injective → … → Classical.choice`.
- `bcon_iterated_lock → iterBProv → BProv → ProvC → encExpr → … → Char.ordinal → … → Classical.choice`.

These inherited dependencies do not invalidate the internal constructive
theorems, but they contradict the stated ambient Lean axiom guarantee.
Document the actual boundary: syntactic translation and constructive
object-level output, with the transitive core dependencies exposed by the
audit. Replace the unqualified zero-choice assertions consistently and
record the dependency paths in the audit documentation.

Evidence for closure: the documentation's axiom claims agree with
`#print axioms` for the named external and internalized entry points.

### D10 — New proofs reintroduce 131 Lean warnings

Status: open
Refines: D7

Priority: P2. `nix develop -c lake build` succeeds but emits 131 warnings
from the new modules: `CertStruct` (38), `CertWeak` (23), `FriedmanTyOK`
(23), `Gluing` (26), and `SRec` (21). For example,
[CertStruct.lean](Incomplete/Int/CertStruct.lean) line 154 has an unused
`VExpr_lift_nr` simp argument; similar redundant simp arguments and unused
bindings account for the diagnostics. The build output now obscures new
diagnostics and violates the previously accepted warning-free build.

Remove the unused arguments and bindings while preserving the proofs and
enabled linters. Closure requires a successful supported Lean build with
no warnings, followed by the axiom audit and flake checks.

## Verification

Performed on the candidate:

- `nix develop -c lake build`: passed, 184 jobs, with the warnings above.
- `nix flake check`: passed.
- The full README `#print axioms` script, plus `friedman_closed` and
  `friedman_main_obj`, ran successfully with `lake env lean --trust=0`.
- An environment traversal audited all 6,346 `Incomplete` theorem
  declarations: no axiom outside `propext`, `Classical.choice`, and
  `Quot.sound`. The source scan found no proof holes or unsafe proof bypasses
  in the added modules.
- Inspected headline statements, modal realizations and finite models,
  gluing definitions and extraction, Friedman translation invariants, and
  the internalized derivability-to-conservativity path. These checks support
  the actual Lean statements; they do not establish D8's missing containment.

For the next review, run the README audit and include at least:

```lean
import Incomplete
open Incomplete
#print axioms Friedman.friedman_closed
#print axioms ElimDNE.friedman_main_obj
#print axioms bsigma_conservative_provC
#print axioms bprov_cl_imp_nat_provC
#print axioms bcon_iterated_lock
#print axioms bmarkov_formalized
```

Run the supported Lean build, the new D8 statements, the audit with
`--trust=0`, and `nix flake check`. Record exact results for each drawer.

## Worker handoff

Work from this `REVIEW.md` and perform the current round. Rewrite it as
`READY FOR REVIEW`, with `Turn: reviewer`, the finalized candidate's
`change / commit` identity, and evidence for every drawer. Follow the
repository's check and jj commit conventions, then commit the submission
before handing it back. Merely replying in chat is not a submission.
