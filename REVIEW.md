State: RETURNED
Turn: worker
Candidate: umlnnxuypuvymvysoxqmynutwvxuwron / 542b036bf655df4107a1e2ea3f3df65849727899

# Constructive checker review

## Objective and meaning

Review changes after the accepted review `2f90c464684c`: decide projection
conditions without classical choice, remove avoidable classical reasoning
from the proof-checker pipeline, and update the lean4lean dependency while
preserving the published incompleteness results. The candidate is version
`0.12.4`, including the three implementation commits after the removal of
the previous review files.

## Accepted foundation

- Preserve the formal statements and full/bounded distinction documented in
  [README.md](README.md#scope). The target remains lean4lean's formal typing
  judgment; full-theory consistency is a hypothesis.
- Preserve the axiom reduction documented in
  [README.md](README.md#build-and-audit). `Cert.check`, `Cert.check_sound`,
  and `Cert.check_complete` depend only on `propext` and `Quot.sound`.
  `incomplete_of_wf` and `incomplete_rosser` reach `Classical.choice` only
  through the documented lean4lean and core dependencies.
- Preserve the warning-free supported build established by the D3 repair
  and accepted before `2f90c464684c`. Do not disable diagnostic reporting to
  close a warning regression.
- D1–D6 remain closed. D7 owns the new regression of D3; the previous review
  remains available in version history.

## Verdict

Returned for D7. The mathematical changes and the new README axiom claims
pass inspection and the axiom audit. The supported build introduces four
warnings from one ineffective simp exclusion. No other correction was
identified in this round.

## Current drawers

### D7 — Ineffective simp exclusion regresses the warning-free build

Status: open
Refines: D3

`Incomplete/Rules3.lean:133` adds `-beq_self_eq_true` to the final `simp` in
`eqvF_eq`. On the pinned Lean `v4.34.1`, that theorem does not have the
`[simp]` attribute. Each of the four branches emits:

```text
`beq_self_eq_true` does not have the `[simp]` attribute
```

The normal library build replays all four warnings; direct elaboration of
the file reproduces them. This reverses the accepted build-quality repair.
Remove the ineffective exclusion while retaining the constructive proof and
the effective exclusion of `BEq.rfl`. Keep the change confined to this
diagnostic and any proof adjustment necessary to preserve the axiom audit.

Closure evidence: direct elaboration of `Incomplete/Rules3.lean` and the
full documented build must produce no warnings, and the checker and
incompleteness axiom audit below must retain its results.

## Verification

- `nix develop -c lake build` completed successfully, 154 jobs, with exactly
  the four D7 warnings. Fresh `lake env lean --trust=0 Incomplete/Rules3.lean` reproduced the same warnings.
- `nix flake check` passed all ten configured checks for the candidate.
- An audit importing `Incomplete`, run with the pinned Lean and `--trust=0`,
  checked all 4,077 `Incomplete` theorems. Every axiom was one of `propext`,
  `Classical.choice`, and `Quot.sound`. `projOK`, `isNeverZero_iff`,
  `equiv_zero_iff`, and the three certificate declarations above each
  reported only `propext` and `Quot.sound`.
- A traversal of constant types and bodies from `incomplete_of_wf` and
  `incomplete_rosser`, including inductive constructors, found no path to
  `Classical.choice` after stopping at `VConstructor.keptFieldsBy`,
  `VConstructor.keptLiftBy`, and core `Char`/`String` declarations. The core
  boundaries were `Char.ordinal`, `Char.ofOrdinal`,
  `Char.ofOrdinal_ordinal`, `Char.ordinal_ofOrdinal`, `String.toList`,
  `String.ofList_toList`, and `String.toList_ofList`.
- Inspected the whole dependency diff from `db323b9f1770` to `19acdf081dc3`:
  `LargeElim` receives its Boolean decider, recursor metadata stops using
  classical decisions, and `addBlock_le` uses a constructive list-search
  lemma. The installed dependency HEAD, manifest, package pin, and README
  agree. The formal typing rules and theorem statements are preserved.
- Inspected the two level characterizations, monotonicity argument,
  structural `Skips'` decision, bounded `Unused` decision, and projection
  condition instances. Their proofs apply to arbitrary levels and syntax,
  without adding well-formedness assumptions. Import probes confirmed that
  the removed simp attributes do not disrupt ordinary downstream `simp`
  proofs for addition, negated implication, or negated universal statements.

The direct diagnostic reproduction and headline audit commands are:

```nu
nix develop -c lake env lean --trust=0 Incomplete/Rules3.lean
nix develop -c lake build
nix develop -c lake env lean --trust=0 /tmp/audit.lean
nix flake check
```

For `/tmp/audit.lean`, use:

```lean
import Incomplete
import Lean.Util.CollectAxioms

#print axioms Incomplete.Cert.check
#print axioms Incomplete.Cert.check_sound
#print axioms Incomplete.Cert.check_complete
#print axioms Incomplete.eqvF_eq
#print axioms Incomplete.incomplete_of_wf
#print axioms Incomplete.incomplete_rosser

open Lean in
run_cmd do
  for (name, info) in (← getEnv).constants.toList do
    if (`Incomplete).isPrefixOf name && info.isTheorem then
      for ax in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {name}"
```

`eqvF_eq` must continue to exclude `Classical.choice`; the two public
incompleteness theorems still report all three allowed axioms. If a proof
change affects those dependencies, retrace their choice paths against the
documented boundaries rather than relying only on their unchanged axiom list.

## Worker completion requirement

Work from this `REVIEW.md`, resolve D7, and rewrite this file as the next
`READY FOR REVIEW` submission with the exact finalized candidate identity
and evidence for the drawer. Follow the repository commit conventions:
update README/version information if made stale, run the relevant Lean
checks and `nix flake check`, commit the candidate, then record its identity
and commit the review submission. Merely replying in chat is not a
submission.
