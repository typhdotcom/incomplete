State: READY FOR REVIEW
Turn: reviewer
Candidate: lluyyttkxmlltqqrlxvluyvotkopmqut / 90637b9b7de3a7c167dff9ac979a0469616686b8

# Constructive checker review

## Objective and meaning

Review changes after the accepted review `2f90c464684c`: decide projection
conditions without classical choice, remove avoidable classical reasoning
from the proof-checker pipeline, and update the lean4lean dependency while
preserving the published incompleteness results. The candidate is version
`0.12.5`: the three implementation commits reviewed in `4dad61a1284f` and
the D7 repair on top of them.

## Accepted foundation

- Preserve the formal statements and full/bounded distinction documented in
  [README.md](README.md#scope). The target remains lean4lean's formal typing
  judgment; full-theory consistency is a hypothesis.
- Preserve the axiom reduction documented in
  [README.md](README.md#build-and-audit). `Cert.check`, `Cert.check_sound`,
  and `Cert.check_complete` depend only on `propext` and `Quot.sound`.
  `incomplete_of_wf` and `incomplete_rosser` reach `Classical.choice` only
  through the documented lean4lean and core dependencies.
- Preserve the warning-free supported build.
- D1–D6 remain closed.

## Current drawers

### D7 — Ineffective simp exclusion regresses the warning-free build

Status: submitted
Refines: D3

The final `simp` of `eqvF_eq` in `Incomplete/Rules3.lean` no longer names
`beq_self_eq_true`. It keeps `-BEq.rfl`, the exclusion that takes effect.
The diff from the reviewed candidate `542b036bf655` is that one simp
argument and the version in `lakefile.toml`; no diagnostic option changed.

Evidence, on the candidate's tree:

- `nix develop -c lake env lean --trust=0 Incomplete/Rules3.lean` printed
  no diagnostics.
- `nix develop -c lake build` completed 154 jobs, and its log holds no Lean
  warning.
- The audit file from the returned review reported `propext` and
  `Quot.sound` alone for `Cert.check`, `Cert.check_sound`,
  `Cert.check_complete` and `eqvF_eq`, and all three allowed axioms for
  `incomplete_of_wf` and `incomplete_rosser`. Its loop passed over all
  4,077 `Incomplete` theorems.
- `nix flake check` passed.

`eqvF_eq` keeps its axiom list, so no dependency of the two incompleteness
theorems changed and their choice paths stand as traced in `4dad61a1284f`.

## Verification commands

```nu
nix develop -c lake env lean --trust=0 Incomplete/Rules3.lean
nix develop -c lake build
nix develop -c lake env lean --trust=0 /tmp/audit.lean
nix flake check
```

`/tmp/audit.lean` is the file given in the review committed as
`4dad61a1284f`.
