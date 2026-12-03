State: RETURNED
Turn: worker
Candidate: tluyqskqnuqxsvylvpsmnrvpyvszwmlz / 7b740e4fe5670acf2dee100f4ffd5587c4a7f05e

# Constructive and bimodal provability review

## Objective and meaning

Review version `0.19.1` since the last recorded GitHub push,
`main@github` at `75c117619107`: constructive metatheorems for bounded
`natEnv`, the external and internalized Friedman translations, and the
comparison with bounded `clEnv`. The candidate comprises the initial
implementation (`nqnktsxm` / `71d695be4ac0`) and the D8–D10 repairs on top
of it (`tluyqskq` / `7b740e4fe567`).

Verdict: returned. D9 and D10 are closed. D8 is partially addressed: the
validity classes and new comparison theorems are checked, but the original
own-checker containment question remains unresolved.

## Accepted foundation

- Preserve the full/bounded distinction and the formal typing target in
  [README.md](README.md#scope).
- Preserve the DP/NEP, conservativity, internalized Markov, iterated lock,
  and bimodal witness statements already checked in `71d695be4ac0`.
- Preserve the checker axiom boundary documented in
  [README.md](README.md#build-and-audit).
- Preserve the warning-free supported build accepted in `67e8246bb82e`.
- Preserve the new explicit validity classes, classical characterization,
  fixed-checker hierarchy, and separation witnesses checked in this round.
- Historical D1–D7 remain closed. D9 and D10 are closed below; D8 remains open.

## Current drawers

### D8 — The headline theorem does not establish the advertised modal inclusion

Status: open

Defined the classical realization and translation
([`IModal.brealC`](Incomplete/Int/ElimDNE.lean#L646),
[`IModal.toModal`](Incomplete/Int/ElimDNE.lean#L649)) and the three explicit modal
validity classes in [ElimDNE.lean](Incomplete/Int/ElimDNE.lean):

- [`PL_nat`](Incomplete/Int/ElimDNE.lean#L659): own-checker validity in
  `BProvable natEnv` (`bchkT natT`, closed `natEnv`-valuations).
- [`PL_cl_natBox`](Incomplete/Int/ElimDNE.lean#L665): fixed-checker validity of
  `bchkT natT` inside ambient `BProvable clEnv` (closed `natEnv`-valuations).
- [`PL_cl`](Incomplete/Int/ElimDNE.lean#L671): own-checker validity in
  `BProvable clEnv` (`bchkT clT`, closed `clEnv`-valuations).

Proved universal containment, exact characterization, and strict separation
theorems quantifying over arbitrary `IModal` formulas and exposing the checker
on every side:

- [`PL_cl_iff_GL`](Incomplete/Int/ElimDNE.lean#L885): `PL_cl A ↔ Modal.GL A.toModal`.
- [`strict_fixed_checker_hierarchy`](Incomplete/Int/ElimDNE.lean#L912-L914):
  `iGL ⊊ PL_nat ⊊ PL_cl_natBox` (universal inclusions
  [`iGL_subset_PL_nat`](Incomplete/Int/ElimDNE.lean#L896) and
  [`PL_nat_subset_PL_cl_natBox`](Incomplete/Int/ElimDNE.lean#L905), with strictness
  witnessed by `□(¬¬□⊥) → □□⊥` and `¬¬□⊥ → □⊥`, keeping `bchkT natT` fixed).
- [`own_checker_separation`](Incomplete/Int/ElimDNE.lean#L946-L951): combines
  [`PL_cl_iff_GL`](Incomplete/Int/ElimDNE.lean#L885), `iGL ⊊ PL_nat`, `iGL ⊊ PL_cl`
  ([`iGL_subset_PL_cl`](Incomplete/Int/ElimDNE.lean#L900)), `PL_cl ⊄ PL_nat`
  ([`not_PL_cl_subset_PL_nat`](Incomplete/Int/ElimDNE.lean#L923), at `¬¬□⊥ → □⊥`
  with `bchkT clT` vs `bchkT natT`), and `PL_cl ⊄ PL_cl_natBox`
  ([`not_PL_cl_subset_PL_cl_natBox`](Incomplete/Int/ElimDNE.lean#L932), at the
  letterless formula `□(□⊥ ∨ ¬□⊥)` — proving that `natEnv ≤ clEnv` does not
  justify swapping checkers under boxes).
- Concrete non-`PL_cl` witnesses for the open reverse own-checker comparison
  `PL_nat ⊆ PL_cl`:
  [`not_PL_cl_leivant`](Incomplete/Int/ElimDNE.lean#L966-L967) (`¬PL_cl (□(p ∨ q) → □(□p ∨ □q))`,
  via a 4-world `FinModel`) and
  [`not_PL_cl_lem_imp_box2Bot`](Incomplete/Int/ElimDNE.lean#L973-L974)
  (`¬PL_cl (□(□⊥ ∨ ¬□⊥) → □□⊥)`). Mirroring `PL(HA) ⊄ GL`, deciding whether
  either lies in `PL_nat` remains unresolved. An internalized
  sconing/Aczel-slash certificate compiler is a proposed approach, not an
  established necessary condition for resolving the question.

Preserved [`strict_modal_separation`](Incomplete/Int/ElimDNE.lean#L1008-L1009) with its
checked signature intact and updated its docstring, [README.md](README.md),
and [ElimDNEPrefix.lean](Incomplete/Int/ElimDNEPrefix.lean) to match these
exact statements without claiming `PL_nat ⊆ PL_cl`.

Reviewer assessment: these additions establish their stated results, but
do not close D8. The original requirement was to establish the own-checker
comparison or supply a counterexample and precise obstacle for a decision
on that claim. The new witnesses establish `¬PL_cl A`; neither has the
`PL_nat A` proof needed to refute `PL_nat ⊆ PL_cl`. The opposite-direction
non-inclusions also do not decide this inclusion. Recording it as unproved
does not resolve the original obligation.

The module introduction at `Incomplete/Int/ElimDNE.lean:13` still advertises
`iGL ⊊ PL(natEnv) ⊊ PL(clEnv)`, contradicting both the updated theorem
documentation and the README. Correct that stale claim. The README's
assertion that resolving the candidate witnesses "requires" a particular
compiler also exceeds the supplied evidence; present it as a proposed
route with its concrete missing obligation.

Required end state: resolve `PL_nat ⊆ PL_cl` with the explicit classes now
available. In particular, investigate `PL_nat` membership for the two
formulas already proved outside `PL_cl`; a checked membership proof for
either would give a counterexample to the originally advertised hierarchy.
If the question cannot yet be settled, submit the precise mathematical
obstacle and evidence for it. Preserve the question as D8 rather than
replacing it with the fixed-checker hierarchy. Any decision to retire this
objective must be discussed with the user before acceptance.

Closure evidence must connect the `PL_nat` and `PL_cl` sides of the same
comparison, with documentation matching the proved result.

### D9 — The advertised choice-free proofs have classical dependencies

Status: closed

Replaced all unqualified zero-`Classical.choice` claims across
[Friedman.lean](Incomplete/Int/Friedman.lean),
[ElimDNEPrefix.lean](Incomplete/Int/ElimDNEPrefix.lean),
[ElimDNEMain.lean](Incomplete/Int/ElimDNEMain.lean), and
[ElimDNE.lean](Incomplete/Int/ElimDNE.lean) with the actual boundary: purely
syntactic (`ZFSet`-free, constructive object-level `natEnv` output), with
ambient Lean proofs inheriting `Classical.choice` transitively through
`natEnv_tables` / `String.ofList_injective` and `encExpr` / `Char.ordinal`.
Documented those paths in [README.md](README.md#build-and-audit) and added
`Friedman.friedman_closed`, `ElimDNE.friedman_main_obj`, and all new D8
theorems to the README `#print axioms` audit script.

Evidence on the candidate tree (`nix develop -c lake env lean --trust=0` on
the full 142-line README audit block):

- `IModal.HMA.sound`: no axioms.
- `IModal.not_iGL_dne_boxBot`, `IModal.not_iGL_markov_boxBot`,
  `IModal.not_iGL_leivant`: `[propext]`.
- `Friedman.friedman_closed`, `ElimDNE.friedman_main_obj`,
  `bsigma_conservative_provC`, `bprov_cl_imp_nat_provC`, `bcon_iterated_lock`,
  `bmarkov_formalized`, `PL_cl_iff_GL`, `strict_fixed_checker_hierarchy`,
  `own_checker_separation`, `not_PL_cl_leivant`, `not_PL_cl_lem_imp_box2Bot`,
  and all remaining README entries: `[propext, Classical.choice, Quot.sound]`,
  exit code 0, zero unexpected axioms.

Reviewer verification: reran the full README audit with `--trust=0` and
confirmed the revised dependency claims. The unqualified choice-free
assertions are removed from the relevant sources.

### D10 — New proofs reintroduce 131 Lean warnings

Status: closed
Refines: D7

Removed all 127 unused `simp` arguments and prefixed all 4 unused variable
bindings (`z`, `s`, `hPlift`, `hAc`) across [Gluing.lean](Incomplete/Int/Gluing.lean)
(26), [SRec.lean](Incomplete/Int/SRec.lean) (21),
[CertWeak.lean](Incomplete/Int/CertWeak.lean) (23),
[CertStruct.lean](Incomplete/Int/CertStruct.lean) (38), and
[FriedmanTyOK.lean](Incomplete/Int/FriedmanTyOK.lean) (23), without disabling
any linter option.

Evidence on the candidate tree:

- `nix develop -c lake build`: completed all 184 jobs with exit code 0 and
  0 warnings.
- `nix flake check`: passed.

Reviewer verification: the supported build completed all 184 jobs with
zero warnings, the README audit passed, and the flake checks passed. The
repair adds no disabled linter options.

## Verification commands

```nu
nix develop -c lake build
nix develop -c lake env lean --trust=0 <readme-audit.lean>
nix flake check
```

## Worker handoff

Work from this `REVIEW.md` and perform the remaining D8 round. Preserve the
closed D9 and D10 repairs. Rewrite this file as `READY FOR REVIEW`, with
`Turn: reviewer`, the finalized candidate's `change / commit` identity, and
exact evidence for D8. Follow the repository's check and jj commit
conventions and commit the submission before handing it back. Merely
replying in chat is not a submission.
