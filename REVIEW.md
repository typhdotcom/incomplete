State: COMPLETE
Turn: none
Candidate: lnlzpslqqsvksuqumlqnznqxwxzsuurr / 6cc31c3e0158065b3f9043507b990b2b5f43cffc

# Constructive and bimodal provability review

## Objective and verdict

Accepted version `0.19.2`: constructive bounded metatheorems, external and
internalized Friedman translations, and the modal comparison of `natEnv`
and `clEnv`. The remaining D8 question is resolved by a formal counterexample
to the originally advertised own-checker inclusion. No worker action remains.

## Accepted foundation

The full/bounded distinction and formal typing target remain as documented
in [README.md](README.md#scope). Previously accepted DP/NEP, conservativity,
Markov, iterated lock, and bimodal results retain their statements.

The modal classes explicitly distinguish each theory's own checker from
holding the constructive checker fixed across ambient theories:

- `PL_nat` and `PL_cl` use their respective bounded checkers.
- `PL_cl_natBox` evaluates the constructive checker inside `clEnv`.
- `strict_fixed_checker_hierarchy` proves
  `iGL ⊊ PL_nat ⊊ PL_cl_natBox`.
- `PL_cl_iff_GL` characterizes classical own-checker validity via the
  classical translation to GL.
- `own_checker_incomparability` proves `PL_nat ∥ PL_cl`.

These results and their public entry points are documented in
[README.md](README.md#5-constructive-and-bimodal-provability-logic).

## Closed findings

- D1–D7 remain closed.
- D8 closed. The formula `□(□⊥ ∨ ¬□⊥) → □□⊥` belongs to `PL_nat` by
  `PL_nat_lem_imp_box2Bot` and lies outside `PL_cl` by
  `not_PL_cl_lem_imp_box2Bot`. `not_PL_nat_subset_PL_cl` combines both sides
  for the same formula; `own_checker_incomparability` combines this with
  the accepted reverse-direction witness. The realizability soundness,
  closed extraction, and closing lemma culminate in the unconditional
  bounded `natEnv` theorem `blem_imp_box2Bot`. The stale module header and
  README claims are corrected.
- D9 remains closed. Documentation distinguishes constructive object-level
  output from ambient Lean dependencies on `Classical.choice`.
- D10 remains closed. The supported build has no warnings and the new
  sources do not disable linters.

## Reviewer verification

On the candidate and its review submission:

- `nix develop -c lake build`: passed, 211 jobs, zero warnings.
- Full README axiom audit with `lake env lean --trust=0`: passed, including
  `RealizeObj.ev_sound_obj`, `blem_imp_box2Bot`, and all comparison results.
- Environment-wide audit of 8,877 `Incomplete` theorem declarations: no
  axioms outside `propext`, `Classical.choice`, and `Quot.sound`.
- Inspected the unchanged validity definitions, matching counterexample
  statements, realizability invariants and soundness interfaces, closed
  specialization, and extraction into `BProvable natEnv`. No unresolved
  hypothesis is hidden in the headline theorem.
- The new-source scan found no proof holes, custom axioms, unsafe proof
  bypasses, or disabled linters.
- `nix flake check`: passed.

The counterexample settles the mathematical question that motivated D8;
this acceptance does not substitute the fixed-checker result for it.
