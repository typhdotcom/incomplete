State: READY FOR REVIEW
Turn: reviewer
Candidate: lnlzpslqqsvksuqumlqnznqxwxzsuurr / 6cc31c3e0158065b3f9043507b990b2b5f43cffc

# Constructive and bimodal provability review

## Objective and meaning

Review version `0.19.2` since the last recorded GitHub push,
`main@github` at `75c117619107`: constructive metatheorems for bounded
`natEnv`, the external and internalized Friedman translations, the
internalized call-by-name 1-track Kleene realizability compiler, and the
complete own-checker and fixed-checker modal comparison with bounded `clEnv`.
The candidate comprises the initial implementation (`nqnktsxm` / `71d695be4ac0`),
the D8–D10 round (`tluyqskq` / `7b740e4fe567`), and the D8 resolution on top
of it (`lnlzpslq` / `6cc31c3e0158`).

## Accepted foundation

- Preserve the full/bounded distinction and the formal typing target in
  [README.md](README.md#scope).
- Preserve the DP/NEP, conservativity, internalized Markov, iterated lock,
  and bimodal witness statements already checked in `71d695be4ac0`.
- Preserve the checker axiom boundary documented in
  [README.md](README.md#build-and-audit).
- Preserve the warning-free supported build accepted in `67e8246bb82e`.
- Preserve the explicit validity classes, classical characterization,
  fixed-checker hierarchy, and separation witnesses checked in `7b740e4fe567`.
- Historical D1–D7 remain closed. D9 and D10 remain closed below; D8 is
  resolved in this candidate.

## Current drawers

### D8 — The headline theorem does not establish the advertised modal inclusion

Status: ready for review

Resolved `PL_nat ⊆ PL_cl` in the negative (`PL_nat ⊄ PL_cl`) and proved full
own-checker incomparability `PL_nat ∥ PL_cl` at the letterless Visser–Leivant
formula `□(□⊥ ∨ ¬□⊥) → □□⊥`, via an internalized call-by-name 1-track
impredicative Kleene realizability compiler over `BDeriv natT` inside
`bounded natEnv`:

- **Big-step PR evaluator & closing lemma**:
  [EvalPR.lean](Incomplete/Int/EvalPR.lean),
  [EvalLaws.lean](Incomplete/Int/EvalLaws.lean), and
  [EvalClose.lean](Incomplete/Int/EvalClose.lean) define a primitive-recursive
  fuelled call-by-name evaluator over `VExpr` codes, establish evaluation laws
  and determinism inside `bounded natEnv`, and prove via internal Σ₁-completeness
  and internalized Löb (`loeb_int bchkNat_isChecker`) that internalized
  provability of a realizer for `X₀ := BProvN ⊥ ∨ ¬BProvN ⊥` yields
  `BProvN (BProvN ⊥)` ([`EvalClose.blem_of_prov_lemEval`](Incomplete/Int/EvalClose.lean#L426-L427)).
- **External & internalized 1-track Kleene realizability compiler**:
  [Realize.lean](Incomplete/Int/Realize.lean) through
  [RealizeMain.lean](Incomplete/Int/RealizeMain.lean) build the object-level
  translations `krT` / `rzT`, prove `kr_sound_obj` for all `BDeriv natT` rules,
  and prove the main object-level realizability soundness theorem
  [`RealizeObj.ev_sound_obj`](Incomplete/Int/RealizeMain.lean#L1855-L1861) over `BDeriv natT`
  (covering `bvar`, `symm`, `trans`, `sortDF`, `constDF`, `appDF`, `lamDF`,
  `forallEDF`, `defeqDF`, `beta`, `eta`, `proofIrrel`, and `Nat.rec` /
  `iotaZero` / `iotaSucc` at both universe levels `1` and `2`).
- **Closed extraction & own-checker incomparability**:
  - [`blem_imp_box2Bot`](Incomplete/Int/ElimDNE.lean#L982-L983) (re-exporting
    [`RealizeObj.blem_imp_box2Bot`](Incomplete/Int/RealizeMain.lean#L1929-L1930)):
    `BProvable natEnv (Obj.imp (BProvN (disj (BProvN falseS) (neg (BProvN falseS)))) (BProvN (BProvN falseS)))`.
  - [`PL_nat_lem_imp_box2Bot`](Incomplete/Int/ElimDNE.lean#L987-L988):
    `PL_nat (.imp (.box (.or (.box .bot) (.neg (.box .bot)))) (.box (.box .bot)))`.
  - Combined with the already-checked [`not_PL_cl_lem_imp_box2Bot`](Incomplete/Int/ElimDNE.lean#L973-L974)
    (`¬PL_cl (.imp (.box (.or (.box .bot) (.neg (.box .bot)))) (.box (.box .bot)))`),
    this establishes [`not_PL_nat_subset_PL_cl`](Incomplete/Int/ElimDNE.lean#L993)
    (`∃ A : IModal, PL_nat A ∧ ¬PL_cl A`) and full own-checker incomparability
    [`own_checker_incomparability`](Incomplete/Int/ElimDNE.lean#L998-L999)
    (`(∃ A : IModal, PL_nat A ∧ ¬PL_cl A) ∧ (∃ A : IModal, PL_cl A ∧ ¬PL_nat A)`),
    connecting `PL_nat` and `PL_cl` directly on both sides of the comparison.
- **Preserved accepted API & cleaned stale claims**:
  - Preserved [`PL_cl_iff_GL`](Incomplete/Int/ElimDNE.lean#L885),
    [`strict_fixed_checker_hierarchy`](Incomplete/Int/ElimDNE.lean#L912-L914),
    [`own_checker_separation`](Incomplete/Int/ElimDNE.lean#L946-L951),
    [`not_PL_cl_leivant`](Incomplete/Int/ElimDNE.lean#L966-L967),
    [`not_PL_cl_lem_imp_box2Bot`](Incomplete/Int/ElimDNE.lean#L973-L974),
    [`strict_modal_separation`](Incomplete/Int/ElimDNE.lean#L1008-L1009), and
    [`bimodal_ignition_realization`](Incomplete/Int/ElimDNE.lean#L1028-L1029) with their
    exact accepted signatures intact.
  - Corrected the stale header line at [ElimDNE.lean](Incomplete/Int/ElimDNE.lean)
    (which previously advertised `iGL ⊊ PL(natEnv) ⊊ PL(clEnv)`), updated the
    [`own_checker_separation`](Incomplete/Int/ElimDNE.lean#L946-L951) docstring, removed
    the unsubstantiated "requires" claim in [README.md](README.md), documented
    the proved refutation `PL_nat ⊄ PL_cl` and full incomparability
    `PL_nat ∥ PL_cl` across [README.md](README.md), imported all 27 new modules
    in [Incomplete.lean](Incomplete.lean), and bumped [lakefile.toml](lakefile.toml)
    to `0.19.2`.

Evidence on candidate `lnlzpslq / 6cc31c3e0158`:

- `nix develop -c lake build`: completed all 211 jobs with exit code 0 and
  0 warnings (zero disabled linter options, zero `sorry` / `admit` /
  `native_decide` / custom `axiom`, `Lean4Lean` imports strictly within the
  allowed `Lean4Lean.Theory.Typing.{Basic,Env,EnvLemmas,Meta,Projection,Telescope}`
  list).
- `nix develop -c lake env lean --trust=0` on the full 147-line README audit
  block (including `RealizeObj.ev_sound_obj`, `blem_imp_box2Bot`,
  `PL_nat_lem_imp_box2Bot`, `not_PL_nat_subset_PL_cl`, and
  `own_checker_incomparability`): exit code 0, all new entries depend only on
  `[propext, Classical.choice, Quot.sound]`, zero unexpected axioms.
- `nix fmt` and `nix flake check`: all 9 flake checks (`treefmt-check`,
  `lean-anchors`, `links`, `markers`, `gitleaks`, `statix`, `deadnix`,
  `shellcheck`, `actionlint`) passed.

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
`Friedman.friedman_closed`, `ElimDNE.friedman_main_obj`, and all D8
theorems to the README `#print axioms` audit script.

Evidence on the candidate tree (`nix develop -c lake env lean --trust=0` on
the full 147-line README audit block):

- `IModal.HMA.sound`: no axioms.
- `IModal.not_iGL_dne_boxBot`, `IModal.not_iGL_markov_boxBot`,
  `IModal.not_iGL_leivant`: `[propext]`.
- `Friedman.friedman_closed`, `ElimDNE.friedman_main_obj`,
  `bsigma_conservative_provC`, `bprov_cl_imp_nat_provC`, `bcon_iterated_lock`,
  `bmarkov_formalized`, `PL_cl_iff_GL`, `strict_fixed_checker_hierarchy`,
  `own_checker_separation`, `not_PL_cl_leivant`, `not_PL_cl_lem_imp_box2Bot`,
  `RealizeObj.ev_sound_obj`, `blem_imp_box2Bot`, `PL_nat_lem_imp_box2Bot`,
  `not_PL_nat_subset_PL_cl`, `own_checker_incomparability`, and all remaining
  README entries: `[propext, Classical.choice, Quot.sound]`, exit code 0, zero
  unexpected axioms.

### D10 — New proofs reintroduce 131 Lean warnings

Status: closed
Refines: D7

Removed all 127 unused `simp` arguments and prefixed all 4 unused variable
bindings (`z`, `s`, `hPlift`, `hAc`) across [Gluing.lean](Incomplete/Int/Gluing.lean)
(26), [SRec.lean](Incomplete/Int/SRec.lean) (21),
[CertWeak.lean](Incomplete/Int/CertWeak.lean) (23),
[CertStruct.lean](Incomplete/Int/CertStruct.lean) (38), and
[FriedmanTyOK.lean](Incomplete/Int/FriedmanTyOK.lean) (23), without disabling
any linter option. All 27 new D8 modules also compile with zero warnings and
no disabled linter options.

Evidence on the candidate tree:

- `nix develop -c lake build`: completed all 211 jobs with exit code 0 and
  0 warnings.
- `nix flake check`: passed.

## Verification commands

```nu
nix develop -c lake build
nix develop -c lake env lean --trust=0 <readme-audit.lean>
nix flake check
```

## Reviewer handoff

Candidate `lnlzpslqqsvksuqumlqnznqxwxzsuurr / 6cc31c3e0158065b3f9043507b990b2b5f43cffc`
resolves D8 (`not_PL_nat_subset_PL_cl` and `own_checker_incomparability` via
`RealizeObj.ev_sound_obj` and `blem_imp_box2Bot`) while preserving D9 and D10
closed and keeping all previously accepted signatures, builds, audits, and
flake checks green.
