# incomplete

Lean 4 proofs of classical incompleteness and provability-logic theorems for **Lean 4's formal type theory**, specified by the declarative typing judgment of [lean4lean](https://github.com/digama0/lean4lean) (extended with concrete inductive declarations and primitive projections in [typhdotcom/lean4lean](https://github.com/typhdotcom/lean4lean)):

- **Gödel–Kleene, Rosser, and Gödel's second** incompleteness theorems, plus a consistent ω-inconsistent context;
- **Löb's theorem**, the Hilbert–Bernays–Löb derivability conditions, and **Solovay's arithmetical completeness theorem** for the provability logic **GL** (alongside finite Kripke completeness, the de Jongh–Sambin fixed point theorem, and a decision procedure and truth theorem for letterless sentences);
- **Constructive and bimodal provability logic** for `natEnv` and `(natEnv, clEnv)`: intuitionistic **iGL** soundness and finite Heyting modal countermodels, an unconditional Artin gluing model proving the disjunction and numerical existence properties, external and internalized proof-erasing Friedman $A$-translations, an internalized Kleene realizability compiler refuting `PL_nat ⊆ PL_cl`, an exact implication test for mixed checker stacks, uniform double transfer, the iterated equiconsistency lock `□_c^n ⊥ ↔ □ᵢ^n ⊥`, formalized boxed Markov, the strict fixed-checker hierarchy `iGL ⊊ PL_nat ⊊ PL_cl_natBox`, exact characterization `PL_cl ↔ GL`, and full own-checker incomparability `PL_nat ∥ PL_cl`;
- **Chaitin's incompleteness theorem** on program-size complexity, with a universal machine and invariance theorem.

> [!NOTE]
> Provability is defined directly against `VEnv.HasType` / `VEnv.IsDefEq` in `Lean4Lean.Theory.Typing`. These results concern that formal specification of Lean's type theory, not Lean's C++ kernel or lean4lean's executable kernel replica.

## Scope

The library works in two regimes at once, keeping full and bounded provability strictly distinct:

1. **Full theory (well-formed extensions of `Nat`)**: theorems apply to any well-formed environment (`env.WF`) extending [`natEnv`](Incomplete/NatEnv.lean#L85) — arbitrary axioms, definitions, mutual blocks, opaques, quotients, inductive families, and structures with primitive projections. Neither consistency nor halting soundness is proved here for full `Provable env`; they appear as explicit hypotheses where needed, and [`second_incompleteness`](Incomplete/Obj/Second.lean#L225-L228) shows that no consistent well-formed extension of `natEnv` proves its own internal consistency sentence `Con T`.
2. **Unconditional fragment (zero hypotheses)**: restricting derivations to sorts `Prop` and `Type` (`u ≤ 1`) without primitive projections ([`BProvable`](Incomplete/Bounded.lean#L53)) keeps all of arithmetic, proof checking, Solovay's walk, and Chaitin's machine intact while admitting a ZF set model ([ModelSound.lean](Incomplete/ModelSound.lean)). That model proves consistency and Σ₁-soundness outright for both `natEnv` and [`clEnv`](Incomplete/ClEnv.lean#L22) (`natEnv` plus double-negation elimination [`dneS`](Incomplete/Obj/GL.lean#L26)).

The matrix below lists only consistency, halting-soundness, and classical-axiom hypotheses (`None` means none of those three). All full-judgment rows also take `env.WF` and `natEnv ≤ env` (or `env.WF' ds` with `.induct natDecl ∈ ds`; first and second incompleteness and Chaitin also take just [`HasNat env`](Incomplete/NatEnv.lean)); statements mentioning `Con T`, `Prov T`, or `A.real T σ` take `TablesFor env T` (except [`prov_mp_provable`](Incomplete/Obj/Derivability.lean#L144-L146), which holds for any `T : Tables`, and [`second_incompleteness`](Incomplete/Obj/Second.lean#L225-L228) and [`omega_inconsistent_exists`](Incomplete/Obj/Omega.lean#L64-L68), which construct `T` from `hwf.checkable.tables`); and statements quantified over object propositions or modal realizations take closed-proposition typing (`env.HasType 0 [] · (.sort .zero)` in `VEnv`, `BDefEq clEnv [] · · (.sort .zero)` in `clEnv`) and `A.Letterless` where stated.

| Result                                                     | Full `VEnv` extra hypotheses                     | `{Prop, Type}` fragment (`BProvable`)                                                                 | Entry points                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            |
| :--------------------------------------------------------- | :----------------------------------------------- | :---------------------------------------------------------------------------------------------------- | :---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| **1st incompleteness** (Gödel–Kleene)                      | `Consistent` (+ `HaltsSound` for irrefutability) | **Unconditional** (`natEnv`)                                                                          | [`incomplete_of_wf`](Incomplete/Extend.lean#L221-L223), [`incomplete_unconditional`](Incomplete/Unconditional.lean#L69-L71)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             |
| **Rosser's theorem** (unprovable & irrefutable)            | `Consistent`                                     | — (`bhaltsSound` covers `natEnv` above)                                                               | [`incomplete_rosser`](Incomplete/Rosser.lean#L448-L450), [`rosser_of_pred`](Incomplete/Rosser.lean#L358-L364), [`rosser_under`](Incomplete/Obj/RosserUnder.lean#L23-L27)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                |
| **2nd incompleteness**                                     | `Consistent`                                     | **Unconditional** (`clEnv` at `n = 0`: `¬BProvable clEnv (BProv ⊥ → ⊥)`)                              | [`second_incompleteness`](Incomplete/Obj/Second.lean#L225-L228), [`con_unprovable`](Incomplete/Obj/Second.lean#L208-L209), [`bcon_iterated`](Incomplete/BProvLogic.lean#L111-L114)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      |
| **Consistent, ω-inconsistent context** (`[Prov T ⊥]`)      | `Consistent`                                     | — (full-judgment result)                                                                              | [`omega_inconsistent`](Incomplete/Obj/Omega.lean#L54-L58)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               |
| **Löb**, **D1–D3**, **FairBot**, **iGL soundness**         | **None**                                         | **Unconditional** for Löb, D1–D3, iGL ([`IsChecker.bounded`](Incomplete/Obj/BChecker.lean#L105-L106)) | [`loeb`](Incomplete/Obj/Loeb.lean#L398-L400), [`loeb_formalized`](Incomplete/Obj/Derivability.lean#L168-L171), [`iGL_sound`](Incomplete/Obj/GL.lean#L198-L200), [`fairbot`](Incomplete/Obj/GL.lean#L207-L210)                                                                                                                                                                                                                                                                                                                                                                                                                                                           |
| **GL arithmetical soundness**                              | `Provable env dneS`                              | **Unconditional** (`clEnv`)                                                                           | [`GL_sound`](Incomplete/Obj/GL.lean#L188-L191), [`GL_bsound`](Incomplete/BProvLogic.lean#L47-L48)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       |
| **Solovay completeness of GL** & **letterless truth**      | `HaltsSound` + `Provable env dneS`               | **Unconditional** (`clEnv`, `□` as `BProv`)                                                           | [`GL_iff_provable`](Incomplete/Obj/Solovay.lean#L338-L341), [`tr_iff_lim`](Incomplete/Obj/Letterless.lean#L101-L103), [`GL_iff_bprovable`](Incomplete/BProvLogic.lean#L62-L64), [`btr_iff_lim`](Incomplete/BProvLogic.lean#L95)                                                                                                                                                                                                                                                                                                                                                                                                                                         |
| **Fixed points** (de Jongh–Sambin)                         | `Provable env dneS`                              | —                                                                                                     | [`Modal.isFixedPoint_fixedPoint`](Incomplete/Modal/FixedPoint.lean#L365), [`Modal.IsFixedPoint.unique`](Incomplete/Modal/FixedPoint.lean#L392-L393), [`fixedPoint_arith_exists`](Incomplete/Obj/FixedPoint.lean#L68-L72), [`fixedPoint_arith`](Incomplete/Obj/FixedPoint.lean#L88-L94), [`godel_iff_con`](Incomplete/Obj/FixedPoint.lean#L131-L134), [`Modal.IsSolution.solve`](Incomplete/Modal/FixedPoint.lean#L582-L583), [`solution_arith`](Incomplete/Obj/FixedPoint.lean#L166-L172)                                                                                                                                                                               |
| **Iterated consistency** (`□ⁿ⊥`, `□ⁿ⁺¹⊥ → □ⁿ⊥`)            | `HaltsSound` (`Consistent` at `n = 0`)           | **Unconditional** (`clEnv`)                                                                           | [`boxBot_succ_imp_unprovable`](Incomplete/Obj/Letterless.lean#L136-L138), [`bcon_iterated`](Incomplete/BProvLogic.lean#L111-L114)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       |
| **Constructive metatheorems** (DP, NEP, `¬LEM`, `¬MP`)     | — (gluing model for `{Prop, Type}`)              | **Unconditional** (`natEnv`, via Artin gluing)                                                        | [`bdisj_property`](Incomplete/Int/Gluing.lean#L3099-L3102), [`bex_property`](Incomplete/Int/Gluing.lean#L3192-L3194), [`bnot_lem`](Incomplete/Int/Gluing.lean#L3204), [`bnot_dne_boxBot`](Incomplete/Int/Gluing.lean#L3225-L3226), [`bnot_internal_dp`](Incomplete/Int/Gluing.lean#L3290-L3293)                                                                                                                                                                                                                                                                                                                                                                         |
| **Friedman conservativity & Markov** (external + internal) | — (`natEnv` / `clEnv` pair)                      | **Unconditional** (`natEnv`, purely syntactic)                                                        | [`bsigma_conservative_provC`](Incomplete/Int/Friedman.lean#L3247-L3248), [`bmarkov_rule_provC`](Incomplete/Int/Friedman.lean#L3303-L3304), [`bprov_cl_imp_nat_provC`](Incomplete/Int/ElimDNE.lean#L543-L544), [`bcon_nat_iff_cl`](Incomplete/Int/ElimDNE.lean#L563), [`bcon_iterated_lock`](Incomplete/Int/ElimDNE.lean#L612), [`bmarkov_formalized`](Incomplete/Int/ElimDNE.lean#L647-L648)                                                                                                                                                                                                                                                                            |
| **Constructive–classical bimodal separation**              | **None** (for `IModal.iGL_sound`)                | **Unconditional** (`iGL ⊊ PL_nat ⊊ PL_cl_natBox`; `PL_cl ↔ GL`; `PL_nat ∥ PL_cl`)                     | [`IModal.iGL_bsound`](Incomplete/Int/Modal.lean#L177-L179), [`IModal.iGL_sound`](Incomplete/Int/Modal.lean#L183-L186), [`PL_cl_iff_GL`](Incomplete/Int/ElimDNE.lean#L909), [`strict_fixed_checker_hierarchy`](Incomplete/Int/ElimDNE.lean#L936-L938), [`own_checker_separation`](Incomplete/Int/ElimDNE.lean#L970-L975), [`blem_imp_box2Bot`](Incomplete/Int/ElimDNE.lean#L1006-L1007), [`not_PL_nat_subset_PL_cl`](Incomplete/Int/ElimDNE.lean#L1017), [`own_checker_incomparability`](Incomplete/Int/ElimDNE.lean#L1022-L1023), [`bprovN_ne_bprov`](Incomplete/Int/Bimodal.lean#L639-L640), [`bimodal_ignition_realization`](Incomplete/Int/ElimDNE.lean#L1051-L1052) |
| **Chaitin's incompleteness theorem**                       | `Consistent` (+ `HaltsSound` for irrefutability) | **Unconditional** (`clEnv`, full independence)                                                        | [`univM_optimal`](Incomplete/UnivPR.lean#L483-L484), [`K_le_of_outputs`](Incomplete/UnivPR.lean#L257), [`chaitin`](Incomplete/Chaitin.lean#L167-L169), [`chaitin_independent`](Incomplete/Chaitin.lean#L183-L186), [`chaitin_unconditional`](Incomplete/Chaitin.lean#L192-L195)                                                                                                                                                                                                                                                                                                                                                                                         |

## Theorems

All declarations displayed in the code blocks below live in `Incomplete` (including its `Incomplete.Modal` subnamespace, with `Incomplete.Obj` opened for `Thm`, `neg`, `prfT`, `numT`, `=ₒ`, and `↔ₒ`); the dot-notation helper [`Lean4Lean.VEnv.WF.checkable`](Incomplete/Extend.lean#L211) is defined in `Lean4Lean`. First, the core vocabulary appearing in the statements ([PR.lean](Incomplete/PR.lean), [Sentences.lean](Incomplete/Sentences.lean), [Main.lean](Incomplete/Main.lean), [Bounded.lean](Incomplete/Bounded.lean)):

```lean
-- Primitive recursive codes equipped with one outer unbounded search
def PR.Halts (f : PR) (n : Nat) : Prop := ∃ k, f.eval (val2 k n) = 0
def PR.code  (f : PR) : Nat := encExpr (fn f)

-- Impredicative False, Π₁ non-halting, and negated non-halting (not identified with ∃ in intuitionistic Prop)
def falseS : VExpr := .forallE (.sort .zero) (.bvar 0)
def notHalts (f : PR) (n : Nat) : VExpr :=
  .forallE nat (.forallE (isZero (.app (.app (fn f) (lit n)) (.bvar 0))) falseS)
def halts (f : PR) (n : Nat) : VExpr := .forallE (notHalts f n) falseS

-- Closed proofs in full typing vs. the {Prop, Type} projection-free judgment BDefEq
def Provable  (env : VEnv) (P : VExpr) : Prop := ∃ e, env.HasType 0 [] e P
def BProvable (env : VEnv) (P : VExpr) : Prop := ∃ e, BDefEq env [] e e P

def Consistent (env : VEnv) : Prop := ¬Provable env falseS
def HaltsSound (env : VEnv) : Prop := ∀ f n, Provable env (halts f n) → PR.Halts f n
```

### 1. Unconditional fragment and classical provability logic

With consistency and halting soundness discharged by the set model ([ModelSound.lean](Incomplete/ModelSound.lean), [Unconditional.lean](Incomplete/Unconditional.lean), [ClEnv.lean](Incomplete/ClEnv.lean), [BProvLogic.lean](Incomplete/BProvLogic.lean)):

```lean
theorem incomplete_unconditional :
    ∃ d : PR, ¬d.Halts d.code ∧ ¬BProvable natEnv (notHalts d d.code) ∧
      ¬BProvable natEnv (halts d d.code)

theorem bconsistent : ¬BProvable natEnv falseS

theorem bhaltsSound {f : PR} {n : Nat} (hp : BProvable natEnv (halts f n)) : f.Halts n

def clEnv : VEnv := withConst natEnv dneName ⟨0, dneS⟩
noncomputable def BProv (P : VExpr) : VExpr := ProvC (bchkT clT) P

theorem GL_iff_bprovable {A : Modal} :
    Modal.GL A ↔ ∀ σ : Nat → VExpr, (∀ n, BDefEq clEnv [] (σ n) (σ n) (.sort .zero)) →
      BProvable clEnv (A.breal σ)

theorem bprovable_iff_lvl {A : Modal} (hA : A.Letterless) (σ : Nat → VExpr) :
    BProvable clEnv (A.breal σ) ↔ ∀ n, Modal.lvl n A = true

theorem btr_iff_lim : ∀ {A : Modal}, A.Letterless → (A.btr ↔ Modal.lim A = true)

theorem bcon_iterated (σ : Nat → VExpr) (n : Nat) :
    ¬BProvable clEnv ((Modal.boxBot n).breal σ) ∧
      (Modal.imp (Modal.boxBot (n + 1)) (Modal.boxBot n)).btr ∧
      ¬BProvable clEnv ((Modal.imp (Modal.boxBot (n + 1)) (Modal.boxBot n)).breal σ)

theorem chaitin_unconditional :
    ∃ c, ∀ L, c ≤ L →
      (∀ n, ¬BProvable clEnv (Complex L n)) ∧
      ∀ n, L < K n → ¬BProvable clEnv (halts cplxM (PR.pair L n))
```

`BProv P` internalizes bounded provability via the fragment's own certificate checker, and `A.breal σ` realizes `□` as `BProv`. On variable-free modal formulas, provability holds iff the formula holds at every natural level `n : Nat` of the ω-tower (`bprovable_iff_lvl`); because `Modal.lvl n A` stabilizes at `Modal.lim A` from box depth [`Modal.bd`](Incomplete/Modal/Letterless.lean#L57) onward ([`Modal.lvl_eq_lim`](Incomplete/Modal/Letterless.lean#L84)), [`Modal.dec`](Incomplete/Modal/Letterless.lean#L88) decides provability by checking only the finite prefix `n ≤ bd A` ([`bprovable_iff_dec`](Incomplete/BProvLogic.lean#L84-L85)). Truth (`Modal.btr`) coincides with `Modal.lim A` (`btr_iff_lim`), and every iterated consistency statement `□ⁿ⁺¹⊥ → □ⁿ⊥` is true and unprovable (`bcon_iterated`, with `n = 0` giving `¬BProv ⊥`).

### 2. Full-theory incompleteness, Rosser, and ω-inconsistency

Every well-formed environment admits finite lookup tables ([`TablesFor`](Incomplete/CertNat.lean#L89)) for its constants, definitional-equality rules, and inductive blocks ([`Lean4Lean.VEnv.WF.checkable`](Incomplete/Extend.lean#L211)). From `T : Tables`, [`Con`](Incomplete/Second.lean#L30) states that no certificate checks as a proof of `⊥`, and [`Prov`](Incomplete/Obj/Loeb.lean#L23) states `∃ k, chkT T (⌜P⌝, k) = 0` using an impredicative `∃` ([Extend.lean](Incomplete/Extend.lean), [Rosser.lean](Incomplete/Rosser.lean), [Obj/Second.lean](Incomplete/Obj/Second.lean), [Obj/Omega.lean](Incomplete/Obj/Omega.lean)):

```lean
theorem incomplete_rosser (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) (hC : Consistent env) :
    ∃ d : PR, env.HasType 0 [] (notHalts d d.code) (.sort .zero) ∧ ¬d.Halts d.code ∧
      ¬Provable env (notHalts d d.code) ∧ ¬Provable env (halts d d.code)

theorem incomplete_of_wf (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) (hC : Consistent env) :
    ∃ d : PR, ¬d.Halts d.code ∧ ¬Provable env (notHalts d d.code) ∧
      (HaltsSound env → ¬Provable env (halts d d.code))

theorem second_incompleteness (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env)
    (hC : Consistent env) :
    ∃ T, TablesFor env T ∧ env.HasType 0 [] (Con T) (.sort .zero) ∧
      (¬(conM T).Halts 0 ↔ Consistent env) ∧ ¬Provable env (Con T)

theorem con_unprovable (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env)
    {T : Tables} (hT : TablesFor env T) (hC : Consistent env) : ¬Provable env (Con T)

theorem omega_inconsistent (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (hC : Consistent env) :
    ¬Thm env [Prov T falseS] falseS ∧
    Thm env [Prov T falseS] (Prov T falseS) ∧
    ∀ k : Nat, Thm env [Prov T falseS] (neg (prfT T (numT (encExpr falseS)) (lit k) =ₒ zero))
```

The second theorem rests on proving `Con T → G0 T` inside the object theory ([`con_imp_G0_provable`](Incomplete/Obj/Second.lean#L192-L193)). In [`omega_inconsistent`](Incomplete/Obj/Omega.lean#L54-L58), `[Prov T ⊥]` is a hypothesis context over `env` itself (consistent by Löb at `P := ⊥`), proving that some certificate checks as a proof of `⊥` while refuting each numeral `k` ([`omega_inconsistent_exists`](Incomplete/Obj/Omega.lean#L64-L68) existentially supplies `T` from `env.WF`). Declaration-list variants ([`incomplete_rosser'`](Incomplete/Rosser.lean#L457-L460), [`incomplete_of_wf'`](Incomplete/Extend.lean#L288-L291), [`second_incompleteness'`](Incomplete/Obj/Second.lean#L233-L236)) replace `(hwf : env.WF) (hext : natEnv ≤ env)` with `(H : env.WF' ds) (hm : .induct natDecl ∈ ds)`. [`HasNat`](Incomplete/NatEnv.lean#L105) variants ([`incomplete_of_check`](Incomplete/Diag.lean#L48-L51), [`second_incompleteness_of_hasNat`](Incomplete/Obj/Second.lean#L215-L218), [`con_unprovable_of_hasNat`](Incomplete/Obj/Second.lean#L200-L201)) need only `Nat`'s constants and iota rules rather than `natEnv ≤ env`, as in an environment whose `Nat` block is recorded at other universe levels; `con_unprovable_of_hasNat` takes `env.Ordered` in place of `env.WF`.

Rosser's argument uses provability only through three facts, so it holds for any predicate that has them ([`rosser_of_pred`](Incomplete/Rosser.lean#L358-L364)): it holds of every theorem, its certificates are checked by a code, and it never holds of both `halts f n` and `notHalts f n`. At the predicate "`A → Q` is provable" this is Rosser's theorem under a hypothesis ([`rosser_under`](Incomplete/Obj/RosserUnder.lean#L23-L27)): a closed proposition `A` consistent with the theory leaves some `notHalts d ⌜d⌝` undecided, neither it nor its negation following from `A`.

The Rosser machine also races any two sentences ([`race`](Incomplete/Race.lean#L148-L156)), by the explicit machines [`raceC`](Incomplete/Race.lean#L107) ([`race_spec`](Incomplete/Race.lean#L114-L119)): for `P` and `Q` there are machines `a` and `b`, ignoring their inputs, with `a` halting when a proof of `P` comes before every proof of `Q` and `b` the reverse. So `a` halts only if `P` is provable and does if `P` is and `Q` is not, and when either halts the theory proves that the other never does.

### 3. Löb's theorem, derivability conditions, and Solovay completeness

Because the object logic is intuitionistic, Löb's theorem, the Hilbert–Bernays–Löb conditions D1–D3 ([`prov_of_provable`](Incomplete/Obj/Loeb.lean#L329-L330), [`prov_mp_provable`](Incomplete/Obj/Derivability.lean#L144-L146), [`prov_prov_provable`](Incomplete/Obj/Derivability.lean#L157-L159)), formalized Löb, and intuitionistic **iGL** soundness require neither consistency nor `dneS`. Classical **GL** soundness adds `Provable env dneS`, and Solovay's arithmetical completeness adds `HaltsSound env` ([Obj/Loeb.lean](Incomplete/Obj/Loeb.lean), [Obj/Derivability.lean](Incomplete/Obj/Derivability.lean), [Obj/GL.lean](Incomplete/Obj/GL.lean), [Obj/Solovay.lean](Incomplete/Obj/Solovay.lean)):

```lean
theorem loeb (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) {P : VExpr} (hP : env.HasType 0 [] P (.sort .zero))
    (h : Provable env (.forallE (Prov T P) P)) : Provable env P

theorem prov_mp_provable (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    {P Q : VExpr} (hQ : env.HasType 0 [] Q (.sort .zero)) :
    Provable env (.forallE (Prov T (.forallE P Q)) (.forallE (Prov T P) (Prov T Q)))

theorem prov_prov_provable (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (P : VExpr) :
    Provable env (.forallE (Prov T P) (Prov T (Prov T P)))

theorem loeb_formalized (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) {P : VExpr} (hP : env.HasType 0 [] P (.sort .zero)) :
    Provable env (.forallE (Prov T (.forallE (Prov T P) P)) (Prov T P))

theorem GL_iff_provable (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (hdne : Provable env dneS) (hS : HaltsSound env) {A : Modal} :
    Modal.GL A ↔ ∀ σ : Nat → VExpr, (∀ n, env.HasType 0 [] (σ n) (.sort .zero)) →
      Provable env (A.real T σ)
```

<details>
<summary>Companion modal, Kripke, FairBot, and letterless signatures (<a href="Incomplete/Modal">Modal/</a>, <a href="Incomplete/Obj/GL.lean">Obj/GL.lean</a>, <a href="Incomplete/Obj/Letterless.lean">Obj/Letterless.lean</a>)</summary>

```lean
-- Arithmetical soundness of GL and iGL, mutual Löb ("FairBot"), and Solovay counter-realization
theorem GL_sound (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (hdne : Provable env dneS) {σ : Nat → VExpr}
    (hσ : ∀ n, env.HasType 0 [] (σ n) (.sort .zero)) {A : Modal} (h : Modal.GL A) :
    Provable env (A.real T σ)

theorem iGL_sound (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) {σ : Nat → VExpr} (hσ : ∀ n, env.HasType 0 [] (σ n) (.sort .zero))
    {A : Modal} (h : Modal.iGL A) : Provable env (A.real T σ)

theorem fairbot (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) {A B : VExpr} (hA : env.HasType 0 [] A (.sort .zero))
    (hB : env.HasType 0 [] B (.sort .zero)) (hAB : Provable env (A ↔ₒ Prov T B))
    (hBA : Provable env (B ↔ₒ Prov T A)) : Provable env A ∧ Provable env B

theorem GL_arith_complete (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (hdne : Provable env dneS) (hS : HaltsSound env) {A : Modal}
    (h : ¬Modal.GL A) :
    ∃ σ : Nat → VExpr, (∀ n, env.HasType 0 [] (σ n) (.sort .zero)) ∧
      ¬Provable env (A.real T σ)

-- Standalone Kripke completeness of GL on finite transitive irreflexive frames
structure Modal.FinModel (n : Nat) where
  R : Fin n → Fin n → Bool
  V : Fin n → Nat → Bool
  trans : ∀ {a b c}, R a b = true → R b c = true → R a c = true
  irrefl : ∀ a, R a a = false

theorem Modal.FinModel.GL_sound {n : Nat} (M : FinModel n) {A : Modal} (h : GL A) (w : Fin n) :
    M.Forces w A

theorem Modal.GL_complete {A : Modal} (h : ¬GL A) :
    ∃ (n : Nat) (M : FinModel (n + 1)), M.Rooted ∧ (∀ i k, M.V i k = true → var k ∈ sub A) ∧
      ¬M.Forces 0 A

theorem Modal.GL_iff {A : Modal} :
    GL A ↔ ∀ (n : Nat) (M : FinModel n) (w : Fin n), M.Forces w A

-- Letterless ω-level tower, finite-prefix Boolean decider (n ≤ bd A), limit truth, and □ⁿ⊥
def Modal.lvl (n : Nat) : Modal → Bool
  | var _ => false
  | bot => false
  | imp A B => !lvl n A || lvl n B
  | box A => decide (∀ m, m < n → lvl m A = true)

theorem Modal.FinModel.forces_iff_lvl {n : Nat} (M : FinModel n) {A : Modal}
    (hA : Letterless A) (w : Fin n) : M.Forces w A ↔ lvl (M.height w) A = true

theorem Modal.GL_iff_lvl {A : Modal} (hA : Letterless A) : GL A ↔ ∀ n, lvl n A = true

theorem Modal.GL_iff_dec {A : Modal} (hA : Letterless A) : GL A ↔ dec A = true

theorem provable_iff_lvl (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (hdne : Provable env dneS) (hS : HaltsSound env) {A : Modal}
    (hA : A.Letterless) (σ : Nat → VExpr) :
    Provable env (A.real T σ) ↔ ∀ n, Modal.lvl n A = true

theorem tr_iff_lim (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (hdne : Provable env dneS) (hS : HaltsSound env) :
    ∀ {A : Modal}, A.Letterless → (A.tr env T ↔ Modal.lim A = true)

theorem boxBot_unprovable (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (hS : HaltsSound env) (σ : Nat → VExpr) :
    ∀ n, ¬Provable env ((Modal.boxBot n).real T σ)

theorem boxBot_succ_imp_unprovable (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env)
    {T : Tables} (hT : TablesFor env T) (hS : HaltsSound env) (σ : Nat → VExpr) (n : Nat) :
    ¬Provable env ((Modal.imp (Modal.boxBot (n + 1)) (Modal.boxBot n)).real T σ)
```

[`provable_iff_dec`](Incomplete/Obj/Letterless.lean#L94-L97) equates `Provable env (A.real T σ)` with the finite-prefix check `Modal.dec A = true` (`n ≤ bd A`). On letterless formulas **GL** is strictly stronger than **iGL**: [`Modal.not_iGL_dne_box`](Incomplete/Modal/Letterless.lean#L336-L337) proves `GL (¬¬□⊥ → □⊥)` and `¬iGL (¬¬□⊥ → □⊥)` via a three-element Heyting modal algebra.

</details>

A variable `p` is modalized in `A` when it occurs only under `□`. Then [`Modal.fixedPoint`](Incomplete/Modal/FixedPoint.lean#L88) builds a formula `H` without `p` with `GL ⊢ H ↔ A[H/p]` ([`Modal.isFixedPoint_fixedPoint`](Incomplete/Modal/FixedPoint.lean#L365)), and any such `H` is the only solution: `GL ⊢ □(C ↔ A[C/p]) → (C ↔ A[C/p]) → (C ↔ H)` ([`Modal.IsFixedPoint.unique`](Incomplete/Modal/FixedPoint.lean#L392-L393), [`Modal.GL_solution_unique`](Incomplete/Modal/FixedPoint.lean#L419-L421)). Both are proved in Kripke models, where a solution is determined by recursion along the relation ([`Modal.Kripke.setV_unique`](Incomplete/Modal/FixedPoint.lean#L280-L282)). Arithmetically, the realization `S` of `H` has `S ↔ A[S/p]` provable ([`fixedPoint_arith_exists`](Incomplete/Obj/FixedPoint.lean#L68-L72)), and conversely a closed proposition `S` with `S ↔ A[S/p]` provable has `S ↔ H` provable ([`fixedPoint_arith`](Incomplete/Obj/FixedPoint.lean#L88-L94)), so every sentence provably equivalent to its own unprovability is provably equivalent to `¬Prov ⊥` ([`godel_iff_con`](Incomplete/Obj/FixedPoint.lean#L131-L134)). A system of equations `n ↔ sys n` over variables `ps`, each modalized in every equation, is solved one variable at a time ([`Modal.solve`](Incomplete/Modal/FixedPoint.lean#L449), [`Modal.IsSolution.solve`](Incomplete/Modal/FixedPoint.lean#L582-L583)); the solution is unique ([`Modal.IsSolution.unique_var`](Incomplete/Modal/FixedPoint.lean#L673-L676)), its realizations solve the system in the theory ([`solution_arith_exists`](Incomplete/Obj/FixedPoint.lean#L145-L149)), and closed propositions that provably solve it are provably equivalent to them ([`solution_arith`](Incomplete/Obj/FixedPoint.lean#L166-L172)).

The Solovay sentences behind arithmetical completeness are available for any finite model ([`solovay_atlas`](Incomplete/Obj/Atlas.lean#L24-L38)): for a finite transitive irreflexive model `M` there are closed propositions `S 0, …, S (n + 1)`, one per world and one for a root below them, and a realization `σ`, such that the theory refutes any two of them together and proves whatever all of them imply; `S (w + 1)` implies the realization of `B` when `w` forces `B` and its negation otherwise; `S a` implies that `¬S b` is unprovable when `a` sees `b`; and, in a `halts`-sound theory, none is refuted.

### 4. Chaitin's incompleteness theorem

Binary programs `List Bool` correspond constructively and bijectively to `Nat` via [`bits`](Incomplete/UnivPR.lean#L64) and [`ofBits`](Incomplete/UnivPR.lean#L59) ([`ofBits_bits`](Incomplete/UnivPR.lean#L74), [`bits_ofBits`](Incomplete/UnivPR.lean#L82)), with `(bits p).length = bitLen p := Nat.log2 (p + 1)` ([`bits_length`](Incomplete/UnivPR.lean#L98)). A program `p` packs a machine index `e` and input `x` bijectively as `prog e x := 2 ^ e * (2 * x + 1) - 1`—a unary prefix of `e` `false` bits followed by the delimited input bits ([`bits_prog`](Incomplete/UnivPR.lean#L122-L123))—and describes `n` when its decoded machine `f` (`encPR f = e`) outputs `n` on `x` via its least halting witness; `K n` is the shortest binary program length describing `n`. Inside `PR`, a universal machine [`univM`](Incomplete/UnivPR.lean#L459) backed by a primitive recursive trace verifier realizes `Describes` exactly ([TracePR.lean](Incomplete/TracePR.lean), [UnivPR.lean](Incomplete/UnivPR.lean), [Chaitin.lean](Incomplete/Chaitin.lean)):

```lean
def PR.Outputs (f : PR) (x n : Nat) : Prop :=
  ∃ k, f.eval (val2 k x) = 0 ∧ (∀ j < k, f.eval (val2 j x) ≠ 0) ∧ unpair1 k = n

def prog (e x : Nat) : Nat := 2 ^ e * (2 * x + 1) - 1
def bitLen (p : Nat) : Nat := Nat.log2 (p + 1)
theorem bits_length (p : Nat) : (bits p).length = bitLen p

def Describes (p n : Nat) : Prop := ∃ f x, prog (encPR f) x = p ∧ f.Outputs x n
def IsComplex (L n : Nat) : Prop := ∀ p, bitLen p ≤ L → ¬Describes p n
noncomputable def K (n : Nat) : Nat

theorem isComplex_iff_lt_K (L n : Nat) : IsComplex L n ↔ L < K n
theorem univM_outputs_iff (p n : Nat) : univM.Outputs p n ↔ Describes p n
theorem univM_optimal (f : PR) :
    ∃ c, ∀ x n, f.Outputs x n → ∃ p, bitLen p ≤ bitLen x + c ∧ univM.Outputs p n
theorem K_le_of_outputs (f : PR) : ∃ c, ∀ x n, f.Outputs x n → K n ≤ bitLen x + c
theorem K_le_bitLen : ∃ c, ∀ n, K n ≤ bitLen n + c

def Complex (L n : Nat) : VExpr := notHalts cplxM (PR.pair L n)

theorem complex_refute (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {L n : Nat}
    (h : K n ≤ L) : Provable env (halts cplxM (PR.pair L n))

theorem complex_sound (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) (hC : Consistent env)
    {L n : Nat} (h : Provable env (Complex L n)) : L < K n

theorem complex_irrefutable (env : VEnv) (hS : HaltsSound env) {L n : Nat} (h : L < K n) :
    ¬Provable env (halts cplxM (PR.pair L n))

theorem chaitin (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (hC : Consistent env) :
    ∃ c, ∀ L, c ≤ L → ∀ n, ¬Provable env (Complex L n)

theorem chaitin_independent (env : VEnv) (hwf : env.WF) (hext : natEnv ≤ env) {T : Tables}
    (hT : TablesFor env T) (hS : HaltsSound env) :
    ∃ c, ∀ L, c ≤ L → ∀ n, L < K n →
      ¬Provable env (Complex L n) ∧ ¬Provable env (halts cplxM (PR.pair L n))
```

[`univM_optimal`](Incomplete/UnivPR.lean#L483-L484) and [`K_le_of_outputs`](Incomplete/UnivPR.lean#L257) establish additive invariance up to a constant bit-length overhead over the class of least-zero `PR` machines, with the linear bound `K n ≤ bitLen n + c` ([`K_le_bitLen`](Incomplete/UnivPR.lean#L273)). Because [`prog`](Incomplete/UnivPR.lean#L52) and [`encPR`](Incomplete/TracePR.lean#L29) are injective and `PR` evaluation is deterministic, each program describes at most one number ([`describes_unique`](Incomplete/UnivPR.lean#L211)), leaving fewer than `2 ^ (L + 1)` numbers with `K n ≤ L` ([`K_le_length_lt`](Incomplete/UnivPR.lean#L329-L330)) and making `L < K n` cofinitely true for every `L` ([`K_eventually`](Incomplete/UnivPR.lean#L337)).

`Complex L n` is a computable closed Π₁ sentence expressing `K(n) > L` ([`complex_true_iff`](Incomplete/Chaitin.lean#L43)), whose negation `Complex L n → ⊥` is definitionally `halts cplxM (PR.pair L n)`, backed by the bridge theorem [`uChk_spec`](Incomplete/UnivPR.lean#L437). Typing ([`complex_ty`](Incomplete/Chaitin.lean#L50-L51), [`bcomplex_ty`](Incomplete/Chaitin.lean#L54)), counting, cofinite truth, and adequacy ([`complex_refute`](Incomplete/Chaitin.lean#L69-L70), [`complex_sound`](Incomplete/Chaitin.lean#L78-L79), [`complex_irrefutable`](Incomplete/Chaitin.lean#L83-L84), and the bounded counterparts [`bcomplex_refute`](Incomplete/Chaitin.lean#L88-L89), [`bcomplex_sound`](Incomplete/Chaitin.lean#L94), [`bcomplex_irrefutable`](Incomplete/Chaitin.lean#L98-L99)) all hold for every `L` and `n`. Above the threshold `c`, `K(n) > L` is unprovable for every `L ≥ c` and every `n` ([`chaitin`](Incomplete/Chaitin.lean#L167-L169)), and under `HaltsSound`—or unconditionally in [`chaitin_unconditional`](Incomplete/Chaitin.lean#L192-L195) in Section 1—exact independence holds even intuitionistically for every `L ≥ c` and every `n` with `K(n) > L` ([`chaitin_independent`](Incomplete/Chaitin.lean#L183-L186)). Both have forms taking `HasNat env` and `env.Ordered` in place of `env.WF` and `natEnv ≤ env` ([`chaitin_of_hasNat`](Incomplete/Chaitin.lean#L156-L158), [`chaitin_independent_of_hasNat`](Incomplete/Chaitin.lean#L175-L178)).

**References and related work.** The theorem is due to G. J. Chaitin ("Information-theoretic limitations of formal systems", *Journal of the ACM* 21(3):403–424, 1974). Universality of `univM` over all partial computable functions rests on Kleene's normal form theorem (identifying partial computable functions with least-zero `PR` searches), which is not proved here. In Lean 4, A. Milovanov's [kolmogorov-complexity-lean](https://github.com/AlexeyMilovanov/kolmogorov-complexity-lean) formalizes Kolmogorov complexity on Mathlib over all `Partrec` decompressors, with Chaitin and Kritchman–Raz incompleteness stated over abstract formal-system interfaces; the development here instead fixes one concrete formal theory (`VEnv` / `clEnv`), an explicit Π₁ complexity sentence, consistency as the only hypothesis for unprovability, and a fixed `PR`-search machine class.

### 5. Constructive and bimodal provability logic

Without `dneS`, constructive bounded provability [`BProvN`](Incomplete/Int/Modal.lean#L33) (`□ᵢ := ProvC (bchkT natT)`) pairs with classical bounded provability `BProv` (`□_c := ProvC (bchkT clT)`). Intuitionistic **iGL** with explicit `∧`/`∨` is sound for both bounded and full `VEnv` realizations ([`IModal.iGL_bsound`](Incomplete/Int/Modal.lean#L177-L179), [`IModal.iGL_sound`](Incomplete/Int/Modal.lean#L183-L186)) and refuted on `¬¬□⊥ → □⊥`, `□¬¬□⊥ → □□⊥`, and Leivant's principle by finite Heyting modal algebras ([Modal/Int.lean](Incomplete/Modal/Int.lean)). An unconditional Artin gluing model over `ZFSet` ([Int/Gluing.lean](Incomplete/Int/Gluing.lean)) establishes the disjunction and numerical existence properties and refutes LEM, unboxed letterless Markov, and the raw internalized disjunction property; a purely syntactic (`ZFSet`-free) proof-erasing Friedman $A$-translation ([Int/Friedman.lean](Incomplete/Int/Friedman.lean)) establishes external Σ₁-conservativity, equiconsistency, and Markov's rule; and an internalized certificate compiler inside `bounded natEnv` ([Int/ElimDNEMain.lean](Incomplete/Int/ElimDNEMain.lean), [Int/ElimDNE.lean](Incomplete/Int/ElimDNE.lean)) proves the iterated equiconsistency lock `□_c^n ⊥ ↔ □ᵢ^n ⊥`, internalized Σ₁-conservativity, and formalized boxed Markov:

```lean
noncomputable def BProvN (P : VExpr) : VExpr := ProvC (bchkT natT) P
noncomputable def IModal.brealC (σ : Nat → VExpr) (A : IModal) : VExpr := A.realC (bchkT clT) σ

def PL_nat (A : IModal) : Prop :=
  ∀ σ : Nat → VExpr, (∀ n, BDefEq natEnv [] (σ n) (σ n) (.sort .zero)) →
    BProvable natEnv (A.brealN σ)

def PL_cl_natBox (A : IModal) : Prop :=
  ∀ σ : Nat → VExpr, (∀ n, BDefEq natEnv [] (σ n) (σ n) (.sort .zero)) →
    BProvable clEnv (A.brealN σ)

def PL_cl (A : IModal) : Prop :=
  ∀ σ : Nat → VExpr, (∀ n, BDefEq clEnv [] (σ n) (σ n) (.sort .zero)) →
    BProvable clEnv (A.brealC σ)

theorem bdisj_property {A B : VExpr}
    (hA : BDefEq natEnv [] A A (.sort .zero)) (hB : BDefEq natEnv [] B B (.sort .zero))
    (h : BProvable natEnv (disj A B)) : BProvable natEnv A ∨ BProvable natEnv B

theorem bex_property {P : VExpr} (hP : BDefEq natEnv [nat] P P (.sort .zero))
    (h : BProvable natEnv (ex P)) : ∃ n : Nat, BProvable natEnv (P.inst (lit n))

theorem bnot_lem : ¬BProvable natEnv (disj (BProvN falseS) (neg (BProvN falseS)))
theorem bnot_dne_boxBot : ¬BProvable natEnv (imp (neg (neg (BProvN falseS))) (BProvN falseS))
theorem bnot_internal_dp :
    ∃ A B : VExpr, BDefEq natEnv [] A A (.sort .zero) ∧ BDefEq natEnv [] B B (.sort .zero) ∧
      ¬BProvable natEnv (imp (BProvN (disj A B)) (disj (BProvN A) (BProvN B)))

theorem bsigma_conservative_provC (T : PR) (P : VExpr)
    (h : BProvable clEnv (ProvC T P)) : BProvable natEnv (ProvC T P)
theorem bmarkov_rule_provC (T : PR) (P : VExpr)
    (h : BProvable natEnv (neg (neg (ProvC T P)))) : BProvable natEnv (ProvC T P)

theorem bprov_cl_imp_nat_provC (T : PR) (P : VExpr) :
    BProvable natEnv (imp (BProv (ProvC T P)) (BProvN (ProvC T P)))
theorem bcon_nat_iff_cl : BProvable natEnv (iff (BProv falseS) (BProvN falseS))
theorem bcon_iterated_lock : ∀ n : Nat, BProvable natEnv (iff (iterBProv n falseS) (iterBProvN n falseS))
theorem bmarkov_formalized (P : VExpr) :
    BProvable natEnv (imp (BProvN (neg (neg (BProvN P)))) (BProvN (BProvN P)))

theorem PL_cl_iff_GL (A : IModal) : PL_cl A ↔ Modal.GL A.toModal

theorem strict_fixed_checker_hierarchy :
    ((∀ A : IModal, IModal.iGL A → PL_nat A) ∧ (∃ A : IModal, PL_nat A ∧ ¬IModal.iGL A)) ∧
    ((∀ A : IModal, PL_nat A → PL_cl_natBox A) ∧ (∃ A : IModal, PL_cl_natBox A ∧ ¬PL_nat A))

theorem own_checker_separation :
    (∀ A : IModal, PL_cl A ↔ Modal.GL A.toModal) ∧
    ((∀ A : IModal, IModal.iGL A → PL_nat A) ∧ (∃ A : IModal, PL_nat A ∧ ¬IModal.iGL A)) ∧
    ((∀ A : IModal, IModal.iGL A → PL_cl A) ∧ (∃ A : IModal, PL_cl A ∧ ¬IModal.iGL A)) ∧
    (∃ A : IModal, PL_cl A ∧ ¬PL_nat A) ∧
    (∃ A : IModal, PL_cl A ∧ ¬PL_cl_natBox A)

theorem blem_imp_box2Bot :
    BProvable natEnv (imp (BProvN (disj (BProvN falseS) (neg (BProvN falseS)))) (BProvN (BProvN falseS)))
theorem PL_nat_lem_imp_box2Bot :
    PL_nat (.imp (.box (.or (.box .bot) (.neg (.box .bot)))) (.box (.box .bot)))
theorem not_PL_nat_subset_PL_cl : ∃ A : IModal, PL_nat A ∧ ¬PL_cl A
theorem own_checker_incomparability :
    (∃ A : IModal, PL_nat A ∧ ¬PL_cl A) ∧ (∃ A : IModal, PL_cl A ∧ ¬PL_nat A)

theorem bimodal_ignition_realization :
    let X₀ : VExpr := disj (BProvN falseS) (neg (BProvN falseS))
    let X₁ : VExpr := imp (BProv X₀) (BProvN X₀)
    (∀ n, BProvable natEnv (iff (iterBProv n falseS) (iterBProvN n falseS))) ∧
    BProvable natEnv (iff (BProvN falseS) (BProvN (neg X₀))) ∧
    (BProvable clEnv X₀ ∧ BProvable natEnv (BProv X₀) ∧ ¬BProvable natEnv X₀ ∧ ¬BProvable natEnv (BProvN X₀)) ∧
    (¬BProvable natEnv X₁ ∧ ¬BProvable clEnv X₁)
```

Keeping the constructive checker `bchkT natT` fixed across ambient theories gives the strict universal hierarchy `iGL ⊊ PL_nat ⊊ PL_cl_natBox` ([`strict_fixed_checker_hierarchy`](Incomplete/Int/ElimDNE.lean#L936-L938), with separating letterless witnesses [`strict_modal_separation`](Incomplete/Int/ElimDNE.lean#L1032-L1033)). With each theory using its own checker (`bchkT natT` vs `bchkT clT`), [`own_checker_separation`](Incomplete/Int/ElimDNE.lean#L970-L975) establishes `PL_cl A ↔ Modal.GL A.toModal` ([`PL_cl_iff_GL`](Incomplete/Int/ElimDNE.lean#L909)), `iGL ⊊ PL_nat`, `iGL ⊊ PL_cl`, `PL_cl ⊄ PL_nat` (at `¬¬□⊥ → □⊥`), and `PL_cl ⊄ PL_cl_natBox` (at the letterless formula `□(□⊥ ∨ ¬□⊥)`), showing that extending `natEnv ≤ clEnv` does not justify swapping checkers under boxes. In the reverse direction, the internalized call-by-name 1-track Kleene realizability compiler ([`RealizeObj.ev_sound_obj`](Incomplete/Int/RealizeMain.lean#L1861-L1867)) proves `□ᵢ(□ᵢ⊥ ∨ ¬□ᵢ⊥) → □ᵢ□ᵢ⊥` inside `bounded natEnv` ([`blem_imp_box2Bot`](Incomplete/Int/ElimDNE.lean#L1006-L1007), [`PL_nat_lem_imp_box2Bot`](Incomplete/Int/ElimDNE.lean#L1011-L1012)), while [`not_PL_cl_lem_imp_box2Bot`](Incomplete/Int/ElimDNE.lean#L997-L998) (alongside Leivant's principle [`not_PL_cl_leivant`](Incomplete/Int/ElimDNE.lean#L990-L991)) places that formula outside `PL_cl` (= `GL`). Together these establish `PL_nat ⊄ PL_cl` ([`not_PL_nat_subset_PL_cl`](Incomplete/Int/ElimDNE.lean#L1017)) and full own-checker incomparability `PL_nat ∥ PL_cl` ([`own_checker_incomparability`](Incomplete/Int/ElimDNE.lean#L1022-L1023)). In the bimodal pair `(natEnv, clEnv)`, [`bimodal_ignition_realization`](Incomplete/Int/ElimDNE.lean#L1051-L1052) realizes the three-zone stratification: `□_c` and `□ᵢ` lock together on every iterated consistency rung `□^n ⊥`, yet separate at letterless LEM `X₀ := □ᵢ⊥ ∨ ¬□ᵢ⊥`, leaving `□_c X₀ → □ᵢ X₀` unprovable even in `clEnv`.

#### Mixed checker stacks and transfer

Write `I` for `BProvN` and `C` for `BProv`. Words in [`CheckerStack.stack`](Incomplete/Int/CheckerStack.lean#L41) run from the payload outward, so `[.c, .i]` represents `I(C P)`. For nonempty words, [`CheckerStack.normalize`](Incomplete/Int/CheckerStack.lean#L104-L105) replaces every outer checker by `I` while retaining the innermost checker. This holds inside bounded `natEnv` above **any** sentence `ProvC T P`.

For words u and v, consider the schema `u(P) → v(P)` over all closed propositions P of bounded `natEnv`. The executable test [`CheckerStack.fits`](Incomplete/Int/CheckerStack.lean#L158) decides the schema in both ambient theories ([`CheckerStack.entails_iff`](Incomplete/Int/CheckerStack.lean#L312), [`CheckerStack.classical_entails_iff`](Incomplete/Int/CheckerStack.lean#L316)).

- The empty word compares only with itself.
- Nonempty words compare exactly when depth is nondecreasing and the innermost checker is nondecreasing in the order `I ≤ C`. Thus each positive depth has exactly two uniform equivalence classes ([`CheckerStack.equivalent_iff`](Incomplete/Int/CheckerStack.lean#L329-L331)).
- Two classical instances suffice to establish the full constructive schema ([`CheckerStack.two_tests`](Incomplete/Int/CheckerStack.lean#L321-L323)). Classical consistency `¬C ⊥` detects exactly the depth order with the empty word isolated ([`CheckerStack.consistency_iff`](Incomplete/Int/CheckerStack.lean#L378-L379)). Letterless excluded middle `L = I ⊥ ∨ ¬I ⊥` detects every change from an innermost `C` to an innermost `I`, regardless of the outer words. Neither test can be dropped ([`CheckerStack.tests_irredundant`](Incomplete/Int/CheckerStack.lean#L403-L405)).
- External theoremhood of a nonempty word depends only on its innermost checker ([`CheckerStack.provable_iff`](Incomplete/Int/CheckerStack.lean#L131-L133)). For example, `I P` and `I(I P)` have the same theoremhood status for every P, yet the reverse implication fails at `P = ⊥`.

For `T(P) = C P → I P`, the Friedman translation gives a sharp uniform bound. The constructive theory proves **`T(T(P))` for every P** ([`CheckerStack.transfer_twice`](Incomplete/Int/CheckerStack.lean#L346)). More generally, it proves transfer at any implication `ProvC S P → ProvC U Q` ([`bprov_cl_imp_nat_checker_imp`](Incomplete/Int/CheckerTransfer.lean#L194-L195)). The translation uses the entire implication as its answer proposition. An actual certificate introduces the translated premise, and the translated conclusion extracts into the answer. The two checking codes and quoted expressions may differ. Consequently, implications between nonempty stacks agree pointwise in both theories ([`CheckerStack.imp_conservative`](Incomplete/Int/CheckerStack.lean#L369-L371)).

One transfer can still fail. At L, `T(L) ↔ I(I ⊥)` holds constructively ([`CheckerStack.transfer_lemBot`](Incomplete/Int/CheckerStack.lean#L423)), and `T(L)` is unprovable even classically ([`CheckerStack.transfer_sharp`](Incomplete/Int/CheckerStack.lean#L437-L438)). For a fixed closed proposition P, provability of `T(P)` is exactly the condition for replacing **all** checkers in every word on P by `I` ([`CheckerStack.normalize_iff`](Incomplete/Int/CheckerStack.lean#L98-L99)).

## Design

Four architectural choices keep the development compact despite targeting a dependent type theory rather than first-order arithmetic:

- **`Nat` is the only inductive type required.** Propositional connectives, quantifiers, and Leibniz equality are impredicatively encoded in `Prop`, and `0 ≠ succ n` uses large elimination of `Nat` into `Prop`. Base arithmetic ([`natEnv_wf`](Incomplete/NatDeclWF.lean#L103)) is therefore a single inductive declaration added to the empty environment.
- **Kleene normal form separates recursion from search.** Machines are total primitive recursive terms ([`PR`](Incomplete/PR.lean#L18)) paired with one outer `∃ k` search. Every partial recursive function has this shape, while the object theory only ever evaluates total primitive recursive functions on numerals by β- and ι-conversion ([`PR.adequate`](Incomplete/Adequacy.lean#L132-L133)).
- **Gödel numbering is a bijection.** Names, universe levels, expressions, judgments, and 16-rule derivation trees ([`Cert`](Incomplete/Cert.lean#L49)) map bijectively to `Nat` ([`decCert_enc`](Incomplete/Encode.lean#L386), [`encCert_dec`](Incomplete/Encode.lean#L421)). Every natural number is a valid syntactic object, so neither external nor internal proof checkers need well-formedness guards against junk codes.
- **One internal development serves both regimes.** Object-level proof theory in [Incomplete/Obj/](Incomplete/Obj) (equipped with a custom natural-deduction tactic mode for nameless de Bruijn terms) is parameterized over an abstract typing interface ([`ObjEnv`](Incomplete/Obj/Typing.lean#L46)) and checker interface ([`IsChecker`](Incomplete/Obj/Checker.lean#L37)), instantiated once for full `VEnv` typing and once for `BDefEq` to prove internal Σ₁-completeness ([`ok_exists`](Incomplete/Obj/Sigma.lean#L478)) and everything downstream.

## Layout

Every module in [Incomplete/](Incomplete) opens with a docstring summarizing its definitions and proof idea.

- **External arithmetic, proof checking, and 1st incompleteness**: [PR.lean](Incomplete/PR.lean), [Adequacy.lean](Incomplete/Adequacy.lean), [Sentences.lean](Incomplete/Sentences.lean), [Decide.lean](Incomplete/Decide.lean), [Cert.lean](Incomplete/Cert.lean), [Encode.lean](Incomplete/Encode.lean), [CheckPR.lean](Incomplete/CheckPR.lean), [Kleene.lean](Incomplete/Kleene.lean), [Main.lean](Incomplete/Main.lean), [Final.lean](Incomplete/Final.lean), [Rosser.lean](Incomplete/Rosser.lean).
- **Well-formed environments and extensions**: [NatEnv.lean](Incomplete/NatEnv.lean), [NatDeclWF.lean](Incomplete/NatDeclWF.lean), [Extend.lean](Incomplete/Extend.lean), plus concrete extensions with `Eq` and `And` ([EqEnv.lean](Incomplete/EqEnv.lean), [AndEnv.lean](Incomplete/AndEnv.lean)).
- **Bounded fragment and ZF set model**: [Bounded.lean](Incomplete/Bounded.lean), [ZF.lean](Incomplete/ZF.lean), [ZFUniv.lean](Incomplete/ZFUniv.lean), [Model.lean](Incomplete/Model.lean), [ModelSound.lean](Incomplete/ModelSound.lean), [ClEnv.lean](Incomplete/ClEnv.lean), [Unconditional.lean](Incomplete/Unconditional.lean), [BProvLogic.lean](Incomplete/BProvLogic.lean).
- **Standalone modal logic**: [Incomplete/Modal/](Incomplete/Modal) — Hilbert systems **GL** and **iGL** ([Basic.lean](Incomplete/Modal/Basic.lean), [Int.lean](Incomplete/Modal/Int.lean)), Kripke frames ([Kripke.lean](Incomplete/Modal/Kripke.lean)), finite rooted completeness ([Complete.lean](Incomplete/Modal/Complete.lean)), the letterless height tower ([Letterless.lean](Incomplete/Modal/Letterless.lean)), and fixed points of modalized formulas ([FixedPoint.lean](Incomplete/Modal/FixedPoint.lean)).
- **Internalized proof theory**: [Incomplete/Obj/](Incomplete/Obj) — typing and tactics ([Typing.lean](Incomplete/Obj/Typing.lean), [Core.lean](Incomplete/Obj/Core.lean), [Tactic.lean](Incomplete/Obj/Tactic.lean)), symbolic arithmetic and certificate checking ([Checker.lean](Incomplete/Obj/Checker.lean), [BChecker.lean](Incomplete/Obj/BChecker.lean)), internal Σ₁-completeness ([Sigma.lean](Incomplete/Obj/Sigma.lean)), second theorem ([Second.lean](Incomplete/Obj/Second.lean)), Löb and D1–D3 ([Loeb.lean](Incomplete/Obj/Loeb.lean), [Omega.lean](Incomplete/Obj/Omega.lean), [Derivability.lean](Incomplete/Obj/Derivability.lean), [GL.lean](Incomplete/Obj/GL.lean)), and Solovay's walk ([Solovay.lean](Incomplete/Obj/Solovay.lean), [Letterless.lean](Incomplete/Obj/Letterless.lean)).
- **Constructive and bimodal provability logic**: [Incomplete/Int/](Incomplete/Int) — constructive **iGL** soundness and `BProvN` ([Modal.lean](Incomplete/Int/Modal.lean)), Artin gluing model and DP/NEP ([Gluing.lean](Incomplete/Int/Gluing.lean)), external Friedman $A$-translation ([Friedman.lean](Incomplete/Int/Friedman.lean)), constructive–classical bimodal bridge ([Bimodal.lean](Incomplete/Int/Bimodal.lean)), the internalized `elimDNE` certificate compiler ([CertRules.lean](Incomplete/Int/CertRules.lean) through [ElimDNEMain.lean](Incomplete/Int/ElimDNEMain.lean)), the internalized Kleene realizability compiler ([EvalPR.lean](Incomplete/Int/EvalPR.lean) through [RealizeMain.lean](Incomplete/Int/RealizeMain.lean)), modal comparison and ignition ([ElimDNE.lean](Incomplete/Int/ElimDNE.lean)), conservation for checker implications ([CheckerTransfer.lean](Incomplete/Int/CheckerTransfer.lean)), and mixed checker stacks ([CheckerStack.lean](Incomplete/Int/CheckerStack.lean)).
- **Universal machine and Chaitin's incompleteness**: [TracePR.lean](Incomplete/TracePR.lean), [UnivPR.lean](Incomplete/UnivPR.lean), [Chaitin.lean](Incomplete/Chaitin.lean).

## Dependency

[lakefile.toml](lakefile.toml) pins [typhdotcom/lean4lean](https://github.com/typhdotcom/lean4lean) (a fork of [digama0/lean4lean](https://github.com/digama0/lean4lean)) at [`81dcc246046c`](https://github.com/typhdotcom/lean4lean/commit/81dcc246046ce3a579e0ccdbab35a1798c719fd7). Core typing and definitional equality come from upstream; this repository uses three theory-level additions from the fork:

- **Concrete inductive declarations** (`Theory/VEnv.lean`, `Theory/Inductive.lean`, `Theory/Typing/Env.lean`): `VInductDecl.WF`, recursor and iota-rule generation, `VEnv.addInduct`, and the `GeneratedWF` obligation that generated recursors and iota rules are well typed (discharged for `Nat` in [NatDeclWF.lean](Incomplete/NatDeclWF.lean)).
- **Primitive projections and structure η** (`Theory/Typing/Basic.lean`): `VExpr.proj`, `VEnv.inducts`, and the `IsDefEq` rules `projDF`, `projIota`, and `projEta` with their `ProjAllowed` side conditions (included in the full-theory checker in [Cert.lean](Incomplete/Cert.lean) and [ProjRules.lean](Incomplete/ProjRules.lean), and omitted from `BDefEq`).
- **Environment and telescope lemmas** (`Theory/Typing/{EnvLemmas,Projection,Telescope}.lean`): `VEnv.WF.ordered`, `VDecl.WF.le`, `IsDefEq.appN_substT`, and `IsDefEq.lams_beta`.

The proofs do not depend on the fork's kernel verification, runtime-model axioms, or open injectivity assumptions; direct imports are limited to `Lean4Lean.Theory.Typing.{Basic,Env,EnvLemmas,Meta,Projection,Telescope}`. The toolchain is Lean `v4.37.0-rc1` ([lean-toolchain](lean-toolchain)) with `batteries` `v4.37.0-rc1`, matching lean4lean.

## Build and audit

```nu
nix develop -c lake build
nu tasks.nu fmt
nu tasks.nu check
```

Every theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. The certificate checker `Cert.check` and its soundness and completeness depend on no `Classical.choice`; `incomplete_of_wf` and `incomplete_rosser` reach it only through lean4lean's `keptFieldsBy` and `keptLiftBy` and through core's `Char` and `String` lemmas under the numbering of names. Likewise, the external and internalized Friedman translations (`Friedman.friedman_closed`, `ElimDNE.friedman_main_obj`, `bsigma_conservative_provC`, `bprov_cl_imp_nat_provC`, `bcon_iterated_lock`, `bmarkov_formalized`) are purely syntactic (`ZFSet`-free, producing constructive object-level `natEnv` proofs), while their ambient Lean proofs inherit `Classical.choice` transitively through `natEnv_tables` / `String.ofList_injective` and `encExpr` / `Char.ordinal` (as reported by `#print axioms`). `IModal.HMA.sound` depends on no axioms, and the finite Heyting refutations in [Modal/Int.lean](Incomplete/Modal/Int.lean) depend only on `propext`. The codebase contains no `sorry`, `native_decide`, or custom `axiom`.

Markdown links to Lean declarations are managed automatically ([nix/lean-anchors.py](nix/lean-anchors.py)): write single-line `` [`symbol`](Incomplete/File.lean) `` or `[label](Incomplete/File.lean "lean:symbol")` (titles without the `lean:` prefix remain ordinary tooltips on file links). After editing Lean or Markdown sources, run `nu tasks.nu fmt` (`nix fmt`) to refresh `#L` signature spans and table alignment, then `nu tasks.nu check` (`nix flake check`) to verify formatting, symbol spans (`checks.lean-anchors`), and relative file and heading links (`checks.links`). Any other rendered `.lean#...` line link (unmanaged, reference-style, multiline, HTML, or with a query) is rejected; escaped and code-span examples are left as written.

<details>
<summary>Full <code>#print axioms</code> audit script (run with <code>nix develop -c lake env lean --trust=0 &lt;file&gt;</code>)</summary>

```lean
import Incomplete
open Incomplete
#print axioms incomplete_unconditional
#print axioms incomplete_rosser
#print axioms rosser_of_pred
#print axioms rosser_under
#print axioms race
#print axioms solovay_atlas
#print axioms incomplete_rosser'
#print axioms incomplete_of_wf
#print axioms incomplete_of_wf'
#print axioms incomplete_of_check
#print axioms second_incompleteness
#print axioms second_incompleteness'
#print axioms second_incompleteness_of_hasNat
#print axioms con_unprovable
#print axioms con_unprovable_of_hasNat
#print axioms loeb
#print axioms loeb_halts
#print axioms con_unprovable_of_loeb
#print axioms omega_inconsistent
#print axioms omega_inconsistent_exists
#print axioms prov_mp_provable
#print axioms prov_prov_provable
#print axioms loeb_formalized
#print axioms GL_sound
#print axioms iGL_sound
#print axioms fairbot
#print axioms Modal.Kripke.GL_sound
#print axioms Modal.FinModel.GL_sound
#print axioms Modal.GL_complete
#print axioms Modal.GL_iff
#print axioms GL_arith_complete
#print axioms GL_iff_provable
#print axioms Modal.FinModel.forces_iff_lvl
#print axioms Modal.GL_iff_lvl
#print axioms Modal.GL_iff_dec
#print axioms Modal.not_iGL_dne_box
#print axioms Modal.isFixedPoint_fixedPoint
#print axioms Modal.IsFixedPoint.unique
#print axioms Modal.GL_solution_unique
#print axioms fixedPoint_arith_exists
#print axioms fixedPoint_arith
#print axioms godel_iff_con
#print axioms Modal.IsSolution.solve
#print axioms Modal.IsSolution.unique_var
#print axioms solution_arith_exists
#print axioms solution_arith
#print axioms provable_iff_lvl
#print axioms provable_iff_dec
#print axioms tr_iff_lim
#print axioms boxBot_unprovable
#print axioms boxBot_succ_imp_unprovable
#print axioms tr_boxBot_succ_imp
#print axioms con_unprovable_letterless
#print axioms bconsistent
#print axioms bhaltsSound
#print axioms clEnv_wf
#print axioms clEnv_bconsistent
#print axioms clEnv_bhaltsSound
#print axioms GL_iff_bprovable
#print axioms bprovable_iff_lvl
#print axioms bprovable_iff_dec
#print axioms btr_iff_lim
#print axioms bcon_iterated
#print axioms ofBits_bits
#print axioms bits_ofBits
#print axioms bits_length
#print axioms bitLen_ofBits
#print axioms bits_prog
#print axioms describes_unique
#print axioms K_spec
#print axioms isComplex_iff_lt_K
#print axioms K_le_of_outputs
#print axioms K_le_bitLen
#print axioms K_le_length_lt
#print axioms K_eventually
#print axioms not_complex_length_lt
#print axioms isComplex_eventually
#print axioms uChk_spec
#print axioms univM_outputs_iff
#print axioms univM_optimal
#print axioms complex_refute
#print axioms complex_sound
#print axioms complex_irrefutable
#print axioms bcomplex_refute
#print axioms bcomplex_sound
#print axioms bcomplex_irrefutable
#print axioms chaitin
#print axioms chaitin_independent
#print axioms chaitin_of_hasNat
#print axioms chaitin_independent_of_hasNat
#print axioms chaitin_unconditional
#print axioms IModal.HMA.sound
#print axioms IModal.not_iGL_dne_boxBot
#print axioms IModal.not_iGL_markov_boxBot
#print axioms IModal.not_iGL_leivant
#print axioms bloeb_nat
#print axioms IModal.iGL_bsound
#print axioms IModal.iGL_sound
#print axioms Int.bnot_internal_dp_of_dp
#print axioms bdisj_property
#print axioms bex_property
#print axioms bnot_lem
#print axioms bnot_dne_boxBot
#print axioms bnot_internal_dp
#print axioms Friedman.friedman_closed
#print axioms bsigma_conservative_provC
#print axioms bsigma_conservative_bprovN
#print axioms bsigma_conservative_bprov
#print axioms bsigma_conservative_false
#print axioms bmarkov_rule_provC
#print axioms bmarkov_rule_bprovN
#print axioms bprovN_imp_bprov
#print axioms bprov_of_cl
#print axioms bprov_mp_nat
#print axioms bprov_imp_bprovN_bprov
#print axioms bprov_imp_bprov_bprov
#print axioms bhole_dne_boxBot
#print axioms bhole_lem_boxBot
#print axioms bprovN_ne_bprov
#print axioms ElimDNE.friedman_main_obj
#print axioms ElimDNE.bprov_cl_imp_nat_of_extractor
#print axioms bprov_cl_imp_nat_false
#print axioms bprov_cl_imp_nat_provC
#print axioms bprov_cl_imp_nat_bprovN
#print axioms bprov_cl_imp_nat_bprov
#print axioms bcon_nat_iff_cl
#print axioms bcon_iterated_lock
#print axioms bmarkov_formalized
#print axioms PL_cl_iff_GL
#print axioms iGL_subset_PL_nat
#print axioms iGL_subset_PL_cl
#print axioms PL_nat_subset_PL_cl_natBox
#print axioms strict_fixed_checker_hierarchy
#print axioms not_PL_cl_subset_PL_nat
#print axioms not_PL_cl_subset_PL_cl_natBox
#print axioms own_checker_separation
#print axioms not_PL_cl_leivant
#print axioms not_PL_cl_lem_imp_box2Bot
#print axioms RealizeObj.ev_sound_obj
#print axioms blem_imp_box2Bot
#print axioms PL_nat_lem_imp_box2Bot
#print axioms not_PL_nat_subset_PL_cl
#print axioms own_checker_incomparability
#print axioms strict_modal_separation
#print axioms bimodal_ignition_realization
#print axioms ElimDNE.er_ex_eqN_into
#print axioms er_provC_into
#print axioms ElimDNE.er_provC_intro
#print axioms bprov_cl_imp_nat_checker_imp
#print axioms CheckerStack.normalize
#print axioms CheckerStack.normalize_false
#print axioms CheckerStack.normalize_iff
#print axioms CheckerStack.provable_iff
#print axioms CheckerStack.separate
#print axioms CheckerStack.bounds
#print axioms CheckerStack.consistency_test
#print axioms CheckerStack.entails_iff
#print axioms CheckerStack.classical_entails_iff
#print axioms CheckerStack.two_tests
#print axioms CheckerStack.equivalent_iff
#print axioms CheckerStack.transfer_twice
#print axioms CheckerStack.normalize_transfer
#print axioms CheckerStack.transfer_imp
#print axioms CheckerStack.imp_conservative
#print axioms CheckerStack.consistency_iff
#print axioms CheckerStack.tests_irredundant
#print axioms CheckerStack.transfer_of_classical
#print axioms CheckerStack.transfer_lemBot
#print axioms CheckerStack.transfer_sharp
```

</details>

## License

Apache 2.0 ([LICENSE](LICENSE)), matching lean4lean.
