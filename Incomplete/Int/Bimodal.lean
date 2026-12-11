module

public import Incomplete.Int.Modal
public import Incomplete.Int.Gluing
public import Incomplete.Int.Friedman

/-!
# Constructive–classical bimodal bridge inside `natEnv`

This module formalizes the interaction between `BProvN` (`□ᵢ`, bounded provability in `natEnv`)
and `BProv` (`□_c`, bounded provability in `clEnv`) unconditionally inside `BProvable natEnv`:

- `certT_nat_imp_cl`: inside `bounded natEnv`, every bounded `natT`-certificate is also a valid
  `clT`-certificate (the exact same Gödel number `c`, since `clT.consts = (dneName, dneS) :: natT.consts`
  and `dneName ∉ natT.consts`);
- `bprovN_imp_bprov`: `BProvable natEnv (BProvN P →ₒ BProv P)` (`□ᵢ P → □_c P`);
- `bprov_of_cl`: `BProvable clEnv P → BProvable natEnv (BProv P)` (classical necessitation into
  `natEnv`);
- `bprov_mp_nat`: `BProvable natEnv (BProv (A →ₒ B) →ₒ BProv A →ₒ BProv B)` (K for `□_c` inside
  `natEnv`);
- `bprov_imp_bprovN_bprov`: `BProvable natEnv (BProv P →ₒ BProvN (BProv P))` (internal
  $\Sigma_1$-completeness of `□_c` for `□ᵢ`);
- `bprov_imp_bprov_bprov`: `BProvable natEnv (BProv P →ₒ BProv (BProv P))` (D3 for `□_c` inside
  `natEnv`);
- `bprov_cl_sound_ext` / `bprovN_cl_sound_ext` / `bprovN_sound_ext`: unconditional reflection of
  `BProv` and `BProvN`;
- **Constructive holes** (combining `Bimodal` + `Gluing`):
  - `bhole_dne_boxBot`: `BProvable natEnv (BProv (¬ₒ¬ₒBProvN ⊥ →ₒ BProvN ⊥))` while
    `¬BProvable natEnv (¬ₒ¬ₒBProvN ⊥ →ₒ BProvN ⊥)`;
  - `bhole_lem_boxBot`: `BProvable natEnv (BProv (BProvN ⊥ ∨ₒ ¬ₒBProvN ⊥))` while
    `¬BProvable natEnv (BProvN ⊥ ∨ₒ ¬ₒBProvN ⊥)`;
  - `bprovN_ne_bprov`: `BProvable natEnv (BProv dneS)` while `¬BProvable natEnv (BProvN dneS)`.
-/

@[expose] public section

namespace Incomplete
open Lean4Lean Obj PR

namespace Bimodal

/-! ### `bnd ≤ 1` for history-free checker pieces -/

theorem bnd1_bvarC : bnd bvarC ≤ 1 := by unfold bvarC; have := bnd_lookC_le (m := 2) (by omega); obnd
theorem bnd1_sortDFC : bnd sortDFC ≤ 1 := by unfold sortDFC; obnd
theorem bnd1_constEntryC (ci : VConstant) : bnd (constEntryC ci) ≤ 1 := by
  unfold constEntryC constHdC; obnd
theorem bnd1_constDFC : ∀ tbl : List (Name × VConstant), bnd (constDFC tbl) ≤ 1
  | [] => bnd_num_le _ _
  | (_, ci) :: r => by
    have := bnd1_constEntryC ci; have := bnd1_constDFC r; simp only [constDFC]; obnd
theorem bnd1_extraEntryC (d : VDefEq) : bnd (extraEntryC d) ≤ 1 := by unfold extraEntryC; obnd
theorem bnd1_extraC : ∀ rules : List VDefEq, bnd (extraC rules) ≤ 1
  | [] => bnd_num_le _ _
  | d :: r => by
    have := bnd1_extraEntryC d; have := bnd1_extraC r; simp only [extraC]; obnd

section
variable {env : Typing} [E : ObjEnv env]

/-- Finite case split on `r <ₒ lit k` inside `env`. -/
theorem cases_lt_lit :
    ∀ (k : Nat) {Γ : List VExpr} {r Q : VExpr},
      Tm env Γ r → env.HasType Γ Q (.sort .zero) → Thm env Γ (r <ₒ lit k) →
      (∀ t, t < k → Thm env Γ (imp (r =ₒ lit t) Q)) → Thm env Γ Q
  | 0, _, _, _, hr, hQ, hlt, _ => Thm.exfalso (not_lt_zero hr hlt) hQ
  | k + 1, Γ, r, Q, hr, hQ, hlt, f => by
    have hle : Thm env Γ (r ≤ₒ lit k) := le_of_succ_le_succ hr (litTy k) hlt
    have hor := eq_or_lt_of_le hr (litTy k) hle
    refine Thm.disjE (EqNTy hr (litTy k)) (by otype) hQ hor ?_ ?_
    · have fk := (f k (Nat.lt_succ_self k)).weak (A := r =ₒ lit k)
      onorm at fk
      have hh : Thm env ((r =ₒ lit k) :: Γ) (r.lift =ₒ lit k) := by
        have h0 := Thm.hyp (env := env) (Γ := (r =ₒ lit k) :: Γ) .zero
        onorm at h0; exact h0
      exact fk.mp hh
    · refine cases_lt_lit k (weakNat hr) (weakTy hQ)
        (by have h0 := Thm.hyp (env := env) (Γ := (r <ₒ lit k) :: Γ) .zero; onorm at h0; exact h0)
        fun t ht => ?_
      have ft := (f t (Nat.lt_succ_of_lt ht)).weak (A := r <ₒ lit k)
      onorm at ft
      exact ft

/-- Any `PR` code with `bnd p ≤ 1` ignores the second argument in `[c, h]`. -/
theorem ev_bnd1_eq {p : PR} (hb : bnd p ≤ 1) {c h₁ h₂ : VExpr} :
    ev p [c, h₁] = ev p [c, h₂] := by
  rw [ev_take 1 hb [c, h₁], ev_take 1 hb [c, h₂]]
  simp only [List.take_succ_cons, List.take_zero]

/-- Distinct binary numerals are provably distinct inside `env` (without constructing unary `lit`). -/
theorem numT_ne {Γ : List VExpr} {t j : Nat} (hne : t ≠ j) :
    Thm env Γ (neg (numT t =ₒ numT j)) := by
  have hev : Thm env Γ (ev (notz (eqz (numC t) (numC j))) [] =ₒ zero) := by
    have h1 := ev_lits (env := env) (Γ := Γ) (notz (eqz (numC t) (numC j))) []
    simp only [eval_notz, eval_eqz, eval_numC, List.map_nil] at h1
    rw [ite_eq_right hne] at h1
    exact h1
  ointro heq
  have hev' := hev.weak (A := numT t =ₒ numT j); onorm at hev'
  have h0 : Thm env ((numT t =ₒ numT j) :: Γ) (ev (eqz (numC t) (numC j)) [] =ₒ zero) := by
    refine ev_eqz_of_eq .nil ?_
    rw [ev_numC_ctx, ev_numC_ctx]
    exact heq
  unfold notz at hev'
  orw [ev_ifz_zero rfl .nil h0] at hev'
  exact Thm.absurd (succ_ne_zero Obj.zeroTy) hev'

/-- `eqz a (numC m)` equals `0` implies `ev a l = numT m`. -/
theorem eqz_numC_zero {Γ : List VExpr} {a : PR} {m : Nat} {l : List VExpr} (hl : Tms env Γ l)
    (h : Thm env Γ (ev (eqz a (numC m)) l =ₒ zero)) :
    Thm env Γ (ev a l =ₒ numT m) := by
  have h1 := eqz_zero hl h
  rwa [ev_numC_ctx] at h1

/-- Abstract single-entry step for `ev_constDFC_nat_imp_cl`, keeping all codes/numbers opaque. -/
theorem ev_constDFC_cons_step {Γ : List VExpr} {c h : VExpr}
    {pNat pDneEntry pEntry pRest : PR} {kDne kNm : Nat}
    (hc : Tm env Γ c) (hh : Tm env Γ h) (hne : kNm ≠ kDne)
    (hnat : Thm env Γ (ev pNat [c, h] =ₒ zero))
    (h0 : Thm env Γ (ev (ifz (eqz (fldC 1 xC) (numC kNm)) pEntry pRest) [c, h] =ₒ zero))
    (hrest : ∀ {Δ : List VExpr} {c' h' : VExpr}, Tm env Δ c' → Tm env Δ h' →
      Thm env Δ (ev pNat [c', h'] =ₒ zero) →
      Thm env Δ (ev pRest [c', h'] =ₒ zero) →
      Thm env Δ (ev (ifz (eqz (fldC 1 xC) (numC kDne)) pDneEntry pNat) [c', h'] =ₒ zero)) :
    Thm env Γ (ev (ifz (eqz (fldC 1 xC) (numC kDne)) pDneEntry pNat) [c, h] =ₒ zero) := by
  let A1 := ev (eqz (fldC 1 xC) (numC kNm)) [c, h] =ₒ zero
  let A2 := ev (eqz (fldC 1 xC) (numC kDne)) [c.lift, h.lift] =ₒ zero
  let E1 := ∃ₒ m, ev (eqz (fldC 1 xC) (numC kNm)) [c.lift, h.lift] =ₒ S m
  let E2 := ∃ₒ m, ev (eqz (fldC 1 xC) (numC kDne)) [c.lift.lift, h.lift.lift] =ₒ S m
  ocases (zero_or_succ (n := ev (eqz (fldC 1 xC) (numC kNm)) [c, h]) (by otype)) with hz hs
  · have hnat1 := hnat.weak (A := A1); onorm at hnat1
    have hfld := eqz_numC_zero (by otype) hz
    ocases (zero_or_succ (n := ev (eqz (fldC 1 xC) (numC kDne)) [c.lift, h.lift]) (by otype)) with hz2 hs2
    · oexfalso
      have hfld' := hfld.weak (A := A2); onorm at hfld'
      have hfld2 := eqz_numC_zero (by otype) hz2
      have heq : Thm env (A2 :: A1 :: Γ) (numT kNm =ₒ numT kDne) := by
        orw [← hfld', hfld2]
      exact (numT_ne hne).mp heq
    · ocases hs2 with m hm
      have hnat3 := ((hnat1.weak (A := E2)).weak (A := nat)).weak
        (A := ev (eqz (fldC 1 xC) (numC kDne)) [c.lift.lift.lift, h.lift.lift.lift] =ₒ S (.bvar 0))
      onorm at hnat3
      orw [ev_ifz_succ rfl (by otype) (by otype) hm]
      exact hnat3
  · ocases hs with m hm
    have hnat3 := ((hnat.weak (A := E1)).weak (A := nat)).weak
      (A := ev (eqz (fldC 1 xC) (numC kNm)) [c.lift.lift, h.lift.lift] =ₒ S (.bvar 0))
    onorm at hnat3
    have h03 := ((h0.weak (A := E1)).weak (A := nat)).weak
      (A := ev (eqz (fldC 1 xC) (numC kNm)) [c.lift.lift, h.lift.lift] =ₒ S (.bvar 0))
    onorm at h03
    orw [ev_ifz_succ rfl (by otype) (by otype) hm] at h03
    exact hrest (by otype) (by otype) hnat3 h03

/-- `constDFC natT.consts = 0` implies `constDFC clT.consts = 0` at `[c, h]`. -/
theorem ev_constDFC_nat_imp_cl {Γ : List VExpr} {c h : VExpr} (hc : Tm env Γ c) (hh : Tm env Γ h)
    (hn : Thm env Γ (ev (constDFC natT.consts) [c, h] =ₒ zero)) :
    Thm env Γ (ev (constDFC clT.consts) [c, h] =ₒ zero) := by
  have hstep : ∀ (tbl : List (Name × VConstant)) {Δ : List VExpr} {c h : VExpr},
      Tm env Δ c → Tm env Δ h →
      (∀ e ∈ tbl, encName e.1 ≠ encName dneName) →
      Thm env Δ (ev (constDFC natT.consts) [c, h] =ₒ zero) →
      Thm env Δ (ev (constDFC tbl) [c, h] =ₒ zero) →
      Thm env Δ (ev (constDFC clT.consts) [c, h] =ₒ zero) := by
    intro tbl
    induction tbl with
    | nil =>
      intro Δ c h hc hh _ _ h0
      simp only [constDFC] at h0
      rw [ev_num] at h0
      exact Thm.exfalso (Thm.absurd (succ_ne_zero Obj.zeroTy) h0) (by otype)
    | cons entry rest ih =>
      intro Δ c h hc hh hall hnat h0
      obtain ⟨nm, ci⟩ := entry
      exact ev_constDFC_cons_step (pNat := constDFC natT.consts)
        (pDneEntry := constEntryC ⟨0, dneS⟩) (pEntry := constEntryC ci) (pRest := constDFC rest)
        (kDne := encName dneName) (kNm := encName nm)
        hc hh (hall (nm, ci) (.head _)) hnat h0
        fun hc' hh' hnat' hrest' => ih hc' hh' (fun e he => hall e (.tail _ he)) hnat' hrest'
  exact hstep natT.consts hc hh (fun e he h =>
    (by simp [natT, dneName] : ∀ e ∈ natT.consts, e.1 ≠ dneName) e he
      (by rw [← decName_enc e.1, h, decName_enc])) hn hn

/-- Helper for lifting a history-free `andz q r` prefix from `H₁` to `H₂`. -/
theorem lift_andz_bnd1 {Γ : List VExpr} {q r : PR} (hq : bnd q ≤ 1) {c h₁ h₂ : VExpr}
    (hc : Tm env Γ c) (hh₁ : Tm env Γ h₁) (hh₂ : Tm env Γ h₂)
    (h : Thm env Γ (ev (andz q r) [c, h₁] =ₒ zero))
    (hr : Thm env Γ (ev r [c, h₁] =ₒ zero) → Thm env Γ (ev r [c, h₂] =ₒ zero)) :
    Thm env Γ (ev (andz q r) [c, h₂] =ₒ zero) := by
  have hl₁ : Tms env Γ [c, h₁] := by otype
  have hl₂ : Tms env Γ [c, h₂] := by otype
  obtain ⟨h1, h2⟩ := andz_zero hl₁ h
  rw [ev_bnd1_eq hq (h₂ := h₂)] at h1
  exact ev_andz_zero rfl hl₂ h1 (hr h2)

/-- Helper for lifting `histAt p` from `natT` to `clT` using strong IH and `leafT`. -/
theorem lift_histAt {Γ : List VExpr} {p : PR} (hp : bnd p ≤ 1) {t : Nat} (ht : 0 < t)
    {x c Hn Hc Hl : VExpr} (hx : Tm env Γ x) (hc : Tm env Γ c)
    (hHn : Hn = hist (certStep natT (fun _ => true)) c)
    (hHc : Hc = hist (certStep clT (fun _ => true)) c)
    (hHl : Hl = hist leafStep c)
    (heq : Thm env Γ (c =ₒ add (mul (lit 16) x) (lit t)))
    (hle : Thm env Γ (ev p [c, Hn] ≤ₒ x))
    (hih : Thm env Γ (∀ₒ m, m <ₒ c.lift →ₒ
      certT natT (fun _ => true) m =ₒ zero →ₒ leafT m =ₒ zero →ₒ
      certT clT (fun _ => true) m =ₒ zero))
    (hn : Thm env Γ (ev (histAt p) [c, Hn] =ₒ zero))
    (hl : Thm env Γ (ev (histAt p) [c, Hl] =ₒ zero)) :
    Thm env Γ (ev (histAt p) [c, Hc] =ₒ zero) := by
  subst hHn hHc hHl
  let m := ev p [c, hist (certStep natT (fun _ => true)) c]
  have hm : Tm env Γ m := by otype
  have hlt_xc : Thm env Γ (x <ₒ c) := by
    obtain ⟨t', rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
    orw [heq]
    exact lt_tag (by decide) hx (litTy t')
  have hlt : Thm env Γ (m <ₒ c) := lt_of_le_of_lt hm hx hc hle hlt_xc
  have hmn : Thm env Γ (certT natT (fun _ => true) m =ₒ zero) := by
    have ha := histAt_cert (T := natT) (R := fun _ => true) (p := p) hc (Thm.refl hm) hm hlt
    orw [ha] at hn
    exact hn
  have hml : Thm env Γ (leafT m =ₒ zero) := by
    have he1 : Thm env Γ (ev p [c, hist leafStep c] =ₒ m) := by
      rw [ev_bnd1_eq hp (h₂ := hist (certStep natT (fun _ => true)) c)]; exact Thm.refl hm
    have ha : Thm env Γ (ev (histAt p) [c, hist leafStep c] =ₒ leafT m) := by
      orw [ev_histAt hc (by otype), he1]
      exact nth_hist_lt bnd_leafStep hm hc hlt
    orw [ha] at hl
    exact hl
  have hmc : Thm env Γ (certT clT (fun _ => true) m =ₒ zero) := by
    have h1 := Thm.allE hih hm
    onorm at h1
    exact ((h1.mp hlt).mp hmn).mp hml
  have he2 : Thm env Γ (ev p [c, hist (certStep clT (fun _ => true)) c] =ₒ m) := by
    rw [ev_bnd1_eq hp (h₂ := hist (certStep natT (fun _ => true)) c)]; exact Thm.refl hm
  orw [histAt_cert (T := clT) (R := fun _ => true) (p := p) hc he2 hm hlt, hmc]

/-- Dispatch step for a known tag `t < 16` with generalized `n, x, Hn, Hc, Hl`. -/
theorem certT_nat_imp_cl_tag {Γ : List VExpr} {t : Nat} (ht : t < 16)
    {n x Hn Hc Hl : VExpr} (hnT : Tm env Γ n) (hxT : Tm env Γ x)
    (hHnT : Tm env Γ Hn) (hHcT : Tm env Γ Hc) (hHlT : Tm env Γ Hl)
    (hHn : Hn = hist (certStep natT (fun _ => true)) n)
    (hHc : Hc = hist (certStep clT (fun _ => true)) n)
    (hHl : Hl = hist leafStep n)
    (hnt : Thm env Γ (n =ₒ add (mul (lit 16) x) (lit t)))
    (hih : Thm env Γ (∀ₒ m, m <ₒ n.lift →ₒ
      certT natT (fun _ => true) m =ₒ zero →ₒ leafT m =ₒ zero →ₒ
      certT clT (fun _ => true) m =ₒ zero))
    (hn_step : Thm env Γ (ev (ruleC natT t) [n, Hn] =ₒ zero))
    (hl_step : Thm env Γ (ev (leafRule t) [n, Hl] =ₒ zero)) :
    Thm env Γ (ev (ruleC clT t) [n, Hc] =ₒ zero) := by
  have hX : Thm env Γ (ev xC [n, Hn] =ₒ x) := by
    simp only [xC]; orw [ev_divC, ← div_eq, hnt]
    exact div_tag (by decide) hxT (litTy t) (lit_lt ht)
  have hfld_le : ∀ i, Thm env Γ (ev (fldC i xC) [n, Hn] ≤ₒ x) :=
    fun i => by orw [ev_fldC, hX]; exact fldT_le i hxT
  have hrest_le : ∀ i, Thm env Γ (ev (restC i xC) [n, Hn] ≤ₒ x) :=
    fun i => by orw [ev_restC, hX]; exact restT_le i hxT
  match t, ht with
  | 0, _ =>
    simp only [ruleC] at hn_step ⊢
    rw [ev_bnd1_eq bnd1_bvarC (h₂ := Hn)]
    exact hn_step
  | 1, _ =>
    simp only [ruleC, leafRule] at hn_step hl_step ⊢
    unfold symmC at hn_step ⊢
    refine lift_andz_bnd1 (by obnd) hnT hHnT hHcT hn_step fun hr => ?_
    exact lift_histAt (by obnd) (by decide) hxT hnT hHn hHc hHl hnt (hrest_le 1) hih hr hl_step
  | 2, _ =>
    simp only [ruleC, leafRule] at hn_step hl_step ⊢
    unfold transC at hn_step ⊢
    obtain ⟨hl1, hl2⟩ := andz_zero (by otype) hl_step
    refine lift_andz_bnd1 (by obnd) hnT hHnT hHcT hn_step fun hr =>
      lift_andz_bnd1 (by obnd) hnT hHnT hHcT hr fun hr => ?_
    obtain ⟨hn1, hn2⟩ := andz_zero (by otype) hr
    exact ev_andz_zero rfl (by otype)
      (lift_histAt (by obnd) (by decide) hxT hnT hHn hHc hHl hnt (hfld_le 2) hih hn1 hl1)
      (lift_histAt (by obnd) (by decide) hxT hnT hHn hHc hHl hnt (hrest_le 3) hih hn2 hl2)
  | 3, _ =>
    simp only [ruleC] at hn_step ⊢
    rw [ev_bnd1_eq bnd1_sortDFC (h₂ := Hn)]
    exact hn_step
  | 4, _ =>
    simp only [ruleC] at hn_step ⊢
    rw [ev_bnd1_eq (bnd1_constDFC natT.consts) (h₂ := Hc)] at hn_step
    exact ev_constDFC_nat_imp_cl hnT hHcT hn_step
  | 5, _ =>
    simp only [ruleC, leafRule] at hn_step hl_step ⊢
    unfold appDFC at hn_step ⊢
    obtain ⟨hl1, hl2⟩ := andz_zero (by otype) hl_step
    refine lift_andz_bnd1 (by have := bnd_instC; obnd) hnT hHnT hHcT hn_step fun hr =>
      lift_andz_bnd1 (by obnd) hnT hHnT hHcT hr fun hr =>
      lift_andz_bnd1 (by obnd) hnT hHnT hHcT hr fun hr => ?_
    obtain ⟨hn1, hn2⟩ := andz_zero (by otype) hr
    exact ev_andz_zero rfl (by otype)
      (lift_histAt (by obnd) (by decide) hxT hnT hHn hHc hHl hnt (hfld_le 7) hih hn1 hl1)
      (lift_histAt (by obnd) (by decide) hxT hnT hHn hHc hHl hnt (hrest_le 8) hih hn2 hl2)
  | 6, _ =>
    simp only [ruleC, leafRule] at hn_step hl_step ⊢
    unfold lamDFC at hn_step ⊢
    obtain ⟨hl1, hl2⟩ := andz_zero (by otype) hl_step
    refine lift_andz_bnd1 (by obnd) hnT hHnT hHcT hn_step fun hr =>
      lift_andz_bnd1 (by obnd) hnT hHnT hHcT hr fun hr =>
      lift_andz_bnd1 (by obnd) hnT hHnT hHcT hr fun hr => ?_
    obtain ⟨hn1, hn2⟩ := andz_zero (by otype) hr
    exact ev_andz_zero rfl (by otype)
      (lift_histAt (by obnd) (by decide) hxT hnT hHn hHc hHl hnt (hfld_le 7) hih hn1 hl1)
      (lift_histAt (by obnd) (by decide) hxT hnT hHn hHc hHl hnt (hrest_le 8) hih hn2 hl2)
  | 7, _ =>
    simp only [ruleC, leafRule] at hn_step hl_step ⊢
    unfold forallEDFC at hn_step ⊢
    obtain ⟨_, hlc⟩ := andz_zero (by otype) hl_step
    obtain ⟨hl1, hl2⟩ := andz_zero (by otype) hlc
    refine lift_andz_bnd1 (by obnd) hnT hHnT hHcT hn_step fun hr =>
      lift_andz_bnd1 (by obnd) hnT hHnT hHcT hr fun hr =>
      lift_andz_bnd1 (by obnd) hnT hHnT hHcT hr fun hr => ?_
    obtain ⟨hn1, hn2⟩ := andz_zero (by otype) hr
    exact ev_andz_zero rfl (by otype)
      (lift_histAt (by obnd) (by decide) hxT hnT hHn hHc hHl hnt (hfld_le 7) hih hn1 hl1)
      (lift_histAt (by obnd) (by decide) hxT hnT hHn hHc hHl hnt (hrest_le 8) hih hn2 hl2)
  | 8, _ =>
    simp only [ruleC, leafRule] at hn_step hl_step ⊢
    unfold defeqDFC at hn_step ⊢
    obtain ⟨hl1, hl2⟩ := andz_zero (by otype) hl_step
    refine lift_andz_bnd1 (by obnd) hnT hHnT hHcT hn_step fun hr =>
      lift_andz_bnd1 (by obnd) hnT hHnT hHcT hr fun hr =>
      lift_andz_bnd1 (by obnd) hnT hHnT hHcT hr fun hr => ?_
    obtain ⟨hn1, hn2⟩ := andz_zero (by otype) hr
    exact ev_andz_zero rfl (by otype)
      (lift_histAt (by obnd) (by decide) hxT hnT hHn hHc hHl hnt (hfld_le 4) hih hn1 hl1)
      (lift_histAt (by obnd) (by decide) hxT hnT hHn hHc hHl hnt (hrest_le 5) hih hn2 hl2)
  | 9, _ =>
    simp only [ruleC, leafRule] at hn_step hl_step ⊢
    unfold betaC at hn_step ⊢
    obtain ⟨hl1, hl2⟩ := andz_zero (by otype) hl_step
    refine lift_andz_bnd1 (by have := bnd_instC; obnd) hnT hHnT hHcT hn_step fun hr =>
      lift_andz_bnd1 (by obnd) hnT hHnT hHcT hr fun hr =>
      lift_andz_bnd1 (by obnd) hnT hHnT hHcT hr fun hr => ?_
    obtain ⟨hn1, hn2⟩ := andz_zero (by otype) hr
    exact ev_andz_zero rfl (by otype)
      (lift_histAt (by obnd) (by decide) hxT hnT hHn hHc hHl hnt (hfld_le 5) hih hn1 hl1)
      (lift_histAt (by obnd) (by decide) hxT hnT hHn hHc hHl hnt (hrest_le 6) hih hn2 hl2)
  | 10, _ =>
    simp only [ruleC, leafRule] at hn_step hl_step ⊢
    unfold etaC at hn_step ⊢
    refine lift_andz_bnd1 (by have := bnd_liftC; obnd) hnT hHnT hHcT hn_step fun hr =>
      lift_andz_bnd1 (by obnd) hnT hHnT hHcT hr fun hr => ?_
    exact lift_histAt (by obnd) (by decide) hxT hnT hHn hHc hHl hnt (hrest_le 4) hih hr hl_step
  | 11, _ =>
    simp only [ruleC, leafRule] at hn_step hl_step ⊢
    unfold proofIrrelC at hn_step ⊢
    obtain ⟨hl12, hl3⟩ := andz_zero (by otype) hl_step
    obtain ⟨hl1, hl2⟩ := andz_zero (by otype) hl12
    refine lift_andz_bnd1 (by obnd) hnT hHnT hHcT hn_step fun hr =>
      lift_andz_bnd1 (by obnd) hnT hHnT hHcT hr fun hr =>
      lift_andz_bnd1 (by obnd) hnT hHnT hHcT hr fun hr =>
      lift_andz_bnd1 (by obnd) hnT hHnT hHcT hr fun hr => ?_
    obtain ⟨hn1, hn23⟩ := andz_zero (by otype) hr
    obtain ⟨hn2, hn3⟩ := andz_zero (by otype) hn23
    exact ev_andz_zero rfl (by otype)
      (lift_histAt (by obnd) (by decide) hxT hnT hHn hHc hHl hnt (hfld_le 4) hih hn1 hl1)
      (ev_andz_zero rfl (by otype)
        (lift_histAt (by obnd) (by decide) hxT hnT hHn hHc hHl hnt (hfld_le 5) hih hn2 hl2)
        (lift_histAt (by obnd) (by decide) hxT hnT hHn hHc hHl hnt (hrest_le 6) hih hn3 hl3))
  | 12, _ =>
    simp only [ruleC] at hn_step ⊢
    rw [show clT.rules = natT.rules from rfl,
      ev_bnd1_eq (bnd1_extraC natT.rules) (h₂ := Hn)]
    exact hn_step
  | 13, _ | 14, _ | 15, _ =>
    simp only [leafRule] at hl_step
    rw [ev_num] at hl_step
    exact Thm.exfalso (Thm.absurd (succ_ne_zero Obj.zeroTy) hl_step) (by otype)
  | _ + 16, ht => exact absurd ht (by omega)

/-- Step of `certT_nat_imp_cl` over an arbitrary context `Γ` and term `c`. -/
theorem certT_nat_imp_cl_step {Γ : List VExpr} {c : VExpr} (hc : Tm env Γ c)
    (ih : Thm env Γ (∀ₒ m, m <ₒ c.lift →ₒ
      certT natT (fun _ => true) m =ₒ zero →ₒ leafT m =ₒ zero →ₒ
      certT clT (fun _ => true) m =ₒ zero))
    (hn : Thm env Γ (certT natT (fun _ => true) c =ₒ zero))
    (hl : Thm env Γ (leafT c =ₒ zero)) :
    Thm env Γ (certT clT (fun _ => true) c =ₒ zero) := by
  have hdm := div_mod_spec (k := 16) (by decide) hc
  ocases hdm with heq hlt16
  refine cases_lt_lit 16 (by otype) (by otype) hlt16 fun t ht => ?_
  ointro hrt
  have heq := heq.weak (A := mod 16 c =ₒ lit t); onorm at heq
  have ih := ih.weak (A := mod 16 c =ₒ lit t); onorm at ih
  have hn := hn.weak (A := mod 16 c =ₒ lit t); onorm at hn
  have hl := hl.weak (A := mod 16 c =ₒ lit t); onorm at hl
  have hct : Thm env ((mod 16 c =ₒ lit t) :: Γ)
      (VExpr.liftN 1 c =ₒ add (mul (lit 16) (div 16 (VExpr.liftN 1 c))) (lit t)) :=
    Thm.trans (by otype) (by otype) (by otype) heq (by orw [hrt])
  generalize hng : VExpr.liftN 1 c = n at hct ih hn hl ⊢
  have hnT : Tm env ((mod 16 c =ₒ lit t) :: Γ) n := by subst hng; otype
  generalize hxg : div 16 n = x at hct
  have hxT : Tm env ((mod 16 c =ₒ lit t) :: Γ) x := by subst hxg; otype
  generalize hHn : hist (certStep natT (fun _ => true)) n = Hn
  have hHnT : Tm env ((mod 16 c =ₒ lit t) :: Γ) Hn := by subst hHn; otype
  generalize hHc : hist (certStep clT (fun _ => true)) n = Hc
  have hHcT : Tm env ((mod 16 c =ₒ lit t) :: Γ) Hc := by subst hHc; otype
  generalize hHl : hist leafStep n = Hl
  have hHlT : Tm env ((mod 16 c =ₒ lit t) :: Γ) Hl := by subst hHl; otype
  have hmod_n : Thm env ((mod 16 c =ₒ lit t) :: Γ) (ev (modC 16 (var 0)) [n, Hn] =ₒ lit t) := by
    orw [ev_modC, ← mod_eq, hct]; exact mod_tag (by decide) hxT (litTy t) (lit_lt ht)
  have hmod_c : Thm env ((mod 16 c =ₒ lit t) :: Γ) (ev (modC 16 (var 0)) [n, Hc] =ₒ lit t) := by
    orw [ev_modC, ← mod_eq, hct]; exact mod_tag (by decide) hxT (litTy t) (lit_lt ht)
  have hn_step : Thm env ((mod 16 c =ₒ lit t) :: Γ) (ev (ruleC natT t) [n, Hn] =ₒ zero) := by
    have hs := ev_certStep (T := natT) (R := fun _ => true) ht (by otype) hmod_n
    have hce := certT_eq (T := natT) (R := fun _ => true) hnT
    rw [hHn] at hce
    orw [hce, hs] at hn
    exact hn
  have hl_step : Thm env ((mod 16 c =ₒ lit t) :: Γ) (ev (leafRule t) [n, Hl] =ₒ zero) := by
    have hs := ev_leafStep_tag ht hxT hHlT
    orw [← hct] at hs
    have hle := leafT_eq hnT
    rw [hHl] at hle
    orw [hle, hs] at hl
    exact hl
  have hgoal := certT_nat_imp_cl_tag ht hnT hxT hHnT hHcT hHlT hHn.symm hHc.symm hHl.symm hct ih hn_step hl_step
  have hs := ev_certStep (T := clT) (R := fun _ => true) ht (by otype) hmod_c
  have hce := certT_eq (T := clT) (R := fun _ => true) hnT
  rw [hHc] at hce
  orw [hce, hs, hgoal]

/-- **Every bounded `natT`-certificate is also a `clT`-certificate**, proved inside `env`. -/
theorem certT_nat_imp_cl :
    Thm env [] (∀ₒ c, certT natT (fun _ => true) c =ₒ zero →ₒ leafT c =ₒ zero →ₒ
      certT clT (fun _ => true) c =ₒ zero) := by
  osind
  ointro ih
  ointro hn
  ointro hl
  have ih := (ih.weak (A := certT natT (fun _ => true) (.bvar 1) =ₒ zero)).weak
    (A := leafT (.bvar 2) =ₒ zero)
  onorm at ih
  have hn := hn.weak (A := leafT (.bvar 2) =ₒ zero)
  onorm at hn
  exact certT_nat_imp_cl_step (c := .bvar 3) (by otype) ih hn hl

/-- `bchkT clT` supports modus ponens (`MpT`) inside ANY `ObjEnv` (in particular `bounded natEnv`). -/
theorem mpT_bchk_cl : MpT env (bchkT clT) := by
  intro Δ A B c₁ c₂ hB hc₁ hc₂ h₁ h₂
  obtain ⟨k₁, l₁⟩ := (bprf_iff (by otype) hc₁).1 h₁
  obtain ⟨k₂, l₂⟩ := (bprf_iff (by otype) hc₂).1 h₂
  have hp : Tm env Δ (fldT 1 (jT c₁)) := by otype
  have hq : Tm env Δ (fldT 1 (jT c₂)) := by otype
  refine (bprf_iff (by otype) (mpTTy hp hq hc₁ hc₂)).2 ⟨prf_mpT hB hc₁ hc₂ k₁ k₂, ?_⟩
  unfold Obj.mpT
  exact leafT_appT Obj.zeroTy (by otype) (by otype) hp hp hq hq hc₁ hc₂ l₁ l₂

end

end Bimodal

/-! ### Unconditional Bimodal Theorems in `BProvable natEnv` -/

open Bimodal

/-- **Internalized inclusion `□ᵢ P → □_c P`**: inside `BProvable natEnv`, every bounded `natEnv`
proof of `P` is a bounded `clEnv` proof of `P` (with the exact same certificate). -/
theorem bprovN_imp_bprov (P : VExpr) : BProvable natEnv (imp (BProvN P) (BProv P)) := by
  show Thm (bounded natEnv) [] (imp (ProvC (bchkT natT) P) (ProvC (bchkT clT) P))
  ointro h
  unfold ProvC at h
  ocases h with hc
  generalize hΔ : [prf (bchkT natT) (numT (encExpr P)) (.bvar 0) =ₒ zero, nat, ProvC (bchkT natT) P] = Δ at hc ⊢
  have hkT : Tm (bounded natEnv) Δ (.bvar 1) := by subst hΔ; otype
  obtain ⟨k, l⟩ := (bprf_iff (T := natT) (by otype) hkT).1 hc
  obtain ⟨hcert, hj⟩ := prfT_inv (by otype) hkT k
  have hcl_cert : Thm (bounded natEnv) Δ (certT clT (fun _ => true) (.bvar 1) =ₒ zero) := by
    have h1 := Thm.allE (certT_nat_imp_cl (env := bounded natEnv)).weak0 hkT
    onorm at h1
    exact (h1.mp hcert).mp l
  have hprf_cl : Thm (bounded natEnv) Δ (prfT clT (numT (encExpr P)) (.bvar 1) =ₒ zero) :=
    prfT_of_cert (by otype) hkT (by otype) hcl_cert hj
  exact prov_intro hkT ((bprf_iff (T := clT) (by otype) hkT).2 ⟨hprf_cl, l⟩)

/-- Abstract helper: any concrete witness `k` with `T(⌜P⌝, k) = 0` yields `ProvC T P`. -/
theorem provC_of_witness {env : Typing} [ObjEnv env] {T : PR} {f : Nat → Nat → Nat}
    (hf : Computes2 T f) {P : VExpr} {k : Nat} (hk : f (encExpr P) k = 0) :
    Thm env [] (ProvC T P) := by
  have h1 := ev_lits (env := env) (Γ := []) T [encExpr P, k]
  rw [hf] at h1
  simp only [List.getD_cons_zero, List.getD_cons_succ, hk, lit_zero, List.map_cons, List.map_nil] at h1
  have h2 := prf_congr (T := T) (by otype) (by otype) (by otype)
    (Thm.symm (by otype) (by otype) (numT_lit (encExpr P))) h1
  have h3 := prf_congr_c (T := T) (by otype) (by otype) (by otype)
    (Thm.symm (by otype) (by otype) (numT_lit k)) h2
  exact prov_intro (by otype) h3

/-- Abstract helper: `ProvC T₂ P → ProvC T₁ (ProvC T₂ P)` for any checker `T₁` and any `T₂` with `bnd T₂ ≤ 2`. -/
theorem provC_imp_provC_provC {env : Typing} [ObjEnv env] {T₁ T₂ : PR}
    (hT₁ : IsChecker env T₁) (hb₂ : bnd T₂ ≤ 2) (P : VExpr) :
    Thm env [] (imp (ProvC T₂ P) (ProvC T₁ (ProvC T₂ P))) := by
  obtain ⟨z, s, hA⟩ := hT₁.allH
  obtain ⟨τ, hτ⟩ := ok_exists hA hT₁ (provMC T₂ P) 2
  have hG : Thm env []
      (allN 2 (imp ((valF (provMC T₂ P) 2).inst zero 0) (ProvC T₂ P))) := by
    rw [valF_fin_eq]
    exact allN_intro (env := env) 2 (Γ := [])
      (gp_prov (T := T₂) hb₂ (bvar_rep (by omega)) (bvar_rep (by omega)))
  obtain ⟨c, hc⟩ := hT₁.closed_prf hG
  ointro h
  unfold ProvC at h
  ocases h with hk
  generalize hΔ : [prf T₂ (numT (encExpr P)) (.bvar 0) =ₒ zero, nat, ProvC T₂ P] = Δ at hk ⊢
  have hkT : Tm env Δ (.bvar 1) := by subst hΔ; otype
  have h0 : Thm env Δ (ev (provMC T₂ P) [.bvar 1, lit 0] =ₒ zero) := by
    orw [ev_provM hb₂ hkT Obj.zeroTy]
    exact hk
  have hp := prf_fin hA hT₁ hτ
    (d := 0) (B := ProvC T₂ P) ((Prov_closed T₂ P).instN_eq (Nat.zero_le _))
    (Prov_closed T₂ P) hc hkT h0
  exact prov_intro (by otype) hp

/-- Abstract helper: `ProvC T P → halts (provMC T P) 0` for any `T` with `bnd T ≤ 2`. -/
theorem provC_imp_halts {env : Typing} [ObjEnv env] {T : PR} (hb : bnd T ≤ 2) (P : VExpr) :
    Thm env [] (imp (ProvC T P) (halts (provMC T P) 0)) := by
  rw [← haltsV_lit]
  ointro hp
  unfold ProvC at hp
  have hHV : env.HasType [ProvC T P] (haltsV (provMC T P) (lit 0)).lift (.sort .zero) := by
    unfold haltsV; otype
  refine Thm.exEHT (by otype) hHV hp fun hkT hk => ?_
  onorm at hk
  have hev : Thm env [prf T (numT (encExpr P)) (.bvar 0) =ₒ zero, nat, ProvC T P]
      (ev (provMC T P) [.bvar 1, zero] =ₒ zero) := by
    orw [ev_provM hb hkT Obj.zeroTy]
    exact hk
  have hgp := (gp_fin (env := env) (f := provMC T P) hkT Obj.zeroTy).mp hev
  unfold haltsV at hgp ⊢
  onorm at hgp ⊢
  exact hgp

/-- **Classical necessitation into `natEnv`**: any theorem of `BProvable clEnv` is provably
`BProv`-provable inside `BProvable natEnv`. -/
theorem bprov_of_cl {P : VExpr} (h : BProvable clEnv P) : BProvable natEnv (BProv P) := by
  obtain ⟨k, hk⟩ := bchkNum_complete clEnv_tables h
  exact provC_of_witness (env := bounded natEnv) (bchkT_computes clT) hk

/-- **K for `□_c` inside `natEnv`**: `BProvable natEnv (BProv (A →ₒ B) →ₒ BProv A →ₒ BProv B)`. -/
theorem bprov_mp_nat {A B : VExpr} (hB : B.ClosedN) :
    BProvable natEnv (imp (BProv (imp A B)) (imp (BProv A) (BProv B))) :=
  prov_mp (env := bounded natEnv) mpT_bchk_cl hB

/-- **Internal $\Sigma_1$-completeness of `□_c` for `□ᵢ`**:
`BProvable natEnv (BProv P →ₒ BProvN (BProv P))`. -/
theorem bprov_imp_bprovN_bprov (P : VExpr) :
    BProvable natEnv (imp (BProv P) (BProvN (BProv P))) :=
  provC_imp_provC_provC bchkNat_isChecker (bnd_bchkT clT) P

/-- **D3 for `□_c` inside `natEnv`**: `BProvable natEnv (BProv P →ₒ BProv (BProv P))`. -/
theorem bprov_imp_bprov_bprov (P : VExpr) :
    BProvable natEnv (imp (BProv P) (BProv (BProv P))) :=
  imp_trans (env := bounded natEnv)
    (ProvTy (bchkT clT) P) (ProvTy (bchkT clT) (BProv P))
    (bprov_imp_bprovN_bprov P) (bprovN_imp_bprov (BProv P))

/-- **Unconditional $\Sigma_1$-reflection of `BProv`**:
`BProvable clEnv (BProv P) → BProvable clEnv P` (via `clEnv_bhaltsSound`). -/
theorem bprov_cl_sound_ext {P : VExpr} (h : BProvable clEnv (BProv P)) : BProvable clEnv P := by
  have hhalts : BProvable clEnv (halts (provMC (bchkT clT) P) 0) :=
    (provC_imp_halts (env := bounded clEnv) (bnd_bchkT clT) P).mp h
  obtain ⟨k, hk⟩ := clEnv_bhaltsSound hhalts
  have h0 : bchkNum clT (encExpr P) k = 0 := by
    simp only [provMC, PR.eval, eval_numC] at hk
    rw [bchkT_computes clT] at hk
    simpa only [val2, vcons_zero, vcons_succ] using hk
  exact bchkNum_sound clEnv_tables h0

/-- **Unconditional $\Sigma_1$-reflection of `BProvN`**:
`BProvable clEnv (BProvN P) → BProvable natEnv P`. -/
theorem bprovN_cl_sound_ext {P : VExpr} (h : BProvable clEnv (BProvN P)) : BProvable natEnv P := by
  have hhalts : BProvable clEnv (halts (provMC (bchkT natT) P) 0) :=
    (provC_imp_halts (env := bounded clEnv) (bnd_bchkT natT) P).mp h
  obtain ⟨k, hk⟩ := clEnv_bhaltsSound hhalts
  have h0 : bchkNum natT (encExpr P) k = 0 := by
    simp only [provMC, PR.eval, eval_numC] at hk
    rw [bchkT_computes natT] at hk
    simpa only [val2, vcons_zero, vcons_succ] using hk
  exact bchkNum_sound natEnv_tables h0

/-- **Unconditional reflection of `BProvN` in `natEnv`**:
`BProvable natEnv (BProvN P) → BProvable natEnv P`. -/
theorem bprovN_sound_ext {P : VExpr} (h : BProvable natEnv (BProvN P)) : BProvable natEnv P := by
  obtain ⟨e, he⟩ := h
  exact bprovN_cl_sound_ext ⟨e, Friedman.bdefeq_mono natEnv_le_clEnv he⟩

/-! ### Purely Constructive Holes (Bimodal Separation inside `natEnv`) -/

/-- **Constructive Hole 1 (Letterless Markov)**: `natEnv` proves `BProv (¬¬BProvN ⊥ → BProvN ⊥)`,
yet `natEnv` does NOT prove `¬¬BProvN ⊥ → BProvN ⊥`. -/
theorem bhole_dne_boxBot :
    BProvable natEnv (BProv (imp (neg (neg (BProvN falseS))) (BProvN falseS))) ∧
    ¬BProvable natEnv (imp (neg (neg (BProvN falseS))) (BProvN falseS)) :=
  ⟨bprov_of_cl (imp_dne (env := bounded clEnv) (ProvTy (bchkT natT) falseS) clEnv_dne),
   bnot_dne_boxBot⟩

/-- **Constructive Hole 2 (Letterless LEM)**: `natEnv` proves `BProv (BProvN ⊥ ∨ ¬BProvN ⊥)`,
yet `natEnv` does NOT prove `BProvN ⊥ ∨ ¬BProvN ⊥`. -/
theorem bhole_lem_boxBot :
    BProvable natEnv (BProv (disj (BProvN falseS) (neg (BProvN falseS)))) ∧
    ¬BProvable natEnv (disj (BProvN falseS) (neg (BProvN falseS))) := by
  refine ⟨bprov_of_cl ?_, bnot_lem⟩
  have hP : (bounded clEnv).HasType [] (BProvN falseS) (.sort .zero) :=
    ProvTy (env := bounded clEnv) (bchkT natT) falseS
  have hN : (bounded clEnv).HasType [] (neg (BProvN falseS)) (.sort .zero) :=
    negTy (env := bounded clEnv) hP
  have hD : (bounded clEnv).HasType [] (disj (BProvN falseS) (neg (BProvN falseS))) (.sort .zero) :=
    disjTy (env := bounded clEnv) hP hN
  refine (imp_dne (env := bounded clEnv) hD clEnv_dne).mp ?_
  refine Thm.intro (negTy (env := bounded clEnv) hD) ?_
  have hnd : Thm (bounded clEnv) [neg (disj (BProvN falseS) (neg (BProvN falseS)))]
      (neg (disj (BProvN falseS) (neg (BProvN falseS)))) := by
    have h0 := Thm.hyp (env := bounded clEnv)
      (Γ := [neg (disj (BProvN falseS) (neg (BProvN falseS)))]) .zero
    rwa [(closedN_of_ty (negTy (env := bounded clEnv) hD)).lift_eq] at h0
  have hnotP : Thm (bounded clEnv) [neg (disj (BProvN falseS) (neg (BProvN falseS)))]
      (neg (BProvN falseS)) := by
    refine Thm.intro (closedTy hP) ?_
    have hp : Thm (bounded clEnv) [BProvN falseS, neg (disj (BProvN falseS) (neg (BProvN falseS)))]
        (BProvN falseS) := by
      have h0 := Thm.hyp (env := bounded clEnv)
        (Γ := [BProvN falseS, neg (disj (BProvN falseS) (neg (BProvN falseS)))]) .zero
      rwa [(closedN_of_ty hP).lift_eq] at h0
    have hnd' : Thm (bounded clEnv) [BProvN falseS, neg (disj (BProvN falseS) (neg (BProvN falseS)))]
        (neg (disj (BProvN falseS) (neg (BProvN falseS)))) := by
      have h1 := hnd.weak (A := BProvN falseS)
      rwa [(closedN_of_ty (negTy (env := bounded clEnv) hD)).lift_eq] at h1
    exact hnd'.mp (Thm.disjI1 (closedTy hP) (closedTy hN) hp)
  exact hnd.mp (Thm.disjI2 (closedTy hP) (closedTy hN) hnotP)

/-- **Strict separation of the two modalities inside `natEnv`**:
`natEnv` proves `BProv dneS` (`□_c DNE`), yet `natEnv` does NOT prove `BProvN dneS` (`□ᵢ DNE`). -/
theorem bprovN_ne_bprov :
    BProvable natEnv (BProv dneS) ∧ ¬BProvable natEnv (BProvN dneS) := by
  refine ⟨bprov_of_cl clEnv_dne, fun h => ?_⟩
  have hdne : BProvable natEnv dneS := bprovN_sound_ext h
  exact bnot_dne_boxBot (imp_dne (env := bounded natEnv) (ProvTy (bchkT natT) falseS) hdne)

end Incomplete
