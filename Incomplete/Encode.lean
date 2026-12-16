module

public import Incomplete.Cert
public import Incomplete.PRLib
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Numbering certificates bijectively

Every number is the code of exactly one name, level, expression, judgment and certificate. A type
with `k` constructors that all take data codes constructor `t` with data `p` as `k * p + t`; one
with a constant constructor first sends it to `0` and shifts the rest by one. Several fields are
Cantor-paired, and strings are numerals in bijective base `Char.numCodePoints`.

Bijectivity is what lets a machine check numbers instead of objects: there are no junk numbers,
and two objects are equal exactly when their numbers are.
-/

@[expose] public section

namespace Incomplete
open Lean4Lean
open PR (pair unpair1 unpair2 pair_unpair unpair1_pair unpair2_pair unpair1_le unpair2_le)

abbrev p1 := unpair1
abbrev p2 := unpair2

theorem tag_mod {k t p : Nat} (h : t < k) : (k * p + t) % k = t := by
  rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt h
theorem tag_div {k t p : Nat} (h : t < k) : (k * p + t) / k = p := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]

theorem pair_ext_eq (x : Nat) : pair (p1 x) (p2 x) = x := pair_unpair x

/-! ### Lists -/

def encList (e : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => pair (e a) (encList e l) + 1

def decListAux (d : Nat → α) : Nat → Nat → List α
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n + 1 => d (p1 n) :: decListAux d fuel (p2 n)

def decList (d : Nat → α) (n : Nat) : List α := decListAux d n n

private theorem decListAux_eq (d : Nat → α) : ∀ fuel n, n ≤ fuel → decListAux d fuel n = decListAux d n n
  | 0, n, h => by obtain rfl : n = 0 := Nat.le_zero.1 h; rfl
  | fuel + 1, n, h => by
    cases n with
    | zero => rfl
    | succ m =>
      have hp : p2 m ≤ m := unpair2_le m
      simp only [decListAux]
      rw [decListAux_eq d fuel (p2 m) (Nat.le_trans hp (Nat.le_of_succ_le_succ h)),
        decListAux_eq d m (p2 m) hp]

@[simp] theorem decList_zero (d : Nat → α) : decList d 0 = [] := rfl

@[simp] theorem decList_succ (d : Nat → α) (n : Nat) :
    decList d (n + 1) = d (p1 n) :: decList d (p2 n) := by
  simp only [decList, decListAux]
  rw [decListAux_eq d n (p2 n) (unpair2_le n)]

theorem decList_enc {e : α → Nat} {d : Nat → α} (h : ∀ a, d (e a) = a) :
    ∀ l, decList d (encList e l) = l
  | [] => by simp [encList]
  | a :: l => by simp [encList, h, decList_enc h l]

theorem encList_dec {e : α → Nat} {d : Nat → α} (h : ∀ n, e (d n) = n) (n : Nat) :
    encList e (decList d n) = n := by
  refine PR.strongInd (P := fun n => encList e (decList d n) = n) (fun n ih => ?_) n
  cases n with
  | zero => rfl
  | succ m =>
    rw [decList_succ, encList, h, ih (p2 m) (Nat.lt_succ_of_le (unpair2_le m)), pair_ext_eq]

theorem decList_eq_nil {d : Nat → α} {n : Nat} : decList d n = [] ↔ n = 0 := by
  cases n <;> simp

/-! ### Strings and names -/

def charOrd (c : Char) : Nat :=
  if c.val.toNat < 0xd800 then c.val.toNat else c.val.toNat - Char.numSurrogates

def charOfOrd (n : Nat) : Char :=
  Char.ofNat (if n < 0xd800 then n else n + Char.numSurrogates)

theorem charOrd_lt (c : Char) : charOrd c < Char.numCodePoints := by
  have h := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at h
  unfold charOrd Char.numCodePoints Char.numSurrogates
  split <;> omega

theorem charOfOrd_charOrd (c : Char) : charOfOrd (charOrd c) = c := by
  have h := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at h
  have hk : (if charOrd c < 0xd800 then charOrd c else charOrd c + Char.numSurrogates) = c.val.toNat := by
    unfold charOrd Char.numSurrogates
    split <;> (try split) <;> omega
  unfold charOfOrd
  rw [hk]
  exact Char.ofNat_toNat c

theorem charOrd_charOfOrd {n : Nat} (hn : n < Char.numCodePoints) : charOrd (charOfOrd n) = n := by
  unfold charOfOrd charOrd Char.numCodePoints Char.numSurrogates at *
  have hv : (if n < 0xd800 then n else n + 2048).isValidChar := by
    simp only [Nat.isValidChar]; split <;> omega
  have hval : (Char.ofNat (if n < 0xd800 then n else n + 2048)).val.toNat =
      if n < 0xd800 then n else n + 2048 := by
    simp [Char.ofNat, hv, Char.ofNatAux, UInt32.toNat_ofNatLT]
  rw [hval]
  split <;> (try split) <;> omega

def encChars : List Char → Nat
  | [] => 0
  | c :: l => charOrd c + Char.numCodePoints * encChars l + 1

def decCharsAux : Nat → Nat → List Char
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n + 1 => charOfOrd (n % Char.numCodePoints) ::
      decCharsAux fuel (n / Char.numCodePoints)

def decChars (n : Nat) : List Char := decCharsAux n n

private theorem decCharsAux_eq : ∀ fuel n, n ≤ fuel → decCharsAux fuel n = decCharsAux n n
  | 0, n, h => by obtain rfl : n = 0 := Nat.le_zero.1 h; rfl
  | fuel + 1, n, h => by
    cases n with
    | zero => rfl
    | succ m =>
      have hd : m / Char.numCodePoints ≤ m := Nat.div_le_self _ _
      simp only [decCharsAux]
      rw [decCharsAux_eq fuel _ (Nat.le_trans hd (Nat.le_of_succ_le_succ h)),
        decCharsAux_eq m _ hd]

@[simp] theorem decChars_zero : decChars 0 = [] := rfl

theorem decChars_succ (n : Nat) :
    decChars (n + 1) = charOfOrd (n % Char.numCodePoints) ::
      decChars (n / Char.numCodePoints) := by
  simp only [decChars, decCharsAux]
  rw [decCharsAux_eq n _ (Nat.div_le_self _ _)]

theorem decChars_enc : ∀ l, decChars (encChars l) = l
  | [] => rfl
  | c :: l => by
    have hc := charOrd_lt c
    rw [encChars, decChars_succ]
    have e1 : (charOrd c + Char.numCodePoints * encChars l) % Char.numCodePoints =
        charOrd c := by rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hc
    have e2 : (charOrd c + Char.numCodePoints * encChars l) / Char.numCodePoints =
        encChars l := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hc, Nat.zero_add]
    simp only [e1, e2, decChars_enc l, charOfOrd_charOrd]

theorem encChars_dec (n : Nat) : encChars (decChars n) = n := by
  refine PR.strongInd (P := fun n => encChars (decChars n) = n) (fun n ih => ?_) n
  cases n with
  | zero => rfl
  | succ m =>
    rw [decChars_succ, encChars, ih (m / Char.numCodePoints) (Nat.lt_succ_of_le (Nat.div_le_self _ _)),
      charOrd_charOfOrd (Nat.mod_lt _ (by decide))]
    have := Nat.div_add_mod m Char.numCodePoints
    omega

def utf8DecodeBytes : List UInt8 → List Char
  | [] => []
  | b0 :: r =>
    if b0.toNat ≤ 127 then
      Char.ofNat b0.toNat :: utf8DecodeBytes r
    else if b0.toNat < 224 then
      match r with
      | [] => []
      | b1 :: r' =>
        Char.ofNat ((b0.toNat - 192) * 64 + (b1.toNat - 128)) :: utf8DecodeBytes r'
    else if b0.toNat < 240 then
      match r with
      | [] => []
      | b1 :: r1 =>
        match r1 with
        | [] => []
        | b2 :: r' =>
          Char.ofNat ((b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128)) ::
            utf8DecodeBytes r'
    else
      match r with
      | [] => []
      | b1 :: r1 =>
        match r1 with
        | [] => []
        | b2 :: r2 =>
          match r2 with
          | [] => []
          | b3 :: r' =>
            Char.ofNat ((b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 +
              (b2.toNat - 128) * 64 + (b3.toNat - 128)) :: utf8DecodeBytes r'

theorem utf8DecodeBytes_append (c : Char) (r : List UInt8) :
    utf8DecodeBytes (String.utf8EncodeChar c ++ r) = c :: utf8DecodeBytes r := by
  have hv := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at hv
  unfold String.utf8EncodeChar
  dsimp only
  split
  · rename_i h1
    simp only [List.cons_append, List.nil_append]
    conv => lhs; unfold utf8DecodeBytes
    simp only [UInt8.toNat_ofNat']
    have hm : c.val.toNat % 256 = c.val.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hm, ite_eq_left h1]
    exact congrArg (· :: _) (Char.ofNat_toNat c)
  · split
    · rename_i h1 h2
      simp only [List.cons_append, List.nil_append]
      conv => lhs; unfold utf8DecodeBytes
      simp only [UInt8.toNat_ofNat']
      have m0 : (c.val.toNat / 64 % 32 + 192) % 256 = c.val.toNat / 64 + 192 := by omega
      have m1 : (c.val.toNat % 64 + 128) % 256 = c.val.toNat % 64 + 128 := by omega
      rw [m0, m1, ite_eq_right (by omega), ite_eq_left (by omega)]
      have heq : (c.val.toNat / 64 + 192 - 192) * 64 + (c.val.toNat % 64 + 128 - 128) = c.val.toNat := by omega
      rw [heq]
      exact congrArg (· :: _) (Char.ofNat_toNat c)
    · split
      · rename_i h1 h2 h3
        simp only [List.cons_append, List.nil_append]
        conv => lhs; unfold utf8DecodeBytes
        simp only [UInt8.toNat_ofNat']
        have m0 : (c.val.toNat / 4096 % 16 + 224) % 256 = c.val.toNat / 4096 + 224 := by omega
        have m1 : (c.val.toNat / 64 % 64 + 128) % 256 = c.val.toNat / 64 % 64 + 128 := by omega
        have m2 : (c.val.toNat % 64 + 128) % 256 = c.val.toNat % 64 + 128 := by omega
        rw [m0, m1, m2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have heq : (c.val.toNat / 4096 + 224 - 224) * 4096 +
            (c.val.toNat / 64 % 64 + 128 - 128) * 64 + (c.val.toNat % 64 + 128 - 128) = c.val.toNat := by omega
        rw [heq]
        exact congrArg (· :: _) (Char.ofNat_toNat c)
      · rename_i h1 h2 h3
        simp only [List.cons_append, List.nil_append]
        conv => lhs; unfold utf8DecodeBytes
        simp only [UInt8.toNat_ofNat']
        have m0 : (c.val.toNat / 262144 % 8 + 240) % 256 = c.val.toNat / 262144 + 240 := by omega
        have m1 : (c.val.toNat / 4096 % 64 + 128) % 256 = c.val.toNat / 4096 % 64 + 128 := by omega
        have m2 : (c.val.toNat / 64 % 64 + 128) % 256 = c.val.toNat / 64 % 64 + 128 := by omega
        have m3 : (c.val.toNat % 64 + 128) % 256 = c.val.toNat % 64 + 128 := by omega
        rw [m0, m1, m2, m3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have heq : (c.val.toNat / 262144 + 240 - 240) * 262144 +
            (c.val.toNat / 4096 % 64 + 128 - 128) * 4096 +
            (c.val.toNat / 64 % 64 + 128 - 128) * 64 + (c.val.toNat % 64 + 128 - 128) = c.val.toNat := by omega
        rw [heq]
        exact congrArg (· :: _) (Char.ofNat_toNat c)

theorem utf8DecodeBytes_flatMap : ∀ l : List Char,
    utf8DecodeBytes (l.flatMap String.utf8EncodeChar) = l
  | [] => rfl
  | c :: l => by
    rw [List.flatMap_cons, utf8DecodeBytes_append, utf8DecodeBytes_flatMap l]

def encString (s : String) : Nat := encChars (utf8DecodeBytes s.toByteArray.data.toList)
def decString (n : Nat) : String := String.ofList (decChars n)

theorem decString_enc (s : String) : decString (encString s) = s := by
  rw [← String.ofList_toList (s := s)]
  simp only [decString, encString, String.ofList, List.utf8Encode, utf8DecodeBytes_flatMap, decChars_enc]

theorem encString_dec (n : Nat) : encString (decString n) = n := by
  simp only [decString, encString, String.ofList, List.utf8Encode, utf8DecodeBytes_flatMap, encChars_dec]

def encName : Name → Nat
  | .anonymous => 0
  | .str p s => 2 * pair (encName p) (encString s) + 1
  | .num p n => 2 * pair (encName p) n + 2

def decNameAux : Nat → Nat → Name
  | 0, _ => .anonymous
  | _ + 1, 0 => .anonymous
  | fuel + 1, n + 1 =>
    if n % 2 = 0 then .str (decNameAux fuel (p1 (n / 2))) (decString (p2 (n / 2)))
    else .num (decNameAux fuel (p1 (n / 2))) (p2 (n / 2))

def decName (n : Nat) : Name := decNameAux n n

private theorem decNameAux_eq : ∀ fuel n, n ≤ fuel → decNameAux fuel n = decNameAux n n
  | 0, n, h => by obtain rfl : n = 0 := Nat.le_zero.1 h; rfl
  | fuel + 1, n, h => by
    cases n with
    | zero => rfl
    | succ m =>
      have hp : p1 (m / 2) ≤ m := Nat.le_trans (unpair1_le _) (Nat.div_le_self _ _)
      simp only [decNameAux]
      rw [decNameAux_eq fuel _ (Nat.le_trans hp (Nat.le_of_succ_le_succ h)),
        decNameAux_eq m _ hp]

@[simp] theorem decName_zero : decName 0 = .anonymous := rfl

theorem decName_succ (n : Nat) :
    decName (n + 1) =
      if n % 2 = 0 then .str (decName (p1 (n / 2))) (decString (p2 (n / 2)))
      else .num (decName (p1 (n / 2))) (p2 (n / 2)) := by
  simp only [decName, decNameAux]
  rw [decNameAux_eq n _ (Nat.le_trans (unpair1_le _) (Nat.div_le_self _ _))]

theorem decName_enc : ∀ n, decName (encName n) = n
  | .anonymous => rfl
  | .str p s => by
    rw [encName, decName_succ]
    have h1 : 2 * pair (encName p) (encString s) % 2 = 0 := by omega
    have h2 : 2 * pair (encName p) (encString s) / 2 = pair (encName p) (encString s) := by omega
    simp [h1, h2, decName_enc p, decString_enc]
  | .num p k => by
    rw [encName, show 2 * pair (encName p) k + 2 = (2 * pair (encName p) k + 1) + 1 by omega,
      decName_succ]
    have h1 : (2 * pair (encName p) k + 1) % 2 = 1 := by omega
    have h2 : (2 * pair (encName p) k + 1) / 2 = pair (encName p) k := by omega
    simp [h1, h2, decName_enc p]

theorem encName_dec (n : Nat) : encName (decName n) = n := by
  refine PR.strongInd (P := fun n => encName (decName n) = n) (fun n ih => ?_) n
  cases n with
  | zero => rfl
  | succ m =>
    rw [decName_succ]
    have hih := ih (p1 (m / 2)) (Nat.lt_succ_of_le (Nat.le_trans (unpair1_le _) (Nat.div_le_self _ _)))
    split
    · rw [encName, hih, encString_dec, pair_ext_eq]; omega
    · rw [encName, hih, pair_ext_eq]; omega

/-! ### Levels -/

def encLevel : VLevel → Nat
  | .zero => 0
  | .succ l => 4 * encLevel l + 1
  | .max a b => 4 * pair (encLevel a) (encLevel b) + 2
  | .imax a b => 4 * pair (encLevel a) (encLevel b) + 3
  | .param i => 4 * i + 4

def decLevelAux : Nat → Nat → VLevel
  | 0, _ => .zero
  | _ + 1, 0 => .zero
  | fuel + 1, n + 1 =>
    if n % 4 = 0 then .succ (decLevelAux fuel (n / 4))
    else if n % 4 = 1 then .max (decLevelAux fuel (p1 (n / 4))) (decLevelAux fuel (p2 (n / 4)))
    else if n % 4 = 2 then .imax (decLevelAux fuel (p1 (n / 4))) (decLevelAux fuel (p2 (n / 4)))
    else .param (n / 4)

def decLevel (n : Nat) : VLevel := decLevelAux n n

private theorem decLevelAux_eq : ∀ fuel n, n ≤ fuel → decLevelAux fuel n = decLevelAux n n
  | 0, n, h => by obtain rfl : n = 0 := Nat.le_zero.1 h; rfl
  | fuel + 1, n, h => by
    cases n with
    | zero => rfl
    | succ m =>
      have hd : m / 4 ≤ m := Nat.div_le_self _ _
      have hp1 : p1 (m / 4) ≤ m := Nat.le_trans (unpair1_le _) hd
      have hp2 : p2 (m / 4) ≤ m := Nat.le_trans (unpair2_le _) hd
      have hm : m ≤ fuel := Nat.le_of_succ_le_succ h
      simp only [decLevelAux]
      rw [decLevelAux_eq fuel (m / 4) (Nat.le_trans hd hm), decLevelAux_eq m (m / 4) hd,
        decLevelAux_eq fuel (p1 (m / 4)) (Nat.le_trans hp1 hm), decLevelAux_eq m (p1 (m / 4)) hp1,
        decLevelAux_eq fuel (p2 (m / 4)) (Nat.le_trans hp2 hm), decLevelAux_eq m (p2 (m / 4)) hp2]

@[simp] theorem decLevel_zero : decLevel 0 = .zero := rfl

theorem decLevel_succ (n : Nat) :
    decLevel (n + 1) =
      if n % 4 = 0 then .succ (decLevel (n / 4))
      else if n % 4 = 1 then .max (decLevel (p1 (n / 4))) (decLevel (p2 (n / 4)))
      else if n % 4 = 2 then .imax (decLevel (p1 (n / 4))) (decLevel (p2 (n / 4)))
      else .param (n / 4) := by
  have hd : n / 4 ≤ n := Nat.div_le_self _ _
  simp only [decLevel, decLevelAux]
  rw [decLevelAux_eq n (n / 4) hd,
    decLevelAux_eq n (p1 (n / 4)) (Nat.le_trans (unpair1_le _) hd),
    decLevelAux_eq n (p2 (n / 4)) (Nat.le_trans (unpair2_le _) hd)]

theorem decLevel_enc : ∀ l, decLevel (encLevel l) = l
  | .zero => rfl
  | .succ l => by
    rw [encLevel, decLevel_succ]; simp [Nat.mul_mod_right, decLevel_enc l]
  | .max a b => by
    rw [encLevel, show 4 * pair (encLevel a) (encLevel b) + 2 =
      (4 * pair (encLevel a) (encLevel b) + 1) + 1 by rfl, decLevel_succ]
    simp [tag_div, decLevel_enc a, decLevel_enc b]
  | .imax a b => by
    rw [encLevel, show 4 * pair (encLevel a) (encLevel b) + 3 =
      (4 * pair (encLevel a) (encLevel b) + 2) + 1 by rfl, decLevel_succ]
    simp [tag_div, decLevel_enc a, decLevel_enc b]
  | .param i => by
    rw [encLevel, show 4 * i + 4 = (4 * i + 3) + 1 by rfl, decLevel_succ]
    simp [tag_div]

theorem encLevel_dec (n : Nat) : encLevel (decLevel n) = n := by
  refine PR.strongInd (P := fun n => encLevel (decLevel n) = n) (fun n ih => ?_) n
  cases n with
  | zero => rfl
  | succ m =>
    have hd := Nat.div_add_mod m 4
    have hm := Nat.mod_lt m (show 4 > 0 by decide)
    have hdiv : m / 4 ≤ m := Nat.div_le_self _ _
    rw [decLevel_succ]
    split
    · rw [encLevel, ih (m / 4) (Nat.lt_succ_of_le hdiv)]; omega
    split
    · rw [encLevel, ih (p1 (m / 4)) (Nat.lt_succ_of_le (Nat.le_trans (unpair1_le _) hdiv)),
        ih (p2 (m / 4)) (Nat.lt_succ_of_le (Nat.le_trans (unpair2_le _) hdiv)), pair_ext_eq]; omega
    split
    · rw [encLevel, ih (p1 (m / 4)) (Nat.lt_succ_of_le (Nat.le_trans (unpair1_le _) hdiv)),
        ih (p2 (m / 4)) (Nat.lt_succ_of_le (Nat.le_trans (unpair2_le _) hdiv)), pair_ext_eq]; omega
    · rw [encLevel]; omega

/-! ### Expressions -/

theorem div_lt_of_mod {k n : Nat} (hk : 1 < k) (h : ¬n % k = 0) : n / k < n :=
  Nat.div_lt_self (Nat.pos_of_ne_zero fun e => h (by simp [e])) hk

@[simp] theorem tag0_mod {k p : Nat} : (k * p) % k = 0 := Nat.mul_mod_right _ _
@[simp] theorem tag0_div {k p : Nat} (h : 0 < k) : (k * p) / k = p := Nat.mul_div_cancel_left _ h

def encExpr : VExpr → Nat
  | .bvar i => 7 * i
  | .sort u => 7 * encLevel u + 1
  | .const c ls => 7 * pair (encName c) (encList encLevel ls) + 2
  | .app f a => 7 * pair (encExpr f) (encExpr a) + 3
  | .lam A b => 7 * pair (encExpr A) (encExpr b) + 4
  | .forallE A b => 7 * pair (encExpr A) (encExpr b) + 5
  | .proj s i e => 7 * pair (encName s) (pair i (encExpr e)) + 6

def decExprAux : Nat → Nat → VExpr
  | 0, n => .bvar (n / 7)
  | fuel + 1, n =>
    if n % 7 = 0 then .bvar (n / 7)
    else if n % 7 = 1 then .sort (decLevel (n / 7))
    else if n % 7 = 2 then .const (decName (p1 (n / 7))) (decList decLevel (p2 (n / 7)))
    else if n % 7 = 3 then .app (decExprAux fuel (p1 (n / 7))) (decExprAux fuel (p2 (n / 7)))
    else if n % 7 = 4 then .lam (decExprAux fuel (p1 (n / 7))) (decExprAux fuel (p2 (n / 7)))
    else if n % 7 = 5 then .forallE (decExprAux fuel (p1 (n / 7))) (decExprAux fuel (p2 (n / 7)))
    else .proj (decName (p1 (n / 7))) (p1 (p2 (n / 7))) (decExprAux fuel (p2 (p2 (n / 7))))

def decExpr (n : Nat) : VExpr := decExprAux n n

private theorem decExprAux_eq : ∀ fuel n, n ≤ fuel → decExprAux fuel n = decExprAux n n
  | 0, n, h => by obtain rfl : n = 0 := Nat.le_zero.1 h; rfl
  | fuel + 1, n, h => by
    cases n with
    | zero => rfl
    | succ m =>
      simp only [decExprAux]
      by_cases h0 : (m + 1) % 7 = 0
      · simp [h0]
      · have hlt : (m + 1) / 7 ≤ m := Nat.le_of_lt_succ (div_lt_of_mod (by decide) h0)
        have hp1 : p1 ((m + 1) / 7) ≤ m := Nat.le_trans (unpair1_le _) hlt
        have hp2 : p2 ((m + 1) / 7) ≤ m := Nat.le_trans (unpair2_le _) hlt
        have hp22 : p2 (p2 ((m + 1) / 7)) ≤ m := Nat.le_trans (unpair2_le _) hp2
        have hm : m ≤ fuel := Nat.le_of_succ_le_succ h
        simp only [h0, ↓reduceIte]
        rw [decExprAux_eq fuel (p1 ((m + 1) / 7)) (Nat.le_trans hp1 hm), decExprAux_eq m (p1 ((m + 1) / 7)) hp1,
          decExprAux_eq fuel (p2 ((m + 1) / 7)) (Nat.le_trans hp2 hm), decExprAux_eq m (p2 ((m + 1) / 7)) hp2,
          decExprAux_eq fuel (p2 (p2 ((m + 1) / 7))) (Nat.le_trans hp22 hm), decExprAux_eq m (p2 (p2 ((m + 1) / 7))) hp22]

theorem decExpr_eq (n : Nat) :
    decExpr n =
      if n % 7 = 0 then .bvar (n / 7)
      else if n % 7 = 1 then .sort (decLevel (n / 7))
      else if n % 7 = 2 then .const (decName (p1 (n / 7))) (decList decLevel (p2 (n / 7)))
      else if n % 7 = 3 then .app (decExpr (p1 (n / 7))) (decExpr (p2 (n / 7)))
      else if n % 7 = 4 then .lam (decExpr (p1 (n / 7))) (decExpr (p2 (n / 7)))
      else if n % 7 = 5 then .forallE (decExpr (p1 (n / 7))) (decExpr (p2 (n / 7)))
      else .proj (decName (p1 (n / 7))) (p1 (p2 (n / 7))) (decExpr (p2 (p2 (n / 7)))) := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [decExpr, decExprAux]
    by_cases h0 : (m + 1) % 7 = 0
    · simp [h0]
    · have hlt : (m + 1) / 7 ≤ m := Nat.le_of_lt_succ (div_lt_of_mod (by decide) h0)
      simp only [h0, ↓reduceIte]
      rw [decExprAux_eq m (p1 ((m + 1) / 7)) (Nat.le_trans (unpair1_le _) hlt),
        decExprAux_eq m (p2 ((m + 1) / 7)) (Nat.le_trans (unpair2_le _) hlt),
        decExprAux_eq m (p2 (p2 ((m + 1) / 7))) (Nat.le_trans (unpair2_le _) (Nat.le_trans (unpair2_le _) hlt))]

theorem decExpr_enc : ∀ e, decExpr (encExpr e) = e
  | .bvar i => by rw [encExpr, decExpr_eq]; simp
  | .sort u => by rw [encExpr, decExpr_eq]; simp [tag_div, decLevel_enc]
  | .const c ls => by
    rw [encExpr, decExpr_eq]
    simp [tag_div, decName_enc, decList_enc decLevel_enc]
  | .app f a => by rw [encExpr, decExpr_eq]; simp [tag_div, decExpr_enc f, decExpr_enc a]
  | .lam f a => by rw [encExpr, decExpr_eq]; simp [tag_div, decExpr_enc f, decExpr_enc a]
  | .forallE f a => by
    rw [encExpr, decExpr_eq]; simp [tag_div, decExpr_enc f, decExpr_enc a]
  | .proj s i e => by
    rw [encExpr, decExpr_eq]; simp [tag_div, decName_enc, decExpr_enc e]

theorem encExpr_dec (n : Nat) : encExpr (decExpr n) = n := by
  refine PR.strongInd (P := fun n => encExpr (decExpr n) = n) (fun n ih => ?_) n
  have hd := Nat.div_add_mod n 7
  have hm := Nat.mod_lt n (show 7 > 0 by decide)
  rw [decExpr_eq]
  split
  · rw [encExpr]; omega
  rename_i h0
  have hl := div_lt_of_mod (by decide) h0
  have i1 := ih (p1 (n / 7)) (Nat.lt_of_le_of_lt (unpair1_le _) hl)
  have i2 := ih (p2 (n / 7)) (Nat.lt_of_le_of_lt (unpair2_le _) hl)
  split
  · rw [encExpr, encLevel_dec]; omega
  split
  · rw [encExpr, encName_dec, encList_dec encLevel_dec, pair_ext_eq]; omega
  split
  · rw [encExpr, i1, i2, pair_ext_eq]; omega
  split
  · rw [encExpr, i1, i2, pair_ext_eq]; omega
  split
  · rw [encExpr, i1, i2, pair_ext_eq]; omega
  · have i3 := ih (p2 (p2 (n / 7))) (Nat.lt_of_le_of_lt (Nat.le_trans (unpair2_le _) (unpair2_le _)) hl)
    rw [encExpr, encName_dec, i3, pair_ext_eq, pair_ext_eq]; omega

theorem encExpr_inj {e e' : VExpr} (h : encExpr e = encExpr e') : e = e' := by
  rw [← decExpr_enc e, h, decExpr_enc]

theorem encExpr_eq_iff {e e' : VExpr} : encExpr e = encExpr e' ↔ e = e' :=
  ⟨encExpr_inj, (· ▸ rfl)⟩

/-! ### Tuples, judgments and certificates -/

/-- The tuple `x` with its first `i` fields dropped. -/
def rest : Nat → Nat → Nat
  | 0, x => x
  | i + 1, x => rest i (p2 x)

/-- The `i`th field of the tuple `x`. -/
def fld (i x : Nat) : Nat := p1 (rest i x)

@[simp] theorem rest_zero (x : Nat) : rest 0 x = x := rfl
@[simp] theorem rest_succ_pair (i a b : Nat) : rest (i + 1) (pair a b) = rest i b := by
  simp [rest]
@[simp] theorem fld_zero_pair (a b : Nat) : fld 0 (pair a b) = a := by simp [fld]
@[simp] theorem fld_succ_pair (i a b : Nat) : fld (i + 1) (pair a b) = fld i b := by
  simp [fld]

theorem rest_le : ∀ i x, rest i x ≤ x
  | 0, _ => Nat.le_refl _
  | i + 1, x => Nat.le_trans (rest_le i _) (unpair2_le x)

theorem fld_le (i x : Nat) : fld i x ≤ x := Nat.le_trans (unpair1_le _) (rest_le i x)

/-- Reassembling a tuple from its fields. -/
theorem pair_fld_rest (i x : Nat) : pair (fld i x) (rest (i + 1) x) = rest i x := by
  induction i generalizing x with
  | zero => exact pair_ext_eq x
  | succ i ih => exact ih (p2 x)

def encJudg (J : Judg) : Nat :=
  pair (encList encExpr J.Γ) (pair (encExpr J.e1) (pair (encExpr J.e2) (encExpr J.A)))

def decJudg (x : Nat) : Judg :=
  ⟨decList decExpr (fld 0 x), decExpr (fld 1 x), decExpr (fld 2 x), decExpr (rest 3 x)⟩

theorem decJudg_enc (J : Judg) : decJudg (encJudg J) = J := by
  simp [encJudg, decJudg, decList_enc decExpr_enc, decExpr_enc]

theorem encJudg_dec (x : Nat) : encJudg (decJudg x) = x := by
  simp only [encJudg, decJudg, encList_dec encExpr_dec, encExpr_dec]
  rw [pair_fld_rest 2, pair_fld_rest 1, pair_fld_rest 0]; rfl

def encConst (ci : VConstant) : Nat := pair ci.uvars (encExpr ci.type)
def decConst (x : Nat) : VConstant := ⟨p1 x, decExpr (p2 x)⟩
theorem decConst_enc (ci : VConstant) : decConst (encConst ci) = ci := by
  simp [encConst, decConst, decExpr_enc]
theorem encConst_dec (x : Nat) : encConst (decConst x) = x := by
  simp [encConst, decConst, encExpr_dec, pair_ext_eq]

def encDefEq (df : VDefEq) : Nat :=
  pair df.uvars (pair (encExpr df.lhs) (pair (encExpr df.rhs) (encExpr df.type)))
def decDefEq (x : Nat) : VDefEq :=
  ⟨fld 0 x, decExpr (fld 1 x), decExpr (fld 2 x), decExpr (rest 3 x)⟩
theorem decDefEq_enc (df : VDefEq) : decDefEq (encDefEq df) = df := by
  simp [encDefEq, decDefEq, decExpr_enc]
theorem encDefEq_dec (x : Nat) : encDefEq (decDefEq x) = x := by
  simp only [encDefEq, decDefEq, encExpr_dec]
  rw [pair_fld_rest 2, pair_fld_rest 1, pair_fld_rest 0]; rfl

def encCert : Cert → Nat
  | .bvar j i => 16 * pair (encJudg j) (i) + 0
  | .symm j c => 16 * pair (encJudg j) (encCert c) + 1
  | .trans j m c₁ c₂ => 16 * pair (encJudg j) (pair (encExpr m) (pair (encCert c₁) (encCert c₂))) + 2
  | .sortDF j l l' => 16 * pair (encJudg j) (pair (encLevel l) (encLevel l')) + 3
  | .constDF j n ci ls ls' => 16 * pair (encJudg j) (pair (encName n) (pair (encConst ci) (pair (encList encLevel ls) (encList encLevel ls')))) + 4
  | .appDF j A B f f' a a' c₁ c₂ => 16 * pair (encJudg j) (pair (encExpr A) (pair (encExpr B) (pair (encExpr f) (pair (encExpr f') (pair (encExpr a) (pair (encExpr a') (pair (encCert c₁) (encCert c₂)))))))) + 5
  | .lamDF j u A A' b b' B c₁ c₂ => 16 * pair (encJudg j) (pair (encLevel u) (pair (encExpr A) (pair (encExpr A') (pair (encExpr b) (pair (encExpr b') (pair (encExpr B) (pair (encCert c₁) (encCert c₂)))))))) + 6
  | .forallEDF j u v A A' b b' c₁ c₂ => 16 * pair (encJudg j) (pair (encLevel u) (pair (encLevel v) (pair (encExpr A) (pair (encExpr A') (pair (encExpr b) (pair (encExpr b') (pair (encCert c₁) (encCert c₂)))))))) + 7
  | .defeqDF j u A B c₁ c₂ => 16 * pair (encJudg j) (pair (encLevel u) (pair (encExpr A) (pair (encExpr B) (pair (encCert c₁) (encCert c₂))))) + 8
  | .beta j A e B e' c₁ c₂ => 16 * pair (encJudg j) (pair (encExpr A) (pair (encExpr e) (pair (encExpr B) (pair (encExpr e') (pair (encCert c₁) (encCert c₂)))))) + 9
  | .eta j e A B c => 16 * pair (encJudg j) (pair (encExpr e) (pair (encExpr A) (pair (encExpr B) (encCert c)))) + 10
  | .proofIrrel j p h h' c₁ c₂ c₃ => 16 * pair (encJudg j) (pair (encExpr p) (pair (encExpr h) (pair (encExpr h') (pair (encCert c₁) (pair (encCert c₂) (encCert c₃)))))) + 11
  | .extra j df ls => 16 * pair (encJudg j) (pair (encDefEq df) (encList encLevel ls)) + 12
  | .projDF j s k ls AsR IR AsR' IR' u e e' c₁ c₂ c₃ => 16 * pair (encJudg j) (pair (encName s) (pair (k) (pair (encList encLevel ls) (pair (encList encExpr AsR) (pair (encList encExpr IR) (pair (encList encExpr AsR') (pair (encList encExpr IR') (pair (encLevel u) (pair (encExpr e) (pair (encExpr e') (pair (encCert c₁) (pair (encCert c₂) (encCert c₃))))))))))))) + 13
  | .projIota j s k ls AsR fsR IR c₁ c₂ c₃ => 16 * pair (encJudg j) (pair (encName s) (pair (k) (pair (encList encLevel ls) (pair (encList encExpr AsR) (pair (encList encExpr fsR) (pair (encList encExpr IR) (pair (encCert c₁) (pair (encCert c₂) (encCert c₃))))))))) + 14
  | .projEta j s ls AsR e c₁ c₂ => 16 * pair (encJudg j) (pair (encName s) (pair (encList encLevel ls) (pair (encList encExpr AsR) (pair (encExpr e) (pair (encCert c₁) (encCert c₂)))))) + 15

def decCertAux : Nat → Nat → Cert
  | 0, n => .bvar (decJudg (fld 0 (n / 16))) (rest 1 (n / 16))
  | fuel + 1, n =>
    let x := n / 16
    if n % 16 = 0 then .bvar (decJudg (fld 0 x)) ((rest 1 x))
    else if n % 16 = 1 then .symm (decJudg (fld 0 x)) (decCertAux fuel (rest 1 x))
    else if n % 16 = 2 then .trans (decJudg (fld 0 x)) (decExpr (fld 1 x)) (decCertAux fuel (fld 2 x)) (decCertAux fuel (rest 3 x))
    else if n % 16 = 3 then .sortDF (decJudg (fld 0 x)) (decLevel (fld 1 x)) (decLevel (rest 2 x))
    else if n % 16 = 4 then .constDF (decJudg (fld 0 x)) (decName (fld 1 x)) (decConst (fld 2 x)) (decList decLevel (fld 3 x)) (decList decLevel (rest 4 x))
    else if n % 16 = 5 then .appDF (decJudg (fld 0 x)) (decExpr (fld 1 x)) (decExpr (fld 2 x)) (decExpr (fld 3 x)) (decExpr (fld 4 x)) (decExpr (fld 5 x)) (decExpr (fld 6 x)) (decCertAux fuel (fld 7 x)) (decCertAux fuel (rest 8 x))
    else if n % 16 = 6 then .lamDF (decJudg (fld 0 x)) (decLevel (fld 1 x)) (decExpr (fld 2 x)) (decExpr (fld 3 x)) (decExpr (fld 4 x)) (decExpr (fld 5 x)) (decExpr (fld 6 x)) (decCertAux fuel (fld 7 x)) (decCertAux fuel (rest 8 x))
    else if n % 16 = 7 then .forallEDF (decJudg (fld 0 x)) (decLevel (fld 1 x)) (decLevel (fld 2 x)) (decExpr (fld 3 x)) (decExpr (fld 4 x)) (decExpr (fld 5 x)) (decExpr (fld 6 x)) (decCertAux fuel (fld 7 x)) (decCertAux fuel (rest 8 x))
    else if n % 16 = 8 then .defeqDF (decJudg (fld 0 x)) (decLevel (fld 1 x)) (decExpr (fld 2 x)) (decExpr (fld 3 x)) (decCertAux fuel (fld 4 x)) (decCertAux fuel (rest 5 x))
    else if n % 16 = 9 then .beta (decJudg (fld 0 x)) (decExpr (fld 1 x)) (decExpr (fld 2 x)) (decExpr (fld 3 x)) (decExpr (fld 4 x)) (decCertAux fuel (fld 5 x)) (decCertAux fuel (rest 6 x))
    else if n % 16 = 10 then .eta (decJudg (fld 0 x)) (decExpr (fld 1 x)) (decExpr (fld 2 x)) (decExpr (fld 3 x)) (decCertAux fuel (rest 4 x))
    else if n % 16 = 11 then .proofIrrel (decJudg (fld 0 x)) (decExpr (fld 1 x)) (decExpr (fld 2 x)) (decExpr (fld 3 x)) (decCertAux fuel (fld 4 x)) (decCertAux fuel (fld 5 x)) (decCertAux fuel (rest 6 x))
    else if n % 16 = 12 then .extra (decJudg (fld 0 x)) (decDefEq (fld 1 x)) (decList decLevel (rest 2 x))
    else if n % 16 = 13 then .projDF (decJudg (fld 0 x)) (decName (fld 1 x)) ((fld 2 x)) (decList decLevel (fld 3 x)) (decList decExpr (fld 4 x)) (decList decExpr (fld 5 x)) (decList decExpr (fld 6 x)) (decList decExpr (fld 7 x)) (decLevel (fld 8 x)) (decExpr (fld 9 x)) (decExpr (fld 10 x)) (decCertAux fuel (fld 11 x)) (decCertAux fuel (fld 12 x)) (decCertAux fuel (rest 13 x))
    else if n % 16 = 14 then .projIota (decJudg (fld 0 x)) (decName (fld 1 x)) ((fld 2 x)) (decList decLevel (fld 3 x)) (decList decExpr (fld 4 x)) (decList decExpr (fld 5 x)) (decList decExpr (fld 6 x)) (decCertAux fuel (fld 7 x)) (decCertAux fuel (fld 8 x)) (decCertAux fuel (rest 9 x))
    else .projEta (decJudg (fld 0 x)) (decName (fld 1 x)) (decList decLevel (fld 2 x)) (decList decExpr (fld 3 x)) (decExpr (fld 4 x)) (decCertAux fuel (fld 5 x)) (decCertAux fuel (rest 6 x))

def decCert (n : Nat) : Cert := decCertAux n n

private theorem decCertAux_eq : ∀ fuel n, n ≤ fuel → decCertAux fuel n = decCertAux n n
  | 0, n, h => by obtain rfl : n = 0 := Nat.le_zero.1 h; rfl
  | fuel + 1, n, h => by
    cases n with
    | zero => rfl
    | succ m =>
      simp only [decCertAux]
      by_cases h0 : (m + 1) % 16 = 0
      · simp [h0]
      · have hlt : (m + 1) / 16 ≤ m := Nat.le_of_lt_succ (div_lt_of_mod (by decide) h0)
        have hm : m ≤ fuel := Nat.le_of_succ_le_succ h
        have hf : ∀ i, decCertAux fuel (fld i ((m + 1) / 16)) = decCertAux m (fld i ((m + 1) / 16)) := fun i => by
          have hle := Nat.le_trans (fld_le i _) hlt
          rw [decCertAux_eq fuel _ (Nat.le_trans hle hm), decCertAux_eq m _ hle]
        have hr : ∀ i, decCertAux fuel (rest i ((m + 1) / 16)) = decCertAux m (rest i ((m + 1) / 16)) := fun i => by
          have hle := Nat.le_trans (rest_le i _) hlt
          rw [decCertAux_eq fuel _ (Nat.le_trans hle hm), decCertAux_eq m _ hle]
        simp only [h0, ↓reduceIte, hf, hr]

theorem decCert_eq (n : Nat) :
    decCert n =
      let x := n / 16
      if n % 16 = 0 then .bvar (decJudg (fld 0 x)) ((rest 1 x))
      else if n % 16 = 1 then .symm (decJudg (fld 0 x)) (decCert (rest 1 x))
      else if n % 16 = 2 then .trans (decJudg (fld 0 x)) (decExpr (fld 1 x)) (decCert (fld 2 x)) (decCert (rest 3 x))
      else if n % 16 = 3 then .sortDF (decJudg (fld 0 x)) (decLevel (fld 1 x)) (decLevel (rest 2 x))
      else if n % 16 = 4 then .constDF (decJudg (fld 0 x)) (decName (fld 1 x)) (decConst (fld 2 x)) (decList decLevel (fld 3 x)) (decList decLevel (rest 4 x))
      else if n % 16 = 5 then .appDF (decJudg (fld 0 x)) (decExpr (fld 1 x)) (decExpr (fld 2 x)) (decExpr (fld 3 x)) (decExpr (fld 4 x)) (decExpr (fld 5 x)) (decExpr (fld 6 x)) (decCert (fld 7 x)) (decCert (rest 8 x))
      else if n % 16 = 6 then .lamDF (decJudg (fld 0 x)) (decLevel (fld 1 x)) (decExpr (fld 2 x)) (decExpr (fld 3 x)) (decExpr (fld 4 x)) (decExpr (fld 5 x)) (decExpr (fld 6 x)) (decCert (fld 7 x)) (decCert (rest 8 x))
      else if n % 16 = 7 then .forallEDF (decJudg (fld 0 x)) (decLevel (fld 1 x)) (decLevel (fld 2 x)) (decExpr (fld 3 x)) (decExpr (fld 4 x)) (decExpr (fld 5 x)) (decExpr (fld 6 x)) (decCert (fld 7 x)) (decCert (rest 8 x))
      else if n % 16 = 8 then .defeqDF (decJudg (fld 0 x)) (decLevel (fld 1 x)) (decExpr (fld 2 x)) (decExpr (fld 3 x)) (decCert (fld 4 x)) (decCert (rest 5 x))
      else if n % 16 = 9 then .beta (decJudg (fld 0 x)) (decExpr (fld 1 x)) (decExpr (fld 2 x)) (decExpr (fld 3 x)) (decExpr (fld 4 x)) (decCert (fld 5 x)) (decCert (rest 6 x))
      else if n % 16 = 10 then .eta (decJudg (fld 0 x)) (decExpr (fld 1 x)) (decExpr (fld 2 x)) (decExpr (fld 3 x)) (decCert (rest 4 x))
      else if n % 16 = 11 then .proofIrrel (decJudg (fld 0 x)) (decExpr (fld 1 x)) (decExpr (fld 2 x)) (decExpr (fld 3 x)) (decCert (fld 4 x)) (decCert (fld 5 x)) (decCert (rest 6 x))
      else if n % 16 = 12 then .extra (decJudg (fld 0 x)) (decDefEq (fld 1 x)) (decList decLevel (rest 2 x))
      else if n % 16 = 13 then .projDF (decJudg (fld 0 x)) (decName (fld 1 x)) ((fld 2 x)) (decList decLevel (fld 3 x)) (decList decExpr (fld 4 x)) (decList decExpr (fld 5 x)) (decList decExpr (fld 6 x)) (decList decExpr (fld 7 x)) (decLevel (fld 8 x)) (decExpr (fld 9 x)) (decExpr (fld 10 x)) (decCert (fld 11 x)) (decCert (fld 12 x)) (decCert (rest 13 x))
      else if n % 16 = 14 then .projIota (decJudg (fld 0 x)) (decName (fld 1 x)) ((fld 2 x)) (decList decLevel (fld 3 x)) (decList decExpr (fld 4 x)) (decList decExpr (fld 5 x)) (decList decExpr (fld 6 x)) (decCert (fld 7 x)) (decCert (fld 8 x)) (decCert (rest 9 x))
      else .projEta (decJudg (fld 0 x)) (decName (fld 1 x)) (decList decLevel (fld 2 x)) (decList decExpr (fld 3 x)) (decExpr (fld 4 x)) (decCert (fld 5 x)) (decCert (rest 6 x)) := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [decCert, decCertAux]
    by_cases h0 : (m + 1) % 16 = 0
    · simp [h0]
    · have hlt : (m + 1) / 16 ≤ m := Nat.le_of_lt_succ (div_lt_of_mod (by decide) h0)
      have hf : ∀ i, decCertAux m (fld i ((m + 1) / 16)) = decCertAux (fld i ((m + 1) / 16)) (fld i ((m + 1) / 16)) :=
        fun i => decCertAux_eq m _ (Nat.le_trans (fld_le i _) hlt)
      have hr : ∀ i, decCertAux m (rest i ((m + 1) / 16)) = decCertAux (rest i ((m + 1) / 16)) (rest i ((m + 1) / 16)) :=
        fun i => decCertAux_eq m _ (Nat.le_trans (rest_le i _) hlt)
      simp only [h0, ↓reduceIte, hf, hr]

theorem decCert_enc (c : Cert) : decCert (encCert c) = c := by
  induction c with
  | bvar j i  =>
    rw [encCert, decCert_eq]; simp [decJudg_enc]
  | symm j c ihc =>
    rw [encCert, decCert_eq]; simp [tag_div, decJudg_enc, ihc]
  | trans j m c₁ c₂ ihc₁ ihc₂ =>
    rw [encCert, decCert_eq]; simp [tag_div, decExpr_enc, decJudg_enc, ihc₁, ihc₂]
  | sortDF j l l'  =>
    rw [encCert, decCert_eq]; simp [tag_div, decJudg_enc, decLevel_enc]
  | constDF j n ci ls ls'  =>
    rw [encCert, decCert_eq]; simp [tag_div, decConst_enc, decJudg_enc, decList_enc decLevel_enc, decName_enc]
  | appDF j A B f f' a a' c₁ c₂ ihc₁ ihc₂ =>
    rw [encCert, decCert_eq]; simp [tag_div, decExpr_enc, decJudg_enc, ihc₁, ihc₂]
  | lamDF j u A A' b b' B c₁ c₂ ihc₁ ihc₂ =>
    rw [encCert, decCert_eq]; simp [tag_div, decExpr_enc, decJudg_enc, decLevel_enc, ihc₁, ihc₂]
  | forallEDF j u v A A' b b' c₁ c₂ ihc₁ ihc₂ =>
    rw [encCert, decCert_eq]; simp [tag_div, decExpr_enc, decJudg_enc, decLevel_enc, ihc₁, ihc₂]
  | defeqDF j u A B c₁ c₂ ihc₁ ihc₂ =>
    rw [encCert, decCert_eq]; simp [tag_div, decExpr_enc, decJudg_enc, decLevel_enc, ihc₁, ihc₂]
  | beta j A e B e' c₁ c₂ ihc₁ ihc₂ =>
    rw [encCert, decCert_eq]; simp [tag_div, decExpr_enc, decJudg_enc, ihc₁, ihc₂]
  | eta j e A B c ihc =>
    rw [encCert, decCert_eq]; simp [tag_div, decExpr_enc, decJudg_enc, ihc]
  | proofIrrel j p h h' c₁ c₂ c₃ ihc₁ ihc₂ ihc₃ =>
    rw [encCert, decCert_eq]; simp [tag_div, decExpr_enc, decJudg_enc, ihc₁, ihc₂, ihc₃]
  | extra j df ls  =>
    rw [encCert, decCert_eq]; simp [tag_div, decDefEq_enc, decJudg_enc, decList_enc decLevel_enc]
  | projDF j s k ls AsR IR AsR' IR' u e e' c₁ c₂ c₃ ihc₁ ihc₂ ihc₃ =>
    rw [encCert, decCert_eq]; simp [tag_div, decExpr_enc, decJudg_enc, decLevel_enc, decList_enc decExpr_enc, decList_enc decLevel_enc, decName_enc, ihc₁, ihc₂, ihc₃]
  | projIota j s k ls AsR fsR IR c₁ c₂ c₃ ihc₁ ihc₂ ihc₃ =>
    rw [encCert, decCert_eq]; simp [tag_div, decJudg_enc, decList_enc decExpr_enc, decList_enc decLevel_enc, decName_enc, ihc₁, ihc₂, ihc₃]
  | projEta j s ls AsR e c₁ c₂ ihc₁ ihc₂ =>
    rw [encCert, decCert_eq]; simp [tag_div, decExpr_enc, decJudg_enc, decList_enc decExpr_enc, decList_enc decLevel_enc, decName_enc, ihc₁, ihc₂]

theorem encCert_dec (n : Nat) : encCert (decCert n) = n := by
  refine PR.strongInd (P := fun n => encCert (decCert n) = n) (fun n ih => ?_) n
  have hd := Nat.div_add_mod n 16
  have hm := Nat.mod_lt n (show 16 > 0 by decide)
  rw [decCert_eq]
  dsimp only
  by_cases h0 : n % 16 = 0
  · rw [ite_eq_left h0]; rw [encCert, encJudg_dec, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h0]
  have hl := div_lt_of_mod (by decide) h0
  have ihf : ∀ i, encCert (decCert (fld i (n / 16))) = fld i (n / 16) :=
    fun i => ih _ (Nat.lt_of_le_of_lt (fld_le _ _) hl)
  have ihr : ∀ i, encCert (decCert (rest i (n / 16))) = rest i (n / 16) :=
    fun i => ih _ (Nat.lt_of_le_of_lt (rest_le _ _) hl)
  by_cases h1 : n % 16 = 1
  · rw [ite_eq_left h1]; rw [encCert, encJudg_dec, ihr 1, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h1]
  by_cases h2 : n % 16 = 2
  · rw [ite_eq_left h2]; rw [encCert, encJudg_dec, encExpr_dec, ihf 2, ihr 3, pair_fld_rest 2, pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h2]
  by_cases h3 : n % 16 = 3
  · rw [ite_eq_left h3]; rw [encCert, encJudg_dec, encLevel_dec, encLevel_dec, pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h3]
  by_cases h4 : n % 16 = 4
  · rw [ite_eq_left h4]; rw [encCert, encJudg_dec, encName_dec, encConst_dec, encList_dec encLevel_dec, encList_dec encLevel_dec, pair_fld_rest 3, pair_fld_rest 2, pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h4]
  by_cases h5 : n % 16 = 5
  · rw [ite_eq_left h5]; rw [encCert, encJudg_dec, encExpr_dec, encExpr_dec, encExpr_dec, encExpr_dec, encExpr_dec, encExpr_dec, ihf 7, ihr 8, pair_fld_rest 7, pair_fld_rest 6, pair_fld_rest 5, pair_fld_rest 4, pair_fld_rest 3, pair_fld_rest 2, pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h5]
  by_cases h6 : n % 16 = 6
  · rw [ite_eq_left h6]; rw [encCert, encJudg_dec, encLevel_dec, encExpr_dec, encExpr_dec, encExpr_dec, encExpr_dec, encExpr_dec, ihf 7, ihr 8, pair_fld_rest 7, pair_fld_rest 6, pair_fld_rest 5, pair_fld_rest 4, pair_fld_rest 3, pair_fld_rest 2, pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h6]
  by_cases h7 : n % 16 = 7
  · rw [ite_eq_left h7]; rw [encCert, encJudg_dec, encLevel_dec, encLevel_dec, encExpr_dec, encExpr_dec, encExpr_dec, encExpr_dec, ihf 7, ihr 8, pair_fld_rest 7, pair_fld_rest 6, pair_fld_rest 5, pair_fld_rest 4, pair_fld_rest 3, pair_fld_rest 2, pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h7]
  by_cases h8 : n % 16 = 8
  · rw [ite_eq_left h8]; rw [encCert, encJudg_dec, encLevel_dec, encExpr_dec, encExpr_dec, ihf 4, ihr 5, pair_fld_rest 4, pair_fld_rest 3, pair_fld_rest 2, pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h8]
  by_cases h9 : n % 16 = 9
  · rw [ite_eq_left h9]; rw [encCert, encJudg_dec, encExpr_dec, encExpr_dec, encExpr_dec, encExpr_dec, ihf 5, ihr 6, pair_fld_rest 5, pair_fld_rest 4, pair_fld_rest 3, pair_fld_rest 2, pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h9]
  by_cases h10 : n % 16 = 10
  · rw [ite_eq_left h10]; rw [encCert, encJudg_dec, encExpr_dec, encExpr_dec, encExpr_dec, ihr 4, pair_fld_rest 3, pair_fld_rest 2, pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h10]
  by_cases h11 : n % 16 = 11
  · rw [ite_eq_left h11]; rw [encCert, encJudg_dec, encExpr_dec, encExpr_dec, encExpr_dec, ihf 4, ihf 5, ihr 6, pair_fld_rest 5, pair_fld_rest 4, pair_fld_rest 3, pair_fld_rest 2, pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h11]
  by_cases h12 : n % 16 = 12
  · rw [ite_eq_left h12]; rw [encCert, encJudg_dec, encDefEq_dec, encList_dec encLevel_dec, pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h12]
  by_cases h13 : n % 16 = 13
  · rw [ite_eq_left h13]; rw [encCert, encJudg_dec, encName_dec, encList_dec encLevel_dec, encList_dec encExpr_dec, encList_dec encExpr_dec, encList_dec encExpr_dec, encList_dec encExpr_dec, encLevel_dec, encExpr_dec, encExpr_dec, ihf 11, ihf 12, ihr 13, pair_fld_rest 12, pair_fld_rest 11, pair_fld_rest 10, pair_fld_rest 9, pair_fld_rest 8, pair_fld_rest 7, pair_fld_rest 6, pair_fld_rest 5, pair_fld_rest 4, pair_fld_rest 3, pair_fld_rest 2, pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h13]
  by_cases h14 : n % 16 = 14
  · rw [ite_eq_left h14]; rw [encCert, encJudg_dec, encName_dec, encList_dec encLevel_dec, encList_dec encExpr_dec, encList_dec encExpr_dec, encList_dec encExpr_dec, ihf 7, ihf 8, ihr 9, pair_fld_rest 8, pair_fld_rest 7, pair_fld_rest 6, pair_fld_rest 5, pair_fld_rest 4, pair_fld_rest 3, pair_fld_rest 2, pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega
  rw [ite_eq_right h14]
  rw [encCert, encJudg_dec, encName_dec, encList_dec encLevel_dec, encList_dec encExpr_dec, encExpr_dec, ihf 5, ihr 6, pair_fld_rest 5, pair_fld_rest 4, pair_fld_rest 3, pair_fld_rest 2, pair_fld_rest 1, pair_fld_rest 0]; simp only [rest_zero]; omega

theorem encCert_inj {c c' : Cert} (h : encCert c = encCert c') : c = c' := by
  rw [← decCert_enc c, h, decCert_enc]

run_cmd do
  for decl in [``PR.numC, ``encList, ``decList, ``encChars, ``decChars,
      ``encString, ``decString, ``encName, ``decName, ``encLevel, ``decLevel,
      ``encExpr, ``decExpr, ``encCert, ``decCert] do
    for ax in ← Lean.collectAxioms decl do
      Lean.throwError m!"{decl} depends on {ax}"

end Incomplete
