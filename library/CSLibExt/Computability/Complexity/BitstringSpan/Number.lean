/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BitstringSpan

/-!
# Comparing numerals stored in spans

Mathlib's `Computability.decodeNat` reads a list of bits least significant bit first and accepts
every list: a nonempty list whose last bit is false reads as if a true bit followed it. The
canonical length and bits of a span (`canonLen`, `canonBit`) undo this, so that two numerals are
equal, or ordered, exactly as their canonical forms are, compared from the top bit down.

* `fieldEq_iff`, `fieldLt_iff`: the bitwise tests `fieldEq`, `fieldLt` decide equality and order
  of the values `fieldVal` of two spans, for any spans of any bitstring.
* `Represents.fieldVal_eq`: a span representing `L` has value `decodeNat L`.
-/

@[expose] public section

namespace Cslib.Complexity.BitstringSpan

open MetaMathlibExt.BitstringEncoding

/-! ### Numbers stored in spans -/

/-- **Value of a bit sequence.** For a sequence of bits $r_0, r_1, \dots$ and $k \in \mathbb{N}$,
the number $\sum_{i < k} r_i 2^i$ (least significant bit first). -/
def bitsVal (r : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bitsVal r k + (r k).toNat * 2 ^ k

/-- **Equality of bit sequences below a bound.** Whether $r_i = s_i$ for all $i < k$, checked
from the top bit down. -/
def bitsEqBelow (r s : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => (r k == s k) && bitsEqBelow r s k

/-- **Comparison of bit sequences below a bound.** Scanning $i = k - 1, k - 2, \dots, 0$, the
answer at the first $i$ with $r_i \ne s_i$ is $s_i$, and false if there is no such $i$: whether
$\sum_{i < k} r_i 2^i < \sum_{i < k} s_i 2^i$. -/
def bitsLtBelow (r s : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => if r k = s k then bitsLtBelow r s k else s k

/-- **Canonical length of a number span.** For a span $f$ of $x$ read as a binary numeral, least
significant bit first: $0$ if $f$ is empty, $|f|$ if its last bit is true, and $|f| + 1$ if its
last bit is false. Mathlib's `Computability.decodeNat` reads a nonempty numeral whose last bit
is false as if a true bit followed it. -/
def canonLen (x : List Bool) (f : Span) : ℕ :=
  if f.len = 0 then 0 else if f.bit x (f.len - 1) then f.len else f.len + 1

/-- **Canonical bits of a number span.** The $k$-th canonical bit of a span $f$ of $x$ is its
$k$-th bit for $k < |f|$ and true otherwise. -/
def canonBit (x : List Bool) (f : Span) (k : ℕ) : Bool :=
  if k < f.len then f.bit x k else true

/-- **Value of a number span.** The value of a span $f$ of $x$ is
$\sum_{k < c} b_k 2^k$, where $c$ is its canonical length and $b_k$ its canonical bits; it
equals Mathlib's `Computability.decodeNat` of the bits of $f$ (`Represents.fieldVal_eq`). -/
def fieldVal (x : List Bool) (f : Span) : ℕ :=
  bitsVal (canonBit x f) (canonLen x f)

/-- **Equality of two number spans.** For spans $f, g$ of $x$: their canonical lengths agree and
so do their canonical bits below it. -/
def fieldEq (x : List Bool) (f g : Span) : Bool :=
  canonLen x f == canonLen x g && bitsEqBelow (canonBit x f) (canonBit x g) (canonLen x f)

/-- **Order of two number spans.** For spans $f, g$ of $x$: the canonical length of $f$ is
smaller, or the canonical lengths agree and, at the most significant canonical bit where they
differ, $g$ has a true bit. -/
def fieldLt (x : List Bool) (f g : Span) : Bool :=
  decide (canonLen x f < canonLen x g) ||
    (canonLen x f == canonLen x g && bitsLtBelow (canonBit x f) (canonBit x g) (canonLen x f))

/-- **Bound on bit-sequence values.** $\sum_{i < k} r_i 2^i < 2^k$. -/
theorem bitsVal_lt (r : ℕ → Bool) (k : ℕ) : bitsVal r k < 2 ^ k := by
  induction k with
  | zero => simp [bitsVal]
  | succ k ih =>
    have : (r k).toNat ≤ 1 := Bool.toNat_le _
    have : (r k).toNat * 2 ^ k ≤ 2 ^ k := by nlinarith
    rw [bitsVal, pow_succ]
    omega

/-- **Equality test of bit sequences.** The test `bitsEqBelow r s k` returns true exactly when
$\sum_{i<k} r_i 2^i = \sum_{i<k} s_i 2^i$. -/
theorem bitsEqBelow_iff (r s : ℕ → Bool) (k : ℕ) :
    bitsEqBelow r s k = true ↔ bitsVal r k = bitsVal s k := by
  induction k with
  | zero => simp [bitsEqBelow, bitsVal]
  | succ k ih =>
    have hr := bitsVal_lt r k
    have hs := bitsVal_lt s k
    simp only [bitsEqBelow, Bool.and_eq_true, beq_iff_eq, ih, bitsVal]
    cases r k <;> cases s k <;> simp <;> omega

/-- **Order test of bit sequences.** The test `bitsLtBelow r s k` returns true exactly when
$\sum_{i<k} r_i 2^i < \sum_{i<k} s_i 2^i$. -/
theorem bitsLtBelow_iff (r s : ℕ → Bool) (k : ℕ) :
    bitsLtBelow r s k = true ↔ bitsVal r k < bitsVal s k := by
  induction k with
  | zero => simp [bitsLtBelow, bitsVal]
  | succ k ih =>
    have hr := bitsVal_lt r k
    have hs := bitsVal_lt s k
    simp only [bitsLtBelow, bitsVal]
    cases r k <;> cases s k <;> simp [ih] <;> omega

/-- **Values depend only on the bits below the bound.** If $r_i = s_i$ for all $i < k$, then
$\sum_{i<k} r_i 2^i = \sum_{i<k} s_i 2^i$. -/
theorem bitsVal_congr {r s : ℕ → Bool} {k : ℕ} (h : ∀ i < k, r i = s i) :
    bitsVal r k = bitsVal s k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [bitsVal, ih (fun i hi => h i (by omega)), h k (by omega)]

/-- **Splitting off the least significant bit.** $\sum_{i < k+1} r_i 2^i = r_0 + 2 \sum_{i<k}
r_{i+1} 2^i$. -/
theorem bitsVal_succ' (r : ℕ → Bool) (k : ℕ) :
    bitsVal r (k + 1) = (r 0).toNat + 2 * bitsVal (fun i => r (i + 1)) k := by
  induction k with
  | zero => simp [bitsVal]
  | succ k ih =>
    rw [bitsVal, ih, bitsVal, pow_succ]
    ring

/-- **The top canonical bit is true.** If the canonical length of $f$ is $c + 1$, its canonical bit
$c$ is true. -/
theorem canonBit_top (x : List Bool) (f : Span) {c : ℕ} (hc : canonLen x f = c + 1) :
    canonBit x f c = true := by
  unfold canonLen at hc
  unfold canonBit
  by_cases h1 : f.len = 0
  · simp [h1] at hc
  cases hb : f.bit x (f.len - 1)
  · simp only [h1, hb, ↓reduceIte, Bool.false_eq_true] at hc
    simp [show ¬c < f.len by omega]
  · simp only [h1, hb, ↓reduceIte] at hc
    rw [show c = f.len - 1 by omega]
    simp [hb, show f.len - 1 < f.len by omega]

/-- **Lower bound on span values.** If the canonical length of $f$ is $c + 1$, the value of $f$ is
at least $2^c$. -/
theorem pow_le_fieldVal (x : List Bool) (f : Span) {c : ℕ} (hc : canonLen x f = c + 1) :
    2 ^ c ≤ fieldVal x f := by
  rw [fieldVal, hc, bitsVal, canonBit_top x f hc]
  simp

/-- **Upper bound on span values.** The value of $f$ is less than $2$ to the canonical length of
$f$. -/
theorem fieldVal_lt (x : List Bool) (f : Span) : fieldVal x f < 2 ^ canonLen x f :=
  bitsVal_lt _ _

/-- **Shorter canonical numerals are smaller.** If the canonical length of $f$ is less than that of
$g$, the value of $f$ is less than the value of $g$. -/
theorem fieldVal_lt_of_canonLen_lt {x : List Bool} {f g : Span}
    (h : canonLen x f < canonLen x g) : fieldVal x f < fieldVal x g := by
  obtain ⟨c, hc⟩ : ∃ c, canonLen x g = c + 1 := ⟨canonLen x g - 1, by omega⟩
  calc fieldVal x f < 2 ^ canonLen x f := fieldVal_lt x f
    _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ fieldVal x g := pow_le_fieldVal x g hc

/-- **Equality test of number spans.** For spans $f, g$ of $x$, the bitwise test `fieldEq`
returns true exactly when their values are equal. -/
theorem fieldEq_iff (x : List Bool) (f g : Span) :
    fieldEq x f g = true ↔ fieldVal x f = fieldVal x g := by
  rw [fieldEq, Bool.and_eq_true, beq_iff_eq, bitsEqBelow_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [fieldVal, fieldVal, ← h1, h2]
  · intro h
    have hc : canonLen x f = canonLen x g := by
      rcases lt_trichotomy (canonLen x f) (canonLen x g) with h' | h' | h'
      · exact absurd h (fieldVal_lt_of_canonLen_lt h').ne
      · exact h'
      · exact absurd h (fieldVal_lt_of_canonLen_lt h').ne'
    refine ⟨hc, ?_⟩
    rw [fieldVal, fieldVal, ← hc] at h
    exact h

/-- **Order test of number spans.** For spans $f, g$ of $x$, the bitwise test `fieldLt`
returns true exactly when the value of $f$ is less than the value of $g$. -/
theorem fieldLt_iff (x : List Bool) (f g : Span) :
    fieldLt x f g = true ↔ fieldVal x f < fieldVal x g := by
  rw [fieldLt, Bool.or_eq_true, decide_eq_true_iff, Bool.and_eq_true, beq_iff_eq,
    bitsLtBelow_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact fieldVal_lt_of_canonLen_lt h
    · rw [fieldVal, fieldVal, ← h1]; exact h2
  · intro h
    rcases lt_trichotomy (canonLen x f) (canonLen x g) with h' | h' | h'
    · exact Or.inl h'
    · refine Or.inr ⟨h', ?_⟩
      rw [fieldVal, fieldVal, ← h'] at h
      exact h
    · exact absurd h (fieldVal_lt_of_canonLen_lt h').le.not_gt

/-! ### Values of represented numerals -/

private theorem decodeNat_cons {b : Bool} {L : List Bool} (hL : L ≠ []) :
    Computability.decodeNat (b :: L) = b.toNat + 2 * Computability.decodeNat L := by
  have key : Computability.decodeNat L = (Computability.decodePosNum L : ℕ) := by
    simp [Computability.decodeNat, Computability.decodeNum, hL]
  simp only [Computability.decodeNat, Computability.decodeNum, List.cons_ne_nil,
    ↓reduceIte] at key ⊢
  rw [key]
  cases b <;> simp [Computability.decodePosNum, hL, PosNum.cast_bit0, PosNum.cast_bit1] <;> ring

/-- Canonical length of a list numeral. -/
private def canonLenL (L : List Bool) : ℕ :=
  if L.length = 0 then 0 else if L.getD (L.length - 1) false then L.length else L.length + 1

/-- Canonical bits of a list numeral. -/
private def canonBitL (L : List Bool) (k : ℕ) : Bool :=
  if k < L.length then L.getD k false else true

private theorem decodeNat_eq_bitsVal (L : List Bool) :
    Computability.decodeNat L = bitsVal (canonBitL L) (canonLenL L) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rcases eq_or_ne L [] with rfl | hL
    · cases b <;> decide
    · have hlen : L.length ≠ 0 := by simpa using hL
      have hc : canonLenL (b :: L) = canonLenL L + 1 := by
        simp only [canonLenL, List.length_cons]
        rw [show L.length + 1 - 1 = (L.length - 1) + 1 by omega, List.getD_cons_succ]
        simp [hlen]
        split_ifs <;> omega
      have h0 : canonBitL (b :: L) 0 = b := by simp [canonBitL]
      have h1 : bitsVal (fun i => canonBitL (b :: L) (i + 1)) (canonLenL L) =
          bitsVal (canonBitL L) (canonLenL L) :=
        bitsVal_congr fun i _ => by simp [canonBitL]
      rw [decodeNat_cons hL, ih, hc, bitsVal_succ', h0, h1]

/-- **Values of represented numerals.** If a span $f$ of $x$ represents the list $L$, the value
of $f$ is Mathlib's `Computability.decodeNat L`. -/
theorem Represents.fieldVal_eq {x : List Bool} {f : Span} {L : List Bool}
    (h : Represents x f L) : fieldVal x f = Computability.decodeNat L := by
  rw [decodeNat_eq_bitsVal]
  have hb : canonBit x f = canonBitL L := by
    funext k
    simp only [canonBit, canonBitL, h.len_eq]
    split_ifs with hk
    · exact h.bit_eq k hk
    · rfl
  have hc : canonLen x f = canonLenL L := by
    unfold canonLen canonLenL
    rw [h.len_eq]
    by_cases h1 : L.length = 0
    · simp [h1]
    · rw [h.bit_eq _ (by omega)]
  rw [fieldVal, hb, hc]

end Cslib.Complexity.BitstringSpan
