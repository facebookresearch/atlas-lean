/-
Copyright (c) 2026 Adam Kiezun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Kiezun
-/
module

@[expose] public section

/-!
# The reflected CRC shift register

A CRC over `F₂` with generator `g = X^r + p` (`deg p < r`) is computed in software with an `r`-bit
register. In the reflected (least significant bit first) form, bit `i` of the register holds the
coefficient of `X^(r - 1 - i)` and the generator is stored as `P`, the bit reversal of `p`. One
step shifts the register right, which multiplies it by `X`, and XORs `P` when the bit shifted
out, the coefficient of `X^r`, was set (`crcBit`). This is the loop of RFC 1952 §8,
`if (c & 1) c = poly ^ (c >> 1); else c = c >> 1;`. An octet is XORed into the low bits and
followed by eight steps (`crcByte`), and `crcReg` runs the register over an octet string.

The executable operations accept arbitrary natural numbers. The width lemmas show when a
reflected generator and initial state fit an `r`-bit register.

* `crcBit_xor`, `crcBits_xor`: the register is linear over `F₂`.
* `crcBits_add`, `crcBits_shift`: steps compose, and bits above the low end leave without
  feedback, so a word XORed in after `n` steps enters `n` bits higher (`crcBits_crcBits_xor`).
* `crcBits_split`: the identity behind byte-at-a-time table lookup, and `slice4_eq_crcByte4`:
  four table lookups (slice-by-4) give four byte steps of a 32-bit register.
* `crcBits_lt`, `crcByte_lt`, `crcReg_lt`: a generator below `2^w` keeps the register below
  `2^w`.

`CSLibExt.Coding.CRCRegisterCorrectness` proves that the register computes the remainder of the
polynomial-level encoder `Cslib.CodingTheory.CRC.encode`. This module needs only Lean core, so
executable CRC specifications can use it without Mathlib.

Copied from Adam Kiezun's Lean formalization of the Internet checksum and CRCs.

## References

* P. Deutsch, *GZIP file format specification version 4.3*, RFC 1952, 1996, §8.
* D. V. Sarwate, "Computation of cyclic redundancy checks via table look-up", *Communications of
  the ACM* 31 (1988), 1008-1013.
* M. E. Kounavis, F. L. Berry, "Novel table lookup-based algorithms for high-performance CRC
  generation", *IEEE Transactions on Computers* 57 (2008), 1550-1560.
-/

namespace Cslib.CodingTheory.CRC

/-- One step of the reflected register with reflected generator `P`: shift right, and XOR `P`
when the bit shifted out was set. -/
def crcBit (P c : Nat) : Nat := if c % 2 = 1 then c / 2 ^^^ P else c / 2

/-- `n` steps of the register. -/
def crcBits (P : Nat) : Nat → Nat → Nat
  | 0, c => c
  | n + 1, c => crcBits P n (crcBit P c)

/-- One octet, least significant bit first: XOR it into the low bits, then take eight steps. -/
def crcByte (P c : Nat) (b : UInt8) : Nat := crcBits P 8 (c ^^^ b.toNat)

/-- Process the octets in order from the initial register state `c`. -/
def crcReg (P c : Nat) (bytes : List UInt8) : Nat := bytes.foldl (crcByte P) c

/-- Zero steps leave the register unchanged. -/
@[simp] theorem crcBits_zero (P c : Nat) : crcBits P 0 c = c := rfl

/-- Take one bit step and then take the remaining `n` steps. -/
theorem crcBits_succ (P n c : Nat) : crcBits P (n + 1) c = crcBits P n (crcBit P c) := rfl

/-- An empty input leaves the register unchanged. -/
@[simp] theorem crcReg_nil (P c : Nat) : crcReg P c [] = c := rfl

/-- Process the first octet before running the register on the rest of the input. -/
@[simp] theorem crcReg_cons (P c : Nat) (b : UInt8) (bs : List UInt8) :
    crcReg P c (b :: bs) = crcReg P (crcByte P c b) bs := rfl

/-- Processing two input chunks in succession gives the register of their concatenation. -/
theorem crcReg_append (P c : Nat) (bs₁ bs₂ : List UInt8) :
    crcReg P c (bs₁ ++ bs₂) = crcReg P (crcReg P c bs₁) bs₂ := by
  simp [crcReg]

/-! ## Linearity and shifts -/

/-- The step is linear over `F₂`. -/
theorem crcBit_xor (P a b : Nat) : crcBit P (a ^^^ b) = crcBit P a ^^^ crcBit P b := by
  unfold crcBit
  rw [Nat.xor_div_two]
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;>
    simp only [Nat.xor_mod_two_eq_one, ha, hb, iff_true, iff_false, not_true_eq_false,
      not_false_eq_true, ↓reduceIte]
  · rw [Nat.xor_assoc, ← Nat.xor_assoc P, Nat.xor_comm P, Nat.xor_assoc, Nat.xor_self,
      Nat.xor_zero]
  · ac_rfl
  · ac_rfl

/-- The iterated step preserves XOR. -/
theorem crcBits_xor (P n a b : Nat) :
    crcBits P n (a ^^^ b) = crcBits P n a ^^^ crcBits P n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [crcBits, crcBit_xor, ih]

/-- Taking `n` steps followed by `m` steps is taking `n + m` steps. -/
theorem crcBits_add (P m n x : Nat) : crcBits P m (crcBits P n x) = crcBits P (n + m) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [crcBits_succ, ih, show n + 1 + m = (n + m) + 1 by omega, crcBits_succ]

/-- With `n` zero low bits, the first `n` steps shift the word right without feedback. -/
theorem crcBits_shift (P n y : Nat) : crcBits P n (y * 2 ^ n) = y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    have h1 : y * 2 ^ (n + 1) % 2 = 0 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ _
    have h2 : y * 2 ^ (n + 1) / 2 = y * 2 ^ n := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_div_cancel _ (by decide)
    rw [crcBits_succ, crcBit, h1, ite_eq_right (by decide), h2, ih]

/-- XORing `b` into the register after `n` steps is XORing `b * 2^n` into it before them. -/
theorem crcBits_crcBits_xor (P m n y b : Nat) :
    crcBits P m (crcBits P n y ^^^ b) = crcBits P (n + m) (y ^^^ b * 2 ^ n) := by
  conv => lhs; rw [← crcBits_shift P n b]
  rw [← crcBits_xor, crcBits_add]

private theorem mod_xor_div (x n : Nat) : x = x % 2 ^ n ^^^ x / 2 ^ n * 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  by_cases h : i < n
  · simp [h, show ¬n ≤ i by omega]
  · simp [h, show n ≤ i by omega, show i - n + n = i by omega]

/-- **Table lookup**: `n` steps of `x` are the `n` steps of its low `n` bits, which a table
indexed by those bits supplies, XOR the remaining bits shifted down. -/
theorem crcBits_split (P n x : Nat) :
    crcBits P n x = crcBits P n (x % 2 ^ n) ^^^ x / 2 ^ n := by
  conv => lhs; rw [mod_xor_div x n]
  rw [crcBits_xor, crcBits_shift]

/-! ## Bounds -/

/-- A bit step stays within width `w` when both inputs fit. -/
theorem crcBit_lt {w P c : Nat} (hP : P < 2 ^ w) (hc : c < 2 ^ w) : crcBit P c < 2 ^ w := by
  unfold crcBit
  split
  · exact Nat.xor_lt_two_pow (by omega) hP
  · omega

/-- Bits above the register's width leave after enough steps: starting from `x < 2 ^ (w + n)`,
`n` steps take the value below `2^w`, when the generator satisfies `P < 2^w`. -/
theorem crcBits_lt_of_lt {w n P x : Nat} (hP : P < 2 ^ w) (hx : x < 2 ^ (w + n)) :
    crcBits P n x < 2 ^ w := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    have hw : 2 ^ w ≤ 2 ^ (w + n) := Nat.pow_le_pow_right (by decide) (by omega)
    have hx2 : x / 2 < 2 ^ (w + n) := by
      rw [show w + (n + 1) = (w + n) + 1 by omega, Nat.pow_succ] at hx
      omega
    rw [crcBits_succ]
    apply ih
    unfold crcBit
    split
    · exact Nat.xor_lt_two_pow hx2 (by omega)
    · exact hx2

/-- Iterating the bit step preserves the width bound, when the generator and starting value are below `2^w`. -/
theorem crcBits_lt {w n P c : Nat} (hP : P < 2 ^ w) (hc : c < 2 ^ w) :
    crcBits P n c < 2 ^ w :=
  crcBits_lt_of_lt hP (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))

/-- A byte step preserves the width bound, including widths below eight, when the generator and starting value are below `2^w`. -/
theorem crcByte_lt {w P c : Nat} (hP : P < 2 ^ w) (hc : c < 2 ^ w) (b : UInt8) :
    crcByte P c b < 2 ^ w := by
  have h1 : 2 ^ w ≤ 2 ^ (w + 8) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ 8 ≤ 2 ^ (w + 8) := Nat.pow_le_pow_right (by decide) (by omega)
  have hb := b.toNat_lt
  exact crcBits_lt_of_lt hP (Nat.xor_lt_two_pow (by omega) (by omega))

/-- The register stays within its width over the entire input, when the generator and starting value are below `2^w`. -/
theorem crcReg_lt {w P c : Nat} (hP : P < 2 ^ w) (hc : c < 2 ^ w) (bytes : List UInt8) :
    crcReg P c bytes < 2 ^ w := by
  induction bytes generalizing c with
  | nil => exact hc
  | cons b bs ih => exact ih (crcByte_lt hP hc b)

/-! ## Slice-by-4 -/

/-- Four byte steps are 32 steps of the register XOR the little-endian word of the octets. -/
theorem crcByte4 (P c : Nat) (b0 b1 b2 b3 : UInt8) :
    crcByte P (crcByte P (crcByte P (crcByte P c b0) b1) b2) b3 =
      crcBits P 32 (c ^^^ b0.toNat ^^^ b1.toNat * 2 ^ 8 ^^^ b2.toNat * 2 ^ 16 ^^^
        b3.toNat * 2 ^ 24) := by
  unfold crcByte
  rw [crcBits_crcBits_xor P 8 8 (c ^^^ b0.toNat) b1.toNat,
    crcBits_crcBits_xor P 8 16 (c ^^^ b0.toNat ^^^ b1.toNat * 2 ^ 8) b2.toNat,
    crcBits_crcBits_xor P 8 24 (c ^^^ b0.toNat ^^^ b1.toNat * 2 ^ 8 ^^^ b2.toNat * 2 ^ 16)
      b3.toNat]

private theorem xor_mul_two_pow (a b k : Nat) : (a ^^^ b) * 2 ^ k = a * 2 ^ k ^^^ b * 2 ^ k := by
  have := @Nat.shiftLeft_xor_distrib k a b
  simpa [Nat.shiftLeft_eq] using this

private theorem split32 (c : Nat) (hc : c < 2 ^ 32) :
    c = c % 256 ^^^ c / 256 % 256 * 2 ^ 8 ^^^ c / 65536 % 256 * 2 ^ 16 ^^^
      c / 16777216 % 256 * 2 ^ 24 := by
  have s0 : c = c % 256 ^^^ c / 256 * 2 ^ 8 := mod_xor_div c 8
  have s1 : c / 256 = c / 256 % 256 ^^^ c / 256 / 256 * 2 ^ 8 := mod_xor_div (c / 256) 8
  have s2 : c / 65536 = c / 65536 % 256 ^^^ c / 65536 / 256 * 2 ^ 8 := mod_xor_div (c / 65536) 8
  have e1 : c / 256 / 256 = c / 65536 := by omega
  have e2 : c / 65536 / 256 = c / 16777216 := by omega
  have e3 : c / 16777216 % 256 = c / 16777216 := by omega
  rw [e1] at s1
  rw [e2] at s2
  conv => lhs; rw [s0, s1, xor_mul_two_pow, s2, xor_mul_two_pow, xor_mul_two_pow]
  rw [e3]
  simp only [Nat.mul_assoc, ← Nat.pow_add]
  ac_rfl

/-- **Slice-by-4**: for a 32-bit register `c`, four lookups in the tables
`T k i = crcBits P (8 * (k + 1)) i`, indexed by the octets XOR the register's octets, give four
byte steps. -/
theorem slice4_eq_crcByte4 (P c : Nat) (hc : c < 2 ^ 32) (b0 b1 b2 b3 : UInt8) :
    crcBits P 32 (b0.toNat ^^^ c % 256) ^^^ crcBits P 24 (b1.toNat ^^^ c / 256 % 256) ^^^
      crcBits P 16 (b2.toNat ^^^ c / 65536 % 256) ^^^
      crcBits P 8 (b3.toNat ^^^ c / 16777216 % 256) =
    crcByte P (crcByte P (crcByte P (crcByte P c b0) b1) b2) b3 := by
  rw [crcByte4]
  conv => rhs; rw [split32 c hc]
  have h24 : ∀ y, crcBits P 24 y = crcBits P 32 (y * 2 ^ 8) := by
    intro y; rw [show (32 : Nat) = 8 + 24 by rfl, ← crcBits_add, crcBits_shift]
  have h16 : ∀ y, crcBits P 16 y = crcBits P 32 (y * 2 ^ 16) := by
    intro y; rw [show (32 : Nat) = 16 + 16 by rfl, ← crcBits_add, crcBits_shift]
  have h8 : ∀ y, crcBits P 8 y = crcBits P 32 (y * 2 ^ 24) := by
    intro y; rw [show (32 : Nat) = 24 + 8 by rfl, ← crcBits_add, crcBits_shift]
  rw [h24, h16, h8, ← crcBits_xor, ← crcBits_xor, ← crcBits_xor]
  congr 1
  simp only [xor_mul_two_pow]
  ac_rfl

end Cslib.CodingTheory.CRC
