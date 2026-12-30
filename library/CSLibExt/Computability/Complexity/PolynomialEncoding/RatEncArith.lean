/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-time arithmetic on encoded rationals and Gaussian rationals

A rational number is encoded by a triple $(s, p, q)$ of a sign bit and two natural numbers, read as
$\pm p / q$, and as $0$ when $q = 0$ (`Cslib.Complexity.Classes.toRat`); a Gaussian rational is a
pair of such triples, its real and imaginary parts (`Cslib.Complexity.Classes.toComplex`). This
module defines exact arithmetic on these encodings and proves it polynomial-time for the canonical
bitstring encodings:

* `ratEncAdd`, `ratEncSub`, `ratEncMul`, `ratEncNeg` and the comparison `ratEncLe`, with
  `toRat_ratEncAdd`, `toRat_ratEncSub`, `toRat_ratEncMul`, `toRat_ratEncNeg` and
  `ratEncLe_iff`;
* `gaussAdd`, `gaussMul` and `gaussConj` on pairs, with `toComplex_gaussAdd`,
  `toComplex_gaussMul` and `toComplex_gaussConj`.

Zero denominators are normalized first: `ratEncNorm` replaces every triple $(s, p, 0)$, whose value
is $0$, by $(\mathrm{false}, 0, 1)$ and leaves every other triple unchanged. Addition,
subtraction and multiplication normalize their arguments, so their correctness holds for all
inputs, and their results always have a nonzero denominator (`ratEncAdd_den_ne_zero`, ...).
Negation flips the sign bit and keeps the denominator. No result is reduced to lowest terms:
sums, differences and products take the product of the normalized denominators as their
denominator.

The proofs of polynomial time compose the binary natural-number arithmetic of
`CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith` through raw maps that send
the encoding of each input to the encoding of its image.
-/

public section

namespace Cslib.Complexity.PolynomialEncoding.RatEncArith

open MetaMathlibExt MetaMathlibExt.BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.BinaryNatArith
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.Classes (RatEnc toRat toComplex)

/-! ### Definitions -/

/-- **Normalizing a zero denominator.** The encoding $(\mathrm{false}, 0, 1)$ of $0$ when the
denominator $q$ of $(s, p, q)$ is $0$, and $(s, p, q)$ itself otherwise. -/
@[expose] def ratEncNorm (r : RatEnc) : RatEnc := if r.2.2 = 0 then (false, 0, 1) else r

/-- **Negating an encoded rational.** $(s, p, q) \mapsto (\lnot s, p, q)$. -/
@[expose] def ratEncNeg (r : RatEnc) : RatEnc := (!r.1, r.2)

/-- **Product of encoded rationals with nonzero denominators.** The sign bits are combined by
exclusive or, and numerators and denominators are multiplied. -/
@[expose] def ratEncMulNormed (r s : RatEnc) : RatEnc := (xor r.1 s.1, r.2.1 * s.2.1, r.2.2 * s.2.2)

/-- **Product of encoded rationals.** Both arguments are first normalized (a zero denominator
becomes the encoding $(\mathrm{false}, 0, 1)$ of $0$); then the sign bits are combined by exclusive
or, and numerators and denominators are multiplied. -/
@[expose] def ratEncMul (r s : RatEnc) : RatEnc := ratEncMulNormed (ratEncNorm r) (ratEncNorm s)

/-- **Sum of encoded rationals with nonzero denominators.** For $(s, p, q)$ and $(s', p', q')$, put
$x = p q'$, $y = p' q$ and $e = q q'$. The sum is $(s, x + y, e)$ when the signs agree, and
otherwise $(s, x - y, e)$ when $y \le x$ and $(s', y - x, e)$ when $x < y$. -/
@[expose] def ratEncAddNormed (r s : RatEnc) : RatEnc :=
  if r.1 = s.1 then (r.1, r.2.1 * s.2.2 + s.2.1 * r.2.2, r.2.2 * s.2.2)
  else if s.2.1 * r.2.2 ≤ r.2.1 * s.2.2 then
    (r.1, r.2.1 * s.2.2 - s.2.1 * r.2.2, r.2.2 * s.2.2)
  else (s.1, s.2.1 * r.2.2 - r.2.1 * s.2.2, r.2.2 * s.2.2)

/-- **Sum of encoded rationals.** Both arguments are first normalized (a zero denominator becomes
the encoding $(\mathrm{false}, 0, 1)$ of $0$); then they are added over the product of their
denominators, as for arguments with nonzero denominators. -/
@[expose] def ratEncAdd (r s : RatEnc) : RatEnc := ratEncAddNormed (ratEncNorm r) (ratEncNorm s)

/-- **Difference of encoded rationals.** The difference $r - s$ is the sum of $r$ and the
negation of $s$. -/
@[expose] def ratEncSub (r s : RatEnc) : RatEnc := ratEncAdd r (ratEncNeg s)

/-- **Sign test of an encoded rational.** True when the sign bit is false or the numerator is
$0$; for a nonzero denominator this says that the value is nonnegative. -/
@[expose] def ratEncNonneg (t : RatEnc) : Bool := !t.1 || decide (t.2.1 = 0)

/-- **Comparison of encoded rationals.** The test $r \le s$ is the sign test of the difference
$s - r$. -/
@[expose] def ratEncLe (r s : RatEnc) : Bool := ratEncNonneg (ratEncSub s r)

/-- **Sum of encoded Gaussian rationals.** Real parts and imaginary parts are added. -/
@[expose] def gaussAdd (z w : RatEnc × RatEnc) : RatEnc × RatEnc :=
  (ratEncAdd z.1 w.1, ratEncAdd z.2 w.2)

/-- **Product of encoded Gaussian rationals.** The product follows
$(a + b i)(c + d i) = (ac - bd) + (ad + bc) i$, with the encoded rational operations. -/
@[expose] def gaussMul (z w : RatEnc × RatEnc) : RatEnc × RatEnc :=
  (ratEncSub (ratEncMul z.1 w.1) (ratEncMul z.2 w.2),
    ratEncAdd (ratEncMul z.1 w.2) (ratEncMul z.2 w.1))

/-- **Conjugate of an encoded Gaussian rational.** The imaginary part is negated. -/
@[expose] def gaussConj (z : RatEnc × RatEnc) : RatEnc × RatEnc := (z.1, ratEncNeg z.2)

/-! ### Values -/

-- The sign factor of a sign bit.
private def sgn (a : Bool) : ℚ := if a then -1 else 1

private theorem toRat_eq (a : Bool) (p q : ℕ) : toRat (a, p, q) = sgn a * p / q := rfl

private theorem sgn_not (a : Bool) : sgn (!a) = -sgn a := by cases a <;> norm_num [sgn]

private theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]

private theorem sgn_of_ne {a b : Bool} (h : ¬a = b) : sgn b = -sgn a := by
  cases a <;> cases b <;> first | exact absurd rfl h | norm_num [sgn]

/-- **Normalization keeps the value.** For every encoded rational $r$, normalizing a zero
denominator does not change the rational number that $r$ encodes.

Source: derived here. -/
theorem toRat_ratEncNorm (r : RatEnc) : toRat (ratEncNorm r) = toRat r := by
  obtain ⟨a, p, q⟩ := r
  unfold ratEncNorm
  split_ifs with h
  · simp only at h
    simp [toRat_eq, h]
  · rfl

/-- **Normalized denominators are nonzero.** For every encoded rational $r$, the denominator of
the normalization of $r$ is nonzero.

Source: derived here. -/
theorem ratEncNorm_den_ne_zero (r : RatEnc) : (ratEncNorm r).2.2 ≠ 0 := by
  unfold ratEncNorm
  split_ifs with h
  · simp
  · exact h

/-- **Negation negates the value.** For every encoded rational $r$, the encoding obtained by
flipping the sign bit of $r$ encodes $-q$, where $q$ is the rational number that $r$ encodes.

Source: derived here. -/
theorem toRat_ratEncNeg (r : RatEnc) : toRat (ratEncNeg r) = -toRat r := by
  obtain ⟨a, p, q⟩ := r
  simp only [ratEncNeg, toRat_eq, sgn_not]
  ring

private theorem toRat_ratEncMulNormed (r s : RatEnc) :
    toRat (ratEncMulNormed r s) = toRat r * toRat s := by
  obtain ⟨a, p, q⟩ := r
  obtain ⟨b, p', q'⟩ := s
  simp only [ratEncMulNormed, toRat_eq, sgn_xor, div_mul_div_comm]
  push_cast
  ring

/-- **Multiplication is correct.** For all encoded rationals $r$ and $s$, the product encoding
encodes the product of the rational numbers that $r$ and $s$ encode.

Source: derived here. -/
theorem toRat_ratEncMul (r s : RatEnc) : toRat (ratEncMul r s) = toRat r * toRat s := by
  rw [ratEncMul, toRat_ratEncMulNormed, toRat_ratEncNorm, toRat_ratEncNorm]

private theorem toRat_ratEncAddNormed (r s : RatEnc) (hr : r.2.2 ≠ 0) (hs : s.2.2 ≠ 0) :
    toRat (ratEncAddNormed r s) = toRat r + toRat s := by
  obtain ⟨a, p, q⟩ := r
  obtain ⟨b, p', q'⟩ := s
  simp only at hr hs
  have hq : (q : ℚ) ≠ 0 := by exact_mod_cast hr
  have hq' : (q' : ℚ) ≠ 0 := by exact_mod_cast hs
  unfold ratEncAddNormed
  simp only
  split_ifs with h1 h2
  · subst h1
    simp only [toRat_eq, div_add_div _ _ hq hq']
    push_cast
    ring
  · simp only [toRat_eq, div_add_div _ _ hq hq', sgn_of_ne h1]
    rw [Nat.cast_sub h2]
    push_cast
    ring
  · simp only [toRat_eq, div_add_div _ _ hq hq', sgn_of_ne h1]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring

/-- **Addition is correct.** For all encoded rationals $r$ and $s$, the sum encoding encodes the
sum of the rational numbers that $r$ and $s$ encode; a zero denominator counts as the value $0$.

Source: derived here. -/
theorem toRat_ratEncAdd (r s : RatEnc) : toRat (ratEncAdd r s) = toRat r + toRat s := by
  rw [ratEncAdd, toRat_ratEncAddNormed _ _ (ratEncNorm_den_ne_zero r) (ratEncNorm_den_ne_zero s),
    toRat_ratEncNorm, toRat_ratEncNorm]

/-- **Subtraction is correct.** For all encoded rationals $r$ and $s$, the difference encoding
encodes the difference of the rational numbers that $r$ and $s$ encode.

Source: derived here. -/
theorem toRat_ratEncSub (r s : RatEnc) : toRat (ratEncSub r s) = toRat r - toRat s := by
  rw [ratEncSub, toRat_ratEncAdd, toRat_ratEncNeg, sub_eq_add_neg]

private theorem ratEncAddNormed_den (r s : RatEnc) :
    (ratEncAddNormed r s).2.2 = r.2.2 * s.2.2 := by
  unfold ratEncAddNormed
  split_ifs <;> rfl

/-- **Sums have nonzero denominators.** For all encoded rationals $r$ and $s$, the denominator of
the sum encoding is nonzero.

Source: derived here. -/
theorem ratEncAdd_den_ne_zero (r s : RatEnc) : (ratEncAdd r s).2.2 ≠ 0 := by
  rw [ratEncAdd, ratEncAddNormed_den]
  exact mul_ne_zero (ratEncNorm_den_ne_zero r) (ratEncNorm_den_ne_zero s)

/-- **Differences have nonzero denominators.** For all encoded rationals $r$ and $s$, the
denominator of the difference encoding is nonzero.

Source: derived here. -/
theorem ratEncSub_den_ne_zero (r s : RatEnc) : (ratEncSub r s).2.2 ≠ 0 :=
  ratEncAdd_den_ne_zero _ _

/-- **Products have nonzero denominators.** For all encoded rationals $r$ and $s$, the
denominator of the product encoding is nonzero.

Source: derived here. -/
theorem ratEncMul_den_ne_zero (r s : RatEnc) : (ratEncMul r s).2.2 ≠ 0 :=
  mul_ne_zero (ratEncNorm_den_ne_zero r) (ratEncNorm_den_ne_zero s)

private theorem ratEncNonneg_iff (t : RatEnc) (ht : t.2.2 ≠ 0) :
    ratEncNonneg t = true ↔ 0 ≤ toRat t := by
  obtain ⟨a, p, q⟩ := t
  simp only at ht
  have hq : (0 : ℚ) < q := by exact_mod_cast Nat.pos_of_ne_zero ht
  cases a
  · simp only [ratEncNonneg, Bool.not_false, Bool.true_or, toRat_eq, sgn, true_iff]
    norm_num
    positivity
  · simp only [ratEncNonneg, Bool.not_true, Bool.false_or, decide_eq_true_eq, toRat_eq, sgn,
      ↓reduceIte]
    constructor
    · rintro rfl
      simp
    · intro h
      have h' : 0 ≤ -(p : ℚ) := by
        have := mul_nonneg h hq.le
        rwa [div_mul_cancel₀ _ hq.ne', neg_one_mul] at this
      have : (p : ℚ) ≤ 0 := by linarith
      exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le p)

/-- **Comparison is correct.** For all encoded rationals $r$ and $s$, the comparison of $r$ and
$s$ is true exactly when the rational number that $r$ encodes is at most the one that $s$
encodes.

Source: derived here. -/
theorem ratEncLe_iff (r s : RatEnc) : ratEncLe r s = true ↔ toRat r ≤ toRat s := by
  rw [ratEncLe, ratEncNonneg_iff _ (ratEncSub_den_ne_zero s r), toRat_ratEncSub, sub_nonneg]

/-- **Gaussian addition is correct.** For all encoded Gaussian rationals $z$ and $w$, the sum
encoding encodes the sum of the complex numbers that $z$ and $w$ encode.

Source: derived here. -/
theorem toComplex_gaussAdd (z w : RatEnc × RatEnc) :
    toComplex (gaussAdd z w) = toComplex z + toComplex w := by
  apply Complex.ext <;> simp [toComplex, gaussAdd, toRat_ratEncAdd]

/-- **Gaussian multiplication is correct.** For all encoded Gaussian rationals $z$ and $w$, the
product encoding encodes the product of the complex numbers that $z$ and $w$ encode.

Source: derived here. -/
theorem toComplex_gaussMul (z w : RatEnc × RatEnc) :
    toComplex (gaussMul z w) = toComplex z * toComplex w := by
  apply Complex.ext <;>
    simp [toComplex, gaussMul, toRat_ratEncAdd, toRat_ratEncSub, toRat_ratEncMul]

/-- **Gaussian conjugation is correct.** For every encoded Gaussian rational $z$, the conjugate
encoding encodes the complex conjugate of the complex number that $z$ encodes.

Source: derived here. -/
theorem toComplex_gaussConj (z : RatEnc × RatEnc) :
    toComplex (gaussConj z) = star (toComplex z) := by
  apply Complex.ext <;> simp [toComplex, gaussConj, toRat_ratEncNeg]

/-! ### Raw polynomial time -/

open Cslib.Complexity.PolynomialEncoding.BinaryNatGcd
  (pcomp raw_natAdd raw_natSub raw_natMul raw_natLe raw_natEqZero mul2 ite_dec raw_not)

/-- **Negation of encoded rationals is raw polynomial-time.** The map flipping the sign bit of an
encoded rational is raw polynomial-time.

Source: derived here. -/
theorem raw_ratEncNeg : PolyRaw ratEncNeg :=
  PolyRaw.pair (pcomp (PolyRaw.fst (α := Bool) (β := ℕ × ℕ)) raw_not)
    (PolyRaw.snd (α := Bool) (β := ℕ × ℕ))

/-- **Denominator repair is raw polynomial-time.** The map sending an encoded rational with
denominator $0$ to the encoding of $0$ and fixing every other encoding is raw polynomial-time.

Source: derived here. -/
theorem raw_ratEncNorm : PolyRaw ratEncNorm := by
  have hz : PolyRaw (fun r : RatEnc => decide (r.2.2 = 0)) :=
    pcomp (pcomp (PolyRaw.snd (α := Bool) (β := ℕ × ℕ))
      (PolyRaw.snd (α := ℕ) (β := ℕ))) raw_natEqZero
  exact ite_dec (P := fun r : RatEnc => r.2.2 = 0) hz (PolyRaw.const ((false, 0, 1) : RatEnc))
    PolyRaw.id

private theorem raw_normPair :
    PolyRaw (fun p : RatEnc × RatEnc => (ratEncNorm p.1, ratEncNorm p.2)) :=
  PolyRaw.pair (pcomp PolyRaw.fst raw_ratEncNorm) (pcomp PolyRaw.snd raw_ratEncNorm)

/-- **Addition of encoded rationals is raw polynomial-time.** The map sending a pair of encoded
rationals to the encoding of their sum is raw polynomial-time.

Source: derived here. -/
theorem raw_ratEncAdd : PolyRaw (fun p : RatEnc × RatEnc => ratEncAdd p.1 p.2) := by
  have s1 : PolyRaw (fun p : RatEnc × RatEnc => p.1.1) := pcomp PolyRaw.fst PolyRaw.fst
  have s2 : PolyRaw (fun p : RatEnc × RatEnc => p.2.1) := pcomp PolyRaw.snd PolyRaw.fst
  have n1 : PolyRaw (fun p : RatEnc × RatEnc => p.1.2.1) :=
    pcomp PolyRaw.fst (pcomp PolyRaw.snd PolyRaw.fst)
  have n2 : PolyRaw (fun p : RatEnc × RatEnc => p.2.2.1) :=
    pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.fst)
  have d1 : PolyRaw (fun p : RatEnc × RatEnc => p.1.2.2) :=
    pcomp PolyRaw.fst (pcomp PolyRaw.snd PolyRaw.snd)
  have d2 : PolyRaw (fun p : RatEnc × RatEnc => p.2.2.2) :=
    pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.snd)
  have hx := mul2 n1 d2
  have hy := mul2 n2 d1
  have he := mul2 d1 d2
  have hsame : PolyRaw (fun p : RatEnc × RatEnc => decide (p.1.1 = p.2.1)) :=
    PolyRaw.boolOp (fun a b => decide (a = b)) s1 s2
  have h : PolyRaw (fun p : RatEnc × RatEnc => ratEncAddNormed p.1 p.2) :=
    ite_dec (P := fun p : RatEnc × RatEnc => p.1.1 = p.2.1) hsame
      (PolyRaw.pair s1 (PolyRaw.pair (pcomp (PolyRaw.pair hx hy) raw_natAdd) he))
      (ite_dec (P := fun p : RatEnc × RatEnc => p.2.2.1 * p.1.2.2 ≤ p.1.2.1 * p.2.2.2)
        (pcomp (PolyRaw.pair hy hx) raw_natLe)
        (PolyRaw.pair s1 (PolyRaw.pair (pcomp (PolyRaw.pair hx hy) raw_natSub) he))
        (PolyRaw.pair s2 (PolyRaw.pair (pcomp (PolyRaw.pair hy hx) raw_natSub) he)))
  exact pcomp raw_normPair h

/-- **Multiplication of encoded rationals is raw polynomial-time.** The map sending a pair of
encoded rationals to the encoding of their product is raw polynomial-time.

Source: derived here. -/
theorem raw_ratEncMul : PolyRaw (fun p : RatEnc × RatEnc => ratEncMul p.1 p.2) := by
  have s1 : PolyRaw (fun p : RatEnc × RatEnc => p.1.1) := pcomp PolyRaw.fst PolyRaw.fst
  have s2 : PolyRaw (fun p : RatEnc × RatEnc => p.2.1) := pcomp PolyRaw.snd PolyRaw.fst
  have n1 : PolyRaw (fun p : RatEnc × RatEnc => p.1.2.1) :=
    pcomp PolyRaw.fst (pcomp PolyRaw.snd PolyRaw.fst)
  have n2 : PolyRaw (fun p : RatEnc × RatEnc => p.2.2.1) :=
    pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.fst)
  have d1 : PolyRaw (fun p : RatEnc × RatEnc => p.1.2.2) :=
    pcomp PolyRaw.fst (pcomp PolyRaw.snd PolyRaw.snd)
  have d2 : PolyRaw (fun p : RatEnc × RatEnc => p.2.2.2) :=
    pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.snd)
  have h : PolyRaw (fun p : RatEnc × RatEnc => ratEncMulNormed p.1 p.2) :=
    PolyRaw.pair (PolyRaw.boolOp xor s1 s2) (PolyRaw.pair (mul2 n1 n2) (mul2 d1 d2))
  exact pcomp raw_normPair h

section RatOps

variable {α : Type} [BitstringEncoding α]

/-- **Negations of raw polynomial-time encoded rationals.** If $f$ is a raw polynomial-time map to
encoded rationals, then so is the map sending $a$ to the encoding of $-f(a)$.

Source: derived here. -/
theorem ratNeg1 {f : α → RatEnc} (hf : PolyRaw f) : PolyRaw (fun a => ratEncNeg (f a)) :=
  pcomp hf raw_ratEncNeg

/-- **Sums of raw polynomial-time encoded rationals.** If $f$ and $g$ are raw polynomial-time maps
to encoded rationals, then so is the map sending $a$ to the encoding of $f(a) + g(a)$.

Source: derived here. -/
theorem ratAdd2 {f g : α → RatEnc} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => ratEncAdd (f a) (g a)) := pcomp (PolyRaw.pair hf hg) raw_ratEncAdd

/-- **Differences of raw polynomial-time encoded rationals.** If $f$ and $g$ are raw
polynomial-time maps to encoded rationals, then so is the map sending $a$ to the encoding of
$f(a) - g(a)$.

Source: derived here. -/
theorem ratSub2 {f g : α → RatEnc} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => ratEncSub (f a) (g a)) := ratAdd2 hf (ratNeg1 hg)

/-- **Products of raw polynomial-time encoded rationals.** If $f$ and $g$ are raw polynomial-time
maps to encoded rationals, then so is the map sending $a$ to the encoding of $f(a) g(a)$.

Source: derived here. -/
theorem ratMul2 {f g : α → RatEnc} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => ratEncMul (f a) (g a)) := pcomp (PolyRaw.pair hf hg) raw_ratEncMul

end RatOps

-- Subtraction as addition of the negation.
private theorem raw_ratEncSub : PolyRaw (fun p : RatEnc × RatEnc => ratEncSub p.1 p.2) :=
  pcomp (PolyRaw.pair PolyRaw.fst (pcomp PolyRaw.snd raw_ratEncNeg)) raw_ratEncAdd

/-- **Comparison of encoded rationals is raw polynomial-time.** The test sending a pair $(r, s)$
of encoded rationals to $[r \le s]$ is raw polynomial-time.

Source: derived here. -/
theorem raw_ratEncLe : PolyRaw (fun p : RatEnc × RatEnc => ratEncLe p.1 p.2) := by
  have hn : PolyRaw ratEncNonneg :=
    PolyRaw.boolOp (fun a b => !a || b) (PolyRaw.fst (α := Bool) (β := ℕ × ℕ))
      (pcomp (pcomp (PolyRaw.snd (α := Bool) (β := ℕ × ℕ))
        (PolyRaw.fst (α := ℕ) (β := ℕ))) raw_natEqZero)
  exact pcomp (pcomp (PolyRaw.pair PolyRaw.snd PolyRaw.fst) raw_ratEncSub) hn

/-- **Normalization is polynomial-time.** The normalization of zero denominators of encoded
rationals is polynomial-time computable for the canonical bitstring encodings.

Source: derived here. -/
theorem isPolyTime_ratEncNorm : IsPolyTime ratEncNorm := raw_ratEncNorm.isPolyTime

/-- **Negation is polynomial-time.** Negation of encoded rationals is polynomial-time computable
for the canonical bitstring encodings.

Source: derived here. -/
theorem isPolyTime_ratEncNeg : IsPolyTime ratEncNeg := raw_ratEncNeg.isPolyTime

/-- **Addition is polynomial-time.** Addition of encoded rationals is polynomial-time computable
for the canonical bitstring encodings.

Source: derived here. -/
theorem isPolyTime_ratEncAdd : IsPolyTime (fun p : RatEnc × RatEnc => ratEncAdd p.1 p.2) :=
  raw_ratEncAdd.isPolyTime

/-- **Subtraction is polynomial-time.** Subtraction of encoded rationals is polynomial-time
computable for the canonical bitstring encodings.

Source: derived here. -/
theorem isPolyTime_ratEncSub : IsPolyTime (fun p : RatEnc × RatEnc => ratEncSub p.1 p.2) :=
  raw_ratEncSub.isPolyTime

/-- **Multiplication is polynomial-time.** Multiplication of encoded rationals is
polynomial-time computable for the canonical bitstring encodings.

Source: derived here. -/
theorem isPolyTime_ratEncMul : IsPolyTime (fun p : RatEnc × RatEnc => ratEncMul p.1 p.2) :=
  raw_ratEncMul.isPolyTime

/-- **Comparison is polynomial-time.** The comparison $r \le s$ of encoded rationals is
polynomial-time computable for the canonical bitstring encodings.

Source: derived here. -/
theorem isPolyTime_ratEncLe : IsPolyTime (fun p : RatEnc × RatEnc => ratEncLe p.1 p.2) :=
  raw_ratEncLe.isPolyTime

-- Projections of a pair of encoded Gaussian rationals.
private abbrev G := RatEnc × RatEnc

private theorem raw_gaussAdd : PolyRaw (fun p : G × G => gaussAdd p.1 p.2) := by
  have ha : PolyRaw (fun p : G × G => p.1.1) := pcomp PolyRaw.fst PolyRaw.fst
  have hb : PolyRaw (fun p : G × G => p.1.2) := pcomp PolyRaw.fst PolyRaw.snd
  have hc : PolyRaw (fun p : G × G => p.2.1) := pcomp PolyRaw.snd PolyRaw.fst
  have hd : PolyRaw (fun p : G × G => p.2.2) := pcomp PolyRaw.snd PolyRaw.snd
  exact PolyRaw.pair (ratAdd2 ha hc) (ratAdd2 hb hd)

private theorem raw_gaussMul : PolyRaw (fun p : G × G => gaussMul p.1 p.2) := by
  have ha : PolyRaw (fun p : G × G => p.1.1) := pcomp PolyRaw.fst PolyRaw.fst
  have hb : PolyRaw (fun p : G × G => p.1.2) := pcomp PolyRaw.fst PolyRaw.snd
  have hc : PolyRaw (fun p : G × G => p.2.1) := pcomp PolyRaw.snd PolyRaw.fst
  have hd : PolyRaw (fun p : G × G => p.2.2) := pcomp PolyRaw.snd PolyRaw.snd
  exact PolyRaw.pair (ratSub2 (ratMul2 ha hc) (ratMul2 hb hd))
    (ratAdd2 (ratMul2 ha hd) (ratMul2 hb hc))

private theorem raw_gaussConj : PolyRaw gaussConj := by
  have hn : PolyRaw (fun z : G => ratEncNeg z.2) := pcomp PolyRaw.snd raw_ratEncNeg
  exact PolyRaw.pair PolyRaw.fst hn

/-- **Gaussian addition is polynomial-time.** Addition of encoded Gaussian rationals is
polynomial-time computable for the canonical bitstring encodings.

Source: derived here. -/
theorem isPolyTime_gaussAdd :
    IsPolyTime (fun p : (RatEnc × RatEnc) × (RatEnc × RatEnc) => gaussAdd p.1 p.2) :=
  raw_gaussAdd.isPolyTime

/-- **Gaussian multiplication is polynomial-time.** Multiplication of encoded Gaussian rationals
is polynomial-time computable for the canonical bitstring encodings.

Source: derived here. -/
theorem isPolyTime_gaussMul :
    IsPolyTime (fun p : (RatEnc × RatEnc) × (RatEnc × RatEnc) => gaussMul p.1 p.2) :=
  raw_gaussMul.isPolyTime

/-- **Gaussian conjugation is polynomial-time.** Conjugation of encoded Gaussian rationals is
polynomial-time computable for the canonical bitstring encodings.

Source: derived here. -/
theorem isPolyTime_gaussConj : IsPolyTime gaussConj := raw_gaussConj.isPolyTime

end Cslib.Complexity.PolynomialEncoding.RatEncArith
