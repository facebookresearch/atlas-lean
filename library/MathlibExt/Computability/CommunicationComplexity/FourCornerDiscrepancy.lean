/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Discrepancy
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Four-corner moments bound uniform rectangle discrepancy -/

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity.Discrepancy

open Finset
open scoped BigOperators

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Uniform four-corner moment of a real matrix.**
For a matrix $F$ on finite row and column sets, sample two rows and two columns independently
and uniformly with replacement. Average the product of the four entries at their intersections.
For an empty indexing set the finite-average convention gives zero.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §12.2.4, Definition 12.15, p. 226: the entries are signs and each input
is a uniform $n$-bit string. Here the matrix may be rectangular and real-valued. -/
noncomputable def fourCornerMoment (F : X → Y → ℝ) : ℝ :=
  𝔼 x, 𝔼 u, 𝔼 y, 𝔼 v, (F x y * F u y) * (F x v * F u v)

/-- **The four-corner moment is a mean of squared row correlations.**
For a real matrix on finite row and column sets, its uniform four-corner moment equals the
average over two independent uniform rows of the squared mean of their entrywise product.
All draws use replacement; in particular the same row may be sampled twice. The identity also
holds with the zero-average convention for an empty set.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, proof of Lemma 12.16, p. 226, equations (2)–(3), for sign matrices of
$n$-bit inputs. The identity here allows arbitrary finite shapes and real entries. -/
theorem fourCornerMoment_eq_expect_sq (F : X → Y → ℝ) :
    fourCornerMoment F = 𝔼 x, 𝔼 u, (𝔼 y, F x y * F u y) ^ 2 := by
  simp only [fourCornerMoment, sq, Fintype.expect_mul_expect]

/-- **Nonnegativity of the four-corner moment.**
For any real matrix on two finite index sets, the mean of its four-corner products is nonnegative
when the two row draws and the two column draws are independent, uniform, and with replacement.
Empty index sets give zero.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, proof of Lemma 12.16, p. 226, equation (3), a squared-correlation average
for sign matrices on $n$-bit inputs. Here nonnegativity is explicit for all real matrices. -/
theorem fourCornerMoment_nonneg (F : X → Y → ℝ) : 0 ≤ fourCornerMoment F := by
  rw [fourCornerMoment_eq_expect_sq]
  exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

private theorem masked_cs {I : Type*} [Fintype I] [Nonempty I] (a g : I → ℝ)
    (ha : ∀ i, a i ^ 2 ≤ 1) : (𝔼 i, a i * g i) ^ 2 ≤ 𝔼 i, g i ^ 2 :=
  (expect_mul_sq_le_sq_mul_sq univ a g).trans <| mul_le_of_le_one_left
    (expect_nonneg fun _ _ => sq_nonneg _) (expect_le univ_nonempty fun i _ => ha i)

private theorem prod_expect (h : X → X → ℝ) :
    (𝔼 z : X × X, h z.1 z.2) = 𝔼 x, 𝔼 u, h x u := by
  rw [← univ_product_univ, expect_product]

/-- **Bound for a matrix masked separately on rows and columns.**
Let $F$ be a real matrix on finite nonempty sets, with uniform independent row and column inputs.
Multiply each entry $F(x,y)$ by real weights $a(x)b(y)$, each factor of magnitude at most one.
The fourth power of the resulting mean cannot exceed the uniform four-corner moment of $F$.
In particular, zero-one masks may select any rectangle, including the empty rectangle.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §12.2.4, Lemma 12.16 and proof, pp. 226–227, bounds discrepancy for
uniform bit inputs and sign entries with exponent $1/4$. Here entries may be real, the masks
are bounded real factors, and the inequality is written to the fourth power. -/
theorem masked_mean_pow_four_le (F : X → Y → ℝ) [Nonempty X] [Nonempty Y]
    (a : X → ℝ) (b : Y → ℝ) (ha : ∀ x, a x ^ 2 ≤ 1) (hb : ∀ y, b y ^ 2 ≤ 1) :
    (𝔼 x, 𝔼 y, a x * b y * F x y) ^ 4 ≤ fourCornerMoment F := by
  let s (y : Y) := 𝔼 x, a x * F x y
  let C (x u : X) := 𝔼 y, F x y * F u y
  have hmean : (𝔼 x, 𝔼 y, a x * b y * F x y) = 𝔼 y, b y * s y := by
    rw [expect_comm]
    apply expect_congr rfl; intro y _
    dsimp only [s]
    rw [mul_expect]
    exact expect_congr rfl fun x _ => by ring
  have hsq (y : Y) : s y ^ 2 = 𝔼 x, 𝔼 u, (a x * a u) * (F x y * F u y) := by
    simp only [s, sq, Fintype.expect_mul_expect]
    exact expect_congr rfl fun x _ => expect_congr rfl fun u _ => by ring
  have hexp : (𝔼 y, s y ^ 2) = 𝔼 z : X × X, (a z.1 * a z.2) * C z.1 z.2 := by
    rw [prod_expect (fun x u => a x * a u * C x u)]
    simp_rw [hsq]
    rw [expect_comm]
    apply expect_congr rfl; intro x _
    rw [expect_comm]
    exact expect_congr rfl fun u _ => (mul_expect univ _ _).symm
  have hmask (z : X × X) : (a z.1 * a z.2) ^ 2 ≤ 1 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (ha _)).trans (ha _)
  rw [hmean, show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (masked_cs b s hb) 2).trans ?_
  rw [hexp, fourCornerMoment_eq_expect_sq, ← prod_expect]
  exact masked_cs (fun z : X × X => a z.1 * a z.2) (fun z => C z.1 z.2) hmask

private theorem rectangle_mean [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool)
    (A : Finset X) (B : Finset Y) : uniformDiscrepancy f (A ×ˢ B) =
    |𝔼 x, 𝔼 y, (if x ∈ A then (1 : ℝ) else 0) * (if y ∈ B then 1 else 0) * bitSign (f x y)| := by
  classical
  simp only [uniformDiscrepancy, expect_eq_sum_div_card, card_univ, sum_product,
    Fintype.card_prod, Nat.cast_mul, mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero,
    sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter, div_eq_mul_inv,
    ← sum_mul, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_inv, mul_assoc]
  ring

/-- **Uniform rectangle discrepancy is bounded by the fourth root of the corner moment.**
Let $f$ be a Boolean function of two inputs drawn independently and uniformly from finite
nonempty sets. For any row subset $A$ and column subset $B$, sum the signs of $f$ on their
rectangle (false contributes $+1$, true contributes $-1$). Divide its absolute value by the
size of the entire input space, not the rectangle. The result is at most the nonnegative
fourth root of the mean sign product at the four intersections of two sampled rows and two sampled
columns. These four draws are independent and use replacement; the four entries need not be.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §12.2.4, Lemma 12.16, p. 226, with proof through p. 227, for the maximum
over rectangles of an $n$-bit sign matrix. Here the two finite input sets may differ. -/
theorem uniformDiscrepancy_le_fourCornerMoment_rpow [Nonempty X] [Nonempty Y] (f : X → Y → Bool)
    (A : Finset X) (B : Finset Y) : uniformDiscrepancy f (A ×ˢ B) ≤
      fourCornerMoment (fun x y => bitSign (f x y)) ^ (1 / 4 : ℝ) := by
  classical
  rw [rectangle_mean, one_div]
  apply (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) (fourCornerMoment_nonneg _) (by norm_num)).mpr
  rw [Real.rpow_ofNat, Even.pow_abs (by decide : Even 4)]
  apply masked_mean_pow_four_le
  · intro x; split <;> norm_num
  · intro y; split <;> norm_num

/-- **Maximum discrepancy of a Boolean communication matrix on bit strings.**
For every natural width $n$, both parties receive independent uniform $n$-bit strings. Take the
largest rectangle discrepancy of a Boolean table, normalized by all $2^{2n}$ input pairs and
using signs $+1$ for zero, $-1$ for one. This maximum is at most the fourth root of the
uniform four-corner sign moment. At $n=0$ each party has one possible input.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §12.2.4, Definition 12.15 and Lemma 12.16, p. 226. The coefficient-one
bound with exponent $1/4$ is stated there for $n$-bit inputs; the finite maximum here also
allows width zero. -/
theorem max_discrepancy_bits_le_fourCornerMoment_rpow (n : ℕ) (f : Bits n → Bits n → Bool) :
    univ.sup' univ_nonempty (fun R : Finset (Bits n) × Finset (Bits n) =>
      uniformDiscrepancy f (R.1 ×ˢ R.2)) ≤ fourCornerMoment (fun x y => bitSign (f x y)) ^
        (1 / 4 : ℝ) := sup'_le _ _ fun R _ => uniformDiscrepancy_le_fourCornerMoment_rpow f R.1 R.2

end MathlibExt.Computability.CommunicationComplexity.Discrepancy
