/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.IsSquare

/-!
# The Euler products `f_k = (q^k; q^k)_∞`

The integer power series `f_k = ∏_{m ≥ 1} (1 - q^{k m})`, the standard shorthand of partition
congruence papers, as an infinite product in the coefficientwise topology.

## References

* James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
  Journal of Integer Sequences 27 (2024), Article 24.4.7, Section 2 (Euler product notation).
* The first three positive-degree coefficients of the pentagonal series were checked in
  `MathlibExtTest.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection`.
* The proof of `qEulerProduct_eq_expand` is extracted from `represents_euler` in
  `MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection`.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

/-- **The Euler products of partition theory.** For a natural number $k$, the Euler product
$f_k = (q^k; q^k)_\infty = \prod_{m \ge 1} (1 - q^{km})$ is this infinite product in the ring of
integer power series in $q$, taken in the coefficientwise topology. It is used for $k \ge 1$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Section 2. -/
noncomputable def qEulerProduct (k : ℕ) : ℤ⟦X⟧ :=
  ∏' m : ℕ, (1 - X ^ (k * (m + 1)))

/-- **The Euler products as convergent products.** For $k \ne 0$, the product of the factors
$1 - q^{k(m+1)}$ over $m \in \mathbb{N}$ converges to $f_k$ in the coefficientwise topology. -/
theorem hasProd_qEulerProduct (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun m : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (m + 1))) (qEulerProduct k) := by
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  suffices Multipliable (fun m : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (m + 1))) from this.hasProd
  simp_rw [sub_eq_add_neg]
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n, ?_⟩
  intro m hm
  rw [order_neg, order_X_pow]
  norm_cast
  nlinarith

/-- **Pentagonal series expansion of the first Euler product.** The Euler product
$f_1 = \prod_{m \ge 1} (1 - q^m)$ equals the pentagonal series
$\sum_{j \in \mathbb{Z}} (-1)^j q^{j(3j-1)/2}$ as an integer power series.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Section 2. -/
theorem qEulerProduct_one : qEulerProduct 1 = pentagonalSeries ℤ := by
  simp only [qEulerProduct, one_mul]
  exact WithPiTopology.tprod_one_sub_X_pow ℤ

/-- **The linear coefficient of the integral pentagonal series.** The coefficient of $q$
is $-1$, from the pentagonal index $1$. -/
theorem coeff_pentagonalSeries_one : coeff 1 (pentagonalSeries ℤ) = -1 := by
  rw [show 1 = pentagonal 1 by norm_num [pentagonal_def], coeff_pentagonalSeries_pentagonal,
    Int.negOnePow_one]
  rfl

/-- **The quadratic coefficient of the integral pentagonal series.** The coefficient of $q^2$
is $-1$, from the pentagonal index $-1$. -/
theorem coeff_pentagonalSeries_two : coeff 2 (pentagonalSeries ℤ) = -1 := by
  rw [show 2 = pentagonal (-1) by norm_num [pentagonal_def], coeff_pentagonalSeries_pentagonal,
    Int.negOnePow_neg, Int.negOnePow_one]
  rfl

/-- **The cubic coefficient of the integral pentagonal series.** The coefficient of $q^3$
is zero, since $3$ is not a generalized pentagonal number. -/
theorem coeff_pentagonalSeries_three : coeff 3 (pentagonalSeries ℤ) = 0 := by
  apply coeff_pentagonalSeries_eq_zero
  rintro ⟨j, hj⟩
  have h := two_mul_natCast_pentagonal j
  rw [hj] at h
  norm_num at h
  exact (show ¬ IsSquare (73 : ℤ) by norm_num) ⟨6 * j - 1, by nlinarith only [h]⟩

/-- **Pentagonal series expansion of an Euler product.** For `k ≠ 0`, the Euler product
$f_k$ is obtained from Euler's pentagonal series by substituting $q^k$ for $q$. -/
theorem qEulerProduct_eq_expand (k : ℕ) (hk : k ≠ 0) :
    qEulerProduct k = expand k hk (pentagonalSeries ℤ) := by
  have cont : Continuous (expand k hk : ℤ⟦X⟧ → ℤ⟦X⟧) := by
    rw [continuous_iff_continuousAt]
    intro F
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    by_cases hd : k ∣ n
    · simpa [coeff_expand, hd] using (WithPiTopology.continuous_coeff ℤ (n / k)).tendsto F
    · simp [coeff_expand, hd]
  have prod := (WithPiTopology.hasProd_one_sub_X_pow ℤ).map (expand k hk) cont
  simpa [qEulerProduct, Function.comp_def, pow_mul] using prod.tprod_eq

/-- **Substitution in an Euler product.** For positive indices $a$ and $b$, replacing $q$
by $q^a$ in $f_b$ gives $f_{ab}$. -/
theorem expand_qEulerProduct (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    expand a ha (qEulerProduct b) = qEulerProduct (a * b) := by
  rw [qEulerProduct_eq_expand b hb, qEulerProduct_eq_expand (a * b) (Nat.mul_ne_zero ha hb),
    expand_mul]

/-- **Constant term of the Euler products.** For every natural number $k \ge 1$, the integer power
series $f_k = \prod_{m \ge 1} (1 - q^{km})$ has constant coefficient $1$.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Section 1
(notation `E_k`); James A. Sellers, *Elementary Proofs of Congruences for POND and PEND
Partitions*, Journal of Integer Sequences 27 (2024), Article 24.4.7, Section 2. -/
theorem constantCoeff_qEulerProduct {k : ℕ} (hk : 1 ≤ k) :
    constantCoeff (qEulerProduct k) = 1 := by
  have hmul := (hasProd_qEulerProduct k (by omega)).multipliable
  rw [qEulerProduct, hmul.map_tprod _ (WithPiTopology.continuous_constantCoeff ℤ)]
  have h1 : ∀ m : ℕ, constantCoeff ((1 : ℤ⟦X⟧) - X ^ (k * (m + 1))) = 1 := fun m => by
    have : k * (m + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero m)
    simp [zero_pow this]
  simp [h1]

end

end MetaMathlibExt
