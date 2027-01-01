/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Expand
public import MathlibExt.Combinatorics.Enumerative.Partition.Overpartition
public import MathlibExt.NumberTheory.GlaisherOverpartitionDivisors
public import MathlibExt.NumberTheory.GlaisherPartitionSigmaConvolutionModFive
public import MathlibExt.NumberTheory.SquareTriangularRepresentationRecurrences
public import MathlibExt.RingTheory.PowerSeries.SeriesDivisorCalculus
public import MathlibExt.RingTheory.PowerSeries.SeriesDivisorInverseConvolution
public import MathlibExt.RingTheory.PowerSeries.PowerRecursion
public import MathlibExt.RingTheory.PowerSeries.PowerRecursionZPow
public import MathlibExt.RingTheory.PowerSeries.SeriesDivisorProduct
public import MathlibExt.RingTheory.PowerSeries.SeriesDivisorPowRecursion
public import MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherPartitionRecurrences
public import MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherDivisorsSeriesDivisorRecurrences
public import MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsSigmaTriangularShiftSumModFive
public import MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherThetaDivisorRecursions

/-!
# Glaisher's divisors and infinite products: wishlist

Source: Hartosh Singh Bal and Gaurav Bhatnagar, *Glaisher's Divisors and Infinite
Products*, Journal of Integer Sequences 27 (2024), Article 24.1.6.

The remaining statement concerns ordered representations as sums of squares or triangular
numbers. Its divisor sums use the convention `σ(j/2) = 0` for odd `j`.

The theorem `MetaMathlibExt.glaisher_partition_recurrences` is proved in
`MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherPartitionRecurrences`.
The theorem `MetaMathlibExt.glaisher_divisors_series_divisor_recurrences` is proved in
`MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherDivisorsSeriesDivisorRecurrences`.
The theorem `MetaMathlibExt.sigma_triangular_shift_sum_mod_five` is proved in
`MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsSigmaTriangularShiftSumModFive`.
The theorem `MetaMathlibExt.glaisher_theta_divisor_recursions` is proved in
`MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherThetaDivisorRecursions`.
-/

open PowerSeries
open scoped ArithmeticFunction.sigma

namespace MetaMathlibExt

@[expose] public section

/-- `σ(m)` as an integer. -/
local notation "σ₁" m:max => ((σ 1 m : ℕ) : ℤ)
/-- `σ(m / k)`, which is `0` unless `k ∣ m`. -/
local notation "σdiv" k:max m:max => (if k ∣ m then ((σ 1 (m / k) : ℕ) : ℤ) else 0)
/-- `d_B(m)`: sum of the odd divisors of `m`. -/
local notation "dB" m:max => ∑ d ∈ Nat.divisors m with Odd d, (d : ℤ)
/-- `d_C(m)`: sum of the even divisors of `m`. -/
local notation "dC" m:max => ∑ d ∈ Nat.divisors m with Even d, (d : ℤ)
/-- `d_E(m)`: sum of the divisors `d` of `m` with `m / d` even. -/
local notation "dE" m:max => ∑ d ∈ Nat.divisors m with Even (m / d), (d : ℤ)
/-- `d_G(m) = ∑_{d ∣ m} (-1)^(m/d-1) d`. -/
local notation "dG" m:max => ∑ d ∈ Nat.divisors m, (-1 : ℤ) ^ (m / d - 1) * (d : ℤ)
/-- `p(m)`, the number of partitions of `m`. -/
local notation "pp" m:max => ((Fintype.card (Nat.Partition m) : ℕ) : ℤ)
/-- `p_o(m)`, the number of partitions of `m` into odd parts. -/
local notation "po" m:max => ((Finset.card (Nat.Partition.odds m) : ℕ) : ℤ)
/-- `p_d(m)`, the number of partitions of `m` into distinct parts. -/
local notation "pd" m:max => ((Finset.card (Nat.Partition.distincts m) : ℕ) : ℤ)
set_option quotPrecheck false in
/-- `p_e(m)`, the number of partitions of `m` into even parts. -/
local notation "pe" m:max =>
  ((Finset.card (Finset.filter (fun π : Nat.Partition m => ∀ i ∈ π.parts, Even i)
    Finset.univ) : ℕ) : ℤ)
/-- `p̄(m)`, the number of overpartitions of `m`. -/
local notation "pbar" m:max => ((Nat.card (Nat.Overpartition m) : ℕ) : ℤ)

end

end MetaMathlibExt
