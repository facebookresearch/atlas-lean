/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Divisors
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Rat.BigOperators

/-!
# From dense denominator families to monochromatic divisor sums

Doubling the least common multiple makes every denominator a *proper* divisor, including
when the least common multiple belongs to the original family. The host does not depend on
the coloring.
-/

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- Every member of a finite set of natural numbers greater than `1` is a proper nontrivial
divisor of twice their least common multiple. -/
public theorem subset_proper_divisors_twice_lcm {S : Finset ℕ} (hS : ∀ d ∈ S, 1 < d) :
    S ⊆ (2 * S.lcm id).divisors.filter fun d ↦ 1 < d ∧ d < 2 * S.lcm id := by
  have hL : S.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun d hd ↦
    (Nat.zero_lt_one.trans (hS d hd)).ne'
  intro d hd
  have hdL : d ∣ S.lcm id := Finset.dvd_lcm (f := id) hd
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hL) hdL
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨hdL.trans (dvd_mul_left _ _), mul_ne_zero (by decide) hL⟩, hS d hd, by omega⟩

/-- Suppose a finite family of denominators greater than `1` has reciprocal mass above `k * τ`,
and every subfamily of mass above `τ` contains a subset of reciprocal sum `1`. Then one integer
works for every `k`-coloring: its proper nontrivial divisors have a monochromatic unit sum. -/
public theorem exists_monochromatic_divisor_sum_of_mass {S : Finset ℕ} {k : ℕ} {τ : ℝ}
    (hS : ∀ d ∈ S, 1 < d) (hmass : k * τ < ∑ d ∈ S, (d : ℝ)⁻¹)
    (hunit : ∀ C ⊆ S, τ < (∑ d ∈ C, (d : ℝ)⁻¹) → ∃ D ⊆ C, (∑ d ∈ D, (d : ℝ)⁻¹) = 1) :
    ∃ n : ℕ, ∀ c : ℕ → Fin k, ∃ D ⊆ n.divisors.filter (fun d ↦ 1 < d ∧ d < n),
      (∃ i : Fin k, ∀ d ∈ D, c d = i) ∧ ∑ d ∈ D, (1 : ℚ) / d = 1 := by
  refine ⟨2 * S.lcm id, ?_⟩
  intro c
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum
    (w := fun d : ℕ ↦ (d : ℝ)⁻¹) (f := c) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    (by simpa using hmass)
  obtain ⟨D, hDC, hsum⟩ := hunit _ (Finset.filter_subset _ _) hi
  refine ⟨D, hDC.trans ((Finset.filter_subset _ _).trans (subset_proper_divisors_twice_lcm hS)),
    ⟨i, fun _ hd ↦ (Finset.mem_filter.mp (hDC hd)).2⟩, ?_⟩
  have hrat : (∑ d ∈ D, (1 : ℝ) / d) = 1 := by simpa only [one_div] using hsum
  apply Rat.cast_injective (α := ℝ)
  simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hrat

end MathlibExt.NumberTheory.CrootUnitFractions
