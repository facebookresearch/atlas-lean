/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp

/-!
# Tests for the bounded-cycle exponential generating function

At excedance weight `2`, the cutoffs `2` and `3` give different exponential
polynomials, retaining both fixed points and nontrivial cycles.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
  Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
  (2025), Article 25.5.7, Theorem 11.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp

open MetaMathlibExt

example : permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) (2 : ℚ) 1 =
    PowerSeries.subst (PowerSeries.X + PowerSeries.X ^ 2) (PowerSeries.exp ℚ) := by
  have h := rMinusAssociatedPermEGF_eq_exp (2 : ℚ) 2 (by decide)
  norm_num [excedanceCount, Nat.factorial, smul_eq_mul] at h
  simp only [← map_mul] at h
  norm_num at h
  exact h

example : permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 3) (2 : ℚ) 1 =
    PowerSeries.subst (PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3)
      (PowerSeries.exp ℚ) := by
  have h2 : (∑ σ : Equiv.Perm (Fin 2), (2 : ℚ) ^ excedanceCount 2 σ) = 3 := by
    have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
      decide
    have he : excedanceCount 2 (Equiv.swap 0 1) = 1 := by decide
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    have hi : excedanceCount 2 (1 : Equiv.Perm (Fin 2)) = 0 := by decide
    rw [hu, Finset.sum_insert (by simpa only [Finset.mem_singleton] using hne),
      Finset.sum_singleton, he, hi]
    norm_num
  have hs : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  have h := rMinusAssociatedPermEGF_eq_exp (2 : ℚ) 3 (by decide)
  norm_num only [hs, Finset.sum_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    Finset.sum_singleton, h2, Nat.factorial, smul_eq_mul] at h
  norm_num [excedanceCount, smul_eq_mul] at h
  simpa only [add_assoc] using h

-- With singleton cycles, marking any number of points leaves the series unchanged.
example {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (s : ℕ) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRMinusAssociatedCyclePerm 1 n σ ∧ FirstPointsInDistinctCycles s n σ)
          x 1) = permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 1) x 1 := by
  simpa using rMinusAssociatedPermEGF_firstPoints_iterate_derivative x 1 s le_rfl

-- Each of the two separated points can be fixed or paired with an unmarked point.
example : (PowerSeries.derivative (R := ℚ))^[2]
    (permExcedanceCycleEGF
      (fun n σ => IsRMinusAssociatedCyclePerm 2 n σ ∧ FirstPointsInDistinctCycles 2 n σ)
      2 1) = (1 + 2 * PowerSeries.X) ^ 2 *
        permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) 2 1 := by
  have h := rMinusAssociatedPermEGF_firstPoints_iterate_derivative (2 : ℚ) 2 2 (by decide)
  norm_num [excedanceCount, Nat.factorial, smul_eq_mul] at h
  exact h

end AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp
end MathlibExtTest.Combinatorics.Enumerative
