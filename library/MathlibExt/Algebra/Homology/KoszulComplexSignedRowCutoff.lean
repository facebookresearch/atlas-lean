/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.KoszulComplexCoefficientAnnihilation

/-!
# Signed-row cutoff reconciliation for Koszul coefficient complexes

For two families `a : Fin n → R` and `b : Fin m → R` with the same coefficient
module `M`, the alternating integer row of a family is the sum over
`Finset.range (n + 1)` of the signed homology lengths
`(-1) ^ j * (Module.length R (homology j)).toNat`. This module proves that the
two rows agree whenever the homology lengths agree in every degree, also when
the cutoffs `n + 1` and `m + 1` differ. Both rows are enlarged to the common
range `Finset.range (max n m + 1)`; the added terms vanish because the
coefficient complex is zero above the size of its family, which preserves the
inclusive last degree `n` (respectively `m`) of each original row. No equality
of ranks and no identification of the underlying complexes is assumed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace KoszulComplex

open CategoryTheory

universe u

variable {R : Type u} [CommRing R]

/-- The signed homology-length term of the coefficient complex of `a` vanishes
in every degree strictly above the size of the family. -/
theorem familyTensorCoefficient_signedTerm_eq_zero_of_gt {n : ℕ} (a : Fin n → R)
    (M : ModuleCat R) {j : ℕ} (hj : n < j) :
    (-1 : ℤ) ^ j *
        (Module.length R ((familyTensorCoefficientComplex R a M).homology j)).toNat = 0 := by
  have hz := familyTensorCoefficientComplex_isZero_above R a M j hj
  have hex : (familyTensorCoefficientComplex R a M).ExactAt j :=
    HomologicalComplex.ExactAt.of_isZero hz
  have hh : Limits.IsZero ((familyTensorCoefficientComplex R a M).homology j) :=
    HomologicalComplex.ExactAt.isZero_homology hex
  have : Subsingleton ((familyTensorCoefficientComplex R a M).homology j) :=
    ModuleCat.subsingleton_of_isZero hh
  have hlen : Module.length R ((familyTensorCoefficientComplex R a M).homology j) = 0 :=
    Module.length_eq_zero
  rw [hlen]
  simp

/-- If the coefficient complexes of `a : Fin n → R` and `b : Fin m → R` over the
same module `M` have equal homology lengths in every degree, then their
alternating integer rows over `Finset.range (n + 1)` and `Finset.range (m + 1)`
are equal. -/
theorem familyTensorCoefficient_signedRow_eq_of_homology_length_eq {n m : ℕ}
    (a : Fin n → R) (b : Fin m → R) (M : ModuleCat R)
    (h : ∀ j, Module.length R ((familyTensorCoefficientComplex R a M).homology j) =
      Module.length R ((familyTensorCoefficientComplex R b M).homology j)) :
    (∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j *
        (Module.length R ((familyTensorCoefficientComplex R a M).homology j)).toNat) =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j *
        (Module.length R ((familyTensorCoefficientComplex R b M).homology j)).toNat := by
  have hA : (∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j *
        (Module.length R ((familyTensorCoefficientComplex R a M).homology j)).toNat) =
      ∑ j ∈ Finset.range (max n m + 1), (-1 : ℤ) ^ j *
        (Module.length R ((familyTensorCoefficientComplex R a M).homology j)).toNat := by
    apply Finset.sum_subset
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      have hmax := Nat.le_max_left n m
      omega
    · intro j _ hjnot
      have hjn : n < j := by
        have h1 : ¬ j < n + 1 := Finset.mem_range.not.mp hjnot
        omega
      exact familyTensorCoefficient_signedTerm_eq_zero_of_gt a M hjn
  have hB : (∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j *
        (Module.length R ((familyTensorCoefficientComplex R b M).homology j)).toNat) =
      ∑ j ∈ Finset.range (max n m + 1), (-1 : ℤ) ^ j *
        (Module.length R ((familyTensorCoefficientComplex R b M).homology j)).toNat := by
    apply Finset.sum_subset
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      have hmax := Nat.le_max_right n m
      omega
    · intro j _ hjnot
      have hjm : m < j := by
        have h1 : ¬ j < m + 1 := Finset.mem_range.not.mp hjnot
        omega
      exact familyTensorCoefficient_signedTerm_eq_zero_of_gt b M hjm
  rw [hA, hB]
  apply Finset.sum_congr rfl
  intro j _
  rw [h j]

end KoszulComplex
