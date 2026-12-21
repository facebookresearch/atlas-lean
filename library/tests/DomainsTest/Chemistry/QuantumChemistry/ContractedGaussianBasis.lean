/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.QuantumChemistry.ContractedGaussianBasis

/-!
# Checks for contracted Cartesian Gaussian orbitals

The numerical constants below test the formulas; they are not tabulated STO-2G parameters.
-/

@[expose] public section

namespace Domains.Chemistry.QuantumChemistry.ContractedGaussianBasis

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

-- An s primitive has unit height at the centre, for every real exponent.
example (α : ℝ) (A : ℝ³) : primitiveCartesianGaussian 0 0 0 α A A = 1 := by
  simp [primitiveCartesianGaussian]

-- At (2,1,-2) the squared Euclidean radius is 9, not the squared sup norm 4.
private noncomputable def sample : ℝ³ := WithLp.toLp 2 ![2, 1, -2]

private theorem sample_sq : ‖sample‖ ^ 2 = 9 := by
  norm_num [EuclideanSpace.norm_sq_eq, sample, Fin.sum_univ_three]

example : primitiveCartesianGaussian 1 0 0 2 0 sample = 2 * Real.exp (-18) := by
  simp only [primitiveCartesianGaussian, sub_zero, sample_sq]
  norm_num [sample]

-- A pₓ primitive changes sign under reflection through any centre.
example (A r : ℝ³) : primitiveCartesianGaussian 1 0 0 2 A (2 • A - r) =
    -primitiveCartesianGaussian 1 0 0 2 A r := by
  simpa using primitive_inversion 1 0 0 2 A r

-- The d_yz angular factor at the same point is -2, and the whole shell has six members.
example : primitiveCartesianGaussian 0 1 1 1 0 sample = -2 * Real.exp (-9) := by
  simp only [primitiveCartesianGaussian, sub_zero, sample_sq]
  norm_num [sample]

example : (Finset.Nat.antidiagonalTuple 3 2).card = 6 := by rw [cartesianShell_card]

example (A r v : ℝ³) : primitiveCartesianGaussian 0 1 1 1 (A + v) (r + v) =
    primitiveCartesianGaussian 0 1 1 1 A r := primitive_translate 0 1 1 1 A r v

-- Each term uses its own signed effective coefficient.
example : contractedCartesianGaussian 0 0 0 ![1, 2] ![10, -21] 0 sample =
    10 * Real.exp (-9) - 21 * Real.exp (-18) := by
  norm_num [contractedCartesianGaussian, primitiveCartesianGaussian, Fin.sum_univ_two, sample_sq]
  ring

example (A r : ℝ³) : primitiveCartesianGaussian 0 1 1 1 A (2 • A - r) =
    primitiveCartesianGaussian 0 1 1 1 A r := by
  simpa using primitive_inversion 0 1 1 1 A r

example (A : ℝ³) : primitiveCartesianGaussian 1 0 0 2 A A = 0 :=
  primitive_at_center (l := 1) (m := 0) (n := 0) (by decide) 2 A

example (A r : ℝ³) : contractedCartesianGaussian 0 0 0 ![1, 1] ![1, -1] A r = 0 := by
  simp [contractedCartesianGaussian, Fin.sum_univ_two]

example (α c : Fin 0 → ℝ) (A r : ℝ³) : contractedCartesianGaussian 1 2 3 α c A r = 0 := by
  simp [contractedCartesianGaussian]

-- Two identical physical s primitives are nonzero, but the pair is linearly dependent.
example (A : ℝ³) : ¬ LinearIndependent ℝ (fun _ : Fin 2 ↦ primitiveCartesianGaussian 0 0 0 1 A) :=
  fun h ↦ Fin.zero_ne_one (h.injective (show primitiveCartesianGaussian 0 0 0 1 A = _ from rfl))

example (A r v : ℝ³) :
    contractedCartesianGaussian 1 0 0 ![1, 2] ![10, -21] (A + v) (r + v) =
      contractedCartesianGaussian 1 0 0 ![1, 2] ![10, -21] A r :=
  contracted_translate ..

-- The Gaussian envelope also covers contractions with no primitives.
example (α c : Fin 0 → ℝ) (A : ℝ³) : ∃ b > 0, ∃ C > 0, ∀ r,
    |contractedCartesianGaussian 1 2 3 α c A r| ≤ C * Real.exp (-b * ‖r - A‖ ^ 2) :=
  contracted_gaussian_bound 1 2 3 α c (fun k ↦ Fin.elim0 k) A

-- The same centre can be both the nuclear position and an orbital centre.
example {K : ℕ} (α c : Fin K → ℝ) (hα : ∀ k, 0 < α k) (A : ℝ³) :
    MeasureTheory.Integrable (fun r ↦
      (contractedCartesianGaussian 1 0 0 α c A r) ^ 2 / ‖r - A‖) := by
  simpa only [sq, div_eq_mul_inv] using nuclearAttraction_integrable 1 0 0 1 0 0 α c α c hα hα A A A

-- Squared s and p contractions may have different lengths and coincident centres.
example {K L : ℕ} (α c : Fin K → ℝ) (β d : Fin L → ℝ) (hα : ∀ k, 0 < α k)
    (hβ : ∀ k, 0 < β k) (A : ℝ³) : MeasureTheory.Integrable (fun p : ℝ³ × ℝ³ ↦
      ((contractedCartesianGaussian 0 0 0 α c A p.1) ^ 2 *
        (contractedCartesianGaussian 1 0 0 β d A p.2) ^ 2) / ‖p.1 - p.2‖) := by
  simpa only [sq, div_eq_mul_inv, mul_assoc] using
    electronRepulsion_integrable 0 0 0 0 0 0 1 0 0 1 0 0 α c α c β d β d hα hα hβ hβ A A A A

-- A linear angular factor and q = 1 give radial power three.
open scoped SchwartzMap in
example : ∃ f : 𝓢(ℝ³, ℝ), ∀ r ≠ 0,
    f r = ‖r‖ ^ 3 * Real.exp (-‖r‖ ^ 2) * (‖r‖⁻¹ * r 0) := by
  simpa using spherical_schwartz_of_isHomogeneous (MvPolynomial.X (0 : Fin 3))
    (MvPolynomial.isHomogeneous_X ℝ 0) 1 1 (ζ := 1) zero_lt_one

-- The angular factor X₀ + i X₁ takes the value i on the second coordinate unit vector.
-- The orbital there is therefore the imaginary unit scaled by the radial Gaussian.
open scoped SchwartzMap in
example {ζ : ℝ} (hζ : 0 < ζ) : ∃ f : 𝓢(ℝ³, ℂ),
    f (EuclideanSpace.single (1 : Fin 3) 1) = Real.exp (-ζ) • Complex.I := by
  let P : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1
  have hP : P.IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X ℂ 0).add ((MvPolynomial.isHomogeneous_X ℂ 1).C_mul Complex.I)
  obtain ⟨f, hf⟩ := spherical_schwartz_of_isHomogeneous P hP 1 1 hζ
  exact ⟨f, by simpa [P] using hf (EuclideanSpace.single (1 : Fin 3) 1) (by simp)⟩

end Domains.Chemistry.QuantumChemistry.ContractedGaussianBasis
