/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.LatticeUnits

@[expose] public section

open Complex
open scoped Pointwise Real

namespace MathlibExtTest.Analysis.SpecialFunctions.Elliptic.LatticeUnits

open PeriodPair

-- `±1` are multipliers of every lattice.
example (L : PeriodPair) : (-1 : ℂ) • (L.lattice : Set ℂ) = L.lattice :=
  smul_lattice_eq_self_iff.mpr (Or.inr (Or.inl rfl))

-- `i` and `-i` are multipliers of the Gaussian lattice `ℤ + ℤi`.
example : I • (square.lattice : Set ℂ) = square.lattice :=
  (smul_lattice_eq_self_iff_of_isHomothetic_square (IsHomothetic.refl _)).mpr I_pow_four

example : (-I) • (square.lattice : Set ℂ) = square.lattice :=
  (smul_lattice_eq_self_iff_of_isHomothetic_square (IsHomothetic.refl _)).mpr (by
    rw [neg_pow, I_pow_four]; norm_num)

-- `e^{πi/3}` and its square, a primitive cube root of unity, are multipliers of the hexagonal
-- lattice, but `i` is not.
example : exp (π / 3 * I) • (hexagonal.lattice : Set ℂ) = hexagonal.lattice :=
  (smul_lattice_eq_self_iff_of_isHomothetic_hexagonal (IsHomothetic.refl _)).mpr
    isPrimitiveRoot_exp_pi_div_three_mul_I.pow_eq_one

example : exp (π / 3 * I) ^ 2 • (hexagonal.lattice : Set ℂ) = hexagonal.lattice :=
  (smul_lattice_eq_self_iff_of_isHomothetic_hexagonal (IsHomothetic.refl _)).mpr (by
    rw [← pow_mul, show 2 * 6 = 6 * 2 from rfl, pow_mul,
      isPrimitiveRoot_exp_pi_div_three_mul_I.pow_eq_one, one_pow])

example : I • (hexagonal.lattice : Set ℂ) ≠ hexagonal.lattice := by
  rw [Ne, smul_lattice_eq_self_iff_of_isHomothetic_hexagonal (IsHomothetic.refl _),
    show (6 : ℕ) = 2 * 3 from rfl, pow_mul, I_sq]
  norm_num

-- Every multiplier of every lattice is a fourth or a sixth root of unity.
example (L : PeriodPair) (c : ℂ) (hc : c • (L.lattice : Set ℂ) = L.lattice) :
    c ^ 4 = 1 ∨ c ^ 6 = 1 :=
  pow_four_eq_one_or_pow_six_eq_one_of_smul_lattice_eq hc

-- `i` is a unit of the endomorphism ring of the Gaussian lattice.
example : IsUnit (⟨I, fun _ hz => mul_mem_of_smul_lattice_eq I_smul_square_lattice hz⟩ :
    square.endomorphismRing) :=
  (isUnit_iff_smul_lattice_eq _).mpr I_smul_square_lattice

-- The rectangular lattice `ℤ + 2iℤ` is not square: `i` is not one of its multipliers.
example : ¬ (ofTau (2 * I) (by simp)).IsHomothetic square := by
  intro h
  have hI := (smul_lattice_eq_self_iff_of_isHomothetic_square h).mpr I_pow_four
  have h1 := mul_mem_of_smul_lattice_eq hI (ofTau (2 * I) (by simp)).ω₁_mem_lattice
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp h1
  have him := congrArg Complex.im hmn
  simp [ofTau] at him
  have : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
  omega

-- Square and hexagonal lattices are different.
example : ¬ square.IsHomothetic hexagonal := not_isHomothetic_square_hexagonal

end MathlibExtTest.Analysis.SpecialFunctions.Elliptic.LatticeUnits
