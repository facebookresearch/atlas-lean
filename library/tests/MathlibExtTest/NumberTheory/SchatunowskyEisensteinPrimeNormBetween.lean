/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Norm
import MathlibExt.NumberTheory.SchatunowskyEisensteinPrimeNormBetween

open NumberField MetaMathlibExt

local notation "E" => CyclotomicField 3 ℚ

-- The ramified prime ζ₃ - 1 has norm 3, below the first split prime.
example : ∃ ρ : 𝓞 E, Prime ρ ∧ 3 < Algebra.norm ℚ (ρ : E) ∧ Algebra.norm ℚ (ρ : E) ≤ 6 := by
  have hcycl : IsCyclotomicExtension {3} ℚ E := by
    convert CyclotomicField.isCyclotomicExtension 3 ℚ using 1
    exact Subsingleton.elim _ _
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ E
  have h := eisenstein_exists_prime_norm_between hζ.zeta_sub_one_prime'
  rw [← Algebra.coe_norm_int (hζ.toInteger - 1),
    hζ.norm_toInteger_sub_one_of_prime_ne_two' (by decide)] at h
  norm_num at h
  exact h

-- The result can be iterated and the bounds read as inequalities of integer norms.
example {π : 𝓞 E} (hπ : Prime π) :
    ∃ ρ σ : 𝓞 E, Prime ρ ∧ Prime σ ∧ Algebra.norm ℤ π < Algebra.norm ℤ ρ ∧
      Algebra.norm ℤ ρ < Algebra.norm ℤ σ ∧ Algebra.norm ℤ σ ≤ 4 * Algebra.norm ℤ π := by
  obtain ⟨ρ, hρ, h₁, h₂⟩ := eisenstein_exists_prime_norm_between hπ
  obtain ⟨σ, hσ, h₃, h₄⟩ := eisenstein_exists_prime_norm_between hρ
  have h₅ : Algebra.norm ℚ (σ : E) ≤ 4 * Algebra.norm ℚ (π : E) := by linarith
  rw [← Algebra.coe_norm_int, ← Algebra.coe_norm_int] at h₁ h₃ h₅
  exact ⟨ρ, σ, hρ, hσ, by exact_mod_cast h₁, by exact_mod_cast h₃, by exact_mod_cast h₅⟩
