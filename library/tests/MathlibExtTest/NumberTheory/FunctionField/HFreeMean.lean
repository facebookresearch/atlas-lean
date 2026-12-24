/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import MathlibExt.NumberTheory.FunctionField.HFreeMean

/-! # Tests of fixed multiplicities on power-free polynomials -/

open MetaMathlibExt Polynomial Filter

-- The empty factorisation contributes zero even though the slice is nonempty.
example (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h k : ℕ) (hh : 0 < h) :
    hFreeMoment F h k 1 0 = 0 := by
  classical
  simp [hFreeMoment, fixedDegreeMonic_zero, Finset.filter_singleton,
    one_mem_hFree F h hh, omegaMult_one]

example : (fixedDegreeMonic (ZMod 2) 2).card = 4 := by
  norm_num [card_fixedDegreeMonic, ZMod.card]

example : (X ^ 2 : (ZMod 2)[X]) ∈ fixedDegreeMonic (ZMod 2) 2 := by
  exact mem_fixedDegreeMonic.mpr ⟨monic_X_pow _, by simp⟩

-- A repeated prime counts once, not twice.
example (F : Type*) [Field F] : omegaMult F 2 (X ^ 2) = 1 := by
  classical
  simp [omegaMult, irreducible_X.normalizedFactors_pow, monic_X.normalize_eq_self,
    Finset.filter_singleton]

-- The smallest admissible multiplicity and cut-off, with a decaying error.
example : (fun n : ℕ => hFreeMoment (ZMod 2) 3 2 1 n - hFreeOmegaMultSum (ZMod 2) 3 2)
    =O[atTop] (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) / 4)) := by
  have he := omegaMult_hFree_mean_asymptotic (ZMod 2) 3 2 (by decide) (by decide)
    (1 / 4) (by norm_num)
  norm_num [ZMod.card] at he
  convert he using 1
  funext n
  congr 1
  ring

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

open scoped Classical in
example (P : F[X]) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ((fixedDegreeMonic F 0).filter fun f => f ∈ hFree F ℓ ∧ IsCoprime f P) = {1} := by
  simp [fixedDegreeMonic_zero, one_mem_hFree F ℓ hℓ]
  exact ⟨1, 0, by simp⟩

example (ℓ : ℕ) : (X : F[X]) ^ ℓ ∉ hFree F ℓ := by
  intro h
  exact h.2 X ⟨monic_X, irreducible_X⟩ dvd_rfl

open scoped Classical in
example :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |(((fixedDegreeMonic F n).filter fun f =>
          f ∈ hFree F 2 ∧ IsCoprime f X).card : ℝ) -
        ((Fintype.card F : ℝ) ^ n * (1 - (Fintype.card F : ℝ)⁻¹) *
          (1 - (Fintype.card F : ℝ)⁻¹) / (1 - ((Fintype.card F : ℝ) ^ 2)⁻¹))| ≤ C := by
  obtain ⟨C, hc, h⟩ := card_hFree_coprime_irreducible_asymptotic F 2 le_rfl 1
  refine ⟨C, hc, ?_⟩
  simpa using h X ⟨monic_X, irreducible_X⟩ natDegree_X
