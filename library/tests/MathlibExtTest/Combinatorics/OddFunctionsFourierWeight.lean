/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OddFunctionsFourierWeight

/-!
# Tests for odd functions having odd-degree Fourier weight

Applies `BooleanCube.odd_fourier_weight_and_noise_stability` to the
first-coordinate dictator on two bits, which is odd and nonconstant.
-/

namespace MathlibExtTest.Combinatorics.OddFunctionsFourierWeight

/-- First-coordinate dictator on two bits: `x ↦ σ(x₀)`, an odd function. -/
def testDictator : BooleanCube.BoolCube 2 → ℝ :=
  fun x => BooleanCube.cubeVal (x 0)

/-- The first-coordinate dictator is odd. -/
theorem testDictator_odd : ∀ x : BooleanCube.BoolCube 2,
    testDictator (fun i ↦ !(x i)) = -testDictator x :=
  fun x => BooleanCube.cubeVal_not (x 0)

/-- The two-element set has even cardinality. -/
theorem card_pair_even :
    Even ({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)).card := by
  have hmem : (0 : Fin 2) ∉ ({(1 : Fin 2)} : Finset (Fin 2)) := by decide
  have hcard : ({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)).card = 2 := by
    rw [Finset.card_insert_of_notMem hmem, Finset.card_singleton]
  rw [hcard]
  exact ⟨1, rfl⟩

/-- Even-degree Fourier coefficients of the dictator vanish: the full set. -/
example : BooleanCube.boolFourierCoeff 2 testDictator {(0 : Fin 2), (1 : Fin 2)} = 0 :=
  (BooleanCube.odd_fourier_weight_and_noise_stability 2 testDictator
    testDictator_odd).1 _ card_pair_even

/-- Even-degree Fourier coefficients of the dictator vanish: the empty set. -/
example : BooleanCube.boolFourierCoeff 2 testDictator ∅ = 0 :=
  (BooleanCube.odd_fourier_weight_and_noise_stability 2 testDictator
    testDictator_odd).1 _ (by rw [Finset.card_empty]; exact ⟨0, rfl⟩)

/-- Noise stability of the dictator negates under sign flip, for every `ρ`. -/
example : ∀ ρ : ℝ, BooleanCube.boolNoiseStab (-ρ) testDictator
    = -BooleanCube.boolNoiseStab ρ testDictator :=
  (BooleanCube.odd_fourier_weight_and_noise_stability 2 testDictator
    testDictator_odd).2

end MathlibExtTest.Combinatorics.OddFunctionsFourierWeight
