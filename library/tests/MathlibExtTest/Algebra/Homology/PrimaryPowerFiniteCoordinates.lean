/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.PrimaryPowerIntegerCRT

/-!
# Three original primary powers and actual finite quotient coordinates

The original primes two, three and five give the actual finite CRT chart for
powers four, nine and twenty-five. The product is nine hundred. Its original
unit has nonzero residue in every endpoint quotient, and the original quotient
reduction to thirty retains the unit. No abstract CRT outcome is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open MathlibExtTest.PrimaryPowerIntegerCRT

namespace MathlibExtTest.PrimaryPowerFiniteCoordinates

/-- The original three integer primes. -/
def primeFactors : Fin 3 → ℤ := ![2, 3, 5]

/-- The original exponent-two primary factors. -/
def powerFactors : Fin 3 → ℤ := fun i => primeFactors i ^ (2 : ℕ)

/-- Explicit original Bezout coefficients establish pairwise coprimality. -/
lemma primeFactors_coprime : Pairwise (fun i j => IsCoprime (primeFactors i) (primeFactors j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals simp [primeFactors] at hij ⊢
  all_goals first
    | exact ⟨-1, 1, by norm_num⟩
    | exact ⟨-2, 1, by norm_num⟩
    | exact ⟨1, -1, by norm_num⟩
    | exact ⟨2, -1, by norm_num⟩
    | exact ⟨1, -2, by norm_num⟩
    | exact ⟨-1, 2, by norm_num⟩

/-- Native power coprimality retains all three original primary supports. -/
lemma powerFactors_coprime : Pairwise (fun i j => IsCoprime (powerFactors i) (powerFactors j)) :=
  scalarCoprimeFactors_powers primeFactors (fun _ => 2) primeFactors_coprime

/-- The actual original ordered scalar product is nine hundred. -/
lemma powerFactors_product : scalarFiniteProduct powerFactors = 900 := by
  norm_num [scalarFiniteProduct, powerFactors, primeFactors]

/-- The original finite quotient chart for the three primary powers. -/
def finiteCRT : cokernel (scalarFiniteProduct powerFactors • 𝟙 integerObject) ≅
    scalarFiniteCoinvariantFactors integerObject powerFactors :=
  scalarFiniteCoinvariantCRT integerObject powerFactors powerFactors_coprime

/-- The original unit in the actual nine-hundred scalar quotient. -/
def finiteUnit : cokernel (scalarFiniteProduct powerFactors • 𝟙 integerObject) :=
  (cokernel.π (scalarFiniteProduct powerFactors • 𝟙 integerObject)).hom (1 : ℤ)

/-- The first actual finite quotient coordinate retains the original mod-four unit. -/
lemma firstCoordinate :
    (scalarFiniteCoinvariantProjection integerObject powerFactors 0).hom
      (finiteCRT.hom.hom finiteUnit) = integerClass 4 1 := by
  have H := congrArg (fun f => f.hom (1 : ℤ))
    (scalarFiniteCoinvariantCRT_π_projection integerObject powerFactors powerFactors_coprime 0)
  simpa [finiteCRT, finiteUnit, integerClass, powerFactors, primeFactors,
    ModuleCat.hom_comp] using H

/-- The second actual finite quotient coordinate retains the original mod-nine unit. -/
lemma secondCoordinate :
    (scalarFiniteCoinvariantProjection integerObject powerFactors 1).hom
      (finiteCRT.hom.hom finiteUnit) = integerClass 9 1 := by
  have H := congrArg (fun f => f.hom (1 : ℤ))
    (scalarFiniteCoinvariantCRT_π_projection integerObject powerFactors powerFactors_coprime 1)
  simpa [finiteCRT, finiteUnit, integerClass, powerFactors, primeFactors,
    ModuleCat.hom_comp] using H

/-- The third actual finite quotient coordinate retains the original mod-twenty-five unit. -/
lemma thirdCoordinate :
    (scalarFiniteCoinvariantProjection integerObject powerFactors 2).hom
      (finiteCRT.hom.hom finiteUnit) = integerClass 25 1 := by
  have H := congrArg (fun f => f.hom (1 : ℤ))
    (scalarFiniteCoinvariantCRT_π_projection integerObject powerFactors powerFactors_coprime 2)
  simpa [finiteCRT, finiteUnit, integerClass, powerFactors, primeFactors,
    ModuleCat.hom_comp] using H

/-- All three actual endpoint unit classes have nonzero original residues. -/
lemma threeEndpointUnits_nonzero :
    integerClass 4 1 ≠ 0 ∧ integerClass 9 1 ≠ 0 ∧ integerClass 25 1 ≠ 0 := by
  constructor
  · intro h
    have H := integerClass_readout 4 1
    rw [h, map_zero] at H
    norm_num at H
  · constructor
    · intro h
      have H := integerClass_readout 9 1
      rw [h, map_zero] at H
      norm_num at H
    · intro h
      have H := integerClass_readout 25 1
      rw [h, map_zero] at H
      norm_num at H

/-- The native quotient reduction from nine hundred to thirty retains the original unit. -/
lemma originalReduction_unit :
    (scalarCoinvariantReduction integerObject (by norm_num : (30 : ℤ) ∣ 900)).hom
      (integerClass 900 1) = integerClass 30 1 := by
  have H := congrArg (fun f => f.hom (1 : ℤ))
    (scalarCoinvariantReduction_π integerObject (by norm_num : (30 : ℤ) ∣ 900))
  simpa [integerClass, ModuleCat.hom_comp] using H

end MathlibExtTest.PrimaryPowerFiniteCoordinates
