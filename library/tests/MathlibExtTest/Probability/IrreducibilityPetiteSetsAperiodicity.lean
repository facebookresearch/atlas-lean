/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.IrreducibilityPetiteSetsAperiodicity
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-! # Tests for the stability notions of a Markov kernel -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MarkovChain

variable {X : Type*} [MeasurableSpace X] (P : Kernel X X) [IsMarkovKernel P]

/-- The constant drift function `1`. -/
private def driftOne : DriftFunction X := ⟨fun _ => 1, measurable_const, fun _ => le_rfl⟩

-- The constant function `1` has drift `0` under a Markov kernel.
example (x : X) : (irreducibilityPetiteSetsAperiodicity X P).1.drift driftOne x = some 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hdrift, -⟩ :=
    (irreducibilityPetiteSetsAperiodicity X P).2
  rw [hdrift]
  simp only [driftOne, lintegral_const, measure_univ, mul_one, ENNReal.one_ne_top, and_false,
    ↓reduceIte, EReal.coe_ennreal_one]
  exact congrArg some (EReal.sub_self (by exact_mod_cast EReal.coe_ne_top 1)
    (by exact_mod_cast EReal.coe_ne_bot 1))

-- A hitting probability is a probability.
example (x : X) (A : Set X) :
    (irreducibilityPetiteSetsAperiodicity X P).1.hittingProbability x A ≤ 1 := by
  obtain ⟨hL, -⟩ := (irreducibilityPetiteSetsAperiodicity X P).2
  rw [hL]
  exact prob_le_one

-- Small sets are petite: take the point mass at the step `m` of the minorization.
example (ν : Measure X) (C : Set X)
    (h : (irreducibilityPetiteSetsAperiodicity X P).1.small ν C) :
    (irreducibilityPetiteSetsAperiodicity X P).1.petite ν C := by
  obtain ⟨-, -, -, -, -, hsmall, hpetite, -⟩ := (irreducibilityPetiteSetsAperiodicity X P).2
  obtain ⟨hC, hν, m, -, hm⟩ := (hsmall ν C).1 h
  refine (hpetite ν C).2 ⟨hC, hν, PMF.pure m, fun x hx => ?_⟩
  have hsum : Measure.sum (fun n => (PMF.pure m) n • (P ^ n) x) = (P ^ m) x := by
    ext s hs
    rw [Measure.sum_apply _ hs, tsum_eq_single m]
    · simp
    · intro n hn
      simp [PMF.pure_apply, hn]
  rw [hsum]
  exact hm x hx

-- The zero measure has no positive sets.
example : (irreducibilityPetiteSetsAperiodicity X P).1.positiveSets 0 = ∅ := by
  obtain ⟨-, -, -, -, hpos, -⟩ := (irreducibilityPetiteSetsAperiodicity X P).2
  rw [hpos]
  ext A
  simp

end MarkovChain
