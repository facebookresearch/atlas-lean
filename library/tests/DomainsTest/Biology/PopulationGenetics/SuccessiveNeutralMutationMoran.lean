/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.SuccessiveNeutralMutationMoran

/-!
# Moran model with successive neutral mutations: tests

The generator's entries for one individual and one mutation, the constructed law for three
individuals and two mutations, and the all-zero population at time zero.
-/

namespace WantedExt.Biology.SuccessiveNeutralMutationMoranWanted

open MeasureTheory ProbabilityTheory

/-! ## The generator -/

-- One individual and one mutation: the population moves from type `0` to type `1` at rate `u 0`
-- (replacements do not change it), so the diagonal entry is `-u 0`.
example (u : Fin 1 → ℝ) : moranGenerator 1 1 u (fun _ => 0) (fun _ => 1) = u 0 := by
  simp [moranGenerator, Fin.forall_fin_one, funext_iff]

example (u : Fin 1 → ℝ) : moranGenerator 1 1 u (fun _ => 0) (fun _ => 0) = -u 0 := by
  simp [moranGenerator, Fin.forall_fin_one, funext_iff]

-- Nonnegative mutation rates give a rate matrix.
example (u : Fin 2 → ℝ) (hu : ∀ j, 0 ≤ u j) : IsRateMatrix (moranGenerator 3 2 u) :=
  moranGenerator_isRateMatrix hu

/-! ## The law -/

-- The constructed measure is a probability law on trajectories with the transition semigroup of
-- `moranGenerator` as finite-dimensional distributions.
example (u : Fin 2 → ℝ) (hu : ∀ j, 0 < u j) :
    IsMoranLaw 3 2 u (successiveNeutralMutationMoran 3 2 u (by norm_num) (by norm_num) hu).1 :=
  (successiveNeutralMutationMoran 3 2 u (by norm_num) (by norm_num) hu).2

example (u : Fin 2 → ℝ) (hu : ∀ j, 0 < u j) :
    IsProbabilityMeasure (successiveNeutralMutationMoran 3 2 u (by norm_num) (by norm_num) hu).1 :=
  (successiveNeutralMutationMoran 3 2 u (by norm_num) (by norm_num) hu).2.1

-- Almost surely all three individuals have type zero at time zero.
example (u : Fin 2 → ℝ) (hu : ∀ j, 0 < u j) :
    ∀ᵐ p ∂(successiveNeutralMutationMoran 3 2 u (by norm_num) (by norm_num) hu).1,
      typeCount 3 2 p 0 0 = 3 := by
  filter_upwards [(successiveNeutralMutationMoran 3 2 u (by norm_num) (by norm_num) hu).2.2.1]
    with p hp
  simp [typeCount, hp]

end WantedExt.Biology.SuccessiveNeutralMutationMoranWanted
