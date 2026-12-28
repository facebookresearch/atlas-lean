/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ConformalFieldTheory.IsingBoundaryEntropy

open scoped BigOperators
open ConformalFieldTheory.IsingBoundary

namespace ConformalFieldTheory.IsingBoundary.Test

-- Equal fixed boundaries carry only the identity channel.
example (χ : Primary → ℝ) : closedAnnulus .fixedPlus .fixedPlus χ = χ 0 := by
  rw [closedAnnulus_eq_openAnnulus]
  norm_num [openAnnulus, boundaryLabel, fusionMultiplicity, Fin.sum_univ_three]

-- Opposite fixed boundaries carry only the energy channel.
example (χ : Primary → ℝ) : closedAnnulus .fixedPlus .fixedMinus χ = χ 1 := by
  rw [closedAnnulus_eq_openAnnulus]
  norm_num [openAnnulus, boundaryLabel, fusionMultiplicity, Fin.sum_univ_three]

-- Fixed/free boundaries carry the spin channel, for either fixed sign.
example (χ : Primary → ℝ) : closedAnnulus .fixedPlus .free χ = χ 2 := by
  rw [closedAnnulus_eq_openAnnulus]
  norm_num [openAnnulus, boundaryLabel, fusionMultiplicity, Fin.sum_univ_three]

example (χ : Primary → ℝ) : closedAnnulus .fixedMinus .free χ = χ 2 := by
  rw [closedAnnulus_eq_openAnnulus]
  norm_num [openAnnulus, boundaryLabel, fusionMultiplicity, Fin.sum_univ_three]

-- Two free boundaries carry identity plus energy, and no spin channel.
example (χ : Primary → ℝ) : closedAnnulus .free .free χ = χ 0 + χ 1 := by
  rw [closedAnnulus_eq_openAnnulus]
  norm_num [openAnnulus, boundaryLabel, fusionMultiplicity, Fin.sum_univ_three]

-- The actual vacuum-coefficient entropy gap is strictly positive.
example : 0 < boundaryEntropy .free - boundaryEntropy .fixedPlus := by
  rw [boundaryEntropy_gap.1]
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

#print axioms sMatrix_involution
#print axioms verlinde_formula
#print axioms cardy_consistency
#print axioms closedAnnulus_eq_openAnnulus
#print axioms boundaryG_fixedPlus
#print axioms boundaryG_fixedMinus
#print axioms boundaryG_free
#print axioms boundaryG_pos
#print axioms boundaryEntropy_fixedPlus
#print axioms boundaryEntropy_fixedMinus
#print axioms boundaryEntropy_free
#print axioms boundaryEntropy_gap

end ConformalFieldTheory.IsingBoundary.Test
