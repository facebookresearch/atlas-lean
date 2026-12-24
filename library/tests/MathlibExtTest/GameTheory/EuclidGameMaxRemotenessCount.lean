/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EuclidGameMaxRemotenessCount
import MathlibExt.GameTheory.EuclidGameContinuedFraction
import MathlibExt.GameTheory.EuclidGameGoldenRemoteness

/-!
# Tests for maximal Euclid remoteness counts

Check the root and both parities, and identify the two qualifying vertices in row two
independently of the counting formula.
-/

namespace MetaMathlibExt

example : ((calkinWilfRow 0).filter fun p => euclidRemoteness p = 0).length = 1 :=
  (count_max_remoteness_calkinWilfRow 0).trans (by decide)

example : ((calkinWilfRow 3).filter fun p => euclidRemoteness p = 3).length = 4 :=
  (count_max_remoteness_calkinWilfRow 3).trans (by decide)

example : ((calkinWilfRow 4).filter fun p => euclidRemoteness p = 4).length = 4 :=
  (count_max_remoteness_calkinWilfRow 4).trans (by decide)

example : ((calkinWilfRow 2).filter fun p => euclidRemoteness p = 2) = [(3, 2), (2, 3)] := by
  have h₀ : euclidRemoteness (1, 1) = 0 :=
    Nat.eq_zero_of_le_zero (euclidRemoteness_le_row (k := 0) (p := (1, 1)) (by decide))
  have h₂ : euclidRemoteness (2, 1) = 1 := by
    rw [euclid_smithRemoteness_of_nearby_piles (by decide) (by decide) (by decide) (by decide)]
    simp [h₀]
  have h₃ : euclidRemoteness (3, 1) = 1 := by
    have h := euclidRemoteness_mul_add (a := 1) (b := 1) (c := 2) (by decide) le_rfl (by decide)
    rwa [h₀, ite_eq_left (Or.inr ⟨0, rfl⟩)] at h
  have h₃₂ : euclidRemoteness (3, 2) = 2 := by
    rw [euclid_smithRemoteness_of_nearby_piles (by decide) (by decide) (by decide) (by decide)]
    simp [euclidRemoteness_swap 2 1, h₂]
  rw [calkinWilfRow_one_two.2]
  simp [euclidRemoteness_swap 3 1, euclidRemoteness_swap 3 2, h₃, h₃₂]

end MetaMathlibExt
