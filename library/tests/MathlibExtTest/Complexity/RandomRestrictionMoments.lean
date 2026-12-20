/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomRestrictionMoments

open BooleanCube Finset
open scoped BigOperators

-- When the survival probability is one the first moment recovers the original coefficient.
example {n : ℕ} (f : BoolCube n → ℝ) (S : Finset (Fin n)) :
    (∑ r : Fin n → Option Bool, (∏ i, (r i).elim (1:ℝ) (fun _ => 0)) *
      boolFourierCoeff n (fun x => f (fun i => (r i).getD (x i))) S) = boolFourierCoeff n f S := by
  simpa using (random_restriction_moments f S ⟨1,by simp⟩).1
