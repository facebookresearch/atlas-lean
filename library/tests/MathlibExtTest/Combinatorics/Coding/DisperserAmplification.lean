/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.DisperserAmplification

open MathlibExt.Combinatorics.Coding.Disperser Finset

-- Each right vertex sees both left positions. Any one disagreement therefore changes
-- every right output, although the input words need not differ at both positions.
private def neighbors (_ : Fin 3) (i : Fin 2) := i

example (x y : Fin 2 → Bool) (h : x ≠ y) :
    hammingDist (amplify neighbors x) (amplify neighbors y) = 3 := by
  have h' : ∀ v : Fin 3, amplify neighbors x v ≠ amplify neighbors y v := fun _ ↦ h
  simp [hammingDist, h']
