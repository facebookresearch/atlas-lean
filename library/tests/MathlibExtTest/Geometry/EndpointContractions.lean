/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.EndpointContractions

/-!
# Tests for endpoint contractions of labeled centers

Every configuration is a contraction of itself, and contractions compose. On the line, the two
labeled points `0` and `1` are a contraction of the points `0` and `2`, and not the other way.
-/

namespace MathlibExt.Geometry.EndpointContractionsWanted

-- Every configuration is an endpoint contraction of itself.
example (N d : ℕ) (p : Fin N → EuclideanSpace ℝ (Fin d)) :
    (endpointContraction N d).1 p p :=
  ((endpointContraction N d).2 p p).2 fun _ _ _ => le_rfl

-- Endpoint contractions compose.
example (N d : ℕ) (p q s : Fin N → EuclideanSpace ℝ (Fin d))
    (hpq : (endpointContraction N d).1 p q) (hqs : (endpointContraction N d).1 q s) :
    (endpointContraction N d).1 p s := by
  rw [(endpointContraction N d).2] at hpq hqs ⊢
  exact fun i j hij => (hqs i j hij).trans (hpq i j hij)

-- On the line, the labeled points `0, 1` are a contraction of the labeled points `0, 2`.
example : (endpointContraction 2 1).1 ![0, EuclideanSpace.single 0 2]
    ![0, EuclideanSpace.single 0 1] := by
  rw [(endpointContraction 2 1).2]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

-- The labeled points `0, 2` are not a contraction of the labeled points `0, 1`.
example : ¬ (endpointContraction 2 1).1 ![0, EuclideanSpace.single 0 1]
    ![0, EuclideanSpace.single 0 2] := by
  rw [(endpointContraction 2 1).2]
  intro h
  have h01 := h 0 1 (by decide)
  norm_num at h01

end MathlibExt.Geometry.EndpointContractionsWanted
