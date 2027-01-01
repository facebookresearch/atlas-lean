/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian.Verify

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

-- The zero threshold is rejected after a successful decode, independently of the edges.
example (n : ℕ) (E : List (ℕ × ℕ)) :
    ∃ t : List Bool → Bool, IsPolyTime t ∧ t [] = false ∧
      t (MetaMathlibExt.BitstringEncoding.bitEncode (n, E, (0 : ℕ))) = false := by
  obtain ⟨_, _, t, _, _, ht, bad, good⟩ := graph_fields
  refine ⟨t, ht, bad [] rfl, ?_⟩
  have h := (good _ n E 0 (MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode _)).2.2
  simpa using h

end Cslib.Complexity.PolynomialEncoding.FrameLoop
