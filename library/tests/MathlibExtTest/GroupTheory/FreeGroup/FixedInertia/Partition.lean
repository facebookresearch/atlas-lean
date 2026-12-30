/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Partition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Prod

namespace FreeGroup.FixedInertia.Tests

private def split (b : Fin 3) (x : Bool × Bool) : Bool :=
  if b = 0 then x.1 else if b = 1 then x.2 else xor x.1 x.2

-- The three partitions of four points into pairs have no repeated pair.
example (L : Submodule ℝ (Bool × Bool → ℝ))
    (h : ∀ b (z : Bool → ℝ), z ∘ split b ∈ L) :
    (4 - Module.finrank ℝ L) * 3 ≤ 8 := by
  have hs : ∀ i b, (Finset.univ.filter fun j => split b j = split b i).card ≤ 2 := by decide
  have hd : ∀ i j, i ≠ j → ∀ u v, split u i = split u j → split v i = split v j → u = v := by
    decide
  simpa [Module.finrank_pi, Fintype.card_prod] using
    codim_le_of_partitions split 2 (by decide) hs hd LinearMap.id Function.surjective_id L h

end FreeGroup.FixedInertia.Tests
