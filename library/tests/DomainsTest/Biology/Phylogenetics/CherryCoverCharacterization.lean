/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.CherryCoverCharacterization

open Phylogenetics.CherryCover

namespace Phylogenetics.CherryCoverTest

private def fork : Finset (ℕ × ℕ) := {(0, 1), (1, 2), (1, 3)}

example : picks fork = {((1, 2), (1, 3)), ((1, 3), (1, 2))} := by decide
example : pick fork (1, 2) (1, 3) = {(0, 3)} := by decide
example : pick fork (1, 3) (1, 2) = {(0, 2)} := by decide

-- Contraction identifies a shared child by set union, not by adding parallel arcs.
example : contract ({(0, 1), (1, 2), (1, 3), (2, 3)} : Finset (ℕ × ℕ)) 1 2 =
    {(0, 1), (1, 3)} := by decide

-- A degree-three reticulation with only one proposed middle edge lacks an outgoing copy.
private def threeParents : Finset (ℕ × ℕ) :=
  {(0, 1), (1, 2), (1, 3), (1, 4), (2, 4), (3, 4), (2, 5), (3, 6), (4, 7)}

example : ¬ IsCover 0 threeParents ⟨{(1, {2, 3}), (3, {4, 6})}, {(2, 4)}, fun _ => 5⟩ := by
  intro h
  have quota := h.2.2.1 4 (by decide)
  exact (by decide : (parents ({(2, 4)} : Finset (ℕ × ℕ)) 4).card ≠
    (parents threeParents 4).card - 1) quota

end Phylogenetics.CherryCoverTest
