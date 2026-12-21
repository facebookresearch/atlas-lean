/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperbolicPlaneOverThreeOrthogonalGroup

open MetaMathlibExt

example : ∃ G : Subgroup (Matrix (Fin 2) (Fin 2) (ZMod 3))ˣ, Subgroup.center G = ⊤ := by
  obtain ⟨G, _, _, h⟩ := hyperbolic_plane_over_three_orthogonal_klein_four
  exact ⟨G, h⟩
