/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LowerCentralSeries

/-!
# Tests for the lower central series

Every commutator $a b a^{-1} b^{-1}$ lies in $L_1$; the second term is $L_2 = [G, [G, G]]$; and in
a commutative group $L_1$ is the trivial subgroup.
-/

namespace MathlibExt.GroupTheory

example (G : Type*) [Group G] (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ lowerCentralSeries G 1 := by
  obtain ⟨hAB, -, -, h1⟩ := lowerCentralSeries_spec G
  rw [h1, _root_.commutator, hAB]
  exact Subgroup.subset_closure ⟨a, Subgroup.mem_top a, b, Subgroup.mem_top b, rfl⟩

example (G : Type*) [Group G] :
    lowerCentralSeries G 2 = ⁅(⊤ : Subgroup G), ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆⁆ := by
  obtain ⟨-, h0, hs, -⟩ := lowerCentralSeries_spec G
  rw [hs 1, hs 0, h0]

example (G : Type*) [CommGroup G] : lowerCentralSeries G 1 = ⊥ := by
  obtain ⟨hAB, -, -, h1⟩ := lowerCentralSeries_spec G
  rw [h1, _root_.commutator, hAB, eq_bot_iff, Subgroup.closure_le]
  rintro _ ⟨a, -, b, -, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_bot, mul_comm a b, mul_inv_cancel_right, mul_inv_cancel]

end MathlibExt.GroupTheory
