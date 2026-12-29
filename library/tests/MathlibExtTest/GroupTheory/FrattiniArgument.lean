/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FrattiniArgument

/-!
# Test Frattini's argument

Multiplying on the left by a suitable inverse from `H` puts `g` in the ambient normalizer.
-/

example {G : Type*} [Group G] [Finite G] {H : Subgroup G} [H.Normal]
    {p : ℕ} [Fact p.Prime] (P : Sylow p H) (g : G) :
    ∃ h ∈ H, h⁻¹ * g ∈ Subgroup.normalizer (P.map H.subtype) := by
  obtain ⟨h, hh, n, hn, rfl⟩ := P.frattini_argument g
  exact ⟨h, hh, by simpa only [inv_mul_cancel_left] using hn⟩
