/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section
namespace SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

/-- The crossed-distance test for two pairs of endpoints. -/
def crossedDistances (x y u v : V) : Prop :=
  G.dist x u + G.dist y v ≠ G.dist x v + G.dist y u

/-- The Djoković–Winkler relation on unordered vertex pairs. -/
def djokovicWinkler (e f : Sym2 V) : Prop :=
  ∃ x y u v : V, e = s(x, y) ∧ f = s(u, v) ∧ G.crossedDistances x y u v

/-- Reversing either pair does not affect the test on its endpoints. -/
theorem djokovicWinkler_mk_iff (x y u v : V) :
    G.djokovicWinkler s(x, y) s(u, v) ↔ G.crossedDistances x y u v := by
  refine ⟨?_, fun h => ⟨x, y, u, v, rfl, rfl, h⟩⟩
  rintro ⟨a, b, c, d, h, k, ne⟩
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.mp k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    unfold crossedDistances at * <;> omega

end SimpleGraph
