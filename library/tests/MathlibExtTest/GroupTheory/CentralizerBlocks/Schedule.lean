/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CentralizerBlocks.Schedule

/-!
# Tests for the scheduled extension
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks

-- Repeating a nonidentity element in a triple selects the same block twice.
example {G : Type} [Group G] (h : Scheduled G) {u : G} (hu : u ≠ 1) (w : G) :
    ∃ (H : Type) (_ : Group H) (f : H →* G) (M : Subgroup H),
      Function.Injective f ∧ w ∈ f.range ∧ Block M ∧ u ∈ M.map f := by
  obtain ⟨H, g, f, M, N, hi, hs, hm, hn, hx, hy, _⟩ :=
    h u u 1 hu hu {w} (Set.finite_singleton _)
  obtain ⟨x, hx, ex⟩ := hx
  obtain ⟨y, hy, ey⟩ := hy
  have he := hi (ex.trans ey.symm)
  subst y
  have he' := hm.unique hn hx hy (fun e ↦ hu (by rw [← ex, e, map_one]))
  exact ⟨H, g, f, N, hi, hs rfl, he' ▸ hm, ⟨_, hy, ex⟩⟩

example : ∃ (K : Type) (_ : Group K), Scheduled K ∧ Nontrivial K := by
  let _ : Countable Directions.Cyclic :=
    (Multiplicative.toAdd (α := ℤ)).injective.countable
  obtain ⟨K, g, f, hi, h⟩ := Schedule.embed Directions.cyclic_system
  exact ⟨K, g, h, hi.nontrivial⟩

end MathlibExt.GroupTheory.CentralizerBlocks
