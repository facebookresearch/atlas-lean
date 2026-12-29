/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CentralizerBlocks.Forcing

/-!
# Tests for the projected subgroup
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks.Matching

variable {H : Type} [Group H] (A : Subgroup H) (x y : H)

example : A ≤ (proj x y A).range := by
  rw [proj_range]
  exact fun a ha ↦ base_mem A.subtype x y ⟨a, ha⟩

example : x * y⁻¹ ∈ (proj x y A).range := by
  rw [proj_range]
  obtain ⟨hx, hy⟩ := pair_mem A.subtype x y
  exact (words A.subtype x y).mul_mem hx ((words A.subtype x y).inv_mem hy)

end MathlibExt.GroupTheory.CentralizerBlocks.Matching

namespace MathlibExt.GroupTheory.CentralizerBlocks

-- A target inside the second block requires a change of middle letter.
example {G : Type} [Group G] [Countable G] (s : System G) {A B : Subgroup G}
    (ha : Block A) (hb : Block B) (h : A ≠ B) (x : B) :
    ∃ (K : Type) (_ : Group K) (f : G →* K) (M N : Subgroup K),
      Function.Injective f ∧ M ≠ N ∧ f x ∈ Z M ⊔ Z N := by
  obtain ⟨K, g, _, _, f, M, N, hi, hm, hn, hm', hn', hx⟩ := s.force ha hb h x
  refine ⟨K, g, f, M, N, hi, ?_, hx⟩
  intro he
  subst N
  obtain ⟨a, hc, ha1⟩ := ha.center
  have hfa := hm'.2 a hc
  apply h
  obtain ⟨b, hd, hb1⟩ := hb.center
  exact ha.unique hb (mem_Z.mp hc).1
    (hb.mal.comm (mem_Z.mp hd).1 hb1 (hi (by
      rw [map_mul, map_mul]
      exact (mem_Z.mp hfa).2 _ (hn'.1 _ (mem_Z.mp hd).1)))) ha1

end MathlibExt.GroupTheory.CentralizerBlocks
