/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.RGroupSeparableKourovka1Problem64

/-!
# Counterexample to separability of groups with unique roots
-/

open MathlibExt.GroupTheory.RGroupSeparableKourovka1Problem64Wanted

example : ∃ (G : Type) (_ : Group G), Nontrivial G ∧
    (∀ n : ℕ, 0 < n → Function.Injective (fun x : G => x ^ n)) ∧
    ∀ S T : Subsemigroup G, S ≠ ⊤ → T ≠ ⊤ → ∃ g : G, g ∉ S ∧ g ∉ T := by
  by_contra h
  apply rGroupIsSeparable_refuted
  intro G inst hG hr
  by_contra hn
  apply h
  refine ⟨G, inst, hG, fun n hn _ _ => hr _ _ n hn, ?_⟩
  intro S T hs ht
  by_contra hc
  apply hn
  refine ⟨S, T, hs, ht, fun g => ?_⟩
  by_cases hg : g ∈ S
  · exact Or.inl hg
  right
  by_contra ht'
  exact hc ⟨g, hg, ht'⟩
