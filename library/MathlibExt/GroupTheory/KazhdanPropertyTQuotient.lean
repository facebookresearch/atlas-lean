/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.KazhdanPropertyT

/-!
# Property (T) passes to quotients

If a locally compact Hausdorff group `G` has Kazhdan's property (T), then so does its quotient
`G ⧸ N` by every closed normal subgroup `N`.

## Main results

* `hasPropertyT_quotient`: property (T) passes from `G` to `G ⧸ N`.

## References

* [B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)* (Chapter 1,
  Theorem 1.3.4) (not read; unverified)][bekka2008kazhdan]
-/

namespace MathlibExt.GroupTheory.KazhdanPropertyTWanted

set_option autoImplicit false

universe u

/-- **Property (T) passes to quotients.** Let $G$ be a locally compact Hausdorff group with
Kazhdan's property (T) and let $N \trianglelefteq G$ be a closed normal subgroup. Then the quotient
group $G / N$ has property (T).

Source: [B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)* (Chapter 1,
Theorem 1.3.4) (not read; unverified)][bekka2008kazhdan]. -/
public theorem hasPropertyT_quotient {G : Type u} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] (hG : HasPropertyT G)
    (N : Subgroup G) [N.Normal] [IsClosed (N : Set G)] : HasPropertyT (G ⧸ N) := by
  obtain ⟨Q, ε, hQ, hε, hK⟩ := hG
  -- The image of a Kazhdan pair of `G` is a Kazhdan pair of `G ⧸ N`: pull a representation of
  -- `G ⧸ N` back along the quotient map.
  refine ⟨QuotientGroup.mk '' Q, ε, hQ.image QuotientGroup.continuous_mk, hε, ?_⟩
  intro E _ _ _ π hu hc ⟨ξ, hξ0, hξ⟩
  obtain ⟨ξ₀, hξ₀, hinv⟩ := hK E (π.comp (QuotientGroup.mk' N)) (fun g η => hu _ η)
    (fun η => (hc η).comp QuotientGroup.continuous_mk)
    ⟨ξ, hξ0, fun g hg => hξ _ (Set.mem_image_of_mem _ hg)⟩
  refine ⟨ξ₀, hξ₀, fun h => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective h
  exact hinv g

end MathlibExt.GroupTheory.KazhdanPropertyTWanted
