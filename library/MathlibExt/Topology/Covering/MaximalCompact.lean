/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.Lemmas

/-!
# Maximal compact subgroups under finite covering homomorphisms

Let $f : G \to G_0$ be a surjective group homomorphism that is a covering map with finite
fibres. For a maximal compact subgroup $K_0$ of $G_0$, the subgroup of interest is the full
inverse image $f^{-1}(K_0)$. It contains the entire kernel of $f$. Maximality means maximality
under inclusion among all compact subgroups, including disconnected ones.

Varadarajan considers connected real semisimple Lie groups $G$ and $G_0$ with $G_0$ of finite
centre. In this setting the full inverse image is again maximal compact. This is the step
that lifts the block rotation subgroup through the spin covering once maximal compactness
of the block rotation subgroup is known.

## References

* [V. S. Varadarajan, *Spinors*, Chapter 5 (author PDF dated 30 July 2003), §5.3,
  proof of Theorem 5.3.7, p. 34, paragraph on finite covering groups][varadarajan2003spinors].
-/

namespace IsCoveringMap

/-- The full inverse image of a maximal compact subgroup under a surjective covering
homomorphism with finite fibres is maximal compact. The groups carry arbitrary topologies.
Here a subgroup is maximal compact if its carrier is compact and no strictly larger
subgroup has compact carrier. No connectedness condition is imposed on competing subgroups.

Source: [V. S. Varadarajan, *Spinors*, Chapter 5 (author PDF dated 30 July 2003), §5.3,
proof of Theorem 5.3.7, p. 34, finite covering groups][varadarajan2003spinors] treats
connected real semisimple Lie groups with finite centre on the base. The generalization
to groups equipped with topologies is proved here. -/
public theorem maximal_compact_comap {G G₀ : Type*} [Group G] [Group G₀]
    [TopologicalSpace G] [TopologicalSpace G₀] {f : G →* G₀} (hf : IsCoveringMap f)
    (hsurj : Function.Surjective f) (hfin : ∀ y : G₀, (f ⁻¹' {y}).Finite)
    {K : Subgroup G₀} (hK : Maximal (fun H : Subgroup G₀ => IsCompact (H : Set G₀)) K) :
    Maximal (fun H : Subgroup G => IsCompact (H : Set G)) (K.comap f) := by
  have hp := hf.isProperMap_iff_finite_preimage_singleton.mpr hfin
  refine ⟨hp.isCompact_preimage hK.1, ?_⟩
  intro L hL hle
  apply Subgroup.map_le_iff_le_comap.mp
  apply hK.2
  · exact hL.image hf.continuous
  · calc
      K = (K.comap f).map f := (Subgroup.map_comap_eq_self_of_surjective hsurj K).symm
      _ ≤ L.map f := Subgroup.map_mono hle

end IsCoveringMap
