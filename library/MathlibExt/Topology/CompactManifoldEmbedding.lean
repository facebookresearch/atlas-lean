/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.InvarianceOfDomain
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Embeddings of compact topological manifolds of equal dimension

Invariance of domain makes the image open, and compactness in a Hausdorff target makes it
closed. A connected target therefore leaves no room for a proper nonempty image. With several
components one can instead identify exactly which components are covered.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.B,
  Theorem 2B.3 and Corollary 2B.4, p. 172. Page numbers here are those of that edition.
-/

public section

open Set Function Topology
open MathlibExt.Geometry.Manifold.InvarianceOfDomainWanted

namespace ChartedSpace

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace F N]

private theorem openMap_of_equalDimension (d : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : M → N} (hc : Continuous f) (hi : Injective f) : IsOpenMap f :=
  invarianceOfDomain_chartedSpace (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F)
    d rfl f hc hi

variable [CompactSpace M] [T2Space N]

/-- **An embedding of a nonempty compact manifold into a connected manifold is onto.**
Let $M$ be a nonempty compact topological manifold without boundary and $N$ a connected
Hausdorff topological manifold without boundary of the same finite dimension. Every continuous
injection $f:M\to N$ is a homeomorphism onto $N$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Corollary 2B.4, p. 172, for embeddings. Here the source is explicitly
nonempty, and invariance of domain (Theorem 2B.3, same page) applies to continuous injections. -/
theorem isHomeomorph_of_compact_of_preconnected [Nonempty M] [PreconnectedSpace N]
    (d : Module.finrank ℝ E = Module.finrank ℝ F) {f : M → N} (hc : Continuous f)
    (hi : Injective f) : IsHomeomorph f := by
  have ho := openMap_of_equalDimension E F d hc hi
  have h : IsClopen (range f) := ⟨(isCompact_range hc).isClosed, ho.isOpen_range⟩
  exact isHomeomorph_iff_continuous_bijective.mpr
    ⟨hc, hi, range_eq_univ.mp (h.eq_univ (range_nonempty f))⟩

/-- **A compact manifold embedding covers each target component it meets.** Let $M,N$ be
topological manifolds without boundary of the same finite dimension, with $M$ compact and
$N$ Hausdorff. For a continuous injection $f:M\to N$ and $x\in M$, the image of the connected
component of $x$ is the entire connected component of $f(x)$ in $N$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Corollary 2B.4, p. 172, for connected targets. The componentwise
formulation is derived here. -/
theorem image_connectedComponent_of_compact_injection
    (d : Module.finrank ℝ E = Module.finrank ℝ F) {f : M → N} (hc : Continuous f)
    (hi : Injective f) (x : M) : f '' connectedComponent x = connectedComponent (f x) := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  have h : IsClopen (f '' connectedComponent x) :=
    ⟨hc.isClosedMap _ isClosed_connectedComponent,
      openMap_of_equalDimension E F d hc hi _ isOpen_connectedComponent⟩
  exact (hc.image_connectedComponent_subset x).antisymm
    (h.connectedComponent_subset (mem_image_of_mem f mem_connectedComponent))

private theorem injective_components (d : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : M → N} (hc : Continuous f) (hi : Injective f) : Injective hc.connectedComponentsMap := by
  intro a b h
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
  apply ConnectedComponents.coe_eq_coe'.mpr
  have hm : f x ∈ connectedComponent (f y) := ConnectedComponents.coe_eq_coe'.mp h
  rw [← image_connectedComponent_of_compact_injection E F d hc hi] at hm
  obtain ⟨z, hz, he⟩ := hm
  exact hi he ▸ hz

private theorem surjective_of_surjective_components (d : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : M → N} (hc : Continuous f) (hi : Injective f) (hs : Surjective hc.connectedComponentsMap) :
    Surjective f := by
  intro y
  obtain ⟨a, ha⟩ := hs (ConnectedComponents.mk y)
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  have h : y ∈ connectedComponent (f x) := ConnectedComponents.coe_eq_coe'.mp ha.symm
  rw [← image_connectedComponent_of_compact_injection E F d hc hi] at h
  obtain ⟨z, _, hz⟩ := h
  exact ⟨z, hz⟩

/-- **Component counts detect when an embedding of compact manifolds is onto.**
Let $M,N$ be compact topological manifolds without boundary of the same finite dimension,
with $N$ Hausdorff. A continuous injection $f:M\to N$ is a homeomorphism onto $N$ if and
only if $M$ and $N$ have the same number of connected components. The manifolds may be empty.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Corollary 2B.4, p. 172, for nonempty source and connected target. The
criterion for disconnected compact manifolds is derived here. -/
theorem isHomeomorph_iff_card_components [CompactSpace N]
    (d : Module.finrank ℝ E = Module.finrank ℝ F) {f : M → N} (hc : Continuous f)
    (hi : Injective f) : IsHomeomorph f ↔ Nat.card (ConnectedComponents M) =
      Nat.card (ConnectedComponents N) := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace F N
  let _ := Fintype.ofFinite (ConnectedComponents M)
  let _ := Fintype.ofFinite (ConnectedComponents N)
  have hinj := injective_components E F d hc hi
  constructor
  · intro h
    exact Nat.card_congr (Equiv.ofBijective _
      ⟨hinj, hc.connectedComponentsMap_surjective h.surjective⟩)
  · intro h
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    have hs := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, h⟩).surjective
    exact isHomeomorph_iff_continuous_bijective.mpr
      ⟨hc, hi, surjective_of_surjective_components E F d hc hi hs⟩

include E in
/-- **A continuous injective self-map of a compact manifold is a homeomorphism.**
Let $M$ be a compact Hausdorff topological manifold without boundary, modeled on a
finite-dimensional real normed space. Every continuous injection $M\to M$ is a homeomorphism,
even when $M$ is disconnected.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Corollary 2B.4, p. 172, for the connected case. The disconnected
self-map statement is derived here. -/
theorem isHomeomorph_compact_self_injection [T2Space M] {f : M → M} (hc : Continuous f)
    (hi : Injective f) : IsHomeomorph f :=
  (isHomeomorph_iff_card_components E E rfl hc hi).mpr rfl

end ChartedSpace
