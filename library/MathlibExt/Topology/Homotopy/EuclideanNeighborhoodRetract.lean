/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.TietzeExtension

/-!
# Euclidean neighborhood retracts and independence of the embedding

Real coordinate space is the product of finitely many real lines. An open neighborhood,
not necessarily all of the ambient space, is the domain of the retraction. Thus the initial
embedding need not have closed image. Local compactness and extension from closed subsets
play separate roles in transferring the retraction to a different embedding.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Theorem A.7,
  pp. 525–527, and the paragraph preceding Corollary A.8, p. 527. Page numbers here are
  those of that edition.
-/

public noncomputable section
open Set Topology Function ContinuousMap

universe u v w
namespace Topology
variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **A retraction onto an embedded space from an open neighborhood.** For a continuous
map $i:X\to Y$, these data consist of an open set $U$ containing the image of $i$ and a
continuous map $r:U\to X$ with $r(i(x))=x$ for every $x$. The image of $i$ need not be
closed in $Y$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Appendix, pp. 525 and 527, for a retraction from a neighborhood
in Euclidean space. The formulation relative to a map into an arbitrary space is given here. -/
structure NeighborhoodRetraction (i : C(X, Y)) where
  domain : Set Y
  isOpen_domain : IsOpen domain
  mem_domain : ∀ x, i x ∈ domain
  retract : C(domain, X)
  retract_apply : ∀ x, retract ⟨i x, mem_domain x⟩ = x

namespace NeighborhoodRetraction
variable {i : C(X, Y)} (h : NeighborhoodRetraction i)

/-- **An open embedding has a neighborhood retraction.** For an open embedding $i:X\to Y$,
the image itself is an open neighborhood on which the inverse to $i$ retracts onto $X$.

Source: Derived here from the neighborhood-retract definition in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Appendix, p. 527. -/
def ofOpenEmbedding (i : C(X, Y)) (hi : IsOpenEmbedding i) : NeighborhoodRetraction i where
  domain := range i
  isOpen_domain := hi.isOpen_range
  mem_domain := mem_range_self
  retract := hi.isEmbedding.toHomeomorph.symm.toContinuousMap
  retract_apply := hi.isEmbedding.toHomeomorph_symm_apply

private abbrev intoDomain : C(X, h.domain) :=
  ⟨fun x ↦ ⟨i x, h.mem_domain x⟩, i.continuous.subtype_mk _⟩

include h

/-- **A map with a neighborhood retraction is an embedding.** Its continuous left inverse
on a neighborhood of its range ensures that the subspace topology of the range agrees with
the topology of the domain.

Source: This embedding criterion is derived here for the retraction data in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Appendix, p. 527. -/
theorem isEmbedding : IsEmbedding i := h.isOpen_domain.isOpenEmbedding_subtypeVal.isEmbedding.comp
  ((show LeftInverse h.retract h.intoDomain from h.retract_apply).isEmbedding
    h.retract.continuous h.intoDomain.continuous)

/-- **A neighborhood retract of a locally compact Hausdorff space is locally compact.**
If $X$ is the retract of an open neighborhood of its image in a locally compact Hausdorff
space $Y$, then $X$ is locally compact. Closedness of the image in all of $Y$ is not required.

Source: Derived here for the neighborhood-retract notion of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Appendix, pp. 525 and 527. -/
theorem locallyCompactSpace [T2Space Y] [LocallyCompactSpace Y] : LocallyCompactSpace X := by
  have := h.isOpen_domain.locallyCompactSpace
  exact ((show LeftInverse h.retract h.intoDomain from h.retract_apply).isClosedEmbedding
    h.retract.continuous h.intoDomain.continuous).locallyCompactSpace

end NeighborhoodRetraction

/-- **Neighborhood extension into a space from normal spaces.** For every closed subset
of a normal space in a specified universe, every continuous map of that subset to $X$
extends over some open neighborhood of it. An extension to the whole ambient space is not
required.

Source: This extension property is used here to express the embedding independence discussed
in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, Appendix, p. 527; the normal-domain formulation is derived here. -/
@[expose] def NeighborhoodExtensor (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (Z : Type w) [TopologicalSpace Z] [NormalSpace Z] (A : Set Z), IsClosed A →
    ∀ f : C(A, X), ∃ U : Set Z, IsOpen U ∧ ∃ hAU : A ⊆ U,
      ∃ g : C(U, X), ∀ a : A, g ⟨a.val, hAU a.2⟩ = f a

/-- **A neighborhood retract of a Tietze extension space admits neighborhood extensions.**
If $i:X\to Y$ admits a neighborhood retraction and maps from closed subsets of normal
spaces into $Y$ admit global extensions, maps into $X$ admit neighborhood extensions for
the same normal domains. The original embedding is not assumed closed.

Source: This criterion is derived here for the embedding independence of Euclidean
neighborhood retracts in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Appendix, p. 527. -/
theorem NeighborhoodRetraction.neighborhoodExtensor {i : C(X, Y)} (h : NeighborhoodRetraction i)
    [TietzeExtension.{w, v} Y] : NeighborhoodExtensor.{u, w} X := by
  intro Z _ _ A hA f
  obtain ⟨G, hG⟩ := (i.comp f).exists_restrict_eq hA
  let U := G ⁻¹' h.domain
  have hAU (a : A) : G a.val = i (f a) := DFunLike.congr_fun hG a
  have ha : A ⊆ U := by
    intro z hz; change G z ∈ h.domain; rw [hAU ⟨z, hz⟩]; exact h.mem_domain _
  let g : C(U, h.domain) :=
    ⟨fun z ↦ ⟨G z.val, z.2⟩, (G.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact ⟨U, h.isOpen_domain.preimage G.continuous, ha, h.retract.comp g, fun a ↦
    (congrArg h.retract (Subtype.ext (hAU a))).trans (h.retract_apply (f a))⟩

/-- **A closed embedding of a neighborhood extensor admits a neighborhood retraction.**
If $X$ has the neighborhood extension property for normal domains and is embedded as a
closed subspace of such a domain $Z$, some open neighborhood of its image retracts to $X$.

Source: This closed-embedding consequence is derived here for the neighborhood-retract
criterion in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Appendix, p. 527. -/
theorem NeighborhoodExtensor.nonempty_retraction_of_closedEmbedding
    (h : NeighborhoodExtensor.{u, w} X) [NormalSpace Z] (j : C(X, Z)) (hj : IsClosedEmbedding j) :
    Nonempty (NeighborhoodRetraction j) := by
  obtain ⟨U, hU, hsub, r, hr⟩ := h Z (range j) hj.isClosed_range
    hj.isEmbedding.toHomeomorph.symm.toContinuousMap
  refine ⟨⟨U, hU, fun x ↦ hsub (mem_range_self x), r, fun x ↦ ?_⟩⟩
  exact (hr ⟨j x, mem_range_self x⟩).trans (hj.isEmbedding.toHomeomorph_symm_apply x)

/-- **The neighborhood extension test at a closed embedding.** Fix a closed embedding of
$X$ into a normal space $Y$ that permits Tietze extensions for normal domains in its own
universe. A neighborhood of this embedded $X$ retracts to $X$ if and only if maps to $X$
from closed subsets of normal spaces in that universe extend to open neighborhoods.

Source: This equivalence is derived here for the neighborhood-retract characterization in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, Appendix, p. 527. -/
theorem neighborhoodRetraction_iff_extensor [NormalSpace Y] [TietzeExtension.{v, v} Y]
    (i : C(X, Y)) (hi : IsClosedEmbedding i) :
    Nonempty (NeighborhoodRetraction i) ↔ NeighborhoodExtensor.{u, v} X :=
  ⟨fun ⟨r⟩ ↦ r.neighborhoodExtensor, fun h ↦ h.nonempty_retraction_of_closedEmbedding i hi⟩

/-- **Euclidean neighborhood retract.** A space is a Euclidean neighborhood retract if it
embeds in some finite real coordinate space with a continuous retraction from an open
neighborhood of its image. The dimension is not fixed in advance.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Appendix, definition preceding Corollary A.8, p. 527. -/
@[expose] def IsEuclideanNeighborhoodRetract (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (n : ℕ) (i : C(X, Fin n → ℝ)), Nonempty (NeighborhoodRetraction i)

namespace IsEuclideanNeighborhoodRetract

/-- **Euclidean neighborhood retracts are neighborhood extensors for normal spaces.**
For any closed subset $A$ of a normal space $Z$, a map from $A$ to a Euclidean neighborhood
retract extends over an open neighborhood in $Z$, in arbitrary source and target universes.

Source: This normal-domain extension is derived here from the Euclidean neighborhood-retract
notion of A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Appendix, p. 527. -/
theorem neighborhoodExtensor (h : IsEuclideanNeighborhoodRetract X) :
    NeighborhoodExtensor.{u, w} X := by
  obtain ⟨n, i, ⟨r⟩⟩ := h; exact r.neighborhoodExtensor

/-- **Every Euclidean neighborhood retract is locally compact.** Compactness of the space
and closedness of its image in the whole coordinate space are not required.

Source: Derived here from the Euclidean neighborhood-retract definition in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Appendix, p. 527. -/
theorem locallyCompactSpace (h : IsEuclideanNeighborhoodRetract X) : LocallyCompactSpace X := by
  obtain ⟨n, i, ⟨r⟩⟩ := h; exact r.locallyCompactSpace

end IsEuclideanNeighborhoodRetract

/-- **An embedded locally compact space has locally closed image in a Hausdorff space.**
If $X$ has a compact neighborhood at each point and embeds in a Hausdorff space $Z$, its
image is an intersection of an open and a closed set in $Z$. This does not imply that the
image itself is closed.

Source: This local-closedness step is derived here to treat noncompact spaces in the
embedding-independence observation of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Appendix, p. 527. -/
theorem IsEmbedding.isLocallyClosed_range_of_weaklyLocallyCompact [WeaklyLocallyCompactSpace X]
    [T2Space Z] {j : X → Z} (hj : IsEmbedding j) : IsLocallyClosed (range j) := by
  apply isLocallyClosed_iff_isLocallyClosedAt.mpr
  rintro _ ⟨x, rfl⟩; obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨U, hU, he⟩ := hj.isInducing.isOpen_iff.mp (isOpen_interior (s := K))
  have hx : j x ∈ U := (show x ∈ j ⁻¹' U by rw [he]; exact mem_interior_iff_mem_nhds.mpr hKx)
  have hsub : U ∩ range j ⊆ j '' K := by
    rintro z ⟨hu, ⟨p, rfl⟩⟩; exact ⟨p, interior_subset (he ▸ (show p ∈ j ⁻¹' U from hu)), rfl⟩
  apply isLocallyClosedAt_iff_exists_inter_closure_subset.mpr
  exact ⟨U, hU.mem_nhds hx, hU.inter_closure.trans ((closure_minimal hsub
    (hK.image hj.continuous).isClosed).trans (image_subset_range ..))⟩

namespace NeighborhoodRetraction

-- Lift a retraction from an open subspace back to the full ambient space.
private def fromOpen {j : C(X, Z)} {W : Set Z} (hw : IsOpen W) (hj : ∀ x, j x ∈ W)
    (r : NeighborhoodRetraction (⟨fun x ↦ ⟨j x, hj x⟩, j.continuous.subtype_mk _⟩ : C(X, W))) :
    NeighborhoodRetraction j := by
  let U := Subtype.val '' r.domain
  have hW (u : U) : u.val ∈ W := by obtain ⟨a, _, e⟩ := u.2; exact e ▸ a.2
  let k : C(U, W) := ⟨fun u ↦ ⟨u.val, hW u⟩, continuous_subtype_val.subtype_mk _⟩
  have hD (u : U) : k u ∈ r.domain := by
    obtain ⟨a, ha, e⟩ := u.2
    exact (show a = k u from Subtype.ext e) ▸ ha
  exact ⟨U, hw.isOpenMap_subtype_val _ r.isOpen_domain,
    fun x ↦ ⟨⟨j x, hj x⟩, r.mem_domain x, rfl⟩,
    r.retract.comp ⟨fun u ↦ ⟨k u, hD u⟩, k.continuous.subtype_mk _⟩, r.retract_apply⟩

end NeighborhoodRetraction

private theorem NeighborhoodExtensor.transfer (ext : NeighborhoodExtensor.{u, w} X)
    [WeaklyLocallyCompactSpace X] [T5Space Z] (j : C(X, Z)) (hj : IsEmbedding j) :
    Nonempty (NeighborhoodRetraction j) := by
  let W := coborder (range j)
  have hopen : IsOpen W := hj.isLocallyClosed_range_of_weaklyLocallyCompact.isOpen_coborder
  have hw (x : X) : j x ∈ W := subset_coborder (mem_range_self x)
  let k : C(X, W) := ⟨fun x ↦ ⟨j x, hw x⟩, j.continuous.subtype_mk _⟩
  have eq : range k = Subtype.val ⁻¹' range j := by
    ext a; constructor
    · rintro ⟨x, rfl⟩; exact mem_range_self x
    · rintro ⟨x, e⟩; exact ⟨x, Subtype.ext e⟩
  have hk : IsClosedEmbedding k := ⟨hj.codRestrict W hw, eq ▸ isClosed_preimage_val_coborder⟩
  obtain ⟨r⟩ := ext.nonempty_retraction_of_closedEmbedding k hk
  exact ⟨NeighborhoodRetraction.fromOpen hopen hw r⟩

namespace IsEuclideanNeighborhoodRetract

/-- **Transferring a Euclidean neighborhood retraction to another embedding.**
If $X$ is a Euclidean neighborhood retract and $j:X\to Z$ is an
embedding in a hereditarily normal Hausdorff space, then an open neighborhood of $j(X)$ in
$Z$ retracts onto that very copy of $X$. In particular this holds for every metrizable
ambient space. Neither compactness of $X$ nor closedness of $j(X)$ is assumed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Appendix, p. 527, for embedding independence in finite Euclidean
spaces when $X$ is compact. The noncompact and hereditary-normal extensions are derived here. -/
theorem neighborhoodRetraction_of_embedding (h : IsEuclideanNeighborhoodRetract X)
    [T5Space Z] (j : C(X, Z)) (hj : IsEmbedding j) : Nonempty (NeighborhoodRetraction j) := by
  have := h.locallyCompactSpace
  exact h.neighborhoodExtensor.transfer j hj

/-- **Independence of the Euclidean embedding for neighborhood retractions.** Fix any
embedding of $X$ into finite-dimensional Euclidean space. This particular image is a retract
of an open neighborhood if and only if $X$ is a Euclidean neighborhood retract for some
embedding, possibly of a different dimension. Compactness is not needed in either direction.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Appendix, p. 527, for the compact case. The result for arbitrary
$X$ and a specified, not necessarily closed, embedding is derived here. -/
theorem iff_nonempty_neighborhoodRetraction {n : ℕ} (j : C(X, Fin n → ℝ)) (hj : IsEmbedding j) :
    IsEuclideanNeighborhoodRetract X ↔ Nonempty (NeighborhoodRetraction j) :=
  ⟨fun h ↦ h.neighborhoodRetraction_of_embedding j hj, fun h ↦ ⟨n, j, h⟩⟩

/-- **An intrinsic test for a Euclidean-embeddable space to be a neighborhood retract.**
Suppose $X$ embeds in a finite-dimensional real coordinate space. Then $X$ is a Euclidean
neighborhood retract exactly when it is locally compact and every map to $X$ from a closed
subset of a normal space in the universe of the reals extends over an open neighborhood.
The given embedding need not be closed.

Source: This extension test is derived here from the Euclidean neighborhood-retract
definition and compact embedding-independence statement in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Appendix, p. 527. -/
theorem iff_locallyCompact_extensor {n : ℕ} (i : C(X, Fin n → ℝ)) (hi : IsEmbedding i) :
    IsEuclideanNeighborhoodRetract X ↔ LocallyCompactSpace X ∧ NeighborhoodExtensor.{u, 0} X := by
  refine ⟨fun h ↦ ⟨h.locallyCompactSpace, h.neighborhoodExtensor⟩, ?_⟩
  rintro ⟨_, he⟩; exact ⟨n, i, he.transfer i hi⟩

end IsEuclideanNeighborhoodRetract

/-- **Weak local contractibility descends along a retraction.** If $X$ is a retract of
$Y$ and $Y$ is locally contractible in the sense of null-homotopic inclusions, the same is
true of $X$. This does not assert that $X$ has a basis of contractible neighborhoods.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, final paragraph of the proof of Theorem A.7, pp. 526–527, for
inheritance by a retract in the weak sense. The maps below express that retract explicitly. -/
theorem locallyContractibleSpace_of_retraction (j : C(X, Y)) (r : C(Y, X)) (hr : LeftInverse r j)
    (hy : LocallyContractibleSpace Y) : LocallyContractibleSpace X := by
  intro x U hx
  let W := r ⁻¹' U
  have hw : W ∈ 𝓝 (j x) := r.continuous.continuousAt.preimage_mem_nhds ((hr x).symm ▸ hx)
  obtain ⟨V, hVW, hV, hnull⟩ := hy (j x) W hw
  let S := j ⁻¹' V
  have hs : S ⊆ U := fun y hy ↦ (hr y) ▸ (show r (j y) ∈ U from hVW hy)
  let k : C(S, V) :=
    ⟨fun y ↦ ⟨j y.val, y.2⟩, (j.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let l : C(W, U) :=
    ⟨fun y ↦ ⟨r y.val, y.2⟩, (r.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨S, hs, j.continuous.continuousAt.preimage_mem_nhds hV, ?_⟩
  have e : l.comp ((ContinuousMap.inclusion hVW).comp k) = ContinuousMap.inclusion hs := by
    ext a; exact hr a.val
  rw [← e]; exact (hnull.comp_left k).comp_right l

/-- **Euclidean neighborhood retracts are weakly locally contractible.** For every point
of $X$ and neighborhood $U$ of that point there is a smaller neighborhood $V$ whose inclusion
into $U$ is null-homotopic. The Euclidean neighborhood retract need not be compact.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Theorem A.7, pp. 525–527, for compact Euclidean subspaces. The
necessity direction without compactness is derived here; the converse is not asserted. -/
theorem IsEuclideanNeighborhoodRetract.locallyContractibleSpace
    (h : IsEuclideanNeighborhoodRetract X) :
    LocallyContractibleSpace X := by
  obtain ⟨n, j, ⟨r⟩⟩ := h
  have : StronglyLocallyContractibleSpace (Fin n → ℝ) := .of_bases (fun _ ↦ Metric.nhds_basis_ball)
    fun _ _ hr ↦ Metric.contractibleSpace_ball hr
  have := r.isOpen_domain.stronglyLocallyContractibleSpace
  exact locallyContractibleSpace_of_retraction r.intoDomain r.retract r.retract_apply
    StronglyLocallyContractibleSpace.locallyContractible

end Topology
