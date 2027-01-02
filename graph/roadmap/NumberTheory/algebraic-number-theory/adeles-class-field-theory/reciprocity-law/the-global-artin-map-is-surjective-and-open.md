# The global Artin map is surjective and open

Let $K$ be a number field and $\phi_K \colon \mathbb{I}_K \to \mathrm{Gal}(K^{\mathrm{ab}}/K)$ its [global Artin map](global-artin-map.md). Let $\mathbb{I}_K^1$ be the subgroup of norm-one
idèles, and for an infinite place $v$ let $K_v^{\times,0}$ be the identity component of $K_v^\times$, viewed in $\mathbb{I}_K$. Then:

1. the kernel of $\phi_K$ is closed and contains $K^\times$ and $K_v^{\times,0}$ for every infinite place $v$;
2. $\phi_K$ is surjective, and already its restriction to $\mathbb{I}_K^1$ is;
3. $\phi_K$ is open, and so is the surjective homomorphism $\mathbb{I}_K^1 / K^\times \to \mathrm{Gal}(K^{\mathrm{ab}}/K)$ that it induces.

## Depends on

- [Global Artin map](global-artin-map.md)
- [Norm-one idele class group](../adeles-and-ideles/norm-one-idele-class-group.md)

## Proof depends on

- [Global reciprocity law](global-reciprocity-law.md): the triviality on $K^\times$ and the surjectivity on finite abelian extensions.
- [Compactness of the norm-one idele class group](../adeles-and-ideles/compactness-of-the-norm-one-idele-class-group.md): $\mathbb I_K^1/K^\times$ is a compact Hausdorff group.
- [Adelic norm](../adeles-and-ideles/adelic-norm.md): a multiplicative norm, with value $\|x\|_v^{m_v}$ on an idele supported at an infinite place $v$.
- [A continuous map from a compact space to a Hausdorff space is closed](../../../../Topology/compactness/maps-from-compact-to-hausdorff/closed-map.md): the image of $\mathbb I_K^1/K^\times$ is closed.
- [Surjective homomorphisms onto Baire groups are open](../../../../Topology/topological-groups/open-mapping-theorem-for-topological-groups/surjective-homomorphisms-onto-baire-groups-are-o.md): applied to a compact source and a compact Hausdorff target.
- A compact space is a countable union of compact sets, a continuous image of a compact space is compact, and a compact Hausdorff space is a Baire space (Mathlib, `CompactSpace.sigmaCompact`, `Function.Surjective.compactSpace`, `BaireSpace.of_t2Space_locallyCompactSpace`).
- The Krull topology on the Galois group of an algebraic extension is Hausdorff and totally separated, the subgroup fixing a finite subextension is open, and these subgroups form a basis of neighbourhoods of the identity (Mathlib, `krullTopology_t2`, `krullTopology_isTotallySeparated`, `IntermediateField.fixingSubgroup_isOpen`, `krullTopology_mem_nhds_one_iff`).
- A continuous image of a connected set is connected, and a connected set in a totally disconnected space has at most one point (Mathlib, `IsPreconnected.image`, `IsTotallySeparated.isTotallyDisconnected`, `IsPreconnected.subsingleton`).
- The quotient map of a topological group by a subgroup is open, and a map out of a quotient is continuous when its composite with the quotient map is (Mathlib, `QuotientGroup.isOpenMap_coe`, `Continuous.quotient_lift`).
- [Principal ideles have norm one](../adeles-and-ideles/principal-ideles-le-norm-one-ideles.md): $K^\times\subseteq\mathbb I_K^1$.
- [Topological idele group](../adeles-and-ideles/topological-idele-group.md) and [infinite idele group](../adeles-and-ideles/infinite-idele-group.md): $\mathbb I_K$ carries the product topology of the infinite and finite idele groups, and the infinite part the product topology over the infinite places, so $\iota_v$ is continuous for infinite $v$ (Mathlib, `continuous_pi`, `Continuous.prodMk`).
- The positive ray and the identity component of a topological space are connected, a connected set through a point lies in its component, and the identity component of a topological group is a subgroup (Mathlib, `isConnected_Ioi`, `isConnected_connectedComponent`, `IsConnected.subset_connectedComponent`, `Subgroup.connectedComponentOfOne`).
- Square roots of positive reals are positive and square back (Mathlib, `Real.sqrt_pos`, `Real.sq_sqrt`).
- Translations in a topological group are homeomorphisms, and unions of open sets are open (Mathlib, `Homeomorph.mulLeft`, `Homeomorph.mulRight`, `isOpen_iUnion`).
- [A set is dense iff it meets every nonempty basis element](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md): density of the image.
- The adelic norm is continuous, and a number field has an infinite place (plain text).

## Expansion

- Formalize the surjectivity and openness of the global Artin map.

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>, Remark V.5.7(a) and Summary V.5.10, for the surjectivity, and
  Remark V.4.11, for the argument through a dense and compact image, given there for the ray class groups (not read; unverified).
- A. V. Sutherland, *Number Theory I* (MIT 18.785, Fall 2021), Lecture 28, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf>, Remark 28.5, for the surjectivity (not read; unverified).
  The form given here and its proof are derived here.
