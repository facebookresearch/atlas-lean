/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.UnitInterval

/-!
# Good pairs and collapsing a subspace to a point

A good pair `(X, A)` is a nonempty closed subspace `A` of `X` that is a deformation
retract of some neighbourhood of `A` in `X`. We work with the quotient `X/A` through any
quotient map `q : X → Y` whose fibres are `A` and the singletons of points outside `A`.

The results here are the point-set inputs of the proof that the relative homology of a
good pair is the homology of the quotient pair: the restriction of `q` to a subset that
contains `A` or misses `A` is a quotient map onto its image, `q` maps `X \ A`
homeomorphically onto `Y \ q(A)`, and a deformation retraction of a neighbourhood `V` of
`A` onto `A` descends to a deformation retraction of `q(V)` onto the point `q(A)`.

## Main definitions

* `IsGoodPair`: `(X, A)` is a good pair.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0, p. 2;
  §2.1, p. 114 (good pairs); Proposition 2.22, p. 124. Page numbers here are those of that edition.
-/

@[expose] public section

open Set Topology Filter
open scoped unitInterval

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Good pair.** For a topological space $X$ and a subset $A \subseteq X$, the pair
$(X, A)$ is a good pair when $A$ is nonempty, $A$ is closed in $X$, and there is a
neighbourhood $V$ of $A$ in $X$ such that $A$ is a deformation retract of $V$: there is a
homotopy $F \colon V \times [0, 1] \to V$, where $V$ carries the subspace topology, with
$F(v, 0) = v$ and $F(v, 1) \in A$ for every $v \in V$, and $F(a, t) = a$ for every $a \in A$
and $t \in [0, 1]$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 114 (good pairs) and Chapter 0, p. 2 (deformation retractions). -/
def IsGoodPair (A : Set X) : Prop :=
  A.Nonempty ∧ IsClosed A ∧ ∃ V ∈ 𝓝ˢ A, ∃ F : C(V × I, V),
    (∀ v, F (v, 0) = v) ∧ (∀ v, (F (v, 1) : X) ∈ A) ∧
      ∀ v : V, (v : X) ∈ A → ∀ t, F (v, t) = v

namespace Topology.IsQuotientMap

variable {q : X → Y} {A : Set X}

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- **Saturated sets for a collapse of $A$.** Let $q \colon X \to Y$ identify two points
exactly when they are equal or both lie in $A$. If a set $O \subseteq X$ contains $A$ or is
disjoint from $A$, then $q^{-1}(q(O)) = O$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 2.22, p. 124, for the collapse application. The general
statement here is derived for that application. -/
theorem preimage_image_eq_of_collapse
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) {O : Set X}
    (hO : A ⊆ O ∨ Disjoint O A) : q ⁻¹' (q '' O) = O := by
  refine Subset.antisymm ?_ (subset_preimage_image q O)
  rintro x ⟨o, ho, hox⟩
  rcases (hker o x).1 hox with rfl | ⟨hoA, hxA⟩
  · exact ho
  · exact (hO.resolve_right (not_disjoint_iff.2 ⟨o, ho, hoA⟩)) hxA

/-- **Open saturated sets have open images under a collapse.** Let $q \colon X \to Y$ be a
quotient map identifying two points exactly when they are equal or both lie in $A$. If an
open set $O \subseteq X$ contains $A$ or is disjoint from $A$, then $q(O)$ is open in $Y$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 2.22, p. 124, for the collapse application. The general
statement here is derived for that application. -/
theorem isOpen_image_of_collapse (hq : IsQuotientMap q)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) {O : Set X} (hOo : IsOpen O)
    (hO : A ⊆ O ∨ Disjoint O A) : IsOpen (q '' O) := by
  rw [← hq.isCoinducing.isOpen_preimage, preimage_image_eq_of_collapse hker hO]
  exact hOo

omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma restrict_eq_iff_of_collapse
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A))
    {S : Set X} {T : Set Y} (h : MapsTo q S T) {x y : S} :
    h.restrict q S T x = h.restrict q S T y ↔ x = y ∨ ((x : X) ∈ A ∧ (y : X) ∈ A) := by
  rw [Subtype.ext_iff, h.val_restrict_apply, h.val_restrict_apply, hker, Subtype.ext_iff]

/-- **Restricting a collapse to a saturated set.** Let $q \colon X \to Y$ be a quotient map
identifying two points exactly when they are equal or both lie in a closed set $A$. If a set
$S \subseteq X$ contains $A$ or is disjoint from $A$, and $T = q(S)$, then the restriction
$S \to T$ of $q$, with subspace topologies, is a quotient map.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 2.22, p. 124, for the collapse application. The general
statement here is derived for that application. -/
theorem restrict_of_collapse (hq : IsQuotientMap q)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) (hA : IsClosed A)
    {S : Set X} {T : Set Y} (hS : A ⊆ S ∨ Disjoint S A) (hST : q '' S = T) :
    IsQuotientMap ((Set.mapsTo_iff_image_subset.2 hST.le).restrict q S T) := by
  have hm := Set.mapsTo_iff_image_subset.2 hST.le
  let g := hm.restrict q S T
  have hsurj : Function.Surjective g := hm.restrict_surjective_iff.2 hST.ge
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen fun s => ⟨fun hs => ?_, fun hs =>
    hs.preimage (hq.continuous.restrict hm)⟩, hsurj⟩
  obtain ⟨O, hOo, hOs⟩ := isOpen_induced_iff.1 hs
  have hmem (x : S) : (x : X) ∈ O ↔ g x ∈ s := Set.ext_iff.mp hOs x
  -- Choose a saturated open set with the same trace on `S` as `O`.
  obtain ⟨U, hU, hUA, hUs⟩ : ∃ U : Set X, IsOpen U ∧ (A ⊆ U ∨ Disjoint U A) ∧
      (Subtype.val : S → X) ⁻¹' U = g ⁻¹' s := by
    by_cases h : ∃ x : S, (x : X) ∈ A ∧ g x ∈ s
    · obtain ⟨x, hxA, hxs⟩ := h
      have hAS := hS.resolve_right (not_disjoint_iff.2 ⟨x, x.2, hxA⟩)
      refine ⟨O, hOo, .inl ?_, hOs⟩
      intro a ha
      have he : g ⟨a, hAS ha⟩ = g x := (restrict_eq_iff_of_collapse hker hm).2 (.inr ⟨ha, hxA⟩)
      exact (hmem ⟨a, hAS ha⟩).2 (he.symm ▸ hxs)
    · refine ⟨O \ A, hOo.sdiff hA, .inr disjoint_sdiff_left, Set.ext fun x => ?_⟩
      exact ⟨fun hx => (hmem x).1 hx.1, fun hx => ⟨(hmem x).2 hx, fun ha => h ⟨x, ha, hx⟩⟩⟩
  refine isOpen_induced_iff.2 ⟨q '' U, hq.isOpen_image_of_collapse hker hU hUA, ?_⟩
  apply hsurj.preimage_injective
  change (Subtype.val : S → X) ⁻¹' (q ⁻¹' (q '' U)) = g ⁻¹' s
  rw [preimage_image_eq_of_collapse hker hUA, hUs]

/-- **A collapse is a homeomorphism away from the collapsed set.** Let $q \colon X \to Y$ be
a quotient map identifying two points exactly when they are equal or both lie in a closed
set $A$. If $S \subseteq X$ is disjoint from $A$ and $T = q(S)$, then the restriction
$S \to T$ of $q$, with subspace topologies, is a homeomorphism.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 2.22, p. 124, for the collapse application. The general
statement here is derived for that application. -/
theorem isHomeomorph_restrict_of_collapse (hq : IsQuotientMap q)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) (hA : IsClosed A)
    {S : Set X} {T : Set Y} (hS : Disjoint S A) (hST : q '' S = T) :
    IsHomeomorph ((Set.mapsTo_iff_image_subset.2 hST.le).restrict q S T) := by
  refine isHomeomorph_iff_isQuotientMap_injective.2
    ⟨restrict_of_collapse hq hker hA (Or.inr hS) hST, ?_⟩
  intro x y hxy
  have h := (restrict_eq_iff_of_collapse hker (mapsTo_iff_image_subset.2 hST.le)).1 hxy
  exact h.resolve_right fun hx => disjoint_left.1 hS x.2 hx.1

/-- **A homotopy fixing the collapsed subspace descends to the quotient.** Let $q:X\to Y$ be a
quotient map identifying $x,x'$ precisely when $x=x'$ or both belong to a closed subset $A$.
Let $A\subseteq V\subseteq X$ and let $F:V\times[0,1]\to V$ be continuous with $F(a,t)=a$ for
all $a\in A$ and $t\in[0,1]$. Then there is a continuous $G:q(V)\times[0,1]\to q(V)$ satisfying
$G(q(v),t)=q(F(v,t))$ for every $v\in V$ and $t\in[0,1]$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 2.22, p. 124, for the collapse application. The general
statement here is derived for that application. -/
theorem exists_homotopy_descend_of_collapse (hq : IsQuotientMap q)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) (hA : IsClosed A)
    {V : Set X} (hAV : A ⊆ V) (F : C(V × I, V))
    (hFA : ∀ v : V, (v : X) ∈ A → ∀ t, F (v, t) = v) :
    ∃ G : C((q '' V) × I, q '' V),
      ∀ (v : V) (t : I), (G (⟨q v, Set.mem_image_of_mem q v.2⟩, t) : Y) = q (F (v, t)) := by
  let g := (mapsTo_image q V).restrict q V (q '' V)
  have hgq : IsQuotientMap g := restrict_of_collapse hq hker hA (Or.inl hAV) rfl
  obtain ⟨sec, hsec⟩ := hgq.surjective.hasRightInverse
  let G : (q '' V) × I → q '' V := fun p => g (F (sec p.1, p.2))
  have hGg (v : V) (t : I) : G (g v, t) = g (F (v, t)) := by
    have he := hsec (g v)
    change g (F (sec (g v), t)) = g (F (v, t))
    rcases (restrict_eq_iff_of_collapse hker (mapsTo_image q V)).1 he with h | ⟨hs, hv⟩
    · rw [h]
    · rw [hFA _ hs t, hFA v hv t]
      exact he
  refine ⟨⟨G, hgq.continuous_lift_prod_left ?_⟩, fun v t => congrArg Subtype.val (hGg v t)⟩
  simp_rw [hGg]
  exact hgq.continuous.comp F.continuous

end Topology.IsQuotientMap
