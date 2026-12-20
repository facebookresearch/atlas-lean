/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits

/-!
# The hierarchy-preserving order on rooted phylogenetic trees

A rooted phylogenetic tree on a finite set $X$ of leaves is represented by its hierarchy, the
family of its clusters (`Cslib.Bioinformatics.Phylogenetics.Splits.IsHierarchy`): it contains $X$
and every singleton $\{x\}$ with $x \in X$, and any two of its members are nested or disjoint.
Hendriksen and Francis call a map $\delta$ from the clusters of a tree $T$ to the clusters of a
tree $T'$ hierarchy-preserving when it fixes every singleton, contains each cluster in its image,
$A \subseteq \delta(A)$, and keeps strict inclusions strict, and they set $T \le_{\rm HP} T'$ when
such a map exists. This module defines that relation and proves the first properties the source
gives: whenever a hierarchy-preserving map exists there is a unique maximal one (the source's
Theorem 2.5), here in the form, derived here, of a greatest map; the relation is a partial order;
it contains the refinement order; and the star tree lies below every tree.

## Main definitions

* `HierarchyPreservingLE H H'`: some hierarchy-preserving map goes from `H` to `H'`.

## Main results

* `HierarchyPreservingLE.exists_greatest`: if a hierarchy-preserving map exists between two
  hierarchies, one of them has pointwise largest images (the source states that a unique maximal
  one exists; this form is derived here).
* `isPartialOrder_hierarchyPreservingLE`: the relation is a partial order on finite families of
  finite sets, hence on rooted phylogenetic trees.
* `hierarchyPreservingLE_of_subset`: a family is below every family containing it, so a tree is
  below each of its refinements.
* `hierarchyPreservingLE_star`: the star tree on $X$, whose only clusters are $X$ and the
  singletons, is a rooted phylogenetic tree on $X$ below every rooted phylogenetic tree on $X$.

## Implementation notes

A map from the clusters of `H` to the clusters of `H'` is a function `Finset α → Finset α`
sending the members of `H` into `H'`; its values on other sets play no role. The relation is
defined for all finite families of finite sets; the source compares only hierarchies on a common
leaf set. Reflexivity, transitivity, antisymmetry and the comparison with refinement hold for all
families, so they are stated without hierarchy hypotheses.

## References

* [M. Hendriksen and A. Francis, *A partial order and cluster-similarity metric on rooted
  phylogenetic trees* (arXiv:1906.02411v2, Section 2)][hendriksen2019partial]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.HierarchyPreservingOrder

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy isHierarchy_completion)

variable {α : Type*}

/-- **Hierarchy-preserving order.** Let $H$ and $H'$ be finite families of finite sets of leaves;
when they are hierarchies on a common finite leaf set, they are the cluster families $H(T)$ and
$H(T')$ of two rooted phylogenetic trees $T$ and $T'$. A *hierarchy-preserving map* from $H$ to
$H'$ is a map $\delta$ sending each member of $H$ to a member of $H'$ such that
$\delta(\{x\}) = \{x\}$ for every singleton $\{x\} \in H$, $A \subseteq \delta(A)$ for every
$A \in H$ (it is enveloping), and $A \subsetneq B$ implies $\delta(A) \subsetneq \delta(B)$ for
all $A, B \in H$ (it is subset-preserving). The relation holds for $H$ and $H'$ when a
hierarchy-preserving map from $H$ to $H'$ exists; for the cluster families of trees $T$ and $T'$,
it is $T \le_{\rm HP} T'$. The map is a function on all finite sets of leaves, of which only the
values on the members of $H$ matter, and the definition asks neither family to be a hierarchy.

Source: [M. Hendriksen and A. Francis, *A partial order and cluster-similarity metric on rooted
phylogenetic trees* (arXiv:1906.02411v2, Definition 2.3, p. 3, and the definition of
$\le_{\rm HP}$, p. 5, stated there for the hierarchies of two rooted phylogenetic trees on a common
leaf set; the form for arbitrary finite families is introduced here)][hendriksen2019partial]. -/
def HierarchyPreservingLE (H H' : Finset (Finset α)) : Prop :=
  ∃ δ : Finset α → Finset α, (∀ A ∈ H, δ A ∈ H') ∧ (∀ x, {x} ∈ H → δ {x} = {x}) ∧
    (∀ A ∈ H, A ⊆ δ A) ∧ ∀ A ∈ H, ∀ B ∈ H, A ⊂ B → δ A ⊂ δ B

/-- The four conditions on a hierarchy-preserving map from `H` to `H'`. -/
private def IsHPMap (H H' : Finset (Finset α)) (δ : Finset α → Finset α) : Prop :=
  (∀ A ∈ H, δ A ∈ H') ∧ (∀ x, {x} ∈ H → δ {x} = {x}) ∧ (∀ A ∈ H, A ⊆ δ A) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ⊂ B → δ A ⊂ δ B

/-- **Refinement implies the hierarchy-preserving order.** Let $H$ and $H'$ be finite families of
finite sets of leaves. If every member of $H$ is a member of $H'$, then a hierarchy-preserving map
from $H$ to $H'$ exists (`HierarchyPreservingLE`), that is, a map that sends each member of $H$ to
a member of $H'$, fixes the singletons of $H$, contains each member of $H$ in its image and keeps
strict inclusions strict: the identity is one. For the hierarchies of rooted phylogenetic
trees $T$ and $T'$ on a common leaf set: if $T'$ is a refinement of $T$, then
$T \le_{\rm HP} T'$. Neither family needs to be a hierarchy. The source states this for rooted
phylogenetic trees on a common leaf set; the form for arbitrary finite families is derived here.

Source: [M. Hendriksen and A. Francis, *A partial order and cluster-similarity metric on rooted
phylogenetic trees* (arXiv:1906.02411v2, Definition 2.13 and Proposition 2.14, p.
8)][hendriksen2019partial]. -/
theorem hierarchyPreservingLE_of_subset {H H' : Finset (Finset α)} (h : H ⊆ H') :
    HierarchyPreservingLE H H' :=
  ⟨id, fun _ hA => h hA, fun _ _ => rfl, fun _ _ => subset_rfl, fun _ _ _ _ hAB => hAB⟩

/-- A self-map of a finite family that contains each member in its image and keeps strict
inclusions strict fixes every member: a member it moves, of largest size, would be moved to a
larger member that it moves too. -/
private theorem eq_self_of_ssubset_map {H : Finset (Finset α)} {φ : Finset α → Finset α}
    (hmaps : ∀ A ∈ H, φ A ∈ H) (henv : ∀ A ∈ H, A ⊆ φ A)
    (hmono : ∀ A ∈ H, ∀ B ∈ H, A ⊂ B → φ A ⊂ φ B) : ∀ A ∈ H, φ A = A := by
  classical
  intro A₀ hA₀
  by_contra hne₀
  obtain ⟨A, hA, hmax⟩ := (H.filter fun A => φ A ≠ A).exists_max_image Finset.card
    ⟨A₀, Finset.mem_filter.mpr ⟨hA₀, hne₀⟩⟩
  rw [Finset.mem_filter] at hA
  have hlt : A ⊂ φ A := (henv A hA.1).ssubset_of_ne (Ne.symm hA.2)
  have hlt' : φ A ⊂ φ (φ A) := hmono A hA.1 (φ A) (hmaps A hA.1) hlt
  have hle := hmax (φ A) (Finset.mem_filter.mpr ⟨hmaps A hA.1, hlt'.ne'⟩)
  exact (Finset.card_lt_card hlt).not_ge hle

/-- Maps in both directions make every member of the first family a member of the second: their
composite fixes the first family, so the first map does too. -/
private theorem subset_of_hierarchyPreservingLE {H H' : Finset (Finset α)}
    (h : HierarchyPreservingLE H H') (h' : HierarchyPreservingLE H' H) : H ⊆ H' := by
  obtain ⟨δ, hδ, -, hδe, hδm⟩ := h
  obtain ⟨ε, hε, -, hεe, hεm⟩ := h'
  have hfix := eq_self_of_ssubset_map (φ := fun A => ε (δ A)) (fun A hA => hε _ (hδ A hA))
    (fun A hA => (hδe A hA).trans (hεe _ (hδ A hA)))
    (fun A hA B hB hAB => hεm _ (hδ A hA) _ (hδ B hB) (hδm A hA B hB hAB))
  intro A hA
  have hδA : δ A = A := ((hεe _ (hδ A hA)).trans (hfix A hA).subset).antisymm (hδe A hA)
  simpa [hδA] using hδ A hA

/-- **The hierarchy-preserving order is a partial order.** The relation $\le_{\rm HP}$
(`HierarchyPreservingLE`), which holds for $H$ and $H'$ when some map sends each member of $H$ to a
member of $H'$, fixes the singletons of $H$, contains each member of $H$ in its image and keeps
strict inclusions strict, is reflexive, transitive and antisymmetric on the finite families of
finite sets of leaves; in particular it is a partial order on the hierarchies on a finite set $X$
of leaves, that is, on the rooted phylogenetic trees on $X$. The source states the partial order
on rooted phylogenetic trees; that it holds on all finite families is derived here.

Source: [M. Hendriksen and A. Francis, *A partial order and cluster-similarity metric on rooted
phylogenetic trees* (arXiv:1906.02411v2, Theorem 2.7, p. 5)][hendriksen2019partial]. -/
theorem isPartialOrder_hierarchyPreservingLE :
    IsPartialOrder (Finset (Finset α)) HierarchyPreservingLE where
  refl _ := hierarchyPreservingLE_of_subset subset_rfl
  trans _ _ _ := by
    rintro ⟨δ, hδ, hδs, hδe, hδm⟩ ⟨ε, hε, hεs, hεe, hεm⟩
    refine ⟨fun A => ε (δ A), fun A hA => hε _ (hδ A hA), fun x hx => ?_,
      fun A hA => (hδe A hA).trans (hεe _ (hδ A hA)),
      fun A hA B hB hAB => hεm _ (hδ A hA) _ (hδ B hB) (hδm A hA B hB hAB)⟩
    have hx' := hδs x hx
    simp only [hx']
    exact hεs x (hx' ▸ hδ _ hx)
  antisymm _ _ h h' :=
    (subset_of_hierarchyPreservingLE h h').antisymm (subset_of_hierarchyPreservingLE h' h)

/-- Two members of a hierarchy that contain a common member of another hierarchy on the same
leaf set are nested. -/
private theorem nested_of_subset {X : Finset α} {H H' : Finset (Finset α)}
    (hH : IsHierarchy X H) (hH' : IsHierarchy X H') {A C C' : Finset α} (hA : A ∈ H)
    (hC : C ∈ H') (hC' : C' ∈ H') (hAC : A ⊆ C) (hAC' : A ⊆ C') : C ⊆ C' ∨ C' ⊆ C := by
  obtain ⟨a, ha⟩ := (hH.2.1 A hA).1
  rcases hH'.2.2.2 C hC C' hC' with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (hAC' ha) (Finset.disjoint_left.mp h (hAC ha))

/-- Of two such nested members, the one with at most as many elements is contained in the
other. -/
private theorem subset_of_card_le {X : Finset α} {H H' : Finset (Finset α)}
    (hH : IsHierarchy X H) (hH' : IsHierarchy X H') {A C C' : Finset α} (hA : A ∈ H)
    (hC : C ∈ H') (hC' : C' ∈ H') (hAC : A ⊆ C) (hAC' : A ⊆ C') (hcard : C.card ≤ C'.card) :
    C ⊆ C' := by
  rcases nested_of_subset hH hH' hA hC hC' hAC hAC' with h | h
  · exact h
  · rw [Finset.eq_of_subset_of_card_le h hcard]

/-- The pointwise larger of two hierarchy-preserving maps between hierarchies is
hierarchy-preserving, and its image of each member of `H` contains the images under both
maps. -/
private theorem isHPMap_max [DecidableEq α] {X : Finset α} {H H' : Finset (Finset α)}
    (hH : IsHierarchy X H) (hH' : IsHierarchy X H') {δ₁ δ₂ : Finset α → Finset α}
    (h₁ : IsHPMap H H' δ₁) (h₂ : IsHPMap H H' δ₂) :
    IsHPMap H H' (fun E => if δ₁ E ⊆ δ₂ E then δ₂ E else δ₁ E) ∧
      ∀ A ∈ H, δ₁ A ⊆ (if δ₁ A ⊆ δ₂ A then δ₂ A else δ₁ A) ∧
        δ₂ A ⊆ (if δ₁ A ⊆ δ₂ A then δ₂ A else δ₁ A) := by
  obtain ⟨hm₁, hs₁, he₁, hp₁⟩ := h₁
  obtain ⟨hm₂, hs₂, he₂, hp₂⟩ := h₂
  have hub : ∀ A ∈ H, δ₁ A ⊆ (if δ₁ A ⊆ δ₂ A then δ₂ A else δ₁ A) ∧
      δ₂ A ⊆ (if δ₁ A ⊆ δ₂ A then δ₂ A else δ₁ A) := by
    intro A hA
    split_ifs with h
    · exact ⟨h, subset_rfl⟩
    · exact ⟨subset_rfl, (nested_of_subset hH hH' hA (hm₁ A hA) (hm₂ A hA) (he₁ A hA)
        (he₂ A hA)).resolve_left h⟩
  refine ⟨⟨fun A hA => ?_, fun x hx => ?_, fun A hA => (he₁ A hA).trans (hub A hA).1,
    fun A hA B hB hAB => ?_⟩, hub⟩
  · dsimp only
    split_ifs
    exacts [hm₂ A hA, hm₁ A hA]
  · simp [hs₁ x hx, hs₂ x hx]
  · dsimp only
    by_cases h : δ₁ A ⊆ δ₂ A
    · rw [ite_eq_left h]
      exact (hp₂ A hA B hB hAB).trans_subset (hub B hB).2
    · rw [ite_eq_right h]
      exact (hp₁ A hA B hB hAB).trans_subset (hub B hB).1

/-- **Maximal hierarchy-preserving map.** Let $H$ and $H'$ be hierarchies on a finite set $X$ of
leaves, the cluster families of rooted phylogenetic trees $T$ and $T'$ on $X$. If a
hierarchy-preserving map from $H$ to $H'$ exists, that is, $T \le_{\rm HP} T'$
(`HierarchyPreservingLE`), then some hierarchy-preserving map $\delta$ from $H$ to $H'$ has
pointwise largest images: every hierarchy-preserving map $\varphi$ from $H$ to $H'$ satisfies
$\varphi(A) \subseteq \delta(A)$ for every $A \in H$. A hierarchy-preserving map sends each member
of $H$ to a member of $H'$, fixes every singleton of $H$, satisfies $A \subseteq \delta(A)$ for
$A \in H$, and satisfies $\delta(A) \subsetneq \delta(B)$ for $A, B \in H$ with
$A \subsetneq B$. The source states that there is a unique maximal hierarchy-preserving map,
where $\delta$ is maximal when no other hierarchy-preserving map $\varphi$ satisfies
$\delta(A) \subseteq \varphi(A)$ for every $A \in H$; the form with pointwise largest images is
derived here.

Source: [M. Hendriksen and A. Francis, *A partial order and cluster-similarity metric on rooted
phylogenetic trees* (arXiv:1906.02411v2, the maximal maps, p. 3, and Theorem 2.5, p.
4)][hendriksen2019partial]. -/
theorem HierarchyPreservingLE.exists_greatest {X : Finset α} {H H' : Finset (Finset α)}
    (hH : IsHierarchy X H) (hH' : IsHierarchy X H') (h : HierarchyPreservingLE H H') :
    ∃ δ : Finset α → Finset α, ((∀ A ∈ H, δ A ∈ H') ∧ (∀ x, {x} ∈ H → δ {x} = {x}) ∧
      (∀ A ∈ H, A ⊆ δ A) ∧ ∀ A ∈ H, ∀ B ∈ H, A ⊂ B → δ A ⊂ δ B) ∧
      ∀ φ : Finset α → Finset α, (∀ A ∈ H, φ A ∈ H') → (∀ x, {x} ∈ H → φ {x} = {x}) →
        (∀ A ∈ H, A ⊆ φ A) → (∀ A ∈ H, ∀ B ∈ H, A ⊂ B → φ A ⊂ φ B) →
          ∀ A ∈ H, φ A ⊆ δ A := by
  classical
  obtain ⟨δ₀, hδ₀⟩ := h
  -- `M A`: the images of `A` under the hierarchy-preserving maps.
  set M : Finset α → Finset (Finset α) := fun A =>
    H'.filter fun C => ∃ δ, IsHPMap H H' δ ∧ δ A = C with hMdef
  have hmemM : ∀ {A C}, C ∈ M A ↔ C ∈ H' ∧ ∃ δ, IsHPMap H H' δ ∧ δ A = C := fun {A C} => by
    simp only [hMdef, Finset.mem_filter]
  have hchoice : ∀ A, ∃ C, A ∈ H → C ∈ M A ∧ ∀ C' ∈ M A, C'.card ≤ C.card := by
    intro A
    by_cases hA : A ∈ H
    · obtain ⟨C, hC, hmax⟩ := (M A).exists_max_image Finset.card
        ⟨δ₀ A, hmemM.mpr ⟨hδ₀.1 A hA, δ₀, hδ₀, rfl⟩⟩
      exact ⟨C, fun _ => ⟨hC, hmax⟩⟩
    · exact ⟨A, fun h => absurd h hA⟩
  choose δ hδ using hchoice
  -- Each value of `δ` on `H` is the image of its argument under some hierarchy-preserving map.
  have hwit : ∀ A ∈ H, ∃ δ', IsHPMap H H' δ' ∧ δ' A = δ A := fun A hA =>
    (hmemM.mp (hδ A hA).1).2
  have hmemH' : ∀ A ∈ H, δ A ∈ H' := fun A hA => (hmemM.mp (hδ A hA).1).1
  have henv : ∀ A ∈ H, A ⊆ δ A := fun A hA => by
    obtain ⟨δ', hδ', hA'⟩ := hwit A hA
    exact hA' ▸ hδ'.2.2.1 A hA
  -- `δ` contains the image of each member under every hierarchy-preserving map.
  have hgreat : ∀ φ, IsHPMap H H' φ → ∀ A ∈ H, φ A ⊆ δ A := fun φ hφ A hA =>
    subset_of_card_le hH hH' hA (hφ.1 A hA) (hmemH' A hA) (hφ.2.2.1 A hA) (henv A hA)
      ((hδ A hA).2 _ (hmemM.mpr ⟨hφ.1 A hA, φ, hφ, rfl⟩))
  -- A hierarchy-preserving map whose image of `A ∈ H` contains `δ A` agrees with `δ` there.
  have hagree : ∀ φ, IsHPMap H H' φ → ∀ A ∈ H, δ A ⊆ φ A → φ A = δ A := fun φ hφ A hA hsub =>
    (hgreat φ hφ A hA).antisymm hsub
  refine ⟨δ, ⟨hmemH', fun x hx => ?_, henv, fun A hA B hB hAB => ?_⟩, fun φ h₁ h₂ h₃ h₄ =>
    hgreat φ ⟨h₁, h₂, h₃, h₄⟩⟩
  · obtain ⟨δ', hδ', hx'⟩ := hwit {x} hx
    rw [← hx', hδ'.2.1 x hx]
  · obtain ⟨δ₁, hδ₁, h₁⟩ := hwit A hA
    obtain ⟨δ₂, hδ₂, h₂⟩ := hwit B hB
    obtain ⟨hmax, hub⟩ := isHPMap_max hH hH' hδ₁ hδ₂
    have hA' := hagree _ hmax A hA (h₁ ▸ (hub A hA).1)
    have hB' := hagree _ hmax B hB (h₂ ▸ (hub B hB).2)
    have := hmax.2.2.2 A hA B hB hAB
    simp only at hA' hB' this
    rwa [hA', hB'] at this

/-- **The star tree is the least rooted phylogenetic tree.** Let $X$ be a nonempty finite set of
leaves. The star tree on $X$, whose clusters are $X$ and the singletons $\{x\}$ with $x \in X$, is
a rooted phylogenetic tree on $X$: its cluster family is a hierarchy on $X$. The star tree $S$
lies below every rooted phylogenetic tree $T$ on $X$, that is, $S \le_{\rm HP} T$
(`HierarchyPreservingLE`) for the hierarchy of every such $T$: some map sends each cluster of $S$
to a cluster of $T$, fixes the singletons, contains each cluster in its image and keeps strict
inclusions strict, namely the identity, since every cluster of $S$ is a cluster of $T$.

Source: [M. Hendriksen and A. Francis, *A partial order and cluster-similarity metric on rooted
phylogenetic trees* (arXiv:1906.02411v2, the remark before Proposition 2.12, p. 7, and the
remark after Definition 2.13, p. 8)][hendriksen2019partial]. -/
theorem hierarchyPreservingLE_star [DecidableEq α] {X : Finset α} (hX : X.Nonempty) :
    IsHierarchy X (insert X (X.image ({·}))) ∧
      ∀ H : Finset (Finset α), IsHierarchy X H →
        HierarchyPreservingLE (insert X (X.image ({·}))) H := by
  refine ⟨by simpa using isHierarchy_completion hX (F := ∅) (by simp) (by simp),
    fun H hH => hierarchyPreservingLE_of_subset fun C hC => ?_⟩
  rcases Finset.mem_insert.mp hC with rfl | hC
  · exact hH.1
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
    exact hH.2.2.1 x hx

end Domains.Biology.Phylogenetics.HierarchyPreservingOrder
