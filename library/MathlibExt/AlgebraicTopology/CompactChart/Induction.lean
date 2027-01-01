/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Compact supports: reduction to one chart and finite unions of convex pieces

The union step in local homology requires the result for the intersection as well as the two
pieces. Consequently a predicate need not pass to arbitrary subsets. The finite induction
below applies the same induction hypothesis to the intersections with the last piece.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  proof of Lemma 3.27, steps (2)–(3), p. 237. Page numbers here are those of that edition.
-/

public section

open Set Topology

namespace AlgebraicTopology.CompactChart

variable {ι X E : Type*} {V : ι → Type*}

private lemma finite_induction (D P : Set X → Prop) (he : P ∅)
    (hinter : ∀ s t, D s → D t → D (s ∩ t)) (hbase : ∀ s, D s → P s)
    (hglue : ∀ s t, P s → P t → P (s ∩ t) → P (s ∪ t))
    (t : Finset ι) (C : ι → Set X) (hC : ∀ i ∈ t, D (C i)) : P (⋃ i ∈ t, C i) := by
  classical
  induction t using Finset.induction_on generalizing C with
  | empty => simpa using he
  | insert i t hi ih =>
    have h₀ := hC i (Finset.mem_insert_self i t)
    have ht (j) (hj : j ∈ t) := hC j (Finset.mem_insert_of_mem hj)
    rw [Finset.set_biUnion_insert]
    apply hglue _ _ (hbase _ h₀) (ih C ht)
    rw [inter_iUnion₂]
    exact ih (fun j => C i ∩ C j) fun j hj => hinter _ _ h₀ (ht j hj)

/-- **Finite compact pieces in prescribed charts.** Let $K$ be compact in an $R_1$
(preregular) space $X$ covered along $K$ by the images of open embeddings $e_i:E_i\to X$.
There are finitely many indices $i$ and compact sets $C_i\subseteq E_i$ whose images have
union exactly $K$. Their interiors relative to $K$ still cover $K$. The charts need only cover
$K$, not all of $X$. Hausdorff spaces, the setting of the source, are a special case.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Lemma 3.27, step (2), p. 237, for Euclidean charts. The choice
within a prescribed chart cover, the relative-interior cover and the $R_1$ setting are derived
here. -/
theorem exists_chart_pieces [∀ i, TopologicalSpace (V i)] [TopologicalSpace X] [R1Space X]
    {K : Set X} (hK : IsCompact K) (e : (i : ι) → V i → X) (he : ∀ i, IsOpenEmbedding (e i))
    (hcov : K ⊆ ⋃ i, range (e i)) :
    ∃ (t : Finset ι) (C : (i : t) → Set (V i)), (∀ i, IsCompact (C i)) ∧
      (⋃ i : t, e i '' C i) = K ∧
      (⋃ i : t, interior (Subtype.val ⁻¹' (e i '' C i) : Set K)) = univ := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i => range (e i))
    (fun i => (he i).isOpen_range) hcov
  let U (i : t) : Set K := Subtype.val ⁻¹' range (e i)
  have hU : ⋃ i, U i = univ := eq_univ_of_forall fun x => by
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (ht x.property)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨V, hV, ho, hcl⟩ := exists_iUnion_eq_closure_subset
    (fun i : t => (he i).isOpen_range.preimage (continuous_subtype_val (p := fun x => x ∈ K)))
    (fun _ => Set.toFinite _) hU
  let B (i : t) : Set X := Subtype.val '' closure (V i)
  have hb (i : t) : IsCompact (B i) := isClosed_closure.isCompact.image continuous_subtype_val
  have hr (i : t) : B i ⊆ range (e i) := image_subset_iff.mpr (hcl i)
  let C (i : t) := e i ⁻¹' B i
  have hC (i : t) : e i '' C i = B i := image_preimage_eq_of_subset (hr i)
  have hi (i : t) : V i ⊆ interior (Subtype.val ⁻¹' (e i '' C i) : Set K) := by
    rw [hC]; apply interior_maximal _ (ho i)
    exact fun y hy => mem_image_of_mem _ (subset_closure hy)
  refine ⟨t, C, fun i => (he i).isEmbedding.isInducing.isCompact_preimage' (hb i) (hr i), ?_, ?_⟩
  · apply Subset.antisymm (iUnion_subset fun i => ?_) (fun x hx => ?_)
    · rw [hC]; exact fun _ ⟨y, _, h⟩ => h ▸ y.property
    · obtain ⟨i, hy⟩ := mem_iUnion.mp (hV.ge (mem_univ (⟨x, hx⟩ : K)))
      have hx' : (⟨x, hx⟩ : K) ∈ Subtype.val ⁻¹' (e i '' C i) := interior_subset (hi i hy)
      exact mem_iUnion.mpr ⟨i, hx'⟩
  · exact eq_univ_of_univ_subset (hV.ge.trans (iUnion_mono hi))

/-- **Compact-set induction from single charts.** Let a compact set $K$ in an $R_1$
(preregular) space $X$ be covered by the images of open embeddings $e_i:E_i\to X$. Suppose a
property holds for the empty set and for every compact subset of $K$ in one chart. Suppose also
that for compact $A,B\subseteq K$ it passes from $A,B,A\cap B$ to $A\cup B$. Then it holds for
$K$. The property need not be hereditary, nor need an intersection of chart images itself be a
chart image. Hausdorff spaces, such as the manifolds of the source, are a special case.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Lemma 3.27, step (2), p. 237, for compact subsets of a manifold
covered by open copies of $\mathbb{R}^n$. The form for a prescribed family of open embeddings
into an $R_1$ space is derived here; the predicate form isolates the induction used there
from its local-homology hypotheses. -/
theorem of_chart_images [∀ i, TopologicalSpace (V i)] [TopologicalSpace X] [R1Space X]
    {K : Set X} (hK : IsCompact K) (e : (i : ι) → V i → X) (he : ∀ i, IsOpenEmbedding (e i))
    (hcov : K ⊆ ⋃ i, range (e i)) (P : Set X → Prop) (h₀ : P ∅)
    (hc : ∀ i (C : Set (V i)), IsCompact C → e i '' C ⊆ K → P (e i '' C))
    (hu : ∀ A B : Set X, IsCompact A → IsCompact B → A ⊆ K → B ⊆ K →
      P A → P B → P (A ∩ B) → P (A ∪ B)) : P K := by
  classical
  obtain ⟨t, C, hC, hK', _⟩ := exists_chart_pieces hK e he hcov
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S (i : t) : Set X := Subtype.val '' closure (Subtype.val ⁻¹' (e i '' C i) : Set K)
  have hS_sub (i : t) : S i ⊆ range (e i) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ((hC i).image (he i).continuous).closure_subset_of_isOpen (he i).isOpen_range
      (image_subset_range _ _) (continuous_subtype_val.closure_preimage_subset _ hy)
  have hS_K (i : t) : S i ⊆ K := fun _ ⟨y, _, h⟩ => h ▸ y.property
  have hS_union : (⋃ i : t, S i) = K := by
    refine Subset.antisymm (iUnion_subset hS_K) fun x hx => ?_
    have hx' := hx
    rw [← hK'] at hx'
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    exact mem_iUnion.mpr ⟨i, ⟨⟨x, hx⟩, subset_closure (show (⟨x, hx⟩ : K) ∈
      Subtype.val ⁻¹' (e i '' C i) from hi), rfl⟩⟩
  have hcomp (s : Set X) (hs : s ⊆ K) (hcl : IsClosed (Subtype.val ⁻¹' s : Set K)) :
      IsCompact s := by
    have h := hcl.isCompact.image continuous_subtype_val
    rwa [image_preimage_eq_of_subset (by rwa [Subtype.range_coe])] at h
  let D (s : Set X) := s ⊆ K ∧ IsClosed (Subtype.val ⁻¹' s : Set K) ∧ ∃ i, s ⊆ range (e i)
  let Q (s : Set X) := IsCompact s ∧ s ⊆ K ∧ P s
  have hd (s : Set X) (hs : D s) : Q s := by
    obtain ⟨hsub, hcl, i, hr⟩ := hs
    have hs := hcomp s hsub hcl
    have h := image_preimage_eq_of_subset hr
    exact ⟨hs, hsub, h ▸ hc i _ ((he i).isEmbedding.isInducing.isCompact_preimage' hs hr)
      (h.symm ▸ hsub)⟩
  have hf := finite_induction D Q ⟨isCompact_empty, empty_subset _, h₀⟩
    (fun s t hs ht => ⟨inter_subset_left.trans hs.1,
      by rw [preimage_inter]; exact hs.2.1.inter ht.2.1,
      hs.2.2.imp fun _ h => inter_subset_left.trans h⟩) hd
    (fun s t hs ht hi => ⟨hs.1.union ht.1, union_subset hs.2.1 ht.2.1,
      hu s t hs.1 ht.1 hs.2.1 ht.2.1 hs.2.2 ht.2.2 hi.2.2⟩)
    (Finset.univ : Finset t) S (fun i _ =>
      ⟨hS_K i, by rw [preimage_image_eq _ Subtype.val_injective]; exact isClosed_closure,
        i.val, hS_sub i⟩)
  simpa only [Finset.mem_univ, iUnion_true, hS_union] using hf.2.2

/-- **Reduction of compact supports to the chosen atlas.** Let $K$ be compact in an $R_1$
(preregular) charted space. Suppose a property holds for the empty set and for the inverse
chart images in $K$ of compact subsets of chart targets. If it passes from compact
$A,B,A\cap B$ in $K$ to $A\cup B$, then it holds for $K$. No countability assumption is needed
and there is no assumption that the property is inherited by compact subsets. Hausdorff
charted spaces, the setting of the source, are a special case.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Lemma 3.27, step (2), p. 237. The version using the chosen atlas
of a charted space and the $R_1$ setting are derived here. -/
theorem of_atlas (E : Type*) [TopologicalSpace E] [TopologicalSpace X] [R1Space X]
    [ChartedSpace E X] {K : Set X} (hK : IsCompact K) (P : Set X → Prop) (h₀ : P ∅)
    (hc : ∀ x : K, ∀ C : Set E, IsCompact C → C ⊆ (chartAt E x.val).target →
      (chartAt E x.val).symm '' C ⊆ K → P ((chartAt E x.val).symm '' C))
    (hu : ∀ A B : Set X, IsCompact A → IsCompact B → A ⊆ K → B ⊆ K →
      P A → P B → P (A ∩ B) → P (A ∪ B)) : P K := by
  let e (x : K) := ((chartAt E x.val).target).domRestrict (chartAt E x.val).symm
  have he (x : K) : IsOpenEmbedding (e x) := (chartAt E x.val).symm.isOpenEmbedding_restrict
  apply of_chart_images hK e he _ P h₀ _ hu
  · intro x hx
    let c := chartAt E x
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, ⟨c x, c.map_source (mem_chart_source E x)⟩,
      c.left_inv (mem_chart_source E x)⟩
  · intro x D hD hd
    have eq : e x '' D = (chartAt E x.val).symm '' (Subtype.val '' D) := by
      rw [image_image]; rfl
    rw [eq] at hd ⊢
    exact hc x _ (hD.image continuous_subtype_val) (fun _ ⟨z, _, hz⟩ => hz ▸ z.property) hd

/-- **Induction on finite unions of compact convex sets in one chart.**
Let $E$ be a Hausdorff additive commutative monoid with scalar multiplication by a semiring
with a partial order, and let $e:E\to X$ be a continuous injection. Let $K$ be the image of a
finite union of compact convex sets. Suppose $P$ holds for images in $K$ of compact convex sets.
For compact $A,B\subseteq K$, assume $P(A)$, $P(B)$ and $P(A\cap B)$ imply $P(A\cup B)$.
Then $P(K)$ holds, even when the union is not convex.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Lemma 3.27, step (3), p. 237, for finite unions in a Euclidean
chart. The form for continuous injections and general convexity scalars is derived here. -/
theorem of_convex_chart_union (𝕜 : Type*) [Semiring 𝕜] [PartialOrder 𝕜]
    [TopologicalSpace E] [T2Space E] [AddCommMonoid E] [SMul 𝕜 E]
    [TopologicalSpace X] (e : E → X) (he : Continuous e) (hinj : Function.Injective e)
    (t : Finset ι) (C : ι → Set E) (hC : ∀ i ∈ t, IsCompact (C i) ∧ Convex 𝕜 (C i))
    (P : Set X → Prop)
    (hb : ∀ D : Set E, IsCompact D → Convex 𝕜 D → D ⊆ ⋃ i ∈ t, C i → P (e '' D))
    (hu : ∀ A B : Set X, IsCompact A → IsCompact B → A ⊆ e '' (⋃ i ∈ t, C i) →
      B ⊆ e '' (⋃ i ∈ t, C i) → P A → P B → P (A ∩ B) → P (A ∪ B)) : P (e '' (⋃ i ∈ t, C i)) := by
  let L := ⋃ i ∈ t, C i
  let D (s : Set E) := IsCompact s ∧ Convex 𝕜 s ∧ s ⊆ L
  let Q (s : Set E) := IsCompact s ∧ s ⊆ L ∧ P (e '' s)
  have hQ : Q (⋃ i ∈ t, C i) := finite_induction D Q
    ⟨isCompact_empty, empty_subset _, hb ∅ isCompact_empty convex_empty (empty_subset _)⟩
    (fun s t hs ht => ⟨hs.1.inter ht.1, hs.2.1.inter ht.2.1, inter_subset_left.trans hs.2.2⟩)
    (fun s hs => ⟨hs.1, hs.2.2, hb s hs.1 hs.2.1 hs.2.2⟩)
    (fun s t hs ht hi => ⟨hs.1.union ht.1, union_subset hs.2.1 ht.2.1, by
      rw [image_union]; apply hu _ _ (hs.1.image he) (ht.1.image he) (image_mono hs.2.1)
        (image_mono ht.2.1) hs.2.2 ht.2.2
      exact image_inter hinj ▸ hi.2.2⟩)
    t C (fun i hi => ⟨(hC i hi).1, (hC i hi).2, subset_iUnion₂_of_subset i hi Subset.rfl⟩)
  exact hQ.2.2

end AlgebraicTopology.CompactChart
