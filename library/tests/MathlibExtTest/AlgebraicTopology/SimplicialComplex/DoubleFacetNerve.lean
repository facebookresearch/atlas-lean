/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialComplex.DoubleFacetNerve
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! # Double facet nerves of a path, a triangle boundary and the empty complex. -/

open AbstractSimplicialComplex Set Finset Function

noncomputable section
namespace DoubleNerveTest

-- The complex consists of the nonempty subsets of the three consecutive edges.
private def edges : Fin 3 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}]

private def path : AbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ ∃ i, s ⊆ edges i}
  isRelLowerSet_faces := by
    rintro s ⟨hn, i, hi⟩; exact ⟨hn, fun _ h hne => ⟨hne, i, h.trans hi⟩⟩
  singleton_mem v := by
    refine ⟨singleton_nonempty _, ?_⟩
    fin_cases v <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

private lemma maximal_edge (i j : Fin 3) (h : edges i ⊆ edges j) : i = j := by
  revert h; fin_cases i <;> fin_cases j <;> decide

private def facet (i : Fin 3) : path.FacetVertex := by
  have hn : (edges i).Nonempty := by fin_cases i <;> decide
  have hf : edges i ∈ path := ⟨hn, i, Finset.Subset.rfl⟩
  refine ⟨_, hf, Or.inr hf, ?_⟩
  rintro t (rfl | ht) hsub
  · exact (Finset.empty_subset _).antisymm hsub
  · obtain ⟨_, j, hj⟩ := ht
    have eq := maximal_edge i j (hsub.trans hj); subst j; exact hj.antisymm hsub

private lemma facet_eq (i : Fin 3) : (facet i).val = edges i := rfl

private lemma facet_cases (F : path.FacetVertex) : ∃ i, F = facet i := by
  obtain ⟨_, i, h⟩ := F.property.1
  exact ⟨i, Subtype.ext (F.property.2.2 (Or.inr (facet i).property.1) h).symm⟩

-- The two interior vertices are forced by belonging to two facets. The endpoints
-- are not possible representatives: each lies in strictly fewer facets than its neighbor.
private lemma range_eq : Set.range path.secondNerveEmbedding = ({1, 2} : Set (Fin 4)) := by
  classical
  obtain ⟨r, left, keep, _⟩ := path.exists_secondNerve_retraction
  let f := path.secondNerveEmbedding
  have mid₁ : f (r 1) = 1 := by
    have h0 := keep 1 (facet 0) (by decide); have h1 := keep 1 (facet 1) (by decide)
    change f (r 1) ∈ edges 0 at h0; change f (r 1) ∈ edges 1 at h1
    generalize f (r 1) = a at h0 h1 ⊢; revert h0 h1; fin_cases a <;> decide
  have mid₂ : f (r 2) = 2 := by
    have h1 := keep 2 (facet 1) (by decide); have h2 := keep 2 (facet 2) (by decide)
    change f (r 2) ∈ edges 1 at h1; change f (r 2) ∈ edges 2 at h2
    generalize f (r 2) = a at h1 h2 ⊢; revert h1 h2; fin_cases a <;> decide
  have antichain (A B : path.facetNerve.FacetVertex)
      (h : ∀ F : path.FacetVertex, f A ∈ F.val → f B ∈ F.val) : f A = f B := by
    apply congrArg f; apply Subtype.ext; symm; apply A.property.2.2 (Or.inr B.property.1)
    intro F hF; exact (path.embedding_mem_facet ..).mp (h F ((path.embedding_mem_facet ..).mpr hF))
  ext v; constructor
  · rintro ⟨A, rfl⟩; change f A ∈ _
    generalize eq : f A = k
    fin_cases k
    · have e := antichain A (r 1) (by
        intro F; obtain ⟨i, rfl⟩ := facet_cases F; rw [eq, mid₁, facet_eq]
        fin_cases i <;> decide)
      rw [eq, mid₁] at e; exact (by decide : (0 : Fin 4) ≠ 1) e |>.elim
    · decide
    · decide
    · have e := antichain A (r 2) (by
        intro F; obtain ⟨i, rfl⟩ := facet_cases F; rw [eq, mid₂, facet_eq]
        fin_cases i <;> decide)
      rw [eq, mid₂] at e; exact (by decide : (3 : Fin 4) ≠ 2) e |>.elim
  · rintro (rfl | h)
    · exact ⟨_, mid₁⟩
    · obtain rfl : v = 2 := h; exact ⟨_, mid₂⟩

-- A single double nerve need not be minimal: here it is a full edge, not a point.
example : path.StrongCollapse univ {1, 2} ∧ path.DominatedIn {1, 2} 1 2 ∧
    ¬ path.DominatedIn univ 1 2 := by
  classical
  refine ⟨range_eq ▸ path.strongCollapse_secondNerve.1, ⟨by decide, by decide, by decide, ?_⟩, ?_⟩
  · intro s _ hs _; refine ⟨_, (facet 1).property.1, ?_, by decide⟩
    intro x hx; have := hs hx; simpa [facet_eq, edges] using this
  · intro h; have := (path.dominatedIn_univ_iff.mp h).2 (facet 0) (by decide)
    exact (by decide : (2 : Fin 4) ∉ edges 0) this

-- The single retraction, not just a zigzag, folds the path endpoints inward and
-- fixes both middle vertices. This is true independently of choices of representatives.
example : ∃ r : Fin 4 → path.facetNerve.FacetVertex, LeftInverse r path.secondNerveEmbedding ∧
    ∀ v, path.secondNerveEmbedding (r v) = ![1, 1, 2, 2] v := by
  classical
  obtain ⟨r, left, keep, _⟩ := path.exists_secondNerve_retraction
  refine ⟨r, left, fun v => ?_⟩
  have hr : path.secondNerveEmbedding (r v) ∈ ({1, 2} : Set (Fin 4)) := range_eq ▸ ⟨r v, rfl⟩
  let i : Fin 3 := if v.val < 2 then 0 else 2
  have hv : v ∈ (facet i).val := by fin_cases v <;> decide
  have hf := keep _ _ hv; rw [facet_eq] at hf
  generalize path.secondNerveEmbedding (r v) = x at hf hr ⊢
  dsimp only [i] at hf; revert hf hr; fin_cases x <;> fin_cases v <;> decide

-- In the discrete three-vertex complex the only facets are singletons. A relabeling of
-- the second nerve can neither join two distinct vertices nor omit one.
example : let D := (⊥ : AbstractSimplicialComplex (Fin 3))
    ∃ e : D.facetNerve.FacetVertex ≃ Fin 3,
      (∀ t, t ∈ D.facetNerve.facetNerve ↔ t.map e.toEmbedding ∈ D) ∧
      ∀ t, t ∈ D.facetNerve.facetNerve ↔ t.card = 1 := by
  intro D
  have minimal (v w : Fin 3) (h : D.DominatedIn univ v w) : False := by
    classical
    obtain ⟨_, _, ne, dom⟩ := D.dominatedIn_iff_insert.mp h
    obtain ⟨a, eq⟩ := dom {v} (D.singleton_mem v) (subset_univ _) (mem_singleton_self v)
    have wmem : w ∈ ({a} : Finset _) := eq ▸ mem_insert_self w {v}
    have vmem : v ∈ ({a} : Finset _) := eq ▸ Finset.mem_insert_of_mem (mem_singleton_self v)
    exact ne ((Finset.mem_singleton.mp vmem).trans (Finset.mem_singleton.mp wmem).symm)
  obtain ⟨e, he⟩ := D.minimal_iff_secondNerve_iso.mp minimal
  refine ⟨e, he, fun t => (he t).trans ?_⟩
  change (∃ a, t.map e.toEmbedding = {a}) ↔ _
  rw [← Finset.card_eq_one, Finset.card_map]

-- A pairwise-intersecting collection need not be a nerve simplex: the three edges of
-- the boundary of a triangle meet in pairs, but all three have empty intersection.
private def triangle : AbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := by
    intro s hs; refine ⟨hs.1, fun t sub hn => ⟨hn, ?_⟩⟩
    rintro rfl; exact hs.2 (Finset.eq_univ_iff_forall.mpr (fun v => sub (Finset.mem_univ v)))
  singleton_mem v := ⟨singleton_nonempty _, by fin_cases v <;> decide⟩

private def side (i : Fin 3) : triangle.FacetVertex := by
  let t := Finset.univ.erase i
  have ht : t ∈ triangle := ⟨by fin_cases i <;> decide, by fin_cases i <;> decide⟩
  refine ⟨t, ht, Or.inr ht, ?_⟩
  rintro s (rfl | hs) sub
  · exact (Finset.empty_subset _).antisymm sub
  · apply Finset.Subset.antisymm _ sub; intro v hv
    by_cases eq : v = i
    · subst v; exfalso; apply hs.2; apply Finset.eq_univ_iff_forall.mpr
      intro j; by_cases h : j = i
      · exact h ▸ hv
      · exact sub (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
    · exact Finset.mem_erase.mpr ⟨eq, Finset.mem_univ _⟩

example : let a := side 0; let b := side 1; let c := side 2
    {a, b} ∈ triangle.facetNerve ∧ {b, c} ∈ triangle.facetNerve ∧ {a, c} ∈ triangle.facetNerve ∧
      {a, b, c} ∉ triangle.facetNerve := by
  classical
  dsimp only
  have pair (a b : Fin 3) (x : Fin 3) (ha : x ∈ (side a).val) (hb : x ∈ (side b).val) :
      {side a, side b} ∈ triangle.facetNerve := triangle.mem_facetNerve.mpr
    ⟨Finset.insert_nonempty .., x, by simpa using And.intro ha hb⟩
  refine ⟨pair _ _ 2 (by decide) (by decide), pair _ _ 0 (by decide) (by decide),
    pair _ _ 1 (by decide) (by decide), ?_⟩
  intro face; obtain ⟨_, x, hx⟩ := triangle.mem_facetNerve.mp face
  have mem : side x ∈ ({side 0, side 1, side 2} : Finset _) := by fin_cases x <;> simp
  exact (Finset.notMem_erase x _) (hx _ mem)

-- There is no spurious facet vertex corresponding to an implicit empty face.
example (K : AbstractSimplicialComplex (Fin 0)) : IsEmpty K.facetNerve.FacetVertex := by
  refine ⟨fun A => ?_⟩; exact Fin.elim0 (K.secondNerveEmbedding A)

end DoubleNerveTest
