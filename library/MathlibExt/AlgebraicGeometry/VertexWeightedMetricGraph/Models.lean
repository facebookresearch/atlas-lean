/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Suppression
public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Valence

/-!
# Realizing every finite model

Every finite nonempty subset of a presented metric graph that contains all non-bivalent
points is the exact vertex set of a presentation on the same metric space.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.CorePresentation

variable {G : WeightedMultigraph} {X : Type} [MetricSpace X]

private theorem refine_set (R : CorePresentation G X) (S : Set X) (h : S.Finite) :
    ∃ (H : WeightedMultigraph) (Q : CorePresentation H X), Q.vertices = S ∪ R.vertices := by
  induction S, h using Set.Finite.induction_on with
  | empty => exact ⟨G, R, (Set.empty_union _).symm⟩
  | @insert x S _ _ ih =>
    obtain ⟨H, Q, he⟩ := ih
    obtain ⟨K, P, hP⟩ := Q.insert_point x
    exact ⟨K, P, by rw [hP, he, Set.insert_union]⟩

private theorem reduce_to (S : Set X) (hS : IsModel X S) (n : ℕ) :
    ∀ {H : WeightedMultigraph} (Q : CorePresentation H X), Q.vertices.ncard = n →
      S ⊆ Q.vertices → ∃ (K : WeightedMultigraph) (P : CorePresentation K X), P.vertices = S := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H Q hn hsub
    by_cases h : Q.vertices ⊆ S
    · exact ⟨H, Q, Set.Subset.antisymm h hsub⟩
    obtain ⟨w, ⟨v, rfl⟩, hv⟩ := Set.not_subset.mp h
    obtain ⟨z, hz⟩ := hS.2.1
    obtain ⟨u, hu⟩ := hsub hz
    have hne : u ≠ v := fun he => hv (he ▸ hu ▸ hz)
    have hc := (Q.valence_at_vertex v).unique (hS.2.2 _ hv)
    obtain ⟨K, P, hP⟩ := Q.suppress_vertex v u hne hc
    have hw : Q.mark v ∈ Q.vertices := ⟨v, rfl⟩
    have hlt : P.vertices.ncard < n := by
      have card := Set.ncard_sdiff_singleton_add_one hw Q.isModel_vertices.1
      rw [← hP, hn] at card
      omega
    apply ih _ hlt P rfl
    rw [hP]
    intro x hx
    refine ⟨hsub hx, fun h => ?_⟩
    have not_mark : Q.mark v ∉ S := hv
    exact not_mark ((Set.mem_singleton_iff.mp h) ▸ hx)

/-- **Existence of a presentation with prescribed model.** Every finite nonempty subset
containing all non-bivalent points is exactly the vertex set of an interval presentation
on the original metric space. -/
public theorem presents_model (R : CorePresentation G X) (S : Set X) (hS : IsModel X S) :
    ∃ (H : WeightedMultigraph) (P : CorePresentation H X), P.vertices = S := by
  obtain ⟨H, Q, he⟩ := refine_set R S hS.1
  exact reduce_to S hS _ Q rfl (he.symm ▸ Set.subset_union_left)

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.CorePresentation
