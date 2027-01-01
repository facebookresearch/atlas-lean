/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Identification
public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Vertex
public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Interior
import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Euler
import Mathlib.Data.Fintype.BigOperators

/-!
# Independence of the Euler count

Two finite interval presentations of the same metric space have the same first Betti
number. In either presentation the intrinsic valence is the incidence count at a vertex
and two elsewhere.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.CorePresentation

variable {G : WeightedMultigraph} {X : Type} [MetricSpace X] (R : CorePresentation G X)

/-- **Valence at a presented vertex.** A vertex in any presentation has as many branches
as it has incident ends in that presentation. -/
public theorem valence_at_vertex (v : Fin G.vertexCount) :
    HasValence X (R.quotient (.inl v)) (Nat.card (HalfEdge G v)) := by
  exact R.realizationIso_incl (.inl v) ▸ (Realization.vertex_valence v).map R.realizationIso

/-- **Existence of finite valence.** Every point of a presented metric graph has a finite
intrinsic valence. -/
public theorem has_valence (R : CorePresentation G X) (x : X) : ∃ d, HasValence X x d := by
  obtain ⟨z, rfl⟩ := R.realizationIso.surjective x
  rcases Realization.cases_point z with ⟨v, rfl⟩ | ⟨e, t, ht, ht', rfl⟩
  · exact ⟨_, (Realization.vertex_valence v).map _⟩
  · exact ⟨_, (Realization.interior_valence e t ht ht').map _⟩

/-- **Presentation vertices form a model.** The vertex set is finite, is nonempty, and
its complement consists entirely of points of valence two. -/
public theorem isModel_vertices : IsModel X R.vertices := by
  refine ⟨Set.finite_range _, ⟨_, ⟨⟨0, G.nonempty⟩, rfl⟩⟩, ?_⟩
  intro x hx
  obtain ⟨z, rfl⟩ := R.realizationIso.surjective x
  rcases Realization.cases_point z with ⟨v, rfl⟩ | ⟨e, t, ht, ht', rfl⟩
  · exact (hx ⟨v, (R.realizationIso_incl _).symm⟩).elim
  · exact (Realization.interior_valence e t ht ht').map _

private noncomputable def vertexEmbedding (R : CorePresentation G X) : Fin G.vertexCount ↪ X :=
  (⟨_, Realization.vertex_injective G⟩ : _ ↪ _).trans R.realizationIso.toEquiv.toEmbedding

private theorem sum_degree (G : WeightedMultigraph) :
    ∑ v, (Nat.card (HalfEdge G v) : ℤ) = 2 * G.edgeCount := by
  have count (g : Fin G.edgeCount → Fin G.vertexCount) :
      ∑ v, Fintype.card {e // g e = v} = G.edgeCount := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv g)
  have h : ∑ v, Nat.card (HalfEdge G v) = G.edgeCount + G.edgeCount := by
    simp only [HalfEdge, Nat.card_eq_fintype_card, Fintype.card_sum, Finset.sum_add_distrib, count]
  rw [two_mul]
  exact_mod_cast h

private theorem sum_excess (val : X → ℕ) (hv : ∀ x, HasValence X x (val x))
    (T : Finset X) (hT : ∀ v : Fin G.vertexCount, R.quotient (.inl v) ∈ T) :
    ∑ x ∈ T, ((val x : ℤ) - 2) = 2 * ((G.edgeCount : ℤ) - G.vertexCount) := by
  classical
  let V := Finset.univ.map R.vertexEmbedding
  have he (v : Fin G.vertexCount) : R.vertexEmbedding v = R.quotient (.inl v) :=
    R.realizationIso_incl _
  have hsub : V ⊆ T := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
    exact he v ▸ hT v
  have hverts {x : X} (hx : x ∉ V) : x ∉ R.vertices := by
    rintro ⟨v, rfl⟩
    exact hx (Finset.mem_map.mpr ⟨v, Finset.mem_univ _, he v⟩)
  have hd (v : Fin G.vertexCount) : val (R.vertexEmbedding v) = Nat.card (HalfEdge G v) := by
    rw [he]
    exact (hv _).unique (R.valence_at_vertex v)
  calc
    _ = ∑ x ∈ V, ((val x : ℤ) - 2) := (Finset.sum_subset hsub (fun x _ hx => by
      rw [(hv x).unique (R.isModel_vertices.2.2 x (hverts hx))]; rfl)).symm
    _ = ∑ v, ((Nat.card (HalfEdge G v) : ℤ) - 2) := by simp [V, hd]
    _ = _ := by
      rw [Finset.sum_sub_distrib, sum_degree]
      simp
      ring

/-- **Independence of the Betti number.** Two finite interval presentations of the same
metric space have equal first Betti numbers. -/
public theorem betti_eq (R : CorePresentation G X) {H : WeightedMultigraph}
    (Q : CorePresentation H X) : H.betti = G.betti := by
  classical
  let val (x : X) := (R.has_valence x).choose
  have hv (x : X) : HasValence X x (val x) := (R.has_valence x).choose_spec
  let T := (R.isModel_vertices.1.union Q.isModel_vertices.1).toFinset
  have hR := R.sum_excess val hv T (fun v => (Set.Finite.mem_toFinset _).mpr (Or.inl ⟨v, rfl⟩))
  have hQ := Q.sum_excess val hv T (fun v => (Set.Finite.mem_toFinset _).mpr (Or.inr ⟨v, rfl⟩))
  have hb : (H.betti : ℤ) = G.betti := by linarith [G.betti_int, H.betti_int]
  exact_mod_cast hb

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.CorePresentation
