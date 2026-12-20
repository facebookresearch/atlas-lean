/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.FiniteMultigraph

/-!
# Tests for finite multigraphs and cut conductance

A self-loop has weight `1/2` and an edge between two distinct vertices has weight `1`; a
self-loop and each endpoint of an edge have degree `1`; a one-vertex graph and a single edge have conductance `1`; the empty set is not an admissible cut
and is nearly expanding; an endpoint of a single edge has boundary degree `1` and keeps degree `1`
in the degree-preserving induced graph; the induced graphs keep the expected vertices, and
expanders bound the conductance.
-/

@[expose] public section

namespace EndpointMapMultigraphFiniteMultigraphTest

open EndpointMapMultigraph

/-- One vertex with one self-loop. -/
abbrev loopGraph : FiniteMultigraph where
  Vertex := Unit
  Edge := Unit
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  vertexDecEq := inferInstance
  edgeDecEq := inferInstance
  end₁ := fun _ => ()
  end₂ := fun _ => ()

/-- Two vertices joined by one edge. -/
abbrev edgeGraph : FiniteMultigraph where
  Vertex := Bool
  Edge := Unit
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  vertexDecEq := inferInstance
  edgeDecEq := inferInstance
  end₁ := fun _ => false
  end₂ := fun _ => true

example : loopGraph.loopOnceWeight () = 1 / 2 := by
  simp [FiniteMultigraph.loopOnceWeight, loopGraph]

example : edgeGraph.loopOnceWeight () = 1 := by
  simp [FiniteMultigraph.loopOnceWeight, edgeGraph]

/-- The induced graph on `{false}` keeps exactly the vertices of `{false}`. -/
example : (edgeGraph.induce {false}).Vertex = {v : Bool // v ∈ ({false} : Finset Bool)} := rfl

/-- The degree-preserving induced graph has the vertices of the induced graph. -/
example (G : FiniteMultigraph) (S : Finset G.Vertex) :
    (G.degreePreservingInduce S).Vertex = (G.induce S).Vertex := rfl

/-- A `φ`-expander has conductance at least `φ`. -/
example (G : FiniteMultigraph) (φ : ℝ) (h : G.IsExpander φ) : φ ≤ G.conductance := h.2.2

/-- A self-loop counts once: the loop's vertex has degree `1`. -/
example : loopGraph.degree () = 1 := by
  simp [FiniteMultigraph.degree, EndpointMapMultigraph.weightedDegree,
    FiniteMultigraph.loopOnceWeight, loopGraph]
  norm_num

/-- Each endpoint of a single edge has degree `1`. -/
example : edgeGraph.degree false = 1 := by
  simp [FiniteMultigraph.degree, EndpointMapMultigraph.weightedDegree,
    FiniteMultigraph.loopOnceWeight, edgeGraph]

/-- A one-vertex graph has no admissible cut, so its conductance is `1`. -/
example : loopGraph.conductance = 1 := by
  classical
  unfold FiniteMultigraph.conductance
  dsimp only
  split_ifs with hne
  swap
  · rfl
  exfalso
  obtain ⟨x, hx⟩ := hne
  obtain ⟨⟨S, hS⟩, -, -⟩ := Finset.mem_image.mp hx
  have h := (Finset.mem_filter.mp hS).2
  simp only [FiniteMultigraph.IsAdmissibleCut] at h
  obtain ⟨h1, h2⟩ := h
  rcases Finset.eq_empty_or_nonempty S with rfl | ⟨u, hu⟩
  · simp [FiniteMultigraph.volume, EndpointMapMultigraph.volume] at h1
  · have hS' : S = Finset.univ := Finset.eq_univ_of_forall fun w => by
      cases w; cases u; exact hu
    subst hS'
    simp [FiniteMultigraph.volume, EndpointMapMultigraph.volume] at h2

/-- The empty set is not an admissible cut: it has volume `0`. -/
example (G : FiniteMultigraph) : ¬ G.IsAdmissibleCut ∅ := by
  unfold FiniteMultigraph.IsAdmissibleCut
  simp [FiniteMultigraph.volume, EndpointMapMultigraph.volume]

/-- The empty set is nearly `φ`-expanding for every `0 < φ ≤ 1`: its only subset has volume `0`. -/
example (G : FiniteMultigraph) (φ : ℝ) (h0 : 0 < φ) (h1 : φ ≤ 1) :
    G.IsNearlyExpanding φ ∅ := by
  refine ⟨h0, h1, fun T hT _ => ?_⟩
  rw [Finset.subset_empty.mp hT]
  simp [FiniteMultigraph.volume, EndpointMapMultigraph.volume]

theorem edgeGraph_degree (b : edgeGraph.Vertex) : edgeGraph.degree b = 1 := by
  cases b <;>
    simp [FiniteMultigraph.degree, EndpointMapMultigraph.weightedDegree,
      FiniteMultigraph.loopOnceWeight, edgeGraph]

theorem edgeGraph_volume (S : Finset edgeGraph.Vertex) : edgeGraph.volume S = S.card := by
  have h : ∀ a, EndpointMapMultigraph.weightedDegree edgeGraph.end₁ edgeGraph.end₂
      edgeGraph.loopOnceWeight a = 1 := edgeGraph_degree
  simp [FiniteMultigraph.volume, EndpointMapMultigraph.volume, h]

theorem edgeGraph_cutSize_singleton (b : edgeGraph.Vertex) : edgeGraph.cutSize {b} = 1 := by
  cases b <;>
    simp [FiniteMultigraph.cutSize, EndpointMapMultigraph.cut, edgeGraph]

theorem edgeGraph_card_sdiff (S : Finset edgeGraph.Vertex) :
    (Finset.univ \ S).card + S.card = 2 := by
  rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)]
  rfl

/-- The single edge crosses the cut `{false}`, so `false` has boundary degree `1` there. -/
theorem edgeGraph_boundaryDegree : edgeGraph.boundaryDegree {false} false = 1 := by
  simp [FiniteMultigraph.boundaryDegree, EndpointMapMultigraph.incident,
    EndpointMapMultigraph.cut, edgeGraph]

/-- A single edge has conductance `1`: its admissible cuts are the two endpoints, each cut by
the edge, with volume `1` on each side. -/
example : edgeGraph.conductance = 1 := by
  classical
  have key : ∀ (S : Finset edgeGraph.Vertex) (h : edgeGraph.IsAdmissibleCut S),
      edgeGraph.cutConductance S h = 1 := by
    intro S h
    unfold FiniteMultigraph.IsAdmissibleCut at h
    rw [edgeGraph_volume, edgeGraph_volume] at h
    have h1 : 0 < S.card := by exact_mod_cast h.1
    have h2 : 0 < (Finset.univ \ S).card := by exact_mod_cast h.2
    have hsum := edgeGraph_card_sdiff S
    have hS : S.card = 1 := by omega
    have hc : (Finset.univ \ S).card = 1 := by omega
    unfold FiniteMultigraph.cutConductance
    rw [edgeGraph_volume, edgeGraph_volume, hS, hc]
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hS
    rw [edgeGraph_cutSize_singleton]
    norm_num
  unfold FiniteMultigraph.conductance
  dsimp only
  split_ifs with hne
  · obtain ⟨⟨S, hS⟩, -, hx⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
    rw [← hx]
    exact key _ _
  · exfalso
    apply hne
    have hadm : edgeGraph.IsAdmissibleCut {false} := by
      unfold FiniteMultigraph.IsAdmissibleCut
      rw [edgeGraph_volume, edgeGraph_volume]
      have hsum := edgeGraph_card_sdiff {false}
      simp only [Finset.card_singleton] at hsum
      constructor
      · norm_num
      · exact_mod_cast (by omega : 0 < (Finset.univ \ {false} : Finset edgeGraph.Vertex).card)
    exact ⟨_, Finset.mem_image_of_mem _
      (Finset.mem_attach _ ⟨{false}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadm⟩⟩)⟩

/-- In the degree-preserving induced graph on `{false}`, the cut edge becomes one added
self-loop at `false`, which keeps its degree `1`. -/
example : (edgeGraph.degreePreservingInduce {false}).degree ⟨false, by simp⟩ = 1 := by
  simp only [FiniteMultigraph.degree, EndpointMapMultigraph.weightedDegree,
    FiniteMultigraph.loopOnceWeight, FiniteMultigraph.degreePreservingInduce]
  erw [Fintype.sum_sum_type]
  have hd : (default : ({false} : Finset edgeGraph.Vertex)) = ⟨false, by simp⟩ :=
    Subsingleton.elim _ _
  have : IsEmpty (edgeGraph.induce {false}).Edge := ⟨fun e => by
    have h := e.2.2
    simp [edgeGraph] at h⟩
  simp [Fintype.sum_sigma, hd]
  dsimp only [Sum.elim, FiniteMultigraph.induce]
  simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  erw [edgeGraph_boundaryDegree]
  norm_num

end EndpointMapMultigraphFiniteMultigraphTest
