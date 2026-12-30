/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Travel

/-!
# Paths on the endpoint quotient

An interval point can reach either endpoint in one segment. A combinatorial walk
therefore gives a finite segment path on the endpoint quotient.
-/

@[expose] public section

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph

/-- **Endpoint quotient.** Identify each endpoint of each interval with its incident vertex. -/
def Realization (G : WeightedMultigraph) := Quot (Relation.EqvGen (EndpointGluing G))

namespace Realization

variable {G : WeightedMultigraph}

/-- **Quotient map.** This sends a vertex or a point of an edge interval to its class. -/
def incl (a : CorePoints G) : Realization G := Quot.mk _ a

/-- **Fibers of the quotient.** Two representatives agree exactly up to endpoint gluing. -/
theorem fibers {a b : CorePoints G} : incl a = incl b ↔ Relation.EqvGen (EndpointGluing G) a b :=
  ⟨fun h => (Relation.EqvGen.is_equivalence _).eqvGen_iff.mp (Quot.eqvGen_exact h), Quot.sound⟩

/-- **Left endpoint.** The point at coordinate zero on a closed edge interval. -/
def left (e : Fin G.edgeCount) : EdgeInterval G e := ⟨0, le_rfl, (G.length_pos e).le⟩

/-- **Right endpoint.** The point at the full length of a closed edge interval. -/
def right (e : Fin G.edgeCount) : EdgeInterval G e := ⟨G.length e, (G.length_pos e).le, le_rfl⟩

/-- **Source gluing.** Coordinate zero represents the source vertex. -/
theorem left_eq (e : Fin G.edgeCount) : incl (.inr ⟨e, left e⟩) = incl (.inl (G.source e)) :=
  Quot.sound (.rel _ _ ⟨e, Or.inl ⟨rfl, rfl⟩⟩)

/-- **Target gluing.** The full length represents the target vertex. -/
theorem right_eq (e : Fin G.edgeCount) : incl (.inr ⟨e, right e⟩) = incl (.inl (G.target e)) :=
  Quot.sound (.rel _ _ ⟨e, Or.inr ⟨rfl, rfl⟩⟩)

/-- **Edge traversal.** Any two coordinates on one edge give a path of length their absolute
difference, including when an endpoint is identified with other endpoints. -/
theorem segment (e : Fin G.edgeCount) (s t : EdgeInterval G e) :
    Travel (CoreStep G _ incl) (incl (.inr ⟨e,s⟩)) (incl (.inr ⟨e,t⟩)) |s.val - t.val| :=
  Travel.single ⟨e, s, t, rfl, rfl, rfl⟩

/-- **Symmetry of core segments.** Each interval segment permits travel in either direction. -/
theorem step_symm {X : Type} {q : CorePoints G → X} {x y : X} {l : ℝ}
    (h : CoreStep G X q x y l) : CoreStep G X q y x l := by
  obtain ⟨e, s, t, rfl, rfl, rfl⟩ := h
  exact ⟨e, t, s, rfl, rfl, abs_sub_comm ..⟩

/-- **Nonnegativity of core segments.** An interval segment has nonnegative length. -/
theorem step_nonneg {X : Type} {q : CorePoints G → X} {x y : X} {l : ℝ}
    (h : CoreStep G X q x y l) : 0 ≤ l := by
  obtain ⟨e, s, t, _, _, rfl⟩ := h
  exact abs_nonneg _

private abbrev Reaches (x y : Realization G) := ∃ r, Travel (CoreStep G _ incl) x y r

private theorem join {x y z : Realization G} (h : Reaches x y) (k : Reaches y z) :
    Reaches x z := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  exact ⟨_, hr.append hs⟩

private theorem vertices_reach (u v : Fin G.vertexCount) :
    Reaches (incl (.inl u)) (incl (.inl v)) := by
  have edge (e : Fin G.edgeCount) :
      Reaches (incl (.inl (G.source e))) (incl (.inl (G.target e))) := by
    rw [← left_eq e, ← right_eq e]
    exact ⟨_, segment e _ _⟩
  induction G.connected u v with
  | refl => exact ⟨0, Travel.nil _⟩
  | tail _ ha ih =>
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := ha
    · exact join ih (edge e)
    · obtain ⟨r, hr⟩ := edge e
      exact join ih ⟨r, hr.reverse step_symm⟩

private theorem reaches_vertex (x : Realization G) : ∃ v : Fin G.vertexCount,
    Reaches x (incl (.inl v)) := by
  induction x using Quot.inductionOn with
  | _ a =>
    rcases a with v | ⟨e, t⟩
    · exact ⟨v, 0, Travel.nil _⟩
    · refine ⟨G.source e, ?_⟩
      rw [← left_eq e]
      exact ⟨_, segment e t _⟩

/-- **Existence of a finite path.** Every two points of the quotient are joined by a finite
sequence of edge segments. -/
theorem path_exists (x y : Realization G) : ∃ r, Travel (CoreStep G _ incl) x y r := by
  obtain ⟨u, hu⟩ := reaches_vertex x
  obtain ⟨v, r, hv⟩ := reaches_vertex y
  exact join (join hu (vertices_reach u v)) ⟨r, hv.reverse step_symm⟩

end Realization
end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
