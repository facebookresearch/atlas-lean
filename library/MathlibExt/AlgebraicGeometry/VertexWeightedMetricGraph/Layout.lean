/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Splice
public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Core

/-!
# Assembling a presentation from indexed interval charts

A bijection from the vertices and the open intervals determines the endpoint quotient.
Segment-path connectivity already implies combinatorial connectivity: every point can
be colored by the component of any incident vertex, a color constant along each step.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph

/-- **Indexed interval charts.** A finite list of vertices and positive-length interval
maps specifies endpoints by vertex indices and agrees with their marked points. -/
public structure Layout (X : Type) where
  /-- The number of vertices. -/
  nv : ℕ
  /-- The number of intervals. -/
  ne : ℕ
  /-- At least one vertex is marked. -/
  inhabited_vertices : 0 < nv
  /-- The position of each vertex. -/
  mark : Fin nv → X
  /-- The interval associated to each edge index. -/
  arc : Fin ne → Arc X
  /-- The vertex at the start of an interval. -/
  src : Fin ne → Fin nv
  /-- The vertex at the end of an interval. -/
  tgt : Fin ne → Fin nv
  /-- The parametrization starts at its specified vertex. -/
  start_eq : ∀ e, (arc e).pt 0 = mark (src e)
  /-- The parametrization ends at its specified vertex. -/
  end_eq : ∀ e, (arc e).pt (arc e).len = mark (tgt e)

namespace Layout
variable {X : Type} (D : Layout X)

/-- **Normalized coordinates.** These are the vertices together with the strictly interior
coordinates of the indexed intervals. -/
public abbrev Atoms := Fin D.nv ⊕ (Σ e : Fin D.ne, Set.Ioo 0 (D.arc e).len)

/-- **Evaluation of normalized coordinates.** Send a vertex to its mark and an interior
coordinate to its interval point. -/
@[expose] public def eval : D.Atoms → X := Sum.elim D.mark (fun p => (D.arc p.1).pt p.2)

/-- **Chart steps.** Any allowed single-interval step can serve as a step in the layout. -/
@[expose] public def Step (x y : X) (l : ℝ) := ∃ e, (D.arc e).Step x y l

private abbrev Adj (v w : Fin D.nv) :=
  ∃ e, (D.src e = v ∧ D.tgt e = w) ∨ (D.src e = w ∧ D.tgt e = v)

private theorem connected (bij : Function.Bijective D.eval)
    (paths : ∀ x y, ∃ l, Travel D.Step x y l) (v w : Fin D.nv) :
    Relation.ReflTransGen D.Adj v w := by
  let F := Equiv.ofBijective D.eval bij
  let tag : D.Atoms → Quot D.Adj := Sum.elim (Quot.mk _) (fun p => Quot.mk _ (D.src p.1))
  let col (x : X) := tag (F.symm x)
  have he (p : D.Atoms) : col (D.eval p) = tag p := congrArg tag (F.symm_apply_apply p)
  have hv (u : Fin D.nv) : col (D.mark u) = Quot.mk _ u := he (.inl u)
  have hc (e : Fin D.ne) {s : ℝ} (hs : s ∈ Set.Icc 0 (D.arc e).len) :
      col ((D.arc e).pt s) = Quot.mk _ (D.src e) := by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, D.start_eq, hv]
    rcases hs.2.eq_or_lt with h' | h'
    · rw [h', D.end_eq, hv]
      exact Quot.sound ⟨e, Or.inr ⟨rfl, rfl⟩⟩
    · exact he (.inr ⟨e, ⟨s, h, h'⟩⟩)
  have ht {x y l} (h : Travel D.Step x y l) : col x = col y := by
    induction h with
    | nil => rfl
    | cons h _ ih =>
      obtain ⟨e, s, hs, t, ht, rfl, rfl, _⟩ := h
      exact (hc e hs).trans ((hc e ht).symm.trans ih)
  obtain ⟨_, p⟩ := paths (D.mark v) (D.mark w)
  let symAdj : Std.Symm D.Adj := ⟨fun _ _ ⟨e, he⟩ => ⟨e, he.symm⟩⟩
  rw [← Relation.EqvGen.eqvGen_eq_reflTransGen]
  exact Quot.eqvGen_exact ((hv v).symm.trans ((ht p).trans (hv w)))

/-- **Underlying multigraph.** If normalized coordinates biject onto the space and paths
exist between every pair, the charts form a finite connected weighted multigraph. -/
@[expose] public def graph (bij : Function.Bijective D.eval)
    (paths : ∀ x y, ∃ l, Travel D.Step x y l) : WeightedMultigraph where
  vertexCount := D.nv
  edgeCount := D.ne
  nonempty := D.inhabited_vertices
  source := D.src
  target := D.tgt
  length e := (D.arc e).len
  length_pos e := (D.arc e).pos
  connected v w := by exact D.connected bij paths v w

end Layout
end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
