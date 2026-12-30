/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Quotient

/-!
# Shortest-path length and functions on the endpoint quotient

Reversing and concatenating paths makes their infimal length a pseudometric. Functions
on the intervals that agree at glued endpoints descend to the quotient; if they have
Lipschitz constant one on each interval, their increments bound the path distance below.
-/

@[expose] public noncomputable section
namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.Realization

variable {G : WeightedMultigraph}

/-- **Infimal length.** The distance candidate is the infimum of all finite segment-path
lengths between the specified points. -/
def pathDist (x y : Realization G) : ℝ := sInf {r | Travel (CoreStep G _ incl) x y r}

/-- **Upper bound by a path.** A path of length $r$ gives infimal length at most $r$. -/
theorem pathDist_le {x y : Realization G} {r : ℝ} (h : Travel (CoreStep G _ incl) x y r) :
    pathDist x y ≤ r := csInf_le ⟨0, fun _ hr => Travel.nonneg step_nonneg hr⟩ h

/-- **Lower bound by all paths.** A common lower bound on path lengths bounds their infimum. -/
theorem le_pathDist {x y : Realization G} {a : ℝ}
    (h : ∀ r, Travel (CoreStep G _ incl) x y r → a ≤ r) : a ≤ pathDist x y :=
  le_csInf (path_exists x y) h

/-- **Reversibility bound.** Reversing every path cannot increase the infimal length. -/
theorem symm_le (x y : Realization G) : pathDist y x ≤ pathDist x y :=
  le_pathDist fun _ h => pathDist_le (h.reverse step_symm)

/-- **Triangle inequality.** Passing through an intermediate point bounds the infimum above. -/
theorem triangle (x y z : Realization G) : pathDist x z ≤ pathDist x y + pathDist y z := by
  apply sub_le_iff_le_add'.mp
  apply le_pathDist
  intro s hs
  have h : pathDist x z - s ≤ pathDist x y := le_pathDist fun r hr =>
    sub_le_iff_le_add.mpr (pathDist_le (hr.append hs))
  linarith

/-- **Shortest-path pseudometric.** The infimal path length is symmetric and satisfies
the triangle inequality, including in the graph with no edges. -/
@[instance_reducible]
def pathPseudoMetric (G : WeightedMultigraph) : PseudoMetricSpace (Realization G) where
  dist := pathDist
  dist_self x := le_antisymm (pathDist_le (.nil x)) (le_pathDist fun _ => Travel.nonneg step_nonneg)
  dist_comm x y := le_antisymm (symm_le y x) (symm_le x y)
  dist_triangle := triangle

/-- **Gluing compatible functions.** A function on vertices and a function on each edge
interval define a function on the endpoint quotient when their endpoint values agree. -/
def descend {Y : Type*} (v : Fin G.vertexCount → Y)
    (f : (e : Fin G.edgeCount) → EdgeInterval G e → Y)
    (hl : ∀ e, f e (left e) = v (G.source e)) (hr : ∀ e, f e (right e) = v (G.target e)) :
    Realization G → Y :=
  Quot.lift (Sum.elim v (fun p => f p.1 p.2)) fun a b h => by
    induction h with
    | rel a b h =>
      obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
      · exact hl e
      · exact hr e
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

/-- **Distance comparison.** If moving along a segment changes a function by at most
its length, then its increment bounds shortest-path length below. -/
theorem compare {Y : Type*} [PseudoMetricSpace Y] (f : Realization G → Y)
    (hf : ∀ (e : Fin G.edgeCount) (s t : EdgeInterval G e),
      dist (f (incl (.inr ⟨e, s⟩))) (f (incl (.inr ⟨e, t⟩))) ≤ |s.val - t.val|)
    (x y : Realization G) : dist (f x) (f y) ≤ pathDist x y := by
  apply le_pathDist
  intro r h
  refine Travel.dist_le f ?_ h
  rintro _ _ _ ⟨e, s, t, rfl, rfl, rfl⟩
  exact hf e s t

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.Realization
