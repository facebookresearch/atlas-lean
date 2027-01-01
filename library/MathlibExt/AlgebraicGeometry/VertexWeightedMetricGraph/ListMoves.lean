/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.ChartCover

/-!
# Local moves of chart certificates

Splitting and splicing are inverse moves. They preserve the full certificate, including
the contribution of every unchanged chart to the fibers and to the shortest-path metric.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.ChartCover
variable {X : Type} [MetricSpace X] {V W : List X} {E F : List (Arc X)}

private theorem transfer (h : ChartCover V E)
    (hc : ∀ x, (W.map (markCount · x)).sum + (F.map (Arc.weight · x)).sum =
      (V.map (markCount · x)).sum + (E.map (Arc.weight · x)).sum)
    (ht : ∀ x y l, Travel (listStep E) x y l ↔ Travel (listStep F) x y l) : ChartCover W F := by
  refine ⟨fun x => (hc x).trans (h.one x), fun x y => (h.paths x y).imp fun l => (ht x y l).mp, ?_⟩
  intro x y
  simpa only [← ht] using h.shortest x y

omit [MetricSpace X] in
private theorem step_cons {A : Arc X} {E : List (Arc X)} {x y : X} {r : ℝ} :
    listStep (A :: E) x y r ↔ A.Step x y r ∨ listStep E x y r := by
  constructor
  · rintro ⟨B, h, hp⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl hp
    · exact Or.inr ⟨_, h, hp⟩
  · rintro (h | ⟨B, h, hp⟩)
    · exact ⟨_, List.mem_cons_self, h⟩
    · exact ⟨_, List.mem_cons_of_mem _ h, hp⟩

/-- **Cut or splice in a graph.** Exchanging one arc for two adjacent subarcs and one
new vertex preserves unique representatives and the entire metric path formula. -/
public theorem splice_iff {V : List X} {E : List (Arc X)} {A B : Arc X}
    (hj : A.pt A.len = B.pt 0) :
    ChartCover V (A.splice B :: E) ↔ ChartCover (A.pt A.len :: V) (A :: B :: E) := by
  have hc (x : X) : ((A.pt A.len :: V).map (markCount · x)).sum +
      ((A :: B :: E).map (Arc.weight · x)).sum =
      (V.map (markCount · x)).sum + ((A.splice B :: E).map (Arc.weight · x)).sum := by
    simp only [List.map_cons, List.sum_cons, Arc.weight_splice A B hj]
    ac_rfl
  have h₁ : listStep (A.splice B :: E) =
      fun u v r => listStep E u v r ∨ (A.splice B).Step u v r := by
    funext u v r
    exact propext (step_cons.trans or_comm)
  have h₂ : listStep (A :: B :: E) =
      fun u v r => listStep E u v r ∨ A.Step u v r ∨ B.Step u v r := by
    funext u v r
    simp only [step_cons]
    apply propext
    tauto
  have ht (x y : X) (l : ℝ) := Arc.travel_splice hj (P := listStep E) (x := x) (y := y) (l := l)
  rw [← h₁, ← h₂] at ht
  exact ⟨fun h => transfer h hc ht, fun h => transfer h (fun x => (hc x).symm)
    (fun x y l => (ht x y l).symm)⟩

/-- **Reverse one edge.** Changing an edge's orientation leaves the cover certificate valid. -/
public theorem flip_head (A : Arc X) (h : ChartCover V (A :: E)) : ChartCover V (A.flip :: E) := by
  apply transfer h
  · intro x
    simp [Arc.weight_flip]
  · intro x y l
    have he : listStep (A.flip :: E) = listStep (A :: E) := by
      funext u v s
      simp only [step_cons, Arc.step_flip]
    rw [he]

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.ChartCover
