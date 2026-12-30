/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Layout

/-!
# From interval charts to an exact quotient presentation

The normalized coordinates give the inverse set map from the presented space. Each
chart step is exactly an interval step in the indexed multigraph, so no approximation
argument is necessary in passing to the path metric.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.Layout

/-- **Realizing a chart layout.** Bijective normalized coordinates, finite paths and the
infimal path-length formula give a presentation with exactly the specified vertex marks. -/
public theorem presents {X : Type} [MetricSpace X] (D : Layout X) (bij : Function.Bijective D.eval)
    (paths : ∀ x y, ∃ l, Travel D.Step x y l)
    (shortest : ∀ x y, dist x y = sInf {r | Travel D.Step x y r}) :
    ∃ (H : WeightedMultigraph) (R : CorePresentation H X), R.vertices = Set.range D.mark := by
  let H := D.graph bij paths
  let f : Realization H → X := Realization.descend D.mark (fun e t => (D.arc e).pt t.val)
    D.start_eq D.end_eq
  let emb : D.Atoms → Realization H := Sum.elim (fun v => Realization.incl (.inl v))
    (fun ⟨e, t⟩ => Realization.incl (.inr ⟨e, ⟨t.val, t.property.1.le, t.property.2.le⟩⟩))
  have hfe (p : D.Atoms) : f (emb p) = D.eval p := by rcases p with v | ⟨e,t⟩ <;> rfl
  have hs : Function.Surjective emb := by
    intro x
    rcases Realization.cases_point x with ⟨v, rfl⟩ | ⟨e,t,ht,ht',rfl⟩
    · exact ⟨.inl v, rfl⟩
    · exact ⟨.inr ⟨e, ⟨t.val, ht, ht'⟩⟩, rfl⟩
  have hi : Function.Injective f := by
    rintro x y h
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    exact congrArg emb (bij.1 ((hfe a).symm.trans (h.trans (hfe b))))
  let q : CorePoints H → X := fun p => f (Realization.incl p)
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨p, rfl⟩ := bij.2 x
    rcases p with v | ⟨e,t⟩
    · exact ⟨.inl v, rfl⟩
    · exact ⟨.inr ⟨e, ⟨t.val, t.property.1.le, t.property.2.le⟩⟩, rfl⟩
  have he : CoreStep H X q = D.Step := by
    funext x y l
    apply propext
    constructor
    · rintro ⟨e, s, t, hx, hy, hl⟩
      exact ⟨e, s.val, s.property, t.val, t.property, hx, hy, hl⟩
    · rintro ⟨e, s, hs, t, ht, hx, hy, hl⟩
      exact ⟨e, ⟨s, hs⟩, ⟨t, ht⟩, hx, hy, hl⟩
  let R : CorePresentation H X := {
    quotient := q
    onto := hq
    fibers := fun a b => (hi.eq_iff).trans Realization.fibers
    shortest_path := by simpa only [he] using shortest
    path_exists := by simpa only [he] using paths }
  exact ⟨H, R, rfl⟩

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.Layout
