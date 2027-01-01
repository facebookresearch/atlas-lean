/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.ChartCover
public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Identification
public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Charts

/-!
# Chart lists of a presentation

Enumerating the marked vertices and clamped edge maps of a presentation gives its chart
certificate. Distinct edge indices give distinct parametrized arcs, including parallel edges.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.CorePresentation
variable {G : WeightedMultigraph} {X : Type} [MetricSpace X] (R : CorePresentation G X)

/-- **Marked vertex map.** A presentation maps each vertex index to its point in the core. -/
@[expose] public def mark (v : Fin G.vertexCount) : X := R.quotient (.inl v)

/-- **Presented arc.** An indexed edge gives its positive length and clamped parametrization
in the presented space. -/
@[expose] public noncomputable def edgeArc (e : Fin G.edgeCount) : Arc X :=
  ⟨G.length e, G.length_pos e, fun s => R.realizationIso (Realization.chart e s)⟩

/-- **Closed interval evaluation.** Evaluating an arc at an in-range coordinate gives the
original presented point. -/
public theorem edgeArc_pt (e : Fin G.edgeCount) (t : EdgeInterval G e) :
    (R.edgeArc e).pt t.val = R.quotient (.inr ⟨e, t⟩) :=
  (congrArg R.realizationIso (Realization.chart_eq t.property)).trans (R.realizationIso_incl _)

/-- **Arc endpoints.** The two ends of a presented arc are its source and target marks. -/
public theorem arc_ends (e : Fin G.edgeCount) : (R.edgeArc e).pt 0 = R.mark (G.source e) ∧
    (R.edgeArc e).pt (R.edgeArc e).len = R.mark (G.target e) :=
  ⟨(congrArg R.realizationIso (Realization.chart_endpoints e).1).trans (R.realizationIso_incl _),
   (congrArg R.realizationIso (Realization.chart_endpoints e).2).trans (R.realizationIso_incl _)⟩

/-- **Injective vertex enumeration.** Distinct vertex indices have distinct marks. -/
public theorem mark_injective : Function.Injective R.mark := by
  intro v w h
  exact Realization.vertex_injective G (R.realizationIso.injective
    ((R.realizationIso_incl _).trans (h.trans (R.realizationIso_incl _).symm)))

/-- **Injective arc enumeration.** Distinct edges give distinct parametrized arcs. -/
public theorem edgeArc_injective : Function.Injective R.edgeArc := by
  intro e j h
  have hlen : G.length e = G.length j := congrArg Arc.len h
  let t := G.length e / 2
  have ht : t ∈ Set.Ioo 0 (G.length e) := ⟨half_pos (G.length_pos e), half_lt_self (G.length_pos e)⟩
  have he : R.realizationIso (Realization.chart e t) = R.realizationIso (Realization.chart j t) :=
    congrArg (fun a : Arc X => a.pt t) h
  exact congrArg Prod.fst (Realization.chart_unique ht (hlen ▸ ht) (R.realizationIso.injective he))

private noncomputable def asLayout : Layout X where
  nv := G.vertexCount
  ne := G.edgeCount
  inhabited_vertices := G.nonempty
  mark := R.mark
  arc := R.edgeArc
  src := G.source
  tgt := G.target
  start_eq e := (R.arc_ends e).1
  end_eq e := (R.arc_ends e).2

private theorem bij_layout : Function.Bijective R.asLayout.eval := by
  let k : R.asLayout.Atoms → Realization G := Sum.elim (fun v => Realization.incl (.inl v))
    (fun p => Realization.chart p.1 p.2.val)
  have hk : Function.Bijective k := by
    constructor
    · rintro (v | ⟨e,s⟩) (w | ⟨j,t⟩) h
      · exact congrArg Sum.inl (Realization.vertex_injective G h)
      · exact (Realization.chart_ne_vertex t.property v h.symm).elim
      · exact (Realization.chart_ne_vertex s.property w h).elim
      · obtain ⟨rfl, h⟩ := Prod.mk.inj (Realization.chart_unique s.property t.property h)
        exact congrArg (fun u => Sum.inr (Sigma.mk e u)) (Subtype.ext h)
    · intro x
      rcases Realization.cases_point x with ⟨v, rfl⟩ | ⟨e,s,hs,hs',rfl⟩
      · exact ⟨.inl v, rfl⟩
      · exact ⟨.inr ⟨e, ⟨s.val, hs, hs'⟩⟩, Realization.chart_eq s.property⟩
  have he : R.asLayout.eval = R.realizationIso ∘ k := by
    funext x
    rcases x with v | ⟨e,s⟩
    · exact (R.realizationIso_incl _).symm
    · rfl
  rw [he]
  exact R.realizationIso.bijective.comp hk

/-- **Canonical chart certificate.** Enumerating a presentation's vertex marks and arcs
counts each point once and gives exactly its intrinsic shortest-path lengths. -/
public theorem chartCover : ChartCover (List.ofFn R.mark) (List.ofFn R.edgeArc) := by
  apply (Layout.chartCover_iff (D := R.asLayout)).mpr
  refine ⟨R.bij_layout, ?_⟩
  have he : R.asLayout.Step = CoreStep G X R.quotient := by
    funext x y l
    apply propext
    constructor
    · rintro ⟨e,s,hs,t,ht,rfl,rfl,rfl⟩
      exact ⟨e, ⟨s, hs⟩, ⟨t, ht⟩, R.edgeArc_pt e ⟨s, hs⟩, R.edgeArc_pt e ⟨t, ht⟩, rfl⟩
    · rintro ⟨e,s,t,rfl,rfl,rfl⟩
      exact ⟨e, s.val, s.property, t.val, t.property, (R.edgeArc_pt _ _).symm,
        (R.edgeArc_pt _ _).symm, rfl⟩
  rw [he]
  exact ⟨R.path_exists, R.shortest_path⟩

/-- **Open chart outside the marks.** A point not among the vertex marks has a strictly
interior parameter on one of the enumerated arcs. -/
public theorem open_chart_of_not_vertex {x : X} (hx : x ∉ R.vertices) :
    ∃ (e : Fin G.edgeCount) (t : ℝ), t ∈ Set.Ioo 0 (R.edgeArc e).len ∧ (R.edgeArc e).pt t = x := by
  obtain ⟨p, rfl⟩ := R.realizationIso.surjective x
  rcases Realization.cases_point p with ⟨v, rfl⟩ | ⟨e,s,hs,hs',rfl⟩
  · exact (hx ⟨v, (R.realizationIso_incl _).symm⟩).elim
  · exact ⟨e, s.val, ⟨hs, hs'⟩, congrArg R.realizationIso (Realization.chart_eq s.property)⟩

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.CorePresentation
