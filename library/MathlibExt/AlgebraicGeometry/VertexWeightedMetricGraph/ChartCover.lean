/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.ArcCounts
public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Repack

/-!
# Finite chart lists for changing a model

The cover certificate records the multiplicity of normalized representatives and the
set of finite path lengths. Vertex order and edge order have no geometric significance.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph

variable {X : Type}

/-- **Steps among a list of arcs.** An allowed step traverses some interval on the list. -/
@[expose] public def listStep (E : List (Arc X)) (x y : X) (l : ℝ) : Prop :=
  ∃ A ∈ E, A.Step x y l

/-- **Chart list certificate.** Every point has exactly one representative among vertex
marks and open intervals, and distances are the infima of nonempty path-length sets. -/
public structure ChartCover [MetricSpace X] (V : List X) (E : List (Arc X)) : Prop where
  /-- Each point has multiplicity one. -/
  one (x : X) : (V.map (markCount · x)).sum + (E.map (Arc.weight · x)).sum = 1
  /-- Some path exists between each pair of points. -/
  paths (x y : X) : ∃ l, Travel (listStep E) x y l
  /-- Infimal length agrees with the given distance. -/
  shortest (x y : X) : dist x y = sInf {l | Travel (listStep E) x y l}

namespace Layout

private theorem eval_weight (D : Layout X) (x : X) : multiplicity D.eval x =
    ((List.ofFn D.mark).map (markCount · x)).sum +
      ((List.ofFn D.arc).map (Arc.weight · x)).sum := by
  classical
  rw [eval, multiplicity.sumElim, multiplicity.marks,
    multiplicity.sigma (fun e (t : Set.Ioo 0 (D.arc e).len) => (D.arc e).pt t.val)]
  simp [List.map_ofFn, Fin.sum_ofFn, markCount, Arc.weight, Function.comp_def]

private theorem listStep_ofFn (D : Layout X) : listStep (List.ofFn D.arc) = D.Step := by
  funext x y l
  apply propext
  constructor
  · rintro ⟨A, hA, h⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
    exact ⟨i, h⟩
  · rintro ⟨e, h⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨e, rfl⟩, h⟩

/-- **Certificate for indexed data.** Counting representatives of the two indexed lists
is equivalent to bijectivity of the normalized coordinates. The paths use the same steps. -/
public theorem chartCover_iff [MetricSpace X] {D : Layout X} :
    ChartCover (List.ofFn D.mark) (List.ofFn D.arc) ↔
    Function.Bijective D.eval ∧ (∀ x y, ∃ l, Travel D.Step x y l) ∧
      ∀ x y, dist x y = sInf {l | Travel D.Step x y l} := by
  rw [← multiplicity.one_iff]
  simp_rw [D.eval_weight]
  constructor
  · rintro ⟨ho, hp, hs⟩
    exact ⟨ho, D.listStep_ofFn ▸ hp, D.listStep_ofFn ▸ hs⟩
  · rintro ⟨ho, hp, hs⟩
    exact ⟨ho, D.listStep_ofFn.symm ▸ hp, D.listStep_ofFn.symm ▸ hs⟩

end Layout

namespace ChartCover
variable [MetricSpace X] {V : List X} {E : List (Arc X)}

/-- **List presentation.** Nonempty marks and in-list endpoints turn a chart certificate
into a finite connected presentation whose vertices are exactly the listed marks. -/
public theorem presents (C : ChartCover V E) (hne : V ≠ [])
    (ends : ∀ A ∈ E, A.pt 0 ∈ V ∧ A.pt A.len ∈ V) :
    ∃ (G : WeightedMultigraph) (R : CorePresentation G X), R.vertices = {x | x ∈ V} := by
  classical
  have mark (x : X) (hx : x ∈ V) : ∃ i : Fin V.length, V.get i = x := List.mem_iff_get.mp hx
  let D : Layout X := {
    nv := V.length, ne := E.length, inhabited_vertices := List.length_pos_iff.mpr hne
    mark := V.get, arc := E.get
    src := fun i => (mark _ (ends _ (List.get_mem E i)).1).choose
    tgt := fun i => (mark _ (ends _ (List.get_mem E i)).2).choose
    start_eq := fun i => (mark _ (ends _ (List.get_mem E i)).1).choose_spec.symm
    end_eq := fun i => (mark _ (ends _ (List.get_mem E i)).2).choose_spec.symm }
  have hC : ChartCover (List.ofFn D.mark) (List.ofFn D.arc) := by
    change ChartCover (List.ofFn V.get) (List.ofFn E.get)
    simpa only [List.ofFn_get] using C
  obtain ⟨hb, hp, hs⟩ := (Layout.chartCover_iff (D := D)).mp hC
  obtain ⟨G, R, hR⟩ := D.presents hb hp hs
  refine ⟨G, R, hR.trans ?_⟩
  ext x
  exact List.mem_iff_get.symm

/-- **Reordering charts.** Changing either enumeration leaves the certificate valid. -/
public theorem perm {W : List X} {F : List (Arc X)} (C : ChartCover V E)
    (hv : V.Perm W) (he : E.Perm F) : ChartCover W F := by
  have h : listStep F = listStep E := by
    funext x y l
    simp only [listStep, he.mem_iff]
  refine ⟨fun x => ?_, h.symm ▸ C.paths, h.symm ▸ C.shortest⟩
  rw [← (hv.map (markCount · x)).sum_eq, ← (he.map (Arc.weight · x)).sum_eq]
  exact C.one x

end ChartCover
end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
