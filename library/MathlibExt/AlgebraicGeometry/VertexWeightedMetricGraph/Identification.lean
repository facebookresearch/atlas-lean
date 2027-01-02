/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Core
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Uniqueness of the presented metric space

Presentations of the same edge data are canonically isometrically equivalent. An isometric
equivalence preserves valence because it identifies punctured balls and their components.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph

namespace CorePresentation
variable {G : WeightedMultigraph} {X : Type} [MetricSpace X] (R : CorePresentation G X)

private def descendMap : Realization G → X := Quot.lift R.quotient fun a b h => (R.fibers a b).2 h

private theorem bijective_descend : Function.Bijective R.descendMap := by
  constructor
  · intro x y
    refine Quot.inductionOn x (fun p => Quot.inductionOn y (fun q => ?_))
    exact fun h => Quot.sound ((R.fibers p q).mp h)
  · intro y
    obtain ⟨p, rfl⟩ := R.onto y
    exact ⟨Realization.incl p, rfl⟩

private theorem transport {Y Z : Type} (f : Y → Z) {q : CorePoints G → Y} {q' : CorePoints G → Z}
    (hf : ∀ a, f (q a) = q' a) {x y l} (p : Travel (CoreStep G _ q) x y l) :
    Travel (CoreStep G _ q') (f x) (f y) l := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih =>
    obtain ⟨e,s,t,rfl,rfl,rfl⟩ := h
    exact .cons ⟨e,s,t,hf _,hf _,rfl⟩ ih

/-- **Canonical isometric identification.** Each presentation of the graph is isometric
to the endpoint quotient by the map sending each representative to its presented point. -/
public noncomputable def realizationIso : Realization G ≃ᵢ X := by
  let F := Equiv.ofBijective R.descendMap R.bijective_descend
  have hF (a : CorePoints G) : F (Realization.incl a) = R.quotient a := rfl
  have hI (a : CorePoints G) : F.symm (R.quotient a) = Realization.incl a :=
    F.symm_apply_eq.mpr (hF a).symm
  refine ⟨F, Isometry.of_dist_eq fun x y => ?_⟩
  rw [R.shortest_path]
  change sInf _ = sInf {r | Travel (CoreStep G _ Realization.incl) x y r}
  congr 1
  ext r
  exact ⟨fun h => by simpa using transport F.symm hI h, transport F hF⟩

/-- **Identification on representatives.** The canonical isometry acts by the quotient map
on each vertex and edge coordinate. -/
public theorem realizationIso_incl (a : CorePoints G) :
    R.realizationIso (Realization.incl a) = R.quotient a := by
  unfold realizationIso
  rfl

end CorePresentation

open Set in
/-- **Isometry invariance of valence.** An isometry onto a second metric space preserves
the number of components of each punctured ball about the corresponding centers. -/
public theorem HasValence.map {X Y : Type} [MetricSpace X] [MetricSpace Y] {x : X} {d : ℕ}
    (h : HasValence X x d) (f : X ≃ᵢ Y) : HasValence Y (f x) d := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun r hr hr' => ?_⟩
  let S := Metric.ball x r \ {x}
  let T := Metric.ball (f x) r \ {f x}
  let C := {c | ∃ y ∈ S, c = connectedComponentIn S y}
  have hST : f '' S = T := by simp [S, T, image_sdiff f.injective, f.image_ball]
  have him (y : X) (hy : y ∈ S) : f '' connectedComponentIn S y = connectedComponentIn T (f y) := by
    rw [← hST]
    exact f.toHomeomorph.image_connectedComponentIn hy
  have he : {c | ∃ y ∈ T, c = connectedComponentIn T y} = (fun c => f '' c) '' C := by
    ext c
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hST] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨_, ⟨z, hz, rfl⟩, him z hz⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨f z, hST ▸ mem_image_of_mem f hz, him z hz⟩
  obtain ⟨hfin, hn⟩ := h r hr hr'
  change {c | ∃ y ∈ T, c = connectedComponentIn T y}.Finite ∧ _
  rw [he]
  refine ⟨hfin.image _, ?_⟩
  rw [ncard_image_of_injective _ (image_injective.mpr f.injective)]
  exact hn

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
