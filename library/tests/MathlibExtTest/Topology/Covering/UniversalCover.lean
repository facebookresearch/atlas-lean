/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.UniversalCover
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for universal covering spaces
-/

@[expose] public section

open UniversalCover

namespace MathlibExtTest.Topology.Covering.UniversalCover

-- The circle is a charted space on `EuclideanSpace ℝ (Fin 1)`, hence locally path-connected and
-- semilocally simply connected.
instance : SemilocallySimplyConnectedSpace Circle :=
  ChartedSpace.semilocallySimplyConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle

instance : LocallyPathConnectedSpace Circle :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle

-- The universal cover of the circle at `1` covers it and is simply connected.
example : IsCoveringMap (proj (x₀ := (1 : Circle))) :=
  isCoveringMap_proj

example : SimplyConnectedSpace (UniversalCover (1 : Circle)) :=
  inferInstance

example : Function.Surjective (proj (x₀ := (1 : Circle))) :=
  proj_surjective

-- The existence theorem for the circle.
example : ∃ (E : Type) (_ : TopologicalSpace E) (p : E → Circle),
    SimplyConnectedSpace E ∧ IsCoveringMap p ∧ Function.Surjective p :=
  exists_isCoveringMap_simplyConnectedSpace

-- A real normed space is semilocally simply connected, so its universal cover is defined; the
-- base point lies over `x₀`.
example (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (x₀ : E) :
    IsCoveringMap (proj (x₀ := x₀)) ∧ proj (basepoint x₀) = x₀ := by
  have := ChartedSpace.semilocallySimplyConnectedSpace E E
  exact ⟨isCoveringMap_proj, proj_basepoint x₀⟩

-- A good set around `1` in the circle, and the corresponding open sheet through the base point.
example : ∃ U : Set Circle, (1 : Circle) ∈ U ∧ IsGoodSet U ∧
    IsOpen (sheet (basepoint (1 : Circle)) U) := by
  obtain ⟨U, h1U, -, hU⟩ := exists_isGoodSet_subset (isOpen_univ (X := Circle)) (Set.mem_univ 1)
  exact ⟨U, h1U, hU, isOpen_sheet hU h1U⟩

-- For the circle the generating sheets form a basis of the topology of the universal cover.
example : TopologicalSpace.IsTopologicalBasis (sheetFamily (x₀ := (1 : Circle))) :=
  isTopologicalBasis_sheetFamily

-- With no hypothesis on `X`, every point joined to `x₀` by a path lies under a point of the
-- universal cover, and every sheet over a good set is open.
example {Y : Type} [TopologicalSpace Y] (x₀ y : Y) (h : Joined x₀ y) :
    y ∈ Set.range (proj (x₀ := x₀)) := by
  rw [range_proj]
  exact h

example {Y : Type} [TopologicalSpace Y] {x₀ : Y} (e : UniversalCover x₀) {U : Set Y}
    (hU : IsGoodSet U) (he : proj e ∈ U) : IsOpen (sheet e U) :=
  isOpen_sheet hU he

-- A discrete space with two points is semilocally simply connected: loops in `{x}` are constant.
instance : SemilocallySimplyConnectedSpace Bool where
  exists_mem_nhds x := ⟨{x}, by simp, fun γ hγ ↦ by
    have : γ = Path.refl x := Path.ext (funext fun t ↦ hγ t)
    rw [this]⟩

-- Empty fibres: for `Bool`, the projection of the universal cover at `true` is a covering map but
-- is not surjective, since no path joins `true` to `false`.
example : IsCoveringMap (proj (x₀ := true)) ∧ ¬ Function.Surjective (proj (x₀ := true)) := by
  refine ⟨isCoveringMap_proj, fun h ↦ ?_⟩
  obtain ⟨⟨y, c⟩, hy⟩ := h false
  change y = false at hy
  subst hy
  induction c using Path.Homotopic.Quotient.ind with
  | mk γ =>
    have := γ.continuous.isConst_of_preconnectedSpace 0 1
    simp at this

end MathlibExtTest.Topology.Covering.UniversalCover
