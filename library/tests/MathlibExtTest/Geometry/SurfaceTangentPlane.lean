/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.SurfaceTangentPlane
import Mathlib

/-!
# Tests for the surface tangent plane

The chart in `MathlibExtTest.Geometry.SurfaceTangentPlane.planeChart` parametrizes a plane.
The surface also contains an isolated point outside the chart patch. The tests identify the
plane's tangent vectors, verify dimension two, and include and exclude explicit vectors.
-/

namespace MathlibExtTest.Geometry.SurfaceTangentPlane

open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem
open WantedExt.Geometry.SurfaceTangentPlaneWanted
open scoped ContDiff

noncomputable section

private def e (i : Fin 3) : Space := EuclideanSpace.single i 1

private def planeChart (q : ℝ × ℝ) : Space := q.1 • e 0 + q.2 • e 1

private def surface : Set Space := Set.range planeChart ∪ {e 2}

private theorem planeChart_coords (q : ℝ × ℝ) :
    planeChart q 0 = q.1 ∧ planeChart q 1 = q.2 ∧ planeChart q 2 = 0 := by
  simp [planeChart, e, EuclideanSpace.single]

private theorem planeChart_partials (q : ℝ × ℝ) :
    chartPartialU planeChart q = e 0 ∧ chartPartialV planeChart q = e 1 := by
  constructor
  · have hd := ((hasDerivAt_id q.1).smul_const (e 0)).add
      (hasDerivAt_const q.1 (q.2 • e 1))
    simpa [chartPartialU, planeChart] using hd.deriv
  · have hd := (hasDerivAt_const q.2 (q.1 • e 0)).add
      ((hasDerivAt_id q.2).smul_const (e 1))
    simpa [chartPartialV, planeChart] using hd.deriv

private theorem planeChart_regular : LinearIndependent ℝ ![e 0, e 1] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h0 := congrArg (fun y : Space => y 0) hab
  have h1 := congrArg (fun y : Space => y 1) hab
  constructor
  · simpa [e, EuclideanSpace.single] using h0
  · simpa [e, EuclideanSpace.single] using h1

private theorem planeChart_isSurfaceChart : IsSurfaceChart surface planeChart Set.univ where
  domain_open := isOpen_univ
  smooth := ((contDiff_id.fst.smul contDiff_const).add
    (contDiff_id.snd.smul contDiff_const)).contDiffOn
  maps_into q _ := Or.inl ⟨q, rfl⟩
  openEmbedding := by
    let V : Set Space := {y | y 2 < (1 : ℝ) / 2}
    have hV : IsOpen V := isOpen_lt (EuclideanSpace.proj 2).continuous continuous_const
    have hpatch : planeChart '' Set.univ = surface ∩ V := by
      ext y
      constructor
      · rintro ⟨q, _, rfl⟩
        refine ⟨Or.inl ⟨q, rfl⟩, ?_⟩
        change planeChart q 2 < (1 : ℝ) / 2
        rw [(planeChart_coords q).2.2]
        norm_num
      · rintro ⟨hy, hVy⟩
        rcases hy with ⟨q, rfl⟩ | hy
        · exact ⟨q, Set.mem_univ _, rfl⟩
        · have hy' : y = e 2 := hy
          subst y
          change e 2 2 < (1 : ℝ) / 2 at hVy
          norm_num [e, EuclideanSpace.single] at hVy
    refine ⟨V, hV, hpatch, fun y => (y 0, y 1), ?_, ?_, ?_⟩
    · exact ((EuclideanSpace.proj 0).continuous.prodMk
        (EuclideanSpace.proj 1).continuous).continuousOn
    · intro q _
      exact Prod.ext (planeChart_coords q).1 (planeChart_coords q).2.1
    · intro y hy
      obtain ⟨q, _, rfl⟩ := hpatch.symm ▸ hy
      congr 1
      exact Prod.ext (planeChart_coords q).1 (planeChart_coords q).2.1
  regular q _ := by
    rw [(planeChart_partials q).1, (planeChart_partials q).2]
    exact planeChart_regular

example : tangentVectors surface (planeChart (1, 2)) =
    ↑(Submodule.span ℝ {e 0, e 1}) := by
  have h := tangentPlane_eq_span (S := surface) (s := planeChart) (q := (1, 2))
    (Or.inl ⟨(1, 2), rfl⟩) planeChart_isSurfaceChart (Set.mem_univ _) rfl
  simpa only [(planeChart_partials (1, 2)).1, (planeChart_partials (1, 2)).2] using h.1

example : Module.finrank ℝ ↥(Submodule.span ℝ {e 0, e 1}) = 2 := by
  have h := tangentPlane_eq_span (S := surface) (s := planeChart) (q := (1, 2))
    (Or.inl ⟨(1, 2), rfl⟩) planeChart_isSurfaceChart (Set.mem_univ _) rfl
  have hdim := h.2
  rw [(planeChart_partials (1, 2)).1, (planeChart_partials (1, 2)).2] at hdim
  exact hdim

example : (3 : ℝ) • e 0 + (4 : ℝ) • e 1 ∈ tangentVectors surface (planeChart (1, 2)) := by
  have h := tangentPlane_eq_span (S := surface) (s := planeChart) (q := (1, 2))
    (Or.inl ⟨(1, 2), rfl⟩) planeChart_isSurfaceChart (Set.mem_univ _) rfl
  rw [h.1]
  exact Submodule.mem_span_pair.mpr ⟨3, 4, by rw [(planeChart_partials (1, 2)).1,
    (planeChart_partials (1, 2)).2]⟩

example : e 2 ∉ tangentVectors surface (planeChart (1, 2)) := by
  have h := tangentPlane_eq_span (S := surface) (s := planeChart) (q := (1, 2))
    (Or.inl ⟨(1, 2), rfl⟩) planeChart_isSurfaceChart (Set.mem_univ _) rfl
  rw [h.1]
  intro hw
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hw
  rw [(planeChart_partials (1, 2)).1, (planeChart_partials (1, 2)).2] at hab
  have h2 := congrArg (fun y : Space => y 2) hab
  norm_num [e, EuclideanSpace.single] at h2

end

end MathlibExtTest.Geometry.SurfaceTangentPlane
