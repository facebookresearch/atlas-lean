/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.JordanMeasurableColouring
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Tests for Jordan-measurable colourings of the plane

Examples of `MathlibExt.Geometry.IsJordanMeasurableColouring`:

* the colouring with a single colour is Jordan-measurable;
* the colouring of the plane by two half-planes is Jordan-measurable: the boundary of each class
  lies in a line, which has measure zero.
-/

open MathlibExt.Geometry MeasureTheory

/-- The colouring with a single colour is Jordan-measurable: its only class is the whole plane,
whose boundary is empty. -/
example : IsJordanMeasurableColouring (fun _ : EuclideanSpace ℝ (Fin 2) => (0 : Fin 1)) := by
  intro i
  have h : (fun _ : EuclideanSpace ℝ (Fin 2) => (0 : Fin 1)) ⁻¹' {i} = Set.univ := by
    ext x
    simp [Subsingleton.elim i 0]
  rw [h, frontier_univ, measure_empty]

/-- The colouring of the plane by the two half-planes $x_0 < 0$ (colour $0$) and $x_0 \ge 0$
(colour $1$) is Jordan-measurable: the boundary of each class lies in the line $x_0 = 0$, a proper
linear subspace, which has measure zero. -/
example : IsJordanMeasurableColouring
    (fun x : EuclideanSpace ℝ (Fin 2) => if x 0 < 0 then (0 : Fin 2) else 1) := by
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hline : volume ((LinearMap.ker (p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) :
      Submodule ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
    apply Measure.addHaar_submodule
    intro htop
    have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
        LinearMap.ker (p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) := by
      rw [htop]
      exact Submodule.mem_top
    simp [p] at hmem
  have hsub : ∀ s : Set (EuclideanSpace ℝ (Fin 2)), frontier s ⊆ {x | x 0 = 0} →
      volume (frontier s) = 0 := by
    intro s hs
    refine measure_mono_null (fun x hx => ?_) hline
    simpa [p] using hs hx
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 := by fun_prop
  intro i
  fin_cases i
  · apply hsub
    have h : (fun x : EuclideanSpace ℝ (Fin 2) => if x 0 < 0 then (0 : Fin 2) else 1) ⁻¹' {0} =
        {x | x 0 < 0} := by
      ext x
      by_cases hx : x 0 < 0 <;> simp [hx]
    simp only [Fin.zero_eta, Fin.isValue] at h ⊢
    rw [h]
    exact frontier_lt_subset_eq hc continuous_const
  · apply hsub
    have h : (fun x : EuclideanSpace ℝ (Fin 2) => if x 0 < 0 then (0 : Fin 2) else 1) ⁻¹' {1} =
        {x | 0 ≤ x 0} := by
      ext x
      by_cases hx : x 0 < 0
      · simp [hx]
      · simp [hx, not_lt.mp hx]
    simp only [Fin.mk_one, Fin.isValue] at h ⊢
    rw [h]
    have := frontier_le_subset_eq (continuous_const (y := (0 : ℝ))) hc
    intro x hx
    have := this hx
    simp only [Set.mem_ofPred_eq] at this ⊢
    exact this.symm
