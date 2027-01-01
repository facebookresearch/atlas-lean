/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.RegularCoordinateGraph
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

open RegularCoordinateGraph Set Function

private abbrev T := Ioo (-2 : ℝ) 2
private def coord (t : ℝ) := -t
private def height (t : ℝ) := t^2
private lemma hcoord : ContDiffOn ℝ 1 coord T := by unfold coord; fun_prop
private lemma hheight : ContDiffOn ℝ 1 height T := by unfold height; fun_prop
private lemma dcoord (t : ℝ) : deriv coord t = -1 := (hasDerivAt_id t).neg.deriv
private lemma hregular (t : ℝ) (_ : t ∈ T) : deriv coord t ≠ 0 := by rw [dcoord]; norm_num
private lemma h1 : (1 : ℝ) ∈ T := by constructor <;> norm_num

-- With a decreasing first coordinate the inverse has derivative -1, not its absolute value.
example : HasDerivAt (invFunOn coord T) (-1) (-1) := by
  simpa [dcoord, coord] using (inverse_coordinate_on_interval hregular).2.2.2 1 h1

example : HasDerivAt (height ∘ invFunOn coord T) (-2) (-1) := by
  have hh : deriv height 1 = 2 := by
    change deriv (fun t : ℝ => t^2) 1 = 2
    simp
  have H := hasDerivAt_graph_at_coordinate (hheight.differentiableOn one_ne_zero) hregular h1
  norm_num [hh, dcoord, coord] at H
  exact H

-- Both directions of the graph characterization identify the actual curve point and exclude
-- any alternative ordinate there.
example : ∃ G : ℝ → ℝ, G (-1) = 1 ∧ (-1,G (-1)) ∈ (fun t => (coord t,height t)) '' T ∧
    (-1,0) ∉ (fun t => (coord t,height t)) '' T := by
  obtain ⟨I,G,-,-,-,h⟩ := exists_contDiff_graph_of_regular_coordinate hcoord hheight hregular
  have H := (h (-1) 1).mp ⟨1, h1, by norm_num [coord, height]⟩
  exact ⟨G, H.2.symm, (h _ _).mpr ⟨H.1,rfl⟩, fun hn => by linarith [(h _ _).mp hn |>.2, H.2]⟩

-- The interval may be empty; no witness of a regular parameter is then necessary.
example : ∃ (I : Set ℝ) (G : ℝ → ℝ), IsOpen I ∧ I.OrdConnected ∧ ContDiffOn ℝ 1 G I ∧
    ∀ x y, (x,y) ∈ (fun t => (coord t,height t)) '' Ioo (0 : ℝ) 0 ↔ x ∈ I ∧ y = G x :=
  exists_contDiff_graph_of_regular_coordinate (by simp) (by simp) (by simp)
