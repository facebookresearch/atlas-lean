/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.FunctionalAnalysis.ConvolutionSlopeNorm
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

open Set MeasureTheory Filter Metric ConvolutionSlopeNorm
open scoped Topology

private noncomputable abbrev conv (h g : ℝ → ℝ) :=
  convolution h g (ContinuousLinearMap.mul ℝ ℝ) volume
private abbrev Signal := {h : ℝ → ℝ // Continuous h ∧ ∀ t, |h t| ≤ 1}
private noncomputable abbrev slopes (g : ℝ → ℝ) (x : ℝ) :=
  range (fun h : Signal => deriv (conv h g) x)

-- Jiří Lebl, Basic Analysis II, v6.3, §9.1, Exercise 9.1.2, p. 68, https://www.jirka.org/ra/:
-- differentiability of h*g holds for every continuous input h, with no global bound on h.
example {g h : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (hh : Continuous h) :
    Differentiable ℝ (fun x => ∫ t, h t * g (x - t)) := fun x =>
  (hs.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (hh.locallyIntegrable (μ := volume)) hg x).differentiableAt

-- A concrete smooth compact kernel that equals 1−t² near zero has opposite derivative signs
-- arbitrarily close to zero. Its endpoint slope is not attained by any continuous input
-- with |h| ≤ 1.
private def cutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
private noncomputable def peak (t : ℝ) := cutoff t * (1 - t ^ 2)
private theorem regular : ContDiff ℝ 1 peak :=
  cutoff.contDiff.mul (contDiff_const.sub (contDiff_id.pow 2))
private theorem compact : HasCompactSupport peak := cutoff.hasCompactSupport.mul_right

private theorem signs :
    ¬ Disjoint (closure {t | 0 < deriv peak t}) (closure {t | deriv peak t < 0}) := by
  have hd (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : deriv peak t = -(2 * t) := by
    have hb : t ∈ ball (0 : ℝ) cutoff.rIn := by simpa [cutoff, mem_ball, abs_lt] using ht
    have he : peak =ᶠ[𝓝 t] (fun y : ℝ => 1 - y ^ 2) := by
      filter_upwards [cutoff.eventuallyEq_one_of_mem_ball hb] with y hy
      change cutoff y = 1 at hy; simp only [peak, hy, one_mul]
    rw [he.deriv_eq]
    simp
  have hl : Ioo (-1 : ℝ) 0 ⊆ {t | 0 < deriv peak t} := by
    intro t ht; change 0 < deriv peak t; rw [hd t ⟨ht.1, by linarith [ht.2]⟩]; linarith [ht.2]
  have hr : Ioo (0 : ℝ) 1 ⊆ {t | deriv peak t < 0} := by
    intro t ht; change deriv peak t < 0; rw [hd t ⟨by linarith [ht.1], ht.2⟩]; linarith [ht.1]
  intro h
  have h0 : (0 : ℝ) ∈ closure (Ioo (-1 : ℝ) 0) := by norm_num [closure_Ioo]
  have h1 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by norm_num [closure_Ioo]
  exact Set.disjoint_left.mp h (closure_mono hl h0) (closure_mono hr h1)

-- Every strictly intermediate slope occurs at every output position, but neither endpoint occurs.
example (x v : ℝ) : v ∈ slopes peak x ↔ |v| < ∫ t, |deriv peak t| := by
  simpa only [signs, and_false, or_false] using range_iff regular compact x v

example (x : ℝ) : IsLUB (slopes peak x) (∫ t, |deriv peak t|) ∧
    (∫ t, |deriv peak t|) ∉ slopes peak x :=
  ⟨slope_supremum regular compact x, fun h => signs ((attained_iff regular compact x).mp h)⟩

-- The exact range also works in each direction at a fixed nonzero output point.
example (A : ℝ) (hA : A = ∫ t, |deriv peak t|) (hpos : 0 < A) :
    A / 2 ∈ slopes peak 3 ∧ -A ∉ slopes peak 3 := by
  constructor
  · apply (range_iff regular compact 3 (A / 2)).mpr; left
    rw [← hA, abs_of_pos (by positivity : 0 < A / 2)]; linarith
  · intro h
    have H := (range_iff regular compact 3 (-A)).mp h
    rw [← hA, abs_neg, abs_of_pos hpos] at H
    exact H.elim (lt_irrefl A) (fun hh => signs hh.2)

-- For a zero kernel the two sign sets are empty: the endpoint exists and either sign condition
-- on an input is vacuous. This also tests the reverse implications of both endpoint criteria.
example (x : ℝ) : (0 : ℝ) ∈ slopes (fun _ => 0) x := by
  have hg : ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  have hs : HasCompactSupport (fun _ : ℝ => (0 : ℝ)) := by simp [HasCompactSupport]
  simpa using (attained_iff hg hs x).mpr (by simp)

example (h : Signal) (x : ℝ) : deriv (conv h.val (fun _ => 0)) x = 0 := by
  have hg : ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  have hs : HasCompactSupport (fun _ : ℝ => (0 : ℝ)) := by simp [HasCompactSupport]
  simpa using (equality_iff h.property.1 h.property.2 hg hs x).mpr (by simp)

-- Attaining the upper bound forces the reflected input to take the correct sign even at a
-- single prescribed point, not just almost everywhere.
example {g h : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (hh : Continuous h)
    (hb : ∀ t, |h t| ≤ 1) (x y : ℝ) (hy : deriv g y < 0)
    (he : deriv (conv h g) x = ∫ t, |deriv g t|) : h (x - y) = -1 :=
  ((equality_iff hh hb hg hs x).mp he).2 y hy
