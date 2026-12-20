/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.RegularSolutionConvexity

/-!
# Tests for regular-solution convexity

## Main results

With positive Boltzmann constant, temperature and charge magnitude,
`DomainsTest.Chemistry.RegularSolutionConvexity.subcritical_comparisons` checks strict
convexity and chemical-potential and voltage comparisons between distinct interior fillings.
`DomainsTest.Chemistry.RegularSolutionConvexity.interior_curvature` checks the first
derivative, second derivative and minimum curvature away from half filling.
`DomainsTest.Chemistry.RegularSolutionConvexity.critical_curvature` checks strict convexity
and zero and positive curvature at and away from half filling at the threshold.
`DomainsTest.Chemistry.RegularSolutionConvexity.critical_zero_iff` specializes the unique
zero-curvature characterization.
`DomainsTest.Chemistry.RegularSolutionConvexity.supercritical_instability` checks nearby
negative curvature, nonconvexity and failure of both chemical-potential monotonicities
and strict voltage decrease.
`DomainsTest.Chemistry.RegularSolutionConvexity.critical_temperature` checks free-energy
convexity above and nonconvexity below a positive critical temperature.

Source: M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare (2014),
Lecture 11, §§1.2 and 1.4, Eqs. (1)–(4) and (8),
https://ocw.mit.edu/courses/chemical-engineering/10-626-electrochemical-energy-systems-spring-2014/.

Source: M. Z. Bazant, *Theory of Chemical Kinetics and Charge Transfer Based on Nonequilibrium
Thermodynamics*, Acc. Chem. Res. 46 (2013), 1144–1160, discussion after Eq. (60) in
https://arxiv.org/abs/1208.1587v5, https://doi.org/10.1021/ar300145c.
-/

namespace DomainsTest.Chemistry.RegularSolutionConvexity

open Set Filter
open scoped Topology
open Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation

private theorem subcritical_comparisons :
    StrictConvexOn ℝ (Icc 0 1) (freeEnergy 1 1 1) ∧
    chemPot 1 1 1 (1 / 4) < chemPot 1 1 1 (3 / 4) ∧
    5 - chemPot 1 1 1 (3 / 4) / 2 < 5 - chemPot 1 1 1 (1 / 4) / 2 := by
  have h := Domains.Chemistry.regularSolution_convexity_threshold 1 1 1 5 2
    (by norm_num) (by norm_num) (by norm_num)
  have hm := h.2.2.2.1.mp (by norm_num)
  have hv := h.2.2.2.2.1.mp (by norm_num)
  refine ⟨h.2.2.2.2.2.1 (by norm_num), ?_, ?_⟩
  · exact hm (by norm_num) (by norm_num) (by norm_num)
  · exact hv (by norm_num) (by norm_num) (by norm_num)

private theorem interior_curvature :
    HasDerivAt (freeEnergy 1 1 1) (chemPot 1 1 1 (1 / 4)) (1 / 4) ∧
    deriv (deriv (freeEnergy 1 1 1)) (1 / 4) = 10 / 3 ∧
    2 ≤ deriv (deriv (freeEnergy 1 1 1)) (1 / 4) := by
  have h := Domains.Chemistry.regularSolution_convexity_threshold 1 1 1 5 2
    (by norm_num) (by norm_num) (by norm_num)
  have hd := h.1 (1 / 4) (by norm_num)
  refine ⟨hd.1, ?_, ?_⟩
  · convert hd.2 using 1
    norm_num
  · have hmin := (isMinOn_iff.mp h.2.1.2.2) (1 / 4) (by norm_num)
    rw [h.2.1.2.1] at hmin
    convert hmin using 1
    norm_num

private theorem critical_curvature :
    StrictConvexOn ℝ (Icc 0 1) (freeEnergy 2 1 1) ∧
    deriv (deriv (freeEnergy 2 1 1)) (1 / 2) = 0 ∧
    0 < deriv (deriv (freeEnergy 2 1 1)) (1 / 4) := by
  have h := Domains.Chemistry.regularSolution_convexity_threshold 2 1 1 5 2
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h.2.2.2.2.2.1 (by norm_num), ?_, ?_⟩
  · exact (h.2.2.2.2.2.2.1 (by norm_num) (1 / 2) (by norm_num)).mpr rfl
  · rw [(h.1 (1 / 4) (by norm_num)).2]
    norm_num

private theorem critical_zero_iff (x : ℝ) (hx : x ∈ Ioo 0 1) :
    deriv (deriv (freeEnergy 2 1 1)) x = 0 ↔ x = 1 / 2 := by
  have h := Domains.Chemistry.regularSolution_convexity_threshold 2 1 1 5 2
    (by norm_num) (by norm_num) (by norm_num)
  exact h.2.2.2.2.2.2.1 (by norm_num) x hx

private theorem supercritical_instability :
    (∀ᶠ x : ℝ in 𝓝 (1 / 2), x ∈ Ioo 0 1 ∧ deriv (deriv (freeEnergy 3 1 1)) x < 0) ∧
    ¬ ConvexOn ℝ (Icc 0 1) (freeEnergy 3 1 1) ∧
    ¬ MonotoneOn (chemPot 3 1 1) (Ioo 0 1) ∧
    ¬ AntitoneOn (chemPot 3 1 1) (Ioo 0 1) ∧
    ¬ StrictMonoOn (chemPot 3 1 1) (Ioo 0 1) ∧
    ¬ StrictAntiOn (fun x ↦ 5 - chemPot 3 1 1 x / 2) (Ioo 0 1) := by
  have h := Domains.Chemistry.regularSolution_convexity_threshold 3 1 1 5 2
    (by norm_num) (by norm_num) (by norm_num)
  have hi := h.2.2.2.2.2.2.2.1 (by norm_num)
  refine ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, ?_, ?_⟩
  · intro hm
    have ht := h.2.2.2.1.mpr hm
    norm_num at ht
  · intro hv
    have ht := h.2.2.2.2.1.mpr hv
    norm_num at ht

private theorem critical_temperature :
    ConvexOn ℝ (Icc 0 1) (freeEnergy 6 2 2) ∧
    ¬ ConvexOn ℝ (Icc 0 1) (freeEnergy 6 2 1) := by
  have hc := Domains.Chemistry.regularSolution_convexity_threshold 6 2 1 5 2
    (by norm_num) (by norm_num) (by norm_num)
  have hh := Domains.Chemistry.regularSolution_convexity_threshold 6 2 2 5 2
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hh.2.2.1.mp ((hh.2.2.2.2.2.2.2.2 (by norm_num)).mpr (by norm_num)), ?_⟩
  intro hconv
  have ht := (hc.2.2.2.2.2.2.2.2 (by norm_num)).mp (hc.2.2.1.mpr hconv)
  norm_num at ht

end DomainsTest.Chemistry.RegularSolutionConvexity
