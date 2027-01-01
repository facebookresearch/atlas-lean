/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import MathlibExt.Analysis.FunctionalAnalysis.LpMultiplicationOperator

/-!
# Bounded division away from the unit interval

For a complex parameter outside `[0, 1]`, the shifted coordinate multiplier on complex
`L²([0, 1])` has a bounded inverse given by pointwise division.
-/

public section

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace MathlibExt.Analysis.FunctionalAnalysis.LpMultiplicationOperator

/-- **Bounded division away from the unit interval.** On complex $L^2([0,1],dx)$ with Lebesgue
measure, let $M$ be multiplication by the coordinate and $I$ the identity operator. Let
$z \in \mathbb C$ lie outside the real interval $[0,1]$. There is a $\delta > 0$ such that
$|x-z| \ge \delta$ for every $x \in [0,1]$. The operator $M-zI$ is bijective and has a bounded
linear inverse sending each $g$ in this space to $x \mapsto g(x)/(x-z)$ almost everywhere.

Source: [J. K. Hunter and B. Nachtergaele, *Applied Analysis*
(§9.2, Example 9.5 and (9.4), p. 219) (not read; unverified)][hunter2001applied]. -/
lemma lpMulCLM_unitInterval_bounded_division (z : ℂ) (hz : z ∉ Complex.ofReal '' I) :
    let φ : I → ℂ := fun x => (x : ℝ)
    let hφ : MemLp φ ∞ volume :=
      (Complex.continuous_ofReal.comp continuous_subtype_val).memLp_top_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) volume
    let M := lpMulCLM φ hφ
    let T := M - z • 1
    (∃ δ : ℝ, 0 < δ ∧ ∀ x : I, δ ≤ ‖φ x - z‖) ∧ Function.Bijective T ∧ T.IsInvertible ∧
      ∀ g : Lp ℂ 2 (volume : Measure I), ⇑(T.inverse g) =ᵐ[volume] fun x => g x / (φ x - z) := by
  intro φ hφ M T
  have hne (x : I) : φ x - z ≠ 0 := sub_ne_zero.mpr fun hx => hz ⟨x, x.2, hx⟩
  have hc : Continuous φ := Complex.continuous_ofReal.comp continuous_subtype_val
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (hc.sub (continuous_const (y := z))).norm.continuousOn
  have hpos := norm_pos_iff.mpr (hne a)
  have hbound (x : I) : ‖φ a - z‖ ≤ ‖φ x - z‖ := ha (mem_univ x)
  have hout : z ∉ spectrum ℂ M := by
    unfold M
    rw [spectrum_lpMulCLM, not_mem_essentialRange_iff]
    refine ⟨_, hpos, ?_⟩
    have hempty : φ ⁻¹' Metric.ball z ‖φ a - z‖ = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact (hbound x).not_gt (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
    rw [hempty, measure_empty]
  -- The spectrum uses `z • 1 - M`, whereas the stated inverse is for `M - z • 1`.
  rw [spectrum.notMem_iff, IsUnit.sub_iff, Algebra.algebraMap_eq_smul_one] at hout
  have hT : T.IsInvertible := ⟨ContinuousLinearEquiv.unitsEquiv ℂ _ hout.unit, rfl⟩
  refine ⟨⟨_, hpos, hbound⟩, hT.bijective, hT, ?_⟩
  intro g
  let f := T.inverse g
  have hg : M f - z • f = g := hT.self_apply_inverse g
  filter_upwards [Lp.coeFn_sub (M f) (z • f), lpMulCLM_apply hφ f, Lp.coeFn_smul z f]
    with x hsub hm hs
  change f x = g x / (φ x - z)
  rw [eq_div_iff (hne x), mul_comm, sub_mul, ← hg, hsub, Pi.sub_apply, hs, Pi.smul_apply,
    smul_eq_mul]
  exact congrArg (· - z * f x) hm.symm

end MathlibExt.Analysis.FunctionalAnalysis.LpMultiplicationOperator
