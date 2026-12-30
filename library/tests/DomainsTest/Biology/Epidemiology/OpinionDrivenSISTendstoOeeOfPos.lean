/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.OpinionDrivenSISTendstoOeeOfPos
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Tests for bistable convergence to the risk-seeking equilibrium

The concrete instance has `β̄ = 1`, `δ = 1 / 16`, `τ_x = 1`, `k_p = 2`,
`k_x = 1 / 6`, and `u_0 = 1 / 2`, with second threshold `β̄* = 1 / 12`.
Its root function has exactly one zero on each side of zero. A forward solution
from `![1 / 2, 1 / 2]` converges to its positive opinionated equilibrium, and
is eventually within every positive distance of that equilibrium.

## Main results

* `DomainsTest.Biology.Epidemiology.OpinionDrivenSISTendstoOeeOfPos.roots_exist_concrete`:
  exactly two roots for the concrete parameters.
* `DomainsTest.Biology.Epidemiology.OpinionDrivenSISTendstoOeeOfPos.tendsto_oee_concrete`:
  a concrete forward trajectory converges to the positive opinionated equilibrium.
* `DomainsTest.Biology.Epidemiology.OpinionDrivenSISTendstoOeeOfPos.eventually_close_concrete`:
  eventual closeness of that trajectory to its equilibrium.

## References

* M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard, *Opinion-driven risk
  perception and reaction in SIS epidemics*, 2025 American Control Conference (ACC) (2025),
  4998–5003, https://doi.org/10.23919/acc63710.2025.11107837; preprint arXiv:2410.12993
  (numbering as in the preprint).
-/

namespace DomainsTest.Biology.Epidemiology.OpinionDrivenSISTendstoOeeOfPos

open Set Filter Topology Real
open Domains.Biology.Epidemiology.OpinionDrivenSIS
open WantedExt.Biology.Epidemiology.OpinionDrivenSISWanted (tendsto_oee_of_pos)
open MathlibExt.Analysis.ODE (IsForwardSolution)

private noncomputable def testParams : Params := ⟨1, 1 / 16, 1, 2, 1 / 6, 1 / 2⟩

private theorem testParams_betaStar : testParams.betaStar = 1 / 12 := by
  norm_num [testParams, Params.betaStar]

private theorem artanh_derivative {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt artanh (1 / (1 - x ^ 2)) x := by
  have h1 : 1 - x ≠ 0 := by linarith [hx.2]
  have h2 : (1 + x) / (1 - x) ≠ 0 := (div_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'
  have hd := (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).div
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) h1).log h2
  have he : artanh =ᶠ[𝓝 x] (fun y : ℝ => (1 / 2 : ℝ) * log ((1 + y) / (1 - y))) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩
  dsimp at hd
  have h3 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  convert (hd.const_mul (1 / 2)).congr_of_eventuallyEq he using 1
  have h4 : 1 + x ≠ 0 := by linarith [hx.1]
  field_simp [h1, h3, h4]
  ring

private theorem artanh_gap {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    2 * x ^ 3 / 3 ≤ x / (1 - x ^ 2) - artanh x := by
  let f := fun y : ℝ => y / (1 - y ^ 2) - artanh y - 2 * y ^ 3 / 3
  have hd (y : ℝ) (hy : y ∈ Ioo (-1) 1) :
      HasDerivAt f (2 * y ^ 2 / (1 - y ^ 2) ^ 2 - 2 * y ^ 2) y := by
    have hn : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    convert (((hasDerivAt_id y).div ((hasDerivAt_const y (1 : ℝ)).sub
      (hasDerivAt_pow 2 y)) hn).sub (artanh_derivative hy)).sub
      (((hasDerivAt_pow 3 y).const_mul 2).div_const 3) using 1
    · ext z
      rfl
    · dsimp
      field_simp
      ring
  have hm : MonotoneOn f (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · intro y hy
      exact (hd y ⟨by linarith [hy.1], hy.2⟩).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      exact (hd y ⟨by linarith [hy.1], hy.2⟩).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      rw [(hd y ⟨by linarith [hy.1], hy.2⟩).deriv]
      have hsq : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
      have hdpos : 0 < (1 - y ^ 2) ^ 2 := sq_pos_of_pos (by linarith)
      rw [sub_nonneg, le_div_iff₀ hdpos]
      nlinarith [sq_nonneg y, sq_nonneg (y ^ 2), mul_nonneg (sq_nonneg y)
        (show 0 ≤ 1 - (1 - y ^ 2) ^ 2 by nlinarith [sq_nonneg y])]
  have h := hm (show (0 : ℝ) ∈ Ico 0 1 by norm_num) ⟨h0, h1⟩ h0
  simp only [f, zero_div, artanh_zero, sub_zero] at h
  linarith

private noncomputable def A (x : ℝ) := (artanh x / x - x ^ 2 / 6 - 1 / 2) / 2

private theorem A_derivative {x : ℝ} (hx : x ∈ Ioo (-1) 1) (hx0 : x ≠ 0) :
    HasDerivAt A (((x / (1 - x ^ 2) - artanh x) / x ^ 2 - x / 3) / 2) x := by
  convert (((artanh_derivative hx).div (hasDerivAt_id x) hx0).sub
    ((hasDerivAt_pow 2 x).div_const 6)).sub_const (1 / 2) |>.div_const 2 using 1
  · rfl
  · dsimp
    ring

private theorem A_derivative_lower {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    x / 6 ≤ ((x / (1 - x ^ 2) - artanh x) / x ^ 2 - x / 3) / 2 := by
  have hg := artanh_gap h0.le h1
  have hs : 0 < x ^ 2 := sq_pos_of_pos h0
  have hb : 2 * x / 3 ≤ (x / (1 - x ^ 2) - artanh x) / x ^ 2 := by
    rw [le_div_iff₀ hs]
    nlinarith
  linarith

private theorem root_formula (x : ℝ) :
    testParams.rootFunction x = A x + (1 / 16) / (1 + x) - 1 := by
  simp only [testParams, Params.rootFunction, Params.opinionNullcline, A]
  ring

private theorem root_derivative {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt testParams.rootFunction
      ((((x / (1 - x ^ 2) - artanh x) / x ^ 2 - x / 3) / 2) -
        (1 / 16) / (1 + x) ^ 2) x := by
  have hn : 1 + x ≠ 0 := by linarith [hx.1]
  convert ((A_derivative ⟨by linarith [hx.1], hx.2⟩ hx.1.ne').add
    ((hasDerivAt_const x (1 / 16 : ℝ)).div
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)) hn)).sub_const 1 using 1
  · ext y
    exact root_formula y
  · dsimp
    ring

private theorem root_strictMono : StrictMonoOn testParams.rootFunction (Ioo (1 / 2 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
  · intro x hx
    exact (root_derivative ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(root_derivative ⟨by linarith [hx.1], hx.2⟩).deriv]
    have ha := A_derivative_lower (show 0 < x by linarith [hx.1]) hx.2
    have hd : 0 < (1 + x) ^ 2 := sq_pos_of_pos (by linarith [hx.1])
    have hb : (1 / 16 : ℝ) / (1 + x) ^ 2 ≤ 1 / 16 := by
      rw [div_le_iff₀ hd]
      nlinarith [hx.1]
    linarith [hx.1]

private theorem root_neg_small {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) :
    testParams.rootFunction x < 0 := by
  have hsq : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have ha := artanh_div_le_one_div_one_sub_sq hx.1.ne'
    (show |x| < 1 by rw [abs_of_pos hx.1]; linarith [hx.2])
  have hb : (1 : ℝ) / (1 - x ^ 2) ≤ 4 / 3 := by
    rw [div_le_iff₀ hsq]
    nlinarith [hx.1, hx.2]
  have hc : (1 / 16 : ℝ) / (1 + x) ≤ 1 / 16 := by
    rw [div_le_iff₀ (show 0 < 1 + x by linarith [hx.1])]
    linarith [hx.1]
  rw [root_formula]
  dsimp [A]
  nlinarith [sq_nonneg x]

private theorem reflected_formula (x : ℝ) :
    testParams.rootFunction (-x) = A x + (1 / 16) / (1 - x) - 1 := by
  rw [root_formula]
  simp only [A, artanh_neg_eq_neg_artanh, neg_div_neg_eq, neg_sq]
  ring

private theorem reflected_derivative {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => testParams.rootFunction (-x))
      ((((x / (1 - x ^ 2) - artanh x) / x ^ 2 - x / 3) / 2) +
        (1 / 16) / (1 - x) ^ 2) x := by
  have hn : 1 - x ≠ 0 := by linarith [hx.2]
  convert ((A_derivative ⟨by linarith [hx.1], hx.2⟩ hx.1.ne').add
    ((hasDerivAt_const x (1 / 16 : ℝ)).div
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) hn)).sub_const 1 using 1
  · ext y
    exact reflected_formula y
  · dsimp
    ring

private theorem reflected_strictMono :
    StrictMonoOn (fun x => testParams.rootFunction (-x)) (Ioo (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
  · intro x hx
    exact (reflected_derivative hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(reflected_derivative hx).deriv]
    have ha := A_derivative_lower hx.1 hx.2
    have hb : 0 < (1 / 16 : ℝ) / (1 - x) ^ 2 :=
      div_pos (by norm_num) (sq_pos_of_ne_zero (by linarith [hx.2]))
    linarith [hx.1]

/-- The concrete parameters have exactly two opinionated roots, one on each side of zero. -/
theorem roots_exist_concrete :
    ∃ xm ∈ Ioo (-1 : ℝ) 0, ∃ xp ∈ Ioo (0 : ℝ) 1,
      testParams.opinionatedRoots = {xm, xp} := by
  have hδ : 0 < testParams.delta := by norm_num [testParams]
  have hu1 : testParams.u0 < 1 := by norm_num [testParams]
  have hA : 1 < testParams.kp + testParams.u0 := by norm_num [testParams]
  have hβs : testParams.betaStar < testParams.beta := by
    rw [testParams_betaStar]
    norm_num [testParams]
  obtain ⟨xm, hxm, hm⟩ := exists_mem_opinionatedRoots_neg testParams hδ hu1 hA hβs
  obtain ⟨xp, hxp, hp⟩ := exists_mem_opinionatedRoots_pos testParams hδ hu1 hA hβs
  have hlarge {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hr : testParams.rootFunction x = 0) :
      1 / 2 < x := by
    by_contra h
    have hn := root_neg_small ⟨hx.1, le_of_not_gt h⟩
    rw [hr] at hn
    exact lt_irrefl _ hn
  refine ⟨xm, hxm, xp, hxp, ?_⟩
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hxi, hx0, hr⟩
    rcases lt_or_gt_of_ne hx0 with hn | hp0
    · have he : -x = -xm := reflected_strictMono.injOn
        ⟨by linarith, by linarith [hxi.1]⟩ ⟨by linarith [hxm.2], by linarith [hxm.1]⟩
        (by simp only [neg_neg, hr, hm.2.2])
      have he' : x = xm := neg_injective he
      simp only [mem_insert_iff, mem_singleton_iff]
      exact Or.inl he'
    · have he : x = xp := root_strictMono.injOn
        ⟨hlarge ⟨hp0, hxi.2⟩ hr, hxi.2⟩ ⟨hlarge hxp hp.2.2, hxp.2⟩
        (by rw [hr, hp.2.2])
      simp only [mem_insert_iff, mem_singleton_iff]
      exact Or.inr he
  · intro hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hm
    · exact hp

/-- A forward trajectory from `![1 / 2, 1 / 2]` converges to the positive opinionated
root's equilibrium for the concrete parameters. -/
theorem tendsto_oee_concrete :
    ∃ xp ∈ Ioo (0 : ℝ) 1, ∃ z : ℝ → Fin 2 → ℝ,
      z 0 = ![1 / 2, 1 / 2] ∧ IsForwardSolution testParams.field z ∧
        Tendsto z atTop (𝓝 (testParams.oee xp)) := by
  obtain ⟨xm, hxm, xp, hxp, hroots⟩ := roots_exist_concrete
  have hinit : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ stateSquare := by
    simp only [stateSquare, mem_Icc, Pi.le_def]
    constructor <;> intro i <;> fin_cases i <;> norm_num
  obtain ⟨z, hz0, hz, -⟩ := exists_isForwardSolution testParams
    (by norm_num [testParams]) (by norm_num [testParams]) hinit
  refine ⟨xp, hxp, z, hz0, hz, ?_⟩
  refine tendsto_oee_of_pos testParams (by norm_num [testParams]) (by norm_num [testParams])
    (by norm_num [testParams]) (by norm_num [testParams]) (by norm_num [testParams])
    (by norm_num [testParams]) (by norm_num [testParams]) (by norm_num [testParams]) ?_ ?_
    (by linarith [hxm.2, hxp.1]) hroots hz ?_ ?_
  · rw [testParams_betaStar]
    norm_num [testParams]
  · rw [testParams_betaStar]
    norm_num
  · rw [hz0]
    norm_num
  · rw [hz0]
    norm_num

/-- A concrete forward trajectory is eventually within every positive distance of its
risk-seeking equilibrium. -/
theorem eventually_close_concrete {ε : ℝ} (hε : 0 < ε) :
    ∃ xp ∈ Ioo (0 : ℝ) 1, ∃ z : ℝ → Fin 2 → ℝ,
      z 0 = ![1 / 2, 1 / 2] ∧ IsForwardSolution testParams.field z ∧
        ∃ T, ∀ t, T ≤ t → dist (z t) (testParams.oee xp) < ε := by
  obtain ⟨xp, hxp, z, hz0, hz, ht⟩ := tendsto_oee_concrete
  exact ⟨xp, hxp, z, hz0, hz, Metric.tendsto_atTop.mp ht ε hε⟩

end DomainsTest.Biology.Epidemiology.OpinionDrivenSISTendstoOeeOfPos
