/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.DomainOfConvergence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! Tests for `MathlibExt.SeveralComplexVariables.domainOfConvergence`.

* A polynomial (here the constant series `1`) converges absolutely everywhere, so its domain of
  convergence is all of `ℂⁿ`.
* In one variable, the geometric series `∑ z^k` converges absolutely exactly on the open unit disc,
  which is also its domain of convergence.
* In one variable, the series `∑ z^k / (k + 1)²` converges absolutely at `z = 1`, but `1` is not
  in its domain of convergence: the domain need not be all of `W`. -/

open MathlibExt.SeveralComplexVariables Filter Topology

namespace MathlibExtTest.Analysis.Complex.SeveralVariables.DomainOfConvergence

-- A polynomial: the constant series `1` has domain of convergence `ℂⁿ`.
example (n : ℕ) : domainOfConvergence (1 : MvPowerSeries (Fin n) ℂ) = Set.univ := by
  have hW : absConvergenceSet (1 : MvPowerSeries (Fin n) ℂ) = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true, mem_absConvergenceSet_iff]
    refine summable_of_ne_finset_zero (s := {0}) (fun α hα => ?_)
    rw [Finset.mem_singleton] at hα
    simp [MvPowerSeries.coeff_one, hα]
  rw [domainOfConvergence, hW, interior_univ]

-- The geometric series in one variable: `W` is the open unit disc.
example (z : Fin 1 → ℂ) :
    z ∈ absConvergenceSet (n := 1) (fun _ => 1) ↔ ‖z 0‖ < 1 := by
  have hw : ∀ α : Fin 1 →₀ ℕ, polyradiusWeight (fun j => ‖z j‖) α = ‖z 0‖ ^ α 0 := by
    intro α
    rw [polyradiusWeight, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_one]
  let e : (Fin 1 →₀ ℕ) ≃ ℕ := Finsupp.equivFunOnFinite.trans (Equiv.funUnique (Fin 1) ℕ)
  simp only [absConvergenceSet, Set.mem_ofPred_eq, HasL1Bound, hw]
  rw [← e.symm.summable_iff]
  change (Summable fun k : ℕ => ‖(1 : ℂ)‖ * ‖z 0‖ ^ k) ↔ _
  rw [norm_one]
  simp only [one_mul]
  rw [summable_geometric_iff_norm_lt_one, norm_norm]

-- The geometric series in one variable: the domain of convergence is the open unit disc.
example : domainOfConvergence (n := 1) (fun _ => 1) = {z | ‖z 0‖ < 1} := by
  have hW : absConvergenceSet (n := 1) (fun _ => 1) = {z | ‖z 0‖ < 1} := by
    ext z
    have hw : ∀ α : Fin 1 →₀ ℕ, polyradiusWeight (fun j => ‖z j‖) α = ‖z 0‖ ^ α 0 := by
      intro α
      rw [polyradiusWeight, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_one]
    let e : (Fin 1 →₀ ℕ) ≃ ℕ := Finsupp.equivFunOnFinite.trans (Equiv.funUnique (Fin 1) ℕ)
    simp only [absConvergenceSet, Set.mem_ofPred_eq, HasL1Bound, hw]
    rw [← e.symm.summable_iff]
    change (Summable fun k : ℕ => ‖(1 : ℂ)‖ * ‖z 0‖ ^ k) ↔ _
    rw [norm_one]
    simp only [one_mul]
    rw [summable_geometric_iff_norm_lt_one, norm_norm]
  unfold domainOfConvergence
  rw [hW]
  exact (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).interior_eq

-- `∑ z^k / (k + 1)²`: the point `1` lies in `W` but not in the domain of convergence.
example :
    (fun _ => (1 : ℂ)) ∈ absConvergenceSet (n := 1) (fun α => 1 / ((α 0 : ℂ) + 1) ^ 2) ∧
      (fun _ => (1 : ℂ)) ∉ domainOfConvergence (n := 1) (fun α => 1 / ((α 0 : ℂ) + 1) ^ 2) := by
  -- membership in `W` for a one-variable series with coefficients `c k`
  have mem_one : ∀ (c : ℕ → ℂ) (z : Fin 1 → ℂ),
      z ∈ absConvergenceSet (n := 1) (fun α => c (α 0)) ↔
        Summable fun k : ℕ => ‖c k‖ * ‖z 0‖ ^ k := by
    intro c z
    have hw : ∀ α : Fin 1 →₀ ℕ, polyradiusWeight (fun j => ‖z j‖) α = ‖z 0‖ ^ α 0 := by
      intro α
      rw [polyradiusWeight, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_one]
    let e : (Fin 1 →₀ ℕ) ≃ ℕ := Finsupp.equivFunOnFinite.trans (Equiv.funUnique (Fin 1) ℕ)
    simp only [absConvergenceSet, Set.mem_ofPred_eq, HasL1Bound, hw]
    rw [← e.symm.summable_iff]
    rfl
  have hc : ∀ k : ℕ, ‖(1 : ℂ) / ((k : ℂ) + 1) ^ 2‖ = 1 / ((k : ℝ) + 1) ^ 2 := by
    intro k
    rw [norm_div, norm_one, norm_pow]
    congr 2
    rw [show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  constructor
  · rw [mem_one (fun k => 1 / ((k : ℂ) + 1) ^ 2)]
    simp only [hc, norm_one, one_pow, mul_one]
    exact (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two) |>.congr
      (fun k => by push_cast; ring_nf)
  · intro hmem
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hmem)
    set r : ℝ := 1 + ε / 2
    have hr : 1 < r := by simp only [r]; linarith
    have hz : (fun _ => ((r : ℝ) : ℂ)) ∈
        absConvergenceSet (n := 1) (fun α => 1 / ((α 0 : ℂ) + 1) ^ 2) := by
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      simp only [r, Complex.dist_eq]
      push_cast
      rw [show (1 : ℂ) + ε / 2 - 1 = ((ε / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    rw [mem_one (fun k => 1 / ((k : ℂ) + 1) ^ 2)] at hz
    simp only [hc, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0 : ℝ) < r)] at hz
    have h0 := hz.tendsto_atTop_zero
    have hlim : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 / r ^ k) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 2 hr
    have hlim1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2 / r ^ k) atTop (𝓝 0) := by
      have h' := ((tendsto_add_atTop_iff_nat 1).2 hlim).const_mul r
      rw [mul_zero] at h'
      refine h'.congr (fun k => ?_)
      push_cast
      rw [pow_succ]
      field_simp
      ring
    have e1 := h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have e2 := hlim1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨k, hk1, hk2⟩ := (e1.and e2).exists
    have hrk : 0 < r ^ k := pow_pos (by linarith) k
    have hk0 : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
    rw [div_lt_one hrk] at hk2
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hk0] at hk1
    nlinarith

end MathlibExtTest.Analysis.Complex.SeveralVariables.DomainOfConvergence
