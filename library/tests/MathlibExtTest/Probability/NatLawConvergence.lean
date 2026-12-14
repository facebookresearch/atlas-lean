/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import MathlibExt.Probability.NatLawConvergence

@[expose] public section

namespace MathlibExt.Probability.NatLawConvergenceTests

open Filter Topology
open MathlibExt.Probability.NatLawConvergence
open MathlibExt.Probability.TotalVariationDistance (totalVariationDist)

/-- A point mass gives mass one at its point and zero elsewhere. -/
theorem mass_pure_self : mass (PMF.pure 3) 3 = 1 := by simp [mass]

theorem mass_pure_ne : mass (PMF.pure 3) 2 = 0 := by simp [mass, PMF.pure_apply]

/-- The distribution function of a point mass jumps from `0` to `1` at the point. -/
theorem cdf_pure_before : cdf (PMF.pure 2) 1 = 0 := by
  simp [cdf, mass, Finset.sum_range_succ, PMF.pure_apply]

theorem cdf_pure_at : cdf (PMF.pure 2) 2 = 1 := by
  simp [cdf, mass, Finset.sum_range_succ, PMF.pure_apply]

/-- A law is at distance `0` from itself. -/
theorem totalVariationDist_self (p : PMF ℕ) :
    totalVariationDist p.toMeasure p.toMeasure = 0 := by
  simpa [mass] using (tendsto_cdf_mass_totalVariationDist_tfae (fun _ => p) p).1 0

/-- Two different point masses are at distance `1`. -/
theorem totalVariationDist_pure_zero_one :
    totalVariationDist (PMF.pure 0).toMeasure (PMF.pure 1).toMeasure = 1 := by
  have h := (tendsto_cdf_mass_totalVariationDist_tfae (fun _ => PMF.pure 0) (PMF.pure 1)).1 0
  have hs : ∑' k, |mass (PMF.pure 0) k - mass (PMF.pure 1) k| = 2 := by
    rw [tsum_eq_sum (s := {0, 1})]
    · simp [mass, PMF.pure_apply]
      norm_num
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [mass, PMF.pure_apply, hk.1, hk.2]
  rw [h, hs]
  norm_num

/-- A constant sequence of laws satisfies the criteria for its own law, so its distribution
functions converge uniformly. -/
theorem constant_sequence_uniform (q : PMF ℕ) :
    TendstoUniformly (fun (_ : ℕ) k => cdf q k) (cdf q) atTop :=
  (((tendsto_cdf_mass_totalVariationDist_tfae (fun _ => q) q).2.2)
    fun _ => tendsto_const_nhds).1

/-- The law of `n`: mass `1 / (n + 1)` at `1` and the rest at `0`. -/
noncomputable def lawAtOne (n : ℕ) : PMF ℕ :=
  PMF.ofFinset (fun k => if k = 0 then 1 - ((n : ENNReal) + 1)⁻¹
      else if k = 1 then ((n : ENNReal) + 1)⁻¹ else 0) {0, 1}
    (by
      have hx : ((n : ENNReal) + 1)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by simp)
      simp [tsub_add_cancel_of_le hx])
    (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      simp [ha.1, ha.2])

theorem mass_lawAtOne_zero (n : ℕ) : mass (lawAtOne n) 0 = 1 - 1 / ((n : ℝ) + 1) := by
  have hx : ((n : ENNReal) + 1)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 le_add_self
  have h : lawAtOne n 0 = 1 - ((n : ENNReal) + 1)⁻¹ := by simp [lawAtOne, PMF.ofFinset_apply]
  have hn : ((n : ENNReal) + 1).toReal = (n : ℝ) + 1 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]
    simp
  rw [mass, h, ENNReal.toReal_sub_of_le hx ENNReal.one_ne_top, ENNReal.toReal_inv, hn]
  simp [one_div]

theorem mass_lawAtOne_one (n : ℕ) : mass (lawAtOne n) 1 = 1 / ((n : ℝ) + 1) := by
  have h : lawAtOne n 1 = ((n : ENNReal) + 1)⁻¹ := by simp [lawAtOne, PMF.ofFinset_apply]
  have hn : ((n : ENNReal) + 1).toReal = (n : ℝ) + 1 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]
    simp
  rw [mass, h, ENNReal.toReal_inv, hn]
  simp [one_div]

theorem mass_lawAtOne_of_ne {k : ℕ} (h0 : k ≠ 0) (h1 : k ≠ 1) (n : ℕ) :
    mass (lawAtOne n) k = 0 := by
  simp [mass, lawAtOne, PMF.ofFinset_apply, h0, h1]

/-- A non-constant sequence of laws, `(1 - 1 / (n + 1)) δ₀ + (1 / (n + 1)) δ₁`, converges to the
point mass at `0`: the masses converge pointwise, so the distribution functions converge
uniformly. -/
theorem lawAtOne_uniform :
    TendstoUniformly (fun n k => cdf (lawAtOne n) k) (cdf (PMF.pure 0)) atTop := by
  have hmass : ∀ k, Tendsto (fun n => mass (lawAtOne n) k) atTop (𝓝 (mass (PMF.pure 0) k)) := by
    intro k
    have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    by_cases h0 : k = 0
    · subst h0
      have e : mass (PMF.pure 0) 0 = 1 := by simp [mass]
      rw [e]
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).congr
        fun n => (mass_lawAtOne_zero n).symm
      simpa using this
    · by_cases h1 : k = 1
      · subst h1
        have e : mass (PMF.pure 0) 1 = 0 := by simp [mass, PMF.pure_apply]
        rw [e]
        exact hz.congr fun n => (mass_lawAtOne_one n).symm
      · have e : mass (PMF.pure 0) k = 0 := by simp [mass, PMF.pure_apply, h0]
        rw [e]
        exact (tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (mass_lawAtOne_of_ne h0 h1 n).symm
  exact (((tendsto_cdf_mass_totalVariationDist_tfae lawAtOne (PMF.pure 0)).2.2) hmass).1

end MathlibExt.Probability.NatLawConvergenceTests
