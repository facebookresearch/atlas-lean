/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Particle

/-!
# Uniform convergence of the drift and squared jump rates

The within-group squared jumps are expressed in terms of the bounded site drifts of `f`
and `f²`. Both this contribution and the selected part of the donor variance vanish.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {f g : ℝ → ℝ} (w θ σ ρ : ℝ)

/-- The empirical drift contribution `pairing (mutation σ f) ν` plus the group selection
term `w * θ * ρ * covariance ν f groupFitness` in the limit problem. -/
@[expose] public def drift (f : ℝ → ℝ) (ν : State) : ℝ :=
  pairing (mutation σ f) ν + w * θ * ρ * covariance ν f groupFitness

/-- Twice `w * θ` times the covariance of `f` with itself, the rate prescribed by the
limit problem for the bracket. -/
@[expose] public def varianceRate (f : ℝ → ℝ) (ν : State) : ℝ := 2 * w * θ * covariance ν f f

/-- Restricting `ProbabilityMeasure.continuous_integral_continuousMap` to tests on `[0,1]`
gives continuous pairing on the Lévy–Prokhorov state space. -/
public lemma continuous_pairing (hf : ContinuousOn f (Icc 0 1)) : Continuous (pairing f) := by
  let F : C(unitInterval, ℝ) := ⟨fun z => f z, hf.domRestrict⟩
  exact (ProbabilityMeasure.continuous_integral_continuousMap F).comp
    LevyProkhorov.continuous_toMeasure_probabilityMeasure

/-- The covariance of two tests continuous on `[0,1]` depends continuously on the state. -/
public lemma continuous_covariance (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) : Continuous (fun ν => covariance ν f g) := by
  exact (continuous_pairing (hf.mul hg)).sub ((continuous_pairing hf).mul (continuous_pairing hg))

/-- The limiting drift of a `C²` test on `[0,1]` is continuous. -/
public lemma continuous_drift (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    Continuous (drift w θ σ ρ f) := by
  exact (continuous_pairing (continuousOn_mutation hf σ)).add
    (continuous_const.mul (continuous_covariance hf.continuousOn continuousOn_id))

/-- The variance rate of a continuous test on `[0,1]` is continuous. -/
public lemma continuous_varianceRate (hf : ContinuousOn f (Icc 0 1)) :
    Continuous (varianceRate w θ f) := by
  exact continuous_const.mul (continuous_covariance hf hf)

variable {m n : ℕ → ℕ+}
    (hm : Tendsto (fun k => (m k : ℕ)) atTop atTop)
    (hn : Tendsto (fun k => (n k : ℕ)) atTop atTop)
    (hr : Tendsto (fun k => (n k : ℝ) / (m k : ℝ)) atTop (𝓝 θ))
    (hf : ContDiffOn ℝ 2 f (Icc 0 1))

include hn hf in
private lemma bounded_site : ∃ K : ℝ, 0 ≤ K ∧
    ∀ᶠ k in atTop, ∀ i, |siteDrift (n k) σ f i| ≤ K := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_mutation hf σ)
  refine ⟨1 + |A|, by positivity, ?_⟩
  filter_upwards [siteDrift_uniform hf σ hn 1 zero_lt_one] with k hk i
  have hi := hA _ (position (n k) i).property
  rw [Real.norm_eq_abs] at hi
  have h := abs_sub_le (siteDrift (n k) σ f i) (mutation σ f (position (n k) i)) 0
  simp only [sub_zero] at h
  exact h.trans (add_le_add (hk i) (hi.trans (le_abs_self A)))

private lemma small_mul {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (K ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ y : ℝ, |y| ≤ K → |a k * y| ≤ ε := by
  have h : Tendsto (fun k => |a k| * K) atTop (𝓝 0) := by simpa using ha.abs.mul_const K
  filter_upwards [h.eventually (gt_mem_nhds hε)] with k hk y hy
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans (le_of_lt hk)

include hn hr hf in
/-- For `C²` tests on `[0,1]`, if `n` tends to infinity and `n/m → θ`, the accelerated
drift converges to the limiting drift evaluated at the empirical state, uniformly over
configurations. -/
public theorem drift_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x : Configuration (m k) (n k),
      |accelerated w σ ρ (obs f) x - drift w θ σ ρ f (empirical (m k) (n k) x)| ≤ ε := by
  have hc : ContinuousOn groupFitness (Icc 0 1) := continuousOn_id
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_covariance hf.continuousOn hc).continuousOn
  have hlim : Tendsto (fun k => w * ((n k : ℝ) / (m k : ℝ) - θ) * ρ) atTop (𝓝 0) := by
    simpa using ((hr.sub_const θ).const_mul w).mul_const ρ
  have he : 0 < ε / 2 := by positivity
  filter_upwards [small_mul hlim A _ he, siteDrift_uniform hf σ hn _ he] with k ha hd x
  have h₁ := ha _ (by simpa only [Real.norm_eq_abs] using hA (empirical (m k) (n k) x) (mem_univ _))
  have h₂ : |(𝔼 i, siteDrift (n k) σ f (x i)) - pairing (mutation σ f) (empirical (m k) (n k) x)| ≤
      ε / 2 := by
    change |(𝔼 i, siteDrift (n k) σ f (x i)) - obs (mutation σ f) x| ≤ _
    rw [obs_eq, ← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans
      (Finset.expect_le Finset.univ_nonempty fun i _ => hd (x i))
  rw [drift_eq, drift, abs_le]
  rw [abs_le] at h₁ h₂
  constructor <;> linarith only [h₁, h₂]

include hn hf in
private lemma centered_bound : ∃ K : ℝ, ∀ᶠ k in atTop, ∀ i,
    |siteDrift (n k) σ (fun z => f z ^ 2) i -
      2 * f (position (n k) i) * siteDrift (n k) σ f i| ≤ K := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B, _, hb⟩ := bounded_site σ hn hf
  obtain ⟨C, _, hc⟩ := bounded_site σ hn (hf.pow 2)
  refine ⟨C + 2 * A * B, ?_⟩
  filter_upwards [hb, hc] with k hk hk' i
  refine (abs_sub _ _).trans (add_le_add (hk' i) ?_)
  rw [abs_mul, abs_mul, abs_of_pos two_pos]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (by simpa using hA _ (position (n k) i).property) zero_le_two) (hk i) (abs_nonneg _)
    (mul_nonneg zero_le_two ((norm_nonneg _).trans (hA _ (position (n k) i).property)))

include hf in
private lemma donor_bound : ∃ K : ℝ, ∀ (p q : ℕ+) (x : Configuration p q),
    |𝔼 i, 𝔼 j, (position q (x i) : ℝ) * (f (position q (x i)) - f (position q (x j))) ^ 2| ≤ K := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  simp only [Real.norm_eq_abs] at hA
  refine ⟨(A + A) ^ 2, fun p q x => (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun i _ => (Finset.abs_expect_le _ _).trans
      (Finset.expect_le Finset.univ_nonempty fun j _ => ?_))⟩
  rw [abs_mul, abs_of_nonneg (position q (x i)).property.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) (position q (x i)).property.2).trans ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
    (hA _ (position q (x i)).property) (hA _ (position q (x j)).property))) _

include hm hn hr hf in
/-- For `C²` tests on `[0,1]`, if both sizes tend to infinity and `n/m → θ`, the
accelerated squared jump rate approaches the limiting variance rate evaluated at the
empirical state, uniformly over all configurations. -/
public theorem jumpSquare_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x : Configuration (m k) (n k),
      |jumpSquare w σ ρ f x - varianceRate w θ f (empirical (m k) (n k) x)| ≤ ε := by
  obtain ⟨A, hA⟩ := centered_bound σ hn hf
  obtain ⟨B, hB⟩ := donor_bound hf
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_covariance hf.continuousOn hf.continuousOn).continuousOn
  have hinv : Tendsto (fun k => (m k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm)
  have hsel : Tendsto (fun k => w * ((n k : ℝ) / (m k : ℝ)) * (ρ / (m k : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv] using (hr.const_mul w).mul (hinv.const_mul ρ)
  have hres : Tendsto (fun k => 2 * w * ((n k : ℝ) / (m k : ℝ) - θ)) atTop (𝓝 0) := by
    simpa using (hr.sub_const θ).const_mul (2 * w)
  have he : 0 < ε / 3 := by positivity
  filter_upwards [hA, small_mul hinv A _ he, small_mul hsel B _ he, small_mul hres C _ he]
    with k ha h₁ h₂ h₃ x
  have ha' := h₁ _ ((Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty (fun i _ => ha (x i))))
  have hb' := h₂ _ (hB _ _ x)
  have hc' := h₃ _ (by
    simpa only [Real.norm_eq_abs] using hC (empirical (m k) (n k) x) (mem_univ _))
  rw [jumpSquare_eq, varianceRate, abs_le, div_eq_mul_inv _ (m k : ℝ)]
  rw [abs_le] at ha' hb' hc'
  constructor <;> linarith only [ha', hb', hc']

end Domains.Biology.PopulationGenetics.TwoScaleSelection
