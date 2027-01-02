/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.WeightedMass

/-! # A strict mass estimate for the gain remaining after one smooth free step -/

open MeasureTheory Set Filter Topology
open Domains.Biology.CancerGenomics.DriftDivisionThreshold

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section
local notation "P" => lebesguePoisson

variable {u g : LabelledConfig → ℝ} {G : DaughterDensity} {σ α m r : ℝ}

/-- The signed weighted integral, used on data integrable against the weight. -/
@[expose] public def weightedMass (σ α : ℝ) (u : LabelledConfig → ℝ) : ℝ :=
  ∫ γ, weight σ α γ * u γ ∂P

/-- Nonnegative symmetric data up to null sets, integrable both with and without the weight. -/
public structure PositiveData (σ α : ℝ) (u : LabelledConfig → ℝ) : Prop where
  /-- Ordinary integrability. -/
  integrable : Integrable u P
  /-- Weighted integrability. -/
  weighted : Integrable (weight σ α * u) P
  /-- Nonnegativity almost everywhere. -/
  nonneg : ∀ᵐ γ ∂P, 0 ≤ u γ
  /-- Sectorwise permutation invariance almost everywhere. -/
  symm : SymmetricAE u

/-- The total gain from the two inflows, with the death rate on the death term only. -/
@[expose] public def inflow (G : DaughterDensity) (m : ℝ) (u : LabelledConfig → ℝ)
    (γ : LabelledConfig) : ℝ := m * deathInflow u γ + divisionInflow G.density u γ

/-- For every positive death rate `m` there are `α, σ > 0` with
`σ + meanOffspring G.cycleLaw α < 1`. Above the extinction threshold we can take `α = m`. -/
public theorem choose_parameters (G : DaughterDensity) (hm : 0 < m) :
    ∃ α σ : ℝ, 0 < α ∧ 0 < σ ∧ σ + meanOffspring G.cycleLaw α < 1 ∧
      (G.extinctionThreshold < m → α = m) := by
  have h : ∃ α, 0 < α ∧ meanOffspring G.cycleLaw α < 1 ∧
      (G.extinctionThreshold < m → α = m) := by
    by_cases hs : G.extinctionThreshold < m
    · exact ⟨m, hm, (G.extinctionThreshold_spec.2.2 m hm.le).mp hs, fun _ => rfl⟩
    have := G.isProbabilityMeasure_cycleLaw
    have ht := tendsto_meanOffspring_atTop G.cycleLaw_Iic_zero
    obtain ⟨a, ha, hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (ht.eventually (gt_mem_nhds zero_lt_one))).exists
    exact ⟨a, ha, hb, fun h' => (hs h').elim⟩
  obtain ⟨a, ha, hb, hc⟩ := h
  exact ⟨a, (1 - meanOffspring G.cycleLaw a) / 2, ha, by linarith, by linarith, hc⟩

private theorem scalar_estimate {Wg Wk Wx N Z B d : ℝ} (hz : 0 ≤ Z) (hn : 0 ≤ N) (hb : 0 ≤ B)
    (hm : 0 < m) (hs : 0 < σ) (hd : σ + d < 1) (hα : 0 ≤ α) (hr : α ≤ r)
    (hw : Z ≤ Wx) (h : Wg - Wk = r * Wx + m * σ * N + (m - α) * Z + (1 - σ - d) * B) :
    min σ (1 - σ - d) * (m * N + B) ≤ Wg - Wk ∧
    (α = m → r * Wx + Wk ≤ Wg) := by
  have hmN := mul_nonneg hm.le hn
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left σ (1 - σ - d)) hmN
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right σ (1 - σ - d)) hb
  constructor
  · rw [h, mul_add]
    have ha : 0 ≤ α * Wx + (m - α) * Z := by
      nlinarith [mul_nonneg hm.le hz, mul_le_mul_of_nonneg_left hw hα]
    nlinarith [mul_le_mul_of_nonneg_right hr (hz.trans hw)]
  · intro he
    rw [he] at h
    nlinarith [mul_nonneg hs.le hmN, mul_nonneg (show 0 ≤ 1 - σ - d by linarith) hb]

private theorem trace_integrable (hu : CoreData u) : Integrable (traceDensity u) P := by
  have hr := hu.regular (Filter.EventuallyEq.refl (ae P) u)
  have hl : LineData u (firstPartial u) := hr.hasLinePrimitive
  exact (hl.balance hu.integrable hr.bySize_firstPartial).1

private theorem inflow_pos (G : DaughterDensity) (hm : 0 < m) (hp : ∀ γ, 0 ≤ u γ) :
    ∀ γ, 0 ≤ inflow G m u γ := by
  intro γ
  refine add_nonneg (mul_nonneg hm.le (integral_nonneg fun _ => hp _)) ?_
  obtain ⟨_ | _ | k, x⟩ := γ
  · exact le_rfl
  · exact le_rfl
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (G.nonneg _ _) (hp _)

private theorem inflow_data (G : DaughterDensity) (hm : 0 < m) (σ : ℝ) (hα : 0 < α)
    (hu : CoreData u) (hp : ∀ γ, 0 ≤ u γ) :
    PositiveData σ α (inflow G m u) ∧ (∫ γ, inflow G m u γ ∂P) =
      m * (∫ γ, bySize u γ ∂P) + ∫ γ, traceDensity u γ ∂P := by
  obtain ⟨hd, ed⟩ := death_mass (FiniteSectors.size hu.cutoff hu.integrable)
  obtain ⟨hi, ei⟩ := division_integral G (trace_integrable hu)
  have hc : FiniteSectors (inflow G m u) := by
    obtain ⟨⟨N, hN⟩, ⟨M, hM⟩⟩ := hu.gain_cutoff G
    refine ⟨max N M, fun n hn x => ?_⟩
    simp [inflow, hN n (max_le_iff.mp hn).1, hM n (max_le_iff.mp hn).2]
  have hs : SymmetricLabels (inflow G m u) := by
    intro k e x
    simp only [inflow, hu.symm.death k e x, hu.symm.division G.density k e x]
  have hj : Integrable (inflow G m u) P := (hd.const_mul m).add hi
  refine ⟨⟨hj, hc.weighted hj σ hα.le, ae_of_all _ (inflow_pos G hm hp), hs.ae⟩, ?_⟩
  unfold inflow
  rw [integral_add (hd.const_mul m) hi, integral_const_mul, ed, ei]

private theorem free_balance (G : DaughterDensity) (m r σ : ℝ) (hα : 0 < α)
    (hg : CoreData g) (hu : CoreData u) (hi : PositiveData σ α (inflow G m u))
    (he : ∀ᵐ γ ∂P, r * u γ - generatorApply G m u γ = g γ - inflow G m u γ) :
    weightedMass σ α g - weightedMass σ α (inflow G m u) =
      r * weightedMass σ α u + m * σ * (∫ γ, bySize u γ ∂P) +
      (m - α) * (∫ γ, exponentialPart α u γ ∂P) +
      (1 - σ - meanOffspring G.cycleLaw α) * ∫ γ, traceDensity u γ ∂P := by
  let w := weight σ α
  have hc : Integrable (fun γ => w γ * inflow G m u γ) P := hi.weighted
  have hu' := (hu.integrable_weight σ hα.le).const_mul r
  have hg' := hg.integrable_weight σ hα.le
  have heq : (fun γ => weight σ α γ * generatorApply G m u γ) =ᵐ[P]
      (fun γ => r * (w γ * u γ) - (w γ * g γ - w γ * inflow G m u γ)) := by
    filter_upwards [he] with γ hγ
    unfold w
    linear_combination -weight σ α γ * hγ
  have hb := hu.weighted_balance G m σ hα.le
  have hgc : Integrable (fun γ => w γ * g γ - w γ * inflow G m u γ) P := hg'.sub hc
  rw [integral_congr_ae heq, integral_sub hu' hgc, integral_const_mul,
    integral_sub hg' hc] at hb
  unfold weightedMass
  unfold w at hb
  linarith

/-- For positive `m, α, σ` with `σ + meanOffspring G.cycleLaw α < 1` and `r ≥ α`,
a nonnegative core input `g` admits a nonnegative core step `u`. The residual agrees almost
everywhere with the gain of `u`, which satisfies `PositiveData`. The drop in weighted mass
from `g` to the gain bounds the gain's mass times `min σ (1 - σ - meanOffspring G.cycleLaw α)`.
When `α = m`, it also bounds `r` times the weighted mass of `u`. -/
public theorem paid_step (hm : 0 < m) (hα : 0 < α) (hσ : 0 < σ)
    (hd : σ + meanOffspring G.cycleLaw α < 1) (hr : α ≤ r)
    (hg : CoreData g) (hp : ∀ γ, 0 ≤ g γ) :
    ∃ u, CoreData u ∧ (∀ γ, 0 ≤ u γ) ∧ PositiveData σ α (inflow G m u) ∧
      (∀ᵐ γ ∂P, r * u γ - generatorApply G m u γ = g γ - inflow G m u γ) ∧
      min σ (1 - σ - meanOffspring G.cycleLaw α) * (∫ γ, inflow G m u γ ∂P) ≤
        weightedMass σ α g - weightedMass σ α (inflow G m u) ∧
      (α = m → r * weightedMass σ α u + weightedMass σ α (inflow G m u) ≤ weightedMass σ α g) := by
  obtain ⟨u, hu, hu', h⟩ := hg.free_step hp (hα.trans_le hr) hm.le
  obtain ⟨hi, hi'⟩ := inflow_data G hm σ hα hu hu'
  have he : ∀ᵐ γ ∂P, r * u γ - generatorApply G m u γ = g γ - inflow G m u γ := by
    filter_upwards [ae_mem_orthant] with γ hγ
    rw [← h γ.1 γ.2 hγ]
    simp only [generatorApply, inflow]
    ring
  refine ⟨u, hu, hu', hi, he, ?_⟩
  rw [hi']
  apply scalar_estimate _ _ _ hm hσ hd hα.le hr _ (free_balance G m r σ hα hg hu hi he)
  · exact integral_nonneg fun γ => mul_nonneg (Finset.sum_nonneg fun _ _ =>
      (Real.exp_pos _).le) (hu' γ)
  · exact integral_nonneg fun γ => mul_nonneg (Nat.cast_nonneg _) (hu' γ)
  · exact integral_nonneg fun _ => hu' _
  · refine integral_mono (hu.exponential α) (hu.integrable_weight σ hα.le) fun γ => ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (hu' γ)

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
