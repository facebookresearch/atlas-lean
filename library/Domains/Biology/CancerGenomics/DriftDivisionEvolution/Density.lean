/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Core
public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.SymmetricSpace

/-! # Approximation by nonnegative core functions in the weighted integral -/

open MeasureTheory Set Filter Topology

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section

local notation "P" => lebesguePoisson

variable {u : LabelledConfig → ℝ} {σ α ε : ℝ}

/-- Multiplying an integrable function supported in finitely many sectors by the weight
preserves integrability when `α ≥ 0`. -/
public theorem FiniteSectors.weighted (h : FiniteSectors u) (hi : Integrable u P)
    (σ : ℝ) (hα : 0 ≤ α) : Integrable (weight σ α * u) P := by
  obtain ⟨N, hN⟩ := h
  refine integrable_of_cutoff ⟨N, fun n hn x => by simp [hN n hn]⟩ ?_
  intro n
  simpa only [Pi.mul_apply, mul_comm] using
    integrable_mul_weight ((integrable_sectors.mp hi).1 n) σ hα

/-- `FiniteSectors.weighted` for a core function, with `α ≥ 0` and any size coefficient. -/
public theorem CoreData.integrable_weight (hu : CoreData u) (σ : ℝ) (hα : 0 ≤ α) :
    Integrable (fun γ => weight σ α γ * u γ) P :=
  FiniteSectors.weighted hu.cutoff hu.integrable σ hα

private theorem approx_one (σ : ℝ) (hα : 0 ≤ α) (hu : Integrable u P)
    (hp : ∀ᵐ γ ∂P, 0 ≤ u γ) (hs : SymmetricAE u) (he : 0 < ε) (k : ℕ) :
    ∃ g : (Fin k → ℝ) → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ (e : Equiv.Perm (Fin k)) x, g (x ∘ e) = g x) ∧
      (k.factorial : ℝ)⁻¹ * (∫ x, |weight σ α ⟨k, x⟩ * (u ⟨k, x⟩ - g x)| ∂sector k) ≤ ε := by
  let C := 1 + |1 + σ * k| + (k : ℝ)
  have hc : 0 < C := by unfold C; positivity
  have hk := (integrable_sectors.mp hu).1 k
  obtain ⟨g, hd, hg, hpos, hsym, hε⟩ := smooth_sector_approx hk (ae_sectors.mp hp k) (hs k)
    (div_pos he (show 0 < (k.factorial : ℝ)⁻¹ * C by positivity))
  refine ⟨g, hd, hg, hpos, hsym, ?_⟩
  have hi : Integrable (fun x => u ⟨k, x⟩ - g x) (sector k) :=
    hk.sub (hd.continuous.integrable_of_hasCompactSupport hg)
  have hw : Integrable (fun x => weight σ α ⟨k, x⟩ * (u ⟨k, x⟩ - g x)) (sector k) := by
    simpa only [mul_comm] using integrable_mul_weight hi σ hα
  have hb := (lt_div_iff₀' (show 0 < (k.factorial : ℝ)⁻¹ * C by positivity)).mp hε
  rw [mul_assoc, ← integral_const_mul] at hb
  refine le_trans (mul_le_mul_of_nonneg_left (integral_mono_ae hw.abs
    (hi.abs.const_mul C) ?_) (by positivity)) hb.le
  filter_upwards [weight_bound σ hα k] with x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private theorem approx_finite (σ : ℝ) (hα : 0 ≤ α) (hu : Integrable u P)
    (hp : ∀ᵐ γ ∂P, 0 ≤ u γ) (hs : SymmetricAE u) (he : 0 < ε) (N : ℕ) :
    ∃ g, CoreData g ∧ (∀ γ, 0 ≤ g γ) ∧ (∀ n ≥ N, ∀ x, g ⟨n, x⟩ = 0) ∧
      (∑ k ∈ Finset.range N,
        sectorIntegral (fun γ => |weight σ α γ * (u γ - g γ)|) k) ≤ ε := by
  let δ := ε / (N + 1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  choose f hf hc hpos hsym hδ using approx_one σ hα hu hp hs hd
  let g : LabelledConfig → ℝ := fun γ => if γ.1 < N then f γ.1 γ.2 else 0
  have hz (n) (hn : N ≤ n) (x) : g ⟨n, x⟩ = 0 := by simp [g, hn.not_gt]
  have hg : CoreData g := by
    refine ⟨?_, ⟨N, hz⟩, ?_, ?_⟩
    · intro k e x
      simp [g, hsym]
    · intro k
      by_cases h : k < N
      · simpa only [g, ite_eq_left h] using hf k
      · simp only [g, ite_eq_right h]; exact contDiff_const
    · intro k
      by_cases h : k < N
      · simpa only [g, ite_eq_left h] using hc k
      · simp only [g, ite_eq_right h]; exact HasCompactSupport.zero
  refine ⟨g, hg, fun γ => ?_, hz, ?_⟩
  · unfold g
    split
    · exact hpos _ _
    · exact le_rfl
  refine (Finset.sum_le_card_nsmul _ _ δ (fun i hi => ?_)).trans ?_
  · simpa only [sectorIntegral, g, ite_eq_left (Finset.mem_range.mp hi)] using hδ i
  · rw [Finset.card_range, nsmul_eq_mul]
    have hb : ((N : ℝ) + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
    linarith

/-- For integrable data that are nonnegative and symmetric almost everywhere, finite absolute
weighted integral and `α ≥ 0` yield nonnegative core approximations in that integral. -/
public theorem approx_weighted (hα : 0 ≤ α) (hu : Integrable u P)
    (hw : Integrable (fun γ => weight σ α γ * u γ) P)
    (hp : ∀ᵐ γ ∂P, 0 ≤ u γ) (hs : SymmetricAE u) (he : 0 < ε) :
    ∃ g, CoreData g ∧ (∀ γ, 0 ≤ g γ) ∧ (∫ γ, |weight σ α γ * (u γ - g γ)| ∂P) < ε := by
  let a := sectorIntegral (fun γ => |weight σ α γ * u γ|)
  obtain ⟨N, hN⟩ := ((tendsto_sum_nat_add a).eventually (gt_mem_nhds (half_pos he))).exists
  obtain ⟨g, hg, hg', hz, hδ⟩ := approx_finite σ hα hu hp hs (half_pos he) N
  refine ⟨g, hg, hg', ?_⟩
  let e (γ : LabelledConfig) := |weight σ α γ * (u γ - g γ)|
  have hi : Integrable e P := by
    simpa only [e, Pi.sub_apply, mul_sub] using (hw.sub (hg.integrable_weight σ hα)).abs
  have ht := hasSum_sectors hi
  have heq (n : ℕ) : sectorIntegral e (n + N) = a (n + N) := by
    simp only [a, sectorIntegral, e, hz (n + N) (Nat.le_add_left _ _), sub_zero]
  change (∫ γ, e γ ∂P) < ε
  rw [← ht.tsum_eq, ← ht.summable.sum_add_tsum_nat_add N]
  simp only [heq]
  exact (add_lt_add_of_le_of_lt hδ hN).trans_eq (add_halves ε)

/-- Every integrable function that is nonnegative and symmetric almost everywhere admits
nonnegative core approximations in the unweighted integral of the absolute error. -/
public theorem approx_unweighted (hu : Integrable u P) (hp : ∀ᵐ γ ∂P, 0 ≤ u γ)
    (hs : SymmetricAE u) (he : 0 < ε) :
    ∃ g, CoreData g ∧ (∀ γ, 0 ≤ g γ) ∧ (∫ γ, |u γ - g γ| ∂P) < ε := by
  have hw (γ) : weight (-1) 0 γ = 1 := by simp [weight]
  have hi : Integrable (fun γ => weight (-1) 0 γ * u γ) P := by simpa only [hw, one_mul] using hu
  simpa only [hw, one_mul] using approx_weighted le_rfl hu hi hp hs he

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
