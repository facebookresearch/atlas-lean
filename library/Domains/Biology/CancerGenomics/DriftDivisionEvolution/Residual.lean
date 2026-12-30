/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Weights

/-!
# Approximate range on the positive cone

Before each free step, approximate the remaining gain in the weighted integral. Spend half
of the remaining error allowance on this approximation. Unless the new residual is small,
the strict mass estimate decreases the budget by a fixed positive amount, so only finitely
many steps are needed. No regularity of the gains is required.
-/

open MeasureTheory Set Filter
open Domains.Biology.CancerGenomics.DriftDivisionThreshold

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section
local notation "P" => lebesguePoisson

variable {u v : LabelledConfig → ℝ} {x y : StateSpace} {G : DaughterDensity} {σ α m r ε : ℝ}

/-- Positive data have nonnegative weighted mass for `σ ≥ 0`. -/
public theorem PositiveData.mass_nonneg (hu : PositiveData σ α u) (hs : 0 ≤ σ) :
    0 ≤ weightedMass σ α u := by
  apply integral_nonneg_of_ae
  filter_upwards [hu.nonneg] with γ hγ
  exact mul_nonneg (zero_le_one.trans (one_le_weight hs α γ)) hγ

/-- Null modifications do not change the weighted integral. -/
public theorem weightedMass_congr (σ α : ℝ) (he : u =ᵐ[P] v) :
    weightedMass σ α u = weightedMass σ α v := by
  apply integral_congr_ae
  filter_upwards [he] with γ hγ using congrArg (weight σ α γ * ·) hγ

/-- The conditions on positive data are invariant under almost everywhere equality. -/
public theorem PositiveData.congr (hu : PositiveData σ α u) (he : u =ᵐ[P] v) :
    PositiveData σ α v := by
  refine ⟨hu.integrable.congr he, hu.weighted.congr (EventuallyEq.rfl.mul he), ?_, hu.symm.congr he⟩
  filter_upwards [hu.nonneg, he] with γ hγ h using hγ.trans_eq h

/-- The sum of positive data in `L¹` is positive data, and weighted mass is additive. -/
public theorem PositiveData.add (hx : PositiveData σ α x) (hy : PositiveData σ α y) :
    PositiveData σ α (x + y : StateSpace) ∧
      weightedMass σ α (x + y : StateSpace) = weightedMass σ α x + weightedMass σ α y := by
  have h : PositiveData σ α ((x : LabelledConfig → ℝ) + (y : LabelledConfig → ℝ)) := by
    refine ⟨hx.integrable.add hy.integrable, ?_, ?_, ?_⟩
    · rw [mul_add]
      exact hx.weighted.add hy.weighted
    · filter_upwards [hx.nonneg, hy.nonneg] with γ h k using add_nonneg h k
    · intro k e
      filter_upwards [hx.symm k e, hy.symm k e] with z hz hz' using congrArg₂ (· + ·) hz hz'
  refine ⟨h.congr (Lp.coeFn_add x y).symm, ?_⟩
  rw [weightedMass_congr σ α (Lp.coeFn_add x y)]
  unfold weightedMass
  simp only [Pi.add_apply, mul_add]
  exact integral_add hx.weighted hy.weighted

/-- The right side of the resolvent equation for a pair in the ambient product space. -/
@[expose] public def rhs (r : ℝ) (p : StateSpace × StateSpace) : StateSpace := r • p.1 - p.2

private theorem smooth_input (hy : PositiveData σ α y) (hs : 0 < σ) (ha : 0 < α) (he : 0 < ε) :
    ∃ g : StateSpace, ∃ u, CoreData u ∧ (∀ γ, 0 ≤ u γ) ∧ (g : LabelledConfig → ℝ) =ᵐ[P] u ∧
      ‖y - g‖ < ε ∧ weightedMass σ α u ≤ weightedMass σ α y + ε := by
  obtain ⟨u, hu, hp, ha'⟩ := approx_weighted ha.le hy.integrable hy.weighted hy.nonneg hy.symm he
  have hi := memLp_one_iff_integrable.mpr hu.integrable
  let g : StateSpace := hi.toLp u
  have hg : (g : LabelledConfig → ℝ) =ᵐ[P] u := hi.coeFn_toLp
  have hw := hu.integrable_weight σ ha.le
  have hy' : Integrable (fun γ => weight σ α γ * y γ) P := hy.weighted
  have hd : Integrable (fun γ => weight σ α γ * (y γ - u γ)) P := by
    simp only [mul_sub]
    exact hy'.sub hw
  refine ⟨g, u, hu, hp, hg, ?_, ?_⟩
  · rw [L1.norm_eq_integral_norm]
    refine lt_of_le_of_lt (integral_mono_ae (L1.integrable_coeFn (y - g)).norm hd.abs ?_) ha'
    filter_upwards [Lp.coeFn_sub y g, hg] with γ h h'
    have h1 := one_le_weight hs.le α γ
    simp only [Real.norm_eq_abs, h, Pi.sub_apply, h', abs_mul, abs_of_nonneg (zero_le_one.trans h1)]
    exact le_mul_of_one_le_left (abs_nonneg _) h1
  · have hb := abs_integral_le_integral_abs.trans_lt ha'
    simp only [mul_sub] at hb
    rw [integral_sub hy' hw] at hb
    unfold weightedMass
    linarith [(abs_lt.mp hb).1]

private theorem replace_gain (hm : 0 < m) (ha : 0 < α) (hs : 0 < σ)
    (hd : σ + meanOffspring G.cycleLaw α < 1) (hr : α ≤ r)
    (hy : PositiveData σ α y) (he : 0 < ε) :
    ∃ p ∈ coreGraph G m, ∃ z : StateSpace, PositiveData σ α p.1 ∧ PositiveData σ α z ∧
      ‖y - (rhs r p + z)‖ < ε ∧
      weightedMass σ α z + min σ (1 - σ - meanOffspring G.cycleLaw α) * ‖z‖ ≤
        weightedMass σ α y + ε ∧
      (α = m → r * weightedMass σ α p.1 + weightedMass σ α z ≤ weightedMass σ α y + ε) := by
  obtain ⟨g, f, hf, hf', hg, herr, hw⟩ := smooth_input hy hs ha he
  obtain ⟨u, hu, hp, hi, hres, hc, hb⟩ := paid_step hm ha hs hd hr hf hf'
  obtain ⟨p, hmem, hp₁, hp₂⟩ := hu.exists_pair G hm
  have hu' : PositiveData σ α u :=
    ⟨hu.integrable, hu.integrable_weight σ ha.le, ae_of_all _ hp, hu.symm.ae⟩
  have hz' := memLp_one_iff_integrable.mpr hi.integrable
  let z : StateSpace := hz'.toLp _
  have hz : (z : LabelledConfig → ℝ) =ᵐ[P] inflow G m u := hz'.coeFn_toLp
  have hz₀ := hi.congr hz.symm
  have hnorm : ‖z‖ = ∫ γ, inflow G m u γ ∂P := by
    rw [IsPositive.norm_eq_mass hz₀.nonneg, mass_eq]
    exact integral_congr_ae hz
  have heq : rhs r p + z = g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (rhs r p) z, Lp.coeFn_sub (r • p.1) p.2, Lp.coeFn_smul r p.1,
      hp₁, hp₂, hz, hg, hres] with γ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    rw [h₁, Pi.add_apply, rhs, h₂, Pi.sub_apply, h₃, Pi.smul_apply, smul_eq_mul, h₄, h₅,
      h₆, h₇, h₈, sub_add_cancel]
  refine ⟨p, hmem, z, hu'.congr hp₁.symm, hz₀, by rwa [heq], ?_⟩
  rw [weightedMass_congr σ α hz, hnorm, weightedMass_congr σ α hp₁]
  exact ⟨by linarith, fun h => (hb h).trans hw⟩

private theorem finite_steps (hm : 0 < m) (ha : 0 < α) (hs : 0 < σ)
    (hd : σ + meanOffspring G.cycleLaw α < 1) (hr : α ≤ r) {τ : ℝ}
    (n : ℕ) (hy : PositiveData σ α y) (he : 0 < ε)
    (hn : weightedMass σ α y + ε < n * (min σ (1 - σ - meanOffspring G.cycleLaw α) * τ)) :
    ∃ p ∈ coreGraph G m, PositiveData σ α p.1 ∧ ‖y - rhs r p‖ < ε + τ ∧
      (α = m → r * weightedMass σ α p.1 ≤ weightedMass σ α y + ε) := by
  induction n generalizing y ε with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hn
    linarith [hy.mass_nonneg hs.le]
  | succ n ih =>
    obtain ⟨p, hp, z, hx, hz, he₁, hc, hb⟩ := replace_gain hm ha hs hd hr hy (half_pos he)
    by_cases hsmall : ‖z‖ < τ
    · refine ⟨p, hp, hx, ?_, fun h => ?_⟩
      · have h := norm_sub_le_norm_sub_add_norm_sub y (rhs r p + z) (rhs r p)
        rw [add_sub_cancel_left] at h
        linarith
      · linarith [hb h, hz.mass_nonneg hs.le]
    have hlarge := mul_le_mul_of_nonneg_left (not_lt.mp hsmall)
      (show 0 ≤ min σ (1 - σ - meanOffspring G.cycleLaw α) from le_min hs.le (by linarith))
    rw [Nat.cast_succ, add_mul, one_mul] at hn
    obtain ⟨q, hq, hx', he₂, hb'⟩ := ih hz (half_pos he) (by linarith)
    obtain ⟨hplus, heq⟩ := hx.add hx'
    refine ⟨p + q, (coreGraph G m).add_mem hp hq, hplus, ?_, fun h => ?_⟩
    · have heq' : y - rhs r (p + q) = (y - (rhs r p + z)) + (z - rhs r q) := by
        simp only [rhs, Prod.fst_add, Prod.snd_add, smul_add]
        abel
      rw [heq']
      exact (norm_add_le _ _).trans_lt (by linarith)
    · change r * weightedMass σ α (p.1 + q.1 : StateSpace) ≤ _
      rw [heq, mul_add]
      linarith [hb h, hb' h]

/-- For `m, α, σ > 0`, `σ + meanOffspring G.cycleLaw α < 1`, and `r ≥ α`, any `PositiveData`
input `y` can be approximated in `L¹` within any `ε > 0` by the resolvent right side of a
closed core graph pair whose first component satisfies `PositiveData`. When `α = m`, `r` times
the weighted mass of this component is at most the weighted mass of `y` plus `ε`. -/
public theorem approximate_range (hm : 0 < m) (ha : 0 < α) (hs : 0 < σ)
    (hd : σ + meanOffspring G.cycleLaw α < 1) (hr : α ≤ r)
    (hy : PositiveData σ α y) (he : 0 < ε) :
    ∃ p ∈ coreGraph G m, PositiveData σ α p.1 ∧ ‖y - rhs r p‖ < ε ∧
      (α = m → r * weightedMass σ α p.1 ≤ weightedMass σ α y + ε) := by
  have hc : 0 < min σ (1 - σ - meanOffspring G.cycleLaw α) * (ε / 2) :=
    mul_pos (lt_min hs (by linarith)) (half_pos he)
  obtain ⟨n, hn⟩ := exists_nat_gt ((weightedMass σ α y + ε / 2) /
    (min σ (1 - σ - meanOffspring G.cycleLaw α) * (ε / 2)))
  obtain ⟨p, hp, hx, hy', hb⟩ := finite_steps (τ := ε / 2) hm ha hs hd hr n hy (half_pos he)
    ((div_lt_iff₀ hc).mp hn)
  rw [add_halves] at hy'
  exact ⟨p, hp, hx, hy', fun h => (hb h).trans (by linarith)⟩

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
