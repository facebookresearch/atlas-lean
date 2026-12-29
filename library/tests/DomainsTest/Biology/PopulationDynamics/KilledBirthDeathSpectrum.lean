/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.KilledBirthDeathSpectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Tests for the spectrum of a killed birth–death process

The theorem is applied to the birth rate `2 x` with the death rates `x (1 + x)` and
`x (1 + x ^ 2)`, both with equilibrium `1`. The first is a logistic process: the two parts of the
limit set agree away from `0`, so the eigenvalues are asymptotically double. In the second the
slopes at the two fixed points are `2` and `1`, so the limits are `0, 1, 2, 2, 3, 4, 4, …`: the
value `0` comes only from the equilibrium, odd values only from extinction, and positive even
values from both.
-/

namespace DomainsTest.Biology.PopulationDynamics.KilledBirthDeathSpectrum

open Filter MeasureTheory Set
open scoped Topology
open WantedExt.Biology.KilledBirthDeathSpectrumWanted

/-- One differentiation step for iterated derivatives on `[0, ∞)`. -/
private theorem iterated_step {f g g' : ℝ → ℝ} {n : ℕ}
    (h : ∀ x ∈ Ici (0 : ℝ), iteratedDerivWithin n f (Ici 0) x = g x)
    (hg : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (g' x) x) :
    ∀ x ∈ Ici (0 : ℝ), iteratedDerivWithin (n + 1) f (Ici 0) x = g' x := by
  intro x hx
  rw [iteratedDerivWithin_succ, derivWithin_congr h (h x hx)]
  exact (hg x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)

private theorem differentiableOn_of_eq {F g g' : ℝ → ℝ} (h : ∀ x ∈ Ici (0 : ℝ), F x = g x)
    (hg : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (g' x) x) : DifferentiableOn ℝ F (Ici 0) := fun x hx =>
  ((hg x hx).differentiableAt.differentiableWithinAt).congr h (h x hx)

/-- The theorem for birth rate `2 x` and death rate `x D(x)` with equilibrium `1`. All the
standing assumptions are verified from elementary properties of `D`. -/
private theorem spectrum_of_perCapita (D D' D'' : ℝ → ℝ) (hD : ∀ x, HasDerivAt D (D' x) x)
    (hD' : ∀ x, HasDerivAt D' (D'' x) x) (h0 : D 0 = 1) (h1 : D 1 = 2) (h1' : 0 < D' 1)
    (hmono : StrictMonoOn D (Ici 0)) (hlow : ∀ x ≥ 0, x ≤ D x) (hup : ∀ x ≥ 1, D x ≤ 1 + x ^ 2)
    (hbound : ∀ x > 0, D' x ≤ D x)
    (hthird : ∃ C, ∀ x ≥ 0, (1 + x ^ 2) * |(D'' x * D x - D' x * D' x) / D x ^ 2| ≤ C)
    (ρ : ℕ → ℕ → ℝ) (η : ℕ → ℝ)
    (hρ : ∀ K : ℕ, 0 < K →
      IsKilledEigenvalueEnumeration (fun x => 2 * x) (fun x => x * D x) K (ρ K))
    (hη : IsLimitEnumeration (D' 1) 1 η) (j : ℕ) :
    Tendsto (fun K => ρ K j) atTop (𝓝 (η j)) := by
  have hpos : ∀ x ≥ 0, 1 ≤ D x := fun x hx => by
    rw [← h0]; exact hmono.monotoneOn (mem_Ici.mpr le_rfl) hx hx
  have hpos' : ∀ x ≥ 0, 0 < D x := fun x hx => one_pos.trans_le (hpos x hx)
  have hdb : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 2 * x) 2 x := fun x => by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hdd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x * D x) (D x + x * D' x) x := fun x => by
    have h2 := (hasDerivAt_id x).mul (hD x)
    exact (h2.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hB : (fun x : ℝ => if x = 0 then (2 : ℝ) else 2 * x / x) = fun _ => 2 := by
    ext x; by_cases h : x = 0 <;> simp [h]
  have hDD : (fun x : ℝ => if x = 0 then (1 : ℝ) else x * D x / x) = D := by
    ext x
    by_cases h : x = 0
    · simp [h, h0]
    · simp only [h, ite_false]; field_simp
  have hDc : Continuous D := continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
  have hDtop : Tendsto D atTop atTop :=
    tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono hlow) tendsto_id
  -- the potential and its derivatives
  set L : ℝ → ℝ := fun s => Real.log (D s / 2) with hL
  have hLd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt L (D' x / D x) x := fun x hx => by
    have h2 := ((hD x).div_const 2).log (by have := hpos' x hx; positivity)
    have h3 : D x ≠ 0 := (hpos' x hx).ne'
    refine h2.congr_deriv ?_
    field_simp
  have hLd2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x => D' x / D x)
      ((D'' x * D x - D' x * D' x) / D x ^ 2) x := fun x hx =>
    (hD' x).div (hD x) (hpos' x hx).ne'
  have hpot : potential (fun x => 2 * x) (fun x => x * D x) 1 =
      fun x => ∫ s in (1 : ℝ)..x, L s := by
    ext x
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s hs _
    have hs' : s ≠ 0 := hs
    simp only [hL]
    congr 1
    field_simp
  have hpotd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (potential (fun x => 2 * x) (fun x => x * D x) 1) (L x) x := fun x hx => by
    rw [hpot]
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hLd x hx).continuousAt
    · refine ContinuousOn.intervalIntegrable fun s hs => (hLd s ?_).continuousAt.continuousWithinAt
      exact (le_min zero_le_one hx).trans (uIcc_subset_Icc ⟨min_le_left _ _, le_max_left _ _⟩
        ⟨min_le_right _ _, le_max_right _ _⟩ hs).1
    · exact (Real.measurable_log.comp (hDc.div_const 2).measurable).stronglyMeasurable
        |>.stronglyMeasurableAtFilter
  have i0 : ∀ x ∈ Ici (0 : ℝ), iteratedDerivWithin 0
      (potential (fun x => 2 * x) (fun x => x * D x) 1) (Ici 0) x =
        potential (fun x => 2 * x) (fun x => x * D x) 1 x := fun x _ => by
    rw [iteratedDerivWithin_zero]
  have i1 := iterated_step i0 hpotd
  have i2 := iterated_step i1 hLd
  have i3 := iterated_step i2 hLd2
  have hlogx : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hinv : Tendsto (fun x : ℝ => Real.log 2 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine eigenvalues_tendsto (fun x => 2 * x) (fun x => x * D x) 1 2 1 ρ η (by simp) (by simp)
    (fun x hx => by have : x ≠ 0 := ne_of_gt hx; field_simp; norm_num)
    (fun x hx => by
      have h2 : x ≠ 0 := ne_of_gt hx
      have h3 := hpos' x (le_of_lt hx)
      field_simp; exact h3) ?_ ?_ ?_ ?_ ?_ (hdb 0).hasDerivWithinAt ?_ ⟨one_pos, one_lt_two⟩
    one_pos (by simp [h1]) ?_ ?_ ?_ ⟨1, ?_⟩ ?_ ?_ ?_ ?_ ?_ hρ ?_ j
  · intro m _
    rw [hB]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [show iteratedDerivWithin m (fun _ : ℝ => (2 : ℝ)) (Ici 0) = fun _ => 0 from by
        ext x; rw [iteratedDerivWithin_const]; simp [hm.ne']]
      exact differentiableOn_const _
  · intro m hm
    rw [hDD]
    have j0 : ∀ x ∈ Ici (0 : ℝ), iteratedDerivWithin 0 D (Ici 0) x = D x := fun x _ => by
      rw [iteratedDerivWithin_zero]
    interval_cases m
    · exact differentiableOn_of_eq j0 fun x _ => hD x
    · exact differentiableOn_of_eq (iterated_step j0 fun x _ => hD x) fun x _ => hD' x
  · intro x hx y hy _
    have h2 : x ≠ 0 := ne_of_gt hx
    have h3 : y ≠ 0 := ne_of_gt hy
    simp [h2, h3]
  · intro x hx y hy hxy
    have h2 : x ≠ 0 := ne_of_gt hx
    have h3 : y ≠ 0 := ne_of_gt hy
    simpa [h2, h3] using
      hmono.monotoneOn (le_of_lt hx : (0 : ℝ) ≤ x) (le_of_lt hy : (0 : ℝ) ≤ y) hxy
  · refine (tendsto_const_nhds (x := (2 : ℝ)).div_atTop hDtop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp
  · simpa [h0] using (hdd 0).hasDerivWithinAt (s := Ici 0)
  · intro x hx h
    refine hmono.injOn (le_of_lt hx : (0 : ℝ) ≤ x) (zero_le_one : (0 : ℝ) ≤ 1) ?_
    have h2 : x ≠ 0 := ne_of_gt hx
    rw [h1]
    exact (mul_left_cancel₀ h2 (by simpa [mul_comm] using h)).symm
  · rw [(hdb 1).deriv, (hdd 1).deriv, h1]
    intro h; linarith
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine Integrable.mono' (g := fun x : ℝ => x ^ (-2 : ℝ))
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)) ?_ ?_
    · exact (measurable_const.div (measurable_id.mul hDc.measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := lt_trans (by norm_num) (mem_Ioi.mp hx)
      have h3 := hpos' x hx0.le
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hx0.le, ← one_div]
      have h4 := hlow x hx0.le
      have h5 : x ^ (2 : ℝ) = x * x := by rw [Real.rpow_two, sq]
      rw [h5]
      gcongr
  · intro x hx
    rw [(hdd x).deriv]
    have h2 : x ≠ 0 := ne_of_gt hx
    have h3 := hpos' x (le_of_lt hx)
    have h4 : (D x + x * D' x) / (x * D x) - 1 / x = D' x / D x := by field_simp; ring
    rw [h4, div_le_one h3]
    exact hbound x hx
  · intro x hx y hy hxy
    have hx0 : (0 : ℝ) < x := hx
    have hy0 : (0 : ℝ) < y := hy
    have h3 := hpos' x hx0.le
    have h5 := hmono (hx0.le : (0 : ℝ) ≤ x) (hy0.le : (0 : ℝ) ≤ y) hxy
    simp only
    rw [show x * D x / (2 * x) = D x / 2 by field_simp,
      show y * D y / (2 * y) = D y / 2 by field_simp]
    exact Real.log_lt_log (by positivity) (by linarith)
  · intro m hm
    interval_cases m
    · exact differentiableOn_of_eq i0 hpotd
    · exact differentiableOn_of_eq i1 hLd
    · exact differentiableOn_of_eq i2 hLd2
  · obtain ⟨C, hC⟩ := hthird
    exact ⟨C, fun x hx => by rw [i3 x hx]; exact hC x hx⟩
  · have h2 := hinv.add hlogx
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.log_mul two_ne_zero hx.ne']; ring
  · have h2 := hinv.add (hlogx.const_mul 3)
    rw [mul_zero, add_zero] at h2
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_ge_atTop 1] with x hx
      exact div_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hx
        (hpos x (by linarith)))) (by linarith)
    · filter_upwards [eventually_ge_atTop 1] with x hx
      have hx0 : 0 < x := by linarith
      have h3 : Real.log (x * D x) ≤ Real.log 2 + 3 * Real.log x := by
        have h4 : x * D x ≤ 2 * x ^ 3 := by nlinarith [hup x hx, mul_pos hx0 hx0]
        have h5 := Real.log_le_log (mul_pos hx0 (hpos' x hx0.le)) h4
        rwa [Real.log_mul two_ne_zero (by positivity), Real.log_pow] at h5
      have h6 : Real.log 2 / x + 3 * (Real.log x / x) = (Real.log 2 + 3 * Real.log x) / x := by
        ring
      rw [h6]
      gcongr
  · rw [(hdb 1).deriv, (hdd 1).deriv, h1]
    convert hη using 1 <;> ring

/-- The limit set of the logistic process: every value except `0` is listed twice. -/
private theorem logistic_limit : IsLimitEnumeration 1 1 fun j => (((j + 1) / 2 : ℕ) : ℝ) := by
  refine ⟨by simp, fun i j hij =>
      Nat.cast_le.mpr (by omega : (i + 1) / 2 ≤ (j + 1) / 2),
    { toFun := fun j => if j % 2 = 0 then Sum.inl (j / 2) else Sum.inr (j / 2)
      invFun := Sum.elim (fun n => 2 * n) fun n => 2 * n + 1
      left_inv := fun j => by by_cases h : j % 2 = 0 <;> simp [h] <;> omega
      right_inv := by
        rintro (n | n)
        · simp
        · simp; omega }, fun j => ?_⟩
  by_cases h : j % 2 = 0
  · have h2 : (j + 1) / 2 = j / 2 := by omega
    simp [h, h2]
  · have h2 : (j + 1) / 2 = j / 2 + 1 := by omega
    simp [h, h2]

/-- The limit set for slopes `2` at the equilibrium and `1` at extinction. -/
private theorem mixed_limit : IsLimitEnumeration 2 1 fun j => ((2 * (j / 3) + j % 3 : ℕ) : ℝ) := by
  refine ⟨by simp, fun i j hij =>
      Nat.cast_le.mpr (by omega : 2 * (i / 3) + i % 3 ≤ 2 * (j / 3) + j % 3),
    { toFun := fun j => if j % 3 = 0 then Sum.inl (j / 3) else Sum.inr (2 * (j / 3) + j % 3 - 1)
      invFun := Sum.elim (fun n => 3 * n) fun n => 3 * (n / 2) + n % 2 + 1
      left_inv := fun j => by by_cases h : j % 3 = 0 <;> simp [h] <;> omega
      right_inv := by
        rintro (n | n)
        · simp
        · have h : (3 * (n / 2) + n % 2 + 1) % 3 ≠ 0 := by omega
          simp only [Sum.elim_inr, h, ite_false, Sum.inr.injEq]
          omega }, fun j => ?_⟩
  by_cases h : j % 3 = 0
  · simp [h]
  · have h2 : 2 * (j / 3) + j % 3 = 2 * (j / 3) + j % 3 - 1 + 1 := by omega
    simp only [Equiv.coe_fn_mk, h, ite_false, one_mul]
    exact_mod_cast h2

/-- The logistic process with birth rate `2 x` and death rate `x (1 + x)`. -/
private theorem logistic_spectrum (ρ : ℕ → ℕ → ℝ)
    (hρ : ∀ K : ℕ, 0 < K →
      IsKilledEigenvalueEnumeration (fun x => 2 * x) (fun x => x * (1 + x)) K (ρ K)) (j : ℕ) :
    Tendsto (fun K => ρ K j) atTop (𝓝 (((j + 1) / 2 : ℕ) : ℝ)) := by
  refine spectrum_of_perCapita (fun x => 1 + x) (fun _ => 1) (fun _ => 0)
    (fun x => (hasDerivAt_id x).const_add 1) (fun x => hasDerivAt_const x 1) (by norm_num)
    (by norm_num) one_pos (fun x _ y _ h => by simpa using h) (fun x _ => by linarith)
    (fun x hx => by nlinarith) (fun x hx => by linarith) ⟨1, fun x hx => ?_⟩ ρ _ hρ
    logistic_limit j
  have h : (0 * (1 + x) - 1 * 1) / (1 + x) ^ 2 = -(1 / (1 + x) ^ 2) := by ring
  rw [h, abs_neg, abs_of_nonneg (by positivity), mul_one_div, div_le_one (by positivity)]
  nlinarith

/-- The process with birth rate `2 x` and death rate `x (1 + x ^ 2)`. -/
private theorem mixed_spectrum (ρ : ℕ → ℕ → ℝ)
    (hρ : ∀ K : ℕ, 0 < K →
      IsKilledEigenvalueEnumeration (fun x => 2 * x) (fun x => x * (1 + x ^ 2)) K (ρ K)) (j : ℕ) :
    Tendsto (fun K => ρ K j) atTop (𝓝 ((2 * (j / 3) + j % 3 : ℕ) : ℝ)) := by
  refine spectrum_of_perCapita (fun x => 1 + x ^ 2) (fun x => 2 * x) (fun _ => 2)
    (fun x => by simpa using (hasDerivAt_pow 2 x).const_add 1)
    (fun x => by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (fun x hx y _ h => by
      have hx' : (0 : ℝ) ≤ x := hx
      simp only; nlinarith) (fun x _ => by nlinarith [sq_nonneg (x - 1)]) (fun x _ => le_rfl)
    (fun x _ => by nlinarith [sq_nonneg (x - 1)]) ⟨2, fun x hx => ?_⟩ ρ
    (fun j => ((2 * (j / 3) + j % 3 : ℕ) : ℝ)) hρ (by simpa using mixed_limit) j
  have h1 : 0 < 1 + x ^ 2 := by positivity
  rw [abs_div, abs_of_pos (pow_pos h1 2), mul_div_assoc', div_le_iff₀ (pow_pos h1 2)]
  have h2 : |2 * (1 + x ^ 2) - 2 * x * (2 * x)| ≤ 2 * (1 + x ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  nlinarith [mul_le_mul_of_nonneg_left h2 h1.le]

-- For the logistic process the first two nonzero limits agree: the gap between the second and
-- third eigenvalues closes, while the gap to the fourth stays open.
example (ρ : ℕ → ℕ → ℝ) (hρ : ∀ K : ℕ, 0 < K →
      IsKilledEigenvalueEnumeration (fun x => 2 * x) (fun x => x * (1 + x)) K (ρ K)) :
    Tendsto (fun K => ρ K 2 - ρ K 1) atTop (𝓝 0) ∧
      Tendsto (fun K => ρ K 3 - ρ K 2) atTop (𝓝 1) := by
  have h := logistic_spectrum ρ hρ
  exact ⟨by simpa using (h 2).sub (h 1), by
    have h2 := (h 3).sub (h 2)
    norm_num at h2
    exact h2⟩

-- With slopes `2` and `1` the first four eigenvalues tend to `0`, `1`, `2` and `2`.
example (ρ : ℕ → ℕ → ℝ) (hρ : ∀ K : ℕ, 0 < K →
      IsKilledEigenvalueEnumeration (fun x => 2 * x) (fun x => x * (1 + x ^ 2)) K (ρ K)) :
    Tendsto (fun K => ρ K 0) atTop (𝓝 0) ∧ Tendsto (fun K => ρ K 1) atTop (𝓝 1) ∧
      Tendsto (fun K => ρ K 2) atTop (𝓝 2) ∧ Tendsto (fun K => ρ K 3) atTop (𝓝 2) := by
  have h := mixed_spectrum ρ hρ
  exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2, by simpa using h 3⟩

-- An enumeration that lists a common value only once is rejected.
example : ¬ IsLimitEnumeration 1 1 fun j => (j : ℝ) := by
  rintro ⟨-, -, e, he⟩
  have h1 := he (e.symm (Sum.inl 1))
  have h2 := he (e.symm (Sum.inr 0))
  simp only [Equiv.apply_symm_apply] at h1 h2
  have h3 : e.symm (Sum.inl 1) = e.symm (Sum.inr 0) := by
    have : ((e.symm (Sum.inl 1) : ℕ) : ℝ) = (e.symm (Sum.inr 0) : ℕ) := by
      rw [h1, h2]; norm_num
    exact_mod_cast this
  simpa using e.symm.injective h3

end DomainsTest.Biology.PopulationDynamics.KilledBirthDeathSpectrum
