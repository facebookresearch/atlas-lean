/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.DistributedRecoverySIRD
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Distributed recovery and the SIR approximation

The distributed SIRD equations with a nonnegative transmission rate give positive prevalence,
a finite-window formula for step kernels and an inversion formula where the quotient is defined.
For prescribed exponential incidence the finite-window and prevalence rates differ.
-/

open MeasureTheory Set Real Filter
open scoped Topology

namespace Domains.Biology.Epidemiology.DistributedRecoverySIRD

private lemma continuousOn_compartment {F F' : ℝ → ℝ} {T : ℝ}
    (h₀ : ContinuousWithinAt F (Ici 0) 0) (h : ∀ t, 0 < t → HasDerivAt F (F' t) t) :
    ContinuousOn F (Icc 0 T) := by
  rintro t ⟨ht, -⟩
  rcases ht.eq_or_lt with rfl | ht
  · exact h₀.mono Icc_subset_Ici_self
  · exact (h t ht).continuousAt.continuousWithinAt

-- Count exits by infection time rather than by exit time. Restrict both coordinates to
-- (0,T] and extend the kernel by zero to the left to integrate on a square.
private lemma cohortIntegral {J k F : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hJ : IntegrableOn J (Ioc 0 T)) (hk : IntegrableOn k (Ici 0))
    (hF : ContinuousOn F (Icc 0 T))
    (hF' : ∀ t, 0 < t → HasDerivAt F (∫ η in 0..t, k (t - η) * J η) t) :
    IntegrableOn (fun η => J η * ∫ s in 0..(T - η), k s) (Ioc 0 T) ∧
      F T - F 0 = ∫ η in Ioc 0 T, J η * ∫ s in 0..(T - η), k s := by
  let K := (Ici 0).indicator k
  let μ := volume.restrict (Ioc 0 T)
  have hK : Integrable K := (integrable_indicator_iff measurableSet_Ici).2 hk
  have hprod : Integrable (fun p : ℝ × ℝ => J p.2 * K (p.1 - p.2)) (μ.prod μ) :=
    (Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hJ hK).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have left : ∀ t ∈ Ioc 0 T, (∫ η, J η * K (t - η) ∂μ) = ∫ η in 0..t, k (t - η) * J η := by
    intro t ht
    have he : (fun η => J η * K (t - η)) = (Iic t).indicator (fun η => k (t - η) * J η) := by
      ext η
      simp [K, indicator, sub_nonneg, mul_ite, mul_comm]
    rw [he, intervalIntegral.integral_of_le ht.1.le]
    dsimp [μ]
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.mpr ht.2]
  have right : ∀ η ∈ Ioc 0 T, (∫ t, J η * K (t - η) ∂μ) = J η * ∫ s in 0..(T - η), k s := by
    intro η hη
    have he : (fun t => K (t - η)) = (Ici η).indicator (fun t => k (t - η)) := by
      ext t
      simp [K, indicator, sub_nonneg]
    have hu : Ioc 0 T ∩ Ici η = Icc η T := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hη.1.trans_le h.1, h.2⟩, h.1⟩⟩
    rw [integral_const_mul, he]
    dsimp [μ]
    rw [setIntegral_indicator measurableSet_Ici, hu, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hη.2, intervalIntegral.integral_comp_sub_right, sub_self]
  have hint : IntervalIntegrable (fun t => ∫ η in 0..t, k (t - η) * J η) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact IntegrableOn.congr_fun hprod.integral_prod_left left measurableSet_Ioc
  refine ⟨IntegrableOn.congr_fun hprod.integral_prod_right right measurableSet_Ioc, ?_⟩
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hF (fun t ht => hF' t ht.1) hint,
    intervalIntegral.integral_of_le hT]
  exact (setIntegral_congr_fun measurableSet_Ioc (fun t ht => (left t ht).symm)).trans
    ((integral_integral_swap (f := fun t η => J η * K (t - η)) hprod).trans
      (setIntegral_congr_fun measurableSet_Ioc right))

variable {N I₀ : ℝ} {β r d S I R D : ℝ → ℝ}

-- On any interval where I is nonnegative, S² cannot increase. This works even if β is
-- discontinuous. The nonnegative derivative of -S then makes incidence integrable.
private lemma cohortBalance (h : IsSolution N I₀ β r d S I R D) (hN : I₀ ≤ N)
    (hβ : ∀ t, 0 < t → 0 ≤ β t) {T : ℝ} (hT : 0 ≤ T) (hI : ∀ t ∈ Icc 0 T, 0 ≤ I t) :
    let J := fun t => β t * S t * I t / N
    0 ≤ S T ∧ 0 < I T ∧ 0 ≤ R T ∧ 0 ≤ D T ∧ S T = S 0 - (∫ η in 0..T, J η) ∧
      I T = I₀ + (∫ η in 0..T, J η) - R T - D T := by
  intro J
  have hSc : ContinuousOn S (Icc 0 T) :=
    continuousOn_compartment h.continuousWithinAt_susceptible h.hasDerivAt_susceptible
  have hIc : ContinuousOn I (Icc 0 T) :=
    continuousOn_compartment h.continuousWithinAt_infected h.hasDerivAt_infected
  have hsq : AntitoneOn (fun t => S t * S t) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (hSc.mul hSc)
      (f' := fun t => -J t * S t + S t * -J t) ?_ ?_
    · rw [interior_Icc]
      intro t ht
      have hSt := h.hasDerivAt_susceptible t ht.1
      exact (hSt.mul hSt).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      have hpos := div_nonneg (mul_nonneg (mul_nonneg (hβ t ht.1) (sq_nonneg (S t)))
        (hI t (Ioo_subset_Icc_self ht))) h.population_pos.le
      unfold J
      convert neg_nonpos.mpr (add_nonneg hpos hpos) using 1
      ring
  have hS : ∀ t ∈ Icc 0 T, 0 ≤ S t := by
    intro t ht
    by_contra! hneg
    have h₀ : 0 ≤ S 0 := by rw [h.susceptible_zero]; exact sub_nonneg.mpr hN
    obtain ⟨u, hu, hu₀⟩ := intermediate_value_Icc' ht.1
      (hSc.mono (Icc_subset_Icc_right ht.2)) (show (0 : ℝ) ∈ Icc (S t) (S 0) from ⟨hneg.le, h₀⟩)
    have := hsq (Icc_subset_Icc_right ht.2 hu) ht hu.2
    dsimp only at this
    rw [hu₀, zero_mul] at this
    exact (mul_pos_of_neg_of_neg hneg hneg).not_ge this
  have hJ₀ : ∀ t ∈ Ioc 0 T, 0 ≤ J t := fun t ht =>
    div_nonneg (mul_nonneg (mul_nonneg (hβ t ht.1) (hS t (Ioc_subset_Icc_self ht)))
      (hI t (Ioc_subset_Icc_self ht))) h.population_pos.le
  have hdJ : ∀ t ∈ Ioo 0 T, HasDerivAt (fun u => -S u) (J t) t := by
    intro t ht
    simpa only [neg_neg, J] using! (h.hasDerivAt_susceptible t ht.1).neg
  have hJ : IntegrableOn J (Ioc 0 T) := intervalIntegral.integrableOn_deriv_of_nonneg
    hSc.neg hdJ (fun t ht => hJ₀ t (Ioo_subset_Ioc_self ht))
  have hcum := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hSc.neg hdJ
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hJ)
  change (∫ η in 0..T, J η) = -S T - -S 0 at hcum
  have hdQ : ∀ t, 0 < t → HasDerivAt (fun u => -S u - I u)
      (∫ η in 0..t, (r (t - η) + d (t - η)) * J η) t := by
    intro t ht
    convert (h.hasDerivAt_susceptible t ht).neg.sub (h.hasDerivAt_infected t ht) using 1
    simp only [neg_neg, sub_sub_cancel, J]
  obtain ⟨hRi, hR⟩ := cohortIntegral hT hJ h.integrableOn_recovery
    (continuousOn_compartment h.continuousWithinAt_recovered h.hasDerivAt_recovered)
    h.hasDerivAt_recovered
  obtain ⟨hDi, hD⟩ := cohortIntegral hT hJ h.integrableOn_death
    (continuousOn_compartment h.continuousWithinAt_dead h.hasDerivAt_dead) h.hasDerivAt_dead
  have hk := h.integrableOn_recovery.add h.integrableOn_death
  obtain ⟨hQi, hQ⟩ := cohortIntegral hT hJ (k := fun s => r s + d s) hk (hSc.neg.sub hIc) hdQ
  rw [h.recovered_zero, sub_zero] at hR
  rw [h.dead_zero, sub_zero] at hD
  change -S T - I T - (-S 0 - I 0) = _ at hQ
  rw [h.infected_zero] at hQ
  have hsum : -S T - I T - (-S 0 - I₀) = R T + D T := by
    rw [hQ, hR, hD, ← integral_add hRi hDi]
    refine setIntegral_congr_fun measurableSet_Ioc fun η hη => ?_
    have hle := sub_nonneg.mpr hη.2
    rw [intervalIntegral.integral_of_le hle, integral_add
      (h.integrableOn_recovery.mono_set (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self))
      (h.integrableOn_death.mono_set (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)), mul_add,
      intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  have hbound : -S T - I T - (-S 0 - I₀) ≤ ∫ η in 0..T, J η := by
    rw [hQ, intervalIntegral.integral_of_le hT]
    refine setIntegral_mono_on hQi hJ measurableSet_Ioc fun η hη => ?_
    refine mul_le_of_le_one_right (hJ₀ η hη) ?_
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hη.2)]
    exact (setIntegral_mono_set hk ((ae_restrict_mem measurableSet_Ici).mono fun s hs =>
      add_nonneg (h.recovery_nonneg s hs) (h.death_nonneg s hs))
      (Eventually.of_forall (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self))).trans
      h.integral_le_one
  refine ⟨hS T (right_mem_Icc.mpr hT), by linarith [h.initial_pos], ?_, ?_, by linarith,
    by linarith⟩
  · rw [hR]
    exact setIntegral_nonneg measurableSet_Ioc fun η hη => mul_nonneg (hJ₀ η hη)
      (intervalIntegral.integral_nonneg (sub_nonneg.mpr hη.2) fun s hs => h.recovery_nonneg s hs.1)
  · rw [hD]
    exact setIntegral_nonneg measurableSet_Ioc fun η hη => mul_nonneg (hJ₀ η hη)
      (intervalIntegral.integral_nonneg (sub_nonneg.mpr hη.2) fun s hs => h.death_nonneg s hs.1)

-- Up to a first zero of I every cohort contributes a nonnegative number of cases, including
-- the strictly positive initial cases.
private lemma nonnegative_prevalence (h : IsSolution N I₀ β r d S I R D) (hN : I₀ ≤ N)
    (hβ : ∀ t, 0 < t → 0 ≤ β t) {T : ℝ} : ∀ t ∈ Icc 0 T, 0 ≤ I t := by
  have hc : ContinuousOn I (Icc 0 T) :=
    continuousOn_compartment h.continuousWithinAt_infected h.hasDerivAt_infected
  let Z := Icc 0 T ∩ I ⁻¹' {0}
  have hZ : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have root : ∀ t ∈ Icc 0 T, I t < 0 → ∃ u ∈ Z, u < t := by
    intro t ht hneg
    have h₀ : 0 < I 0 := h.infected_zero.symm ▸ h.initial_pos
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc' ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
      (show (0 : ℝ) ∈ Icc (I t) (I 0) from ⟨hneg.le, h₀.le⟩)
    exact ⟨u, ⟨Icc_subset_Icc_right ht.2 hu, he⟩, hu.2.lt_of_ne (by rintro rfl; linarith)⟩
  intro t ht
  by_contra! hneg
  obtain ⟨u, hu, -⟩ := root t ht hneg
  obtain ⟨z, hz, hleast⟩ := hZ.exists_isLeast ⟨u, hu⟩
  have hi : ∀ x ∈ Icc 0 z, 0 ≤ I x := by
    intro x hx
    by_contra! hn
    obtain ⟨y, hy, hyx⟩ := root x (Icc_subset_Icc_right hz.1.2 hx) hn
    exact (hyx.trans_le hx.2).not_ge (hleast hy)
  exact (cohortBalance h hN hβ hz.1.1 hi).2.1.ne' hz.2

private lemma exp_rate_bounds : 20.08 < exp 3 ∧ exp 3 < 20.09 ∧
    90.01 < exp 4.5 ∧ exp 4.5 < 90.02 := by
  have hlo : 2.71828 ≤ exp 1 := by linarith [exp_one_gt_d9]
  have hhi : exp 1 ≤ 2.71829 := by linarith [exp_one_lt_d9]
  have h3 : exp 3 = exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h9 : exp 4.5 ^ 2 = exp 1 ^ 9 := by
    rw [sq, ← Real.exp_add, ← Real.exp_nat_mul]
    norm_num
  have hlo9 := pow_le_pow_left₀ (by norm_num) hlo 9
  have hhi9 := pow_le_pow_left₀ (exp_pos _).le hhi 9
  rw [← h9] at hlo9 hhi9
  rw [h3]
  refine ⟨lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hlo 3),
    lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le hhi 3) (by norm_num), ?_, ?_⟩
  · nlinarith only [hlo9, exp_pos 4.5]
  · nlinarith only [hhi9, exp_pos 4.5]

-- Here J is a prescribed incidence, not a solution with I₀ > 0. Each cohort of age s in
-- [0,5] contributes the fraction 1 - s/5 still infected. The lower limit excludes prehistory.
private lemma exp_incidence_comparison :
    let J := fun t : ℝ => exp (0.3 * t)
    let P := fun t => ∫ η in max 0 (t - 5)..t, (1 - (t - η) / 5) * J η
    let v := J 15 - (∫ η in 10..15, J η) / 5
    P 0 = 0 ∧ HasDerivAt P v 15 ∧ |v - 43.4| < 0.05 ∧ |J 15 - P 15 / 5 - 61.1| < 0.05 := by
  intro J P v
  have hJ (t : ℝ) : HasDerivAt J (J t * 0.3) t := by
    simpa only [J, mul_one] using! ((hasDerivAt_id' t).const_mul (0.3 : ℝ)).exp
  have hc : Continuous J := continuous_iff_continuousAt.2 fun x => (hJ x).continuousAt
  have hW : (∫ η in 10..15, J η) = (J 15 - J 10) / 0.3 := by
    have hd (t : ℝ) : HasDerivAt (fun s => J s / 0.3) (J t) t := by
      convert (hJ t).div_const 0.3 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _)]
    ring
  let Q := fun t => J t / 0.3 - (J t - J (t - 5)) / (5 * 0.3 ^ 2)
  have hP : P =ᶠ[𝓝 15] Q := by
    filter_upwards [Ioi_mem_nhds (show (5 : ℝ) < 15 by norm_num)] with t ht
    let A := fun η => (1 - (t - η) / 5 - 1 / (5 * 0.3)) / 0.3 * J η
    have hA (η : ℝ) : HasDerivAt A ((1 - (t - η) / 5) * J η) η := by
      have hlin := (((((hasDerivAt_id' η).const_sub t).div_const 5).const_sub 1).sub_const
        (1 / (5 * 0.3))).div_const 0.3
      convert hlin.mul (hJ η) using 1
      ring
    have hi : Continuous (fun η => (1 - (t - η) / 5) * J η) := by fun_prop
    unfold P Q
    rw [max_eq_right (sub_nonneg.mpr ht.le),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun η _ => hA η) (hi.intervalIntegrable _ _)]
    unfold A
    ring
  have h15 : J 15 = exp 4.5 := by norm_num [J]
  have h10 : J 10 = exp 3 := by norm_num [J]
  refine ⟨by norm_num [P], ?_, ?_, ?_⟩
  · have hshift := (hJ (15 - 5)).comp 15 ((hasDerivAt_id' (15 : ℝ)).sub_const 5)
    apply HasDerivAt.congr_of_eventuallyEq _ hP
    convert! ((hJ 15).div_const 0.3).sub
      (((hJ 15).sub hshift).div_const (5 * 0.3 ^ 2)) using 1
    unfold v
    rw [hW, show (15 : ℝ) - 5 = 10 by norm_num]
    ring
  · obtain ⟨a, b, c, d⟩ := exp_rate_bounds
    unfold v
    rw [hW, h15, h10, abs_lt]
    constructor <;> ring_nf at a b c d ⊢ <;> linarith only [a, b, c, d]
  · obtain ⟨a, b, c, d⟩ := exp_rate_bounds
    rw [hP.eq_of_nhds]
    unfold Q
    rw [show (15 : ℝ) - 5 = 10 by norm_num, h15, h10, abs_lt]
    constructor <;> ring_nf at a b c d ⊢ <;> linarith only [a, b, c, d]

/-- **Distributed recovery SIRD: positivity, the SIR approximation and inversion.**
For a solution `IsSolution` in a population of size `N` with `0 < I₀ ≤ N` initial cases and
nonnegative transmission rate `β` at positive times, write `J = β S I / N` at positive times
and `J = 0` otherwise. At `t > 0` the compartments `S,R,D` are nonnegative, `I` is positive,
`I(t) = I₀ + ∫₀ᵗ J - R(t) - D(t)` and `β(t) = N J(t) / (I(t) (S(0) - ∫₀ᵗ J))` wherever
the quotient is defined. No continuity of `β` is required.

For kernels equal to `r₀,d₀` on `[0,τ)` and zero thereafter, with `τ > 0` and `(r₀+d₀)τ = 1`,
put `W = ∫_{t-τ}^t J` for `t ≥ τ`. The derivatives of `I,R,D` are `J(t) - (r₀+d₀)W`, `r₀W`,
`d₀W`. Their differences from the rates with `W` replaced by `I(t)` are `(I(t)-W)/τ`,
`r₀(W-I(t))`, `d₀(W-I(t))`.

Separately, for prescribed incidence `exp(0.3t)`, no initial cases and `τ = 5`, prevalence
weights cohorts of age `s ∈ [0,5]` by `1-s/5`. At time `15` the derivative and the rate with
prevalence substituted are within `0.05` of `43.4` and `61.1`, respectively. The bounds,
error identities and version without continuity of `β` are derived here.

Source: [S. Ghosh, V. Volpert, M. Banerjee, *An epidemic model with time-distributed recovery
and death rates*, Bulletin of Mathematical Biology (2022), §§2, 4, 6, (12)
(not read; unverified)][ghosh2022distributed]. -/
public theorem positivity_stepKernel_inversion :
    (∀ {N I₀ : ℝ} {β r d S I R D : ℝ → ℝ}, IsSolution N I₀ β r d S I R D → I₀ ≤ N →
      (∀ t, 0 < t → 0 ≤ β t) →
      let J := fun t => if 0 < t then β t * S t * I t / N else 0
      (∀ t, 0 < t → 0 ≤ S t ∧ 0 < I t ∧ 0 ≤ R t ∧ 0 ≤ D t ∧
        I t = I₀ + (∫ η in 0..t, J η) - R t - D t ∧
        (S 0 - (∫ η in 0..t, J η) ≠ 0 →
          β t = N * J t / (I t * (S 0 - ∫ η in 0..t, J η)))) ∧
      (∀ r₀ d₀ τ : ℝ, 0 < τ → (r₀ + d₀) * τ = 1 →
        (∀ s, 0 ≤ s → s < τ → r s = r₀) → (∀ s, τ ≤ s → r s = 0) →
        (∀ s, 0 ≤ s → s < τ → d s = d₀) → (∀ s, τ ≤ s → d s = 0) →
        ∀ t, τ ≤ t →
          let W := ∫ η in (t - τ)..t, J η
          HasDerivAt I (J t - (r₀ + d₀) * W) t ∧ HasDerivAt R (r₀ * W) t ∧
          HasDerivAt D (d₀ * W) t ∧
          deriv I t - (J t - (r₀ + d₀) * I t) = (I t - W) / τ ∧
          deriv R t - r₀ * I t = r₀ * (W - I t) ∧ deriv D t - d₀ * I t = d₀ * (W - I t))) ∧
    (let J := fun t : ℝ => exp (0.3 * t)
     let P := fun t => ∫ η in max 0 (t - 5)..t, (1 - (t - η) / 5) * J η
     let v := J 15 - (∫ η in 10..15, J η) / 5
     P 0 = 0 ∧ HasDerivAt P v 15 ∧ |v - 43.4| < 0.05 ∧ |J 15 - P 15 / 5 - 61.1| < 0.05) := by
  refine ⟨?_, exp_incidence_comparison⟩
  intro N I₀ β r d S I R D h hN hβ J
  have hist {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      (∫ η in a..b, J η) = ∫ η in a..b, β η * S η * I η / N :=
    intervalIntegral.integral_congr_Ioo_of_le hab fun _ hη => ite_eq_left (ha.trans_lt hη.1)
  constructor
  · intro t ht
    obtain ⟨hS, hI, hR, hD, hcum, hbal⟩ :=
      cohortBalance h hN hβ ht.le (nonnegative_prevalence h hN hβ)
    rw [hist le_rfl ht.le]
    refine ⟨hS, hI, hR, hD, hbal, ?_⟩
    rw [← hcum, show J t = β t * S t * I t / N from ite_eq_left ht]
    intro hs
    have hi := hI.ne'
    have hn := h.population_pos.ne'
    field_simp
  · intro r₀ d₀ τ hτ hnorm hr hr' hd hd' t ht W
    obtain ⟨hi, hr₁, hd₁⟩ := h.hasDerivAt_of_stepKernel hτ hr hr' hd hd' ht
    rw [← hist (sub_nonneg.mpr ht) (sub_le_self t hτ.le),
      ← show J t = β t * S t * I t / N from ite_eq_left (hτ.trans_le ht)] at hi
    rw [← hist (sub_nonneg.mpr ht) (sub_le_self t hτ.le)] at hr₁ hd₁
    refine ⟨hi, hr₁, hd₁, ?_, ?_, ?_⟩
    · rw [hi.deriv, eq_div_iff hτ.ne']
      unfold W
      linear_combination (I t - (∫ η in (t - τ)..t, J η)) * hnorm
    · rw [hr₁.deriv]; unfold W; ring
    · rw [hd₁.deriv]; unfold W; ring

end Domains.Biology.Epidemiology.DistributedRecoverySIRD
