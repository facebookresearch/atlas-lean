/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.LowerBound

import Mathlib.Tactic

/-!
# Static lower bound for one configuration

Lower bound, for a fixed configuration, of the Fejér-weighted sum of products of mode distances by a
local-equilibrium term and explicit errors.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ENNReal Real

variable {d N K Q : ℕ} {g : ℕ → ℝ} {gs g0 : ℝ}

/-- An integrable function times a continuous function on the torus is integrable. -/
theorem integrable_mul_continuous {f h : Torus d → ℝ} (hf : Integrable f (torusVolume d))
    (hh : Continuous h) : Integrable (fun u => f u * h u) (torusVolume d) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (s := univ) hh.continuousOn
  exact hf.mul_bdd (c := C) hh.aestronglyMeasurable (Eventually.of_forall fun u => hC u trivial)

/-- Functions of the cell are integrable on the torus. -/
theorem integrable_comp_cell [NeZero N] (h : Site d N → ℝ) :
    Integrable (fun u => h (cell N u)) (torusVolume d) :=
  integrable_of_bdd ((measurable_of_countable h).comp measurable_cell) (C := ∑ x, |h x|)
    fun u => Finset.single_le_sum (f := fun x => |h x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (cell N u))

/-- Integral over the torus of `(M(ψ(u) / p_x) - r(u)) h(u)`, where `M` is the mean `siteMean g` of
the one-site marginal and `x` is the lattice site whose cell contains `u`. -/
noncomputable def envDiff [NeZero N] (g : ℕ → ℝ) (p : Site d N → ℝ) (ψ r : Torus d → ℝ)
    (h : Torus d → ℝ) : ℝ :=
  ∫ u, (siteMean g (ψ u / p (cell N u)) - r u) * h u ∂torusVolume d

/-- For measurable `ψ ≥ 0` and `p > 0`, `siteMean g (ψ u / p (cell N u))` is measurable in `u`. -/
theorem measurable_siteMean_div [NeZero N] (hg : IsRate g gs g0) {p : Site d N → ℝ}
    (hp0 : ∀ x, 0 < p x) {ψ : Torus d → ℝ} (hψ : Measurable ψ) (hψ0 : ∀ u, 0 ≤ ψ u) :
    Measurable fun u => siteMean g (ψ u / p (cell N u)) := by
  have h1 : Continuous fun x : ℝ => siteMean g (max x 0) :=
    (continuousOn_siteMean hg).comp_continuous (continuous_id.max continuous_const)
      fun x => le_max_right _ _
  have h2 : Measurable fun u => ψ u / p (cell N u) :=
    hψ.div ((measurable_of_countable p).comp measurable_cell)
  have h3 : (fun u => siteMean g (ψ u / p (cell N u))) =
      (fun x : ℝ => siteMean g (max x 0)) ∘ fun u => ψ u / p (cell N u) := by
    funext u
    simp only [Function.comp_apply]
    rw [max_eq_left (div_nonneg (hψ0 u) (hp0 _).le)]
  rw [h3]
  exact h1.measurable.comp h2

private theorem smooth_add_of_integrable {f h : Torus d → ℝ} (hf : Integrable f (torusVolume d))
    (hh : Integrable h (torusVolume d)) (u : Torus d) :
    smooth K (fun w => f w + h w) u = smooth K f u + smooth K h u := by
  rw [smooth, smooth, smooth, ← integral_add (integrable_fejer_mul K hf u)
    (integrable_fejer_mul K hh u)]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only [mul_add])

-- Pairing of a configuration with a smoothed nonnegative function, through the smoothed exit rates.
private theorem sum_mul_smooth_le [NeZero N] (hg : IsRate g gs g0) {a : ℝ} (ha : 0 < a)
    {p : Site d N → ℝ} (hpa : ∀ x, a ≤ p x) {f : Torus d → ℝ} (hf : Integrable f (torusVolume d))
    (hf0 : ∀ u, 0 ≤ f u) (η : Config d N) :
    (∑ x, (η x : ℝ) * smooth K f (siteEmbed x)) / (N : ℝ) ^ d ≤
      1 / (a * g0) * ∫ u, fluxAvg K g p η u * f u ∂torusVolume d := by
  have hn : (0 : ℝ) < (N : ℝ) ^ d := by have := NeZero.pos N; positivity
  have hg0 := hg.slope_pos
  have h1 : (∑ x, (η x : ℝ) * smooth K f (siteEmbed x)) / (N : ℝ) ^ d =
      ∫ w, (∑ x : Site d N, (η x : ℝ) * fejer K (siteEmbed x - w)) / (N : ℝ) ^ d * f w
        ∂torusVolume d := by
    have h2 : ∀ w, (∑ x : Site d N, (η x : ℝ) * fejer K (siteEmbed x - w)) / (N : ℝ) ^ d * f w =
        ∑ x : Site d N, (η x : ℝ) / (N : ℝ) ^ d * (fejer K (siteEmbed x - w) * f w) := by
      intro w
      rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [h2]
    rw [integral_finsetSum _ fun x _ => (integrable_fejer_mul K hf _).const_mul _, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, smooth]
    ring
  have hphat : Continuous (fluxAvg K g p η) := by
    rw [show fluxAvg K g p η = trigSum K fun k σ => fluxMode g p k σ η from
      funext fun u => fluxAvg_eq_trigSum p η u]
    exact continuous_trigSum _
  have hsumc : Continuous fun w : Torus d =>
      (∑ x : Site d N, (η x : ℝ) * fejer K (siteEmbed x - w)) / (N : ℝ) ^ d := by
    have := continuous_fejer (d := d) K
    fun_prop
  rw [h1, ← integral_const_mul]
  refine integral_mono ?_ ?_ fun w => ?_
  · have := integrable_mul_continuous hf hsumc
    exact this.congr (Eventually.of_forall fun w => mul_comm _ _)
  · have := (integrable_mul_continuous hf hphat).const_mul (1 / (a * g0))
    exact this.congr (Eventually.of_forall fun w => by ring)
  · simp only
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hf0 w)
    rw [fluxAvg, ← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) hn.le
    rw [fejer_sub_comm K w]
    have h3 : (η x : ℝ) ≤ 1 / (a * g0) * flux g p η x := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity), flux]
      calc (η x : ℝ) * (a * g0) = a * (g0 * η x) := by ring
        _ ≤ p x * g (η x) := mul_le_mul (hpa x) (hg.lin _) (by positivity)
            (ha.le.trans (hpa x))
    have h4 := mul_le_mul_of_nonneg_right h3 (fejer_nonneg K (siteEmbed x - w))
    linarith

/-- Static lower bound, for one configuration, of the Fejér sum of products of mode differences. -/
theorem config_lower [NeZero N] (hg : IsRate g gs g0) {a b : ℝ} (ha : 0 < a) {p : Site d N → ℝ}
    (hpa : ∀ x, a ≤ p x) (hpb : ∀ x, p x ≤ b) (hK : 0 < K) {L : ℝ}
    (hQ : (Q : ℝ) ≤ L * (N : ℝ) ^ d) {Ψ ρ ρ0 : Torus d → ℝ} {A A0 κ CΨ : ℝ} (hA : 0 < A)
    (hA0 : 0 ≤ A0) (hA0A : A0 ≤ A) (hκ : 0 < κ)
    (hΨm : Measurable Ψ) (hΨ0 : ∀ u, 0 ≤ Ψ u) (hΨC : ∀ᵐ u ∂torusVolume d, Ψ u ≤ CΨ)
    (hρm : Measurable ρ) (hρΨ : ∀ u, ρ u ≤ Ψ u / (a * g0))
    (hρ0m : Measurable ρ0) (hρ00 : ∀ u, 0 ≤ ρ0 u) (hρ0ρ : ∀ u, ρ0 u ≤ ρ u)
    (hρ0Ψ : ∀ u, ρ0 u ≤ min (Ψ u) A0 / (a * g0)) (hρ0eq : ∀ u, Ψ u ≤ A0 → ρ0 u = ρ u)
    {η : Config d N} (hη : η ∈ sector d N Q) :
    (∑ x, ((η x : ℝ) - siteMean g (fluxAvg K g p η (siteEmbed x) / p x)) *
        ((fluxAvg K g p η (siteEmbed x) - smooth K (fun u => min (Ψ u) A0) (siteEmbed x)) *
          cutoff A (fluxAvg K g p η (siteEmbed x)))) / (N : ℝ) ^ d -
      (1 / (a * g0) * κ + 2 * (A0 / (a * g0)) / A) * ∫ u, fluxAvg K g p η u ^ 2 ∂torusVolume d -
      (1 / (a * g0) / κ * ∫ u, (if A0 < Ψ u then Ψ u else 0) ^ 2 ∂torusVolume d +
        (2 * A / (a * g0) + A0 / (a * g0)) *
          ∫ u, |smooth K (fun u => min (Ψ u) A0) u - min (Ψ u) A0| ∂torusVolume d +
        (2 * (A0 / (a * g0)) / A * (b * gs * L * cellOsc d K N) ^ 2 +
          2 * A / (a * g0) * (A0 * cellOsc d K N) + A0 / (a * g0) * (b * gs * L * cellOsc d K N)) +
        (b * gs * L * fejerSum d K (fun k σ =>
          |envDiff g p (fun u => min (Ψ u) A0) ρ0 (mode k σ)|) +
          |envDiff g p (fun u => min (Ψ u) A0) ρ0 fun u => min (Ψ u) A0|)) ≤
      fejerSum d K fun k σ => (densityMode k σ η - ∫ u, mode k σ u * ρ u ∂torusVolume d) *
        (fluxMode g p k σ η - ∫ u, mode k σ u * Ψ u ∂torusVolume d) := by
  have hg0 := hg.slope_pos
  have hn : (0 : ℝ) < (N : ℝ) ^ d := by have := NeZero.pos N; positivity
  have hp0 : ∀ x, 0 < p x := fun x => ha.trans_le (hpa x)
  have hc : 0 < a * g0 := by positivity
  have hosc := cellOsc_nonneg (d := d) (K := K) (N := N)
  set c₁ : ℝ := 1 / (a * g0)
  have hc₁ : 0 ≤ c₁ := by positivity
  set G : ℝ := b * gs * L
  have hYm : ∀ k σ, |fluxMode g p k σ η| ≤ G := fun k σ =>
    abs_fluxMode_le hg (fun x => (hp0 x).le) hpb k σ hQ hη
  have hG : 0 ≤ G := (abs_nonneg _).trans (hYm 0 true)
  set Ψ0 : Torus d → ℝ := fun u => min (Ψ u) A0
  set T : Torus d → ℝ := fun u => if A0 < Ψ u then Ψ u else 0
  set P : Torus d → ℝ := fun u => p (cell N u)
  set M0 : Torus d → ℝ := fun u => siteMean g (Ψ0 u / P u)
  have hΨ00 : ∀ u, 0 ≤ Ψ0 u := fun u => le_min (hΨ0 u) hA0
  have hΨ0A : ∀ u, Ψ0 u ≤ A0 := fun u => min_le_right _ _
  have hΨ0m : Measurable Ψ0 := hΨm.min measurable_const
  have hTm : Measurable T := Measurable.ite (measurableSet_lt measurable_const hΨm) hΨm
    measurable_const
  have hCΨ : 0 ≤ CΨ := by
    obtain ⟨u, hu⟩ := hΨC.exists
    exact (hΨ0 u).trans hu
  have hT0 : ∀ u, 0 ≤ T u := fun u => by simp only [T]; split_ifs <;> simp [hΨ0]
  have hTC : ∀ᵐ u ∂torusVolume d, T u ≤ CΨ := hΨC.mono fun u hu => by
    simp only [T]; split_ifs <;> simp [hu, hCΨ]
  have hdiffT : ∀ u, Ψ u - Ψ0 u ≤ T u := fun u => by
    simp only [Ψ0, T]
    split_ifs with h
    · rw [min_eq_right h.le]; linarith
    · rw [min_eq_left (le_of_not_gt h), sub_self]
  have hdiff0 : ∀ u, 0 ≤ Ψ u - Ψ0 u := fun u => sub_nonneg.2 (min_le_left _ _)
  have hρ0 : ∀ u, 0 ≤ ρ u := fun u => (hρ00 u).trans (hρ0ρ u)
  have hρT : ∀ u, ρ u - ρ0 u ≤ c₁ * T u := fun u => by
    simp only [T]
    split_ifs with h
    · have h1 := hρΨ u
      have h2 : Ψ u / (a * g0) = c₁ * Ψ u := by simp only [c₁]; ring
      linarith [hρ00 u]
    · rw [hρ0eq u (le_of_not_gt h)]; simp
  have hρ0A : ∀ u, ρ0 u ≤ A0 / (a * g0) := fun u =>
    (hρ0Ψ u).trans (div_le_div_of_nonneg_right (min_le_right _ _) hc.le)
  have hM00 : ∀ u, 0 ≤ M0 u := fun u => siteMean_nonneg hg (div_nonneg (hΨ00 u) (hp0 _).le)
  have hM0A : ∀ u, M0 u ≤ A0 / (a * g0) := fun u => by
    refine (siteMean_le hg (div_nonneg (hΨ00 u) (hp0 _).le)).trans ?_
    rw [div_div]
    exact div_le_div₀ hA0 (hΨ0A u) hc (mul_le_mul_of_nonneg_right (hpa _) hg0.le)
  have hM0m : Measurable M0 := measurable_siteMean_div hg hp0 hΨ0m hΨ00
  -- integrability
  have iΨ : Integrable Ψ (torusVolume d) :=
    Integrable.of_bound hΨm.aestronglyMeasurable CΨ (hΨC.mono fun u hu => by
      rwa [Real.norm_eq_abs, abs_of_nonneg (hΨ0 u)])
  have iΨ0 : Integrable Ψ0 (torusVolume d) :=
    integrable_of_bdd hΨ0m (C := A0) fun u => by rw [abs_of_nonneg (hΨ00 u)]; exact hΨ0A u
  have iT : Integrable T (torusVolume d) :=
    Integrable.of_bound hTm.aestronglyMeasurable CΨ (hTC.mono fun u hu => by
      rwa [Real.norm_eq_abs, abs_of_nonneg (hT0 u)])
  have iρ : Integrable ρ (torusVolume d) :=
    Integrable.of_bound hρm.aestronglyMeasurable (CΨ / (a * g0)) (hΨC.mono fun u hu => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hρ0 u)]
      exact (hρΨ u).trans (div_le_div_of_nonneg_right hu hc.le))
  have iρ0 : Integrable ρ0 (torusVolume d) :=
    integrable_of_bdd hρ0m (C := A0 / (a * g0)) fun u => by
      rw [abs_of_nonneg (hρ00 u)]; exact hρ0A u
  have iM0 : Integrable M0 (torusVolume d) :=
    integrable_of_bdd hM0m (C := A0 / (a * g0)) fun u => by
      rw [abs_of_nonneg (hM00 u)]; exact hM0A u
  -- smooth functions
  set F : Torus d → ℝ := fluxAvg K g p η
  have hFeq : F = trigSum K fun k σ => fluxMode g p k σ η := funext fun u =>
      fluxAvg_eq_trigSum p η u
  have hFc : Continuous F := hFeq ▸ continuous_trigSum _
  have hF0 : ∀ u, 0 ≤ F u := fluxAvg_nonneg hg (fun x => (hp0 x).le) η
  set S : Torus d → ℝ := smooth K Ψ
  set S0 : Torus d → ℝ := smooth K Ψ0
  have hSc : Continuous S := continuous_smooth K iΨ
  have hS0c : Continuous S0 := continuous_smooth K iΨ0
  have hS0S : ∀ u, S0 u ≤ S u := smooth_mono K iΨ0 iΨ fun u => min_le_left _ _
  have hS00 : ∀ u, 0 ≤ S0 u := smooth_nonneg K hΨ00
  have hS0A : ∀ u, S0 u ≤ A0 := smooth_le hK iΨ0 hΨ0A
  set φ1 : Torus d → ℝ := fun u => F (siteEmbed (cell N u))
  set S1 : Torus d → ℝ := fun u => S0 (siteEmbed (cell N u))
  have hω1 : ∀ u, |φ1 u - F u| ≤ G * cellOsc d K N := fun u => by
    simp only [φ1, hFeq]
    exact abs_trigSum_sub_cell_le hYm u
  have hω2 : ∀ u, |S1 u - S0 u| ≤ A0 * cellOsc d K N := fun u => by
    simp only [S1, S0, smooth_eq_trigSum iΨ0]
    refine abs_trigSum_sub_cell_le (fun k σ => ?_) u
    refine abs_integral_le_integral_abs.trans ?_
    have h1 : ∫ w, |mode k σ w * Ψ0 w| ∂torusVolume d ≤ ∫ _w, A0 ∂torusVolume d := by
      refine integral_mono (integrable_mode_mul k σ iΨ0).abs (integrable_const _) fun w => ?_
      simp only
      rw [abs_mul, abs_of_nonneg (hΨ00 w)]
      exact (mul_le_of_le_one_left (hΨ00 w) (abs_mode_le k σ w)).trans (hΨ0A w)
    simpa using h1
  -- Step A: expansion of the Fejér-weighted sum
  have eA : (fejerSum d K fun k σ => (densityMode k σ η - ∫ u, mode k σ u * ρ u ∂torusVolume d) *
        (fluxMode g p k σ η - ∫ u, mode k σ u * Ψ u ∂torusVolume d)) =
      (∑ x, (η x : ℝ) * F (siteEmbed x)) / (N : ℝ) ^ d -
      (∑ x, (η x : ℝ) * S (siteEmbed x)) / (N : ℝ) ^ d -
      (∫ u, ρ u * F u ∂torusVolume d) + ∫ u, ρ u * S u ∂torusVolume d := by
    have h1 := sum_mul_trigSum (K := K) (fun k σ => fluxMode g p k σ η) η
    have h2 := sum_mul_trigSum (K := K) (fun k σ => ∫ w, mode k σ w * Ψ w ∂torusVolume d) η
    have h3 := integral_mul_trigSum (K := K) (fun k σ => fluxMode g p k σ η) iρ
    have h4 := integral_mul_trigSum (K := K) (fun k σ => ∫ w, mode k σ w * Ψ w ∂torusVolume d) iρ
    simp only [← smooth_eq_trigSum iΨ] at h2 h4
    rw [hFeq, h1, h2, h3, h4, ← fejerSum_sub, ← fejerSum_sub, ← fejerSum_add]
    congr 1
    funext k σ
    ring
  -- Step B, C: the truncated part
  have hSsplit : ∀ u, S u = S0 u + smooth K (fun w => Ψ w - Ψ0 w) u := by
    intro u
    have h1 := smooth_add_of_integrable (K := K) (f := Ψ0) (h := fun w => Ψ w - Ψ0 w) iΨ0
      (iΨ.sub iΨ0) u
    rw [← h1]
    exact congrArg (fun f => smooth K f u) (funext fun w => by ring)
  have iFT : Integrable (fun u => F u * T u) (torusVolume d) :=
    (integrable_mul_continuous iT hFc).congr (Eventually.of_forall fun u => mul_comm _ _)
  have eC : (∑ x, (η x : ℝ) * S (siteEmbed x)) / (N : ℝ) ^ d ≤
      (∑ x, (η x : ℝ) * S0 (siteEmbed x)) / (N : ℝ) ^ d +
        c₁ * ∫ u, F u * T u ∂torusVolume d := by
    simp only [hSsplit, mul_add, Finset.sum_add_distrib, add_div]
    refine add_le_add_right ?_ _
    refine (sum_mul_smooth_le hg ha hpa (iΨ.sub iΨ0) hdiff0 η).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc₁
    refine integral_mono ((integrable_mul_continuous (iΨ.sub iΨ0) hFc).congr
      (Eventually.of_forall fun u => mul_comm _ _)) iFT fun u => ?_
    exact mul_le_mul_of_nonneg_left (hdiffT u) (hF0 u)
  -- Step D
  have eD : ∫ u, ρ u * F u ∂torusVolume d ≤ (∫ u, ρ0 u * F u ∂torusVolume d) +
      c₁ * ∫ u, F u * T u ∂torusVolume d := by
    rw [← integral_const_mul, ← integral_add (integrable_mul_continuous iρ0 hFc)
      (iFT.const_mul _)]
    refine integral_mono (integrable_mul_continuous iρ hFc)
      ((integrable_mul_continuous iρ0 hFc).add (iFT.const_mul _)) fun u => ?_
    have := mul_le_mul_of_nonneg_right (hρT u) (hF0 u)
    simp only
    linarith
  -- Step E
  have eE : ∫ u, ρ0 u * S0 u ∂torusVolume d ≤ ∫ u, ρ u * S u ∂torusVolume d :=
    integral_mono (integrable_mul_continuous iρ0 hS0c) (integrable_mul_continuous iρ hSc)
      fun u => mul_le_mul (hρ0ρ u) (hS0S u) (hS00 u) (hρ0 u)
  -- Step F
  have iF2 : Integrable (fun u => F u ^ 2) (torusVolume d) := integrable_of_continuous (hFc.pow 2)
  have iT2 : Integrable (fun u => T u ^ 2) (torusVolume d) :=
    Integrable.of_bound (hTm.pow_const 2).aestronglyMeasurable (CΨ ^ 2) (hTC.mono fun u hu => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hT0 u) hu 2)
  have eF : 2 * (c₁ * ∫ u, F u * T u ∂torusVolume d) ≤
      c₁ * κ * (∫ u, F u ^ 2 ∂torusVolume d) + c₁ / κ * ∫ u, T u ^ 2 ∂torusVolume d := by
    have h1 : 2 * ∫ u, F u * T u ∂torusVolume d ≤
        κ * (∫ u, F u ^ 2 ∂torusVolume d) + 1 / κ * ∫ u, T u ^ 2 ∂torusVolume d := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (iF2.const_mul _) (iT2.const_mul _)]
      refine integral_mono (iFT.const_mul _) ((iF2.const_mul _).add (iT2.const_mul _))
        fun u => ?_
      simp only
      have h2 : 0 ≤ (κ * F u - T u) ^ 2 / κ := by positivity
      have h3 : (κ * F u - T u) ^ 2 / κ = κ * F u ^ 2 + 1 / κ * T u ^ 2 - 2 * (F u * T u) := by
        field_simp
        ring
      linarith
    have h4 := mul_le_mul_of_nonneg_left h1 hc₁
    have h5 : c₁ * (κ * (∫ u, F u ^ 2 ∂torusVolume d) + 1 / κ * ∫ u, T u ^ 2 ∂torusVolume d) =
        c₁ * κ * (∫ u, F u ^ 2 ∂torusVolume d) + c₁ / κ * ∫ u, T u ^ 2 ∂torusVolume d := by ring
    linarith
  -- Step G: cutoff
  have eG : (∑ x, ((η x : ℝ) - siteMean g (F (siteEmbed x) / p x)) *
        ((F (siteEmbed x) - S0 (siteEmbed x)) * cutoff A (F (siteEmbed x)))) / (N : ℝ) ^ d +
      (∑ x, siteMean g (F (siteEmbed x) / p x) *
        ((F (siteEmbed x) - S0 (siteEmbed x)) * cutoff A (F (siteEmbed x)))) / (N : ℝ) ^ d ≤
      (∑ x, (η x : ℝ) * F (siteEmbed x)) / (N : ℝ) ^ d -
        (∑ x, (η x : ℝ) * S0 (siteEmbed x)) / (N : ℝ) ^ d := by
    rw [← add_div, ← sub_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) hn.le
    set φ := F (siteEmbed x)
    set s := S0 (siteEmbed x)
    have h1 : (φ - s) * cutoff A φ ≤ φ - s := by
      rcases le_or_gt φ A with h | h
      · rw [cutoff_eq_one hA h, mul_one]
      · refine mul_le_of_le_one_right ?_ (cutoff_le_one A φ)
        linarith [hS0A (siteEmbed x)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (η x))
    linarith
  -- Step H, I: the monotone part, as an integral over cells
  have eH : (∑ x, siteMean g (F (siteEmbed x) / p x) *
        ((F (siteEmbed x) - S0 (siteEmbed x)) * cutoff A (F (siteEmbed x)))) / (N : ℝ) ^ d =
      ∫ u, siteMean g (φ1 u / P u) * ((φ1 u - S1 u) * cutoff A (φ1 u)) ∂torusVolume d :=
    (integral_comp_cell fun x => siteMean g (F (siteEmbed x) / p x) *
      ((F (siteEmbed x) - S0 (siteEmbed x)) * cutoff A (F (siteEmbed x)))).symm
  have iH : Integrable (fun u => siteMean g (φ1 u / P u) * ((φ1 u - S1 u) * cutoff A (φ1 u)))
      (torusVolume d) :=
    integrable_comp_cell fun x => siteMean g (F (siteEmbed x) / p x) *
      ((F (siteEmbed x) - S0 (siteEmbed x)) * cutoff A (F (siteEmbed x)))
  have iMF : Integrable (fun u => (M0 u - ρ0 u) * F u) (torusVolume d) :=
    integrable_mul_continuous (iM0.sub iρ0) hFc
  have iMΨ : Integrable (fun u => (M0 u - ρ0 u) * Ψ0 u) (torusVolume d) :=
    (iM0.sub iρ0).mul_bdd (c := A0) hΨ0m.aestronglyMeasurable (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hΨ00 u)]; exact hΨ0A u)
  have iSd : Integrable (fun u => |S0 u - Ψ0 u|) (torusVolume d) :=
    ((integrable_of_continuous hS0c).sub iΨ0).abs
  set w₁ := G * cellOsc d K N
  set w₂ := A0 * cellOsc d K N
  have hw₁ : 0 ≤ w₁ := by positivity
  have hw₂ : 0 ≤ w₂ := by positivity
  have eI : (∫ u, (M0 u - ρ0 u) * F u ∂torusVolume d) -
      (∫ u, (M0 u - ρ0 u) * Ψ0 u ∂torusVolume d) -
      (2 * (A0 / (a * g0)) / A * (∫ u, F u ^ 2 ∂torusVolume d) +
        (2 * A / (a * g0) + A0 / (a * g0)) * (∫ u, |S0 u - Ψ0 u| ∂torusVolume d) +
        (2 * (A0 / (a * g0)) / A * w₁ ^ 2 + 2 * A / (a * g0) * w₂ + A0 / (a * g0) * w₁)) ≤
      (∫ u, siteMean g (φ1 u / P u) * ((φ1 u - S1 u) * cutoff A (φ1 u)) ∂torusVolume d) -
        ∫ u, ρ0 u * (F u - S0 u) ∂torusVolume d := by
    have iρF : Integrable (fun u => ρ0 u * (F u - S0 u)) (torusVolume d) :=
      integrable_mul_continuous iρ0 (hFc.sub hS0c)
    rw [← integral_sub iH iρF]
    have i1 : Integrable (fun u => (M0 u - ρ0 u) * F u - (M0 u - ρ0 u) * Ψ0 u) (torusVolume d) :=
      iMF.sub iMΨ
    have i2 : Integrable (fun u => 2 * (A0 / (a * g0)) / A * F u ^ 2 +
        (2 * A / (a * g0) + A0 / (a * g0)) * |S0 u - Ψ0 u| +
        (2 * (A0 / (a * g0)) / A * w₁ ^ 2 + 2 * A / (a * g0) * w₂ + A0 / (a * g0) * w₁))
        (torusVolume d) :=
      ((iF2.const_mul _).add (iSd.const_mul _)).add (integrable_const _)
    have e1 : (∫ u, (M0 u - ρ0 u) * F u ∂torusVolume d) -
      (∫ u, (M0 u - ρ0 u) * Ψ0 u ∂torusVolume d) -
      (2 * (A0 / (a * g0)) / A * (∫ u, F u ^ 2 ∂torusVolume d) +
        (2 * A / (a * g0) + A0 / (a * g0)) * (∫ u, |S0 u - Ψ0 u| ∂torusVolume d) +
        (2 * (A0 / (a * g0)) / A * w₁ ^ 2 + 2 * A / (a * g0) * w₂ + A0 / (a * g0) * w₁)) =
        ∫ u, (((M0 u - ρ0 u) * F u - (M0 u - ρ0 u) * Ψ0 u) -
          (2 * (A0 / (a * g0)) / A * F u ^ 2 +
          (2 * A / (a * g0) + A0 / (a * g0)) * |S0 u - Ψ0 u| +
          (2 * (A0 / (a * g0)) / A * w₁ ^ 2 + 2 * A / (a * g0) * w₂ + A0 / (a * g0) * w₁)))
          ∂torusVolume d := by
      have i3 : Integrable (fun u => 2 * (A0 / (a * g0)) / A * F u ^ 2 +
          (2 * A / (a * g0) + A0 / (a * g0)) * |S0 u - Ψ0 u|) (torusVolume d) :=
        (iF2.const_mul _).add (iSd.const_mul _)
      rw [integral_sub i1 i2, integral_sub iMF iMΨ, integral_add i3 (integrable_const _),
        integral_add (iF2.const_mul _) (iSd.const_mul _), integral_const_mul, integral_const_mul]
      simp
    rw [e1]
    refine integral_mono (i1.sub i2) (iH.sub iρF) fun u => ?_
    simp only
    have hφ1 : 0 ≤ φ1 u := hF0 _
    have h1 := pointwise_lower hg (φ := φ1 u) (ψ := Ψ0 u) (S := S1 u) ha (hpa (cell N u)) hA hA0A
      hφ1 (hΨ00 u) (hΨ0A u)
    have h2 := hω1 u
    have h3 := hω2 u
    have hcA : 0 ≤ A0 / (a * g0) := by positivity
    have h4 : φ1 u ^ 2 ≤ 2 * F u ^ 2 + 2 * w₁ ^ 2 := by
      have h5 : (φ1 u - F u) ^ 2 ≤ w₁ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      nlinarith [sq_nonneg (φ1 u - 2 * F u)]
    have h6 : A0 / (a * g0) * (φ1 u ^ 2 / A) ≤
        2 * (A0 / (a * g0)) / A * F u ^ 2 + 2 * (A0 / (a * g0)) / A * w₁ ^ 2 := by
      have h7 := div_le_div_of_nonneg_right h4 hA.le
      have h8 := mul_le_mul_of_nonneg_left h7 hcA
      refine h8.trans (le_of_eq ?_)
      field_simp
    have h9 : 2 * A / (a * g0) * |Ψ0 u - S1 u| ≤
        2 * A / (a * g0) * |S0 u - Ψ0 u| + 2 * A / (a * g0) * w₂ := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h10 := abs_sub_le (Ψ0 u) (S0 u) (S1 u)
      rw [abs_sub_comm (Ψ0 u) (S0 u), abs_sub_comm (S0 u) (S1 u)] at h10
      linarith
    have h11 : -(A0 / (a * g0) * w₁) ≤ M0 u * (φ1 u - F u) := by
      have h12 := mul_le_mul_of_nonneg_left (neg_abs_le (φ1 u - F u)) (hM00 u)
      have h13 := mul_le_mul (hM0A u) h2 (abs_nonneg _) hcA
      linarith
    have h14 : -(A0 / (a * g0) * |S0 u - Ψ0 u|) ≤ ρ0 u * (S0 u - Ψ0 u) := by
      have h12 := mul_le_mul_of_nonneg_left (neg_abs_le (S0 u - Ψ0 u)) (hρ00 u)
      have h13 := mul_le_mul_of_nonneg_right (hρ0A u) (abs_nonneg (S0 u - Ψ0 u))
      linarith
    have h15 : siteMean g (Ψ0 u / p (cell N u)) = M0 u := rfl
    rw [h15] at h1
    have h16 : siteMean g (φ1 u / P u) = siteMean g (φ1 u / p (cell N u)) := rfl
    rw [h16]
    linarith
  -- the environment terms
  have eW : -(G * fejerSum d K (fun k σ => |envDiff g p Ψ0 ρ0 (mode k σ)|)) ≤
      ∫ u, (M0 u - ρ0 u) * F u ∂torusVolume d := by
    have h1 := integral_mul_trigSum (K := K) (fun k σ => fluxMode g p k σ η) (iM0.sub iρ0)
    rw [← hFeq] at h1
    have h2 : ∫ u, (M0 u - ρ0 u) * F u ∂torusVolume d =
        fejerSum d K fun k σ => envDiff g p Ψ0 ρ0 (mode k σ) * fluxMode g p k σ η := by
      refine h1.trans ?_
      congr 1
      funext k σ
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)
    rw [h2, ← fejerSum_const_mul]
    refine neg_le_of_abs_le ((abs_fejerSum_le _).trans (fejerSum_mono fun k σ => ?_))
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hYm k σ) (abs_nonneg _)
  have eW2 : ∫ u, (M0 u - ρ0 u) * Ψ0 u ∂torusVolume d ≤ |envDiff g p Ψ0 ρ0 Ψ0| := le_abs_self _
  have eρ : ∫ u, ρ0 u * (F u - S0 u) ∂torusVolume d =
      (∫ u, ρ0 u * F u ∂torusVolume d) - ∫ u, ρ0 u * S0 u ∂torusVolume d := by
    rw [← integral_sub (integrable_mul_continuous iρ0 hFc) (integrable_mul_continuous iρ0 hS0c)]
    exact integral_congr_ae (Eventually.of_forall fun u => by simp only [mul_sub])
  rw [eA]
  rw [eρ] at eI
  rw [← eH] at eI
  change _ - (c₁ * κ + 2 * (A0 / (a * g0)) / A) * (∫ u, F u ^ 2 ∂torusVolume d) -
    (c₁ / κ * (∫ u, T u ^ 2 ∂torusVolume d) + (2 * A / (a * g0) + A0 / (a * g0)) *
      (∫ u, |S0 u - Ψ0 u| ∂torusVolume d) + (2 * (A0 / (a * g0)) / A * w₁ ^ 2 +
        2 * A / (a * g0) * w₂ + A0 / (a * g0) * w₁) +
      (G * fejerSum d K (fun k σ => |envDiff g p Ψ0 ρ0 (mode k σ)|) + |envDiff g p Ψ0 ρ0 Ψ0|)) ≤ _
  linarith

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
