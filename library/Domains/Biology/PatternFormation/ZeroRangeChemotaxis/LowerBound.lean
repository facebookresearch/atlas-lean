/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Cell

import Mathlib.Tactic

/-!
# Trigonometric polynomials with Fejér weights

Weighted sums over frequencies, the oscillation of trigonometric polynomials inside the cells of the
lattice, and an elementary lower bound for products of densities and fugacities with a cutoff.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ENNReal Real

variable {d N K Q : ℕ} {g : ℕ → ℝ} {gs g0 : ℝ}

/-- Trigonometric polynomial with coefficients `c` and Fejér weights: `fejerSum` of the functions
`mode k σ` times `c k σ`. -/
noncomputable def trigSum (K : ℕ) (c : (Fin d → ℤ) → Bool → ℝ) (u : Torus d) : ℝ :=
  (1 / K : ℝ) ^ d * ∑ P : Fin d → Fin K × Fin K, ∑ σ, mode (freq P) σ u * c (freq P) σ

/-- Weighted sum over frequencies: `K⁻ᵈ` times the sum of `c (freq P) σ` over the families `P` of
`d` pairs of indices below `K` and over `σ`. -/
noncomputable def fejerSum (d K : ℕ) (c : (Fin d → ℤ) → Bool → ℝ) : ℝ :=
  (1 / K : ℝ) ^ d * ∑ P : Fin d → Fin K × Fin K, ∑ σ, c (freq P) σ

/-- The weighted sum `fejerSum` is monotone. -/
theorem fejerSum_mono {c c' : (Fin d → ℤ) → Bool → ℝ} (h : ∀ k σ, c k σ ≤ c' k σ) :
    fejerSum d K c ≤ fejerSum d K c' :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => h _ _)
    (by positivity)

/-- The weighted sum `fejerSum` of nonnegative terms is nonnegative. -/
theorem fejerSum_nonneg {c : (Fin d → ℤ) → Bool → ℝ} (h : ∀ k σ, 0 ≤ c k σ) : 0 ≤ fejerSum d K c :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h _ _)

/-- The absolute value of `fejerSum` is at most `fejerSum` of the absolute values. -/
theorem abs_fejerSum_le (c : (Fin d → ℤ) → Bool → ℝ) :
    |fejerSum d K c| ≤ fejerSum d K fun k σ => |c k σ| := by
  rw [fejerSum, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)

/-- Constant factors come out of the weighted sum `fejerSum`. -/
theorem fejerSum_const_mul (C : ℝ) (c : (Fin d → ℤ) → Bool → ℝ) :
    fejerSum d K (fun k σ => C * c k σ) = C * fejerSum d K c := by
  simp only [fejerSum, ← Finset.mul_sum]
  ring

/-- The weighted sum `fejerSum` commutes with subtraction. -/
theorem fejerSum_sub (c c' : (Fin d → ℤ) → Bool → ℝ) :
    fejerSum d K (fun k σ => c k σ - c' k σ) = fejerSum d K c - fejerSum d K c' := by
  simp only [fejerSum, Finset.sum_sub_distrib]
  ring

/-- The weighted sum `fejerSum` is additive. -/
theorem fejerSum_add (c c' : (Fin d → ℤ) → Bool → ℝ) :
    fejerSum d K (fun k σ => c k σ + c' k σ) = fejerSum d K c + fejerSum d K c' := by
  simp only [fejerSum, Finset.sum_add_distrib]
  ring

/-- The trigonometric polynomials `trigSum` are continuous. -/
theorem continuous_trigSum (c : (Fin d → ℤ) → Bool → ℝ) : Continuous (trigSum K c) := by
  unfold trigSum; fun_prop

/-- The smoothing of an integrable function is the `trigSum` of its Fourier modes. -/
theorem smooth_eq_trigSum {f : Torus d → ℝ} (hf : Integrable f (torusVolume d)) (u : Torus d) :
    smooth K f u = trigSum K (fun k σ => ∫ w, mode k σ w * f w ∂torusVolume d) u :=
  smooth_eq K hf u

/-- The Fejér average `fluxAvg` is the `trigSum` of the modes `fluxMode` of the exit rates. -/
theorem fluxAvg_eq_trigSum (p : Site d N → ℝ) (η : Config d N) (u : Torus d) :
    fluxAvg K g p η u = trigSum K (fun k σ => fluxMode g p k σ η) u := by
  simp only [fluxAvg, trigSum, fejer_sub_eq, fluxMode, mul_div_assoc', ← Finset.sum_div]
  congr 1
  simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The lattice mean of `η` times `trigSum K c` is the `fejerSum` of `densityMode` times `c`. -/
theorem sum_mul_trigSum (c : (Fin d → ℤ) → Bool → ℝ) (η : Config d N) :
    (∑ x : Site d N, (η x : ℝ) * trigSum K c (siteEmbed x)) / (N : ℝ) ^ d =
      fejerSum d K fun k σ => densityMode k σ η * c k σ := by
  simp only [trigSum, fejerSum, densityMode, div_mul_eq_mul_div, ← Finset.sum_div, mul_div_assoc']
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun x _ => by ring

/-- The integral of `f` times `trigSum K c` is the `fejerSum` of the modes of `f` times `c`. -/
theorem integral_mul_trigSum (c : (Fin d → ℤ) → Bool → ℝ) {f : Torus d → ℝ}
    (hf : Integrable f (torusVolume d)) :
    ∫ u, f u * trigSum K c u ∂torusVolume d =
      fejerSum d K fun k σ => (∫ u, mode k σ u * f u ∂torusVolume d) * c k σ := by
  have h1 : ∀ u, f u * trigSum K c u = (1 / K : ℝ) ^ d * ∑ P : Fin d → Fin K × Fin K, ∑ σ,
      (mode (freq P) σ u * f u) * c (freq P) σ := by
    intro u
    simp only [trigSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun σ _ => by ring
  simp only [h1]
  rw [integral_const_mul, integral_finsetSum _ fun P _ => integrable_finsetSum _ fun σ _ =>
    (integrable_mode_mul _ _ hf).mul_const _]
  rw [fejerSum]
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [integral_finsetSum _ fun σ _ => (integrable_mode_mul _ _ hf).mul_const _]
  exact Finset.sum_congr rfl fun σ _ => integral_mul_const _ _

/-- The weighted sum `fejerSum` of `(∑_i 2 π |k_i|) / N`. -/
noncomputable def cellOsc (d K N : ℕ) : ℝ :=
  fejerSum d K fun k _ => (∑ i, 2 * π * |(k i : ℝ)|) / N

/-- The oscillation bound `cellOsc` is nonnegative. -/
theorem cellOsc_nonneg : 0 ≤ cellOsc d K N := fejerSum_nonneg fun _ _ => by positivity

/-- For `|c| ≤ C`, `trigSum K c` at `u` and at its lattice point differ by at most `C * cellOsc`. -/
theorem abs_trigSum_sub_cell_le [NeZero N] {c : (Fin d → ℤ) → Bool → ℝ} {C : ℝ}
    (hc : ∀ k σ, |c k σ| ≤ C) (u : Torus d) :
    |trigSum K c (siteEmbed (cell N u)) - trigSum K c u| ≤ C * cellOsc d K N := by
  have h1 : trigSum K c (siteEmbed (cell N u)) - trigSum K c u = fejerSum d K fun k σ =>
      (mode k σ (siteEmbed (cell N u)) - mode k σ u) * c k σ := by
    simp only [trigSum, fejerSum, ← mul_sub, ← Finset.sum_sub_distrib, sub_mul]
  rw [h1, cellOsc, ← fejerSum_const_mul]
  refine (abs_fejerSum_le _).trans (fejerSum_mono fun k σ => ?_)
  rw [abs_mul, abs_sub_comm, mul_comm]
  exact mul_le_mul (hc k σ) (abs_mode_sub_mode_cell_le k σ u) (abs_nonneg _)
    ((abs_nonneg _).trans (hc k σ))

/-- Bounded measurable functions on the torus are integrable. -/
theorem integrable_of_bdd {f : Torus d → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ u, |f u| ≤ C) :
    Integrable f (torusVolume d) :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)

/-- The piecewise linear function `max 0 (min 1 (2 - φ / A))` of `φ`. -/
noncomputable def cutoff (A φ : ℝ) : ℝ := max 0 (min 1 (2 - φ / A))

private theorem cutoff_nonneg (A φ : ℝ) : 0 ≤ cutoff A φ := le_max_left _ _

/-- The function `cutoff A` is at most `1`. -/
theorem cutoff_le_one (A φ : ℝ) : cutoff A φ ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- For `A > 0`, the function `cutoff A` is `1` on `(-∞, A]`. -/
theorem cutoff_eq_one {A φ : ℝ} (hA : 0 < A) (h : φ ≤ A) : cutoff A φ = 1 := by
  have h1 : φ / A ≤ 1 := (div_le_one hA).2 h
  rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem cutoff_eq_zero {A φ : ℝ} (hA : 0 < A) (h : 2 * A ≤ φ) : cutoff A φ = 0 := by
  have h1 : 2 ≤ φ / A := (le_div_iff₀ hA).2 h
  rw [cutoff, max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

private theorem abs_cutoff_sub_le {A : ℝ} (hA : 0 < A) (φ φ' : ℝ) :
    |cutoff A φ - cutoff A φ'| ≤ |φ - φ'| / A := by
  have h1 : |cutoff A φ - cutoff A φ'| ≤ |min 1 (2 - φ / A) - min 1 (2 - φ' / A)| := by
    have := abs_max_sub_max_le_max 0 (min 1 (2 - φ / A)) 0 (min 1 (2 - φ' / A))
    simpa [cutoff] using this
  have h2 : |min 1 (2 - φ / A) - min 1 (2 - φ' / A)| ≤ |(2 - φ / A) - (2 - φ' / A)| := by
    have := abs_min_sub_min_le_max 1 (2 - φ / A) 1 (2 - φ' / A)
    simpa using this
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [show (2 - φ / A) - (2 - φ' / A) = -((φ - φ') / A) by ring, abs_neg, abs_div, abs_of_pos hA]

/-- For `0 ≤ S ≤ A` and `A > 0`, the function `(φ - S) * cutoff A φ` of `φ` is an `IsTest`. -/
theorem isTest_cutoff {A S : ℝ} (hA : 0 < A) (hS0 : 0 ≤ S) (hSA : S ≤ A) :
    IsTest (2 * A) (2 * A + 3) fun φ => (φ - S) * cutoff A φ := by
  have hc := cutoff_nonneg A
  have hc1 := cutoff_le_one A
  have habs : ∀ φ, 0 ≤ φ → φ ≤ 2 * A → |φ - S| ≤ 2 * A := fun φ h0 h1 => by
    rw [abs_le]; constructor <;> linarith
  have key : ∀ φ φ', 0 ≤ φ → 0 ≤ φ' → φ ≤ 2 * A →
      |(φ - S) * cutoff A φ - (φ' - S) * cutoff A φ'| ≤ (2 * A + 3) * |φ - φ'| := by
    intro φ φ' h0 h0' h1
    have e : (φ - S) * cutoff A φ - (φ' - S) * cutoff A φ' =
        (φ - S) * (cutoff A φ - cutoff A φ') + (φ - φ') * cutoff A φ' := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hc φ')]
    have h2 := mul_le_mul (habs φ h0 h1) (abs_cutoff_sub_le hA φ φ') (abs_nonneg _)
      (by positivity)
    have h3 : 2 * A * (|φ - φ'| / A) = 2 * |φ - φ'| := by field_simp
    have h4 := mul_le_mul_of_nonneg_left (hc1 φ') (abs_nonneg (φ - φ'))
    have h5 : 0 ≤ 2 * A * |φ - φ'| := by positivity
    linarith
  refine ⟨fun φ h0 => ?_, fun φ φ' h0 h0' => ?_, fun φ hφ => by
    simp [cutoff_eq_zero hA hφ]⟩
  · rcases le_or_gt φ (2 * A) with h1 | h1
    · rw [abs_mul, abs_of_nonneg (hc φ)]
      have := mul_le_mul (habs φ h0 h1) (hc1 φ) (hc φ) (by positivity)
      linarith
    · rw [cutoff_eq_zero hA h1.le, mul_zero, abs_zero]
      positivity
  · rcases le_or_gt φ (2 * A) with h1 | h1
    · exact key φ φ' h0 h0' h1
    · rcases le_or_gt φ' (2 * A) with h2 | h2
      · have := key φ' φ h0' h0 h2
        rwa [abs_sub_comm, abs_sub_comm φ' φ] at this
      · simp only [cutoff_eq_zero hA h1.le, cutoff_eq_zero hA h2.le, mul_zero, sub_self, abs_zero]
        positivity

/-- Pointwise comparison of the cut-off local-equilibrium term with the linear term. -/
theorem pointwise_lower (hg : IsRate g gs g0) {a P A A0 φ ψ S : ℝ} (ha : 0 < a) (hP : a ≤ P)
    (hA : 0 < A) (hA0 : A0 ≤ A) (hφ : 0 ≤ φ) (hψ : 0 ≤ ψ) (hψA : ψ ≤ A0) :
    siteMean g (ψ / P) * (φ - ψ) - (A0 / (a * g0)) * (φ ^ 2 / A) -
        (2 * A / (a * g0)) * |ψ - S| ≤
      siteMean g (φ / P) * ((φ - S) * cutoff A φ) := by
  have hg0 := hg.slope_pos
  have hP0 : 0 < P := ha.trans_le hP
  have hMle : ∀ {x : ℝ}, 0 ≤ x → siteMean g (x / P) ≤ x / (a * g0) := fun {x} hx => by
    refine (siteMean_le hg (div_nonneg hx hP0.le)).trans ?_
    rw [div_div]
    exact div_le_div_of_nonneg_left hx (by positivity) (mul_le_mul_of_nonneg_right hP hg0.le)
  have hM0 : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ siteMean g (x / P) := fun {x} hx =>
    siteMean_nonneg hg (div_nonneg hx hP0.le)
  have hc := cutoff_nonneg A φ
  have hc1 := cutoff_le_one A φ
  -- monotonicity
  have hmon : siteMean g (ψ / P) * (φ - ψ) * cutoff A φ ≤
      siteMean g (φ / P) * (φ - ψ) * cutoff A φ := by
    refine mul_le_mul_of_nonneg_right ?_ hc
    rcases le_total ψ φ with h | h
    · exact mul_le_mul_of_nonneg_right (siteMean_mono hg (div_nonneg hψ hP0.le)
        (div_le_div_of_nonneg_right h hP0.le)) (sub_nonneg.2 h)
    · exact mul_le_mul_of_nonpos_right (siteMean_mono hg (div_nonneg hφ hP0.le)
        (div_le_div_of_nonneg_right h hP0.le)) (sub_nonpos.2 h)
  -- the part removed by the cutoff
  have hcut : siteMean g (ψ / P) * (φ - ψ) * (1 - cutoff A φ) ≤
      (A0 / (a * g0)) * (φ ^ 2 / A) := by
    rcases le_or_gt φ A with h | h
    · rw [cutoff_eq_one hA h, sub_self, mul_zero]
      have := hψ.trans hψA
      positivity
    · have h1 : φ ≤ φ ^ 2 / A := by
        rw [le_div_iff₀ hA]; nlinarith
      have h2 : (φ - ψ) * (1 - cutoff A φ) ≤ φ ^ 2 / A := by
        have h3 : (φ - ψ) * (1 - cutoff A φ) ≤ φ * 1 :=
          mul_le_mul (by linarith) (by linarith) (by linarith) hφ
        linarith
      rw [mul_assoc]
      have h4 : siteMean g (ψ / P) ≤ A0 / (a * g0) :=
        (hMle hψ).trans (div_le_div_of_nonneg_right hψA (by positivity))
      have h5 : 0 ≤ (φ - ψ) * (1 - cutoff A φ) :=
        mul_nonneg (by linarith) (by linarith)
      exact mul_le_mul h4 h2 h5 (div_nonneg (hψ.trans hψA) (by positivity))
  -- the smoothing error
  have hsm : -((2 * A / (a * g0)) * |ψ - S|) ≤
      siteMean g (φ / P) * (ψ - S) * cutoff A φ := by
    rcases le_or_gt φ (2 * A) with h | h
    · have h1 : siteMean g (φ / P) * cutoff A φ ≤ 2 * A / (a * g0) :=
        (mul_le_of_le_one_right (hM0 hφ) hc1).trans
          ((hMle hφ).trans (div_le_div_of_nonneg_right h (by positivity)))
      have h2 : 0 ≤ siteMean g (φ / P) * cutoff A φ := mul_nonneg (hM0 hφ) hc
      have h3 := neg_abs_le (ψ - S)
      have h4 := mul_le_mul_of_nonneg_left h3 h2
      have h5 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (ψ - S))
      linarith
    · rw [cutoff_eq_zero hA h.le, mul_zero, neg_nonpos]
      positivity
  nlinarith

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
