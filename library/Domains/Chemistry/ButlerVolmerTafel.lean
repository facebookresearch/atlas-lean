/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.Kinetics.ButlerVolmer

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public section

/-!
# Tafel asymptotes of the Butler–Volmer current

The module `Domains.Chemistry.ButlerVolmerTafel` proves the two Tafel asymptotes,
their slopes and extrapolated intercepts, and the exact anodic correction and its
normalized limit, for positive exchange current, independently positive transfer coefficients,
natural electron count at least one, and positive temperature factor.

## Main results

- `WantedExt.Chemistry.butler_volmer_tafel_asymptotes`

## References

M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare, Spring 2014,
Lecture 13, §3B (Tafel response, slope and intercept, Fig. 1: asymptotic straight lines and
exchange-current intercept); E. R. Cohen et al., *Quantities, Units and Symbols in Physical
Chemistry* (IUPAC Green Book), 3rd ed. (2007), §2.13, p. 72 (experimental Tafel slope at fixed
concentrations, temperature and pressure; note 25 uses complementary transfer coefficients),
[doi:10.1039/9781847557889](https://doi.org/10.1039/9781847557889).
-/

namespace WantedExt.Chemistry

open Filter Topology
open Domains.Chemistry.Kinetics.ButlerVolmer

private theorem anodic_limit {j₀ αₐ α_c n f : ℝ} (hj : 0 < j₀) (ha : 0 < αₐ)
    (hc : 0 < α_c) (hn : 0 < n) (hf : 0 < f) :
    Tendsto (fun η => η - Real.log (netCurrentDensity j₀ αₐ α_c n f η / j₀) /
      (αₐ * n * f)) atTop (𝓝 0) := by
  have h := ((tendsto_log_net_sub_tafel_atTop hj ha hc hn hf).div_const
    (αₐ * n * f)).neg
  simp only [zero_div, neg_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
  rw [Real.log_div ((netCurrentDensity_pos_iff hj ha hc hn hf).2 hη).ne' hj.ne']
  field_simp; ring

private theorem log_correction {j₀ αₐ α_c n f η : ℝ} (hj : 0 < j₀)
    (ha : 0 < αₐ) (hc : 0 < α_c) (hn : 0 < n) (hf : 0 < f) (hη : 0 < η) :
    Real.log (netCurrentDensity j₀ αₐ α_c n f η / j₀) = αₐ * n * f * η +
      Real.log (1 - Real.exp (-((αₐ + α_c) * n * f * η))) := by
  have hk := mul_pos (mul_pos (mul_pos (add_pos ha hc) hn) hf) hη
  have hp : 0 < 1 - Real.exp (-((αₐ + α_c) * n * f * η)) := by
    apply sub_pos.mpr
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (neg_neg_of_pos hk)
  have he : -(α_c * n * f * η) = αₐ * n * f * η +
      -((αₐ + α_c) * n * f * η) := by ring
  rw [netCurrentDensity, mul_div_cancel_left₀ _ hj.ne', he, Real.exp_add]
  rw [← mul_one_sub, Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp]

private theorem normalized_log_limit {k : ℝ} (hk : 0 < k) :
    Tendsto (fun η : ℝ => |Real.log (1 - Real.exp (-(k * η)))| /
      Real.exp (-(k * η))) atTop (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1) 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).log
      (by norm_num)
  have hq : Tendsto (fun x : ℝ => Real.log (1 - x) / x) (𝓝[≠] 0) (𝓝 (-1)) := by
    simpa [div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero
  have he : Tendsto (fun η : ℝ => Real.exp (-(k * η))) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk)), ?_⟩
    exact Eventually.of_forall (fun η => Real.exp_ne_zero _)
  simpa only [Function.comp_apply, abs_div, abs_of_pos (Real.exp_pos _), abs_neg,
    abs_one] using (hq.comp he).abs

/-- With `0 < j₀`, independently positive transfer coefficients `0 < αₐ`, `0 < α_c`,
electron count `n ≥ 1` and temperature factor `0 < f`, the oxidation-positive Butler–Volmer net
current approaches the anodic and cathodic Tafel lines as the overpotential tends to positive
and negative infinity, respectively. The sign conditions `0 < j η ↔ 0 < η` and
`j η < 0 ↔ η < 0` make `Real.log (j η / j₀)` meaningful on the positive branch and
`Real.log (-j η / j₀)` meaningful on the negative branch. For `L = log (|j| / j₀)`, their
slopes in the `(L, η)` plane are `1 / (αₐ * n * f)` and `-1 / (α_c * n * f)`. Both extrapolated
lines pass through the origin, corresponding to current magnitude `j₀`, whereas the actual
equilibrium net current is zero.

The electron count `n ≥ 1` is a natural number coerced to the real argument of
`netCurrentDensity`. Positive absolute temperature is represented by `hf : 0 < f`, where
physically `f = F / (R * T)` with positive Faraday constant `F`, gas constant `R`, and temperature
`T`. The transfer coefficients are independently positive; their sum need not equal one.
For positive overpotential the absolute anodic deviation has the stated logarithmic correction.
Its ratio to `exp (-((αₐ + α_c) * n * f * η))` tends to `1 / (αₐ * n * f)`, specifying its
exponential decay.

Sources: M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare, Spring 2014,
Lecture 13, §3B (Tafel response, slope and intercept, Fig. 1: asymptotic straight lines and
exchange-current intercept); E. R. Cohen et al., *Quantities, Units and Symbols in Physical
Chemistry* (IUPAC Green Book), 3rd ed. (2007), §2.13, p. 72 (experimental Tafel slope at fixed
concentrations, temperature and pressure; note 25 uses complementary transfer coefficients),
[doi:10.1039/9781847557889](https://doi.org/10.1039/9781847557889). Neither cited passage proves
the normalized-error limit for independently positive coefficients; it is stated here as a target
of the model, not a formula quoted from Fig. 1. -/
public theorem butler_volmer_tafel_asymptotes {j₀ αₐ α_c f : ℝ} {n : ℕ}
    (hj : 0 < j₀) (ha : 0 < αₐ) (hc : 0 < α_c) (hn : 1 ≤ n) (hf : 0 < f) :
    let j : ℝ → ℝ := netCurrentDensity j₀ αₐ α_c (n : ℝ) f
    let L : ℝ → ℝ := fun η => Real.log (|j η| / j₀)
    let a : ℝ := αₐ * (n : ℝ) * f
    let c : ℝ := α_c * (n : ℝ) * f
    let k : ℝ := (αₐ + α_c) * (n : ℝ) * f
    let anodicLine : ℝ → ℝ := fun ℓ => ℓ / a
    let cathodicLine : ℝ → ℝ := fun ℓ => -ℓ / c
    let deviation : ℝ → ℝ := fun η => |η - anodicLine (L η)|
    (∀ η : ℝ, (0 < j η ↔ 0 < η) ∧ (j η < 0 ↔ η < 0)) ∧
    Tendsto (fun η => η - Real.log (j η / j₀) / a) atTop (𝓝 0) ∧
    Tendsto (fun η => η + Real.log (-j η / j₀) / c) atBot (𝓝 0) ∧
    (∀ η : ℝ, (0 < η → L η = Real.log (j η / j₀)) ∧
      (η < 0 → L η = Real.log (-j η / j₀))) ∧
    (∀ ℓ : ℝ, HasDerivAt anodicLine (1 / a) ℓ ∧
      HasDerivAt cathodicLine (-(1 / c)) ℓ) ∧
    0 < 1 / a ∧ -(1 / c) < 0 ∧
    anodicLine 0 = 0 ∧ cathodicLine 0 = 0 ∧
    (∀ J : ℝ, 0 < J →
      (anodicLine (Real.log (J / j₀)) = 0 ↔ J = j₀) ∧
      (cathodicLine (Real.log (J / j₀)) = 0 ↔ J = j₀)) ∧
    j 0 = 0 ∧
    (∀ η : ℝ, 0 < η → deviation η = |Real.log (1 - Real.exp (-(k * η)))| / a) ∧
    Tendsto (fun η => deviation η / Real.exp (-(k * η))) atTop (𝓝 (1 / a))
    := by
  dsimp only
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have ha' := mul_pos (mul_pos ha hn') hf
  have hc' := mul_pos (mul_pos hc hn') hf
  have hk := mul_pos (mul_pos (add_pos ha hc) hn') hf
  have hbranch (η : ℝ) :
      (0 < η → Real.log (|netCurrentDensity j₀ αₐ α_c n f η| / j₀) =
        Real.log (netCurrentDensity j₀ αₐ α_c n f η / j₀)) ∧
      (η < 0 → Real.log (|netCurrentDensity j₀ αₐ α_c n f η| / j₀) =
        Real.log (-netCurrentDensity j₀ αₐ α_c n f η / j₀)) := by
    constructor
    · intro hη
      rw [abs_of_pos ((netCurrentDensity_pos_iff hj ha hc hn' hf).2 hη)]
    · intro hη
      rw [abs_of_neg ((netCurrentDensity_neg_iff hj ha hc hn' hf).2 hη)]
  have hdev (η : ℝ) (hη : 0 < η) :
      |η - Real.log (|netCurrentDensity j₀ αₐ α_c n f η| / j₀) / (αₐ * n * f)| =
        |Real.log (1 - Real.exp (-((αₐ + α_c) * n * f * η)))| / (αₐ * n * f) := by
    rw [(hbranch η).1 hη, log_correction hj ha hc hn' hf hη]
    have he (x : ℝ) : η - (αₐ * n * f * η + x) / (αₐ * n * f) =
        -(x / (αₐ * n * f)) := by
      field_simp; ring
    rw [he, abs_neg, abs_div, abs_of_pos ha']
  refine ⟨fun η => ⟨netCurrentDensity_pos_iff hj ha hc hn' hf,
    netCurrentDensity_neg_iff hj ha hc hn' hf⟩, anodic_limit hj ha hc hn' hf,
    ?_, hbranch, ?_, one_div_pos.mpr ha', neg_neg_of_pos (one_div_pos.mpr hc'),
    by simp, by simp, ?_, netCurrentDensity_zero _ _ _ _ _, hdev, ?_⟩
  · have h := (anodic_limit hj hc ha hn' hf).comp tendsto_neg_atBot_atTop
    have he (η : ℝ) : netCurrentDensity j₀ α_c αₐ n f (-η) =
        -netCurrentDensity j₀ αₐ α_c n f η := by
      simp only [netCurrentDensity, mul_neg, neg_neg]
      ring
    simpa only [Function.comp_apply, he, neg_sub, sub_neg_eq_add, neg_zero, add_comm] using h.neg
  · intro ℓ
    exact ⟨(hasDerivAt_id ℓ).div_const _, by
      simpa only [Pi.neg_apply, id_eq, neg_div] using
        ((hasDerivAt_id ℓ).neg.div_const (α_c * n * f))⟩
  · intro J hJ
    have hlog : Real.log (J / j₀) = 0 ↔ J = j₀ := by
      rw [Real.log_eq_zero]
      have hp := div_pos hJ hj
      have he : J / j₀ = 1 ↔ J = j₀ := by rw [div_eq_one_iff_eq hj.ne']
      constructor
      · rintro (h | h | h)
        · exact False.elim (hp.ne' h)
        · exact he.mp h
        · linarith
      · intro h
        exact Or.inr (Or.inl (he.mpr h))
    simpa only [div_eq_zero_iff, ha'.ne', hc'.ne', or_false, neg_eq_zero] using
      And.intro hlog hlog
  · have h := (normalized_log_limit hk).div_const (αₐ * n * f)
    simp only [one_div] at h ⊢
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    rw [hdev η hη]
    ring

end WantedExt.Chemistry
