/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:
leanprover-community/mathlib4, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Mathlib/MeasureTheory/Integral/DominatedConvergence.lean,
MeasureTheory.hasSum_integral_of_summable_integral_norm.
Copyright (c) 2019 Zhouhang Zhou. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Zhouhang Zhou, Yury Kudryashov, Patrick Massot, Louis (Yiyang) Liu.
The adapted portion is
MathlibExt.Economics.NewKeynesianPhillipsCurveWanted.finite_norm_series.
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The New Keynesian Phillips curve

`MathlibExt.Economics.NewKeynesianPhillipsCurveWanted.lambdaPC` is the Calvo slope.
`MathlibExt.Economics.NewKeynesianPhillipsCurveWanted.newKeynesianPhillipsCurve`
derives the marginal-cost and output-gap equations from the infinite reset-price identity.
The proof bounds integral norms using inflation identities, shifts a summable geometric series,
and uses conditional-expectation linearity and the tower property.

## Main results

* `MathlibExt.Economics.NewKeynesianPhillipsCurveWanted.newKeynesianPhillipsCurve`

The private helpers
`MathlibExt.Economics.NewKeynesianPhillipsCurveWanted.ce_mul`,
`MathlibExt.Economics.NewKeynesianPhillipsCurveWanted.integral_norm_ce`,
`MathlibExt.Economics.NewKeynesianPhillipsCurveWanted.finite_norm_series`,
`MathlibExt.Economics.NewKeynesianPhillipsCurveWanted.ae_summable_series`,
`MathlibExt.Economics.NewKeynesianPhillipsCurveWanted.geom_linear`,
`MathlibExt.Economics.NewKeynesianPhillipsCurveWanted.weighted_series`, and
`MathlibExt.Economics.NewKeynesianPhillipsCurveWanted.price_growth`
provide scalar linearity, integral-norm bounds, and summability.

Sources: M. Woodford, Interest and Prices, Princeton University Press, 2003,
https://doi.org/10.2307/j.ctv30pnvmf, Chapter 3, Section 2.1 (pp. 177–188);
R. Clarida, J. Galí and M. Gertler, "The Science of Monetary Policy: A New Keynesian
Perspective", Journal of Economic Literature 37(4):1661–1707, 1999,
https://doi.org/10.1257/jel.37.4.1661, Section 2 (Equation (2.2), p. 1665);
G. A. Calvo, "Staggered prices in a utility-maximizing framework", Journal of Monetary
Economics 12(3):383–398, 1983, https://doi.org/10.1016/0304-3932(83)90060-0,
Sections 2–3 (pp. 384–392, continuous-time origin).
-/

@[expose] public section

open MeasureTheory ENNReal
open scoped BigOperators MeasureTheory ENNReal

namespace MathlibExt.Economics.NewKeynesianPhillipsCurveWanted

noncomputable def lambdaPC (β θ : ℝ) : ℝ :=
  (1 - θ) * (1 - β * θ) / θ

private theorem ce_mul {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (m : MeasurableSpace Ω) (c : ℝ) (f : Ω → ℝ) :
    μ[fun ω => c * f ω | m] =ᵐ[μ] fun ω => c * μ[f | m] ω := by
  simpa only [Pi.smul_def, smul_eq_mul] using condExp_smul c f m
private theorem finite_norm_series {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (hf : ∀ k, Integrable (f k) μ)
    (hs : Summable fun k => ∫ ω, ‖f k ω‖ ∂μ) :
    ∑' k, ∫⁻ ω, ‖f k ω‖ₑ ∂μ ≠ ∞ := by
  have heq (k : ℕ) : ∫⁻ ω, ‖f k ω‖ₑ ∂μ = ‖∫ ω, ‖f k ω‖ ∂μ‖ₑ := by
    dsimp [eNorm]
    rw [lintegral_coe_eq_integral _ (hf k).norm]
    simp only [coe_nnreal_eq, coe_nnNorm]
    rw [Real.norm_of_nonneg (integral_nonneg (fun ω => abs_nonneg (f k ω)))]
    simp only [Real.norm_eq_abs]
  simp_rw [heq]
  exact tsum_eNorm_ne_top_iff_summable_norm.mpr hs.norm
private theorem ae_summable_series {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (hf : ∀ k, Integrable (f k) μ)
    (hs : ∑' k, ∫⁻ ω, ‖f k ω‖ₑ ∂μ ≠ ∞) :
    ∀ᵐ ω ∂μ, Summable (fun k => f k ω) := by
  have hp : ∑' k, eLpNorm (f k) 1 μ ≠ ∞ := by
    simpa only [eLpNorm_one_eq_lintegral_eNorm (hf _).aestronglyMeasurable] using hs
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num) hp] with ω hω
  exact hω.of_norm
private theorem geom_linear (q C M : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ => q ^ k * ((k : ℝ) + C) * M) := by
  have hn : Summable (fun k : ℕ => (k : ℝ) * q ^ k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg hq] using hq1)
  have hg := (summable_geometric_of_lt_one hq hq1).mul_left C
  convert (hn.add hg).mul_right M using 1
  ext k
  ring
private theorem integral_norm_ce {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (m : MeasurableSpace Ω) (f : Ω → ℝ) :
    (∫ ω, ‖μ[f | m] ω‖ ∂μ) ≤ ∫ ω, ‖f ω‖ ∂μ := by
  simpa only [Real.norm_eq_abs] using integral_abs_condExp_le (m := m) f
private theorem weighted_series {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (m : MeasurableSpace Ω) (q M : ℝ) (hq : 0 ≤ q) (hq1 : q < 1)
    (f : ℕ → Ω → ℝ)
    (hb : ∀ k, (∫ ω, ‖f k ω‖ ∂μ) ≤ ((k : ℝ) + 2) * M) :
    (∑' k, ∫⁻ ω, ‖q ^ k * μ[f k | m] ω‖ₑ ∂μ ≠ ∞) ∧
      ∀ᵐ ω ∂μ, Summable (fun k => q ^ k * μ[f k | m] ω) := by
  let : MeasurableSpace Ω := m₀
  let g : ℕ → Ω → ℝ := fun k ω => q ^ k * μ[f k | m] ω
  have hg (k : ℕ) : Integrable (g k) μ :=
    (integrable_condExp (μ := μ) (m := m) (f := f k)).const_mul (q ^ k)
  have hs : Summable (fun k => ∫ ω, ‖g k ω‖ ∂μ) := by
    apply (geom_linear q 2 M hq hq1).of_nonneg_of_le
    · intro k
      exact integral_nonneg (fun ω => norm_nonneg (g k ω))
    · intro k
      simp only [g, norm_mul, Real.norm_of_nonneg (pow_nonneg hq _), integral_const_mul]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left ((integral_norm_ce μ m (f k)).trans (hb k))
          (pow_nonneg hq k)
  have hfin := finite_norm_series μ g hg hs
  exact ⟨hfin, ae_summable_series μ g hg hfin⟩
private theorem price_growth {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (p π : ℕ → Ω → ℝ) (t : ℕ) (ht : 1 ≤ t) (M : ℝ)
    (hp : ∀ s, Integrable (p s) μ) (hpi : ∀ s, Integrable (π s) μ)
    (hid : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, π s ω = p s ω - p (s - 1) ω)
    (hb : ∀ k, (∫ ω, ‖π (t + k) ω‖ ∂μ) ≤ M) (k : ℕ) :
    (∫ ω, ‖p (t + k) ω - p (t - 1) ω‖ ∂μ) ≤ ((k : ℝ) + 1) * M := by
  induction k with
  | zero =>
    calc
      _ = ∫ ω, ‖π t ω‖ ∂μ := integral_congr_ae (by
        filter_upwards [hid t ht] with ω hω
        simp only [Nat.add_zero]
        rw [hω])
      _ ≤ M := by simpa only [Nat.add_zero] using hb 0
      _ = _ := by simp
  | succ k ih =>
    have heq : (fun ω => p (t + (k + 1)) ω - p (t - 1) ω) =ᵐ[μ]
        fun ω => π (t + (k + 1)) ω + (p (t + k) ω - p (t - 1) ω) := by
      filter_upwards [hid (t + (k + 1)) (by omega)] with ω hω
      have hidx : t + (k + 1) - 1 = t + k := by omega
      rw [hidx] at hω
      linarith
    calc
      _ = ∫ ω, ‖π (t + (k + 1)) ω + (p (t + k) ω - p (t - 1) ω)‖ ∂μ :=
        integral_congr_ae (heq.fun_comp norm)
      _ ≤ ∫ ω, ‖π (t + (k + 1)) ω‖ + ‖p (t + k) ω - p (t - 1) ω‖ ∂μ :=
        integral_mono ((hpi _).add ((hp _).sub (hp _))).norm
          ((hpi _).norm.add ((hp _).sub (hp _)).norm) (fun ω => norm_add_le _ _)
      _ = (∫ ω, ‖π (t + (k + 1)) ω‖ ∂μ) +
          ∫ ω, ‖p (t + k) ω - p (t - 1) ω‖ ∂μ :=
        integral_add (hpi _).norm ((hp _).sub (hp _)).norm
      _ ≤ M + ((k : ℝ) + 1) * M := add_le_add (hb (k + 1)) ih
      _ = _ := by push_cast; ring

/-- **New Keynesian Phillips curve from Calvo staggered pricing.** In a discrete-time economy with
discount factor `β ∈ (0, 1)` and Calvo price-stickiness parameter `θ ∈ (0, 1)`, let `p` be the log
aggregate price index, `π` inflation with `πₜ = pₜ - pₜ₋₁`, `pStar` the log optimal reset price, and
`mc` the log-deviation of real marginal cost. Time-`t` information is the sub-σ-algebra `m t` of a
probability space with probability measure `μ`, so `μ[· | m t]` is the conditional expectation `𝔼ₜ`.
Fix a date `t ≥ 1`. Assume the inflation identity and both log-linearized Calvo equations at every
date `s ≥ 1`, written here at `t`: the aggregate price-index law of motion
`πₜ = (1 - θ) (p*ₜ - pₜ₋₁)` and the optimal reset-price recursion
`p*ₜ - pₜ₋₁ = (1 - βθ) ∑ₖ (βθ)ᵏ 𝔼ₜ[mcₜ₊ₖ + pₜ₊ₖ - pₜ₋₁]`, with a constant `M` such that
`𝔼ₜ[|mcₜ₊ₖ|] ≤ M` and `𝔼ₜ[|πₜ₊ₖ|] ≤ M` almost surely for every `k ≥ 0`. Eliminating `p*ₜ - pₜ₋₁`
gives the marginal-cost New Keynesian Phillips curve `πₜ = β 𝔼ₜ[πₜ₊₁] + λ mcₜ` with
`λ = (1 - θ) (1 - βθ) / θ > 0`, and when `mcₜ = Θ xₜ` with `Θ > 0` the output-gap form
`πₜ = β 𝔼ₜ[πₜ₊₁] + κ xₜ` with `κ = λ Θ > 0`.

All four processes are integrable at every date; for the chosen `t`, `pₛ`, `πₛ` and
`mcₛ` with `s ≤ t` are `m t`-measurable (known at `t`); the filtration is increasing;
every identity holds almost surely. These are the standard measure-theoretic backing
for the page's `𝔼ₜ` and `a.s.`; linearity and the law of iterated expectations are
properties of `MeasureTheory.condExp`, not hypotheses.

Sources: M. Woodford, Interest and Prices, Princeton University Press, 2003,
https://doi.org/10.2307/j.ctv30pnvmf, Chapter 3, Section 2.1 (pp. 177–188);
R. Clarida, J. Galí and M. Gertler, "The Science of Monetary Policy: A New Keynesian
Perspective", Journal of Economic Literature 37(4):1661–1707, 1999,
https://doi.org/10.1257/jel.37.4.1661, Section 2 (Equation (2.2), p. 1665);
G. A. Calvo, "Staggered prices in a utility-maximizing framework", Journal of Monetary
Economics 12(3):383–398, 1983, https://doi.org/10.1016/0304-3932(83)90060-0,
Sections 2–3 (pp. 384–392, continuous-time origin). -/
public theorem newKeynesianPhillipsCurve
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ → MeasurableSpace Ω)
    (β θ : ℝ) (hβ : β ∈ Set.Ioo 0 1) (hθ : θ ∈ Set.Ioo 0 1)
    (p π pStar mc : ℕ → Ω → ℝ)
    (t : ℕ) (ht : 1 ≤ t)
    (hm_le : ∀ s, m s ≤ m₀)
    (hm_mono : Monotone m)
    (hint_p : ∀ s, Integrable (p s) μ)
    (hint_π : ∀ s, Integrable (π s) μ)
    (hint_pStar : ∀ s, Integrable (pStar s) μ)
    (hint_mc : ∀ s, Integrable (mc s) μ)
    (hadapt_p : ∀ s ≤ t, StronglyMeasurable[m t] (p s))
    (hadapt_π : ∀ s ≤ t, StronglyMeasurable[m t] (π s))
    (hadapt_mc : ∀ s ≤ t, StronglyMeasurable[m t] (mc s))
    (hπ : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, π s ω = p s ω - p (s - 1) ω)
    (hprice : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ,
      π s ω = (1 - θ) * (pStar s ω - p (s - 1) ω))
    (hreset : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, pStar s ω - p (s - 1) ω
      = (1 - β * θ) * ∑' k : ℕ, (β * θ) ^ k
        * μ[fun ω => mc (s + k) ω + p (s + k) ω - p (s - 1) ω | m s] ω)
    (M : ℝ)
    (hmc_bdd : ∀ k, ∀ᵐ ω ∂μ, μ[fun ω => |mc (t + k) ω| | m t] ω ≤ M)
    (hπ_bdd : ∀ k, ∀ᵐ ω ∂μ, μ[fun ω => |π (t + k) ω| | m t] ω ≤ M) :
    (∀ᵐ ω ∂μ, π t ω = β * μ[π (t + 1) | m t] ω + lambdaPC β θ * mc t ω)
      ∧ 0 < lambdaPC β θ
      ∧ ∀ Θ : ℝ, ∀ x : Ω → ℝ, 0 < Θ → (∀ᵐ ω ∂μ, mc t ω = Θ * x ω) →
        (∀ᵐ ω ∂μ, π t ω
          = β * μ[π (t + 1) | m t] ω + (lambdaPC β θ * Θ) * x ω)
        ∧ 0 < lambdaPC β θ * Θ
    := by
  let q := β * θ
  let C := (1 - θ) * (1 - q)
  have hq : 0 ≤ q := (mul_pos hβ.1 hθ.1).le
  have hq1 : q < 1 := by dsimp [q]; nlinarith [hβ.1, hβ.2, hθ.1, hθ.2]
  have hqne : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  have hθne : θ ≠ 0 := ne_of_gt hθ.1
  have hpos : 0 < lambdaPC β θ :=
    div_pos (mul_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hq1)) hθ.1
  have hbound (f : Ω → ℝ) (hf : Integrable f μ)
      (hb : ∀ᵐ ω ∂μ, μ[fun ω => |f ω| | m t] ω ≤ M) :
      (∫ ω, ‖f ω‖ ∂μ) ≤ M := by
    calc
      _ = ∫ ω, μ[fun ω => |f ω| | m t] ω ∂μ := by
        simpa only [Real.norm_eq_abs] using (integral_condExp (hm_le t)).symm
      _ ≤ ∫ _ : Ω, M ∂μ :=
        integral_mono_ae integrable_condExp (integrable_const M) hb
      _ = M := by simp
  have hmc (k : ℕ) : (∫ ω, ‖mc (t + k) ω‖ ∂μ) ≤ M :=
    hbound _ (hint_mc _) (hmc_bdd k)
  have hpi (k : ℕ) : (∫ ω, ‖π (t + k) ω‖ ∂μ) ≤ M := by
    have he : π (t + k) =ᵐ[μ] fun ω =>
        (1 - θ) * (pStar (t + k) ω - p (t + k - 1) ω) := hprice (t + k) (by omega)
    have hi : Integrable (π (t + k)) μ :=
      (((hint_pStar (t + k)).sub (hint_p (t + k - 1))).const_mul (1 - θ)).congr he.symm
    exact hbound _ hi (hπ_bdd k)
  let a : ℕ → Ω → ℝ := fun k ω => mc (t + k) ω + p (t + k) ω - p (t - 1) ω
  let b : ℕ → Ω → ℝ := fun k ω =>
    mc (t + 1 + k) ω + p (t + 1 + k) ω - p ((t + 1) - 1) ω
  have hai (k : ℕ) : Integrable (a k) μ := ((hint_mc _).add (hint_p _)).sub (hint_p _)
  have hbi (k : ℕ) : Integrable (b k) μ := ((hint_mc _).add (hint_p _)).sub (hint_p _)
  have hsum_bound (s k : ℕ) (hs : 1 ≤ s)
      (hmc' : (∫ ω, ‖mc (s + k) ω‖ ∂μ) ≤ M)
      (hpi' : ∀ j, (∫ ω, ‖π (s + j) ω‖ ∂μ) ≤ M) :
      (∫ ω, ‖mc (s + k) ω + p (s + k) ω - p (s - 1) ω‖ ∂μ) ≤
        ((k : ℝ) + 2) * M := by
    calc
      _ = ∫ ω, ‖mc (s + k) ω + (p (s + k) ω - p (s - 1) ω)‖ ∂μ := by
        congr 1; ext ω; congr 1; ring
      _ ≤ ∫ ω, ‖mc (s + k) ω‖ + ‖p (s + k) ω - p (s - 1) ω‖ ∂μ :=
        integral_mono ((hint_mc _).add ((hint_p _).sub (hint_p _))).norm
          ((hint_mc _).norm.add ((hint_p _).sub (hint_p _)).norm)
          (fun ω => norm_add_le _ _)
      _ = (∫ ω, ‖mc (s + k) ω‖ ∂μ) + ∫ ω, ‖p (s + k) ω - p (s - 1) ω‖ ∂μ :=
        integral_add (hint_mc _).norm ((hint_p _).sub (hint_p _)).norm
      _ ≤ M + ((k : ℝ) + 1) * M :=
        add_le_add hmc' (price_growth μ p π s hs M hint_p hint_π hπ hpi' k)
      _ = _ := by ring
  have hab (k : ℕ) : (∫ ω, ‖a k ω‖ ∂μ) ≤ ((k : ℝ) + 2) * M :=
    hsum_bound t k ht (hmc k) hpi
  have hbb (k : ℕ) : (∫ ω, ‖b k ω‖ ∂μ) ≤ ((k : ℝ) + 2) * M := by
    apply hsum_bound (t + 1) k (by omega)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmc (k + 1)
    · intro j
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpi (j + 1)
  have has := weighted_series μ (m t) q M hq hq1 a hab
  have hbs := weighted_series μ (m (t + 1)) q M hq hq1 b hbb
  have hcs := weighted_series μ (m t) q M hq hq1 b hbb
  have hknown_pi : μ[π t | m t] = π t :=
    condExp_of_stronglyMeasurable (hm_le t) (hadapt_π t le_rfl) (hint_π t)
  have hzero : μ[a 0 | m t] =ᵐ[μ] fun ω => mc t ω + π t ω := by
    have ha0 : StronglyMeasurable[m t] (a 0) :=
      ((hadapt_mc t le_rfl).add (hadapt_p t le_rfl)).sub
        (hadapt_p (t - 1) (Nat.sub_le _ _))
    have hknown := condExp_of_stronglyMeasurable (hm_le t) ha0 (hai 0)
    filter_upwards [hπ t ht] with ω hω
    rw [hknown]
    dsimp [a]
    linarith
  have hshift (k : ℕ) : μ[a (k + 1) | m t] =ᵐ[μ]
      fun ω => μ[b k | m t] ω + π t ω := by
    have heq : a (k + 1) =ᵐ[μ] b k + π t := by
      filter_upwards [hπ t ht] with ω hω
      dsimp [a, b]
      simp only [Nat.add_comm, Nat.add_left_comm]
      linarith
    filter_upwards [condExp_congr_ae (m := m t) heq,
      condExp_add (hbi k) (hint_π t) (m t)] with ω he hlin
    simpa only [hknown_pi, Pi.add_apply] using he.trans hlin
  have hfuture : π (t + 1) =ᵐ[μ] fun ω =>
      C * ∑' k, q ^ k * μ[b k | m (t + 1)] ω := by
    filter_upwards [hprice (t + 1) (by omega), hreset (t + 1) (by omega)] with ω hp hr
    change π (t + 1) ω = (1 - θ) * (1 - β * θ) * _
    rw [hp, hr]
    ring
  have hinterchange := condExp_tsum (μ := μ) (m := m t)
    (fun k => ((integrable_condExp (μ := μ) (m := m (t + 1)) (f := b k)).const_mul
      (q ^ k)).aestronglyMeasurable) hbs.1
  have htower (k : ℕ) :
      μ[fun ω => q ^ k * μ[b k | m (t + 1)] ω | m t] =ᵐ[μ]
      fun ω => q ^ k * μ[b k | m t] ω := by
    filter_upwards [ce_mul μ (m t) (q ^ k) (μ[b k | m (t + 1)]),
      condExp_condExp_of_le (f := b k) (hm_mono (by omega : t ≤ t + 1))
        (hm_le (t + 1))] with ω hmul htow
    rw [hmul, htow]
  have he_future : μ[π (t + 1) | m t] =ᵐ[μ] fun ω =>
      C * ∑' k, q ^ k * μ[b k | m t] ω := by
    filter_upwards [condExp_congr_ae (m := m t) hfuture,
      ce_mul μ (m t) C (fun ω => ∑' k, q ^ k * μ[b k | m (t + 1)] ω),
      hinterchange, ae_all_iff.mpr htower] with ω he hm hi htow
    rw [he, hm, hi]
    congr 1
    exact tsum_congr (fun k => htow k)
  have hgeom := summable_geometric_of_lt_one hq hq1
  have hcurve : ∀ᵐ ω ∂μ,
      π t ω = β * μ[π (t + 1) | m t] ω + lambdaPC β θ * mc t ω := by
    filter_upwards [has.2, hcs.2, hzero, ae_all_iff.mpr hshift, he_future,
      hprice t ht, hreset t ht] with ω ha hc h0 hsh he hp hr
    have htail : (∑' k, q ^ (k + 1) * μ[a (k + 1) | m t] ω) =
        q * ((∑' k, q ^ k * μ[b k | m t] ω) + (1 - q)⁻¹ * π t ω) := by
      calc
        _ = ∑' k, q * (q ^ k * μ[b k | m t] ω + q ^ k * π t ω) :=
          tsum_congr (fun k => by rw [hsh k, pow_succ]; ring)
        _ = q * ((∑' k, q ^ k * μ[b k | m t] ω) + ∑' k, q ^ k * π t ω) := by
          rw [tsum_mul_left, hc.tsum_add (hgeom.mul_right (π t ω))]
        _ = _ := by rw [tsum_mul_right, tsum_geometric_of_lt_one hq hq1]
    have hcurrent : π t ω = C * (mc t ω + π t ω +
        q * ((∑' k, q ^ k * μ[b k | m t] ω) + (1 - q)⁻¹ * π t ω)) := by
      have hsum := ha.tsum_eq_zero_add
      simp only [pow_zero, one_mul, h0] at hsum
      rw [htail] at hsum
      change π t ω = C * _
      have hr' : pStar t ω - p (t - 1) ω = (1 - q) * ∑' k, q ^ k * μ[a k | m t] ω := hr
      calc
        π t ω = (1 - θ) * (pStar t ω - p (t - 1) ω) := hp
        _ = (1 - θ) * ((1 - q) * ∑' k, q ^ k * μ[a k | m t] ω) := by rw [hr']
        _ = _ := by rw [hsum]; dsimp [C]; ring
    have halg : C * (mc t ω + π t ω +
        q * ((∑' k, q ^ k * μ[b k | m t] ω) + (1 - q)⁻¹ * π t ω)) =
        C * mc t ω + q * (C * ∑' k, q ^ k * μ[b k | m t] ω) + (1 - θ) * π t ω := by
      dsimp [C]
      linear_combination (1 - θ) * q * π t ω * (mul_inv_cancel₀ hqne)
    rw [halg, ← he] at hcurrent
    have hrec : θ * π t ω = C * mc t ω + q * μ[π (t + 1) | m t] ω := by
      linarith
    have hdivide : β * μ[π (t + 1) | m t] ω + lambdaPC β θ * mc t ω =
        (q * μ[π (t + 1) | m t] ω + C * mc t ω) / θ := by
      dsimp [q, C, lambdaPC]
      field_simp [hθne]
    rw [hdivide]
    apply (eq_div_iff hθne).mpr
    linarith
  refine ⟨hcurve, hpos, ?_⟩
  intro Θ x hΘ hx
  refine ⟨?_, mul_pos hpos hΘ⟩
  filter_upwards [hcurve, hx] with ω hω hxω
  rw [hω, hxω, mul_assoc]

end MathlibExt.Economics.NewKeynesianPhillipsCurveWanted
