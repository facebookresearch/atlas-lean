/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.NewKeynesianPhillipsCurve
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of the New Keynesian Phillips curve

`DomainsTest.Economics.NewKeynesianPhillipsCurve.concrete_model` applies
`MathlibExt.Economics.NewKeynesianPhillipsCurveWanted.newKeynesianPhillipsCurve`
on a two-point probability space with full information, nonzero inflation and marginal cost,
and discount and stickiness parameters equal to `1/2`. It checks both equations and slope
positivity, including the output-gap slope for proportionality factor `2`.

The model uses
`DomainsTest.Economics.NewKeynesianPhillipsCurve.μ`,
`DomainsTest.Economics.NewKeynesianPhillipsCurve.c`,
`DomainsTest.Economics.NewKeynesianPhillipsCurve.p`,
`DomainsTest.Economics.NewKeynesianPhillipsCurve.π`,
`DomainsTest.Economics.NewKeynesianPhillipsCurve.pStar`, and
`DomainsTest.Economics.NewKeynesianPhillipsCurve.mc`.

Sources: M. Woodford, Interest and Prices, Princeton University Press, 2003,
https://doi.org/10.2307/j.ctv30pnvmf, Chapter 3, Section 2.1 (pp. 177–188);
R. Clarida, J. Galí and M. Gertler, "The Science of Monetary Policy: A New Keynesian
Perspective", Journal of Economic Literature 37(4):1661–1707, 1999,
https://doi.org/10.1257/jel.37.4.1661, Section 2 (Equation (2.2), p. 1665);
G. A. Calvo, "Staggered prices in a utility-maximizing framework", Journal of Monetary
Economics 12(3):383–398, 1983, https://doi.org/10.1016/0304-3932(83)90060-0,
Sections 2–3 (pp. 384–392, continuous-time origin).
-/

open MeasureTheory
open scoped BigOperators MeasureTheory ENNReal
open MathlibExt.Economics.NewKeynesianPhillipsCurveWanted

namespace DomainsTest.Economics.NewKeynesianPhillipsCurve

private noncomputable def μ : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private instance : IsProbabilityMeasure μ := ⟨by
  norm_num [μ]
  rw [← mul_two, ENNReal.inv_mul_cancel] <;> norm_num⟩

private def c (ω : Bool) : ℝ := if ω then 1 else 2

private def p (s : ℕ) (ω : Bool) : ℝ := s * c ω

private def π (_ : ℕ) (ω : Bool) : ℝ := c ω

private def pStar (s : ℕ) (ω : Bool) : ℝ := (s + 1) * c ω

private noncomputable def mc (_ : ℕ) (ω : Bool) : ℝ := (2 / 3) * c ω

private theorem concrete_model :
    (∀ᵐ ω ∂μ, π 1 ω = (1 / 2) * μ[π 2 | inferInstance] ω + (3 / 4) * mc 1 ω) ∧
    (0 : ℝ) < 3 / 4 ∧
    (∀ᵐ ω ∂μ, π 1 ω = (1 / 2) * μ[π 2 | inferInstance] ω + (3 / 2) * (c ω / 3)) ∧
    (0 : ℝ) < 3 / 2 := by
  have hce (f : Bool → ℝ) : μ[f | inferInstance] = f :=
    condExp_of_stronglyMeasurable le_rfl (measurable_of_countable f).stronglyMeasurable
      Integrable.of_finite
  have hπ : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, π s ω = p s ω - p (s - 1) ω := by
    intro s hs
    filter_upwards with ω
    simp only [π, p, Nat.cast_sub hs, Nat.cast_one]
    ring
  have hp : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ,
      π s ω = (1 - (1 / 2 : ℝ)) * (pStar s ω - p (s - 1) ω) := by
    intro s hs
    filter_upwards with ω
    simp only [π, pStar, p, Nat.cast_sub hs, Nat.cast_one]
    ring
  have hg := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hn := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
  have hseries (ω : Bool) :
      (∑' k : ℕ, (1 / 4 : ℝ) ^ k * (((k : ℝ) + 5 / 3) * c ω)) = (8 / 3) * c ω := by
    calc
      _ = (∑' k : ℕ, ((k : ℝ) * (1 / 4 : ℝ) ^ k + (5 / 3) * (1 / 4 : ℝ) ^ k)) *
          c ω := by
        rw [← tsum_mul_right]
        exact tsum_congr (fun k => by ring)
      _ = ((1 / 4 : ℝ) / (1 - 1 / 4) ^ 2 + (5 / 3) * (1 - 1 / 4)⁻¹) * c ω := by
        rw [hn.summable.tsum_add (hg.summable.mul_left (5 / 3)), hn.tsum_eq,
          tsum_mul_left, hg.tsum_eq]
      _ = _ := by norm_num
  have hr : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, pStar s ω - p (s - 1) ω =
      (1 - (1 / 2 : ℝ) * (1 / 2)) * ∑' k : ℕ, ((1 / 2 : ℝ) * (1 / 2)) ^ k *
        μ[fun ω => mc (s + k) ω + p (s + k) ω - p (s - 1) ω | inferInstance] ω := by
    intro s hs
    filter_upwards with ω
    simp only [hce]
    have heq (k : ℕ) : mc (s + k) ω + p (s + k) ω - p (s - 1) ω =
        ((k : ℝ) + 5 / 3) * c ω := by
      simp only [mc, p, Nat.cast_add, Nat.cast_sub hs, Nat.cast_one]
      ring
    simp_rw [heq]
    norm_num only [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
    rw [hseries]
    simp only [pStar, p, Nat.cast_sub hs, Nat.cast_one]
    ring
  have hbmc : ∀ k, ∀ᵐ ω ∂μ,
      μ[fun ω => |mc (1 + k) ω| | inferInstance] ω ≤ (2 : ℝ) := by
    intro k
    filter_upwards with ω
    rw [hce]
    cases ω <;> norm_num [mc, c]
  have hbπ : ∀ k, ∀ᵐ ω ∂μ,
      μ[fun ω => |π (1 + k) ω| | inferInstance] ω ≤ (2 : ℝ) := by
    intro k
    filter_upwards with ω
    rw [hce]
    cases ω <;> norm_num [π, c]
  have result := newKeynesianPhillipsCurve μ (fun _ => inferInstance) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) p π pStar mc 1 le_rfl (fun _ => le_rfl)
    (fun _ _ _ => le_rfl) (fun _ => Integrable.of_finite) (fun _ => Integrable.of_finite)
    (fun _ => Integrable.of_finite) (fun _ => Integrable.of_finite)
    (fun _ _ => (measurable_of_countable _).stronglyMeasurable)
    (fun _ _ => (measurable_of_countable _).stronglyMeasurable)
    (fun _ _ => (measurable_of_countable _).stronglyMeasurable) hπ hp hr 2 hbmc hbπ
  have hx : ∀ᵐ ω ∂μ, mc 1 ω = (2 : ℝ) * (c ω / 3) := by
    filter_upwards with ω
    dsimp [mc]
    ring
  have output := result.2.2 2 (fun ω => c ω / 3) (by norm_num) hx
  have slope : lambdaPC (1 / 2) (1 / 2) = (3 / 4 : ℝ) := by norm_num [lambdaPC]
  have output_slope : (3 / 4 : ℝ) * 2 = 3 / 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [slope] using result.1
  · simpa only [slope] using result.2.1
  · simpa only [slope, output_slope] using output.1
  · simpa only [slope, output_slope] using output.2

end DomainsTest.Economics.NewKeynesianPhillipsCurve
