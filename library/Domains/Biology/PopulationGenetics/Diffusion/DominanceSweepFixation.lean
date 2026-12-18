/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
import all Domains.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fixation probability of the sweep diffusion with dominance

A solution `X` of the martingale problem `IsWrightFisherDriftSolution (sweepDrift α h)` of the
sweep diffusion `dX = α (h + X (1 - 2h)) X (1 - X) dt + √(X (1 - X)) dW` started at `x` is
eventually at `1` with probability `S(x) / S(1)`, where `S = sweepScale α h` is the scale
function `S(x) = ∫₀ˣ exp (-(2 h α y + α (1 - 2h) y²)) dy`.

## Main results

* `measureReal_fixation_sweepDrift`: for all real `α`, `h` and `x`, the probability that a
  solution started at `x` is eventually at `1` is
  `fixationProb (sweepDrift α h) (fun x => x * (1 - x)) x`, which is `S(x) / S(1)` by
  `fixationProb_sweepDrift`.

## Implementation notes

* The theorem keeps the name, the namespace, the statement and the docstring it had as a wanted
  statement in `WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted`.
* The proof is derived here and follows the method of
  `Domains.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess`, which proves the genic
  case, with Kimura's formula replaced by `u = S / S(1)`. No stochastic calculus or
  continuous-time optional stopping is used, only the martingale property at fixed times. The
  generator `L f = x (1 - x) / 2 · f'' + sweepDrift α h · f'` kills `u`, so `u (X t)` is a
  martingale. With the polynomials `p_n` of that module, `L (p_n ∘ u) = -x (1 - x) u'² q_n(u)`
  holds because `L u = 0`; since `u'` is bounded above and below on `[0, 1]`, the expected time
  spent in any `[a, 1 - a]` is bounded uniformly, which forces almost sure hitting of
  `{0, 1}`. The nonnegative martingales `u (X t)` and `1 - u (X t)` cannot leave `0` once they
  hit it, so the boundary absorbs, and dominated convergence gives `P(fixation) = u x`.
* The occupation polynomials and the facts about continuous martingales are the private ones
  of `KimuraFixationProcess`, reached with `import all`.

## References

* G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
  alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431,
  doi:10.1007/s00285-010-0382-4; arXiv:1005.5536v2, Section 6, equations (6.1) and (6.2).
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepFixation

open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open MathlibExt.Biology.PopulationGenetics.Diffusion (diffusionGenerator fixationProb)
open MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess (occPoly occPoly' occQ
  occRate contDiff_occPoly occPoly_mem_Icc hasDerivAt_occPoly hasDerivAt_occPoly' mul_occQ
  occQ_nonneg ae_stay_zero_of_martingale ae_exists_hit_of_bound)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### The normalized scale function -/

private theorem hasDerivAt_sweepScaleDensity (α h y : ℝ) :
    HasDerivAt (sweepScaleDensity α h)
      (sweepScaleDensity α h y * -(2 * h * α + 2 * α * (1 - 2 * h) * y)) y := by
  have h2 : HasDerivAt (fun y : ℝ => 2 * h * α * y + α * (1 - 2 * h) * y ^ 2)
      (2 * h * α + 2 * α * (1 - 2 * h) * y) y := by
    have := ((hasDerivAt_id' y).const_mul (2 * h * α)).add
      ((hasDerivAt_pow 2 y).const_mul (α * (1 - 2 * h)))
    convert this using 1
    push_cast
    ring
  exact h2.neg.exp

private theorem hasDerivAt_sweepScale (α h x : ℝ) :
    HasDerivAt (sweepScale α h) (sweepScaleDensity α h x) x :=
  ((continuous_sweepScaleDensity α h).integral_hasStrictDerivAt 0 x).hasDerivAt

private theorem sweepScale_one_pos (α h : ℝ) : 0 < sweepScale α h 1 :=
  sweepScale_pos α h one_pos

/-- `u = S / S(1)`, the scale function normalized by `u 0 = 0` and `u 1 = 1`. -/
private noncomputable def scaleRatio (α h x : ℝ) : ℝ :=
  sweepScale α h x / sweepScale α h 1

private theorem hasDerivAt_scaleRatio (α h x : ℝ) :
    HasDerivAt (scaleRatio α h) (sweepScaleDensity α h x / sweepScale α h 1) x :=
  (hasDerivAt_sweepScale α h x).div_const _

private theorem deriv_scaleRatio (α h : ℝ) :
    deriv (scaleRatio α h) = fun x => sweepScaleDensity α h x / sweepScale α h 1 :=
  funext fun x => (hasDerivAt_scaleRatio α h x).deriv

private theorem contDiff_scaleRatio (α h : ℝ) : ContDiff ℝ 2 (scaleRatio α h) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_scaleRatio α h x).differentiableAt, fun h => absurd h (by simp),
    ?_⟩
  rw [deriv_scaleRatio]
  unfold sweepScaleDensity
  fun_prop

private theorem continuous_scaleRatio (α h : ℝ) : Continuous (scaleRatio α h) :=
  (contDiff_scaleRatio α h).continuous

private theorem scaleRatio_zero (α h : ℝ) : scaleRatio α h 0 = 0 := by
  simp [scaleRatio, sweepScale]

private theorem scaleRatio_one (α h : ℝ) : scaleRatio α h 1 = 1 :=
  div_self (sweepScale_one_pos α h).ne'

private theorem strictMono_scaleRatio (α h : ℝ) : StrictMono (scaleRatio α h) :=
  strictMono_of_deriv_pos fun x => by
    rw [deriv_scaleRatio]
    exact div_pos (exp_pos _) (sweepScale_one_pos α h)

private theorem scaleRatio_mem_Icc (α h : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    scaleRatio α h x ∈ Icc (0 : ℝ) 1 := by
  have h0 := (strictMono_scaleRatio α h).monotone hx.1
  have h1 := (strictMono_scaleRatio α h).monotone hx.2
  rw [scaleRatio_zero] at h0
  rw [scaleRatio_one] at h1
  exact ⟨h0, h1⟩

/-- The generator of the sweep diffusion kills `u`. -/
private theorem diffusionGenerator_scaleRatio (α h x : ℝ) :
    diffusionGenerator (sweepDrift α h) (fun x => x * (1 - x)) (scaleRatio α h) x = 0 := by
  have hdd : HasDerivAt (fun x => sweepScaleDensity α h x / sweepScale α h 1)
      (sweepScaleDensity α h x * -(2 * h * α + 2 * α * (1 - 2 * h) * x) /
        sweepScale α h 1) x :=
    (hasDerivAt_sweepScaleDensity α h x).div_const _
  rw [diffusionGenerator, deriv_scaleRatio, hdd.deriv]
  simp only [sweepDrift]
  ring

/-! ### Occupation polynomials composed with the scale ratio -/

private theorem contDiff_occPoly_comp (α h : ℝ) (n : ℕ) :
    ContDiff ℝ 2 (fun y => occPoly n (scaleRatio α h y)) :=
  (contDiff_occPoly n).comp (contDiff_scaleRatio α h)

/-- Chain rule for the generator: `L (p_n ∘ u) = -x (1 - x) u'² q_n(u)`, as `L u = 0`. -/
private theorem diffusionGenerator_occPoly_comp (α h : ℝ) (n : ℕ) (x : ℝ) :
    diffusionGenerator (sweepDrift α h) (fun x => x * (1 - x))
        (fun y => occPoly n (scaleRatio α h y)) x =
      -(x * (1 - x) * (sweepScaleDensity α h x / sweepScale α h 1) ^ 2 *
        occQ n (scaleRatio α h x)) := by
  have hD : deriv (fun y => occPoly n (scaleRatio α h y)) =
      fun y => occPoly' n (scaleRatio α h y) * (sweepScaleDensity α h y / sweepScale α h 1) :=
    funext fun y => ((hasDerivAt_occPoly n _).comp y (hasDerivAt_scaleRatio α h y)).deriv
  have hE : HasDerivAt (fun y => sweepScaleDensity α h y / sweepScale α h 1)
      (sweepScaleDensity α h x * -(2 * h * α + 2 * α * (1 - 2 * h) * x) /
        sweepScale α h 1) x :=
    (hasDerivAt_sweepScaleDensity α h x).div_const _
  have hDD : HasDerivAt (fun y => occPoly' n (scaleRatio α h y) *
      (sweepScaleDensity α h y / sweepScale α h 1)) _ x :=
    ((hasDerivAt_occPoly' n _).comp x (hasDerivAt_scaleRatio α h x)).mul hE
  rw [diffusionGenerator, hD, hDD.deriv]
  simp only [Function.comp_apply, sweepDrift]
  ring

private theorem diffusionGenerator_occPoly_comp_nonpos (α h : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    diffusionGenerator (sweepDrift α h) (fun x => x * (1 - x))
      (fun y => occPoly n (scaleRatio α h y)) x ≤ 0 := by
  rw [diffusionGenerator_occPoly_comp, neg_nonpos]
  have := occQ_nonneg n (scaleRatio_mem_Icc α h hx)
  have : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
  positivity

private theorem exists_le_neg_diffusionGenerator_occPoly_comp (α h : ℝ) :
    ∃ ε > 0, ∀ a ∈ Ioo (0 : ℝ) (1 / 2), ∃ n : ℕ, ∀ x ∈ Icc a (1 - a),
      ε ≤ -diffusionGenerator (sweepDrift α h) (fun x => x * (1 - x))
        (fun y => occPoly n (scaleRatio α h y)) x := by
  have hS₁ := sweepScale_one_pos α h
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨y₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (continuous_sweepScaleDensity α h).continuousOn
  obtain ⟨y₁, -, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_sweepScaleDensity α h).continuousOn
  set m₀ := sweepScaleDensity α h y₀ / sweepScale α h 1 with hm₀def
  set M₀ := sweepScaleDensity α h y₁ / sweepScale α h 1 with hM₀def
  have hm₀ : 0 < m₀ := div_pos (exp_pos _) hS₁
  have hM₀ : 0 < M₀ := div_pos (exp_pos _) hS₁
  have hder : ∀ y ∈ Icc (0 : ℝ) 1, m₀ ≤ sweepScaleDensity α h y / sweepScale α h 1 ∧
      sweepScaleDensity α h y / sweepScale α h 1 ≤ M₀ := fun y hy =>
    ⟨div_le_div_of_nonneg_right (hmin hy) hS₁.le, div_le_div_of_nonneg_right (hmax hy) hS₁.le⟩
  have hdiff : Differentiable ℝ (scaleRatio α h) := fun y =>
    (hasDerivAt_scaleRatio α h y).differentiableAt
  have hmvt : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      scaleRatio α h b - scaleRatio α h a ≤ M₀ * (b - a) := by
    intro a ha b hb hab
    refine (convex_Icc 0 1).image_sub_le_mul_sub_of_deriv_le hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun y hy => ?_) a ha b hb hab
    rw [interior_Icc] at hy
    rw [deriv_scaleRatio]
    exact (hder y (Ioo_subset_Icc_self hy)).2
  set c := (m₀ / M₀) ^ 2 with hcdef
  have hc : 0 < c := by positivity
  have hkey : ∀ x ∈ Icc (0 : ℝ) 1, c * (scaleRatio α h x * (1 - scaleRatio α h x)) ≤
      x * (1 - x) * (sweepScaleDensity α h x / sweepScale α h 1) ^ 2 := by
    intro x hx
    have h1 : scaleRatio α h x ≤ M₀ * x := by
      simpa [scaleRatio_zero] using hmvt 0 ⟨le_rfl, zero_le_one⟩ x hx hx.1
    have h2 : 1 - scaleRatio α h x ≤ M₀ * (1 - x) := by
      simpa [scaleRatio_one] using hmvt x hx 1 ⟨zero_le_one, le_rfl⟩ hx.2
    have hu01 := scaleRatio_mem_Icc α h hx
    have h3 : m₀ ≤ sweepScaleDensity α h x / sweepScale α h 1 := (hder x hx).1
    have hx0 : 0 ≤ M₀ * x := by have := hx.1; positivity
    have h4 : scaleRatio α h x * (1 - scaleRatio α h x) ≤ M₀ ^ 2 * (x * (1 - x)) := by
      calc scaleRatio α h x * (1 - scaleRatio α h x)
          ≤ (M₀ * x) * (M₀ * (1 - x)) := mul_le_mul h1 h2 (sub_nonneg.2 hu01.2) hx0
        _ = _ := by ring
    have h5 : m₀ ^ 2 ≤ (sweepScaleDensity α h x / sweepScale α h 1) ^ 2 :=
      pow_le_pow_left₀ hm₀.le h3 2
    have hx1 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
    calc c * (scaleRatio α h x * (1 - scaleRatio α h x))
        ≤ c * (M₀ ^ 2 * (x * (1 - x))) := mul_le_mul_of_nonneg_left h4 hc.le
      _ = m₀ ^ 2 * (x * (1 - x)) := by
          rw [hcdef]
          field_simp
      _ ≤ (sweepScaleDensity α h x / sweepScale α h 1) ^ 2 * (x * (1 - x)) :=
          mul_le_mul_of_nonneg_right h5 hx1
      _ = _ := by ring
  refine ⟨c / 2, by positivity, fun a ha => ?_⟩
  have hsm := strictMono_scaleRatio α h
  have hua : 0 < scaleRatio α h a := by
    simpa [scaleRatio_zero] using hsm ha.1
  have hu1a : scaleRatio α h (1 - a) < 1 := by
    simpa [scaleRatio_one] using hsm (by linarith [ha.1] : 1 - a < 1)
  have huaa : scaleRatio α h a < scaleRatio α h (1 - a) := hsm (by linarith [ha.2])
  set b := max (scaleRatio α h (1 - a)) (1 - scaleRatio α h a) with hbdef
  have hb0 : 0 ≤ b := le_max_of_le_left (by linarith)
  have hb1 : b < 1 := max_lt hu1a (by linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hb1
  refine ⟨n, fun x hx => ?_⟩
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1, hx.1], by linarith [ha.1, hx.2]⟩
  have hux := scaleRatio_mem_Icc α h hx01
  rw [diffusionGenerator_occPoly_comp, neg_neg]
  have hz1 : scaleRatio α h x ≤ b := (hsm.monotone hx.2).trans (le_max_left _ _)
  have hz2 : 1 - scaleRatio α h x ≤ b :=
    (by linarith [hsm.monotone hx.1] : 1 - scaleRatio α h x ≤ 1 - scaleRatio α h a).trans
      (le_max_right _ _)
  have hbn : b ^ (n + 1) ≤ b ^ n := pow_le_pow_of_le_one hb0 hb1.le (Nat.le_succ n)
  have hp1 : scaleRatio α h x ^ (n + 1) ≤ b ^ n :=
    (pow_le_pow_left₀ hux.1 hz1 _).trans hbn
  have hp2 : (1 - scaleRatio α h x) ^ (n + 1) ≤ b ^ n :=
    (pow_le_pow_left₀ (sub_nonneg.2 hux.2) hz2 _).trans hbn
  have hrate : 1 / 2 ≤ occRate n (scaleRatio α h x) := by
    unfold occRate
    linarith
  have hq := occQ_nonneg n hux
  calc c / 2 ≤ c * occRate n (scaleRatio α h x) := by nlinarith
    _ = c * (scaleRatio α h x * (1 - scaleRatio α h x)) * occQ n (scaleRatio α h x) := by
        rw [← mul_occQ]
        ring
    _ ≤ x * (1 - x) * (sweepScaleDensity α h x / sweepScale α h 1) ^ 2 *
          occQ n (scaleRatio α h x) :=
        mul_le_mul_of_nonneg_right (hkey x hx01) hq

/-! ### Consequences of the martingale problem -/

/-- The generator of a `C²` function is continuous. -/
private theorem continuous_diffusionGenerator (α h : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (diffusionGenerator (sweepDrift α h) (fun x => x * (1 - x)) f) := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).1 hf |>.2.2
  have hd : Continuous (deriv f) := h1.continuous
  have hdd : Continuous (deriv (deriv f)) := h1.continuous_deriv le_rfl
  unfold diffusionGenerator sweepDrift
  fun_prop

section Solution

variable {α κ : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

private theorem measurable_comp (hX : IsWrightFisherDriftSolution (sweepDrift α κ) ℱ μ X)
    (t : ℝ≥0) : Measurable (X t) :=
  ((hX.2.2.1 t).mono (ℱ.le t)).measurable

private theorem integrable_comp [IsFiniteMeasure μ]
    (hX : IsWrightFisherDriftSolution (sweepDrift α κ) ℱ μ X)
    {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ≥0) : Integrable (fun ω => f (X t ω)) μ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc 0 1))
  exact Integrable.of_bound (hf.measurable.comp (measurable_comp hX t)).aestronglyMeasurable B
    (ae_of_all _ fun ω => hB _ (hX.1 t ω))

/-- Dynkin's formula at a fixed time. -/
private theorem integral_generator [IsFiniteMeasure μ]
    (hX : IsWrightFisherDriftSolution (sweepDrift α κ) ℱ μ X)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ≥0) :
    Integrable (fun ω => ∫ s in (0 : ℝ)..(t : ℝ),
        diffusionGenerator (sweepDrift α κ) (fun x => x * (1 - x)) f
          (X (Real.toNNReal s) ω)) μ ∧
      ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator (sweepDrift α κ)
          (fun x => x * (1 - x)) f (X (Real.toNNReal s) ω)) ∂μ =
        ∫ ω, f (X t ω) ∂μ - ∫ ω, f (X 0 ω) ∂μ := by
  have hM := hX.2.2.2 f hf
  have h0 := hM.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
  simp only [setIntegral_univ, NNReal.coe_zero, intervalIntegral.integral_same, sub_self,
    integral_zero] at h0
  have hft := integrable_comp hX hf.continuous t
  have hf0 := integrable_comp hX hf.continuous 0
  have heq : (fun ω => ∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator (sweepDrift α κ)
      (fun x => x * (1 - x)) f (X (Real.toNNReal s) ω)) =
      fun ω => (f (X t ω) - f (X 0 ω)) - (f (X t ω) - f (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator (sweepDrift α κ) (fun x => x * (1 - x)) f
          (X (Real.toNNReal s) ω)) := by
    funext ω; ring
  have hd : Integrable (fun ω => f (X t ω) - f (X 0 ω)) μ := hft.sub hf0
  have hMt : Integrable (fun ω => f (X t ω) - f (X 0 ω) -
      ∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator (sweepDrift α κ) (fun x => x * (1 - x)) f
        (X (Real.toNNReal s) ω)) μ := hM.integrable t
  rw [heq]
  refine ⟨hd.sub hMt, ?_⟩
  rw [integral_sub hd hMt, integral_sub hft hf0, ← h0, sub_zero]

/-- `u (X t)` is a martingale. -/
private theorem martingale_scaleRatio [IsFiniteMeasure μ]
    (hX : IsWrightFisherDriftSolution (sweepDrift α κ) ℱ μ X) :
    Martingale (fun t ω => scaleRatio α κ (X t ω)) ℱ μ := by
  have hM := hX.2.2.2 _ (contDiff_scaleRatio α κ)
  simp only [diffusionGenerator_scaleRatio, intervalIntegral.integral_zero, sub_zero] at hM
  have hm0 : StronglyMeasurable[ℱ ⊥] fun ω => scaleRatio α κ (X 0 ω) :=
    (continuous_scaleRatio α κ).comp_stronglyMeasurable (hX.2.2.1 0)
  have hc := martingale_const_fun ℱ μ hm0 (integrable_comp hX (continuous_scaleRatio α κ) 0)
  refine (hM.add hc).congr ?_ (fun t => ae_of_all _ fun ω => ?_)
  · exact fun t => (continuous_scaleRatio α κ).comp_stronglyMeasurable (hX.2.2.1 t)
  · simp

private theorem ae_stay_zero [IsProbabilityMeasure μ]
    (hX : IsWrightFisherDriftSolution (sweepDrift α κ) ℱ μ X) :
    ∀ᵐ ω ∂μ, ∀ s t, s ≤ t → X s ω = 0 → X t ω = 0 := by
  filter_upwards [ae_stay_zero_of_martingale (martingale_scaleRatio hX)
    (fun t ω => (scaleRatio_mem_Icc α κ (hX.1 t ω)).1)
    (fun ω => (continuous_scaleRatio α κ).comp (hX.2.1 ω))] with ω hω s t hst hs
  have := hω s t hst (by simp [hs, scaleRatio_zero])
  exact (strictMono_scaleRatio α κ).injective (by simpa [scaleRatio_zero] using this)

private theorem ae_stay_one [IsProbabilityMeasure μ]
    (hX : IsWrightFisherDriftSolution (sweepDrift α κ) ℱ μ X) :
    ∀ᵐ ω ∂μ, ∀ s t, s ≤ t → X s ω = 1 → X t ω = 1 := by
  filter_upwards [ae_stay_zero_of_martingale
    ((martingale_const ℱ μ (1 : ℝ)).sub (martingale_scaleRatio hX))
    (fun t ω => sub_nonneg.2 (scaleRatio_mem_Icc α κ (hX.1 t ω)).2)
    (fun ω => continuous_const.sub ((continuous_scaleRatio α κ).comp (hX.2.1 ω)))]
    with ω hω s t hst hs
  have := hω s t hst (by simp [hs, scaleRatio_one])
  exact (strictMono_scaleRatio α κ).injective (by
    simp only [Pi.sub_apply, sub_eq_zero] at this
    rw [scaleRatio_one]
    exact this.symm)

private theorem ae_exists_hit [IsProbabilityMeasure μ]
    (hX : IsWrightFisherDriftSolution (sweepDrift α κ) ℱ μ X) :
    ∀ᵐ ω ∂μ, ∃ t, X t ω = 0 ∨ X t ω = 1 := by
  obtain ⟨ε, hε, hg⟩ := exists_le_neg_diffusionGenerator_occPoly_comp α κ
  refine ae_exists_hit_of_bound hX.2.1 hX.1
    (fun n y => -diffusionGenerator (sweepDrift α κ) (fun x => x * (1 - x))
      (fun z => occPoly n (scaleRatio α κ z)) y)
    (fun n => (continuous_diffusionGenerator α κ (contDiff_occPoly_comp α κ n)).neg)
    (fun n y hy => neg_nonneg.2 (diffusionGenerator_occPoly_comp_nonpos α κ n hy)) hε hg (C := 4)
    (fun n t => ?_) (fun n t => ?_)
  · refine ((integral_generator hX (contDiff_occPoly_comp α κ n) t).1.neg).congr
      (ae_of_all _ fun ω => ?_)
    simp [intervalIntegral.integral_neg]
  · simp only [intervalIntegral.integral_neg, integral_neg,
      (integral_generator hX (contDiff_occPoly_comp α κ n) t).2]
    have h1 : ∫ ω, (-4 : ℝ) ∂μ ≤ ∫ ω, occPoly n (scaleRatio α κ (X t ω)) ∂μ :=
      integral_mono (integrable_const _)
        (integrable_comp hX ((contDiff_occPoly_comp α κ n).continuous) t)
        fun ω => (occPoly_mem_Icc n (scaleRatio_mem_Icc α κ (hX.1 t ω))).1
    have h2 : ∫ ω, occPoly n (scaleRatio α κ (X 0 ω)) ∂μ ≤ 0 :=
      integral_nonpos fun ω => (occPoly_mem_Icc n (scaleRatio_mem_Icc α κ (hX.1 0 ω))).2
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    linarith

/-- Absorption in finite time: from some time on the path is constantly `0` or `1`. -/
private theorem ae_exists_absorbed [IsProbabilityMeasure μ]
    (hX : IsWrightFisherDriftSolution (sweepDrift α κ) ℱ μ X) :
    ∀ᵐ ω ∂μ, ∃ t₀ : ℝ≥0, (∀ t ≥ t₀, X t ω = 0) ∨ (∀ t ≥ t₀, X t ω = 1) := by
  filter_upwards [ae_exists_hit hX, ae_stay_zero hX, ae_stay_one hX] with ω ⟨t₁, h₁⟩ h0 h1
  refine ⟨t₁, ?_⟩
  rcases h₁ with h | h
  · exact Or.inl fun t ht => h0 t₁ t ht h
  · exact Or.inr fun t ht => h1 t₁ t ht h

/-- The fixation probability is `u x`. -/
private theorem measureReal_fixation_eq_scaleRatio {x : ℝ} [IsProbabilityMeasure μ]
    (hX : IsWrightFisherDriftSolution (sweepDrift α κ) ℱ μ X) (hX0 : ∀ᵐ ω ∂μ, X 0 ω = x) :
    μ.real {ω | ∃ t₀ : ℝ≥0, ∀ t ≥ t₀, X t ω = 1} = scaleRatio α κ x := by
  have hU := martingale_scaleRatio hX
  have hE : ∀ t : ℝ≥0, ∫ ω, scaleRatio α κ (X t ω) ∂μ = scaleRatio α κ x := by
    intro t
    have h := hU.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
    simp only [setIntegral_univ] at h
    rw [← h, integral_congr_ae (g := fun _ => scaleRatio α κ x)
      (hX0.mono fun ω hω => by simp only [hω])]
    simp
  set S' : Set Ω := ⋃ N : ℕ, ⋂ k ≥ N, {ω | X (k : ℝ≥0) ω = 1} with hS'def
  have hS' : MeasurableSet S' :=
    MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_comp hX _) measurable_const
  have hgood := ae_exists_absorbed hX
  have hset : ∀ᵐ ω ∂μ, (ω ∈ {ω | ∃ t₀ : ℝ≥0, ∀ t ≥ t₀, X t ω = 1} ↔ ω ∈ S') := by
    filter_upwards [hgood] with ω ⟨t₀, h⟩
    simp only [mem_ofPred_eq, hS'def, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨t₁, ht₁⟩
      refine ⟨⌈(t₁ : ℝ)⌉₊, fun k hk => ht₁ _ ?_⟩
      change t₁ ≤ (k : ℝ≥0)
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hk)
    · rintro ⟨N, hN⟩
      rcases h with h | h
      · exfalso
        set k := max N ⌈(t₀ : ℝ)⌉₊
        have h1 := hN k (le_max_left _ _)
        have h2 := h (k : ℝ≥0) (by
          change t₀ ≤ (k : ℝ≥0)
          rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
          exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _))
        rw [h2] at h1
        exact zero_ne_one h1
      · exact ⟨t₀, h⟩
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => scaleRatio α κ (X (n : ℝ≥0) ω)) atTop
      (𝓝 (S'.indicator 1 ω)) := by
    filter_upwards [hgood, hset] with ω ⟨t₀, h⟩ hiff
    have hev : ∀ᶠ n : ℕ in atTop, t₀ ≤ (n : ℝ≥0) := by
      filter_upwards [eventually_ge_atTop ⌈(t₀ : ℝ)⌉₊] with n hn
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
    rcases h with h | h
    · have hn : ω ∉ S' := fun hω => by
        obtain ⟨t₁, ht₁⟩ := hiff.2 hω
        have := ht₁ (max t₀ t₁) (le_max_right _ _)
        rw [h _ (le_max_left _ _)] at this
        exact zero_ne_one this
      rw [indicator_of_notMem hn]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      simp [h _ hn, scaleRatio_zero]
    · rw [indicator_of_mem (hiff.1 ⟨t₀, h⟩)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      simp [h _ hn, scaleRatio_one]
  have hdct := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => ((continuous_scaleRatio α κ).measurable.comp
      (measurable_comp hX _)).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun ω => by
      have := scaleRatio_mem_Icc α κ (hX.1 (n : ℝ≥0) ω)
      simp only [Function.comp_apply, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [this.1, this.2]) hlim
  rw [show (fun n : ℕ => ∫ ω, (scaleRatio α κ ∘ X (n : ℝ≥0)) ω ∂μ) =
      fun _ => scaleRatio α κ x from funext fun n => hE n] at hdct
  rw [measureReal_congr (eventuallyEqSet_iff.2 hset), ← integral_indicator_one hS']
  exact tendsto_nhds_unique hdct tendsto_const_nhds

end Solution

end Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepFixation

namespace WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

open MeasureTheory Filter Set Real Asymptotics ProbabilityTheory
open scoped Topology NNReal ENNReal

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open MathlibExt.Biology.PopulationGenetics.Diffusion (fixationProb)

/-- **Fixation probability of the sweep diffusion with dominance** (Kimura). For all real `α`,
`h` and `x`, every sample space `Ω`, filtration `ℱ`, probability measure `μ` and process `X`
solving the martingale problem `IsWrightFisherDriftSolution (sweepDrift α h) ℱ μ X` with
`X 0 = x` almost surely, the probability that `X` is eventually at `1` is
`fixationProb (sweepDrift α h) (fun x => x * (1 - x)) x`, which is the scale ratio
`S(x) / S(1)` of `fixationProb_sweepDrift`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
equation (6.2); M. Kimura, *On the probability of fixation of mutant genes in a population*,
Genetics 47 (1962) 713–719. -/
theorem measureReal_fixation_sweepDrift (α h x : ℝ) (Ω : Type) [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → ℝ)
    (hX : IsWrightFisherDriftSolution (sweepDrift α h) ℱ μ X) (hX0 : ∀ᵐ ω ∂μ, X 0 ω = x) :
    μ.real {ω | ∃ t₀ : ℝ≥0, ∀ t ≥ t₀, X t ω = 1} =
      fixationProb (sweepDrift α h) (fun x => x * (1 - x)) x := by
  have hx : x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨ω, hω⟩ := hX0.exists
    exact hω ▸ hX.1 0 ω
  rw [fixationProb_sweepDrift α h hx]
  open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepFixation in
  exact measureReal_fixation_eq_scaleRatio hX hX0

end WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted
