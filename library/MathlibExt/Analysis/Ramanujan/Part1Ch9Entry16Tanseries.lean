/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Ramanujan.SinSinc
import MathlibExt.Analysis.SpecialFunctions.ArcsinTaylorSeries

@[expose] public section

section
/-!
# Ramanujan's Notebooks, Part I, Chapter 9

Statements of entries from B. C. Berndt, *Ramanujan's Notebooks, Part I*
(Springer, 1985), with proofs.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch9

namespace Entry16Tanseries

open MathlibExt.Analysis.SpecialFunctions.ArcsinTaylorSeries

open scoped BigOperators

open MathlibExt.Analysis.Ramanujan.SinSinc (sin_cos_mem_Ioo norm_lt_one_and_ne_zero_of_mem_Ioo
  mem_pi_div_two_of_pi_div_four arcsin_cos_of_mem cosDivSinc continuousOn_cosDivSinc
  cosDivSinc_eq_mul_div mulLogSin hasDerivAt_mulLogSin continuousOn_mulLogSin)

noncomputable section

def chapter9CentralSineTerm (x : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose (2 * k) k : ℝ) * Real.sin x ^ (2 * k + 1) /
    ((2 : ℝ) ^ (2 * k) * (((2 * k + 1 : ℕ) : ℝ) ^ 2))

/-- **Terms of the cosine-minus-sine central binomial series.** For a real number $x$ and a
natural number $k$, the $k$-th term is
$\binom{2k}{k} \frac{\cos^{2k+1} x - \sin^{2k+1} x}{2^{2k} (2k+1)^2}$.

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 9. This series was named
`Entry18` in the wishlist formalization; renamed here since the recorded provenance
(`WantedExt/Sources/AnalysisCore.md`) attributes both the tan formula and this series to
Entry 16, and no Entry 18 formalization exists. -/
def chapter9Entry16DifferenceTerm (x : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose (2 * k) k : ℝ) *
      (Real.cos x ^ (2 * k + 1) - Real.sin x ^ (2 * k + 1)) /
    ((2 : ℝ) ^ (2 * k) * (((2 * k + 1 : ℕ) : ℝ) ^ 2))

private lemma chap9_cosSeries_summable (x : ℝ) :
    Summable (fun k : ℕ => (Nat.choose (2 * k) k : ℝ) * Real.cos x ^ (2 * k + 1) /
      ((2 : ℝ) ^ (2 * k) * ((((2 * k + 1 : ℕ)) : ℝ) ^ 2))) := by
  have hcos : ‖Real.cos x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one x
  exact (summable_arcsinIntegralSeries_term (Real.cos x) hcos).congr (fun k => by
    rw [arcsinIntegralSeries_term_eq])

private lemma chap9_sinSeries_summable (x : ℝ) :
    Summable (fun k : ℕ => (Nat.choose (2 * k) k : ℝ) * Real.sin x ^ (2 * k + 1) /
      ((2 : ℝ) ^ (2 * k) * ((((2 * k + 1 : ℕ)) : ℝ) ^ 2))) := by
  simpa only [Real.cos_pi_div_two_sub] using chap9_cosSeries_summable (Real.pi / 2 - x)

private lemma chap9F_cos_eq_tsum (x : ℝ) :
    arcsinIntegralSeries (Real.cos x) =
      ∑' k : ℕ, (Nat.choose (2 * k) k : ℝ) * Real.cos x ^ (2 * k + 1) /
        ((2 : ℝ) ^ (2 * k) * ((((2 * k + 1 : ℕ)) : ℝ) ^ 2)) := by
  unfold arcsinIntegralSeries
  congr 1
  funext k
  exact arcsinIntegralSeries_term_eq k (Real.cos x)

private lemma chap9F_sin_eq_tsum (x : ℝ) :
    arcsinIntegralSeries (Real.sin x) =
      ∑' k : ℕ, (Nat.choose (2 * k) k : ℝ) * Real.sin x ^ (2 * k + 1) /
        ((2 : ℝ) ^ (2 * k) * ((((2 * k + 1 : ℕ)) : ℝ) ^ 2)) := by
  simpa only [Real.cos_pi_div_two_sub] using chap9F_cos_eq_tsum (Real.pi / 2 - x)

private lemma chap9F_sin_two_mul_eq (x : ℝ) :
    arcsinIntegralSeries (Real.sin (2 * x)) =
      ∑' k : ℕ, chapter9CentralSineTerm (2 * x) k :=
  chap9F_sin_eq_tsum (2 * x)

private lemma chap9_diff_tsum_eq (x : ℝ) :
    (∑' k : ℕ, chapter9Entry16DifferenceTerm x k) =
      arcsinIntegralSeries (Real.cos x) - arcsinIntegralSeries (Real.sin x) := by
  have hcosS := chap9_cosSeries_summable x
  have hsinS := chap9_sinSeries_summable x
  have hterm : (fun k : ℕ => chapter9Entry16DifferenceTerm x k) =
      (fun k : ℕ =>
        ((Nat.choose (2 * k) k : ℝ) * Real.cos x ^ (2 * k + 1) /
            ((2 : ℝ) ^ (2 * k) * ((((2 * k + 1 : ℕ)) : ℝ) ^ 2))) -
        ((Nat.choose (2 * k) k : ℝ) * Real.sin x ^ (2 * k + 1) /
            ((2 : ℝ) ^ (2 * k) * ((((2 * k + 1 : ℕ)) : ℝ) ^ 2)))) := by
    funext k
    unfold chapter9Entry16DifferenceTerm
    ring
  rw [hterm, hcosS.tsum_sub hsinS, ← chap9F_cos_eq_tsum, ← chap9F_sin_eq_tsum]

private lemma chap9_tan_cot_identity {x : ℝ} (hsin : Real.sin x ≠ 0)
    (hcos : Real.cos x ≠ 0) :
    Real.sin x / Real.cos x - Real.cos x / Real.sin x +
        2 * (Real.cos (2 * x) / Real.sin (2 * x)) = 0 := by
  have hsin2x : Real.sin (2 * x) = 2 * Real.sin x * Real.cos x :=
    Real.sin_two_mul x
  have hcos2x : Real.cos (2 * x) = Real.cos x ^ 2 - Real.sin x ^ 2 :=
    Real.cos_two_mul' x
  rw [hsin2x, hcos2x]
  field_simp
  ring

private def chap9H (x : ℝ) : ℝ :=
  arcsinIntegralSeries (Real.cos x) - arcsinIntegralSeries (Real.sin x) +
    (1 / 2 : ℝ) * arcsinIntegralSeries (Real.sin (2 * x)) -
      (Real.pi / 2) * Real.log (2 * Real.cos x)

private lemma chap9H_continuousOn : ContinuousOn chap9H (Set.Icc 0 (Real.pi / 4)) := by
  have hF := continuousOn_arcsinIntegralSeries
  have hcos_on : ContinuousOn Real.cos (Set.Icc 0 (Real.pi / 4)) :=
    Real.continuous_cos.continuousOn
  have hsin_on : ContinuousOn Real.sin (Set.Icc 0 (Real.pi / 4)) :=
    Real.continuous_sin.continuousOn
  have hsin2_on : ContinuousOn (fun x : ℝ => Real.sin (2 * x))
      (Set.Icc 0 (Real.pi / 4)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hFcos : ContinuousOn (fun x : ℝ => arcsinIntegralSeries (Real.cos x))
      (Set.Icc 0 (Real.pi / 4)) :=
    hF.comp hcos_on (fun x _ => Real.cos_mem_Icc x)
  have hFsin : ContinuousOn (fun x : ℝ => arcsinIntegralSeries (Real.sin x))
      (Set.Icc 0 (Real.pi / 4)) :=
    hF.comp hsin_on (fun x _ => Real.sin_mem_Icc x)
  have hFsin2 : ContinuousOn (fun x : ℝ => arcsinIntegralSeries (Real.sin (2 * x)))
      (Set.Icc 0 (Real.pi / 4)) :=
    hF.comp hsin2_on (fun x _ => Real.sin_mem_Icc (2 * x))
  have h2cos_on : ContinuousOn (fun x : ℝ => 2 * Real.cos x)
      (Set.Icc 0 (Real.pi / 4)) :=
    continuousOn_const.mul hcos_on
  have hlog_on : ContinuousOn (fun x : ℝ => Real.log (2 * Real.cos x))
      (Set.Icc 0 (Real.pi / 4)) := by
    have hlog := Real.continuousOn_log
    refine hlog.comp h2cos_on (fun x hx => ?_)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    have hpos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
    linarith
  have h1 : ContinuousOn (fun x : ℝ =>
      arcsinIntegralSeries (Real.cos x) - arcsinIntegralSeries (Real.sin x) +
        (1 / 2 : ℝ) * arcsinIntegralSeries (Real.sin (2 * x)))
      (Set.Icc 0 (Real.pi / 4)) :=
    (hFcos.sub hFsin).add (continuousOn_const.mul hFsin2)
  have h2 : ContinuousOn (fun x : ℝ => (Real.pi / 2) * Real.log (2 * Real.cos x))
      (Set.Icc 0 (Real.pi / 4)) :=
    continuousOn_const.mul hlog_on
  have h := h1.sub h2
  unfold chap9H
  exact h

private lemma chap9_sin_two_mul_hasDerivAt (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sin (2 * x)) (Real.cos (2 * x) * 2) x :=
  (Real.hasDerivAt_sin (2 * x)).comp x (hasDerivAt_const_mul 2)

private lemma chap9_Fcos_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 4)) :
    HasDerivAt (fun x : ℝ => arcsinIntegralSeries (Real.cos x))
      ((Real.arcsin (Real.cos x) / Real.cos x) * (-Real.sin x)) x := by
  have hmem := mem_pi_div_two_of_pi_div_four hx
  have hnorm := norm_lt_one_and_ne_zero_of_mem_Ioo hmem.1
  have houter := hasDerivAt_arcsinIntegralSeries hnorm.2.1 hnorm.2.2.2
  exact houter.comp x (Real.hasDerivAt_cos x)

/-- For $\theta \in (0, \pi/2)$, the function $y \mapsto F(\sin y)$, where $F$ is
`arcsinIntegralSeries`, has derivative $\frac{\arcsin(\sin \theta)}{\sin \theta} \cos \theta$
at $\theta$. -/
private lemma chap9_Fsin_hasDerivAt_of_mem {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (fun y : ℝ => arcsinIntegralSeries (Real.sin y))
      ((Real.arcsin (Real.sin θ) / Real.sin θ) * Real.cos θ) θ := by
  have hnorm := norm_lt_one_and_ne_zero_of_mem_Ioo hθ
  have houter := hasDerivAt_arcsinIntegralSeries hnorm.1 hnorm.2.2.1
  exact houter.comp θ (Real.hasDerivAt_sin θ)

private lemma chap9_Fsin_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 4)) :
    HasDerivAt (fun x : ℝ => arcsinIntegralSeries (Real.sin x))
      ((Real.arcsin (Real.sin x) / Real.sin x) * Real.cos x) x :=
  chap9_Fsin_hasDerivAt_of_mem (mem_pi_div_two_of_pi_div_four hx).1

private lemma chap9_Fsin2_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 4)) :
    HasDerivAt (fun x : ℝ => arcsinIntegralSeries (Real.sin (2 * x)))
      ((Real.arcsin (Real.sin (2 * x)) / Real.sin (2 * x)) *
        (Real.cos (2 * x) * 2)) x := by
  have hmem := mem_pi_div_two_of_pi_div_four hx
  have hnorm := norm_lt_one_and_ne_zero_of_mem_Ioo hmem.2
  have houter := hasDerivAt_arcsinIntegralSeries hnorm.1 hnorm.2.2.1
  exact houter.comp x (chap9_sin_two_mul_hasDerivAt x)

private lemma chap9_log_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 4)) :
    HasDerivAt (fun x : ℝ => Real.log (2 * Real.cos x))
      ((2 * Real.cos x)⁻¹ * (2 * (-Real.sin x))) x := by
  have hmem := mem_pi_div_two_of_pi_div_four hx
  have hcos_pos : 0 < Real.cos x := (sin_cos_mem_Ioo hmem.1).2.1
  have hne : 2 * Real.cos x ≠ 0 := ne_of_gt (by linarith)
  have houter := Real.hasDerivAt_log hne
  have hinner : HasDerivAt (fun x : ℝ => 2 * Real.cos x) (2 * (-Real.sin x)) x :=
    (Real.hasDerivAt_cos x).const_mul 2
  exact houter.comp x hinner

private lemma chap9H_hasDerivAt_zero {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 4)) :
    HasDerivAt chap9H 0 x := by
  have hmem := mem_pi_div_two_of_pi_div_four hx
  have hnorm := norm_lt_one_and_ne_zero_of_mem_Ioo hmem.1
  have hsin_ne : Real.sin x ≠ 0 := hnorm.2.2.1
  have hcos_ne : Real.cos x ≠ 0 := hnorm.2.2.2
  have harcsin_sin := Real.arcsin_sin (by linarith [hmem.1.1, Real.pi_pos]) hmem.1.2.le
  have harcsin_cos := arcsin_cos_of_mem hx
  have harcsin_sin2 : Real.arcsin (Real.sin (2 * x)) = 2 * x :=
    Real.arcsin_sin (by linarith [hmem.2.1, Real.pi_pos]) hmem.2.2.le
  have hFcos := chap9_Fcos_hasDerivAt hx
  have hFsin := chap9_Fsin_hasDerivAt hx
  have hFsin2 := chap9_Fsin2_hasDerivAt hx
  have hlog := chap9_log_hasDerivAt hx
  have hhalf : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * arcsinIntegralSeries (Real.sin (2 * x)))
      ((1 / 2 : ℝ) *
        ((Real.arcsin (Real.sin (2 * x)) / Real.sin (2 * x)) *
          (Real.cos (2 * x) * 2))) x :=
    hFsin2.const_mul (1 / 2 : ℝ)
  have hlogpart : HasDerivAt
      (fun x : ℝ => (Real.pi / 2) * Real.log (2 * Real.cos x))
      ((Real.pi / 2) * ((2 * Real.cos x)⁻¹ * (2 * (-Real.sin x)))) x :=
    hlog.const_mul (Real.pi / 2)
  have h12 := hFcos.sub hFsin
  have h123 := h12.add hhalf
  have hH : HasDerivAt chap9H
      (((((Real.arcsin (Real.cos x) / Real.cos x) * (-Real.sin x)) -
        ((Real.arcsin (Real.sin x) / Real.sin x) * Real.cos x)) +
        ((1 / 2 : ℝ) *
          ((Real.arcsin (Real.sin (2 * x)) / Real.sin (2 * x)) *
            (Real.cos (2 * x) * 2)))) -
        ((Real.pi / 2) * ((2 * Real.cos x)⁻¹ * (2 * (-Real.sin x))))) x :=
    h123.sub hlogpart
  rw [harcsin_sin, harcsin_cos, harcsin_sin2] at hH
  have hDzero : (((((Real.pi / 2 - x) / Real.cos x) * (-Real.sin x)) -
        ((x / Real.sin x) * Real.cos x)) +
        ((1 / 2 : ℝ) *
          (((2 * x) / Real.sin (2 * x)) * (Real.cos (2 * x) * 2)))) -
        ((Real.pi / 2) * ((2 * Real.cos x)⁻¹ * (2 * (-Real.sin x)))) = 0 := by
    linear_combination x * chap9_tan_cot_identity hsin_ne hcos_ne
  rw [hDzero] at hH
  exact hH

private def chap9Phi (θ : ℝ) : ℝ := arcsinIntegralSeries (Real.sin θ)

private lemma chap9Phi_continuousOn :
    ContinuousOn chap9Phi (Set.Icc 0 (Real.pi / 2)) := by
  unfold chap9Phi
  exact continuousOn_arcsinIntegralSeries.comp Real.continuous_sin.continuousOn
    (fun θ _ => Real.sin_mem_Icc θ)

private lemma chap9Phi_hasDerivAt {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt chap9Phi (cosDivSinc θ) θ := by
  have hcomp := chap9_Fsin_hasDerivAt_of_mem hθ
  have harcsin := Real.arcsin_sin (by linarith [hθ.1, Real.pi_pos]) hθ.2.le
  rw [harcsin] at hcomp
  have hDeq : (θ / Real.sin θ) * Real.cos θ = cosDivSinc θ := by
    rw [cosDivSinc_eq_mul_div hθ]
    ring
  rw [hDeq] at hcomp
  exact hcomp

private lemma chap9Phi_integral_eq :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), cosDivSinc θ) = arcsinIntegralSeries 1 := by
  have hpi := Real.pi_pos
  have hle : (0 : ℝ) ≤ Real.pi / 2 := by linarith
  have hcont := chap9Phi_continuousOn
  have hderiv : ∀ θ ∈ Set.Ioo 0 (Real.pi / 2),
      HasDerivAt chap9Phi (cosDivSinc θ) θ :=
    fun θ hθ => chap9Phi_hasDerivAt hθ
  have hint : IntervalIntegrable cosDivSinc MeasureTheory.volume 0 (Real.pi / 2) :=
    continuousOn_cosDivSinc.intervalIntegrable_of_Icc hle
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont
    hderiv hint
  have hsin_pi2 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hPhi_pi2 : chap9Phi (Real.pi / 2) = arcsinIntegralSeries 1 := by
    unfold chap9Phi
    rw [hsin_pi2]
  have hPhi0 : chap9Phi 0 = 0 := by
    unfold chap9Phi
    rw [Real.sin_zero, arcsinIntegralSeries_zero]
  rw [hPhi_pi2, hPhi0, sub_zero] at hFTC
  exact hFTC

private lemma chap9A_integral_eq :
    (∫ θ in (0 : ℝ)..(Real.pi / 2),
      (Real.log (Real.sin θ) + cosDivSinc θ)) = 0 := by
  have hpi := Real.pi_pos
  have hle : (0 : ℝ) ≤ Real.pi / 2 := by linarith
  have hcont := continuousOn_mulLogSin
  have hderiv : ∀ θ ∈ Set.Ioo 0 (Real.pi / 2),
      HasDerivAt mulLogSin (Real.log (Real.sin θ) + cosDivSinc θ) θ :=
    fun θ hθ => hasDerivAt_mulLogSin hθ
  have hlog_int : IntervalIntegrable (fun θ : ℝ => Real.log (Real.sin θ))
      MeasureTheory.volume 0 (Real.pi / 2) :=
    intervalIntegrable_log_sin
  have hD_int : IntervalIntegrable cosDivSinc MeasureTheory.volume 0 (Real.pi / 2) :=
    continuousOn_cosDivSinc.intervalIntegrable_of_Icc hle
  have hint : IntervalIntegrable
      (fun θ : ℝ => Real.log (Real.sin θ) + cosDivSinc θ)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    hlog_int.add hD_int
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont
    hderiv hint
  have hApi2 : mulLogSin (Real.pi / 2) = 0 := by
    unfold mulLogSin
    rw [Real.sin_pi_div_two, Real.log_one, mul_zero]
  have hA0 : mulLogSin 0 = 0 := by
    unfold mulLogSin
    rw [zero_mul]
  rw [hApi2, hA0, sub_zero] at hFTC
  exact hFTC

private lemma chap9F_one_eq : arcsinIntegralSeries 1 = (Real.pi / 2) * Real.log 2 := by
  have hpi := Real.pi_pos
  have hle : (0 : ℝ) ≤ Real.pi / 2 := by linarith
  have hlog_int : IntervalIntegrable (fun θ : ℝ => Real.log (Real.sin θ))
      MeasureTheory.volume 0 (Real.pi / 2) :=
    intervalIntegrable_log_sin
  have hD_int : IntervalIntegrable cosDivSinc MeasureTheory.volume 0 (Real.pi / 2) :=
    continuousOn_cosDivSinc.intervalIntegrable_of_Icc hle
  have hadd := intervalIntegral.integral_add hlog_int hD_int
  have hA0 := chap9A_integral_eq
  have hPhi := chap9Phi_integral_eq
  have hlog_val : (∫ x in (0 : ℝ)..(Real.pi / 2), Real.log (Real.sin x))
      = -Real.log 2 * Real.pi / 2 :=
    integral_log_sin_zero_pi_div_two
  rw [hadd] at hA0
  rw [hlog_val, hPhi] at hA0
  linarith [hA0]

private lemma chap9H_zero : chap9H 0 = 0 := by
  have hF1 := chap9F_one_eq
  unfold chap9H
  rw [Real.cos_zero, Real.sin_zero, show (2 : ℝ) * 0 = 0 by ring, Real.sin_zero,
    mul_one, arcsinIntegralSeries_zero, hF1]
  ring

private lemma chap9H_eq_zero {x : ℝ} (hx : x ∈ Set.Icc 0 (Real.pi / 4)) :
    chap9H x = 0 := by
  rw [Set.mem_Icc] at hx
  have hsub : Set.Icc 0 x ⊆ Set.Icc 0 (Real.pi / 4) := by
    intro y hy
    rw [Set.mem_Icc] at hy ⊢
    constructor <;> linarith [hy.1, hy.2, hx.2]
  have hcont : ContinuousOn chap9H (Set.Icc 0 x) :=
    chap9H_continuousOn.mono hsub
  have hderiv : ∀ y ∈ Set.Ioo 0 x, HasDerivAt chap9H 0 y := by
    intro y hy
    rw [Set.mem_Ioo] at hy
    have hymem : y ∈ Set.Ioo 0 (Real.pi / 4) := by
      rw [Set.mem_Ioo]
      constructor <;> linarith [hy.1, hy.2, hx.2]
    exact chap9H_hasDerivAt_zero hymem
  have hint : IntervalIntegrable (fun _ => (0 : ℝ)) MeasureTheory.volume 0 x :=
    intervalIntegrable_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hcont
    hderiv hint
  simp only [intervalIntegral.integral_const, smul_zero, chap9H_zero,
    sub_zero] at hFTC
  exact hFTC.symm

/-- **The central binomial series in $\cos x$ minus that in $\sin x$.** Let $x$ be a real number
with $0 \le x \le \pi/4$, and for real $y$ let
$S(y) = \sum_{k=0}^{\infty} \binom{2k}{k} \frac{\sin^{2k+1} y}{2^{2k} (2k+1)^2}$. Then
$2\cos x > 0$, the series
$D(x) = \sum_{k=0}^{\infty} \binom{2k}{k} \frac{\cos^{2k+1} x - \sin^{2k+1} x}
{2^{2k} (2k+1)^2}$ and the series defining $S(2x)$ are both summable, and
$D(x) = \frac{\pi}{2} \log(2\cos x) - \frac{1}{2} S(2x)$.

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 9.
-/
theorem ramanujan_part1_ch9_entry16_tanseries (x : ℝ)
    (hx0 : 0 ≤ x) (hxUpper : x ≤ Real.pi / 4) :
    0 < 2 * Real.cos x ∧
      Summable (chapter9Entry16DifferenceTerm x) ∧
      Summable (chapter9CentralSineTerm (2 * x)) ∧
      (∑' k : ℕ, chapter9Entry16DifferenceTerm x k) =
        Real.pi / 2 * Real.log (2 * Real.cos x) -
          (1 / 2 : ℝ) * ∑' k : ℕ, chapter9CentralSineTerm (2 * x) k := by
  have hpi := Real.pi_pos
  have hcos_pos : 0 < Real.cos x := by
    apply Real.cos_pos_of_mem_Ioo
    exact ⟨by linarith, by linarith⟩
  have hcosS := chap9_cosSeries_summable x
  have hsinS := chap9_sinSeries_summable x
  have hdiffS : Summable (chapter9Entry16DifferenceTerm x) :=
    (hcosS.sub hsinS).congr (fun k => by
      unfold chapter9Entry16DifferenceTerm
      ring)
  have hcentralS : Summable (chapter9CentralSineTerm (2 * x)) :=
    (chap9_sinSeries_summable (2 * x)).congr (fun k => by rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · exact hdiffS
  · exact hcentralS
  · have hxIcc : x ∈ Set.Icc 0 (Real.pi / 4) := ⟨hx0, hxUpper⟩
    have hH := chap9H_eq_zero hxIcc
    have hdiff := chap9_diff_tsum_eq x
    have hcent := chap9F_sin_two_mul_eq x
    unfold chap9H at hH
    rw [hdiff, ← hcent]
    linear_combination hH

end

end Entry16Tanseries

end MathlibExt.Analysis.Ramanujan.Part1Ch9
