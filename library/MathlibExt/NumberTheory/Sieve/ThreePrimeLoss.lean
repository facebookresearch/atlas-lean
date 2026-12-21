/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A rational upper bound on the discarded three-prime region

For the two polygons $E$ and $F$ in Baker, Harman and Pintz, §6, put
$c=(3\theta-1)/2$. In the order $b$ then $a$ their union is a triangle.
Bounding the reciprocal density by an affine function of the product gives
an integrable polynomial majorant, with no floating-point quadrature.
-/

noncomputable section

namespace MetaMathlibExt.Buchstab

open MeasureTheory intervalIntegral

/-- **Three-prime region.** For any real $c$, the union of the two regions
$E$ and $F$ with cutoff $c=(3\theta-1)/2$ is the triangle
$c\le b\le1/3$, $b\le a\le 1-2b$. The common boundary is included.

Source: [Baker, Harman and Pintz, *The difference between consecutive primes, II*
(§6, p. 560)][baker2001difference]. -/
public theorem three_prime_region_iff {c a b : ℝ} :
    ((c ≤ a ∧ a ≤ (1 - c) / 2 ∧ c ≤ b ∧ b ≤ min a (1 - 2 * a)) ∨
      (1 / 3 ≤ a ∧ a ≤ 1 - 2 * c ∧ max (1 - 2 * a) c ≤ b ∧ b ≤ (1 - a) / 2)) ↔
      c ≤ b ∧ b ≤ 1 / 3 ∧ b ≤ a ∧ a ≤ 1 - 2 * b := by
  simp only [le_min_iff, max_le_iff]
  constructor
  · rintro (⟨_, _, h, h₁, h₂⟩ | ⟨h₁, _, ⟨_, h⟩, h₂⟩) <;> refine ⟨h, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h, h₁, h₂, h₃⟩
    rcases le_total b (1 - 2 * a) with hb | hb
    · left
      exact ⟨by linarith, by linarith, h, h₂, hb⟩
    · right
      exact ⟨by linarith, by linarith, ⟨hb, h⟩, by linarith⟩

private theorem product_bounds {a b : ℝ} (hb : 28749 / 100000 ≤ b) (hb' : b ≤ 1 / 3)
    (ha : b ≤ a) (ha' : a ≤ 1 - 2 * b) :
    7 / 200 ≤ a * b * (1 - a - b) ∧ a * b * (1 - a - b) ≤ 1 / 27 := by
  let c : ℝ := 28749 / 100000
  have hbc : c ≤ b := hb
  have hb₀ : 0 ≤ b := by linarith
  constructor
  · have hx : 0 ≤ b + c - 2 * (b ^ 2 + b * c + c ^ 2) := by
      dsimp [c]
      nlinarith [mul_nonneg (sub_nonneg.mpr hb') hb₀]
    have h₁ := mul_nonneg (sub_nonneg.mpr hbc) hx
    have h₂ := mul_nonneg (mul_nonneg hb₀ (sub_nonneg.mpr ha)) (sub_nonneg.mpr ha')
    dsimp [c] at h₁
    linarith only [h₁, h₂]
  · have h₁ := mul_nonneg hb₀ (sq_nonneg (2 * a - (1 - b)))
    have h₂ := mul_nonneg (sq_nonneg (1 - 3 * b)) (show 0 ≤ 4 - 3 * b by linarith)
    linarith only [h₁, h₂]

private def majorant (b a : ℝ) := 27 + (1 - 27 * (a * b * (1 - a - b))) / (7 / 200)

private theorem density_le {a b : ℝ} (hb : 28749 / 100000 ≤ b) (hb' : b ≤ 1 / 3)
    (ha : b ≤ a) (ha' : a ≤ 1 - 2 * b) : 1 / (a * b * (1 - a - b)) ≤ majorant b a := by
  obtain ⟨hlo, hhi⟩ := product_bounds hb hb' ha ha'
  unfold majorant
  generalize a * b * (1 - a - b) = p at hlo hhi ⊢
  have hprod := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  apply (div_le_iff₀ (show 0 < p by linarith)).mpr
  nlinarith

private def primitive (b a : ℝ) :=
  27 * a + (a - 27 * b * ((1 - b) * a ^ 2 / 2 - a ^ 3 / 3)) / (7 / 200)

private theorem inner_majorant (b : ℝ) :
    (∫ a in b..(1 - 2 * b), majorant b a) =
      27 * (1 - 3 * b) + (3 / 2 * (1 - 3 * b) ^ 3 - (1 - 3 * b) ^ 4 / 2) / (7 / 200) := by
  have hderiv (a : ℝ) : HasDerivAt (primitive b) (majorant b a) a := by
    unfold primitive majorant
    have hi := hasDerivAt_id' a
    convert ((hi.const_mul 27).add ((hi.sub (((((hi.pow 2).const_mul (1 - b)).div_const 2).sub
      ((hi.pow 3).div_const 3)).const_mul (27 * b))).div_const (7 / 200))) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hderiv a)
    ((show Continuous (majorant b) by unfold majorant; fun_prop).intervalIntegrable _ _)]
  unfold primitive
  ring

private def outerBound (b : ℝ) := 27 * (1 - 3 * b) + (3 / 2 * (1 - 3 * b) ^ 3) / (7 / 200)

private theorem outer_bound_integral (c : ℝ) :
    (∫ b in c..(1 / 3 : ℝ), outerBound b) =
      9 / 2 * (1 - 3 * c) ^ 2 + (1 - 3 * c) ^ 4 / (8 * (7 / 200)) := by
  let F := fun b : ℝ => -(9 / 2 * (1 - 3 * b) ^ 2 + (1 - 3 * b) ^ 4 / (8 * (7 / 200)))
  have hderiv (b : ℝ) : HasDerivAt F (outerBound b) b := by
    have hi := (hasDerivAt_id' b).const_mul 3 |>.const_sub 1
    unfold outerBound
    convert ((((hi.pow 2).const_mul (9 / 2)).add
      ((hi.pow 4).div_const (8 * (7 / 200)))).neg) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hderiv b)
    ((show Continuous outerBound by unfold outerBound; fun_prop).intervalIntegrable _ _)]
  dsimp [F]
  ring

private def clipped (b a : ℝ) := 1 / max (7 / 200) (a * b * (1 - a - b))

private theorem clipped_continuous : Continuous (Function.uncurry clipped) := by
  change Continuous (fun x : ℝ × ℝ => 1 / max (7 / 200) (x.2 * x.1 * (1 - x.2 - x.1)))
  apply Continuous.div continuous_const
  · exact (continuous_const (y := (7 / 200 : ℝ))).max
      (show Continuous (fun x : ℝ × ℝ => x.2 * x.1 * (1 - x.2 - x.1)) by fun_prop)
  · intro x
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7 / 200) (le_max_left _ _)).ne'

private theorem clipped_continuous_right (b : ℝ) : Continuous (clipped b) := by
  exact Continuous.comp (f := fun a : ℝ => (b, a)) (g := Function.uncurry clipped)
    clipped_continuous (continuous_const.prodMk continuous_id)

private theorem inner_eq_clipped {b : ℝ} (hb : 28749 / 100000 ≤ b) (hb' : b ≤ 1 / 3) :
    (∫ a in b..(1 - 2 * b), 1 / (a * b * (1 - a - b))) =
      ∫ a in b..(1 - 2 * b), clipped b a := by
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by linarith : b ≤ 1 - 2 * b)]
  intro a ha
  unfold clipped
  rw [max_eq_right (product_bounds hb hb' ha.1 ha.2).1]

private theorem clipped_outer_continuous :
    Continuous (fun b : ℝ => ∫ a in b..(1 - 2 * b), clipped b a) := by
  have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0 : ℝ)) (f := clipped) clipped_continuous
    (show Continuous (fun b : ℝ => 1 - 2 * b) by fun_prop)
  have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0 : ℝ)) (f := clipped) clipped_continuous
    (show Continuous (fun b : ℝ => b) by fun_prop)
  apply (h1.sub h2).congr
  intro b
  have hf := clipped_continuous_right b
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 b) (hf.intervalIntegrable b (1 - 2 * b))).symm

/-- **Discarding the two three-prime polygons.** For any cutoff
$0.28749\le c\le1/3$, the integral of $1/(ab(1-a-b))$ over
$c\le b\le 1/3$, $b\le a\le1-2b$ is strictly less than $0.0864$.
The bound allows a small decrease from $c=23/80$ at $\theta=21/40$.

Source: [Baker, Harman and Pintz, *The difference between consecutive primes, II*
(§6, pp. 560–561, discarded $E\cup F$)][baker2001difference]. -/
public theorem three_prime_loss_lt {c : ℝ} (hc : 28749 / 100000 ≤ c) (hc' : c ≤ 1 / 3) :
    (∫ b in c..(1 / 3 : ℝ), ∫ a in b..(1 - 2 * b), 1 / (a * b * (1 - a - b))) <
      864 / 10000 := by
  have he : (∫ b in c..(1 / 3 : ℝ), ∫ a in b..(1 - 2 * b), 1 / (a * b * (1 - a - b))) =
      ∫ b in c..(1 / 3 : ℝ), ∫ a in b..(1 - 2 * b), clipped b a := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hc']
    intro b hb
    exact inner_eq_clipped (hc.trans hb.1) hb.2
  rw [he]
  have hcomp : (∫ b in c..(1 / 3 : ℝ), ∫ a in b..(1 - 2 * b), clipped b a) ≤
      ∫ b in c..(1 / 3 : ℝ), outerBound b := by
    refine intervalIntegral.integral_mono_on hc' (clipped_outer_continuous.intervalIntegrable _ _)
      ((show Continuous outerBound by unfold outerBound; fun_prop).intervalIntegrable _ _) ?_
    intro b hb
    have hca := clipped_continuous_right b
    have hma : Continuous (majorant b) := by unfold majorant; fun_prop
    have hb' : b ≤ 1 / 3 := hb.2
    have hbi : b ≤ 1 - 2 * b := by linarith
    refine (intervalIntegral.integral_mono_on hbi (hca.intervalIntegrable _ _)
      (hma.intervalIntegrable _ _) ?_).trans ?_
    · intro a ha
      unfold clipped
      rw [max_eq_right (product_bounds (hc.trans hb.1) hb' ha.1 ha.2).1]
      exact density_le (hc.trans hb.1) hb' ha.1 ha.2
    · rw [inner_majorant]
      unfold outerBound
      linarith [show 0 ≤ (1 - 3 * b) ^ 4 by positivity]
  apply hcomp.trans_lt
  rw [outer_bound_integral]
  have hh : 0 ≤ 1 - 3 * c := by linarith
  have hw : 1 - 3 * c ≤ 1 - 3 * (28749 / 100000 : ℝ) := by linarith
  calc
    _ ≤ 9 / 2 * (1 - 3 * (28749 / 100000 : ℝ)) ^ 2 +
        (1 - 3 * (28749 / 100000 : ℝ)) ^ 4 / (8 * (7 / 200)) := by gcongr
    _ < _ := by norm_num

end MetaMathlibExt.Buchstab
