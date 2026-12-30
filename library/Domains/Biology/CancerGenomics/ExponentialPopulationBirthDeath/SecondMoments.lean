/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Means
import Mathlib.Tactic

/-!
# Second moments and summability along time grids

A process whose mean and root remainder are controlled may have a root
remainder dependent on its descendants. A quadratic inequality absorbs
this dependence before the independent child moments are evaluated.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a ν t d : ℝ} {u : PMF ℕ} {X : ℝ → Noise → ℝ}

/-- A `LocalSquare` process with bounded mean on nonnegative times. A single
square-integrable random variable bounds its absolute difference from the
child sum almost surely for all nonnegative times. -/
public structure Controlled (a : ℝ) (u : PMF ℕ) (X : ℝ → Noise → ℝ) extends LocalSquare u X
    where
  mean : ∃ B : ℝ, ∀ t ≥ 0, |avg u X t| ≤ B
  residual : ∃ W : Noise → ℝ, MemLp W 2 (noiseLaw u) ∧
    ∀ᵐ ω ∂noiseLaw u, ∀ s ≥ 0, |X s ω - children a X s ω| ≤ W ω

private lemma slack (hd : 0 < d) {x y w : ℝ} (h : |x - y| ≤ w) :
    x ^ 2 ≤ (1 + d) * y ^ 2 + (1 + 1 / d) * w ^ 2 := by
  have hw : (x - y) ^ 2 ≤ w ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (by positivity)))
  field_simp
  nlinarith only [sq_nonneg (x - y - d * y)]

private lemma interval_sq_mean (h : LocalSquare u X) {B : ℝ} (hb : ∀ t ≥ 0, |avg u X t| ≤ B)
    (ht : 0 ≤ t) : IntervalIntegrable (fun x ↦ avg u X x ^ 2) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  apply IntegrableOn.of_bound measure_Ioc_lt_top
    ((measurable_avg u h.measurable).pow_const 2).aestronglyMeasurable (B ^ 2)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb x hx.1.le) _

private lemma moment_le (h : LocalSquare u X) (ha : 0 < a) (hu : u 0 + u 2 = 1)
    (hd : 0 < d) {W : Noise → ℝ} (hW : MemLp W 2 (noiseLaw u))
    (hw : ∀ᵐ ω ∂noiseLaw u, ∀ s ≥ 0, |X s ω - children a X s ω| ≤ W ω)
    (ht : 0 ≤ t) :
    avg u (fun s ω ↦ X s ω ^ 2) t ≤ (1 + d) * renewal a (growthRate a u)
      (fun x ↦ avg u (fun s ω ↦ X s ω ^ 2) x + avg u X x ^ 2) t +
      (1 + 1 / d) * ∫ ω, W ω ^ 2 ∂noiseLaw u := by
  rw [← h.avg_children_sq ha hu ht, ← integral_const_mul, ← integral_const_mul]
  have hi := (h.memLp_children ha t).integrable_sq
  rw [← integral_add (hi.const_mul _) (hW.integrable_sq.const_mul _)]
  exact integral_mono_ae (h.memLp ht).integrable_sq
    ((hi.const_mul _).add (hW.integrable_sq.const_mul _))
    (hw.mono fun _ hh ↦ slack hd (hh t ht))

/-- For a controlled process with positive lifetime and growth rates and binary
offspring, the second moment grows at most as the exponential of three halves
of the growth rate times the nonnegative time. -/
public theorem Controlled.second (h : Controlled a u X) (ha : 0 < a)
    (hu : u 0 + u 2 = 1) (hr : 0 < growthRate a u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, avg u (fun s ω ↦ X s ω ^ 2) t ≤
      C * exp (3 * growthRate a u / 2 * t) := by
  obtain ⟨B, hb⟩ := h.mean
  obtain ⟨W, hW, hw⟩ := h.residual
  let r := growthRate a u
  let k := 3 * r / 2
  let d := r / (2 * (a + r))
  have hk : 0 < k := by unfold k r; positivity
  have hd : 0 < d := by unfold d r; positivity
  let H := (1 + 1 / d) * ∫ ω, W ω ^ 2 ∂noiseLaw u
  have hH : 0 ≤ H := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  let f (x : ℝ) := avg u (fun s ω ↦ X s ω ^ 2) x + avg u X x ^ 2
  have hle (x : ℝ) (hx : 0 ≤ x) : f x ≤ H + B ^ 2 + renewal a k f x := by
    have he : (1 + d) * renewal a r f x = renewal a k f x := by
      have hpos : 0 < a + r := add_pos ha hr
      have hd' : (1 + d) * (a + r) = a + k := by
        unfold d k
        field_simp
        ring
      unfold renewal
      rw [← mul_assoc, ← mul_assoc, hd']
    have hf : avg u (fun s ω ↦ X s ω ^ 2) x ≤ (1 + d) * renewal a r f x + H :=
      moment_le h.toLocalSquare ha hu hd hW hw hx
    rw [he, add_comm] at hf
    have hm := pow_le_pow_left₀ (abs_nonneg _) (hb x hx) 2
    rw [sq_abs] at hm
    unfold f at *
    exact (add_le_add hf hm).trans_eq (add_right_comm ..)
  refine ⟨H + B ^ 2 + (a + k) * ((H + B ^ 2) / k), by positivity, fun t ht ↦ ?_⟩
  have hi : IntervalIntegrable f volume 0 t :=
    ((h.interval ht).2.add (interval_sq_mean h.toLocalSquare hb ht))
  exact (le_add_of_nonneg_right (sq_nonneg (avg u X t))).trans
    (renewal_bound ha hk (by positivity) ht hi hle)

private lemma grid_majorant {C r h : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (hs : avg u (fun s ω ↦ X s ω ^ 2) (n * h) ≤ C * exp (3 * r / 2 * (n * h))) :
    √(∫ ω, (exp (-(r * (n * h))) * X (n * h) ω) ^ 2 ∂noiseLaw u) ≤
      √C * exp (-(r * h / 4)) ^ n := by
  simp_rw [mul_pow, integral_const_mul]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hC, ← Real.exp_nat_mul (-(r * h / 4)) n, sq (exp _), sq (exp _),
    ← exp_add, ← exp_add, mul_left_comm, ← exp_add]
  ring_nf

/-- On any fixed grid of positive step a controlled process, discounted at
the positive growth rate, is summable almost surely under binary offspring
and positive lifetime rate. -/
public theorem Controlled.grid (h : Controlled a u X) (ha : 0 < a)
    (hu : u 0 + u 2 = 1) (hr : 0 < growthRate a u) (hd : 0 < d) :
    ∀ᵐ ω ∂noiseLaw u, Summable fun n : ℕ ↦
      exp (-(growthRate a u * (n * d))) * X (n * d) ω := by
  obtain ⟨C, hC, hs⟩ := h.second ha hu hr
  let r := growthRate a u
  have hq : exp (-(r * d / 4)) < 1 := exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (by unfold r; positivity))
  let f (n : ℕ) (ω : Noise) := exp (-(r * (n * d))) * X (n * d) ω
  have hm (n : ℕ) : Measurable (f n) :=
    measurable_const.mul (h.measurable.comp (measurable_const.prodMk measurable_id))
  have hi (n : ℕ) : MemLp (f n) 2 (noiseLaw u) :=
    (h.memLp (show 0 ≤ (n : ℝ) * d by positivity)).const_mul _
  refine (square_sum hm hi ?_).1
  exact Summable.of_nonneg_of_le (fun _ ↦ sqrt_nonneg _) (fun n ↦
    grid_majorant (h := d) hC n (hs _ (by positivity)))
    ((summable_geometric_of_lt_one (exp_pos _).le hq).mul_left √C)

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
