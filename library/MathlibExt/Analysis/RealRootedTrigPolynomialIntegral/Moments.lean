/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.RealRootedTrigPolynomialIntegral.Quotient
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circle moments and chord lengths

For a function differentiable on the closed unit disk and fixing the origin,
the circle mean value formula determines the real parts of every power average.
If the boundary values have unit modulus, the three-term recurrence for those
real parts determines all polynomial moments of the real coordinate. Uniform
approximation of `x ↦ √(2 + 2x)` transfers these identities to the chord integral.
-/

public section

noncomputable section

open Set Polynomial intervalIntegral
open scoped ComplexConjugate

namespace MathlibExt.Analysis.RealRootedTrigPolynomialIntegral

variable {u v : ℝ → ℂ} {a b : ℝ}

private lemma recurrence {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    2 * z.re * (z ^ (k + 1)).re = (z ^ (k + 2)).re + (z ^ k).re := by
  have hn : conj z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  have h : (z + conj z) * z ^ (k + 1) = z ^ (k + 2) + z ^ k := by
    rw [add_mul, ← pow_succ', pow_succ' z k, ← mul_assoc (conj z), hn, one_mul]
  have he := congrArg Complex.re h
  simpa only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.conj_re,
    Complex.conj_im, add_neg_cancel, zero_mul, sub_zero, two_mul] using he

private def mixed (u : ℝ → ℂ) (j k : ℕ) (x : ℝ) : ℝ := (u x).re ^ j * (u x ^ k).re

private lemma mixed_continuous (hu : Continuous u) (j k : ℕ) :
    Continuous (mixed u j k) :=
  ((Complex.continuous_re.comp hu).pow j).mul (Complex.continuous_re.comp (hu.pow k))

private lemma mixed_zero (u : ℝ → ℂ) (j : ℕ) : mixed u (j + 1) 0 = mixed u j 1 := by
  funext x
  simp [mixed, pow_succ]

private lemma mixed_step (hu : Continuous u) (hu' : ∀ x, ‖u x‖ = 1) (j k : ℕ) :
    2 * (∫ x in a..b, mixed u (j + 1) (k + 1) x) =
      (∫ x in a..b, mixed u j (k + 2) x) + ∫ x in a..b, mixed u j k x := by
  rw [← integral_const_mul, ← integral_add
    ((mixed_continuous hu j (k + 2)).intervalIntegrable a b)
    ((mixed_continuous hu j k).intervalIntegrable a b)]
  apply integral_congr
  intro x _
  simp only [mixed]
  rw [pow_succ _ j, ← mul_add, ← recurrence (hu' x) k]
  ring

private lemma mixed_integral (hu : Continuous u) (hu' : ∀ x, ‖u x‖ = 1)
    (hv : Continuous v) (hv' : ∀ x, ‖v x‖ = 1)
    (hm : ∀ k : ℕ, (∫ x in a..b, (u x ^ k).re) = ∫ x in a..b, (v x ^ k).re)
    (j k : ℕ) :
    (∫ x in a..b, mixed u j k x) = ∫ x in a..b, mixed v j k x := by
  induction j generalizing k with
  | zero => simpa [mixed] using hm k
  | succ j ih =>
    cases k with
    | zero => rw [mixed_zero, mixed_zero, ih]
    | succ k =>
      apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
      rw [mixed_step hu hu', mixed_step hv hv', ih, ih]

private lemma polynomial_integral (hu : Continuous u) (hu' : ∀ x, ‖u x‖ = 1)
    (hv : Continuous v) (hv' : ∀ x, ‖v x‖ = 1)
    (hm : ∀ k : ℕ, (∫ x in a..b, (u x ^ k).re) = ∫ x in a..b, (v x ^ k).re)
    (p : ℝ[X]) :
    (∫ x in a..b, p.eval (u x).re) = ∫ x in a..b, p.eval (v x).re := by
  have hc {w : ℝ → ℂ} (hw : Continuous w) (q : ℝ[X]) :
      Continuous (fun x => q.eval (w x).re) :=
    q.continuous.comp (Complex.continuous_re.comp hw)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    rw [integral_add ((hc hu p).intervalIntegrable a b) ((hc hu q).intervalIntegrable a b),
      integral_add ((hc hv p).intervalIntegrable a b) ((hc hv q).intervalIntegrable a b),
      hp, hq]
  | monomial j c =>
    simp only [eval_monomial, integral_const_mul]
    exact congrArg (c * ·) (by simpa [mixed] using mixed_integral hu hu' hv hv' hm j 0)

private lemma chord_error (hu : Continuous u) (hu' : ∀ x, ‖u x‖ = 1)
    {p : ℝ[X]} {ε : ℝ} (hp : ∀ y ∈ Icc (-1 : ℝ) 1,
      |p.eval y - Real.sqrt (2 + 2 * y)| < ε) :
    |(∫ x in a..b, p.eval (u x).re) - ∫ x in a..b, ‖1 + u x‖| ≤ ε * |b - a| := by
  have hc : Continuous (fun x => p.eval (u x).re) :=
    p.continuous.comp (Complex.continuous_re.comp hu)
  have hd : Continuous (fun x => ‖1 + u x‖) := (continuous_const.add hu).norm
  rw [← integral_sub (hc.intervalIntegrable a b) (hd.intervalIntegrable a b),
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  intro x _
  have hy := (Complex.abs_re_le_norm (u x)).trans_eq (hu' x)
  have he : ‖1 + u x‖ = Real.sqrt (2 + 2 * (u x).re) := by
    rw [Complex.norm_def, Complex.normSq_add, Complex.normSq_one,
      Complex.normSq_eq_norm_sq, hu' x, one_pow, one_mul, Complex.conj_re]
    ring_nf
  rw [Real.norm_eq_abs, he]
  exact (hp _ (abs_le.mp hy)).le

/-- For two continuous unit-circle-valued functions, equal integrated real parts
of all nonnegative powers over an interval imply that the integral of distance
to minus one for the first function is at most that for the second. Derived here
by approximating the chord length as a function of the real part. -/
theorem chord_integral_le (hu : Continuous u) (hu' : ∀ x, ‖u x‖ = 1)
    (hv : Continuous v) (hv' : ∀ x, ‖v x‖ = 1)
    (hm : ∀ k : ℕ, (∫ x in a..b, (u x ^ k).re) = ∫ x in a..b, (v x ^ k).re) :
    (∫ x in a..b, ‖1 + u x‖) ≤ ∫ x in a..b, ‖1 + v x‖ := by
  by_contra! h
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_mul_lt (sub_pos.mpr h) (2 * |b - a|)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1
    (fun y => Real.sqrt (2 + 2 * y))
    (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
    ε hε
  have hl := (abs_le.mp (chord_error (a := a) (b := b) hu hu' hp)).1
  have hr := (abs_le.mp (chord_error (a := a) (b := b) hv hv' hp)).2
  rw [polynomial_integral hu hu' hv hv' hm p] at hl
  linarith only [hl, hr, hsmall]

end MathlibExt.Analysis.RealRootedTrigPolynomialIntegral

open Metric Set Real intervalIntegral
open scoped Real

namespace MathlibExt.Analysis.RealRootedTrigPolynomialIntegral

variable {w : ℂ → ℂ}

/-- A function differentiable on the closed disk gives a continuous circle trace. -/
lemma continuous_trace (hd : ∀ z, ‖z‖ ≤ 1 → DifferentiableAt ℂ w z) :
    Continuous (fun θ => w (circleMap 0 1 θ)) :=
  continuous_iff_continuousAt.mpr fun θ =>
    (hd _ (norm_circle θ).le).continuousAt.comp' (continuous_circleMap 0 1).continuousAt

private lemma real_moment (hd : ∀ z, ‖z‖ ≤ 1 → DifferentiableAt ℂ w z) (k : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * π), (w (circleMap 0 1 θ) ^ k).re) =
      ((2 * π : ℝ) • w 0 ^ k).re := by
  have hf : DiffContOnCl ℂ (fun z => w z ^ k) (ball 0 |(1 : ℝ)|) := by
    apply DifferentiableOn.diffContOnCl
    rw [abs_one, closure_ball (0 : ℂ) one_ne_zero]
    intro z hz
    exact ((hd z (by simpa [mem_closedBall] using hz)).pow k).differentiableWithinAt
  have hm := hf.circleAverage (R := 1)
  rw [Real.circleAverage_def] at hm
  have he := (inv_smul_eq_iff₀ Real.two_pi_pos.ne').mp hm
  rw [← he]
  exact Complex.reCLM.intervalIntegral_comp_comm
    (((continuous_trace hd).pow k).intervalIntegrable _ _)

/-- A function differentiable on the closed unit disk, fixing zero and mapping the
circle to itself, preserves the integral of the distance to minus one. Derived
here using the mean value formula for its powers and polynomial approximation. -/
theorem disk_chord_integral (hd : ∀ z, ‖z‖ ≤ 1 → DifferentiableAt ℂ w z) (h0 : w 0 = 0)
    (hu : ∀ θ, ‖w (circleMap 0 1 θ)‖ = 1) :
    (∫ θ in (0 : ℝ)..(2 * π), ‖1 + w (circleMap 0 1 θ)‖) =
      ∫ θ in (0 : ℝ)..(2 * π), ‖1 + circleMap 0 1 θ‖ := by
  have hi : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ id z :=
    fun _ _ => differentiableAt_id
  have hm (k : ℕ) :
      (∫ θ in (0 : ℝ)..(2 * π), (w (circleMap 0 1 θ) ^ k).re) =
        ∫ θ in (0 : ℝ)..(2 * π), (circleMap 0 1 θ ^ k).re := by
    rw [real_moment hd k, h0]
    exact (real_moment hi k).symm
  exact le_antisymm
    (chord_integral_le (continuous_trace hd) hu (continuous_circleMap 0 1) norm_circle hm)
    (chord_integral_le (continuous_circleMap 0 1) norm_circle (continuous_trace hd) hu
      (fun k => (hm k).symm))

end MathlibExt.Analysis.RealRootedTrigPolynomialIntegral
